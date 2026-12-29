import TerminalModel
import TerminalArithmetic

/-!
# The penultimate kernel is at most one-dimensional

There is exactly one candidate for the missing last coefficient function.
An extension fails to have the required degree only if the sum of this
function over the field is nonzero. Thus injectivity at the top level
makes one scalar functional injective on the preceding kernel.
-/

namespace Seki.Terminal
noncomputable section
open Polynomial Finset

variable {p : ℕ} [Fact p.Prime]

private def lastValue (u : ℕ → ZMod p → ZMod p) (x : ZMod p) : ZMod p :=
  -∑ i ∈ range (p-2), u i x * (logNode x^(p-2-i) / (Nat.factorial (p-2-i) : ZMod p))

private def obstruction (u : ℕ → ZMod p → ZMod p) : ZMod p :=
  ∑ x : ZMod p, lastValue u x

private def prolong (u : ℕ → ZMod p → ZMod p) (i : ℕ) : ZMod p → ZMod p :=
  if i = p-2 then lastValue u else u i

private lemma prolong_system (hp5 : 5 ≤ p) {u : ℕ → ZMod p → ZMod p}
    (hu : System (p-3) u) (hz : obstruction u = 0) :
    System (p-2) (prolong u) := by
  obtain ⟨hdeg,hend,h0,h1,hjet⟩ := hu
  have low : Low (p-2) (lastValue u) := by
    apply tm_low_of_vanishing hp5 (by omega)
    intro d hd
    have hd0 : d = 0 := by omega
    simpa only [hd0, pow_zero, mul_one, obstruction] using hz
  have hv : lastValue u 0 = 0 ∧ lastValue u 1 = 0 := by
    constructor
    · rw [lastValue, neg_eq_zero]
      refine sum_eq_zero fun i hi => ?_
      rw [mem_range] at hi
      rw [(hend i (by omega)).1, zero_mul]
    · rw [lastValue, neg_eq_zero]
      refine sum_eq_zero fun i hi => ?_
      rw [mem_range] at hi
      rw [(hend i (by omega)).2, zero_mul]
  have hlt (i : ℕ) (hi : i < p-2) : prolong u i = u i := by
    rw [prolong, ite_eq_right hi.ne]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases eq_or_lt_of_le hi with rfl | h
    · rw [prolong, ite_eq_left rfl]
      exact low
    · rw [hlt i h]
      exact hdeg i (by omega)
  · intro i hi
    rcases eq_or_lt_of_le hi with rfl | h
    · rw [prolong, ite_eq_left rfl]
      exact hv
    · rw [hlt i h]
      exact hend i (by omega)
  · intro x
    rw [hlt 0 (by omega), h0]
  · intro x
    rw [hlt 1 (by omega), h1]
  · intro x hx hx' k hk hkp
    rcases eq_or_lt_of_le hkp with rfl | h
    · rw [jet, sum_range_succ, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, mul_one, show prolong u (p-2) = lastValue u by simp [prolong], lastValue, add_neg_eq_zero]
      refine sum_congr rfl fun i hi => ?_
      rw [hlt i (mem_range.mp hi)]
    · rw [← hjet x hx hx' k hk (by omega), jet, jet]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [hlt i (by omega)]

private lemma obstruction_injective (hp5 : 5 ≤ p)
    (htop : ∀ u : ℕ → ZMod p → ZMod p, System (p-2) u → ∀ i : ℕ, i ≤ p-2 → ∀ x, u i x = 0)
    {u : ℕ → ZMod p → ZMod p} (hu : System (p-3) u) (hz : obstruction u = 0) :
    ∀ i : ℕ, i ≤ p-3 → ∀ x, u i x = 0 := by
  intro i hi x
  have ht := htop (prolong u) (prolong_system hp5 hu hz) i (by omega) x
  rwa [prolong, ite_eq_right (by omega)] at ht

private lemma system_sub_mul {K : ℕ} {u v : ℕ → ZMod p → ZMod p}
    (hu : System K u) (hv : System K v) (a : ZMod p) :
    System K (fun i x => v i x - a * u i x) := by
  obtain ⟨hdu,heu,h0u,h1u,hju⟩ := hu
  obtain ⟨hdv,hev,h0v,h1v,hjv⟩ := hv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨U,hU,hUe⟩ := hdu i hi
    obtain ⟨V,hV,hVe⟩ := hdv i hi
    refine ⟨V - C a * U, (natDegree_sub_le _ _).trans
      (max_le hV ((natDegree_C_mul_le _ _).trans hU)), ?_⟩
    intro x
    rw [eval_sub, eval_mul, eval_C, hVe, hUe]
  · intro i hi
    simp only [(heu i hi).1, (heu i hi).2, (hev i hi).1, (hev i hi).2,
      mul_zero, sub_zero, and_self]
  · intro x
    simp only [h0u, h0v, mul_zero, sub_zero]
  · intro x
    simp only [h1u, h1v, mul_zero, sub_zero]
  · intro x hx hx' k hk hkp
    have hj : jet (logNode x) (fun i => v i x - a * u i x) k =
        jet (logNode x) (fun i => v i x) k - a * jet (logNode x) (fun i => u i x) k := by
      simp only [jet, sub_mul, mul_assoc, sum_sub_distrib, mul_sum]
    rw [hj, hju x hx hx' k hk hkp, hjv x hx hx' k hk hkp, mul_zero, sub_zero]

private lemma obstruction_sub_mul (u v : ℕ → ZMod p → ZMod p) (a : ZMod p) :
    obstruction (fun i x => v i x - a * u i x) = obstruction v - a * obstruction u := by
  have he (x : ZMod p) :
      lastValue (fun i y => v i y - a * u i y) x = lastValue v x - a * lastValue u x := by
    simp only [lastValue, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
    ring
  simp only [obstruction, he, sum_sub_distrib, mul_sum]

/-- A nonzero penultimate solution spans the full kernel as soon as
the type of solutions one level higher has trivial evaluations. -/
theorem line_of_top (hp5 : 5 ≤ p)
    (htop : ∀ u : ℕ → ZMod p → ZMod p, System (p-2) u → ∀ i : ℕ, i ≤ p-2 → ∀ x, u i x = 0)
    {u v : ℕ → ZMod p → ZMod p} (hu : System (p-3) u) (hv : System (p-3) v)
    (hn : ∃ i : ℕ, i ≤ p-3 ∧ ∃ x, u i x ≠ 0) :
    ∃ a : ZMod p, ∀ i : ℕ, i ≤ p-3 → ∀ x, v i x = a * u i x := by
  have hu' : obstruction u ≠ 0 := by
    obtain ⟨i,hi,x,hx⟩ := hn
    exact fun hz => hx (obstruction_injective hp5 htop hu hz i hi x)
  let a := obstruction v / obstruction u
  have hz : obstruction (fun i x => v i x - a * u i x) = 0 := by
    rw [obstruction_sub_mul, div_mul_cancel₀ _ hu', sub_self]
  refine ⟨a, fun i hi x => sub_eq_zero.mp ?_⟩
  exact obstruction_injective hp5 htop (system_sub_mul hu hv a) hz i hi x

end
end Seki.Terminal
