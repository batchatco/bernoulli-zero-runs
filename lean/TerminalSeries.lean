import GridStep
import TerminalMoments
import TerminalModel
import TerminalSites
import TerminalProduct

/-! A triangular construction of the global coefficients, avoiding exponential
and logarithm series with nonunit factorials in characteristic p. -/

noncomputable section
open Polynomial Finset
namespace Seki.Terminal
variable {p : ℕ} [Fact p.Prime]

lemma Low.mono {n m : ℕ} {f : ZMod p → ZMod p} (h : Low n f) (hm : n ≤ m) :
    Low m f := by
  obtain ⟨P,hP,hf⟩ := h
  exact ⟨P,hP.trans hm,hf⟩

lemma Low.const (n : ℕ) (a : ZMod p) : Low n (fun _ => a) :=
  ⟨C a,by simp,fun _ => eval_C⟩

lemma Low.scale {n : ℕ} {f : ZMod p → ZMod p} (h : Low n f) (c : ZMod p) :
    Low n (fun x => c * f x) := by
  obtain ⟨P,hP,hf⟩ := h
  exact ⟨C c * P,(natDegree_C_mul_le ..).trans hP,fun x => by rw [eval_mul, eval_C, hf]⟩

lemma Low.mul {n m : ℕ} {f g : ZMod p → ZMod p} (hf : Low n f) (hg : Low m g) :
    Low (n+m) (fun x => f x * g x) := by
  obtain ⟨P,hP,h1⟩ := hf
  obtain ⟨Q,hQ,h2⟩ := hg
  exact ⟨P*Q,natDegree_mul_le.trans (Nat.add_le_add hP hQ),fun x => by rw [eval_mul,h1,h2]⟩

lemma Low.sub {n : ℕ} {f g : ZMod p → ZMod p} (hf : Low n f) (hg : Low n g) :
    Low n (fun x => f x - g x) := by
  obtain ⟨P,hP,h1⟩ := hf
  obtain ⟨Q,hQ,h2⟩ := hg
  exact ⟨P-Q,(natDegree_sub_le ..).trans (max_le hP hQ),fun x => by rw [eval_sub,h1,h2]⟩

lemma low_sum {n : ℕ} (s : Finset ℕ) (f : ℕ → ZMod p → ZMod p)
    (h : ∀ i ∈ s, Low n (f i)) : Low n (fun x => ∑ i ∈ s, f i x) := by
  classical
  unfold Low at h
  choose! P hP hE using h
  refine ⟨∑ i ∈ s, P i,natDegree_sum_le_of_forall_le _ _ hP,fun x => ?_⟩
  rw [eval_finsetSum]
  exact sum_congr rfl fun i hi => hE i hi x

private def seriesStep (x : ZMod p) (n : ℕ) (prev : ∀ k, k < n → ZMod p) : ZMod p :=
  if hn : n = 0 then 1 else
    -(n : ZMod p)⁻¹ * ∑ i ∈ range (n-1), moment x (i+2) * prev (n-(i+2)) (by omega)

def F (n : ℕ) (x : ZMod p) : ZMod p :=
  Nat.lt_wfRel.wf.fix (C := fun _ => ZMod p) (seriesStep x) n

lemma F_eq (n : ℕ) (x : ZMod p) : F n x =
    if n = 0 then 1 else
      -(n : ZMod p)⁻¹ * ∑ i ∈ range (n-1), moment x (i+2) * F (n-(i+2)) x := by
  unfold F
  rw [WellFounded.fix_eq]
  unfold seriesStep
  split <;> rfl

lemma F_zero (x : ZMod p) : F 0 x = 1 := by rw [F_eq, ite_eq_left rfl]

lemma F_rec (x : ZMod p) (n : ℕ) (hn : 1 ≤ n) (hnp : n ≤ p-2) :
    (n : ZMod p)*F n x = -∑ i ∈ range (n-1), moment x (i+2) * F (n-(i+2)) x := by
  rw [F_eq, ite_eq_right (by omega), neg_mul, mul_neg, mul_inv_cancel_left₀
    (Grid.cast_ne_zero (p := p) hn (by omega))]

lemma F_low (hp5 : 5 ≤ p) (n : ℕ) (hnp : n ≤ p-2) :
    Low (n-1) (F n : ZMod p → ZMod p) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp only [show (F 0 : ZMod p → ZMod p) = (fun _ => 1) from funext F_zero]
      exact Low.const _ _
    rw [show (F n : ZMod p → ZMod p) = (fun x =>
        -(n : ZMod p)⁻¹ * ∑ i ∈ range (n-1), moment x (i+2) * F (n-(i+2)) x)
        from funext fun x => by rw [F_eq, ite_eq_right hn]]
    apply Low.scale
    apply low_sum (f := fun i x => moment x (i+2) * F (n-(i+2)) x)
    intro i hi
    rw [mem_range] at hi
    exact ((moment_low hp5 (i := i+2) (by omega) (by omega)).mul
      (ih (n-(i+2)) (by omega) (by omega))).mono (by omega)

def witness (i : ℕ) (x : ZMod p) : ZMod p := ((i+1 : ℕ) : ZMod p) * F (i+1) x

lemma witness_sum (i : ℕ) (hi : i ≤ p-3) (hp5 : 5 ≤ p) (x : ZMod p) :
    witness i x = -∑ j ∈ range i, moment x (j+2) * F (i+1-(j+2)) x := by
  rw [witness, F_rec x _ (by omega) (by omega), Nat.add_sub_cancel]

lemma odd_index_zero (hp5 : 5 ≤ p) {i : ℕ} (hi : i ≤ p-2) (he : i%2 = 0) :
    bernoulliMod p (p-i) = 0 := by
  have ho := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  exact bernoulliMod_eq_zero_of_odd _ (Nat.odd_iff.mpr (by omega)) (by omega)

lemma witness_system (hp5 : 5 ≤ p) : System (p-3) (witness (p := p)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    exact (F_low hp5 (i+1) (by omega)).scale _
  · intro i hi
    simp only [witness_sum i hi hp5, moment_at_zero, moment_at_one, zero_mul, sum_const_zero,
      neg_zero, and_self]
  · intro x
    simp [witness_sum 0 (by omega) hp5 x]
  · intro x
    have hz := (moment_zero_iff hp5 (i := 2) (by omega) (by omega)).mpr
      (odd_index_zero hp5 (by omega) (by decide)) x
    simp [witness_sum 1 (by omega) hp5 x, hz]
  · intro x h0 h1 k hk hk'
    exact jet_derivative_gap hp5 (sites_card hp5 h0 h1) (moment_one hp5 x)
      (fun n => F n x) (F_zero x) (F_rec x) hk hk'

lemma first_witness (hp5 : 5 ≤ p) {δ : ℕ} (hd : 3 ≤ δ) (hdp : δ ≤ p-2)
    (hz : ∀ k : ℕ, Odd k → 3 ≤ k → k < δ → bernoulliMod p (p-k) = 0)
    (hn : bernoulliMod p (p-δ) ≠ 0) :
    (∀ i : ℕ, i < δ-1 → ∀ x : ZMod p, witness i x = 0) ∧
      ∃ x : ZMod p, witness (δ-1) x ≠ 0 := by
  have hgap (i : ℕ) (hi : i+2 < δ) (x : ZMod p) : moment x (i+2) = 0 := by
    apply (moment_zero_iff hp5 (by omega) (by omega)).mpr _ x
    by_cases ho : Odd (i+2)
    · exact hz _ ho (by have := Nat.odd_iff.mp ho; omega) hi
    · rw [Nat.odd_iff] at ho
      exact odd_index_zero hp5 (by omega) (by omega)
  constructor
  · intro i hi x
    rw [witness_sum i (by omega) hp5, neg_eq_zero]
    refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    rw [hgap j (by omega), zero_mul]
  · have hh := mt (moment_zero_iff hp5 (i := δ) (by omega) hdp).mp hn
    obtain ⟨x,hx⟩ := not_forall.mp hh
    refine ⟨x, ?_⟩
    rw [witness_sum (δ-1) (by omega) hp5, sum_eq_single_of_mem (δ-2)
      (mem_range.mpr (by omega)), show δ-2+2 = δ by omega, show δ-1+1-δ=0 by omega,
      F_zero, mul_one, neg_ne_zero]
    · exact hx
    · intro j hj hne
      rw [mem_range] at hj
      rw [hgap j (by omega), zero_mul]

end Seki.Terminal
