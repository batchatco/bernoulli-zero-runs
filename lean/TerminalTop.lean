import TerminalTriangle
import TerminalSeries
import TerminalLocal
import TerminalLine

/-! Assemble local expansions across slopes. Triangular inversion preserves
the degree filtration. The simplex test then forces all weights to vanish. -/
noncomputable section
open Finset
namespace Seki.Terminal
variable {p : ℕ} [Fact p.Prime]

private lemma expand_all (hp5 : 5 ≤ p) {u : ℕ → ZMod p → ZMod p} (hu : System (p-2) u) :
    ∃ c : ZMod p → ZMod p → ZMod p,
      ∀ n : ℕ, 1 ≤ n → n ≤ p-2 → ∀ x, u n x =
        ∑ j ∈ range n, F j x * weighted c x (n-j) := by
  have h (x : ZMod p) : ∃ r : ZMod p → ZMod p, ∀ n : ℕ, 1 ≤ n → n ≤ p-2 →
      u n x = ∑ j ∈ range n, F j x * ∑ a ∈ sites x, r a * (a⁻¹)^(n-j) := by
    by_cases h0 : x = 0
    · subst x
      refine ⟨fun _ => 0,fun n _ hn => ?_⟩
      simp [(hu.2.1 n hn).1]
    by_cases h1 : x = 1
    · subst x
      refine ⟨fun _ => 0,fun n _ hn => ?_⟩
      simp [(hu.2.1 n hn).2]
    exact local_weights hp5 (sites_card hp5 h0 h1) (moment_one hp5 x)
      (fun n => F n x) (F_zero x) (F_rec x) (fun i => u i x) (hu.2.2.1 x)
      (hu.2.2.2.2 x h0 h1)
  choose c hc using h
  exact ⟨c,fun n h1 h2 x => hc x n h1 h2⟩

private lemma inverse_low (hp5 : 5 ≤ p) {u : ℕ → ZMod p → ZMod p}
    (hu : System (p-2) u) {c : ZMod p → ZMod p → ZMod p}
    (he : ∀ n : ℕ, 1 ≤ n → n ≤ p-2 → ∀ x, u n x =
        ∑ j ∈ range n, F j x * weighted c x (n-j))
    (n : ℕ) (hn : 1 ≤ n) (hnp : n ≤ p-2) :
    Low n (fun x => weighted c x n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have htail : Low n (fun x => ∑ j ∈ (range n).erase 0,
        F j x * weighted c x (n-j)) := by
      apply low_sum (f := fun j x => F j x * weighted c x (n-j))
      intro j hj
      rw [mem_erase,mem_range] at hj
      exact ((F_low hp5 j (by omega)).mul (ih (n-j) (by omega) (by omega)
        (by omega))).mono (by omega)
    have hmain := (hu.1 n hnp).sub htail
    convert hmain using 1
    funext x
    rw [he n hn hnp, ← add_sum_erase (range n) _ (mem_range.mpr hn),
      F_zero, Nat.sub_zero, one_mul, add_sub_cancel_right]

/-- Injectivity of the square system in divided-power coordinates. -/
theorem top_injective (hp5 : 5 ≤ p) (u : ℕ → ZMod p → ZMod p) (hu : System (p-2) u)
    (i : ℕ) (hi : i ≤ p-2) (x : ZMod p) : u i x = 0 := by
  by_cases hi0 : i = 0
  · subst i
    exact hu.2.2.1 x
  obtain ⟨c,hc⟩ := expand_all hp5 hu
  have hz := triangle hp5 c (inverse_low hp5 hu hc)
  rw [hc i (by omega) hi]
  refine sum_eq_zero fun j _ => ?_
  have hw : weighted c x (i-j) = 0 := by
    exact sum_eq_zero fun a ha => by rw [hz x a ha, zero_mul]
  rw [hw,mul_zero]

end Seki.Terminal
