import Appell
import MainBounds

/-!
# Least odd weight for a nonzero depth-two harmonic sum

This connects the new terminal Appell bound with the depth-two identity
from the original release. The witness is minimal among odd weights at
least three. The natural-number subtraction inside the correction truncates
at zero, so the formula includes the empty run.
-/

open Finset

namespace Seki.Grid

/-- The least odd weight with a nonzero depth-two sum satisfies
the full Appell bound. The conclusion uses only Mathlib objects. -/
theorem exists_least_nonzero_depth_two_harmonic_sum
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ k : ℕ, Odd k ∧ 3 ≤ k ∧ k ≤ p - 2 ∧
      k ^ 2 + 4 * ((k - 12 + 5) / 6) ≤ 2 * p - 1 ∧
      (∑ j ∈ Ico 1 p, ∑ i ∈ Ico 1 j, (i : ZMod p)⁻¹ * ((j : ZMod p) ^ (k - 1))⁻¹) ≠ 0 ∧
      ∀ m : ℕ, Odd m → 3 ≤ m → m < k →
        (∑ j ∈ Ico 1 p, ∑ i ∈ Ico 1 j, (i : ZMod p)⁻¹ * ((j : ZMod p) ^ (m - 1))⁻¹) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, ho, hk, hu, hb, hn, hz⟩ := exists_bernoulli_offset p hp hp5
  refine ⟨k, ho, hk, hu, hb, ?_, ?_⟩
  · rw [depth_two_sum_eq_bernoulliMod hp5 ho hk hu]
    exact fun h => hn ((ratToZMod_eq_zero_iff (bernoulli_den_not_dvd hp5 (by omega))).mp h)
  · intro m hm h3 hlt
    rw [depth_two_sum_eq_bernoulliMod hp5 hm h3 (by omega)]
    exact (ratToZMod_eq_zero_iff (bernoulli_den_not_dvd hp5 (by omega))).mpr (hz m hm h3 hlt)

end Seki.Grid

#print axioms Seki.Grid.exists_least_nonzero_depth_two_harmonic_sum
