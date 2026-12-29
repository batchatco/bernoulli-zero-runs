import MomentIdentity

/-!
# The Euler polynomial at the first grid level

We work in the coordinate centered at the first odd grid point. The shift
identity is established integrally by the Appell recurrence and the defining
Euler convolution. This avoids any division by factorials in positive
characteristic.
-/

namespace Seki.EulerGrid

open Polynomial Finset

noncomputable section

def appell (n : ℕ) : ℤ[X] :=
  ∑ k ∈ range (n+1), C ((n.choose k : ℤ) * eulerNumber k) * X^(n-k)

lemma appell_derivative (n : ℕ) :
    derivative (appell (n+1)) = C (↑(n+1 : ℕ) : ℤ) * appell n := by
  unfold appell
  rw [sum_range_succ, derivative_add, Nat.sub_self, pow_zero, mul_one,
    derivative_C, add_zero, derivative_sum, Finset.mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hcast : (n.choose k : ℤ) * ↑(n+1 : ℕ) =
      ((n+1).choose k : ℤ) * ↑(n+1-k : ℕ) := by
    exact_mod_cast Nat.choose_mul_succ_eq n k
  rw [derivative_C_mul, derivative_X_pow, show n+1-k-1=n-k by omega,
    ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul]
  congr 2
  linear_combination -(eulerNumber k) * hcast

lemma appell_endpoints (n : ℕ) :
    (appell (n+1)).eval 1 + (appell (n+1)).eval (-1) = 0 := by
  have h := sum_choose_even_eulerNumber (n+1)
  rw [ite_eq_right (Nat.succ_ne_zero n)] at h
  unfold appell
  rw [eval_finsetSum, eval_finsetSum, ← sum_add_distrib]
  convert_to _ = (2 : ℤ) * (∑ k ∈ range (n+1+1), if Even (n+1-k)
      then (((n+1).choose k : ℤ) * eulerNumber k) else 0) using 1
  · rw [h, mul_zero]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k _hk => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  by_cases he : Even (n+1-k)
  · rw [ite_eq_left he, he.neg_one_pow]
    ring
  · rw [ite_eq_right he, (Nat.not_even_iff_odd.mp he).neg_one_pow]
    ring

lemma appell_shift (n : ℕ) :
    (appell n).comp (X + C 1) + (appell n).comp (X - C 1) = C 2 * X^n := by
  induction n with
  | zero => simp [appell, eulerNumber_zero]; norm_num
  | succ n ih =>
    let Q := (appell (n+1)).comp (X + C 1) + (appell (n+1)).comp (X - C 1) - C 2 * X^(n+1)
    have hd : derivative Q = 0 := by
      dsimp only [Q]
      rw [derivative_sub, derivative_add, derivative_comp, derivative_comp,
        derivative_X_add_C, derivative_X_sub_C, one_mul, one_mul, appell_derivative,
        mul_comp, mul_comp, C_comp, C_comp, ← mul_add, ih,
        derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel]
      ring
    have hc := eq_C_of_derivative_eq_zero hd
    have hv : Q.eval 0 = 0 := by
      dsimp only [Q]
      rw [eval_sub, eval_add, eval_comp, eval_comp]
      simpa using appell_endpoints n
    rw [hc, eval_C] at hv
    exact sub_eq_zero.mp (hc.trans (by rw [hv, map_zero]))

lemma appell_translate (n : ℕ) :
    (appell n).comp (X + C 2) + appell n = C 2 * (X + C 1)^n := by
  have h := congrArg (fun P : ℤ[X] => P.comp (X+C 1)) (appell_shift n)
  rw [add_comp, comp_assoc, comp_assoc, add_comp, sub_comp, X_comp,
    C_comp, add_sub_cancel_right, comp_X, mul_comp, pow_comp, X_comp, C_comp] at h
  simpa only [add_assoc, ← C_add, one_add_one_eq_two] using h

def seed (p n : ℕ) : (ZMod p)[X] :=
  (appell n).map (Int.castRingHom (ZMod p))

lemma seed_shift (p n : ℕ) :
    (seed p n).comp (X + C 2) + seed p n = C 2 * (X + C 1)^n := by
  have h := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) (appell_translate n)
  simpa only [seed, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, _root_.map_ofNat, _root_.map_one,
    Polynomial.map_one, Polynomial.map_ofNat] using h

lemma seed_degree (p n : ℕ) : (seed p n).natDegree ≤ n := by
  apply natDegree_map_le.trans
  apply natDegree_sum_le_of_forall_le
  intro k _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  exact Nat.sub_le _ _

lemma seed_gap {p b : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hz : ∀ k : ℕ, Odd k → 3 ≤ k → k < 2*b+1 → (eulerNumber (p-k) : ZMod p) = 0) :
    X^(2*b-1) ∣ seed p (p-2) := by
  unfold seed appell
  rw [Polynomial.map_sum]
  apply Finset.dvd_sum
  intro k hk
  have hkn := mem_range.mp hk
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  by_cases hle : 2*b-1 ≤ p-2-k
  · exact dvd_mul_of_dvd_right (pow_dvd_pow X hle) _
  have he : (eulerNumber k : ZMod p) = 0 := by
    by_cases ho : Odd k
    · rw [eulerNumber_eq_zero_of_odd ho, Int.cast_zero]
    have hop := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
    rw [Nat.odd_iff] at ho
    have hv := hz (p-k) (Nat.odd_iff.mpr (by omega)) (by omega) (by omega)
    rwa [Nat.sub_sub_self (by omega : k ≤ p)] at hv
  simp [he]

end
end Seki.EulerGrid
