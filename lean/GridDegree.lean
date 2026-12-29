import BernoulliHankel
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Degree bounds for the residual comparison

Both differentiation and the forward difference lower degree. The alternating
products formed from two polynomials of degree at most `n` have degree at most
`2*n-2` because one can cancel a leading coefficient before applying the operator.
-/

namespace Seki.Grid
noncomputable section

open Polynomial

variable {K : Type*} [Field K]

def lu (K : Type*) [Field K] : K[X] := (X + C 1) * (X + C 2)

def lv (c : K) : K[X] := (X - C c - C 1) * (X - C c - C 2)

def mm (c : K) : K[X] := lu K * lv c

def wr (S R : K[X]) : K[X] := derivative S * R - S * derivative R

def zz (c : K) : K[X] := X * (X - C c)

def crossBase (c d : K) (R : K[X]) : K[X] :=
  zz c * (mm c * wr (taylor 2 R) R + C d * wr (lu K) (lv c) * taylor 2 R * R)

def cross (c d : K) (R : K[X]) : K[X] :=
  taylor 2 (crossBase c d R) * mm c * R -
  crossBase c d R * taylor 2 (mm c) * taylor 2 (taylor 2 R)

private lemma lower_bound_of_top_zero {P : K[X]} {n : ℕ}
    (hle : P.natDegree ≤ n + 1) (hz : P.coeff (n+1) = 0) :
    P.natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with rfl | h
  · exact hz
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hle h)

private lemma alternating_degree (D : K[X] →ₗ[K] K[X])
    (hD : ∀ P, D P = 0 ∨ (D P).natDegree < P.natDegree)
    {n : ℕ} {S R : K[X]} (hS : S.natDegree ≤ n+1) (hR : R.natDegree ≤ n+1) :
    (D S * R - S * D R).natDegree ≤ 2*n := by
  have small (P Q : K[X]) (hs : P.natDegree + Q.natDegree ≤ 2*n + 1) :
      (D P * Q - P * D Q).natDegree ≤ 2*n := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rcases hD P with hz | h
      · simp [hz]
      · exact natDegree_mul_le.trans (by omega)
    · rcases hD Q with hz | h
      · simp [hz]
      · exact natDegree_mul_le.trans (by omega)
  by_cases h : R.coeff (n+1) = 0
  · have := lower_bound_of_top_zero hR h
    exact small S R (by omega)
  let a := S.coeff (n+1) / R.coeff (n+1)
  have hA : (S - a • R).natDegree ≤ n := by
    apply lower_bound_of_top_zero
    · rw [smul_eq_C_mul]
      exact (natDegree_sub_le _ _).trans (max_le hS ((natDegree_C_mul_le _ _).trans hR))
    · rw [smul_eq_C_mul, coeff_sub, coeff_C_mul, div_mul_cancel₀ _ h, sub_self]
  have heq : D S * R - S * D R = D (S - a • R) * R - (S - a • R) * D R := by
    rw [map_sub, map_smul, smul_eq_C_mul, smul_eq_C_mul]
    ring
  rw [heq]
  exact small _ _ (by omega)

private lemma wr_degree {n : ℕ} {S R : K[X]} (hS : S.natDegree ≤ n+1)
    (hR : R.natDegree ≤ n+1) : (wr S R).natDegree ≤ 2*n := by
  apply alternating_degree derivative _ hS hR
  intro P
  by_cases h : P.natDegree = 0
  · exact Or.inl (derivative_of_natDegree_zero h)
  · exact Or.inr (natDegree_derivative_lt h)

private lemma shifted_degree {n : ℕ} {S R : K[X]} (hS : S.natDegree ≤ n+1)
    (hR : R.natDegree ≤ n+1) :
    (taylor 2 S * R - S * taylor 2 R).natDegree ≤ 2*n := by
  let D := taylor (2 : K) - LinearMap.id
  have hD (P : K[X]) : D P = 0 ∨ (D P).natDegree < P.natDegree := by
    change taylor 2 P - P = 0 ∨ (taylor 2 P - P).natDegree < P.natDegree
    cases hn : P.natDegree with
    | zero =>
      left
      rw [eq_C_of_natDegree_eq_zero hn, taylor_C, sub_self]
    | succ m =>
      right
      apply Nat.lt_succ_of_le
      apply lower_bound_of_top_zero
      · exact (natDegree_sub_le _ _).trans (by simp [hn])
      · rw [← hn, coeff_sub, coeff_taylor_natDegree, coeff_natDegree, sub_self]
  have heq : taylor 2 S * R - S * taylor 2 R = D S * R - S * D R := by
    simp only [D, LinearMap.sub_apply, LinearMap.id_apply]
    ring
  rw [heq]
  exact alternating_degree D hD hS hR

lemma natDegree_lu (K : Type*) [Field K] : (lu K).natDegree = 2 := by
  rw [lu, natDegree_mul (X_add_C_ne_zero _) (X_add_C_ne_zero _),
    natDegree_X_add_C, natDegree_X_add_C]

lemma natDegree_lv (c : K) : (lv c).natDegree = 2 := by
  rw [lv, sub_sub, sub_sub, ← C_add, ← C_add,
    natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
    natDegree_X_sub_C, natDegree_X_sub_C]

lemma natDegree_mm (c : K) : (mm c).natDegree = 4 := by
  have hu : lu K ≠ 0 := fun h => by have := natDegree_lu K; simp [h] at this
  have hv : lv c ≠ 0 := fun h => by have := natDegree_lv c; simp [h] at this
  rw [mm, natDegree_mul hu hv, natDegree_lu, natDegree_lv]

lemma natDegree_zz (c : K) : (zz c).natDegree = 2 := by
  rw [zz, natDegree_mul X_ne_zero (X_sub_C_ne_zero _), natDegree_X, natDegree_X_sub_C]

lemma crossBase_degree (c d : K) (R : K[X]) :
    (crossBase c d R).natDegree ≤ 2*R.natDegree + 4 := by
  have h₁ : (mm c * wr (taylor 2 R) R).natDegree ≤ 2*R.natDegree + 2 := by
    cases he : R.natDegree with
    | zero =>
      have hz : (taylor 2 R).natDegree = 0 := by rwa [natDegree_taylor]
      simp [wr, derivative_of_natDegree_zero he, derivative_of_natDegree_zero hz]
    | succ e =>
      have h := wr_degree (S := taylor 2 R) (R := R) (n := e)
        (by rw [natDegree_taylor, he]) he.le
      exact natDegree_mul_le.trans (by rw [natDegree_mm]; omega)
  have h₂ : (C d * wr (lu K) (lv c) * taylor 2 R * R).natDegree ≤ 2*R.natDegree + 2 := by
    have hw := wr_degree (S := lu K) (R := lv c) (n := 1)
      (natDegree_lu K).le (natDegree_lv c).le
    refine natDegree_mul_le.trans ?_
    have h := natDegree_mul_le (p := C d * wr (lu K) (lv c)) (q := taylor 2 R)
    rw [natDegree_taylor] at h
    have := natDegree_C_mul_le d (wr (lu K) (lv c))
    omega
  unfold crossBase
  refine natDegree_mul_le.trans ?_
  rw [natDegree_zz]
  have h := (natDegree_add_le _ _).trans (max_le h₁ h₂)
  omega

/-- Clearing the common factor `taylor 2 R` in the alternating product
of the numerator and denominator saves one full copy of the residual degree. -/
theorem cross_degree (c d : K) {R : K[X]} (hR : R ≠ 0) :
    (cross c d R).natDegree ≤ 3*R.natDegree + 6 := by
  let H := mm c * taylor 2 R * R
  let B := crossBase c d R
  have hH : H.natDegree ≤ 2*R.natDegree + 3 + 1 := by
    unfold H
    refine natDegree_mul_le.trans ?_
    have h := natDegree_mul_le (p := mm c) (q := taylor 2 R)
    rw [natDegree_mm, natDegree_taylor] at h
    omega
  have hB : B.natDegree ≤ 2*R.natDegree + 3 + 1 := crossBase_degree c d R
  have ht := shifted_degree hB hH
  have heq : taylor 2 B * H - B * taylor 2 H = cross c d R * taylor 2 R := by
    simp only [H, B, cross, taylor_mul]
    ring
  by_cases h : cross c d R = 0
  · simp [h]
  rw [heq, natDegree_mul h ((taylor_eq_zero _ _).not.mpr hR), natDegree_taylor] at ht
  omega

end
end Seki.Grid
