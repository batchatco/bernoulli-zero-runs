import TerminalModel
import TerminalMoments
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Slope transformations for the finite logarithm

The inverse transformation is implemented coefficient by coefficient. For
the coefficient of Y^j, reversal is taken at the degree bound D-j, even
when its actual degree is smaller.
-/

noncomputable section
open Polynomial Finset
namespace Seki.Terminal
variable {p : ℕ} [Fact p.Prime]

private lemma sites_reflect_subset (x : ZMod p) : sites (1-x) ⊆ sites x := by
  intro a ha
  simp only [sites, mem_filter, mem_univ, true_and, sub_mul, one_mul] at ha ⊢
  by_contra! h
  rw [ZMod.val_sub h] at ha
  omega

lemma node_reflection (hp5 : 5 ≤ p) (x : ZMod p) : logNode (1-x) = logNode x := by
  have h : sites (1-x) = sites x := by
    apply Subset.antisymm (sites_reflect_subset x)
    have hh := sites_reflect_subset (1-x)
    rw [show 1 - (1 - x) = x by ring] at hh
    exact hh
  apply neg_injective
  rw [← moment_one hp5, ← moment_one hp5, moment, moment, h]

lemma node_inversion {x : ZMod p} (hx : x ≠ 0) : x * logNode x⁻¹ = -logNode x := by
  unfold logNode
  rw [mul_neg, neg_neg, ← sum_range_reflect _ (p-1), Finset.mul_sum, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hsum : p-1-1-i+1+(i+1) = p := by omega
  have hcast : (↑(p-1-1-i+1 : ℕ) : ZMod p) = -↑(i+1 : ℕ) := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, hsum, ZMod.natCast_self]
  have he : x * x⁻¹^(p-1-1-i+1) = x^(i+1) := by
    rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hx), mul_comm,
      ← pow_add, hsum, ZMod.pow_card]
  rw [← mul_div_assoc, he, hcast, div_neg, neg_neg]

/-- Substitute 1-X in the slope variable. -/
def reflectSlope (Q : (ZMod p)[X][X]) : (ZMod p)[X][X] :=
  Q.map (eval₂RingHom C (1-X))

/-- Clear the denominator in X^D Q(1/X, -Y/X) using the bound on total degree. -/
def invertSlope (D : ℕ) (Q : (ZMod p)[X][X]) : (ZMod p)[X][X] :=
  ∑ j ∈ range (D+1), C (C ((-1 : ZMod p)^j) * reflect (D-j) (Q.coeff j)) * X^j

lemma reflectSlope_coeff (Q : (ZMod p)[X][X]) (j : ℕ) :
    (reflectSlope Q).coeff j = (Q.coeff j).comp (1-X) := by
  rw [reflectSlope, coeff_map]
  rfl

lemma invertSlope_coeff (D : ℕ) (Q : (ZMod p)[X][X]) {j : ℕ} (hj : j ≤ D) :
    (invertSlope D Q).coeff j = C ((-1 : ZMod p)^j) * reflect (D-j) (Q.coeff j) := by
  rw [invertSlope, finsetSum_coeff, sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro i _ hi
    rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hi)]

lemma reflectSlope_map (Q : (ZMod p)[X][X]) (x : ZMod p) :
    (reflectSlope Q).map (evalRingHom x) = Q.map (evalRingHom (1-x)) := by
  ext j
  rw [coeff_map, reflectSlope_coeff, coeff_map, coe_evalRingHom, coe_evalRingHom,
    eval_comp, eval_sub, eval_one, eval_X]

lemma reflect_value {n : ℕ} {P : (ZMod p)[X]} (hd : P.natDegree ≤ n)
    {x : ZMod p} (hx : x ≠ 0) :
    (reflect n P).eval x = x^n * P.eval x⁻¹ := by
  let : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx)
  have h := eval₂_reflect_mul_pow (RingHom.id (ZMod p)) x⁻¹ n P hd
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id, inv_pow, ← div_eq_mul_inv,
    div_eq_iff (pow_ne_zero _ hx), mul_comm] at h
  exact h

lemma invertSlope_map {D h : ℕ} {Q : (ZMod p)[X][X]} (hQ : Vertical D h Q)
    {x : ZMod p} (hx : x ≠ 0) :
    (invertSlope D Q).map (evalRingHom x) =
      C (x^D) * (Q.map (evalRingHom x⁻¹)).comp (C (-x⁻¹) * X) := by
  conv_rhs => rw [Q.as_sum_range_C_mul_X_pow' (show Q.natDegree < D+1 by
    exact Nat.lt_succ_of_le hQ.1)]
  rw [invertSlope, Polynomial.map_sum, Polynomial.map_sum, Polynomial.sum_comp, Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ D := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    coe_evalRingHom, coe_evalRingHom, eval_mul, eval_C, reflect_value (hQ.2.1 _ hi') hx,
    mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← _root_.map_pow, pow_sub₀ x hx hi',
    neg_eq_neg_one_mul (x⁻¹), mul_pow, inv_pow]
  simp only [C_mul]
  ring

end Seki.Terminal
