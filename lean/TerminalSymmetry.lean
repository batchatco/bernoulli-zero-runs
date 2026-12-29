import TerminalReverse

/-!
# Symmetries of the normalized interpolation line

Reflection first gives proportionality and nonvanishing at the second endpoint.
Inversion fixes (1,0), so its scalar is one. Its top coefficient now proves
exact degree, and even parity fixes the reflection scalar as well.
-/

noncomputable section
open Polynomial Finset
namespace Seki.Terminal

variable {p : ℕ} [Fact p.Prime]

private lemma affine_degree : (1-X : (ZMod p)[X]).natDegree = 1 := by
  rw [show (1-X : (ZMod p)[X]) = -(X-C 1) by rw [C_1]; ring,
    natDegree_neg, natDegree_X_sub_C]

lemma vertical_reflect (hp5 : 5 ≤ p) {D h : ℕ} {Q : (ZMod p)[X][X]}
    (hQ : Vertical D h Q) : Vertical D h (reflectSlope Q) := by
  refine ⟨natDegree_map_le.trans hQ.1, ?_, ?_⟩
  · intro j hj
    rw [reflectSlope_coeff]
    exact natDegree_comp_le.trans (by rw [affine_degree, mul_one]; exact hQ.2.1 j hj)
  · intro x hx hx'
    rw [reflectSlope_map, ← node_reflection hp5 x]
    exact hQ.2.2 _ (sub_ne_zero.mpr (Ne.symm hx')) (fun h => hx (by linear_combination -h))

lemma vertical_invert {D h : ℕ} {Q : (ZMod p)[X][X]} (hQ : Vertical D h Q) :
    Vertical D h (invertSlope D Q) := by
  refine ⟨?_, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    rw [C_mul_X_pow_eq_monomial]
    exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp hj))
  · intro j hj
    rw [invertSlope_coeff _ _ hj]
    exact (natDegree_C_mul_le _ _).trans
      (natDegree_reflect_le.trans (max_le le_rfl (hQ.2.1 j hj)))
  · intro x hx hx'
    rw [invertSlope_map hQ hx]
    have hn : logNode x⁻¹ = -x⁻¹ * logNode x := by
      apply mul_left_cancel₀ hx
      rw [node_inversion hx, ← mul_assoc, mul_neg, mul_inv_cancel₀ hx]
      ring
    obtain ⟨A,hA⟩ := hQ.2.2 x⁻¹ (inv_ne_zero hx) (inv_ne_one.mpr hx')
    rw [hA, mul_comp, pow_comp, sub_comp, X_comp, C_comp, hn, C_mul, ← mul_sub, mul_pow]
    refine ⟨C (x^D) * C (-x⁻¹)^h * A.comp (C (-x⁻¹) * X), ?_⟩
    ring

private lemma reflected_leading {D : ℕ} {P : (ZMod p)[X]} (hP : P.natDegree = D)
    (heven : Even D) : (P.comp (1-X)).coeff D = P.coeff D := by
  have he : (1-X : (ZMod p)[X]).leadingCoeff = -1 := by
    rw [leadingCoeff, affine_degree, coeff_sub]
    simp [coeff_one]
  have h := coeff_comp_degree_mul_degree (p := P) (q := 1-X) (by rw [affine_degree]; decide)
  rw [affine_degree, he, leadingCoeff, hP, mul_one, heven.neg_one_pow, mul_one] at h
  exact h

/-- Both polynomial symmetries and exact total degree hold for any generator
of the unique line whose constant coefficient is nonzero. -/
theorem interpolation_symmetry (hp5 : 5 ≤ p) {Q : (ZMod p)[X][X]}
    (hQ : Vertical (p-5) ((p-5)/2) Q) (h0 : (Q.coeff 0).eval 0 ≠ 0)
    (hline : ∀ P : (ZMod p)[X][X], Vertical (p-5) ((p-5)/2) P →
      ∃ a : ZMod p, P = C (C a) * Q) :
    reflectSlope Q = Q ∧ invertSlope (p-5) Q = Q ∧ (Q.coeff 0).natDegree = p-5 := by
  obtain ⟨a,ha⟩ := hline _ (vertical_reflect hp5 hQ)
  have hra : (Q.coeff 0).comp (1-X) = C a * Q.coeff 0 := by
    rw [← reflectSlope_coeff, ha, coeff_C_mul]
  have h1 : (Q.coeff 0).eval 1 ≠ 0 := by
    intro h
    have hh := congrArg (Polynomial.eval 1) hra
    rw [eval_comp, eval_sub, eval_one, eval_X, sub_self, eval_mul, h, mul_zero] at hh
    exact h0 hh
  obtain ⟨u,hu⟩ := hline _ (vertical_invert hQ)
  have hd : (Q.coeff 0).natDegree ≤ p-5 := by simpa using hQ.2.1 0 (Nat.zero_le _)
  have hru : reflect (p-5) (Q.coeff 0) = C u * Q.coeff 0 := by
    have h := congrArg (fun P : (ZMod p)[X][X] => P.coeff 0) hu
    rw [invertSlope_coeff _ _ (Nat.zero_le _), Nat.sub_zero, pow_zero, C_1, one_mul,
      coeff_C_mul] at h
    exact h
  have hu1 : u = 1 := by
    have h := congrArg (Polynomial.eval 1) hru
    rw [reflect_value hd one_ne_zero, one_pow, inv_one, eval_mul, eval_C] at h
    exact (mul_right_cancel₀ h1 h).symm
  rw [hu1, C_1, C_1, one_mul] at hu
  rw [hu1, C_1, one_mul] at hru
  have htop : (Q.coeff 0).coeff (p-5) ≠ 0 := by
    have h := congrArg (fun P : (ZMod p)[X] => P.coeff (p-5)) hru
    rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero] at h
    rwa [← h]
  have hdeg := natDegree_eq_of_le_of_coeff_ne_zero hd htop
  have heven : Even (p-5) := by
    have hodd := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
    exact ⟨(p-5)/2, by omega⟩
  have ha1 : a = 1 := by
    have h := reflected_leading hdeg heven
    rw [hra, coeff_C_mul] at h
    apply mul_right_cancel₀ htop
    rwa [one_mul]
  rw [ha1, C_1, C_1, one_mul] at ha
  exact ⟨ha, hu, hdeg⟩

end Seki.Terminal
