import BernoulliHankel
import Mathlib.NumberTheory.BernoulliPolynomials

/-!
# A seed for the Bernoulli grid

We reduce the Bernoulli polynomial of degree `p-2` coefficient by coefficient.
Its ordinary difference equation over the prime field gives reflection and
duplication by induction on representatives.  Only the original Bernoulli
denominators and the unit 2 are involved.
-/

namespace Seki.Grid
noncomputable section

open Polynomial Finset

variable {p : ℕ} [Fact p.Prime]

def bernPolyMod (p n : ℕ) : (ZMod p)[X] :=
  ∑ i ∈ range (n + 1), monomial i (bernoulliMod p (n - i) * (n.choose i : ZMod p))

lemma bernPolyMod_coeff (p n i : ℕ) :
    (bernPolyMod p n).coeff i =
      if i ≤ n then bernoulliMod p (n - i) * (n.choose i : ZMod p) else 0 := by
  simp [bernPolyMod, finsetSum_coeff, coeff_monomial]

lemma bernPolyMod_degree (n : ℕ) : (bernPolyMod p n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    simp [bernPolyMod_coeff, not_le.mpr hi]
  · simp [bernPolyMod_coeff, bernoulliMod_zero]

private lemma cast_den (p : ℕ) [Fact p.Prime] (a : ℕ) : ¬ p ∣ (a : ℚ).den := by
  simp [(Fact.out : p.Prime).not_dvd_one]

private lemma bernPolyMod_eval (hp5 : 5 ≤ p) {n : ℕ} (hn : n ≤ p - 2) (a : ℕ) :
    (¬ p ∣ ((Polynomial.bernoulli n).eval (a : ℚ)).den) ∧
    ratToZMod p ((Polynomial.bernoulli n).eval (a : ℚ)) =
      (bernPolyMod p n).eval (a : ZMod p) := by
  rw [Polynomial.bernoulli_def, bernPolyMod, eval_finsetSum, eval_finsetSum]
  simp only [eval_monomial, ← Nat.cast_pow]
  have hd (i : ℕ) := bernoulli_den_not_dvd hp5 (show n - i ≤ p - 2 by omega)
  have hw (i : ℕ) := not_dvd_mul_den (hd i) (cast_den p (n.choose i))
  have hs (i : ℕ) := not_dvd_mul_den (hw i) (cast_den p (a^i))
  refine ⟨not_dvd_sum_den _ _ (fun i _ => hs i), ?_⟩
  rw [ratToZMod_sum _ _ (fun i _ => hs i)]
  refine sum_congr rfl fun i _ => ?_
  rw [ratToZMod_mul (hw i) (cast_den p (a^i)),
    ratToZMod_mul (hd i) (cast_den p (n.choose i)),
    ratToZMod_natCast, ratToZMod_natCast]
  rfl

lemma bernPolyMod_step (hp5 : 5 ≤ p) {n : ℕ} (hn : n ≤ p - 2) (x : ZMod p) :
    (bernPolyMod p n).eval (x + 1) =
      (bernPolyMod p n).eval x + (n : ZMod p) * x^(n-1) := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, (a : ZMod p) = x := ⟨x.val, ZMod.natCast_zmod_val x⟩
  rw [← Nat.cast_add_one, ← (bernPolyMod_eval hp5 hn (a+1)).2, ← (bernPolyMod_eval hp5 hn a).2,
    Nat.cast_add_one, add_comm (a : ℚ), Polynomial.bernoulli_eval_one_add,
    ← Nat.cast_pow, ratToZMod_add (bernPolyMod_eval hp5 hn a).1
      (not_dvd_mul_den (cast_den p n) (cast_den p (a^(n-1)))),
    ratToZMod_mul (cast_den p n) (cast_den p (a^(n-1))),
    ratToZMod_natCast, ratToZMod_natCast, Nat.cast_pow]

private lemma step_induction {pred : ZMod p → Prop} (h0 : pred 0)
    (hs : ∀ x : ZMod p, pred x → pred (x+1)) (x : ZMod p) : pred x := by
  rw [← ZMod.natCast_zmod_val x]
  generalize x.val = a
  induction a with
  | zero => simpa using h0
  | succ i hi => simpa using hs i hi

private lemma bern_midpoint {B : (ZMod p)[X]} {m : ℕ} {c : ZMod p}
    (h2 : (2 : ZMod p) ≠ 0) (heven : Even m) (hm : m ≠ 0)
    (hB0 : B.eval 0 = 0)
    (hstep : ∀ x : ZMod p, B.eval (x+1) = B.eval x + c * x^m) :
    B.eval (2 : ZMod p)⁻¹ = 0 := by
  have hreflect (x : ZMod p) : B.eval (1-x) + B.eval x = 0 := by
    induction x using step_induction with
    | h0 =>
      simpa [hB0, zero_pow hm] using hstep 0
    | hs x ih =>
      rw [show 1 - (x+1) = -x by ring, hstep]
      rw [show 1-x = -x+1 by ring, hstep, heven.neg_pow] at ih
      linear_combination ih
  have h := hreflect 2⁻¹
  rw [show (1 : ZMod p) - 2⁻¹ = 2⁻¹ by field_simp; ring, ← two_mul] at h
  exact (mul_eq_zero.mp h).resolve_left h2

private lemma low_degree_ext {P Q : (ZMod p)[X]}
    (hP : P.natDegree < p) (hQ : Q.natDegree < p)
    (h : ∀ x : ZMod p, P.eval x = Q.eval x) : P = Q :=
  eq_of_natDegree_lt_card_of_eval_eq P Q Function.injective_id h
    (by rw [ZMod.card]; exact max_lt hP hQ)

private lemma bern_rescale {B : (ZMod p)[X]} {m : ℕ} {c : ZMod p}
    (h2 : (2 : ZMod p) ≠ 0) (hB : B.natDegree < p) (hm : m < p)
    (hB0 : B.eval 0 = 0) (hmid : B.eval (2 : ZMod p)⁻¹ = 0)
    (hstep : ∀ x : ZMod p, B.eval (x+1) = B.eval x + c * x^m) :
    let P := B.comp (C (2⁻¹) * X)
    P.natDegree = B.natDegree ∧
    P.comp (X + C 2) - P = C (c * (2⁻¹)^m) * X^m ∧
    P.comp (X + C 1) + P = C ((2⁻¹)^m) * B := by
  intro P
  have hdeg : P.natDegree = B.natDegree := by
    rw [show P = B.comp (C (2⁻¹) * X) from rfl, natDegree_comp,
      natDegree_C_mul_X _ (inv_ne_zero h2), mul_one]
  have hs (x : ZMod p) : P.eval (x+2) = P.eval x + c * (2⁻¹)^m * x^m := by
    simp only [P, eval_comp, eval_mul, eval_C, eval_X]
    rw [mul_add, inv_mul_cancel₀ h2, hstep, mul_pow, mul_assoc]
  have hdeg' (d : ZMod p) : (P.comp (X + C d)).natDegree = B.natDegree := by
    rw [natDegree_comp, hdeg, natDegree_X_add_C, mul_one]
  refine ⟨hdeg, ?_, ?_⟩
  · apply low_degree_ext
    · exact lt_of_le_of_lt (natDegree_sub_le _ _) (by simp only [hdeg', hdeg, max_self]; exact hB)
    · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rwa [natDegree_X_pow])
    · intro x
      rw [eval_sub, eval_comp, eval_add, eval_X, eval_C, hs, eval_mul,
        eval_C, eval_pow, eval_X, add_sub_cancel_left]
  · apply low_degree_ext
    · exact lt_of_le_of_lt (natDegree_add_le _ _) (by simp only [hdeg', hdeg, max_self]; exact hB)
    · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) hB
    · intro x
      rw [eval_add, eval_comp, eval_add, eval_X, eval_C, eval_mul, eval_C]
      induction x using step_induction with
      | h0 => simp [P, eval_comp, hmid, hB0]
      | hs x ih =>
        rw [show x+1+1 = x+2 by ring, hs, hstep]
        linear_combination ih

private lemma translate_dvd {P : (ZMod p)[X]} {m : ℕ} {d : ZMod p}
    (h : X^m ∣ P.comp (X + C d)) : (X - C d)^m ∣ P := by
  obtain ⟨Q,hQ⟩ := h
  refine ⟨Q.comp (X - C d), ?_⟩
  have heq := congrArg (fun F : (ZMod p)[X] => F.comp (X - C d)) hQ
  simpa only [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X, mul_comp, pow_comp]
    using heq

private lemma bernPolyMod_gap {b : ℕ} (hp5 : 5 ≤ p) (hbp : 2*b+1 ≤ p-2)
    (hz : ∀ k : ℕ, Odd k → 3 ≤ k → k < 2*b+1 → bernoulliMod p (p-k) = 0) :
    X^(2*b-1) ∣ bernPolyMod p (p-2) := by
  have hpodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rw [X_pow_dvd_iff]
  intro i hi
  rw [bernPolyMod_coeff, ite_eq_left (by omega)]
  suffices h : bernoulliMod p (p-2-i) = 0 by rw [h, zero_mul]
  rcases Nat.even_or_odd i with ⟨k,hk⟩ | ⟨k,hk⟩
  · apply bernoulliMod_eq_zero_of_odd
    · obtain ⟨j,hj⟩ := hpodd
      exact ⟨j-1-k, by omega⟩
    · omega
  · rw [Nat.sub_sub]
    exact hz (2+i) ⟨k+1, by omega⟩ (by omega) (by omega)

/-- The scaled Bernoulli polynomial has three initial high-order roots.
The shift identity will propagate these roots across the entire grid. -/
theorem bernoulli_seed {p b : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hb : 1 ≤ b)
    (hbp : 2*b+1 ≤ p-2)
    (hz : ∀ k : ℕ, Odd k → 3 ≤ k → k < 2*b+1 → bernoulliMod p (p-k) = 0) :
    ∃ P : (ZMod p)[X], P.natDegree = p - 2 ∧
      (∃ c : ZMod p, P.comp (X + C 2) - P = C c * X^(p-3)) ∧
      ∀ j : ℕ, j ≤ 2 → (X - C (j : ZMod p))^(2*b-1) ∣ P := by
  let B := bernPolyMod p (p-2)
  let P := B.comp (C 2⁻¹ * X)
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h
  have heven : Even (p-3) := by
    obtain ⟨j,hj⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    exact ⟨j-1, by omega⟩
  have hd : B.natDegree = p-2 := bernPolyMod_degree _
  have hgap : X^(2*b-1) ∣ B := bernPolyMod_gap hp5 hbp hz
  have hB0 : B.eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero]
    exact X_pow_dvd_iff.mp hgap 0 (by omega)
  have hstep (x : ZMod p) :
      B.eval (x+1) = B.eval x + ((p-2 : ℕ) : ZMod p) * x^(p-3) := by
    simpa only [Nat.sub_sub] using bernPolyMod_step hp5 (le_refl (p-2)) x
  have hmid := bern_midpoint h2 heven (by omega) hB0 hstep
  obtain ⟨hdeg,htwo,hone⟩ := bern_rescale h2 (show B.natDegree < p by omega)
    (by omega) hB0 hmid hstep
  have hP : X^(2*b-1) ∣ P := by
    obtain ⟨R,hR⟩ := hgap
    dsimp only [P]
    rw [hR, mul_comp, pow_comp, X_comp, mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  refine ⟨P, hdeg.trans hd, ⟨_,htwo⟩, ?_⟩
  intro j hj
  interval_cases j
  · simpa using hP
  · rw [Nat.cast_one]
    apply translate_dvd
    rw [eq_sub_of_add_eq hone]
    exact dvd_sub (dvd_mul_of_dvd_right hgap _) hP
  · rw [Nat.cast_ofNat]
    apply translate_dvd
    rw [sub_eq_iff_eq_add.mp htwo]
    exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _) hP

end
end Seki.Grid
