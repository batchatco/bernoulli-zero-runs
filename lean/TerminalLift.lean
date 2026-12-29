import TerminalVertical

/-! Reconstruct an actual bivariate polynomial from its profile and detect
its Y-degree using the first nonzero coordinate. -/

noncomputable section
open Polynomial Finset
namespace Seki.Terminal
variable {p K : ℕ} [Fact p.Prime]

private lemma fact_ne {j : ℕ} (hj : j < p) : (j.factorial : ZMod p) ≠ 0 :=
  mt (ZMod.natCast_eq_zero_iff j.factorial p).mp (Seki.not_dvd_factorial Fact.out hj)

private lemma lift_row {D j : ℕ} {f : ZMod p → ZMod p} (hD : 2 ≤ D) (hj : j < p)
    (hl : Low D f) (h0 : f 0 = 0) (h1 : f 1 = 0) :
    ∃ A : (ZMod p)[X], A.natDegree ≤ D-2 ∧
      ∀ x, x*(1-x) * (j.factorial : ZMod p) * A.eval x = f x := by
  obtain ⟨P,hP,he⟩ := hl
  have hx : X ∣ P := X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero,he,h0])
  obtain ⟨S,rfl⟩ := hx
  have hs : S.eval 1 = 0 := by
    have ht := he 1
    rwa [eval_mul, eval_X, one_mul, h1] at ht
  obtain ⟨T,rfl⟩ := dvd_iff_isRoot.mpr (show S.IsRoot 1 from hs)
  have ht : T.natDegree ≤ D-2 := by
    by_cases h : T = 0
    · simp [h]
    rw [natDegree_X_mul (mul_ne_zero (X_sub_C_ne_zero _) h),
      natDegree_mul (X_sub_C_ne_zero _) h, natDegree_X_sub_C] at hP
    omega
  refine ⟨C (-(j.factorial : ZMod p)⁻¹) * T,(natDegree_C_mul_le ..).trans ht,?_⟩
  intro x
  rw [← he]
  simp only [eval_mul,eval_sub,eval_X,eval_C]
  have h := fact_ne (p := p) hj
  field_simp
  ring

private lemma row_zero {P : (ZMod p)[X]} {j : ℕ} (hj : j < p)
    (hd : P.natDegree + 2 < p)
    (hz : ∀ x, x*(1-x)*(j.factorial : ZMod p)*P.eval x = 0) : P = 0 := by
  by_contra hn
  have hne := mul_ne_zero X_ne_zero (mul_ne_zero (X_sub_C_ne_zero 1) hn)
  apply hne
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Function.injective_id) _ _
  · intro x
    have he := hz x
    simp only [id_eq, eval_mul, eval_sub, eval_X, eval_C]
    apply mul_left_cancel₀ (fact_ne (p := p) hj)
    rw [mul_zero]
    linear_combination -he
  · rw [ZMod.card, natDegree_X_mul (mul_ne_zero (X_sub_C_ne_zero _) hn),
      natDegree_mul (X_sub_C_ne_zero _) hn, natDegree_X_sub_C]
    omega

lemma transport_system {u v : ℕ → ZMod p → ZMod p} (hu : System K u)
    (hk : 2 ≤ K) (he : ∀ i : ℕ, i ≤ K → ∀ x, v i x = u i x) : System K v := by
  obtain ⟨hl,hep,h0,h1,hj⟩ := hu
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun x => ?_,fun x => ?_,?_⟩
  · rw [funext (he i hi)]
    exact hl i hi
  · rw [funext (he i hi)]
    exact hep i hi
  · rw [he 0 (by omega), h0]
  · rw [he 1 (by omega), h1]
  · intro x hx hx' k hk' hkl
    rw [← hj x hx hx' k hk' hkl]
    apply sum_congr rfl
    intro i hi
    dsimp only
    rw [he i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hkl)]

theorem polynomial_of_system (hp5 : 5 ≤ p) (hK : (p-1)/2 ≤ K) (hKp : K ≤ p-2)
    {u : ℕ → ZMod p → ZMod p} (hu : System K u) :
    ∃ Q : (ZMod p)[X][X], Vertical (K-2) (K-(p-1)/2) Q ∧
      ∀ i : ℕ, i ≤ K → ∀ x, profile K Q i x = u i x := by
  classical
  have H (j : ℕ) (hj : j ≤ K-2) :
      ∃ A : (ZMod p)[X], A.natDegree ≤ K-2-j ∧
        ∀ x, x*(1-x) * (j.factorial : ZMod p) * A.eval x = u (K-j) x := by
    rw [show K-2-j = K-j-2 by omega]
    exact lift_row (by omega) (by omega) (hu.1 _ (Nat.sub_le ..))
      (hu.2.1 _ (Nat.sub_le ..)).1 (hu.2.1 _ (Nat.sub_le ..)).2
  choose! A ha he using H
  let Q := ∑ j ∈ range (K-2+1), C (A j) * X^j
  have hc (j : ℕ) : Q.coeff j = if j ≤ K-2 then A j else 0 := by
    simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range,
      Nat.lt_succ_iff]
  have hD : Q.natDegree ≤ K-2 := natDegree_le_iff_coeff_eq_zero.mpr
    fun j hj => by rw [hc, ite_eq_right (by omega)]
  have hE (i : ℕ) (hi : i ≤ K) (x : ZMod p) : profile K Q i x = u i x := by
    rw [profile,hc]
    split_ifs with h
    · rw [he _ h, Nat.sub_sub_self hi]
    · rw [eval_zero, mul_zero]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact (hu.2.2.1 x).symm
      · exact (hu.2.2.2.1 x).symm
  refine ⟨Q,(vertical_iff hp5 hK hKp Q).mpr ⟨hD,?_,transport_system hu (by omega) hE⟩,hE⟩
  intro j hj
  rw [hc,ite_eq_left hj]
  exact ha j hj

lemma coeff_detect {Q : (ZMod p)[X][X]} (hK : 2 ≤ K) (hKp : K ≤ p-2)
    (hd : ∀ j : ℕ, j ≤ K-2 → (Q.coeff j).natDegree ≤ K-2-j) {j : ℕ} (hj : j ≤ K-2)
    (hz : ∀ x, profile K Q (K-j) x = 0) : Q.coeff j = 0 := by
  simp only [profile, Nat.sub_sub_self (show j ≤ K by omega)] at hz
  exact row_zero (by omega) (by have := hd j hj; omega) hz

theorem profile_proportional {Q P : (ZMod p)[X][X]} (hK : 2 ≤ K) (hKp : K ≤ p-2)
    {h : ℕ} (hP : Vertical (K-2) h P) (hQ : Vertical (K-2) h Q) {a : ZMod p}
    (he : ∀ i : ℕ, i ≤ K → ∀ x, profile K P i x = a * profile K Q i x) :
    P = C (C a) * Q := by
  ext j : 1
  rw [coeff_C_mul]
  by_cases hj : j ≤ K-2
  · apply sub_eq_zero.mp
    have hdeg := (natDegree_sub_le _ _).trans
      (max_le (hP.2.1 j hj) ((natDegree_C_mul_le a _).trans (hQ.2.1 j hj)))
    apply row_zero (j := j) (by omega) (by omega)
    intro x
    have hh := he (K-j) (Nat.sub_le ..) x
    rw [profile,profile,Nat.sub_sub_self (show j ≤ K by omega)] at hh
    rw [eval_sub,eval_mul,eval_C]
    linear_combination hh
  · rw [coeff_eq_zero_of_natDegree_lt (hP.1.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (hQ.1.trans_lt (by omega)), mul_zero]

theorem profile_degree {Q : (ZMod p)[X][X]} {h t : ℕ} (hK : 2 ≤ K) (hKp : K ≤ p-2)
    (hQ : Vertical (K-2) h Q) (ht : t ≤ K)
    (hz : ∀ i : ℕ, i < t → ∀ x, profile K Q i x = 0)
    (hne : ∃ x, profile K Q t x ≠ 0) :
    Q ≠ 0 ∧ Q.natDegree = K-t := by
  obtain ⟨x,hx⟩ := hne
  have hc : Q.coeff (K-t) ≠ 0 := by
    intro h
    rw [profile,h,eval_zero,mul_zero] at hx
    exact hx rfl
  refine ⟨fun he => hc (by simp [he]),natDegree_eq_of_le_of_coeff_ne_zero ?_ hc⟩
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  by_cases hj' : j ≤ K-2
  · exact coeff_detect hK hKp hQ.2.1 hj' (hz _ (by omega))
  · exact coeff_eq_zero_of_natDegree_lt (hQ.1.trans_lt (by omega))

end Seki.Terminal
