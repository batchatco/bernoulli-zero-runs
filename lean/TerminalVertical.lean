import TerminalModel

/-!
# Vertical multiplicities and the coefficient system

The inner polynomial variable is the slope, the outer one the vertical coordinate.
For a fixed slope, translating the outer variable by the node identifies its Taylor
coefficient of order `K-k` with the divided-power convolution of index `k`, up to
the nonzero factors `x(1-x)` and `(K-k)!` at the tested slopes.
-/

noncomputable section
open Polynomial Finset
namespace Seki.Terminal
variable {p K : ℕ} [Fact p.Prime]

private theorem vertical_fact_ne {j : ℕ} (hj : j < p) :
    (j.factorial : ZMod p) ≠ 0 :=
  mt (ZMod.natCast_eq_zero_iff j.factorial p).mp (Seki.not_dvd_factorial Fact.out hj)

/-- Expand a Taylor coefficient with the monomials in descending order,
discarding the terms of degree below the desired order. -/
private theorem taylor_back {P : (ZMod p)[X]} {k : ℕ} (y : ZMod p)
    (hP : P.natDegree ≤ K) (hk : k ≤ K) :
    (taylor y P).coeff (K-k) =
      ∑ i ∈ range (k+1), P.coeff (K-i) * (y^(k-i) * ((K-i).choose (K-k) : ZMod p)) := by
  conv_lhs =>
    rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hP), map_sum, finsetSum_coeff]
    simp only [taylor_mul, taylor_C, taylor_X_pow, coeff_C_mul, coeff_X_add_C_pow]
    rw [← Finset.sum_range_reflect, Nat.succ_sub_one]
  calc
    _ = ∑ i ∈ range (k+1),
        P.coeff (K-i) * (y^(K-i-(K-k)) * ((K-i).choose (K-k) : ZMod p)) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk)) ?_
      intro i hi hn
      rw [mem_range] at hi hn
      rw [Nat.choose_eq_zero_of_lt (show K-i < K-k by omega),
        Nat.cast_zero, mul_zero, mul_zero]
    _ = _ := by
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [show K-i-(K-k) = k-i by omega]

theorem jet_profile (hKp : K < p) {k : ℕ} (hk : k ≤ K) {Q : (ZMod p)[X][X]}
    (hQ : Q.natDegree ≤ K) (x y : ZMod p) :
    jet y (fun i => profile K Q i x) k =
      x*(1-x) * (Nat.factorial (K-k) : ZMod p) *
        (taylor y (Q.map (evalRingHom x))).coeff (K-k) := by
  rw [jet, taylor_back y (natDegree_map_le.trans hQ) hk, Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have hni := vertical_fact_ne (p := p) (show k-i < p by omega)
  have hc := Nat.choose_mul_factorial_mul_factorial (show K-k ≤ K-i by omega)
  rw [show K-i-(K-k) = k-i by omega] at hc
  rw [profile, coeff_map, ← hc, Nat.cast_mul, Nat.cast_mul, ← mul_div_assoc, div_eq_iff hni]
  change _ = _ * ((Q.coeff (K-i)).eval x * _) * _
  ring

private theorem profile_first {Q : (ZMod p)[X][X]} (hK : 2 ≤ K)
    (hQ : Q.natDegree ≤ K-2) {i : ℕ} (hi : i < 2) (x : ZMod p) :
    profile K Q i x = 0 := by
  rw [profile, coeff_eq_zero_of_natDegree_lt (show Q.natDegree < K-i by omega),
    eval_zero, mul_zero]

private theorem profile_low {Q : (ZMod p)[X][X]} (hK : 2 ≤ K)
    (hQ : Q.natDegree ≤ K-2)
    (hd : ∀ j : ℕ, j ≤ K-2 → (Q.coeff j).natDegree ≤ K-2-j)
    {i : ℕ} (hi : i ≤ K) : Low i (profile K Q i) := by
  by_cases h : i < 2
  · exact ⟨0, by simp, fun x => by rw [eval_zero, profile_first hK hQ h]⟩
  refine ⟨X*(1-X)*C (Nat.factorial (K-i) : ZMod p)*(Q.coeff (K-i)), ?_, ?_⟩
  · have h1 : (1-X : (ZMod p)[X]).natDegree ≤ 1 :=
      (natDegree_sub_le ..).trans (by simp)
    have h2 : (X*(1-X) : (ZMod p)[X]).natDegree ≤ 2 :=
      natDegree_mul_le.trans (by rw [natDegree_X]; omega)
    have h3 : (X*(1-X)*C (Nat.factorial (K-i) : ZMod p)).natDegree ≤ 2 :=
      natDegree_mul_le.trans (by rw [natDegree_C]; omega)
    have h4 := hd (K-i) (by omega)
    exact natDegree_mul_le.trans (by omega)
  · intro x
    rw [eval_mul, eval_mul, eval_C, eval_mul, eval_sub, eval_X, eval_one, profile]

private theorem profile_dvd_iff {Q : (ZMod p)[X][X]} (hKp : K < p)
    (hQ : Q.natDegree ≤ K) {x : ZMod p} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    (X - C (logNode x))^(K-(p-1)/2) ∣ Q.map (evalRingHom x) ↔
      ∀ k : ℕ, (p-1)/2 < k → k ≤ K →
        jet (logNode x) (fun i => profile K Q i x) k = 0 := by
  rw [X_sub_C_pow_dvd_iff, ← taylor_apply, X_pow_dvd_iff]
  constructor
  · intro hd k hk hk'
    rw [jet_profile hKp hk' hQ x (logNode x), hd _ (by omega), mul_zero]
  · intro hj j hj'
    have h := hj (K-j) (by omega) (by omega)
    rw [jet_profile hKp (Nat.sub_le K j) hQ x (logNode x),
      show K-(K-j)=j by omega] at h
    have hn := mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1.symm))
      (vertical_fact_ne (p := p) (show j < p by omega))
    exact (mul_eq_zero.mp h).resolve_left hn

/-- The bivariate interpolation conditions are equivalent to the degree constraints
and the coefficient system on the associated divided-power profile. -/
theorem vertical_iff (hp5 : 5 ≤ p) (hK : (p-1)/2 ≤ K) (hKp : K ≤ p-2)
    (Q : (ZMod p)[X][X]) :
    Vertical (K-2) (K-(p-1)/2) Q ↔
      Q.natDegree ≤ K-2 ∧ (∀ j : ℕ, j ≤ K-2 → (Q.coeff j).natDegree ≤ K-2-j) ∧
        System K (profile K Q) := by
  have hK2 : 2 ≤ K := by omega
  have hlt : K < p := by omega
  constructor
  · rintro ⟨hQ, hd, hv⟩
    refine ⟨hQ, hd, fun _ hi => profile_low hK2 hQ hd hi, ?_,
      profile_first hK2 hQ (by decide), profile_first hK2 hQ (by decide), ?_⟩
    · intro i _
      simp [profile]
    · intro x h0 h1
      exact (profile_dvd_iff hlt (hQ.trans (Nat.sub_le ..)) h0 h1).mp (hv x h0 h1)
  · rintro ⟨hQ, hd, _, _, _, _, hj⟩
    refine ⟨hQ, hd, fun x h0 h1 => ?_⟩
    exact (profile_dvd_iff hlt (hQ.trans (Nat.sub_le ..)) h0 h1).mpr (hj x h0 h1)

end Seki.Terminal
