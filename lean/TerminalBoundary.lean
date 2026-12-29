import TerminalSeries
import TerminalModel

/-!
# The boundary of the differentiated witness

Pair with `x^(p-2)` to read the linear coefficient of the polynomial
representative in the slope. Every product of two positive terms vanishes
to order at least two at the origin. The last term alone gives the
Bernoulli residue.
-/

namespace Seki.Terminal
noncomputable section
open Polynomial Finset

variable {p : ℕ} [Fact p.Prime]

private lemma boundary_choose (hp5 : 5 ≤ p) {k : ℕ} (hk : k < p) :
    ((p-1).choose k : ZMod p) = (-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := congrArg (Nat.cast (R := ZMod p)) (Nat.choose_succ_right_eq (p-1) k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ p-1),
      Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, Nat.cast_one,
      ih (by omega)] at he
    apply mul_right_cancel₀ (tm_cast (p := p) (n := k+1) (by omega) hk)
    rw [he, Nat.cast_add_one, pow_succ]
    ring

private lemma moment_linear (hp5 : 5 ≤ p) {i : ℕ} (hi : 2 ≤ i) (hip : i ≤ p-2) :
    ∑ x : ZMod p, moment x i * x^(p-2) = -bernoulliMod p (p-i) := by
  have ht := tm_pair_moment_full hp5 (d := p-2) (by omega) (by omega) hip
  rw [sum_eq_single_of_mem (i-2) (mem_range.mpr (by omega)), ite_eq_left (by omega),
    Grid.bernPolyMod_coeff, ite_eq_left (by omega), show p-2+1-(i-2+1) = p-i by omega,
    show p-2+1 = p-1 by omega, show i-2+1 = i-1 by omega,
    Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, Nat.cast_one, zero_sub, neg_one_mul,
    boundary_choose hp5 (by omega)] at ht
  · by_cases h : i%2 = 0
    · rw [odd_index_zero hp5 hip h, zero_mul] at ht
      rw [odd_index_zero hp5 hip h, neg_zero]
      exact neg_eq_zero.mp ht
    · rw [Even.neg_one_pow (Nat.even_iff.mpr (show (i-1)%2 = 0 by omega)), mul_one] at ht
      exact neg_eq_iff_eq_neg.mp ht
  · intro k hk hne
    rw [mem_range] at hk
    rw [ite_eq_right (by omega)]

private lemma product_linear {i j : ℕ} (hp5 : 5 ≤ p) (hij : i+j < p)
    {f g : ZMod p → ZMod p} (hf : Low i f) (hg : Low j g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    ∑ x : ZMod p, f x * g x * x^(p-2) = 0 := by
  obtain ⟨M,hM,he⟩ := hf
  obtain ⟨N,hN,he'⟩ := hg
  have hMN : (M*N).natDegree < p := natDegree_mul_le.trans_lt (by omega)
  have hh := tm_pair_poly hp5 (d := p-2) (by omega) hMN
  simp only [eval_mul, he, he', show p-1-(p-2) = 1 by omega,
    mul_coeff_one, coeff_zero_eq_eval_zero, hf0, hg0, mul_zero, zero_mul,
    add_zero, neg_zero] at hh
  exact hh

private lemma witness_linear (hp5 : 5 ≤ p) {i : ℕ} (hi : 2 ≤ i) (hip : i ≤ p-3) :
    ∑ x : ZMod p, witness i x * x^(p-2) = bernoulliMod p (p-(i+1)) := by
  simp only [witness_sum i hip hp5, neg_mul, sum_mul, sum_neg_distrib]
  rw [sum_comm, sum_eq_single_of_mem (i-1) (mem_range.mpr (by omega))]
  · simp only [show i-1+2=i+1 by omega, Nat.sub_self, F_zero, mul_one,
      moment_linear hp5 (show 2 ≤ i+1 by omega) (by omega : i+1 ≤ p-2), neg_neg]
  · intro k hk hne
    rw [mem_range] at hk
    apply product_linear hp5 _ (moment_low hp5 (i := k+2) (by omega) (by omega))
      (F_low hp5 (i+1-(k+2)) (by omega)) (moment_at_zero _)
    · rw [F_eq, ite_eq_right (by omega)]
      simp [moment_at_zero]
    · omega

/-- At slope zero, each divided-power coefficient is the negative
of the corresponding Bernoulli number, including the constant term. -/
lemma boundary_zero (hp5 : 5 ≤ p) {Q : (ZMod p)[X][X]} (hQ : Vertical (p-5) ((p-5)/2) Q)
    (hprof : ∀ i : ℕ, i ≤ p-3 → ∀ x, profile (p-3) Q i x = witness i x)
    (j : ℕ) (hj : j ≤ p-5) :
    (Q.coeff j).eval 0 = -(bernoulliMod p (j+2)) / (j.factorial : ZMod p) := by
  let i := p-3-j
  let P := X * ((1-X) * C (j.factorial : ZMod p) * Q.coeff j)
  have hij : p-3-i = j := by dsimp [i]; omega
  have hi : 2 ≤ i := by dsimp [i]; omega
  have hip : i ≤ p-3 := Nat.sub_le _ _
  have he (x : ZMod p) : P.eval x = witness i x := by
    rw [← hprof i hip, profile, hij]
    simp only [P, eval_mul, eval_X, eval_sub, eval_one, eval_C]
    ring
  have hP : P.natDegree < p := by
    have hl : (1-X : (ZMod p)[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    have hm : ((1-X)*C (j.factorial : ZMod p)).natDegree ≤ 1 :=
      natDegree_mul_le.trans (by rw [natDegree_C]; omega)
    have hq := hQ.2.1 j hj
    have ht := natDegree_mul_le (p := (1-X)*C (j.factorial : ZMod p)) (q := Q.coeff j)
    exact natDegree_mul_le.trans_lt (by rw [natDegree_X]; omega)
  have hs := tm_pair_poly hp5 (d := p-2) (by omega) hP
  simp_rw [he] at hs
  rw [witness_linear hp5 hi hip, show p-(i+1) = j+2 by dsimp [i]; omega,
    show p-1-(p-2) = 1 by omega] at hs
  have hc : P.coeff 1 = (j.factorial : ZMod p) * (Q.coeff j).eval 0 := by
    rw [show P = X * ((1-X) * C (j.factorial : ZMod p) * Q.coeff j) from rfl,
      coeff_X_mul _ 0, coeff_zero_eq_eval_zero]
    simp
  have hjf : (j.factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact not_dvd_factorial Fact.out (by omega)
  rw [hc] at hs
  rw [eq_div_iff hjf, hs, neg_neg, mul_comm]

lemma origin_ne (hp5 : 5 ≤ p) {Q : (ZMod p)[X][X]} (hQ : Vertical (p-5) ((p-5)/2) Q)
    (hprof : ∀ i : ℕ, i ≤ p-3 → ∀ x, profile (p-3) Q i x = witness i x) :
    (Q.coeff 0).eval 0 ≠ 0 := by
  rw [boundary_zero hp5 hQ hprof 0 (Nat.zero_le _), Nat.factorial_zero, Nat.cast_one,
    div_one, neg_ne_zero]
  exact bernoulliMod_two_ne_zero hp5

end
end Seki.Terminal
