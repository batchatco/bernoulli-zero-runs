import TerminalDefs
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The carry product as a truncated exponential

Everything lives in the prime field. The coefficient proof uses differentiation
only below degree p, so no characteristic-zero exponential is needed.
-/

noncomputable section
open PowerSeries Finset
namespace Seki.Terminal

variable {p : ℕ} [Fact p.Prime]

def piece (a : ZMod p) : Polynomial (ZMod p) :=
  1 - Polynomial.X * Polynomial.C a⁻¹

def packet (S : Finset (ZMod p)) : Polynomial (ZMod p) :=
  ∏ a ∈ S, piece a

def tail (a : ZMod p) : PowerSeries (ZMod p) := mk fun n => (a⁻¹)^(n+1)

def tails (S : Finset (ZMod p)) : PowerSeries (ZMod p) := ∑ a ∈ S, tail a

def epow (y : ZMod p) : PowerSeries (ZMod p) := mk fun n => y^n / (n.factorial : ZMod p)

lemma coeff_conv (A B : PowerSeries (ZMod p)) (n : ℕ) :
    coeff n (A * B) = ∑ i ∈ range (n+1), coeff i A * coeff (n-i) B := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i A * coeff j B)]

lemma jet_eq (y : ZMod p) (u : ℕ → ZMod p) (n : ℕ) :
    jet y u n = coeff n (mk u * epow y) := by
  simp only [jet, coeff_conv, epow, coeff_mk]

lemma conv_congr {n : ℕ} {A B : PowerSeries (ZMod p)}
    (h : ∀ i : ℕ, i ≤ n → coeff i A = coeff i B) (W : PowerSeries (ZMod p)) :
    coeff n (A * W) = coeff n (B * W) := by
  rw [coeff_conv, coeff_conv]
  exact sum_congr rfl (fun i hi => by rw [h i (Nat.le_of_lt_succ (mem_range.mp hi))])

lemma piece_tail (a : ZMod p) :
    (piece a : PowerSeries (ZMod p)) * tail a = C a⁻¹ := by
  rw [piece, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_X, Polynomial.coe_C, sub_mul, one_mul, mul_assoc]
  ext n
  cases n with
  | zero => rw [map_sub, tail, coeff_mk, coeff_C, coeff_zero_eq_constantCoeff]; simp
  | succ n =>
    rw [map_sub, coeff_succ_X_mul, coeff_C_mul, coeff_C, ite_eq_right (Nat.succ_ne_zero n)]
    simp only [tail, coeff_mk, pow_succ]
    ring

lemma packet_derivative (S : Finset (ZMod p)) :
    derivative (packet S : PowerSeries (ZMod p)) =
      -tails S * (packet S : PowerSeries (ZMod p)) := by
  induction S using Finset.induction_on with
  | empty => simp [packet, tails]
  | @insert a S ha ih =>
    have he : packet (insert a S) = piece a * packet S := prod_insert ha
    have ht : tails (insert a S) = tail a + tails S := sum_insert ha
    have hd : derivative (piece a : PowerSeries (ZMod p)) = -C a⁻¹ := by
      rw [piece, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
        Polynomial.coe_X, Polynomial.coe_C, map_sub, derivative_one, Derivation.leibniz,
        derivative_X, derivative_C, smul_eq_mul, smul_eq_mul]
      ring
    rw [he, ht, Polynomial.coe_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, hd]
    linear_combination (packet S : PowerSeries (ZMod p)) * piece_tail a

lemma packet_degree (S : Finset (ZMod p)) : (packet S).natDegree ≤ S.card := by
  unfold packet
  apply (Polynomial.natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _a ∈ S, 1 := by
      refine sum_le_sum fun a _ => ?_
      rw [piece]
      apply (Polynomial.natDegree_sub_le _ _).trans
      rw [Polynomial.natDegree_one]
      apply max_le (by omega)
      exact Polynomial.natDegree_mul_le.trans (by simp)
    _ = S.card := by simp

lemma packet_zero (S : Finset (ZMod p)) :
    coeff 0 (packet S : PowerSeries (ZMod p)) = 1 := by
  rw [Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero, packet, Polynomial.eval_prod]
  simp [piece]

lemma tails_coeff (x : ZMod p) (n : ℕ) : coeff n (tails (sites x)) = moment x (n+1) := by
  simp only [moment, tails, map_sum, tail, coeff_mk]

lemma epow_zero (y : ZMod p) : coeff 0 (epow y) = 1 := by
  simp [epow]

lemma epow_derivative (y : ZMod p) {n : ℕ} (hn : n+1 < p) :
    coeff n (derivative (epow y)) = coeff n (C y * epow y) := by
  have h : (↑(n+1 : ℕ) : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt (by omega) hn)
  rw [coeff_derivative, coeff_C_mul, epow, coeff_mk, coeff_mk, Nat.factorial_succ,
    Nat.cast_mul, ← Nat.cast_one (R := ZMod p), ← Nat.cast_add, pow_succ]
  rw [div_mul_eq_div_div, div_mul_eq_mul_div, div_mul_cancel₀ _ h]
  ring

lemma F_derivative {x : ZMod p} (hm : moment x 1 = -logNode x)
    (F : ℕ → ZMod p)
    (hF : ∀ n : ℕ, 1 ≤ n → n ≤ p-2 → (n : ZMod p)*F n =
      -∑ i ∈ range (n-1), moment x (i+2) * F (n-(i+2)))
    {n : ℕ} (hn : n+1 ≤ p-2) :
    coeff n (derivative (mk F)) =
      coeff n ((-tails (sites x) - C (logNode x)) * mk F) := by
  rw [coeff_derivative, coeff_mk, ← Nat.cast_one (R := ZMod p), ← Nat.cast_add,
    mul_comm, hF _ (by omega) hn, sub_mul, neg_mul, map_sub, map_neg, coeff_C_mul, coeff_mk,
    coeff_conv, sum_range_succ', tails_coeff, zero_add, hm, Nat.sub_zero, coeff_mk,
    Nat.add_sub_cancel]
  simp only [tails_coeff, coeff_mk, show ∀ i, n+1-(i+2) = n-(i+1) from fun i => by omega]
  ring


lemma epow_leibniz (y : ZMod p) (A : PowerSeries (ZMod p)) {n : ℕ} (hn : n+1 < p) :
    coeff n (derivative (A * epow y)) =
      coeff n (derivative A * epow y) + y * coeff n (A * epow y) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add,
    mul_comm A, mul_comm (epow y), conv_congr (fun _ hi => epow_derivative y (by omega)) A,
    mul_assoc, coeff_C_mul, mul_comm (epow y), add_comm]

lemma packet_jet (hp5 : 5 ≤ p) {x : ZMod p} (hm : moment x 1 = -logNode x)
    (F : ℕ → ZMod p) (hF0 : F 0 = 1)
    (hF : ∀ n : ℕ, 1 ≤ n → n ≤ p-2 → (n : ZMod p)*F n =
      -∑ i ∈ range (n-1), moment x (i+2) * F (n-(i+2)))
    {k : ℕ} (hk : k ≤ p-2) :
    coeff k (mk F * epow (logNode x)) = coeff k (packet (sites x) : PowerSeries (ZMod p)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      rw [packet_zero, coeff_conv, sum_range_one, Nat.sub_zero, epow_zero,
        coeff_mk, hF0, mul_one]
    | succ k =>
      have hn : (k : ZMod p) + 1 ≠ 0 := by
        rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add]
        exact mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      apply mul_right_cancel₀ hn
      rw [← coeff_derivative, ← coeff_derivative, packet_derivative,
        epow_leibniz _ _ (by omega),
        conv_congr (fun _ hi => F_derivative hm F hF (by omega)) (epow (logNode x)),
        mul_assoc, sub_mul, map_sub, coeff_C_mul, sub_add_cancel,
        mul_comm (-tails _), mul_comm (-tails _)]
      exact conv_congr (fun i hi => ih i (by omega) (by omega)) _

/-- The derivative of the common series supplies a solution one order below
the square interpolation system. -/
lemma jet_derivative_gap (hp5 : 5 ≤ p) {x : ZMod p}
    (hcard : (sites x).card = (p-1)/2) (hm : moment x 1 = -logNode x)
    (F : ℕ → ZMod p) (hF0 : F 0 = 1)
    (hF : ∀ n : ℕ, 1 ≤ n → n ≤ p-2 → (n : ZMod p)*F n =
      -∑ i ∈ range (n-1), moment x (i+2) * F (n-(i+2)))
    {k : ℕ} (hk : (p-1)/2 < k) (hk' : k ≤ p-3) :
    jet (logNode x) (fun i => ((i+1 : ℕ) : ZMod p) * F (i+1)) k = 0 := by
  have hd : mk (fun i => ((i+1 : ℕ) : ZMod p) * F (i+1)) = derivative (mk F) := by
    ext i
    rw [coeff_mk, coeff_derivative, coeff_mk, Nat.cast_add, Nat.cast_one, mul_comm]
  have hz (i : ℕ) (hi : (p-1)/2 < i) (hi' : i ≤ p-2) :
      coeff i (mk F * epow (logNode x)) = 0 := by
    rw [packet_jet hp5 hm F hF0 hF hi', Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      ((packet_degree _).trans_lt (hcard.symm ▸ hi))
  have h := epow_leibniz (logNode x) (mk F) (n := k) (by omega)
  rw [coeff_derivative, hz (k+1) (by omega) (by omega), hz k hk (by omega),
    mul_zero, add_zero, zero_mul] at h
  rw [jet_eq, hd]
  exact h.symm

end Seki.Terminal
