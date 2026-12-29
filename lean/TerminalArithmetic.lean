import TerminalDefs
import BernoulliSeed
import Mathlib.LinearAlgebra.Lagrange

/-!
# Power sums and the degree of the slope moments

Pairing with the powers of a slope turns each carry condition into a
single interval sum. The Bernoulli polynomial power sum formula
evaluates this interval after its constant term is removed.
-/

namespace Seki.Terminal
noncomputable section
open Polynomial Finset

variable {p : ℕ} [Fact p.Prime]

lemma tm_cast {n : ℕ} (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 :=
  fun h => (Nat.not_le.mpr hnp) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp h))

private lemma tm_small_power {n : ℕ} (hn : n < p-1) :
    ∑ x : ZMod p, x^n = 0 :=
  FiniteField.sum_pow_lt_card_sub_one _ _ (by rwa [ZMod.card])

lemma tm_power (_hp5 : 5 ≤ p) {n : ℕ} (hn : n < 2*(p-1)) :
    ∑ x : ZMod p, x^n = if n = p-1 then -1 else 0 := by
  rcases lt_trichotomy n (p-1) with h | rfl | h
  · rw [ite_eq_right h.ne, tm_small_power h]
  · simp only [ite_true, ZMod.pow_card_sub_one]
    have he (x : ZMod p) : (if x ≠ 0 then (1 : ZMod p) else 0) =
        1 - if x = 0 then 1 else 0 := by split_ifs <;> simp_all
    simp [he, sum_sub_distrib, ZMod.card]
  · rw [ite_eq_right h.ne']
    have he (x : ZMod p) : x^n = x^(n-(p-1)) := by
      by_cases hx : x = 0
      · rw [hx, zero_pow (by omega), zero_pow (by omega)]
      · conv_lhs => rw [← Nat.sub_add_cancel h.le, pow_add, ZMod.pow_card_sub_one_eq_one hx, mul_one]
    simp_rw [he]
    exact tm_small_power (by omega)

private lemma tm_mixed (hp5 : 5 ≤ p) {N k : ℕ} (hN : 1 ≤ N)
    (hNp : N < 2*(p-1)) (hk : k ≤ N) :
    ∑ a : ZMod p, (a⁻¹)^N * a^k =
      if N = k ∨ N = p-1+k then -1 else 0 := by
  rcases eq_or_lt_of_le hk with rfl | h
  · have he (a : ZMod p) : (a⁻¹)^k * a^k = a^(p-1) := by
      rw [← mul_pow, ZMod.pow_card_sub_one]
      by_cases ha : a = 0
      · simp [ha, zero_pow (show k ≠ 0 by omega)]
      · simp [ha]
    simp_rw [he]
    rw [tm_power hp5 (by omega)]
    simp
  · have he (a : ZMod p) : (a⁻¹)^N * a^k = (a⁻¹)^(N-k) := by
      by_cases ha : a = 0
      · simp [ha, zero_pow (show N ≠ 0 by omega), zero_pow (show N-k ≠ 0 by omega)]
      · conv_lhs => rw [← Nat.sub_add_cancel h.le, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ ha,
          one_pow, mul_one]
    simp_rw [he]
    rw [Fintype.sum_equiv (Equiv.inv (ZMod p)) (fun a => a⁻¹^(N-k)) (fun a => a^(N-k)) (fun _ => rfl),
      tm_power hp5 (by omega)]
    congr 1
    exact propext (by omega)

/-- Low powers detect the top coefficients of any polynomial representative
of degree strictly less than the field size. -/
lemma tm_pair_poly (hp5 : 5 ≤ p) {d : ℕ} (hd : d ≤ p-2)
    {P : (ZMod p)[X]} (hP : P.natDegree < p) :
    ∑ x : ZMod p, P.eval x * x^d = -P.coeff (p-1-d) := by
  simp_rw [eval_eq_sum_range' hP, Finset.sum_mul, mul_assoc, ← pow_add]
  rw [Finset.sum_comm, Finset.sum_eq_single (p-1-d)]
  · rw [← Finset.mul_sum, tm_power hp5 (by omega), ite_eq_left (by omega), mul_neg_one]
  · intro k hk hk'
    rw [mem_range] at hk
    rw [← Finset.mul_sum, tm_power hp5 (by omega), ite_eq_right (by omega), mul_zero]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

lemma tm_low_of_vanishing (hp5 : 5 ≤ p) {f : ZMod p → ZMod p} {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ d : ℕ, d < p-1-n → ∑ x : ZMod p, f x * x^d = 0) : Low n f := by
  let P := Lagrange.interpolate univ id f
  have he (x : ZMod p) : P.eval x = f x :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (mem_univ x)
  have hd : P.natDegree ≤ p-1 := by
    apply natDegree_le_of_degree_le
    simpa only [card_univ, ZMod.card] using
      Lagrange.degree_interpolate_le (s := univ) f (Set.injOn_id _)
  refine ⟨P, natDegree_le_iff_coeff_eq_zero.mpr ?_, he⟩
  intro k hk
  by_cases hkp : k ≤ p-1
  · have ht := tm_pair_poly hp5 (d := p-1-k) (by omega) (P := P) (by omega)
    simp_rw [he] at ht
    rw [h _ (by omega), show p-1-(p-1-k) = k by omega] at ht
    exact neg_eq_zero.mp ht.symm
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma tm_zero_of_vanishing (hp5 : 5 ≤ p) {f : ZMod p → ZMod p} (h0 : f 0 = 0)
    (h1 : f 1 = 0) (h : ∀ d : ℕ, d ≤ p-3 → ∑ x : ZMod p, f x * x^d = 0) :
    ∀ x, f x = 0 := by
  obtain ⟨P,hP,he⟩ := tm_low_of_vanishing hp5 (n := 1) (by decide) (fun d hd => h d (by omega))
  have hp0 := (he 0).trans h0
  have hp1 := (he 1).trans h1
  have hev (x : ZMod p) : P.eval x = P.coeff 0 + P.coeff 1 * x := by
    rw [eval_eq_sum_range' (n := 2) (by omega)]
    simp [sum_range_succ]
  rw [hev, mul_zero, add_zero] at hp0
  rw [hev, hp0, zero_add, mul_one] at hp1
  intro x
  rw [← he, hev, hp0, hp1, zero_mul, add_zero]

private lemma tm_tail (hp5 : 5 ≤ p) (a : ZMod p) {d : ℕ} (hd : d ≤ p-2) :
    (∑ u : ZMod p with a.val < u.val, u^d) =
      -(∑ j ∈ range (a.val+1), (j : ZMod p)^d) := by
  have hbefore :
      (∑ u : ZMod p with ¬a.val < u.val, u^d) =
      ∑ j ∈ range (a.val+1), (j : ZMod p)^d := by
    symm
    have ha := ZMod.val_lt a
    refine sum_bij' (fun j _ => (j : ZMod p)) (fun u _ => u.val) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_range] at hj
      rw [mem_filter, ZMod.val_natCast_of_lt (by omega)]
      exact ⟨mem_univ _, by omega⟩
    · intro u hu
      rw [mem_filter] at hu
      exact mem_range.mpr (by omega)
    · intro j hj
      rw [mem_range] at hj
      exact ZMod.val_natCast_of_lt (by omega)
    · intro u _
      exact ZMod.natCast_zmod_val u
    · exact fun _ _ => rfl
  rw [← hbefore, eq_neg_iff_add_eq_zero,
    sum_filter_add_sum_filter_not, tm_small_power (by omega)]

private lemma tm_pair_interval (hp5 : 5 ≤ p) {d i : ℕ} (hd : d ≤ p-2) (hi : 1 ≤ i) :
    (∑ x : ZMod p, moment x i * x^d) =
      -(∑ a : ZMod p, (a⁻¹)^(i+d) * ∑ j ∈ range (a.val+1), (j : ZMod p)^d) := by
  simp only [moment, sites, sum_mul, sum_filter]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_neg, ← tm_tail hp5 a hd, sum_filter, mul_sum]
  by_cases ha : a = 0
  · simp [ha, zero_pow (show i+d ≠ 0 by omega)]
  refine Fintype.sum_equiv (Equiv.mulRight₀ a ha) _ _ ?_
  intro x
  change (if a.val < (x*a).val then _ else _) * x^d =
    (a⁻¹)^(i+d) * (if a.val < (x*a).val then (x*a)^d else 0)
  split_ifs
  · rw [pow_add, mul_assoc, ← mul_pow, mul_left_comm, inv_mul_cancel₀ ha, mul_one]
  · rw [mul_zero,zero_mul]

private lemma tm_prefix (hp5 : 5 ≤ p) {d : ℕ} (hd : d ≤ p-2) (a : ZMod p) :
    ((d+1 : ℕ) : ZMod p) * (∑ j ∈ range (a.val+1), (j : ZMod p)^d) =
      (∑ k ∈ range (d+1), (Grid.bernPolyMod p (d+1)).coeff (k+1) * a^(k+1)) +
        ((d+1 : ℕ) : ZMod p) * a^d := by
  -- First remove the constant B_{d+1} over the rationals. This permits
  -- d = p-2, even though B_{p-1} itself does not have a p-integral denominator.
  have hq := Polynomial.sum_range_pow_eq_bernoulli_sub a.val d
  rw [Polynomial.bernoulli_def, eval_finsetSum, sum_range_succ'] at hq
  simp only [eval_monomial, pow_zero, mul_one, Nat.sub_zero, Nat.choose_zero_right,
    Nat.cast_one, add_sub_cancel_right] at hq
  have hnat (k : ℕ) : ¬ p ∣ (k : ℚ).den := by simp [(Fact.out : p.Prime).not_dvd_one]
  have hd' (k : ℕ) := bernoulli_den_not_dvd hp5 (show d+1-(k+1) ≤ p-2 by omega)
  have hw (k : ℕ) := not_dvd_mul_den (hd' k) (hnat ((d+1).choose (k+1)))
  have hs (k : ℕ) := not_dvd_mul_den (hw k) (hnat (a.val^(k+1)))
  rw [← Nat.cast_add_one] at hq
  simp only [← Nat.cast_pow] at hq
  have he := congrArg (ratToZMod p) hq
  rw [ratToZMod_mul (hnat (d+1)) (not_dvd_sum_den _ _ (fun j _ => hnat (j^d))),
    ratToZMod_sum _ _ (fun j _ => hnat (j^d)), ratToZMod_sum _ _ (fun k _ => hs k)] at he
  simp only [ratToZMod_natCast] at he
  simp only [Nat.cast_pow (α := ZMod p)] at he
  rw [sum_range_succ, mul_add, he, ZMod.natCast_zmod_val]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [ratToZMod_mul (hw k) (hnat (a.val^(k+1))), ratToZMod_mul (hd' k)
    (hnat ((d+1).choose (k+1))), ratToZMod_natCast, ratToZMod_natCast,
    Nat.cast_pow, ZMod.natCast_zmod_val, Grid.bernPolyMod_coeff, ite_eq_left (by omega)]
  rfl

theorem tm_pair_moment_full (hp5 : 5 ≤ p) {d i : ℕ} (hd : d ≤ p-2)
    (hi : 1 ≤ i) (hip : i ≤ p-2) :
    ((d+1 : ℕ) : ZMod p) * (∑ x : ZMod p, moment x i * x^d) =
      ∑ k ∈ range (d+1),
        if i+d = k+1 ∨ i+d = p-1+(k+1) then
          (Grid.bernPolyMod p (d+1)).coeff (k+1) else 0 := by
  let D := ((d+1 : ℕ) : ZMod p)
  let B := Grid.bernPolyMod p (d+1)
  have hz : (∑ a : ZMod p, (a⁻¹)^(i+d) * a^d) = 0 := by
    rw [tm_mixed hp5 (by omega) (by omega) (by omega), ite_eq_right (by omega)]
  have he (a : ZMod p) :
      D * ((a⁻¹)^(i+d) * ∑ j ∈ range (a.val+1), (j : ZMod p)^d) =
      (∑ k ∈ range (d+1), B.coeff (k+1) * ((a⁻¹)^(i+d) * a^(k+1))) +
        D * ((a⁻¹)^(i+d) * a^d) := by
    rw [mul_left_comm, tm_prefix hp5 hd, mul_add, mul_sum, mul_left_comm (a⁻¹ ^ (i+d)) D]
    congr 1
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [tm_pair_interval hp5 hd hi, mul_neg, mul_sum]
  change -(∑ a : ZMod p, D * _) = _
  simp_rw [he]
  rw [sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero, sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [← mul_sum, tm_mixed hp5 (by omega) (by omega) (by omega)]
  split_ifs <;> simp [B]

theorem tm_pair_moment (hp5 : 5 ≤ p) {d i : ℕ} (hd : d ≤ p-3)
    (hi : 1 ≤ i) (hip : i ≤ p-2) :
    ((d+1 : ℕ) : ZMod p) * (∑ x : ZMod p, moment x i * x^d) =
      ∑ k ∈ range (d+1),
        if i+d = k+1 ∨ i+d = p-1+(k+1) then
          (Grid.bernPolyMod p (d+1)).coeff (k+1) else 0 :=
  tm_pair_moment_full hp5 (by omega) hi hip

end
end Seki.Terminal
