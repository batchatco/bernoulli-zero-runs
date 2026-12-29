import TerminalProduct

/-!
# Partial fractions at a fixed slope

After clearing the actual carry product, interpolation at the sites and at
zero gives the weights. Only finite coefficient comparisons are needed for
cancelling the exponential.
-/

noncomputable section
open PowerSeries Finset
namespace Seki.Terminal

variable {p : ℕ} [Fact p.Prime]

def fractionNumerator (S : Finset (ZMod p)) (a : ZMod p) : Polynomial (ZMod p) :=
  Polynomial.X * (Polynomial.C a⁻¹ * packet (S.erase a))

def fractions (S : Finset (ZMod p)) (c : ZMod p → ZMod p) : PowerSeries (ZMod p) :=
  ∑ a ∈ S, C (c a) * (X * tail a)

private lemma numerator_degree {S : Finset (ZMod p)} {a : ZMod p} (ha : a ∈ S) :
    (fractionNumerator S a).natDegree ≤ S.card := by
  have hd := (Polynomial.natDegree_C_mul_le a⁻¹ _).trans (packet_degree (S.erase a))
  rw [card_erase_of_mem ha] at hd
  have := card_pos.mpr ⟨a, ha⟩
  rw [fractionNumerator]
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_X]
  omega

private lemma numerator_ne {S : Finset (ZMod p)} (hS : 0 ∉ S) {a : ZMod p} (ha : a ∈ S) :
    (fractionNumerator S a).eval a ≠ 0 := by
  have ha0 : a ≠ 0 := fun h => hS (h ▸ ha)
  rw [fractionNumerator, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C, packet, Polynomial.eval_prod]
  refine mul_ne_zero ha0 (mul_ne_zero (inv_ne_zero ha0) (prod_ne_zero_iff.mpr ?_))
  intro b hb
  obtain ⟨hba,hb⟩ := mem_erase.mp hb
  have hb0 : b ≠ 0 := fun h => hS (h ▸ hb)
  rw [piece, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C]
  intro h
  have he := (sub_eq_zero.mp h).symm
  rw [← div_eq_mul_inv, div_eq_one_iff_eq hb0] at he
  exact hba he.symm

private lemma numerator_off {S : Finset (ZMod p)} (hS : 0 ∉ S) {a b : ZMod p}
    (ha : a ∈ S) (hba : b ≠ a) : (fractionNumerator S b).eval a = 0 := by
  have ha0 : a ≠ 0 := fun h => hS (h ▸ ha)
  have he : (packet (S.erase b)).eval a = 0 := by
    rw [packet, Polynomial.eval_prod]
    apply prod_eq_zero (mem_erase.mpr ⟨Ne.symm hba, ha⟩)
    rw [piece, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, mul_inv_cancel₀ ha0, sub_self]
  simp [fractionNumerator, he]

private lemma numerator_eq {S : Finset (ZMod p)} {a : ZMod p} (ha : a ∈ S) :
    (fractionNumerator S a : PowerSeries (ZMod p)) =
      (packet S : PowerSeries (ZMod p)) * (X * tail a) := by
  have he : packet S = piece a * packet (S.erase a) := (mul_prod_erase S piece ha).symm
  rw [fractionNumerator, Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_mul,
    Polynomial.coe_C, he, Polynomial.coe_mul, ← piece_tail]
  ring

lemma local_fractions {S : Finset (ZMod p)} (hS : 0 ∉ S)
    (P : Polynomial (ZMod p)) (hP : P.natDegree ≤ S.card) (h0 : P.eval 0 = 0) :
    ∃ c : ZMod p → ZMod p, (P : PowerSeries (ZMod p)) =
      (packet S : PowerSeries (ZMod p)) * fractions S c := by
  let c := fun a => P.eval a / (fractionNumerator S a).eval a
  let Q := ∑ a ∈ S, Polynomial.C (c a) * fractionNumerator S a
  have hQ : Q.natDegree ≤ S.card :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ (fun a ha =>
      (Polynomial.natDegree_C_mul_le _ _).trans (numerator_degree ha))
  have he : P = Q := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq' P Q (insert 0 S)
    · intro a ha
      unfold Q
      rw [Polynomial.eval_finsetSum]
      rcases mem_insert.mp ha with rfl | ha
      · simp [h0, fractionNumerator]
      · rw [sum_eq_single_of_mem a ha (fun b _ hb => by
          rw [Polynomial.eval_mul, numerator_off hS ha hb, mul_zero]),
          Polynomial.eval_mul, Polynomial.eval_C]
        exact (div_mul_cancel₀ _ (numerator_ne hS ha)).symm
    · rw [card_insert_of_notMem hS]
      omega
  refine ⟨c, ?_⟩
  rw [he, ← Polynomial.coeToPowerSeries.ringHom_apply, fractions, Finset.mul_sum]
  unfold Q
  rw [map_sum]
  apply sum_congr rfl
  intro a ha
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul,
    Polynomial.coe_C, numerator_eq ha]
  ring

lemma fractions_coeff (S : Finset (ZMod p)) (c : ZMod p → ZMod p) {n : ℕ} (hn : 1 ≤ n) :
    coeff n (fractions S c) = ∑ a ∈ S, c a * (a⁻¹)^n := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [fractions, map_sum, coeff_C_mul, coeff_succ_X_mul, tail, coeff_mk]

lemma fractions_zero (S : Finset (ZMod p)) (c : ZMod p → ZMod p) :
    coeff 0 (fractions S c) = 0 := by
  simp [fractions, coeff_zero_eq_constantCoeff]


private lemma cancel_epow {A B : PowerSeries (ZMod p)} (y : ZMod p)
    {k : ℕ} (h : ∀ i : ℕ, i ≤ k → coeff i (A * epow y) = coeff i (B * epow y)) :
    coeff k A = coeff k B := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hs : (∑ i ∈ range k, coeff i A * coeff (k-i) (epow y)) =
        ∑ i ∈ range k, coeff i B * coeff (k-i) (epow y) := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [ih i hi' (fun j hj => h j (by omega))]
    have he := h k le_rfl
    rw [coeff_conv, coeff_conv, sum_range_succ, sum_range_succ, hs, Nat.sub_self,
      epow_zero, mul_one, mul_one] at he
    exact add_left_cancel he

/-- The vertical equations through degree p - 2 give a local expansion on
the inverse powers of the carry sites, convolved with the common series. -/
theorem local_weights (hp5 : 5 ≤ p) {x : ZMod p}
    (hcard : (sites x).card = (p-1)/2) (hm : moment x 1 = -logNode x)
    (F : ℕ → ZMod p) (hF0 : F 0 = 1)
    (hF : ∀ n : ℕ, 1 ≤ n → n ≤ p-2 → (n : ZMod p)*F n =
      -∑ i ∈ range (n-1), moment x (i+2) * F (n-(i+2)))
    (u : ℕ → ZMod p) (h0 : u 0 = 0)
    (hg : ∀ k : ℕ, (p-1)/2 < k → k ≤ p-2 → jet (logNode x) u k = 0) :
    ∃ c : ZMod p → ZMod p, ∀ n : ℕ, 1 ≤ n → n ≤ p-2 →
      u n = ∑ j ∈ range n, F j * ∑ a ∈ sites x, c a * (a⁻¹)^(n-j) := by
  let P := trunc ((sites x).card+1) (mk u * epow (logNode x))
  have hP : P.natDegree ≤ (sites x).card := Nat.le_of_lt_succ (natDegree_trunc_lt _ _)
  have he (k : ℕ) (hk : k ≤ p-2) :
      coeff k (mk u * epow (logNode x)) = coeff k (P : PowerSeries (ZMod p)) := by
    rw [Polynomial.coeff_coe]
    unfold P
    rw [coeff_trunc, hcard]
    split
    · rfl
    · rw [← jet_eq]
      exact hg k (by omega) hk
  have hP0 : P.eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_coe, ← he 0 (Nat.zero_le _),
      coeff_conv, sum_range_one, coeff_mk, h0, zero_mul]
  have hS : (0 : ZMod p) ∉ sites x := by simp [sites]
  obtain ⟨c, hc⟩ := local_fractions hS P hP hP0
  refine ⟨c, ?_⟩
  intro n _hn hn'
  have hcoef : coeff n (mk u) = coeff n (mk F * fractions (sites x) c) := by
    apply cancel_epow (logNode x)
    intro i hi
    rw [he i (by omega), hc, mul_right_comm (mk F)]
    exact (conv_congr (fun j hj => packet_jet hp5 hm F hF0 hF (k := j) (by omega))
      (fractions (sites x) c)).symm
  rw [coeff_mk, coeff_conv, sum_range_succ, Nat.sub_self, fractions_zero, mul_zero,
    add_zero] at hcoef
  rw [hcoef]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [coeff_mk, fractions_coeff _ _ (by omega)]

end Seki.Terminal
