import TerminalArithmetic

/-!
# Carry moments as functions of the slope

The first moment is the negative of the finite logarithm. A higher
moment has degree at most one less than its index. Its vanishing as a
function is equivalent to the corresponding Bernoulli congruence.
-/

namespace Seki.Terminal
noncomputable section
open Polynomial Finset

variable {p : ℕ} [Fact p.Prime]

private lemma tm_neg_index {j : ℕ} (hj : j < p-1) :
    ((p-1-1-j+1 : ℕ) : ZMod p) = -((j+1 : ℕ) : ZMod p) := by
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add,
    show p-1-1-j+1+(j+1) = p by omega, ZMod.natCast_self]

lemma logNode_at_one (hp5 : 5 ≤ p) : logNode (1 : ZMod p) = 0 := by
  let f : ℕ → ZMod p := fun j => 1 / ((j+1 : ℕ) : ZMod p)
  have he : ∑ j ∈ range (p-1), f j = -(∑ j ∈ range (p-1), f j) := by
    conv_lhs => rw [← sum_range_reflect f (p-1)]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    unfold f
    rw [tm_neg_index (mem_range.mp hj), div_neg]
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using tm_cast (p := p) (n := 2) (by decide) (by omega)
  rw [eq_neg_iff_add_eq_zero, ← two_mul] at he
  simpa only [logNode, one_pow, neg_eq_zero, f] using (mul_eq_zero.mp he).resolve_left h2

lemma logNode_at_zero : logNode (0 : ZMod p) = 0 := by
  simp [logNode]

lemma moment_at_zero (i : ℕ) : moment (0 : ZMod p) i = 0 := by
  simp [moment, sites]

lemma moment_at_one (i : ℕ) : moment (1 : ZMod p) i = 0 := by
  simp [moment, sites]

private lemma tm_log_pair (hp5 : 5 ≤ p) {d : ℕ} (hd : d ≤ p-3) :
    ((d+1 : ℕ) : ZMod p) * (∑ x : ZMod p, logNode x * x^d) = -1 := by
  simp only [logNode, neg_mul, sum_mul, div_mul_eq_mul_div, ← pow_add, sum_neg_distrib]
  rw [sum_comm, sum_eq_single (p-1-1-d)]
  · rw [← sum_div, tm_power hp5 (by omega), ite_eq_left (by omega),
      tm_neg_index (by omega), div_neg, neg_neg, mul_div_cancel₀ _ (tm_cast (by omega) (by omega))]
  · intro j hj hj'
    rw [mem_range] at hj
    rw [← sum_div, tm_power hp5 (by omega), ite_eq_right (by omega), zero_div]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

private lemma tm_first_pair (hp5 : 5 ≤ p) {d : ℕ} (hd : d ≤ p-3) :
    ((d+1 : ℕ) : ZMod p) * (∑ x : ZMod p, moment x 1 * x^d) = 1 := by
  rw [tm_pair_moment hp5 hd (by decide) (by omega), sum_eq_single d]
  · rw [ite_eq_left (by omega), Grid.bernPolyMod_coeff, ite_eq_left (le_refl _),
      Nat.sub_self, bernoulliMod_zero, Nat.choose_self, Nat.cast_one, one_mul]
  · intro k hk hk'
    rw [mem_range] at hk
    rw [ite_eq_right (by omega)]
  · simp

theorem moment_one (hp5 : 5 ≤ p) (x : ZMod p) : moment x 1 = -logNode x := by
  rw [eq_neg_iff_add_eq_zero]
  refine tm_zero_of_vanishing hp5 (f := fun y => moment y 1 + logNode y)
    (by rw [moment_at_zero, logNode_at_zero, add_zero])
    (by rw [moment_at_one, logNode_at_one hp5, add_zero]) ?_ x
  intro d hd
  apply mul_left_cancel₀ (tm_cast (p := p) (n := d+1) (by omega) (by omega))
  simp only [add_mul, sum_add_distrib, mul_add, tm_first_pair hp5 hd,
    tm_log_pair hp5 hd, add_neg_cancel, mul_zero]

theorem moment_low (hp5 : 5 ≤ p) {i : ℕ} (hi : 2 ≤ i) (hip : i ≤ p-2) :
    Low (i-1) (fun x : ZMod p => moment x i) := by
  apply tm_low_of_vanishing hp5 (by omega)
  intro d hd
  apply mul_left_cancel₀ (tm_cast (p := p) (n := d+1) (by omega) (by omega))
  rw [mul_zero, tm_pair_moment hp5 (by omega) (by omega) hip]
  refine sum_eq_zero fun k hk => ?_
  rw [mem_range] at hk
  rw [ite_eq_right (by omega)]

theorem moment_zero_iff (hp5 : 5 ≤ p) {i : ℕ} (hi : 2 ≤ i) (hip : i ≤ p-2) :
    (∀ x : ZMod p, moment x i = 0) ↔ bernoulliMod p (p-i) = 0 := by
  constructor
  · intro h
    by_cases hi2 : i = 2
    · subst i
      have ho := (Fact.out : p.Prime).odd_of_ne_two (by omega)
      obtain ⟨j,hj⟩ := ho
      exact bernoulliMod_eq_zero_of_odd _ ⟨j-1, by omega⟩ (by omega)
    have hc := tm_pair_moment hp5 (d := p-i) (by omega) (by omega) hip
    simp only [h, zero_mul, sum_const_zero, mul_zero] at hc
    rw [sum_eq_single 0] at hc
    · rw [ite_eq_left (by omega), Grid.bernPolyMod_coeff, ite_eq_left (by omega),
        Nat.add_sub_cancel, Nat.choose_one_right] at hc
      exact (mul_eq_zero.mp hc.symm).resolve_right (tm_cast (by omega) (by omega))
    · intro k hk hk'
      rw [mem_range] at hk
      rw [ite_eq_right (by omega)]
    · simp
  · intro h
    refine tm_zero_of_vanishing hp5 (f := fun x => moment x i)
      (moment_at_zero i) (moment_at_one i) ?_
    intro d hd
    apply mul_left_cancel₀ (tm_cast (p := p) (n := d+1) (by omega) (by omega))
    rw [mul_zero, tm_pair_moment hp5 hd (by omega) hip]
    refine sum_eq_zero fun k hk => ?_
    rw [mem_range] at hk
    split_ifs with hki
    · rw [Grid.bernPolyMod_coeff, ite_eq_left (by omega),
        show d+1-(k+1) = p-i by omega, h, zero_mul]
    · rfl

end
end Seki.Terminal
