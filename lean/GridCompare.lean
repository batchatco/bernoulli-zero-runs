import GridDegree
import GridFactors

/-!
A polynomial comparison of neighboring sites. The cross product vanishes
at every interior site where both local equations hold. At the left endpoint
it is nonzero if the residual degree is small. No division by R is needed.
-/

noncomputable section
namespace Seki.Grid
open Polynomial

variable {p : ℕ} [Fact p.Prime] {b : ℕ} {c d : ZMod p} {R : (ZMod p)[X]}

def CompareAt (c d : ZMod p) (b q : ℕ) (R : (ZMod p)[X]) (x : ZMod p) : Prop :=
  ((q : ZMod p)+1) * (crossBase c (b : ZMod p) R).eval x =
    (d+1)*c*(mm c).eval x * R.eval (x+2) * R.eval x

lemma cross_site {x : ZMod p} {q : ℕ} (hq : (q : ZMod p)+1 ≠ 0)
    (h1 : CompareAt c d b q R x) (h2 : CompareAt c d b q R (x+2)) :
    (cross c (b : ZMod p) R).eval x = 0 := by
  unfold CompareAt at h1 h2
  rw [cross, eval_sub, eval_mul, eval_mul, taylor_eval, eval_mul, eval_mul,
    taylor_eval, taylor_eval, taylor_eval]
  apply (mul_right_injective₀ hq)
  dsimp only
  rw [mul_zero]
  linear_combination
    (mm c).eval x * R.eval x * h2 - (mm c).eval (x+2) * R.eval (x+2+2) * h1

lemma end_test {q : ℕ} (h0 : R.eval 0 ≠ 0) (h2 : R.eval 2 ≠ 0)
    (h4 : R.eval (2+2) ≠ 0) (hc : c ≠ 0) (hd : d+1 ≠ 0)
    (hm : (mm c).eval 0 ≠ 0) (hm' : (mm c).eval 2 ≠ 0)
    (h : CompareAt c d b q R 2) : cross c (b : ZMod p) R ≠ 0 := by
  have hB : (crossBase c (b : ZMod p) R).eval 2 ≠ 0 := by
    intro hz
    unfold CompareAt at h
    rw [hz, mul_zero] at h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd hc) hm') h4) h2 h.symm
  have hB0 : (crossBase c (b : ZMod p) R).eval 0 = 0 := by
    rw [crossBase, eval_mul, zz, eval_mul, eval_X, zero_mul, zero_mul]
  intro hz
  have hh := congrArg (eval (0 : ZMod p)) hz
  rw [cross, eval_sub, eval_mul, eval_mul, taylor_eval, zero_add, eval_mul, eval_mul,
    hB0, zero_mul, zero_mul, sub_zero, eval_zero] at hh
  exact mul_ne_zero (mul_ne_zero hB hm) h0 hh

lemma even_nonvanishing (hbp : 2*b+1 ≤ p-2) (hr : R ≠ 0) (he : R.natDegree < b)
    (h : ∀ j : ℕ, j < 2*b-2 → (R.eval (j : ZMod p) = 0 ↔ R.eval (j+2 : ZMod p) = 0)) :
    ∀ i : ℕ, i < b → R.eval ((2*i : ℕ) : ZMod p) ≠ 0 := by
  have hh (i : ℕ) (hi : i < b) :
      R.eval 0 = 0 ↔ R.eval ((2*i : ℕ) : ZMod p) = 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      apply (ih (by omega)).trans
      rw [Nat.mul_succ, Nat.cast_add, Nat.cast_ofNat]
      exact h _ (by omega)
  have hg : Good p b (fun i => 2*i) := by
    intro i j hi hj hij
    dsimp only at hij
    have := cast_inj (by omega) (by omega) hij
    omega
  intro i hi h0
  exact (Nat.not_le.mpr he) (count_sites hg hr (fun j hj => (hh j hj).mp ((hh i hi).mpr h0)))

/-- The comparison gives the needed degree even if the odd residual values vanish. -/
theorem compare_degree (hb : 6 ≤ b) (hbp : 2*b+1 ≤ p-2)
    (hr : R ≠ 0) (hc : c ≠ 0) (hd : d+1 ≠ 0)
    (hm : ∀ j : ℕ, j < 2*b-2 → (mm c).eval (j : ZMod p) ≠ 0)
    (heven : ∀ j : ℕ, j < 2*b-2 → (R.eval (j : ZMod p) = 0 ↔ R.eval (j+2 : ZMod p) = 0))
    (hint : ∀ j : ℕ, 0 < j → j < 2*b-2 →
      CompareAt c d b (if j%2 = 0 then b+1 else b) R (j : ZMod p)) :
    2*b ≤ 3*R.natDegree+11 := by
  by_cases hbig : b ≤ R.natDegree
  · omega
  have hreg := even_nonvanishing hbp hr (Nat.lt_of_not_ge hbig) heven
  have h0 : R.eval 0 ≠ 0 := by simpa using hreg 0 (by omega)
  have h2 : R.eval 2 ≠ 0 := by simpa using hreg 1 (by omega)
  have h4 : R.eval (2+2) ≠ 0 := by
    have h := hreg 2 (by omega)
    norm_num at h ⊢
    exact h
  have hm0 : (mm c).eval 0 ≠ 0 := by simpa using hm 0 (by omega)
  have hm2 : (mm c).eval 2 ≠ 0 := by simpa using hm 2 (by omega)
  have h2c := hint 2 (by decide) (by omega)
  rw [Nat.cast_ofNat] at h2c
  have hne := end_test h0 h2 h4 hc hd hm0 hm2 h2c
  have hg : Good p (2*b-5) (fun i => i+1) := by
    intro i j hi hj hij
    dsimp only at hij
    have := cast_inj (by omega) (by omega) hij
    omega
  have hlow : 2*b-5 ≤ (cross c (b : ZMod p) R).natDegree := by
    apply count_sites hg hne
    intro i hi
    have h1 := hint (i+1) (by omega) (by omega)
    have h2' := hint (i+1+2) (by omega) (by omega)
    rw [show (i+1+2)%2 = (i+1)%2 by omega, Nat.cast_add (i+1) 2, Nat.cast_ofNat] at h2'
    refine cross_site ?_ h1 h2'
    rw [← Nat.cast_succ]
    exact cast_ne_zero (by omega) (by split; all_goals omega)
  have hhigh := cross_degree c (b : ZMod p) hr
  omega

end Seki.Grid
