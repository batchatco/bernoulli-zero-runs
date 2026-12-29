import GridFactors
import GridDegree

/-!
# Shared factors of a grid polynomial and its translate

The core includes exactly the common sites of the two meshes. Its local
cofactors are units on the comparison interval, including the origin.
-/

noncomputable section
open Polynomial Finset
namespace Seki.Grid

variable {p b : ℕ} [Fact p.Prime]

def core (p b : ℕ) : (ZMod p)[X] :=
  line p (2*b-1) id ^ b * line p (b-2) (fun i => 2*(i+1))

def wt (b j : ℕ) : ℕ := if 0 < j ∧ j%2 = 0 then b+1 else b

lemma core_order (hb : 6 ≤ b) (hbp : 2*b+1 ≤ p-2) {j : ℕ} (hj : j < 2*b-2) :
    ∃ A : (ZMod p)[X], core p b = (X - C (j : ZMod p))^(wt b j) * A ∧
      A.eval (j : ZMod p) ≠ 0 := by
  have hg : Good p (2*b-1) id :=
    fun _ _ hi hk => cast_inj (by simp; omega) (by simp; omega)
  obtain ⟨A,hA,ha⟩ := split_line hg (i := j) (by omega)
  simp only [id] at hA ha
  rw [core, hA, mul_pow]
  by_cases hh : 0 < j ∧ j%2 = 0
  · have hg' : Good p (b-2) (fun i => 2*(i+1)) := by
      intro i k hi hk h
      dsimp only at h
      have := cast_inj (by omega) (by omega) h
      omega
    obtain ⟨B,hB,hb'⟩ := split_line hg' (i := j/2-1) (by omega)
    rw [show 2*(j/2-1+1) = j by omega] at hB hb'
    refine ⟨A^b * B, ?_, ?_⟩
    · rw [hB, wt, ite_eq_left hh, pow_succ]
      ring
    · rw [eval_mul, eval_pow]
      exact mul_ne_zero (pow_ne_zero _ ha) hb'
  · refine ⟨A^b * line p (b-2) (fun i => 2*(i+1)), ?_, ?_⟩
    · rw [wt, ite_eq_right hh, mul_assoc]
    · rw [eval_mul, eval_pow]
      refine mul_ne_zero (pow_ne_zero _ ha) ?_
      rw [line, eval_prod]
      apply prod_ne_zero_iff.mpr
      intro i hi
      have hi' := mem_range.mp hi
      rw [eval_sub, eval_X, eval_C]
      apply sub_ne_zero.mpr
      intro he
      have := cast_inj (by omega) (by omega) he
      omega

private lemma line_end (hb : 6 ≤ b) :
    line p (2*b+1) id = line p (2*b-1) id * lv (2*(b : ZMod p)-2) := by
  rw [show 2*b+1=2*b-1+1+1 by omega, line, prod_range_succ, prod_range_succ]
  simp only [id, lv, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ 2*b), Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one, C_add, C_sub, C_mul, line, C_1, _root_.map_ofNat]
  ring

private lemma even_end (hb : 6 ≤ b) :
    line p (b-1) (fun i => 2*(i+1)) =
      line p (b-2) (fun i => 2*(i+1)) * (X - C (2*(b : ZMod p)-2)) := by
  rw [show b-1=b-2+1 by omega, line, prod_range_succ]
  simp only [Nat.cast_add, Nat.cast_sub (by omega : 2 ≤ b), Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, C_add, C_sub, C_mul, line, C_1, _root_.map_ofNat]
  ring

lemma mesh_eq (hb : 6 ≤ b) :
    mesh p b = core p b * ((X - C (2*(b : ZMod p)-2)) * (lv (2*(b : ZMod p)-2))^b) := by
  rw [mesh, line_end hb, even_end hb, mul_pow, core]
  ring

private lemma shifted_line (n : ℕ) (f : ℕ → ℕ) :
    taylor 2 (line p n f) = ∏ i ∈ range n, (X + C (2 : ZMod p) - C (f i : ZMod p)) := by
  simp only [taylor_apply, line, Polynomial.prod_comp, sub_comp, X_comp, C_comp]

private lemma shifted_full (hb : 6 ≤ b) :
    taylor 2 (line p (2*b+1) id) = line p (2*b-1) id * lu (ZMod p) := by
  rw [shifted_line, show 2*b+1=2*b-1+1+1 by omega, prod_range_succ', prod_range_succ']
  have h : ∀ i : ℕ, X + C (2 : ZMod p) - C (↑(i+1+1 : ℕ) : ZMod p) = X - C (i : ZMod p) := by
    intro i
    rw [show i+1+1=i+2 by omega, Nat.cast_add, Nat.cast_ofNat, C_add]
    ring
  simp only [id, h, line, lu, zero_add, Nat.cast_one, Nat.cast_zero, C_0, sub_zero, C_1]
  rw [_root_.map_ofNat]
  ring

private lemma shifted_even (hb : 6 ≤ b) :
    taylor 2 (line p (b-1) (fun i => 2*(i+1))) = line p (b-2) (fun i => 2*(i+1)) * X := by
  rw [shifted_line, show b-1=b-2+1 by omega, prod_range_succ']
  have h : ∀ i : ℕ, X + C (2 : ZMod p) - C (↑(2*(i+1+1) : ℕ) : ZMod p) =
      X - C (↑(2*(i+1) : ℕ) : ZMod p) := by
    intro i
    rw [show 2*(i+1+1)=2*(i+1)+2 by omega, Nat.cast_add, Nat.cast_ofNat, C_add]
    ring
  simp only [h, line, zero_add, mul_one, Nat.cast_ofNat, add_sub_cancel_right]

lemma mesh_shift (hb : 6 ≤ b) :
    taylor 2 (mesh p b) = core p b * (X * (lu (ZMod p))^b) := by
  rw [mesh, taylor_mul, taylor_pow, shifted_full hb, shifted_even hb, mul_pow, core]
  ring

end Seki.Grid
