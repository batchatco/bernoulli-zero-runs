import GridDegree
import GridStep

/-!
# Two leading orders at a common root

At a root of the common factor, remove one less than its full multiplicity
before differentiating. This extracts both orders from ordinary polynomial
identities in the field, without dividing by the value of the residual
polynomial at any site.
-/

namespace Seki.Grid
noncomputable section

open Polynomial

variable {K : Type*} [Field K]

private lemma two_orders {q : ℕ} {x : K} {F J L : K[X]}
    (hq : 1 ≤ q) (hq' : (q : K) ≠ 0)
    (hf : ∃ A : K[X], F = (X - C x)^q * A ∧ A.eval x ≠ 0)
    (he : derivative (F*J) = F*L) :
    J.eval x = 0 ∧ ((q : K)+1) * (derivative J).eval x = L.eval x := by
  obtain ⟨A, rfl, hA⟩ := hf
  have ht : C (q : K) * (A*J) + (X - C x) * derivative (A*J) = (X - C x) * (A*L) := by
    apply mul_left_cancel₀ (pow_ne_zero (q-1) (X_sub_C_ne_zero x))
    rw [mul_assoc, derivative_mul, derivative_X_sub_C_pow,
      ← pow_sub_one_mul (Nat.ne_of_gt hq) (X - C x)] at he
    linear_combination he
  have h₀ := congrArg (eval x) ht
  simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero] at h₀
  have hJ : J.eval x = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left hq')).resolve_left hA
  refine ⟨hJ, ?_⟩
  have h₁ := congrArg derivative ht
  rw [derivative_add, derivative_C_mul, derivative_mul (f := X - C x), derivative_X_sub_C,
    derivative_mul (f := X - C x), derivative_X_sub_C] at h₁
  have h₂ := congrArg (eval x) h₁
  simp only [one_mul, eval_add, eval_sub, eval_X, eval_C, eval_mul,
    sub_self, zero_mul, add_zero] at h₂
  rw [derivative_mul, eval_add, eval_mul, eval_mul, hJ, mul_zero, zero_add] at h₂
  apply mul_left_cancel₀ hA
  linear_combination h₂

private lemma linked_orders {q : ℕ} {x c d : K} {F U V P : K[X]}
    (hq : 1 ≤ q) (hq' : (q : K) ≠ 0) (hc : x - c ≠ 0)
    (hf : ∃ A : K[X], F = (X - C x)^q * A ∧ A.eval x ≠ 0)
    (hp : P = F * ((X - C c) * V)) (ht : taylor 2 P = F * (X * U))
    (hl : Linked c d P) :
    (x = 0 → ((q : K)+1)*U.eval x = ((q : K)-d)*V.eval x) ∧
    (x ≠ 0 → U.eval x = V.eval x ∧
      ((q : K)+1) * (zz c * wr U V).eval x = (d+1)*c*(U*V).eval x) := by
  have he : derivative (F * (zz c * (U-V))) = F * (C (d+1) * (X * U - (X - C c) * V)) := by
    have h : F * (zz c * (U - V)) = (X - C c) * taylor 2 P - X * P := by
      rw [ht, hp, zz]
      ring
    rw [h, derivative_sub, derivative_mul, derivative_mul, derivative_X_sub_C,
      derivative_X, map_add, map_one]
    rw [linked_iff] at hl
    linear_combination hl + (C d + 1)*ht - (C d + 1)*hp
  obtain ⟨h0,h1⟩ := two_orders hq hq' hf he
  rw [derivative_mul, derivative_sub] at h1
  simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C] at h0 h1
  have hz : (zz c).eval x = x*(x-c) := by simp only [zz, eval_mul, eval_sub, eval_X, eval_C]
  constructor
  · rintro rfl
    rw [zz, derivative_mul, derivative_X, derivative_X_sub_C] at h1
    simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_one, one_mul, zero_mul,
      add_zero] at h1
    apply mul_left_cancel₀ hc
    linear_combination h1
  · intro hx
    have hn : (zz c).eval x ≠ 0 := hz.symm ▸ mul_ne_zero hx hc
    have huv := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hn)
    refine ⟨huv, ?_⟩
    simp only [wr, eval_mul, eval_sub, huv, sub_self, mul_zero, zero_add] at h1 ⊢
    linear_combination V.eval x * h1

private lemma power_wr {b : ℕ} (hb : 1 ≤ b) (u v T R : K[X]) :
    wr (u^b*T) (v^b*R) =
      (u*v)^(b-1) * (u*v * wr T R + C (b : K) * wr u v * T * R) := by
  rw [wr, derivative_mul, derivative_mul (f := v^b), derivative_pow, derivative_pow,
    ← pow_sub_one_mul (Nat.ne_of_gt hb) u, ← pow_sub_one_mul (Nat.ne_of_gt hb) v,
    mul_pow, wr, wr]
  ring

/-- The linked shift determines the first two coefficients at a common root.
The interior comparison is cleared of all denominators. -/
lemma at_node {b q : ℕ} {c d x : K} {F P R : K[X]}
    (hb : 1 ≤ b) (hq : 1 ≤ q) (hq' : (q : K) ≠ 0) (hc : x - c ≠ 0)
    (hu : (lu K).eval x ≠ 0) (hv : (lv c).eval x ≠ 0)
    (hf : ∃ A : K[X], F = (X - C x)^q * A ∧ A.eval x ≠ 0)
    (hp : P = F * ((X - C c) * lv c ^ b) * R)
    (ht : taylor 2 P = F * (X * lu K ^ b) * taylor 2 R) (hl : Linked c d P) :
    let U := (lu K ^ b * taylor 2 R).eval x
    let V := (lv c ^ b * R).eval x
    (x = 0 → ((q : K)+1)*U = ((q : K)-d)*V) ∧
    (x ≠ 0 → U = V ∧
      ((q : K)+1) * (crossBase c (b : K) R).eval x =
        (d+1)*c*(mm c).eval x * (taylor 2 R).eval x * R.eval x) := by
  rw [mul_assoc, mul_assoc (X - C c)] at hp
  rw [mul_assoc, mul_assoc X] at ht
  obtain ⟨h0,h1⟩ := linked_orders hq hq' hc hf hp ht hl
  refine ⟨h0, fun hx => ⟨(h1 hx).1, ?_⟩⟩
  have hw := (h1 hx).2
  have hleft :
      zz c * wr (lu K ^ b * taylor 2 R) (lv c ^ b * R) =
        mm c ^ (b-1) * crossBase c (b : K) R := by
    rw [power_wr hb, crossBase, mm]
    ring
  have hright :
      lu K ^ b * taylor 2 R * (lv c ^ b * R) =
        mm c ^ (b-1) * (mm c * taylor 2 R * R) := by
    rw [mm, mul_pow, ← pow_sub_one_mul (Nat.ne_of_gt hb) (lu K),
      ← pow_sub_one_mul (Nat.ne_of_gt hb) (lv c)]
    ring
  rw [hleft, hright] at hw
  have hm : (mm c ^ (b-1)).eval x ≠ 0 := by
    rw [eval_pow, mm, eval_mul]
    exact pow_ne_zero _ (mul_ne_zero hu hv)
  apply mul_left_cancel₀ hm
  simp only [eval_mul] at hw
  linear_combination hw

end
end Seki.Grid
