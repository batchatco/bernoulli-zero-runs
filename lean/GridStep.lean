import BernoulliHankel
import Mathlib.Algebra.Polynomial.Taylor

/-!
The Appell grid, by a polynomial recursion. The parameter m starts at one.
At each stage we have two formulas for the next polynomial, one translated
by two. Their compatibility is a differential identity preserved by the step.
-/

noncomputable section
open Polynomial
namespace Seki.Grid

section
variable {K : Type*} [Field K]

def op (a d : K) (P : K[X]) : K[X] :=
  (X - C a) * derivative P - C d * P

def Linked (c d : K) (P : K[X]) : Prop :=
  taylor 2 (op (c + 2) d P) = op 0 d P

lemma shift_deriv (P : K[X]) :
    taylor 2 (derivative P) = derivative (taylor 2 P) := by
  simp [taylor_apply, derivative_comp]

lemma linked_iff (c d : K) (P : K[X]) :
    Linked c d P ↔
      (X - C c) * derivative (taylor 2 P) - C d * taylor 2 P =
        X * derivative P - C d * P := by
  unfold Linked op
  rw [map_sub, taylor_mul, map_sub, taylor_X, taylor_C, shift_deriv, taylor_mul, taylor_C]
  simp only [map_add, add_sub_add_right_eq_sub, map_zero, sub_zero]

lemma linked_init {P : K[X]} {n : ℕ} {a : K}
    (he : P.comp (X + C 2) - P = C a * X^n) :
    Linked 0 (n : K) P := by
  have h : taylor 2 P = C a * X^n + P := sub_eq_iff_eq_add.mp he
  rw [linked_iff, h, map_zero, sub_zero, derivative_add, derivative_C_mul,
      derivative_X_pow]
  have heq : X * C (n : K) * X^(n-1) = C (n : K) * X^n := by
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel, pow_succ]; ring
  linear_combination C a * heq

lemma linked_step {P : K[X]} {c d : K} (h : Linked c d P) :
    Linked (c + 2) (d - 1) (op (c + 2) d P) := by
  rw [linked_iff, show taylor 2 (op (c + 2) d P) = op 0 d P from h]
  simp only [op, derivative_mul, derivative_C,
    map_zero, sub_zero, derivative_X, map_sub, map_one]
  ring

lemma step_degree {P : K[X]} {N : ℕ} (hdeg : P.natDegree = N)
    (hN : 0 < N) (a d : K) (hd : (N : K) - d ≠ 0) :
    (op a d P).natDegree = N := by
  have hder := natDegree_derivative_le P
  have hp : P ≠ 0 := by
    intro hz
    simp [hz] at hdeg
    omega
  unfold op
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · refine (natDegree_sub_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans hdeg.le))
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_sub_C]
    omega
  · have hlead : P.coeff N ≠ 0 := by
      rw [← hdeg, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hp
    rw [sub_mul, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (show (derivative P).natDegree < N by omega)]
    cases N with
    | zero => omega
    | succ n =>
      rw [coeff_X_mul, coeff_derivative]
      push_cast at hd
      convert mul_ne_zero hd hlead using 1
      ring

lemma op_dvd {P : K[X]} {a : K} {k : ℕ} (h : (X - C a)^(k+1) ∣ P)
    (c d : K) : (X - C a)^k ∣ op c d P := by
  have h' := pow_sub_one_dvd_derivative_of_pow_dvd h
  exact dvd_sub (dvd_mul_of_dvd_right h' _)
    (dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.le_succ k)).trans h) _)

lemma op_dvd_at_center {P : K[X]} {a : K} {k : ℕ} (h : (X - C a)^(k+1) ∣ P)
    (d : K) : (X - C a)^(k+1) ∣ op a d P := by
  refine dvd_sub ?_ (dvd_mul_of_dvd_right h _)
  rw [pow_succ']
  have hd := pow_sub_one_dvd_derivative_of_pow_dvd h
  rw [Nat.add_sub_cancel] at hd
  exact mul_dvd_mul_left _ hd

lemma shift_dvd {P : K[X]} {a : K} {k : ℕ} (h : (X - C a)^k ∣ taylor 2 P) :
    (X - C (a + 2))^k ∣ P := by
  obtain ⟨Q,hQ⟩ := h
  use taylor (-2) Q
  have h' := congrArg (taylor (-2 : K)) hQ
  rw [taylor_taylor, neg_add_cancel, taylor_zero, taylor_mul, taylor_pow, map_sub,
    taylor_X, taylor_C, map_neg] at h'
  rw [map_add, show X - (C a + C (2 : K)) = X + -C 2 - C a by ring]
  exact h'

end

variable {p : ℕ} [Fact p.Prime]

lemma cast_ne_zero {k : ℕ} (hk : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 :=
  fun h => (Nat.not_le.mpr hkp) (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k p).mp h))

/-- Maintain the base orders and the bonus orders separately. -/
def Stage (b m : ℕ) (P : (ZMod p)[X]) : Prop :=
  P.natDegree = p - 2 ∧
  Linked (2 * (m : ZMod p) - 2) (((p-2 : ℕ) : ZMod p) - m) P ∧
  (∀ j : ℕ, j ≤ 2*m → (X - C (j : ZMod p))^(2*b-m) ∣ P) ∧
  (∀ i : ℕ, 0 < i → i < m → (X - C (2 * (i : ZMod p)))^(2*b-m+1) ∣ P)

theorem grow {b m : ℕ} (hm : 1 ≤ m) (hmb : m < b) (hbp : 2*b+1 ≤ p-2)
    {P : (ZMod p)[X]} (h : Stage b m P) :
    ∃ Q : (ZMod p)[X], Stage b (m+1) Q := by
  obtain ⟨hd,hl,hr,he⟩ := h
  let d : ZMod p := ((p-2 : ℕ) : ZMod p) - m
  let c : ZMod p := 2 * (m : ZMod p) - 2
  let Q := op (c+2) d P
  refine ⟨Q, step_degree hd (by omega) _ _ ?_, ?_, ?_, ?_⟩
  · dsimp [d]
    rw [sub_sub_cancel]
    exact cast_ne_zero hm (by omega)
  · convert linked_step hl using 1
    · push_cast; ring
    · push_cast; ring
  · intro j hj
    have hk : 2*b-m = 2*b-(m+1)+1 := by omega
    by_cases hjm : j ≤ 2*m
    · have ht := hr j hjm
      rw [hk] at ht
      exact op_dvd ht _ _
    · have ht := hr (j-2) (by omega)
      rw [hk] at ht
      rw [show (j : ZMod p) = ((j-2 : ℕ) : ZMod p) + 2 by
            rw [Nat.cast_sub (by omega : 2 ≤ j)]; push_cast; ring]
      apply shift_dvd
      change (X - C _)^_ ∣ taylor 2 (op _ _ P)
      rw [show taylor 2 (op (c+2) d P) = op 0 d P from hl]
      exact op_dvd ht _ _
  · intro i hi him
    rw [show 2*b-(m+1)+1 = 2*b-m by omega]
    by_cases hlt : i < m
    · exact op_dvd (he i hi hlt) _ _
    · have hi' : i = m := by omega
      subst i
      have ht := hr (2*m) le_rfl
      push_cast at ht
      have hk : 2*b-m = 2*b-(m+1)+1 := by omega
      rw [hk] at ht ⊢
      dsimp [Q,c]
      rw [sub_add_cancel]
      exact op_dvd_at_center ht _

theorem grid_exists {b : ℕ} (hb : 1 ≤ b) (hbp : 2*b+1 ≤ p-2)
    {P : (ZMod p)[X]} (hd : P.natDegree = p - 2)
    (hs : ∃ c : ZMod p, P.comp (X + C 2) - P = C c * X^(p-3))
    (hr : ∀ j : ℕ, j ≤ 2 → (X - C (j : ZMod p))^(2*b-1) ∣ P) :
    ∃ Q : (ZMod p)[X], Stage b b Q := by
  suffices h : ∀ m, 1 ≤ m → m ≤ b → ∃ Q : (ZMod p)[X], Stage b m Q from h b hb le_rfl
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro _
    obtain ⟨a,ha⟩ := hs
    refine ⟨P, hd, ?_, hr, fun i hi hi' => by omega⟩
    rw [Nat.cast_one, mul_one, sub_self, ← Nat.cast_sub (show 1 ≤ p-2 by omega) |>.trans
      (by simp : (((p-2 : ℕ) : ZMod p) - (1 : ℕ)) = ((p-2 : ℕ) : ZMod p) - 1)]
    exact linked_init ha
  | succ m hm ih =>
    intro hmb
    obtain ⟨Q,hQ⟩ := ih (by omega)
    exact grow hm hmb hbp hQ

end Seki.Grid
