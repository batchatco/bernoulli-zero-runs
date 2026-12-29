import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Eulerian polynomials and finite moment polynomials

The polynomial `moment p n` has coefficient `j^n` at each `j < p`. Multiplication
of the derivative by the coordinate sends one moment to the next. In characteristic
`p`, the geometric sum is `(1-X)^(p-1)`, so the same recurrence yields the
ordinary Eulerian polynomials with the remaining factors displayed in
`moment_eulerian`. This gives the divisibility input for `Simultaneous.lean`.
-/

open Polynomial Finset
namespace Seki.Eulerian
noncomputable section
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The Eulerian polynomial indexed by its degree. Thus `A w` denotes
the classical Eulerian polynomial of index `w+1` with constant term 1. -/
def A : ℕ → K[X] :=
  Nat.rec (motive := fun _ => K[X]) 1 fun n P =>
    (1 + C ((n : K) + 1) * X) * P + X * (1 - X) * derivative P

theorem A_zero : (A 0 : K[X]) = 1 := rfl

theorem A_succ (n : ℕ) : A (n+1) =
    (1 + C ((n : K) + 1) * X) * A n + X * (1 - X) * derivative (A n) := rfl

@[simp] theorem A_zero_value (n : ℕ) : (A n).eval (0 : K) = 1 := by
  induction n with
  | zero => simp [A_zero]
  | succ n ih => simp [A_succ, ih]

omit [Fact p.Prime] in
theorem A_one_ne (n : ℕ) (hn : n + 1 < p) : (A n).eval (1 : K) ≠ 0 := by
  induction n with
  | zero => simp [A_zero]
  | succ n ih =>
    have hcast : ((n + 1 + 1 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hn
    have h : (1 + ((n : K) + 1)) ≠ 0 := by
      rw [add_comm]
      simpa only [Nat.cast_add, Nat.cast_one] using hcast
    simpa only [A_succ, eval_add, eval_one, eval_mul, eval_C, eval_X, eval_sub,
      mul_one, sub_self, mul_zero, zero_mul, add_zero] using mul_ne_zero h (ih (by omega))

/-- The finite moment polynomial over a full period in the prime field. -/
def moment (p n : ℕ) : K[X] :=
  ∑ j ∈ range p, C ((j : K)^n) * X^j

omit [Fact p.Prime] [CharP K p] in
theorem moment_succ (n : ℕ) :
    moment p (n + 1) = X * derivative (moment p n : K[X]) := by
  rw [moment, moment, derivative_sum, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  cases j with
  | zero =>
    rw [derivative_mul, derivative_C, pow_zero, derivative_one]
    simp
  | succ j =>
    rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
      Nat.add_sub_cancel, pow_succ (↑(j + 1) : K) n, map_mul, pow_succ X j]
    ring

theorem moment_zero : moment p 0 = (1 - X : K[X])^(p-1) := by
  have hp : p.Prime := Fact.out
  have hne : (1 - X : K[X]) ≠ 0 := by
    simpa using (neg_ne_zero.mpr (X_sub_C_ne_zero (1 : K)))
  apply mul_left_cancel₀ hne
  rw [← pow_succ', Nat.sub_add_cancel hp.one_le, sub_pow_char, one_pow]
  simpa [moment] using mul_neg_geom_sum (X : K[X]) p

/-- Identification with the Eulerian polynomial in the entire range of interest.
No rational functions or infinite series are needed. -/
theorem moment_eulerian (n : ℕ) (hn : n + 2 ≤ p) :
    moment p (n+1) = X * (A n : K[X]) * (1 - X)^(p - (n+2)) := by
  induction n with
  | zero =>
    have h : ((p - 1 : ℕ) : K) = -1 := by
      rw [Nat.cast_sub (by omega), CharP.cast_eq_zero K p, Nat.cast_one, zero_sub]
    rw [moment_succ, moment_zero, derivative_pow, derivative_sub, derivative_one,
      derivative_X, h, map_neg, map_one, A_zero, show p-1-1=p-(0+2) by omega]
    ring
  | succ n ih =>
    have h : ((p - (n+2) : ℕ) : K) = -((n : K) + 2) := by
      rw [Nat.cast_sub (by omega), CharP.cast_eq_zero K p, zero_sub, Nat.cast_add, Nat.cast_ofNat]
    rw [moment_succ, ih (by omega), derivative_mul, derivative_pow, derivative_sub,
      derivative_one, derivative_X, h, map_neg, map_add, map_ofNat, derivative_mul,
      derivative_X, A_succ, map_add, map_one, show p-(n+2)-1=p-(n+1+2) by omega,
      show p-(n+2)=p-(n+1+2)+1 by omega, pow_succ]
    ring

omit [Fact p.Prime] [CharP K p] in
/-- Each derivative of a polynomial in the coordinate vanishes to at least
one order less, also after multiplication by the coordinate itself. -/
theorem moment_run {x : K} {L w : ℕ} (h : (X - C x)^L ∣ moment p (w + 1)) (r : ℕ) :
    (X - C x)^(L-r) ∣ moment p (w + 1 + r) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [← Nat.add_assoc, moment_succ, ← Nat.sub_sub]
    exact dvd_mul_of_dvd_right (pow_sub_dvd_iterate_derivative_of_pow_dvd 1 ih) _

/-- A root of the Eulerian polynomial gives the corresponding
finite moment gap with decreasing orders of divisibility. -/
theorem gap {x : K} {L w n b : ℕ} (hw : w + 2 ≤ p)
    (h : (X - C x)^L ∣ A w) (hn : w + 1 ≤ n) (hb : b + n ≤ L + (w + 1)) :
    (X - C x)^b ∣ moment p n := by
  have hm : (X - C x)^L ∣ moment p (w+1) := by
    rw [moment_eulerian w hw]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
  have hg := moment_run hm (n - (w+1))
  rw [Nat.add_sub_of_le hn] at hg
  exact (pow_dvd_pow _ (show b ≤ L - (n-(w+1)) by omega)).trans hg

theorem degree_A (n : ℕ) : (A n : K[X]).natDegree ≤ n := by
  induction n with
  | zero => simp [A_zero]
  | succ n ih =>
    rw [A_succ]
    have h₁ : (1 + C ((n : K) + 1) * X).natDegree ≤ 1 :=
      (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_C_mul_le ..).trans (by simp)))
    have h₂ : (1 - X : K[X]).natDegree ≤ 1 :=
      (natDegree_sub_le ..).trans (by simp)
    refine (natDegree_add_le ..).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by omega)
    · by_cases hz : n = 0
      · simp [hz, A_zero]
      have h₃ : (X * (1 - X) : K[X]).natDegree ≤ 2 := by
        refine natDegree_mul_le.trans ?_
        rw [natDegree_X]
        omega
      have h₄ := natDegree_derivative_le (A n : K[X])
      exact natDegree_mul_le.trans (by omega)

/-- Count multiplicities at distinct points without any characteristic restriction. -/
theorem degree_count {ι : Type*} {s : Finset ι} {f : ι → K} {P : K[X]}
    (hP : P ≠ 0) (hf : Set.InjOn f s) (b : ι → ℕ)
    (hd : ∀ x ∈ s, (X - C (f x))^(b x) ∣ P) :
    ∑ x ∈ s, b x ≤ P.natDegree := by
  have h : ∏ x ∈ s, (X - C (f x))^(b x) ∣ P :=
    prod_dvd_of_coprime (fun _ hx _ hy hxy =>
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr
        (fun he => hxy (hf hx hy he))).isUnit).pow) hd
  have hdg := natDegree_le_of_dvd h hP
  rw [natDegree_prod _ _ (fun x _ => pow_ne_zero _ (X_sub_C_ne_zero (f x)))] at hdg
  simpa only [natDegree_pow, natDegree_X_sub_C, mul_one] using hdg

end
end Seki.Eulerian
