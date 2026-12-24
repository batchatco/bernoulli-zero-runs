import Mathlib.NumberTheory.Bernoulli
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Bernoulli reduction modulo a prime and Hankel invertibility (Lemma 4)

We establish:
1. `p`-integrality of `bernoulli k` for `k ≤ p - 2` (from Mathlib's `Bernoulli.vonStaudt_clausen`)
   and the congruence `p * bernoulli (p - 1) ≡ -1 (mod p)`.
2. The exact rational pairing identity
   `λ(X.choose i * (X + j - 1).choose j) = (-1)^(i+1) / ((i + j) * (i + j + 1))`
   for `i ≥ 0, j ≥ 1`, proved directly by polynomial differencing from `sum_bernoulli`.
3. Invertibility modulo `p` of `(B_{i+j})_{1 ≤ i, j ≤ h}` whenever `2 * h + 1 < p`, and
   consequently invertibility of both parity Hankel blocks `C` and `C⁺` (Lemma 4).
-/

namespace Seki
open Nat Finset Matrix Polynomial

section RatMod

/-- Reduction of a rational number to `ZMod p` via `num * den⁻¹`. -/
def ratToZMod (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * ((q.den : ZMod p)⁻¹)

lemma ratToZMod_eq_div {p : ℕ} [Fact p.Prime] {q : ℚ} (a : ℤ) (b : ℕ)
    (hb : ¬ p ∣ b) (hq : q = (a : ℚ) / (b : ℚ)) :
    ratToZMod p q = (a : ZMod p) * ((b : ZMod p)⁻¹) := by
  have hqden : ¬ p ∣ q.den := by
    have hd : q.den ∣ b := by
      have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
        rw [Rat.num_div_den, hq]
      have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hb (h ▸ dvd_zero p))
      have hq0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hmul : (q.num : ℤ) * (b : ℤ) = a * (q.den : ℤ) := by
        have : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
          field_simp [hb0, hq0] at h1; linarith
        exact_mod_cast this
      have hcop : IsCoprime (q.num : ℤ) (q.den : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using q.reduced)
      have hdvdZ : (q.den : ℤ) ∣ (b : ℤ) :=
        hcop.symm.dvd_of_dvd_mul_left ⟨a, by linarith⟩
      exact Int.natCast_dvd_natCast.mp hdvdZ
    exact fun h => hb (h.trans hd)
  have hb0 : (b : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff b p).mp hb
  have hq0 : (q.den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff q.den p).mp hqden
  have hmul : (q.num : ℤ) * (b : ℤ) = a * (q.den : ℤ) := by
    have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hb (h ▸ dvd_zero p))
    have hqQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
      rw [Rat.num_div_den, hq]
    have : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
      field_simp [hbQ, hqQ] at h1; linarith
    exact_mod_cast this
  have hcast : (q.num : ZMod p) * (b : ZMod p) = (a : ZMod p) * (q.den : ZMod p) := by
    have := congrArg (Int.cast (R := ZMod p)) hmul
    simpa using this
  unfold ratToZMod
  field_simp [hb0, hq0]
  linear_combination hcast

lemma ratToZMod_zero (p : ℕ) : ratToZMod p 0 = 0 := by
  simp [ratToZMod]

lemma ratToZMod_one (p : ℕ) : ratToZMod p 1 = 1 := by
  simp [ratToZMod]

lemma ratToZMod_natCast (p n : ℕ) : ratToZMod p (n : ℚ) = (n : ZMod p) := by
  simp [ratToZMod]

lemma ratToZMod_intCast (p : ℕ) (n : ℤ) : ratToZMod p (n : ℚ) = (n : ZMod p) := by
  simp [ratToZMod]

lemma ratToZMod_neg (p : ℕ) (q : ℚ) : ratToZMod p (-q) = -ratToZMod p q := by
  simp [ratToZMod]

lemma ratToZMod_add {p : ℕ} [Fact p.Prime] {q r : ℚ}
    (hq : ¬ p ∣ q.den) (hr : ¬ p ∣ r.den) :
    ratToZMod p (q + r) = ratToZMod p q + ratToZMod p r := by
  have hmul_nd : ¬ p ∣ (q.den * r.den) :=
    fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim hq hr
  have hqr : q + r = ((q.num * (r.den : ℤ) + r.num * (q.den : ℤ) : ℤ) : ℚ) /
      ((q.den * r.den : ℕ) : ℚ) := by
    have hq0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hr0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    conv_lhs => rw [← Rat.num_div_den q, ← Rat.num_div_den r]
    push_cast
    field_simp [hq0, hr0]
  rw [ratToZMod_eq_div _ _ hmul_nd hqr]
  have hq0 : (q.den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff q.den p).mp hq
  have hr0 : (r.den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff r.den p).mp hr
  unfold ratToZMod
  push_cast
  field_simp [hq0, hr0]

lemma ratToZMod_sub {p : ℕ} [Fact p.Prime] {q r : ℚ}
    (hq : ¬ p ∣ q.den) (hr : ¬ p ∣ r.den) :
    ratToZMod p (q - r) = ratToZMod p q - ratToZMod p r := by
  rw [sub_eq_add_neg, ratToZMod_add hq (by simpa using hr), ratToZMod_neg, sub_eq_add_neg]

lemma ratToZMod_mul {p : ℕ} [Fact p.Prime] {q r : ℚ}
    (hq : ¬ p ∣ q.den) (hr : ¬ p ∣ r.den) :
    ratToZMod p (q * r) = ratToZMod p q * ratToZMod p r := by
  have hmul_nd : ¬ p ∣ (q.den * r.den) :=
    fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim hq hr
  have hqr : q * r = ((q.num * r.num : ℤ) : ℚ) / ((q.den * r.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q, ← Rat.num_div_den r]
    push_cast
    ring
  rw [ratToZMod_eq_div _ _ hmul_nd hqr]
  have hq0 : (q.den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff q.den p).mp hq
  have hr0 : (r.den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff r.den p).mp hr
  unfold ratToZMod
  push_cast
  field_simp [hq0, hr0]

lemma not_dvd_add_den {p : ℕ} [Fact p.Prime] {q r : ℚ}
    (hq : ¬ p ∣ q.den) (hr : ¬ p ∣ r.den) : ¬ p ∣ (q + r).den :=
  fun h => ((Fact.out : p.Prime).dvd_mul.mp (h.trans (Rat.add_den_dvd q r))).elim hq hr

lemma not_dvd_mul_den {p : ℕ} [Fact p.Prime] {q r : ℚ}
    (hq : ¬ p ∣ q.den) (hr : ¬ p ∣ r.den) : ¬ p ∣ (q * r).den :=
  fun h => ((Fact.out : p.Prime).dvd_mul.mp (h.trans (Rat.mul_den_dvd q r))).elim hq hr

lemma not_dvd_sub_den {p : ℕ} [Fact p.Prime] {q r : ℚ}
    (hq : ¬ p ∣ q.den) (hr : ¬ p ∣ r.den) : ¬ p ∣ (q - r).den := by
  rw [sub_eq_add_neg]
  exact not_dvd_add_den hq (by simpa using hr)

lemma not_dvd_sum_den {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ¬ p ∣ (f i).den) : ¬ p ∣ (∑ i ∈ s, f i).den := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(Fact.out : p.Prime).not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact not_dvd_add_den (hf a (mem_insert_self a s))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)))

lemma ratToZMod_sum {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ¬ p ∣ (f i).den) :
    ratToZMod p (∑ i ∈ s, f i) = ∑ i ∈ s, ratToZMod p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ratToZMod_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ratToZMod_add (hf a (mem_insert_self a s))
        (not_dvd_sum_den s f (fun i hi => hf i (mem_insert_of_mem hi))),
      ih (fun i hi => hf i (mem_insert_of_mem hi))]

lemma not_dvd_div_natCast_den {p : ℕ} [Fact p.Prime] {q : ℚ} {n : ℕ}
    (hq : ¬ p ∣ q.den) (hn : ¬ p ∣ n) : ¬ p ∣ (q / (n : ℚ)).den := by
  rw [div_eq_mul_inv]
  refine not_dvd_mul_den hq ?_
  have hn0 : n ≠ 0 := fun h => hn (h ▸ dvd_zero p)
  simpa [Rat.inv_natCast_den_of_pos (Nat.pos_of_ne_zero hn0)] using hn

lemma ratToZMod_div_natCast {p : ℕ} [Fact p.Prime] {q : ℚ} {n : ℕ}
    (hq : ¬ p ∣ q.den) (hn : ¬ p ∣ n) :
    ratToZMod p (q / (n : ℚ)) = ratToZMod p q * ((n : ZMod p)⁻¹) := by
  have hn0 : n ≠ 0 := fun h => hn (h ▸ dvd_zero p)
  rw [div_eq_mul_inv, ratToZMod_mul hq (by
    simpa [Rat.inv_natCast_den_of_pos (Nat.pos_of_ne_zero hn0)] using hn)]
  congr 1
  have h1 : (n : ℚ)⁻¹ = ((1 : ℤ) : ℚ) / (n : ℚ) := by simp [one_div]
  rw [ratToZMod_eq_div 1 n hn h1]
  simp

lemma ratToZMod_eq_zero_iff {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : ¬ p ∣ q.den) :
    ratToZMod p q = 0 ↔ (p : ℤ) ∣ q.num := by
  have hq0 : (q.den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff q.den p).mp hq
  have hqinv : ((q.den : ZMod p)⁻¹) ≠ 0 := inv_ne_zero hq0
  exact (mul_eq_zero_iff_right hqinv).trans (ZMod.intCast_zmod_eq_zero_iff_dvd q.num p)

lemma not_dvd_factorial {p : ℕ} (hp : p.Prime) : ∀ {n : ℕ}, n < p → ¬ p ∣ n !
  | 0, _, h => hp.not_dvd_one h
  | n + 1, hn, h => by
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · have := Nat.le_of_dvd (Nat.succ_pos n) h1; omega
    · exact not_dvd_factorial hp (by omega) h2

end RatMod

section BernoulliIntegrality

/-- `bernoulli k` has denominator coprime to `p` for every `k ≤ p - 2` when `p ≥ 5` is prime. -/
theorem bernoulli_den_not_dvd {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {k : ℕ} (hk : k ≤ p - 2) :
    ¬ p ∣ (bernoulli k).den := by
  have hp : p.Prime := Fact.out
  rcases k with _ | _ | k
  · simp [hp.not_dvd_one]
  · rw [bernoulli_one]
    have hden : (-1 / 2 : ℚ).den = 2 := by norm_num
    rw [hden]
    intro h
    have := Nat.le_of_dvd (by decide) h
    omega
  · rcases Nat.even_or_odd (k + 2) with ⟨m, hm⟩ | hodd
    · have hm_eq : k + 2 = 2 * m := by omega
      rw [hm_eq]
      obtain ⟨T, hT⟩ := Bernoulli.vonStaudt_clausen m
      have hsum_nd : ¬ p ∣ (∑ q ∈ (range (2 * m + 2)).filter
          (fun q => q.Prime ∧ (q - 1) ∣ 2 * m), (1 : ℚ) / q).den := by
        refine not_dvd_sum_den _ _ fun q hq => ?_
        simp only [mem_filter, mem_range] at hq
        have hqlt : q < p := by
          have := Nat.le_of_dvd (by omega) hq.2.2
          omega
        have hq0 : q ≠ 0 := hq.2.1.ne_zero
        have hden : ((1 : ℚ) / q).den = q := by simp [hq0]
        rw [hden]
        exact fun hd => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hd; omega
      have hbeq : bernoulli (2 * m) = (T : ℚ) - ∑ q ∈ (range (2 * m + 2)).filter
          (fun q => q.Prime ∧ (q - 1) ∣ 2 * m), (1 : ℚ) / q := by
        linarith [hT]
      rw [hbeq]
      exact not_dvd_sub_den (by simp [hp.not_dvd_one]) hsum_nd
    · rw [bernoulli_eq_zero_of_odd hodd (by omega)]
      simp [hp.not_dvd_one]

/-- `p * bernoulli (p - 1)` is `p`-integral and congruent to `-1` modulo `p` for prime `p ≥ 5`. -/
theorem prime_mul_bernoulli_pred_mod {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ¬ p ∣ ((p : ℚ) * bernoulli (p - 1)).den ∧
      ratToZMod p ((p : ℚ) * bernoulli (p - 1)) = -1 := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨m, hm⟩ := hp_odd
  have hpm : p - 1 = 2 * m := by omega
  have hm_pos : 0 < m := by omega
  obtain ⟨T, hT⟩ := Bernoulli.vonStaudt_clausen m
  let S := (range (2 * m + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * m)
  have hp_mem : p ∈ S := by
    simp only [S, mem_filter, mem_range]
    exact ⟨by omega, hp, by rw [hpm]⟩
  have hsplit : (∑ q ∈ S, (1 : ℚ) / q) = (1 : ℚ) / p + ∑ q ∈ S.erase p, (1 : ℚ) / q :=
    (Finset.add_sum_erase S (fun q => (1 : ℚ) / q) hp_mem).symm
  let R : ℚ := (T : ℚ) - ∑ q ∈ S.erase p, (1 : ℚ) / q
  have hR_nd : ¬ p ∣ R.den := by
    refine not_dvd_sub_den (by simp [hp.not_dvd_one]) (not_dvd_sum_den _ _ fun q hq => ?_)
    rw [mem_erase] at hq
    have hq' := hq.2
    simp only [S, mem_filter, mem_range] at hq'
    have hq0 : q ≠ 0 := hq'.2.1.ne_zero
    have hden : ((1 : ℚ) / q).den = q := by simp [hq0]
    rw [hden]
    intro hd
    have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp hq'.2.1).mp hd
    exact hq.1 hqp.symm
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hEq : (p : ℚ) * bernoulli (p - 1) = (p : ℚ) * R - 1 := by
    rw [hpm]
    have : bernoulli (2 * m) = R - (1 : ℚ) / p := by
      dsimp [R]; linarith [hT, hsplit]
    rw [this]
    field_simp [hpQ]
  rw [hEq]
  refine ⟨not_dvd_sub_den (not_dvd_mul_den (by simp [hp.not_dvd_one]) hR_nd)
      (by simp [hp.not_dvd_one]), ?_⟩
  rw [ratToZMod_sub (not_dvd_mul_den (by simp [hp.not_dvd_one]) hR_nd)
      (by simp [hp.not_dvd_one]),
    ratToZMod_mul (by simp [hp.not_dvd_one]) hR_nd,
    ratToZMod_natCast, ratToZMod_one, ZMod.natCast_self, zero_mul, zero_sub]

/-- Reduction of `bernoulli k` to `ZMod p`. -/
def bernoulliMod (p k : ℕ) : ZMod p :=
  ratToZMod p (bernoulli k)

lemma bernoulliMod_zero (p : ℕ) : bernoulliMod p 0 = 1 := by
  simp [bernoulliMod, ratToZMod_one]

lemma bernoulliMod_eq_zero_of_odd (p : ℕ) {k : ℕ} (hodd : Odd k) (hk : 1 < k) :
    bernoulliMod p k = 0 := by
  simp [bernoulliMod, bernoulli_eq_zero_of_odd hodd hk, ratToZMod_zero]

lemma bernoulliMod_two_ne_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    bernoulliMod p 2 ≠ 0 := by
  unfold bernoulliMod
  rw [bernoulli_two]
  have h6 : ¬ p ∣ 6 := by
    intro h
    have := Nat.le_of_dvd (by decide) h
    have hp : p.Prime := Fact.out
    interval_cases p
    · norm_num at h
    · exact absurd hp (by decide)
  have h1 : (6 : ℚ)⁻¹ = ((1 : ℤ) : ℚ) / (6 : ℚ) := by norm_num
  rw [ratToZMod_eq_div 1 6 h6 h1]
  have h6z : (6 : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff 6 p).mp h6
  simp [h6z]

end BernoulliIntegrality

section RationalPairing

/-- The Bernoulli linear functional `λ(X^n) = B_n` on `ℚ[X]`. -/
noncomputable def bernLambda : ℚ[X] →ₗ[ℚ] ℚ where
  toFun P := P.sum (fun n c => c * bernoulli n)
  map_add' P Q := by
    simpa [add_mul] using Polynomial.sum_add_index (f := fun n c => c * bernoulli n)
      (p := P) (q := Q) (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  map_smul' a P := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
    have hsub : (a • P).support ⊆ P.support := Polynomial.support_smul a P
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n _ => ?_
      simp [mul_assoc]
    · intro n _ hn
      simp [Polynomial.notMem_support_iff.mp hn]

lemma bernLambda_monomial (n : ℕ) (c : ℚ) :
    bernLambda (monomial n c) = c * bernoulli n := by
  simp [bernLambda, Polynomial.sum_monomial_index]

lemma bernLambda_X_pow (n : ℕ) : bernLambda (X ^ n) = bernoulli n := by
  rw [← one_mul (X ^ n), ← Polynomial.C_1, Polynomial.C_mul_X_pow_eq_monomial,
    bernLambda_monomial, one_mul]

/-- Fundamental differencing identity: `λ(P(X + 1) - P(X)) = P'(0)` for every `P ∈ ℚ[X]`. -/
theorem bernLambda_comp_add_one_sub (P : ℚ[X]) :
    bernLambda (P.comp (X + 1) - P) = (Polynomial.derivative P).eval 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    have h1 : (P + Q).comp (X + 1) - (P + Q) =
        (P.comp (X + 1) - P) + (Q.comp (X + 1) - Q) := by
      rw [Polynomial.add_comp]; ring
    rw [h1, map_add, ihP, ihQ, map_add, Polynomial.eval_add]
  | monomial n a =>
    have hcomp : (monomial n a).comp (X + 1) - monomial n a =
        ∑ k ∈ range n, monomial k (a * (n.choose k : ℚ)) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, add_pow, Finset.sum_range_succ,
        Nat.choose_self, Nat.cast_one, one_pow, mul_one, mul_one, mul_add,
        add_sub_cancel_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow, mul_one, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_natCast]
      ring
    rw [hcomp, map_sum]
    have hlhs : (∑ k ∈ range n, bernLambda (monomial k (a * (n.choose k : ℚ)))) =
        a * ∑ k ∈ range n, (n.choose k : ℚ) * bernoulli k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [bernLambda_monomial]; ring
    rw [hlhs, sum_bernoulli, Polynomial.derivative_monomial, Polynomial.eval_monomial]
    rcases n with _ | _ | n <;> simp

/-- Falling binomial polynomial `C(X, k) = X(X-1)⋯(X-k+1) / k!`. -/
noncomputable def fallBinom (k : ℕ) : ℚ[X] :=
  (C (k ! : ℚ)⁻¹) * ∏ t ∈ range k, (X - C (t : ℚ))

/-- Rising binomial polynomial `C(X + k, k) = (X+1)⋯(X+k) / k!`. -/
noncomputable def riseBinom (k : ℕ) : ℚ[X] :=
  (C (k ! : ℚ)⁻¹) * ∏ t ∈ range k, (X + C ((t + 1 : ℕ) : ℚ))

/-- Shifted rising binomial polynomial `C(X + k - 1, k) = X(X+1)⋯(X+k-1) / k!`. -/
noncomputable def shiftBinom (k : ℕ) : ℚ[X] :=
  (C (k ! : ℚ)⁻¹) * ∏ t ∈ range k, (X + C (t : ℚ))

lemma fallBinom_zero : fallBinom 0 = 1 := by simp [fallBinom]
lemma riseBinom_zero : riseBinom 0 = 1 := by simp [riseBinom]
lemma shiftBinom_zero : shiftBinom 0 = 1 := by simp [shiftBinom]

lemma fallBinom_succ (k : ℕ) :
    fallBinom (k + 1) = C ((k + 1 : ℚ)⁻¹) * fallBinom k * (X - C (k : ℚ)) := by
  unfold fallBinom
  rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    mul_inv, map_mul]
  ring

lemma riseBinom_succ (k : ℕ) :
    riseBinom (k + 1) = C ((k + 1 : ℚ)⁻¹) * riseBinom k * (X + C ((k + 1 : ℕ) : ℚ)) := by
  unfold riseBinom
  rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    mul_inv, map_mul]
  ring

lemma shiftBinom_succ (k : ℕ) :
    shiftBinom (k + 1) = C ((k + 1 : ℚ)⁻¹) * shiftBinom k * (X + C (k : ℚ)) := by
  unfold shiftBinom
  rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    mul_inv, map_mul]
  ring

lemma fallBinom_comp_add_one (k : ℕ) :
    (fallBinom (k + 1)).comp (X + 1) = fallBinom (k + 1) + fallBinom k := by
  unfold fallBinom
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp]
  have hprod : (∏ t ∈ range (k + 1), (X - C (t : ℚ)).comp (X + 1)) =
      (X + 1) * ∏ t ∈ range k, (X - C (t : ℚ)) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, map_zero, sub_zero, Polynomial.X_comp, mul_comm (X + 1)]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Nat.cast_add, Nat.cast_one,
      map_add, map_one]
    ring
  rw [hprod, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    mul_inv, map_mul]
  have hk : (k + 1 : ℚ) ≠ 0 := by positivity
  have hC : C ((k + 1 : ℚ)⁻¹) * C ((k + 1 : ℚ)) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hk, map_one]
  calc
    C ((k + 1 : ℚ)⁻¹) * C (k ! : ℚ)⁻¹ * ((X + 1) * ∏ t ∈ range k, (X - C (t : ℚ)))
        = C ((k + 1 : ℚ)⁻¹) * C (k ! : ℚ)⁻¹ *
            ((X - C (k : ℚ)) + C (k + 1 : ℚ)) * ∏ t ∈ range k, (X - C (t : ℚ)) := by
          have : (X + 1 : ℚ[X]) = (X - C (k : ℚ)) + C (k + 1 : ℚ) := by
            rw [map_add, map_one]; ring
          rw [this]; ring
    _ = C ((k + 1 : ℚ)⁻¹) * C (k ! : ℚ)⁻¹ *
          ((∏ t ∈ range k, (X - C (t : ℚ))) * (X - C (k : ℚ))) +
        (C ((k + 1 : ℚ)⁻¹) * C (k + 1 : ℚ)) * C (k ! : ℚ)⁻¹ *
          ∏ t ∈ range k, (X - C (t : ℚ)) := by ring
    _ = _ := by rw [hC, one_mul]

lemma shiftBinom_comp_add_one (k : ℕ) :
    (shiftBinom k).comp (X + 1) = riseBinom k := by
  unfold shiftBinom riseBinom
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, Nat.cast_add, Nat.cast_one,
    map_add, map_one]
  ring

lemma riseBinom_sub_shiftBinom (k : ℕ) :
    riseBinom (k + 1) - shiftBinom (k + 1) = riseBinom k := by
  let P : ℚ[X] := ∏ t ∈ range k, (X + C ((t + 1 : ℕ) : ℚ))
  have hfac : (((k + 1)! : ℚ)⁻¹) = ((k + 1 : ℚ)⁻¹) * ((k ! : ℚ)⁻¹) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv]
  have hr : riseBinom (k + 1) =
      C ((k + 1 : ℚ)⁻¹) * C ((k ! : ℚ)⁻¹) * (P * (X + C ((k + 1 : ℕ) : ℚ))) := by
    dsimp only [riseBinom, P]
    rw [hfac, map_mul, Finset.prod_range_succ]
  have hs : shiftBinom (k + 1) =
      C ((k + 1 : ℚ)⁻¹) * C ((k ! : ℚ)⁻¹) * (P * X) := by
    dsimp only [shiftBinom, P]
    rw [hfac, map_mul, Finset.prod_range_succ']
    simp only [Nat.cast_zero, map_zero, add_zero]
  have hrk : riseBinom k = C ((k ! : ℚ)⁻¹) * P := rfl
  rw [hr, hs, hrk]
  have hk : (k + 1 : ℚ) ≠ 0 := by positivity
  have hC : C ((k + 1 : ℚ)⁻¹) * C ((k + 1 : ℕ) : ℚ) = 1 := by
    rw [Nat.cast_add, Nat.cast_one, ← map_mul, inv_mul_cancel₀ hk, map_one]
  calc
    C ((k + 1 : ℚ)⁻¹) * C ((k ! : ℚ)⁻¹) * (P * (X + C ((k + 1 : ℕ) : ℚ))) -
        C ((k + 1 : ℚ)⁻¹) * C ((k ! : ℚ)⁻¹) * (P * X)
      = (C ((k + 1 : ℚ)⁻¹) * C ((k + 1 : ℕ) : ℚ)) * (C ((k ! : ℚ)⁻¹) * P) := by ring
    _ = C ((k ! : ℚ)⁻¹) * P := by rw [hC, one_mul]

lemma X_dvd_fallBinom {k : ℕ} (hk : 1 ≤ k) : X ∣ fallBinom k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  unfold fallBinom
  rw [Finset.prod_range_succ']
  refine ⟨C ((k + 1)! : ℚ)⁻¹ * ∏ t ∈ range k, (X - C ((t + 1 : ℕ) : ℚ)), ?_⟩
  simp only [Nat.cast_zero, map_zero, sub_zero]
  ring

lemma X_dvd_shiftBinom {k : ℕ} (hk : 1 ≤ k) : X ∣ shiftBinom k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  unfold shiftBinom
  rw [Finset.prod_range_succ']
  refine ⟨C ((k + 1)! : ℚ)⁻¹ * ∏ t ∈ range k, (X + C ((t + 1 : ℕ) : ℚ)), ?_⟩
  simp only [Nat.cast_zero, map_zero, add_zero]
  ring

lemma bernLambda_riseBinom (b : ℕ) :
    bernLambda (riseBinom b) = ((b + 1 : ℚ)⁻¹) := by
  have hdiff : (shiftBinom (b + 1)).comp (X + 1) - shiftBinom (b + 1) = riseBinom b := by
    rw [shiftBinom_comp_add_one, riseBinom_sub_shiftBinom]
  rw [← hdiff, bernLambda_comp_add_one_sub]
  have hsh : shiftBinom (b + 1) = X * (C ((b + 1)! : ℚ)⁻¹ *
      ∏ t ∈ range b, (X + C ((t + 1 : ℕ) : ℚ))) := by
    unfold shiftBinom
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, map_zero, add_zero]
    ring
  rw [hsh, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, zero_mul, add_zero,
    Polynomial.eval_C, Polynomial.eval_prod]
  have hprod : (∏ t ∈ range b, ((0 : ℚ) + ((t + 1 : ℕ) : ℚ))) = (b ! : ℚ) := by
    have : ∀ n : ℕ, (∏ t ∈ range n, ((t + 1 : ℕ) : ℚ)) = (n ! : ℚ) := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]
    simpa using this b
  rw [hprod, Nat.factorial_succ, Nat.cast_mul, mul_inv]
  have hb : (b ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  push_cast
  field_simp [hb]

/-- Auxiliary identity `λ(C(X, i) * C(X + b, b)) = (-1)^i / (i + b + 1)`. -/
theorem bernLambda_fall_mul_rise (i b : ℕ) :
    bernLambda (fallBinom i * riseBinom b) = (-1 : ℚ) ^ i / ((i + b + 1 : ℕ) : ℚ) := by
  induction i generalizing b with
  | zero =>
    simp [fallBinom_zero, bernLambda_riseBinom, one_div]
  | succ i ih =>
    let Q := fallBinom (i + 1) * shiftBinom (b + 1)
    have hQdiff : Q.comp (X + 1) - Q =
        fallBinom i * riseBinom (b + 1) + fallBinom (i + 1) * riseBinom b := by
      dsimp [Q]
      rw [Polynomial.mul_comp, fallBinom_comp_add_one, shiftBinom_comp_add_one]
      have hsub := riseBinom_sub_shiftBinom b
      linear_combination fallBinom (i + 1) * hsub
    have hX2 : X * X ∣ Q :=
      mul_dvd_mul (X_dvd_fallBinom (Nat.succ_pos i)) (X_dvd_shiftBinom (Nat.succ_pos b))
    obtain ⟨R, hR⟩ := hX2
    have hQ0 : (Polynomial.derivative Q).eval 0 = 0 := by
      rw [hR, Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_X]
      simp
    have hsum0 : bernLambda (fallBinom i * riseBinom (b + 1)) +
        bernLambda (fallBinom (i + 1) * riseBinom b) = 0 := by
      rw [← map_add, ← hQdiff, bernLambda_comp_add_one_sub, hQ0]
    have hrec : bernLambda (fallBinom (i + 1) * riseBinom b) =
        -bernLambda (fallBinom i * riseBinom (b + 1)) := by linarith
    rw [hrec, ih (b + 1)]
    have heq : (i + (b + 1) + 1 : ℕ) = i + 1 + b + 1 := by omega
    rw [heq, pow_succ]
    ring

/-- Key pairing formula of Lemma 4 over `ℚ`:
`λ(C(X, i) * C(X + j - 1, j)) = (-1)^(i + 1) / ((i + j) * (i + j + 1))` for `j ≥ 1`. -/
theorem bernLambda_fall_mul_shift (i : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    bernLambda (fallBinom i * shiftBinom j) =
      (-1 : ℚ) ^ (i + 1) / (((i + j : ℕ) : ℚ) * ((i + j + 1 : ℕ) : ℚ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hsh : shiftBinom (k + 1) = riseBinom (k + 1) - riseBinom k := by
    rw [← riseBinom_sub_shiftBinom k]; ring
  rw [hsh, mul_sub, map_sub, bernLambda_fall_mul_rise, bernLambda_fall_mul_rise]
  have h1 : ((i + (k + 1) : ℕ) : ℚ) ≠ 0 := by positivity
  have h2 : ((i + (k + 1) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have heq : (i + k + 1 : ℕ) = i + (k + 1) := by omega
  rw [heq]
  field_simp [h1, h2]
  push_cast
  ring

lemma coeff_fallBinom_zero {i : ℕ} (hi : 1 ≤ i) : (fallBinom i).coeff 0 = 0 := by
  obtain ⟨R, hR⟩ := X_dvd_fallBinom hi
  rw [hR, Polynomial.coeff_X_mul_zero]

lemma coeff_shiftBinom_zero {j : ℕ} (hj : 1 ≤ j) : (shiftBinom j).coeff 0 = 0 := by
  obtain ⟨R, hR⟩ := X_dvd_shiftBinom hj
  rw [hR, Polynomial.coeff_X_mul_zero]

lemma natDegree_fallBinom (i : ℕ) : (fallBinom i).natDegree = i := by
  unfold fallBinom
  have hfac : (i ! : ℚ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))
  rw [Polynomial.natDegree_C_mul hfac]
  clear hfac
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.prod_range_succ, Polynomial.natDegree_mul]
    · rw [ih, Polynomial.natDegree_X_sub_C]
    · exact (Polynomial.monic_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C _)).ne_zero
    · exact (Polynomial.monic_X_sub_C _).ne_zero

lemma leadingCoeff_fallBinom (i : ℕ) : (fallBinom i).leadingCoeff = (i ! : ℚ)⁻¹ := by
  unfold fallBinom
  have hmon : (∏ t ∈ range i, (X - C (t : ℚ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C _)
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmon.leadingCoeff, mul_one]

lemma natDegree_shiftBinom (j : ℕ) : (shiftBinom j).natDegree = j := by
  unfold shiftBinom
  have hfac : (j ! : ℚ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  rw [Polynomial.natDegree_C_mul hfac]
  clear hfac
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, Polynomial.natDegree_mul]
    · rw [ih, Polynomial.natDegree_X_add_C]
    · exact (Polynomial.monic_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_add_C _)).ne_zero
    · exact (Polynomial.monic_X_add_C _).ne_zero

lemma leadingCoeff_shiftBinom (j : ℕ) : (shiftBinom j).leadingCoeff = (j ! : ℚ)⁻¹ := by
  unfold shiftBinom
  have hmon : (∏ t ∈ range j, (X + C (t : ℚ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_add_C _)
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmon.leadingCoeff, mul_one]

/-- Every coefficient of `fallBinom i` has denominator dividing `i!`. -/
lemma fallBinom_coeff_den_not_dvd {p : ℕ} [Fact p.Prime] {i : ℕ} (hi : i < p) (k : ℕ) :
    ¬ p ∣ ((fallBinom i).coeff k).den := by
  have hp : p.Prime := Fact.out
  have hfac : ¬ p ∣ i ! := not_dvd_factorial hp hi
  let P_int : ℤ[X] := ∏ t ∈ range i, (X - C (t : ℤ))
  have hmap : (∏ t ∈ range i, (X - C (t : ℚ))) = P_int.map (Int.castRingHom ℚ) := by
    simp [P_int, Polynomial.map_prod]
  have hcoeff : (fallBinom i).coeff k = ((P_int.coeff k : ℤ) : ℚ) / (i ! : ℚ) := by
    unfold fallBinom
    rw [hmap, Polynomial.coeff_C_mul, Polynomial.coeff_map, Int.coe_castRingHom, div_eq_inv_mul]
  rw [hcoeff]
  exact not_dvd_div_natCast_den (by simp [hp.not_dvd_one]) hfac

/-- Every coefficient of `shiftBinom j` has denominator dividing `j!`. -/
lemma shiftBinom_coeff_den_not_dvd {p : ℕ} [Fact p.Prime] {j : ℕ} (hj : j < p) (k : ℕ) :
    ¬ p ∣ ((shiftBinom j).coeff k).den := by
  have hp : p.Prime := Fact.out
  have hfac : ¬ p ∣ j ! := not_dvd_factorial hp hj
  let P_int : ℤ[X] := ∏ t ∈ range j, (X + C (t : ℤ))
  have hmap : (∏ t ∈ range j, (X + C (t : ℚ))) = P_int.map (Int.castRingHom ℚ) := by
    simp [P_int, Polynomial.map_prod]
  have hcoeff : (shiftBinom j).coeff k = ((P_int.coeff k : ℤ) : ℚ) / (j ! : ℚ) := by
    unfold shiftBinom
    rw [hmap, Polynomial.coeff_C_mul, Polynomial.coeff_map, Int.coe_castRingHom, div_eq_inv_mul]
  rw [hcoeff]
  exact not_dvd_div_natCast_den (by simp [hp.not_dvd_one]) hfac

end RationalPairing

section HankelInvertibility

/-- Partial-fraction nondegeneracy in `ZMod p`: the `h × h` matrix
`N_{a, b} = (-1)^(a+2) / ((a + b + 2) * (a + b + 3))` is nonsingular when `2 * h + 1 < p`. -/
theorem partialFractionMatrix_det_isUnit {p : ℕ} [Fact p.Prime] {h : ℕ} (hh : 2 * h + 1 < p) :
    IsUnit (Matrix.of (fun a b : Fin h =>
      ((-1 : ZMod p) ^ (a.val + 2)) *
        (((a.val + b.val + 2 : ℕ) : ZMod p) * ((a.val + b.val + 3 : ℕ) : ZMod p))⁻¹)).det := by
  have hp : p.Prime := Fact.out
  let N : Matrix (Fin h) (Fin h) (ZMod p) := Matrix.of (fun a b : Fin h =>
    ((-1 : ZMod p) ^ (a.val + 2)) *
      (((a.val + b.val + 2 : ℕ) : ZMod p) * ((a.val + b.val + 3 : ℕ) : ZMod p))⁻¹)
  rw [isUnit_iff_ne_zero]
  suffices hinj : ∀ c : Fin h → ZMod p, N.mulVec c = 0 → c = 0 by
    intro hd
    obtain ⟨c, hc0, hNc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    exact hc0 (hinj c hNc)
  intro c hc
  -- Form the numerator polynomial P(X) = ∑_{j=1}^h c_j ∏_{k ≠ j, j+1} (X + k)
  let Q : (ZMod p)[X] := ∏ k ∈ range (h + 1), (X + C ((k + 1 : ℕ) : ZMod p))
  let F : Fin h → (ZMod p)[X] := fun b =>
    ∏ k ∈ (range (h + 1)).filter (fun k => k ≠ b.val ∧ k ≠ b.val + 1),
      (X + C ((k + 1 : ℕ) : ZMod p))
  let P : (ZMod p)[X] := ∑ b : Fin h, C (c b) * F b
  have hQ_eq : ∀ b : Fin h,
      Q = (X + C ((b.val + 1 : ℕ) : ZMod p)) * (X + C ((b.val + 2 : ℕ) : ZMod p)) * F b := by
    intro b
    have h1 : b.val ∈ range (h + 1) := mem_range.mpr (by omega)
    have h2 : b.val + 1 ∈ (range (h + 1)).erase b.val :=
      mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
    have hfilt : ((range (h + 1)).erase b.val).erase (b.val + 1) =
        (range (h + 1)).filter (fun k => k ≠ b.val ∧ k ≠ b.val + 1) := by
      ext k; simp only [mem_erase, mem_filter, mem_range]; tauto
    dsimp [Q, F]
    rw [← Finset.mul_prod_erase _ _ h1, ← Finset.mul_prod_erase _ _ h2, hfilt, mul_assoc]
  have hP_eval_pos : ∀ a : Fin h, P.eval ((a.val + 1 : ℕ) : ZMod p) = 0 := by
    intro a
    have hrow : (N.mulVec c) a = 0 := congrFun hc a
    simp only [Matrix.mulVec, dotProduct, N, Matrix.of_apply] at hrow
    have hsign : (-1 : ZMod p) ^ (a.val + 2) ≠ 0 := pow_ne_zero _ (by simp)
    have hsum0 : (∑ b : Fin h,
        (((a.val + b.val + 2 : ℕ) : ZMod p) * ((a.val + b.val + 3 : ℕ) : ZMod p))⁻¹ * c b) = 0 := by
      have : (-1 : ZMod p) ^ (a.val + 2) * (∑ b : Fin h,
          (((a.val + b.val + 2 : ℕ) : ZMod p) * ((a.val + b.val + 3 : ℕ) : ZMod p))⁻¹ * c b) = 0 := by
        rw [Finset.mul_sum]; convert hrow using 1; refine Finset.sum_congr rfl fun b _ => ?_; ring
      exact (mul_eq_zero.mp this).resolve_left hsign
    have hP_eq_Q : P.eval ((a.val + 1 : ℕ) : ZMod p) =
        Q.eval ((a.val + 1 : ℕ) : ZMod p) * (∑ b : Fin h,
          (((a.val + b.val + 2 : ℕ) : ZMod p) * ((a.val + b.val + 3 : ℕ) : ZMod p))⁻¹ * c b) := by
      rw [Finset.mul_sum]
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hqb := congrArg (Polynomial.eval ((a.val + 1 : ℕ) : ZMod p)) (hQ_eq b)
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hqb
      have hd1 : ((a.val + 1 : ℕ) : ZMod p) + ((b.val + 1 : ℕ) : ZMod p) =
          ((a.val + b.val + 2 : ℕ) : ZMod p) := by push_cast; ring
      have hd2 : ((a.val + 1 : ℕ) : ZMod p) + ((b.val + 2 : ℕ) : ZMod p) =
          ((a.val + b.val + 3 : ℕ) : ZMod p) := by push_cast; ring
      rw [hd1, hd2] at hqb
      have hne1 : ((a.val + b.val + 2 : ℕ) : ZMod p) ≠ 0 := by
        intro hz
        have hdvd := (ZMod.natCast_eq_zero_iff _ p).mp hz
        have := Nat.le_of_dvd (by omega) hdvd; omega
      have hne2 : ((a.val + b.val + 3 : ℕ) : ZMod p) ≠ 0 := by
        intro hz
        have hdvd := (ZMod.natCast_eq_zero_iff _ p).mp hz
        have := Nat.le_of_dvd (by omega) hdvd; omega
      rw [hqb]
      field_simp [hne1, hne2]
    rw [hP_eq_Q, hsum0, mul_zero]
  have hP_deg : P.natDegree < h ∨ P = 0 := by
    by_cases hP0 : P = 0
    · exact Or.inr hP0
    · left
      have hle : P.natDegree ≤ h - 1 := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun b _ => ?_⟩
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        have hFdeg : (F b).natDegree ≤ h - 1 := by
          refine (Polynomial.natDegree_prod_le _ _).trans ?_
          have hcard : ((range (h + 1)).filter (fun k => k ≠ b.val ∧ k ≠ b.val + 1)).card =
              h - 1 := by
            have hfilt : (range (h + 1)).filter (fun k => k ≠ b.val ∧ k ≠ b.val + 1) =
                ((range (h + 1)).erase b.val).erase (b.val + 1) := by
              ext k; simp only [mem_erase, mem_filter, mem_range]; tauto
            rw [hfilt, Finset.card_erase_of_mem (mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩),
              Finset.card_erase_of_mem (mem_range.mpr (by omega)), Finset.card_range]
            omega
          exact le_of_eq (calc
            (∑ k ∈ (range (h + 1)).filter (fun k => k ≠ b.val ∧ k ≠ b.val + 1),
                (X + C ((k + 1 : ℕ) : ZMod p)).natDegree)
              = ∑ _k ∈ (range (h + 1)).filter (fun k => k ≠ b.val ∧ k ≠ b.val + 1), 1 :=
                Finset.sum_congr rfl fun _ _ => Polynomial.natDegree_X_add_C _
            _ = h - 1 := by simp [hcard])
        exact hFdeg
      have hh_pos : 0 < h := by
        by_contra h0
        have : h = 0 := by omega
        subst this
        exact hP0 (by simp [P])
      omega
  have hP_zero : P = 0 := by
    by_contra hP0
    have hdeg_lt : P.natDegree < h := hP_deg.resolve_right hP0
    let rootsSet : Finset (ZMod p) := Finset.univ.image (fun a : Fin h => ((a.val + 1 : ℕ) : ZMod p))
    have hinj_r : Function.Injective (fun a : Fin h => ((a.val + 1 : ℕ) : ZMod p)) := by
      intro a₁ a₂ heq
      have h1 : a₁.val + 1 < p := by omega
      have h2 : a₂.val + 1 < p := by omega
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
      exact Fin.ext (by omega)
    have hcard : rootsSet.card = h := by
      rw [Finset.card_image_of_injective _ hinj_r, Finset.card_fin]
    have hsub : rootsSet.val ⊆ P.roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      obtain ⟨a, _, rfl⟩ := hx
      exact (Polynomial.mem_roots hP0).mpr (hP_eval_pos a)
    have hle := Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
    have hroots := Polynomial.card_roots' P
    simp only [Finset.card_def] at hcard
    omega
  -- Evaluate P = 0 successively at -1, -2, ..., -h to kill c_0, c_1, ..., c_{h-1}
  suffices hzero : ∀ n : ℕ, ∀ (hn : n < h), c ⟨n, hn⟩ = 0 by
    ext ⟨n, hn⟩; exact hzero n hn
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hEv := congrArg (Polynomial.eval (-((n + 1 : ℕ) : ZMod p))) hP_zero
    simp only [P, Polynomial.eval_zero, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C] at hEv
    have hsingle : (∑ b : Fin h, c b * (F b).eval (-((n + 1 : ℕ) : ZMod p))) =
        c ⟨n, hn⟩ * (F ⟨n, hn⟩).eval (-((n + 1 : ℕ) : ZMod p)) := by
      refine Finset.sum_eq_single (⟨n, hn⟩ : Fin h) ?_ (by simp)
      intro b _ hbne
      by_cases hlt : b.val < n
      · rw [ih b.val hlt b.isLt, zero_mul]
      · have hgt : n < b.val := by
          have : b.val ≠ n := fun h => hbne (Fin.ext h)
          omega
        -- Then k = n lies in the filter of F b, so (X + (n+1)) divides F b and vanishes at -(n+1)
        have hmem : n ∈ (range (h + 1)).filter (fun k => k ≠ b.val ∧ k ≠ b.val + 1) := by
          simp only [mem_filter, mem_range]; omega
        have hF0 : (F b).eval (-((n + 1 : ℕ) : ZMod p)) = 0 := by
          dsimp [F]
          rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero hmem (by simp)
        rw [hF0, mul_zero]
    rw [hsingle] at hEv
    have hFne : (F ⟨n, hn⟩).eval (-((n + 1 : ℕ) : ZMod p)) ≠ 0 := by
      dsimp [F]
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
      simp only [mem_filter, mem_range] at hk
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      intro hz
      have hkn : ((k + 1 : ℕ) : ZMod p) = ((n + 1 : ℕ) : ZMod p) := by
        linear_combination hz
      have h1 : k + 1 < p := by omega
      have h2 : n + 1 < p := by omega
      have hv := congrArg ZMod.val hkn
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
      exact hk.2.1 (by omega)
    exact (mul_eq_zero.mp hEv).resolve_right hFne

/-- **Lemma 4 (full matrix)**: For prime `p ≥ 5` and `2 * h + 1 < p`, the `h × h` matrix
`(B_{i+j})_{1 ≤ i, j ≤ h}` is invertible over `ZMod p`. -/
theorem bernoulliFullMatrix_det_isUnit {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {h : ℕ} (hh : 2 * h + 1 < p) :
    IsUnit (Matrix.of (fun a b : Fin h => bernoulliMod p (a.val + b.val + 2))).det := by
  have hp : p.Prime := Fact.out
  let M : Matrix (Fin h) (Fin h) (ZMod p) :=
    Matrix.of (fun a b : Fin h => bernoulliMod p (a.val + b.val + 2))
  let L : Matrix (Fin h) (Fin h) (ZMod p) :=
    Matrix.of (fun a r : Fin h => ratToZMod p ((fallBinom (a.val + 1)).coeff (r.val + 1)))
  let R : Matrix (Fin h) (Fin h) (ZMod p) :=
    Matrix.of (fun s b : Fin h => ratToZMod p ((shiftBinom (b.val + 1)).coeff (s.val + 1)))
  let N : Matrix (Fin h) (Fin h) (ZMod p) := Matrix.of (fun a b : Fin h =>
    ((-1 : ZMod p) ^ (a.val + 2)) *
      (((a.val + b.val + 2 : ℕ) : ZMod p) * ((a.val + b.val + 3 : ℕ) : ZMod p))⁻¹)
  have hLMR : L * M * R = N := by
    ext a b
    -- Compute (L * M * R) a b by reducing the rational identity bernLambda_fall_mul_shift
    have ha : a.val + 1 < p := by omega
    have hb : b.val + 1 < p := by omega
    have hpair := bernLambda_fall_mul_shift (a.val + 1) (j := b.val + 1) (Nat.succ_pos b.val)
    -- Express fallBinom (a+1) * shiftBinom (b+1) as a double sum over 1..h
    have hfall_eq : fallBinom (a.val + 1) =
        ∑ r : Fin h, monomial (r.val + 1) ((fallBinom (a.val + 1)).coeff (r.val + 1)) := by
      ext k
      rw [Polynomial.finsetSum_coeff]
      rcases k with _ | k
      · rw [coeff_fallBinom_zero (Nat.succ_pos _)]
        symm
        exact Finset.sum_eq_zero fun r _ => by simp
      · by_cases hk : k < h
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro r _ hr
            have : r.val ≠ k := fun he => hr (Fin.ext he)
            simp [Polynomial.coeff_monomial, this]
          · simp
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_fallBinom]; omega)]
          symm
          exact Finset.sum_eq_zero fun r _ => by
            simp only [Polynomial.coeff_monomial]
            split_ifs with heq
            · omega
            · rfl
    have hshift_eq : shiftBinom (b.val + 1) =
        ∑ s : Fin h, monomial (s.val + 1) ((shiftBinom (b.val + 1)).coeff (s.val + 1)) := by
      ext k
      rw [Polynomial.finsetSum_coeff]
      rcases k with _ | k
      · rw [coeff_shiftBinom_zero (Nat.succ_pos _)]
        symm
        exact Finset.sum_eq_zero fun s _ => by simp
      · by_cases hk : k < h
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro s _ hs
            have : s.val ≠ k := fun he => hs (Fin.ext he)
            simp [Polynomial.coeff_monomial, this]
          · simp
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_shiftBinom]; omega)]
          symm
          exact Finset.sum_eq_zero fun s _ => by
            simp only [Polynomial.coeff_monomial]
            split_ifs with heq
            · omega
            · rfl
    have hprod_rat : bernLambda (fallBinom (a.val + 1) * shiftBinom (b.val + 1)) =
        ∑ r : Fin h, ∑ s : Fin h,
          ((fallBinom (a.val + 1)).coeff (r.val + 1) * bernoulli (r.val + s.val + 2)) *
            (shiftBinom (b.val + 1)).coeff (s.val + 1) := by
      conv_lhs => rw [hfall_eq, hshift_eq]
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Polynomial.monomial_mul_monomial, bernLambda_monomial]
      have : r.val + 1 + (s.val + 1) = r.val + s.val + 2 := by omega
      rw [this]; ring
    have hLMR_expand : (L * M * R) a b =
        ∑ r : Fin h, ∑ s : Fin h, L a r * M r s * R s b := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hLHS_mod2 : ratToZMod p (bernLambda (fallBinom (a.val + 1) * shiftBinom (b.val + 1))) =
        (L * M * R) a b := by
      rw [hLMR_expand, hprod_rat]
      have hterm_nd : ∀ r s : Fin h, ¬ p ∣ (((fallBinom (a.val + 1)).coeff (r.val + 1) *
          bernoulli (r.val + s.val + 2)) * (shiftBinom (b.val + 1)).coeff (s.val + 1)).den :=
        fun r s => not_dvd_mul_den (not_dvd_mul_den (fallBinom_coeff_den_not_dvd ha _)
          (bernoulli_den_not_dvd hp5 (by omega))) (shiftBinom_coeff_den_not_dvd hb _)
      rw [ratToZMod_sum _ _ (fun r _ => not_dvd_sum_den _ _ (fun s _ => hterm_nd r s))]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [ratToZMod_sum _ _ (fun s _ => hterm_nd r s)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [ratToZMod_mul (not_dvd_mul_den (fallBinom_coeff_den_not_dvd ha _)
          (bernoulli_den_not_dvd hp5 (by omega))) (shiftBinom_coeff_den_not_dvd hb _),
        ratToZMod_mul (fallBinom_coeff_den_not_dvd ha _) (bernoulli_den_not_dvd hp5 (by omega))]
      rfl
    have hRHS_mod : ratToZMod p (bernLambda (fallBinom (a.val + 1) * shiftBinom (b.val + 1))) =
        N a b := by
      rw [hpair]
      have hd1 : ¬ p ∣ (a.val + b.val + 2) := fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega
      have hd2 : ¬ p ∣ (a.val + b.val + 3) := fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega
      have hd12 : ¬ p ∣ ((a.val + b.val + 2) * (a.val + b.val + 3)) :=
        fun hd => (hp.dvd_mul.mp hd).elim hd1 hd2
      have hdiv : (-1 : ℚ) ^ (a.val + 1 + 1) /
          (((a.val + 1 + (b.val + 1) : ℕ) : ℚ) * ((a.val + 1 + (b.val + 1) + 1 : ℕ) : ℚ)) =
          (((-1 : ℤ) ^ (a.val + 2) : ℤ) : ℚ) /
            (((a.val + b.val + 2) * (a.val + b.val + 3) : ℕ) : ℚ) := by
        have h1 : a.val + 1 + (b.val + 1) = a.val + b.val + 2 := by omega
        rw [h1]; push_cast; ring
      rw [ratToZMod_eq_div _ _ hd12 hdiv]
      simp only [N, Matrix.of_apply, Int.cast_pow, Int.cast_neg, Int.cast_one, Nat.cast_mul]
    rw [← hLHS_mod2, hRHS_mod]
  have hN : IsUnit N.det := partialFractionMatrix_det_isUnit hh
  rw [← hLMR, Matrix.det_mul, Matrix.det_mul] at hN
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hN)

/-- **Lemma 4 (unshifted Bernoulli Hankel block `C`)**: For prime `p ≥ 5` and `2 * h + 1 < p`,
`C = (B_{2(a+b+1)})_{0 ≤ a, b < (h+1)/2}` is invertible over `ZMod p`. -/
theorem bernoulliBlock_base_det_isUnit {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {h : ℕ} (hh : 2 * h + 1 < p) :
    IsUnit (Matrix.of (fun a b : Fin ((h + 1) / 2) =>
      bernoulliMod p (2 * (a.val + b.val + 1)))).det := by
  let D := (h + 1) / 2
  let F := h / 2
  let M : Matrix (Fin h) (Fin h) (ZMod p) :=
    Matrix.of (fun a b : Fin h => bernoulliMod p (a.val + b.val + 2))
  let C : Matrix (Fin D) (Fin D) (ZMod p) :=
    Matrix.of (fun a b : Fin D => bernoulliMod p (2 * (a.val + b.val + 1)))
  let C' : Matrix (Fin F) (Fin F) (ZMod p) :=
    Matrix.of (fun a b : Fin F => bernoulliMod p (2 * (a.val + b.val + 2)))
  let e : Fin D ⊕ Fin F ≃ Fin h :=
    { toFun := Sum.elim (fun a => ⟨2 * a.val, by omega⟩) (fun a => ⟨2 * a.val + 1, by omega⟩)
      invFun := fun i =>
        if hi : i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by omega⟩
        else Sum.inr ⟨i.val / 2, by omega⟩
      left_inv := fun x => by
        rcases x with a | a
        · dsimp only [Sum.elim]
          split_ifs with h0
          · apply congrArg Sum.inl; apply Fin.ext; dsimp; omega
          · omega
        · dsimp only [Sum.elim]
          split_ifs with h0
          · omega
          · apply congrArg Sum.inr; apply Fin.ext; dsimp; omega
      right_inv := fun i => by
        dsimp only
        split_ifs with hi
        · apply Fin.ext; dsimp; omega
        · apply Fin.ext; dsimp; omega }
  have hblock : M.submatrix e e = Matrix.fromBlocks C 0 0 C' := by
    ext x y
    rcases x with a | a <;> rcases y with b | b <;>
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, e,
        Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, M, C, C', Matrix.of_apply]
    · congr 1; omega
    · exact bernoulliMod_eq_zero_of_odd p ⟨a.val + b.val + 1, by omega⟩ (by omega)
    · exact bernoulliMod_eq_zero_of_odd p ⟨a.val + b.val + 1, by omega⟩ (by omega)
    · congr 1; omega
  have hdet_eq : M.det = C.det * C'.det := by
    have h1 := Matrix.det_submatrix_equiv_self e M
    rw [hblock, Matrix.det_fromBlocks_zero₁₂] at h1
    exact h1.symm
  have hM : IsUnit M.det := bernoulliFullMatrix_det_isUnit hp5 hh
  rw [hdet_eq] at hM
  exact isUnit_of_mul_isUnit_left hM

/-- **Lemma 4 (shifted Bernoulli Hankel block `C⁺`)**: For prime `p ≥ 5` and `2 * h + 1 < p`,
`C⁺ = (B_{2(a+b+2)})_{0 ≤ a, b < h/2}` is invertible over `ZMod p`. -/
theorem bernoulliBlock_shift_det_isUnit {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {h : ℕ} (hh : 2 * h + 1 < p) :
    IsUnit (Matrix.of (fun a b : Fin (h / 2) =>
      bernoulliMod p (2 * (a.val + b.val + 2)))).det := by
  let D := (h + 1) / 2
  let F := h / 2
  let M : Matrix (Fin h) (Fin h) (ZMod p) :=
    Matrix.of (fun a b : Fin h => bernoulliMod p (a.val + b.val + 2))
  let C : Matrix (Fin D) (Fin D) (ZMod p) :=
    Matrix.of (fun a b : Fin D => bernoulliMod p (2 * (a.val + b.val + 1)))
  let C' : Matrix (Fin F) (Fin F) (ZMod p) :=
    Matrix.of (fun a b : Fin F => bernoulliMod p (2 * (a.val + b.val + 2)))
  let e : Fin D ⊕ Fin F ≃ Fin h :=
    { toFun := Sum.elim (fun a => ⟨2 * a.val, by omega⟩) (fun a => ⟨2 * a.val + 1, by omega⟩)
      invFun := fun i =>
        if hi : i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by omega⟩
        else Sum.inr ⟨i.val / 2, by omega⟩
      left_inv := fun x => by
        rcases x with a | a
        · dsimp only [Sum.elim]
          split_ifs with h0
          · apply congrArg Sum.inl; apply Fin.ext; dsimp; omega
          · omega
        · dsimp only [Sum.elim]
          split_ifs with h0
          · omega
          · apply congrArg Sum.inr; apply Fin.ext; dsimp; omega
      right_inv := fun i => by
        dsimp only
        split_ifs with hi
        · apply Fin.ext; dsimp; omega
        · apply Fin.ext; dsimp; omega }
  have hblock : M.submatrix e e = Matrix.fromBlocks C 0 0 C' := by
    ext x y
    rcases x with a | a <;> rcases y with b | b <;>
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, e,
        Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, M, C, C', Matrix.of_apply]
    · congr 1; omega
    · exact bernoulliMod_eq_zero_of_odd p ⟨a.val + b.val + 1, by omega⟩ (by omega)
    · exact bernoulliMod_eq_zero_of_odd p ⟨a.val + b.val + 1, by omega⟩ (by omega)
    · congr 1; omega
  have hdet_eq : M.det = C.det * C'.det := by
    have h1 := Matrix.det_submatrix_equiv_self e M
    rw [hblock, Matrix.det_fromBlocks_zero₁₂] at h1
    exact h1.symm
  have hM : IsUnit M.det := bernoulliFullMatrix_det_isUnit hp5 hh
  rw [hdet_eq] at hM
  exact isUnit_of_mul_isUnit_right hM

end HankelInvertibility

end Seki
