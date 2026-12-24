import BernoulliHankel
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Generating-function convolution and moment identities for Genocchi and Euler numbers

We define the Genocchi numbers `genocchi` and Euler numbers `eulerNumber`, establish their
`p`-integrality and the base-2 Wieferich congruence for `G_{p-1}`, prove the pole-free
exponential-generating-function convolution identities for `g(t) = tanh(t/2)` and
`f(t) = sech(t) + tanh(t)` over `PowerSeries ℚ[X]`, and deduce the shifted moment identity (5)
over `ZMod p`.
-/

namespace Seki
open Finset Polynomial
open scoped Nat

section GenocchiAndEuler

/-- The Genocchi numbers `G_n = 2 (1 - 2^n) B_n`. -/
def genocchi (n : ℕ) : ℚ :=
  2 * (1 - (2 : ℚ) ^ n) * bernoulli n

lemma genocchi_zero : genocchi 0 = 0 := by simp [genocchi]

lemma genocchi_one : genocchi 1 = 1 := by norm_num [genocchi]

lemma genocchi_two : genocchi 2 = -1 := by norm_num [genocchi]

lemma genocchi_eq_zero_of_odd {n : ℕ} (hodd : Odd n) (hn : 1 < n) : genocchi n = 0 := by
  simp [genocchi, bernoulli_eq_zero_of_odd hodd hn]

/-- For prime `p ≥ 5`, `genocchi n` is `p`-integral for every `n ≤ p - 1`. -/
theorem genocchi_den_not_dvd {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {n : ℕ} (hn : n ≤ p - 1) :
    ¬ p ∣ (genocchi n).den := by
  have hp : p.Prime := Fact.out
  by_cases hlt : n ≤ p - 2
  · unfold genocchi
    refine not_dvd_mul_den ?_ (bernoulli_den_not_dvd hp5 hlt)
    have hint : (2 * (1 - (2 : ℚ) ^ n)) = ((2 * (1 - (2 : ℤ) ^ n) : ℤ) : ℚ) := by push_cast; rfl
    rw [hint, Rat.den_intCast]
    exact hp.not_dvd_one
  · have hneq : n = p - 1 := by omega
    subst hneq
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
      have := Nat.le_of_dvd (by decide) hd
      omega
    have hflt : ((2 : ZMod p) ^ (p - 1)) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
    have hpow_ge : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
    have hdvd : p ∣ 2 ^ (p - 1) - 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      rw [Nat.cast_sub hpow_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hflt, sub_self]
    obtain ⟨q, hq⟩ := hdvd
    have hqQ : (1 - (2 : ℚ) ^ (p - 1)) = -(q : ℚ) * (p : ℚ) := by
      have h1 : (2 ^ (p - 1) : ℕ) = 1 + p * q := by omega
      have h2 : ((2 : ℚ) ^ (p - 1)) = 1 + (p : ℚ) * (q : ℚ) := by exact_mod_cast h1
      linarith
    have hG : genocchi (p - 1) = (-2 * (q : ℚ)) * ((p : ℚ) * bernoulli (p - 1)) := by
      unfold genocchi
      rw [hqQ]
      ring
    rw [hG]
    refine not_dvd_mul_den ?_ (prime_mul_bernoulli_pred_mod hp5).1
    have hint : (-2 * (q : ℚ)) = ((-2 * (q : ℤ) : ℤ) : ℚ) := by push_cast; rfl
    rw [hint, Rat.den_intCast]
    exact hp.not_dvd_one

/-- Reduction of `genocchi n` to `ZMod p`. -/
def genocchiMod (p n : ℕ) : ZMod p :=
  ratToZMod p (genocchi n)

lemma genocchiMod_two {p : ℕ} : genocchiMod p 2 = -1 := by
  simp [genocchiMod, genocchi_two, ratToZMod_neg, ratToZMod_one]

lemma genocchiMod_two_ne_zero {p : ℕ} [Fact p.Prime] :
    genocchiMod p 2 ≠ 0 := by
  rw [genocchiMod_two, neg_ne_zero]
  exact one_ne_zero

lemma genocchiMod_eq_zero_of_bernoulliMod_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {n : ℕ} (hn : n ≤ p - 2) (hB : bernoulliMod p n = 0) :
    genocchiMod p n = 0 := by
  unfold genocchiMod genocchi
  have hint : (2 * (1 - (2 : ℚ) ^ n)) = ((2 * (1 - (2 : ℤ) ^ n) : ℤ) : ℚ) := by push_cast; rfl
  have h1 : ¬ p ∣ (2 * (1 - (2 : ℚ) ^ n)).den := by
    rw [hint, Rat.den_intCast]; exact (Fact.out : p.Prime).not_dvd_one
  rw [ratToZMod_mul h1 (bernoulli_den_not_dvd hp5 hn)]
  change ratToZMod p _ * bernoulliMod p n = 0
  rw [hB, mul_zero]

/-- Base-2 Wieferich characterization: for prime `p ≥ 5`,
`G_{p-1} ≡ 0 (mod p)` if and only if `p^2 ∣ 2^(p-1) - 1`. -/
theorem genocchiMod_pred_eq_zero_iff_wieferich {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    genocchiMod p (p - 1) = 0 ↔ p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hflt : ((2 : ZMod p) ^ (p - 1)) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hpow_ge : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
  have hdvd : p ∣ 2 ^ (p - 1) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_sub hpow_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hflt, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have hqQ : (1 - (2 : ℚ) ^ (p - 1)) = -(q : ℚ) * (p : ℚ) := by
    have h1 : (2 ^ (p - 1) : ℕ) = 1 + p * q := by omega
    have h2 : ((2 : ℚ) ^ (p - 1)) = 1 + (p : ℚ) * (q : ℚ) := by exact_mod_cast h1
    linarith
  have hG : genocchi (p - 1) = (-2 * (q : ℚ)) * ((p : ℚ) * bernoulli (p - 1)) := by
    unfold genocchi; rw [hqQ]; ring
  have hint : (-2 * (q : ℚ)) = ((-2 * (q : ℤ) : ℤ) : ℚ) := by push_cast; rfl
  have h1 : ¬ p ∣ (-2 * (q : ℚ)).den := by rw [hint, Rat.den_intCast]; exact hp.not_dvd_one
  have hmod : genocchiMod p (p - 1) = (2 : ZMod p) * (q : ZMod p) := by
    unfold genocchiMod
    rw [hG, ratToZMod_mul h1 (prime_mul_bernoulli_pred_mod hp5).1,
      (prime_mul_bernoulli_pred_mod hp5).2, hint, ratToZMod_intCast]
    push_cast
    ring
  rw [hmod, mul_eq_zero, or_iff_right h2ne, ZMod.natCast_eq_zero_iff, hq, sq,
    Nat.mul_dvd_mul_iff_left hp.pos]

/-- Non-recursive `Nat.rec` prefix table for the Euler numbers `E_k` (`k ≤ n`). -/
def eulerSeq : ℕ → ℕ → ℤ :=
  Nat.rec (fun _ => 1) fun n prev =>
    let val := -(∑ k : Fin (n + 1), if Even (n + 1 - k.val) then
        ((Nat.choose (n + 1) k.val : ℕ) : ℤ) * prev k.val
      else 0)
    fun k => if k ≤ n then prev k else val

/-- The Euler numbers `E_n ∈ ℤ` defined by `sech t = ∑ E_n t^n / n!`, via structural recursion
satisfying `E_0 = 1` and `E_n = -∑_{k < n, Even (n - k)} C(n, k) E_k` for `n ≥ 1`. -/
def eulerNumber (n : ℕ) : ℤ := eulerSeq n n

private lemma eulerSeq_eq {m n k : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    eulerSeq n k = eulerSeq m k := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; rfl
  | succ n ih =>
    by_cases hmeq : m = n + 1
    · subst hmeq; rfl
    · have hmn' : m ≤ n := by omega
      have hkn : k ≤ n := by omega
      simp only [eulerSeq, ite_eq_left hkn]
      exact ih hmn'

lemma eulerNumber_zero : eulerNumber 0 = 1 := rfl

lemma eulerNumber_succ (n : ℕ) :
    eulerNumber (n + 1) =
      -(∑ k : Fin (n + 1), if Even (n + 1 - k.val) then
          ((Nat.choose (n + 1) k.val : ℕ) : ℤ) * eulerNumber k.val
        else 0) := by
  have hstep : eulerSeq (n + 1) (n + 1) =
      -(∑ k : Fin (n + 1), if Even (n + 1 - k.val) then
          ((Nat.choose (n + 1) k.val : ℕ) : ℤ) * eulerSeq n k.val
        else 0) := by
    change (if n + 1 ≤ n then eulerSeq n (n + 1) else
      -(∑ k : Fin (n + 1), if Even (n + 1 - k.val) then
          ((Nat.choose (n + 1) k.val : ℕ) : ℤ) * eulerSeq n k.val
        else 0)) = _
    rw [ite_eq_right (by omega : ¬ n + 1 ≤ n)]
  change eulerSeq (n + 1) (n + 1) = _
  rw [hstep]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · rw [eulerSeq_eq le_rfl (by omega : k.val ≤ n)]; rfl
  · rfl

lemma eulerNumber_one : eulerNumber 1 = 0 := by
  rw [eulerNumber_succ 0]
  simp

lemma eulerNumber_two : eulerNumber 2 = -1 := by
  rw [eulerNumber_succ 1]
  simp [Fin.sum_univ_succ, eulerNumber_zero]

lemma eulerNumber_eq_zero_of_odd {n : ℕ} (hodd : Odd n) : eulerNumber n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · exact absurd hodd (by decide)
    · rw [eulerNumber_succ, neg_eq_zero]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with hev
      · have hk_odd : Odd k.val := by
          obtain ⟨a, ha⟩ := hodd
          obtain ⟨b, hb⟩ := hev
          refine ⟨a - b, ?_⟩
          omega
        rw [ih k.val k.isLt hk_odd, mul_zero]
      · rfl

lemma sum_choose_even_eulerNumber (n : ℕ) :
    (∑ k ∈ range (n + 1), if Even (n - k) then ((n.choose k : ℕ) : ℤ) * eulerNumber k else 0) =
      if n = 0 then 1 else 0 := by
  rcases n with _ | n
  · simp [eulerNumber_zero]
  · rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_self, Nat.cast_one, one_mul,
      ite_eq_left Even.zero, ← Fin.sum_univ_eq_sum_range, eulerNumber_succ, add_neg_cancel,
      ite_eq_right (Nat.succ_ne_zero n)]

lemma eulerNumber_two_mod_ne_zero {p : ℕ} [Fact p.Prime] :
    ((eulerNumber 2 : ℤ) : ZMod p) ≠ 0 := by
  rw [eulerNumber_two]
  simp

end GenocchiAndEuler

section RationalCoeffs

/-- Rational coefficient `[t^i] tanh(t/2)`. -/
def gCoeff (i : ℕ) : ℚ :=
  if i = 0 then 0 else -genocchi (i + 1) / ((i + 1)! : ℚ)

/-- Rational coefficient `[t^i] (sech t + tanh t)`. -/
def eCoeff (i : ℕ) : ℚ :=
  (eulerNumber i : ℚ) / (i ! : ℚ) + (2 : ℚ) ^ i * gCoeff i

lemma gCoeff_zero : gCoeff 0 = 0 := by simp [gCoeff]

lemma gCoeff_one : gCoeff 1 = 1 / 2 := by
  simp [gCoeff, genocchi_two]

lemma gCoeff_even {i : ℕ} (hev : Even i) : gCoeff i = 0 := by
  rcases i with _ | i
  · exact gCoeff_zero
  · have hodd : Odd (i + 2) := by
      obtain ⟨k, hk⟩ := hev
      exact ⟨k, by omega⟩
    simp [gCoeff, genocchi_eq_zero_of_odd hodd (by omega)]

lemma gCoeff_odd_eq {j : ℕ} (hj : 2 ≤ j) :
    gCoeff (j - 1) = -genocchi j / (j ! : ℚ) := by
  have hj1 : j - 1 ≠ 0 := by omega
  have hj2 : j - 1 + 1 = j := by omega
  simp [gCoeff, hj1, hj2]

lemma eCoeff_even {i : ℕ} (hev : Even i) :
    eCoeff i = (eulerNumber i : ℚ) / (i ! : ℚ) := by
  simp [eCoeff, gCoeff_even hev]

lemma eCoeff_odd {i : ℕ} (hodd : Odd i) :
    eCoeff i = (2 : ℚ) ^ i * gCoeff i := by
  simp [eCoeff, eulerNumber_eq_zero_of_odd hodd]

lemma gCoeff_den_not_dvd {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {i : ℕ} (hi : i ≤ p - 2) :
    ¬ p ∣ (gCoeff i).den := by
  have hp : p.Prime := Fact.out
  rcases i with _ | i
  · simp [gCoeff, hp.not_dvd_one]
  · unfold gCoeff
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hfac : ¬ p ∣ (i + 2)! := not_dvd_factorial hp (by omega)
    have hg : ¬ p ∣ (-genocchi (i + 2)).den := by
      simpa using genocchi_den_not_dvd hp5 (by omega : i + 2 ≤ p - 1)
    exact not_dvd_div_natCast_den hg hfac

lemma eCoeff_den_not_dvd {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {i : ℕ} (hi : i ≤ p - 1) :
    ¬ p ∣ (eCoeff i).den := by
  have hp : p.Prime := Fact.out
  rcases Nat.even_or_odd i with hev | hodd
  · rw [eCoeff_even hev]
    have hfac : ¬ p ∣ i ! := not_dvd_factorial hp (by omega)
    exact not_dvd_div_natCast_den (by simp [hp.not_dvd_one]) hfac
  · rw [eCoeff_odd hodd]
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    have hle : i ≤ p - 2 := by
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨m, hm⟩ := hp_odd
      omega
    have hpow : ¬ p ∣ ((2 : ℚ) ^ i).den := by
      have : ((2 : ℚ) ^ i) = ((2 ^ i : ℕ) : ℚ) := by push_cast; rfl
      rw [this]; simp [hp.not_dvd_one]
    exact not_dvd_mul_den hpow (gCoeff_den_not_dvd hp5 hle)

end RationalCoeffs

section PowerSeriesIdentities

/-- Scaled exponential `E(c) = ∑ (c^n / n!) t^n` in `PowerSeries ℚ[X]`. -/
noncomputable def expPoly (c : ℚ[X]) : PowerSeries ℚ[X] :=
  PowerSeries.mk fun n => Polynomial.C (n ! : ℚ)⁻¹ * c ^ n

lemma coeff_expPoly (c : ℚ[X]) (n : ℕ) :
    PowerSeries.coeff n (expPoly c) = Polynomial.C (n ! : ℚ)⁻¹ * c ^ n := by
  simp [expPoly]

lemma constantCoeff_expPoly (c : ℚ[X]) :
    PowerSeries.constantCoeff (expPoly c) = 1 := by
  simp [expPoly]

lemma coeff_succ_X_mul_ps {R : Type*} [CommSemiring R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i PowerSeries.X * PowerSeries.coeff j f),
    Finset.sum_eq_single 1]
  · simp [PowerSeries.coeff_X]
  · intro k _ hk
    simp [PowerSeries.coeff_X, hk]
  · intro h; exact absurd (mem_range.mpr (by omega)) h

lemma expPoly_zero : expPoly 0 = 1 := by
  refine PowerSeries.ext fun n => ?_
  rcases n with _ | n <;> simp [coeff_expPoly]

lemma expPoly_add (a b : ℚ[X]) : expPoly a * expPoly b = expPoly (a + b) := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_mul, coeff_expPoly, add_pow, Finset.mul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (expPoly a) * PowerSeries.coeff j (expPoly b))]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [coeff_expPoly]
  have hchoose : (n.choose k : ℚ) * (n ! : ℚ)⁻¹ = (k ! : ℚ)⁻¹ * ((n - k)! : ℚ)⁻¹ := by
    have h1 := Nat.choose_mul_factorial_mul_factorial hkle
    have h2 : (n.choose k : ℚ) * (k ! : ℚ) * ((n - k)! : ℚ) = (n ! : ℚ) := by exact_mod_cast h1
    have hn0 : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hk0 : (k ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk0 : ((n - k)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    field_simp [hn0, hk0, hnk0]
    linarith
  calc
    Polynomial.C (k ! : ℚ)⁻¹ * a ^ k * (Polynomial.C ((n - k)! : ℚ)⁻¹ * b ^ (n - k))
        = Polynomial.C ((k ! : ℚ)⁻¹ * ((n - k)! : ℚ)⁻¹) * (a ^ k * b ^ (n - k)) := by
          rw [map_mul]; ring
    _ = Polynomial.C ((n.choose k : ℚ) * (n ! : ℚ)⁻¹) * (a ^ k * b ^ (n - k)) := by
          rw [hchoose]
    _ = Polynomial.C (n ! : ℚ)⁻¹ * (a ^ k * b ^ (n - k) * ↑(n.choose k)) := by
          rw [map_mul, map_natCast]; ring

/-- Scaled Bernoulli series `B(c t) = ∑ (B_n / n!) c^n t^n` in `PowerSeries ℚ[X]`. -/
noncomputable def bernPoly (c : ℚ[X]) : PowerSeries ℚ[X] :=
  PowerSeries.mk fun n => Polynomial.C (bernoulli n / (n ! : ℚ)) * c ^ n

lemma coeff_bernPoly (c : ℚ[X]) (n : ℕ) :
    PowerSeries.coeff n (bernPoly c) = Polynomial.C (bernoulli n / (n ! : ℚ)) * c ^ n := by
  simp [bernPoly]

/-- `B(c t) * (E(c) - 1) = c * t` in `PowerSeries ℚ[X]`. -/
theorem bernPoly_mul_expPoly_sub_one (c : ℚ[X]) :
    bernPoly c * (expPoly c - 1) = PowerSeries.C c * PowerSeries.X := by
  refine PowerSeries.ext fun n => ?_
  have hQ := congrArg (PowerSeries.coeff n) (bernoulliPowerSeries_mul_exp_sub_one ℚ)
  rcases n with _ | n
  · simp [bernPoly, constantCoeff_expPoly]
  · rw [PowerSeries.coeff_mul] at hQ ⊢
    have hcoeff : ∀ k, PowerSeries.coeff k (expPoly c - 1) =
        Polynomial.C (PowerSeries.coeff k (PowerSeries.exp ℚ - 1)) * c ^ k := by
      intro k
      rcases k with _ | k
      · simp [constantCoeff_expPoly]
      · simp [coeff_expPoly, PowerSeries.coeff_exp, one_div]
    calc
      (∑ p ∈ Finset.antidiagonal (n + 1),
          PowerSeries.coeff p.1 (bernPoly c) * PowerSeries.coeff p.2 (expPoly c - 1))
        = (∑ p ∈ Finset.antidiagonal (n + 1),
            Polynomial.C (PowerSeries.coeff p.1 (bernoulliPowerSeries ℚ) *
              PowerSeries.coeff p.2 (PowerSeries.exp ℚ - 1))) * c ^ (n + 1) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.mem_antidiagonal] at hp
            rw [coeff_bernPoly, hcoeff p.2]
            simp only [bernoulliPowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self,
              RingHom.id_apply, map_mul]
            rw [← hp, pow_add]
            ring
      _ = Polynomial.C (PowerSeries.coeff (n + 1) PowerSeries.X) * c ^ (n + 1) := by
            rw [← map_sum, hQ]
      _ = PowerSeries.coeff (n + 1) (PowerSeries.C c * PowerSeries.X) := by
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
            rcases n with _ | n
            · simp
            · simp [PowerSeries.coeff_X]

/-- Even Bernoulli series `β̃(c t) = ∑_{b even} (B_b / b!) c^b t^b = B(c t) + (1/2) c t`. -/
noncomputable def evenBernPoly (c : ℚ[X]) : PowerSeries ℚ[X] :=
  PowerSeries.mk fun n =>
    if Even n then Polynomial.C (bernoulli n / (n ! : ℚ)) * c ^ n else 0

lemma evenBernPoly_eq (c : ℚ[X]) :
    evenBernPoly c = bernPoly c + PowerSeries.C (Polynomial.C (1 / 2 : ℚ) * c) * PowerSeries.X := by
  refine PowerSeries.ext fun n => ?_
  rcases n with _ | _ | n
  · simp [evenBernPoly, bernPoly]
  · simp [evenBernPoly, bernPoly, bernoulli_one]
    rw [show (-1 / 2 : ℚ) = -(2⁻¹) by norm_num, map_neg]
    ring
  · by_cases hev : Even (n + 2)
    · simp [evenBernPoly, bernPoly, hev]
    · have hodd : Odd (n + 2) := Nat.not_even_iff_odd.mp hev
      simp [evenBernPoly, bernPoly, hev, bernoulli_eq_zero_of_odd hodd (by omega)]

/-- Pole-free `coth` identity: `2 β̃(c t) (E(c) - 1) = c t (E(c) + 1)`. -/
theorem two_mul_evenBernPoly_mul_expPoly_sub_one (c : ℚ[X]) :
    2 * evenBernPoly c * (expPoly c - 1) =
      PowerSeries.C c * PowerSeries.X * (expPoly c + 1) := by
  rw [evenBernPoly_eq, mul_add, add_mul, mul_assoc (2 : PowerSeries ℚ[X]),
    bernPoly_mul_expPoly_sub_one]
  have htwo : (2 : PowerSeries ℚ[X]) * PowerSeries.C (Polynomial.C (1 / 2 : ℚ) * c) =
      PowerSeries.C c := by
    rw [show (2 : PowerSeries ℚ[X]) = PowerSeries.C (2 : ℚ[X]) from (map_ofNat PowerSeries.C 2).symm,
      ← map_mul]
    congr 1
    rw [show (2 : ℚ[X]) = Polynomial.C (2 : ℚ) from (map_ofNat Polynomial.C 2).symm,
      ← mul_assoc, ← map_mul]
    norm_num
  linear_combination (PowerSeries.X * (expPoly c - 1)) * htwo

/-- Scaled `tanh(t/2)` series `g(c t) = ∑ gCoeff n * c^n * t^n`. -/
noncomputable def gPoly (c : ℚ[X]) : PowerSeries ℚ[X] :=
  PowerSeries.mk fun n => Polynomial.C (gCoeff n) * c ^ n

lemma coeff_gPoly (c : ℚ[X]) (n : ℕ) :
    PowerSeries.coeff n (gPoly c) = Polynomial.C (gCoeff n) * c ^ n := by
  simp [gPoly]

/-- `(E(c) + 1) * g(c t) = E(c) - 1` in `PowerSeries ℚ[X]`. -/
theorem gPoly_mul_expPoly_add_one (c : ℚ[X]) :
    gPoly c * (expPoly c + 1) = expPoly c - 1 := by
  by_cases hc : c = 0
  · subst hc
    have hg0 : gPoly (0 : ℚ[X]) = 0 := by
      refine PowerSeries.ext fun n => ?_
      rcases n with _ | n <;> simp [coeff_gPoly, gCoeff_zero]
    rw [hg0, expPoly_zero, zero_mul, sub_self]
  · have h2 : (2 : PowerSeries ℚ[X]) = PowerSeries.C (2 : ℚ[X]) :=
      (map_ofNat PowerSeries.C 2).symm
    have htg : PowerSeries.C c * PowerSeries.X * gPoly c =
        PowerSeries.C c * PowerSeries.X +
          (2 : PowerSeries ℚ[X]) * (bernPoly (2 * c) - bernPoly c) := by
      refine PowerSeries.ext fun n => ?_
      rcases n with _ | n
      · simp [bernPoly]
      · rcases n with _ | n
        · rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_succ_X_mul_ps, coeff_gPoly, gCoeff_zero,
            map_zero, zero_mul, mul_zero, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
            ite_eq_left rfl, mul_one, h2, PowerSeries.coeff_C_mul, map_sub, coeff_bernPoly,
            coeff_bernPoly, bernoulli_one, Nat.factorial_one, Nat.cast_one, div_one, pow_one,
            pow_one]
          have h2C : (2 : ℚ[X]) = Polynomial.C (2 : ℚ) := (map_ofNat Polynomial.C 2).symm
          have hcalc : Polynomial.C (-1 / 2 : ℚ) * (2 : ℚ[X]) = -1 := by
            rw [h2C, ← map_mul]; norm_num
          have hrew : (2 : ℚ[X]) * (Polynomial.C (-1 / 2 : ℚ) * (2 * c) -
              Polynomial.C (-1 / 2 : ℚ) * c) =
              (Polynomial.C (-1 / 2 : ℚ) * (2 : ℚ[X])) * c := by ring
          rw [hrew, hcalc]
          ring
        · rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_succ_X_mul_ps,
            map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
            ite_eq_right (by omega : n + 1 + 1 ≠ 1), mul_zero, zero_add, h2, PowerSeries.coeff_C_mul,
            map_sub, coeff_gPoly, coeff_bernPoly, coeff_bernPoly, mul_pow]
          unfold gCoeff genocchi
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          have hpow : (2 : ℚ[X]) ^ (n + 2) = Polynomial.C ((2 : ℚ) ^ (n + 2)) := by
            rw [← map_ofNat Polynomial.C 2, ← map_pow]
          have h2C : (2 : ℚ[X]) = Polynomial.C (2 : ℚ) := (map_ofNat Polynomial.C 2).symm
          rw [hpow, h2C]
          have hC : Polynomial.C (-(2 * (1 - (2 : ℚ) ^ (n + 2)) * bernoulli (n + 2)) /
                ((n + 2)! : ℚ)) =
              Polynomial.C (2 : ℚ) * (Polynomial.C (bernoulli (n + 2) / ((n + 2)! : ℚ)) *
                Polynomial.C ((2 : ℚ) ^ (n + 2)) -
                Polynomial.C (bernoulli (n + 2) / ((n + 2)! : ℚ))) := by
            simp only [← map_mul, ← map_sub]
            congr 1; ring
          rw [hC, pow_succ]
          ring
    have hexp2 : expPoly (2 * c) = expPoly c * expPoly c := by
      rw [expPoly_add]; congr 1; ring
    have hmul : PowerSeries.C c * PowerSeries.X * (expPoly c - 1) *
        (gPoly c * (expPoly c + 1)) =
        PowerSeries.C c * PowerSeries.X * (expPoly c - 1) * (expPoly c - 1) := by
      calc
        PowerSeries.C c * PowerSeries.X * (expPoly c - 1) * (gPoly c * (expPoly c + 1))
            = (PowerSeries.C c * PowerSeries.X * gPoly c) *
                ((expPoly c + 1) * (expPoly c - 1)) := by ring
        _ = (PowerSeries.C c * PowerSeries.X +
              2 * (bernPoly (2 * c) - bernPoly c)) * ((expPoly c + 1) * (expPoly c - 1)) := by
            rw [htg]
        _ = PowerSeries.C c * PowerSeries.X * (expPoly (2 * c) - 1) +
              2 * (bernPoly (2 * c) * (expPoly (2 * c) - 1)) -
              2 * (bernPoly c * (expPoly c - 1)) * (expPoly c + 1) := by
            rw [hexp2]; ring
        _ = PowerSeries.C c * PowerSeries.X * (expPoly c * expPoly c - 1) +
              2 * (PowerSeries.C (2 * c) * PowerSeries.X) -
              2 * (PowerSeries.C c * PowerSeries.X) * (expPoly c + 1) := by
            rw [bernPoly_mul_expPoly_sub_one (2 * c), bernPoly_mul_expPoly_sub_one c, hexp2]
        _ = PowerSeries.C c * PowerSeries.X * (expPoly c - 1) * (expPoly c - 1) := by
            have hC2 : PowerSeries.C (2 * c) = (2 : PowerSeries ℚ[X]) * PowerSeries.C c := by
              rw [map_mul, map_ofNat]
            rw [hC2]; ring
    have hnz : PowerSeries.C c * PowerSeries.X * (expPoly c - 1) ≠ 0 := by
      intro hz
      have h2' := congrArg (PowerSeries.coeff 2) hz
      have hc1 : PowerSeries.coeff 1 (expPoly c - 1) = c := by simp [coeff_expPoly]
      rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_succ_X_mul_ps, hc1, map_zero] at h2'
      exact hc (mul_self_eq_zero.mp h2')
    exact mul_left_cancel₀ hnz hmul

/-- Scaled `sech(c t)` series `S(c t) = ∑ (E_n / n!) c^n t^n`. -/
noncomputable def sechPoly (c : ℚ[X]) : PowerSeries ℚ[X] :=
  PowerSeries.mk fun n => Polynomial.C ((eulerNumber n : ℚ) / (n ! : ℚ)) * c ^ n

lemma coeff_sechPoly (c : ℚ[X]) (n : ℕ) :
    PowerSeries.coeff n (sechPoly c) = Polynomial.C ((eulerNumber n : ℚ) / (n ! : ℚ)) * c ^ n := by
  simp [sechPoly]

/-- `(E(c) + E(-c)) * S(c t) = 2` in `PowerSeries ℚ[X]`. -/
theorem sechPoly_mul_two_cosh (c : ℚ[X]) :
    sechPoly c * (expPoly c + expPoly (-c)) = 2 := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (sechPoly c) * PowerSeries.coeff j (expPoly c + expPoly (-c)))]
  have hcosh : ∀ j, PowerSeries.coeff j (expPoly c + expPoly (-c)) =
      if Even j then Polynomial.C (2 * (j ! : ℚ)⁻¹) * c ^ j else 0 := by
    intro j
    rw [map_add, coeff_expPoly, coeff_expPoly]
    rcases Nat.even_or_odd j with hev | hodd
    · rw [ite_eq_left hev, hev.neg_pow, map_mul, map_ofNat]; ring
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd), hodd.neg_pow]; ring
  have hsum : (∑ k ∈ range (n + 1),
      PowerSeries.coeff k (sechPoly c) * PowerSeries.coeff (n - k) (expPoly c + expPoly (-c))) =
      Polynomial.C (2 / (n ! : ℚ) *
        ((∑ k ∈ range (n + 1),
            if Even (n - k) then ((n.choose k : ℕ) : ℤ) * eulerNumber k else 0 : ℤ) : ℚ)) *
        c ^ n := by
    rw [Int.cast_sum, Finset.mul_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [coeff_sechPoly, hcosh (n - k)]
    split_ifs with hev
    · have hchoose : (n.choose k : ℚ) / (n ! : ℚ) = (k ! : ℚ)⁻¹ * ((n - k)! : ℚ)⁻¹ := by
        have h1 := Nat.choose_mul_factorial_mul_factorial hkle
        have h2 : (n.choose k : ℚ) * (k ! : ℚ) * ((n - k)! : ℚ) = (n ! : ℚ) := by exact_mod_cast h1
        have hn0 : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hk0 : (k ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hnk0 : ((n - k)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
        field_simp [hn0, hk0, hnk0]
        linarith
      have hpow : c ^ k * c ^ (n - k) = c ^ n := by
        rw [← pow_add, Nat.add_sub_cancel' hkle]
      have hC : Polynomial.C ((eulerNumber k : ℚ) / (k ! : ℚ)) *
            Polynomial.C (2 * ((n - k)! : ℚ)⁻¹) =
          Polynomial.C (2 / (n ! : ℚ) * ((((n.choose k : ℕ) : ℤ) * eulerNumber k : ℤ) : ℚ)) := by
        rw [← map_mul]; congr 1
        push_cast
        have : 2 / (n ! : ℚ) * ((n.choose k : ℚ) * (eulerNumber k : ℚ)) =
            2 * ((n.choose k : ℚ) / (n ! : ℚ)) * (eulerNumber k : ℚ) := by ring
        rw [this, hchoose]; ring
      calc
        Polynomial.C ((eulerNumber k : ℚ) / (k ! : ℚ)) * c ^ k *
            (Polynomial.C (2 * ((n - k)! : ℚ)⁻¹) * c ^ (n - k))
          = (Polynomial.C ((eulerNumber k : ℚ) / (k ! : ℚ)) *
              Polynomial.C (2 * ((n - k)! : ℚ)⁻¹)) * (c ^ k * c ^ (n - k)) := by ring
        _ = _ := by rw [hC, hpow]
    · simp
  rw [hsum, sum_choose_even_eulerNumber,
    show (2 : PowerSeries ℚ[X]) = PowerSeries.C (2 : ℚ[X]) from (map_ofNat PowerSeries.C 2).symm]
  rcases n with _ | n
  · simp [map_ofNat]
  · simp

/-- Exact exponential-generating-function characterization of `eulerNumber` in `PowerSeries ℚ`
against Mathlib's `PowerSeries.exp`: `(∑ (E_n / n!) t^n) * (exp(t) + exp(-t)) = 2`. -/
theorem eulerNumber_egf_mul_two_cosh :
    (PowerSeries.mk fun n => (eulerNumber n : ℚ) / (n ! : ℚ)) *
      (PowerSeries.exp ℚ + PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) = 2 := by
  refine PowerSeries.ext fun n => ?_
  have h1 := congrArg (fun f => (PowerSeries.coeff n f).eval (0 : ℚ))
    (sechPoly_mul_two_cosh (1 : ℚ[X]))
  rw [PowerSeries.coeff_mul, Polynomial.eval_finsetSum] at h1
  rw [PowerSeries.coeff_mul]
  have hLHS : (∑ p ∈ Finset.antidiagonal n,
      (PowerSeries.coeff p.1 (sechPoly 1) *
        PowerSeries.coeff p.2 (expPoly 1 + expPoly (-1))).eval 0) =
      ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 (PowerSeries.mk fun k => (eulerNumber k : ℚ) / (k ! : ℚ)) *
        PowerSeries.coeff p.2
          (PowerSeries.exp ℚ + PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Polynomial.eval_mul, coeff_sechPoly, map_add, coeff_expPoly, coeff_expPoly,
      PowerSeries.coeff_mk, map_add, PowerSeries.coeff_exp, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp]
    simp [one_div, mul_comm]
  rw [← hLHS, h1]
  rw [show (2 : PowerSeries ℚ[X]) = PowerSeries.C (2 : ℚ[X]) from (map_ofNat PowerSeries.C 2).symm,
    show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) from (map_ofNat PowerSeries.C 2).symm]
  rcases n with _ | n <;> simp

/-- Scaled `tanh(c t)` series `T(c t) = g(2 c t)`. -/
noncomputable def tanhPoly (c : ℚ[X]) : PowerSeries ℚ[X] :=
  gPoly (2 * c)

/-- `(E(c) + E(-c)) * T(c t) = E(c) - E(-c)` in `PowerSeries ℚ[X]`. -/
theorem tanhPoly_mul_two_cosh (c : ℚ[X]) :
    tanhPoly c * (expPoly c + expPoly (-c)) = expPoly c - expPoly (-c) := by
  unfold tanhPoly
  have h1 := congrArg (· * expPoly (-c)) (gPoly_mul_expPoly_add_one (2 * c))
  have hadd1 : expPoly (2 * c) * expPoly (-c) = expPoly c := by
    rw [expPoly_add]; congr 1; ring
  calc
    gPoly (2 * c) * (expPoly c + expPoly (-c))
      = gPoly (2 * c) * ((expPoly (2 * c) + 1) * expPoly (-c)) := by
        rw [add_mul, one_mul, hadd1]
    _ = (gPoly (2 * c) * (expPoly (2 * c) + 1)) * expPoly (-c) := by ring
    _ = (expPoly (2 * c) - 1) * expPoly (-c) := h1
    _ = expPoly c - expPoly (-c) := by rw [sub_mul, one_mul, hadd1]

/-- Pole-free `tanh(t/2)` convolution identity in `PowerSeries ℚ[X]`. -/
theorem gPoly_conv_identity :
    PowerSeries.C (X - 1) * PowerSeries.X * (gPoly X * gPoly 1 - 1) =
      2 * evenBernPoly (X - 1) * (gPoly 1 - gPoly X) := by
  have hnz : (expPoly 1 + 1) * (expPoly X + 1) ≠ 0 := by
    intro hz
    have h0 := congrArg PowerSeries.constantCoeff hz
    simp only [map_mul, map_add, map_one, map_zero, constantCoeff_expPoly] at h0
    norm_num at h0
  refine mul_right_cancel₀ hnz ?_
  have h1 := gPoly_mul_expPoly_add_one (1 : ℚ[X])
  have hX := gPoly_mul_expPoly_add_one (X : ℚ[X])
  have hadd : expPoly (X - 1) * expPoly 1 = expPoly X := by
    rw [expPoly_add]; congr 1; ring
  have hL : (gPoly X * gPoly 1 - 1) * ((expPoly 1 + 1) * (expPoly X + 1)) =
      -2 * expPoly 1 * (expPoly (X - 1) + 1) := by
    calc
      (gPoly X * gPoly 1 - 1) * ((expPoly 1 + 1) * (expPoly X + 1))
        = (gPoly X * (expPoly X + 1)) * (gPoly 1 * (expPoly 1 + 1)) -
            (expPoly 1 + 1) * (expPoly X + 1) := by ring
      _ = (expPoly X - 1) * (expPoly 1 - 1) - (expPoly 1 + 1) * (expPoly X + 1) := by
          rw [h1, hX]
      _ = -2 * (expPoly X + expPoly 1) := by ring
      _ = -2 * expPoly 1 * (expPoly (X - 1) + 1) := by rw [← hadd]; ring
  have hR : (gPoly 1 - gPoly X) * ((expPoly 1 + 1) * (expPoly X + 1)) =
      -2 * expPoly 1 * (expPoly (X - 1) - 1) := by
    calc
      (gPoly 1 - gPoly X) * ((expPoly 1 + 1) * (expPoly X + 1))
        = (gPoly 1 * (expPoly 1 + 1)) * (expPoly X + 1) -
            (gPoly X * (expPoly X + 1)) * (expPoly 1 + 1) := by ring
      _ = (expPoly 1 - 1) * (expPoly X + 1) - (expPoly X - 1) * (expPoly 1 + 1) := by
          rw [h1, hX]
      _ = -2 * (expPoly X - expPoly 1) := by ring
      _ = -2 * expPoly 1 * (expPoly (X - 1) - 1) := by rw [← hadd]; ring
  calc
    PowerSeries.C (X - 1) * PowerSeries.X * (gPoly X * gPoly 1 - 1) *
        ((expPoly 1 + 1) * (expPoly X + 1))
      = PowerSeries.C (X - 1) * PowerSeries.X *
          ((gPoly X * gPoly 1 - 1) * ((expPoly 1 + 1) * (expPoly X + 1))) := by ring
    _ = -2 * expPoly 1 * (PowerSeries.C (X - 1) * PowerSeries.X * (expPoly (X - 1) + 1)) := by
        rw [hL]; ring
    _ = -2 * expPoly 1 * (2 * evenBernPoly (X - 1) * (expPoly (X - 1) - 1)) := by
        rw [two_mul_evenBernPoly_mul_expPoly_sub_one (X - 1)]
    _ = 2 * evenBernPoly (X - 1) * (-2 * expPoly 1 * (expPoly (X - 1) - 1)) := by ring
    _ = 2 * evenBernPoly (X - 1) * (gPoly 1 - gPoly X) *
          ((expPoly 1 + 1) * (expPoly X + 1)) := by rw [← hR]; ring

/-- Pole-free Euler (`sech/tanh`) cross-convolution identity in `PowerSeries ℚ[X]`. -/
theorem euler_conv_identity :
    PowerSeries.C (X - 1) * PowerSeries.X * (tanhPoly X * sechPoly 1 + sechPoly X * tanhPoly 1) =
      2 * evenBernPoly (X - 1) * (sechPoly 1 - sechPoly X) := by
  have hnz : (expPoly 1 + expPoly (-1)) * (expPoly X + expPoly (-X)) ≠ 0 := by
    intro hz
    have h0 := congrArg PowerSeries.constantCoeff hz
    simp only [map_mul, map_add, map_zero, constantCoeff_expPoly] at h0
    norm_num at h0
  refine mul_right_cancel₀ hnz ?_
  have hs1 := sechPoly_mul_two_cosh (1 : ℚ[X])
  have hsX := sechPoly_mul_two_cosh (X : ℚ[X])
  have ht1 := tanhPoly_mul_two_cosh (1 : ℚ[X])
  have htX := tanhPoly_mul_two_cosh (X : ℚ[X])
  have hadd1 : expPoly (X - 1) * expPoly 1 = expPoly X := by
    rw [expPoly_add]; congr 1; ring
  have hadd2 : expPoly (X - 1) * expPoly (-X) = expPoly (-1) := by
    rw [expPoly_add]; congr 1; ring
  have hL : (tanhPoly X * sechPoly 1 + sechPoly X * tanhPoly 1) *
      ((expPoly 1 + expPoly (-1)) * (expPoly X + expPoly (-X))) =
      2 * (expPoly 1 - expPoly (-X)) * (expPoly (X - 1) + 1) := by
    calc
      (tanhPoly X * sechPoly 1 + sechPoly X * tanhPoly 1) *
          ((expPoly 1 + expPoly (-1)) * (expPoly X + expPoly (-X)))
        = (tanhPoly X * (expPoly X + expPoly (-X))) * (sechPoly 1 * (expPoly 1 + expPoly (-1))) +
          (sechPoly X * (expPoly X + expPoly (-X))) * (tanhPoly 1 * (expPoly 1 + expPoly (-1))) := by
          ring
      _ = (expPoly X - expPoly (-X)) * 2 + 2 * (expPoly 1 - expPoly (-1)) := by
          rw [hs1, hsX, ht1, htX]
      _ = 2 * ((expPoly X + expPoly 1) - (expPoly (-1) + expPoly (-X))) := by ring
      _ = 2 * (expPoly 1 - expPoly (-X)) * (expPoly (X - 1) + 1) := by
          rw [← hadd1, ← hadd2]; ring
  have hR : (sechPoly 1 - sechPoly X) *
      ((expPoly 1 + expPoly (-1)) * (expPoly X + expPoly (-X))) =
      2 * (expPoly 1 - expPoly (-X)) * (expPoly (X - 1) - 1) := by
    calc
      (sechPoly 1 - sechPoly X) * ((expPoly 1 + expPoly (-1)) * (expPoly X + expPoly (-X)))
        = (sechPoly 1 * (expPoly 1 + expPoly (-1))) * (expPoly X + expPoly (-X)) -
          (sechPoly X * (expPoly X + expPoly (-X))) * (expPoly 1 + expPoly (-1)) := by ring
      _ = 2 * (expPoly X + expPoly (-X)) - 2 * (expPoly 1 + expPoly (-1)) := by rw [hs1, hsX]
      _ = 2 * ((expPoly X - expPoly 1) - (expPoly (-1) - expPoly (-X))) := by ring
      _ = 2 * (expPoly 1 - expPoly (-X)) * (expPoly (X - 1) - 1) := by
          rw [← hadd1, ← hadd2]; ring
  calc
    PowerSeries.C (X - 1) * PowerSeries.X * (tanhPoly X * sechPoly 1 + sechPoly X * tanhPoly 1) *
        ((expPoly 1 + expPoly (-1)) * (expPoly X + expPoly (-X)))
      = PowerSeries.C (X - 1) * PowerSeries.X *
          ((tanhPoly X * sechPoly 1 + sechPoly X * tanhPoly 1) *
            ((expPoly 1 + expPoly (-1)) * (expPoly X + expPoly (-X)))) := by ring
    _ = 2 * (expPoly 1 - expPoly (-X)) *
          (PowerSeries.C (X - 1) * PowerSeries.X * (expPoly (X - 1) + 1)) := by
        rw [hL]; ring
    _ = 2 * (expPoly 1 - expPoly (-X)) * (2 * evenBernPoly (X - 1) * (expPoly (X - 1) - 1)) := by
        rw [two_mul_evenBernPoly_mul_expPoly_sub_one (X - 1)]
    _ = 2 * evenBernPoly (X - 1) * (2 * (expPoly 1 - expPoly (-X)) * (expPoly (X - 1) - 1)) := by
        ring
    _ = 2 * evenBernPoly (X - 1) * (sechPoly 1 - sechPoly X) *
          ((expPoly 1 + expPoly (-1)) * (expPoly X + expPoly (-X))) := by rw [← hR]; ring

/-- Polynomial identity for `[t^m](g(Xt) g(t))` over `ℚ[X]` for `m ≥ 1`. -/
theorem gCoeff_conv_poly {m : ℕ} (hm : 1 ≤ m) :
    (∑ x ∈ range (m + 1), Polynomial.C (gCoeff x * gCoeff (m - x)) * X ^ x) =
      -2 * ∑ b ∈ range (m + 1),
        if Even b then
          Polynomial.C (bernoulli b / (b ! : ℚ) * gCoeff (m + 1 - b)) *
            (X - 1) ^ b * (∑ r ∈ range (m + 1 - b), X ^ r)
        else 0 := by
  have hcoeff := congrArg (PowerSeries.coeff (m + 1)) gPoly_conv_identity
  have hL : PowerSeries.coeff (m + 1)
      (PowerSeries.C (X - 1) * PowerSeries.X * (gPoly X * gPoly 1 - 1)) =
      (X - 1) * ∑ x ∈ range (m + 1), Polynomial.C (gCoeff x * gCoeff (m - x)) * X ^ x := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_succ_X_mul_ps, map_sub,
      PowerSeries.coeff_one, ite_eq_right (by omega : m ≠ 0), sub_zero, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i (gPoly X) * PowerSeries.coeff j (gPoly 1))]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [coeff_gPoly, map_mul]
  have hR : PowerSeries.coeff (m + 1) (2 * evenBernPoly (X - 1) * (gPoly 1 - gPoly X)) =
      (X - 1) * (-2 * ∑ b ∈ range (m + 1),
        if Even b then
          Polynomial.C (bernoulli b / (b ! : ℚ) * gCoeff (m + 1 - b)) *
            (X - 1) ^ b * (∑ r ∈ range (m + 1 - b), X ^ r)
        else 0) := by
    have h2 : (2 : PowerSeries ℚ[X]) = PowerSeries.C (2 : ℚ[X]) :=
      (map_ofNat PowerSeries.C 2).symm
    rw [mul_assoc, h2, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun b k =>
        PowerSeries.coeff b (evenBernPoly (X - 1)) * PowerSeries.coeff k (gPoly 1 - gPoly X)),
      Finset.sum_range_succ, Nat.sub_self]
    have hlast : PowerSeries.coeff 0 (gPoly 1 - gPoly X) = 0 := by
      simp [gPoly, gCoeff_zero]
    rw [hlast, mul_zero, add_zero, show (X - 1) * (-2 * ∑ b ∈ range (m + 1),
        if Even b then
          Polynomial.C (bernoulli b / (b ! : ℚ) * gCoeff (m + 1 - b)) *
            (X - 1) ^ b * (∑ r ∈ range (m + 1 - b), X ^ r)
        else 0) =
        2 * ∑ b ∈ range (m + 1),
          if Even b then
            Polynomial.C (bernoulli b / (b ! : ℚ) * gCoeff (m + 1 - b)) *
              (X - 1) ^ b * (-(X - 1) * ∑ r ∈ range (m + 1 - b), X ^ r)
          else 0 by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [evenBernPoly, PowerSeries.coeff_mk]
    split_ifs with hev
    · rw [map_sub, coeff_gPoly, coeff_gPoly, one_pow, mul_one]
      have hgeom : (1 - X ^ (m + 1 - b) : ℚ[X]) = -(X - 1) * ∑ r ∈ range (m + 1 - b), X ^ r := by
        have hgs := geom_sum_mul (X : ℚ[X]) (m + 1 - b)
        linear_combination hgs
      calc
        Polynomial.C (bernoulli b / (b ! : ℚ)) * (X - 1) ^ b *
            (Polynomial.C (gCoeff (m + 1 - b)) -
              Polynomial.C (gCoeff (m + 1 - b)) * X ^ (m + 1 - b))
          = Polynomial.C (bernoulli b / (b ! : ℚ) * gCoeff (m + 1 - b)) *
              (X - 1) ^ b * (1 - X ^ (m + 1 - b)) := by rw [map_mul]; ring
        _ = _ := by rw [hgeom]
    · simp
  rw [hL, hR] at hcoeff
  have hX1 : (X - 1 : ℚ[X]) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    norm_num at this
  exact mul_left_cancel₀ hX1 hcoeff

/-- Polynomial identity for `[t^m](f(Xt) f(t))` over `ℚ[X]` for odd `m ≥ 1` (`f = sech + tanh`). -/
theorem eCoeff_conv_poly {m : ℕ} (hodd : Odd m) :
    (∑ x ∈ range (m + 1), Polynomial.C (eCoeff x * eCoeff (m - x)) * X ^ x) =
      -2 * ∑ b ∈ range (m + 1),
        if Even b then
          Polynomial.C (bernoulli b / (b ! : ℚ) * eCoeff (m + 1 - b)) *
            (X - 1) ^ b * (∑ r ∈ range (m + 1 - b), X ^ r)
        else 0 := by
  have hm : 1 ≤ m := by obtain ⟨k, hk⟩ := hodd; omega
  have hcoeff := congrArg (PowerSeries.coeff (m + 1)) euler_conv_identity
  have hL : PowerSeries.coeff (m + 1)
      (PowerSeries.C (X - 1) * PowerSeries.X * (tanhPoly X * sechPoly 1 + sechPoly X * tanhPoly 1)) =
      (X - 1) * ∑ x ∈ range (m + 1), Polynomial.C (eCoeff x * eCoeff (m - x)) * X ^ x := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_succ_X_mul_ps, map_add,
      PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i (tanhPoly X) * PowerSeries.coeff j (sechPoly 1)),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i (sechPoly X) * PowerSeries.coeff j (tanhPoly 1)),
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxle : x ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hx)
    simp only [tanhPoly, coeff_gPoly, coeff_sechPoly, mul_pow, one_pow, mul_one]
    have h2C : ∀ k : ℕ, (2 : ℚ[X]) ^ k = Polynomial.C ((2 : ℚ) ^ k) := fun k => by
      rw [← map_ofNat Polynomial.C 2, ← map_pow]
    rcases Nat.even_or_odd x with hxev | hxodd
    · have hmx_odd : Odd (m - x) := by
        obtain ⟨a, ha⟩ := hodd; obtain ⟨b, hb⟩ := hxev; exact ⟨a - b, by omega⟩
      rw [eCoeff_even hxev, eCoeff_odd hmx_odd, gCoeff_even hxev, eulerNumber_eq_zero_of_odd hmx_odd]
      simp only [Int.cast_zero, zero_div, map_zero, zero_mul, zero_add, h2C]
      rw [map_mul, map_mul]
      ring
    · have hmx_ev : Even (m - x) := by
        obtain ⟨a, ha⟩ := hodd; obtain ⟨b, hb⟩ := hxodd; exact ⟨a - b, by omega⟩
      rw [eCoeff_odd hxodd, eCoeff_even hmx_ev, eulerNumber_eq_zero_of_odd hxodd, gCoeff_even hmx_ev]
      simp only [Int.cast_zero, zero_div, map_zero, zero_mul, add_zero, h2C]
      rw [map_mul, map_mul]
      ring
  have hR : PowerSeries.coeff (m + 1) (2 * evenBernPoly (X - 1) * (sechPoly 1 - sechPoly X)) =
      (X - 1) * (-2 * ∑ b ∈ range (m + 1),
        if Even b then
          Polynomial.C (bernoulli b / (b ! : ℚ) * eCoeff (m + 1 - b)) *
            (X - 1) ^ b * (∑ r ∈ range (m + 1 - b), X ^ r)
        else 0) := by
    have h2 : (2 : PowerSeries ℚ[X]) = PowerSeries.C (2 : ℚ[X]) :=
      (map_ofNat PowerSeries.C 2).symm
    rw [mul_assoc, h2, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun b k =>
        PowerSeries.coeff b (evenBernPoly (X - 1)) * PowerSeries.coeff k (sechPoly 1 - sechPoly X)),
      Finset.sum_range_succ, Nat.sub_self]
    have hlast : PowerSeries.coeff 0 (sechPoly 1 - sechPoly X) = 0 := by
      simp [sechPoly]
    rw [hlast, mul_zero, add_zero, show (X - 1) * (-2 * ∑ b ∈ range (m + 1),
        if Even b then
          Polynomial.C (bernoulli b / (b ! : ℚ) * eCoeff (m + 1 - b)) *
            (X - 1) ^ b * (∑ r ∈ range (m + 1 - b), X ^ r)
        else 0) =
        2 * ∑ b ∈ range (m + 1),
          if Even b then
            Polynomial.C (bernoulli b / (b ! : ℚ) * eCoeff (m + 1 - b)) *
              (X - 1) ^ b * (-(X - 1) * ∑ r ∈ range (m + 1 - b), X ^ r)
          else 0 by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    have hble : b ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hb)
    simp only [evenBernPoly, PowerSeries.coeff_mk]
    split_ifs with hev
    · have hmb_ev : Even (m + 1 - b) := by
        obtain ⟨a, ha⟩ := hodd; obtain ⟨k, hk⟩ := hev; exact ⟨a + 1 - k, by omega⟩
      rw [eCoeff_even hmb_ev, map_sub, coeff_sechPoly, coeff_sechPoly, one_pow, mul_one]
      have hgeom : (1 - X ^ (m + 1 - b) : ℚ[X]) = -(X - 1) * ∑ r ∈ range (m + 1 - b), X ^ r := by
        have hgs := geom_sum_mul (X : ℚ[X]) (m + 1 - b)
        linear_combination hgs
      calc
        Polynomial.C (bernoulli b / (b ! : ℚ)) * (X - 1) ^ b *
            (Polynomial.C ((eulerNumber (m + 1 - b) : ℚ) / ((m + 1 - b)! : ℚ)) -
              Polynomial.C ((eulerNumber (m + 1 - b) : ℚ) / ((m + 1 - b)! : ℚ)) *
                X ^ (m + 1 - b))
          = Polynomial.C (bernoulli b / (b ! : ℚ) *
                ((eulerNumber (m + 1 - b) : ℚ) / ((m + 1 - b)! : ℚ))) *
              (X - 1) ^ b * (1 - X ^ (m + 1 - b)) := by rw [map_mul]; ring
        _ = _ := by rw [hgeom]
    · simp
  rw [hL, hR] at hcoeff
  have hX1 : (X - 1 : ℚ[X]) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    norm_num at this
  exact mul_left_cancel₀ hX1 hcoeff

end PowerSeriesIdentities

section ShiftedMoments

/-- Over `ZMod p`, if a sequence `f` satisfies the reduced convolution identity at `m = v + l`
(`l` odd, `v + l ≤ p - 2`) and vanishes on `v + l + 1 - b` for all even `b ≤ l`, then the
shifted moments `(x - j)^u` vanish for `u ≤ l` and equal `-2 v f_v B_{l+1}` at `u = l + 1`. -/
theorem shifted_moment_from_conv {p : ℕ} [Fact p.Prime] (_hp5 : 5 ≤ p)
    (f : ℕ → ZMod p) {v l : ℕ} (hl_odd : Odd l) (hm_lt : v + l ≤ p - 2)
    (hconv : (∑ x ∈ range (v + l + 1), Polynomial.C (f x * f (v + l - x)) * X ^ x) =
      -2 * ∑ b ∈ range (v + l + 1),
        if Even b then
          Polynomial.C (bernoulliMod p b * ((b ! : ZMod p)⁻¹) * f (v + l + 1 - b)) *
            (X - 1) ^ b * (∑ r ∈ range (v + l + 1 - b), X ^ r)
        else 0)
    (hzeros : ∀ b : ℕ, b ≤ l → Even b → f (v + l + 1 - b) = 0) :
    (∀ (j : ℕ) (u : ℕ), u ≤ l →
      (∑ x ∈ range (v + l + 1), ((x : ZMod p) - (j : ZMod p)) ^ u * f x * f (v + l - x)) = 0) ∧
    (∀ (j : ℕ),
      (∑ x ∈ range (v + l + 1),
        ((x : ZMod p) - (j : ZMod p)) ^ (l + 1) * f x * f (v + l - x)) =
        -2 * (v : ZMod p) * f v * bernoulliMod p (l + 1)) := by
  have hp : p.Prime := Fact.out
  -- First extract the binomial moments by substituting X = X + 1 in hconv
  have hcomp := congrArg (fun P : (ZMod p)[X] => P.comp (X + 1)) hconv
  have hLHS_coeff : ∀ u : ℕ,
      ((∑ x ∈ range (v + l + 1), Polynomial.C (f x * f (v + l - x)) * X ^ x).comp (X + 1)).coeff u =
        ∑ x ∈ range (v + l + 1), (x.choose u : ZMod p) * f x * f (v + l - x) := by
    intro u
    rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coeff_C_mul, add_pow]
    have hbin : (∑ k ∈ range (x + 1),
        (X : (ZMod p)[X]) ^ k * (1 : (ZMod p)[X]) ^ (x - k) * ((x.choose k : ℕ) : (ZMod p)[X])).coeff u =
        (x.choose u : ZMod p) := by
      rw [Polynomial.finsetSum_coeff]
      by_cases hux : u ≤ x
      · rw [Finset.sum_eq_single u]
        · simp [one_pow, Polynomial.coeff_X_pow]
        · intro k _ hku
          simp [one_pow, Polynomial.coeff_X_pow, Ne.symm hku]
        · intro hu; exact absurd (mem_range.mpr (by omega)) hu
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
        exact Finset.sum_eq_zero fun k hk => by
          have : u ≠ k := by have := mem_range.mp hk; omega
          simp [one_pow, Polynomial.coeff_X_pow, this]
    rw [hbin]; ring
  have hRHS_coeff_zero : ∀ u ≤ l,
      ((-2 * ∑ b ∈ range (v + l + 1),
        if Even b then
          Polynomial.C (bernoulliMod p b * ((b ! : ZMod p)⁻¹) * f (v + l + 1 - b)) *
            (X - 1) ^ b * (∑ r ∈ range (v + l + 1 - b), X ^ r)
        else 0).comp (X + 1)).coeff u = 0 := by
    intro u hu
    rw [Polynomial.mul_comp,
      show (-2 : (ZMod p)[X]) = Polynomial.C (-2 : ZMod p) by rw [map_neg, map_ofNat],
      Polynomial.C_comp, Polynomial.sum_comp, Polynomial.coeff_C_mul,
      Polynomial.finsetSum_coeff]
    have hsum0 : (∑ b ∈ range (v + l + 1),
        ((if Even b then
            Polynomial.C (bernoulliMod p b * ((b ! : ZMod p)⁻¹) * f (v + l + 1 - b)) *
              (X - 1) ^ b * (∑ r ∈ range (v + l + 1 - b), X ^ r)
          else 0).comp (X + 1)).coeff u) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs with hev
      · by_cases hbl : b ≤ l
        · rw [hzeros b hbl hev]; simp
        · have hub : u < b := by omega
          rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
            Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp, add_sub_cancel_right]
          rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega),
            mul_zero]
      · simp
    rw [hsum0, mul_zero]
  have hRHS_coeff_lead :
      ((-2 * ∑ b ∈ range (v + l + 1),
        if Even b then
          Polynomial.C (bernoulliMod p b * ((b ! : ZMod p)⁻¹) * f (v + l + 1 - b)) *
            (X - 1) ^ b * (∑ r ∈ range (v + l + 1 - b), X ^ r)
        else 0).comp (X + 1)).coeff (l + 1) =
        -2 * (v : ZMod p) * f v * bernoulliMod p (l + 1) * (((l + 1)! : ZMod p)⁻¹) := by
    rw [Polynomial.mul_comp,
      show (-2 : (ZMod p)[X]) = Polynomial.C (-2 : ZMod p) by rw [map_neg, map_ofNat],
      Polynomial.C_comp, Polynomial.sum_comp, Polynomial.coeff_C_mul,
      Polynomial.finsetSum_coeff]
    by_cases hv0 : v = 0
    · subst hv0
      have hsum0 : (∑ b ∈ range (0 + l + 1),
          ((if Even b then
              Polynomial.C (bernoulliMod p b * ((b ! : ZMod p)⁻¹) * f (0 + l + 1 - b)) *
                (X - 1) ^ b * (∑ r ∈ range (0 + l + 1 - b), X ^ r)
            else 0).comp (X + 1)).coeff (l + 1)) = 0 := by
        refine Finset.sum_eq_zero fun b hb => ?_
        have hbl : b ≤ l := by have := mem_range.mp hb; omega
        split_ifs with hev
        · rw [hzeros b hbl hev]; simp
        · simp
      rw [hsum0, mul_zero, Nat.cast_zero, mul_zero, zero_mul, zero_mul, zero_mul]
    · have hl1_mem : l + 1 ∈ range (v + l + 1) := mem_range.mpr (by omega)
      have hsingle : (∑ b ∈ range (v + l + 1),
          ((if Even b then
              Polynomial.C (bernoulliMod p b * ((b ! : ZMod p)⁻¹) * f (v + l + 1 - b)) *
                (X - 1) ^ b * (∑ r ∈ range (v + l + 1 - b), X ^ r)
            else 0).comp (X + 1)).coeff (l + 1)) =
          bernoulliMod p (l + 1) * (((l + 1)! : ZMod p)⁻¹) * f v * (v : ZMod p) := by
        rw [Finset.sum_eq_single (l + 1)]
        · have hl1_ev : Even (l + 1) := by obtain ⟨k, hk⟩ := hl_odd; exact ⟨k + 1, by omega⟩
          rw [ite_eq_left hl1_ev, show v + l + 1 - (l + 1) = v by omega,
            Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
            Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp, add_sub_cancel_right,
            mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl,
            Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
            Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, zero_add,
            Polynomial.eval_finsetSum]
          simp [one_pow]
        · intro b hb hne
          split_ifs with hev
          · by_cases hbl : b ≤ l
            · rw [hzeros b hbl hev]; simp
            · have hlt : l + 1 < b := by omega
              rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
                Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp, add_sub_cancel_right,
                mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
                ite_eq_right (by omega), mul_zero]
          · simp
        · intro h; exact absurd hl1_mem h
      rw [hsingle]; ring
  have hbinom_zero : ∀ u ≤ l,
      (∑ x ∈ range (v + l + 1), (x.choose u : ZMod p) * f x * f (v + l - x)) = 0 := by
    intro u hu
    rw [← hLHS_coeff u, hcomp, hRHS_coeff_zero u hu]
  have hbinom_lead :
      (∑ x ∈ range (v + l + 1), (x.choose (l + 1) : ZMod p) * f x * f (v + l - x)) =
        -2 * (v : ZMod p) * f v * bernoulliMod p (l + 1) * (((l + 1)! : ZMod p)⁻¹) := by
    rw [← hLHS_coeff (l + 1), hcomp, hRHS_coeff_lead]
  -- Transfer from binomial moments to shifted power moments (x - j)^u via integer expansion in ZMod p
  have hpow_zmod : ∀ (j : ℕ) (u : ℕ), u ≤ l + 1 →
      ∃ c : ℕ → ZMod p, ∀ x : ℕ,
        ((x : ZMod p) - (j : ZMod p)) ^ u =
          ((u ! : ZMod p) * (x.choose u : ZMod p)) +
            ∑ k ∈ range u, c k * (x.choose k : ZMod p) := by
    intro j u hu
    -- Express (X - j)^u over (ZMod p)[X] directly in terms of fallBinom_zmod k (k ≤ u)
    let fb : ℕ → (ZMod p)[X] := fun k =>
      Polynomial.C ((k ! : ZMod p)⁻¹) * ∏ t ∈ range k, (X - Polynomial.C (t : ZMod p))
    have hfb_eval : ∀ k ≤ l + 1, ∀ x : ℕ, (fb k).eval (x : ZMod p) = (x.choose k : ZMod p) := by
      intro k hk x
      dsimp [fb]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hprod : (∏ t ∈ range k, (Polynomial.eval (x : ZMod p) (X - Polynomial.C (t : ZMod p)))) =
          (x.descFactorial k : ZMod p) := by
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.prod_range_succ, ihk (by omega), Nat.descFactorial_succ]
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          by_cases hkx : k ≤ x
          · rw [Nat.cast_mul, Nat.cast_sub hkx]; ring
          · have h0 : x.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
            simp [h0]
      have hk_nd : ¬ p ∣ k ! := not_dvd_factorial hp (by omega)
      have hk0 : (k ! : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff (k !) p).mp hk_nd
      rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      field_simp [hk0]
    have hfb_deg : ∀ k ≤ l + 1, (fb k).natDegree = k := by
      intro k hk
      have hk_nd : ¬ p ∣ k ! := not_dvd_factorial hp (by omega)
      have hk0 : ((k ! : ZMod p)⁻¹) ≠ 0 :=
        inv_ne_zero (mt (ZMod.natCast_eq_zero_iff (k !) p).mp hk_nd)
      have hdeg_prod : ∀ n : ℕ, (∏ t ∈ range n, (X - Polynomial.C (t : ZMod p))).natDegree = n := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Finset.prod_range_succ, Polynomial.natDegree_mul
            ((Polynomial.monic_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C _)).ne_zero)
            (Polynomial.monic_X_sub_C _).ne_zero, ihn, Polynomial.natDegree_X_sub_C]
      dsimp [fb]
      rw [Polynomial.natDegree_C_mul hk0, hdeg_prod k]
    have hfb_lc : ∀ k ≤ l + 1, (fb k).coeff k = ((k ! : ZMod p)⁻¹) := by
      intro k hk
      have hmon : (∏ t ∈ range k, (X - Polynomial.C (t : ZMod p))).Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C _)
      have hlc : (fb k).leadingCoeff = ((k ! : ZMod p)⁻¹) := by
        dsimp [fb]
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmon.leadingCoeff, mul_one]
      rw [Polynomial.leadingCoeff, hfb_deg k hk] at hlc
      exact hlc
    suffices hpoly : ∃ c : ℕ → ZMod p,
        (X - Polynomial.C (j : ZMod p)) ^ u =
          Polynomial.C (u ! : ZMod p) * fb u + ∑ k ∈ range u, Polynomial.C (c k) * fb k by
      obtain ⟨c, hc⟩ := hpoly
      refine ⟨c, fun x => ?_⟩
      have hev := congrArg (Polynomial.eval (x : ZMod p)) hc
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_finsetSum] at hev
      rw [hev, hfb_eval u hu x]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hfb_eval k (by have := mem_range.mp hk; omega) x]
    let D : (ZMod p)[X] := (X - Polynomial.C (j : ZMod p)) ^ u - Polynomial.C (u ! : ZMod p) * fb u
    have hD_deg : D = 0 ∨ D.natDegree < u := by
      by_cases hD0 : D = 0
      · exact Or.inl hD0
      · right
        have hu_nd : ¬ p ∣ u ! := not_dvd_factorial hp (by omega)
        have hu0 : (u ! : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff (u !) p).mp hu_nd
        have h1 : ((X - Polynomial.C (j : ZMod p)) ^ u).natDegree = u := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        have h2 : (Polynomial.C (u ! : ZMod p) * fb u).natDegree = u := by
          rw [Polynomial.natDegree_C_mul hu0, hfb_deg u hu]
        have hlc1 : ((X - Polynomial.C (j : ZMod p)) ^ u).coeff u = 1 := by
          have hmon := (Polynomial.monic_X_sub_C (j : ZMod p)).pow u
          rw [Polynomial.Monic, Polynomial.leadingCoeff, h1] at hmon
          exact hmon
        have hlc2 : (Polynomial.C (u ! : ZMod p) * fb u).coeff u = 1 := by
          rw [Polynomial.coeff_C_mul, hfb_lc u hu, mul_inv_cancel₀ hu0]
        have hle : D.natDegree ≤ u :=
          (Polynomial.natDegree_sub_le _ _).trans (by rw [h1, h2, max_self])
        have hne : D.natDegree ≠ u := by
          intro heq
          have hlc : D.coeff u ≠ 0 := by rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr hD0
          apply hlc
          dsimp only [D]
          rw [Polynomial.coeff_sub, hlc1, hlc2, sub_self]
        omega
    suffices hgen : ∀ d : ℕ, d ≤ u → ∀ Q : (ZMod p)[X], (Q = 0 ∨ Q.natDegree < d) →
        ∃ c : ℕ → ZMod p, Q = ∑ k ∈ range d, Polynomial.C (c k) * fb k by
      obtain ⟨c, hc⟩ := hgen u le_rfl D hD_deg
      exact ⟨c, by dsimp [D] at hc; linear_combination hc⟩
    intro d
    induction d with
    | zero =>
      intro _ Q hQ
      have hQ0 : Q = 0 := hQ.elim id (fun h => absurd h (Nat.not_lt_zero _))
      exact ⟨fun _ => 0, by simp [hQ0]⟩
    | succ d ihd =>
      intro hdu Q hQ
      by_cases hQ0 : Q = 0
      · exact ⟨fun _ => 0, by simp [hQ0]⟩
      · have hdeg : Q.natDegree ≤ d := Nat.lt_succ_iff.mp (hQ.resolve_left hQ0)
        have hd_nd : ¬ p ∣ d ! := not_dvd_factorial hp (by omega)
        have hd0 : (d ! : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff (d !) p).mp hd_nd
        let α : ZMod p := Q.coeff d * (d ! : ZMod p)
        let Q' : (ZMod p)[X] := Q - Polynomial.C α * fb d
        have hQ'_deg : Q' = 0 ∨ Q'.natDegree < d := by
          by_cases h0 : Q' = 0
          · exact Or.inl h0
          · right
            have hle : Q'.natDegree ≤ d :=
              (Polynomial.natDegree_sub_le _ _).trans
                (max_le hdeg ((Polynomial.natDegree_C_mul_le _ _).trans
                  (by rw [hfb_deg d (by omega)])))
            have hne : Q'.natDegree ≠ d := by
              intro heq
              have hlc : Q'.coeff d ≠ 0 := by
                rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
              apply hlc
              simp only [Q', Polynomial.coeff_sub, Polynomial.coeff_C_mul, hfb_lc d (by omega), α]
              field_simp [hd0]; ring
            omega
        obtain ⟨c, hc⟩ := ihd (by omega) Q' hQ'_deg
        refine ⟨fun k => if k = d then α else c k, ?_⟩
        rw [Finset.sum_range_succ]
        dsimp only
        rw [ite_eq_left rfl]
        have hcongr : (∑ k ∈ range d, Polynomial.C (if k = d then α else c k) * fb k) =
            ∑ k ∈ range d, Polynomial.C (c k) * fb k :=
          Finset.sum_congr rfl fun k hk => by rw [ite_eq_right (ne_of_lt (mem_range.mp hk))]
        rw [hcongr, ← hc]
        dsimp [Q']; ring
  constructor
  · intro j u hu
    obtain ⟨c, hc⟩ := hpow_zmod j u (by omega)
    calc
      (∑ x ∈ range (v + l + 1), ((x : ZMod p) - (j : ZMod p)) ^ u * f x * f (v + l - x))
        = (u ! : ZMod p) *
            (∑ x ∈ range (v + l + 1), (x.choose u : ZMod p) * f x * f (v + l - x)) +
          ∑ k ∈ range u, c k *
            (∑ x ∈ range (v + l + 1), (x.choose k : ZMod p) * f x * f (v + l - x)) := by
            simp_rw [hc, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
            congr 1
            · refine Finset.sum_congr rfl fun x _ => by ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by
            rw [hbinom_zero u hu, mul_zero, zero_add]
            exact Finset.sum_eq_zero fun k hk => by
              rw [hbinom_zero k (by have := mem_range.mp hk; omega), mul_zero]
  · intro j
    obtain ⟨c, hc⟩ := hpow_zmod j (l + 1) le_rfl
    have hl1_nd : ¬ p ∣ (l + 1)! := not_dvd_factorial hp (by omega)
    have hl10 : ((l + 1)! : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff ((l + 1)!) p).mp hl1_nd
    calc
      (∑ x ∈ range (v + l + 1), ((x : ZMod p) - (j : ZMod p)) ^ (l + 1) * f x * f (v + l - x))
        = ((l + 1)! : ZMod p) *
            (∑ x ∈ range (v + l + 1), (x.choose (l + 1) : ZMod p) * f x * f (v + l - x)) +
          ∑ k ∈ range (l + 1), c k *
            (∑ x ∈ range (v + l + 1), (x.choose k : ZMod p) * f x * f (v + l - x)) := by
            simp_rw [hc, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
            congr 1
            · refine Finset.sum_congr rfl fun x _ => by ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => by ring
      _ = -2 * (v : ZMod p) * f v * bernoulliMod p (l + 1) := by
            rw [hbinom_lead, Finset.sum_eq_zero (fun k hk => by
              rw [hbinom_zero k (by have := mem_range.mp hk; omega), mul_zero]), add_zero]
            field_simp [hl10]

end ShiftedMoments

end Seki
