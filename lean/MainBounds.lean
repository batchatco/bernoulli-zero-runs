import Graded
import BernoulliHankel
import MomentIdentity
import Mathlib.Data.Finset.Max
import Mathlib.FieldTheory.Finite.Basic

/-!
# End-to-end formalization of the Seki, Genocchi, Euler, Wieferich, and depth-two sum theorems

We instantiate `Graded.graded_pairing_run` with the Bernoulli Hankel invertibility theorem
(`BernoulliHankel`) and the generating-function moment identities (`MomentIdentity`) to obtain
completely self-contained, hypothesis-free Lean 4 proofs of:
- `genocchi_run_bound` & `bernoulli_run_bound` (Theorem 2, cases `G` and `B`)
- `euler_run_bound` (Theorem 2, case `E`)
- `seki_bernoulli_bound` & `seki_bernoulli_wieferich_bound` (Theorem 1 for `B` + Wieferich sharpening)
- `seki_euler_bound` & `seki_euler_endpoint_bound` (Theorem 1 for `E` + `E_{p-1} = 0` sharpening)
- `depth_two_sum_eq_bernoulliMod` & `exists_nonzero_depth_two_sum` (§5 finite double sum)
-/

namespace Seki
open Nat Finset Matrix Polynomial

section ReducedConv

/-- Coefficientwise reduction of `gCoeff_conv_poly` to `(ZMod p)[X]`. -/
theorem gCoeffMod_conv_poly {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {m : ℕ} (hm1 : 1 ≤ m) (hmp : m ≤ p - 3) :
    (∑ x ∈ range (m + 1),
      Polynomial.C (ratToZMod p (gCoeff x) * ratToZMod p (gCoeff (m - x))) * X ^ x) =
    -2 * ∑ b ∈ range (m + 1),
      if Even b then
        Polynomial.C (bernoulliMod p b * ((b ! : ZMod p)⁻¹) * ratToZMod p (gCoeff (m + 1 - b))) *
          (X - 1) ^ b * (∑ r ∈ range (m + 1 - b), X ^ r)
      else 0 := by
  have hp : p.Prime := Fact.out
  have hQ := gCoeff_conv_poly hm1
  ext k
  have hQk := congrArg (fun P : ℚ[X] => P.coeff k) hQ
  have hLHS_mod : ratToZMod p ((∑ x ∈ range (m + 1),
      Polynomial.C (gCoeff x * gCoeff (m - x)) * X ^ x).coeff k) =
      (∑ x ∈ range (m + 1),
        Polynomial.C (ratToZMod p (gCoeff x) * ratToZMod p (gCoeff (m - x))) * X ^ x).coeff k := by
    rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, ratToZMod_sum]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hxle : x ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hx)
      rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      split_ifs
      · exact ratToZMod_mul (gCoeff_den_not_dvd hp5 (by omega))
          (gCoeff_den_not_dvd hp5 (by omega))
      · exact ratToZMod_zero p
    · intro x hx
      have hxle : x ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hx)
      rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
      split_ifs
      · exact not_dvd_mul_den (gCoeff_den_not_dvd hp5 (by omega))
          (gCoeff_den_not_dvd hp5 (by omega))
      · simp [hp.not_dvd_one]
  let geomInt : ℕ → ℕ → ℤ[X] := fun b d => (X - 1) ^ b * ∑ r ∈ range d, X ^ r
  have hgeomQ : ∀ b d, ((X - 1 : ℚ[X]) ^ b * ∑ r ∈ range d, X ^ r) =
      (geomInt b d).map (Int.castRingHom ℚ) := fun b d => by
    simp [geomInt, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_sum]
  have hgeomZ : ∀ b d, ((X - 1 : (ZMod p)[X]) ^ b * ∑ r ∈ range d, X ^ r) =
      (geomInt b d).map (Int.castRingHom (ZMod p)) := fun b d => by
    simp [geomInt, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_sum]
  have hterm_nd : ∀ b ∈ range (m + 1), ¬ p ∣
      ((if Even b then
          Polynomial.C (bernoulli b / (b ! : ℚ) * gCoeff (m + 1 - b)) *
            (X - 1) ^ b * (∑ r ∈ range (m + 1 - b), X ^ r)
        else 0).coeff k).den := by
    intro b hb
    have hble : b ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hb)
    split_ifs with hev
    · rw [mul_assoc, hgeomQ, Polynomial.coeff_C_mul, Polynomial.coeff_map, Int.coe_castRingHom]
      have hbfac : ¬ p ∣ b ! := not_dvd_factorial hp (by omega)
      exact not_dvd_mul_den
        (not_dvd_mul_den (not_dvd_div_natCast_den (bernoulli_den_not_dvd hp5 (by omega)) hbfac)
          (gCoeff_den_not_dvd hp5 (by omega)))
        (by simp [hp.not_dvd_one])
    · simp [hp.not_dvd_one]
  have hRHS_mod : ratToZMod p ((-2 * ∑ b ∈ range (m + 1),
      if Even b then
        Polynomial.C (bernoulli b / (b ! : ℚ) * gCoeff (m + 1 - b)) *
          (X - 1) ^ b * (∑ r ∈ range (m + 1 - b), X ^ r)
      else 0).coeff k) =
      (-2 * ∑ b ∈ range (m + 1),
        if Even b then
          Polynomial.C (bernoulliMod p b * ((b ! : ZMod p)⁻¹) * ratToZMod p (gCoeff (m + 1 - b))) *
            (X - 1) ^ b * (∑ r ∈ range (m + 1 - b), X ^ r)
        else 0).coeff k := by
    have hm2Q : (-2 : ℚ[X]) = Polynomial.C (-2 : ℚ) := by rw [map_neg, map_ofNat]
    have hm2Z : (-2 : (ZMod p)[X]) = Polynomial.C (-2 : ZMod p) := by rw [map_neg, map_ofNat]
    rw [hm2Q, hm2Z, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
      ratToZMod_mul (by
        have : (-2 : ℚ) = ((-2 : ℤ) : ℚ) := by norm_num
        rw [this]; simp [hp.not_dvd_one]) (not_dvd_sum_den _ _ hterm_nd),
      show ratToZMod p (-2 : ℚ) = (-2 : ZMod p) by
        rw [show (-2 : ℚ) = ((-2 : ℤ) : ℚ) by norm_num, ratToZMod_intCast]; norm_num,
      ratToZMod_sum _ _ hterm_nd]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    have hble : b ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hb)
    split_ifs with hev
    · rw [mul_assoc, mul_assoc, hgeomQ, hgeomZ, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_map, Polynomial.coeff_map, Int.coe_castRingHom, Int.coe_castRingHom]
      have hbfac : ¬ p ∣ b ! := not_dvd_factorial hp (by omega)
      rw [ratToZMod_mul
        (not_dvd_mul_den (not_dvd_div_natCast_den (bernoulli_den_not_dvd hp5 (by omega)) hbfac)
          (gCoeff_den_not_dvd hp5 (by omega)))
        (by simp [hp.not_dvd_one]),
        ratToZMod_mul (not_dvd_div_natCast_den (bernoulli_den_not_dvd hp5 (by omega)) hbfac)
          (gCoeff_den_not_dvd hp5 (by omega)),
        ratToZMod_div_natCast (bernoulli_den_not_dvd hp5 (by omega)) hbfac,
        ratToZMod_intCast]
      rfl
    · simp [ratToZMod_zero]
  rw [← hLHS_mod, hQk, hRHS_mod]

/-- Coefficientwise reduction of `eCoeff_conv_poly` to `(ZMod p)[X]` for odd `m ≤ p - 2`. -/
theorem eCoeffMod_conv_poly {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {m : ℕ} (hodd : Odd m) (hmp : m ≤ p - 2) :
    (∑ x ∈ range (m + 1),
      Polynomial.C (ratToZMod p (eCoeff x) * ratToZMod p (eCoeff (m - x))) * X ^ x) =
    -2 * ∑ b ∈ range (m + 1),
      if Even b then
        Polynomial.C (bernoulliMod p b * ((b ! : ZMod p)⁻¹) * ratToZMod p (eCoeff (m + 1 - b))) *
          (X - 1) ^ b * (∑ r ∈ range (m + 1 - b), X ^ r)
      else 0 := by
  have hp : p.Prime := Fact.out
  have hQ := eCoeff_conv_poly hodd
  ext k
  have hQk := congrArg (fun P : ℚ[X] => P.coeff k) hQ
  have hLHS_mod : ratToZMod p ((∑ x ∈ range (m + 1),
      Polynomial.C (eCoeff x * eCoeff (m - x)) * X ^ x).coeff k) =
      (∑ x ∈ range (m + 1),
        Polynomial.C (ratToZMod p (eCoeff x) * ratToZMod p (eCoeff (m - x))) * X ^ x).coeff k := by
    rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, ratToZMod_sum]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hxle : x ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hx)
      rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      split_ifs
      · exact ratToZMod_mul (eCoeff_den_not_dvd hp5 (by omega))
          (eCoeff_den_not_dvd hp5 (by omega))
      · exact ratToZMod_zero p
    · intro x hx
      have hxle : x ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hx)
      rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
      split_ifs
      · exact not_dvd_mul_den (eCoeff_den_not_dvd hp5 (by omega))
          (eCoeff_den_not_dvd hp5 (by omega))
      · simp [hp.not_dvd_one]
  let geomInt : ℕ → ℕ → ℤ[X] := fun b d => (X - 1) ^ b * ∑ r ∈ range d, X ^ r
  have hgeomQ : ∀ b d, ((X - 1 : ℚ[X]) ^ b * ∑ r ∈ range d, X ^ r) =
      (geomInt b d).map (Int.castRingHom ℚ) := fun b d => by
    simp [geomInt, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_sum]
  have hgeomZ : ∀ b d, ((X - 1 : (ZMod p)[X]) ^ b * ∑ r ∈ range d, X ^ r) =
      (geomInt b d).map (Int.castRingHom (ZMod p)) := fun b d => by
    simp [geomInt, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_sum]
  have hterm_nd : ∀ b ∈ range (m + 1), ¬ p ∣
      ((if Even b then
          Polynomial.C (bernoulli b / (b ! : ℚ) * eCoeff (m + 1 - b)) *
            (X - 1) ^ b * (∑ r ∈ range (m + 1 - b), X ^ r)
        else 0).coeff k).den := by
    intro b hb
    have hble : b ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hb)
    split_ifs with hev
    · rw [mul_assoc, hgeomQ, Polynomial.coeff_C_mul, Polynomial.coeff_map, Int.coe_castRingHom]
      have hbfac : ¬ p ∣ b ! := not_dvd_factorial hp (by omega)
      exact not_dvd_mul_den
        (not_dvd_mul_den (not_dvd_div_natCast_den (bernoulli_den_not_dvd hp5 (by omega)) hbfac)
          (eCoeff_den_not_dvd hp5 (by omega)))
        (by simp [hp.not_dvd_one])
    · simp [hp.not_dvd_one]
  have hRHS_mod : ratToZMod p ((-2 * ∑ b ∈ range (m + 1),
      if Even b then
        Polynomial.C (bernoulli b / (b ! : ℚ) * eCoeff (m + 1 - b)) *
          (X - 1) ^ b * (∑ r ∈ range (m + 1 - b), X ^ r)
      else 0).coeff k) =
      (-2 * ∑ b ∈ range (m + 1),
        if Even b then
          Polynomial.C (bernoulliMod p b * ((b ! : ZMod p)⁻¹) * ratToZMod p (eCoeff (m + 1 - b))) *
            (X - 1) ^ b * (∑ r ∈ range (m + 1 - b), X ^ r)
        else 0).coeff k := by
    have hm2Q : (-2 : ℚ[X]) = Polynomial.C (-2 : ℚ) := by rw [map_neg, map_ofNat]
    have hm2Z : (-2 : (ZMod p)[X]) = Polynomial.C (-2 : ZMod p) := by rw [map_neg, map_ofNat]
    rw [hm2Q, hm2Z, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
      ratToZMod_mul (by
        have : (-2 : ℚ) = ((-2 : ℤ) : ℚ) := by norm_num
        rw [this]; simp [hp.not_dvd_one]) (not_dvd_sum_den _ _ hterm_nd),
      show ratToZMod p (-2 : ℚ) = (-2 : ZMod p) by
        rw [show (-2 : ℚ) = ((-2 : ℤ) : ℚ) by norm_num, ratToZMod_intCast]; norm_num,
      ratToZMod_sum _ _ hterm_nd]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    have hble : b ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hb)
    split_ifs with hev
    · rw [mul_assoc, mul_assoc, hgeomQ, hgeomZ, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_map, Polynomial.coeff_map, Int.coe_castRingHom, Int.coe_castRingHom]
      have hbfac : ¬ p ∣ b ! := not_dvd_factorial hp (by omega)
      rw [ratToZMod_mul
        (not_dvd_mul_den (not_dvd_div_natCast_den (bernoulli_den_not_dvd hp5 (by omega)) hbfac)
          (eCoeff_den_not_dvd hp5 (by omega)))
        (by simp [hp.not_dvd_one]),
        ratToZMod_mul (not_dvd_div_natCast_den (bernoulli_den_not_dvd hp5 (by omega)) hbfac)
          (eCoeff_den_not_dvd hp5 (by omega)),
        ratToZMod_div_natCast (bernoulli_den_not_dvd hp5 (by omega)) hbfac,
        ratToZMod_intCast]
      rfl
    · simp [ratToZMod_zero]
  rw [← hLHS_mod, hQk, hRHS_mod]

end ReducedConv

section LocalRunTheorems

private lemma isUnit_det_smul {K : Type*} [Field K] {n : ℕ} {κ : K} (hκ : IsUnit κ)
    {M : Matrix (Fin n) (Fin n) K} (hM : IsUnit M.det) :
    IsUnit (Matrix.of (fun a b : Fin n => κ * M a b)).det := by
  have hsmul : Matrix.of (fun a b : Fin n => κ * M a b) = κ • M := by
    ext a b; simp
  rw [hsmul, Matrix.det_smul, Fintype.card_fin]
  exact (hκ.pow n).mul hM

/-- **Theorem 2 (Genocchi case)**: If `h ≥ 1` consecutive even Genocchi numbers ending at
even `n ≤ p - 1` vanish modulo prime `p ≥ 5`, then `h^2 + 5h + 2(h % 2) ≤ n`. -/
theorem genocchi_run_bound {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {n h : ℕ} (hn_ev : Even n) (h1 : 1 ≤ h) (h2h : 2 * h ≤ n) (hnp : n ≤ p - 1)
    (hrun : ∀ k < h, genocchiMod p (n - 2 * k) = 0) :
    h ^ 2 + 5 * h + 2 * (h % 2) ≤ n := by
  have hp : p.Prime := Fact.out
  have hn_ge : 2 * h + 2 ≤ n := by
    by_contra hlt
    have heq : n = 2 * h := by obtain ⟨m, hm⟩ := hn_ev; omega
    have hzero := hrun (h - 1) (by omega)
    have hsub : n - 2 * (h - 1) = 2 := by omega
    rw [hsub] at hzero
    exact genocchiMod_two_ne_zero hzero
  have hh_lt : 2 * h + 1 < p := by omega
  let g : ℕ → ZMod p := fun i => ratToZMod p (gCoeff i)
  have hg_even : ∀ i, Even i → g i = 0 := fun i hev => by
    simp [g, gCoeff_even hev, ratToZMod_zero]
  have hg1 : g 1 ≠ 0 := by
    dsimp [g]; rw [gCoeff_one]
    have h2 : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
    rw [ratToZMod_eq_div 1 2 h2 (by norm_num)]
    have h2z : (2 : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff 2 p).mp h2
    simp [h2z]
  have hg_run : ∀ k < h, g (n - 2 * k - 1) = 0 := by
    intro k hk
    dsimp [g]
    have hj : 2 ≤ n - 2 * k := by omega
    rw [gCoeff_odd_eq hj]
    have hfac : ¬ p ∣ (n - 2 * k)! := not_dvd_factorial hp (by omega)
    rw [ratToZMod_div_natCast (by simpa using genocchi_den_not_dvd hp5 (by omega)) hfac,
      ratToZMod_neg]
    change -genocchiMod p (n - 2 * k) * _ = 0
    rw [hrun k hk, neg_zero, zero_mul]
  let occ := (range n).filter (fun i => Odd i ∧ g i ≠ 0)
  have h1_mem : 1 ∈ occ := by
    simp only [occ, mem_filter, mem_range]
    exact ⟨by omega, odd_one, hg1⟩
  let v := occ.max' ⟨1, h1_mem⟩
  have hv_mem : v ∈ occ := Finset.max'_mem occ ⟨1, h1_mem⟩
  have hv_lt_n : v < n := mem_range.mp (mem_filter.mp hv_mem).1
  have hv_odd : Odd v := (mem_filter.mp hv_mem).2.1
  have hv_nz : g v ≠ 0 := (mem_filter.mp hv_mem).2.2
  have hv_ge1 : 1 ≤ v := Finset.le_max' occ 1 h1_mem
  have hv_gap : v + 1 + 2 * h ≤ n := by
    by_contra hlt
    obtain ⟨m, hm⟩ := hn_ev
    obtain ⟨r, hr⟩ := hv_odd
    have hk_lt : (n - 1 - v) / 2 < h := by omega
    have heq : n - 2 * ((n - 1 - v) / 2) - 1 = v := by omega
    have := hg_run ((n - 1 - v) / 2) hk_lt
    rw [heq] at this
    exact hv_nz this
  have hg_zero_above : ∀ i, v < i → i < n → g i = 0 := by
    intro i hvi hin
    rcases Nat.even_or_odd i with hev | hodd
    · exact hg_even i hev
    · by_contra hnz
      have him : i ∈ occ := mem_filter.mpr ⟨mem_range.mpr hin, hodd, hnz⟩
      have hle := Finset.le_max' occ i him
      omega
  let κ : ZMod p := -2 * (v : ZMod p) * g v
  have hκ_unit : IsUnit κ := by
    rw [isUnit_iff_ne_zero]
    have h2 : (-2 : ZMod p) ≠ 0 := by
      rw [neg_ne_zero]
      intro hz; have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
      have := Nat.le_of_dvd (by decide) hd; omega
    have hv0 : (v : ZMod p) ≠ 0 := by
      intro hz; have hd := (ZMod.natCast_eq_zero_iff v p).mp hz
      have := Nat.le_of_dvd (by omega) hd; omega
    exact mul_ne_zero (mul_ne_zero h2 hv0) hv_nz
  let L : ℕ → ℕ → ZMod p := fun a b => κ * bernoulliMod p (2 * (a + b + 1))
  let Ω := Fin ((v + 1) / 2)
  let R : ℕ → ℕ → Ω → ZMod p := fun a r t =>
    ((2 * t.val : ℕ) : ZMod p) ^ r * g (v + 2 * a - 2 * t.val)
  let S : ℕ → ℕ → Ω → ZMod p := fun b s t =>
    ((2 * t.val : ℕ) : ZMod p) ^ s * g (2 * t.val + (2 * b + 1))
  have hdot : ∀ a b r s : ℕ, a ≤ h / 2 → b < (h + 1) / 2 →
      R a r ⬝ᵥ S b s =
        ∑ x ∈ range (v + (2 * a + 2 * b + 1) + 1),
          ((x : ZMod p) - ((2 * b + 1 : ℕ) : ZMod p)) ^ (r + s) *
            g x * g (v + (2 * a + 2 * b + 1) - x) := by
    intro a b r s ha hb
    let l := 2 * a + 2 * b + 1
    let m := v + l
    have hm_lt : m < n := by omega
    let img : Finset ℕ := Finset.univ.image (fun t : Ω => 2 * t.val + (2 * b + 1))
    have himg_sub : img ⊆ range (m + 1) := by
      intro x hx
      rw [mem_image] at hx
      obtain ⟨t, _, rfl⟩ := hx
      exact mem_range.mpr (by omega)
    have hsum_sub : (∑ x ∈ img,
        ((x : ZMod p) - ((2 * b + 1 : ℕ) : ZMod p)) ^ (r + s) * g x * g (m - x)) =
        ∑ x ∈ range (m + 1),
          ((x : ZMod p) - ((2 * b + 1 : ℕ) : ZMod p)) ^ (r + s) * g x * g (m - x) := by
      refine Finset.sum_subset himg_sub fun x hx hxnot => ?_
      have hxle : x ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hx)
      rcases Nat.even_or_odd x with hxev | hxodd
      · rw [hg_even x hxev, mul_zero, zero_mul]
      · by_cases hlt : x < 2 * b + 1
        · rw [hg_zero_above (m - x) (by omega) (by omega), mul_zero]
        · have hxgt : v < x := by
            by_contra hxv
            obtain ⟨q, hq⟩ := hxodd
            have ht_lt : (x - (2 * b + 1)) / 2 < (v + 1) / 2 := by
              obtain ⟨r0, hr0⟩ := hv_odd; omega
            apply hxnot
            rw [mem_image]
            refine ⟨⟨(x - (2 * b + 1)) / 2, ht_lt⟩, mem_univ _, ?_⟩
            dsimp; omega
          rw [hg_zero_above x hxgt (by omega), mul_zero, zero_mul]
    rw [← hsum_sub, Finset.sum_image (fun t₁ _ t₂ _ heq => Fin.ext (by omega))]
    simp only [dotProduct, R, S]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hsub : ((2 * t.val + (2 * b + 1) : ℕ) : ZMod p) - ((2 * b + 1 : ℕ) : ZMod p) =
        ((2 * t.val : ℕ) : ZMod p) := by push_cast; ring
    have hidx : m - (2 * t.val + (2 * b + 1)) = v + 2 * a - 2 * t.val := by omega
    rw [hsub, hidx, pow_add]
    ring
  have hmom : ∀ a b : ℕ, a ≤ h / 2 → b < (h + 1) / 2 →
      (∀ u ≤ 2 * a + 2 * b + 1,
        (∑ x ∈ range (v + (2 * a + 2 * b + 1) + 1),
          ((x : ZMod p) - ((2 * b + 1 : ℕ) : ZMod p)) ^ u *
            g x * g (v + (2 * a + 2 * b + 1) - x)) = 0) ∧
      ((∑ x ∈ range (v + (2 * a + 2 * b + 1) + 1),
        ((x : ZMod p) - ((2 * b + 1 : ℕ) : ZMod p)) ^ (2 * a + 2 * b + 2) *
          g x * g (v + (2 * a + 2 * b + 1) - x)) = L a b) := by
    intro a b ha hb
    let l := 2 * a + 2 * b + 1
    have hl_odd : Odd l := ⟨a + b, by omega⟩
    have hm_le : v + l ≤ p - 3 := by omega
    have hconv := gCoeffMod_conv_poly hp5 (by omega : 1 ≤ v + l) hm_le
    have hpair := shifted_moment_from_conv hp5 g hl_odd (by omega : v + l ≤ p - 2)
      hconv (fun b0 hb0 _ => hg_zero_above (v + l + 1 - b0) (by omega) (by omega))
    refine ⟨fun u hu => hpair.1 (2 * b + 1) u hu, ?_⟩
    have h2 : l + 1 = 2 * (a + b + 1) := by omega
    simpa [l, L, κ, h2] using hpair.2 (2 * b + 1)
  have hshift : IsUnit (Matrix.of (fun a b : Fin (h / 2) => L (a.val + 1) b.val)).det := by
    have hB := bernoulliBlock_shift_det_isUnit hp5 hh_lt
    convert isUnit_det_smul hκ_unit hB using 2
    ext a b
    simp only [Matrix.of_apply, L]
    rw [show a.val + 1 + b.val + 1 = a.val + b.val + 2 by omega]
  have hbase : IsUnit (Matrix.of (fun a b : Fin ((h + 1) / 2) => L a.val b.val)).det :=
    isUnit_det_smul hκ_unit (bernoulliBlock_base_det_isUnit hp5 hh_lt)
  have hrank := graded_pairing_run h L R S hshift hbase
    (fun a b r s ha hb hrs => by rw [hdot a b r s ha hb]; exact (hmom a b ha hb).1 (r + s) hrs)
    (fun a b r s ha hb hrs => by
      rw [hdot a b r s ha hb, hrs]; exact (hmom a b ha hb).2)
  rw [Fintype.card_fin] at hrank
  exact odd_slots hrank (by omega) hv_gap

/-- **Theorem 2 (Bernoulli case)**: If `h ≥ 1` consecutive even Bernoulli numbers ending at
even `n ≤ p - 3` vanish modulo prime `p ≥ 5`, then `h^2 + 5h + 2(h % 2) ≤ n`. -/
theorem bernoulli_run_bound {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {n h : ℕ} (hn_ev : Even n) (h1 : 1 ≤ h) (h2h : 2 * h ≤ n) (hnp : n ≤ p - 3)
    (hrun : ∀ k < h, bernoulliMod p (n - 2 * k) = 0) :
    h ^ 2 + 5 * h + 2 * (h % 2) ≤ n :=
  genocchi_run_bound hp5 hn_ev h1 h2h (by omega) fun k hk =>
    genocchiMod_eq_zero_of_bernoulliMod_zero hp5 (by omega) (hrun k hk)

/-- **Theorem 2 (Euler case)**: If `h ≥ 1` consecutive even Euler numbers ending at
even `n ≤ p - 1` vanish modulo prime `p ≥ 5`, then `h^2 + 5h + 2(h % 2) ≤ 2n + 2`. -/
theorem euler_run_bound {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {n h : ℕ} (hn_ev : Even n) (h1 : 1 ≤ h) (h2h : 2 * h ≤ n) (hnp : n ≤ p - 1)
    (hrun : ∀ k < h, ((eulerNumber (n - 2 * k) : ℤ) : ZMod p) = 0) :
    h ^ 2 + 5 * h + 2 * (h % 2) ≤ 2 * n + 2 := by
  have hp : p.Prime := Fact.out
  have hn_ge : 2 * h + 2 ≤ n := by
    by_contra hlt
    have heq : n = 2 * h := by obtain ⟨m, hm⟩ := hn_ev; omega
    have hzero := hrun (h - 1) (by omega)
    have hsub : n - 2 * (h - 1) = 2 := by omega
    rw [hsub] at hzero
    exact eulerNumber_two_mod_ne_zero hzero
  have hh_lt : 2 * h + 1 < p := by omega
  let f : ℕ → ZMod p := fun i => ratToZMod p (eCoeff i)
  have hf_even_eq : ∀ i ≤ p - 1, Even i →
      f i = ((eulerNumber i : ℤ) : ZMod p) * ((i ! : ZMod p)⁻¹) := by
    intro i hip hev
    dsimp [f]; rw [eCoeff_even hev]
    have hfac : ¬ p ∣ i ! := not_dvd_factorial hp (by omega)
    rw [ratToZMod_div_natCast (by simp [hp.not_dvd_one]) hfac, ratToZMod_intCast]
  have hf2 : f 2 ≠ 0 := by
    rw [hf_even_eq 2 (by omega) even_two]
    have hfac : ¬ p ∣ 2 ! := not_dvd_factorial hp (by omega)
    have h2z : ((2 ! : ℕ) : ZMod p)⁻¹ ≠ 0 := inv_ne_zero (mt (ZMod.natCast_eq_zero_iff (2 !) p).mp hfac)
    exact mul_ne_zero eulerNumber_two_mod_ne_zero h2z
  have hf_run : ∀ k < h, f (n - 2 * k) = 0 := by
    intro k hk
    have hev : Even (n - 2 * k) := by obtain ⟨m, hm⟩ := hn_ev; exact ⟨m - k, by omega⟩
    rw [hf_even_eq (n - 2 * k) (by omega) hev, hrun k hk, zero_mul]
  let occ := (range n).filter (fun i => Even i ∧ f i ≠ 0)
  have h2_mem : 2 ∈ occ := by
    simp only [occ, mem_filter, mem_range]
    exact ⟨by omega, even_two, hf2⟩
  let v := occ.max' ⟨2, h2_mem⟩
  have hv_mem : v ∈ occ := Finset.max'_mem occ ⟨2, h2_mem⟩
  have hv_lt_n : v < n := mem_range.mp (mem_filter.mp hv_mem).1
  have hv_ev : Even v := (mem_filter.mp hv_mem).2.1
  have hv_nz : f v ≠ 0 := (mem_filter.mp hv_mem).2.2
  have hv_ge2 : 2 ≤ v := Finset.le_max' occ 2 h2_mem
  have hv_gap : v + 2 * h ≤ n := by
    by_contra hlt
    obtain ⟨m, hm⟩ := hn_ev
    obtain ⟨r, hr⟩ := hv_ev
    have hk_lt : (n - v) / 2 < h := by omega
    have heq : n - 2 * ((n - v) / 2) = v := by omega
    have := hf_run ((n - v) / 2) hk_lt
    rw [heq] at this
    exact hv_nz this
  have hf_zero_above : ∀ i, Even i → v < i → i ≤ n → f i = 0 := by
    intro i hiev hvi hin
    by_cases hlt : i < n
    · by_contra hnz
      have him : i ∈ occ := mem_filter.mpr ⟨mem_range.mpr hlt, hiev, hnz⟩
      have hle := Finset.le_max' occ i him
      omega
    · have heq : i = n := by omega
      subst heq
      simpa using hf_run 0 (by omega)
  let κ : ZMod p := -2 * (v : ZMod p) * f v
  have hκ_unit : IsUnit κ := by
    rw [isUnit_iff_ne_zero]
    have h2 : (-2 : ZMod p) ≠ 0 := by
      rw [neg_ne_zero]
      intro hz; have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
      have := Nat.le_of_dvd (by decide) hd; omega
    have hv0 : (v : ZMod p) ≠ 0 := by
      intro hz; have hd := (ZMod.natCast_eq_zero_iff v p).mp hz
      have := Nat.le_of_dvd (by omega) hd; omega
    exact mul_ne_zero (mul_ne_zero h2 hv0) hv_nz
  let L : ℕ → ℕ → ZMod p := fun a b => κ * bernoulliMod p (2 * (a + b + 1))
  let F := h / 2
  let D := (h + 1) / 2
  let Ω := Fin (v / 2 + F + 1) ⊕ Fin (v / 2 + D)
  -- Coordinate integer value: inl t ↦ 2t; inr u ↦ 2u - (2D - 1)
  let coord : Ω → ZMod p := Sum.elim
    (fun t => ((2 * t.val : ℕ) : ZMod p))
    (fun u => ((2 * u.val : ℕ) : ZMod p) - ((2 * D - 1 : ℕ) : ZMod p))
  let R : ℕ → ℕ → Ω → ZMod p := fun a r ω =>
    (coord ω) ^ r * match ω with
      | Sum.inl t => if 2 * t.val ≤ v + 2 * a then f (v + 2 * a - 2 * t.val) else 0
      | Sum.inr u => if 2 * u.val ≤ v + 2 * a + 2 * D - 1 then
          f (v + 2 * a + 2 * D - 1 - 2 * u.val) else 0
  let S : ℕ → ℕ → Ω → ZMod p := fun b s ω =>
    (coord ω) ^ s * match ω with
      | Sum.inl t => f (2 * t.val + (2 * b + 1))
      | Sum.inr u => if 2 * D ≤ 2 * u.val + 2 * b + 2 ∧ 2 * u.val + 2 * b + 2 ≤ v + 2 * D then
          f (2 * u.val + 2 * b + 2 - 2 * D) else 0
  have hdot : ∀ a b r s : ℕ, a ≤ F → b < D →
      R a r ⬝ᵥ S b s =
        ∑ x ∈ range (v + (2 * a + 2 * b + 1) + 1),
          ((x : ZMod p) - ((2 * b + 1 : ℕ) : ZMod p)) ^ (r + s) *
            f x * f (v + (2 * a + 2 * b + 1) - x) := by
    intro a b r s ha hb
    let l := 2 * a + 2 * b + 1
    let m := v + l
    have hm_lt : m ≤ n - 1 := by omega
    obtain ⟨v0, hv0⟩ := hv_ev
    -- Split ∑_{x ≤ m} into odd x (matching inl) and even x (matching inr)
    have hsplit : (∑ x ∈ range (m + 1),
        ((x : ZMod p) - ((2 * b + 1 : ℕ) : ZMod p)) ^ (r + s) * f x * f (m - x)) =
      (∑ x ∈ (range (m + 1)).filter Odd,
        ((x : ZMod p) - ((2 * b + 1 : ℕ) : ZMod p)) ^ (r + s) * f x * f (m - x)) +
      (∑ x ∈ (range (m + 1)).filter Even,
        ((x : ZMod p) - ((2 * b + 1 : ℕ) : ZMod p)) ^ (r + s) * f x * f (m - x)) := by
      have hconv_ev : (range (m + 1)).filter Even = (range (m + 1)).filter (fun x => ¬ Odd x) := by
        ext x; simp [Nat.not_odd_iff_even]
      rw [hconv_ev, Finset.sum_filter_add_sum_filter_not]
    rw [dotProduct, Fintype.sum_sum_type, hsplit]
    congr 1
    · -- Odd x ↔ Sum.inl t with t ≤ v/2 + a
      let imgOdd : Finset ℕ := (range (v / 2 + a + 1)).image (fun t => 2 * t + (2 * b + 1))
      have himg_sub : imgOdd ⊆ (range (m + 1)).filter Odd := by
        intro x hx
        rw [mem_image] at hx; obtain ⟨t, ht, rfl⟩ := hx
        rw [mem_range] at ht
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨t + b, by omega⟩⟩
      have hodd_eq : (∑ x ∈ imgOdd,
          ((x : ZMod p) - ((2 * b + 1 : ℕ) : ZMod p)) ^ (r + s) * f x * f (m - x)) =
          ∑ x ∈ (range (m + 1)).filter Odd,
            ((x : ZMod p) - ((2 * b + 1 : ℕ) : ZMod p)) ^ (r + s) * f x * f (m - x) := by
        refine Finset.sum_subset himg_sub fun x hx hxnot => ?_
        rw [mem_filter, mem_range] at hx
        obtain ⟨k, hk⟩ := hx.2
        have hxlt : x < 2 * b + 1 := by
          by_contra hge
          apply hxnot; rw [mem_image]
          refine ⟨(x - (2 * b + 1)) / 2, mem_range.mpr (by omega), by omega⟩
        have hmx_ev : Even (m - x) := ⟨v0 + a + b - k, by omega⟩
        rw [hf_zero_above (m - x) hmx_ev (by omega) (by omega), mul_zero]
      rw [← hodd_eq, Finset.sum_image (fun t₁ _ t₂ _ heq => by omega)]
      -- Match ∑_{t : Fin (v/2 + F + 1)} with ∑_{t ∈ range (v/2 + a + 1)}
      dsimp only [R, S, coord, Sum.elim]
      rw [Fin.sum_univ_eq_sum_range (fun t =>
        ((2 * t : ℕ) : ZMod p) ^ r * (if 2 * t ≤ v + 2 * a then f (v + 2 * a - 2 * t) else 0) *
          (((2 * t : ℕ) : ZMod p) ^ s * f (2 * t + (2 * b + 1))))]
      trans (∑ t ∈ range (v / 2 + a + 1),
        ((2 * t : ℕ) : ZMod p) ^ r * (if 2 * t ≤ v + 2 * a then f (v + 2 * a - 2 * t) else 0) *
          (((2 * t : ℕ) : ZMod p) ^ s * f (2 * t + (2 * b + 1))))
      · symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun t ht htnot => ?_
        rw [mem_range] at ht htnot
        rw [ite_eq_right (by omega)]; ring
      · refine Finset.sum_congr rfl fun t ht => ?_
        rw [mem_range] at ht
        rw [ite_eq_left (by omega)]
        have hsub : ((2 * t + (2 * b + 1) : ℕ) : ZMod p) - ((2 * b + 1 : ℕ) : ZMod p) =
            ((2 * t : ℕ) : ZMod p) := by push_cast; ring
        have hidx : m - (2 * t + (2 * b + 1)) = v + 2 * a - 2 * t := by omega
        rw [hsub, hidx, pow_add]; ring
    · -- Even x ↔ Sum.inr u with D - 1 - b ≤ u ≤ v/2 + D - 1 - b
      let imgEv : Finset ℕ := (range (v / 2 + 1)).image (fun k => 2 * k)
      have himg_sub : imgEv ⊆ (range (m + 1)).filter Even := by
        intro x hx
        rw [mem_image] at hx; obtain ⟨k, hk, rfl⟩ := hx
        rw [mem_range] at hk
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨k, by omega⟩⟩
      have hev_eq : (∑ x ∈ imgEv,
          ((x : ZMod p) - ((2 * b + 1 : ℕ) : ZMod p)) ^ (r + s) * f x * f (m - x)) =
          ∑ x ∈ (range (m + 1)).filter Even,
            ((x : ZMod p) - ((2 * b + 1 : ℕ) : ZMod p)) ^ (r + s) * f x * f (m - x) := by
        refine Finset.sum_subset himg_sub fun x hx hxnot => ?_
        rw [mem_filter, mem_range] at hx
        obtain ⟨k, hk⟩ := hx.2
        have hxv : v < x := by
          by_contra hle
          apply hxnot; rw [mem_image]
          exact ⟨k, mem_range.mpr (by omega), by omega⟩
        rw [hf_zero_above x ⟨k, hk⟩ hxv (by omega), mul_zero, zero_mul]
      rw [← hev_eq, Finset.sum_image (fun k₁ _ k₂ _ heq => by omega)]
      dsimp only [R, S, coord, Sum.elim]
      rw [Fin.sum_univ_eq_sum_range (fun u =>
        (((2 * u : ℕ) : ZMod p) - ((2 * D - 1 : ℕ) : ZMod p)) ^ r *
          (if 2 * u ≤ v + 2 * a + 2 * D - 1 then f (v + 2 * a + 2 * D - 1 - 2 * u) else 0) *
          ((((2 * u : ℕ) : ZMod p) - ((2 * D - 1 : ℕ) : ZMod p)) ^ s *
            (if 2 * D ≤ 2 * u + 2 * b + 2 ∧ 2 * u + 2 * b + 2 ≤ v + 2 * D then
              f (2 * u + 2 * b + 2 - 2 * D) else 0)))]
      let uImg : Finset ℕ := (range (v / 2 + 1)).image (fun k => k + (D - 1 - b))
      have huImg_sub : uImg ⊆ range (v / 2 + D) := by
        intro u hu
        rw [mem_image] at hu; obtain ⟨k, hk, rfl⟩ := hu
        rw [mem_range] at hk
        exact mem_range.mpr (by omega)
      trans (∑ u ∈ uImg,
        (((2 * u : ℕ) : ZMod p) - ((2 * D - 1 : ℕ) : ZMod p)) ^ r *
          (if 2 * u ≤ v + 2 * a + 2 * D - 1 then f (v + 2 * a + 2 * D - 1 - 2 * u) else 0) *
          ((((2 * u : ℕ) : ZMod p) - ((2 * D - 1 : ℕ) : ZMod p)) ^ s *
            (if 2 * D ≤ 2 * u + 2 * b + 2 ∧ 2 * u + 2 * b + 2 ≤ v + 2 * D then
              f (2 * u + 2 * b + 2 - 2 * D) else 0)))
      · symm
        refine Finset.sum_subset huImg_sub fun u hu hunot => ?_
        rw [mem_range] at hu
        have hcond : ¬ (2 * D ≤ 2 * u + 2 * b + 2 ∧ 2 * u + 2 * b + 2 ≤ v + 2 * D) := by
          intro hboth
          apply hunot; rw [mem_image]
          exact ⟨u - (D - 1 - b), mem_range.mpr (by omega), by omega⟩
        rw [ite_eq_right hcond]; ring
      · rw [Finset.sum_image (fun k₁ _ k₂ _ heq => by omega)]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [mem_range] at hk
        have hc1 : 2 * (k + (D - 1 - b)) ≤ v + 2 * a + 2 * D - 1 := by omega
        have hc2 : 2 * D ≤ 2 * (k + (D - 1 - b)) + 2 * b + 2 ∧
            2 * (k + (D - 1 - b)) + 2 * b + 2 ≤ v + 2 * D := by omega
        rw [ite_eq_left hc1, ite_eq_left hc2]
        have hidx1 : v + 2 * a + 2 * D - 1 - 2 * (k + (D - 1 - b)) = m - 2 * k := by omega
        have hidx2 : 2 * (k + (D - 1 - b)) + 2 * b + 2 - 2 * D = 2 * k := by omega
        have hcoord_nat : 2 * (k + (D - 1 - b)) + (2 * b + 1) = 2 * k + (2 * D - 1) := by omega
        have hcoord : ((2 * (k + (D - 1 - b)) : ℕ) : ZMod p) - ((2 * D - 1 : ℕ) : ZMod p) =
            ((2 * k : ℕ) : ZMod p) - ((2 * b + 1 : ℕ) : ZMod p) := by
          have hz : ((2 * (k + (D - 1 - b)) + (2 * b + 1) : ℕ) : ZMod p) =
              ((2 * k + (2 * D - 1) : ℕ) : ZMod p) := congrArg Nat.cast hcoord_nat
          push_cast at hz ⊢
          linear_combination hz
        rw [hidx1, hidx2, hcoord, pow_add]; ring
  have hmom : ∀ a b : ℕ, a ≤ F → b < D →
      (∀ u ≤ 2 * a + 2 * b + 1,
        (∑ x ∈ range (v + (2 * a + 2 * b + 1) + 1),
          ((x : ZMod p) - ((2 * b + 1 : ℕ) : ZMod p)) ^ u *
            f x * f (v + (2 * a + 2 * b + 1) - x)) = 0) ∧
      ((∑ x ∈ range (v + (2 * a + 2 * b + 1) + 1),
        ((x : ZMod p) - ((2 * b + 1 : ℕ) : ZMod p)) ^ (2 * a + 2 * b + 2) *
          f x * f (v + (2 * a + 2 * b + 1) - x)) = L a b) := by
    intro a b ha hb
    let l := 2 * a + 2 * b + 1
    have hl_odd : Odd l := ⟨a + b, by omega⟩
    have hm_odd : Odd (v + l) := by
      obtain ⟨v0, hv0⟩ := hv_ev
      exact ⟨v0 + a + b, by omega⟩
    have hm_le : v + l ≤ p - 2 := by omega
    have hconv := eCoeffMod_conv_poly hp5 hm_odd hm_le
    have hpair := shifted_moment_from_conv hp5 f hl_odd hm_le
      hconv (fun b0 hb0 hb0ev => by
        obtain ⟨v0, hv0⟩ := hv_ev
        obtain ⟨c, hc⟩ := hb0ev
        exact hf_zero_above (v + l + 1 - b0) ⟨v0 + a + b + 1 - c, by omega⟩ (by omega) (by omega))
    refine ⟨fun u hu => hpair.1 (2 * b + 1) u hu, ?_⟩
    have h2 : l + 1 = 2 * (a + b + 1) := by omega
    simpa [l, L, κ, h2] using hpair.2 (2 * b + 1)
  have hshift : IsUnit (Matrix.of (fun a b : Fin (h / 2) => L (a.val + 1) b.val)).det := by
    have hB := bernoulliBlock_shift_det_isUnit hp5 hh_lt
    convert isUnit_det_smul hκ_unit hB using 2
    ext a b
    simp only [Matrix.of_apply, L]
    rw [show a.val + 1 + b.val + 1 = a.val + b.val + 2 by omega]
  have hbase : IsUnit (Matrix.of (fun a b : Fin ((h + 1) / 2) => L a.val b.val)).det :=
    isUnit_det_smul hκ_unit (bernoulliBlock_base_det_isUnit hp5 hh_lt)
  have hrank := graded_pairing_run h L R S hshift hbase
    (fun a b r s ha hb hrs => by rw [hdot a b r s ha hb]; exact (hmom a b ha hb).1 (r + s) hrs)
    (fun a b r s ha hb hrs => by
      rw [hdot a b r s ha hb, hrs]; exact (hmom a b ha hb).2)
  have hcard : Fintype.card Ω ≤ v + h + 1 := by
    simp only [Ω, Fintype.card_sum, Fintype.card_fin, F, D]
    obtain ⟨v0, hv0⟩ := hv_ev
    omega
  exact mixed_slots hrank hcard hv_gap

end LocalRunTheorems

section TerminalTheorems

/-- **Theorem 1 (Bernoulli case, Seki's power-saving bound)**:
For every prime `p ≥ 5` and odd `3 ≤ δ ≤ p - 2`, if `B_{p-k} ≡ 0 (mod p)` for all odd `k` with
`3 ≤ k < δ`, then `(δ + 2)^2 ≤ 4p + 13`. -/
theorem seki_bernoulli_bound {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {δ : ℕ} (hδ_odd : Odd δ) (hδ3 : 3 ≤ δ) (hδp : δ ≤ p - 2)
    (hzeros : ∀ k, Odd k → 3 ≤ k → k < δ → bernoulliMod p (p - k) = 0) :
    (δ + 2) ^ 2 ≤ 4 * p + 13 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  by_cases h3 : δ = 3
  · subst h3; omega
  · let h := (δ - 3) / 2
    have hh1 : 1 ≤ h := by obtain ⟨a, ha⟩ := hδ_odd; omega
    have hδeq : δ = 2 * h + 3 := by obtain ⟨a, ha⟩ := hδ_odd; omega
    have hn_ev : Even (p - 3) := by obtain ⟨m, hm⟩ := hp_odd; exact ⟨m - 1, by omega⟩
    have hloc := bernoulli_run_bound hp5 hn_ev hh1 (by omega) le_rfl (fun k hk => by
      have heq : p - 3 - 2 * k = p - (2 * k + 3) := by omega
      rw [heq]
      exact hzeros (2 * k + 3) ⟨k + 1, by omega⟩ (by omega) (by omega))
    have hsq := terminal_square hδeq hloc
    omega

/-- Existential form of Seki's power-saving bound: for every prime `p ≥ 5`, there exists an odd
weight `k` with `3 ≤ k ≤ p - 2` and `(k + 2)^2 ≤ 4p + 13` such that `p ∤ num(B_{p-k})`. -/
theorem exists_bernoulliMod_ne_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∃ k : ℕ, Odd k ∧ 3 ≤ k ∧ k ≤ p - 2 ∧ (k + 2) ^ 2 ≤ 4 * p + 13 ∧
      bernoulliMod p (p - k) ≠ 0 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  let s := (range (p - 1)).filter (fun k => Odd k ∧ 3 ≤ k ∧ bernoulliMod p (p - k) ≠ 0)
  have hmem : p - 2 ∈ s := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, by omega, ?_⟩
    · obtain ⟨m, hm⟩ := hp_odd; exact ⟨m - 1, by omega⟩
    · rw [show p - (p - 2) = 2 by omega]
      exact bernoulliMod_two_ne_zero hp5
  let δ := s.min' ⟨p - 2, hmem⟩
  have hδ_mem : δ ∈ s := Finset.min'_mem s ⟨p - 2, hmem⟩
  have hδ_lt : δ < p - 1 := mem_range.mp (mem_filter.mp hδ_mem).1
  have hδ_odd : Odd δ := (mem_filter.mp hδ_mem).2.1
  have hδ3 : 3 ≤ δ := (mem_filter.mp hδ_mem).2.2.1
  have hδ_nz : bernoulliMod p (p - δ) ≠ 0 := (mem_filter.mp hδ_mem).2.2.2
  have hzeros : ∀ k, Odd k → 3 ≤ k → k < δ → bernoulliMod p (p - k) = 0 := by
    intro k hk_odd hk3 hklt
    by_contra hnz
    have hkm : k ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega), hk_odd, hk3, hnz⟩
    have hle := Finset.min'_le s k hkm
    omega
  exact ⟨δ, hδ_odd, hδ3, by omega, seki_bernoulli_bound hp5 hδ_odd hδ3 (by omega) hzeros, hδ_nz⟩

/-- **Base-2 Wieferich sharpening (Corollary)**:
With `w = 1` if `p^2 ∣ 2^(p-1) - 1` and `w = 0` otherwise, and `h = (δ - 3) / 2`,
`(δ + 2 + 2w)^2 + 8 ((h + w) % 2) ≤ 4p + 13 + 8w`. -/
theorem seki_bernoulli_wieferich_bound {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {δ : ℕ} (hδ_odd : Odd δ) (hδ3 : 3 ≤ δ) (hδp : δ ≤ p - 2)
    (hzeros : ∀ k, Odd k → 3 ≤ k → k < δ → bernoulliMod p (p - k) = 0) :
    let w := if p ^ 2 ∣ 2 ^ (p - 1) - 1 then 1 else 0
    let h := (δ - 3) / 2
    (δ + 2 + 2 * w) ^ 2 + 8 * ((h + w) % 2) ≤ 4 * p + 13 + 8 * w := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  dsimp only
  split_ifs with hw
  · -- Wieferich prime: G_{p-1} ≡ 0 (mod p) extends the Genocchi zero run to length h + 1 at n = p - 1
    have hGpred : genocchiMod p (p - 1) = 0 :=
      (genocchiMod_pred_eq_zero_iff_wieferich hp5).mpr hw
    let h := (δ - 3) / 2
    have hδeq : δ = 2 * h + 3 := by obtain ⟨a, ha⟩ := hδ_odd; omega
    have hn_ev : Even (p - 1) := by obtain ⟨m, hm⟩ := hp_odd; exact ⟨m, by omega⟩
    have hloc := genocchi_run_bound hp5 hn_ev (by omega : 1 ≤ h + 1) (by omega) le_rfl
      (fun k hk => by
        rcases k with _ | k
        · simpa using hGpred
        · have heq : p - 1 - 2 * (k + 1) = p - (2 * k + 3) := by omega
          rw [heq]
          exact genocchiMod_eq_zero_of_bernoulliMod_zero hp5 (by omega)
            (hzeros (2 * k + 3) ⟨k + 1, by omega⟩ (by omega) (by omega)))
    have hsq : (δ + 2 + 2 * 1) ^ 2 + 8 * ((h + 1) % 2) =
        4 * ((h + 1) ^ 2 + 5 * (h + 1) + 2 * ((h + 1) % 2)) + 25 := by
      rw [hδeq]; ring
    change (δ + 2 + 2 * 1) ^ 2 + 8 * ((h + 1) % 2) ≤ 4 * p + 13 + 8 * 1
    omega
  · -- Non-Wieferich prime: parity-refined bound from Bernoulli run at n = p - 3
    by_cases h3 : δ = 3
    · subst h3; omega
    · let h := (δ - 3) / 2
      have hh1 : 1 ≤ h := by obtain ⟨a, ha⟩ := hδ_odd; omega
      have hδeq : δ = 2 * h + 3 := by obtain ⟨a, ha⟩ := hδ_odd; omega
      have hn_ev : Even (p - 3) := by obtain ⟨m, hm⟩ := hp_odd; exact ⟨m - 1, by omega⟩
      have hloc := bernoulli_run_bound hp5 hn_ev hh1 (by omega) le_rfl (fun k hk => by
        have heq : p - 3 - 2 * k = p - (2 * k + 3) := by omega
        rw [heq]
        exact hzeros (2 * k + 3) ⟨k + 1, by omega⟩ (by omega) (by omega))
      have hsq : (δ + 2) ^ 2 + 8 * (h % 2) =
          4 * (h ^ 2 + 5 * h + 2 * (h % 2)) + 25 := by
        rw [hδeq]; ring
      change (δ + 2) ^ 2 + 8 * (h % 2) ≤ 4 * p + 13
      omega

/-- **Alternating odd-power congruence for Euler numbers**:
For every odd prime `p ≥ 5` and even `n` with `2 ≤ n`,
`E_n ≡ 2 * ∑_{r=0}^{(p-3)/2} (-1)^r (2r + 1)^n (mod p)`. -/
theorem eulerNumber_even_mod_eq_alt_sum {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {n : ℕ} (hn_ev : Even n) (hn2 : 2 ≤ n) :
    ((eulerNumber n : ℤ) : ZMod p) =
      2 * ∑ r ∈ range ((p - 1) / 2),
        ((-1 : ZMod p) ^ r) * (((2 * r + 1 : ℕ) : ZMod p) ^ n) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  let P : ℤ → ℤ := fun y =>
    ∑ j ∈ range (n + 1), ((n.choose j : ℕ) : ℤ) * eulerNumber j * y ^ (n - j)
  -- Functional equation: P(x + 1) + P(x - 1) = 2 * x^n
  have hfeq : ∀ x : ℤ, P (x + 1) + P (x - 1) = 2 * x ^ n := by
    intro x
    dsimp only [P]
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ range (n + 1),
        ((n.choose j : ℕ) : ℤ) * eulerNumber j * (x + 1) ^ (n - j) +
        ((n.choose j : ℕ) : ℤ) * eulerNumber j * (x - 1) ^ (n - j) =
        ∑ k ∈ range (n - j + 1),
          ((n.choose j : ℕ) : ℤ) * eulerNumber j * (((n - j).choose k : ℕ) : ℤ) *
            x ^ k * (1 + (-1 : ℤ) ^ (n - j - k)) := by
      intro j _
      rw [add_pow, sub_eq_add_neg, add_pow, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow]; ring
    rw [Finset.sum_congr rfl hterm]
    -- Re-index over k ≤ n and j ≤ n - k
    have hswap : (∑ j ∈ range (n + 1), ∑ k ∈ range (n - j + 1),
        ((n.choose j : ℕ) : ℤ) * eulerNumber j * (((n - j).choose k : ℕ) : ℤ) *
          x ^ k * (1 + (-1 : ℤ) ^ (n - j - k))) =
        ∑ k ∈ range (n + 1), ((n.choose k : ℕ) : ℤ) * x ^ k *
          (∑ j ∈ range (n - k + 1),
            (((n - k).choose j : ℕ) : ℤ) * eulerNumber j * (1 + (-1 : ℤ) ^ (n - k - j))) := by
      -- Extend inner sums to range (n + 1) using indicator k + j ≤ n
      have hL : (∑ j ∈ range (n + 1), ∑ k ∈ range (n - j + 1),
          ((n.choose j : ℕ) : ℤ) * eulerNumber j * (((n - j).choose k : ℕ) : ℤ) *
            x ^ k * (1 + (-1 : ℤ) ^ (n - j - k))) =
          ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
            if j + k ≤ n then
              ((n.choose j : ℕ) : ℤ) * eulerNumber j * (((n - j).choose k : ℕ) : ℤ) *
                x ^ k * (1 + (-1 : ℤ) ^ (n - j - k))
            else 0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjle : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
        trans (∑ k ∈ range (n - j + 1),
          if j + k ≤ n then
            ((n.choose j : ℕ) : ℤ) * eulerNumber j * (((n - j).choose k : ℕ) : ℤ) *
              x ^ k * (1 + (-1 : ℤ) ^ (n - j - k))
          else 0)
        · refine Finset.sum_congr rfl fun k hk => ?_
          rw [ite_eq_left (by have := mem_range.mp hk; omega)]
        · refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hknt => ?_
          rw [mem_range] at hk hknt
          exact ite_eq_right (by omega)
      have hR : (∑ k ∈ range (n + 1), ((n.choose k : ℕ) : ℤ) * x ^ k *
          (∑ j ∈ range (n - k + 1),
            (((n - k).choose j : ℕ) : ℤ) * eulerNumber j * (1 + (-1 : ℤ) ^ (n - k - j)))) =
          ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1),
            if j + k ≤ n then
              ((n.choose k : ℕ) : ℤ) * x ^ k *
                ((((n - k).choose j : ℕ) : ℤ) * eulerNumber j * (1 + (-1 : ℤ) ^ (n - k - j)))
            else 0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [Finset.mul_sum]
        trans (∑ j ∈ range (n - k + 1),
          if j + k ≤ n then
            ((n.choose k : ℕ) : ℤ) * x ^ k *
              ((((n - k).choose j : ℕ) : ℤ) * eulerNumber j * (1 + (-1 : ℤ) ^ (n - k - j)))
          else 0)
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [ite_eq_left (by have := mem_range.mp hj; omega)]
        · refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hjnt => ?_
          rw [mem_range] at hj hjnt
          exact ite_eq_right (by omega)
      rw [hL, hR, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hjk
      · have hch : n.choose j * (n - j).choose k = n.choose k * (n - k).choose j := by
          have hsub : n - j - k = n - k - j := by omega
          have h1 : n.choose j * (n - j).choose k * (j ! * k ! * (n - j - k)!) = n ! := by
            calc
              n.choose j * (n - j).choose k * (j ! * k ! * (n - j - k)!)
                = n.choose j * j ! * ((n - j).choose k * k ! * (n - j - k)!) := by ring
              _ = n.choose j * j ! * (n - j)! := by
                  rw [Nat.choose_mul_factorial_mul_factorial (by omega)]
              _ = n ! := Nat.choose_mul_factorial_mul_factorial (by omega)
          have h2 : n.choose k * (n - k).choose j * (j ! * k ! * (n - j - k)!) = n ! := by
            calc
              n.choose k * (n - k).choose j * (j ! * k ! * (n - j - k)!)
                = n.choose k * k ! * ((n - k).choose j * j ! * (n - k - j)!) := by rw [hsub]; ring
              _ = n.choose k * k ! * (n - k)! := by
                  rw [Nat.choose_mul_factorial_mul_factorial (by omega)]
              _ = n ! := Nat.choose_mul_factorial_mul_factorial (by omega)
          have hnz : j ! * k ! * (n - j - k)! ≠ 0 := by positivity
          exact Nat.mul_right_cancel (Nat.pos_of_ne_zero hnz) (h1.trans h2.symm)
        have hchZ : ((n.choose j : ℕ) : ℤ) * (((n - j).choose k : ℕ) : ℤ) =
            ((n.choose k : ℕ) : ℤ) * (((n - k).choose j : ℕ) : ℤ) := by exact_mod_cast hch
        have hsub : n - j - k = n - k - j := by omega
        rw [hsub]
        linear_combination eulerNumber j * x ^ k * (1 + (-1 : ℤ) ^ (n - k - j)) * hchZ
      · rfl
    rw [hswap]
    have hinner : ∀ m : ℕ,
        (∑ j ∈ range (m + 1),
          ((m.choose j : ℕ) : ℤ) * eulerNumber j * (1 + (-1 : ℤ) ^ (m - j))) =
        if m = 0 then 2 else 0 := by
      intro m
      have hrew : (∑ j ∈ range (m + 1),
          ((m.choose j : ℕ) : ℤ) * eulerNumber j * (1 + (-1 : ℤ) ^ (m - j))) =
          2 * ∑ j ∈ range (m + 1),
            if Even (m - j) then ((m.choose j : ℕ) : ℤ) * eulerNumber j else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases Nat.even_or_odd (m - j) with hev | hodd
        · rw [ite_eq_left hev, hev.neg_one_pow]; ring
        · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd), hodd.neg_one_pow]; ring
      rw [hrew, sum_choose_even_eulerNumber]
      split_ifs <;> ring
    rw [Finset.sum_eq_single n]
    · rw [Nat.sub_self, Nat.choose_self, Nat.cast_one, one_mul, hinner 0, ite_eq_left rfl]; ring
    · intro k hk hkn
      have hne : n - k ≠ 0 := by have := mem_range.mp hk; omega
      rw [hinner (n - k), ite_eq_right hne, mul_zero]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  -- P is an even function since n is even and E_j = 0 for odd j
  have hPeven : ∀ y : ℤ, P (-y) = P y := by
    intro y
    dsimp only [P]
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases Nat.even_or_odd j with hjev | hjodd
    · have hsub_ev : Even (n - j) := by
        obtain ⟨a, ha⟩ := hn_ev; obtain ⟨b, hb⟩ := hjev; exact ⟨a - b, by omega⟩
      rw [hsub_ev.neg_pow]
    · rw [eulerNumber_eq_zero_of_odd hjodd, mul_zero, zero_mul, zero_mul]
  -- P(1) = P(-1) = 0 from P(1) + P(-1) = 2 * 0^n = 0
  have hP1 : P 1 = 0 := by
    have h0 := hfeq 0
    rw [zero_add, zero_sub, hPeven 1, zero_pow (by omega : n ≠ 0), mul_zero] at h0
    linarith
  have hPm1 : P (-1) = 0 := by rw [hPeven, hP1]
  -- P(0) = E_n
  have hP0 : P 0 = eulerNumber n := by
    dsimp only [P]
    rw [Finset.sum_eq_single n]
    · simp
    · intro j hj hjn
      have hne : n - j ≠ 0 := by have := mem_range.mp hj; omega
      rw [zero_pow hne, mul_zero]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  -- Telescope ∑_{r=0}^{(p-3)/2} (-1)^r (P(2r+2) + P(2r)) = P(0) + (-1)^((p-3)/2) P(p-1)
  have htele : ∀ K : ℕ, 1 ≤ K →
      (∑ r ∈ range K, (-1 : ℤ) ^ r * (P (2 * (r : ℤ) + 2) + P (2 * (r : ℤ)))) =
        P 0 + (-1 : ℤ) ^ (K - 1) * P (2 * (K : ℤ)) := by
    intro K hK
    induction K with
    | zero => omega
    | succ K ih =>
      rcases K with _ | K
      · simp [add_comm]
      · rw [Finset.sum_range_succ, ih (by omega)]
        have hpow : (-1 : ℤ) ^ (K + 1) = -((-1 : ℤ) ^ K) := by rw [pow_succ]; ring
        push_cast
        have h2 : 2 * ((K : ℤ) + 1) + 2 = 2 * ((K : ℤ) + 1 + 1) := by ring
        rw [h2, hpow]
        ring
  have hK : 1 ≤ (p - 1) / 2 := by omega
  have hsumZ : P 0 + (-1 : ℤ) ^ ((p - 1) / 2 - 1) * P (2 * (((p - 1) / 2 : ℕ) : ℤ)) =
      2 * ∑ r ∈ range ((p - 1) / 2), (-1 : ℤ) ^ r * ((2 * (r : ℤ) + 1) ^ n) := by
    rw [← htele ((p - 1) / 2) hK, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hfe := hfeq (2 * (r : ℤ) + 1)
    have h1 : (2 * (r : ℤ) + 1) + 1 = 2 * (r : ℤ) + 2 := by ring
    have h2 : (2 * (r : ℤ) + 1) - 1 = 2 * (r : ℤ) := by ring
    rw [h1, h2] at hfe
    rw [hfe]; ring
  have h2K : (2 * (((p - 1) / 2 : ℕ) : ℤ)) = (p : ℤ) - 1 := by
    obtain ⟨m, hm⟩ := hp_odd; omega
  rw [hP0, h2K] at hsumZ
  have hcast := congrArg (Int.cast : ℤ → ZMod p) hsumZ
  have hPp1 : ((P ((p : ℤ) - 1) : ℤ) : ZMod p) = 0 := by
    have hmod : ((P ((p : ℤ) - 1) : ℤ) : ZMod p) = ((P (-1) : ℤ) : ZMod p) := by
      dsimp only [P]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
    rw [hmod, hPm1, Int.cast_zero]
  rw [Int.cast_add, Int.cast_mul, hPp1, mul_zero, add_zero, Int.cast_mul, Int.cast_ofNat,
    Int.cast_sum] at hcast
  rw [hcast]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  push_cast
  rfl

/-- For prime `p ≥ 5`, `E_{p-1} ≡ 1 - (-1)^((p-1)/2) (mod p)`; in particular, `E_{p-1} ≡ 0 (mod p)`
whenever `p ≡ 1 (mod 4)`. -/
theorem eulerNumber_pred_mod {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ((eulerNumber (p - 1) : ℤ) : ZMod p) = 1 - (-1 : ZMod p) ^ ((p - 1) / 2) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hne : Even (p - 1) := by obtain ⟨m, hm⟩ := hp_odd; exact ⟨m, by omega⟩
  rw [eulerNumber_even_mod_eq_alt_sum hp5 hne (by omega)]
  have hflt : ∀ r ∈ range ((p - 1) / 2), (((2 * r + 1 : ℕ) : ZMod p) ^ (p - 1)) = 1 := by
    intro r hr
    have hrlt : r < (p - 1) / 2 := mem_range.mp hr
    have hnz : ((2 * r + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff (2 * r + 1) p).mp hz
      have := Nat.le_of_dvd (by omega) hd
      omega
    exact ZMod.pow_card_sub_one_eq_one hnz
  rw [Finset.sum_congr rfl (fun r hr => by rw [hflt r hr, mul_one])]
  -- 2 * ∑_{r=0}^{K-1} (-1)^r = 1 - (-1)^K
  have hgeom : ∀ K : ℕ, (2 : ZMod p) * (∑ r ∈ range K, (-1 : ZMod p) ^ r) =
      1 - (-1 : ZMod p) ^ K := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  exact hgeom ((p - 1) / 2)

theorem eulerNumber_pred_mod_zero_of_mod_four {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hp4 : p % 4 = 1) : ((eulerNumber (p - 1) : ℤ) : ZMod p) = 0 := by
  rw [eulerNumber_pred_mod hp5]
  have hev : Even ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
  rw [hev.neg_one_pow, sub_self]

/-- Euler numbers at positive even indices have period `p - 1` modulo `p`. -/
theorem eulerNumber_period_mod {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {n : ℕ} (hne : Even n) (hn : 2 ≤ n) :
    ((eulerNumber (n + (p - 1)) : ℤ) : ZMod p) = ((eulerNumber n : ℤ) : ZMod p) := by
  have hpodd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hpe : Even (p - 1) := by obtain ⟨a, ha⟩ := hpodd; exact ⟨a, by omega⟩
  rw [eulerNumber_even_mod_eq_alt_sum hp5 (hne.add hpe) (by omega),
      eulerNumber_even_mod_eq_alt_sum hp5 hne hn]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrlt := mem_range.mp hr
  have hunit : ((2 * r + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff (2 * r + 1) p).mp hz
    have := Nat.le_of_dvd (by omega) hd
    omega
  rw [pow_add, ZMod.pow_card_sub_one_eq_one hunit, mul_one]

/-- The periodic Euler zero-run bound in Section 4 (arbitrary positive even endpoint `n`),
including the `p ≡ 1 (mod 4)` and parity sharpenings. -/
theorem euler_run_bound_all {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {n h : ℕ} (he : Even n) (h1 : 1 ≤ h) (hlen : 2 * h ≤ n)
    (hrun : ∀ k < h, ((eulerNumber (n - 2 * k) : ℤ) : ZMod p) = 0) :
    (2 * h + 5) ^ 2 + 8 * (h % 2) ≤ 8 * p + 9 + (if p % 4 = 1 then 16 else 0) := by
  obtain ⟨m, hm⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ht : n ≤ p - 1
    · have hloc := euler_run_bound hp5 he h1 hlen ht hrun
      have hsq : (2 * h + 5) ^ 2 + 8 * (h % 2) =
          4 * (h ^ 2 + 5 * h + 2 * (h % 2)) + 25 := by ring
      split
      · omega
      · rename_i hmod
        have hne : n ≠ p - 1 := by
          intro heq
          have hz := hrun 0 h1
          have hodd : Odd ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
          rw [heq, Nat.mul_zero, Nat.sub_zero, eulerNumber_pred_mod hp5, hodd.neg_one_pow,
              sub_neg_eq_add, one_add_one_eq_two] at hz
          have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
          have := Nat.le_of_dvd (by decide : 0 < 2) hd
          omega
        obtain ⟨a, ha⟩ := he
        omega
    · obtain ⟨a, ha⟩ := he
      have hfit : 2 * h ≤ n - (p - 1) := by
        by_contra hlt
        have hz := hrun (a - m - 1) (by omega)
        have heq : n - 2 * (a - m - 1) = 2 + (p - 1) := by omega
        rw [heq, eulerNumber_period_mod hp5 even_two le_rfl] at hz
        exact eulerNumber_two_mod_ne_zero hz
      apply ih (n - (p - 1)) (by omega) ⟨a - m, by omega⟩ hfit
      intro k hk
      have hkn : Even (n - (p - 1) - 2 * k) := ⟨a - m - k, by omega⟩
      rw [← eulerNumber_period_mod hp5 hkn (by omega),
          show n - (p - 1) - 2 * k + (p - 1) = n - 2 * k by omega]
      exact hrun k hk

/-- **Theorem 1 (Euler case)**: For every prime `p ≥ 5` and odd `3 ≤ δ ≤ p - 2`, if
`E_{p-k} ≡ 0 (mod p)` for all odd `k` with `3 ≤ k < δ`, then `(δ + 2)^2 ≤ 8p + 9`. -/
theorem seki_euler_bound {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {δ : ℕ} (hδ_odd : Odd δ) (hδ3 : 3 ≤ δ) (hδp : δ ≤ p - 2)
    (hzeros : ∀ k, Odd k → 3 ≤ k → k < δ → ((eulerNumber (p - k) : ℤ) : ZMod p) = 0) :
    (δ + 2) ^ 2 ≤ 8 * p + 9 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  by_cases h3 : δ = 3
  · subst h3; omega
  · let h := (δ - 3) / 2
    have hh1 : 1 ≤ h := by obtain ⟨a, ha⟩ := hδ_odd; omega
    have hδeq : δ = 2 * h + 3 := by obtain ⟨a, ha⟩ := hδ_odd; omega
    have hn_ev : Even (p - 3) := by obtain ⟨m, hm⟩ := hp_odd; exact ⟨m - 1, by omega⟩
    have hloc := euler_run_bound hp5 hn_ev hh1 (by omega) (by omega) (fun k hk => by
      have heq : p - 3 - 2 * k = p - (2 * k + 3) := by omega
      rw [heq]
      exact hzeros (2 * k + 3) ⟨k + 1, by omega⟩ (by omega) (by omega))
    have hsq := terminal_square hδeq hloc
    omega

/-- **Euler endpoint sharpening** (in particular for all `p ≡ 1 (mod 4)`):
If `E_{p-1} ≡ 0 (mod p)` and `E_{p-k} ≡ 0 (mod p)` for all odd `k` with `3 ≤ k < δ`, then
`(δ + 4)^2 ≤ 8p + 25`. -/
theorem seki_euler_endpoint_bound {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {δ : ℕ} (hδ_odd : Odd δ) (hδ3 : 3 ≤ δ) (hδp : δ ≤ p - 2)
    (hEpred : ((eulerNumber (p - 1) : ℤ) : ZMod p) = 0)
    (hzeros : ∀ k, Odd k → 3 ≤ k → k < δ → ((eulerNumber (p - k) : ℤ) : ZMod p) = 0) :
    (δ + 4) ^ 2 ≤ 8 * p + 25 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  let h := (δ - 3) / 2
  have hδeq : δ = 2 * h + 3 := by obtain ⟨a, ha⟩ := hδ_odd; omega
  have hn_ev : Even (p - 1) := by obtain ⟨m, hm⟩ := hp_odd; exact ⟨m, by omega⟩
  have hloc := euler_run_bound hp5 hn_ev (by omega : 1 ≤ h + 1) (by omega) le_rfl (fun k hk => by
    rcases k with _ | k
    · simpa using hEpred
    · have heq : p - 1 - 2 * (k + 1) = p - (2 * k + 3) := by omega
      rw [heq]
      exact hzeros (2 * k + 3) ⟨k + 1, by omega⟩ (by omega) (by omega))
  have hsq : (δ + 4) ^ 2 = 4 * ((h + 1) ^ 2 + 5 * (h + 1)) + 25 := by rw [hδeq]; ring
  omega

/-- Existential form of the Euler bound, including the `p ≡ 1 (mod 4)` endpoint sharpening. -/
theorem exists_eulerNumber_ne_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∃ k : ℕ, Odd k ∧ 3 ≤ k ∧ k ≤ p - 2 ∧ (k + 2) ^ 2 ≤ 8 * p + 9 ∧
      (p % 4 = 1 → (k + 4) ^ 2 ≤ 8 * p + 25) ∧
      ((eulerNumber (p - k) : ℤ) : ZMod p) ≠ 0 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  let s := (range (p - 1)).filter
    (fun k => Odd k ∧ 3 ≤ k ∧ ((eulerNumber (p - k) : ℤ) : ZMod p) ≠ 0)
  have hmem : p - 2 ∈ s := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, by omega, ?_⟩
    · obtain ⟨m, hm⟩ := hp_odd; exact ⟨m - 1, by omega⟩
    · rw [show p - (p - 2) = 2 by omega]
      exact eulerNumber_two_mod_ne_zero
  let δ := s.min' ⟨p - 2, hmem⟩
  have hδ_mem : δ ∈ s := Finset.min'_mem s ⟨p - 2, hmem⟩
  have hδ_lt : δ < p - 1 := mem_range.mp (mem_filter.mp hδ_mem).1
  have hδ_odd : Odd δ := (mem_filter.mp hδ_mem).2.1
  have hδ3 : 3 ≤ δ := (mem_filter.mp hδ_mem).2.2.1
  have hδ_nz : ((eulerNumber (p - δ) : ℤ) : ZMod p) ≠ 0 := (mem_filter.mp hδ_mem).2.2.2
  have hzeros : ∀ k, Odd k → 3 ≤ k → k < δ → ((eulerNumber (p - k) : ℤ) : ZMod p) = 0 := by
    intro k hk_odd hk3 hklt
    by_contra hnz
    have hkm : k ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega), hk_odd, hk3, hnz⟩
    have hle := Finset.min'_le s k hkm
    omega
  exact ⟨δ, hδ_odd, hδ3, by omega,
    seki_euler_bound hp5 hδ_odd hδ3 (by omega) hzeros,
    fun hp4 => seki_euler_endpoint_bound hp5 hδ_odd hδ3 (by omega)
      (eulerNumber_pred_mod_zero_of_mod_four hp5 hp4) hzeros,
    hδ_nz⟩

end TerminalTheorems

section DepthTwoSum

private lemma choose_pred_mod_prime {p : ℕ} [Fact p.Prime] {r : ℕ} (hr : r ≤ p - 1) :
    (((p - 1).choose r : ℕ) : ZMod p) = (-1 : ZMod p) ^ r := by
  have hp : p.Prime := Fact.out
  induction r with
  | zero => simp
  | succ r ih =>
    have hpas : (p - 1).choose r + (p - 1).choose (r + 1) = p.choose (r + 1) := by
      have hp1 : p = (p - 1) + 1 := by omega
      conv_rhs => rw [hp1]
      exact (Nat.choose_succ_succ (p - 1) r).symm
    have hdvd : p ∣ p.choose (r + 1) := by
      have hfac := Nat.choose_mul_factorial_mul_factorial (by omega : r + 1 ≤ p)
      have hp_dvd : p ∣ p.choose (r + 1) * ((r + 1)! * (p - (r + 1))!) := by
        rw [← mul_assoc, hfac]
        have hp1 : p = (p - 1) + 1 := by omega
        conv_rhs => rw [hp1, Nat.factorial_succ]
        exact ⟨(p - 1)!, by rw [← hp1]⟩
      have h1 : ¬ p ∣ (r + 1)! := not_dvd_factorial hp (by omega)
      have h2 : ¬ p ∣ (p - (r + 1))! := not_dvd_factorial hp (by omega)
      have h12 : ¬ p ∣ (r + 1)! * (p - (r + 1))! := fun h =>
        (hp.dvd_mul.mp h).elim h1 h2
      exact (hp.dvd_mul.mp hp_dvd).resolve_right h12
    have hz : ((p.choose (r + 1) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    have hsum : (((p - 1).choose r : ℕ) : ZMod p) + (((p - 1).choose (r + 1) : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add, hpas, hz]
    rw [ih (by omega)] at hsum
    rw [pow_succ]
    linear_combination hsum

private lemma sum_pow_zmod_range {p : ℕ} [Fact p.Prime] {e : ℕ} (he1 : 1 ≤ e) (he2 : e < 2 * (p - 1)) :
    (∑ j ∈ range p, (j : ZMod p) ^ e) = if e = p - 1 then -1 else 0 := by
  have hp : p.Prime := Fact.out
  have hsum_univ : (∑ j ∈ range p, (j : ZMod p) ^ e) = ∑ x : ZMod p, x ^ e := by
    refine Finset.sum_bij (fun j _ => (j : ZMod p)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (mem_range.mp ha₁), ZMod.val_natCast_of_lt (mem_range.mp ha₂)] at h1
      exact h1
    · intro b _
      exact ⟨b.val, mem_range.mpr b.val_lt, ZMod.natCast_zmod_val b⟩
  rw [hsum_univ]
  split_ifs with hpe
  · subst hpe
    have h1 : (∑ x : ZMod p, x ^ (p - 1)) = ∑ x ∈ Finset.univ.erase (0 : ZMod p), (1 : ZMod p) := by
      rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p)), zero_pow (by omega), zero_add]
      refine Finset.sum_congr rfl fun x hx => ZMod.pow_card_sub_one_eq_one (mem_erase.mp hx).1
    rw [h1, Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, Nat.cast_sub hp.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  · -- Pick a primitive root g ∈ (ZMod p)ˣ: g^e ≠ 1 since (p - 1) ∤ e
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hge : (g : ZMod p) ^ e ≠ 1 := by
      intro h1
      have h1u : g ^ e = 1 := Units.ext (by simpa using h1)
      have hord : orderOf g ∣ e := orderOf_dvd_of_pow_eq_one h1u
      have hcard : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
      rw [hcard] at hord
      obtain ⟨q, hq⟩ := hord
      rcases q with _ | _ | q
      · omega
      · exact hpe (by omega)
      · have : 2 * (p - 1) ≤ (p - 1) * (q + 1 + 1) := by nlinarith
        omega
    have hmul : (g : ZMod p) ^ e * (∑ x : ZMod p, x ^ e) = ∑ x : ZMod p, x ^ e := by
      rw [Finset.mul_sum]
      have hbij : (∑ x : ZMod p, (g : ZMod p) ^ e * x ^ e) =
          ∑ x : ZMod p, ((g : ZMod p) * x) ^ e :=
        Finset.sum_congr rfl fun x _ => (mul_pow _ _ _).symm
      rw [hbij]
      exact Equiv.sum_comp (Equiv.mulLeft₀ (g : ZMod p) g.ne_zero) (fun x : ZMod p => x ^ e)
    have hdiff : ((g : ZMod p) ^ e - 1) * (∑ x : ZMod p, x ^ e) = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hge)

/-- **Depth-two finite harmonic sum identity**:
For prime `p ≥ 5` and odd `3 ≤ k ≤ p - 2`,
`∑_{1 ≤ i < j < p} i⁻¹ * j⁻¹^(k-1) = B_{p-k}` in `ZMod p`. -/
theorem depth_two_sum_eq_bernoulliMod {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k) (hkp : k ≤ p - 2) :
    (∑ j ∈ Ico 1 p, ∑ i ∈ Ico 1 j, (i : ZMod p)⁻¹ * (((j : ZMod p) ^ (k - 1))⁻¹)) =
      bernoulliMod p (p - k) := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  -- Step 1: Faulhaber formula modulo p for ∑_{i=1}^{j-1} i⁻¹ = ∑_{i=0}^{j-1} i^{p-2}
  have hinner : ∀ j ∈ Ico 1 p,
      (∑ i ∈ Ico 1 j, (i : ZMod p)⁻¹) =
        -(∑ r ∈ range (p - 1),
          bernoulliMod p r * (((p - 1).choose r : ℕ) : ZMod p) * (j : ZMod p) ^ (p - 1 - r)) := by
    intro j hj
    have hj_lt : j < p := (mem_Ico.mp hj).2
    have hinv : (∑ i ∈ Ico 1 j, (i : ZMod p)⁻¹) = ∑ i ∈ range j, (i : ZMod p) ^ (p - 2) := by
      have h0 : (∑ i ∈ range j, (i : ZMod p) ^ (p - 2)) =
          ∑ i ∈ Ico 1 j, (i : ZMod p) ^ (p - 2) := by
        symm
        refine Finset.sum_subset (fun x hx => mem_range.mpr (mem_Ico.mp hx).2) fun x hx hxnt => ?_
        rw [mem_range] at hx
        have hx0 : x = 0 := by
          by_contra hne
          exact hxnt (mem_Ico.mpr ⟨by omega, hx⟩)
        subst hx0
        rw [Nat.cast_zero, zero_pow (by omega)]
      rw [h0]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
      have hip : i < p := lt_trans (mem_Ico.mp hi).2 hj_lt
      have hiz : (i : ZMod p) ≠ 0 := by
        intro hz
        have hd := (ZMod.natCast_eq_zero_iff i p).mp hz
        have := Nat.le_of_dvd (by omega) hd
        omega
      have hflt : (i : ZMod p) * (i : ZMod p) ^ (p - 2) = 1 := by
        rw [← pow_succ' (i : ZMod p) (p - 2), show (p - 2) + 1 = p - 1 by omega]
        exact ZMod.pow_card_sub_one_eq_one hiz
      exact inv_eq_of_mul_eq_one_right hflt
    rw [hinv]
    have hfaul := sum_range_pow j (p - 2)
    have hp1 : p - 2 + 1 = p - 1 := by omega
    rw [hp1] at hfaul
    have hfaul_mul : ((p - 1 : ℕ) : ℚ) * (∑ i ∈ range j, (i : ℚ) ^ (p - 2)) =
        ∑ r ∈ range (p - 1), bernoulli r * (((p - 1).choose r : ℕ) : ℚ) * (j : ℚ) ^ (p - 1 - r) := by
      have hne : ((p - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hden : ((p - 2 : ℕ) : ℚ) + 1 = ((p - 1 : ℕ) : ℚ) := by
        rw [← Nat.cast_one, ← Nat.cast_add, hp1]
      rw [hfaul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hden, mul_div_cancel₀ _ hne]
    have hcast := congrArg (ratToZMod p) hfaul_mul
    have hLnd : ¬ p ∣ (((p - 1 : ℕ) : ℚ) * ∑ i ∈ range j, (i : ℚ) ^ (p - 2)).den := by
      refine not_dvd_mul_den (by rw [Rat.den_natCast]; exact hp.not_dvd_one)
        (not_dvd_sum_den _ _ fun i _ => ?_)
      have : ((i : ℚ) ^ (p - 2)) = ((i ^ (p - 2) : ℕ) : ℚ) := by push_cast; rfl
      rw [this, Rat.den_natCast]; exact hp.not_dvd_one
    have hRterm_nd : ∀ r ∈ range (p - 1),
        ¬ p ∣ (bernoulli r * (((p - 1).choose r : ℕ) : ℚ) * (j : ℚ) ^ (p - 1 - r)).den := by
      intro r hr
      have hrle : r ≤ p - 2 := by have := mem_range.mp hr; omega
      refine not_dvd_mul_den (not_dvd_mul_den (bernoulli_den_not_dvd hp5 hrle)
        (by rw [Rat.den_natCast]; exact hp.not_dvd_one)) ?_
      have : ((j : ℚ) ^ (p - 1 - r)) = ((j ^ (p - 1 - r) : ℕ) : ℚ) := by push_cast; rfl
      rw [this, Rat.den_natCast]; exact hp.not_dvd_one
    rw [ratToZMod_mul (by rw [Rat.den_natCast]; exact hp.not_dvd_one)
        (not_dvd_sum_den _ _ fun i _ => by
          have : ((i : ℚ) ^ (p - 2)) = ((i ^ (p - 2) : ℕ) : ℚ) := by push_cast; rfl
          rw [this, Rat.den_natCast]; exact hp.not_dvd_one),
      ratToZMod_natCast,
      ratToZMod_sum _ _ (fun i _ => by
        have : ((i : ℚ) ^ (p - 2)) = ((i ^ (p - 2) : ℕ) : ℚ) := by push_cast; rfl
        rw [this, Rat.den_natCast]; exact hp.not_dvd_one),
      ratToZMod_sum _ _ hRterm_nd] at hcast
    have hLsimp : (∑ i ∈ range j, ratToZMod p ((i : ℚ) ^ (p - 2))) =
        ∑ i ∈ range j, (i : ZMod p) ^ (p - 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ((i : ℚ) ^ (p - 2)) = ((i ^ (p - 2) : ℕ) : ℚ) := by push_cast; rfl
      rw [this, ratToZMod_natCast, Nat.cast_pow]
    have hRsimp : (∑ r ∈ range (p - 1),
        ratToZMod p (bernoulli r * (((p - 1).choose r : ℕ) : ℚ) * (j : ℚ) ^ (p - 1 - r))) =
        ∑ r ∈ range (p - 1),
          bernoulliMod p r * (((p - 1).choose r : ℕ) : ZMod p) * (j : ZMod p) ^ (p - 1 - r) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrle : r ≤ p - 2 := by have := mem_range.mp hr; omega
      have hpow : ((j : ℚ) ^ (p - 1 - r)) = ((j ^ (p - 1 - r) : ℕ) : ℚ) := by push_cast; rfl
      rw [ratToZMod_mul (not_dvd_mul_den (bernoulli_den_not_dvd hp5 hrle)
          (by rw [Rat.den_natCast]; exact hp.not_dvd_one))
          (by rw [hpow, Rat.den_natCast]; exact hp.not_dvd_one),
        ratToZMod_mul (bernoulli_den_not_dvd hp5 hrle)
          (by rw [Rat.den_natCast]; exact hp.not_dvd_one),
        ratToZMod_natCast, hpow, ratToZMod_natCast, Nat.cast_pow]
      rfl
    have hpm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub hp.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [hLsimp, hRsimp, hpm1, neg_one_mul] at hcast
    linear_combination -hcast
  -- Step 2: Replace j^{-(k-1)} by j^{p-k}, substitute hinner, swap sums, evaluate power sums
  have houter : (∑ j ∈ Ico 1 p, ∑ i ∈ Ico 1 j, (i : ZMod p)⁻¹ * (((j : ZMod p) ^ (k - 1))⁻¹)) =
      -(∑ r ∈ range (p - 1), bernoulliMod p r * (((p - 1).choose r : ℕ) : ZMod p) *
        ∑ j ∈ range p, (j : ZMod p) ^ (2 * p - 1 - k - r)) := by
    have h1 : (∑ j ∈ Ico 1 p, ∑ i ∈ Ico 1 j, (i : ZMod p)⁻¹ * (((j : ZMod p) ^ (k - 1))⁻¹)) =
        ∑ j ∈ Ico 1 p,
          (-(∑ r ∈ range (p - 1),
            bernoulliMod p r * (((p - 1).choose r : ℕ) : ZMod p) * (j : ZMod p) ^ (p - 1 - r))) *
            (j : ZMod p) ^ (p - k) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← Finset.sum_mul, hinner j hj]
      congr 1
      have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
      have hjp : j < p := (mem_Ico.mp hj).2
      have hjz : (j : ZMod p) ≠ 0 := by
        intro hz
        have hd := (ZMod.natCast_eq_zero_iff j p).mp hz
        have := Nat.le_of_dvd (by omega) hd
        omega
      have hflt : (j : ZMod p) ^ (k - 1) * (j : ZMod p) ^ (p - k) = 1 := by
        rw [← pow_add, show (k - 1) + (p - k) = p - 1 by omega]
        exact ZMod.pow_card_sub_one_eq_one hjz
      exact inv_eq_of_mul_eq_one_right hflt
    rw [h1]
    simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ p - 2 := by have := mem_range.mp hr; omega
    rw [Finset.mul_sum]
    have h0 : (∑ j ∈ range p,
        bernoulliMod p r * (((p - 1).choose r : ℕ) : ZMod p) * (j : ZMod p) ^ (2 * p - 1 - k - r)) =
        ∑ j ∈ Ico 1 p,
          bernoulliMod p r * (((p - 1).choose r : ℕ) : ZMod p) * (j : ZMod p) ^ (2 * p - 1 - k - r) := by
      symm
      refine Finset.sum_subset (fun x hx => mem_range.mpr (mem_Ico.mp hx).2) fun x hx hxnt => ?_
      rw [mem_range] at hx
      have hx0 : x = 0 := by
        by_contra hne
        exact hxnt (mem_Ico.mpr ⟨by omega, hx⟩)
      subst hx0
      rw [Nat.cast_zero, zero_pow (by omega), mul_zero]
    rw [h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← pow_add, show (p - 1 - r) + (p - k) = 2 * p - 1 - k - r by omega]
  rw [houter, Finset.sum_eq_single (p - k)]
  · rw [show 2 * p - 1 - k - (p - k) = p - 1 by omega,
      sum_pow_zmod_range (by omega) (by omega), ite_eq_left rfl,
      choose_pred_mod_prime (by omega)]
    have hpk_ev : Even (p - k) := by
      obtain ⟨a, ha⟩ := hp_odd; obtain ⟨b, hb⟩ := hk_odd; exact ⟨a - b, by omega⟩
    rw [hpk_ev.neg_one_pow]
    ring
  · intro r hr hrne
    have hrle : r ≤ p - 2 := by have := mem_range.mp hr; omega
    rw [sum_pow_zmod_range (by omega) (by omega), ite_eq_right (by omega), mul_zero]
  · intro h; exact absurd (mem_range.mpr (by omega)) h

/-- **Fixed-prime nonvanishing of the depth-two finite harmonic sum**:
For every prime `p ≥ 5`, there exists an odd weight `k` with `3 ≤ k ≤ p - 2` and
`(k + 2)^2 ≤ 4p + 13` such that `∑_{1 ≤ i < j < p} i⁻¹ * j^{-(k-1)} ≠ 0` in `ZMod p`. -/
theorem exists_nonzero_depth_two_sum {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∃ k : ℕ, Odd k ∧ 3 ≤ k ∧ k ≤ p - 2 ∧ (k + 2) ^ 2 ≤ 4 * p + 13 ∧
      (∑ j ∈ Ico 1 p, ∑ i ∈ Ico 1 j, (i : ZMod p)⁻¹ * (((j : ZMod p) ^ (k - 1))⁻¹)) ≠ 0 := by
  obtain ⟨k, hk_odd, hk3, hkp, hbd, hnz⟩ := exists_bernoulliMod_ne_zero hp5
  exact ⟨k, hk_odd, hk3, hkp, hbd, by rwa [depth_two_sum_eq_bernoulliMod hp5 hk_odd hk3 hkp]⟩

end DepthTwoSum

section PureMathlibAPI

/-- Pure-Mathlib statement of Theorem 1 (Bernoulli case): for every prime `p ≥ 5`, there is an odd
weight `k ∈ [3, p - 2]` with `(k + 2)^2 ≤ 4p + 13` such that `p` does not divide the numerator of
Mathlib's `bernoulli (p - k)`. -/
theorem seki_bernoulli_num_bound (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ k : ℕ, Odd k ∧ 3 ≤ k ∧ k ≤ p - 2 ∧ (k + 2) ^ 2 ≤ 4 * p + 13 ∧
      ¬ (p : ℤ) ∣ (bernoulli (p - k)).num := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk_odd, hk3, hkp, hbd, hnz⟩ := exists_bernoulliMod_ne_zero hp5
  refine ⟨k, hk_odd, hk3, hkp, hbd, ?_⟩
  rwa [← ratToZMod_eq_zero_iff (bernoulli_den_not_dvd hp5 (by omega : p - k ≤ p - 2))]

/-- Pure-Mathlib statement of Theorem 2 (Bernoulli case): any run of `h ≥ 1` consecutive even
Bernoulli numbers ending at even `n ≤ p - 3` whose numerators are divisible by prime `p ≥ 5`
satisfies `h^2 + 5h + 2(h % 2) ≤ n`. -/
theorem bernoulli_num_run_bound (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (n h : ℕ) (hn_ev : Even n) (h1 : 1 ≤ h) (h2h : 2 * h ≤ n) (hnp : n ≤ p - 3)
    (hrun : ∀ k < h, (p : ℤ) ∣ (bernoulli (n - 2 * k)).num) :
    h ^ 2 + 5 * h + 2 * (h % 2) ≤ n := by
  have : Fact p.Prime := ⟨hp⟩
  exact bernoulli_run_bound hp5 hn_ev h1 h2h hnp fun k hk =>
    (ratToZMod_eq_zero_iff (bernoulli_den_not_dvd hp5 (by omega))).mpr (hrun k hk)

/-- Pure-Mathlib statement of Corollary 3 (base-2 Wieferich endpoint sharpening). -/
theorem seki_bernoulli_wieferich_num_bound (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (δ : ℕ) (hδ_odd : Odd δ) (hδ3 : 3 ≤ δ) (hδp : δ ≤ p - 2)
    (hzeros : ∀ k, Odd k → 3 ≤ k → k < δ → (p : ℤ) ∣ (bernoulli (p - k)).num) :
    let w := if p ^ 2 ∣ 2 ^ (p - 1) - 1 then 1 else 0
    let h := (δ - 3) / 2
    (δ + 2 + 2 * w) ^ 2 + 8 * ((h + w) % 2) ≤ 4 * p + 13 + 8 * w := by
  have : Fact p.Prime := ⟨hp⟩
  exact seki_bernoulli_wieferich_bound hp5 hδ_odd hδ3 hδp fun k hk_odd hk3 hklt =>
    (ratToZMod_eq_zero_iff (bernoulli_den_not_dvd hp5 (by omega))).mpr (hzeros k hk_odd hk3 hklt)

/-- Pure-Mathlib statement of the fixed-prime depth-two finite harmonic sum nonvanishing theorem. -/
theorem exists_nonzero_depth_two_harmonic_sum (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ k : ℕ, Odd k ∧ 3 ≤ k ∧ k ≤ p - 2 ∧ (k + 2) ^ 2 ≤ 4 * p + 13 ∧
      (∑ j ∈ Finset.Ico 1 p, ∑ i ∈ Finset.Ico 1 j,
        (i : ZMod p)⁻¹ * (((j : ZMod p) ^ (k - 1))⁻¹)) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  exact exists_nonzero_depth_two_sum hp5

end PureMathlibAPI

end Seki
