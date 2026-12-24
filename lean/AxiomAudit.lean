import Lean
import MainBounds

open Lean Elab Command

/-- Zero-definition-leakage check for Theorem 1 (Bernoulli case):
uses only Mathlib's `Nat.Prime`, `Odd`, `bernoulli`, and `Rat.num`. -/
example (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ k : ℕ, Odd k ∧ 3 ≤ k ∧ k ≤ p - 2 ∧ (k + 2) ^ 2 ≤ 4 * p + 13 ∧
      ¬ (p : ℤ) ∣ (bernoulli (p - k)).num :=
  Seki.seki_bernoulli_num_bound p hp hp5

/-- Zero-definition-leakage check for Theorem 2 (Bernoulli case). -/
example (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (n h : ℕ) (hn_ev : Even n) (h1 : 1 ≤ h) (h2h : 2 * h ≤ n) (hnp : n ≤ p - 3)
    (hrun : ∀ k < h, (p : ℤ) ∣ (bernoulli (n - 2 * k)).num) :
    h ^ 2 + 5 * h + 2 * (h % 2) ≤ n :=
  Seki.bernoulli_num_run_bound p hp hp5 n h hn_ev h1 h2h hnp hrun

/-- Zero-definition-leakage check for Corollary 3 (base-2 Wieferich sharpening). -/
example (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (δ : ℕ) (hδ_odd : Odd δ) (hδ3 : 3 ≤ δ) (hδp : δ ≤ p - 2)
    (hzeros : ∀ k, Odd k → 3 ≤ k → k < δ → (p : ℤ) ∣ (bernoulli (p - k)).num) :
    let w := if p ^ 2 ∣ 2 ^ (p - 1) - 1 then 1 else 0
    let h := (δ - 3) / 2
    (δ + 2 + 2 * w) ^ 2 + 8 * ((h + w) % 2) ≤ 4 * p + 13 + 8 * w :=
  Seki.seki_bernoulli_wieferich_num_bound p hp hp5 δ hδ_odd hδ3 hδp hzeros

/-- Zero-definition-leakage check for fixed-prime depth-two harmonic sum nonvanishing. -/
example (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ k : ℕ, Odd k ∧ 3 ≤ k ∧ k ≤ p - 2 ∧ (k + 2) ^ 2 ≤ 4 * p + 13 ∧
      (∑ j ∈ Finset.Ico 1 p, ∑ i ∈ Finset.Ico 1 j,
        (i : ZMod p)⁻¹ * (((j : ZMod p) ^ (k - 1))⁻¹)) ≠ 0 :=
  Seki.exists_nonzero_depth_two_harmonic_sum p hp hp5

/-- Characterization check tying `Seki.eulerNumber` directly to Mathlib's `PowerSeries.exp`:
`(∑ (E_n / n!) t^n) * (exp(t) + exp(-t)) = 2` in `PowerSeries ℚ`. -/
example :
    (PowerSeries.mk fun n => (Seki.eulerNumber n : ℚ) / (Nat.factorial n : ℚ)) *
      (PowerSeries.exp ℚ + PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) = 2 :=
  Seki.eulerNumber_egf_mul_two_cosh

/-- Characterization check tying `Seki.genocchi` directly to Mathlib's `bernoulli`. -/
example (n : ℕ) : Seki.genocchi n = 2 * (1 - (2 : ℚ) ^ n) * bernoulli n := rfl

#print axioms Seki.seki_bernoulli_num_bound
#print axioms Seki.bernoulli_num_run_bound
#print axioms Seki.seki_bernoulli_wieferich_num_bound
#print axioms Seki.exists_eulerNumber_ne_zero
#print axioms Seki.euler_run_bound
#print axioms Seki.genocchi_run_bound
#print axioms Seki.eulerNumber_period_mod
#print axioms Seki.euler_run_bound_all
#print axioms Seki.exists_nonzero_depth_two_harmonic_sum

run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let required : List Name :=
    [ `Seki.seki_bernoulli_num_bound,
      `Seki.bernoulli_num_run_bound,
      `Seki.seki_bernoulli_wieferich_num_bound,
      `Seki.genocchi_run_bound,
      `Seki.euler_run_bound,
      `Seki.seki_euler_bound,
      `Seki.seki_euler_endpoint_bound,
      `Seki.exists_eulerNumber_ne_zero,
      `Seki.eulerNumber_even_mod_eq_alt_sum,
      `Seki.eulerNumber_pred_mod,
      `Seki.eulerNumber_period_mod,
      `Seki.euler_run_bound_all,
      `Seki.eulerNumber_egf_mul_two_cosh,
      `Seki.depth_two_sum_eq_bernoulliMod,
      `Seki.exists_nonzero_depth_two_harmonic_sum,
      `Seki.bernoulliBlock_base_det_isUnit,
      `Seki.bernoulliBlock_shift_det_isUnit,
      `Seki.graded_pairing_run ]
  let mut modules : Nat := 0
  let mut count : Nat := 0
  let mut thms : Nat := 0
  let mut found : List Name := []
  -- Each local proof module is a sibling of this file. Check every declaration
  -- by its defining module, including private and compiler-generated declarations.
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  for file in ← dir.readDir do
    if file.path.extension != some "lean" || file.fileName == "AxiomAudit.lean" then continue
    let some stem := file.path.fileStem | throwError "Invalid source name {file.fileName}"
    let some idx := env.getModuleIdx? stem.toName | throwError "Missing import {stem}"
    modules := modules + 1
    for c in env.header.moduleData[idx.toNat]!.constants do
      let n := c.name
      if c.isUnsafe || c.isPartial then throwError "Unsafe or partial declaration {n}"
      let bad := (← collectAxioms n).filter (fun a => !allowed.contains a)
      unless bad.isEmpty do throwError "{n} depends on {bad}"
      count := count + 1
      if c.isTheorem then
        thms := thms + 1
        if required.contains n then found := n :: found
  for req in required do
    unless found.contains req do
      throwError "Missing required theorem {req}"
  unless modules == 4 && count == 542 && thms == 517 do
    throwError "Release counts changed. Found {modules} modules, {count} declarations and {thms} theorem-kind constants."
  logInfo m!"Checked {modules} modules, {count} declarations, including {thms} theorem-kind constants. Allowed axioms {allowed}."
