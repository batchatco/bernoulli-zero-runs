import Lean
import DepthTwoGrid

open Lean Elab Command

/-- Signature check for the Bernoulli bound in v1.0.0. This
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

/-- Characterization check tying `Seki.genocchi` directly to Mathlib's `bernoulli`. -/
example (n : ℕ) : Seki.genocchi n = 2 * (1 - (2 : ℚ) ^ n) * bernoulli n := rfl


-- The least harmonic weight is stated directly in Mathlib terms.
example
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ k : ℕ, Odd k ∧ 3 ≤ k ∧ k ≤ p - 2 ∧
      k ^ 2 + 4 * ((k - 12 + 5) / 6) ≤ 2 * p - 1 ∧
      (∑ j ∈ Finset.Ico 1 p, ∑ i ∈ Finset.Ico 1 j, (i : ZMod p)⁻¹ * ((j : ZMod p) ^ (k - 1))⁻¹) ≠ 0 ∧
      ∀ m : ℕ, Odd m → 3 ≤ m → m < k →
        (∑ j ∈ Finset.Ico 1 p, ∑ i ∈ Finset.Ico 1 j, (i : ZMod p)⁻¹ * ((j : ZMod p) ^ (m - 1))⁻¹) = 0 :=
  Seki.Grid.exists_least_nonzero_depth_two_harmonic_sum p hp hp5

-- The two public Bernoulli signatures use Mathlib terms only.
example (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (δ : ℕ) (ho : Odd δ) (hd : 3 ≤ δ) (hu : δ ≤ p-2)
    (hz : ∀ k : ℕ, Odd k → 3 ≤ k → k < δ → (p : ℤ) ∣ (bernoulli (p-k)).num) :
    δ^2 ≤ 2*p-1 :=
  Seki.Grid.bernoulli_grid_bound p hp hp5 δ ho hd hu hz

example (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ δ : ℕ, Odd δ ∧ 3 ≤ δ ∧ δ ≤ p-2 ∧ δ^2 + 4*((δ-12+5)/6) ≤ 2*p-1 ∧
      (¬ (p : ℤ) ∣ (bernoulli (p-δ)).num) ∧
      ∀ k : ℕ, Odd k → 3 ≤ k → k < δ → (p : ℤ) ∣ (bernoulli (p-k)).num :=
  Seki.Grid.exists_bernoulli_offset p hp hp5

example (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ δ : ℕ, Odd δ ∧ 3 ≤ δ ∧ δ ≤ p-2 ∧ δ^2 ≤ 4*p-3 ∧ (Seki.eulerNumber (p-δ) : ZMod p) ≠ 0 ∧
      ∀ k : ℕ, Odd k → 3 ≤ k → k < δ → (Seki.eulerNumber (p-k) : ZMod p) = 0 :=
  Seki.EulerGrid.exists_euler_offset p hp hp5

example :
    (PowerSeries.mk fun n => (Seki.eulerNumber n : ℚ) / (Nat.factorial n : ℚ)) *
      (PowerSeries.exp ℚ + PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) = 2 :=
  Seki.eulerNumber_egf_mul_two_cosh

-- The exceptional empty run and the boundary of the first positive correction.
example : Seki.Grid.correction 3 = 0 ∧ Seki.Grid.correction 11 = 0 ∧
    Seki.Grid.correction 13 = 4 ∧ Seki.Grid.correction 17 = 4 ∧
    Seki.Grid.correction 19 = 8 := by decide

#print axioms Seki.Grid.bernoulli_grid_bound
#print axioms Seki.Grid.bernoulli_strengthened
#print axioms Seki.Grid.exists_bernoulli_offset
#print axioms Seki.EulerGrid.exists_euler_offset
#print axioms Seki.Eulerian.simultaneous
#print axioms Seki.Eulerian.simultaneous_uniform
#print axioms Seki.Terminal.terminal_interpolation
#print axioms Seki.Terminal.normalized_interpolation
#print axioms Seki.Terminal.full_rank
#print axioms Seki.Terminal.full_rank_extension

run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let required : List Name :=
    [ `Seki.Grid.bernoulli_grid_bound,
      `Seki.Grid.bernoulli_strengthened,
      `Seki.Grid.exists_bernoulli_offset,
      `Seki.Grid.residual_degree,
      `Seki.EulerGrid.seki_euler_bound,
      `Seki.EulerGrid.exists_euler_offset,
      `Seki.eulerNumber_egf_mul_two_cosh,
      `Seki.Eulerian.simultaneous,
      `Seki.Eulerian.simultaneous_uniform,
      `Seki.Terminal.top_injective,
      `Seki.Terminal.terminal_interpolation,
      `Seki.Terminal.normalized_interpolation,
      `Seki.Terminal.full_rank,
      `Seki.Terminal.full_rank_extension,
      `Seki.seki_bernoulli_num_bound,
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
      `Seki.depth_two_sum_eq_bernoulliMod,
      `Seki.exists_nonzero_depth_two_harmonic_sum,
      `Seki.bernoulliBlock_base_det_isUnit,
      `Seki.bernoulliBlock_shift_det_isUnit,
      `Seki.graded_pairing_run,
      `Seki.Grid.exists_least_nonzero_depth_two_harmonic_sum ]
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
  unless modules == 38 && count == 1465 && thms == 1369 do
    throwError "Unexpected totals of {modules} modules, {count} declarations, {thms} theorem-kind constants."
  logInfo m!"Checked {modules} modules, {count} declarations, including {thms} theorem-kind constants. Allowed axioms {allowed}."
