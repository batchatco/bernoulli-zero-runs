import TerminalModel

/-!
# The vertical interpolation matrix in divided-power coordinates

Each column `(n,d)` is the basis element with `u_{n+2}(x) = x(1-x)x^d`.
The rows are indexed by slopes other than zero and one and by the tested
convolution orders. The index `r` in a row means order `(p-1)/2 + 1 + r`.
-/

noncomputable section
open Polynomial Finset
namespace Seki.Terminal

abbrev Col (K : ℕ) := Σ n : Fin (K-1), Fin (n.val+1)
abbrev Row (p K : ℕ) [Fact p.Prime] :=
  {x : ZMod p // x ≠ 0 ∧ x ≠ 1} × Fin (K-(p-1)/2)

variable {p K : ℕ} [Fact p.Prime]

/-- Polynomial multiplying `x(1-x)` in the profile component of index `n+2`. -/
def colPoly (c : Col K → ZMod p) (n : ℕ) : (ZMod p)[X] :=
  if hn : n < K-1 then
    ∑ d : Fin (n+1), C (c ⟨⟨n, hn⟩, d⟩) * X^d.val
  else 0

def colProfile (c : Col K → ZMod p) : ℕ → ZMod p → ZMod p
  | 0, _ => 0
  | 1, _ => 0
  | n+2, x => x*(1-x) * (colPoly c n).eval x

private theorem colProfile_add (c d : Col K → ZMod p) (i : ℕ) (x : ZMod p) :
    colProfile (c+d) i x = colProfile c i x + colProfile d i x := by
  match i with
  | 0 | 1 => simp [colProfile]
  | n+2 =>
    simp only [colProfile, colPoly]
    split
    · simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib, eval_add, mul_add]
    · simp

private theorem colProfile_smul (s : ZMod p) (c : Col K → ZMod p) (i : ℕ) (x : ZMod p) :
    colProfile (s • c) i x = s * colProfile c i x := by
  match i with
  | 0 | 1 => simp [colProfile]
  | n+2 =>
    have h : colPoly (s • c) n = C s * colPoly c n := by
      unfold colPoly
      split
      · simp only [Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
      · rw [mul_zero]
    rw [colProfile, colProfile, h, eval_mul, eval_C]
    ring

/-- Linear map evaluating the divided-power coefficient system. -/
def interpolation (p K : ℕ) [Fact p.Prime] :
    (Col K → ZMod p) →ₗ[ZMod p] (Row p K → ZMod p) where
  toFun c r := jet (logNode r.1.val) (fun i => colProfile c i r.1.val) ((p-1)/2+1+r.2.val)
  map_add' c d := by
    funext r
    simp only [jet, colProfile_add, add_mul, sum_add_distrib, Pi.add_apply]
  map_smul' s c := by
    funext r
    simp only [jet, colProfile_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]

theorem colPoly_degree (c : Col K → ZMod p) (n : ℕ) :
    (colPoly c n).natDegree ≤ n := by
  unfold colPoly
  split
  · refine natDegree_sum_le_of_forall_le _ _ fun d _ => ?_
    refine (natDegree_C_mul_le ..).trans ?_
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ d.isLt
  · simp

theorem colPoly_coeff (c : Col K → ZMod p) (n : Fin (K-1)) (d : Fin (n.val+1)) :
    (colPoly c n.val).coeff d.val = c ⟨n,d⟩ := by
  rw [colPoly, dite_eq_left n.isLt, finsetSum_coeff, sum_eq_single_of_mem d (mem_univ _)]
  · simp only [coeff_C_mul_X_pow, ite_true]
  · intro j _ hj
    rw [coeff_C_mul_X_pow, ite_eq_right (fun he => hj (Fin.ext he.symm))]

private theorem colPoly_full_degree (c : Col K → ZMod p) (n : ℕ) :
    (X*(1-X)*colPoly c n).natDegree ≤ n + 2 := by
  have h1 : (1-X : (ZMod p)[X]).natDegree ≤ 1 :=
    (natDegree_sub_le ..).trans (by simp)
  have h2 : (X*(1-X) : (ZMod p)[X]).natDegree ≤ 2 :=
    natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  have h3 := colPoly_degree c n
  exact natDegree_mul_le.trans (by omega)

theorem colProfile_low (c : Col K → ZMod p) (i : ℕ) : Low i (colProfile c i) := by
  match i with
  | 0 | 1 => exact ⟨0, by simp, fun x => by simp [colProfile]⟩
  | n+2 =>
    exact ⟨X*(1-X)*colPoly c n, colPoly_full_degree c n, fun x => by simp [colProfile]⟩

theorem colProfile_system {c : Col K → ZMod p} (hc : interpolation p K c = 0) :
    System K (colProfile c) := by
  refine ⟨fun i _ => colProfile_low c i, ?_, fun _ => rfl, fun _ => rfl, ?_⟩
  · intro i _
    match i with
    | 0 | 1 | _+2 => simp [colProfile]
  · intro x h0 h1 k hk hk'
    let r : Row p K := (⟨x,h0,h1⟩, ⟨k-((p-1)/2+1), by omega⟩)
    have h := congrFun hc r
    change jet (logNode x) (fun i => colProfile c i x) ((p-1)/2+1+(k-((p-1)/2+1))) = 0 at h
    rwa [Nat.add_sub_of_le hk] at h

theorem colProfile_zero {c : Col K → ZMod p} (hKp : K < p)
    (hc : ∀ i : ℕ, i ≤ K → ∀ x, colProfile c i x = 0) : c = 0 := by
  funext j
  obtain ⟨n,d⟩ := j
  have hn := n.isLt
  have hfull : X*(1-X)*colPoly c n.val = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := id) Function.injective_id ?_ ?_
    · intro x
      simpa only [eval_mul, eval_X, eval_sub, eval_one, id_eq, colProfile] using
        hc (n.val+2) (by omega) x
    · rw [ZMod.card]
      exact (colPoly_full_degree c n.val).trans_lt (by omega)
  have hne : (1-X : (ZMod p)[X]) ≠ 0 := by
    simpa using (neg_ne_zero.mpr (X_sub_C_ne_zero (1 : ZMod p)))
  have hzero := (mul_eq_zero.mp hfull).resolve_left (mul_ne_zero X_ne_zero hne)
  change c ⟨n,d⟩ = 0
  rw [← colPoly_coeff c n d, hzero, coeff_zero]

end Seki.Terminal
