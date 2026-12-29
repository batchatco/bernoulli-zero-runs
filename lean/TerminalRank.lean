import TerminalMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Zify

/-!
# Rank profile by restriction from the square matrix

The top system has the same number of rows and columns. Injectivity there suffices
for all smaller systems. Extend the prescribed jet values, solve the square system,
then retain only the columns up to the desired index. The convolution of index
`k` uses no index above `k`, so the retained columns still give the prescribed jets.
-/

noncomputable section
open Polynomial Finset Module
namespace Seki.Terminal
variable {p K M : ℕ} [Fact p.Prime]

theorem col_count (hK : 1 ≤ K) : Fintype.card (Col K) * 2 = K*(K-1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun n => n+1)]
  have h := Finset.sum_range_id_mul_two K
  conv_lhs at h =>
    arg 1
    rw [← Nat.sub_add_cancel hK, Finset.sum_range_succ']
  simpa only [add_zero] using h

theorem row_count : Fintype.card (Row p K) = (p-2)*(K-(p-1)/2) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype]
  have he : (univ.filter fun x : ZMod p => x ≠ 0 ∧ x ≠ 1) = (univ.erase 1).erase 0 := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
  rw [he, card_erase_of_mem (mem_erase.mpr ⟨zero_ne_one, mem_univ _⟩),
    card_erase_of_mem (mem_univ _), card_univ, ZMod.card, Nat.sub_sub]

theorem dimension_balance (hp5 : 5 ≤ p) (hK : (p-1)/2 ≤ K) (hKp : K ≤ p-2) :
    Fintype.card (Col K) * 2 =
      Fintype.card (Row p K) * 2 + (p-2-K)*(p-1-K) := by
  rw [col_count (by omega), row_count]
  set N := (p-1)/2
  have hpN : p = 2*N + 1 := by
    obtain ⟨r, hr⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    omega
  have h1 : 1 ≤ K := by omega
  have h2 : K ≤ p-1 := by omega
  have h3 : 2 ≤ p := by omega
  have h4 : 1 ≤ p := by omega
  zify [h1, h2, h3, h4, hK, hKp] at hpN ⊢
  rw [hpN]
  ring

/-- Restriction of the independent coefficient blocks. -/
def restrictCols (h : K ≤ M) (c : Col M → ZMod p) : Col K → ZMod p :=
  fun j => c ⟨Fin.castLE (Nat.sub_le_sub_right h 1) j.1, j.2⟩

/-- Retain each slope and each order up to `K`. -/
def includeRows (h : K ≤ M) (r : Row p K) : Row p M :=
  (r.1, Fin.castLE (Nat.sub_le_sub_right h ((p-1)/2)) r.2)

theorem includeRows_injective (h : K ≤ M) :
    Function.Injective (includeRows (p := p) h) := by
  intro r s hrs
  have h1 := congrArg Prod.fst hrs
  have h2 := congrArg Prod.snd hrs
  exact Prod.ext h1 (Fin.castLE_injective (Nat.sub_le_sub_right h ((p-1)/2)) h2)

theorem restrictCols_profile (h : K ≤ M) (c : Col M → ZMod p) {i : ℕ} (hi : i ≤ K)
    (x : ZMod p) : colProfile (restrictCols h c) i x = colProfile c i x := by
  match i with
  | 0 | 1 => rfl
  | n+2 =>
    rw [colProfile, colProfile, colPoly, colPoly, dite_eq_left (show n < K-1 by omega),
      dite_eq_left (show n < M-1 by omega)]
    rfl

theorem interpolation_restrict (h : K ≤ M) (c : Col M → ZMod p) (r : Row p K) :
    interpolation p K (restrictCols h c) r = interpolation p M c (includeRows h r) := by
  change jet (logNode r.1.val) (fun i => colProfile (restrictCols h c) i r.1.val)
      ((p-1)/2+1+r.2.val) =
    jet (logNode r.1.val) (fun i => colProfile c i r.1.val) ((p-1)/2+1+r.2.val)
  unfold jet
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have hr := r.2.isLt
  dsimp only
  rw [restrictCols_profile h c (by omega)]

theorem interpolation_descend (h : K ≤ M) (hs : Function.Surjective (interpolation p M)) :
    Function.Surjective (interpolation p K) := by
  intro y
  obtain ⟨c, hc⟩ := hs (Function.extend (includeRows (p := p) h) y 0)
  refine ⟨restrictCols h c, ?_⟩
  funext r
  rw [interpolation_restrict, hc, (includeRows_injective h).extend_apply]

/-- The vanishing theorem for the top system gives bijectivity of the square matrix. -/
theorem interpolation_bijective (hp5 : 5 ≤ p)
    (htop : ∀ u : ℕ → ZMod p → ZMod p, System (p-2) u →
      ∀ i : ℕ, i ≤ p-2 → ∀ x, u i x = 0) :
    Function.Bijective (interpolation p (p-2)) := by
  have hinj : Function.Injective (interpolation p (p-2)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    exact colProfile_zero (by omega) (htop _ (colProfile_system hc))
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj⟩
  rw [Module.finrank_pi, Module.finrank_pi]
  have h := dimension_balance hp5 (K := p-2) (by omega) le_rfl
  rw [Nat.sub_self, zero_mul, add_zero] at h
  omega

/-- Exact rank profile for all systems from the empty row set through the square one.
The columns are the coefficients of `u_i / (x(1-x))` for `2 ≤ i ≤ K`. -/
theorem rank_profile (hp5 : 5 ≤ p)
    (htop : ∀ u : ℕ → ZMod p → ZMod p, System (p-2) u →
      ∀ i : ℕ, i ≤ p-2 → ∀ x, u i x = 0)
    (hK : (p-1)/2 ≤ K) (hKp : K ≤ p-2) :
    Function.Surjective (interpolation p K) ∧
      Module.finrank (ZMod p) (LinearMap.ker (interpolation p K)) = (p-2-K)*(p-1-K)/2 := by
  have hs := interpolation_descend hKp (interpolation_bijective hp5 htop).2
  refine ⟨hs, ?_⟩
  have hr := (interpolation p K).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_pi, Module.finrank_pi] at hr
  have hbal := dimension_balance hp5 hK hKp
  omega

end Seki.Terminal
