import TerminalDefs

/-!
# Pairing opposite carry sites

For a slope different from zero and one, negation exchanges the two strict
orderings of the residues of `a` and `x*a` on the nonzero elements.
-/

noncomputable section
open Finset
namespace Seki.Terminal
variable {p : ℕ} [Fact p.Prime] {x a : ZMod p}

theorem mem_sites_iff : a ∈ sites x ↔ a.val < (x*a).val := by
  simp only [sites, mem_filter, mem_univ, true_and]

theorem site_ne (ha : a ∈ sites x) : a ≠ 0 := by
  intro h
  subst a
  simp [mem_sites_iff] at ha

theorem sites_neg_iff (h0 : x ≠ 0) (h1 : x ≠ 1) (ha : a ≠ 0) :
    -a ∈ sites x ↔ a ∉ sites x := by
  have he : (x*a).val ≠ a.val := by
    intro h
    exact h1 (mul_right_cancel₀ ha ((ZMod.val_injective p h).trans (one_mul a).symm))
  have : NeZero a := ⟨ha⟩
  have : NeZero (x*a) := ⟨mul_ne_zero h0 ha⟩
  rw [mem_sites_iff, mem_sites_iff, mul_neg, ZMod.val_neg_of_ne_zero,
    ZMod.val_neg_of_ne_zero]
  have hlt := ZMod.val_lt a
  have hlt' := ZMod.val_lt (x*a)
  omega

theorem sites_card (_hp5 : 5 ≤ p) {x : ZMod p} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    (sites x).card = (p-1)/2 := by
  let S : Finset (ZMod p) := univ.erase 0
  have hs : sites x ⊆ S :=
    fun a ha => mem_erase.mpr ⟨site_ne ha, mem_univ a⟩
  have hneg : (S \ sites x).card = (sites x).card := by
    refine card_bij' (fun a _ => -a) (fun a _ => -a) ?_ ?_ (fun _ _ => neg_neg _)
      (fun _ _ => neg_neg _)
    · intro a ha
      obtain ⟨h, h'⟩ := mem_sdiff.mp ha
      exact (sites_neg_iff h0 h1 (mem_erase.mp h).1).mpr h'
    · intro a ha
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨neg_ne_zero.mpr (site_ne ha), mem_univ _⟩, ?_⟩
      exact fun h => (sites_neg_iff h0 h1 (site_ne ha)).mp h ha
  have h := card_sdiff_add_card_eq_card hs
  rw [hneg, show S.card = p - 1 by
    rw [show S = univ.erase 0 by rfl, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]] at h
  omega

end Seki.Terminal
