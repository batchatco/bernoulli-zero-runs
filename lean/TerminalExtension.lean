import TerminalRank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The interpolation system after extending the coefficient field

The slopes and the orders stay fixed. Map the entries of the prime-field matrix
and a right inverse to the larger field. Their product remains the identity.
-/

noncomputable section
open Module
namespace Seki.Terminal
variable {p K : ℕ} [Fact p.Prime]

/-- The same interpolation matrix over an arbitrary field of characteristic `p`. -/
def interpolationExtension (p K : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    (Col K → F) →ₗ[F] (Row p K → F) :=
  Matrix.toLin' ((LinearMap.toMatrix' (interpolation p K)).map (ZMod.castHom (dvd_refl p) F))

theorem interpolation_extension_onto (F : Type*) [Field F] [CharP F p]
    (hs : Function.Surjective (interpolation p K)) :
    Function.Surjective (interpolationExtension p K F) := by
  obtain ⟨g,hg⟩ := (interpolation p K).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  let φ := ZMod.castHom (dvd_refl p) F
  have h : (LinearMap.toMatrix' (interpolation p K)).map φ * (LinearMap.toMatrix' g).map φ = 1 := by
    rw [← Matrix.map_mul, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id,
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  have h' := congrArg Matrix.toLin' h
  rw [Matrix.toLin'_mul, Matrix.toLin'_one] at h'
  intro y
  exact ⟨Matrix.toLin' ((LinearMap.toMatrix' g).map φ) y, DFunLike.congr_fun h' y⟩

/-- Full row rank and the same kernel dimension over every extension. -/
theorem rank_profile_extension (F : Type*) [Field F] [CharP F p] (hp5 : 5 ≤ p)
    (htop : ∀ u : ℕ → ZMod p → ZMod p, System (p-2) u →
      ∀ i : ℕ, i ≤ p-2 → ∀ x, u i x = 0)
    (hK : (p-1)/2 ≤ K) (hKp : K ≤ p-2) :
    Function.Surjective (interpolationExtension p K F) ∧
      Module.finrank F (LinearMap.ker (interpolationExtension p K F)) = (p-2-K)*(p-1-K)/2 := by
  have hs := interpolation_extension_onto F (rank_profile hp5 htop hK hKp).1
  refine ⟨hs, ?_⟩
  have hr := (interpolationExtension p K F).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_pi, Module.finrank_pi] at hr
  have hbal := dimension_balance hp5 hK hKp
  omega

end Seki.Terminal
