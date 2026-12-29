import EulerGrid
import Simultaneous
import TerminalTheorem
import TerminalSymmetry
import TerminalExtension

/-! Entry point for the five results. This last module discharges the
injectivity hypothesis in the rank calculation and normalizes the generator. -/

noncomputable section
open Polynomial
namespace Seki.Terminal
variable {p K : ℕ} [Fact p.Prime]

theorem full_rank (hp5 : 5 ≤ p) (hK : (p-1)/2 ≤ K) (hKp : K ≤ p-2) :
    Function.Surjective (interpolation p K) ∧
    Module.finrank (ZMod p) (LinearMap.ker (interpolation p K)) = (p-2-K)*(p-1-K)/2 :=
  rank_profile hp5 (top_injective hp5) hK hKp

theorem full_rank_extension (L : Type*) [Field L] [CharP L p] (hp5 : 5 ≤ p)
    (hK : (p-1)/2 ≤ K) (hKp : K ≤ p-2) :
    Function.Surjective (interpolationExtension p K L) ∧
    Module.finrank L (LinearMap.ker (interpolationExtension p K L)) = (p-2-K)*(p-1-K)/2 :=
  rank_profile_extension L hp5 (top_injective hp5) hK hKp

lemma scale_vertical {D h : ℕ} {P : (ZMod p)[X][X]} (hp : Vertical D h P)
    (a : ZMod p) : Vertical D h (C (C a) * P) := by
  refine ⟨(natDegree_C_mul_le ..).trans hp.1,?_,?_⟩
  · intro j hj
    rw [coeff_C_mul]
    exact (natDegree_C_mul_le ..).trans (hp.2.1 j hj)
  · intro x hx hx'
    rw [Polynomial.map_mul]
    exact dvd_mul_of_dvd_right (hp.2.2 x hx hx') _

lemma bernoulli_two_inv (hp5 : 5 ≤ p) : (bernoulliMod p 2)⁻¹ = 6 := by
  have h6 : ¬ p ∣ 6 := by
    intro h
    have := Nat.le_of_dvd (by decide) h
    have hp : p.Prime := Fact.out
    interval_cases p
    · norm_num at h
    · exact absurd hp (by decide)
  unfold bernoulliMod
  rw [_root_.bernoulli_two, ratToZMod_eq_div 1 6 h6 (by norm_num)]
  simp

/-- The normalization used in the review fixes Q(0,0) = 1. Both symmetries
are polynomial identities, including the leading horizontal coefficient. -/
theorem normalized_interpolation (hp5 : 5 ≤ p) :
    ∃ Q : (ZMod p)[X][X], Vertical (p-5) ((p-5)/2) Q ∧ (Q.coeff 0).eval 0 = 1 ∧
      (∀ P : (ZMod p)[X][X], Vertical (p-5) ((p-5)/2) P → (P.coeff 0).eval 0 = 1 → P = Q) ∧
      reflectSlope Q = Q ∧ invertSlope (p-5) Q = Q ∧ (Q.coeff 0).natDegree = p-5 ∧
      ∀ j : ℕ, j ≤ p-5 → (Q.coeff j).eval 0 =
        6 * bernoulliMod p (j+2) / (j.factorial : ZMod p) := by
  obtain ⟨P,hP,hprof,hline⟩ := generator hp5
  let a := (P.coeff 0).eval 0
  have ha : a ≠ 0 := origin_ne hp5 hP hprof
  let Q := C (C a⁻¹) * P
  have hQ : Vertical (p-5) ((p-5)/2) Q := scale_vertical hP _
  have h0 : (Q.coeff 0).eval 0 = 1 := by
    dsimp only [Q]
    rw [coeff_C_mul,eval_mul,eval_C]
    exact inv_mul_cancel₀ ha
  have hl (T : (ZMod p)[X][X]) (ht : Vertical (p-5) ((p-5)/2) T) :
      ∃ b : ZMod p, T = C (C b) * Q := by
    obtain ⟨b,rfl⟩ := hline T ht
    refine ⟨b*a, ?_⟩
    dsimp only [Q]
    rw [← mul_assoc,← map_mul,← map_mul,mul_assoc,mul_inv_cancel₀ ha,mul_one]
  obtain ⟨h1,h2,h3⟩ := interpolation_symmetry hp5 hQ (by rw [h0]; exact one_ne_zero) hl
  refine ⟨Q,hQ,h0,?_,h1,h2,h3,?_⟩
  · intro T ht ht0
    obtain ⟨b,rfl⟩ := hl T ht
    rw [coeff_C_mul,eval_mul,eval_C,h0,mul_one] at ht0
    rw [ht0,C_1,C_1,one_mul]
  · intro j hj
    have h : a⁻¹ = -6 := by
      dsimp only [a]
      rw [boundary_zero hp5 hP hprof 0 (by omega), Nat.factorial_zero, Nat.cast_one,
        div_one,inv_neg,bernoulli_two_inv hp5]
    dsimp only [Q]
    rw [coeff_C_mul,eval_mul,eval_C,h,boundary_zero hp5 hP hprof j hj]
    ring

end Seki.Terminal
