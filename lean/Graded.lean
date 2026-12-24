import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Two-sided rank count for zero runs

We use the inverse of the shifted block on negative grades and the inverse
of the unshifted block on nonnegative grades. This avoids choosing minors
separately at every grade.
-/

namespace Seki
open Finset Matrix

variable {K Ω : Type*} [Field K] [Fintype Ω]

/-- Pairing at the greatest occupied grade detects any nonzero relation. -/
theorem triangular_card {I : Type*} [Fintype I] [DecidableEq I]
    (grade : I → ℤ) (U V : I → Ω → K)
    (pair : ∀ i j, grade i ≤ grade j → U i ⬝ᵥ V j = if i = j then 1 else 0) :
    Fintype.card I ≤ Fintype.card Ω := by
  classical
  have indep : LinearIndependent K U := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    by_contra hi
    let s := univ.filter (fun k => c k ≠ 0)
    obtain ⟨j, hj, hmax⟩ := exists_max_image s grade
      ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    have e := congrArg (fun x => x ⬝ᵥ V j) hc
    change (∑ k, c k • U k) ⬝ᵥ V j = (0 : Ω → K) ⬝ᵥ V j at e
    rw [sum_dotProduct, zero_dotProduct, sum_eq_single j] at e
    · rw [smul_dotProduct, pair j j le_rfl, ite_eq_left rfl, smul_eq_mul, mul_one] at e
      exact (mem_filter.mp hj).2 e
    · intro k _ hkj
      by_cases hk : c k = 0
      · simp [hk]
      rw [smul_dotProduct, pair k j (hmax k (mem_filter.mpr ⟨mem_univ _, hk⟩)),
        ite_eq_right hkj, smul_zero]
    · simp
  simpa using indep.fintype_card_le_finrank

/-- One index per selected direction at negative or nonnegative grades. -/
abbrev Slot (F D : ℕ) :=
  (Σ i : Fin F, Fin (2 * i.val + 2)) ⊕ (Σ j : Fin D, Fin (2 * j.val + 3))

def grade {F D : ℕ} : Slot F D → ℤ
  | .inl a => -1 - (a.2.val : ℤ)
  | .inr b => b.2.val

private theorem size (n c : ℕ) :
    (∑ i : Fin n, (2 * i.val + c)) = n * (n - 1) + n * c := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h : ∑ i : Fin n, i.val = ∑ i ∈ range n, i :=
    Fin.sum_univ_eq_sum_range (fun i => i) n
  rw [h, Nat.mul_comm 2, sum_range_id_mul_two]
  simp

theorem slot_card (F D : ℕ) :
    Fintype.card (Slot F D) = F * (F + 1) + 2 * D + D ^ 2 := by
  simp only [Slot, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, size]
  cases F <;> cases D <;> simp <;> ring
/-- The rank inequality of Lemma 5. Offsets are d = 2a and j = 2b+1.
The leading array L may include any fixed nonzero scalar. -/
theorem graded_pairing (F D : ℕ) (hFD : F ≤ D) (hDF : D ≤ F+1)
    (L : ℕ → ℕ → K) (R S : ℕ → ℕ → Ω → K)
    (shift : IsUnit (Matrix.of (fun a b : Fin F => L (a.val+1) b.val)).det)
    (base : IsUnit (Matrix.of (fun a b : Fin D => L a.val b.val)).det)
    (zero : ∀ a b r s : ℕ, a ≤ F → b < D → r+s ≤ 2*a+2*b+1 →
      R a r ⬝ᵥ S b s = 0)
    (lead : ∀ a b r s : ℕ, a ≤ F → b < D → r+s = 2*a+2*b+2 →
      R a r ⬝ᵥ S b s = L a b) :
    F * (F + 1) + 2 * D + D ^ 2 ≤ Fintype.card Ω := by
  classical
  let A := Matrix.of (fun a b : Fin F => L (a.val+1) b.val)
  let C := Matrix.of (fun a b : Fin D => L a.val b.val)
  let U : Slot F D → Ω → K := Sum.elim
    (fun x => R (x.1.val+1) (2*x.1.val+1-x.2.val))
    (fun y => ∑ i : Fin D, C⁻¹ y.1 i • R i.val (2*i.val+y.2.val))
  let V : Slot F D → Ω → K := Sum.elim
    (fun x => ∑ i : Fin F, A⁻¹ i x.1 • S i.val (2*i.val+3+x.2.val))
    (fun y => S y.1.val (2*y.1.val+2-y.2.val))
  rw [← slot_card]
  apply triangular_card grade U V
  rintro (⟨a, r⟩|⟨a, r⟩) (⟨b, s⟩|⟨b, s⟩) h
  · simp only [grade] at h
    simp only [U, V, Sum.elim_inl, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    by_cases hrs : r.val = s.val
    · have he : ∀ i : Fin F,
          R (a.val+1) (2*a.val+1-r.val) ⬝ᵥ S i.val (2*i.val+3+s.val) = A a i :=
        fun i => lead _ _ _ _ (by omega) (by omega) (by omega)
      simp_rw [he]
      have e := congrArg (fun M : Matrix (Fin F) (Fin F) K => M a b)
        (Matrix.mul_nonsing_inv A shift)
      simp only [Matrix.mul_apply, Matrix.one_apply] at e
      rw [sum_congr rfl (fun i _ => mul_comm (A⁻¹ i b) (A a i)), e]
      by_cases hab : a = b
      · subst b
        have : r = s := Fin.ext hrs
        subst s
        simp
      · simp [hab]
    · rw [sum_eq_zero]
      · have ne : (Sum.inl ⟨a,r⟩ : Slot F D) ≠ .inl ⟨b,s⟩ :=
          fun eq => hrs (congrArg (fun x => x.2.val) (Sum.inl.inj eq))
        simp [ne]
      · intro i _
        rw [zero _ _ _ _ (by omega) (by omega) (by omega), mul_zero]
  · simp only [U, V, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false]
    exact zero _ _ _ _ (by omega) (by omega) (by omega)
  · simp only [grade] at h
    omega
  · simp only [grade] at h
    simp only [U, V, Sum.elim_inr, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    by_cases hrs : r.val = s.val
    · have he : ∀ i : Fin D,
          R i.val (2*i.val+r.val) ⬝ᵥ S b.val (2*b.val+2-s.val) = C i b :=
        fun i => lead _ _ _ _ (by omega) (by omega) (by omega)
      simp_rw [he]
      have e := congrArg (fun M : Matrix (Fin D) (Fin D) K => M a b)
        (Matrix.nonsing_inv_mul C base)
      simp only [Matrix.mul_apply, Matrix.one_apply] at e
      rw [e]
      by_cases hab : a = b
      · subst b
        have : r = s := Fin.ext hrs
        subst s
        simp
      · simp [hab]
    · rw [sum_eq_zero]
      · have ne : (Sum.inr ⟨a,r⟩ : Slot F D) ≠ .inr ⟨b,s⟩ :=
          fun eq => hrs (congrArg (fun x => x.2.val) (Sum.inr.inj eq))
        simp [ne]
      · intro i _
        rw [zero _ _ _ _ (by omega) (by omega) (by omega), mul_zero]
/-- Twice the dimension lower bound, with the parity correction included. -/
theorem graded_pairing_run (h : ℕ)
    (L : ℕ → ℕ → K) (R S : ℕ → ℕ → Ω → K)
    (shift : IsUnit (Matrix.of (fun a b : Fin (h/2) => L (a.val+1) b.val)).det)
    (base : IsUnit (Matrix.of (fun a b : Fin ((h+1)/2) => L a.val b.val)).det)
    (zero : ∀ a b r s : ℕ, a ≤ h/2 → b < (h+1)/2 → r+s ≤ 2*a+2*b+1 →
      R a r ⬝ᵥ S b s = 0)
    (lead : ∀ a b r s : ℕ, a ≤ h/2 → b < (h+1)/2 → r+s = 2*a+2*b+2 →
      R a r ⬝ᵥ S b s = L a b) :
    h^2 + 3*h + 2*(h%2) ≤ 2 * Fintype.card Ω := by
  have card := graded_pairing (h/2) ((h+1)/2) (by omega) (by omega)
    L R S shift base zero lead
  have eq : h^2 + 3*h + 2*(h%2) =
      2 * ((h/2) * (h/2 + 1) + 2 * ((h+1)/2) + ((h+1)/2)^2) := by
    by_cases e : h%2 = 0
    · rw [e, show (h+1)/2 = h/2 by omega]
      conv => lhs; rw [show h = 2*(h/2) by omega]
      ring
    · rw [show h%2 = 1 by omega, show (h+1)/2 = h/2 + 1 by omega]
      conv => lhs; rw [show h = 2*(h/2) + 1 by omega]
      ring
  omega

/-- Genocchi support size gives the first local bound. -/
theorem odd_slots {h n v N : ℕ}
    (rank : h^2 + 3*h + 2*(h%2) ≤ 2*N) (size : 2*N ≤ v+1)
    (gap : v+1+2*h ≤ n) : h^2 + 5*h + 2*(h%2) ≤ n := by omega

/-- Both ends of the Euler convolution retained. -/
theorem mixed_slots {h n v N : ℕ}
    (rank : h^2 + 3*h + 2*(h%2) ≤ 2*N) (size : N ≤ v+h+1)
    (gap : v+2*h ≤ n) : h^2 + 5*h + 2*(h%2) ≤ 2*n+2 := by omega

/-- Endpoint arithmetic for both cases, conditional on the local bound. -/
theorem terminal_square {h δ m : ℕ} (weight : δ = 2*h+3)
    (localBound : h^2 + 5*h + 2*(h%2) ≤ m) : (δ+2)^2 ≤ 4*m+25 := by
  have e : (δ+2)^2 = 4*(h^2+5*h)+25 := by rw [weight]; ring
  omega

end Seki
