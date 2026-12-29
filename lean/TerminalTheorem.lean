import Strengthened
import TerminalTop
import TerminalLift
import TerminalBoundary

/-!
# Terminal interpolation and the first nonzero Bernoulli residue

The inner polynomial variable is X and the outer one is Y. The coordinate
of Y-degree K-i is weighted by X(1-X)(K-i)!. Both the upper bound and the
nonzero leading coordinate are proved, including when p = 5.
-/

noncomputable section
open Polynomial
namespace Seki.Terminal
variable {p : ℕ} [Fact p.Prime]

/-- Increasing both the degree and the order by one leaves only zero. -/
theorem vertical_top (hp5 : 5 ≤ p) {P : (ZMod p)[X][X]}
    (hP : Vertical (p-4) ((p-3)/2) P) : P = 0 := by
  have ho := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  have hv : Vertical (p-2-2) (p-2-(p-1)/2) P := by
    rwa [show p-2-2 = p-4 by omega,show p-2-(p-1)/2 = (p-3)/2 by omega]
  have hu := ((vertical_iff hp5 (by omega) le_rfl P).mp hv).2.2
  have hz := top_injective hp5 _ hu
  have ha := profile_proportional (by omega : 2 ≤ p-2) le_rfl hv hv (a := 0)
    (fun i hi x => by rw [zero_mul,hz i hi])
  simpa using ha

/-- A canonical generator in the derivative normalization. -/
theorem generator (hp5 : 5 ≤ p) :
    ∃ Q : (ZMod p)[X][X], Vertical (p-5) ((p-5)/2) Q ∧
      (∀ i : ℕ, i ≤ p-3 → ∀ x, profile (p-3) Q i x = witness i x) ∧
      (∀ P : (ZMod p)[X][X], Vertical (p-5) ((p-5)/2) P → ∃ a : ZMod p, P = C (C a) * Q) := by
  have hw := witness_system hp5
  obtain ⟨Q,hQ,hprof⟩ := polynomial_of_system hp5 (by omega) (by omega) hw
  have ho := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  have hdeg : p-3-2 = p-5 := by omega
  have hord : p-3-(p-1)/2 = (p-5)/2 := by omega
  have hQ' : Vertical (p-5) ((p-5)/2) Q := by rwa [hdeg, hord] at hQ
  have hn := origin_ne hp5 hQ' hprof
  have hnw : ∃ i : ℕ, i ≤ p-3 ∧ ∃ x : ZMod p, witness i x ≠ 0 := by
    by_contra! hz
    have h := coeff_detect (K := p-3) (by omega) (by omega) hQ.2.1 (j := 0)
      (by omega) (fun x => by rw [hprof _ (by omega), hz _ (by omega)])
    exact hn (by rw [h, eval_zero])
  refine ⟨Q,hQ',hprof,fun P hP => ?_⟩
  rw [← hord,← hdeg] at hP
  have hs := ((vertical_iff hp5 (by omega) (by omega) P).mp hP).2.2
  obtain ⟨a,ha⟩ := line_of_top hp5 (top_injective hp5) hw hs hnw
  exact ⟨a,profile_proportional (by omega) (by omega) hP hQ (a := a)
    (fun i hi x => by rw [hprof i hi,ha i hi])⟩

lemma vertical_degree (hp5 : 5 ≤ p) {δ : ℕ} (hd : 3 ≤ δ) (hdp : δ ≤ p-2)
    (hz : ∀ k : ℕ, Odd k → 3 ≤ k → k < δ → (p : ℤ) ∣ (_root_.bernoulli (p-k)).num)
    (hn : ¬ (p : ℤ) ∣ (_root_.bernoulli (p-δ)).num)
    {Q : (ZMod p)[X][X]} (hQ : Vertical (p-5) ((p-5)/2) Q)
    (hprof : ∀ i : ℕ, i ≤ p-3 → ∀ x, profile (p-3) Q i x = witness i x) :
    Q ≠ 0 ∧ Q.natDegree = p-2-δ := by
  have hz' (k : ℕ) (ho : Odd k) (h3 : 3 ≤ k) (hlt : k < δ) :
      bernoulliMod p (p-k) = 0 :=
    (ratToZMod_eq_zero_iff (bernoulli_den_not_dvd hp5 (by omega))).mpr (hz k ho h3 hlt)
  have hn' : bernoulliMod p (p-δ) ≠ 0 :=
    fun h => hn ((ratToZMod_eq_zero_iff (bernoulli_den_not_dvd hp5 (by omega))).mp h)
  obtain ⟨hgap,x,hx⟩ := first_witness hp5 hd hdp hz' hn'
  rw [show p-2-δ = p-3-(δ-1) by omega]
  rw [show p-5 = p-3-2 by omega] at hQ
  exact profile_degree (by omega) (by omega) hQ (by omega : δ-1 ≤ p-3)
    (fun i hi y => by rw [hprof _ (by omega), hgap _ hi])
    ⟨x,by rw [hprof _ (by omega)]; exact hx⟩

/-- Unconditional form. The offset is minimal, the interpolation kernel is a
line, and every nonzero member has the asserted Y-degree. -/
theorem terminal_interpolation (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∃ δ : ℕ, Odd δ ∧ 3 ≤ δ ∧ δ ≤ p-2 ∧
      (¬ (p : ℤ) ∣ (_root_.bernoulli (p-δ)).num) ∧
      (∀ k : ℕ, Odd k → 3 ≤ k → k < δ → (p : ℤ) ∣ (_root_.bernoulli (p-k)).num) ∧
      ∃ Q : (ZMod p)[X][X], Q ≠ 0 ∧ Vertical (p-5) ((p-5)/2) Q ∧
        (∀ P : (ZMod p)[X][X], Vertical (p-5) ((p-5)/2) P → ∃ a : ZMod p, P = C (C a) * Q) ∧
        (∀ P : (ZMod p)[X][X], Vertical (p-5) ((p-5)/2) P → P ≠ 0 →
          P.natDegree = p-2-δ ∧ δ = p-2-P.natDegree) ∧
        (∀ P : (ZMod p)[X][X], Vertical (p-4) ((p-3)/2) P → P = 0) := by
  obtain ⟨δ,ho,hd,hdp,_,hn,hz⟩ := Grid.exists_bernoulli_offset p Fact.out hp5
  obtain ⟨Q,hQ,hprof,hline⟩ := generator hp5
  obtain ⟨hne,he⟩ := vertical_degree hp5 hd hdp hz hn hQ hprof
  refine ⟨δ,ho,hd,hdp,hn,hz,Q,hne,hQ,hline,?_,fun _ h => vertical_top hp5 h⟩
  intro P hP hP0
  obtain ⟨a,rfl⟩ := hline P hP
  have ha : C (C a) ≠ (0 : (ZMod p)[X][X]) := left_ne_zero_of_mul hP0
  rw [natDegree_mul ha hne, natDegree_C, zero_add, he]
  exact ⟨rfl,by omega⟩

end Seki.Terminal
