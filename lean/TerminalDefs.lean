import BernoulliHankel
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Taylor

noncomputable section
open Polynomial Finset
namespace Seki.Terminal
variable {p : ℕ} [Fact p.Prime]

/-- A carry occurs when the first summand exceeds the residue of the sum. -/
def sites (x : ZMod p) : Finset (ZMod p) := univ.filter fun a => a.val < (x*a).val

def logNode (x : ZMod p) : ZMod p :=
  -(∑ j ∈ range (p-1), x^(j+1) / ((j+1 : ℕ) : ZMod p))

def moment (x : ZMod p) (i : ℕ) : ZMod p :=
  ∑ a ∈ sites x, (a⁻¹)^i

def weighted (c : ZMod p → ZMod p → ZMod p) (x : ZMod p) (i : ℕ) : ZMod p :=
  ∑ a ∈ sites x, c x a * (a⁻¹)^i

/-- Polynomial representatives of functions of the slope. -/
def Low (n : ℕ) (f : ZMod p → ZMod p) : Prop :=
  ∃ P : (ZMod p)[X], P.natDegree ≤ n ∧ ∀ x, P.eval x = f x

/-- The coefficient of order k after multiplication by the node exponential. -/
def jet {K : Type*} [Field K] (y : K) (u : ℕ → K) (k : ℕ) : K :=
  ∑ i ∈ range (k+1), u i * (y^(k-i) / (Nat.factorial (k-i) : K))

end Seki.Terminal
