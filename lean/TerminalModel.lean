import TerminalDefs

/-! The interpolation problem in ordinary and divided-power coordinates. -/
noncomputable section
open Polynomial Finset
namespace Seki.Terminal
variable {p : ℕ} [Fact p.Prime]

/-- Outer variable Y, inner variable X. The first two inequalities say
that every monomial X^i Y^j has i+j ≤ D. -/
def Vertical (D h : ℕ) (Q : (ZMod p)[X][X]) : Prop :=
  Q.natDegree ≤ D ∧
  (∀ j : ℕ, j ≤ D → (Q.coeff j).natDegree ≤ D-j) ∧
  ∀ x : ZMod p, x ≠ 0 → x ≠ 1 →
    (X - C (logNode x))^h ∣ Q.map (evalRingHom x)

def profile (K : ℕ) (Q : (ZMod p)[X][X]) (i : ℕ) (x : ZMod p) : ZMod p :=
  x*(1-x) * (Nat.factorial (K-i) : ZMod p) * (Q.coeff (K-i)).eval x

def System (K : ℕ) (u : ℕ → ZMod p → ZMod p) : Prop :=
  (∀ i : ℕ, i ≤ K → Low i (u i)) ∧
  (∀ i : ℕ, i ≤ K → u i 0 = 0 ∧ u i 1 = 0) ∧
  (∀ x, u 0 x = 0) ∧ (∀ x, u 1 x = 0) ∧
  ∀ x : ZMod p, x ≠ 0 → x ≠ 1 → ∀ k : ℕ, (p-1)/2 < k → k ≤ K →
    jet (logNode x) (fun i => u i x) k = 0

end Seki.Terminal
