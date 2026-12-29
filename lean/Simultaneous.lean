import Eulerian
import Mathlib.Algebra.CharP.Basic

/-!
# A finite form of the simultaneous Eulerian multiplicity bound

The transform at order `i` records the Taylor coefficients of a polynomial at each
point of the prime field. For each Eulerian factor `X - C x`, apply to the polynomial
the sum of translations with weights `1, x, ..., x^(p-1)`. The sum telescopes under
the operator `1 - x T`, where `T` is translation by one. The factor disappears from
the transform and the prescribed multiplicity grid grows by one point.
-/

open Polynomial Finset
namespace Seki.Eulerian
noncomputable section

variable {K : Type*} [Field K] {p : ℕ}

/-- The transform at Taylor order `i`. -/
def H (p i : ℕ) (P : K[X]) : K[X] :=
  ∑ j ∈ range p, C ((taylor (j : K) P).coeff i) * X^j

/-- A finite weighted sum of translates. -/
def liftSum (p : ℕ) (x : K) (P : K[X]) : K[X] :=
  ∑ j ∈ range p, C (x^j) * taylor (j : K) P

theorem H_monomial (n i : ℕ) :
    H p i (X^n : K[X]) = C ((n.choose i : ℕ) : K) * moment p (n-i) := by
  rw [H, moment, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [taylor_X_pow, coeff_X_add_C_pow, map_mul]
  ring

theorem eval_H (P : K[X]) (x : K) (i : ℕ) :
    (H p i P).eval x = (liftSum p x P).coeff i := by
  rw [H, liftSum, eval_finsetSum, finsetSum_coeff]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, coeff_C_mul, mul_comm]

theorem liftSum_degree (P : K[X]) (x : K) :
    (liftSum p x P).natDegree ≤ P.natDegree :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    (natDegree_C_mul_le ..).trans (natDegree_taylor ..).le

theorem H_sub (i : ℕ) (P Q : K[X]) : H p i (P - Q) = H p i P - H p i Q := by
  simp only [H, map_sub, coeff_sub, sub_mul, Finset.sum_sub_distrib]

theorem H_C_mul (i : ℕ) (x : K) (P : K[X]) : H p i (C x * P) = C x * H p i P := by
  simp only [H, taylor_mul, taylor_C, coeff_C_mul, map_mul, Finset.mul_sum, mul_assoc]

variable [CharP K p]

theorem liftSum_eq (P : K[X]) (x : K) :
    liftSum p x P - C x * taylor 1 (liftSum p x P) = C (1 - x^p) * P := by
  let f : ℕ → K[X] := fun j => C (x^j) * taylor (j : K) P
  calc
    _ = ∑ j ∈ range p, (f j - f (j+1)) := by
      rw [liftSum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      dsimp [f]
      rw [taylor_mul, taylor_C, taylor_taylor, Nat.cast_add, Nat.cast_one,
        add_comm (1 : K), pow_succ', map_mul, mul_assoc]
    _ = _ := by
      rw [Finset.sum_range_sub']
      simp only [f, pow_zero, map_one, Nat.cast_zero, taylor_zero, one_mul,
        CharP.cast_eq_zero K p, map_sub, sub_mul]

/-- The boundary term at the end of the period vanishes because `P.coeff i = 0`. -/
theorem H_shift (i : ℕ) (P : K[X]) (h : P.coeff i = 0) :
    X * H p i (taylor 1 P) = H p i P := by
  let f : ℕ → K[X] := fun j => C ((taylor (j : K) P).coeff i) * X^j
  apply sub_eq_zero.mp
  calc
    _ = ∑ j ∈ range p, (f (j+1) - f j) := by
      rw [H, H, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      dsimp [f]
      rw [taylor_taylor, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    _ = 0 := by
      rw [Finset.sum_range_sub]
      simp only [f, CharP.cast_eq_zero K p, Nat.cast_zero, taylor_zero, h,
        map_zero, zero_mul, sub_self]

theorem H_liftSum (i : ℕ) (P : K[X]) (x : K) (h : (liftSum p x P).coeff i = 0) :
    (X - C x) * H p i (liftSum p x P) = X * (C (1 - x^p) * H p i P) := by
  rw [← H_C_mul, ← liftSum_eq, H_sub, H_C_mul, mul_sub, mul_left_comm X (C x),
    H_shift i _ h, sub_mul]

variable [Fact p.Prime]

theorem liftSum_ne {P : K[X]} {x : K} (hne : P ≠ 0) (hx : x ≠ 1) :
    liftSum p x P ≠ 0 := by
  have h : 1 - x^p ≠ 0 := by
    rw [← one_pow p (M := K), ← sub_pow_char]
    exact pow_ne_zero _ (sub_ne_zero.mpr hx.symm)
  intro hz
  have hE := liftSum_eq (p := p) P x
  rw [hz, map_zero, mul_zero, sub_zero] at hE
  exact (mul_ne_zero (C_ne_zero.mpr h) hne) hE.symm

/-- A grid of `k+1` consecutive points, each vanishing to order at least `a`. -/
def Grid (a k : ℕ) (P : K[X]) : Prop :=
  ∀ i < a, ∀ j ≤ k, (taylor (j : K) P).coeff i = 0

omit [Fact p.Prime] in
theorem Grid.extend {a k : ℕ} {P : K[X]} {x : K}
    (hg : Grid a k P) (hx : x ≠ 0) (hz : ∀ i < a, (liftSum p x P).coeff i = 0) :
    Grid a (k+1) (liftSum p x P) := by
  intro i hi j hj
  induction j with
  | zero => simpa only [Nat.cast_zero, taylor_zero] using hz i hi
  | succ j ih =>
    have h := congrArg (fun Q : K[X] => (taylor (j : K) Q).coeff i) (liftSum_eq (p := p) P x)
    rw [map_sub, taylor_mul, taylor_C, taylor_taylor, taylor_mul,
      taylor_C, coeff_sub, coeff_C_mul, coeff_C_mul, ih (by omega), hg i hi j (by omega),
      mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at h
    rw [Nat.cast_add, Nat.cast_one]
    exact h.resolve_left hx

omit [Fact p.Prime] in
theorem liftSum_dvd {i : ℕ} {P : K[X]} {x y : K} (hz : (liftSum p x P).coeff i = 0)
    {b : ℕ} (hd : (X - C y)^b ∣ H p i P) [DecidableEq K] :
    (X - C y)^(if y = x then b-1 else b) ∣ H p i (liftSum p x P) := by
  have h : (X - C y)^b ∣ (X - C x) * H p i (liftSum p x P) := by
    rw [H_liftSum i P x hz]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _
  split
  · rename_i he
    subst y
    cases b with
    | zero => simp
    | succ b =>
      rw [pow_succ'] at h
      exact (mul_dvd_mul_iff_left (X_sub_C_ne_zero x)).mp h
  · rename_i he
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr he).isUnit).pow_left.dvd_of_dvd_mul_left h

/-- Remove the recorded factors one at a time. Each step extends the grid
and preserves the degree bound and the nonvanishing of the polynomial. -/
theorem build_grid {a k : ℕ} {P : K[X]} {s : Finset K} {b : K → ℕ}
    (h01 : ∀ x ∈ s, x ≠ 0 ∧ x ≠ 1) (hne : P ≠ 0) (hg : Grid a k P)
    (hd : ∀ i < a, ∀ x ∈ s, (X - C x)^(b x) ∣ H p i P) :
    ∃ Q : K[X], Q ≠ 0 ∧ Q.natDegree ≤ P.natDegree ∧ Grid a (k + ∑ x ∈ s, b x) Q := by
  classical
  generalize hm : (∑ x ∈ s, b x) = m
  induction m generalizing k P b with
  | zero => exact ⟨P, hne, le_rfl, hg⟩
  | succ m ih =>
    obtain ⟨x, hx, hbx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hm ▸ Nat.succ_ne_zero m :
      ∑ x ∈ s, b x ≠ 0)
    let b' : K → ℕ := fun y => if y = x then b y - 1 else b y
    have hm' : ∑ y ∈ s, b' y = m := by
      have hb : ∀ y, b y = b' y + (if y = x then 1 else 0) := by
        intro y
        by_cases he : y = x
        · subst y
          simp [b', Nat.sub_add_cancel (Nat.pos_of_ne_zero hbx)]
        · simp [b', he]
      have hsum := Finset.sum_congr (s₁ := s) rfl (fun y _ => hb y)
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hx] at hsum
      exact Nat.succ.inj (hsum.symm.trans hm)
    have hz : ∀ i < a, (liftSum p x P).coeff i = 0 := by
      intro i hi
      rw [← eval_H]
      have h₁ : X - C x ∣ H p i P :=
        (dvd_pow_self _ hbx).trans (hd i hi x hx)
      exact dvd_iff_isRoot.mp h₁
    obtain ⟨Q, hQ, hdeg, hgrid⟩ := ih (k := k+1) (P := liftSum p x P) (b := b')
      (liftSum_ne hne (h01 x hx).2) (hg.extend (h01 x hx).1 hz)
      (fun i hi y hy => liftSum_dvd (hz i hi) (hd i hi y hy)) hm'
    exact ⟨Q, hQ, hdeg.trans (liftSum_degree P x), by rwa [show k+(m+1)=k+1+m by omega]⟩

theorem Grid.dvd {a k : ℕ} {P : K[X]} (hg : Grid a k P) {j : ℕ} (hj : j ≤ k) :
    (X - C (j : K))^a ∣ P := by
  have h : X^a ∣ taylor (j : K) P :=
    X_pow_dvd_iff.mpr (fun i hi => hg i hi j hj)
  obtain ⟨R, hR⟩ := h
  refine ⟨taylor (-(j : K)) R, ?_⟩
  have he := congrArg (taylor (-(j : K))) hR
  simpa only [taylor_taylor, neg_add_cancel, taylor_zero, taylor_mul, taylor_X_pow,
    map_neg, sub_eq_add_neg] using he

omit [Fact p.Prime] in
theorem Grid.bound {a k : ℕ} {P : K[X]} (hg : Grid a k P) (hP : P ≠ 0) (hk : k < p) :
    (k + 1) * a ≤ P.natDegree := by
  have hin : Set.InjOn (fun j : ℕ => (j : K)) (range (k+1) : Set ℕ) := by
    apply (CharP.natCast_injOn_Iio K p).mono
    intro j hj
    exact Nat.lt_of_lt_of_le (mem_range.mp hj) hk
  have h := degree_count hP hin (fun _ => a) fun j hj =>
    hg.dvd (Nat.le_of_lt_succ (mem_range.mp hj))
  simpa only [sum_const, card_range, smul_eq_mul] using h

/-- The simultaneous bound for an arbitrary finite set of distinct roots over
a field of characteristic `p`. Here `A w` is the Eulerian polynomial of index
`w+1`. Hasse coefficients in the finite transform avoid factorial denominators. -/
theorem simultaneous_of_width {w a : ℕ} (s : Finset K) (L : K → ℕ)
    (hw : w + 2 ≤ p) (ha : 1 ≤ a)
    (hL : ∀ x ∈ s, 1 ≤ L x)
    (hroot : ∀ x ∈ s, L x ≤ (A w).rootMultiplicity x) :
    a * (∑ x ∈ s, (L x + 1 - a)) ≤ w := by
  let b : K → ℕ := fun x => L x + 1 - a
  have hA : (A w : K[X]) ≠ 0 := by
    intro h
    have h0 := A_zero_value (K := K) w
    rw [h, eval_zero] at h0
    exact zero_ne_one h0
  have hd : ∀ x ∈ s, (X - C x)^(L x) ∣ A w :=
    fun x hx => (le_rootMultiplicity_iff hA).mp (hroot x hx)
  have h01 : ∀ x ∈ s, x ≠ 0 ∧ x ≠ 1 := by
    intro x hx
    have h : (A w).eval x = 0 :=
      dvd_iff_isRoot.mp ((dvd_pow_self _ (Nat.ne_of_gt (hL x hx))).trans (hd x hx))
    constructor
    · rintro rfl
      rw [A_zero_value] at h
      exact one_ne_zero h
    · rintro rfl
      exact A_one_ne w (show w+1 < p by omega) h
  have hm : (∑ x ∈ s, b x) < p := by
    have hc := degree_count (s := s) (f := id) hA (Set.injOn_id _) L hd
    have hb : ∑ x ∈ s, b x ≤ ∑ x ∈ s, L x :=
      Finset.sum_le_sum fun x _ => by dsimp [b]; omega
    exact (hb.trans (hc.trans (degree_A w))).trans_lt (by omega)
  have hgrid : Grid a 0 (X^(w+a) : K[X]) := by
    intro i hi j hj
    rw [Nat.eq_zero_of_le_zero hj, Nat.cast_zero, taylor_zero, coeff_X_pow,
      ite_eq_right (show i ≠ w+a by omega)]
  have ht : ∀ i < a, ∀ x ∈ s, (X - C x)^(b x) ∣ H p i (X^(w+a)) := by
    intro i hi x hx
    by_cases h : b x = 0
    · simp [h]
    rw [H_monomial]
    refine dvd_mul_of_dvd_right (gap hw (hd x hx) (by omega) ?_) _
    dsimp [b] at h ⊢
    omega
  obtain ⟨Q, hQ, hdeg, hg⟩ := build_grid h01 (pow_ne_zero _ X_ne_zero) hgrid ht
  rw [zero_add] at hg
  have h := (hg.bound hQ hm).trans hdeg
  rw [natDegree_X_pow, add_mul, one_mul, mul_comm] at h
  exact Nat.le_of_add_le_add_right h

/-- The statement with the individual length restrictions of the Appell note. -/
theorem simultaneous {w a : ℕ} (s : Finset K) (L : K → ℕ)
    (ha : 1 ≤ a) (hL : ∀ x ∈ s, 1 ≤ L x) (hp : ∀ x ∈ s, w + L x ≤ p - 2)
    (hroot : ∀ x ∈ s, L x ≤ (A w).rootMultiplicity x) :
    a * (∑ x ∈ s, (L x + 1 - a)) ≤ w := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have hx1 := hL x hx
  have hx2 := hp x hx
  exact simultaneous_of_width (p := p) s L (by omega) ha hL hroot

theorem half_product (L : ℕ) :
    (L+1)/2 * (L+1 - (L+1)/2) = (L+1)^2 / 4 ∧
    L^2 ≤ 4 * ((L+1)^2 / 4) := by
  let t := (L+1)/2
  change t * (L+1 - t) = _ ∧ _
  have he : L+1 = 2*t ∨ L+1 = 2*t+1 := by dsimp [t]; omega
  have hh : t * (L+1 - t) = (L+1)^2 / 4 := by
    symm
    rcases he with h | h
    · rw [h, show 2*t-t=t by omega]
      apply Nat.div_eq_of_lt_le <;> nlinarith
    · rw [h, show 2*t+1-t=t+1 by omega]
      apply Nat.div_eq_of_lt_le <;> nlinarith
  refine ⟨hh, ?_⟩
  rw [← hh]
  rcases he with h | h
  · rw [h, show 2*t-t=t by omega]
    nlinarith
  · rw [h, show 2*t+1-t=t+1 by omega]
    nlinarith

/-- The uniform multiplicity specialization, including the exact integer floor. -/
theorem simultaneous_uniform {w L : ℕ} (s : Finset K)
    (hL : 1 ≤ L) (hp : w + L ≤ p - 2)
    (hroot : ∀ x ∈ s, L ≤ (A w).rootMultiplicity x) :
    s.card * ((L+1)^2 / 4) ≤ w ∧ s.card * L^2 ≤ 4*w := by
  have h := simultaneous (p := p) s (fun _ => L) (show 1 ≤ (L+1)/2 by omega)
    (fun _ _ => hL) (fun _ _ => hp) hroot
  rw [sum_const, smul_eq_mul, mul_left_comm, (half_product L).1] at h
  refine ⟨h, (Nat.mul_le_mul_left s.card (half_product L).2).trans ?_⟩
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ h

end
end Seki.Eulerian
