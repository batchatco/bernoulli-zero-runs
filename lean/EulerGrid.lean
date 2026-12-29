import EulerSeed

/-!
# A grid for consecutive Euler zeros

At level m, let q = p - 1 - m. The two operators with linear factors
X + 1 - 2m and X + 1 produce the next polynomial and its negative translate.
Their commutation identity propagates the translated equation at every step.
This finite-polynomial recurrence constructs the grid directly.
-/

namespace Seki.EulerGrid

open Polynomial Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def step (a q : ZMod p) (P : (ZMod p)[X]) : (ZMod p)[X] :=
  (X + C a) * derivative P - C q * P

lemma step_comm (a c q : ZMod p) (P : (ZMod p)[X]) :
    step a (q - 1) (step c q P) = step c (q - 1) (step a q P) := by
  simp only [step, derivative_sub, derivative_mul, derivative_X_add_C, derivative_C,
    C_sub, C_1]
  ring

lemma step_translate (a q : ZMod p) (P : (ZMod p)[X]) :
    (step a q P).comp (X + C 2) = step (a+2) q (P.comp (X + C 2)) := by
  simp only [step, sub_comp, mul_comp, add_comp, X_comp, C_comp, derivative_comp,
    derivative_X_add_C, C_add]
  ring

lemma step_seed (n : ℕ) :
    (step (-1) (n : ZMod p) (seed p n)).comp (X + C 2) =
      -step 1 n (seed p n) := by
  rw [step_translate, show (-1 : ZMod p) + 2 = 1 by ring, eq_neg_iff_add_eq_zero]
  have h := seed_shift p n
  have he : step 1 (n : ZMod p) ((seed p n).comp (X + C 2) + seed p n) = 0 := by
    rw [h, step, derivative_C_mul, derivative_pow, derivative_X_add_C]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel, pow_succ]
      ring
  simp only [step, derivative_add] at he ⊢
  linear_combination he

lemma step_propagate {a q : ZMod p} {P : (ZMod p)[X]}
    (hs : (step a q P).comp (X + C 2) = -step 1 q P) :
    (step (a-2) (q-1) (step a q P)).comp (X + C 2) =
      -step 1 (q-1) (step a q P) := by
  rw [step_translate, sub_add_cancel, hs, ← step_comm]
  simp only [step, derivative_neg]
  ring

lemma step_ne_zero {a q : ZMod p} {P : (ZMod p)[X]}
    (ha : a ≠ 1) (hq : q ≠ 0) (hP : P ≠ 0)
    (hs : (step a q P).comp (X + C 2) = -step 1 q P) :
    step a q P ≠ 0 := by
  intro h0
  rw [h0, zero_comp, eq_comm, neg_eq_zero] at hs
  have hdiff : C (a - 1) * derivative P = 0 := by
    rw [C_sub]
    unfold step at h0 hs
    linear_combination h0 - hs
  have hd := (mul_eq_zero.mp hdiff).resolve_left (C_ne_zero.mpr (sub_ne_zero.mpr ha))
  rw [step, hd, mul_zero, zero_sub, neg_eq_zero] at h0
  exact mul_ne_zero (C_ne_zero.mpr hq) hP h0

lemma step_degree (a : ZMod p) {n : ℕ} {P : (ZMod p)[X]} (hP : P.natDegree ≤ n) :
    (step a n P).natDegree ≤ n - 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro N hN
  cases N with
  | zero => omega
  | succ k =>
    rw [step, add_mul, coeff_sub, coeff_add, coeff_X_mul, coeff_C_mul, coeff_C_mul,
      coeff_derivative, coeff_derivative,
      coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k+1+1)]
    by_cases hk : k+1 = n
    · rw [← hk, Nat.cast_add, Nat.cast_one]
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k+1)]
      ring

lemma step_root {x : ZMod p} {P : (ZMod p)[X]} {r : ℕ}
    (h : (X - C x)^r ∣ P) (a q : ZMod p) :
    (X - C x)^(r-1) ∣ step a q P := by
  exact dvd_sub (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd h) _)
    (dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.sub_le _ _)).trans h) _)

lemma step_root_shift {x a q : ZMod p} {P : (ZMod p)[X]} {r : ℕ}
    (hs : (step a q P).comp (X + C 2) = -step 1 q P) (h : (X - C x)^r ∣ P) :
    (X - C (x+2))^(r-1) ∣ step a q P := by
  have hd : (X - C x)^(r-1) ∣ (step a q P).comp (X + C 2) := by
    rw [hs, dvd_neg]
    exact step_root h 1 q
  obtain ⟨Q, hQ⟩ := hd
  have he := congrArg (fun U : (ZMod p)[X] => U.comp (X-C 2)) hQ
  rw [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X, mul_comp, pow_comp,
    sub_comp, X_comp, C_comp, sub_sub, add_comm (C 2), ← C_add] at he
  exact ⟨_, he⟩

lemma nonzero_cast {k : ℕ} (hk : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 :=
  mt (ZMod.natCast_eq_zero_iff k p).mp (Nat.not_dvd_of_pos_of_lt hk hkp)

/-- Grid level m has m roots in the translated coordinate, each with order
at least 2b - m. The statement includes the equation for the next step. -/
theorem grid {b : ℕ} (hp5 : 5 ≤ p) (hbp : 2*b+1 ≤ p-2)
    (hz : ∀ k : ℕ, Odd k → 3 ≤ k → k < 2*b+1 → (eulerNumber (p-k) : ZMod p) = 0)
    {m : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b) :
    ∃ P : (ZMod p)[X], P ≠ 0 ∧ P.natDegree ≤ p-1-m ∧
      (step (1 - (↑(2*m : ℕ) : ZMod p)) (↑(p-1-m : ℕ) : ZMod p) P).comp (X + C 2) =
        -step 1 (↑(p-1-m : ℕ) : ZMod p) P ∧
      ∀ j : ℕ, j < m → (X - C (↑(2*j : ℕ) : ZMod p))^(2*b-m) ∣ P := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h2 : (2 : ZMod p) ≠ 0 := by
      simpa using (nonzero_cast (p := p) (k := 2) (by omega) (by omega))
    rw [show p-1-1 = p-2 by omega]
    refine ⟨seed p (p-2), ?_, seed_degree p (p-2), ?_, ?_⟩
    · intro hzero
      have hs := seed_shift p (p-2)
      rw [hzero, zero_comp, zero_add] at hs
      have hX : (X + C 1 : (ZMod p)[X]) ≠ 0 := by
        intro h
        have ht := natDegree_X_add_C (1 : ZMod p)
        rw [h, natDegree_zero] at ht
        omega
      exact (mul_ne_zero (C_ne_zero.mpr h2) (pow_ne_zero _ hX)) hs.symm
    · rw [show (1 : ZMod p) - (↑(2*1 : ℕ) : ZMod p) = -1 by push_cast; ring]
      exact step_seed (p-2)
    · intro j hj
      rw [show j = 0 by omega]
      simpa using seed_gap hp5 hz
  | succ m hm ih =>
    obtain ⟨P, hP, hd, hs, hr⟩ := ih (Nat.le_of_succ_le hmb)
    clear ih
    have he : (1 : ZMod p) - (↑(2*m : ℕ) : ZMod p) ≠ 1 := by
      exact fun h => nonzero_cast (p := p) (k := 2*m) (by omega) (by omega) (by linear_combination -h)
    have hq : (↑(p-1-m : ℕ) : ZMod p) ≠ 0 := nonzero_cast (by omega) (by omega)
    refine ⟨step (1 - (↑(2*m : ℕ) : ZMod p)) (↑(p-1-m : ℕ) : ZMod p) P,
      step_ne_zero he hq hP hs, ?_, ?_, ?_⟩
    · rw [show p-1-(m+1) = p-1-m-1 by omega]
      exact step_degree _ hd
    · rw [show (1 : ZMod p) - ↑(2*(m+1) : ℕ) = 1 - (↑(2*m : ℕ) : ZMod p) - 2 by push_cast; ring,
        show p-1-(m+1) = p-1-m-1 by omega,
        Nat.cast_sub (by omega : 1 ≤ p-1-m), Nat.cast_one]
      exact step_propagate hs
    · intro j hj
      rw [show 2*b-(m+1) = 2*b-m-1 by omega]
      cases j with
      | zero => exact step_root (hr 0 hm) _ _
      | succ j =>
        rw [show (↑(2*(j+1) : ℕ) : ZMod p) = (↑(2*j : ℕ) : ZMod p) + 2 by push_cast; ring]
        exact step_root_shift hs (hr j (by omega))

lemma count_grid {b : ℕ} (hbp : 2*b < p) {P : (ZMod p)[X]} (hP : P ≠ 0)
    (hroot : ∀ j : ℕ, j < b → (X - C (↑(2*j : ℕ) : ZMod p))^b ∣ P) :
    b * b ≤ P.natDegree := by
  let node : ℕ → ZMod p := fun j => (↑(2*j : ℕ) : ZMod p)
  have hinj : Set.InjOn node ↑(range b) := by
    intro i hi j hj hij
    have h₁ := mem_range.mp hi
    have h₂ := mem_range.mp hj
    have h := congrArg ZMod.val hij
    dsimp only [node] at h
    rw [ZMod.val_natCast_of_lt (by omega : 2*i < p),
        ZMod.val_natCast_of_lt (by omega : 2*j < p)] at h
    omega
  calc
    b*b = ∑ _j ∈ range b, b := by simp
    _ ≤ ∑ j ∈ range b, Multiset.count (node j) P.roots := by
      refine sum_le_sum fun j hj => ?_
      rw [count_roots, le_rootMultiplicity_iff hP]
      exact hroot j (mem_range.mp hj)
    _ = ∑ x ∈ (range b).image node, Multiset.count x P.roots :=
      (sum_image (f := fun x => Multiset.count x P.roots) hinj).symm
    _ ≤ ∑ x ∈ univ, Multiset.count x P.roots :=
      sum_le_sum_of_subset (subset_univ _)
    _ = P.roots.card := Multiset.sum_count_eq_card (fun _ _ => mem_univ _)
    _ ≤ P.natDegree := card_roots' P

/-- Uniform Euler bound, including the empty run at δ = 3. -/
theorem seki_euler_bound (hp5 : 5 ≤ p) {δ : ℕ} (hδ : Odd δ) (hδ3 : 3 ≤ δ) (hδp : δ ≤ p-2)
    (hz : ∀ k : ℕ, Odd k → 3 ≤ k → k < δ → (eulerNumber (p-k) : ZMod p) = 0) :
    δ^2 ≤ 4*p-3 := by
  obtain ⟨b, rfl⟩ := hδ
  obtain ⟨P, hP, hd, _, hr⟩ := grid hp5 hδp hz (m := b) (by omega) le_rfl
  rw [show 2*b-b = b by omega] at hr
  have h := (count_grid (by omega : 2*b < p) hP hr).trans hd
  have hc : b*b+b+1 ≤ p := by omega
  nlinarith [Nat.sub_add_cancel (by omega : 3 ≤ 4*p)]

/-- For each prime p ≥ 5 the least admissible odd offset exists and meets
the square bound. -/
theorem exists_euler_offset (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ δ : ℕ, Odd δ ∧ 3 ≤ δ ∧ δ ≤ p-2 ∧ δ^2 ≤ 4*p-3 ∧ (eulerNumber (p-δ) : ZMod p) ≠ 0 ∧
      ∀ k : ℕ, Odd k → 3 ≤ k → k < δ → (eulerNumber (p-k) : ZMod p) = 0 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hex : ∃ δ : ℕ, Odd δ ∧ 3 ≤ δ ∧ δ ≤ p-2 ∧ (eulerNumber (p-δ) : ZMod p) ≠ 0 := by
    have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    refine ⟨p-2, Nat.odd_iff.mpr (by omega), by omega, le_rfl, ?_⟩
    rw [Nat.sub_sub_self (by omega : 2 ≤ p)]
    exact eulerNumber_two_mod_ne_zero
  obtain ⟨ho, h3, hu, hn⟩ := Nat.find_spec hex
  have hz : ∀ k : ℕ, Odd k → 3 ≤ k → k < Nat.find hex → (eulerNumber (p-k) : ZMod p) = 0 := by
    intro k hk hk3 hkl
    by_contra h
    exact Nat.find_min hex hkl ⟨hk, hk3, by omega, h⟩
  exact ⟨Nat.find hex, ho, h3, hu, seki_euler_bound hp5 ho h3 hu hz, hn, hz⟩

end
end Seki.EulerGrid
