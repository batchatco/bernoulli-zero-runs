import TerminalSites

/-!
# Independence of the triangular carry weights

The two residues `a` and `u = x*a` satisfy `0 < a < u < p` at every carry site.
Their three gaps `a-1, u-a-1, p-1-u` sum to `p-3`. Products of falling factorials
in the gaps isolate one site at a time. Since the gaps reduce to affine forms
in the two field coordinates, all the products fit the degree budget.
-/

noncomputable section
open Polynomial Finset
namespace Seki.Terminal
variable {p : ℕ} [Fact p.Prime]

private theorem sum_low_eval (hp5 : 5 ≤ p) {P : (ZMod p)[X]} (hd : P.natDegree ≤ p-2) :
    ∑ x : ZMod p, P.eval x = 0 := by
  simp_rw [eval_eq_sum_range]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; omega),
    mul_zero]

namespace Triangle

/-- The weights kill all monomials in `u=x*a` and `a` of total degree at most `n`. -/
def Kills (n : ℕ) (f : ZMod p → ZMod p → ZMod p) : Prop :=
  ∀ d e : ℕ, d + e ≤ n →
    ∑ x, ∑ a ∈ sites x, f x a * (x*a)^d * a^e = 0

theorem weighted_kills (hp5 : 5 ≤ p) (c : ZMod p → ZMod p → ZMod p)
    (hh : ∀ i : ℕ, 1 ≤ i → i ≤ p-2 → Low i (fun x => weighted c x i)) :
    Kills (p-3) (fun x a => c x a * a) := by
  intro d e hde
  let i := p-2-(d+e)
  have hi : i + d + e + 1 = p-1 := by dsimp [i]; omega
  obtain ⟨P, hd, he⟩ := hh i (by dsimp [i]; omega) (by dsimp [i]; omega)
  have hdeg : (P * X^d).natDegree ≤ p-2 :=
    natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
  refine Eq.trans ?_ (sum_low_eval hp5 hdeg)
  refine sum_congr rfl fun x _ => ?_
  rw [eval_mul, eval_pow, eval_X, he]
  change _ = weighted c x i * x^d
  rw [weighted, Finset.sum_mul]
  refine sum_congr rfl fun a ha => ?_
  have ha' := site_ne ha
  have hpow : a⁻¹ ^ i = a^(d+e+1) := by
    rw [inv_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, show i+(d+e+1)=p-1 by omega, ZMod.pow_card_sub_one_eq_one ha']
  rw [hpow, mul_pow, pow_succ, pow_add]
  ring

theorem Kills.mul_affine {n : ℕ} {f : ZMod p → ZMod p → ZMod p}
    (hf : Kills (n+1) f) (A B C t : ZMod p) :
    Kills n (fun x a => f x a * (A*(x*a) + B*a + C - t)) := by
  intro d e hd
  have h0 := hf d e (by omega)
  have h1 := hf (d+1) e (by omega)
  have h2 := hf d (e+1) (by omega)
  calc
    _ = A * (∑ x, ∑ a ∈ sites x, f x a * (x*a)^(d+1) * a^e) +
        B * (∑ x, ∑ a ∈ sites x, f x a * (x*a)^d * a^(e+1)) +
        (C-t) * (∑ x, ∑ a ∈ sites x, f x a * (x*a)^d * a^e) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
      rw [pow_succ, pow_succ]
      ring
    _ = 0 := by rw [h0, h1, h2]; ring

def fall (k : ℕ) (z : ZMod p) : ZMod p :=
  ∏ j ∈ range k, (z - j)

def cut (f : ZMod p → ZMod p → ZMod p) (k : ℕ) (A B C : ZMod p)
    (x a : ZMod p) : ZMod p :=
  f x a * fall k (A*(x*a) + B*a + C)

theorem Kills.cut {k n : ℕ} {f : ZMod p → ZMod p → ZMod p}
    (hf : Kills (k+n) f) (A B C : ZMod p) :
    Kills n (Triangle.cut f k A B C) := by
  unfold Triangle.cut
  induction k generalizing n with
  | zero => simpa only [Triangle.cut, fall, range_zero, prod_empty, mul_one, zero_add] using hf
  | succ k ih =>
    rw [show k+1+n=k+(n+1) by omega] at hf
    have h := (ih hf).mul_affine A B C k
    simpa only [Triangle.cut, fall, prod_range_succ, ← mul_assoc] using h

theorem fall_ne_iff {n k : ℕ} (hn : n < p) : fall k (n : ZMod p) ≠ 0 ↔ k ≤ n := by
  rw [fall, Finset.prod_ne_zero_iff]
  constructor
  · intro h
    exact le_of_not_gt (fun hk => h n (mem_range.mpr hk) (sub_self _))
  · intro hk j hj
    have hlt := (mem_range.mp hj).trans_le hk
    refine sub_ne_zero.mpr (fun he => ?_)
    have he' := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hn, ZMod.val_natCast_of_lt (hlt.trans hn)] at he'
    exact hlt.ne he'.symm

def left (a : ZMod p) := a.val - 1
def middle (x a : ZMod p) := (x*a).val - a.val - 1
def right (x a : ZMod p) := p - 1 - (x*a).val

theorem gap_sum {x a : ZMod p} (ha : a ∈ sites x) :
    left a + (middle x a + (right x a + 0)) = p - 3 := by
  have h1 := ZMod.val_pos.mpr (site_ne ha)
  have h2 := mem_sites_iff.mp ha
  have h3 := ZMod.val_lt (x*a)
  unfold left middle right
  omega

theorem gap_cast {x a : ZMod p} (ha : a ∈ sites x) :
    (left a : ZMod p) = a - 1 ∧
    (middle x a : ZMod p) = x*a - a - 1 ∧
    (right x a : ZMod p) = -1 - x*a := by
  have h1 := ZMod.val_pos.mpr (site_ne ha)
  have h2 := mem_sites_iff.mp ha
  have h3 := ZMod.val_lt (x*a)
  unfold left middle right
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one]
  · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, Nat.cast_one]
  · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self,
      ZMod.natCast_zmod_val, Nat.cast_one, zero_sub]

/-- The three cuts have total degree `p-3` and select the target site. -/
def isolate (f : ZMod p → ZMod p → ZMod p) (x a : ZMod p) : ZMod p → ZMod p → ZMod p :=
  cut (cut (cut f (left a) 0 1 (-1)) (middle x a) 1 (-1) (-1)) (right x a) (-1) 0 (-1)

theorem Kills.isolate {f : ZMod p → ZMod p → ZMod p}
    (hf : Kills (p-3) f) {x a : ZMod p} (ha : a ∈ sites x) :
    Kills 0 (Triangle.isolate f x a) := by
  rw [← gap_sum ha] at hf
  exact ((hf.cut 0 1 (-1)).cut 1 (-1) (-1)).cut (-1) 0 (-1)

theorem isolate_ne_iff {f : ZMod p → ZMod p → ZMod p} {x a y b : ZMod p}
    (ha : a ∈ sites x) (hb : b ∈ sites y) :
    isolate f x a y b ≠ 0 ↔ f y b ≠ 0 ∧ y = x ∧ b = a := by
  have h1 := ZMod.val_pos.mpr (site_ne ha)
  have h2 := ZMod.val_pos.mpr (site_ne hb)
  have h3 := mem_sites_iff.mp ha
  have h4 := mem_sites_iff.mp hb
  have h5 := ZMod.val_lt (x*a)
  have h6 := ZMod.val_lt (y*b)
  have h7 : left b < p := by unfold left; omega
  have h8 : middle y b < p := by unfold middle; omega
  have h9 : right y b < p := by unfold right; omega
  have ⟨hl, hm, hr⟩ := gap_cast hb
  unfold isolate cut
  rw [show (0 : ZMod p)*(y*b) + 1*b + -1 = left b by rw [hl]; ring,
    show 1*(y*b) + -1*b + -1 = middle y b by rw [hm]; ring,
    show -1*(y*b) + 0*b + -1 = right y b by rw [hr]; ring]
  simp only [mul_ne_zero_iff, fall_ne_iff h7, fall_ne_iff h8, fall_ne_iff h9]
  constructor
  · rintro ⟨⟨⟨h, hL⟩, hM⟩, hR⟩
    unfold left at hL
    unfold middle at hM
    unfold right at hR
    have hba : b = a := ZMod.val_injective p (by omega)
    subst b
    have hyx : y = x := mul_right_cancel₀ (site_ne ha) (ZMod.val_injective p (by omega))
    exact ⟨h, hyx, rfl⟩
  · rintro ⟨h, rfl, rfl⟩
    exact ⟨⟨⟨h, le_rfl⟩, le_rfl⟩, le_rfl⟩

theorem Kills.zero {f : ZMod p → ZMod p → ZMod p} (hf : Kills (p-3) f)
    (x : ZMod p) {a : ZMod p} (ha : a ∈ sites x) : f x a = 0 := by
  have h := hf.isolate ha 0 0 le_rfl
  simp only [pow_zero, mul_one] at h
  rw [sum_eq_single_of_mem x (mem_univ _), sum_eq_single_of_mem a ha] at h
  · by_contra hne
    exact (isolate_ne_iff ha ha).mpr ⟨hne, rfl, rfl⟩ h
  · intro b hb hba
    by_contra hn
    exact hba ((isolate_ne_iff ha hb).mp hn).2.2
  · intro y _ hyx
    refine sum_eq_zero fun b hb => ?_
    by_contra hn
    exact hyx ((isolate_ne_iff ha hb).mp hn).2.1

end Triangle

/-- The square interpolation system has no nonzero residue weights. -/
theorem triangle (hp5 : 5 ≤ p) (c : ZMod p → ZMod p → ZMod p)
    (hh : ∀ i : ℕ, 1 ≤ i → i ≤ p-2 → Low i (fun x => weighted c x i)) :
    ∀ x, ∀ a ∈ sites x, c x a = 0 := by
  intro x a ha
  have h := (Triangle.weighted_kills hp5 c hh).zero x ha
  exact (mul_eq_zero.mp h).resolve_right (site_ne ha)

end Seki.Terminal
