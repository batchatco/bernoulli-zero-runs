import GridCompare
import GridSplit
import GridLocal

/-!
# The strengthened Bernoulli bound

The two-step comparison is a polynomial identity, with no assumption about
the odd sites. Under a small residual degree the even sites cannot vanish,
by propagation from the endpoint. This also covers the exceptional power of two.
-/

noncomputable section
open Polynomial
namespace Seki.Grid
variable {p b : ℕ} [Fact p.Prime]

private lemma constants (hb : 6 ≤ b) (hbp : 2*b+1 ≤ p-2) :
    let c := 2*(b : ZMod p)-2
    let d := ((p-2 : ℕ) : ZMod p)-b
    c ≠ 0 ∧ d+1 ≠ 0 ∧ (b : ZMod p)-d ≠ 0 ∧ (b : ZMod p)+1 ≠ 0 := by
  dsimp only
  have hp : ((p-2 : ℕ) : ZMod p) = -2 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_ofNat, zero_sub]
  rw [hp]
  refine ⟨?_,?_,?_,?_⟩
  · convert cast_ne_zero (p := p) (k := 2*b-2) (by omega) (by omega) using 1
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  · convert neg_ne_zero.mpr (cast_ne_zero (p := p) (k := b+1) (by omega) (by omega)) using 1
    push_cast; ring
  · convert cast_ne_zero (p := p) (k := 2*b+2) (by omega) (by omega) using 1
    push_cast; ring
  · rw [← Nat.cast_succ]
    exact cast_ne_zero (by omega) (by omega)

private lemma regular (hbp : 2*b+1 ≤ p-2) {j : ℕ} (hj : j < 2*b-2) :
    let c := 2*(b : ZMod p)-2
    (j : ZMod p)-c ≠ 0 ∧ (lu (ZMod p)).eval (j : ZMod p) ≠ 0 ∧
    (lv c).eval (j : ZMod p) ≠ 0 := by
  have hh (i : ℕ) (hi : i < 2*b) : (i : ZMod p) - 2*b ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p) (n := 2), ← Nat.cast_mul]
    exact sub_ne_zero.mpr (fun h => Nat.ne_of_lt hi (cast_inj (by omega) (by omega) h))
  dsimp only
  rw [lu, lv, eval_mul, eval_mul]
  simp only [eval_add, eval_sub, eval_X, eval_C]
  refine ⟨?_, mul_ne_zero ?_ ?_, mul_ne_zero ?_ ?_⟩
  · convert hh (j+2) (by omega) using 1; push_cast; ring
  · rw [← Nat.cast_succ]
    exact cast_ne_zero (by omega) (by omega)
  · simpa using cast_ne_zero (p := p) (k := j+2) (by omega) (by omega)
  · convert hh (j+1) (by omega) using 1; push_cast; ring
  · convert hh j (by omega) using 1; ring

private lemma cancel_units {K : Type*} [Field K] {u v x y : K}
    (hu : u ≠ 0) (hv : v ≠ 0) (he : u*y = v*x) : x = 0 ↔ y = 0 := by
  rw [← mul_eq_zero_iff_left hv, ← he, mul_eq_zero_iff_left hu]

theorem residual_degree (hb : 6 ≤ b) (hbp : 2*b+1 ≤ p-2)
    {R : (ZMod p)[X]} (hr : R ≠ 0)
    (hl : Linked (2*(b : ZMod p)-2) (((p-2 : ℕ) : ZMod p)-b) (mesh p b * R)) :
    2*b ≤ 3*R.natDegree+11 := by
  obtain ⟨hc,hd,hbd,hb1⟩ := constants hb hbp
  have nodes (j : ℕ) (hj : j < 2*b-2) := by
    have hq : 1 ≤ wt b j := by unfold wt; split <;> omega
    have hq' : (wt b j : ZMod p) ≠ 0 :=
      cast_ne_zero hq (by unfold wt; split <;> omega)
    obtain ⟨hjc,hu,hv⟩ := regular hbp hj
    exact at_node (b := b) (by omega) hq hq' hjc hu hv (core_order hb hbp hj)
      (congrArg (· * R) (mesh_eq hb)) (by rw [taylor_mul, mesh_shift hb]) hl
  apply compare_degree hb hbp hr hc hd
  · intro j hj
    obtain ⟨_,hu,hv⟩ := regular hbp hj
    rw [mm, eval_mul]
    exact mul_ne_zero hu hv
  · intro j hj
    obtain ⟨_,hu,hv⟩ := regular hbp hj
    have h := nodes j hj
    simp only [eval_mul, eval_pow, taylor_eval] at h
    by_cases hj0 : j = 0
    · subst j
      have ha := h.1 (by simp)
      rw [show wt b 0 = b by simp [wt], ← mul_assoc, ← mul_assoc] at ha
      exact cancel_units (mul_ne_zero hb1 (pow_ne_zero _ hu))
        (mul_ne_zero hbd (pow_ne_zero _ hv)) ha
    · exact cancel_units (pow_ne_zero _ hu) (pow_ne_zero _ hv)
        (h.2 (cast_ne_zero (by omega) (by omega))).1
  · intro j hj0 hj
    have ha := ((nodes j hj).2 (cast_ne_zero hj0 (by omega))).2
    rw [wt, if_congr (and_iff_right hj0) rfl rfl, taylor_eval] at ha
    exact ha

/-- The excess in natural numbers. Truncation implements max with zero. -/
def correction (δ : ℕ) : ℕ := 4 * ((δ - 12 + 5) / 6)

omit [Fact p.Prime] in
private lemma round_bound (hpo : Odd p) (hb : 1 ≤ b) (hbp : 2*b+1 ≤ p-2)
    (e : ℕ) (he : p-2 = b*(2*b+1) + (b-1) + e) (hd : 2*b ≤ 3*e+11) :
    (2*b+1)^2 + correction (2*b+1) ≤ 2*p-1 := by
  have heq : p = 2*(b*b+b)+1+e := by
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ b), Nat.sub_add_cancel (by omega : 2 ≤ p)]
  have hs : (2*b+1)^2 = 4*(b*b+b)+1 := by ring
  obtain ⟨t,ht⟩ := hpo
  rw [hs,correction]
  omega

/-- The strengthened bound, stated for every prefix of the terminal zero run. -/
theorem bernoulli_strengthened (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (δ : ℕ) (ho : Odd δ) (hd : 3 ≤ δ) (hr : δ ≤ p-2)
    (hz : ∀ k : ℕ, Odd k → 3 ≤ k → k < δ → (p : ℤ) ∣ (_root_.bernoulli (p-k)).num) :
    δ^2 + 4*((δ-12+5)/6) ≤ 2*p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,rfl⟩ := ho
  obtain ⟨R,hn,he,hl⟩ := residual hp5 (b := b) (by omega) hr (fun k hk hk3 hkb =>
    (ratToZMod_eq_zero_iff (bernoulli_den_not_dvd hp5 (by omega))).mpr (hz k hk hk3 hkb))
  apply round_bound (hp.odd_of_ne_two (by omega)) (by omega) hr R.natDegree he
  by_cases hb : 6 ≤ b
  · exact residual_degree hb hr hn hl
  · omega

/-- The least nonvanishing Bernoulli offset exists and satisfies the full bound. -/
theorem exists_bernoulli_offset (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ δ : ℕ, Odd δ ∧ 3 ≤ δ ∧ δ ≤ p-2 ∧ δ^2 + 4*((δ-12+5)/6) ≤ 2*p-1 ∧
      ¬ (p : ℤ) ∣ (_root_.bernoulli (p-δ)).num ∧
      ∀ k : ℕ, Odd k → 3 ≤ k → k < δ → (p : ℤ) ∣ (_root_.bernoulli (p-k)).num := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hex : ∃ k : ℕ, Odd k ∧ 3 ≤ k ∧ k ≤ p-2 ∧
      ¬ (p : ℤ) ∣ (_root_.bernoulli (p-k)).num := by
    have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    refine ⟨p-2, Nat.odd_iff.mpr (by omega), by omega, le_rfl, ?_⟩
    rw [Nat.sub_sub_self (by omega : 2 ≤ p)]
    exact fun h => bernoulliMod_two_ne_zero hp5
      ((ratToZMod_eq_zero_iff (bernoulli_den_not_dvd hp5 (by omega))).mpr h)
  obtain ⟨ho,hd,hr,hn⟩ := Nat.find_spec hex
  have hz : ∀ k : ℕ, Odd k → 3 ≤ k → k < Nat.find hex →
      (p : ℤ) ∣ (_root_.bernoulli (p-k)).num := by
    intro k hk hk3 hkl
    by_contra h
    exact Nat.find_min hex hkl ⟨hk,hk3,by omega,h⟩
  exact ⟨Nat.find hex, ho, hd, hr, bernoulli_strengthened p hp hp5 _ ho hd hr hz, hn, hz⟩

end Seki.Grid
