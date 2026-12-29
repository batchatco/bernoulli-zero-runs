import GridStep
import BernoulliSeed

/-! Factoring out all grid roots, including the additional interior even roots. -/

noncomputable section
open Polynomial Finset
namespace Seki.Grid
variable {p : ℕ} [Fact p.Prime]

def line (p n : ℕ) (f : ℕ → ℕ) : (ZMod p)[X] :=
  ∏ i ∈ range n, (X - C (f i : ZMod p))

lemma line_ne (n : ℕ) (f : ℕ → ℕ) : line p n f ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _

lemma line_degree (n : ℕ) (f : ℕ → ℕ) : (line p n f).natDegree = n := by
  rw [line, natDegree_prod _ _ (fun _ _ => X_sub_C_ne_zero _)]
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]

def Good (p n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i j, i < n → j < n → (f i : ZMod p) = f j → i = j

lemma cast_inj {i j : ℕ} (hi : i < p) (hj : j < p) (h : (i : ZMod p) = j) : i = j := by
  simpa only [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] using congrArg ZMod.val h

lemma line_dvd {n : ℕ} {f : ℕ → ℕ} (hg : Good p n f)
    {P : (ZMod p)[X]} {k : ℕ}
    (h : ∀ i, i < n → (X - C (f i : ZMod p))^k ∣ P) :
    line p n f ^ k ∣ P := by
  rw [line, ← prod_pow]
  apply prod_dvd_of_coprime _ (fun i hi => h i (mem_range.mp hi))
  intro i hi j hj hij
  exact (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr (mt (hg i j (mem_range.mp hi) (mem_range.mp hj)) hij)))).pow

lemma count_sites {n : ℕ} {f : ℕ → ℕ} (hg : Good p n f)
    {P : (ZMod p)[X]} (hp : P ≠ 0)
    (h : ∀ i, i < n → P.eval (f i : ZMod p) = 0) : n ≤ P.natDegree := by
  have hd := line_dvd hg (P := P) (k := 1) (fun i hi => by
    rw [pow_one]; exact dvd_iff_isRoot.mpr (h i hi))
  rw [pow_one] at hd
  simpa only [line_degree] using natDegree_le_of_dvd hd hp

lemma split_line {n : ℕ} {f : ℕ → ℕ} (hg : Good p n f)
    {i : ℕ} (hi : i < n) :
    ∃ A : (ZMod p)[X], line p n f = (X - C (f i : ZMod p)) * A ∧ A.eval (f i : ZMod p) ≠ 0 := by
  refine ⟨∏ j ∈ (range n).erase i, (X - C (f j : ZMod p)), ?_, ?_⟩
  · exact (mul_prod_erase _ _ (mem_range.mpr hi)).symm
  · rw [eval_prod]
    apply prod_ne_zero_iff.mpr
    intro j hj
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    rw [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (mt (hg i j hi (mem_range.mp hj)) (Ne.symm hji))

def mesh (p b : ℕ) : (ZMod p)[X] := line p (2*b+1) id ^ b * line p (b-1) (fun i => 2*(i+1))

lemma mesh_ne (b : ℕ) : mesh p b ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (line_ne _ _)) (line_ne _ _)

lemma mesh_degree (b : ℕ) : (mesh p b).natDegree = b * (2*b+1) + (b-1) := by
  rw [mesh, natDegree_mul (pow_ne_zero _ (line_ne _ _)) (line_ne _ _),
    natDegree_pow, line_degree, line_degree]

lemma mesh_dvd {b : ℕ} (hbp : 2*b+1 ≤ p-2) {P : (ZMod p)[X]}
    (h : Stage b b P) : mesh p b ∣ P := by
  obtain ⟨_,_,hr,he⟩ := h
  rw [show 2*b-b = b by omega] at hr he
  have hg : Good p (2*b+1) id := fun _ _ hi hj => cast_inj (by simp; omega) (by simp; omega)
  obtain ⟨S,hS⟩ := line_dvd hg (P := P) (k := b) (fun i hi => hr i (by omega))
  have hg' : Good p (b-1) (fun i => 2*(i+1)) := by
    intro i j hi hj hij
    dsimp only at hij
    have := cast_inj (by omega) (by omega) hij
    omega
  suffices hh : line p (b-1) (fun i => 2*(i+1)) ^ 1 ∣ S by
    rw [pow_one] at hh
    rw [hS]
    exact mul_dvd_mul_left _ hh
  apply line_dvd hg'
  intro i hi
  obtain ⟨A,hA,ha⟩ := split_line hg (i := 2*(i+1)) (by omega)
  simp only [id] at hA ha
  have hx := he (i+1) (by omega) (by omega)
  rw [← Nat.cast_ofNat (R := ZMod p) (n := 2), ← Nat.cast_mul, hS, hA, mul_pow,
    mul_assoc, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (X_sub_C_ne_zero _))] at hx
  rw [pow_one, dvd_iff_isRoot]
  rw [dvd_iff_isRoot, IsRoot, eval_mul, eval_pow] at hx
  exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ ha)

/-- Residual polynomial after removing the forced grid factors. -/
theorem residual {b : ℕ} (hp5 : 5 ≤ p) (hb : 1 ≤ b) (hbp : 2*b+1 ≤ p-2)
    (hz : ∀ k : ℕ, Odd k → 3 ≤ k → k < 2*b+1 → bernoulliMod p (p-k) = 0) :
    ∃ R : (ZMod p)[X], R ≠ 0 ∧ p - 2 = b * (2*b+1) + (b-1) + R.natDegree ∧
      Linked (2 * (b : ZMod p) - 2) (((p-2 : ℕ) : ZMod p) - b) (mesh p b * R) := by
  obtain ⟨_,hd,hs,hr⟩ := bernoulli_seed hp5 hb hbp hz
  obtain ⟨Q,hQ⟩ := grid_exists hb hbp hd hs hr
  obtain ⟨R,rfl⟩ := mesh_dvd hbp hQ
  have h := hQ.1
  have hr' : R ≠ 0 := by
    intro h0
    simp [h0] at h
    omega
  rw [natDegree_mul (mesh_ne _) hr', mesh_degree] at h
  exact ⟨R,hr',h.symm,hQ.2.1⟩

theorem bernoulli_grid_bound (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (δ : ℕ) (ho : Odd δ) (hd : 3 ≤ δ) (hr : δ ≤ p - 2)
    (hz : ∀ k : ℕ, Odd k → 3 ≤ k → k < δ → (p : ℤ) ∣ (_root_.bernoulli (p-k)).num) :
    δ^2 ≤ 2*p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,rfl⟩ := ho
  obtain ⟨R,_,he,_⟩ := residual hp5 (b := b) (by omega) hr (fun k hk hk3 hkb =>
    (ratToZMod_eq_zero_iff (bernoulli_den_not_dvd hp5 (by omega))).mpr (hz k hk hk3 hkb))
  have he' : b-1+1=b := by omega
  apply Nat.le_sub_one_of_lt
  nlinarith [show 2 ≤ p by omega, Nat.sub_add_cancel (show 2 ≤ p by omega)]

end Seki.Grid
