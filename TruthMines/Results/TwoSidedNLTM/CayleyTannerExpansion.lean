/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TwoSidedNLTM.CayleyTannerComplex

/-!
# Small-Set (Co)-Boundary Expansion and Linear Qutrit Pauli Energy Barrier

Proves uniform small-set co-boundary expansion (Dinur–Hsieh–Lin–Vidick `arXiv:2206.07750`,
Lemmas 2.4–2.5 & Theorem 3.4), small-set boundary expansion via dual local-square reduction
(Theorem 3.8 over `ZMod 3`), and the resulting linear single-site qutrit Pauli energy barrier
(Wei–Han–Li–Liu `arXiv:2609.40220v1`, Proposition 17) on the 3-term left-right Cayley Tanner
complex over `SL₃(𝔽_p)`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.TwoSidedNLTM

open Matrix
open scoped BigOperators

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
attribute [local instance] Classical.propDecidable

/-! ## 1. Edge/Face Indicators and Vertex Degrees -/

/-- `{0, 1}` indicator of an active `A`-edge block `Sum.inl (j, g, a)`. -/
def indL {G Idx : Type*} {m_a m_b : ℕ}
    (x : EdgeSite G Idx m_a m_b → ZMod 3) (j : Bool) (g : G) (a : Idx) : ℝ :=
  if (fun jb : Fin m_b => x (Sum.inl (j, g, a, jb))) ≠ 0 then 1 else 0

/-- `{0, 1}` indicator of an active `B`-edge block `Sum.inr (i, g, b)`. -/
def indR {G Idx : Type*} {m_a m_b : ℕ}
    (x : EdgeSite G Idx m_a m_b → ZMod 3) (i : Bool) (g : G) (b : Idx) : ℝ :=
  if (fun ia : Fin m_a => x (Sum.inr (i, g, b, ia))) ≠ 0 then 1 else 0

/-- `{0, 1}` indicator of a nonzero face `f = (g, a, b)`. -/
def indF {G Idx : Type*} (y : FaceCheck G Idx → ZMod 3) (g : G) (a b : Idx) : ℝ :=
  if y (g, a, b) ≠ 0 then 1 else 0

theorem indL_nonneg {G Idx : Type*} {m_a m_b : ℕ}
    (x : EdgeSite G Idx m_a m_b → ZMod 3) (j : Bool) (g : G) (a : Idx) :
    0 ≤ indL x j g a := by
  unfold indL; split_ifs <;> norm_num

theorem indL_le_one {G Idx : Type*} {m_a m_b : ℕ}
    (x : EdgeSite G Idx m_a m_b → ZMod 3) (j : Bool) (g : G) (a : Idx) :
    indL x j g a ≤ 1 := by
  unfold indL; split_ifs <;> norm_num

theorem indL_sq {G Idx : Type*} {m_a m_b : ℕ}
    (x : EdgeSite G Idx m_a m_b → ZMod 3) (j : Bool) (g : G) (a : Idx) :
    indL x j g a * indL x j g a = indL x j g a := by
  unfold indL; split_ifs <;> norm_num

theorem indR_nonneg {G Idx : Type*} {m_a m_b : ℕ}
    (x : EdgeSite G Idx m_a m_b → ZMod 3) (i : Bool) (g : G) (b : Idx) :
    0 ≤ indR x i g b := by
  unfold indR; split_ifs <;> norm_num

theorem indR_le_one {G Idx : Type*} {m_a m_b : ℕ}
    (x : EdgeSite G Idx m_a m_b → ZMod 3) (i : Bool) (g : G) (b : Idx) :
    indR x i g b ≤ 1 := by
  unfold indR; split_ifs <;> norm_num

theorem indR_sq {G Idx : Type*} {m_a m_b : ℕ}
    (x : EdgeSite G Idx m_a m_b → ZMod 3) (i : Bool) (g : G) (b : Idx) :
    indR x i g b * indR x i g b = indR x i g b := by
  unfold indR; split_ifs <;> norm_num

theorem indF_nonneg {G Idx : Type*} (y : FaceCheck G Idx → ZMod 3) (g : G) (a b : Idx) :
    0 ≤ indF y g a b := by
  unfold indF; split_ifs <;> norm_num

theorem sum_indF_eq_faceWt {G Idx : Type*} [Fintype G] [DecidableEq G]
    [Fintype Idx] [DecidableEq Idx] (y : FaceCheck G Idx → ZMod 3) :
    (∑ g : G, ∑ a : Idx, ∑ b : Idx, indF y g a b) = (faceWt y : ℝ) := by
  unfold faceWt vecWt indF
  rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

theorem sum_ind_eq_edgeBlockWt {G Idx : Type*} [Fintype G] [DecidableEq G]
    [Fintype Idx] [DecidableEq Idx] {m_a m_b : ℕ}
    (x : EdgeSite G Idx m_a m_b → ZMod 3) :
    (∑ g : G, ∑ a : Idx, indL x false g a) +
    (∑ g : G, ∑ a : Idx, indL x true g a) +
    (∑ g : G, ∑ b : Idx, indR x false g b) +
    (∑ g : G, ∑ b : Idx, indR x true g b) = (edgeBlockWt x : ℝ) := by
  unfold edgeBlockWt
  rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have hL : ∀ (j : Bool) (g : G) (a : Idx) [Decidable ((fun jb : Fin m_b => x (Sum.inl (j, g, a, jb))) ≠ 0)],
      ((if (fun jb : Fin m_b => x (Sum.inl (j, g, a, jb))) ≠ 0 then (1 : ℕ) else 0 : ℕ) : ℝ) =
        indL x j g a := by
    intro j g a _; unfold indL; split_ifs <;> simp
  have hR : ∀ (i : Bool) (g : G) (b : Idx) [Decidable ((fun ia : Fin m_a => x (Sum.inr (i, g, b, ia))) ≠ 0)],
      ((if (fun ia : Fin m_a => x (Sum.inr (i, g, b, ia))) ≠ 0 then (1 : ℕ) else 0 : ℕ) : ℝ) =
        indR x i g b := by
    intro i g b _; unfold indR; split_ifs <;> simp
  simp_rw [hL, hR]
  ring

/-- Active `A`-degree, `B`-degree, and total edge-block degree at the 4 vertex parts. -/
def degL00 {G Idx : Type*} [Fintype Idx] {m_a m_b : ℕ}
    (x : EdgeSite G Idx m_a m_b → ZMod 3) (g : G) : ℝ := ∑ a : Idx, indL x false g a
def degR00 {G Idx : Type*} [Fintype Idx] {m_a m_b : ℕ}
    (x : EdgeSite G Idx m_a m_b → ZMod 3) (g : G) : ℝ := ∑ b : Idx, indR x false g b
def deg00 {G Idx : Type*} [Fintype Idx] {m_a m_b : ℕ}
    (x : EdgeSite G Idx m_a m_b → ZMod 3) (g : G) : ℝ := degL00 x g + degR00 x g

def degL10 {G Idx : Type*} [Group G] [Fintype Idx] {m_a m_b : ℕ}
    (α : Idx → G) (x : EdgeSite G Idx m_a m_b → ZMod 3) (v : G) : ℝ :=
  ∑ a : Idx, indL x false ((α a)⁻¹ * v) a
def degR10 {G Idx : Type*} [Fintype Idx] {m_a m_b : ℕ}
    (x : EdgeSite G Idx m_a m_b → ZMod 3) (v : G) : ℝ := ∑ b : Idx, indR x true v b
def deg10 {G Idx : Type*} [Group G] [Fintype Idx] {m_a m_b : ℕ}
    (α : Idx → G) (x : EdgeSite G Idx m_a m_b → ZMod 3) (v : G) : ℝ :=
  degL10 α x v + degR10 x v

def degL01 {G Idx : Type*} [Fintype Idx] {m_a m_b : ℕ}
    (x : EdgeSite G Idx m_a m_b → ZMod 3) (v : G) : ℝ := ∑ a : Idx, indL x true v a
def degR01 {G Idx : Type*} [Group G] [Fintype Idx] {m_a m_b : ℕ}
    (α : Idx → G) (x : EdgeSite G Idx m_a m_b → ZMod 3) (v : G) : ℝ :=
  ∑ b : Idx, indR x false (v * (α b)⁻¹) b
def deg01 {G Idx : Type*} [Group G] [Fintype Idx] {m_a m_b : ℕ}
    (α : Idx → G) (x : EdgeSite G Idx m_a m_b → ZMod 3) (v : G) : ℝ :=
  degL01 x v + degR01 α x v

def degL11 {G Idx : Type*} [Group G] [Fintype Idx] {m_a m_b : ℕ}
    (α : Idx → G) (x : EdgeSite G Idx m_a m_b → ZMod 3) (v : G) : ℝ :=
  ∑ a : Idx, indL x true ((α a)⁻¹ * v) a
def degR11 {G Idx : Type*} [Group G] [Fintype Idx] {m_a m_b : ℕ}
    (α : Idx → G) (x : EdgeSite G Idx m_a m_b → ZMod 3) (v : G) : ℝ :=
  ∑ b : Idx, indR x true (v * (α b)⁻¹) b
def deg11 {G Idx : Type*} [Group G] [Fintype Idx] {m_a m_b : ℕ}
    (α : Idx → G) (x : EdgeSite G Idx m_a m_b → ZMod 3) (v : G) : ℝ :=
  degL11 α x v + degR11 α x v

theorem deg_bounds {G Idx : Type*} [Group G] [Fintype Idx] {m_a m_b : ℕ}
    (α : Idx → G) (x : EdgeSite G Idx m_a m_b → ZMod 3) (v : G) :
    (0 ≤ deg00 x v ∧ deg00 x v ≤ 2 * (Fintype.card Idx : ℝ)) ∧
    (0 ≤ deg10 α x v ∧ deg10 α x v ≤ 2 * (Fintype.card Idx : ℝ)) ∧
    (0 ≤ deg01 α x v ∧ deg01 α x v ≤ 2 * (Fintype.card Idx : ℝ)) ∧
    (0 ≤ deg11 α x v ∧ deg11 α x v ≤ 2 * (Fintype.card Idx : ℝ)) := by
  have hsum_le : ∀ f : Idx → ℝ, (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) →
      0 ≤ (∑ i : Idx, f i) ∧ (∑ i : Idx, f i) ≤ (Fintype.card Idx : ℝ) := by
    intro f hf0 hf1
    refine ⟨Finset.sum_nonneg fun i _ => hf0 i, ?_⟩
    calc
      (∑ i : Idx, f i) ≤ ∑ _i : Idx, (1 : ℝ) := Finset.sum_le_sum fun i _ => hf1 i
      _ = (Fintype.card Idx : ℝ) := by simp
  obtain ⟨h00L0, h00L1⟩ := hsum_le (fun a => indL x false v a)
    (fun a => indL_nonneg x false v a) (fun a => indL_le_one x false v a)
  obtain ⟨h00R0, h00R1⟩ := hsum_le (fun b => indR x false v b)
    (fun b => indR_nonneg x false v b) (fun b => indR_le_one x false v b)
  obtain ⟨h10L0, h10L1⟩ := hsum_le (fun a => indL x false ((α a)⁻¹ * v) a)
    (fun a => indL_nonneg x false ((α a)⁻¹ * v) a) (fun a => indL_le_one x false ((α a)⁻¹ * v) a)
  obtain ⟨h10R0, h10R1⟩ := hsum_le (fun b => indR x true v b)
    (fun b => indR_nonneg x true v b) (fun b => indR_le_one x true v b)
  obtain ⟨h01L0, h01L1⟩ := hsum_le (fun a => indL x true v a)
    (fun a => indL_nonneg x true v a) (fun a => indL_le_one x true v a)
  obtain ⟨h01R0, h01R1⟩ := hsum_le (fun b => indR x false (v * (α b)⁻¹) b)
    (fun b => indR_nonneg x false (v * (α b)⁻¹) b) (fun b => indR_le_one x false (v * (α b)⁻¹) b)
  obtain ⟨h11L0, h11L1⟩ := hsum_le (fun a => indL x true ((α a)⁻¹ * v) a)
    (fun a => indL_nonneg x true ((α a)⁻¹ * v) a) (fun a => indL_le_one x true ((α a)⁻¹ * v) a)
  obtain ⟨h11R0, h11R1⟩ := hsum_le (fun b => indR x true (v * (α b)⁻¹) b)
    (fun b => indR_nonneg x true (v * (α b)⁻¹) b) (fun b => indR_le_one x true (v * (α b)⁻¹) b)
  unfold deg00 degL00 degR00 deg10 degL10 degR10 deg01 degL01 degR01 deg11 degL11 degR11
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem sum_deg_eq_two_mul_edgeBlockWt {G Idx : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype Idx] [DecidableEq Idx] {m_a m_b : ℕ}
    (α : Idx → G) (x : EdgeSite G Idx m_a m_b → ZMod 3) :
    (∑ g : G, deg00 x g) + (∑ v : G, deg10 α x v) +
    (∑ v : G, deg01 α x v) + (∑ v : G, deg11 α x v) = 2 * (edgeBlockWt x : ℝ) := by
  unfold deg00 degL00 degR00 deg10 degL10 degR10 deg01 degL01 degR01 deg11 degL11 degR11
  simp only [Finset.sum_add_distrib]
  have h10L : (∑ v : G, ∑ a : Idx, indL x false ((α a)⁻¹ * v) a) =
      ∑ g : G, ∑ a : Idx, indL x false g a := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Equiv.sum_comp (Equiv.mulLeft (α a)⁻¹) (fun g => indL x false g a)
  have h01R : (∑ v : G, ∑ b : Idx, indR x false (v * (α b)⁻¹) b) =
      ∑ g : G, ∑ b : Idx, indR x false g b := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact Equiv.sum_comp (Equiv.mulRight (α b)⁻¹) (fun g => indR x false g b)
  have h11L : (∑ v : G, ∑ a : Idx, indL x true ((α a)⁻¹ * v) a) =
      ∑ g : G, ∑ a : Idx, indL x true g a := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Equiv.sum_comp (Equiv.mulLeft (α a)⁻¹) (fun g => indL x true g a)
  have h11R : (∑ v : G, ∑ b : Idx, indR x true (v * (α b)⁻¹) b) =
      ∑ g : G, ∑ b : Idx, indR x true g b := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact Equiv.sum_comp (Equiv.mulRight (α b)⁻¹) (fun g => indR x true g b)
  rw [h10L, h01R, h11L, h11R, ← sum_ind_eq_edgeBlockWt x]
  ring

theorem sum_deg_sq_le {G Idx : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype Idx] [DecidableEq Idx] {m_a m_b : ℕ}
    (α : Idx → G) (x : EdgeSite G Idx m_a m_b → ZMod 3) :
    (deg00 x ⬝ᵥ deg00 x) + (deg10 α x ⬝ᵥ deg10 α x) +
    (deg01 α x ⬝ᵥ deg01 α x) + (deg11 α x ⬝ᵥ deg11 α x) ≤
      4 * (Fintype.card Idx : ℝ) * (edgeBlockWt x : ℝ) := by
  have hle : ∀ d : G → ℝ, (∀ v, 0 ≤ d v ∧ d v ≤ 2 * (Fintype.card Idx : ℝ)) →
      d ⬝ᵥ d ≤ 2 * (Fintype.card Idx : ℝ) * (∑ v : G, d v) := by
    intro d hd
    change (∑ v : G, d v * d v) ≤ _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have ⟨h0, h2⟩ := hd v
    nlinarith
  have h00 := hle (deg00 x) (fun v => (deg_bounds α x v).1)
  have h10 := hle (deg10 α x) (fun v => (deg_bounds α x v).2.1)
  have h01 := hle (deg01 α x) (fun v => (deg_bounds α x v).2.2.1)
  have h11 := hle (deg11 α x) (fun v => (deg_bounds α x v).2.2.2)
  have htot := sum_deg_eq_two_mul_edgeBlockWt α x
  nlinarith

/-! ## 2. DHLV Lemmas 2.4 & 2.5 on `SL₃(𝔽_p)` -/

private lemma sum_sq_le_sq_sum {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i : ι, (f i) ^ 2) ≤ (∑ i : ι, f i) ^ 2 := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hs : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i _ => hf i
      have ha0 : 0 ≤ f a := hf a
      nlinarith

private lemma two_mul_sqrt_mul_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2 * (Real.sqrt u * Real.sqrt v) ≤ u + v := by
  have hsq : 0 ≤ (Real.sqrt u - Real.sqrt v) ^ 2 := sq_nonneg _
  have hu2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have hv2 : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv
  nlinarith

/-- Parallel opposite-edge face sum `M₁` (`1_Eᵀ M₁ 1_E`). -/
def M1Quad {G Idx : Type*} [Group G] [Fintype G] [Fintype Idx] {m_a m_b : ℕ}
    (α : Idx → G) (x : EdgeSite G Idx m_a m_b → ZMod 3) : ℝ :=
  2 * (∑ g : G, ∑ a : Idx, ∑ b : Idx, indL x false g a * indL x true (g * α b) a) +
  2 * (∑ g : G, ∑ a : Idx, ∑ b : Idx, indR x false g b * indR x true (α a * g) b)

/-- Vertex-walk quadratic form `M₀` (`1_Eᵀ M₀ 1_E`). -/
def M0Quad {G Idx : Type*} [Group G] [Fintype G] [Fintype Idx] {m_a m_b : ℕ}
    (α : Idx → G) (x : EdgeSite G Idx m_a m_b → ZMod 3) : ℝ :=
  2 * ((∑ g : G, ∑ a : Idx, deg00 x g * deg10 α x (α a * g)) +
       (∑ g : G, ∑ b : Idx, deg00 x g * deg01 α x (g * α b)) +
       (∑ g : G, ∑ b : Idx, deg10 α x g * deg11 α x (g * α b)) +
       (∑ g : G, ∑ a : Idx, deg01 α x g * deg11 α x (α a * g)))

/-- DHLV Lemma 2.4 on `SL₃(𝔽_p)`. -/
theorem M1Quad_le_sl3 (p : ℕ) [Fact p.Prime] {m_a m_b : ℕ}
    (x : EdgeSite (SL3Fp p) WalkIdx m_a m_b → ZMod 3) :
    let Δ : ℝ := (walkDelta : ℝ)
    let lam : ℝ := (191 / 192 : ℝ) ^ walkSteps * Δ
    let Gcard : ℝ := (Fintype.card (SL3Fp p) : ℝ)
    M1Quad (lazyWalkSL3 (ZMod p) walkSteps) x ≤
      lam * (edgeBlockWt x : ℝ) + (Δ / (2 * Gcard)) * (edgeBlockWt x : ℝ) ^ 2 := by
  intro Δ lam Gcard
  let α := lazyWalkSL3 (ZMod p) walkSteps
  have hΔ_eq : (24 : ℝ) ^ walkSteps = Δ := by
    dsimp only [Δ, walkDelta]; norm_cast
  have hΔ_pos : 0 < Δ := walkDelta_pos
  have hG_pos : 0 < Gcard := by dsimp only [Gcard]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hlam_nonneg : 0 ≤ lam := by dsimp only [lam]; positivity
  have hL_bound : ∀ a : WalkIdx,
      2 * (∑ g : SL3Fp p, ∑ b : WalkIdx, indL x false g a * indL x true (g * α b) a) ≤
        lam * ((∑ g : SL3Fp p, indL x false g a) + (∑ g : SL3Fp p, indL x true g a)) +
        (Δ / (2 * Gcard)) *
          ((∑ g : SL3Fp p, indL x false g a) + (∑ g : SL3Fp p, indL x true g a)) ^ 2 := by
    intro a
    let f : SL3Fp p → ℝ := fun g => indL x false g a
    let gfn : SL3Fp p → ℝ := fun g => indL x true g a
    have hem := right_lazyWalk_expander_mixing p walkSteps f gfn
    rw [hΔ_eq] at hem
    have hem_upper := (abs_le.mp hem).2
    have hmul := mul_le_mul_of_nonneg_left hem_upper (le_of_lt hΔ_pos)
    rw [mul_sub, mul_inv_cancel_left₀ (ne_of_gt hΔ_pos)] at hmul
    have hf_dot : f ⬝ᵥ f = ∑ g : SL3Fp p, f g :=
      Finset.sum_congr rfl fun g _ => indL_sq x false g a
    have hg_dot : gfn ⬝ᵥ gfn = ∑ g : SL3Fp p, gfn g :=
      Finset.sum_congr rfl fun g _ => indL_sq x true g a
    rw [hf_dot, hg_dot] at hmul
    have hf0 : 0 ≤ ∑ g : SL3Fp p, f g := Finset.sum_nonneg fun g _ => indL_nonneg x false g a
    have hg0 : 0 ≤ ∑ g : SL3Fp p, gfn g := Finset.sum_nonneg fun g _ => indL_nonneg x true g a
    have hamgm := two_mul_sqrt_mul_le hf0 hg0
    have hprod : 4 * ((∑ g : SL3Fp p, f g) * (∑ g : SL3Fp p, gfn g)) ≤
        ((∑ g : SL3Fp p, f g) + (∑ g : SL3Fp p, gfn g)) ^ 2 := by
      nlinarith [sq_nonneg ((∑ g : SL3Fp p, f g) - (∑ g : SL3Fp p, gfn g))]
    have hcoef : Δ * ((191 / 192 : ℝ) ^ walkSteps *
        Real.sqrt (∑ g : SL3Fp p, f g) * Real.sqrt (∑ g : SL3Fp p, gfn g)) =
        lam * (Real.sqrt (∑ g : SL3Fp p, f g) * Real.sqrt (∑ g : SL3Fp p, gfn g)) := by
      dsimp only [lam]; ring
    rw [hcoef] at hmul
    have hmean :
        2 * (Δ * ((Gcard⁻¹ * ∑ g : SL3Fp p, f g) * ∑ g : SL3Fp p, gfn g)) ≤
          (Δ / (2 * Gcard)) * ((∑ g : SL3Fp p, f g) + (∑ g : SL3Fp p, gfn g)) ^ 2 := by
      have hrew1 : 2 * (Δ * ((Gcard⁻¹ * ∑ g : SL3Fp p, f g) * ∑ g : SL3Fp p, gfn g)) =
          (Δ / (2 * Gcard)) * (4 * ((∑ g : SL3Fp p, f g) * (∑ g : SL3Fp p, gfn g))) := by
        field_simp [ne_of_gt hG_pos]; ring
      rw [hrew1]
      exact mul_le_mul_of_nonneg_left hprod (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hamgm hlam_nonneg]
  have hR_bound : ∀ b : WalkIdx,
      2 * (∑ g : SL3Fp p, ∑ a : WalkIdx, indR x false g b * indR x true (α a * g) b) ≤
        lam * ((∑ g : SL3Fp p, indR x false g b) + (∑ g : SL3Fp p, indR x true g b)) +
        (Δ / (2 * Gcard)) *
          ((∑ g : SL3Fp p, indR x false g b) + (∑ g : SL3Fp p, indR x true g b)) ^ 2 := by
    intro b
    let f : SL3Fp p → ℝ := fun g => indR x false g b
    let gfn : SL3Fp p → ℝ := fun g => indR x true g b
    have hem := left_lazyWalk_expander_mixing p walkSteps f gfn
    rw [hΔ_eq] at hem
    have hem_upper := (abs_le.mp hem).2
    have hmul := mul_le_mul_of_nonneg_left hem_upper (le_of_lt hΔ_pos)
    rw [mul_sub, mul_inv_cancel_left₀ (ne_of_gt hΔ_pos)] at hmul
    have hf_dot : f ⬝ᵥ f = ∑ g : SL3Fp p, f g :=
      Finset.sum_congr rfl fun g _ => indR_sq x false g b
    have hg_dot : gfn ⬝ᵥ gfn = ∑ g : SL3Fp p, gfn g :=
      Finset.sum_congr rfl fun g _ => indR_sq x true g b
    rw [hf_dot, hg_dot] at hmul
    have hf0 : 0 ≤ ∑ g : SL3Fp p, f g := Finset.sum_nonneg fun g _ => indR_nonneg x false g b
    have hg0 : 0 ≤ ∑ g : SL3Fp p, gfn g := Finset.sum_nonneg fun g _ => indR_nonneg x true g b
    have hamgm := two_mul_sqrt_mul_le hf0 hg0
    have hprod : 4 * ((∑ g : SL3Fp p, f g) * (∑ g : SL3Fp p, gfn g)) ≤
        ((∑ g : SL3Fp p, f g) + (∑ g : SL3Fp p, gfn g)) ^ 2 := by
      nlinarith [sq_nonneg ((∑ g : SL3Fp p, f g) - (∑ g : SL3Fp p, gfn g))]
    have hcoef : Δ * ((191 / 192 : ℝ) ^ walkSteps *
        Real.sqrt (∑ g : SL3Fp p, f g) * Real.sqrt (∑ g : SL3Fp p, gfn g)) =
        lam * (Real.sqrt (∑ g : SL3Fp p, f g) * Real.sqrt (∑ g : SL3Fp p, gfn g)) := by
      dsimp only [lam]; ring
    rw [hcoef] at hmul
    have hmean :
        2 * (Δ * ((Gcard⁻¹ * ∑ g : SL3Fp p, f g) * ∑ g : SL3Fp p, gfn g)) ≤
          (Δ / (2 * Gcard)) * ((∑ g : SL3Fp p, f g) + (∑ g : SL3Fp p, gfn g)) ^ 2 := by
      have hrew1 : 2 * (Δ * ((Gcard⁻¹ * ∑ g : SL3Fp p, f g) * ∑ g : SL3Fp p, gfn g)) =
          (Δ / (2 * Gcard)) * (4 * ((∑ g : SL3Fp p, f g) * (∑ g : SL3Fp p, gfn g))) := by
        field_simp [ne_of_gt hG_pos]; ring
      rw [hrew1]
      exact mul_le_mul_of_nonneg_left hprod (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hamgm hlam_nonneg]
  unfold M1Quad
  have hswapL :
      2 * (∑ g : SL3Fp p, ∑ a : WalkIdx, ∑ b : WalkIdx, indL x false g a * indL x true (g * α b) a) =
      ∑ a : WalkIdx, 2 * (∑ g : SL3Fp p, ∑ b : WalkIdx, indL x false g a * indL x true (g * α b) a) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hswapR :
      2 * (∑ g : SL3Fp p, ∑ a : WalkIdx, ∑ b : WalkIdx, indR x false g b * indR x true (α a * g) b) =
      ∑ b : WalkIdx, 2 * (∑ g : SL3Fp p, ∑ a : WalkIdx, indR x false g b * indR x true (α a * g) b) := by
    rw [← Finset.mul_sum]
    congr 1
    conv_lhs => arg 2; ext g; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hswapL, hswapR]
  let sL : WalkIdx → ℝ := fun a => (∑ g : SL3Fp p, indL x false g a) + (∑ g : SL3Fp p, indL x true g a)
  let sR : WalkIdx → ℝ := fun b => (∑ g : SL3Fp p, indR x false g b) + (∑ g : SL3Fp p, indR x true g b)
  have hsumL :
      (∑ a : WalkIdx, 2 * (∑ g : SL3Fp p, ∑ b : WalkIdx, indL x false g a * indL x true (g * α b) a)) ≤
        lam * (∑ a : WalkIdx, sL a) + (Δ / (2 * Gcard)) * (∑ a : WalkIdx, (sL a) ^ 2) := by
    calc
      (∑ a : WalkIdx, 2 * (∑ g : SL3Fp p, ∑ b : WalkIdx, indL x false g a * indL x true (g * α b) a))
        ≤ ∑ a : WalkIdx, (lam * sL a + (Δ / (2 * Gcard)) * (sL a) ^ 2) :=
          Finset.sum_le_sum fun a _ => hL_bound a
      _ = lam * (∑ a : WalkIdx, sL a) + (Δ / (2 * Gcard)) * (∑ a : WalkIdx, (sL a) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsumR :
      (∑ b : WalkIdx, 2 * (∑ g : SL3Fp p, ∑ a : WalkIdx, indR x false g b * indR x true (α a * g) b)) ≤
        lam * (∑ b : WalkIdx, sR b) + (Δ / (2 * Gcard)) * (∑ b : WalkIdx, (sR b) ^ 2) := by
    calc
      (∑ b : WalkIdx, 2 * (∑ g : SL3Fp p, ∑ a : WalkIdx, indR x false g b * indR x true (α a * g) b))
        ≤ ∑ b : WalkIdx, (lam * sR b + (Δ / (2 * Gcard)) * (sR b) ^ 2) :=
          Finset.sum_le_sum fun b _ => hR_bound b
      _ = lam * (∑ b : WalkIdx, sR b) + (Δ / (2 * Gcard)) * (∑ b : WalkIdx, (sR b) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsL_sq : (∑ a : WalkIdx, (sL a) ^ 2) ≤ (∑ a : WalkIdx, sL a) ^ 2 :=
    sum_sq_le_sq_sum sL fun a => add_nonneg
      (Finset.sum_nonneg fun g _ => indL_nonneg x false g a)
      (Finset.sum_nonneg fun g _ => indL_nonneg x true g a)
  have hsR_sq : (∑ b : WalkIdx, (sR b) ^ 2) ≤ (∑ b : WalkIdx, sR b) ^ 2 :=
    sum_sq_le_sq_sum sR fun b => add_nonneg
      (Finset.sum_nonneg fun g _ => indR_nonneg x false g b)
      (Finset.sum_nonneg fun g _ => indR_nonneg x true g b)
  have htot : (∑ a : WalkIdx, sL a) + (∑ b : WalkIdx, sR b) = (edgeBlockWt x : ℝ) := by
    dsimp only [sL, sR]
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a g => indL x false g a),
        Finset.sum_comm (f := fun a g => indL x true g a),
        Finset.sum_comm (f := fun b g => indR x false g b),
        Finset.sum_comm (f := fun b g => indR x true g b)]
    have h := sum_ind_eq_edgeBlockWt x
    linarith
  have hsL_nonneg : 0 ≤ ∑ a : WalkIdx, sL a := Finset.sum_nonneg fun a _ => add_nonneg
    (Finset.sum_nonneg fun g _ => indL_nonneg x false g a)
    (Finset.sum_nonneg fun g _ => indL_nonneg x true g a)
  have hsR_nonneg : 0 ≤ ∑ b : WalkIdx, sR b := Finset.sum_nonneg fun b _ => add_nonneg
    (Finset.sum_nonneg fun g _ => indR_nonneg x false g b)
    (Finset.sum_nonneg fun g _ => indR_nonneg x true g b)
  have hsq_add : (∑ a : WalkIdx, (sL a) ^ 2) + (∑ b : WalkIdx, (sR b) ^ 2) ≤
      (edgeBlockWt x : ℝ) ^ 2 := by
    rw [← htot]
    nlinarith
  have hmul_sq := mul_le_mul_of_nonneg_left hsq_add (by positivity : 0 ≤ Δ / (2 * Gcard))
  have hlam_tot : lam * (∑ a : WalkIdx, sL a) + lam * (∑ b : WalkIdx, sR b) =
      lam * (edgeBlockWt x : ℝ) := by rw [← mul_add, htot]
  linarith

/-- DHLV Lemma 2.5 on `SL₃(𝔽_p)`. -/
theorem M0Quad_le_sl3 (p : ℕ) [Fact p.Prime] {m_a m_b : ℕ}
    (x : EdgeSite (SL3Fp p) WalkIdx m_a m_b → ZMod 3) :
    let Δ : ℝ := (walkDelta : ℝ)
    let lam : ℝ := (191 / 192 : ℝ) ^ walkSteps * Δ
    let Gcard : ℝ := (Fintype.card (SL3Fp p) : ℝ)
    M0Quad (lazyWalkSL3 (ZMod p) walkSteps) x ≤
      8 * lam * Δ * (edgeBlockWt x : ℝ) + (2 * Δ / Gcard) * (edgeBlockWt x : ℝ) ^ 2 := by
  intro Δ lam Gcard
  let α := lazyWalkSL3 (ZMod p) walkSteps
  have hΔ_eq : (24 : ℝ) ^ walkSteps = Δ := by
    dsimp only [Δ, walkDelta]; norm_cast
  have hΔ_pos : 0 < Δ := walkDelta_pos
  have hG_pos : 0 < Gcard := by dsimp only [Gcard]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hlam_nonneg : 0 ≤ lam := by dsimp only [lam]; positivity
  let d00 := deg00 x
  let d10 := deg10 α x
  let d01 := deg01 α x
  let d11 := deg11 α x
  have hleft : ∀ f gfn : SL3Fp p → ℝ,
      (∑ x : SL3Fp p, ∑ a : WalkIdx, f x * gfn (α a * x)) ≤
        (Δ / Gcard) * (∑ x : SL3Fp p, f x) * (∑ x : SL3Fp p, gfn x) +
        (lam / 2) * ((f ⬝ᵥ f) + (gfn ⬝ᵥ gfn)) := by
    intro f gfn
    have hem := left_lazyWalk_expander_mixing p walkSteps f gfn
    rw [hΔ_eq] at hem
    have hem_upper := (abs_le.mp hem).2
    have hmul := mul_le_mul_of_nonneg_left hem_upper (le_of_lt hΔ_pos)
    rw [mul_sub, mul_inv_cancel_left₀ (ne_of_gt hΔ_pos)] at hmul
    have hf0 : 0 ≤ f ⬝ᵥ f := Finset.sum_nonneg fun v _ => mul_self_nonneg (f v)
    have hg0 : 0 ≤ gfn ⬝ᵥ gfn := Finset.sum_nonneg fun v _ => mul_self_nonneg (gfn v)
    have hamgm := two_mul_sqrt_mul_le hf0 hg0
    have hcoef : Δ * ((191 / 192 : ℝ) ^ walkSteps * Real.sqrt (f ⬝ᵥ f) * Real.sqrt (gfn ⬝ᵥ gfn)) =
        (lam / 2) * (2 * (Real.sqrt (f ⬝ᵥ f) * Real.sqrt (gfn ⬝ᵥ gfn))) := by
      dsimp only [lam]; ring
    have hmean : Δ * ((Gcard⁻¹ * ∑ x : SL3Fp p, f x) * ∑ x : SL3Fp p, gfn x) =
        (Δ / Gcard) * (∑ x : SL3Fp p, f x) * (∑ x : SL3Fp p, gfn x) := by
      rw [div_eq_mul_inv]; ring
    rw [hcoef, hmean] at hmul
    nlinarith [mul_le_mul_of_nonneg_left hamgm (by positivity : 0 ≤ lam / 2)]
  have hright : ∀ f gfn : SL3Fp p → ℝ,
      (∑ x : SL3Fp p, ∑ b : WalkIdx, f x * gfn (x * α b)) ≤
        (Δ / Gcard) * (∑ x : SL3Fp p, f x) * (∑ x : SL3Fp p, gfn x) +
        (lam / 2) * ((f ⬝ᵥ f) + (gfn ⬝ᵥ gfn)) := by
    intro f gfn
    have hem := right_lazyWalk_expander_mixing p walkSteps f gfn
    rw [hΔ_eq] at hem
    have hem_upper := (abs_le.mp hem).2
    have hmul := mul_le_mul_of_nonneg_left hem_upper (le_of_lt hΔ_pos)
    rw [mul_sub, mul_inv_cancel_left₀ (ne_of_gt hΔ_pos)] at hmul
    have hf0 : 0 ≤ f ⬝ᵥ f := Finset.sum_nonneg fun v _ => mul_self_nonneg (f v)
    have hg0 : 0 ≤ gfn ⬝ᵥ gfn := Finset.sum_nonneg fun v _ => mul_self_nonneg (gfn v)
    have hamgm := two_mul_sqrt_mul_le hf0 hg0
    have hcoef : Δ * ((191 / 192 : ℝ) ^ walkSteps * Real.sqrt (f ⬝ᵥ f) * Real.sqrt (gfn ⬝ᵥ gfn)) =
        (lam / 2) * (2 * (Real.sqrt (f ⬝ᵥ f) * Real.sqrt (gfn ⬝ᵥ gfn))) := by
      dsimp only [lam]; ring
    have hmean : Δ * ((Gcard⁻¹ * ∑ x : SL3Fp p, f x) * ∑ x : SL3Fp p, gfn x) =
        (Δ / Gcard) * (∑ x : SL3Fp p, f x) * (∑ x : SL3Fp p, gfn x) := by
      rw [div_eq_mul_inv]; ring
    rw [hcoef, hmean] at hmul
    nlinarith [mul_le_mul_of_nonneg_left hamgm (by positivity : 0 ≤ lam / 2)]
  have hb1 := hleft d00 d10
  have hb2 := hright d00 d01
  have hb3 := hright d10 d11
  have hb4 := hleft d01 d11
  have hsq_sum := sum_deg_sq_le α x
  rw [card_walkIdx_eq_walkDelta] at hsq_sum
  have hdeg_tot := sum_deg_eq_two_mul_edgeBlockWt α x
  let S00 := ∑ v : SL3Fp p, d00 v
  let S10 := ∑ v : SL3Fp p, d10 v
  let S01 := ∑ v : SL3Fp p, d01 v
  let S11 := ∑ v : SL3Fp p, d11 v
  have hprod_le : S00 * S10 + S00 * S01 + S10 * S11 + S01 * S11 ≤ (edgeBlockWt x : ℝ) ^ 2 := by
    have hfact : S00 * S10 + S00 * S01 + S10 * S11 + S01 * S11 =
        (S00 + S11) * (S10 + S01) := by ring
    have hsum4 : (S00 + S11) + (S10 + S01) = 2 * (edgeBlockWt x : ℝ) := by
      dsimp only [S00, S10, S01, S11, d00, d10, d01, d11]
      linarith
    nlinarith [sq_nonneg ((S00 + S11) - (S10 + S01))]
  have hmean_bound :
      2 * ((Δ / Gcard) * (S00 * S10 + S00 * S01 + S10 * S11 + S01 * S11)) ≤
        (2 * Δ / Gcard) * (edgeBlockWt x : ℝ) ^ 2 := by
    have hrew : 2 * ((Δ / Gcard) * (S00 * S10 + S00 * S01 + S10 * S11 + S01 * S11)) =
        (2 * Δ / Gcard) * (S00 * S10 + S00 * S01 + S10 * S11 + S01 * S11) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
  have hlam_bound :
      2 * (lam * ((d00 ⬝ᵥ d00) + (d10 ⬝ᵥ d10) + (d01 ⬝ᵥ d01) + (d11 ⬝ᵥ d11))) ≤
        8 * lam * Δ * (edgeBlockWt x : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hsq_sum (by positivity : 0 ≤ 2 * lam)
    linarith
  unfold M0Quad
  dsimp only [d00, d10, d01, d11, S00, S10, S01, S11] at hb1 hb2 hb3 hb4 hmean_bound hlam_bound
  linarith

/-! ## 3. DHLV Claims 3.6 & 3.7 and Theorem 3.4 Co-Expansion -/

/-- A 1-cochain `x` is minimal in its `δ₀`-coset with respect to `edgeBlockWt`. -/
def IsCosetMinimalD0 {G Idx : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype Idx] [DecidableEq Idx] {m_a m_b : ℕ}
    (H_A : Matrix (Fin m_a) Idx (ZMod 3)) (H_B : Matrix (Fin m_b) Idx (ZMod 3))
    (α : Idx → G) (x : EdgeSite G Idx m_a m_b → ZMod 3) : Prop :=
  ∀ u : VertexCheck G m_a m_b → ZMod 3,
    edgeBlockWt x ≤ edgeBlockWt (x + d0Map H_A H_B α u)

/-- Minimum `edgeBlockWt` across the `δ₀`-coset `x + range δ₀`. -/
def cosetBlockWtD0 {G Idx : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype Idx] [DecidableEq Idx] {m_a m_b : ℕ}
    (H_A : Matrix (Fin m_a) Idx (ZMod 3)) (H_B : Matrix (Fin m_b) Idx (ZMod 3))
    (α : Idx → G) (x : EdgeSite G Idx m_a m_b → ZMod 3) : ℕ :=
  Nat.find (⟨edgeBlockWt x, 0, by simp⟩ :
    ∃ k : ℕ, ∃ u : VertexCheck G m_a m_b → ZMod 3,
      edgeBlockWt (x + d0Map H_A H_B α u) = k)

theorem exists_cosetMinimalD0 {G Idx : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype Idx] [DecidableEq Idx] {m_a m_b : ℕ}
    (H_A : Matrix (Fin m_a) Idx (ZMod 3)) (H_B : Matrix (Fin m_b) Idx (ZMod 3))
    (α : Idx → G) (x : EdgeSite G Idx m_a m_b → ZMod 3) :
    ∃ u : VertexCheck G m_a m_b → ZMod 3,
      edgeBlockWt (x + d0Map H_A H_B α u) = cosetBlockWtD0 H_A H_B α x ∧
      IsCosetMinimalD0 H_A H_B α (x + d0Map H_A H_B α u) ∧
      d1Map H_A H_B α (x + d0Map H_A H_B α u) = d1Map H_A H_B α x := by
  have hspec := Nat.find_spec (⟨edgeBlockWt x, 0, by simp⟩ :
    ∃ k : ℕ, ∃ u : VertexCheck G m_a m_b → ZMod 3,
      edgeBlockWt (x + d0Map H_A H_B α u) = k)
  obtain ⟨u, hu⟩ := hspec
  refine ⟨u, hu, ?_, ?_⟩
  · intro w
    have hrw : (x + d0Map H_A H_B α u) + d0Map H_A H_B α w =
        x + d0Map H_A H_B α (u + w) := by
      rw [map_add, add_assoc]
    rw [hu, hrw]
    exact Nat.find_min' _ ⟨u + w, rfl⟩
  · rw [map_add]
    have hz : d1Map H_A H_B α (d0Map H_A H_B α u) = 0 :=
      LinearMap.congr_fun (d1Map_comp_d0Map H_A H_B α) u
    rw [hz, add_zero]

private lemma edge_dist_bound {Idx : Type} [Fintype Idx] [DecidableEq Idx] {m m_p : ℕ}
    (H : Matrix (Fin m) Idx (ZMod 3)) (H_perp : Matrix (Fin m_p) Idx (ZMod 3))
    (hsurj : Function.Surjective H.mulVec) (hdual : H * H_perp.transpose = 0)
    {d₁ : ℝ} (_hd₁ : 0 ≤ d₁)
    (hdist : ∀ v : Idx → ZMod 3, v ≠ 0 → H_perp.mulVec v = 0 → d₁ < (vecWt v : ℝ))
    (w : Fin m → ZMod 3) (I₀ I₁ I₂ I₃ : Idx → ℝ)
    (h0 : ∀ i, 0 ≤ I₀ i) (h1 : ∀ i, 0 ≤ I₁ i) (h2 : ∀ i, 0 ≤ I₂ i) (h3 : ∀ i, 0 ≤ I₃ i)
    (hcov : ∀ i : Idx, (H.transpose *ᵥ w) i ≠ 0 →
      I₀ i = 1 ∨ I₁ i = 1 ∨ I₂ i = 1 ∨ I₃ i = 1) :
    let iw : ℝ := if w ≠ 0 then 1 else 0
    d₁ * iw ≤ (∑ i : Idx, I₀ i) + (∑ i : Idx, iw * I₁ i) +
              (∑ i : Idx, iw * I₂ i) + (∑ i : Idx, iw * I₃ i) := by
  intro iw
  by_cases hw : w = 0
  · have hiw : iw = 0 := by dsimp only [iw]; simp [hw]
    rw [hiw]
    simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    exact Finset.sum_nonneg fun i _ => h0 i
  · have hiw : iw = 1 := by dsimp only [iw]; simp [hw]
    rw [hiw]
    simp only [mul_one, one_mul]
    obtain ⟨_, _, hinj⟩ := exists_leftInverse_transpose_matrix H hsurj
    have hv_ne : H.transpose *ᵥ w ≠ 0 := by
      intro hzero; apply hw; apply hinj; simpa using hzero
    have hdual' : H_perp * H.transpose = 0 := by
      have ht := congrArg Matrix.transpose hdual
      simpa [Matrix.transpose_mul] using ht
    have hv_ker : H_perp *ᵥ (H.transpose *ᵥ w) = 0 := by
      rw [Matrix.mulVec_mulVec, hdual', Matrix.zero_mulVec]
    have hlt := le_of_lt (hdist (H.transpose *ᵥ w) hv_ne hv_ker)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine le_trans hlt ?_
    unfold vecWt
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hvi : (H.transpose *ᵥ w) i = 0
    · have hif : ((if (H.transpose *ᵥ w) i ≠ 0 then (1 : ℕ) else 0 : ℕ) : ℝ) = 0 := by simp [hvi]
      rw [hif]; linarith [h0 i, h1 i, h2 i, h3 i]
    · have hif : ((if (H.transpose *ᵥ w) i ≠ 0 then (1 : ℕ) else 0 : ℕ) : ℝ) = 1 := by simp [hvi]
      rw [hif]
      rcases hcov i hvi with h | h | h | h <;> linarith [h0 i, h1 i, h2 i, h3 i]

/-- Adjacent perpendicular edge-pair sum `S_adj`. -/
def SAdj {G Idx : Type*} [Group G] [Fintype G] [Fintype Idx] {m_a m_b : ℕ}
    (α : Idx → G) (x : EdgeSite G Idx m_a m_b → ZMod 3) : ℝ :=
  2 * (∑ g : G, (degL00 x g * degR00 x g + degL10 α x g * degR10 x g +
                 degL01 x g * degR01 α x g + degL11 α x g * degR11 α x g))

theorem SAdj_le_sum_deg_sq {G Idx : Type*} [Group G] [Fintype G] [Fintype Idx] {m_a m_b : ℕ}
    (α : Idx → G) (x : EdgeSite G Idx m_a m_b → ZMod 3) :
    SAdj α x ≤
      (deg00 x ⬝ᵥ deg00 x) + (deg10 α x ⬝ᵥ deg10 α x) +
      (deg01 α x ⬝ᵥ deg01 α x) + (deg11 α x ⬝ᵥ deg11 α x) := by
  unfold SAdj deg00 deg10 deg01 deg11
  change 2 * _ ≤ (∑ g : G, _) + (∑ g : G, _) + (∑ g : G, _) + (∑ g : G, _)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  nlinarith [sq_nonneg (degL00 x g - degR00 x g),
             sq_nonneg (degL10 α x g - degR10 x g),
             sq_nonneg (degL01 x g - degR01 α x g),
             sq_nonneg (degL11 α x g - degR11 α x g)]

private lemma indL_eq_one_of_sum_ne {G Idx : Type*} {m_a m_b : ℕ}
    (x : EdgeSite G Idx m_a m_b → ZMod 3) (j : Bool) (g : G) (a : Idx)
    (c : Fin m_b → ZMod 3) (h : (∑ jb : Fin m_b, c jb * x (Sum.inl (j, g, a, jb))) ≠ 0) :
    indL x j g a = 1 := by
  have hne : (fun jb : Fin m_b => x (Sum.inl (j, g, a, jb))) ≠ 0 := by
    intro h0; apply h
    have : ∀ jb, x (Sum.inl (j, g, a, jb)) = 0 := congrFun h0
    simp [this]
  unfold indL; simp [hne]

private lemma indR_eq_one_of_sum_ne {G Idx : Type*} {m_a m_b : ℕ}
    (x : EdgeSite G Idx m_a m_b → ZMod 3) (i : Bool) (g : G) (b : Idx)
    (c : Fin m_a → ZMod 3) (h : (∑ ia : Fin m_a, c ia * x (Sum.inr (i, g, b, ia))) ≠ 0) :
    indR x i g b = 1 := by
  have hne : (fun ia : Fin m_a => x (Sum.inr (i, g, b, ia))) ≠ 0 := by
    intro h0; apply h
    have : ∀ ia, x (Sum.inr (i, g, b, ia)) = 0 := congrFun h0
    simp [this]
  unfold indR; simp [hne]

/-- DHLV Claim 3.6 summed over all edges `e ∈ EdgeBlock`. -/
theorem claim36_sum_le {G Idx : Type} [Group G] [Fintype G] [DecidableEq G]
    [Fintype Idx] [DecidableEq Idx] {m_a m_b : ℕ}
    (P : TernaryInnerCodePair Idx m_a m_b) (α : Idx → G)
    (x : EdgeSite G Idx m_a m_b → ZMod 3) :
    let d₁ : ℝ := innerRelDist * (Fintype.card Idx : ℝ)
    d₁ * (edgeBlockWt x : ℝ) ≤
      4 * (faceWt (d1Map P.H_A P.H_B α x) : ℝ) + M1Quad α x + SAdj α x := by
  intro d₁
  have hd₁ : 0 ≤ d₁ := by
    dsimp only [d₁]; exact mul_nonneg (le_of_lt innerRelDist_pos) (by positivity)
  let y := d1Map P.H_A P.H_B α x
  -- 1) `inl (false, g, a)`
  have hL0 : ∀ (g : G) (a : Idx),
      d₁ * indL x false g a ≤
        (∑ b : Idx, indF y g a b) +
        (∑ b : Idx, indL x false g a * indL x true (g * α b) a) +
        (∑ b : Idx, indL x false g a * indR x false g b) +
        (∑ b : Idx, indL x false g a * indR x true (α a * g) b) := by
    intro g a
    refine edge_dist_bound P.H_B P.H_B_perp P.surj_H_B P.dual_B hd₁ P.dist_H_B_perp
      (fun jb => x (Sum.inl (false, g, a, jb)))
      (fun b => indF y g a b) (fun b => indL x true (g * α b) a)
      (fun b => indR x false g b) (fun b => indR x true (α a * g) b)
      (fun b => indF_nonneg y g a b) (fun b => indL_nonneg x true _ a)
      (fun b => indR_nonneg x false g b) (fun b => indR_nonneg x true _ b) ?_
    intro b hvb
    by_contra hnone
    push Not at hnone
    obtain ⟨h0, h1, h2, h3⟩ := hnone
    have hy0 : y (g, a, b) = 0 := by
      by_contra hyne; exact h0 (by unfold indF; simp [hyne])
    have hs1 : (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (true, g * α b, a, jb))) = 0 := by
      by_contra hne; exact h1 (indL_eq_one_of_sum_ne x true (g * α b) a _ hne)
    have hs2 : (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (false, g, b, ia))) = 0 := by
      by_contra hne; exact h2 (indR_eq_one_of_sum_ne x false g b _ hne)
    have hs3 : (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (true, α a * g, b, ia))) = 0 := by
      by_contra hne; exact h3 (indR_eq_one_of_sum_ne x true (α a * g) b _ hne)
    have hd1 : y (g, a, b) =
        (- (P.H_B.transpose *ᵥ fun jb => x (Sum.inl (false, g, a, jb))) b) +
        (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (true, g * α b, a, jb))) +
        (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (false, g, b, ia))) -
        (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (true, α a * g, b, ia))) := rfl
    rw [hy0, hs1, hs2, hs3] at hd1
    apply hvb
    linear_combination hd1
  -- 2) `inl (true, g₁, a)` using faces `(g₁ * (α b)⁻¹, a, b)`
  have hL1 : ∀ (g₁ : G) (a : Idx),
      d₁ * indL x true g₁ a ≤
        (∑ b : Idx, indF y (g₁ * (α b)⁻¹) a b) +
        (∑ b : Idx, indL x true g₁ a * indL x false (g₁ * (α b)⁻¹) a) +
        (∑ b : Idx, indL x true g₁ a * indR x false (g₁ * (α b)⁻¹) b) +
        (∑ b : Idx, indL x true g₁ a * indR x true (α a * (g₁ * (α b)⁻¹)) b) := by
    intro g₁ a
    refine edge_dist_bound P.H_B P.H_B_perp P.surj_H_B P.dual_B hd₁ P.dist_H_B_perp
      (fun jb => x (Sum.inl (true, g₁, a, jb)))
      (fun b => indF y (g₁ * (α b)⁻¹) a b) (fun b => indL x false (g₁ * (α b)⁻¹) a)
      (fun b => indR x false (g₁ * (α b)⁻¹) b) (fun b => indR x true (α a * (g₁ * (α b)⁻¹)) b)
      (fun b => indF_nonneg y _ a b) (fun b => indL_nonneg x false _ a)
      (fun b => indR_nonneg x false _ b) (fun b => indR_nonneg x true _ b) ?_
    intro b hvb
    by_contra hnone
    push Not at hnone
    obtain ⟨h0, h1, h2, h3⟩ := hnone
    have hy0 : y (g₁ * (α b)⁻¹, a, b) = 0 := by
      by_contra hyne; exact h0 (by unfold indF; simp [hyne])
    have hs1 : (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (false, g₁ * (α b)⁻¹, a, jb))) = 0 := by
      by_contra hne; exact h1 (indL_eq_one_of_sum_ne x false (g₁ * (α b)⁻¹) a _ hne)
    have hs2 : (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (false, g₁ * (α b)⁻¹, b, ia))) = 0 := by
      by_contra hne; exact h2 (indR_eq_one_of_sum_ne x false (g₁ * (α b)⁻¹) b _ hne)
    have hs3 : (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (true, α a * (g₁ * (α b)⁻¹), b, ia))) = 0 := by
      by_contra hne; exact h3 (indR_eq_one_of_sum_ne x true (α a * (g₁ * (α b)⁻¹)) b _ hne)
    have hd1 : y (g₁ * (α b)⁻¹, a, b) =
        (- (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (false, g₁ * (α b)⁻¹, a, jb)))) +
        (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (true, g₁ * (α b)⁻¹ * α b, a, jb))) +
        (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (false, g₁ * (α b)⁻¹, b, ia))) -
        (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (true, α a * (g₁ * (α b)⁻¹), b, ia))) := rfl
    rw [inv_mul_cancel_right] at hd1
    change y (g₁ * (α b)⁻¹, a, b) =
      (- (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (false, g₁ * (α b)⁻¹, a, jb)))) +
      (P.H_B.transpose *ᵥ fun jb => x (Sum.inl (true, g₁, a, jb))) b +
      (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (false, g₁ * (α b)⁻¹, b, ia))) -
      (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (true, α a * (g₁ * (α b)⁻¹), b, ia))) at hd1
    rw [hy0, hs1, hs2, hs3] at hd1
    apply hvb
    linear_combination -hd1
  -- 3) `inr (false, g, b)`
  have hR0 : ∀ (g : G) (b : Idx),
      d₁ * indR x false g b ≤
        (∑ a : Idx, indF y g a b) +
        (∑ a : Idx, indR x false g b * indR x true (α a * g) b) +
        (∑ a : Idx, indR x false g b * indL x false g a) +
        (∑ a : Idx, indR x false g b * indL x true (g * α b) a) := by
    intro g b
    refine edge_dist_bound P.H_A P.H_A_perp P.surj_H_A P.dual_A hd₁ P.dist_H_A_perp
      (fun ia => x (Sum.inr (false, g, b, ia)))
      (fun a => indF y g a b) (fun a => indR x true (α a * g) b)
      (fun a => indL x false g a) (fun a => indL x true (g * α b) a)
      (fun a => indF_nonneg y g a b) (fun a => indR_nonneg x true _ b)
      (fun a => indL_nonneg x false g a) (fun a => indL_nonneg x true _ a) ?_
    intro a hvb
    by_contra hnone
    push Not at hnone
    obtain ⟨h0, h1, h2, h3⟩ := hnone
    have hy0 : y (g, a, b) = 0 := by
      by_contra hyne; exact h0 (by unfold indF; simp [hyne])
    have hs1 : (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (true, α a * g, b, ia))) = 0 := by
      by_contra hne; exact h1 (indR_eq_one_of_sum_ne x true (α a * g) b _ hne)
    have hs2 : (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (false, g, a, jb))) = 0 := by
      by_contra hne; exact h2 (indL_eq_one_of_sum_ne x false g a _ hne)
    have hs3 : (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (true, g * α b, a, jb))) = 0 := by
      by_contra hne; exact h3 (indL_eq_one_of_sum_ne x true (g * α b) a _ hne)
    have hd1 : y (g, a, b) =
        (- (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (false, g, a, jb)))) +
        (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (true, g * α b, a, jb))) +
        (P.H_A.transpose *ᵥ fun ia => x (Sum.inr (false, g, b, ia))) a -
        (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (true, α a * g, b, ia))) := rfl
    rw [hy0, hs1, hs2, hs3] at hd1
    apply hvb
    linear_combination -hd1
  -- 4) `inr (true, g₁, b)` using faces `((α a)⁻¹ * g₁, a, b)`
  have hR1 : ∀ (g₁ : G) (b : Idx),
      d₁ * indR x true g₁ b ≤
        (∑ a : Idx, indF y ((α a)⁻¹ * g₁) a b) +
        (∑ a : Idx, indR x true g₁ b * indR x false ((α a)⁻¹ * g₁) b) +
        (∑ a : Idx, indR x true g₁ b * indL x false ((α a)⁻¹ * g₁) a) +
        (∑ a : Idx, indR x true g₁ b * indL x true (((α a)⁻¹ * g₁) * α b) a) := by
    intro g₁ b
    refine edge_dist_bound P.H_A P.H_A_perp P.surj_H_A P.dual_A hd₁ P.dist_H_A_perp
      (fun ia => x (Sum.inr (true, g₁, b, ia)))
      (fun a => indF y ((α a)⁻¹ * g₁) a b) (fun a => indR x false ((α a)⁻¹ * g₁) b)
      (fun a => indL x false ((α a)⁻¹ * g₁) a) (fun a => indL x true (((α a)⁻¹ * g₁) * α b) a)
      (fun a => indF_nonneg y _ a b) (fun a => indR_nonneg x false _ b)
      (fun a => indL_nonneg x false _ a) (fun a => indL_nonneg x true _ a) ?_
    intro a hvb
    by_contra hnone
    push Not at hnone
    obtain ⟨h0, h1, h2, h3⟩ := hnone
    have hy0 : y ((α a)⁻¹ * g₁, a, b) = 0 := by
      by_contra hyne; exact h0 (by unfold indF; simp [hyne])
    have hs1 : (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (false, (α a)⁻¹ * g₁, b, ia))) = 0 := by
      by_contra hne; exact h1 (indR_eq_one_of_sum_ne x false ((α a)⁻¹ * g₁) b _ hne)
    have hs2 : (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (false, (α a)⁻¹ * g₁, a, jb))) = 0 := by
      by_contra hne; exact h2 (indL_eq_one_of_sum_ne x false ((α a)⁻¹ * g₁) a _ hne)
    have hs3 : (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (true, ((α a)⁻¹ * g₁) * α b, a, jb))) = 0 := by
      by_contra hne; exact h3 (indL_eq_one_of_sum_ne x true (((α a)⁻¹ * g₁) * α b) a _ hne)
    have hd1 : y ((α a)⁻¹ * g₁, a, b) =
        (- (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (false, (α a)⁻¹ * g₁, a, jb)))) +
        (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (true, ((α a)⁻¹ * g₁) * α b, a, jb))) +
        (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (false, (α a)⁻¹ * g₁, b, ia))) -
        (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (true, α a * ((α a)⁻¹ * g₁), b, ia))) := rfl
    rw [mul_inv_cancel_left] at hd1
    change y ((α a)⁻¹ * g₁, a, b) =
      (- (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (false, (α a)⁻¹ * g₁, a, jb)))) +
      (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (true, ((α a)⁻¹ * g₁) * α b, a, jb))) +
      (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (false, (α a)⁻¹ * g₁, b, ia))) -
      (P.H_A.transpose *ᵥ fun ia => x (Sum.inr (true, g₁, b, ia))) a at hd1
    rw [hy0, hs1, hs2, hs3] at hd1
    apply hvb
    linear_combination hd1
  have hsumL0 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) =>
    Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hL0 g a
  have hsumL1 := Finset.sum_le_sum fun g₁ (_ : g₁ ∈ Finset.univ) =>
    Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hL1 g₁ a
  have hsumR0 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) =>
    Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hR0 g b
  have hsumR1 := Finset.sum_le_sum fun g₁ (_ : g₁ ∈ Finset.univ) =>
    Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hR1 g₁ b
  have hF0 : (∑ g : G, ∑ a : Idx, ∑ b : Idx, indF y g a b) = (faceWt y : ℝ) :=
    sum_indF_eq_faceWt y
  have hF1 : (∑ g₁ : G, ∑ a : Idx, ∑ b : Idx, indF y (g₁ * (α b)⁻¹) a b) = (faceWt y : ℝ) := by
    rw [← hF0, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact Equiv.sum_comp (Equiv.mulRight (α b)⁻¹) (fun g => indF y g a b)
  have hF2 : (∑ g : G, ∑ b : Idx, ∑ a : Idx, indF y g a b) = (faceWt y : ℝ) := by
    rw [← hF0]; refine Finset.sum_congr rfl fun g _ => Finset.sum_comm
  have hF3 : (∑ g₁ : G, ∑ b : Idx, ∑ a : Idx, indF y ((α a)⁻¹ * g₁) a b) = (faceWt y : ℝ) := by
    rw [← hF0]
    conv_lhs => arg 2; ext g₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Equiv.sum_comp (Equiv.mulLeft (α a)⁻¹) (fun g => ∑ b : Idx, indF y g a b)
  have hM1_L :
      (∑ g₁ : G, ∑ a : Idx, ∑ b : Idx, indL x true g₁ a * indL x false (g₁ * (α b)⁻¹) a) =
      ∑ g : G, ∑ a : Idx, ∑ b : Idx, indL x false g a * indL x true (g * α b) a := by
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulRight (α b))]
    refine Finset.sum_congr rfl fun g _ => ?_
    change indL x true (g * α b) a * indL x false (g * α b * (α b)⁻¹) a = _
    rw [mul_inv_cancel_right]; ring
  have hM1_R :
      (∑ g₁ : G, ∑ b : Idx, ∑ a : Idx, indR x true g₁ b * indR x false ((α a)⁻¹ * g₁) b) =
      ∑ g : G, ∑ a : Idx, ∑ b : Idx, indR x false g b * indR x true (α a * g) b := by
    conv_lhs => arg 2; ext g₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulLeft (α a))]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun b _ => ?_
    change indR x true (α a * g) b * indR x false ((α a)⁻¹ * (α a * g)) b = _
    rw [inv_mul_cancel_left]; ring
  have hM1_R0 :
      (∑ g : G, ∑ b : Idx, ∑ a : Idx, indR x false g b * indR x true (α a * g) b) =
      ∑ g : G, ∑ a : Idx, ∑ b : Idx, indR x false g b * indR x true (α a * g) b :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hAdj_L0_2 :
      (∑ g : G, ∑ a : Idx, ∑ b : Idx, indL x false g a * indR x false g b) =
      ∑ g : G, degL00 x g * degR00 x g := by
    refine Finset.sum_congr rfl fun g _ => by
      unfold degL00 degR00; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
  have hAdj_L0_3 :
      (∑ g : G, ∑ a : Idx, ∑ b : Idx, indL x false g a * indR x true (α a * g) b) =
      ∑ v : G, degL10 α x v * degR10 x v := by
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hshift : ∀ a : Idx,
        (∑ g : G, indL x false g a * ∑ b : Idx, indR x true (α a * g) b) =
        ∑ v : G, indL x false ((α a)⁻¹ * v) a * degR10 x v := by
      intro a
      rw [← Equiv.sum_comp (Equiv.mulLeft (α a)⁻¹)]
      refine Finset.sum_congr rfl fun v _ => ?_
      change indL x false ((α a)⁻¹ * v) a * ∑ b : Idx, indR x true (α a * ((α a)⁻¹ * v)) b = _
      rw [mul_inv_cancel_left]; rfl
    simp_rw [hshift]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => by unfold degL10; rw [Finset.sum_mul]
  have hAdj_L1_2 :
      (∑ g₁ : G, ∑ a : Idx, ∑ b : Idx, indL x true g₁ a * indR x false (g₁ * (α b)⁻¹) b) =
      ∑ v : G, degL01 x v * degR01 α x v := by
    refine Finset.sum_congr rfl fun v _ => by
      unfold degL01 degR01; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
  have hAdj_L1_3 :
      (∑ g₁ : G, ∑ a : Idx, ∑ b : Idx, indL x true g₁ a * indR x true (α a * (g₁ * (α b)⁻¹)) b) =
      ∑ v : G, degL11 α x v * degR11 α x v := by
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hshift : ∀ a : Idx,
        (∑ g₁ : G, indL x true g₁ a * ∑ b : Idx, indR x true (α a * (g₁ * (α b)⁻¹)) b) =
        ∑ v : G, indL x true ((α a)⁻¹ * v) a * degR11 α x v := by
      intro a
      rw [← Equiv.sum_comp (Equiv.mulLeft (α a)⁻¹)]
      refine Finset.sum_congr rfl fun v _ => ?_
      change indL x true ((α a)⁻¹ * v) a *
        ∑ b : Idx, indR x true (α a * (((α a)⁻¹ * v) * (α b)⁻¹)) b = _
      have hassoc : ∀ b : Idx, α a * (((α a)⁻¹ * v) * (α b)⁻¹) = v * (α b)⁻¹ := by
        intro b; rw [← mul_assoc, mul_inv_cancel_left]
      simp_rw [hassoc]; rfl
    simp_rw [hshift]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => by unfold degL11; rw [Finset.sum_mul]
  have hAdj_R0_2 :
      (∑ g : G, ∑ b : Idx, ∑ a : Idx, indR x false g b * indL x false g a) =
      ∑ g : G, degL00 x g * degR00 x g := by
    refine Finset.sum_congr rfl fun g _ => by
      unfold degL00 degR00; rw [mul_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
  have hAdj_R0_3 :
      (∑ g : G, ∑ b : Idx, ∑ a : Idx, indR x false g b * indL x true (g * α b) a) =
      ∑ v : G, degL01 x v * degR01 α x v := by
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hshift : ∀ b : Idx,
        (∑ g : G, indR x false g b * ∑ a : Idx, indL x true (g * α b) a) =
        ∑ v : G, degL01 x v * indR x false (v * (α b)⁻¹) b := by
      intro b
      rw [← Equiv.sum_comp (Equiv.mulRight (α b)⁻¹)]
      refine Finset.sum_congr rfl fun v _ => ?_
      change indR x false (v * (α b)⁻¹) b * ∑ a : Idx, indL x true (v * (α b)⁻¹ * α b) a = _
      rw [inv_mul_cancel_right, mul_comm]; rfl
    simp_rw [hshift]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => by unfold degR01; rw [← Finset.mul_sum]
  have hAdj_R1_2 :
      (∑ g₁ : G, ∑ b : Idx, ∑ a : Idx, indR x true g₁ b * indL x false ((α a)⁻¹ * g₁) a) =
      ∑ v : G, degL10 α x v * degR10 x v := by
    refine Finset.sum_congr rfl fun v _ => by
      unfold degL10 degR10; rw [mul_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
  have hAdj_R1_3 :
      (∑ g₁ : G, ∑ b : Idx, ∑ a : Idx, indR x true g₁ b * indL x true (((α a)⁻¹ * g₁) * α b) a) =
      ∑ v : G, degL11 α x v * degR11 α x v := by
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hshift : ∀ b : Idx,
        (∑ g₁ : G, indR x true g₁ b * ∑ a : Idx, indL x true (((α a)⁻¹ * g₁) * α b) a) =
        ∑ v : G, degL11 α x v * indR x true (v * (α b)⁻¹) b := by
      intro b
      rw [← Equiv.sum_comp (Equiv.mulRight (α b)⁻¹)]
      refine Finset.sum_congr rfl fun v _ => ?_
      change indR x true (v * (α b)⁻¹) b *
        ∑ a : Idx, indL x true (((α a)⁻¹ * (v * (α b)⁻¹)) * α b) a = _
      have hassoc : ∀ a : Idx, ((α a)⁻¹ * (v * (α b)⁻¹)) * α b = (α a)⁻¹ * v := by
        intro a; rw [mul_assoc, inv_mul_cancel_right]
      simp_rw [hassoc]; rw [mul_comm]; rfl
    simp_rw [hshift]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => by unfold degR11; rw [← Finset.mul_sum]
  have hL0_lhs : (∑ g : G, ∑ a : Idx, d₁ * indL x false g a) = d₁ * ∑ g : G, ∑ a : Idx, indL x false g a := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by rw [Finset.mul_sum]
  have hL1_lhs : (∑ g : G, ∑ a : Idx, d₁ * indL x true g a) = d₁ * ∑ g : G, ∑ a : Idx, indL x true g a := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by rw [Finset.mul_sum]
  have hR0_lhs : (∑ g : G, ∑ b : Idx, d₁ * indR x false g b) = d₁ * ∑ g : G, ∑ b : Idx, indR x false g b := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by rw [Finset.mul_sum]
  have hR1_lhs : (∑ g : G, ∑ b : Idx, d₁ * indR x true g b) = d₁ * ∑ g : G, ∑ b : Idx, indR x true g b := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by rw [Finset.mul_sum]
  simp only [Finset.sum_add_distrib] at hsumL0 hsumL1 hsumR0 hsumR1
  rw [hL0_lhs, hF0, hAdj_L0_2, hAdj_L0_3] at hsumL0
  rw [hL1_lhs, hF1, hM1_L, hAdj_L1_2, hAdj_L1_3] at hsumL1
  rw [hR0_lhs, hF2, hM1_R0, hAdj_R0_2, hAdj_R0_3] at hsumR0
  rw [hR1_lhs, hF3, hM1_R, hAdj_R1_2, hAdj_R1_3] at hsumR1
  have hd1_E :
      d₁ * (∑ g : G, ∑ a : Idx, indL x false g a) +
      d₁ * (∑ g : G, ∑ a : Idx, indL x true g a) +
      d₁ * (∑ g : G, ∑ b : Idx, indR x false g b) +
      d₁ * (∑ g : G, ∑ b : Idx, indR x true g b) = d₁ * (edgeBlockWt x : ℝ) := by
    rw [← sum_ind_eq_edgeBlockWt x]; ring
  dsimp only [y] at hsumL0 hsumL1 hsumR0 hsumR1
  have hSadj_exp : SAdj α x =
      2 * ((∑ g : G, degL00 x g * degR00 x g) + (∑ g : G, degL10 α x g * degR10 x g) +
           (∑ g : G, degL01 x g * degR01 α x g) + (∑ g : G, degL11 α x g * degR11 α x g)) := by
    unfold SAdj; simp only [Finset.sum_add_distrib]
  rw [hSadj_exp]
  unfold M1Quad
  linarith

private lemma sum_sub_eq_single_diff {G : Type*} [Fintype G] [DecidableEq G]
    (f₁ f₂ : G → ℝ) (g₀ : G) (h : ∀ g, g ≠ g₀ → f₂ g = f₁ g) :
    (∑ g : G, f₂ g) - (∑ g : G, f₁ g) = f₂ g₀ - f₁ g₀ := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single g₀]
  · intro g _ hne; rw [h g hne, sub_self]
  · intro habs; exact False.elim (habs (Finset.mem_univ g₀))

private lemma matEntryWt_le_three_sum {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (M : Matrix Idx Idx (ZMod 3)) (I₀ I₁ I₂ : Idx → Idx → ℝ)
    (h0 : ∀ a b, 0 ≤ I₀ a b) (h1 : ∀ a b, 0 ≤ I₁ a b) (h2 : ∀ a b, 0 ≤ I₂ a b)
    (hcov : ∀ a b, M a b ≠ 0 → I₀ a b = 1 ∨ I₁ a b = 1 ∨ I₂ a b = 1) :
    (matEntryWt M : ℝ) ≤
      (∑ a : Idx, ∑ b : Idx, I₀ a b) +
      (∑ a : Idx, ∑ b : Idx, I₁ a b) +
      (∑ a : Idx, ∑ b : Idx, I₂ a b) := by
  unfold matEntryWt
  rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hm : M a b = 0
  · have hif : ((if M a b ≠ 0 then (1 : ℕ) else 0 : ℕ) : ℝ) = 0 := by simp [hm]
    rw [hif]; linarith [h0 a b, h1 a b, h2 a b]
  · have hif : ((if M a b ≠ 0 then (1 : ℕ) else 0 : ℕ) : ℝ) = 1 := by simp [hm]
    rw [hif]
    rcases hcov a b hm with h | h | h <;> linarith [h0 a b, h1 a b, h2 a b]

/-- DHLV Claim 3.7 weighted by vertex degrees and summed over all 4 vertex parts. -/
theorem claim37_weighted_sum_le {G Idx : Type} [Group G] [Fintype G] [DecidableEq G]
    [Fintype Idx] [DecidableEq Idx] {m_a m_b : ℕ}
    (P : TernaryInnerCodePair Idx m_a m_b) (α : Idx → G)
    (x : EdgeSite G Idx m_a m_b → ZMod 3)
    (hmin : IsCosetMinimalD0 P.H_A P.H_B α x) :
    let Δ : ℝ := (Fintype.card Idx : ℝ)
    let d₂ : ℝ := innerRelRob * Δ
    d₂ * ((deg00 x ⬝ᵥ deg00 x) + (deg10 α x ⬝ᵥ deg10 α x) +
          (deg01 α x ⬝ᵥ deg01 α x) + (deg11 α x ⬝ᵥ deg11 α x)) ≤
      8 * Δ * (faceWt (d1Map P.H_A P.H_B α x) : ℝ) + M0Quad α x := by
  intro Δ d₂
  let y := d1Map P.H_A P.H_B α x
  have horthoA : P.H_A_perp * P.H_A.transpose = 0 := by
    have h := congrArg Matrix.transpose P.dual_A
    simpa [Matrix.transpose_mul] using h
  have horthoB : P.H_B_perp * P.H_B.transpose = 0 := by
    have h := congrArg Matrix.transpose P.dual_B
    simpa [Matrix.transpose_mul] using h
  have hcard_filter_eq_sum : ∀ (p : Idx → Prop) [DecidablePred p],
      ((Finset.univ.filter p).card : ℝ) = ∑ i : Idx, if p i then (1 : ℝ) else 0 := by
    intro p _
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  -- 1) Vertex `(false, false, v)`
  have hv00 : ∀ v : G,
      d₂ * deg00 x v ≤
        (∑ a : Idx, ∑ b : Idx, indF y v a b) +
        (∑ b : Idx, deg01 α x (v * α b)) +
        (∑ a : Idx, deg10 α x (α a * v)) := by
    intro v
    let UB : Matrix (Fin m_a) Idx (ZMod 3) := Matrix.of fun ia b => x (Sum.inr (false, v, b, ia))
    let UA : Matrix Idx (Fin m_b) (ZMod 3) := Matrix.of fun a jb => x (Sum.inl (false, v, a, jb))
    obtain ⟨e₀, he₀⟩ := exists_cochain_agreement_correction P.H_A P.H_B P.H_A_perp P.H_B_perp
      P.h_dim P.surj_H_A P.surj_H_B P.surj_H_A_perp P.surj_H_B_perp horthoA horthoB P.rob_dual
      UB (-UA)
    let u : VertexCheck G m_a m_b → ZMod 3 := fun q =>
      if q.1 = false ∧ q.2.1 = false ∧ q.2.2.1 = v then - e₀ q.2.2.2.1 q.2.2.2.2 else 0
    let x' := x + d0Map P.H_A P.H_B α u
    have hle_wt : (0 : ℝ) ≤ (edgeBlockWt x' : ℝ) - (edgeBlockWt x : ℝ) := by
      have hm : (edgeBlockWt x : ℝ) ≤ (edgeBlockWt x' : ℝ) := by exact_mod_cast hmin u
      linarith
    rw [← sum_ind_eq_edgeBlockWt x', ← sum_ind_eq_edgeBlockWt x] at hle_wt
    have hL_true : (∑ g : G, ∑ a : Idx, indL x' true g a) = ∑ g : G, ∑ a : Idx, indL x true g a := by
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => ?_
      have hfun : (fun jb => x' (Sum.inl (true, g, a, jb))) = (fun jb => x (Sum.inl (true, g, a, jb))) := by
        ext jb; change x _ + ∑ ia, P.H_A ia a * (u (true, true, _, ia, jb) - u (false, true, _, ia, jb)) = _
        simp [u]
      unfold indL; rw [hfun]
    have hR_true : (∑ g : G, ∑ b : Idx, indR x' true g b) = ∑ g : G, ∑ b : Idx, indR x true g b := by
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun b _ => ?_
      have hfun : (fun ia => x' (Sum.inr (true, g, b, ia))) = (fun ia => x (Sum.inr (true, g, b, ia))) := by
        ext ia; change x _ + ∑ jb, P.H_B jb b * (u (true, true, _, ia, jb) - u (true, false, _, ia, jb)) = _
        simp [u]
      unfold indR; rw [hfun]
    have hL_false : (∑ g : G, ∑ a : Idx, indL x' false g a) - (∑ g : G, ∑ a : Idx, indL x false g a) =
        (∑ a : Idx, indL x' false v a) - degL00 x v := by
      refine sum_sub_eq_single_diff _ _ v fun g hne => ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      have hfun : (fun jb => x' (Sum.inl (false, g, a, jb))) = (fun jb => x (Sum.inl (false, g, a, jb))) := by
        ext jb; change x _ + ∑ ia, P.H_A ia a * (u (true, false, _, ia, jb) - u (false, false, g, ia, jb)) = _
        simp [u, hne]
      unfold indL; rw [hfun]
    have hR_false : (∑ g : G, ∑ b : Idx, indR x' false g b) - (∑ g : G, ∑ b : Idx, indR x false g b) =
        (∑ b : Idx, indR x' false v b) - degR00 x v := by
      refine sum_sub_eq_single_diff _ _ v fun g hne => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      have hfun : (fun ia => x' (Sum.inr (false, g, b, ia))) = (fun ia => x (Sum.inr (false, g, b, ia))) := by
        ext ia; change x _ + ∑ jb, P.H_B jb b * (u (false, true, _, ia, jb) - u (false, false, g, ia, jb)) = _
        simp [u, hne]
      unfold indR; rw [hfun]
    have hdeg_le : deg00 x v ≤ (∑ b : Idx, indR x' false v b) + (∑ a : Idx, indL x' false v a) := by
      unfold deg00; linarith
    have hmatch_B : ((Finset.univ.filter fun b : Idx =>
        (fun ia : Fin m_a => (UB + e₀ * P.H_B) ia b) ≠ 0).card : ℝ) = ∑ b : Idx, indR x' false v b := by
      rw [hcard_filter_eq_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hfun : (fun ia : Fin m_a => (UB + e₀ * P.H_B) ia b) = (fun ia => x' (Sum.inr (false, v, b, ia))) := by
        ext ia
        have hu1 : ∀ jb, u (false, true, v * α b, ia, jb) = 0 := fun _ => by simp [u]
        have hu2 : ∀ jb, u (false, false, v, ia, jb) = - e₀ ia jb := fun _ => by simp [u]
        change x (Sum.inr (false, v, b, ia)) + (∑ jb, e₀ ia jb * P.H_B jb b) =
          x (Sum.inr (false, v, b, ia)) + ∑ jb, P.H_B jb b * (u (false, true, v * α b, ia, jb) - u (false, false, v, ia, jb))
        simp_rw [hu1, hu2, zero_sub, neg_neg]
        congr 1; refine Finset.sum_congr rfl fun jb _ => mul_comm _ _
      unfold indR; rw [hfun]
    have hmatch_A : ((Finset.univ.filter fun a : Idx =>
        (fun jb : Fin m_b => (-UA - P.H_A.transpose * e₀) a jb) ≠ 0).card : ℝ) = ∑ a : Idx, indL x' false v a := by
      rw [hcard_filter_eq_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hfun : (fun jb : Fin m_b => (-UA - P.H_A.transpose * e₀) a jb) =
          -(fun jb => x' (Sum.inl (false, v, a, jb))) := by
        ext jb
        have hu1 : ∀ ia, u (true, false, α a * v, ia, jb) = 0 := fun _ => by simp [u]
        have hu2 : ∀ ia, u (false, false, v, ia, jb) = - e₀ ia jb := fun _ => by simp [u]
        change - x (Sum.inl (false, v, a, jb)) - (∑ ia, P.H_A ia a * e₀ ia jb) =
          - (x (Sum.inl (false, v, a, jb)) + ∑ ia, P.H_A ia a * (u (true, false, α a * v, ia, jb) - u (false, false, v, ia, jb)))
        simp_rw [hu1, hu2, zero_sub, neg_neg]
        ring
      have hiff : ((fun jb => (-UA - P.H_A.transpose * e₀) a jb) ≠ 0) ↔
          ((fun jb => x' (Sum.inl (false, v, a, jb))) ≠ 0) := by
        rw [hfun, neg_ne_zero]
      unfold indL; exact if_congr hiff rfl rfl
    rw [hmatch_B, hmatch_A] at he₀
    have hd₂_pos : 0 ≤ d₂ := by dsimp only [d₂, Δ]; exact mul_nonneg (le_of_lt innerRelRob_pos) (by positivity)
    have hstep1 : d₂ * deg00 x v ≤ (matEntryWt (P.H_A.transpose * UB + (-UA) * P.H_B) : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hdeg_le hd₂_pos) he₀
    refine le_trans hstep1 ?_
    have hmat : (matEntryWt (P.H_A.transpose * UB + (-UA) * P.H_B) : ℝ) ≤
        (∑ a : Idx, ∑ b : Idx, indF y v a b) +
        (∑ a : Idx, ∑ b : Idx, indL x true (v * α b) a) +
        (∑ a : Idx, ∑ b : Idx, indR x true (α a * v) b) := by
      refine matEntryWt_le_three_sum _ _ _ _
        (fun a b => indF_nonneg y v a b) (fun a b => indL_nonneg x true _ a) (fun a b => indR_nonneg x true _ b) ?_
      intro a b hne
      by_contra hnone
      push Not at hnone
      obtain ⟨h0, h1, h2⟩ := hnone
      have hy0 : y (v, a, b) = 0 := by by_contra hyne; exact h0 (by unfold indF; simp [hyne])
      have hs1 : (∑ jb, P.H_B jb b * x (Sum.inl (true, v * α b, a, jb))) = 0 := by
        by_contra h; exact h1 (indL_eq_one_of_sum_ne x true (v * α b) a _ h)
      have hs2 : (∑ ia, P.H_A ia a * x (Sum.inr (true, α a * v, b, ia))) = 0 := by
        by_contra h; exact h2 (indR_eq_one_of_sum_ne x true (α a * v) b _ h)
      have hd1 : y (v, a, b) =
          (- (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (false, v, a, jb)))) +
          (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (true, v * α b, a, jb))) +
          (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (false, v, b, ia))) -
          (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (true, α a * v, b, ia))) := rfl
      rw [hy0, hs1, hs2] at hd1
      have hentry : (P.H_A.transpose * UB + (-UA) * P.H_B) a b =
          (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (false, v, b, ia))) -
          (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (false, v, a, jb))) := by
        change (∑ ia, P.H_A ia a * UB ia b) + (∑ jb, (- UA a jb) * P.H_B jb b) = _
        simp only [UB, UA, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib]
        rw [sub_eq_add_neg]
        congr 2; refine Finset.sum_congr rfl fun jb _ => mul_comm _ _
      apply hne; rw [hentry]; linear_combination -hd1
    refine le_trans hmat ?_
    have hop1 : (∑ a : Idx, ∑ b : Idx, indL x true (v * α b) a) ≤ ∑ b : Idx, deg01 α x (v * α b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun b _ => ?_
      unfold deg01 degL01
      have h0 : 0 ≤ degR01 α x (v * α b) := Finset.sum_nonneg fun b' _ => indR_nonneg x false _ b'
      linarith
    have hop2 : (∑ a : Idx, ∑ b : Idx, indR x true (α a * v) b) ≤ ∑ a : Idx, deg10 α x (α a * v) := by
      refine Finset.sum_le_sum fun a _ => ?_
      unfold deg10 degR10
      have h0 : 0 ≤ degL10 α x (α a * v) := Finset.sum_nonneg fun a' _ => indL_nonneg x false _ a'
      linarith
    linarith
  -- 2) Vertex `(true, false, v)`
  have hv10 : ∀ v : G,
      d₂ * deg10 α x v ≤
        (∑ a : Idx, ∑ b : Idx, indF y ((α a)⁻¹ * v) a b) +
        (∑ b : Idx, deg11 α x (v * α b)) +
        (∑ a : Idx, deg00 x ((α a)⁻¹ * v)) := by
    intro v
    let UB : Matrix (Fin m_a) Idx (ZMod 3) := Matrix.of fun ia b => x (Sum.inr (true, v, b, ia))
    let UA : Matrix Idx (Fin m_b) (ZMod 3) := Matrix.of fun a jb => x (Sum.inl (false, (α a)⁻¹ * v, a, jb))
    obtain ⟨e₀, he₀⟩ := exists_cochain_agreement_correction P.H_A P.H_B P.H_A_perp P.H_B_perp
      P.h_dim P.surj_H_A P.surj_H_B P.surj_H_A_perp P.surj_H_B_perp horthoA horthoB P.rob_dual
      (-UB) (-UA)
    let u : VertexCheck G m_a m_b → ZMod 3 := fun q =>
      if q.1 = true ∧ q.2.1 = false ∧ q.2.2.1 = v then e₀ q.2.2.2.1 q.2.2.2.2 else 0
    let x' := x + d0Map P.H_A P.H_B α u
    have hle_wt : (0 : ℝ) ≤ (edgeBlockWt x' : ℝ) - (edgeBlockWt x : ℝ) := by
      have hm : (edgeBlockWt x : ℝ) ≤ (edgeBlockWt x' : ℝ) := by exact_mod_cast hmin u
      linarith
    rw [← sum_ind_eq_edgeBlockWt x', ← sum_ind_eq_edgeBlockWt x] at hle_wt
    have hL_true : (∑ g : G, ∑ a : Idx, indL x' true g a) = ∑ g : G, ∑ a : Idx, indL x true g a := by
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => ?_
      have hfun : (fun jb => x' (Sum.inl (true, g, a, jb))) = (fun jb => x (Sum.inl (true, g, a, jb))) := by
        ext jb; change x _ + ∑ ia, P.H_A ia a * (u (true, true, _, ia, jb) - u (false, true, _, ia, jb)) = _
        simp [u]
      unfold indL; rw [hfun]
    have hR_false : (∑ g : G, ∑ b : Idx, indR x' false g b) = ∑ g : G, ∑ b : Idx, indR x false g b := by
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun b _ => ?_
      have hfun : (fun ia => x' (Sum.inr (false, g, b, ia))) = (fun ia => x (Sum.inr (false, g, b, ia))) := by
        ext ia; change x _ + ∑ jb, P.H_B jb b * (u (false, true, _, ia, jb) - u (false, false, _, ia, jb)) = _
        simp [u]
      unfold indR; rw [hfun]
    have hL_false : (∑ g : G, ∑ a : Idx, indL x' false g a) - (∑ g : G, ∑ a : Idx, indL x false g a) =
        (∑ a : Idx, indL x' false ((α a)⁻¹ * v) a) - degL10 α x v := by
      rw [Finset.sum_comm (f := fun g a => indL x' false g a),
          Finset.sum_comm (f := fun g a => indL x false g a), ← Finset.sum_sub_distrib]
      unfold degL10
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine sum_sub_eq_single_diff _ _ ((α a)⁻¹ * v) fun g hne => ?_
      have hne' : α a * g ≠ v := by
        intro heq; apply hne; rw [← heq, inv_mul_cancel_left]
      have hfun : (fun jb => x' (Sum.inl (false, g, a, jb))) = (fun jb => x (Sum.inl (false, g, a, jb))) := by
        ext jb; change x _ + ∑ ia, P.H_A ia a * (u (true, false, α a * g, ia, jb) - u (false, false, g, ia, jb)) = _
        simp [u, hne']
      unfold indL; rw [hfun]
    have hR_true : (∑ g : G, ∑ b : Idx, indR x' true g b) - (∑ g : G, ∑ b : Idx, indR x true g b) =
        (∑ b : Idx, indR x' true v b) - degR10 x v := by
      refine sum_sub_eq_single_diff _ _ v fun g hne => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      have hfun : (fun ia => x' (Sum.inr (true, g, b, ia))) = (fun ia => x (Sum.inr (true, g, b, ia))) := by
        ext ia; change x _ + ∑ jb, P.H_B jb b * (u (true, true, _, ia, jb) - u (true, false, g, ia, jb)) = _
        simp [u, hne]
      unfold indR; rw [hfun]
    have hdeg_le : deg10 α x v ≤
        (∑ b : Idx, indR x' true v b) + (∑ a : Idx, indL x' false ((α a)⁻¹ * v) a) := by
      unfold deg10; linarith
    have hmatch_B : ((Finset.univ.filter fun b : Idx =>
        (fun ia : Fin m_a => (-UB + e₀ * P.H_B) ia b) ≠ 0).card : ℝ) = ∑ b : Idx, indR x' true v b := by
      rw [hcard_filter_eq_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hfun : (fun ia : Fin m_a => (-UB + e₀ * P.H_B) ia b) = -(fun ia => x' (Sum.inr (true, v, b, ia))) := by
        ext ia
        have hu1 : ∀ jb, u (true, true, v * α b, ia, jb) = 0 := fun _ => by simp [u]
        have hu2 : ∀ jb, u (true, false, v, ia, jb) = e₀ ia jb := fun _ => by simp [u]
        change - x (Sum.inr (true, v, b, ia)) + (∑ jb, e₀ ia jb * P.H_B jb b) =
          - (x (Sum.inr (true, v, b, ia)) + ∑ jb, P.H_B jb b * (u (true, true, v * α b, ia, jb) - u (true, false, v, ia, jb)))
        simp_rw [hu1, hu2, zero_sub, mul_neg, Finset.sum_neg_distrib]
        have hsum_eq : (∑ jb, e₀ ia jb * P.H_B jb b) = ∑ jb, P.H_B jb b * e₀ ia jb :=
          Finset.sum_congr rfl fun jb _ => mul_comm _ _
        rw [hsum_eq]; ring
      have hiff : ((fun ia => (-UB + e₀ * P.H_B) ia b) ≠ 0) ↔ ((fun ia => x' (Sum.inr (true, v, b, ia))) ≠ 0) := by
        rw [hfun, neg_ne_zero]
      unfold indR; exact if_congr hiff rfl rfl
    have hmatch_A : ((Finset.univ.filter fun a : Idx =>
        (fun jb : Fin m_b => (-UA - P.H_A.transpose * e₀) a jb) ≠ 0).card : ℝ) =
        ∑ a : Idx, indL x' false ((α a)⁻¹ * v) a := by
      rw [hcard_filter_eq_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hfun : (fun jb : Fin m_b => (-UA - P.H_A.transpose * e₀) a jb) =
          -(fun jb => x' (Sum.inl (false, (α a)⁻¹ * v, a, jb))) := by
        ext jb
        have hu1 : ∀ ia, u (true, false, v, ia, jb) = e₀ ia jb := fun _ => by simp [u]
        have hu2 : ∀ ia, u (false, false, (α a)⁻¹ * v, ia, jb) = 0 := fun _ => by simp [u]
        change - x (Sum.inl (false, (α a)⁻¹ * v, a, jb)) - (∑ ia, P.H_A ia a * e₀ ia jb) =
          - (x (Sum.inl (false, (α a)⁻¹ * v, a, jb)) +
             ∑ ia, P.H_A ia a * (u (true, false, α a * ((α a)⁻¹ * v), ia, jb) - u (false, false, (α a)⁻¹ * v, ia, jb)))
        rw [mul_inv_cancel_left]
        simp_rw [hu1, hu2, sub_zero]
        ring
      have hiff : ((fun jb => (-UA - P.H_A.transpose * e₀) a jb) ≠ 0) ↔
          ((fun jb => x' (Sum.inl (false, (α a)⁻¹ * v, a, jb))) ≠ 0) := by
        rw [hfun, neg_ne_zero]
      unfold indL; exact if_congr hiff rfl rfl
    rw [hmatch_B, hmatch_A] at he₀
    have hd₂_pos : 0 ≤ d₂ := by dsimp only [d₂, Δ]; exact mul_nonneg (le_of_lt innerRelRob_pos) (by positivity)
    have hstep1 : d₂ * deg10 α x v ≤ (matEntryWt (P.H_A.transpose * (-UB) + (-UA) * P.H_B) : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hdeg_le hd₂_pos) he₀
    refine le_trans hstep1 ?_
    have hmat : (matEntryWt (P.H_A.transpose * (-UB) + (-UA) * P.H_B) : ℝ) ≤
        (∑ a : Idx, ∑ b : Idx, indF y ((α a)⁻¹ * v) a b) +
        (∑ a : Idx, ∑ b : Idx, indL x true (((α a)⁻¹ * v) * α b) a) +
        (∑ a : Idx, ∑ b : Idx, indR x false ((α a)⁻¹ * v) b) := by
      refine matEntryWt_le_three_sum _ _ _ _
        (fun a b => indF_nonneg y _ a b) (fun a b => indL_nonneg x true _ a) (fun a b => indR_nonneg x false _ b) ?_
      intro a b hne
      by_contra hnone; push Not at hnone; obtain ⟨h0, h1, h2⟩ := hnone
      have hy0 : y ((α a)⁻¹ * v, a, b) = 0 := by by_contra hyne; exact h0 (by unfold indF; simp [hyne])
      have hs1 : (∑ jb, P.H_B jb b * x (Sum.inl (true, ((α a)⁻¹ * v) * α b, a, jb))) = 0 := by
        by_contra h; exact h1 (indL_eq_one_of_sum_ne x true (((α a)⁻¹ * v) * α b) a _ h)
      have hs2 : (∑ ia, P.H_A ia a * x (Sum.inr (false, (α a)⁻¹ * v, b, ia))) = 0 := by
        by_contra h; exact h2 (indR_eq_one_of_sum_ne x false ((α a)⁻¹ * v) b _ h)
      have hd1 : y ((α a)⁻¹ * v, a, b) =
          (- (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (false, (α a)⁻¹ * v, a, jb)))) +
          (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (true, ((α a)⁻¹ * v) * α b, a, jb))) +
          (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (false, (α a)⁻¹ * v, b, ia))) -
          (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (true, α a * ((α a)⁻¹ * v), b, ia))) := rfl
      rw [mul_inv_cancel_left, hy0, hs1, hs2] at hd1
      have hentry : (P.H_A.transpose * (-UB) + (-UA) * P.H_B) a b =
          - (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (true, v, b, ia))) -
          (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (false, (α a)⁻¹ * v, a, jb))) := by
        change (∑ ia, P.H_A ia a * (- UB ia b)) + (∑ jb, (- UA a jb) * P.H_B jb b) = _
        simp only [UB, UA, Matrix.of_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]
        have hcomm : (∑ jb, x (Sum.inl (false, (α a)⁻¹ * v, a, jb)) * P.H_B jb b) =
            ∑ jb, P.H_B jb b * x (Sum.inl (false, (α a)⁻¹ * v, a, jb)) :=
          Finset.sum_congr rfl fun jb _ => mul_comm _ _
        rw [hcomm]; ring
      apply hne; rw [hentry]; linear_combination -hd1
    refine le_trans hmat ?_
    have hop1 : (∑ a : Idx, ∑ b : Idx, indL x true (((α a)⁻¹ * v) * α b) a) ≤ ∑ b : Idx, deg11 α x (v * α b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun b _ => ?_
      have hassoc : (∑ a : Idx, indL x true (((α a)⁻¹ * v) * α b) a) = degL11 α x (v * α b) := by
        unfold degL11; refine Finset.sum_congr rfl fun a _ => by rw [mul_assoc]
      rw [hassoc]; unfold deg11
      have h0 : 0 ≤ degR11 α x (v * α b) := Finset.sum_nonneg fun b' _ => indR_nonneg x true _ b'
      linarith
    have hop2 : (∑ a : Idx, ∑ b : Idx, indR x false ((α a)⁻¹ * v) b) ≤ ∑ a : Idx, deg00 x ((α a)⁻¹ * v) := by
      refine Finset.sum_le_sum fun a _ => ?_
      unfold deg00 degR00
      have h0 : 0 ≤ degL00 x ((α a)⁻¹ * v) := Finset.sum_nonneg fun a' _ => indL_nonneg x false _ a'
      linarith
    linarith
  -- 3) Vertex `(false, true, v)`
  have hv01 : ∀ v : G,
      d₂ * deg01 α x v ≤
        (∑ a : Idx, ∑ b : Idx, indF y (v * (α b)⁻¹) a b) +
        (∑ b : Idx, deg00 x (v * (α b)⁻¹)) +
        (∑ a : Idx, deg11 α x (α a * v)) := by
    intro v
    let UB : Matrix (Fin m_a) Idx (ZMod 3) := Matrix.of fun ia b => x (Sum.inr (false, v * (α b)⁻¹, b, ia))
    let UA : Matrix Idx (Fin m_b) (ZMod 3) := Matrix.of fun a jb => x (Sum.inl (true, v, a, jb))
    obtain ⟨e₀, he₀⟩ := exists_cochain_agreement_correction P.H_A P.H_B P.H_A_perp P.H_B_perp
      P.h_dim P.surj_H_A P.surj_H_B P.surj_H_A_perp P.surj_H_B_perp horthoA horthoB P.rob_dual
      UB UA
    let u : VertexCheck G m_a m_b → ZMod 3 := fun q =>
      if q.1 = false ∧ q.2.1 = true ∧ q.2.2.1 = v then e₀ q.2.2.2.1 q.2.2.2.2 else 0
    let x' := x + d0Map P.H_A P.H_B α u
    have hle_wt : (0 : ℝ) ≤ (edgeBlockWt x' : ℝ) - (edgeBlockWt x : ℝ) := by
      have hm : (edgeBlockWt x : ℝ) ≤ (edgeBlockWt x' : ℝ) := by exact_mod_cast hmin u
      linarith
    rw [← sum_ind_eq_edgeBlockWt x', ← sum_ind_eq_edgeBlockWt x] at hle_wt
    have hL_false : (∑ g : G, ∑ a : Idx, indL x' false g a) = ∑ g : G, ∑ a : Idx, indL x false g a := by
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => ?_
      have hfun : (fun jb => x' (Sum.inl (false, g, a, jb))) = (fun jb => x (Sum.inl (false, g, a, jb))) := by
        ext jb; change x _ + ∑ ia, P.H_A ia a * (u (true, false, _, ia, jb) - u (false, false, _, ia, jb)) = _
        simp [u]
      unfold indL; rw [hfun]
    have hR_true : (∑ g : G, ∑ b : Idx, indR x' true g b) = ∑ g : G, ∑ b : Idx, indR x true g b := by
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun b _ => ?_
      have hfun : (fun ia => x' (Sum.inr (true, g, b, ia))) = (fun ia => x (Sum.inr (true, g, b, ia))) := by
        ext ia; change x _ + ∑ jb, P.H_B jb b * (u (true, true, _, ia, jb) - u (true, false, _, ia, jb)) = _
        simp [u]
      unfold indR; rw [hfun]
    have hL_true : (∑ g : G, ∑ a : Idx, indL x' true g a) - (∑ g : G, ∑ a : Idx, indL x true g a) =
        (∑ a : Idx, indL x' true v a) - degL01 x v := by
      refine sum_sub_eq_single_diff _ _ v fun g hne => ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      have hfun : (fun jb => x' (Sum.inl (true, g, a, jb))) = (fun jb => x (Sum.inl (true, g, a, jb))) := by
        ext jb; change x _ + ∑ ia, P.H_A ia a * (u (true, true, _, ia, jb) - u (false, true, g, ia, jb)) = _
        simp [u, hne]
      unfold indL; rw [hfun]
    have hR_false : (∑ g : G, ∑ b : Idx, indR x' false g b) - (∑ g : G, ∑ b : Idx, indR x false g b) =
        (∑ b : Idx, indR x' false (v * (α b)⁻¹) b) - degR01 α x v := by
      rw [Finset.sum_comm (f := fun g b => indR x' false g b),
          Finset.sum_comm (f := fun g b => indR x false g b), ← Finset.sum_sub_distrib]
      unfold degR01
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine sum_sub_eq_single_diff _ _ (v * (α b)⁻¹) fun g hne => ?_
      have hne' : g * α b ≠ v := by
        intro heq; apply hne; rw [← heq, mul_inv_cancel_right]
      have hfun : (fun ia => x' (Sum.inr (false, g, b, ia))) = (fun ia => x (Sum.inr (false, g, b, ia))) := by
        ext ia; change x _ + ∑ jb, P.H_B jb b * (u (false, true, g * α b, ia, jb) - u (false, false, g, ia, jb)) = _
        simp [u, hne']
      unfold indR; rw [hfun]
    have hdeg_le : deg01 α x v ≤
        (∑ b : Idx, indR x' false (v * (α b)⁻¹) b) + (∑ a : Idx, indL x' true v a) := by
      unfold deg01; linarith
    have hmatch_B : ((Finset.univ.filter fun b : Idx =>
        (fun ia : Fin m_a => (UB + e₀ * P.H_B) ia b) ≠ 0).card : ℝ) =
        ∑ b : Idx, indR x' false (v * (α b)⁻¹) b := by
      rw [hcard_filter_eq_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hfun : (fun ia : Fin m_a => (UB + e₀ * P.H_B) ia b) =
          (fun ia => x' (Sum.inr (false, v * (α b)⁻¹, b, ia))) := by
        ext ia
        have hu1 : ∀ jb, u (false, true, v, ia, jb) = e₀ ia jb := fun _ => by simp [u]
        have hu2 : ∀ jb, u (false, false, v * (α b)⁻¹, ia, jb) = 0 := fun _ => by simp [u]
        change x (Sum.inr (false, v * (α b)⁻¹, b, ia)) + (∑ jb, e₀ ia jb * P.H_B jb b) =
          x (Sum.inr (false, v * (α b)⁻¹, b, ia)) +
          ∑ jb, P.H_B jb b * (u (false, true, v * (α b)⁻¹ * α b, ia, jb) - u (false, false, v * (α b)⁻¹, ia, jb))
        rw [inv_mul_cancel_right]
        simp_rw [hu1, hu2, sub_zero]
        congr 1; refine Finset.sum_congr rfl fun jb _ => mul_comm _ _
      unfold indR; rw [hfun]
    have hmatch_A : ((Finset.univ.filter fun a : Idx =>
        (fun jb : Fin m_b => (UA - P.H_A.transpose * e₀) a jb) ≠ 0).card : ℝ) =
        ∑ a : Idx, indL x' true v a := by
      rw [hcard_filter_eq_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hfun : (fun jb : Fin m_b => (UA - P.H_A.transpose * e₀) a jb) =
          (fun jb => x' (Sum.inl (true, v, a, jb))) := by
        ext jb
        have hu1 : ∀ ia, u (true, true, α a * v, ia, jb) = 0 := fun _ => by simp [u]
        have hu2 : ∀ ia, u (false, true, v, ia, jb) = e₀ ia jb := fun _ => by simp [u]
        change x (Sum.inl (true, v, a, jb)) - (∑ ia, P.H_A ia a * e₀ ia jb) =
          x (Sum.inl (true, v, a, jb)) + ∑ ia, P.H_A ia a * (u (true, true, α a * v, ia, jb) - u (false, true, v, ia, jb))
        simp_rw [hu1, hu2, zero_sub, mul_neg, Finset.sum_neg_distrib]
        ring
      unfold indL; rw [hfun]
    rw [hmatch_B, hmatch_A] at he₀
    have hd₂_pos : 0 ≤ d₂ := by dsimp only [d₂, Δ]; exact mul_nonneg (le_of_lt innerRelRob_pos) (by positivity)
    have hstep1 : d₂ * deg01 α x v ≤ (matEntryWt (P.H_A.transpose * UB + UA * P.H_B) : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hdeg_le hd₂_pos) he₀
    refine le_trans hstep1 ?_
    have hmat : (matEntryWt (P.H_A.transpose * UB + UA * P.H_B) : ℝ) ≤
        (∑ a : Idx, ∑ b : Idx, indF y (v * (α b)⁻¹) a b) +
        (∑ a : Idx, ∑ b : Idx, indL x false (v * (α b)⁻¹) a) +
        (∑ a : Idx, ∑ b : Idx, indR x true (α a * (v * (α b)⁻¹)) b) := by
      refine matEntryWt_le_three_sum _ _ _ _
        (fun a b => indF_nonneg y _ a b) (fun a b => indL_nonneg x false _ a) (fun a b => indR_nonneg x true _ b) ?_
      intro a b hne
      by_contra hnone; push Not at hnone; obtain ⟨h0, h1, h2⟩ := hnone
      have hy0 : y (v * (α b)⁻¹, a, b) = 0 := by by_contra hyne; exact h0 (by unfold indF; simp [hyne])
      have hs1 : (∑ jb, P.H_B jb b * x (Sum.inl (false, v * (α b)⁻¹, a, jb))) = 0 := by
        by_contra h; exact h1 (indL_eq_one_of_sum_ne x false (v * (α b)⁻¹) a _ h)
      have hs2 : (∑ ia, P.H_A ia a * x (Sum.inr (true, α a * (v * (α b)⁻¹), b, ia))) = 0 := by
        by_contra h; exact h2 (indR_eq_one_of_sum_ne x true (α a * (v * (α b)⁻¹)) b _ h)
      have hd1 : y (v * (α b)⁻¹, a, b) =
          (- (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (false, v * (α b)⁻¹, a, jb)))) +
          (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (true, v * (α b)⁻¹ * α b, a, jb))) +
          (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (false, v * (α b)⁻¹, b, ia))) -
          (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (true, α a * (v * (α b)⁻¹), b, ia))) := rfl
      rw [inv_mul_cancel_right, hy0, hs1, hs2] at hd1
      have hentry : (P.H_A.transpose * UB + UA * P.H_B) a b =
          (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (false, v * (α b)⁻¹, b, ia))) +
          (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (true, v, a, jb))) := by
        change (∑ ia, P.H_A ia a * UB ia b) + (∑ jb, UA a jb * P.H_B jb b) = _
        simp only [UB, UA, Matrix.of_apply]
        congr 1; refine Finset.sum_congr rfl fun jb _ => mul_comm _ _
      apply hne; rw [hentry]; linear_combination -hd1
    refine le_trans hmat ?_
    have hop1 : (∑ a : Idx, ∑ b : Idx, indL x false (v * (α b)⁻¹) a) ≤ ∑ b : Idx, deg00 x (v * (α b)⁻¹) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun b _ => ?_
      unfold deg00 degL00
      have h0 : 0 ≤ degR00 x (v * (α b)⁻¹) := Finset.sum_nonneg fun b' _ => indR_nonneg x false _ b'
      linarith
    have hop2 : (∑ a : Idx, ∑ b : Idx, indR x true (α a * (v * (α b)⁻¹)) b) ≤ ∑ a : Idx, deg11 α x (α a * v) := by
      refine Finset.sum_le_sum fun a _ => ?_
      have hassoc : (∑ b : Idx, indR x true (α a * (v * (α b)⁻¹)) b) = degR11 α x (α a * v) := by
        unfold degR11; refine Finset.sum_congr rfl fun b _ => by rw [mul_assoc]
      rw [hassoc]; unfold deg11
      have h0 : 0 ≤ degL11 α x (α a * v) := Finset.sum_nonneg fun a' _ => indL_nonneg x true _ a'
      linarith
    linarith
  -- 4) Vertex `(true, true, v)`
  have hv11 : ∀ v : G,
      d₂ * deg11 α x v ≤
        (∑ a : Idx, ∑ b : Idx, indF y (((α a)⁻¹ * v) * (α b)⁻¹) a b) +
        (∑ b : Idx, deg10 α x (v * (α b)⁻¹)) +
        (∑ a : Idx, deg01 α x ((α a)⁻¹ * v)) := by
    intro v
    let UB : Matrix (Fin m_a) Idx (ZMod 3) := Matrix.of fun ia b => x (Sum.inr (true, v * (α b)⁻¹, b, ia))
    let UA : Matrix Idx (Fin m_b) (ZMod 3) := Matrix.of fun a jb => x (Sum.inl (true, (α a)⁻¹ * v, a, jb))
    obtain ⟨e₀, he₀⟩ := exists_cochain_agreement_correction P.H_A P.H_B P.H_A_perp P.H_B_perp
      P.h_dim P.surj_H_A P.surj_H_B P.surj_H_A_perp P.surj_H_B_perp horthoA horthoB P.rob_dual
      (-UB) UA
    let u : VertexCheck G m_a m_b → ZMod 3 := fun q =>
      if q.1 = true ∧ q.2.1 = true ∧ q.2.2.1 = v then - e₀ q.2.2.2.1 q.2.2.2.2 else 0
    let x' := x + d0Map P.H_A P.H_B α u
    have hle_wt : (0 : ℝ) ≤ (edgeBlockWt x' : ℝ) - (edgeBlockWt x : ℝ) := by
      have hm : (edgeBlockWt x : ℝ) ≤ (edgeBlockWt x' : ℝ) := by exact_mod_cast hmin u
      linarith
    rw [← sum_ind_eq_edgeBlockWt x', ← sum_ind_eq_edgeBlockWt x] at hle_wt
    have hL_false : (∑ g : G, ∑ a : Idx, indL x' false g a) = ∑ g : G, ∑ a : Idx, indL x false g a := by
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => ?_
      have hfun : (fun jb => x' (Sum.inl (false, g, a, jb))) = (fun jb => x (Sum.inl (false, g, a, jb))) := by
        ext jb; change x _ + ∑ ia, P.H_A ia a * (u (true, false, _, ia, jb) - u (false, false, _, ia, jb)) = _
        simp [u]
      unfold indL; rw [hfun]
    have hR_false : (∑ g : G, ∑ b : Idx, indR x' false g b) = ∑ g : G, ∑ b : Idx, indR x false g b := by
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun b _ => ?_
      have hfun : (fun ia => x' (Sum.inr (false, g, b, ia))) = (fun ia => x (Sum.inr (false, g, b, ia))) := by
        ext ia; change x _ + ∑ jb, P.H_B jb b * (u (false, true, _, ia, jb) - u (false, false, _, ia, jb)) = _
        simp [u]
      unfold indR; rw [hfun]
    have hL_true : (∑ g : G, ∑ a : Idx, indL x' true g a) - (∑ g : G, ∑ a : Idx, indL x true g a) =
        (∑ a : Idx, indL x' true ((α a)⁻¹ * v) a) - degL11 α x v := by
      rw [Finset.sum_comm (f := fun g a => indL x' true g a),
          Finset.sum_comm (f := fun g a => indL x true g a), ← Finset.sum_sub_distrib]
      unfold degL11
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine sum_sub_eq_single_diff _ _ ((α a)⁻¹ * v) fun g hne => ?_
      have hne' : α a * g ≠ v := by
        intro heq; apply hne; rw [← heq, inv_mul_cancel_left]
      have hfun : (fun jb => x' (Sum.inl (true, g, a, jb))) = (fun jb => x (Sum.inl (true, g, a, jb))) := by
        ext jb; change x _ + ∑ ia, P.H_A ia a * (u (true, true, α a * g, ia, jb) - u (false, true, g, ia, jb)) = _
        simp [u, hne']
      unfold indL; rw [hfun]
    have hR_true : (∑ g : G, ∑ b : Idx, indR x' true g b) - (∑ g : G, ∑ b : Idx, indR x true g b) =
        (∑ b : Idx, indR x' true (v * (α b)⁻¹) b) - degR11 α x v := by
      rw [Finset.sum_comm (f := fun g b => indR x' true g b),
          Finset.sum_comm (f := fun g b => indR x true g b), ← Finset.sum_sub_distrib]
      unfold degR11
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine sum_sub_eq_single_diff _ _ (v * (α b)⁻¹) fun g hne => ?_
      have hne' : g * α b ≠ v := by
        intro heq; apply hne; rw [← heq, mul_inv_cancel_right]
      have hfun : (fun ia => x' (Sum.inr (true, g, b, ia))) = (fun ia => x (Sum.inr (true, g, b, ia))) := by
        ext ia; change x _ + ∑ jb, P.H_B jb b * (u (true, true, g * α b, ia, jb) - u (true, false, g, ia, jb)) = _
        simp [u, hne']
      unfold indR; rw [hfun]
    have hdeg_le : deg11 α x v ≤
        (∑ b : Idx, indR x' true (v * (α b)⁻¹) b) + (∑ a : Idx, indL x' true ((α a)⁻¹ * v) a) := by
      unfold deg11; linarith
    have hmatch_B : ((Finset.univ.filter fun b : Idx =>
        (fun ia : Fin m_a => (-UB + e₀ * P.H_B) ia b) ≠ 0).card : ℝ) =
        ∑ b : Idx, indR x' true (v * (α b)⁻¹) b := by
      rw [hcard_filter_eq_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hfun : (fun ia : Fin m_a => (-UB + e₀ * P.H_B) ia b) =
          -(fun ia => x' (Sum.inr (true, v * (α b)⁻¹, b, ia))) := by
        ext ia
        have hu1 : ∀ jb, u (true, true, v, ia, jb) = - e₀ ia jb := fun _ => by simp [u]
        have hu2 : ∀ jb, u (true, false, v * (α b)⁻¹, ia, jb) = 0 := fun _ => by simp [u]
        change - x (Sum.inr (true, v * (α b)⁻¹, b, ia)) + (∑ jb, e₀ ia jb * P.H_B jb b) =
          - (x (Sum.inr (true, v * (α b)⁻¹, b, ia)) +
             ∑ jb, P.H_B jb b * (u (true, true, v * (α b)⁻¹ * α b, ia, jb) - u (true, false, v * (α b)⁻¹, ia, jb)))
        rw [inv_mul_cancel_right]
        simp_rw [hu1, hu2, sub_zero, mul_neg, Finset.sum_neg_distrib]
        have hsum_eq : (∑ jb, e₀ ia jb * P.H_B jb b) = ∑ jb, P.H_B jb b * e₀ ia jb :=
          Finset.sum_congr rfl fun jb _ => mul_comm _ _
        rw [hsum_eq]; ring
      have hiff : ((fun ia => (-UB + e₀ * P.H_B) ia b) ≠ 0) ↔
          ((fun ia => x' (Sum.inr (true, v * (α b)⁻¹, b, ia))) ≠ 0) := by
        rw [hfun, neg_ne_zero]
      unfold indR; exact if_congr hiff rfl rfl
    have hmatch_A : ((Finset.univ.filter fun a : Idx =>
        (fun jb : Fin m_b => (UA - P.H_A.transpose * e₀) a jb) ≠ 0).card : ℝ) =
        ∑ a : Idx, indL x' true ((α a)⁻¹ * v) a := by
      rw [hcard_filter_eq_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hfun : (fun jb : Fin m_b => (UA - P.H_A.transpose * e₀) a jb) =
          (fun jb => x' (Sum.inl (true, (α a)⁻¹ * v, a, jb))) := by
        ext jb
        have hu1 : ∀ ia, u (true, true, v, ia, jb) = - e₀ ia jb := fun _ => by simp [u]
        have hu2 : ∀ ia, u (false, true, (α a)⁻¹ * v, ia, jb) = 0 := fun _ => by simp [u]
        change x (Sum.inl (true, (α a)⁻¹ * v, a, jb)) - (∑ ia, P.H_A ia a * e₀ ia jb) =
          x (Sum.inl (true, (α a)⁻¹ * v, a, jb)) +
          ∑ ia, P.H_A ia a * (u (true, true, α a * ((α a)⁻¹ * v), ia, jb) - u (false, true, (α a)⁻¹ * v, ia, jb))
        rw [mul_inv_cancel_left]
        simp_rw [hu1, hu2, sub_zero, mul_neg, Finset.sum_neg_distrib]
        ring
      unfold indL; rw [hfun]
    rw [hmatch_B, hmatch_A] at he₀
    have hd₂_pos : 0 ≤ d₂ := by dsimp only [d₂, Δ]; exact mul_nonneg (le_of_lt innerRelRob_pos) (by positivity)
    have hstep1 : d₂ * deg11 α x v ≤ (matEntryWt (P.H_A.transpose * (-UB) + UA * P.H_B) : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hdeg_le hd₂_pos) he₀
    refine le_trans hstep1 ?_
    have hmat : (matEntryWt (P.H_A.transpose * (-UB) + UA * P.H_B) : ℝ) ≤
        (∑ a : Idx, ∑ b : Idx, indF y (((α a)⁻¹ * v) * (α b)⁻¹) a b) +
        (∑ a : Idx, ∑ b : Idx, indL x false (((α a)⁻¹ * v) * (α b)⁻¹) a) +
        (∑ a : Idx, ∑ b : Idx, indR x false (((α a)⁻¹ * v) * (α b)⁻¹) b) := by
      refine matEntryWt_le_three_sum _ _ _ _
        (fun a b => indF_nonneg y _ a b) (fun a b => indL_nonneg x false _ a) (fun a b => indR_nonneg x false _ b) ?_
      intro a b hne
      by_contra hnone; push Not at hnone; obtain ⟨h0, h1, h2⟩ := hnone
      have hy0 : y (((α a)⁻¹ * v) * (α b)⁻¹, a, b) = 0 := by by_contra hyne; exact h0 (by unfold indF; simp [hyne])
      have hs1 : (∑ jb, P.H_B jb b * x (Sum.inl (false, ((α a)⁻¹ * v) * (α b)⁻¹, a, jb))) = 0 := by
        by_contra h; exact h1 (indL_eq_one_of_sum_ne x false (((α a)⁻¹ * v) * (α b)⁻¹) a _ h)
      have hs2 : (∑ ia, P.H_A ia a * x (Sum.inr (false, ((α a)⁻¹ * v) * (α b)⁻¹, b, ia))) = 0 := by
        by_contra h; exact h2 (indR_eq_one_of_sum_ne x false (((α a)⁻¹ * v) * (α b)⁻¹) b _ h)
      have hd1 : y (((α a)⁻¹ * v) * (α b)⁻¹, a, b) =
          (- (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (false, ((α a)⁻¹ * v) * (α b)⁻¹, a, jb)))) +
          (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (true, (((α a)⁻¹ * v) * (α b)⁻¹) * α b, a, jb))) +
          (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (false, ((α a)⁻¹ * v) * (α b)⁻¹, b, ia))) -
          (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (true, α a * (((α a)⁻¹ * v) * (α b)⁻¹), b, ia))) := rfl
      have hc1 : (((α a)⁻¹ * v) * (α b)⁻¹) * α b = (α a)⁻¹ * v := inv_mul_cancel_right _ _
      have hc2 : α a * (((α a)⁻¹ * v) * (α b)⁻¹) = v * (α b)⁻¹ := by rw [← mul_assoc, mul_inv_cancel_left]
      rw [hc1, hc2, hy0, hs1, hs2] at hd1
      have hentry : (P.H_A.transpose * (-UB) + UA * P.H_B) a b =
          - (∑ ia : Fin m_a, P.H_A ia a * x (Sum.inr (true, v * (α b)⁻¹, b, ia))) +
          (∑ jb : Fin m_b, P.H_B jb b * x (Sum.inl (true, (α a)⁻¹ * v, a, jb))) := by
        change (∑ ia, P.H_A ia a * (- UB ia b)) + (∑ jb, UA a jb * P.H_B jb b) = _
        simp only [UB, UA, Matrix.of_apply, mul_neg, Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl fun jb _ => mul_comm _ _
      apply hne; rw [hentry]; linear_combination -hd1
    refine le_trans hmat ?_
    have hop1 : (∑ a : Idx, ∑ b : Idx, indL x false (((α a)⁻¹ * v) * (α b)⁻¹) a) ≤ ∑ b : Idx, deg10 α x (v * (α b)⁻¹) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun b _ => ?_
      have hassoc : (∑ a : Idx, indL x false (((α a)⁻¹ * v) * (α b)⁻¹) a) = degL10 α x (v * (α b)⁻¹) := by
        unfold degL10; refine Finset.sum_congr rfl fun a _ => by rw [mul_assoc]
      rw [hassoc]; unfold deg10
      have h0 : 0 ≤ degR10 x (v * (α b)⁻¹) := Finset.sum_nonneg fun b' _ => indR_nonneg x true _ b'
      linarith
    have hop2 : (∑ a : Idx, ∑ b : Idx, indR x false (((α a)⁻¹ * v) * (α b)⁻¹) b) ≤ ∑ a : Idx, deg01 α x ((α a)⁻¹ * v) := by
      refine Finset.sum_le_sum fun a _ => ?_
      unfold deg01 degR01
      have h0 : 0 ≤ degL01 x ((α a)⁻¹ * v) := Finset.sum_nonneg fun a' _ => indL_nonneg x true _ a'
      linarith
    linarith
  have hw00 : ∀ v : G, deg00 x v * (d₂ * deg00 x v) ≤
      2 * Δ * (∑ a : Idx, ∑ b : Idx, indF y v a b) +
      (∑ b : Idx, deg00 x v * deg01 α x (v * α b)) +
      (∑ a : Idx, deg00 x v * deg10 α x (α a * v)) := by
    intro v
    obtain ⟨hd0, hd2⟩ := (deg_bounds α x v).1
    have hm := mul_le_mul_of_nonneg_left (hv00 v) hd0
    have hf0 : 0 ≤ ∑ a : Idx, ∑ b : Idx, indF y v a b :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => indF_nonneg y v a b
    have hf_le := mul_le_mul_of_nonneg_right hd2 hf0
    rw [mul_add, mul_add, Finset.mul_sum (s := Finset.univ) (f := fun b => deg01 α x (v * α b)),
        Finset.mul_sum (s := Finset.univ) (f := fun a => deg10 α x (α a * v))] at hm
    dsimp only [Δ] at hm ⊢; linarith
  have hw10 : ∀ v : G, deg10 α x v * (d₂ * deg10 α x v) ≤
      2 * Δ * (∑ a : Idx, ∑ b : Idx, indF y ((α a)⁻¹ * v) a b) +
      (∑ b : Idx, deg10 α x v * deg11 α x (v * α b)) +
      (∑ a : Idx, deg10 α x v * deg00 x ((α a)⁻¹ * v)) := by
    intro v
    obtain ⟨hd0, hd2⟩ := (deg_bounds α x v).2.1
    have hm := mul_le_mul_of_nonneg_left (hv10 v) hd0
    have hf0 : 0 ≤ ∑ a : Idx, ∑ b : Idx, indF y ((α a)⁻¹ * v) a b :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => indF_nonneg y _ a b
    have hf_le := mul_le_mul_of_nonneg_right hd2 hf0
    rw [mul_add, mul_add, Finset.mul_sum (s := Finset.univ) (f := fun b => deg11 α x (v * α b)),
        Finset.mul_sum (s := Finset.univ) (f := fun a => deg00 x ((α a)⁻¹ * v))] at hm
    dsimp only [Δ] at hm ⊢; linarith
  have hw01 : ∀ v : G, deg01 α x v * (d₂ * deg01 α x v) ≤
      2 * Δ * (∑ a : Idx, ∑ b : Idx, indF y (v * (α b)⁻¹) a b) +
      (∑ b : Idx, deg01 α x v * deg00 x (v * (α b)⁻¹)) +
      (∑ a : Idx, deg01 α x v * deg11 α x (α a * v)) := by
    intro v
    obtain ⟨hd0, hd2⟩ := (deg_bounds α x v).2.2.1
    have hm := mul_le_mul_of_nonneg_left (hv01 v) hd0
    have hf0 : 0 ≤ ∑ a : Idx, ∑ b : Idx, indF y (v * (α b)⁻¹) a b :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => indF_nonneg y _ a b
    have hf_le := mul_le_mul_of_nonneg_right hd2 hf0
    rw [mul_add, mul_add, Finset.mul_sum (s := Finset.univ) (f := fun b => deg00 x (v * (α b)⁻¹)),
        Finset.mul_sum (s := Finset.univ) (f := fun a => deg11 α x (α a * v))] at hm
    dsimp only [Δ] at hm ⊢; linarith
  have hw11 : ∀ v : G, deg11 α x v * (d₂ * deg11 α x v) ≤
      2 * Δ * (∑ a : Idx, ∑ b : Idx, indF y (((α a)⁻¹ * v) * (α b)⁻¹) a b) +
      (∑ b : Idx, deg11 α x v * deg10 α x (v * (α b)⁻¹)) +
      (∑ a : Idx, deg11 α x v * deg01 α x ((α a)⁻¹ * v)) := by
    intro v
    obtain ⟨hd0, hd2⟩ := (deg_bounds α x v).2.2.2
    have hm := mul_le_mul_of_nonneg_left (hv11 v) hd0
    have hf0 : 0 ≤ ∑ a : Idx, ∑ b : Idx, indF y (((α a)⁻¹ * v) * (α b)⁻¹) a b :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => indF_nonneg y _ a b
    have hf_le := mul_le_mul_of_nonneg_right hd2 hf0
    rw [mul_add, mul_add, Finset.mul_sum (s := Finset.univ) (f := fun b => deg10 α x (v * (α b)⁻¹)),
        Finset.mul_sum (s := Finset.univ) (f := fun a => deg01 α x ((α a)⁻¹ * v))] at hm
    dsimp only [Δ] at hm ⊢; linarith
  have hs00 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hw00 v
  have hs10 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hw10 v
  have hs01 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hw01 v
  have hs11 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hw11 v
  simp only [Finset.sum_add_distrib] at hs00 hs10 hs01 hs11
  rw [← Finset.mul_sum (a := 2 * Δ)] at hs00 hs10 hs01 hs11
  have hF0 : (∑ v : G, ∑ a : Idx, ∑ b : Idx, indF y v a b) = (faceWt y : ℝ) := sum_indF_eq_faceWt y
  have hF1 : (∑ v : G, ∑ a : Idx, ∑ b : Idx, indF y ((α a)⁻¹ * v) a b) = (faceWt y : ℝ) := by
    rw [← hF0, Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Equiv.sum_comp (Equiv.mulLeft (α a)⁻¹) (fun g => ∑ b : Idx, indF y g a b)
  have hF2 : (∑ v : G, ∑ a : Idx, ∑ b : Idx, indF y (v * (α b)⁻¹) a b) = (faceWt y : ℝ) := by
    rw [← hF0]
    conv_lhs => arg 2; ext v; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_rhs => arg 2; ext g; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact Equiv.sum_comp (Equiv.mulRight (α b)⁻¹) (fun g => ∑ a : Idx, indF y g a b)
  have hF3 : (∑ v : G, ∑ a : Idx, ∑ b : Idx, indF y (((α a)⁻¹ * v) * (α b)⁻¹) a b) = (faceWt y : ℝ) := by
    rw [← hF2, Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Equiv.sum_comp (Equiv.mulLeft (α a)⁻¹) (fun g => ∑ b : Idx, indF y (g * (α b)⁻¹) a b)
  have hre_10_00 : (∑ v : G, ∑ a : Idx, deg10 α x v * deg00 x ((α a)⁻¹ * v)) =
      ∑ g : G, ∑ a : Idx, deg00 x g * deg10 α x (α a * g) := by
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulLeft (α a))]
    refine Finset.sum_congr rfl fun g _ => ?_
    change deg10 α x (α a * g) * deg00 x ((α a)⁻¹ * (α a * g)) = _
    rw [inv_mul_cancel_left, mul_comm]
  have hre_01_00 : (∑ v : G, ∑ b : Idx, deg01 α x v * deg00 x (v * (α b)⁻¹)) =
      ∑ g : G, ∑ b : Idx, deg00 x g * deg01 α x (g * α b) := by
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulRight (α b))]
    refine Finset.sum_congr rfl fun g _ => ?_
    change deg01 α x (g * α b) * deg00 x (g * α b * (α b)⁻¹) = _
    rw [mul_inv_cancel_right, mul_comm]
  have hre_11_10 : (∑ v : G, ∑ b : Idx, deg11 α x v * deg10 α x (v * (α b)⁻¹)) =
      ∑ g : G, ∑ b : Idx, deg10 α x g * deg11 α x (g * α b) := by
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulRight (α b))]
    refine Finset.sum_congr rfl fun g _ => ?_
    change deg11 α x (g * α b) * deg10 α x (g * α b * (α b)⁻¹) = _
    rw [mul_inv_cancel_right, mul_comm]
  have hre_11_01 : (∑ v : G, ∑ a : Idx, deg11 α x v * deg01 α x ((α a)⁻¹ * v)) =
      ∑ g : G, ∑ a : Idx, deg01 α x g * deg11 α x (α a * g) := by
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulLeft (α a))]
    refine Finset.sum_congr rfl fun g _ => ?_
    change deg11 α x (α a * g) * deg01 α x ((α a)⁻¹ * (α a * g)) = _
    rw [inv_mul_cancel_left, mul_comm]
  rw [hF0] at hs00
  rw [hF1, hre_10_00] at hs10
  rw [hF2, hre_01_00] at hs01
  rw [hF3, hre_11_10, hre_11_01] at hs11
  have hdot : ∀ d : G → ℝ, (∑ v : G, d v * (d₂ * d v)) = d₂ * (d ⬝ᵥ d) := by
    intro d; change (∑ v : G, d v * (d₂ * d v)) = d₂ * ∑ v : G, d v * d v
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
  rw [hdot] at hs00 hs10 hs01 hs11
  unfold M0Quad
  linarith

/-- Explicit positive small-set co-expansion radius constant `α_co = 2⁻²⁹`. -/
def coExpRadius : ℝ := 1 / 536870912

/-- Explicit positive small-set co-expansion slope constant `β_co = 2⁻³⁰ · walkDelta`. -/
def coExpSlope : ℝ := (1 / 1073741824 : ℝ) * (walkDelta : ℝ)

theorem coExpRadius_pos : 0 < coExpRadius := by
  unfold coExpRadius; norm_num

theorem coExpSlope_pos : 0 < coExpSlope := by
  unfold coExpSlope; exact mul_pos (by norm_num) walkDelta_pos

/-- DHLV Theorem 3.4 & Corollary 3.10 (coset small-set co-boundary expansion) on `SL₃(𝔽_p)`:
for ANY `TernaryInnerCodePair WalkIdx m_a m_b` (hence both primal `fixedInnerCodePair` and dual
`fixedInnerCodePair.dual`), every `x` with `cosetBlockWtD0 x ≤ coExpRadius * |SL₃(𝔽_p)|` satisfies
`coExpSlope * cosetBlockWtD0 x ≤ faceWt (d1Map x)`. -/
theorem coset_co_boundary_expansion_sl3 (p : ℕ) [Fact p.Prime] {m_a m_b : ℕ}
    (P : TernaryInnerCodePair WalkIdx m_a m_b)
    (x : EdgeSite (SL3Fp p) WalkIdx m_a m_b → ZMod 3)
    (hsmall : (cosetBlockWtD0 P.H_A P.H_B (lazyWalkSL3 (ZMod p) walkSteps) x : ℝ) ≤
      coExpRadius * (Fintype.card (SL3Fp p) : ℝ)) :
    coExpSlope * (cosetBlockWtD0 P.H_A P.H_B (lazyWalkSL3 (ZMod p) walkSteps) x : ℝ) ≤
      (faceWt (d1Map P.H_A P.H_B (lazyWalkSL3 (ZMod p) walkSteps) x) : ℝ) := by
  let α := lazyWalkSL3 (ZMod p) walkSteps
  obtain ⟨u, hwt_eq, hmin, hd1_eq⟩ := exists_cosetMinimalD0 P.H_A P.H_B α x
  let x₀ := x + d0Map P.H_A P.H_B α u
  rw [← hwt_eq, ← hd1_eq]
  change coExpSlope * (edgeBlockWt x₀ : ℝ) ≤ (faceWt (d1Map P.H_A P.H_B α x₀) : ℝ)
  rw [← hwt_eq] at hsmall
  let Δ : ℝ := (walkDelta : ℝ)
  let d₁ : ℝ := innerRelDist * Δ
  let d₂ : ℝ := innerRelRob * Δ
  let lam : ℝ := (191 / 192 : ℝ) ^ walkSteps * Δ
  let Gcard : ℝ := (Fintype.card (SL3Fp p) : ℝ)
  let E : ℝ := (edgeBlockWt x₀ : ℝ)
  let F : ℝ := (faceWt (d1Map P.H_A P.H_B α x₀) : ℝ)
  have h36 := claim36_sum_le P α x₀
  have h37 := claim37_weighted_sum_le P α x₀ hmin
  rw [card_walkIdx_eq_walkDelta] at h36 h37
  have hSadj := SAdj_le_sum_deg_sq α x₀
  have hM1 := M1Quad_le_sl3 p x₀
  have hM0 := M0Quad_le_sl3 p x₀
  have hd₂_nonneg : 0 ≤ d₂ := by dsimp only [d₂, Δ]; exact mul_nonneg (le_of_lt innerRelRob_pos) (by positivity)
  have h36_mul := mul_le_mul_of_nonneg_left h36 hd₂_nonneg
  have hSadj_mul := mul_le_mul_of_nonneg_left hSadj hd₂_nonneg
  have hM1_mul := mul_le_mul_of_nonneg_left hM1 hd₂_nonneg
  have hcomb :
      (d₁ * d₂ - lam * d₂ - 8 * lam * Δ) * E -
        (d₂ * (Δ / (2 * Gcard)) + 2 * Δ / Gcard) * E ^ 2 ≤
      (4 * d₂ + 8 * Δ) * F := by
    dsimp only [Δ, d₁, d₂, lam, Gcard, E, F] at h36_mul hSadj_mul h37 hM1_mul hM0 ⊢
    linarith
  have hgap := dhlv_gap_numerator_lower_bound
  have hE_nonneg : 0 ≤ E := Nat.cast_nonneg _
  have hG_pos : 0 < Gcard := Nat.cast_pos.mpr Fintype.card_pos
  have hΔ_ge1 : (1 : ℝ) ≤ Δ := by
    dsimp only [Δ]; unfold walkDelta
    exact_mod_cast Nat.one_le_pow walkSteps 24 (by decide)
  have hquad_coef :
      (d₂ * (Δ / (2 * Gcard)) + 2 * Δ / Gcard) * E ^ 2 ≤
        ((5 / 2 : ℝ) * Δ ^ 2 * coExpRadius) * E := by
    have hd₂_le : d₂ ≤ Δ := by
      dsimp only [d₂]; unfold innerRelRob; linarith
    have hc1 : d₂ * (Δ / (2 * Gcard)) + 2 * Δ / Gcard ≤ (5 / 2 : ℝ) * Δ ^ 2 / Gcard := by
      have hrew1 : d₂ * (Δ / (2 * Gcard)) + 2 * Δ / Gcard = (d₂ * Δ / 2 + 2 * Δ) / Gcard := by
        field_simp [ne_of_gt hG_pos]
      rw [hrew1]
      apply div_le_div_of_nonneg_right _ (le_of_lt hG_pos)
      nlinarith
    calc
      (d₂ * (Δ / (2 * Gcard)) + 2 * Δ / Gcard) * E ^ 2
        ≤ ((5 / 2 : ℝ) * Δ ^ 2 / Gcard) * (E * E) := by
            rw [sq]; exact mul_le_mul_of_nonneg_right hc1 (mul_nonneg hE_nonneg hE_nonneg)
      _ ≤ ((5 / 2 : ℝ) * Δ ^ 2 / Gcard) * ((coExpRadius * Gcard) * E) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right hsmall hE_nonneg
      _ = ((5 / 2 : ℝ) * Δ ^ 2 * coExpRadius) * E := by
            field_simp [ne_of_gt hG_pos]
  have hnum_le :
      ((15 / 16 : ℝ) * (1 / 16777216 : ℝ) * Δ ^ 2 - (5 / 2 : ℝ) * Δ ^ 2 * coExpRadius) * E ≤
        (4 * d₂ + 8 * Δ) * F := by
    have hgapE := mul_le_mul_of_nonneg_right hgap hE_nonneg
    linarith
  have hden_le : (4 * d₂ + 8 * Δ) * F ≤ 12 * Δ * F := by
    have hF0 : 0 ≤ F := Nat.cast_nonneg _
    have hd₂_le : d₂ ≤ Δ := by dsimp only [d₂]; unfold innerRelRob; linarith
    nlinarith
  have hcoef_ge :
      12 * Δ * (coExpSlope * E) ≤
        ((15 / 16 : ℝ) * (1 / 16777216 : ℝ) * Δ ^ 2 - (5 / 2 : ℝ) * Δ ^ 2 * coExpRadius) * E := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hE_nonneg
    unfold coExpSlope coExpRadius
    dsimp only [Δ]
    nlinarith [sq_nonneg (walkDelta : ℝ)]
  have h12F : 12 * Δ * (coExpSlope * E) ≤ 12 * Δ * F := le_trans hcoef_ge (le_trans hnum_le hden_le)
  have hΔ_pos : 0 < 12 * Δ := by linarith
  exact le_of_mul_le_mul_left h12F hΔ_pos

end TruthMines.Results.TwoSidedNLTM
