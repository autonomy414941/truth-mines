/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TwoSidedNLTM.SL3KazhdanSOS
public import TruthMines.Results.TwoSidedNLTM.TernaryInnerCodes

/-!
# 3-Term Left-Right Cayley Tanner Complex Over `𝔽₃`

Constructs the Dinur–Hsieh–Lin–Vidick (`arXiv:2206.07750`, Section 3) 3-term chain and cochain
complex over `ZMod 3` on the 4-partite left-right Cayley square complex of a finite group `G`
with lazy transvection walk degree `Δ = 24 ^ walkSteps = 256 uWalk` (`5120 ≤ walkSteps`) and
dual-compatible `(Δ / 4, 3 Δ / 4)` ternary inner codes from `TernaryInnerCodes.lean`.

Since `5120 ≤ walkSteps`, the normalized spectral contraction `(191 / 192) ^ walkSteps ≤ 2⁻³²`
satisfies `d₁ d₂ - λ d₂ - 8 λ Δ ≥ (15 / 16) · 2⁻²⁴ · Δ² > 0` without Ramanujan `O(√Δ)` graphs,
while the asymmetric inner-code dimensions `(m_a, m_b) = (64 uWalk, 192 uWalk)` give linear qutrit
CSS dimension `k ≥ |X₁| / 8` directly from rank-nullity (`|X₁| - |X₂| - |X₀| = |X₁| / 8`).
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

/-! ## 1. Fixed Lazy-Walk Parameters, Spectral Ratio Bound, and Inner Code Choice -/

private lemma le_pow_24 (n : ℕ) : n ≤ 24 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
      have h1 : 1 ≤ 24 ^ k := Nat.one_le_pow k 24 (by norm_num)
      rw [pow_succ]
      omega

private lemma pow_le_of_le_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ {m n : ℕ}, m ≤ n → a ^ n ≤ a ^ m := by
  intro m n h
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
      rw [pow_succ]
      calc
        a ^ k * a ≤ a ^ k * 1 := mul_le_mul_of_nonneg_left ha1 (pow_nonneg ha0 k)
        _ = a ^ k := mul_one _
        _ ≤ a ^ m := ih

/-- Threshold parameter `u₀ ≥ 1` from `exists_ternaryInnerCodePair`. -/
def u0Inner : ℕ := Classical.choose exists_ternaryInnerCodePair

/-- Fixed lazy-walk step count `t₀ = max 5120 (u₀ + 3)` ensuring `(191 / 192) ^ t₀ ≤ 2⁻³²`
and `u₀ ≤ uWalk`. -/
def walkSteps : ℕ := max 5120 (u0Inner + 3)

theorem walkSteps_ge_5120 : 5120 ≤ walkSteps := Nat.le_max_left _ _

theorem walkSteps_ge_three : 3 ≤ walkSteps :=
  le_trans (by decide : 3 ≤ 5120) walkSteps_ge_5120

/-- Multiplicity parameter `uWalk = 54 · 24 ^ (walkSteps - 3)` so `24 ^ walkSteps = 256 · uWalk`. -/
def uWalk : ℕ := 54 * 24 ^ (walkSteps - 3)

/-- Inner parity-check row dimensions `m_a = Δ / 4` and `m_b = 3 Δ / 4`. -/
def mAWalk : ℕ := 64 * uWalk
def mBWalk : ℕ := 192 * uWalk

/-- Walk step index type `WalkIdx = LazyWalkIdx walkSteps` of cardinality `Δ = 24 ^ walkSteps`. -/
abbrev WalkIdx : Type := LazyWalkIdx walkSteps

/-- Regularity degree `Δ = 24 ^ walkSteps` of the left and right Cayley lazy walks. -/
def walkDelta : ℕ := 24 ^ walkSteps

theorem u0Inner_le_uWalk : u0Inner ≤ uWalk := by
  have h1 : u0Inner ≤ walkSteps - 3 := by
    have hm : u0Inner + 3 ≤ walkSteps := Nat.le_max_right _ _
    omega
  have h2 : walkSteps - 3 ≤ 24 ^ (walkSteps - 3) := le_pow_24 (walkSteps - 3)
  unfold uWalk
  omega

theorem uWalk_ge_one : 1 ≤ uWalk := by
  have hu0 : 1 ≤ u0Inner := (Classical.choose_spec exists_ternaryInnerCodePair).1
  exact le_trans hu0 u0Inner_le_uWalk

theorem card_walkIdx_eq : Fintype.card WalkIdx = 256 * uWalk := by
  rw [card_lazyWalkIdx]
  unfold uWalk
  have hsplit : walkSteps = 3 + (walkSteps - 3) := by
    have h3 := walkSteps_ge_three; omega
  conv_lhs => rw [hsplit]
  rw [pow_add]
  have h24 : (24 : ℕ) ^ 3 = 256 * 54 := by decide
  rw [h24, Nat.mul_assoc]

theorem card_walkIdx_eq_walkDelta : Fintype.card WalkIdx = walkDelta := by
  rw [card_lazyWalkIdx]; rfl

theorem walkDelta_pos : 0 < (walkDelta : ℝ) := by
  unfold walkDelta; positivity

/-- Elementary spectral contraction bound `(191 / 192) ^ walkSteps ≤ (1 / 2) ^ 32`. -/
theorem spectralRatio_walkSteps_le :
    (191 / 192 : ℝ) ^ walkSteps ≤ (1 / 2 : ℝ) ^ 32 := by
  have hmono : (191 / 192 : ℝ) ^ walkSteps ≤ (191 / 192 : ℝ) ^ 5120 :=
    pow_le_of_le_one (by norm_num) (by norm_num) walkSteps_ge_5120
  have h10 : (191 / 192 : ℝ) ^ 10 ≤ 19 / 20 := by norm_num
  have h16 : (19 / 20 : ℝ) ^ 16 ≤ 1 / 2 := by norm_num
  have h160 : (191 / 192 : ℝ) ^ 160 ≤ 1 / 2 := by
    have hsplit : (191 / 192 : ℝ) ^ 160 = ((191 / 192 : ℝ) ^ 10) ^ 16 := by
      rw [← pow_mul]
    rw [hsplit]
    exact le_trans (pow_le_pow_left₀ (by positivity) h10 16) h16
  have h5120 : (191 / 192 : ℝ) ^ 5120 ≤ (1 / 2 : ℝ) ^ 32 := by
    have hsplit2 : (191 / 192 : ℝ) ^ 5120 = ((191 / 192 : ℝ) ^ 160) ^ 32 := by
      rw [← pow_mul]
    rw [hsplit2]
    exact pow_le_pow_left₀ (by positivity) h160 32
  exact le_trans hmono h5120

/-- Quantitative positivity of `d₁ d₂ - λ d₂ - 8 λ Δ` at `walkSteps`. -/
theorem dhlv_gap_numerator_lower_bound :
    let Δ : ℝ := (walkDelta : ℝ)
    let d₁ : ℝ := innerRelDist * Δ
    let d₂ : ℝ := innerRelRob * Δ
    let lam : ℝ := (191 / 192 : ℝ) ^ walkSteps * Δ
    (15 / 16 : ℝ) * (1 / 16777216 : ℝ) * Δ ^ 2 ≤ d₁ * d₂ - lam * d₂ - 8 * lam * Δ := by
  intro Δ d₁ d₂ lam
  have hΔ : 0 ≤ Δ := by dsimp only [Δ]; positivity
  have hΔ2 : 0 ≤ Δ ^ 2 := sq_nonneg Δ
  have hlam : lam ≤ (1 / 2 : ℝ) ^ 32 * Δ :=
    mul_le_mul_of_nonneg_right spectralRatio_walkSteps_le hΔ
  have hlam_d₂ : lam * d₂ ≤ (1 / 2 : ℝ) ^ 32 * innerRelRob * Δ ^ 2 := by
    dsimp only [d₂]
    calc
      lam * (innerRelRob * Δ) = innerRelRob * (lam * Δ) := by ring
      _ ≤ innerRelRob * ((1 / 2 : ℝ) ^ 32 * Δ * Δ) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt innerRelRob_pos)
            exact mul_le_mul_of_nonneg_right hlam hΔ
      _ = (1 / 2 : ℝ) ^ 32 * innerRelRob * Δ ^ 2 := by ring
  have hlam_8 : 8 * lam * Δ ≤ 8 * (1 / 2 : ℝ) ^ 32 * Δ ^ 2 := by
    calc
      8 * lam * Δ = 8 * (lam * Δ) := by ring
      _ ≤ 8 * ((1 / 2 : ℝ) ^ 32 * Δ * Δ) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_right hlam hΔ
      _ = 8 * (1 / 2 : ℝ) ^ 32 * Δ ^ 2 := by ring
  have hd1d2 : d₁ * d₂ = (1 / 16777216 : ℝ) * Δ ^ 2 := by
    dsimp only [d₁, d₂]; unfold innerRelDist innerRelRob; ring
  unfold innerRelRob at hlam_d₂
  nlinarith

/-- Dual symmetry of `TernaryInnerCodePair`: swapping `(H_A, H_B)` with `(H_A_perp, H_B_perp)`
produces a valid `TernaryInnerCodePair Idx m_b m_a` for the dual complex `X(G², C_A^⊥, C_B^⊥)`. -/
def TernaryInnerCodePair.dual {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {m_a m_b : ℕ}
    (P : TernaryInnerCodePair Idx m_a m_b) : TernaryInnerCodePair Idx m_b m_a where
  H_A := P.H_A_perp
  H_B := P.H_B_perp
  H_A_perp := P.H_A
  H_B_perp := P.H_B
  h_dim := by rw [Nat.add_comm]; exact P.h_dim
  surj_H_A := P.surj_H_A_perp
  surj_H_B := P.surj_H_B_perp
  surj_H_A_perp := P.surj_H_A
  surj_H_B_perp := P.surj_H_B
  dual_A := by
    have h := congrArg Matrix.transpose P.dual_A
    simpa [Matrix.transpose_mul] using h
  dual_B := by
    have h := congrArg Matrix.transpose P.dual_B
    simpa [Matrix.transpose_mul] using h
  dist_H_A := P.dist_H_A_perp
  dist_H_B := P.dist_H_B_perp
  dist_H_A_perp := P.dist_H_A
  dist_H_B_perp := P.dist_H_B
  rob_primal := P.rob_dual
  rob_dual := P.rob_primal

/-- Fixed choice of dual-compatible `(mAWalk, mBWalk)` ternary inner code pair on `WalkIdx`. -/
def fixedInnerCodePair : TernaryInnerCodePair WalkIdx mAWalk mBWalk :=
  Classical.choice
    ((Classical.choose_spec exists_ternaryInnerCodePair).2
      uWalk u0Inner_le_uWalk WalkIdx card_walkIdx_eq)

/-! ## 2. 4-Partite Left-Right Cayley Cells, Block Weights, and `ZMod 3` Chain/Cochain Maps -/

/-- Vertex blocks `V_{i, j} = {(i, j, g)}` (`i, j ∈ Bool`, `g ∈ G`) of the 4-partite square complex. -/
abbrev VertexBlock (G : Type*) := Bool × Bool × G

/-- `X(0)` check coordinates: `Fin m_a × Fin m_b` fiber over each vertex block. -/
abbrev VertexCheck (G : Type*) (m_a m_b : ℕ) := Bool × Bool × G × Fin m_a × Fin m_b

/-- Edge blocks `E = (E_{*0} ∪ E_{*1}) ⊕ (E_{0*} ∪ E_{1*})`. -/
abbrev EdgeBlock (G Idx : Type*) := (Bool × G × Idx) ⊕ (Bool × G × Idx)

/-- `X(1)` qutrit sites: `Fin m_b` fiber over `A`-edges and `Fin m_a` fiber over `B`-edges. -/
abbrev EdgeSite (G Idx : Type*) (m_a m_b : ℕ) :=
  (Bool × G × Idx × Fin m_b) ⊕ (Bool × G × Idx × Fin m_a)

/-- `X(2)` face checks `(g, a, b)` with corners `(0,0,g)`, `(1,0,α(a)g)`, `(0,1,g α(b))`, `(1,1,α(a)g α(b))`. -/
abbrev FaceCheck (G Idx : Type*) := G × Idx × Idx

/-- Projection from an `EdgeSite` qutrit coordinate to its geometric `EdgeBlock`. -/
def edgeSiteBlock {G Idx : Type*} {m_a m_b : ℕ} : EdgeSite G Idx m_a m_b → EdgeBlock G Idx
  | Sum.inl (j, g, a, _) => Sum.inl (j, g, a)
  | Sum.inr (i, g, b, _) => Sum.inr (i, g, b)

/-- Number of nonzero vertex blocks `‖c₀‖_V`. -/
def vertexBlockWt {G : Type*} [Fintype G] [DecidableEq G] {m_a m_b : ℕ}
    (u : VertexCheck G m_a m_b → ZMod 3) : ℕ :=
  (Finset.univ.filter fun v : VertexBlock G =>
    (fun p : Fin m_a × Fin m_b => u (v.1, v.2.1, v.2.2, p.1, p.2)) ≠ 0).card

/-- Number of nonzero edge blocks `‖c₁‖_E`. -/
def edgeBlockWt {G Idx : Type*} [Fintype G] [DecidableEq G] [Fintype Idx] [DecidableEq Idx]
    {m_a m_b : ℕ} (x : EdgeSite G Idx m_a m_b → ZMod 3) : ℕ :=
  (Finset.univ.filter fun e : EdgeBlock G Idx =>
    match e with
    | Sum.inl (j, g, a) => (fun jb : Fin m_b => x (Sum.inl (j, g, a, jb))) ≠ 0
    | Sum.inr (i, g, b) => (fun ia : Fin m_a => x (Sum.inr (i, g, b, ia))) ≠ 0).card

/-- Number of nonzero faces `‖c₂‖_F` (coincides with `vecWt` on `FaceCheck G Idx`). -/
def faceWt {G Idx : Type*} [Fintype G] [DecidableEq G] [Fintype Idx] [DecidableEq Idx]
    (y : FaceCheck G Idx → ZMod 3) : ℕ :=
  vecWt y

theorem edgeBlockWt_le_vecWt {G Idx : Type*} [Fintype G] [DecidableEq G]
    [Fintype Idx] [DecidableEq Idx] {m_a m_b : ℕ}
    (x : EdgeSite G Idx m_a m_b → ZMod 3) :
    edgeBlockWt x ≤ vecWt x := by
  unfold edgeBlockWt vecWt
  have hsub :
      (Finset.univ.filter fun e : EdgeBlock G Idx =>
        match e with
        | Sum.inl (j, g, a) => (fun jb : Fin m_b => x (Sum.inl (j, g, a, jb))) ≠ 0
        | Sum.inr (i, g, b) => (fun ia : Fin m_a => x (Sum.inr (i, g, b, ia))) ≠ 0) ⊆
      (Finset.univ.filter fun s : EdgeSite G Idx m_a m_b => x s ≠ 0).image edgeSiteBlock := by
    intro e he
    rw [Finset.mem_filter] at he
    rw [Finset.mem_image]
    rcases e with ⟨j, g, a⟩ | ⟨i, g, b⟩
    · have hne : ∃ jb : Fin m_b, x (Sum.inl (j, g, a, jb)) ≠ 0 := by
        by_contra h
        push Not at h
        exact he.2 (funext h)
      obtain ⟨jb, hjb⟩ := hne
      exact ⟨Sum.inl (j, g, a, jb), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjb⟩, rfl⟩
    · have hne : ∃ ia : Fin m_a, x (Sum.inr (i, g, b, ia)) ≠ 0 := by
        by_contra h
        push Not at h
        exact he.2 (funext h)
      obtain ⟨ia, hia⟩ := hne
      exact ⟨Sum.inr (i, g, b, ia), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hia⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Co-boundary map `δ₀ = H_Xᵀ : (VertexCheck → ZMod 3) →ₗ[ZMod 3] (EdgeSite → ZMod 3)`. -/
def d0Map {G Idx : Type*} [Group G] [Fintype Idx] {m_a m_b : ℕ}
    (H_A : Matrix (Fin m_a) Idx (ZMod 3)) (H_B : Matrix (Fin m_b) Idx (ZMod 3))
    (α : Idx → G) :
    (VertexCheck G m_a m_b → ZMod 3) →ₗ[ZMod 3] (EdgeSite G Idx m_a m_b → ZMod 3) where
  toFun u s :=
    match s with
    | Sum.inl (j, g, a, jb) =>
        ∑ ia : Fin m_a, H_A ia a * (u (true, j, α a * g, ia, jb) - u (false, j, g, ia, jb))
    | Sum.inr (i, g, b, ia) =>
        ∑ jb : Fin m_b, H_B jb b * (u (i, true, g * α b, ia, jb) - u (i, false, g, ia, jb))
  map_add' u₁ u₂ := by
    ext s
    rcases s with ⟨j, g, a, jb⟩ | ⟨i, g, b, ia⟩ <;>
      simp only [Pi.add_apply, ← Finset.sum_add_distrib] <;>
      refine Finset.sum_congr rfl fun k _ => by ring
  map_smul' c u := by
    ext s
    rcases s with ⟨j, g, a, jb⟩ | ⟨i, g, b, ia⟩ <;>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] <;>
      refine Finset.sum_congr rfl fun k _ => by ring

/-- Co-boundary map `δ₁ = H_Z : (EdgeSite → ZMod 3) →ₗ[ZMod 3] (FaceCheck → ZMod 3)`. -/
def d1Map {G Idx : Type*} [Group G] {m_a m_b : ℕ}
    (H_A : Matrix (Fin m_a) Idx (ZMod 3)) (H_B : Matrix (Fin m_b) Idx (ZMod 3))
    (α : Idx → G) :
    (EdgeSite G Idx m_a m_b → ZMod 3) →ₗ[ZMod 3] (FaceCheck G Idx → ZMod 3) where
  toFun x f :=
    (- (∑ jb : Fin m_b, H_B jb f.2.2 * x (Sum.inl (false, f.1, f.2.1, jb))))
    + (∑ jb : Fin m_b, H_B jb f.2.2 * x (Sum.inl (true, f.1 * α f.2.2, f.2.1, jb)))
    + (∑ ia : Fin m_a, H_A ia f.2.1 * x (Sum.inr (false, f.1, f.2.2, ia)))
    - (∑ ia : Fin m_a, H_A ia f.2.1 * x (Sum.inr (true, α f.2.1 * f.1, f.2.2, ia)))
  map_add' x₁ x₂ := by
    ext f
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    ext f
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h1 : ∀ (m : ℕ) (w r : Fin m → ZMod 3),
        (∑ k : Fin m, w k * (c * r k)) = c * ∑ k : Fin m, w k * r k := by
      intro m w r
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, h1, h1, h1]
    ring

/-- Boundary map `∂₂ = H_Zᵀ : (FaceCheck → ZMod 3) →ₗ[ZMod 3] (EdgeSite → ZMod 3)`. -/
def b2Map {G Idx : Type*} [Group G] [Fintype Idx] {m_a m_b : ℕ}
    (H_A : Matrix (Fin m_a) Idx (ZMod 3)) (H_B : Matrix (Fin m_b) Idx (ZMod 3))
    (α : Idx → G) :
    (FaceCheck G Idx → ZMod 3) →ₗ[ZMod 3] (EdgeSite G Idx m_a m_b → ZMod 3) where
  toFun y s :=
    match s with
    | Sum.inl (false, g, a, jb) => - ∑ b : Idx, H_B jb b * y (g, a, b)
    | Sum.inl (true, g₁, a, jb) => ∑ b : Idx, H_B jb b * y (g₁ * (α b)⁻¹, a, b)
    | Sum.inr (false, g, b, ia) => ∑ a : Idx, H_A ia a * y (g, a, b)
    | Sum.inr (true, g₁, b, ia) => - ∑ a : Idx, H_A ia a * y ((α a)⁻¹ * g₁, a, b)
  map_add' y₁ y₂ := by
    ext s
    rcases s with ⟨_ | _, g, a, jb⟩ | ⟨_ | _, g, b, ia⟩ <;>
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib] <;> ring
  map_smul' c y := by
    ext s
    have h1 : ∀ (w r : Idx → ZMod 3),
        (∑ k : Idx, w k * (c * r k)) = c * ∑ k : Idx, w k * r k := by
      intro w r
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rcases s with ⟨_ | _, g, a, jb⟩ | ⟨_ | _, g, b, ia⟩ <;>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h1] <;> ring

/-- Boundary map `∂₁ = H_X : (EdgeSite → ZMod 3) →ₗ[ZMod 3] (VertexCheck → ZMod 3)`. -/
def b1Map {G Idx : Type*} [Group G] [Fintype Idx] {m_a m_b : ℕ}
    (H_A : Matrix (Fin m_a) Idx (ZMod 3)) (H_B : Matrix (Fin m_b) Idx (ZMod 3))
    (α : Idx → G) :
    (EdgeSite G Idx m_a m_b → ZMod 3) →ₗ[ZMod 3] (VertexCheck G m_a m_b → ZMod 3) where
  toFun x v :=
    match v with
    | (false, false, g, ia, jb) =>
        (- (∑ a : Idx, H_A ia a * x (Sum.inl (false, g, a, jb))))
        - (∑ b : Idx, H_B jb b * x (Sum.inr (false, g, b, ia)))
    | (true, false, g, ia, jb) =>
        (∑ a : Idx, H_A ia a * x (Sum.inl (false, (α a)⁻¹ * g, a, jb)))
        - (∑ b : Idx, H_B jb b * x (Sum.inr (true, g, b, ia)))
    | (false, true, g, ia, jb) =>
        (- (∑ a : Idx, H_A ia a * x (Sum.inl (true, g, a, jb))))
        + (∑ b : Idx, H_B jb b * x (Sum.inr (false, g * (α b)⁻¹, b, ia)))
    | (true, true, g, ia, jb) =>
        (∑ a : Idx, H_A ia a * x (Sum.inl (true, (α a)⁻¹ * g, a, jb)))
        + (∑ b : Idx, H_B jb b * x (Sum.inr (true, g * (α b)⁻¹, b, ia)))
  map_add' x₁ x₂ := by
    ext ⟨_ | _, _ | _, g, ia, jb⟩ <;>
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib] <;> ring
  map_smul' c x := by
    ext v
    have h1 : ∀ (w r : Idx → ZMod 3),
        (∑ k : Idx, w k * (c * r k)) = c * ∑ k : Idx, w k * r k := by
      intro w r
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rcases v with ⟨_ | _, _ | _, g, ia, jb⟩ <;>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h1] <;> ring

/-- Cochain complex property `δ₁ ∘ δ₀ = 0` (`H_Z H_Xᵀ = 0`) on any group `G`. -/
theorem d1Map_comp_d0Map {G Idx : Type*} [Group G] [Fintype Idx] {m_a m_b : ℕ}
    (H_A : Matrix (Fin m_a) Idx (ZMod 3)) (H_B : Matrix (Fin m_b) Idx (ZMod 3))
    (α : Idx → G) :
    (d1Map H_A H_B α).comp (d0Map H_A H_B α) = 0 := by
  apply LinearMap.ext
  intro u
  ext ⟨g, a, b⟩
  change d1Map H_A H_B α (d0Map H_A H_B α u) (g, a, b) = 0
  dsimp only [d1Map, d0Map, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun jb ia => H_B jb b * (H_A ia a * _)),
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun jb ia => H_B jb b * (H_A ia a * _))]
  rw [mul_assoc (α a) g (α b)]
  have hsum :
      (- (∑ ia : Fin m_a, ∑ jb : Fin m_b,
          H_B jb b * (H_A ia a * (u (true, false, α a * g, ia, jb) - u (false, false, g, ia, jb)))))
      + (∑ ia : Fin m_a, ∑ jb : Fin m_b,
          H_B jb b * (H_A ia a * (u (true, true, α a * (g * α b), ia, jb) - u (false, true, g * α b, ia, jb))))
      + (∑ ia : Fin m_a, ∑ jb : Fin m_b,
          H_A ia a * (H_B jb b * (u (false, true, g * α b, ia, jb) - u (false, false, g, ia, jb))))
      - (∑ ia : Fin m_a, ∑ jb : Fin m_b,
          H_A ia a * (H_B jb b * (u (true, true, α a * (g * α b), ia, jb) - u (true, false, α a * g, ia, jb)))) =
      ∑ ia : Fin m_a, ∑ jb : Fin m_b, (0 : ZMod 3) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ia _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun jb _ => by ring
  rw [hsum]
  simp

private lemma sum_faceCheck {G Idx R : Type*} [Fintype G] [Fintype Idx] [AddCommMonoid R]
    (F : FaceCheck G Idx → R) :
    (∑ f : FaceCheck G Idx, F f) = ∑ g : G, ∑ a : Idx, ∑ b : Idx, F (g, a, b) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_prod_type]

private lemma sum_edgeSite {G Idx R : Type*} [Fintype G] [Fintype Idx] [AddCommMonoid R]
    {m_a m_b : ℕ} (F : EdgeSite G Idx m_a m_b → R) :
    (∑ s : EdgeSite G Idx m_a m_b, F s) =
      (∑ g : G, ∑ a : Idx, ∑ jb : Fin m_b, F (Sum.inl (true, g, a, jb))) +
      (∑ g : G, ∑ a : Idx, ∑ jb : Fin m_b, F (Sum.inl (false, g, a, jb))) +
      ((∑ g : G, ∑ b : Idx, ∑ ia : Fin m_a, F (Sum.inr (true, g, b, ia))) +
       (∑ g : G, ∑ b : Idx, ∑ ia : Fin m_a, F (Sum.inr (false, g, b, ia)))) := by
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type, Fintype.sum_bool]
    congr 1 <;>
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Fintype.sum_prod_type]
  · rw [Fintype.sum_prod_type, Fintype.sum_bool]
    congr 1 <;>
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Fintype.sum_prod_type]

private lemma sum_vertexCheck {G R : Type*} [Fintype G] [AddCommMonoid R]
    {m_a m_b : ℕ} (F : VertexCheck G m_a m_b → R) :
    (∑ v : VertexCheck G m_a m_b, F v) =
      ((∑ g : G, ∑ ia : Fin m_a, ∑ jb : Fin m_b, F (true, true, g, ia, jb)) +
       (∑ g : G, ∑ ia : Fin m_a, ∑ jb : Fin m_b, F (true, false, g, ia, jb))) +
      ((∑ g : G, ∑ ia : Fin m_a, ∑ jb : Fin m_b, F (false, true, g, ia, jb)) +
       (∑ g : G, ∑ ia : Fin m_a, ∑ jb : Fin m_b, F (false, false, g, ia, jb))) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  congr 1 <;>
  · rw [Fintype.sum_prod_type, Fintype.sum_bool]
    congr 1 <;>
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Fintype.sum_prod_type]

/-- Transpose adjointness `(δ₁ x) ⬝ᵥ y = x ⬝ᵥ (∂₂ y)`. -/
theorem dotProduct_d1Map_eq_b2Map {G Idx : Type*} [Group G] [Fintype G] [Fintype Idx]
    {m_a m_b : ℕ} (H_A : Matrix (Fin m_a) Idx (ZMod 3)) (H_B : Matrix (Fin m_b) Idx (ZMod 3))
    (α : Idx → G) (x : EdgeSite G Idx m_a m_b → ZMod 3) (y : FaceCheck G Idx → ZMod 3) :
    d1Map H_A H_B α x ⬝ᵥ y = x ⬝ᵥ b2Map H_A H_B α y := by
  change (∑ f : FaceCheck G Idx, d1Map H_A H_B α x f * y f) =
    ∑ s : EdgeSite G Idx m_a m_b, x s * b2Map H_A H_B α y s
  rw [sum_faceCheck, sum_edgeSite]
  dsimp only [d1Map, b2Map, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [sub_eq_add_neg, add_mul, neg_mul, mul_neg,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
  have ht1 :
      (∑ g : G, ∑ a : Idx, ∑ b : Idx, ∑ jb : Fin m_b,
        H_B jb b * x (Sum.inl (false, g, a, jb)) * y (g, a, b)) =
      ∑ g : G, ∑ a : Idx, ∑ jb : Fin m_b, ∑ b : Idx,
        x (Sum.inl (false, g, a, jb)) * (H_B jb b * y (g, a, b)) := by
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun jb _ => Finset.sum_congr rfl fun b _ => by ring
  have ht2 :
      (∑ g : G, ∑ a : Idx, ∑ b : Idx, ∑ jb : Fin m_b,
        H_B jb b * x (Sum.inl (true, g * α b, a, jb)) * y (g, a, b)) =
      ∑ g₁ : G, ∑ a : Idx, ∑ jb : Fin m_b, ∑ b : Idx,
        x (Sum.inl (true, g₁, a, jb)) * (H_B jb b * y (g₁ * (α b)⁻¹, a, b)) := by
    conv_lhs => arg 2; ext g; rw [Finset.sum_comm]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    have hshift : ∀ b : Idx,
        (∑ g : G, ∑ a : Idx, ∑ jb : Fin m_b,
          H_B jb b * x (Sum.inl (true, g * α b, a, jb)) * y (g, a, b)) =
        ∑ g₁ : G, ∑ a : Idx, ∑ jb : Fin m_b,
          x (Sum.inl (true, g₁, a, jb)) * (H_B jb b * y (g₁ * (α b)⁻¹, a, b)) := by
      intro b
      rw [← Equiv.sum_comp (Equiv.mulRight (α b)⁻¹)]
      refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun jb _ => ?_
      change H_B jb b * x (Sum.inl (true, g₁ * (α b)⁻¹ * α b, a, jb)) * y (g₁ * (α b)⁻¹, a, b) = _
      rw [inv_mul_cancel_right]
      ring
    simp_rw [hshift]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun g₁ _ => ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have ht3 :
      (∑ g : G, ∑ a : Idx, ∑ b : Idx, ∑ ia : Fin m_a,
        H_A ia a * x (Sum.inr (false, g, b, ia)) * y (g, a, b)) =
      ∑ g : G, ∑ b : Idx, ∑ ia : Fin m_a, ∑ a : Idx,
        x (Sum.inr (false, g, b, ia)) * (H_A ia a * y (g, a, b)) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ia _ => Finset.sum_congr rfl fun a _ => by ring
  have ht4 :
      (∑ g : G, ∑ a : Idx, ∑ b : Idx, ∑ ia : Fin m_a,
        H_A ia a * x (Sum.inr (true, α a * g, b, ia)) * y (g, a, b)) =
      ∑ g₁ : G, ∑ b : Idx, ∑ ia : Fin m_a, ∑ a : Idx,
        x (Sum.inr (true, g₁, b, ia)) * (H_A ia a * y ((α a)⁻¹ * g₁, a, b)) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    have hshift : ∀ a : Idx,
        (∑ g : G, ∑ b : Idx, ∑ ia : Fin m_a,
          H_A ia a * x (Sum.inr (true, α a * g, b, ia)) * y (g, a, b)) =
        ∑ g₁ : G, ∑ b : Idx, ∑ ia : Fin m_a,
          x (Sum.inr (true, g₁, b, ia)) * (H_A ia a * y ((α a)⁻¹ * g₁, a, b)) := by
      intro a
      rw [← Equiv.sum_comp (Equiv.mulLeft (α a)⁻¹)]
      refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun ia _ => ?_
      change H_A ia a * x (Sum.inr (true, α a * ((α a)⁻¹ * g₁), b, ia)) * y ((α a)⁻¹ * g₁, a, b) = _
      rw [mul_inv_cancel_left]
      ring
    simp_rw [hshift]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun g₁ _ => ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  rw [ht1, ht2, ht3, ht4]
  abel

/-- Transpose adjointness `(δ₀ u) ⬝ᵥ x = u ⬝ᵥ (∂₁ x)`. -/
theorem dotProduct_d0Map_eq_b1Map {G Idx : Type*} [Group G] [Fintype G] [Fintype Idx]
    {m_a m_b : ℕ} (H_A : Matrix (Fin m_a) Idx (ZMod 3)) (H_B : Matrix (Fin m_b) Idx (ZMod 3))
    (α : Idx → G) (u : VertexCheck G m_a m_b → ZMod 3) (x : EdgeSite G Idx m_a m_b → ZMod 3) :
    d0Map H_A H_B α u ⬝ᵥ x = u ⬝ᵥ b1Map H_A H_B α x := by
  change (∑ s : EdgeSite G Idx m_a m_b, d0Map H_A H_B α u s * x s) =
    ∑ v : VertexCheck G m_a m_b, u v * b1Map H_A H_B α x v
  rw [sum_edgeSite, sum_vertexCheck]
  dsimp only [d0Map, b1Map, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Finset.sum_mul, sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_mul,
    Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hL_shift : ∀ j : Bool,
      (∑ g : G, ∑ a : Idx, ∑ jb : Fin m_b, ∑ ia : Fin m_a,
        H_A ia a * u (true, j, α a * g, ia, jb) * x (Sum.inl (j, g, a, jb))) =
      ∑ g₁ : G, ∑ ia : Fin m_a, ∑ jb : Fin m_b, ∑ a : Idx,
        u (true, j, g₁, ia, jb) * (H_A ia a * x (Sum.inl (j, (α a)⁻¹ * g₁, a, jb))) := by
    intro j
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    have h1 : ∀ a : Idx,
        (∑ g : G, ∑ jb : Fin m_b, ∑ ia : Fin m_a,
          H_A ia a * u (true, j, α a * g, ia, jb) * x (Sum.inl (j, g, a, jb))) =
        ∑ g₁ : G, ∑ ia : Fin m_a, ∑ jb : Fin m_b,
          u (true, j, g₁, ia, jb) * (H_A ia a * x (Sum.inl (j, (α a)⁻¹ * g₁, a, jb))) := by
      intro a
      rw [← Equiv.sum_comp (Equiv.mulLeft (α a)⁻¹)]
      refine Finset.sum_congr rfl fun g₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ia _ => Finset.sum_congr rfl fun jb _ => ?_
      change H_A ia a * u (true, j, α a * ((α a)⁻¹ * g₁), ia, jb) *
        x (Sum.inl (j, (α a)⁻¹ * g₁, a, jb)) = _
      rw [mul_inv_cancel_left]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun g₁ _ => ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun ia _ => ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have hL_id : ∀ j : Bool,
      (∑ g : G, ∑ a : Idx, ∑ jb : Fin m_b, ∑ ia : Fin m_a,
        H_A ia a * u (false, j, g, ia, jb) * x (Sum.inl (j, g, a, jb))) =
      ∑ g : G, ∑ ia : Fin m_a, ∑ jb : Fin m_b, ∑ a : Idx,
        u (false, j, g, ia, jb) * (H_A ia a * x (Sum.inl (j, g, a, jb))) := by
    intro j
    refine Finset.sum_congr rfl fun g _ => ?_
    have hswap : ∀ a : Idx,
        (∑ jb : Fin m_b, ∑ ia : Fin m_a,
          H_A ia a * u (false, j, g, ia, jb) * x (Sum.inl (j, g, a, jb))) =
        ∑ ia : Fin m_a, ∑ jb : Fin m_b,
          u (false, j, g, ia, jb) * (H_A ia a * x (Sum.inl (j, g, a, jb))) := by
      intro a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ia _ => Finset.sum_congr rfl fun jb _ => by ring
    simp_rw [hswap]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun ia _ => ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have hR_shift : ∀ i : Bool,
      (∑ g : G, ∑ b : Idx, ∑ ia : Fin m_a, ∑ jb : Fin m_b,
        H_B jb b * u (i, true, g * α b, ia, jb) * x (Sum.inr (i, g, b, ia))) =
      ∑ g₁ : G, ∑ ia : Fin m_a, ∑ jb : Fin m_b, ∑ b : Idx,
        u (i, true, g₁, ia, jb) * (H_B jb b * x (Sum.inr (i, g₁ * (α b)⁻¹, b, ia))) := by
    intro i
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    have h1 : ∀ b : Idx,
        (∑ g : G, ∑ ia : Fin m_a, ∑ jb : Fin m_b,
          H_B jb b * u (i, true, g * α b, ia, jb) * x (Sum.inr (i, g, b, ia))) =
        ∑ g₁ : G, ∑ ia : Fin m_a, ∑ jb : Fin m_b,
          u (i, true, g₁, ia, jb) * (H_B jb b * x (Sum.inr (i, g₁ * (α b)⁻¹, b, ia))) := by
      intro b
      rw [← Equiv.sum_comp (Equiv.mulRight (α b)⁻¹)]
      refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun ia _ =>
        Finset.sum_congr rfl fun jb _ => ?_
      change H_B jb b * u (i, true, g₁ * (α b)⁻¹ * α b, ia, jb) *
        x (Sum.inr (i, g₁ * (α b)⁻¹, b, ia)) = _
      rw [inv_mul_cancel_right]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun g₁ _ => ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun ia _ => ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have hR_id : ∀ i : Bool,
      (∑ g : G, ∑ b : Idx, ∑ ia : Fin m_a, ∑ jb : Fin m_b,
        H_B jb b * u (i, false, g, ia, jb) * x (Sum.inr (i, g, b, ia))) =
      ∑ g : G, ∑ ia : Fin m_a, ∑ jb : Fin m_b, ∑ b : Idx,
        u (i, false, g, ia, jb) * (H_B jb b * x (Sum.inr (i, g, b, ia))) := by
    intro i
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun ia _ => ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun jb _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hL_shift true, hL_shift false, hL_id true, hL_id false,
      hR_shift true, hR_shift false, hR_id true, hR_id false]
  abel

/-- Chain complex property `∂₁ ∘ ∂₂ = 0` (`H_X H_Zᵀ = 0`), deduced from `δ₁ ∘ δ₀ = 0` by adjointness. -/
theorem b1Map_comp_b2Map {G Idx : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype Idx]
    {m_a m_b : ℕ} (H_A : Matrix (Fin m_a) Idx (ZMod 3)) (H_B : Matrix (Fin m_b) Idx (ZMod 3))
    (α : Idx → G) :
    (b1Map H_A H_B α).comp (b2Map H_A H_B α) = 0 := by
  apply LinearMap.ext
  intro y
  ext v
  have hdot := dotProduct_d0Map_eq_b1Map H_A H_B α (Pi.single v 1) (b2Map H_A H_B α y)
  have hdot2 := dotProduct_d1Map_eq_b2Map H_A H_B α (d0Map H_A H_B α (Pi.single v 1)) y
  have hzero : d1Map H_A H_B α (d0Map H_A H_B α (Pi.single v 1)) = 0 :=
    LinearMap.congr_fun (d1Map_comp_d0Map H_A H_B α) (Pi.single v 1)
  rw [hzero, zero_dotProduct] at hdot2
  rw [← hdot2] at hdot
  simpa [LinearMap.comp_apply] using hdot.symm

/-- Linear CSS logical qutrit rate `k ≥ |X₁| / 8`: at `(m_a, m_b) = (64 u, 192 u)` and
`|Idx| = 256 u`, `|X₁| = 131072 u² |G|`, `|X₂| = 65536 u² |G|`, `|X₀| = 49152 u² |G|`, so
`|X₁| ≤ 8 * (finrank (ker δ₁) - finrank (range δ₀))`. -/
theorem css_logical_dim_ge_div_eight {G Idx : Type} [Group G] [Fintype G]
    [Fintype Idx] {u : ℕ} (hcard : Fintype.card Idx = 256 * u)
    (H_A : Matrix (Fin (64 * u)) Idx (ZMod 3))
    (H_B : Matrix (Fin (192 * u)) Idx (ZMod 3)) (α : Idx → G) :
    LinearMap.range (d0Map H_A H_B α) ≤ LinearMap.ker (d1Map H_A H_B α) ∧
    Fintype.card (EdgeSite G Idx (64 * u) (192 * u)) ≤
      8 * (Module.finrank (ZMod 3) ↥(LinearMap.ker (d1Map H_A H_B α)) -
           Module.finrank (ZMod 3) ↥(LinearMap.range (d0Map H_A H_B α))) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact LinearMap.congr_fun (d1Map_comp_d0Map H_A H_B α) w
  · have hc1 : Fintype.card (EdgeSite G Idx (64 * u) (192 * u)) =
        131072 * (u * u * Fintype.card G) := by
      simp only [EdgeSite, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin, hcard]
      ring
    have hc2 : Fintype.card (FaceCheck G Idx) = 65536 * (u * u * Fintype.card G) := by
      simp only [FaceCheck, Fintype.card_prod, hcard]
      ring
    have hc0 : Fintype.card (VertexCheck G (64 * u) (192 * u)) =
        49152 * (u * u * Fintype.card G) := by
      simp only [VertexCheck, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      ring
    have hrk1 := LinearMap.finrank_range_add_finrank_ker (d1Map H_A H_B α)
    rw [Module.finrank_pi] at hrk1
    have hle2 : Module.finrank (ZMod 3) ↥(LinearMap.range (d1Map H_A H_B α)) ≤
        Fintype.card (FaceCheck G Idx) := by
      calc
        Module.finrank (ZMod 3) ↥(LinearMap.range (d1Map H_A H_B α))
          ≤ Module.finrank (ZMod 3) (FaceCheck G Idx → ZMod 3) := Submodule.finrank_le _
        _ = Fintype.card (FaceCheck G Idx) := Module.finrank_pi _
    have hrk0 := LinearMap.finrank_range_add_finrank_ker (d0Map H_A H_B α)
    rw [Module.finrank_pi] at hrk0
    rw [hc1] at hrk1 ⊢
    rw [hc2] at hle2
    rw [hc0] at hrk0
    omega

end TruthMines.Results.TwoSidedNLTM
