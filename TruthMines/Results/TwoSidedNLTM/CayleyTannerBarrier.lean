/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TwoSidedNLTM.CayleyTannerExpansion

/-!
# Dual Boundary Expansion and Linear Qutrit Pauli Energy Barrier on `SL₃(𝔽_p)`

Completes Dinur–Hsieh–Lin–Vidick (`arXiv:2206.07750`, Theorem 3.8) over `ZMod 3` by reducing
small-set `∂₁`-boundary expansion of `X(G², C_A, C_B)` to small-set `δ₁`-co-boundary expansion of
the dual complex `X(G², C_A^⊥, C_B^⊥)`, and derives the uniform linear single-site qutrit Pauli
energy barrier `B_{n} ≥ barrierConst · n` (Wei–Han–Li–Liu `arXiv:2609.40220v1`, Proposition 17).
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

/-! ## 1. Cardinality Lower Bound `p ≤ |SL₃(𝔽_p)|` and Vertex Block Weights -/

/-- Elementary lower bound `p ≤ |SL₃(𝔽_p)|` via injective off-diagonal transvections `I + a E_{0,1}`. -/
theorem prime_le_card_sl3fp (p : ℕ) [Fact p.Prime] :
    p ≤ Fintype.card (SL3Fp p) := by
  have hinj : Function.Injective (fun a : ZMod p => elemSL3 (ZMod p) 0 1 (by decide) a) := by
    intro a b hab
    have hmat : elemMat (ZMod p) 0 1 a 0 1 = elemMat (ZMod p) 0 1 b 0 1 := by
      have h1 := congrArg Subtype.val hab
      exact congrFun (congrFun h1 0) 1
    simpa [elemMat] using hmat
  have hle := Fintype.card_le_of_injective _ hinj
  simpa [ZMod.card p] using hle

/-- Projection from a `VertexCheck` coordinate to its geometric `VertexBlock`. -/
def vertexCheckBlock {G : Type*} {m_a m_b : ℕ} : VertexCheck G m_a m_b → VertexBlock G
  | (i, j, g, _, _) => (i, j, g)

theorem vertexBlockWt_le_vecWt {G : Type*} [Fintype G] [DecidableEq G] {m_a m_b : ℕ}
    (z : VertexCheck G m_a m_b → ZMod 3) :
    vertexBlockWt z ≤ vecWt z := by
  unfold vertexBlockWt vecWt
  have hsub :
      (Finset.univ.filter fun v : VertexBlock G =>
        (fun p : Fin m_a × Fin m_b => z (v.1, v.2.1, v.2.2, p.1, p.2)) ≠ 0) ⊆
      (Finset.univ.filter fun q : VertexCheck G m_a m_b => z q ≠ 0).image vertexCheckBlock := by
    intro ⟨i, j, g⟩ hv
    rw [Finset.mem_filter] at hv
    rw [Finset.mem_image]
    have hne : ∃ p : Fin m_a × Fin m_b, z (i, j, g, p.1, p.2) ≠ 0 := by
      by_contra h; push Not at h; exact hv.2 (funext h)
    obtain ⟨⟨ia, jb⟩, hnz⟩ := hne
    exact ⟨(i, j, g, ia, jb), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- `{0, 1}` indicator of a nonzero vertex block `(i, j, v)`. -/
def indV {G : Type*} {m_a m_b : ℕ}
    (z : VertexCheck G m_a m_b → ZMod 3) (i j : Bool) (v : G) : ℝ :=
  if (fun p : Fin m_a × Fin m_b => z (i, j, v, p.1, p.2)) ≠ 0 then 1 else 0

theorem indV_nonneg {G : Type*} {m_a m_b : ℕ}
    (z : VertexCheck G m_a m_b → ZMod 3) (i j : Bool) (v : G) :
    0 ≤ indV z i j v := by
  unfold indV; split_ifs <;> norm_num

theorem sum_indV_eq_vertexBlockWt {G : Type*} [Fintype G] [DecidableEq G] {m_a m_b : ℕ}
    (z : VertexCheck G m_a m_b → ZMod 3) :
    (∑ v : G, indV z false false v) + (∑ v : G, indV z true false v) +
    (∑ v : G, indV z false true v) + (∑ v : G, indV z true true v) = (vertexBlockWt z : ℝ) := by
  unfold vertexBlockWt
  rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have hcast : ∀ (i j : Bool) (v : G)
      [Decidable ((fun p : Fin m_a × Fin m_b => z (i, j, v, p.1, p.2)) ≠ 0)],
      ((if (fun p : Fin m_a × Fin m_b => z (i, j, v, p.1, p.2)) ≠ 0 then (1 : ℕ) else 0 : ℕ) : ℝ) =
        indV z i j v := by
    intro i j v _; unfold indV; split_ifs <;> simp
  simp_rw [hcast]
  ring

/-! ## 2. Constructive Local-Square Guess Operators and Coset `∂₂`-Minimality -/

/-- Constructive `R`-side local face guess around a vertex. -/
def localGuessR {Idx : Type*} [Fintype Idx] {m_a m_b : ℕ}
    (H_A : Matrix (Fin m_a) Idx (ZMod 3)) (H_B : Matrix (Fin m_b) Idx (ZMod 3))
    (R_A : Matrix Idx (Fin m_a) (ZMod 3)) (R_B : Matrix Idx (Fin m_b) (ZMod 3))
    (u₁ : Matrix (Fin m_a) Idx (ZMod 3)) (u₂ : Matrix Idx (Fin m_b) (ZMod 3)) :
    Matrix Idx Idx (ZMod 3) :=
  if u₁ * H_B.transpose = H_A * u₂ then
    R_A * u₁ + u₂ * R_B.transpose - R_A * (H_A * u₂) * R_B.transpose
  else
    R_A * u₁

/-- Constructive `L`-side local face guess around a vertex. -/
def localGuessL {Idx : Type*} [Fintype Idx] {m_a m_b : ℕ}
    (H_A : Matrix (Fin m_a) Idx (ZMod 3)) (H_B : Matrix (Fin m_b) Idx (ZMod 3))
    (R_A : Matrix Idx (Fin m_a) (ZMod 3)) (R_B : Matrix Idx (Fin m_b) (ZMod 3))
    (u₁ : Matrix (Fin m_a) Idx (ZMod 3)) (u₂ : Matrix Idx (Fin m_b) (ZMod 3)) :
    Matrix Idx Idx (ZMod 3) :=
  if u₁ * H_B.transpose = H_A * u₂ then
    R_A * u₁ + u₂ * R_B.transpose - R_A * (H_A * u₂) * R_B.transpose
  else
    u₂ * R_B.transpose

theorem mul_localGuessR {Idx : Type*} [Fintype Idx] {m_a m_b : ℕ}
    (H_A : Matrix (Fin m_a) Idx (ZMod 3)) (H_B : Matrix (Fin m_b) Idx (ZMod 3))
    (R_A : Matrix Idx (Fin m_a) (ZMod 3)) (R_B : Matrix Idx (Fin m_b) (ZMod 3))
    (hRA : H_A * R_A = 1)
    (u₁ : Matrix (Fin m_a) Idx (ZMod 3)) (u₂ : Matrix Idx (Fin m_b) (ZMod 3)) :
    H_A * localGuessR H_A H_B R_A R_B u₁ u₂ = u₁ := by
  unfold localGuessR
  split_ifs
  · calc
      H_A * (R_A * u₁ + u₂ * R_B.transpose - R_A * (H_A * u₂) * R_B.transpose)
        = (H_A * R_A) * u₁ + (H_A * u₂) * R_B.transpose -
            (H_A * R_A) * (H_A * u₂) * R_B.transpose := by
            simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_assoc]
      _ = u₁ := by rw [hRA, Matrix.one_mul, Matrix.one_mul]; abel
  · rw [← Matrix.mul_assoc, hRA, Matrix.one_mul]

theorem localGuessL_mul_transpose {Idx : Type*} [Fintype Idx] {m_a m_b : ℕ}
    (H_A : Matrix (Fin m_a) Idx (ZMod 3)) (H_B : Matrix (Fin m_b) Idx (ZMod 3))
    (R_A : Matrix Idx (Fin m_a) (ZMod 3)) (R_B : Matrix Idx (Fin m_b) (ZMod 3))
    (hRB : H_B * R_B = 1)
    (u₁ : Matrix (Fin m_a) Idx (ZMod 3)) (u₂ : Matrix Idx (Fin m_b) (ZMod 3)) :
    localGuessL H_A H_B R_A R_B u₁ u₂ * H_B.transpose = u₂ := by
  have hRBt : R_B.transpose * H_B.transpose = 1 := by
    rw [← Matrix.transpose_mul, hRB, Matrix.transpose_one]
  unfold localGuessL
  split_ifs with hcompat
  · calc
      (R_A * u₁ + u₂ * R_B.transpose - R_A * (H_A * u₂) * R_B.transpose) * H_B.transpose
        = R_A * (u₁ * H_B.transpose) + u₂ * (R_B.transpose * H_B.transpose) -
            R_A * (H_A * u₂) * (R_B.transpose * H_B.transpose) := by
            simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
      _ = u₂ := by rw [hRBt, hcompat, Matrix.mul_one, Matrix.mul_one]; abel
  · rw [Matrix.mul_assoc, hRBt, Matrix.mul_one]

theorem localGuessL_eq_localGuessR {Idx : Type*} [Fintype Idx] {m_a m_b : ℕ}
    (H_A : Matrix (Fin m_a) Idx (ZMod 3)) (H_B : Matrix (Fin m_b) Idx (ZMod 3))
    (R_A : Matrix Idx (Fin m_a) (ZMod 3)) (R_B : Matrix Idx (Fin m_b) (ZMod 3))
    {u₁ : Matrix (Fin m_a) Idx (ZMod 3)} {u₂ : Matrix Idx (Fin m_b) (ZMod 3)}
    (hcompat : u₁ * H_B.transpose = H_A * u₂) :
    localGuessL H_A H_B R_A R_B u₁ u₂ = localGuessR H_A H_B R_A R_B u₁ u₂ := by
  unfold localGuessL localGuessR
  simp [hcompat]

theorem localGuess_zero {Idx : Type*} [Fintype Idx] {m_a m_b : ℕ}
    (H_A : Matrix (Fin m_a) Idx (ZMod 3)) (H_B : Matrix (Fin m_b) Idx (ZMod 3))
    (R_A : Matrix Idx (Fin m_a) (ZMod 3)) (R_B : Matrix Idx (Fin m_b) (ZMod 3))
    {u₁ : Matrix (Fin m_a) Idx (ZMod 3)} {u₂ : Matrix Idx (Fin m_b) (ZMod 3)}
    (hu₁ : u₁ = 0) (hu₂ : u₂ = 0) :
    localGuessL H_A H_B R_A R_B u₁ u₂ = 0 ∧ localGuessR H_A H_B R_A R_B u₁ u₂ = 0 := by
  subst hu₁; subst hu₂
  unfold localGuessL localGuessR
  simp

/-- Minimum `edgeBlockWt` across the `∂₂`-coset `x + range ∂₂`. -/
def cosetBlockWtB2 {G Idx : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype Idx] [DecidableEq Idx] {m_a m_b : ℕ}
    (H_A : Matrix (Fin m_a) Idx (ZMod 3)) (H_B : Matrix (Fin m_b) Idx (ZMod 3))
    (α : Idx → G) (x : EdgeSite G Idx m_a m_b → ZMod 3) : ℕ :=
  Nat.find (⟨edgeBlockWt x, 0, by simp⟩ :
    ∃ k : ℕ, ∃ y : FaceCheck G Idx → ZMod 3,
      edgeBlockWt (x + b2Map H_A H_B α y) = k)

theorem cosetBlockWtB2_le_add {G Idx : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype Idx] [DecidableEq Idx] {m_a m_b : ℕ}
    (H_A : Matrix (Fin m_a) Idx (ZMod 3)) (H_B : Matrix (Fin m_b) Idx (ZMod 3))
    (α : Idx → G) (x : EdgeSite G Idx m_a m_b → ZMod 3)
    (y : FaceCheck G Idx → ZMod 3) :
    cosetBlockWtB2 H_A H_B α x ≤ edgeBlockWt (x + b2Map H_A H_B α y) :=
  Nat.find_min' _ ⟨y, rfl⟩

theorem cosetBlockWtD0_le_add {G Idx : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype Idx] [DecidableEq Idx] {m_a m_b : ℕ}
    (H_A : Matrix (Fin m_a) Idx (ZMod 3)) (H_B : Matrix (Fin m_b) Idx (ZMod 3))
    (α : Idx → G) (x : EdgeSite G Idx m_a m_b → ZMod 3)
    (u : VertexCheck G m_a m_b → ZMod 3) :
    cosetBlockWtD0 H_A H_B α x ≤ edgeBlockWt (x + d0Map H_A H_B α u) :=
  Nat.find_min' _ ⟨u, rfl⟩

theorem exists_cosetMinimalB2 {G Idx : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype Idx] [DecidableEq Idx] {m_a m_b : ℕ}
    (H_A : Matrix (Fin m_a) Idx (ZMod 3)) (H_B : Matrix (Fin m_b) Idx (ZMod 3))
    (α : Idx → G) (x : EdgeSite G Idx m_a m_b → ZMod 3) :
    ∃ y : FaceCheck G Idx → ZMod 3,
      edgeBlockWt (x + b2Map H_A H_B α y) = cosetBlockWtB2 H_A H_B α x ∧
      (∀ y' : FaceCheck G Idx → ZMod 3,
        cosetBlockWtB2 H_A H_B α x ≤ edgeBlockWt ((x + b2Map H_A H_B α y) + b2Map H_A H_B α y')) ∧
      b1Map H_A H_B α (x + b2Map H_A H_B α y) = b1Map H_A H_B α x := by
  obtain ⟨y, hy⟩ := Nat.find_spec (⟨edgeBlockWt x, 0, by simp⟩ :
    ∃ k : ℕ, ∃ y : FaceCheck G Idx → ZMod 3,
      edgeBlockWt (x + b2Map H_A H_B α y) = k)
  refine ⟨y, hy, ?_, ?_⟩
  · intro y'
    have hrw : (x + b2Map H_A H_B α y) + b2Map H_A H_B α y' =
        x + b2Map H_A H_B α (y + y') := by rw [map_add, add_assoc]
    rw [hrw]
    exact Nat.find_min' _ ⟨y + y', rfl⟩
  · rw [map_add]
    have hz : b1Map H_A H_B α (b2Map H_A H_B α y) = 0 :=
      LinearMap.congr_fun (b1Map_comp_b2Map H_A H_B α) y
    rw [hz, add_zero]

/-! ## 3. DHLV Theorem 3.8 Over `ZMod 3`: Coset Small-Set Boundary Expansion -/

/-- Explicit positive small-set boundary-expansion radius constant
`α_bnd = coExpRadius / (4 · walkDelta)`. -/
def bndExpRadius : ℝ := coExpRadius / (4 * (walkDelta : ℝ))

/-- Explicit positive small-set boundary-expansion slope constant
`β_bnd = (walkDelta² + walkDelta + walkDelta³ / coExpSlope)⁻¹`. -/
def bndExpSlope : ℝ :=
  ((walkDelta : ℝ) ^ 2 + (walkDelta : ℝ) + (walkDelta : ℝ) ^ 3 / coExpSlope)⁻¹

theorem bndExpRadius_pos : 0 < bndExpRadius := by
  unfold bndExpRadius
  exact div_pos coExpRadius_pos (mul_pos (by norm_num) walkDelta_pos)

theorem bndExpSlope_pos : 0 < bndExpSlope := by
  unfold bndExpSlope
  have h1 : 0 < (walkDelta : ℝ) := walkDelta_pos
  have h2 : 0 < coExpSlope := coExpSlope_pos
  positivity

theorem walkDelta_ge_one : (1 : ℝ) ≤ (walkDelta : ℝ) := by
  have h : 0 < walkDelta := Nat.cast_pos.mp walkDelta_pos
  exact_mod_cast Nat.succ_le_of_lt h

private lemma ind_zero_of_sum_zero {Idx : Type*} [Fintype Idx] (f g : Idx → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hsum : (∑ i : Idx, f i) + (∑ i : Idx, g i) = 0) :
    (∀ i, f i = 0) ∧ (∀ i, g i = 0) := by
  have hs1 : (∑ i : Idx, f i) = 0 := by
    have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hf i
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hg i
    linarith
  have hs2 : (∑ i : Idx, g i) = 0 := by linarith
  refine ⟨?_, ?_⟩
  · intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hf k).mp hs1 i (Finset.mem_univ i)
  · intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hg k).mp hs2 i (Finset.mem_univ i)

private lemma deg_ge_one_of_ne_zero {Idx : Type*} [Fintype Idx] (f g : Idx → ℝ)
    (hf01 : ∀ i, f i = 0 ∨ f i = 1) (hg01 : ∀ i, g i = 0 ∨ g i = 1)
    (hne : (∑ i : Idx, f i) + (∑ i : Idx, g i) ≠ 0) :
    1 ≤ (∑ i : Idx, f i) + (∑ i : Idx, g i) := by
  have hf_nn : ∀ i, 0 ≤ f i := fun i => by
    cases hf01 i with
    | inl h => rw [h]
    | inr h => rw [h]; norm_num
  have hg_nn : ∀ i, 0 ≤ g i := fun i => by
    cases hg01 i with
    | inl h => rw [h]
    | inr h => rw [h]; norm_num
  by_cases hex1 : ∃ i : Idx, f i = 1
  · obtain ⟨i₀, hi₀⟩ := hex1
    have hle1 : f i₀ ≤ ∑ i : Idx, f i :=
      Finset.single_le_sum (fun i _ => hf_nn i) (Finset.mem_univ i₀)
    have hg0 : 0 ≤ ∑ i : Idx, g i := Finset.sum_nonneg fun i _ => hg_nn i
    linarith
  · push Not at hex1
    have hf_all0 : ∀ i, f i = 0 := fun i => (hf01 i).resolve_right (hex1 i)
    have hex2 : ∃ j : Idx, g j = 1 := by
      by_contra hno; push Not at hno
      have hg_all0 : ∀ j, g j = 0 := fun j => (hg01 j).resolve_right (hno j)
      apply hne; simp [hf_all0, hg_all0]
    obtain ⟨j₀, hj₀⟩ := hex2
    have hle2 : g j₀ ≤ ∑ j : Idx, g j :=
      Finset.single_le_sum (fun j _ => hg_nn j) (Finset.mem_univ j₀)
    have hf0 : 0 ≤ ∑ i : Idx, f i := Finset.sum_nonneg fun i _ => hf_nn i
    linarith

/-- Group-generic primal-dual cochain reduction of DHLV Theorem 3.8:
for any finite group `G`, walk `α : WalkIdx → G`, inner code pair `P`, and 1-chain `c₁`, there
exists a dual 1-cochain `c1_dual` whose block weight and dual coboundary face weight are controlled
by `edgeBlockWt c₁` and `vertexBlockWt (b1Map c₁)`, and any `d0Map_dual` decomposition of `c1_dual`
lifts back to a primal 2-chain `c₂` controlling `edgeBlockWt (c₁ + b2Map (-c₂))`. -/
theorem exists_dual_cochain_reduction {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {m_a m_b : ℕ} (P : TernaryInnerCodePair WalkIdx m_a m_b)
    (α : WalkIdx → G) (c₁ : EdgeSite G WalkIdx m_a m_b → ZMod 3) :
    ∃ c1_dual : EdgeSite G WalkIdx m_b m_a → ZMod 3,
      (edgeBlockWt c1_dual : ℝ) ≤ 4 * (walkDelta : ℝ) * (edgeBlockWt c₁ : ℝ) ∧
      (faceWt (d1Map P.dual.H_A P.dual.H_B α c1_dual) : ℝ) ≤
        (walkDelta : ℝ) ^ 2 * (vertexBlockWt (b1Map P.H_A P.H_B α c₁) : ℝ) ∧
      ∀ (c11_dual : EdgeSite G WalkIdx m_b m_a → ZMod 3)
        (c0_dual : VertexCheck G m_b m_a → ZMod 3),
        c1_dual = c11_dual + d0Map P.dual.H_A P.dual.H_B α c0_dual →
        ∃ c₂ : FaceCheck G WalkIdx → ZMod 3,
          (edgeBlockWt (c₁ + b2Map P.H_A P.H_B α (-c₂)) : ℝ) ≤
            ((walkDelta : ℝ) ^ 2 + (walkDelta : ℝ)) *
              (vertexBlockWt (b1Map P.H_A P.H_B α c₁) : ℝ) +
            (walkDelta : ℝ) * (edgeBlockWt c11_dual : ℝ) := by
  let Δ : ℝ := (walkDelta : ℝ)
  let c₀ := b1Map P.H_A P.H_B α c₁
  obtain ⟨R_A, hR_A⟩ := exists_rightInverse_matrix P.H_A P.surj_H_A
  obtain ⟨R_B, hR_B⟩ := exists_rightInverse_matrix P.H_B P.surj_H_B
  obtain ⟨L_Ap, hL_Ap, _⟩ := exists_leftInverse_transpose_matrix P.H_A_perp P.surj_H_A_perp
  obtain ⟨L_Bp, hL_Bp, _⟩ := exists_leftInverse_transpose_matrix P.H_B_perp P.surj_H_B_perp
  have hker_A : LinearMap.ker P.H_A.mulVecLin = LinearMap.range P.H_A_perp.transpose.mulVecLin :=
    ker_eq_range_transpose_of_surj_ortho P.H_A P.H_A_perp P.h_dim P.surj_H_A P.surj_H_A_perp P.dual_A
  have hker_B : LinearMap.ker P.H_B.mulVecLin = LinearMap.range P.H_B_perp.transpose.mulVecLin :=
    ker_eq_range_transpose_of_surj_ortho P.H_B P.H_B_perp (by rw [Nat.add_comm]; exact P.h_dim)
      P.surj_H_B P.surj_H_B_perp P.dual_B
  have hproj_A : ∀ w : WalkIdx → ZMod 3, P.H_A *ᵥ w = 0 → P.H_A_perp.transpose *ᵥ (L_Ap *ᵥ w) = w := by
    intro w hw
    have hmem : w ∈ LinearMap.ker P.H_A.mulVecLin := hw
    rw [hker_A] at hmem
    obtain ⟨u, rfl⟩ := hmem
    change P.H_A_perp.transpose *ᵥ (L_Ap *ᵥ (P.H_A_perp.transpose *ᵥ u)) = P.H_A_perp.transpose *ᵥ u
    have hin : L_Ap *ᵥ (P.H_A_perp.transpose *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec, hL_Ap, Matrix.one_mulVec]
    rw [hin]
  have hproj_B : ∀ w : WalkIdx → ZMod 3, P.H_B *ᵥ w = 0 → P.H_B_perp.transpose *ᵥ (L_Bp *ᵥ w) = w := by
    intro w hw
    have hmem : w ∈ LinearMap.ker P.H_B.mulVecLin := hw
    rw [hker_B] at hmem
    obtain ⟨u, rfl⟩ := hmem
    change P.H_B_perp.transpose *ᵥ (L_Bp *ᵥ (P.H_B_perp.transpose *ᵥ u)) = P.H_B_perp.transpose *ᵥ u
    have hin : L_Bp *ᵥ (P.H_B_perp.transpose *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec, hL_Bp, Matrix.one_mulVec]
    rw [hin]
  -- Step 1: Local edge data and constructive square guesses at all 4 vertex parts
  let u1_00 : G → Matrix (Fin m_a) WalkIdx (ZMod 3) :=
    fun v => Matrix.of fun ia b => c₁ (Sum.inr (false, v, b, ia))
  let u2_00 : G → Matrix WalkIdx (Fin m_b) (ZMod 3) :=
    fun v => Matrix.of fun a jb => - c₁ (Sum.inl (false, v, a, jb))
  let u1_10 : G → Matrix (Fin m_a) WalkIdx (ZMod 3) :=
    fun v => Matrix.of fun ia b => - c₁ (Sum.inr (true, v, b, ia))
  let u2_10 : G → Matrix WalkIdx (Fin m_b) (ZMod 3) :=
    fun v => Matrix.of fun a jb => - c₁ (Sum.inl (false, (α a)⁻¹ * v, a, jb))
  let u1_01 : G → Matrix (Fin m_a) WalkIdx (ZMod 3) :=
    fun v => Matrix.of fun ia b => c₁ (Sum.inr (false, v * (α b)⁻¹, b, ia))
  let u2_01 : G → Matrix WalkIdx (Fin m_b) (ZMod 3) :=
    fun v => Matrix.of fun a jb => c₁ (Sum.inl (true, v, a, jb))
  let u1_11 : G → Matrix (Fin m_a) WalkIdx (ZMod 3) :=
    fun v => Matrix.of fun ia b => - c₁ (Sum.inr (true, v * (α b)⁻¹, b, ia))
  let u2_11 : G → Matrix WalkIdx (Fin m_b) (ZMod 3) :=
    fun v => Matrix.of fun a jb => c₁ (Sum.inl (true, (α a)⁻¹ * v, a, jb))
  let ML00 := fun v => localGuessL P.H_A P.H_B R_A R_B (u1_00 v) (u2_00 v)
  let MR00 := fun v => localGuessR P.H_A P.H_B R_A R_B (u1_00 v) (u2_00 v)
  let ML10 := fun v => localGuessL P.H_A P.H_B R_A R_B (u1_10 v) (u2_10 v)
  let MR10 := fun v => localGuessR P.H_A P.H_B R_A R_B (u1_10 v) (u2_10 v)
  let ML01 := fun v => localGuessL P.H_A P.H_B R_A R_B (u1_01 v) (u2_01 v)
  let MR01 := fun v => localGuessR P.H_A P.H_B R_A R_B (u1_01 v) (u2_01 v)
  let ML11 := fun v => localGuessL P.H_A P.H_B R_A R_B (u1_11 v) (u2_11 v)
  let MR11 := fun v => localGuessR P.H_A P.H_B R_A R_B (u1_11 v) (u2_11 v)
  -- Vertex discrepancy implies nonzero `c₀ = b1Map c₁` at that vertex:
  have hdisc00 : ∀ (v : G) (a b : WalkIdx), ML00 v a b - MR00 v a b ≠ 0 → indV c₀ false false v = 1 := by
    intro v a b hne
    have hvne : (fun p : Fin m_a × Fin m_b => c₀ (false, false, v, p.1, p.2)) ≠ 0 := by
      intro h0
      have hcompat : u1_00 v * P.H_B.transpose = P.H_A * u2_00 v := by
        ext ia jb
        have hz : c₀ (false, false, v, ia, jb) = 0 := congrFun h0 (ia, jb)
        change (∑ b', c₁ (Sum.inr (false, v, b', ia)) * P.H_B jb b') =
          ∑ a', P.H_A ia a' * (- c₁ (Sum.inl (false, v, a', jb)))
        change (- (∑ a', P.H_A ia a' * c₁ (Sum.inl (false, v, a', jb)))) -
          (∑ b', P.H_B jb b' * c₁ (Sum.inr (false, v, b', ia))) = 0 at hz
        have hc1 : (∑ b', c₁ (Sum.inr (false, v, b', ia)) * P.H_B jb b') =
            ∑ b', P.H_B jb b' * c₁ (Sum.inr (false, v, b', ia)) :=
          Finset.sum_congr rfl fun b' _ => mul_comm _ _
        rw [hc1]; simp only [mul_neg, Finset.sum_neg_distrib]; linear_combination -hz
      exact hne (by dsimp only [ML00, MR00]; rw [localGuessL_eq_localGuessR P.H_A P.H_B R_A R_B hcompat, sub_self])
    unfold indV; simp [hvne]
  have hdisc10 : ∀ (v : G) (a b : WalkIdx), MR10 v a b - ML10 v a b ≠ 0 → indV c₀ true false v = 1 := by
    intro v a b hne
    have hvne : (fun p : Fin m_a × Fin m_b => c₀ (true, false, v, p.1, p.2)) ≠ 0 := by
      intro h0
      have hcompat : u1_10 v * P.H_B.transpose = P.H_A * u2_10 v := by
        ext ia jb
        have hz : c₀ (true, false, v, ia, jb) = 0 := congrFun h0 (ia, jb)
        change (∑ b', (- c₁ (Sum.inr (true, v, b', ia))) * P.H_B jb b') =
          ∑ a', P.H_A ia a' * (- c₁ (Sum.inl (false, (α a')⁻¹ * v, a', jb)))
        change (∑ a', P.H_A ia a' * c₁ (Sum.inl (false, (α a')⁻¹ * v, a', jb))) -
          (∑ b', P.H_B jb b' * c₁ (Sum.inr (true, v, b', ia))) = 0 at hz
        simp only [neg_mul, mul_neg, Finset.sum_neg_distrib]
        have hc1 : (∑ b', c₁ (Sum.inr (true, v, b', ia)) * P.H_B jb b') =
            ∑ b', P.H_B jb b' * c₁ (Sum.inr (true, v, b', ia)) :=
          Finset.sum_congr rfl fun b' _ => mul_comm _ _
        rw [hc1]; linear_combination hz
      exact hne (by dsimp only [ML10, MR10]; rw [localGuessL_eq_localGuessR P.H_A P.H_B R_A R_B hcompat, sub_self])
    unfold indV; simp [hvne]
  have hdisc01 : ∀ (v : G) (a b : WalkIdx), MR01 v a b - ML01 v a b ≠ 0 → indV c₀ false true v = 1 := by
    intro v a b hne
    have hvne : (fun p : Fin m_a × Fin m_b => c₀ (false, true, v, p.1, p.2)) ≠ 0 := by
      intro h0
      have hcompat : u1_01 v * P.H_B.transpose = P.H_A * u2_01 v := by
        ext ia jb
        have hz : c₀ (false, true, v, ia, jb) = 0 := congrFun h0 (ia, jb)
        change (∑ b', c₁ (Sum.inr (false, v * (α b')⁻¹, b', ia)) * P.H_B jb b') =
          ∑ a', P.H_A ia a' * c₁ (Sum.inl (true, v, a', jb))
        change (- (∑ a', P.H_A ia a' * c₁ (Sum.inl (true, v, a', jb)))) +
          (∑ b', P.H_B jb b' * c₁ (Sum.inr (false, v * (α b')⁻¹, b', ia))) = 0 at hz
        have hc1 : (∑ b', c₁ (Sum.inr (false, v * (α b')⁻¹, b', ia)) * P.H_B jb b') =
            ∑ b', P.H_B jb b' * c₁ (Sum.inr (false, v * (α b')⁻¹, b', ia)) :=
          Finset.sum_congr rfl fun b' _ => mul_comm _ _
        rw [hc1]; linear_combination hz
      exact hne (by dsimp only [ML01, MR01]; rw [localGuessL_eq_localGuessR P.H_A P.H_B R_A R_B hcompat, sub_self])
    unfold indV; simp [hvne]
  have hdisc11 : ∀ (v : G) (a b : WalkIdx), ML11 v a b - MR11 v a b ≠ 0 → indV c₀ true true v = 1 := by
    intro v a b hne
    have hvne : (fun p : Fin m_a × Fin m_b => c₀ (true, true, v, p.1, p.2)) ≠ 0 := by
      intro h0
      have hcompat : u1_11 v * P.H_B.transpose = P.H_A * u2_11 v := by
        ext ia jb
        have hz : c₀ (true, true, v, ia, jb) = 0 := congrFun h0 (ia, jb)
        change (∑ b', (- c₁ (Sum.inr (true, v * (α b')⁻¹, b', ia))) * P.H_B jb b') =
          ∑ a', P.H_A ia a' * c₁ (Sum.inl (true, (α a')⁻¹ * v, a', jb))
        change (∑ a', P.H_A ia a' * c₁ (Sum.inl (true, (α a')⁻¹ * v, a', jb))) +
          (∑ b', P.H_B jb b' * c₁ (Sum.inr (true, v * (α b')⁻¹, b', ia))) = 0 at hz
        simp only [neg_mul, Finset.sum_neg_distrib]
        have hc1 : (∑ b', c₁ (Sum.inr (true, v * (α b')⁻¹, b', ia)) * P.H_B jb b') =
            ∑ b', P.H_B jb b' * c₁ (Sum.inr (true, v * (α b')⁻¹, b', ia)) :=
          Finset.sum_congr rfl fun b' _ => mul_comm _ _
        rw [hc1]; linear_combination -hz
      exact hne (by dsimp only [ML11, MR11]; rw [localGuessL_eq_localGuessR P.H_A P.H_B R_A R_B hcompat, sub_self])
    unfold indV; simp [hvne]
  -- Step 2: Edge differences `t2_L, t2_R` and dual 1-cochain `c1_dual`
  let t2_L : Bool → G → WalkIdx → WalkIdx → ZMod 3
    | false, g, a, b => ML10 (α a * g) a b - ML00 g a b
    | true, g₁, a, b => ML11 (α a * g₁) a b - ML01 g₁ a b
  let t2_R : Bool → G → WalkIdx → WalkIdx → ZMod 3
    | false, g, b, a => MR01 (g * α b) a b - MR00 g a b
    | true, g₁, b, a => MR11 (g₁ * α b) a b - MR10 g₁ a b
  have ht2_L_ker : ∀ (j : Bool) (g₁ : G) (a : WalkIdx), P.H_B *ᵥ (t2_L j g₁ a) = 0 := by
    intro j g₁ a
    have hmul_row : ∀ (M : Matrix WalkIdx WalkIdx (ZMod 3)) (U : Matrix WalkIdx (Fin m_b) (ZMod 3)),
        M * P.H_B.transpose = U → (P.H_B *ᵥ fun b => M a b) = fun jb => U a jb := by
      intro M U hMU
      ext jb
      have h1 := congrFun (congrFun hMU a) jb
      change (∑ b, M a b * P.H_B jb b) = U a jb at h1
      change (∑ b, P.H_B jb b * M a b) = U a jb
      rw [← h1]; refine Finset.sum_congr rfl fun b _ => mul_comm _ _
    cases j
    · have h1 := hmul_row (ML10 (α a * g₁)) (u2_10 (α a * g₁)) (localGuessL_mul_transpose P.H_A P.H_B R_A R_B hR_B _ _)
      have h2 := hmul_row (ML00 g₁) (u2_00 g₁) (localGuessL_mul_transpose P.H_A P.H_B R_A R_B hR_B _ _)
      have hsub : t2_L false g₁ a = (fun b => ML10 (α a * g₁) a b) - (fun b => ML00 g₁ a b) := rfl
      rw [hsub, Matrix.mulVec_sub, h1, h2]
      ext jb
      change u2_10 (α a * g₁) a jb - u2_00 g₁ a jb = 0
      dsimp only [u2_10, u2_00, Matrix.of_apply]
      rw [inv_mul_cancel_left, sub_self]
    · have h1 := hmul_row (ML11 (α a * g₁)) (u2_11 (α a * g₁)) (localGuessL_mul_transpose P.H_A P.H_B R_A R_B hR_B _ _)
      have h2 := hmul_row (ML01 g₁) (u2_01 g₁) (localGuessL_mul_transpose P.H_A P.H_B R_A R_B hR_B _ _)
      have hsub : t2_L true g₁ a = (fun b => ML11 (α a * g₁) a b) - (fun b => ML01 g₁ a b) := rfl
      rw [hsub, Matrix.mulVec_sub, h1, h2]
      ext jb
      change u2_11 (α a * g₁) a jb - u2_01 g₁ a jb = 0
      dsimp only [u2_11, u2_01, Matrix.of_apply]
      rw [inv_mul_cancel_left, sub_self]
  have ht2_R_ker : ∀ (i : Bool) (g₁ : G) (b : WalkIdx), P.H_A *ᵥ (t2_R i g₁ b) = 0 := by
    intro i g₁ b
    have hmul_col : ∀ (M : Matrix WalkIdx WalkIdx (ZMod 3)) (U : Matrix (Fin m_a) WalkIdx (ZMod 3)),
        P.H_A * M = U → (P.H_A *ᵥ fun a => M a b) = fun ia => U ia b := by
      intro M U hMU
      ext ia; exact congrFun (congrFun hMU ia) b
    cases i
    · have h1 := hmul_col (MR01 (g₁ * α b)) (u1_01 (g₁ * α b)) (mul_localGuessR P.H_A P.H_B R_A R_B hR_A _ _)
      have h2 := hmul_col (MR00 g₁) (u1_00 g₁) (mul_localGuessR P.H_A P.H_B R_A R_B hR_A _ _)
      have hsub : t2_R false g₁ b = (fun a => MR01 (g₁ * α b) a b) - (fun a => MR00 g₁ a b) := rfl
      rw [hsub, Matrix.mulVec_sub, h1, h2]
      ext ia
      change u1_01 (g₁ * α b) ia b - u1_00 g₁ ia b = 0
      dsimp only [u1_01, u1_00, Matrix.of_apply]
      rw [mul_inv_cancel_right, sub_self]
    · have h1 := hmul_col (MR11 (g₁ * α b)) (u1_11 (g₁ * α b)) (mul_localGuessR P.H_A P.H_B R_A R_B hR_A _ _)
      have h2 := hmul_col (MR10 g₁) (u1_10 g₁) (mul_localGuessR P.H_A P.H_B R_A R_B hR_A _ _)
      have hsub : t2_R true g₁ b = (fun a => MR11 (g₁ * α b) a b) - (fun a => MR10 g₁ a b) := rfl
      rw [hsub, Matrix.mulVec_sub, h1, h2]
      ext ia
      change u1_11 (g₁ * α b) ia b - u1_10 g₁ ia b = 0
      dsimp only [u1_11, u1_10, Matrix.of_apply]
      rw [mul_inv_cancel_right, sub_self]
  let c1_dual : EdgeSite G WalkIdx m_b m_a → ZMod 3
    | Sum.inl (j, g₁, a, jb_p) => (L_Bp *ᵥ t2_L j g₁ a) jb_p
    | Sum.inr (i, g₁, b, ia_p) => (L_Ap *ᵥ t2_R i g₁ b) ia_p
  have hc1_dual_L : ∀ (j : Bool) (g₁ : G) (a : WalkIdx),
      (P.H_B_perp.transpose *ᵥ fun jb_p => c1_dual (Sum.inl (j, g₁, a, jb_p))) = t2_L j g₁ a :=
    fun j g₁ a => hproj_B (t2_L j g₁ a) (ht2_L_ker j g₁ a)
  have hc1_dual_R : ∀ (i : Bool) (g₁ : G) (b : WalkIdx),
      (P.H_A_perp.transpose *ᵥ fun ia_p => c1_dual (Sum.inr (i, g₁, b, ia_p))) = t2_R i g₁ b :=
    fun i g₁ b => hproj_A (t2_R i g₁ b) (ht2_R_ker i g₁ b)
  -- Bound `edgeBlockWt c1_dual ≤ 4 * Δ * edgeBlockWt c₁`:
  have hwt_c1_dual : (edgeBlockWt c1_dual : ℝ) ≤ 4 * Δ * (edgeBlockWt c₁ : ℝ) := by
    let act00 : G → ℝ := fun v => if deg00 c₁ v ≠ 0 then 1 else 0
    let act10 : G → ℝ := fun v => if deg10 α c₁ v ≠ 0 then 1 else 0
    let act01 : G → ℝ := fun v => if deg01 α c₁ v ≠ 0 then 1 else 0
    let act11 : G → ℝ := fun v => if deg11 α c₁ v ≠ 0 then 1 else 0
    have hact_nn : ∀ v : G, 0 ≤ act00 v ∧ 0 ≤ act10 v ∧ 0 ≤ act01 v ∧ 0 ≤ act11 v := by
      intro v; dsimp only [act00, act10, act01, act11]; refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> norm_num
    have h01_L : ∀ (j : Bool) (g : G) (a : WalkIdx), indL c₁ j g a = 0 ∨ indL c₁ j g a = 1 := by
      intro j g a; unfold indL; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    have h01_R : ∀ (i : Bool) (g : G) (b : WalkIdx), indR c₁ i g b = 0 ∨ indR c₁ i g b = 1 := by
      intro i g b; unfold indR; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    have hact00_le : ∀ v : G, act00 v ≤ deg00 c₁ v := by
      intro v; dsimp only [act00]; split_ifs with h
      · exact deg_ge_one_of_ne_zero _ _ (fun a => h01_L false v a) (fun b => h01_R false v b) h
      · exact (deg_bounds α c₁ v).1.1
    have hact10_le : ∀ v : G, act10 v ≤ deg10 α c₁ v := by
      intro v; dsimp only [act10]; split_ifs with h
      · exact deg_ge_one_of_ne_zero _ _ (fun a => h01_L false _ a) (fun b => h01_R true v b) h
      · exact (deg_bounds α c₁ v).2.1.1
    have hact01_le : ∀ v : G, act01 v ≤ deg01 α c₁ v := by
      intro v; dsimp only [act01]; split_ifs with h
      · exact deg_ge_one_of_ne_zero _ _ (fun a => h01_L true v a) (fun b => h01_R false _ b) h
      · exact (deg_bounds α c₁ v).2.2.1.1
    have hact11_le : ∀ v : G, act11 v ≤ deg11 α c₁ v := by
      intro v; dsimp only [act11]; split_ifs with h
      · exact deg_ge_one_of_ne_zero _ _ (fun a => h01_L true _ a) (fun b => h01_R true _ b) h
      · exact (deg_bounds α c₁ v).2.2.2.1
    have hM00_zero : ∀ v : G, deg00 c₁ v = 0 → ML00 v = 0 ∧ MR00 v = 0 := by
      intro v hd
      obtain ⟨hL, hR⟩ := ind_zero_of_sum_zero _ _
        (fun a => indL_nonneg c₁ false v a) (fun b => indR_nonneg c₁ false v b) hd
      refine localGuess_zero P.H_A P.H_B R_A R_B ?_ ?_
      · ext ia b
        have hb0 := hR b; unfold indR at hb0
        have hfn0 : (fun ia' => c₁ (Sum.inr (false, v, b, ia'))) = 0 := by
          by_contra hne; simp [hne] at hb0
        exact congrFun hfn0 ia
      · ext a jb
        have ha0 := hL a; unfold indL at ha0
        have hfn0 : (fun jb' => c₁ (Sum.inl (false, v, a, jb'))) = 0 := by
          by_contra hne; simp [hne] at ha0
        simpa [u2_00] using congrFun hfn0 jb
    have hM10_zero : ∀ v : G, deg10 α c₁ v = 0 → ML10 v = 0 ∧ MR10 v = 0 := by
      intro v hd
      obtain ⟨hL, hR⟩ := ind_zero_of_sum_zero _ _
        (fun a => indL_nonneg c₁ false _ a) (fun b => indR_nonneg c₁ true v b) hd
      refine localGuess_zero P.H_A P.H_B R_A R_B ?_ ?_
      · ext ia b
        have hb0 := hR b; unfold indR at hb0
        have hfn0 : (fun ia' => c₁ (Sum.inr (true, v, b, ia'))) = 0 := by
          by_contra hne; simp [hne] at hb0
        simpa [u1_10] using congrFun hfn0 ia
      · ext a jb
        have ha0 := hL a; unfold indL at ha0
        have hfn0 : (fun jb' => c₁ (Sum.inl (false, (α a)⁻¹ * v, a, jb'))) = 0 := by
          by_contra hne; simp [hne] at ha0
        simpa [u2_10] using congrFun hfn0 jb
    have hM01_zero : ∀ v : G, deg01 α c₁ v = 0 → ML01 v = 0 ∧ MR01 v = 0 := by
      intro v hd
      obtain ⟨hL, hR⟩ := ind_zero_of_sum_zero _ _
        (fun a => indL_nonneg c₁ true v a) (fun b => indR_nonneg c₁ false _ b) hd
      refine localGuess_zero P.H_A P.H_B R_A R_B ?_ ?_
      · ext ia b
        have hb0 := hR b; unfold indR at hb0
        have hfn0 : (fun ia' => c₁ (Sum.inr (false, v * (α b)⁻¹, b, ia'))) = 0 := by
          by_contra hne; simp [hne] at hb0
        exact congrFun hfn0 ia
      · ext a jb
        have ha0 := hL a; unfold indL at ha0
        have hfn0 : (fun jb' => c₁ (Sum.inl (true, v, a, jb'))) = 0 := by
          by_contra hne; simp [hne] at ha0
        exact congrFun hfn0 jb
    have hM11_zero : ∀ v : G, deg11 α c₁ v = 0 → ML11 v = 0 ∧ MR11 v = 0 := by
      intro v hd
      obtain ⟨hL, hR⟩ := ind_zero_of_sum_zero _ _
        (fun a => indL_nonneg c₁ true _ a) (fun b => indR_nonneg c₁ true _ b) hd
      refine localGuess_zero P.H_A P.H_B R_A R_B ?_ ?_
      · ext ia b
        have hb0 := hR b; unfold indR at hb0
        have hfn0 : (fun ia' => c₁ (Sum.inr (true, v * (α b)⁻¹, b, ia'))) = 0 := by
          by_contra hne; simp [hne] at hb0
        simpa [u1_11] using congrFun hfn0 ia
      · ext a jb
        have ha0 := hL a; unfold indL at ha0
        have hfn0 : (fun jb' => c₁ (Sum.inl (true, (α a)⁻¹ * v, a, jb'))) = 0 := by
          by_contra hne; simp [hne] at ha0
        exact congrFun hfn0 jb
    -- Bound each of the 4 edge families of `c1_dual`:
    have hb_L0 : ∀ (g : G) (a : WalkIdx), indL c1_dual false g a ≤ act00 g + act10 (α a * g) := by
      intro g a
      by_cases h0 : deg00 c₁ g = 0 ∧ deg10 α c₁ (α a * g) = 0
      · have ht0 : t2_L false g a = 0 := by
          ext b; change ML10 (α a * g) a b - ML00 g a b = 0
          rw [(hM10_zero _ h0.2).1, (hM00_zero _ h0.1).1]; simp
        have hc0_e : (fun jb_p => c1_dual (Sum.inl (false, g, a, jb_p))) = 0 := by
          change L_Bp *ᵥ t2_L false g a = 0; rw [ht0, Matrix.mulVec_zero]
        have hind0 : indL c1_dual false g a = 0 := by unfold indL; simp [hc0_e]
        rw [hind0]; linarith [(hact_nn g).1, (hact_nn (α a * g)).2.1]
      · have hge1 : 1 ≤ act00 g + act10 (α a * g) := by
          by_cases h1 : deg00 c₁ g = 0
          · have h2 : deg10 α c₁ (α a * g) ≠ 0 := fun h2 => h0 ⟨h1, h2⟩
            have ha2 : act10 (α a * g) = 1 := by dsimp only [act10]; simp [h2]
            linarith [(hact_nn g).1]
          · have ha1 : act00 g = 1 := by dsimp only [act00]; simp [h1]
            linarith [(hact_nn (α a * g)).2.1]
        exact le_trans (indL_le_one c1_dual false g a) hge1
    have hb_L1 : ∀ (g₁ : G) (a : WalkIdx), indL c1_dual true g₁ a ≤ act01 g₁ + act11 (α a * g₁) := by
      intro g₁ a
      by_cases h0 : deg01 α c₁ g₁ = 0 ∧ deg11 α c₁ (α a * g₁) = 0
      · have ht0 : t2_L true g₁ a = 0 := by
          ext b; change ML11 (α a * g₁) a b - ML01 g₁ a b = 0
          rw [(hM11_zero _ h0.2).1, (hM01_zero _ h0.1).1]; simp
        have hc0_e : (fun jb_p => c1_dual (Sum.inl (true, g₁, a, jb_p))) = 0 := by
          change L_Bp *ᵥ t2_L true g₁ a = 0; rw [ht0, Matrix.mulVec_zero]
        have hind0 : indL c1_dual true g₁ a = 0 := by unfold indL; simp [hc0_e]
        rw [hind0]; linarith [(hact_nn g₁).2.2.1, (hact_nn (α a * g₁)).2.2.2]
      · have hge1 : 1 ≤ act01 g₁ + act11 (α a * g₁) := by
          by_cases h1 : deg01 α c₁ g₁ = 0
          · have h2 : deg11 α c₁ (α a * g₁) ≠ 0 := fun h2 => h0 ⟨h1, h2⟩
            have ha2 : act11 (α a * g₁) = 1 := by dsimp only [act11]; simp [h2]
            linarith [(hact_nn g₁).2.2.1]
          · have ha1 : act01 g₁ = 1 := by dsimp only [act01]; simp [h1]
            linarith [(hact_nn (α a * g₁)).2.2.2]
        exact le_trans (indL_le_one c1_dual true g₁ a) hge1
    have hb_R0 : ∀ (g : G) (b : WalkIdx), indR c1_dual false g b ≤ act00 g + act01 (g * α b) := by
      intro g b
      by_cases h0 : deg00 c₁ g = 0 ∧ deg01 α c₁ (g * α b) = 0
      · have ht0 : t2_R false g b = 0 := by
          ext a; change MR01 (g * α b) a b - MR00 g a b = 0
          rw [(hM01_zero _ h0.2).2, (hM00_zero _ h0.1).2]; simp
        have hc0_e : (fun ia_p => c1_dual (Sum.inr (false, g, b, ia_p))) = 0 := by
          change L_Ap *ᵥ t2_R false g b = 0; rw [ht0, Matrix.mulVec_zero]
        have hind0 : indR c1_dual false g b = 0 := by unfold indR; simp [hc0_e]
        rw [hind0]; linarith [(hact_nn g).1, (hact_nn (g * α b)).2.2.1]
      · have hge1 : 1 ≤ act00 g + act01 (g * α b) := by
          by_cases h1 : deg00 c₁ g = 0
          · have h2 : deg01 α c₁ (g * α b) ≠ 0 := fun h2 => h0 ⟨h1, h2⟩
            have ha2 : act01 (g * α b) = 1 := by dsimp only [act01]; simp [h2]
            linarith [(hact_nn g).1]
          · have ha1 : act00 g = 1 := by dsimp only [act00]; simp [h1]
            linarith [(hact_nn (g * α b)).2.2.1]
        exact le_trans (indR_le_one c1_dual false g b) hge1
    have hb_R1 : ∀ (g₁ : G) (b : WalkIdx), indR c1_dual true g₁ b ≤ act10 g₁ + act11 (g₁ * α b) := by
      intro g₁ b
      by_cases h0 : deg10 α c₁ g₁ = 0 ∧ deg11 α c₁ (g₁ * α b) = 0
      · have ht0 : t2_R true g₁ b = 0 := by
          ext a; change MR11 (g₁ * α b) a b - MR10 g₁ a b = 0
          rw [(hM11_zero _ h0.2).2, (hM10_zero _ h0.1).2]; simp
        have hc0_e : (fun ia_p => c1_dual (Sum.inr (true, g₁, b, ia_p))) = 0 := by
          change L_Ap *ᵥ t2_R true g₁ b = 0; rw [ht0, Matrix.mulVec_zero]
        have hind0 : indR c1_dual true g₁ b = 0 := by unfold indR; simp [hc0_e]
        rw [hind0]; linarith [(hact_nn g₁).2.1, (hact_nn (g₁ * α b)).2.2.2]
      · have hge1 : 1 ≤ act10 g₁ + act11 (g₁ * α b) := by
          by_cases h1 : deg10 α c₁ g₁ = 0
          · have h2 : deg11 α c₁ (g₁ * α b) ≠ 0 := fun h2 => h0 ⟨h1, h2⟩
            have ha2 : act11 (g₁ * α b) = 1 := by dsimp only [act11]; simp [h2]
            linarith [(hact_nn g₁).2.1]
          · have ha1 : act10 g₁ = 1 := by dsimp only [act10]; simp [h1]
            linarith [(hact_nn (g₁ * α b)).2.2.2]
        exact le_trans (indR_le_one c1_dual true g₁ b) hge1
    rw [← sum_ind_eq_edgeBlockWt c1_dual]
    have hsL0 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) =>
      Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hb_L0 g a
    have hsL1 := Finset.sum_le_sum fun g₁ (_ : g₁ ∈ Finset.univ) =>
      Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hb_L1 g₁ a
    have hsR0 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) =>
      Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hb_R0 g b
    have hsR1 := Finset.sum_le_sum fun g₁ (_ : g₁ ∈ Finset.univ) =>
      Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hb_R1 g₁ b
    simp only [Finset.sum_add_distrib] at hsL0 hsL1 hsR0 hsR1
    have hconst_sum : ∀ f : G → ℝ, (∑ g : G, ∑ _a : WalkIdx, f g) = Δ * ∑ g : G, f g := by
      intro f
      simp only [Finset.sum_const, Finset.card_univ, card_walkIdx_eq_walkDelta, nsmul_eq_mul]
      rw [Finset.mul_sum]
    have hleft_sum : ∀ f : G → ℝ, (∑ g : G, ∑ a : WalkIdx, f (α a * g)) = Δ * ∑ g : G, f g := by
      intro f
      rw [Finset.sum_comm]
      have h1 : ∀ a : WalkIdx, (∑ g : G, f (α a * g)) = ∑ g : G, f g :=
        fun a => Equiv.sum_comp (Equiv.mulLeft (α a)) f
      simp_rw [h1]
      simp only [Finset.sum_const, Finset.card_univ, card_walkIdx_eq_walkDelta, nsmul_eq_mul, Δ]
    have hright_sum : ∀ f : G → ℝ, (∑ g : G, ∑ b : WalkIdx, f (g * α b)) = Δ * ∑ g : G, f g := by
      intro f
      rw [Finset.sum_comm]
      have h1 : ∀ b : WalkIdx, (∑ g : G, f (g * α b)) = ∑ g : G, f g :=
        fun b => Equiv.sum_comp (Equiv.mulRight (α b)) f
      simp_rw [h1]
      simp only [Finset.sum_const, Finset.card_univ, card_walkIdx_eq_walkDelta, nsmul_eq_mul, Δ]
    rw [hconst_sum, hleft_sum] at hsL0 hsL1
    rw [hconst_sum, hright_sum] at hsR0 hsR1
    have hact_sum_le :
        (∑ v : G, act00 v) + (∑ v : G, act10 v) + (∑ v : G, act01 v) + (∑ v : G, act11 v) ≤
          2 * (edgeBlockWt c₁ : ℝ) := by
      have h1 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hact00_le v
      have h2 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hact10_le v
      have h3 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hact01_le v
      have h4 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hact11_le v
      have htot := sum_deg_eq_two_mul_edgeBlockWt α c₁
      linarith
    have hΔ_nn : 0 ≤ 2 * Δ := by dsimp only [Δ]; positivity
    have hmul_act := mul_le_mul_of_nonneg_left hact_sum_le hΔ_nn
    linarith
  -- Bound `faceWt (d1Map P.dual.H_A P.dual.H_B α c1_dual) ≤ Δ^2 * vertexBlockWt c₀`:
  have hface_dual_le :
      (faceWt (d1Map P.dual.H_A P.dual.H_B α c1_dual) : ℝ) ≤ Δ ^ 2 * (vertexBlockWt c₀ : ℝ) := by
    let y_dual := d1Map P.dual.H_A P.dual.H_B α c1_dual
    have hy_eq : ∀ (g : G) (a b : WalkIdx),
        y_dual (g, a, b) =
          (ML00 g a b - MR00 g a b) +
          (MR10 (α a * g) a b - ML10 (α a * g) a b) +
          (MR01 (g * α b) a b - ML01 (g * α b) a b) +
          (ML11 (α a * g * α b) a b - MR11 (α a * g * α b) a b) := by
      intro g a b
      have hd1 : y_dual (g, a, b) =
          (- (P.H_B_perp.transpose *ᵥ fun jb_p => c1_dual (Sum.inl (false, g, a, jb_p))) b) +
          (P.H_B_perp.transpose *ᵥ fun jb_p => c1_dual (Sum.inl (true, g * α b, a, jb_p))) b +
          (P.H_A_perp.transpose *ᵥ fun ia_p => c1_dual (Sum.inr (false, g, b, ia_p))) a -
          (P.H_A_perp.transpose *ᵥ fun ia_p => c1_dual (Sum.inr (true, α a * g, b, ia_p))) a := rfl
      rw [congrFun (hc1_dual_L false g a) b, congrFun (hc1_dual_L true (g * α b) a) b,
          congrFun (hc1_dual_R false g b) a, congrFun (hc1_dual_R true (α a * g) b) a] at hd1
      dsimp only [t2_L, t2_R] at hd1
      rw [← mul_assoc (α a) g (α b)] at hd1
      rw [hd1]; ring
    have hindF_le : ∀ (g : G) (a b : WalkIdx),
        indF y_dual g a b ≤
          indV c₀ false false g + indV c₀ true false (α a * g) +
          indV c₀ false true (g * α b) + indV c₀ true true (α a * g * α b) := by
      intro g a b
      have hnn1 := indV_nonneg c₀ false false g
      have hnn2 := indV_nonneg c₀ true false (α a * g)
      have hnn3 := indV_nonneg c₀ false true (g * α b)
      have hnn4 := indV_nonneg c₀ true true (α a * g * α b)
      by_cases hyz : y_dual (g, a, b) = 0
      · have hf0 : indF y_dual g a b = 0 := by unfold indF; simp [hyz]
        rw [hf0]; linarith
      · have hf1 : indF y_dual g a b = 1 := by unfold indF; simp [hyz]
        rw [hf1]
        by_contra hlt; push Not at hlt
        have hz1 : ML00 g a b - MR00 g a b = 0 := by
          by_contra hne; have h := hdisc00 g a b hne; linarith
        have hz2 : MR10 (α a * g) a b - ML10 (α a * g) a b = 0 := by
          by_contra hne; have h := hdisc10 (α a * g) a b hne; linarith
        have hz3 : MR01 (g * α b) a b - ML01 (g * α b) a b = 0 := by
          by_contra hne; have h := hdisc01 (g * α b) a b hne; linarith
        have hz4 : ML11 (α a * g * α b) a b - MR11 (α a * g * α b) a b = 0 := by
          by_contra hne; have h := hdisc11 (α a * g * α b) a b hne; linarith
        apply hyz; rw [hy_eq, hz1, hz2, hz3, hz4]; ring
    rw [← sum_indF_eq_faceWt y_dual]
    have hsum := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) =>
      Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
        Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hindF_le g a b
    simp only [Finset.sum_add_distrib] at hsum
    have hs1 : (∑ g : G, ∑ _a : WalkIdx, ∑ _b : WalkIdx, indV c₀ false false g) =
        Δ ^ 2 * ∑ g : G, indV c₀ false false g := by
      simp only [Finset.sum_const, Finset.card_univ, card_walkIdx_eq_walkDelta, nsmul_eq_mul]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by dsimp only [Δ]; ring
    have hs2 : (∑ g : G, ∑ a : WalkIdx, ∑ _b : WalkIdx, indV c₀ true false (α a * g)) =
        Δ ^ 2 * ∑ v : G, indV c₀ true false v := by
      simp only [Finset.sum_const, Finset.card_univ, card_walkIdx_eq_walkDelta, nsmul_eq_mul]
      rw [Finset.sum_comm]
      have h1 : ∀ a : WalkIdx, (∑ g : G, (walkDelta : ℝ) * indV c₀ true false (α a * g)) =
          Δ * ∑ v : G, indV c₀ true false v := by
        intro a; rw [← Finset.mul_sum]; dsimp only [Δ]; congr 1
        exact Equiv.sum_comp (Equiv.mulLeft (α a)) (indV c₀ true false)
      simp_rw [h1]
      simp only [Finset.sum_const, Finset.card_univ, card_walkIdx_eq_walkDelta, nsmul_eq_mul, Δ]
      ring
    have hs3 : (∑ g : G, ∑ _a : WalkIdx, ∑ b : WalkIdx, indV c₀ false true (g * α b)) =
        Δ ^ 2 * ∑ v : G, indV c₀ false true v := by
      simp only [Finset.sum_const, Finset.card_univ, card_walkIdx_eq_walkDelta, nsmul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h1 : ∀ b : WalkIdx, (∑ g : G, indV c₀ false true (g * α b)) =
          ∑ v : G, indV c₀ false true v :=
        fun b => Equiv.sum_comp (Equiv.mulRight (α b)) (indV c₀ false true)
      simp_rw [h1]
      simp only [Finset.sum_const, Finset.card_univ, card_walkIdx_eq_walkDelta, nsmul_eq_mul, Δ]
      ring
    have hs4 : (∑ g : G, ∑ a : WalkIdx, ∑ b : WalkIdx, indV c₀ true true (α a * g * α b)) =
        Δ ^ 2 * ∑ v : G, indV c₀ true true v := by
      rw [Finset.sum_comm]
      have h1 : ∀ a : WalkIdx,
          (∑ g : G, ∑ b : WalkIdx, indV c₀ true true (α a * g * α b)) =
          Δ * ∑ v : G, indV c₀ true true v := by
        intro a
        rw [Finset.sum_comm]
        have h2 : ∀ b : WalkIdx, (∑ g : G, indV c₀ true true (α a * g * α b)) =
            ∑ v : G, indV c₀ true true v := by
          intro b
          have hcomp := Equiv.sum_comp ((Equiv.mulLeft (α a)).trans (Equiv.mulRight (α b)))
            (indV c₀ true true)
          exact hcomp
        simp_rw [h2]
        simp only [Finset.sum_const, Finset.card_univ, card_walkIdx_eq_walkDelta, nsmul_eq_mul, Δ]
      simp_rw [h1]
      simp only [Finset.sum_const, Finset.card_univ, card_walkIdx_eq_walkDelta, nsmul_eq_mul, Δ]
      ring
    rw [hs1, hs2, hs3, hs4] at hsum
    have hvtot := sum_indV_eq_vertexBlockWt c₀
    have hmul_v : Δ ^ 2 * (∑ g : G, indV c₀ false false g) +
        Δ ^ 2 * (∑ v : G, indV c₀ true false v) +
        Δ ^ 2 * (∑ v : G, indV c₀ false true v) +
        Δ ^ 2 * (∑ v : G, indV c₀ true true v) = Δ ^ 2 * (vertexBlockWt c₀ : ℝ) := by
      rw [← hvtot]; ring
    linarith
  refine ⟨c1_dual, hwt_c1_dual, hface_dual_le, ?_⟩
  intro c11_dual c0_dual hc1_decomp
  -- Push corrections back to `X(G², C_A, C_B)` and construct `c₂`
  let u2_L : Bool → G → WalkIdx → WalkIdx → ZMod 3 :=
    fun j g₁ a => P.H_B_perp.transpose *ᵥ fun jb_p => c11_dual (Sum.inl (j, g₁, a, jb_p))
  let u2_R : Bool → G → WalkIdx → WalkIdx → ZMod 3 :=
    fun i g₁ b => P.H_A_perp.transpose *ᵥ fun ia_p => c11_dual (Sum.inr (i, g₁, b, ia_p))
  let w2 : Bool → Bool → G → Matrix WalkIdx WalkIdx (ZMod 3) :=
    fun i j v => P.H_A_perp.transpose *
      (Matrix.of fun ia_p jb_p => c0_dual (i, j, v, ia_p, jb_p)) * P.H_B_perp
  have hw2_HB : ∀ (i j : Bool) (v : G) (a : WalkIdx),
      (P.H_B *ᵥ fun b => w2 i j v a b) = 0 := by
    intro i j v a
    have hmat : w2 i j v * P.H_B.transpose = 0 := by
      dsimp only [w2]
      rw [Matrix.mul_assoc]
      have h0 : P.H_B_perp * P.H_B.transpose = 0 := by
        have ht := congrArg Matrix.transpose P.dual_B
        simpa [Matrix.transpose_mul] using ht
      rw [h0, Matrix.mul_zero]
    ext jb
    have h1 := congrFun (congrFun hmat a) jb
    change (∑ b, w2 i j v a b * P.H_B jb b) = 0 at h1
    change (∑ b, P.H_B jb b * w2 i j v a b) = 0
    rw [← h1]; refine Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hw2_HA : ∀ (i j : Bool) (v : G) (b : WalkIdx),
      (P.H_A *ᵥ fun a => w2 i j v a b) = 0 := by
    intro i j v b
    have hmat : P.H_A * w2 i j v = 0 := by
      dsimp only [w2]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, P.dual_A, Matrix.zero_mul, Matrix.zero_mul]
    ext ia; exact congrFun (congrFun hmat ia) b
  -- Decomposition `t2_L false` and `t2_R false` (Eq. (26)):
  have ht2_L0_eq : ∀ (g : G) (a b : WalkIdx),
      t2_L false g a b = u2_L false g a b + w2 true false (α a * g) a b - w2 false false g a b := by
    intro g a b
    have h1 := congrFun (hc1_dual_L false g a) b
    rw [← h1, hc1_decomp]
    change (∑ jb_p, P.H_B_perp jb_p b *
      (c11_dual (Sum.inl (false, g, a, jb_p)) +
       ∑ ia_p, P.H_A_perp ia_p a * (c0_dual (true, false, α a * g, ia_p, jb_p) -
                                    c0_dual (false, false, g, ia_p, jb_p)))) = _
    dsimp only [u2_L, w2]
    change _ = (∑ jb_p, P.H_B_perp jb_p b * c11_dual (Sum.inl (false, g, a, jb_p))) +
      (∑ jb_p, (∑ ia_p, P.H_A_perp ia_p a * c0_dual (true, false, α a * g, ia_p, jb_p)) * P.H_B_perp jb_p b) -
      (∑ jb_p, (∑ ia_p, P.H_A_perp ia_p a * c0_dual (false, false, g, ia_p, jb_p)) * P.H_B_perp jb_p b)
    simp only [mul_add, mul_sub, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs1 : (∑ jb_p, ∑ ia_p, P.H_B_perp jb_p b * (P.H_A_perp ia_p a * c0_dual (true, false, α a * g, ia_p, jb_p))) =
        ∑ jb_p, ∑ ia_p, P.H_A_perp ia_p a * c0_dual (true, false, α a * g, ia_p, jb_p) * P.H_B_perp jb_p b :=
      Finset.sum_congr rfl fun jb_p _ => Finset.sum_congr rfl fun ia_p _ => by ring
    have hs2 : (∑ jb_p, ∑ ia_p, P.H_B_perp jb_p b * (P.H_A_perp ia_p a * c0_dual (false, false, g, ia_p, jb_p))) =
        ∑ jb_p, ∑ ia_p, P.H_A_perp ia_p a * c0_dual (false, false, g, ia_p, jb_p) * P.H_B_perp jb_p b :=
      Finset.sum_congr rfl fun jb_p _ => Finset.sum_congr rfl fun ia_p _ => by ring
    rw [hs1, hs2]; ring
  have ht2_R0_eq : ∀ (g : G) (b a : WalkIdx),
      t2_R false g b a = u2_R false g b a + w2 false true (g * α b) a b - w2 false false g a b := by
    intro g b a
    have h1 := congrFun (hc1_dual_R false g b) a
    rw [← h1, hc1_decomp]
    change (∑ ia_p, P.H_A_perp ia_p a *
      (c11_dual (Sum.inr (false, g, b, ia_p)) +
       ∑ jb_p, P.H_B_perp jb_p b * (c0_dual (false, true, g * α b, ia_p, jb_p) -
                                    c0_dual (false, false, g, ia_p, jb_p)))) = _
    dsimp only [u2_R, w2]
    change _ = (∑ ia_p, P.H_A_perp ia_p a * c11_dual (Sum.inr (false, g, b, ia_p))) +
      (∑ jb_p, (∑ ia_p, P.H_A_perp ia_p a * c0_dual (false, true, g * α b, ia_p, jb_p)) * P.H_B_perp jb_p b) -
      (∑ jb_p, (∑ ia_p, P.H_A_perp ia_p a * c0_dual (false, false, g, ia_p, jb_p)) * P.H_B_perp jb_p b)
    simp only [mul_add, mul_sub, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs1 : (∑ ia_p, ∑ jb_p, P.H_A_perp ia_p a * (P.H_B_perp jb_p b * c0_dual (false, true, g * α b, ia_p, jb_p))) =
        ∑ jb_p, ∑ ia_p, P.H_A_perp ia_p a * c0_dual (false, true, g * α b, ia_p, jb_p) * P.H_B_perp jb_p b := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun jb_p _ => Finset.sum_congr rfl fun ia_p _ => by ring
    have hs2 : (∑ ia_p, ∑ jb_p, P.H_A_perp ia_p a * (P.H_B_perp jb_p b * c0_dual (false, false, g, ia_p, jb_p))) =
        ∑ jb_p, ∑ ia_p, P.H_A_perp ia_p a * c0_dual (false, false, g, ia_p, jb_p) * P.H_B_perp jb_p b := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun jb_p _ => Finset.sum_congr rfl fun ia_p _ => by ring
    rw [hs1, hs2]; ring
  -- Define `c₂` and `c1_rem := c₁ + b2Map (-c₂)`
  let c₂ : FaceCheck G WalkIdx → ZMod 3 := fun f => ML00 f.1 f.2.1 f.2.2 - w2 false false f.1 f.2.1 f.2.2
  let c1_rem : EdgeSite G WalkIdx m_a m_b → ZMod 3 := c₁ + b2Map P.H_A P.H_B α (-c₂)
  -- Bound the 4 edge families of `c1_rem`:
  have hrem_L0 : ∀ (g : G) (a : WalkIdx), indL c1_rem false g a = 0 := by
    intro g a
    have hfn : (fun jb => c1_rem (Sum.inl (false, g, a, jb))) = 0 := by
      ext jb
      change c₁ (Sum.inl (false, g, a, jb)) +
        (- ∑ b, P.H_B jb b * (- (ML00 g a b - w2 false false g a b))) = 0
      have hML := congrFun (congrFun (localGuessL_mul_transpose P.H_A P.H_B R_A R_B hR_B (u1_00 g) (u2_00 g)) a) jb
      change (∑ b, ML00 g a b * P.H_B jb b) = - c₁ (Sum.inl (false, g, a, jb)) at hML
      have hw := congrFun (hw2_HB false false g a) jb
      change (∑ b, P.H_B jb b * w2 false false g a b) = 0 at hw
      have hML' : (∑ b, P.H_B jb b * ML00 g a b) = - c₁ (Sum.inl (false, g, a, jb)) := by
        rw [← hML]; refine Finset.sum_congr rfl fun b _ => mul_comm _ _
      simp only [mul_neg, mul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
      rw [hML', hw]; ring
    unfold indL; simp [hfn]
  have hrem_R0 : ∀ (g : G) (b : WalkIdx), indR c1_rem false g b ≤ indV c₀ false false g := by
    intro g b
    by_cases hv : indV c₀ false false g = 1
    · rw [hv]; exact indR_le_one c1_rem false g b
    · have hv0 : indV c₀ false false g = 0 := by
        unfold indV at hv ⊢; split_ifs at hv ⊢ <;> simp at hv ⊢
      have hdiff0 : ∀ a : WalkIdx, ML00 g a b - MR00 g a b = 0 := by
        intro a; by_contra hne; exact hv (hdisc00 g a b hne)
      have hfn : (fun ia => c1_rem (Sum.inr (false, g, b, ia))) = 0 := by
        ext ia
        change c₁ (Sum.inr (false, g, b, ia)) +
          (∑ a, P.H_A ia a * (- (ML00 g a b - w2 false false g a b))) = 0
        have hMR := congrFun (congrFun (mul_localGuessR P.H_A P.H_B R_A R_B hR_A (u1_00 g) (u2_00 g)) ia) b
        change (∑ a, P.H_A ia a * MR00 g a b) = c₁ (Sum.inr (false, g, b, ia)) at hMR
        have hw := congrFun (hw2_HA false false g b) ia
        change (∑ a, P.H_A ia a * w2 false false g a b) = 0 at hw
        have hML_eq : ∀ a, ML00 g a b = MR00 g a b := fun a => sub_eq_zero.mp (hdiff0 a)
        simp_rw [hML_eq]
        simp only [mul_neg, mul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
        rw [hMR, hw]; ring
      have hind0 : indR c1_rem false g b = 0 := by unfold indR; simp [hfn]
      rw [hind0, hv0]
  have hrem_L1 : ∀ (g₁ : G) (a : WalkIdx),
      indL c1_rem true g₁ a ≤
        (∑ b : WalkIdx, indV c₀ false false (g₁ * (α b)⁻¹)) +
        (∑ b : WalkIdx, indR c11_dual false (g₁ * (α b)⁻¹) b) +
        indV c₀ false true g₁ := by
    intro g₁ a
    have hsum_nn : 0 ≤ (∑ b : WalkIdx, indV c₀ false false (g₁ * (α b)⁻¹)) +
        (∑ b : WalkIdx, indR c11_dual false (g₁ * (α b)⁻¹) b) + indV c₀ false true g₁ := by
      have h1 := Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => indV_nonneg c₀ false false (g₁ * (α b)⁻¹)
      have h2 := Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => indR_nonneg c11_dual false (g₁ * (α b)⁻¹) b
      have h3 := indV_nonneg c₀ false true g₁
      linarith
    by_cases hall0 :
        (∀ b : WalkIdx, indV c₀ false false (g₁ * (α b)⁻¹) = 0) ∧
        (∀ b : WalkIdx, indR c11_dual false (g₁ * (α b)⁻¹) b = 0) ∧
        indV c₀ false true g₁ = 0
    · obtain ⟨h00, hu2, h01⟩ := hall0
      have hfn : (fun jb => c1_rem (Sum.inl (true, g₁, a, jb))) = 0 := by
        ext jb
        change c₁ (Sum.inl (true, g₁, a, jb)) +
          (∑ b, P.H_B jb b * (- c₂ (g₁ * (α b)⁻¹, a, b))) = 0
        have hc2_expand : ∀ b : WalkIdx,
            c₂ (g₁ * (α b)⁻¹, a, b) = ML01 g₁ a b - w2 false true g₁ a b := by
          intro b
          let g := g₁ * (α b)⁻¹
          have hgb : g * α b = g₁ := inv_mul_cancel_right g₁ (α b)
          have hd00 : ML00 g a b - MR00 g a b = 0 := by
            by_contra hne
            have h1 := hdisc00 g a b hne
            rw [h00 b] at h1; norm_num at h1
          have hd01 : MR01 g₁ a b - ML01 g₁ a b = 0 := by
            by_contra hne
            have h1 := hdisc01 g₁ a b hne
            rw [h01] at h1; norm_num at h1
          have hu2_b : u2_R false g b a = 0 := by
            have hr0 : indR c11_dual false g b = 0 := hu2 b
            unfold indR at hr0
            have hfn0 : (fun ia_p => c11_dual (Sum.inr (false, g, b, ia_p))) = 0 := by
              by_contra hne; simp [hne] at hr0
            dsimp only [u2_R]; rw [hfn0, Matrix.mulVec_zero]; rfl
          have ht := ht2_R0_eq g b a
          dsimp only [t2_R] at ht
          rw [hgb, hu2_b] at ht
          change ML00 g a b - w2 false false g a b = ML01 g₁ a b - w2 false true g₁ a b
          linear_combination hd00 - ht + hd01
        simp_rw [hc2_expand]
        have hML := congrFun (congrFun (localGuessL_mul_transpose P.H_A P.H_B R_A R_B hR_B (u1_01 g₁) (u2_01 g₁)) a) jb
        change (∑ b, ML01 g₁ a b * P.H_B jb b) = c₁ (Sum.inl (true, g₁, a, jb)) at hML
        have hML' : (∑ b, P.H_B jb b * ML01 g₁ a b) = c₁ (Sum.inl (true, g₁, a, jb)) := by
          rw [← hML]; refine Finset.sum_congr rfl fun b _ => mul_comm _ _
        have hw := congrFun (hw2_HB false true g₁ a) jb
        change (∑ b, P.H_B jb b * w2 false true g₁ a b) = 0 at hw
        simp only [mul_neg, mul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
        rw [hML', hw]; ring
      have hind0 : indL c1_rem true g₁ a = 0 := by unfold indL; simp [hfn]
      rw [hind0]; exact hsum_nn
    · have hge1 : 1 ≤ (∑ b : WalkIdx, indV c₀ false false (g₁ * (α b)⁻¹)) +
          (∑ b : WalkIdx, indR c11_dual false (g₁ * (α b)⁻¹) b) + indV c₀ false true g₁ := by
        by_cases h1 : ∃ b : WalkIdx, indV c₀ false false (g₁ * (α b)⁻¹) ≠ 0
        · obtain ⟨b₀, hb₀⟩ := h1
          have hv1 : indV c₀ false false (g₁ * (α b₀)⁻¹) = 1 := by
            unfold indV at hb₀ ⊢; split_ifs at hb₀ ⊢ <;> simp at hb₀ ⊢
          have hle := Finset.single_le_sum (fun b _ => indV_nonneg c₀ false false (g₁ * (α b)⁻¹)) (Finset.mem_univ b₀)
          have h2 := Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => indR_nonneg c11_dual false (g₁ * (α b)⁻¹) b
          have h3 := indV_nonneg c₀ false true g₁
          linarith
        · push Not at h1
          by_cases h2 : ∃ b : WalkIdx, indR c11_dual false (g₁ * (α b)⁻¹) b ≠ 0
          · obtain ⟨b₀, hb₀⟩ := h2
            have hr1 : indR c11_dual false (g₁ * (α b₀)⁻¹) b₀ = 1 := by
              unfold indR at hb₀ ⊢; split_ifs at hb₀ ⊢ <;> simp at hb₀ ⊢
            have hle := Finset.single_le_sum (fun b _ => indR_nonneg c11_dual false (g₁ * (α b)⁻¹) b) (Finset.mem_univ b₀)
            have h1_nn := Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => indV_nonneg c₀ false false (g₁ * (α b)⁻¹)
            have h3 := indV_nonneg c₀ false true g₁
            linarith
          · push Not at h2
            have h3 : indV c₀ false true g₁ ≠ 0 := fun h3 => hall0 ⟨h1, h2, h3⟩
            have hv1 : indV c₀ false true g₁ = 1 := by
              unfold indV at h3 ⊢; split_ifs at h3 ⊢ <;> simp at h3 ⊢
            have h1_nn := Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => indV_nonneg c₀ false false (g₁ * (α b)⁻¹)
            have h2_nn := Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => indR_nonneg c11_dual false (g₁ * (α b)⁻¹) b
            linarith
      exact le_trans (indL_le_one c1_rem true g₁ a) hge1
  have hrem_R1 : ∀ (g₁ : G) (b : WalkIdx),
      indR c1_rem true g₁ b ≤
        (∑ a : WalkIdx, indL c11_dual false ((α a)⁻¹ * g₁) a) +
        indV c₀ true false g₁ := by
    intro g₁ b
    have hsum_nn : 0 ≤ (∑ a : WalkIdx, indL c11_dual false ((α a)⁻¹ * g₁) a) + indV c₀ true false g₁ := by
      have h1 := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => indL_nonneg c11_dual false ((α a)⁻¹ * g₁) a
      have h2 := indV_nonneg c₀ true false g₁
      linarith
    by_cases hall0 :
        (∀ a : WalkIdx, indL c11_dual false ((α a)⁻¹ * g₁) a = 0) ∧
        indV c₀ true false g₁ = 0
    · obtain ⟨hu2, h10⟩ := hall0
      have hfn : (fun ia => c1_rem (Sum.inr (true, g₁, b, ia))) = 0 := by
        ext ia
        change c₁ (Sum.inr (true, g₁, b, ia)) +
          (- ∑ a, P.H_A ia a * (- c₂ ((α a)⁻¹ * g₁, a, b))) = 0
        have hc2_expand : ∀ a : WalkIdx,
            c₂ ((α a)⁻¹ * g₁, a, b) = MR10 g₁ a b - w2 true false g₁ a b := by
          intro a
          let g := (α a)⁻¹ * g₁
          have hag : α a * g = g₁ := mul_inv_cancel_left (α a) g₁
          have hd10 : MR10 g₁ a b - ML10 g₁ a b = 0 := by
            by_contra hne
            have h1 := hdisc10 g₁ a b hne
            rw [h10] at h1; norm_num at h1
          have hu2_a : u2_L false g a b = 0 := by
            have hl0 : indL c11_dual false g a = 0 := hu2 a
            unfold indL at hl0
            have hfn0 : (fun jb_p => c11_dual (Sum.inl (false, g, a, jb_p))) = 0 := by
              by_contra hne; simp [hne] at hl0
            dsimp only [u2_L]; rw [hfn0, Matrix.mulVec_zero]; rfl
          have ht := ht2_L0_eq g a b
          dsimp only [t2_L] at ht
          rw [hag, hu2_a] at ht
          change ML00 g a b - w2 false false g a b = MR10 g₁ a b - w2 true false g₁ a b
          linear_combination -ht - hd10
        simp_rw [hc2_expand]
        have hMR := congrFun (congrFun (mul_localGuessR P.H_A P.H_B R_A R_B hR_A (u1_10 g₁) (u2_10 g₁)) ia) b
        change (∑ a, P.H_A ia a * MR10 g₁ a b) = - c₁ (Sum.inr (true, g₁, b, ia)) at hMR
        have hw := congrFun (hw2_HA true false g₁ b) ia
        change (∑ a, P.H_A ia a * w2 true false g₁ a b) = 0 at hw
        simp only [mul_neg, mul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
        rw [hMR, hw]; ring
      have hind0 : indR c1_rem true g₁ b = 0 := by unfold indR; simp [hfn]
      rw [hind0]; exact hsum_nn
    · have hge1 : 1 ≤ (∑ a : WalkIdx, indL c11_dual false ((α a)⁻¹ * g₁) a) + indV c₀ true false g₁ := by
        by_cases h1 : ∃ a : WalkIdx, indL c11_dual false ((α a)⁻¹ * g₁) a ≠ 0
        · obtain ⟨a₀, ha₀⟩ := h1
          have hl1 : indL c11_dual false ((α a₀)⁻¹ * g₁) a₀ = 1 := by
            unfold indL at ha₀ ⊢; split_ifs at ha₀ ⊢ <;> simp at ha₀ ⊢
          have hle := Finset.single_le_sum (fun a _ => indL_nonneg c11_dual false ((α a)⁻¹ * g₁) a) (Finset.mem_univ a₀)
          have h2 := indV_nonneg c₀ true false g₁
          linarith
        · push Not at h1
          have h2 : indV c₀ true false g₁ ≠ 0 := fun h2 => hall0 ⟨h1, h2⟩
          have hv1 : indV c₀ true false g₁ = 1 := by
            unfold indV at h2 ⊢; split_ifs at h2 ⊢ <;> simp at h2 ⊢
          have h1_nn := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => indL_nonneg c11_dual false ((α a)⁻¹ * g₁) a
          linarith
      exact le_trans (indR_le_one c1_rem true g₁ b) hge1
  -- Sum the 4 edge bounds on `c1_rem`:
  have hrem_wt_le :
      (edgeBlockWt c1_rem : ℝ) ≤
        (Δ ^ 2 + Δ) * (vertexBlockWt c₀ : ℝ) + Δ * (edgeBlockWt c11_dual : ℝ) := by
    rw [← sum_ind_eq_edgeBlockWt c1_rem]
    have hsL0 : (∑ g : G, ∑ a : WalkIdx, indL c1_rem false g a) = 0 := by simp [hrem_L0]
    have hsR0 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) =>
      Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hrem_R0 g b
    have hsL1 := Finset.sum_le_sum fun g₁ (_ : g₁ ∈ Finset.univ) =>
      Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hrem_L1 g₁ a
    have hsR1 := Finset.sum_le_sum fun g₁ (_ : g₁ ∈ Finset.univ) =>
      Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hrem_R1 g₁ b
    simp only [Finset.sum_add_distrib] at hsL1 hsR1
    have hconst_V : ∀ (i j : Bool), (∑ g : G, ∑ _k : WalkIdx, indV c₀ i j g) =
        Δ * ∑ g : G, indV c₀ i j g := by
      intro i j
      simp only [Finset.sum_const, Finset.card_univ, card_walkIdx_eq_walkDelta, nsmul_eq_mul, Δ]
      rw [Finset.mul_sum]
    rw [hconst_V] at hsR0 hsL1 hsR1
    have hsL1_1 : (∑ g₁ : G, ∑ _a : WalkIdx, ∑ b : WalkIdx, indV c₀ false false (g₁ * (α b)⁻¹)) =
        Δ ^ 2 * ∑ g : G, indV c₀ false false g := by
      simp only [Finset.sum_const, Finset.card_univ, card_walkIdx_eq_walkDelta, nsmul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h1 : ∀ b : WalkIdx, (∑ g₁ : G, indV c₀ false false (g₁ * (α b)⁻¹)) =
          ∑ g : G, indV c₀ false false g :=
        fun b => Equiv.sum_comp (Equiv.mulRight (α b)⁻¹) (indV c₀ false false)
      simp_rw [h1]
      simp only [Finset.sum_const, Finset.card_univ, card_walkIdx_eq_walkDelta, nsmul_eq_mul, Δ]
      ring
    have hsL1_2 : (∑ g₁ : G, ∑ _a : WalkIdx, ∑ b : WalkIdx, indR c11_dual false (g₁ * (α b)⁻¹) b) =
        Δ * ∑ g : G, ∑ b : WalkIdx, indR c11_dual false g b := by
      simp only [Finset.sum_const, Finset.card_univ, card_walkIdx_eq_walkDelta, nsmul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_comm]
      conv_rhs => arg 2; rw [Finset.sum_comm]
      dsimp only [Δ]; congr 1; refine Finset.sum_congr rfl fun b _ => ?_
      exact Equiv.sum_comp (Equiv.mulRight (α b)⁻¹) (fun g => indR c11_dual false g b)
    have hsR1_1 : (∑ g₁ : G, ∑ _b : WalkIdx, ∑ a : WalkIdx, indL c11_dual false ((α a)⁻¹ * g₁) a) =
        Δ * ∑ g : G, ∑ a : WalkIdx, indL c11_dual false g a := by
      simp only [Finset.sum_const, Finset.card_univ, card_walkIdx_eq_walkDelta, nsmul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_comm]
      conv_rhs => arg 2; rw [Finset.sum_comm]
      dsimp only [Δ]; congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      exact Equiv.sum_comp (Equiv.mulLeft (α a)⁻¹) (fun g => indL c11_dual false g a)
    rw [hsL1_1, hsL1_2] at hsL1
    rw [hsR1_1] at hsR1
    have hv_tot := sum_indV_eq_vertexBlockWt c₀
    have hc11_tot := sum_ind_eq_edgeBlockWt c11_dual
    have hv00_nn := Finset.sum_nonneg fun g (_ : g ∈ Finset.univ) => indV_nonneg c₀ false false g
    have hv10_nn := Finset.sum_nonneg fun g (_ : g ∈ Finset.univ) => indV_nonneg c₀ true false g
    have hv01_nn := Finset.sum_nonneg fun g (_ : g ∈ Finset.univ) => indV_nonneg c₀ false true g
    have hv11_nn := Finset.sum_nonneg fun g (_ : g ∈ Finset.univ) => indV_nonneg c₀ true true g
    have hc11_L1_nn := Finset.sum_nonneg fun g (_ : g ∈ Finset.univ) =>
      Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => indL_nonneg c11_dual true g a
    have hc11_R1_nn := Finset.sum_nonneg fun g (_ : g ∈ Finset.univ) =>
      Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => indR_nonneg c11_dual true g b
    have hΔ_ge1 : (1 : ℝ) ≤ Δ := walkDelta_ge_one
    have hΔ2_ge_Δ : Δ ≤ Δ ^ 2 := by nlinarith
    have hV_comb :
        (Δ ^ 2 + Δ) * (∑ g : G, indV c₀ false false g) +
        Δ * (∑ g : G, indV c₀ false true g) +
        Δ * (∑ g : G, indV c₀ true false g) ≤
          (Δ ^ 2 + Δ) * (vertexBlockWt c₀ : ℝ) := by
      rw [← hv_tot]
      nlinarith
    have hC11_comb :
        Δ * (∑ g : G, ∑ b : WalkIdx, indR c11_dual false g b) +
        Δ * (∑ g : G, ∑ a : WalkIdx, indL c11_dual false g a) ≤
          Δ * (edgeBlockWt c11_dual : ℝ) := by
      rw [← hc11_tot]
      nlinarith
    linarith
  exact ⟨c₂, hrem_wt_le⟩

/-- DHLV Theorem 3.8 (coset small-set boundary expansion) on `SL₃(𝔽_p)` over `ZMod 3`:
for every `TernaryInnerCodePair WalkIdx m_a m_b` and every 1-chain `x` with
`cosetBlockWtB2 x ≤ bndExpRadius * |SL₃(𝔽_p)|`,
`bndExpSlope * cosetBlockWtB2 x ≤ vertexBlockWt (b1Map x)`. -/
theorem coset_boundary_expansion_sl3 (p : ℕ) [Fact p.Prime] {m_a m_b : ℕ}
    (P : TernaryInnerCodePair WalkIdx m_a m_b)
    (x : EdgeSite (SL3Fp p) WalkIdx m_a m_b → ZMod 3)
    (hsmall : (cosetBlockWtB2 P.H_A P.H_B (lazyWalkSL3 (ZMod p) walkSteps) x : ℝ) ≤
      bndExpRadius * (Fintype.card (SL3Fp p) : ℝ)) :
    bndExpSlope * (cosetBlockWtB2 P.H_A P.H_B (lazyWalkSL3 (ZMod p) walkSteps) x : ℝ) ≤
      (vertexBlockWt (b1Map P.H_A P.H_B (lazyWalkSL3 (ZMod p) walkSteps) x) : ℝ) := by
  let α := lazyWalkSL3 (ZMod p) walkSteps
  let Δ : ℝ := (walkDelta : ℝ)
  obtain ⟨y₀, hwt_c1, hmin_c1, hb1_eq⟩ := exists_cosetMinimalB2 P.H_A P.H_B α x
  let c₁ := x + b2Map P.H_A P.H_B α y₀
  rw [← hb1_eq]
  let c₀ := b1Map P.H_A P.H_B α c₁
  obtain ⟨c1_dual, hwt_c1_dual, hface_dual_le, hlift⟩ := exists_dual_cochain_reduction P α c₁
  obtain ⟨u_dual, hwt_c11, _, _⟩ := exists_cosetMinimalD0 P.dual.H_A P.dual.H_B α c1_dual
  let c11_dual := c1_dual + d0Map P.dual.H_A P.dual.H_B α u_dual
  let c0_dual := - u_dual
  have hc1_decomp : c1_dual = c11_dual + d0Map P.dual.H_A P.dual.H_B α c0_dual := by
    dsimp only [c11_dual, c0_dual]; rw [map_neg]; abel
  have hcoset_dual_le :
      (cosetBlockWtD0 P.dual.H_A P.dual.H_B α c1_dual : ℝ) ≤
        coExpRadius * (Fintype.card (SL3Fp p) : ℝ) := by
    have hle1 : cosetBlockWtD0 P.dual.H_A P.dual.H_B α c1_dual ≤ edgeBlockWt c1_dual := by
      have h0 := cosetBlockWtD0_le_add P.dual.H_A P.dual.H_B α c1_dual 0
      simpa using h0
    have hle1_r : (cosetBlockWtD0 P.dual.H_A P.dual.H_B α c1_dual : ℝ) ≤ (edgeBlockWt c1_dual : ℝ) := by
      exact_mod_cast hle1
    calc
      (cosetBlockWtD0 P.dual.H_A P.dual.H_B α c1_dual : ℝ)
        ≤ 4 * Δ * (edgeBlockWt c₁ : ℝ) := le_trans hle1_r hwt_c1_dual
      _ = 4 * Δ * (cosetBlockWtB2 P.H_A P.H_B α x : ℝ) := by rw [hwt_c1]
      _ ≤ 4 * Δ * (bndExpRadius * (Fintype.card (SL3Fp p) : ℝ)) := by
            apply mul_le_mul_of_nonneg_left hsmall (by dsimp only [Δ]; positivity)
      _ = coExpRadius * (Fintype.card (SL3Fp p) : ℝ) := by
            unfold bndExpRadius; dsimp only [Δ]
            have hΔ_ne : (walkDelta : ℝ) ≠ 0 := ne_of_gt walkDelta_pos
            field_simp [hΔ_ne]
  have hco_exp := coset_co_boundary_expansion_sl3 p P.dual c1_dual hcoset_dual_le
  rw [← hwt_c11] at hco_exp
  change coExpSlope * (edgeBlockWt c11_dual : ℝ) ≤
    (faceWt (d1Map P.dual.H_A P.dual.H_B α c1_dual) : ℝ) at hco_exp
  have hc11_le_c0 : (edgeBlockWt c11_dual : ℝ) ≤ (Δ ^ 2 / coExpSlope) * (vertexBlockWt c₀ : ℝ) := by
    have hslope_pos : 0 < coExpSlope := coExpSlope_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ hslope_pos, mul_comm]
    exact le_trans hco_exp hface_dual_le
  obtain ⟨c₂, hrem_wt_le⟩ := hlift c11_dual c0_dual hc1_decomp
  have hcoset_le_rem : cosetBlockWtB2 P.H_A P.H_B α x ≤ edgeBlockWt (c₁ + b2Map P.H_A P.H_B α (-c₂)) :=
    hmin_c1 (-c₂)
  have hcoset_r : (cosetBlockWtB2 P.H_A P.H_B α x : ℝ) ≤ (edgeBlockWt (c₁ + b2Map P.H_A P.H_B α (-c₂)) : ℝ) := by
    exact_mod_cast hcoset_le_rem
  have hΔ_pos : 0 ≤ Δ := by dsimp only [Δ]; positivity
  have hfin : (cosetBlockWtB2 P.H_A P.H_B α x : ℝ) ≤
      (Δ ^ 2 + Δ + Δ ^ 3 / coExpSlope) * (vertexBlockWt c₀ : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hc11_le_c0 hΔ_pos
    have hrew : Δ * (Δ ^ 2 / coExpSlope * (vertexBlockWt c₀ : ℝ)) =
        (Δ ^ 3 / coExpSlope) * (vertexBlockWt c₀ : ℝ) := by ring
    rw [hrew] at hm
    dsimp only [c₀] at hm hrem_wt_le ⊢
    linarith
  have hden_pos : 0 < Δ ^ 2 + Δ + Δ ^ 3 / coExpSlope := by
    have h1 : 0 < Δ := walkDelta_pos
    have h2 : 0 < coExpSlope := coExpSlope_pos
    positivity
  unfold bndExpSlope
  change (Δ ^ 2 + Δ + Δ ^ 3 / coExpSlope)⁻¹ * (cosetBlockWtB2 P.H_A P.H_B α x : ℝ) ≤
    (vertexBlockWt c₀ : ℝ)
  rw [inv_mul_le_iff₀ hden_pos]
  exact hfin

/-! ## 4. Wei–Han–Li–Liu Proposition 17: Linear Single-Site Qutrit Pauli Energy Barrier -/

theorem edgeBlockWt_zero {G Idx : Type*} [Fintype G] [DecidableEq G]
    [Fintype Idx] [DecidableEq Idx] {m_a m_b : ℕ} :
    edgeBlockWt (0 : EdgeSite G Idx m_a m_b → ZMod 3) = 0 := by
  unfold edgeBlockWt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _
  cases e <;> exact fun h => h rfl

theorem faceWt_zero {G Idx : Type*} [Fintype G] [DecidableEq G]
    [Fintype Idx] [DecidableEq Idx] :
    faceWt (0 : FaceCheck G Idx → ZMod 3) = 0 := by
  unfold faceWt vecWt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro _ _; exact fun h => h rfl

theorem vertexBlockWt_zero {G : Type*} [Fintype G] [DecidableEq G] {m_a m_b : ℕ} :
    vertexBlockWt (0 : VertexCheck G m_a m_b → ZMod 3) = 0 := by
  unfold vertexBlockWt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro _ _; exact fun h => h rfl

theorem eq_zero_of_edgeBlockWt_eq_zero {G Idx : Type*} [Fintype G] [DecidableEq G]
    [Fintype Idx] [DecidableEq Idx] {m_a m_b : ℕ}
    {z : EdgeSite G Idx m_a m_b → ZMod 3} (hz : edgeBlockWt z = 0) :
    z = 0 := by
  unfold edgeBlockWt at hz
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
  ext s
  rcases s with ⟨j, g, a, jb⟩ | ⟨i, g, b, ia⟩
  · have h0 := hz (Finset.mem_univ (Sum.inl (j, g, a)))
    push Not at h0
    exact congrFun h0 jb
  · have h0 := hz (Finset.mem_univ (Sum.inr (i, g, b)))
    push Not at h0
    exact congrFun h0 ia

theorem edgeBlockWt_add_le {G Idx : Type*} [Fintype G] [DecidableEq G]
    [Fintype Idx] [DecidableEq Idx] {m_a m_b : ℕ}
    (x y : EdgeSite G Idx m_a m_b → ZMod 3) :
    edgeBlockWt (x + y) ≤ edgeBlockWt x + edgeBlockWt y := by
  have hle_r : (edgeBlockWt (x + y) : ℝ) ≤ (edgeBlockWt x : ℝ) + (edgeBlockWt y : ℝ) := by
    rw [← sum_ind_eq_edgeBlockWt (x + y), ← sum_ind_eq_edgeBlockWt x, ← sum_ind_eq_edgeBlockWt y]
    have hL : ∀ (j : Bool) (g : G) (a : Idx), indL (x + y) j g a ≤ indL x j g a + indL y j g a := by
      intro j g a
      by_cases h0 : (fun jb => x (Sum.inl (j, g, a, jb))) = 0 ∧ (fun jb => y (Sum.inl (j, g, a, jb))) = 0
      · have hxy : (fun jb => (x + y) (Sum.inl (j, g, a, jb))) = 0 := by
          ext jb
          have h1 : x (Sum.inl (j, g, a, jb)) = 0 := congrFun h0.1 jb
          have h2 : y (Sum.inl (j, g, a, jb)) = 0 := congrFun h0.2 jb
          change x (Sum.inl (j, g, a, jb)) + y (Sum.inl (j, g, a, jb)) = 0
          rw [h1, h2, add_zero]
        have hi0 : indL (x + y) j g a = 0 := by
          unfold indL; exact ite_eq_right_iff.mpr fun h => (h hxy).elim
        have hx0 : indL x j g a = 0 := by
          unfold indL; exact ite_eq_right_iff.mpr fun h => (h h0.1).elim
        have hy0 : indL y j g a = 0 := by
          unfold indL; exact ite_eq_right_iff.mpr fun h => (h h0.2).elim
        rw [hi0, hx0, hy0]; norm_num
      · have h1 : 1 ≤ indL x j g a + indL y j g a := by
          by_cases hx : (fun jb => x (Sum.inl (j, g, a, jb))) = 0
          · have hy : (fun jb => y (Sum.inl (j, g, a, jb))) ≠ 0 := fun hy => h0 ⟨hx, hy⟩
            have hiy : indL y j g a = 1 := by unfold indL; simp [hy]
            linarith [indL_nonneg x j g a]
          · have hix : indL x j g a = 1 := by unfold indL; simp [hx]
            linarith [indL_nonneg y j g a]
        exact le_trans (indL_le_one (x + y) j g a) h1
    have hR : ∀ (i : Bool) (g : G) (b : Idx), indR (x + y) i g b ≤ indR x i g b + indR y i g b := by
      intro i g b
      by_cases h0 : (fun ia => x (Sum.inr (i, g, b, ia))) = 0 ∧ (fun ia => y (Sum.inr (i, g, b, ia))) = 0
      · have hxy : (fun ia => (x + y) (Sum.inr (i, g, b, ia))) = 0 := by
          ext ia
          have h1 : x (Sum.inr (i, g, b, ia)) = 0 := congrFun h0.1 ia
          have h2 : y (Sum.inr (i, g, b, ia)) = 0 := congrFun h0.2 ia
          change x (Sum.inr (i, g, b, ia)) + y (Sum.inr (i, g, b, ia)) = 0
          rw [h1, h2, add_zero]
        have hi0 : indR (x + y) i g b = 0 := by
          unfold indR; exact ite_eq_right_iff.mpr fun h => (h hxy).elim
        have hx0 : indR x i g b = 0 := by
          unfold indR; exact ite_eq_right_iff.mpr fun h => (h h0.1).elim
        have hy0 : indR y i g b = 0 := by
          unfold indR; exact ite_eq_right_iff.mpr fun h => (h h0.2).elim
        rw [hi0, hx0, hy0]; norm_num
      · have h1 : 1 ≤ indR x i g b + indR y i g b := by
          by_cases hx : (fun ia => x (Sum.inr (i, g, b, ia))) = 0
          · have hy : (fun ia => y (Sum.inr (i, g, b, ia))) ≠ 0 := fun hy => h0 ⟨hx, hy⟩
            have hiy : indR y i g b = 1 := by unfold indR; simp [hy]
            linarith [indR_nonneg x i g b]
          · have hix : indR x i g b = 1 := by unfold indR; simp [hx]
            linarith [indR_nonneg y i g b]
        exact le_trans (indR_le_one (x + y) i g b) h1
    have hs1 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) =>
      Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hL false g a
    have hs2 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) =>
      Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hL true g a
    have hs3 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) =>
      Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hR false g b
    have hs4 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) =>
      Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hR true g b
    simp only [Finset.sum_add_distrib] at hs1 hs2 hs3 hs4
    linarith
  exact_mod_cast hle_r

private lemma discrete_ivt_nat :
    ∀ {T : ℕ} (g : Fin (T + 1) → ℕ) (L : ℕ),
      g 0 = 0 →
      (∀ r : Fin T, g r.succ ≤ g r.castSucc + 1) →
      L ≤ g (Fin.last T) →
      ∃ r : Fin (T + 1), g r = L := by
  intro T
  induction T with
  | zero =>
      intro g L hg0 _ hL
      have h0 : Fin.last 0 = (0 : Fin 1) := rfl
      rw [h0, hg0] at hL
      exact ⟨0, by omega⟩
  | succ k ih =>
      intro g L hg0 hstep hL
      by_cases hprev : L ≤ g (Fin.last k).castSucc
      · let g' : Fin (k + 1) → ℕ := fun r => g r.castSucc
        have hg'0 : g' 0 = 0 := hg0
        have hstep' : ∀ r : Fin k, g' r.succ ≤ g' r.castSucc + 1 := by
          intro r
          have h1 := hstep r.castSucc
          have h2 : r.castSucc.succ = r.succ.castSucc := rfl
          dsimp only [g']
          rwa [← h2]
        obtain ⟨r, hr⟩ := ih g' L hg'0 hstep' hprev
        exact ⟨r.castSucc, hr⟩
      · have hlast_step := hstep (Fin.last k)
        have hsucc : (Fin.last k).succ = Fin.last (k + 1) := rfl
        rw [hsucc] at hlast_step
        exact ⟨Fin.last (k + 1), by omega⟩

/-- Explicit positive linear energy-barrier density constant `barrierConst > 0`:
every nontrivial single-site qutrit Pauli logical path on `X(SL₃(𝔽_p), fixedInnerCodePair)`
reaches syndrome weight at least `barrierConst · |X₁|`. -/
def barrierConst : ℝ :=
  (min coExpSlope bndExpSlope) * (bndExpRadius / 4) / (2 * (walkDelta : ℝ) ^ 2)

/-- Prime threshold `primeBarrierMin` ensuring `4 / bndExpRadius ≤ p ≤ |SL₃(𝔽_p)|`. -/
def primeBarrierMin : ℕ := Nat.ceil (4 / bndExpRadius) + 1

theorem barrierConst_pos : 0 < barrierConst := by
  unfold barrierConst
  have h1 : 0 < min coExpSlope bndExpSlope := lt_min coExpSlope_pos bndExpSlope_pos
  have h2 : 0 < bndExpRadius := bndExpRadius_pos
  have h3 : 0 < (walkDelta : ℝ) := walkDelta_pos
  positivity

/-- Wei–Han–Li–Liu Proposition 17 on `SL₃(𝔽_p)` for any `TernaryInnerCodePair WalkIdx m_a m_b`:
for every prime `p ≥ primeBarrierMin` and every single-site qutrit Pauli walk
`(a₀, b₀) = (0, 0), …, (a_T, b_T)` on `EdgeSite (SL3Fp p) WalkIdx m_a m_b` with step weight
`vecWt (a_{r+1} - a_r) + vecWt (b_{r+1} - b_r) ≤ 1` ending at a nontrivial CSS logical Pauli,
there exists an intermediate step `r : Fin (T + 1)` with total check-syndrome weight
`barrierConst * |EdgeSite| ≤ vecWt (d1Map (a r)) + vecWt (b1Map (b r))`. -/
theorem qutrit_pauli_energy_barrier_general (p : ℕ) [Fact p.Prime] (hp : primeBarrierMin ≤ p)
    {m_a m_b : ℕ} (P : TernaryInnerCodePair WalkIdx m_a m_b)
    {T : ℕ}
    (a b : Fin (T + 1) → EdgeSite (SL3Fp p) WalkIdx m_a m_b → ZMod 3)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (hstep : ∀ r : Fin T,
      vecWt (a r.succ - a r.castSucc) + vecWt (b r.succ - b r.castSucc) ≤ 1)
    (haT_ker : d1Map P.H_A P.H_B (lazyWalkSL3 (ZMod p) walkSteps) (a (Fin.last T)) = 0)
    (hbT_ker : b1Map P.H_A P.H_B (lazyWalkSL3 (ZMod p) walkSteps) (b (Fin.last T)) = 0)
    (hnontriv :
      a (Fin.last T) ∉ LinearMap.range (d0Map P.H_A P.H_B (lazyWalkSL3 (ZMod p) walkSteps)) ∨
      b (Fin.last T) ∉ LinearMap.range (b2Map P.H_A P.H_B (lazyWalkSL3 (ZMod p) walkSteps))) :
    ∃ r : Fin (T + 1),
      barrierConst * (Fintype.card (EdgeSite (SL3Fp p) WalkIdx m_a m_b) : ℝ) ≤
        (vecWt (d1Map P.H_A P.H_B (lazyWalkSL3 (ZMod p) walkSteps) (a r)) : ℝ) +
        (vecWt (b1Map P.H_A P.H_B (lazyWalkSL3 (ZMod p) walkSteps) (b r)) : ℝ) := by
  let α := lazyWalkSL3 (ZMod p) walkSteps
  let Gcard : ℝ := (Fintype.card (SL3Fp p) : ℝ)
  have hG_ge : 4 / bndExpRadius ≤ Gcard := by
    have hp_le : p ≤ Fintype.card (SL3Fp p) := prime_le_card_sl3fp p
    have hceil : 4 / bndExpRadius ≤ (Nat.ceil (4 / bndExpRadius) : ℝ) := Nat.le_ceil _
    have hp_r : (Nat.ceil (4 / bndExpRadius) : ℝ) ≤ Gcard := by
      unfold primeBarrierMin at hp
      dsimp only [Gcard]
      exact_mod_cast (by omega : Nat.ceil (4 / bndExpRadius) ≤ Fintype.card (SL3Fp p))
    exact le_trans hceil hp_r
  have hbnd_le_co : bndExpRadius ≤ coExpRadius := by
    unfold bndExpRadius
    have h4Δ : (1 : ℝ) ≤ 4 * (walkDelta : ℝ) := by
      have h1 : (1 : ℝ) ≤ (walkDelta : ℝ) := walkDelta_ge_one
      linarith
    exact div_le_self (le_of_lt coExpRadius_pos) h4Δ
  let L : ℕ := Nat.floor ((bndExpRadius / 2) * Gcard)
  have hL_le : (L : ℝ) ≤ (bndExpRadius / 2) * Gcard :=
    Nat.floor_le (mul_nonneg (by linarith [bndExpRadius_pos]) (Nat.cast_nonneg _))
  have hL_ge : (bndExpRadius / 4) * Gcard ≤ (L : ℝ) := by
    have h2 : (2 : ℝ) ≤ (bndExpRadius / 2) * Gcard := by
      have hr_pos := bndExpRadius_pos
      have hm := mul_le_mul_of_nonneg_left hG_ge (by positivity : 0 ≤ bndExpRadius / 2)
      have hsimp : (bndExpRadius / 2) * (4 / bndExpRadius) = 2 := by
        field_simp [ne_of_gt hr_pos]; ring
      linarith
    have hlt := Nat.sub_one_lt_floor ((bndExpRadius / 2) * Gcard)
    linarith
  have hcard_X1 : (Fintype.card (EdgeSite (SL3Fp p) WalkIdx m_a m_b) : ℝ) =
      2 * (walkDelta : ℝ) ^ 2 * Gcard := by
    have hdim : m_a + m_b = walkDelta := by
      rw [← card_walkIdx_eq_walkDelta]; exact P.h_dim
    have hnat : Fintype.card (EdgeSite (SL3Fp p) WalkIdx m_a m_b) =
        2 * walkDelta * walkDelta * Fintype.card (SL3Fp p) := by
      simp only [EdgeSite, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin, card_walkIdx_eq_walkDelta]
      calc
        2 * (Fintype.card (SL3Fp p) * (walkDelta * m_b)) +
          2 * (Fintype.card (SL3Fp p) * (walkDelta * m_a))
          = 2 * walkDelta * (m_a + m_b) * Fintype.card (SL3Fp p) := by ring
        _ = 2 * walkDelta * walkDelta * Fintype.card (SL3Fp p) := by rw [hdim]
    rw [hnat]; dsimp only [Gcard]; push_cast; ring
  have htarget_le :
      barrierConst * (Fintype.card (EdgeSite (SL3Fp p) WalkIdx m_a m_b) : ℝ) ≤
        (min coExpSlope bndExpSlope) * (L : ℝ) := by
    rw [hcard_X1]
    unfold barrierConst
    have hΔ_ne : (walkDelta : ℝ) ≠ 0 := ne_of_gt walkDelta_pos
    have hrew : (min coExpSlope bndExpSlope) * (bndExpRadius / 4) / (2 * (walkDelta : ℝ) ^ 2) *
        (2 * (walkDelta : ℝ) ^ 2 * Gcard) =
        (min coExpSlope bndExpSlope) * ((bndExpRadius / 4) * Gcard) := by
      field_simp [hΔ_ne]
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hL_ge (le_of_lt (lt_min coExpSlope_pos bndExpSlope_pos))
  rcases hnontriv with ha_not | hb_not
  · -- Case 1: `a_T ∉ range d0Map`
    let gA : Fin (T + 1) → ℕ := fun r => cosetBlockWtD0 P.H_A P.H_B α (a r)
    have hgA0 : gA 0 = 0 := by
      have hle : gA 0 ≤ edgeBlockWt (a 0 + d0Map P.H_A P.H_B α 0) :=
        cosetBlockWtD0_le_add P.H_A P.H_B α (a 0) 0
      rw [ha0, map_zero, add_zero, edgeBlockWt_zero] at hle
      omega
    have hgA_step : ∀ r : Fin T, gA r.succ ≤ gA r.castSucc + 1 := by
      intro r
      obtain ⟨u, hu_wt, _, _⟩ := exists_cosetMinimalD0 P.H_A P.H_B α (a r.castSucc)
      have hle1 : gA r.succ ≤ edgeBlockWt (a r.succ + d0Map P.H_A P.H_B α u) :=
        cosetBlockWtD0_le_add P.H_A P.H_B α (a r.succ) u
      have hsplit : a r.succ + d0Map P.H_A P.H_B α u =
          (a r.castSucc + d0Map P.H_A P.H_B α u) + (a r.succ - a r.castSucc) := by abel
      rw [hsplit] at hle1
      have hle2 := edgeBlockWt_add_le (a r.castSucc + d0Map P.H_A P.H_B α u) (a r.succ - a r.castSucc)
      have hle3 := (edgeBlockWt_le_vecWt (a r.succ - a r.castSucc)).trans (Nat.le_trans (Nat.le_add_right _ _) (hstep r))
      dsimp only [gA] at hle1 ⊢; omega
    have hgAT_gt : L ≤ gA (Fin.last T) := by
      by_contra hlt; push Not at hlt
      have hsmallA : (gA (Fin.last T) : ℝ) ≤ coExpRadius * Gcard := by
        have h1 : (gA (Fin.last T) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Nat.le_of_lt hlt)
        have hG_nn : 0 ≤ Gcard := Nat.cast_nonneg _
        nlinarith
      have hexp := coset_co_boundary_expansion_sl3 p P (a (Fin.last T)) hsmallA
      have hface0 : faceWt (d1Map P.H_A P.H_B α (a (Fin.last T))) = 0 := by
        rw [haT_ker]; exact faceWt_zero
      rw [hface0, Nat.cast_zero] at hexp
      have hslope_pos := coExpSlope_pos
      have hgA_zero : gA (Fin.last T) = 0 := by
        have hr0 : (gA (Fin.last T) : ℝ) ≤ 0 := nonpos_of_mul_nonpos_right hexp hslope_pos
        have hr_nn : (0 : ℝ) ≤ (gA (Fin.last T) : ℝ) := Nat.cast_nonneg _
        exact_mod_cast le_antisymm hr0 hr_nn
      obtain ⟨u, hu_wt, _, _⟩ := exists_cosetMinimalD0 P.H_A P.H_B α (a (Fin.last T))
      dsimp only [gA] at hgA_zero
      rw [hgA_zero] at hu_wt
      have hall0 : a (Fin.last T) + d0Map P.H_A P.H_B α u = 0 :=
        eq_zero_of_edgeBlockWt_eq_zero hu_wt
      apply ha_not
      refine ⟨-u, ?_⟩
      rw [map_neg]; linear_combination -hall0
    obtain ⟨r, hr⟩ := discrete_ivt_nat gA L hgA0 hgA_step hgAT_gt
    refine ⟨r, ?_⟩
    have hsmall_r : (gA r : ℝ) ≤ coExpRadius * Gcard := by
      rw [hr]; have hG_nn : 0 ≤ Gcard := Nat.cast_nonneg _; nlinarith
    have hexp_r := coset_co_boundary_expansion_sl3 p P (a r) hsmall_r
    dsimp only [gA] at hr
    rw [hr] at hexp_r
    have hmin_le : (min coExpSlope bndExpSlope) * (L : ℝ) ≤ coExpSlope * (L : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
    have hface_eq : faceWt (d1Map P.H_A P.H_B α (a r)) = vecWt (d1Map P.H_A P.H_B α (a r)) := rfl
    rw [hface_eq] at hexp_r
    have hb_nn : (0 : ℝ) ≤ (vecWt (b1Map P.H_A P.H_B α (b r)) : ℝ) := Nat.cast_nonneg _
    linarith
  · -- Case 2: `b_T ∉ range b2Map`
    let gB : Fin (T + 1) → ℕ := fun r => cosetBlockWtB2 P.H_A P.H_B α (b r)
    have hgB0 : gB 0 = 0 := by
      have hle : gB 0 ≤ edgeBlockWt (b 0 + b2Map P.H_A P.H_B α 0) :=
        cosetBlockWtB2_le_add P.H_A P.H_B α (b 0) 0
      rw [hb0, map_zero, add_zero, edgeBlockWt_zero] at hle
      omega
    have hgB_step : ∀ r : Fin T, gB r.succ ≤ gB r.castSucc + 1 := by
      intro r
      obtain ⟨y, hy_wt, _, _⟩ := exists_cosetMinimalB2 P.H_A P.H_B α (b r.castSucc)
      have hle1 : gB r.succ ≤ edgeBlockWt (b r.succ + b2Map P.H_A P.H_B α y) :=
        cosetBlockWtB2_le_add P.H_A P.H_B α (b r.succ) y
      have hsplit : b r.succ + b2Map P.H_A P.H_B α y =
          (b r.castSucc + b2Map P.H_A P.H_B α y) + (b r.succ - b r.castSucc) := by abel
      rw [hsplit] at hle1
      have hle2 := edgeBlockWt_add_le (b r.castSucc + b2Map P.H_A P.H_B α y) (b r.succ - b r.castSucc)
      have hle3 := (edgeBlockWt_le_vecWt (b r.succ - b r.castSucc)).trans (Nat.le_trans (Nat.le_add_left _ _) (hstep r))
      dsimp only [gB] at hle1 ⊢; omega
    have hgBT_gt : L ≤ gB (Fin.last T) := by
      by_contra hlt; push Not at hlt
      have hsmallB : (gB (Fin.last T) : ℝ) ≤ bndExpRadius * Gcard := by
        have h1 : (gB (Fin.last T) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Nat.le_of_lt hlt)
        have hG_nn : 0 ≤ Gcard := Nat.cast_nonneg _
        nlinarith
      have hexp := coset_boundary_expansion_sl3 p P (b (Fin.last T)) hsmallB
      have hv0 : vertexBlockWt (b1Map P.H_A P.H_B α (b (Fin.last T))) = 0 := by
        rw [hbT_ker]; exact vertexBlockWt_zero
      rw [hv0, Nat.cast_zero] at hexp
      have hslope_pos := bndExpSlope_pos
      have hgB_zero : gB (Fin.last T) = 0 := by
        have hr0 : (gB (Fin.last T) : ℝ) ≤ 0 := nonpos_of_mul_nonpos_right hexp hslope_pos
        have hr_nn : (0 : ℝ) ≤ (gB (Fin.last T) : ℝ) := Nat.cast_nonneg _
        exact_mod_cast le_antisymm hr0 hr_nn
      obtain ⟨y, hy_wt, _, _⟩ := exists_cosetMinimalB2 P.H_A P.H_B α (b (Fin.last T))
      dsimp only [gB] at hgB_zero
      rw [hgB_zero] at hy_wt
      have hall0 : b (Fin.last T) + b2Map P.H_A P.H_B α y = 0 :=
        eq_zero_of_edgeBlockWt_eq_zero hy_wt
      apply hb_not
      refine ⟨-y, ?_⟩
      rw [map_neg]; linear_combination -hall0
    obtain ⟨r, hr⟩ := discrete_ivt_nat gB L hgB0 hgB_step hgBT_gt
    refine ⟨r, ?_⟩
    have hsmall_r : (gB r : ℝ) ≤ bndExpRadius * Gcard := by
      rw [hr]; have hG_nn : 0 ≤ Gcard := Nat.cast_nonneg _; nlinarith
    have hexp_r := coset_boundary_expansion_sl3 p P (b r) hsmall_r
    dsimp only [gB] at hr
    rw [hr] at hexp_r
    have hmin_le : (min coExpSlope bndExpSlope) * (L : ℝ) ≤ bndExpSlope * (L : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
    have hv_le_vec : (vertexBlockWt (b1Map P.H_A P.H_B α (b r)) : ℝ) ≤
        (vecWt (b1Map P.H_A P.H_B α (b r)) : ℝ) := by
      exact_mod_cast vertexBlockWt_le_vecWt _
    have ha_nn : (0 : ℝ) ≤ (vecWt (d1Map P.H_A P.H_B α (a r)) : ℝ) := Nat.cast_nonneg _
    linarith

/-- Wei–Han–Li–Liu Proposition 17 specialized to `fixedInnerCodePair` on `SL₃(𝔽_p)`. -/
theorem qutrit_pauli_energy_barrier_sl3 (p : ℕ) [Fact p.Prime] (hp : primeBarrierMin ≤ p)
    {T : ℕ}
    (a b : Fin (T + 1) → EdgeSite (SL3Fp p) WalkIdx mAWalk mBWalk → ZMod 3)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (hstep : ∀ r : Fin T,
      vecWt (a r.succ - a r.castSucc) + vecWt (b r.succ - b r.castSucc) ≤ 1)
    (haT_ker : d1Map fixedInnerCodePair.H_A fixedInnerCodePair.H_B
      (lazyWalkSL3 (ZMod p) walkSteps) (a (Fin.last T)) = 0)
    (hbT_ker : b1Map fixedInnerCodePair.H_A fixedInnerCodePair.H_B
      (lazyWalkSL3 (ZMod p) walkSteps) (b (Fin.last T)) = 0)
    (hnontriv :
      a (Fin.last T) ∉ LinearMap.range (d0Map fixedInnerCodePair.H_A fixedInnerCodePair.H_B
        (lazyWalkSL3 (ZMod p) walkSteps)) ∨
      b (Fin.last T) ∉ LinearMap.range (b2Map fixedInnerCodePair.H_A fixedInnerCodePair.H_B
        (lazyWalkSL3 (ZMod p) walkSteps))) :
    ∃ r : Fin (T + 1),
      barrierConst * (Fintype.card (EdgeSite (SL3Fp p) WalkIdx mAWalk mBWalk) : ℝ) ≤
        (vecWt (d1Map fixedInnerCodePair.H_A fixedInnerCodePair.H_B
          (lazyWalkSL3 (ZMod p) walkSteps) (a r)) : ℝ) +
        (vecWt (b1Map fixedInnerCodePair.H_A fixedInnerCodePair.H_B
          (lazyWalkSL3 (ZMod p) walkSteps) (b r)) : ℝ) :=
  qutrit_pauli_energy_barrier_general p hp fixedInnerCodePair a b ha0 hb0 hstep haT_ker hbT_ker hnontriv

end TruthMines.Results.TwoSidedNLTM
