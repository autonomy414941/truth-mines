/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Two-Sided Product-Expanding Ternary Inner Codes Over `𝔽₃`

Self-contained finite-combinatorial construction of dual-compatible fixed-rate linear inner code
pairs `(C_A, C_B)` over `𝔽₃ = ZMod 3` (`dim C_A = 3 Δ / 4`, `dim C_B = Δ / 4`, `Δ = 256 u`) such
that all four codes `C_A, C_B, C_A^⊥, C_B^⊥` have linear minimum distance `> (1 / 128) Δ` and both
`(C_A, C_B)` and `(C_A^⊥, C_B^⊥)` are `((1 / 131072) Δ)`-product-expanding (and agreement-testable).

Following Kalachev–Panteleev (`arXiv:2206.09973v3`, Lemmas 4–10) and Dinur–Hsieh–Lin–Vidick
(`arXiv:2206.07750`, Section 2.6 & Lemma 5.3), adapted to direct finite matrix-set counting over
`Matrix (Fin m) (Fin Δ) (ZMod 3)` using rational binomial bounds (`(1 + 1/K)^(K q) ≤ 3^q`) with
zero Grassmannian, Gaussian-binomial, or entropy-function dependencies.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.TwoSidedNLTM

open Matrix
open scoped BigOperators

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-! ## 1. Weights, Dual Codes, Product Expansion, and `TernaryInnerCodePair` -/

/-- Relative minimum distance constant `δ₁ = 1 / 128` for the ternary inner code family. -/
def innerRelDist : ℝ := 1 / 128

/-- Relative product-expansion (robustness) constant `δ₂ = 1 / 131072` (`2⁻¹⁷`) for the ternary
inner code family. -/
def innerRelRob : ℝ := 1 / 131072

theorem innerRelDist_pos : 0 < innerRelDist := by
  unfold innerRelDist; norm_num

theorem innerRelRob_pos : 0 < innerRelRob := by
  unfold innerRelRob; norm_num

/-- Hamming weight of a vector `v : Idx → ZMod 3`. -/
def vecWt {Idx : Type*} [Fintype Idx] [DecidableEq Idx] (v : Idx → ZMod 3) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

/-- Entrywise Hamming weight of a matrix `x : Matrix Idx Idx (ZMod 3)`. -/
def matEntryWt {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (x : Matrix Idx Idx (ZMod 3)) : ℕ :=
  (Finset.univ.filter fun p : Idx × Idx => x p.1 p.2 ≠ 0).card

/-- Number of nonzero columns of `c : Matrix Idx Idx (ZMod 3)`. -/
def matColWt {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (c : Matrix Idx Idx (ZMod 3)) : ℕ :=
  (Finset.univ.filter fun j : Idx => (fun i => c i j) ≠ 0).card

/-- Number of nonzero rows of `r : Matrix Idx Idx (ZMod 3)`. -/
def matRowWt {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (r : Matrix Idx Idx (ZMod 3)) : ℕ :=
  (Finset.univ.filter fun i : Idx => (fun j => r i j) ≠ 0).card

/-- Orthogonal dual subspace `C^⊥ = {w | ∀ u ∈ C, w ⬝ᵥ u = 0}` over `ZMod 3`. -/
def dualSubcode {Idx : Type*} [Fintype Idx]
    (C : Submodule (ZMod 3) (Idx → ZMod 3)) : Submodule (ZMod 3) (Idx → ZMod 3) where
  carrier := {w | ∀ u ∈ C, w ⬝ᵥ u = 0}
  add_mem' {w₁ w₂} hw₁ hw₂ u hu := by
    rw [add_dotProduct, hw₁ u hu, hw₂ u hu, add_zero]
  zero_mem' u _ := zero_dotProduct u
  smul_mem' a {w} hw u hu := by
    rw [smul_dotProduct, hw u hu, smul_zero]

/-- Two linear codes `C₁, C₂ ⊆ (Idx → ZMod 3)` are `d₂`-product-expanding (`d₂`-robust) if every
sum `x = c₀ + r₀` with columns of `c₀` in `C₁` and rows of `r₀` in `C₂` admits a decomposition
`x = c + r` with columns of `c` in `C₁`, rows of `r` in `C₂`, and
`d₂ * (matColWt c + matRowWt r) ≤ matEntryWt x`. -/
def IsProductExpanding {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (C₁ C₂ : Submodule (ZMod 3) (Idx → ZMod 3)) (d₂ : ℝ) : Prop :=
  ∀ (c₀ r₀ : Matrix Idx Idx (ZMod 3)),
    (∀ j : Idx, (fun i => c₀ i j) ∈ C₁) →
    (∀ i : Idx, (fun j => r₀ i j) ∈ C₂) →
    ∃ (c r : Matrix Idx Idx (ZMod 3)),
      (∀ j : Idx, (fun i => c i j) ∈ C₁) ∧
      (∀ i : Idx, (fun j => r i j) ∈ C₂) ∧
      c₀ + r₀ = c + r ∧
      d₂ * ((matColWt c : ℝ) + (matRowWt r : ℝ)) ≤ (matEntryWt (c₀ + r₀) : ℝ)

/-- Packaged dual-compatible ternary inner code pair `(H_A, H_B, H_A_perp, H_B_perp)` on a finite
index type `Idx` of cardinality `Δ = m_a + m_b`, with uniform relative distance `innerRelDist` and
two-sided product-expansion `innerRelRob * Δ`. -/
structure TernaryInnerCodePair (Idx : Type*) [Fintype Idx] [DecidableEq Idx]
    (m_a m_b : ℕ) where
  H_A : Matrix (Fin m_a) Idx (ZMod 3)
  H_B : Matrix (Fin m_b) Idx (ZMod 3)
  H_A_perp : Matrix (Fin m_b) Idx (ZMod 3)
  H_B_perp : Matrix (Fin m_a) Idx (ZMod 3)
  h_dim : m_a + m_b = Fintype.card Idx
  surj_H_A : Function.Surjective H_A.mulVec
  surj_H_B : Function.Surjective H_B.mulVec
  surj_H_A_perp : Function.Surjective H_A_perp.mulVec
  surj_H_B_perp : Function.Surjective H_B_perp.mulVec
  dual_A : H_A * H_A_perp.transpose = 0
  dual_B : H_B * H_B_perp.transpose = 0
  dist_H_A : ∀ v : Idx → ZMod 3, v ≠ 0 → H_A.mulVec v = 0 →
    innerRelDist * (Fintype.card Idx : ℝ) < (vecWt v : ℝ)
  dist_H_B : ∀ v : Idx → ZMod 3, v ≠ 0 → H_B.mulVec v = 0 →
    innerRelDist * (Fintype.card Idx : ℝ) < (vecWt v : ℝ)
  dist_H_A_perp : ∀ v : Idx → ZMod 3, v ≠ 0 → H_A_perp.mulVec v = 0 →
    innerRelDist * (Fintype.card Idx : ℝ) < (vecWt v : ℝ)
  dist_H_B_perp : ∀ v : Idx → ZMod 3, v ≠ 0 → H_B_perp.mulVec v = 0 →
    innerRelDist * (Fintype.card Idx : ℝ) < (vecWt v : ℝ)
  rob_primal : IsProductExpanding
    (LinearMap.ker H_A.mulVecLin) (LinearMap.ker H_B.mulVecLin)
    (innerRelRob * (Fintype.card Idx : ℝ))
  rob_dual : IsProductExpanding
    (LinearMap.ker H_A_perp.mulVecLin) (LinearMap.ker H_B_perp.mulVecLin)
    (innerRelRob * (Fintype.card Idx : ℝ))

/-! ## 2. Exactness, Duality, Local-Square Preimages, and Cochain Agreement Helpers -/

/-- A surjective `m × Idx` matrix over a field admits a right-inverse matrix `R` (`H * R = 1`). -/
theorem exists_rightInverse_matrix {R : Type*} [Field R]
    {m : Type*} {Idx : Type*} [Fintype m] [DecidableEq m] [Fintype Idx] [DecidableEq Idx]
    (H : Matrix m Idx R) (hsurj : Function.Surjective H.mulVec) :
    ∃ R_inv : Matrix Idx m R, H * R_inv = 1 := by
  choose f hf using fun j : m => hsurj (Pi.single j 1)
  refine ⟨Matrix.of fun i j => f j i, ?_⟩
  ext i j
  change (H *ᵥ f j) i = (1 : Matrix m m R) i j
  rw [hf j]
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

/-- If `H.mulVec` is surjective, then `Hᵀ.mulVec` is injective and `Hᵀ` admits a left-inverse
matrix `L` (`L * Hᵀ = 1`). -/
theorem exists_leftInverse_transpose_matrix {R : Type*} [Field R]
    {m : Type*} {Idx : Type*} [Fintype m] [DecidableEq m] [Fintype Idx] [DecidableEq Idx]
    (H : Matrix m Idx R) (hsurj : Function.Surjective H.mulVec) :
    ∃ L : Matrix m Idx R, L * H.transpose = 1 ∧ Function.Injective H.transpose.mulVec := by
  obtain ⟨R_inv, hR⟩ := exists_rightInverse_matrix H hsurj
  refine ⟨R_inv.transpose, ?_, ?_⟩
  · rw [← Matrix.transpose_mul, hR, Matrix.transpose_one]
  · intro u v huv
    have h1 := congrArg R_inv.transpose.mulVec huv
    simp only [Matrix.mulVec_mulVec] at h1
    have hL : R_inv.transpose * H.transpose = 1 := by
      rw [← Matrix.transpose_mul, hR, Matrix.transpose_one]
    simpa [hL] using h1

/-- Exactness of `0 → (Fin m₂ → F) →^{H₂ᵀ} (Idx → F) →^{H₁} (Fin m₁ → F) → 0` when `H₁, H₂` are
row-surjective, `H₁ * H₂ᵀ = 0`, and `m₁ + m₂ = card Idx`. -/
theorem ker_eq_range_transpose_of_surj_ortho {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {m₁ m₂ : ℕ} (H₁ : Matrix (Fin m₁) Idx (ZMod 3)) (H₂ : Matrix (Fin m₂) Idx (ZMod 3))
    (hdim : m₁ + m₂ = Fintype.card Idx)
    (hsurj₁ : Function.Surjective H₁.mulVec) (hsurj₂ : Function.Surjective H₂.mulVec)
    (hortho : H₁ * H₂.transpose = 0) :
    LinearMap.ker H₁.mulVecLin = LinearMap.range H₂.transpose.mulVecLin := by
  obtain ⟨_, _, hinj₂⟩ := exists_leftInverse_transpose_matrix H₂ hsurj₂
  have hle : LinearMap.range H₂.transpose.mulVecLin ≤ LinearMap.ker H₁.mulVecLin := by
    rintro _ ⟨u, rfl⟩
    change H₁ *ᵥ (H₂.transpose *ᵥ u) = 0
    rw [Matrix.mulVec_mulVec, hortho, Matrix.zero_mulVec]
  apply (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hrk₁ : Module.finrank (ZMod 3) ↥(LinearMap.range H₁.mulVecLin) = m₁ := by
    rw [LinearMap.range_eq_top.mpr hsurj₁, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hker₁ : Module.finrank (ZMod 3) ↥(LinearMap.ker H₁.mulVecLin) = m₂ := by
    have h := LinearMap.finrank_range_add_finrank_ker H₁.mulVecLin
    rw [hrk₁, Module.finrank_pi] at h
    omega
  have hrk₂ : Module.finrank (ZMod 3) ↥(LinearMap.range H₂.transpose.mulVecLin) = m₂ := by
    rw [LinearMap.finrank_range_of_inj hinj₂, Module.finrank_pi, Fintype.card_fin]
  rw [hrk₂, hker₁]

/-- Exactness of the local square complex `Y(H₁, H₂)`: whenever `u₁ * H₂ᵀ = H₁ * u₂`, there exists
`s : Matrix Idx Idx (ZMod 3)` such that `H₁ * s = u₁` and `s * H₂ᵀ = u₂`. -/
theorem exists_local_square_preimage {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {m₁ m₂ : ℕ} (H₁ : Matrix (Fin m₁) Idx (ZMod 3)) (H₂ : Matrix (Fin m₂) Idx (ZMod 3))
    (hsurj₁ : Function.Surjective H₁.mulVec) (hsurj₂ : Function.Surjective H₂.mulVec)
    (u₁ : Matrix (Fin m₁) Idx (ZMod 3)) (u₂ : Matrix Idx (Fin m₂) (ZMod 3))
    (hcompat : u₁ * H₂.transpose = H₁ * u₂) :
    ∃ s : Matrix Idx Idx (ZMod 3), H₁ * s = u₁ ∧ s * H₂.transpose = u₂ := by
  obtain ⟨R₁, hR₁⟩ := exists_rightInverse_matrix H₁ hsurj₁
  obtain ⟨R₂, hR₂⟩ := exists_rightInverse_matrix H₂ hsurj₂
  have hR₂t : R₂.transpose * H₂.transpose = 1 := by
    rw [← Matrix.transpose_mul, hR₂, Matrix.transpose_one]
  refine ⟨R₁ * u₁ + u₂ * R₂.transpose - R₁ * (H₁ * u₂) * R₂.transpose, ?_, ?_⟩
  · calc
      H₁ * (R₁ * u₁ + u₂ * R₂.transpose - R₁ * (H₁ * u₂) * R₂.transpose)
        = (H₁ * R₁) * u₁ + (H₁ * u₂) * R₂.transpose - (H₁ * R₁) * (H₁ * u₂) * R₂.transpose := by
            simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_assoc]
      _ = u₁ := by rw [hR₁, Matrix.one_mul, Matrix.one_mul]; abel
  · calc
      (R₁ * u₁ + u₂ * R₂.transpose - R₁ * (H₁ * u₂) * R₂.transpose) * H₂.transpose
        = R₁ * (u₁ * H₂.transpose) + u₂ * (R₂.transpose * H₂.transpose) -
            R₁ * (H₁ * u₂) * (R₂.transpose * H₂.transpose) := by
            simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
      _ = u₂ := by rw [hR₂t, hcompat, Matrix.mul_one, Matrix.mul_one]; abel

/-- Cochain agreement-testability corollary: if `(im H₁ᵀ, im H₂ᵀ)` equals `(ker H₁_perp, ker H₂_perp)`
and is `d₂`-product-expanding, then for any `U₁ : Matrix (Fin m₁) Idx (ZMod 3)` and
`U₂ : Matrix Idx (Fin m₂) (ZMod 3)`, there exists `e₀ : Matrix (Fin m₁) (Fin m₂) (ZMod 3)` such that
`d₂ * (#{nonzero cols of U₁ + e₀ * H₂} + #{nonzero rows of U₂ - H₁ᵀ * e₀}) ≤ matEntryWt (H₁ᵀ * U₁ + U₂ * H₂)`. -/
theorem exists_cochain_agreement_correction {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {m₁ m₂ : ℕ} (H₁ : Matrix (Fin m₁) Idx (ZMod 3)) (H₂ : Matrix (Fin m₂) Idx (ZMod 3))
    (H₁_perp : Matrix (Fin m₂) Idx (ZMod 3)) (H₂_perp : Matrix (Fin m₁) Idx (ZMod 3))
    (hdim : m₁ + m₂ = Fintype.card Idx)
    (hsurj₁ : Function.Surjective H₁.mulVec) (hsurj₂ : Function.Surjective H₂.mulVec)
    (hsurj₁p : Function.Surjective H₁_perp.mulVec) (hsurj₂p : Function.Surjective H₂_perp.mulVec)
    (hortho₁ : H₁_perp * H₁.transpose = 0) (hortho₂ : H₂_perp * H₂.transpose = 0)
    {d₂ : ℝ}
    (hrob : IsProductExpanding (LinearMap.ker H₁_perp.mulVecLin) (LinearMap.ker H₂_perp.mulVecLin) d₂)
    (U₁ : Matrix (Fin m₁) Idx (ZMod 3)) (U₂ : Matrix Idx (Fin m₂) (ZMod 3)) :
    ∃ e₀ : Matrix (Fin m₁) (Fin m₂) (ZMod 3),
      d₂ * (((Finset.univ.filter fun j : Idx =>
                (fun i : Fin m₁ => (U₁ + e₀ * H₂) i j) ≠ 0).card : ℝ) +
            ((Finset.univ.filter fun i : Idx =>
                (fun j : Fin m₂ => (U₂ - H₁.transpose * e₀) i j) ≠ 0).card : ℝ)) ≤
        (matEntryWt (H₁.transpose * U₁ + U₂ * H₂) : ℝ) := by
  have hker₁ : LinearMap.ker H₁_perp.mulVecLin = LinearMap.range H₁.transpose.mulVecLin :=
    ker_eq_range_transpose_of_surj_ortho H₁_perp H₁ (by omega) hsurj₁p hsurj₁ hortho₁
  have hker₂ : LinearMap.ker H₂_perp.mulVecLin = LinearMap.range H₂.transpose.mulVecLin :=
    ker_eq_range_transpose_of_surj_ortho H₂_perp H₂ hdim hsurj₂p hsurj₂ hortho₂
  have hc₀ : ∀ j : Idx, (fun i => (H₁.transpose * U₁) i j) ∈ LinearMap.ker H₁_perp.mulVecLin := by
    intro j
    rw [hker₁]
    exact ⟨fun k => U₁ k j, rfl⟩
  have hr₀ : ∀ i : Idx, (fun j => (U₂ * H₂) i j) ∈ LinearMap.ker H₂_perp.mulVecLin := by
    intro i
    rw [hker₂]
    refine ⟨fun k => U₂ i k, ?_⟩
    ext j
    change (∑ k, H₂.transpose j k * U₂ i k) = ∑ k, U₂ i k * H₂ k j
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  obtain ⟨c, r, hc, hr, hsum, hwt⟩ := hrob (H₁.transpose * U₁) (U₂ * H₂) hc₀ hr₀
  obtain ⟨L₁, hL₁, hinj₁⟩ := exists_leftInverse_transpose_matrix H₁ hsurj₁
  obtain ⟨L₂, hL₂, hinj₂⟩ := exists_leftInverse_transpose_matrix H₂ hsurj₂
  have hL₂t : H₂ * L₂.transpose = (1 : Matrix (Fin m₂) (Fin m₂) (ZMod 3)) := by
    have h := congrArg Matrix.transpose hL₂
    simpa using h
  let Δc : Matrix Idx Idx (ZMod 3) := c - H₁.transpose * U₁
  have hΔ_eq : Δc = U₂ * H₂ - r := by
    dsimp only [Δc]
    calc
      c - H₁.transpose * U₁ = (c + r) - H₁.transpose * U₁ - r := by abel
      _ = (H₁.transpose * U₁ + U₂ * H₂) - H₁.transpose * U₁ - r := by rw [← hsum]
      _ = U₂ * H₂ - r := by abel
  let e₀ : Matrix (Fin m₁) (Fin m₂) (ZMod 3) := L₁ * Δc * L₂.transpose
  have hcol_Δc : H₁.transpose * L₁ * Δc = Δc := by
    ext i j
    have hmem : (fun i' => Δc i' j) ∈ LinearMap.range H₁.transpose.mulVecLin := by
      rw [← hker₁]
      exact Submodule.sub_mem _ (hc j) (hc₀ j)
    rcases hmem with ⟨v, hv⟩
    have hv_eq : (fun i' => Δc i' j) = H₁.transpose *ᵥ v := hv.symm
    have hv' : (fun i' => (H₁.transpose * L₁ * Δc) i' j) = (fun i' => Δc i' j) := by
      change (H₁.transpose * L₁) *ᵥ (fun i' => Δc i' j) = _
      rw [hv_eq, Matrix.mulVec_mulVec, Matrix.mul_assoc, hL₁, Matrix.mul_one]
    exact congrFun hv' i
  have hrow_Δc : Δc * L₂.transpose * H₂ = Δc := by
    ext i j
    have hmem : (fun j' => Δc i j') ∈ LinearMap.range H₂.transpose.mulVecLin := by
      rw [hΔ_eq, ← hker₂]
      exact Submodule.sub_mem _ (hr₀ i) (hr i)
    rcases hmem with ⟨v, hv⟩
    have hv_row : ∀ j', Δc i j' = (v ᵥ* H₂) j' := by
      intro j'
      have h1 := congrFun hv j'
      simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using h1.symm
    have hrow_eq : (Δc * L₂.transpose * H₂) i j = ((fun j' => Δc i j') ᵥ* (L₂.transpose * H₂)) j := by
      rw [Matrix.mul_assoc]
      rfl
    rw [hrow_eq]
    have hfn : (fun j' => Δc i j') = (v ᵥ* H₂) := funext hv_row
    rw [hfn, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hL₂t, Matrix.one_mul]
    exact (hv_row j).symm
  have he₀_expand : H₁.transpose * e₀ * H₂ = Δc := by
    dsimp only [e₀]
    calc
      H₁.transpose * (L₁ * Δc * L₂.transpose) * H₂
        = (H₁.transpose * L₁ * Δc) * L₂.transpose * H₂ := by simp only [Matrix.mul_assoc]
      _ = Δc * L₂.transpose * H₂ := by rw [hcol_Δc]
      _ = Δc := hrow_Δc
  have hc_eq : c = H₁.transpose * (U₁ + e₀ * H₂) := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, he₀_expand]
    dsimp only [Δc]; abel
  have hr_eq : r = (U₂ - H₁.transpose * e₀) * H₂ := by
    rw [Matrix.sub_mul, he₀_expand, hΔ_eq]; abel
  have hcol_card :
      (Finset.univ.filter fun j : Idx => (fun i : Fin m₁ => (U₁ + e₀ * H₂) i j) ≠ 0).card =
        matColWt c := by
    unfold matColWt
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hc_eq]
    constructor
    · intro hne hzero
      apply hne
      apply hinj₁
      have hz : H₁.transpose *ᵥ (fun i => (U₁ + e₀ * H₂) i j) = 0 := hzero
      rw [hz, Matrix.mulVec_zero]
    · intro hne hzero
      apply hne
      change H₁.transpose *ᵥ (fun i => (U₁ + e₀ * H₂) i j) = 0
      rw [hzero, Matrix.mulVec_zero]
  have hrow_card :
      (Finset.univ.filter fun i : Idx => (fun j : Fin m₂ => (U₂ - H₁.transpose * e₀) i j) ≠ 0).card =
        matRowWt r := by
    unfold matRowWt
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hr_eq]
    constructor
    · intro hne hzero
      apply hne
      apply hinj₂
      ext j
      have h1 := congrFun hzero j
      simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, mul_comm] using h1
    · intro hne hzero
      apply hne
      ext j
      have h1 : ∀ k, (U₂ - H₁.transpose * e₀) i k = 0 := congrFun hzero
      simp [Matrix.mul_apply, h1]
  refine ⟨e₀, ?_⟩
  rw [hcol_card, hrow_card]
  exact hwt

/-! ## 3. Dual Dimension, Column/Row Finrank, and Deterministic KP23 Product-Expansion Criterion -/

/-- Dimension identity `finrank (dualSubcode C) + finrank C = card Idx`. -/
theorem finrank_dualSubcode_add {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (C : Submodule (ZMod 3) (Idx → ZMod 3)) :
    Module.finrank (ZMod 3) ↥(dualSubcode C) + Module.finrank (ZMod 3) ↥C = Fintype.card Idx := by
  let toDualC : (Idx → ZMod 3) →ₗ[ZMod 3] Module.Dual (ZMod 3) ↥C :=
    { toFun := fun w =>
        { toFun := fun u => w ⬝ᵥ u.1
          map_add' := fun u₁ u₂ => dotProduct_add w u₁.1 u₂.1
          map_smul' := fun c u => by simp [dotProduct_smul] }
      map_add' := fun w₁ w₂ => by ext u; simp [add_dotProduct]
      map_smul' := fun c w => by ext u; simp [smul_dotProduct] }
  have hker : LinearMap.ker toDualC = dualSubcode C := by
    ext w
    simp [toDualC, dualSubcode, LinearMap.ext_iff]
  have hsurj : Function.Surjective toDualC := by
    intro φ
    obtain ⟨C', hC'⟩ := Submodule.exists_isCompl C
    let e := Submodule.prodEquivOfIsCompl C C' hC'
    let ψ : (Idx → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
      (φ.comp (LinearMap.fst (ZMod 3) ↥C ↥C')).comp e.symm.toLinearMap
    refine ⟨fun i => ψ (Pi.single i 1), ?_⟩
    ext ⟨u, hu⟩
    change (∑ i : Idx, ψ (Pi.single i 1) * u i) = φ ⟨u, hu⟩
    have hu_sum : u = ∑ i : Idx, u i • Pi.single i (1 : ZMod 3) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hψu : ψ u = ∑ i : Idx, ψ (Pi.single i 1) * u i := by
      conv_lhs => rw [hu_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [← hψu]
    have he : e (⟨u, hu⟩, (0 : ↥C')) = u := by
      change (⟨u, hu⟩ : ↥C).1 + (0 : ↥C').1 = u
      simp
    have he_symm : e.symm u = (⟨u, hu⟩, (0 : ↥C')) := by
      simpa using congrArg e.symm he.symm
    simp [ψ, he_symm]
  have hdual : Module.finrank (ZMod 3) (Module.Dual (ZMod 3) ↥C) = Module.finrank (ZMod 3) ↥C :=
    LinearEquiv.finrank_eq (Module.Basis.toDualEquiv (Module.finBasis (ZMod 3) ↥C)).symm
  have hrng : Module.finrank (ZMod 3) ↥(LinearMap.range toDualC) = Module.finrank (ZMod 3) ↥C := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hdual]
  have h := LinearMap.finrank_range_add_finrank_ker toDualC
  rw [hrng, hker, Module.finrank_pi] at h
  omega

/-- Double orthogonal complement identity `dualSubcode (dualSubcode C) = C`. -/
theorem dualSubcode_dualSubcode {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (C : Submodule (ZMod 3) (Idx → ZMod 3)) :
    dualSubcode (dualSubcode C) = C := by
  have hle : C ≤ dualSubcode (dualSubcode C) := by
    intro u hu w hw
    rw [dotProduct_comm]
    exact hw u hu
  have h1 := finrank_dualSubcode_add C
  have h2 := finrank_dualSubcode_add (dualSubcode C)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- Column space `im(x)` of `x : Matrix Idx Idx (ZMod 3)`. -/
def colSpace {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (x : Matrix Idx Idx (ZMod 3)) : Submodule (ZMod 3) (Idx → ZMod 3) :=
  LinearMap.range x.mulVecLin

/-- Row space `im(xᵀ)` of `x : Matrix Idx Idx (ZMod 3)`. -/
def rowSpace {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (x : Matrix Idx Idx (ZMod 3)) : Submodule (ZMod 3) (Idx → ZMod 3) :=
  LinearMap.range x.transpose.mulVecLin

/-- Natural-number matrix rank `finrank (colSpace x)`. -/
def matFinrank {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (x : Matrix Idx Idx (ZMod 3)) : ℕ :=
  Module.finrank (ZMod 3) ↥(colSpace x)

/-- `finrank (rowSpace x) = finrank (colSpace x)` via `ker xᵀ = dualSubcode (colSpace x)`. -/
theorem finrank_rowSpace_eq_matFinrank {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (x : Matrix Idx Idx (ZMod 3)) :
    Module.finrank (ZMod 3) ↥(rowSpace x) = matFinrank x := by
  have hker : LinearMap.ker x.transpose.mulVecLin = dualSubcode (colSpace x) := by
    ext w
    constructor
    · intro hw
      have hw' : x.transpose *ᵥ w = 0 := hw
      rintro _ ⟨v, rfl⟩
      change w ⬝ᵥ (x *ᵥ v) = 0
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hw', zero_dotProduct]
    · intro hw
      change x.transpose *ᵥ w = 0
      ext j
      have h0 : w ⬝ᵥ (x *ᵥ Pi.single j 1) = 0 := hw (x *ᵥ Pi.single j 1) ⟨Pi.single j 1, rfl⟩
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at h0
      simpa using h0
  have h1 := LinearMap.finrank_range_add_finrank_ker x.transpose.mulVecLin
  rw [hker, Module.finrank_pi] at h1
  have h2 := finrank_dualSubcode_add (colSpace x)
  unfold rowSpace matFinrank at *
  omega

/-- Parity-check characterization of `Σ(ker H₁, ker H₂)`: when `H₁` is row-surjective, `x = c + r`
with columns of `c` in `ker H₁` and rows of `r` in `ker H₂` iff `H₁ * x * H₂ᵀ = 0`. -/
theorem mem_dualTensor_iff_mul_eq_zero {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {r₁ r₂ : ℕ} (H₁ : Matrix (Fin r₁) Idx (ZMod 3)) (H₂ : Matrix (Fin r₂) Idx (ZMod 3))
    (hsurj₁ : Function.Surjective H₁.mulVec)
    (x : Matrix Idx Idx (ZMod 3)) :
    (∃ (c r : Matrix Idx Idx (ZMod 3)),
      (∀ j, (fun i => c i j) ∈ LinearMap.ker H₁.mulVecLin) ∧
      (∀ i, (fun j => r i j) ∈ LinearMap.ker H₂.mulVecLin) ∧
      x = c + r) ↔
      H₁ * x * H₂.transpose = 0 := by
  constructor
  · rintro ⟨c, r, hc, hr, rfl⟩
    have hc0 : H₁ * c = 0 := by
      ext k j
      have hck : H₁ *ᵥ (fun i => c i j) = 0 := hc j
      exact congrFun hck k
    have hr0 : r * H₂.transpose = 0 := by
      ext i k
      have hrk : H₂ *ᵥ (fun j => r i j) = 0 := hr i
      have h := congrFun hrk k
      simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, mul_comm] using h
    rw [Matrix.mul_add, Matrix.add_mul, hc0, Matrix.zero_mul, Matrix.mul_assoc, hr0,
      Matrix.mul_zero, add_zero]
  · intro hzero
    obtain ⟨R₁, hR₁⟩ := exists_rightInverse_matrix H₁ hsurj₁
    let r : Matrix Idx Idx (ZMod 3) := R₁ * (H₁ * x)
    let c : Matrix Idx Idx (ZMod 3) := x - r
    refine ⟨c, r, ?_, ?_, by dsimp only [c]; abel⟩
    · intro j
      change (H₁ *ᵥ fun i => c i j) = 0
      ext k
      have hMat : H₁ * c = 0 := by
        dsimp only [c, r]
        rw [Matrix.mul_sub, ← Matrix.mul_assoc, hR₁, Matrix.one_mul, sub_self]
      exact congrFun (congrFun hMat k) j
    · intro i
      change (H₂ *ᵥ fun j => r i j) = 0
      ext k
      have hMat : r * H₂.transpose = 0 := by
        dsimp only [r]
        rw [Matrix.mul_assoc, hzero, Matrix.mul_zero]
      have h1 := congrFun (congrFun hMat i) k
      simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, mul_comm] using h1

/-- KP23 Lemma 8 (5-line rank-nullity proof): if `H₁ * x * H₂ᵀ = 0`, then
`matFinrank x ≤ finrank (colSpace x ⊓ ker H₁) + finrank (rowSpace x ⊓ ker H₂)`. -/
theorem matFinrank_le_inter_add_inter {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {r₁ r₂ : ℕ} (H₁ : Matrix (Fin r₁) Idx (ZMod 3)) (H₂ : Matrix (Fin r₂) Idx (ZMod 3))
    (x : Matrix Idx Idx (ZMod 3)) (hzero : H₁ * x * H₂.transpose = 0) :
    matFinrank x ≤
      Module.finrank (ZMod 3) ↥(colSpace x ⊓ LinearMap.ker H₁.mulVecLin) +
        Module.finrank (ZMod 3) ↥(rowSpace x ⊓ LinearMap.ker H₂.mulVecLin) := by
  let f : ↥(colSpace x) →ₗ[ZMod 3] (Fin r₁ → ZMod 3) :=
    H₁.mulVecLin.comp (colSpace x).subtype
  have hker_eq : LinearMap.ker f =
      (colSpace x ⊓ LinearMap.ker H₁.mulVecLin).comap (colSpace x).subtype := by
    ext ⟨u, hu⟩
    simp [f]
  have hker_finrank :
      Module.finrank (ZMod 3) ↥(LinearMap.ker f) =
        Module.finrank (ZMod 3) ↥(colSpace x ⊓ LinearMap.ker H₁.mulVecLin) := by
    rw [hker_eq]
    exact LinearEquiv.finrank_eq
      (Submodule.comapSubtypeEquivOfLe (inf_le_left : colSpace x ⊓ _ ≤ colSpace x))
  have hrng_eq : LinearMap.range f = LinearMap.range (H₁ * x).mulVecLin := by
    ext w
    simp only [LinearMap.mem_range, f, LinearMap.comp_apply, Submodule.coe_subtype,
      Subtype.exists, colSpace, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨v, (Matrix.mulVec_mulVec v H₁ x).symm⟩
    · rintro ⟨v, rfl⟩
      exact ⟨x *ᵥ v, ⟨v, rfl⟩, Matrix.mulVec_mulVec v H₁ x⟩
  have hrow_sub :
      LinearMap.range (H₁ * x).transpose.mulVecLin ≤ rowSpace x ⊓ LinearMap.ker H₂.mulVecLin := by
    rintro _ ⟨u, rfl⟩
    refine ⟨?_, ?_⟩
    · change (H₁ * x).transpose *ᵥ u ∈ LinearMap.range x.transpose.mulVecLin
      rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
      exact ⟨H₁.transpose *ᵥ u, rfl⟩
    · change H₂ *ᵥ ((H₁ * x).transpose *ᵥ u) = 0
      rw [Matrix.mulVec_mulVec]
      have h0 : H₂ * (H₁ * x).transpose = 0 := by
        have ht := congrArg Matrix.transpose hzero
        simpa [Matrix.transpose_mul] using ht
      rw [h0, Matrix.zero_mulVec]
  have hrk_row_col :
      Module.finrank (ZMod 3) ↥(LinearMap.range (H₁ * x).mulVecLin) =
        Module.finrank (ZMod 3) ↥(LinearMap.range (H₁ * x).transpose.mulVecLin) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (H₁ * x).transpose.mulVecLin
    have hker_t : LinearMap.ker (H₁ * x).transpose.mulVecLin =
        dualSubcode (LinearMap.range (H₁ * x).mulVecLin) := by
      ext w
      constructor
      · intro hw
        have hw' : (H₁ * x).transpose *ᵥ w = 0 := hw
        rintro _ ⟨v, rfl⟩
        change w ⬝ᵥ ((H₁ * x) *ᵥ v) = 0
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hw', zero_dotProduct]
      · intro hw
        change (H₁ * x).transpose *ᵥ w = 0
        ext k
        have h0 : w ⬝ᵥ ((H₁ * x) *ᵥ Pi.single k 1) = 0 :=
          hw ((H₁ * x) *ᵥ Pi.single k 1) ⟨Pi.single k 1, rfl⟩
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at h0
        simpa using h0
    rw [hker_t, Module.finrank_pi] at h1
    have h2 := finrank_dualSubcode_add (LinearMap.range (H₁ * x).mulVecLin)
    omega
  have hrng_le :
      Module.finrank (ZMod 3) ↥(LinearMap.range f) ≤
        Module.finrank (ZMod 3) ↥(rowSpace x ⊓ LinearMap.ker H₂.mulVecLin) := by
    rw [hrng_eq, hrk_row_col]
    exact Submodule.finrank_mono hrow_sub
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  unfold matFinrank
  omega

/-! ## 4. Zero-Rectangle Decomposition, Submatrix Extension, and Property `(*)` Criterion -/

/-- Left inverse of an injective linear map over `ZMod 3` via `Submodule.exists_isCompl`. -/
theorem exists_linear_leftInverse {V W : Type} [AddCommGroup V] [Module (ZMod 3) V]
    [AddCommGroup W] [Module (ZMod 3) W] (f : V →ₗ[ZMod 3] W) (hf : Function.Injective f) :
    ∃ g : W →ₗ[ZMod 3] V, ∀ v : V, g (f v) = v := by
  obtain ⟨U', hU'⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let e := Submodule.prodEquivOfIsCompl (LinearMap.range f) U' hU'
  let fEquiv : V ≃ₗ[ZMod 3] ↥(LinearMap.range f) := LinearEquiv.ofInjective f hf
  refine ⟨fEquiv.symm.toLinearMap.comp
      ((LinearMap.fst (ZMod 3) ↥(LinearMap.range f) ↥U').comp e.symm.toLinearMap), ?_⟩
  intro v
  have he : e (⟨f v, ⟨v, rfl⟩⟩, (0 : ↥U')) = f v := by
    change (⟨f v, ⟨v, rfl⟩⟩ : ↥(LinearMap.range f)).1 + (0 : ↥U').1 = f v
    simp
  have he_symm : e.symm (f v) = (⟨f v, ⟨v, rfl⟩⟩, (0 : ↥U')) := by
    simpa using congrArg e.symm he.symm
  have hf_inv : fEquiv.symm ⟨f v, ⟨v, rfl⟩⟩ = v := by
    apply fEquiv.injective
    ext
    simp [fEquiv]
  simp [he_symm, hf_inv]

/-- Right inverse of a surjective linear map onto a submodule over `ZMod 3`. -/
theorem exists_linear_rightInverse {V W : Type} [AddCommGroup V] [Module (ZMod 3) V]
    [AddCommGroup W] [Module (ZMod 3) W] (f : V →ₗ[ZMod 3] W) (hf : Function.Surjective f) :
    ∃ g : W →ₗ[ZMod 3] V, ∀ w : W, f (g w) = w := by
  obtain ⟨K', hK'⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  have hinj : Function.Injective (f.comp K'.subtype) := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ huv
    have hdiff : u - v ∈ LinearMap.ker f ⊓ K' := by
      refine ⟨?_, Submodule.sub_mem _ hu hv⟩
      change f (u - v) = 0
      rw [map_sub, sub_eq_zero]
      exact huv
    rw [hK'.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hdiff
    exact Subtype.ext hdiff
  have hsurj : Function.Surjective (f.comp K'.subtype) := by
    intro w
    obtain ⟨v, rfl⟩ := hf w
    let e := Submodule.prodEquivOfIsCompl (LinearMap.ker f) K' hK'
    rcases e.surjective v with ⟨⟨k₀, k₁⟩, hk⟩
    have hv_eq : k₀.1 + k₁.1 = v := hk
    refine ⟨k₁, ?_⟩
    change f k₁.1 = f v
    rw [← hv_eq, map_add, k₀.2, zero_add]
  let eqv := LinearEquiv.ofBijective (f.comp K'.subtype) ⟨hinj, hsurj⟩
  refine ⟨K'.subtype.comp eqv.symm.toLinearMap, fun w => ?_⟩
  change (f.comp K'.subtype) (eqv.symm w) = w
  exact eqv.apply_symm_apply w

/-- KP23 Lemma 7 / DHLV Lemma 5.3 (Zero-Rectangle Decomposition): if `H₁ * x * H₂ᵀ = 0`, `x`
vanishes on `A₁ × A₂`, `|A₁ᶜ| < d(ker H₁)`, and `|A₂ᶜ| < d(ker H₂)`, then `x = c + r` with columns
of `c` in `ker H₁` (`matColWt c ≤ |A₂ᶜ|`) and rows of `r` in `ker H₂` (`matRowWt r ≤ |A₁ᶜ|`). -/
theorem zero_rectangle_decomp {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {r₁ r₂ : ℕ} (H₁ : Matrix (Fin r₁) Idx (ZMod 3)) (H₂ : Matrix (Fin r₂) Idx (ZMod 3))
    (A₁ A₂ : Finset Idx)
    (hd₁ : ∀ v : Idx → ZMod 3, v ≠ 0 → H₁ *ᵥ v = 0 → A₁ᶜ.card < vecWt v)
    (hd₂ : ∀ v : Idx → ZMod 3, v ≠ 0 → H₂ *ᵥ v = 0 → A₂ᶜ.card < vecWt v)
    (x : Matrix Idx Idx (ZMod 3)) (hzero : H₁ * x * H₂.transpose = 0)
    (hrect : ∀ i ∈ A₁, ∀ j ∈ A₂, x i j = 0) :
    ∃ (c r : Matrix Idx Idx (ZMod 3)),
      (∀ j, (fun i => c i j) ∈ LinearMap.ker H₁.mulVecLin) ∧
      (∀ i, (fun j => r i j) ∈ LinearMap.ker H₂.mulVecLin) ∧
      x = c + r ∧
      matColWt c ≤ A₂ᶜ.card ∧
      matRowWt r ≤ A₁ᶜ.card := by
  let pad₁ : (↥A₁ᶜ → ZMod 3) →ₗ[ZMod 3] (Idx → ZMod 3) :=
    { toFun := fun u i => if hi : i ∈ A₁ᶜ then u ⟨i, hi⟩ else 0
      map_add' := fun u₁ u₂ => by
        ext i
        by_cases hi : i ∈ A₁ᶜ <;> simp only [Pi.add_apply, hi, ↓reduceDIte, zero_add]
      map_smul' := fun a u => by
        ext i
        by_cases hi : i ∈ A₁ᶜ <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hi,
          ↓reduceDIte, mul_zero] }
  let pad₂ : (↥A₂ᶜ → ZMod 3) →ₗ[ZMod 3] (Idx → ZMod 3) :=
    { toFun := fun u j => if hj : j ∈ A₂ᶜ then u ⟨j, hj⟩ else 0
      map_add' := fun u₁ u₂ => by
        ext j
        by_cases hj : j ∈ A₂ᶜ <;> simp only [Pi.add_apply, hj, ↓reduceDIte, zero_add]
      map_smul' := fun a u => by
        ext j
        by_cases hj : j ∈ A₂ᶜ <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hj,
          ↓reduceDIte, mul_zero] }
  have hpad₁_pos : ∀ (u : ↥A₁ᶜ → ZMod 3) (i : Idx) (hi : i ∈ A₁ᶜ), pad₁ u i = u ⟨i, hi⟩ := by
    intro u i hi; change (if h : i ∈ A₁ᶜ then u ⟨i, h⟩ else 0) = u ⟨i, hi⟩
    simp only [hi, ↓reduceDIte]
  have hpad₁_neg : ∀ (u : ↥A₁ᶜ → ZMod 3) (i : Idx), i ∉ A₁ᶜ → pad₁ u i = 0 := by
    intro u i hi; change (if h : i ∈ A₁ᶜ then u ⟨i, h⟩ else 0) = 0
    simp only [hi, ↓reduceDIte]
  have hpad₂_pos : ∀ (u : ↥A₂ᶜ → ZMod 3) (j : Idx) (hj : j ∈ A₂ᶜ), pad₂ u j = u ⟨j, hj⟩ := by
    intro u j hj; change (if h : j ∈ A₂ᶜ then u ⟨j, h⟩ else 0) = u ⟨j, hj⟩
    simp only [hj, ↓reduceDIte]
  have hpad₂_neg : ∀ (u : ↥A₂ᶜ → ZMod 3) (j : Idx), j ∉ A₂ᶜ → pad₂ u j = 0 := by
    intro u j hj; change (if h : j ∈ A₂ᶜ then u ⟨j, h⟩ else 0) = 0
    simp only [hj, ↓reduceDIte]
  have hwt_le_compl : ∀ (S : Finset Idx) (v : Idx → ZMod 3),
      (∀ i ∈ S, v i = 0) → vecWt v ≤ Sᶜ.card := by
    intro S v hv
    unfold vecWt
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finset.mem_compl]
    intro hiS
    exact hi (hv i hiS)
  have hinj₁ : Function.Injective (H₁.mulVecLin.comp pad₁) := by
    rw [← LinearMap.ker_eq_bot]
    ext u
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mem_bot]
    constructor
    · intro hu
      by_contra hne
      have hpad_ne : pad₁ u ≠ 0 := by
        obtain ⟨⟨i, hi⟩, hui⟩ : ∃ x : ↥A₁ᶜ, u x ≠ 0 := Function.ne_iff.mp hne
        intro hp
        have hpi : pad₁ u i = 0 := congrFun hp i
        rw [hpad₁_pos u i hi] at hpi
        exact hui hpi
      have hlt := hd₁ (pad₁ u) hpad_ne hu
      have hle : vecWt (pad₁ u) ≤ A₁ᶜ.card := by
        apply hwt_le_compl A₁
        intro i hi
        exact hpad₁_neg u i (by simpa using hi)
      omega
    · rintro rfl; simp
  have hinj₂ : Function.Injective (H₂.mulVecLin.comp pad₂) := by
    rw [← LinearMap.ker_eq_bot]
    ext u
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mem_bot]
    constructor
    · intro hu
      by_contra hne
      have hpad_ne : pad₂ u ≠ 0 := by
        obtain ⟨⟨j, hj⟩, huj⟩ : ∃ x : ↥A₂ᶜ, u x ≠ 0 := Function.ne_iff.mp hne
        intro hp
        have hpj : pad₂ u j = 0 := congrFun hp j
        rw [hpad₂_pos u j hj] at hpj
        exact huj hpj
      have hlt := hd₂ (pad₂ u) hpad_ne hu
      have hle : vecWt (pad₂ u) ≤ A₂ᶜ.card := by
        apply hwt_le_compl A₂
        intro j hj
        exact hpad₂_neg u j (by simpa using hj)
      omega
    · rintro rfl; simp
  obtain ⟨J₁, hJ₁⟩ := exists_linear_leftInverse (H₁.mulVecLin.comp pad₁) hinj₁
  obtain ⟨J₂, hJ₂⟩ := exists_linear_leftInverse (H₂.mulVecLin.comp pad₂) hinj₂
  let M_J₁ : Matrix ↥A₁ᶜ (Fin r₁) (ZMod 3) :=
    Matrix.of fun i k => J₁ (Pi.single k 1) i
  let M_J₂ : Matrix ↥A₂ᶜ (Fin r₂) (ZMod 3) :=
    Matrix.of fun j k => J₂ (Pi.single k 1) j
  have hM_J₁_mulVec : ∀ w : Fin r₁ → ZMod 3, M_J₁ *ᵥ w = J₁ w := by
    intro w
    ext i
    have hw : w = ∑ k : Fin r₁, w k • Pi.single k (1 : ZMod 3) := by
      ext k'; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw]
    rw [map_sum]
    simp only [M_J₁, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
      map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hM_J₂_mulVec : ∀ w : Fin r₂ → ZMod 3, M_J₂ *ᵥ w = J₂ w := by
    intro w
    ext j
    have hw : w = ∑ k : Fin r₂, w k • Pi.single k (1 : ZMod 3) := by
      ext k'; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw]
    rw [map_sum]
    simp only [M_J₂, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
      map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  let c : Matrix Idx Idx (ZMod 3) :=
    Matrix.of fun i j =>
      if hj : j ∈ A₂ᶜ then ((x * H₂.transpose) * M_J₂.transpose) i ⟨j, hj⟩ else 0
  let r : Matrix Idx Idx (ZMod 3) :=
    Matrix.of fun i j =>
      if hi : i ∈ A₁ᶜ then (M_J₁ * (H₁ * x)) ⟨i, hi⟩ j else 0
  have hc_pos : ∀ (i j : Idx) (hj : j ∈ A₂ᶜ),
      c i j = ((x * H₂.transpose) * M_J₂.transpose) i ⟨j, hj⟩ := by
    intro i j hj
    change (if h : j ∈ A₂ᶜ then ((x * H₂.transpose) * M_J₂.transpose) i ⟨j, h⟩ else 0) = _
    simp only [hj, ↓reduceDIte]
  have hc_neg : ∀ (i j : Idx), j ∉ A₂ᶜ → c i j = 0 := by
    intro i j hj
    change (if h : j ∈ A₂ᶜ then ((x * H₂.transpose) * M_J₂.transpose) i ⟨j, h⟩ else 0) = 0
    simp only [hj, ↓reduceDIte]
  have hr_pos : ∀ (i j : Idx) (hi : i ∈ A₁ᶜ),
      r i j = (M_J₁ * (H₁ * x)) ⟨i, hi⟩ j := by
    intro i j hi
    change (if h : i ∈ A₁ᶜ then (M_J₁ * (H₁ * x)) ⟨i, h⟩ j else 0) = _
    simp only [hi, ↓reduceDIte]
  have hr_neg : ∀ (i j : Idx), i ∉ A₁ᶜ → r i j = 0 := by
    intro i j hi
    change (if h : i ∈ A₁ᶜ then (M_J₁ * (H₁ * x)) ⟨i, h⟩ j else 0) = 0
    simp only [hi, ↓reduceDIte]
  have hc_mem : ∀ j, (fun i => c i j) ∈ LinearMap.ker H₁.mulVecLin := by
    intro j
    change H₁ *ᵥ (fun i => c i j) = 0
    by_cases hj : j ∈ A₂ᶜ
    · have hcol : (fun i => c i j) =
          (x * H₂.transpose) *ᵥ (fun k => M_J₂ ⟨j, hj⟩ k) := by
        ext i
        rw [hc_pos i j hj]
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [hcol, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hzero, Matrix.zero_mulVec]
    · have hcol : (fun i => c i j) = 0 := by ext i; exact hc_neg i j hj
      rw [hcol, Matrix.mulVec_zero]
  have hr_mem : ∀ i, (fun j => r i j) ∈ LinearMap.ker H₂.mulVecLin := by
    intro i
    change H₂ *ᵥ (fun j => r i j) = 0
    by_cases hi : i ∈ A₁ᶜ
    · ext k
      have h1 : (H₂ *ᵥ (fun j => r i j)) k = ((M_J₁ * (H₁ * x)) * H₂.transpose) ⟨i, hi⟩ k := by
        simp only [Matrix.mulVec, dotProduct, hr_pos i _ hi, Matrix.mul_apply,
          Matrix.transpose_apply, mul_comm]
      rw [h1, Matrix.mul_assoc, hzero, Matrix.mul_zero]
      rfl
    · have hrow : (fun j => r i j) = 0 := by ext j; exact hr_neg i j hi
      rw [hrow, Matrix.mulVec_zero]
  have hc_agree : ∀ i ∈ A₁, ∀ j (hj : j ∈ A₂ᶜ), c i j = x i j := by
    intro i hi j hj
    let u₂ : ↥A₂ᶜ → ZMod 3 := fun j' => x i j'.1
    have hpad_u₂ : pad₂ u₂ = fun j' => x i j' := by
      ext j'
      by_cases hj' : j' ∈ A₂ᶜ
      · rw [hpad₂_pos u₂ j' hj']
      · have hjA₂ : j' ∈ A₂ := Finset.notMem_compl.mp hj'
        rw [hpad₂_neg u₂ j' hj', hrect i hi j' hjA₂]
    have h1 : ((x * H₂.transpose) * M_J₂.transpose) i ⟨j, hj⟩ =
        (M_J₂ *ᵥ (H₂ *ᵥ (pad₂ u₂))) ⟨j, hj⟩ := by
      rw [hpad_u₂]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
    rw [hc_pos i j hj, h1, hM_J₂_mulVec]
    exact congrFun (hJ₂ u₂) ⟨j, hj⟩
  have hr_agree : ∀ i (hi : i ∈ A₁ᶜ), ∀ j ∈ A₂, r i j = x i j := by
    intro i hi j hj
    let u₁ : ↥A₁ᶜ → ZMod 3 := fun i' => x i'.1 j
    have hpad_u₁ : pad₁ u₁ = fun i' => x i' j := by
      ext i'
      by_cases hi' : i' ∈ A₁ᶜ
      · rw [hpad₁_pos u₁ i' hi']
      · have hiA₁ : i' ∈ A₁ := Finset.notMem_compl.mp hi'
        rw [hpad₁_neg u₁ i' hi', hrect i' hiA₁ j hj]
    have h1 : (M_J₁ * (H₁ * x)) ⟨i, hi⟩ j =
        (M_J₁ *ᵥ (H₁ *ᵥ (pad₁ u₁))) ⟨i, hi⟩ := by
      rw [hpad_u₁]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hr_pos i j hi, h1, hM_J₁_mulVec]
    exact congrFun (hJ₁ u₁) ⟨i, hi⟩
  have he_zero : x - c - r = 0 := by
    let e := x - c - r
    change e = 0
    have he_outside : ∀ i j, (i ∈ A₁ ∨ j ∈ A₂) → e i j = 0 := by
      intro i j hij
      dsimp only [e]
      by_cases hi : i ∈ A₁
      · have hr0 : r i j = 0 := hr_neg i j (by simpa using hi)
        by_cases hj : j ∈ A₂
        · have hc0 : c i j = 0 := hc_neg i j (by simpa using hj)
          simp [hrect i hi j hj, hc0, hr0]
        · have hjc : j ∈ A₂ᶜ := Finset.mem_compl.mpr hj
          simp [hc_agree i hi j hjc, hr0]
      · have hj : j ∈ A₂ := hij.resolve_left hi
        have hic : i ∈ A₁ᶜ := Finset.mem_compl.mpr hi
        have hc0 : c i j = 0 := hc_neg i j (by simpa using hj)
        simp [hr_agree i hic j hj, hc0]
    have he_mul : H₁ * e * H₂.transpose = 0 := by
      have hc0 : H₁ * c = 0 := by
        ext k j; exact congrFun (hc_mem j) k
      have hr0 : r * H₂.transpose = 0 := by
        ext i k
        have h := congrFun (hr_mem i) k
        simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, mul_comm] using h
      dsimp only [e]
      rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hzero,
        hc0, Matrix.zero_mul, Matrix.mul_assoc, hr0, Matrix.mul_zero]
      abel
    have he_zero_aux : ∀ (E : Matrix Idx Idx (ZMod 3)),
        (∀ i j, (i ∈ A₁ ∨ j ∈ A₂) → E i j = 0) →
        H₁ * E * H₂.transpose = 0 → E = 0 := by
      intro E hE_out hE_mul
      have hE_assoc : H₁ * (E * H₂.transpose) = 0 := by
        rw [← Matrix.mul_assoc]; exact hE_mul
      have hEH₂_zero : E * H₂.transpose = 0 := by
        ext i k
        by_contra hne
        let v : Idx → ZMod 3 := fun i' => (E * H₂.transpose) i' k
        have hv_ne : v ≠ 0 := fun hv => hne (congrFun hv i)
        have hv_ker : H₁ *ᵥ v = 0 := by
          ext k'
          exact congrFun (congrFun hE_assoc k') k
        have hv_wt : vecWt v ≤ A₁ᶜ.card := by
          apply hwt_le_compl A₁
          intro i' hi'
          change ∑ j, E i' j * H₂ k j = 0
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hE_out i' j (Or.inl hi'), zero_mul]
        have hlt := hd₁ v hv_ne hv_ker
        omega
      ext i j
      by_contra hne
      let w : Idx → ZMod 3 := fun j' => E i j'
      have hw_ne : w ≠ 0 := fun hw => hne (congrFun hw j)
      have hw_ker : H₂ *ᵥ w = 0 := by
        ext k
        have h1 : (E * H₂.transpose) i k = 0 := congrFun (congrFun hEH₂_zero i) k
        have h2 : (H₂ *ᵥ w) k = (E * H₂.transpose) i k :=
          Finset.sum_congr rfl fun j' _ => mul_comm (H₂ k j') (E i j')
        exact h2.trans h1
      have hw_wt : vecWt w ≤ A₂ᶜ.card :=
        hwt_le_compl A₂ w (fun j' hj' => hE_out i j' (Or.inr hj'))
      have hlt := hd₂ w hw_ne hw_ker
      omega
    exact he_zero_aux e he_outside he_mul
  refine ⟨c, r, hc_mem, hr_mem, ?_, ?_, ?_⟩
  · calc
      x = (x - c - r) + (c + r) := by abel
      _ = c + r := by rw [he_zero, zero_add]
  · unfold matColWt
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hnot
    apply hj
    ext i
    exact hc_neg i j hnot
  · unfold matRowWt
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra hnot
    apply hi
    ext j
    exact hr_neg i j hnot

/-- KP23 Lemma 9 (Submatrix Extension): for any `x` with `H₁ * x * H₂ᵀ = 0` (`H₁, H₂` row-surjective)
and `A₁, A₂ : Finset Idx`, there exists `x' : Matrix Idx Idx (ZMod 3)` such that
`H₁ * x' * H₂ᵀ = 0`, `x'` agrees with `x` on `A₁ × A₂`, `matFinrank x' ≤ matFinrank x`,
`colSpace x'` is spanned by `{col j of x' | j ∈ A₂}`, and `rowSpace x'` is spanned by
`{row i of x' | i ∈ A₁}`. -/
theorem exists_submatrix_extension {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {r₁ r₂ : ℕ} (H₁ : Matrix (Fin r₁) Idx (ZMod 3)) (H₂ : Matrix (Fin r₂) Idx (ZMod 3))
    (hsurj₁ : Function.Surjective H₁.mulVec)
    (A₁ A₂ : Finset Idx)
    (x : Matrix Idx Idx (ZMod 3)) (hzero : H₁ * x * H₂.transpose = 0) :
    ∃ x' : Matrix Idx Idx (ZMod 3),
      H₁ * x' * H₂.transpose = 0 ∧
      (∀ i ∈ A₁, ∀ j ∈ A₂, x' i j = x i j) ∧
      matFinrank x' ≤ matFinrank x ∧
      (∃ S₁ : Finset (Idx → ZMod 3),
        (∀ v ∈ S₁, vecWt v ≤ A₁ᶜ.card +
          Finset.sup A₂ (fun j => (A₁.filter fun i => x i j ≠ 0).card)) ∧
        Submodule.span (ZMod 3) (S₁ : Set (Idx → ZMod 3)) = colSpace x') ∧
      (∃ S₂ : Finset (Idx → ZMod 3),
        (∀ v ∈ S₂, vecWt v ≤ A₂ᶜ.card +
          Finset.sup A₁ (fun i => (A₂.filter fun j => x i j ≠ 0).card)) ∧
        Submodule.span (ZMod 3) (S₂ : Set (Idx → ZMod 3)) = rowSpace x') := by
  let C₁ := LinearMap.ker H₁.mulVecLin
  let C₂ := LinearMap.ker H₂.mulVecLin
  let π₁ : (Idx → ZMod 3) →ₗ[ZMod 3] (↥A₁ → ZMod 3) :=
    { toFun := fun v a => v a.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let π₂ : (Idx → ZMod 3) →ₗ[ZMod 3] (↥A₂ → ZMod 3) :=
    { toFun := fun v b => v b.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have build_ext : ∀ (A : Finset Idx) (C : Submodule (ZMod 3) (Idx → ZMod 3))
      (π : (Idx → ZMod 3) →ₗ[ZMod 3] (↥A → ZMod 3)),
      (∀ v (a : ↥A), π v a = v a.1) →
      ∃ g : (↥A → ZMod 3) →ₗ[ZMod 3] (Idx → ZMod 3),
        (∀ y : ↥A → ZMod 3, π (g y) = y) ∧ (∀ u ∈ C, g (π u) ∈ C) := by
    intro A C π hπ
    let CA : Submodule (ZMod 3) (↥A → ZMod 3) := C.map π
    obtain ⟨U', hU'⟩ := Submodule.exists_isCompl CA
    let e := Submodule.prodEquivOfIsCompl CA U' hU'
    have hsurj_πC : Function.Surjective
        (LinearMap.codRestrict CA (π.comp C.subtype) fun ⟨u, hu⟩ => ⟨u, hu, rfl⟩) := by
      rintro ⟨_, ⟨u, hu, rfl⟩⟩
      exact ⟨⟨u, hu⟩, rfl⟩
    obtain ⟨sC, hsC⟩ := exists_linear_rightInverse
      (LinearMap.codRestrict CA (π.comp C.subtype) fun ⟨u, hu⟩ => ⟨u, hu, rfl⟩) hsurj_πC
    let padA : (↥A → ZMod 3) →ₗ[ZMod 3] (Idx → ZMod 3) :=
      { toFun := fun y i => if hi : i ∈ A then y ⟨i, hi⟩ else 0
        map_add' := fun y₁ y₂ => by ext i; by_cases hi : i ∈ A <;> simp [hi]
        map_smul' := fun c y => by ext i; by_cases hi : i ∈ A <;> simp [hi] }
    let g₁_part : ↥CA →ₗ[ZMod 3] (Idx → ZMod 3) := C.subtype.comp sC
    let g₂_part : ↥U' →ₗ[ZMod 3] (Idx → ZMod 3) := padA.comp U'.subtype
    let g : (↥A → ZMod 3) →ₗ[ZMod 3] (Idx → ZMod 3) :=
      (g₁_part.coprod g₂_part).comp e.symm.toLinearMap
    refine ⟨g, ?_, ?_⟩
    · intro y
      rcases e.surjective y with ⟨⟨y₁, y₂⟩, hy⟩
      have hy_symm : e.symm y = (y₁, y₂) := by simpa using congrArg e.symm hy.symm
      have hy_sum : y₁.1 + y₂.1 = y := hy
      have hgy : g y = C.subtype (sC y₁) + padA y₂.1 := by
        simp [g, hy_symm, g₁_part, g₂_part]
      rw [hgy, map_add]
      have hp1 : π (C.subtype (sC y₁)) = y₁.1 := by
        have h := congrArg Subtype.val (hsC y₁)
        exact h
      have hp2 : π (padA y₂.1) = y₂.1 := by
        ext ⟨i, hi⟩
        rw [hπ]
        simp [padA, hi]
      rw [hp1, hp2, hy_sum]
    · intro u hu
      have hmem : π u ∈ CA := ⟨u, hu, rfl⟩
      have he : e (⟨π u, hmem⟩, (0 : ↥U')) = π u := by
        change (⟨π u, hmem⟩ : ↥CA).1 + (0 : ↥U').1 = π u
        simp
      have he_symm : e.symm (π u) = (⟨π u, hmem⟩, (0 : ↥U')) := by
        simpa using congrArg e.symm he.symm
      have hgu : g (π u) = (sC ⟨π u, hmem⟩).1 := by
        simp [g, he_symm, g₁_part, g₂_part]
      rw [hgu]
      exact (sC ⟨π u, hmem⟩).2
  obtain ⟨g₁, hg₁_id, hg₁_C⟩ := build_ext A₁ C₁ π₁ (fun _ _ => rfl)
  obtain ⟨g₂, hg₂_id, hg₂_C⟩ := build_ext A₂ C₂ π₂ (fun _ _ => rfl)
  let M₁ : Matrix Idx ↥A₁ (ZMod 3) := Matrix.of fun i a => g₁ (Pi.single a 1) i
  let M₂ : Matrix Idx ↥A₂ (ZMod 3) := Matrix.of fun j b => g₂ (Pi.single b 1) j
  have hM₁_mulVec : ∀ y : ↥A₁ → ZMod 3, M₁ *ᵥ y = g₁ y := by
    intro y
    ext i
    have hy : y = ∑ a : ↥A₁, y a • Pi.single a (1 : ZMod 3) := by
      ext a'; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hy]
    rw [map_sum]
    simp only [M₁, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
      map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hM₂_mulVec : ∀ y : ↥A₂ → ZMod 3, M₂ *ᵥ y = g₂ y := by
    intro y
    ext j
    have hy : y = ∑ b : ↥A₂, y b • Pi.single b (1 : ZMod 3) := by
      ext b'; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hy]
    rw [map_sum]
    simp only [M₂, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
      map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hM₁_id : ∀ (i : ↥A₁) (a : ↥A₁), M₁ i.1 a = if i = a then 1 else 0 := by
    intro i a
    have h := congrFun (hg₁_id (Pi.single a 1)) i
    simpa [M₁, π₁, Pi.single_apply, eq_comm] using h
  have hM₂_id : ∀ (j : ↥A₂) (b : ↥A₂), M₂ j.1 b = if j = b then 1 else 0 := by
    intro j b
    have h := congrFun (hg₂_id (Pi.single b 1)) j
    simpa [M₂, π₂, Pi.single_apply, eq_comm] using h
  let xSub : Matrix ↥A₁ ↥A₂ (ZMod 3) := Matrix.of fun a b => x a.1 b.1
  let x' : Matrix Idx Idx (ZMod 3) := M₁ * xSub * M₂.transpose
  obtain ⟨c₀, r₀, hc₀, hr₀, hx_decomp⟩ :=
    (mem_dualTensor_iff_mul_eq_zero H₁ H₂ hsurj₁ x).mpr hzero
  let c₀Sub : Matrix ↥A₁ ↥A₂ (ZMod 3) := Matrix.of fun a b => c₀ a.1 b.1
  let r₀Sub : Matrix ↥A₁ ↥A₂ (ZMod 3) := Matrix.of fun a b => r₀ a.1 b.1
  have hx'_zero : H₁ * x' * H₂.transpose = 0 := by
    apply (mem_dualTensor_iff_mul_eq_zero H₁ H₂ hsurj₁ x').mp
    refine ⟨M₁ * c₀Sub * M₂.transpose, M₁ * r₀Sub * M₂.transpose, ?_, ?_, ?_⟩
    · intro j
      have hcol : (fun i => (M₁ * c₀Sub * M₂.transpose) i j) =
          ∑ b : ↥A₂, M₂ j b • g₁ (π₁ (fun i => c₀ i b.1)) := by
        ext i
        have h1 : ∀ b : ↥A₂, g₁ (π₁ (fun i' => c₀ i' b.1)) i = (M₁ * c₀Sub) i b := by
          intro b
          have hm := congrFun (hM₁_mulVec (π₁ (fun i' => c₀ i' b.1))) i
          simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, c₀Sub, π₁] using hm.symm
        simp [Matrix.mul_apply, ← h1, mul_comm]
      rw [hcol]
      exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hg₁_C _ (hc₀ b.1))
    · intro i
      have hrow : (fun j => (M₁ * r₀Sub * M₂.transpose) i j) =
          ∑ a : ↥A₁, M₁ i a • g₂ (π₂ (fun j => r₀ a.1 j)) := by
        ext j
        have h1 : ∀ a : ↥A₁, g₂ (π₂ (fun j' => r₀ a.1 j')) j = (r₀Sub * M₂.transpose) a j := by
          intro a
          have hm := congrFun (hM₂_mulVec (π₂ (fun j' => r₀ a.1 j'))) j
          simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, r₀Sub, π₂, mul_comm] using hm.symm
        rw [Matrix.mul_assoc]
        simp only [Matrix.mul_apply, ← h1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hrow]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hg₂_C _ (hr₀ a.1))
    · have hsub : xSub = c₀Sub + r₀Sub := by
        ext a b; simp [xSub, c₀Sub, r₀Sub, hx_decomp]
      dsimp only [x']
      rw [hsub, Matrix.mul_add, Matrix.add_mul]
  have hx'_agree : ∀ i ∈ A₁, ∀ j ∈ A₂, x' i j = x i j := by
    intro i hi j hj
    change (∑ b : ↥A₂, (∑ a : ↥A₁, M₁ i a * x a.1 b.1) * M₂ j b) = x i j
    have h1 : ∀ b : ↥A₂, (∑ a : ↥A₁, M₁ i a * x a.1 b.1) = x i b.1 := by
      intro b
      have hm := hM₁_id ⟨i, hi⟩
      simp [hm]
    simp_rw [h1]
    have hm₂ := hM₂_id ⟨j, hj⟩
    simp [hm₂]
  have hx'_rank : matFinrank x' ≤ matFinrank x := by
    have hcol_le : colSpace x' ≤ (xSub.mulVecLin.range).map M₁.mulVecLin := by
      rintro _ ⟨v, rfl⟩
      change (M₁ * xSub * M₂.transpose) *ᵥ v ∈ _
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact ⟨xSub *ᵥ (M₂.transpose *ᵥ v), ⟨M₂.transpose *ᵥ v, rfl⟩, rfl⟩
    have hsub_le : xSub.mulVecLin.range ≤ (colSpace x).map π₁ := by
      rintro _ ⟨u, rfl⟩
      let uPad : Idx → ZMod 3 := fun j => if hj : j ∈ A₂ then u ⟨j, hj⟩ else 0
      refine ⟨x *ᵥ uPad, ⟨uPad, rfl⟩, ?_⟩
      ext ⟨i, hi⟩
      simp only [π₁, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct, xSub, Matrix.of_apply]
      calc
        ∑ j : Idx, x i j * uPad j
          = ∑ j ∈ A₂, x i j * uPad j := by
              symm
              apply Finset.sum_subset (Finset.subset_univ A₂)
              intro j _ hj; simp [uPad, hj]
        _ = ∑ b ∈ A₂.attach, x i b.1 * uPad b.1 := (Finset.sum_attach A₂ _).symm
        _ = ∑ b : ↥A₂, x i b.1 * u b := by
              rw [← Finset.univ_eq_attach]
              refine Finset.sum_congr rfl fun b _ => ?_
              simp [uPad, b.2]
    calc
      matFinrank x' ≤ Module.finrank (ZMod 3) ↥((xSub.mulVecLin.range).map M₁.mulVecLin) :=
        Submodule.finrank_mono hcol_le
      _ ≤ Module.finrank (ZMod 3) ↥(xSub.mulVecLin.range) :=
        Submodule.finrank_map_le M₁.mulVecLin _
      _ ≤ Module.finrank (ZMod 3) ↥((colSpace x).map π₁) :=
        Submodule.finrank_mono hsub_le
      _ ≤ matFinrank x := Submodule.finrank_map_le π₁ (colSpace x)
  have hx'_col_A₂ : ∀ (i : Idx) (b : ↥A₂), x' i b.1 = (M₁ * xSub) i b := by
    intro i b
    change (∑ b' : ↥A₂, (M₁ * xSub) i b' * M₂ b.1 b') = (M₁ * xSub) i b
    simp [hM₂_id b]
  have hx'_row_A₁ : ∀ (a : ↥A₁) (j : Idx), x' a.1 j = (xSub * M₂.transpose) a j := by
    intro a j
    change (∑ b : ↥A₂, (∑ a' : ↥A₁, M₁ a.1 a' * xSub a' b) * M₂ j b) =
      ∑ b : ↥A₂, xSub a b * M₂ j b
    have h1 : ∀ b : ↥A₂, (∑ a' : ↥A₁, M₁ a.1 a' * xSub a' b) = xSub a b := by
      intro b; simp [hM₁_id a]
    simp_rw [h1]
  let S₁ : Finset (Idx → ZMod 3) := A₂.image (fun j => fun i => x' i j)
  let S₂ : Finset (Idx → ZMod 3) := A₁.image (fun i => fun j => x' i j)
  refine ⟨x', hx'_zero, hx'_agree, hx'_rank, ⟨S₁, ?_, ?_⟩, ⟨S₂, ?_, ?_⟩⟩
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
    have hsplit : (Finset.univ.filter fun i : Idx => x' i j ≠ 0) ⊆
        A₁ᶜ ∪ (A₁.filter fun i => x i j ≠ 0) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_cases hiA₁ : i ∈ A₁
      · apply Finset.mem_union_right
        rw [Finset.mem_filter]
        exact ⟨hiA₁, by rwa [← hx'_agree i hiA₁ j hj]⟩
      · exact Finset.mem_union_left _ (Finset.mem_compl.mpr hiA₁)
    calc
      vecWt (fun i => x' i j) ≤ (A₁ᶜ ∪ (A₁.filter fun i => x i j ≠ 0)).card :=
        Finset.card_le_card hsplit
      _ ≤ A₁ᶜ.card + (A₁.filter fun i => x i j ≠ 0).card := Finset.card_union_le _ _
      _ ≤ A₁ᶜ.card + Finset.sup A₂ (fun j' => (A₁.filter fun i => x i j' ≠ 0).card) :=
        Nat.add_le_add_left (Finset.le_sup (f := fun j' => (A₁.filter fun i => x i j' ≠ 0).card) hj) _
  · apply le_antisymm
    · rw [Submodule.span_le]
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      change (x' *ᵥ Pi.single j 1) i = x' i j
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · rintro _ ⟨u, rfl⟩
      change x' *ᵥ u ∈ _
      have hexp : x' *ᵥ u = ∑ b : ↥A₂, (M₂.transpose *ᵥ u) b • (fun i => x' i b.1) := by
        have hmv : x' *ᵥ u = (M₁ * xSub) *ᵥ (M₂.transpose *ᵥ u) :=
          (Matrix.mulVec_mulVec u (M₁ * xSub) M₂.transpose).symm
        ext i
        rw [hmv, Finset.sum_apply]
        change ∑ b : ↥A₂, (M₁ * xSub) i b * (M₂.transpose *ᵥ u) b =
          ∑ b : ↥A₂, (M₂.transpose *ᵥ u) b * x' i b.1
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hx'_col_A₂ i b, mul_comm]
      rw [hexp]
      refine Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_image_of_mem _ b.2
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    have hsplit : (Finset.univ.filter fun j : Idx => x' i j ≠ 0) ⊆
        A₂ᶜ ∪ (A₂.filter fun j => x i j ≠ 0) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_cases hjA₂ : j ∈ A₂
      · apply Finset.mem_union_right
        rw [Finset.mem_filter]
        exact ⟨hjA₂, by rwa [← hx'_agree i hi j hjA₂]⟩
      · exact Finset.mem_union_left _ (Finset.mem_compl.mpr hjA₂)
    calc
      vecWt (fun j => x' i j) ≤ (A₂ᶜ ∪ (A₂.filter fun j => x i j ≠ 0)).card :=
        Finset.card_le_card hsplit
      _ ≤ A₂ᶜ.card + (A₂.filter fun j => x i j ≠ 0).card := Finset.card_union_le _ _
      _ ≤ A₂ᶜ.card + Finset.sup A₁ (fun i' => (A₂.filter fun j => x i' j ≠ 0).card) :=
        Nat.add_le_add_left (Finset.le_sup (f := fun i' => (A₂.filter fun j => x i' j ≠ 0).card) hi) _
  · apply le_antisymm
    · rw [Submodule.span_le]
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      ext j
      change (x'.transpose *ᵥ Pi.single i 1) j = x' i j
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · rintro _ ⟨u, rfl⟩
      change x'.transpose *ᵥ u ∈ _
      have hexp : x'.transpose *ᵥ u = ∑ a : ↥A₁, (M₁.transpose *ᵥ u) a • (fun j => x' a.1 j) := by
        have hxt : x'.transpose = (M₂ * xSub.transpose) * M₁.transpose := by
          dsimp only [x']
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        have hmv : x'.transpose *ᵥ u = (M₂ * xSub.transpose) *ᵥ (M₁.transpose *ᵥ u) := by
          rw [hxt]
          exact (Matrix.mulVec_mulVec u (M₂ * xSub.transpose) M₁.transpose).symm
        ext j
        rw [hmv, Finset.sum_apply]
        change ∑ a : ↥A₁, (M₂ * xSub.transpose) j a * (M₁.transpose *ᵥ u) a =
          ∑ a : ↥A₁, (M₁.transpose *ᵥ u) a * x' a.1 j
        refine Finset.sum_congr rfl fun a _ => ?_
        have htr : (M₂ * xSub.transpose) j a = (xSub * M₂.transpose) a j := by
          change ∑ b : ↥A₂, M₂ j b * xSub a b = ∑ b : ↥A₂, xSub a b * M₂ j b
          exact Finset.sum_congr rfl fun b _ => mul_comm (M₂ j b) (xSub a b)
        rw [htr, hx'_row_A₁ a j, mul_comm]
      rw [hexp]
      refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_image_of_mem _ a.2

/-- Extract an `m`-element linearly independent tuple `v : Fin m → (Idx → ZMod 3)` from a finite
spanning set `S` of a submodule `W` with `m = finrank W`. -/
theorem exists_basis_of_span_finset {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (S : Finset (Idx → ZMod 3)) (W : Submodule (ZMod 3) (Idx → ZMod 3))
    (hspan : Submodule.span (ZMod 3) (S : Set (Idx → ZMod 3)) = W) :
    ∃ v : Fin (Module.finrank (ZMod 3) ↥W) → (Idx → ZMod 3),
      LinearIndependent (ZMod 3) v ∧
      (∀ t, v t ∈ S) ∧
      Submodule.span (ZMod 3) (Set.range v) = W := by
  obtain ⟨b, hb_sub, hb_span, hli⟩ :=
    exists_linearIndependent (ZMod 3) (S : Set (Idx → ZMod 3))
  let _ : Fintype b := Fintype.ofFinite b
  have hb_span_W : Submodule.span (ZMod 3) b = W := hb_span.trans hspan
  have hcard : Fintype.card b = Module.finrank (ZMod 3) ↥W := by
    have h1 := finrank_span_eq_card hli
    have hrange : Set.range ((↑) : b → Idx → ZMod 3) = b := Subtype.range_coe
    rw [hrange, hb_span_W] at h1
    exact h1.symm
  let e : Fin (Module.finrank (ZMod 3) ↥W) ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun t => (e t : Idx → ZMod 3), hli.comp e e.injective, ?_, ?_⟩
  · intro t
    exact hb_sub (e t).2
  · have hrng : Set.range (fun t => (e t : Idx → ZMod 3)) = b := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩; exact (e t).2
      · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
    rw [hrng, hb_span_W]

/-- KP23 Lemma 5 Property `(*)` on a linear code `C ⊆ (Idx → ZMod 3)` with weight parameter
`w_max` and dimension cap `r_min`: for every `1 ≤ m ≤ r_min` and every linearly independent
`m`-tuple `v : Fin m → (Idx → ZMod 3)` of vectors of weight `≤ w_max`,
`2 * finrank (C ⊓ span (range v)) < m`. -/
def HasPropertyStar {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (C : Submodule (ZMod 3) (Idx → ZMod 3)) (w_max r_min : ℕ) : Prop :=
  ∀ (m : ℕ), 1 ≤ m → m ≤ r_min →
    ∀ (v : Fin m → (Idx → ZMod 3)),
      LinearIndependent (ZMod 3) v →
      (∀ t : Fin m, vecWt (v t) ≤ w_max) →
      2 * Module.finrank (ZMod 3) ↥(C ⊓ Submodule.span (ZMod 3) (Set.range v)) < m

/-- KP23 Lemma 10 (distance part): if `C` satisfies `HasPropertyStar C w_max r_min` with
`1 ≤ r_min`, then every nonzero `u ∈ C` has Hamming weight `w_max < vecWt u`. -/
theorem dist_gt_of_hasPropertyStar {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {C : Submodule (ZMod 3) (Idx → ZMod 3)} {w_max r_min : ℕ}
    (hr : 1 ≤ r_min) (hstar : HasPropertyStar C w_max r_min)
    (u : Idx → ZMod 3) (hu_ne : u ≠ 0) (hu_mem : u ∈ C) :
    w_max < vecWt u := by
  by_contra hnot
  have hle : vecWt u ≤ w_max := Nat.le_of_not_lt hnot
  let v : Fin 1 → (Idx → ZMod 3) := fun _ => u
  have hli : LinearIndependent (ZMod 3) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hgu : g 0 • u = 0 := by simpa [v] using hg
    exact (smul_eq_zero.mp hgu).resolve_right hu_ne
  have hlt := hstar 1 le_rfl hr v hli (fun _ => hle)
  have hsub : Submodule.span (ZMod 3) (Set.range v) ≤ C := by
    rw [Submodule.span_le]
    rintro _ ⟨_, rfl⟩
    exact hu_mem
  rw [inf_of_le_right hsub, finrank_span_eq_card hli, Fintype.card_fin] at hlt
  omega

/-- Row-sum identity `matEntryWt x = ∑ i : Idx, vecWt (row i of x)`. -/
theorem matEntryWt_eq_sum_rowWt {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (x : Matrix Idx Idx (ZMod 3)) :
    matEntryWt x = ∑ i : Idx, (Finset.univ.filter fun j : Idx => x i j ≠ 0).card := by
  unfold matEntryWt
  have huniv : (Finset.univ : Finset (Idx × Idx)) = Finset.univ ×ˢ Finset.univ := rfl
  rw [huniv, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_filter]

/-- Column-sum identity `matEntryWt x = ∑ j : Idx, vecWt (col j of x)`. -/
theorem matEntryWt_eq_sum_colWt {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (x : Matrix Idx Idx (ZMod 3)) :
    matEntryWt x = ∑ j : Idx, (Finset.univ.filter fun i : Idx => x i j ≠ 0).card := by
  unfold matEntryWt
  have huniv : (Finset.univ : Finset (Idx × Idx)) = Finset.univ ×ˢ Finset.univ := rfl
  rw [huniv, Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.card_filter]

/-- If `matFinrank x = 0`, then `x = 0`. -/
theorem eq_zero_of_matFinrank_eq_zero {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (x : Matrix Idx Idx (ZMod 3)) (h0 : matFinrank x = 0) : x = 0 := by
  have h0' : Module.finrank (ZMod 3) ↥(colSpace x) = 0 := h0
  have hbot_rk : Module.finrank (ZMod 3) ↥(⊥ : Submodule (ZMod 3) (Idx → ZMod 3)) =
      Module.finrank (ZMod 3) ↥(colSpace x) := by
    rw [h0', finrank_bot]
  have hbot : colSpace x = ⊥ := (Submodule.eq_of_le_of_finrank_eq bot_le hbot_rk).symm
  ext i j
  have hmem : x *ᵥ Pi.single j (1 : ZMod 3) ∈ colSpace x := ⟨Pi.single j 1, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have hi := congrFun hmem i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi

/-- KP23 Theorem 1 + Lemma 10 deterministic criterion specialized to `Δ = 256 * u` (`u ≥ 1`):
if `H₁, H₂` are row-surjective, both `ker H₁` and `ker H₂` satisfy `HasPropertyStar _ (2 * u) (64 * u)`,
and no matrix `x` with `matEntryWt x ≤ u * u` and `64 * u ≤ matFinrank x` satisfies
`H₁ * x * H₂ᵀ = 0`, then `(ker H₁, ker H₂)` is `(innerRelRob * Δ)`-product-expanding. -/
theorem isProductExpanding_of_criteria {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {u r₁ r₂ : ℕ} (hu : 1 ≤ u) (hcard : Fintype.card Idx = 256 * u)
    (H₁ : Matrix (Fin r₁) Idx (ZMod 3)) (H₂ : Matrix (Fin r₂) Idx (ZMod 3))
    (hsurj₁ : Function.Surjective H₁.mulVec)
    (hstar₁ : HasPropertyStar (LinearMap.ker H₁.mulVecLin) (2 * u) (64 * u))
    (hstar₂ : HasPropertyStar (LinearMap.ker H₂.mulVecLin) (2 * u) (64 * u))
    (hno_high : ∀ x : Matrix Idx Idx (ZMod 3),
      matEntryWt x ≤ u * u → 64 * u ≤ matFinrank x → H₁ * x * H₂.transpose ≠ 0) :
    IsProductExpanding (LinearMap.ker H₁.mulVecLin) (LinearMap.ker H₂.mulVecLin)
      (innerRelRob * (Fintype.card Idx : ℝ)) := by
  intro c₀ r₀ hc₀ hr₀
  let x := c₀ + r₀
  have hzero : H₁ * x * H₂.transpose = 0 :=
    (mem_dualTensor_iff_mul_eq_zero H₁ H₂ hsurj₁ x).mp ⟨c₀, r₀, hc₀, hr₀, rfl⟩
  by_cases hheavy : u * u < matEntryWt x
  · refine ⟨c₀, r₀, hc₀, hr₀, rfl, ?_⟩
    have hcol_le : matColWt c₀ ≤ 256 * u := by
      unfold matColWt
      exact (Finset.card_filter_le _ _).trans (by simp [hcard])
    have hrow_le : matRowWt r₀ ≤ 256 * u := by
      unfold matRowWt
      exact (Finset.card_filter_le _ _).trans (by simp [hcard])
    have hcol_r : (matColWt c₀ : ℝ) ≤ 256 * (u : ℝ) := by exact_mod_cast hcol_le
    have hrow_r : (matRowWt r₀ : ℝ) ≤ 256 * (u : ℝ) := by exact_mod_cast hrow_le
    have hwt_r : (u : ℝ) * (u : ℝ) ≤ (matEntryWt x : ℝ) := by
      exact_mod_cast (Nat.le_of_lt hheavy)
    rw [hcard]
    unfold innerRelRob
    push_cast
    nlinarith
  · have hlight : matEntryWt x ≤ u * u := Nat.le_of_not_lt hheavy
    have hrk_lt : matFinrank x < 64 * u := by
      by_contra hnot
      exact hno_high x hlight (Nat.le_of_not_lt hnot) hzero
    let A₁ : Finset Idx :=
      Finset.univ.filter fun i : Idx => (Finset.univ.filter fun j : Idx => x i j ≠ 0).card ≤ u
    let A₂ : Finset Idx :=
      Finset.univ.filter fun j : Idx => (Finset.univ.filter fun i : Idx => x i j ≠ 0).card ≤ u
    have hA₁c_markov : (u + 1) * A₁ᶜ.card ≤ matEntryWt x := by
      rw [matEntryWt_eq_sum_rowWt]
      calc
        (u + 1) * A₁ᶜ.card = ∑ _i ∈ A₁ᶜ, (u + 1) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ A₁ᶜ, (Finset.univ.filter fun j : Idx => x i j ≠ 0).card := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hnot : i ∉ A₁ := Finset.mem_compl.mp hi
          simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
          exact hnot
        _ ≤ ∑ i : Idx, (Finset.univ.filter fun j : Idx => x i j ≠ 0).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hA₂c_markov : (u + 1) * A₂ᶜ.card ≤ matEntryWt x := by
      rw [matEntryWt_eq_sum_colWt]
      calc
        (u + 1) * A₂ᶜ.card = ∑ _j ∈ A₂ᶜ, (u + 1) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ A₂ᶜ, (Finset.univ.filter fun i : Idx => x i j ≠ 0).card := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hnot : j ∉ A₂ := Finset.mem_compl.mp hj
          simp only [A₂, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
          exact hnot
        _ ≤ ∑ j : Idx, (Finset.univ.filter fun i : Idx => x i j ≠ 0).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hA₁c_lt : A₁ᶜ.card < u := by nlinarith
    have hA₂c_lt : A₂ᶜ.card < u := by nlinarith
    have hd₁_dist : ∀ v : Idx → ZMod 3, v ≠ 0 → H₁ *ᵥ v = 0 → A₁ᶜ.card < vecWt v := by
      intro v hv hker
      have hgt := dist_gt_of_hasPropertyStar (by omega) hstar₁ v hv hker
      omega
    have hd₂_dist : ∀ v : Idx → ZMod 3, v ≠ 0 → H₂ *ᵥ v = 0 → A₂ᶜ.card < vecWt v := by
      intro v hv hker
      have hgt := dist_gt_of_hasPropertyStar (by omega) hstar₂ v hv hker
      omega
    obtain ⟨x', hx'_zero, hx'_agree, hx'_rank, ⟨S₁, hS₁_wt, hS₁_span⟩, ⟨S₂, hS₂_wt, hS₂_span⟩⟩ :=
      exists_submatrix_extension H₁ H₂ hsurj₁ A₁ A₂ x hzero
    have hx'_eq_zero : x' = 0 := by
      by_contra hx'_ne
      have hm_pos : 1 ≤ matFinrank x' := by
        by_contra hm0
        have hm_eq : matFinrank x' = 0 := by omega
        exact hx'_ne (eq_zero_of_matFinrank_eq_zero x' hm_eq)
      have hm_le : matFinrank x' ≤ 64 * u := by omega
      have hsup₁ : Finset.sup A₂ (fun j => (A₁.filter fun i => x i j ≠ 0).card) ≤ u := by
        apply Finset.sup_le
        intro j hj
        have hj' : (Finset.univ.filter fun i : Idx => x i j ≠ 0).card ≤ u := by
          simpa [A₂] using hj
        exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ A₁))).trans hj'
      have hsup₂ : Finset.sup A₁ (fun i => (A₂.filter fun j => x i j ≠ 0).card) ≤ u := by
        apply Finset.sup_le
        intro i hi
        have hi' : (Finset.univ.filter fun j : Idx => x i j ≠ 0).card ≤ u := by
          simpa [A₁] using hi
        exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ A₂))).trans hi'
      obtain ⟨v₁, hv₁_li, hv₁_mem, hv₁_span⟩ :=
        exists_basis_of_span_finset S₁ (colSpace x') hS₁_span
      obtain ⟨v₂, hv₂_li, hv₂_mem, hv₂_span⟩ :=
        exists_basis_of_span_finset S₂ (rowSpace x') hS₂_span
      have hv₁_wt : ∀ t, vecWt (v₁ t) ≤ 2 * u := fun t => by
        have h1 := hS₁_wt (v₁ t) (hv₁_mem t)
        omega
      have hv₂_wt : ∀ t, vecWt (v₂ t) ≤ 2 * u := fun t => by
        have h2 := hS₂_wt (v₂ t) (hv₂_mem t)
        omega
      have hlt₁ := hstar₁ (Module.finrank (ZMod 3) ↥(colSpace x')) hm_pos hm_le v₁ hv₁_li hv₁_wt
      rw [hv₁_span, inf_comm] at hlt₁
      change 2 * Module.finrank (ZMod 3) ↥(colSpace x' ⊓ H₁.mulVecLin.ker) < matFinrank x' at hlt₁
      have hrow_rk : Module.finrank (ZMod 3) ↥(rowSpace x') = matFinrank x' :=
        finrank_rowSpace_eq_matFinrank x'
      have hm_row_pos : 1 ≤ Module.finrank (ZMod 3) ↥(rowSpace x') := by omega
      have hm_row_le : Module.finrank (ZMod 3) ↥(rowSpace x') ≤ 64 * u := by omega
      have hlt₂ := hstar₂ (Module.finrank (ZMod 3) ↥(rowSpace x'))
        hm_row_pos hm_row_le v₂ hv₂_li hv₂_wt
      rw [hv₂_span, inf_comm, hrow_rk] at hlt₂
      have hge := matFinrank_le_inter_add_inter H₁ H₂ x' hx'_zero
      omega
    have hrect : ∀ i ∈ A₁, ∀ j ∈ A₂, x i j = 0 := by
      intro i hi j hj
      rw [← hx'_agree i hi j hj, hx'_eq_zero, Matrix.zero_apply]
    obtain ⟨c, r, hc_mem, hr_mem, hx_eq, hcol_le, hrow_le⟩ :=
      zero_rectangle_decomp H₁ H₂ A₁ A₂ hd₁_dist hd₂_dist x hzero hrect
    refine ⟨c, r, hc_mem, hr_mem, hx_eq, ?_⟩
    have hsum_markov : u * (matColWt c + matRowWt r) ≤ 2 * matEntryWt x := by
      have h1 : u * matColWt c ≤ matEntryWt x := by
        calc
          u * matColWt c ≤ u * A₂ᶜ.card := Nat.mul_le_mul_left u hcol_le
          _ ≤ (u + 1) * A₂ᶜ.card := Nat.mul_le_mul_right _ (Nat.le_succ u)
          _ ≤ matEntryWt x := hA₂c_markov
      have h2 : u * matRowWt r ≤ matEntryWt x := by
        calc
          u * matRowWt r ≤ u * A₁ᶜ.card := Nat.mul_le_mul_left u hrow_le
          _ ≤ (u + 1) * A₁ᶜ.card := Nat.mul_le_mul_right _ (Nat.le_succ u)
          _ ≤ matEntryWt x := hA₁c_markov
      rw [Nat.mul_add, Nat.two_mul]
      exact Nat.add_le_add h1 h2
    have hsum_r : (u : ℝ) * ((matColWt c : ℝ) + (matRowWt r : ℝ)) ≤ 2 * (matEntryWt x : ℝ) := by
      exact_mod_cast hsum_markov
    have hu_r : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
    have hwt_nonneg : (0 : ℝ) ≤ (matColWt c : ℝ) + (matRowWt r : ℝ) := by positivity
    rw [hcard]
    unfold innerRelRob
    push_cast
    nlinarith

/-! ## 5. Finite Matrix Counting, Fiber Uniformity, and `exists_ternaryInnerCodePair` -/

section MatrixCounting

open scoped Classical

/-- Cardinality of a `ZMod 3`-submodule `W` equals `3 ^ finrank W`. -/
theorem card_submodule_zmod3 {V : Type} [AddCommGroup V] [Module (ZMod 3) V]
    [FiniteDimensional (ZMod 3) V] (W : Submodule (ZMod 3) V) [Fintype ↥W] :
    Fintype.card ↥W = 3 ^ Module.finrank (ZMod 3) ↥W := by
  let b := Module.finBasis (ZMod 3) ↥W
  have heqv := Fintype.card_congr b.equivFun.toEquiv
  rw [heqv, Fintype.card_pi]
  simp [ZMod.card]

/-- Cardinality of `Matrix (Fin r) Idx (ZMod 3)` equals `3 ^ (r * card Idx)`. -/
theorem card_matrix_zmod3 {Idx : Type} [Fintype Idx] [DecidableEq Idx] (r : ℕ) :
    Fintype.card (Matrix (Fin r) Idx (ZMod 3)) = 3 ^ (r * Fintype.card Idx) := by
  have heqv : Fintype.card (Matrix (Fin r) Idx (ZMod 3)) =
      Fintype.card (Fin r → Idx → ZMod 3) := rfl
  rw [heqv, Fintype.card_pi]
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]
  rw [← pow_mul, mul_comm]

/-- Number of functions `f : T → ZMod 3` of exact support size `j` is at most
`(card T).choose j * 2 ^ j`. -/
theorem card_support_eq_le {T : Type} [Fintype T] [DecidableEq T] (j : ℕ) :
    (Finset.univ.filter fun f : T → ZMod 3 =>
      (Finset.univ.filter fun t : T => f t ≠ 0).card = j).card ≤
      (Fintype.card T).choose j * 2 ^ j := by
  let NonZero3 := {c : ZMod 3 // c ≠ 0}
  have hcard_nz : Fintype.card NonZero3 = 2 := by decide
  have hfixed : ∀ S : Finset T, S.card = j →
      (Finset.univ.filter fun f : T → ZMod 3 =>
        (Finset.univ.filter fun t : T => f t ≠ 0) = S).card ≤ 2 ^ j := by
    intro S hScard
    let Src := {f : T → ZMod 3 //
      f ∈ Finset.univ.filter fun g : T → ZMod 3 =>
        (Finset.univ.filter fun t : T => g t ≠ 0) = S}
    let ψ : Src → (↥S → NonZero3) := fun ⟨f, hf⟩ ⟨t, ht⟩ =>
      ⟨f t, by
        have hS : (Finset.univ.filter fun t' : T => f t' ≠ 0) = S :=
          (Finset.mem_filter.mp hf).2
        rw [← hS] at ht
        exact (Finset.mem_filter.mp ht).2⟩
    have hψ_inj : Function.Injective ψ := by
      rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hEq
      have hS₁ : (Finset.univ.filter fun t' : T => f₁ t' ≠ 0) = S :=
        (Finset.mem_filter.mp hf₁).2
      have hS₂ : (Finset.univ.filter fun t' : T => f₂ t' ≠ 0) = S :=
        (Finset.mem_filter.mp hf₂).2
      apply Subtype.ext
      ext t
      by_cases ht : t ∈ S
      · exact congrArg Subtype.val (congrFun hEq ⟨t, ht⟩)
      · have hf₁0 : f₁ t = 0 := by
          by_contra hne
          apply ht; rw [← hS₁]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩
        have hf₂0 : f₂ t = 0 := by
          by_contra hne
          apply ht; rw [← hS₂]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩
        change f₁ t = f₂ t
        rw [hf₁0, hf₂0]
    have hle := Fintype.card_le_of_injective ψ hψ_inj
    rw [Fintype.card_coe, Fintype.card_pi] at hle
    simpa [hcard_nz, hScard] using hle
  have hsub :
      (Finset.univ.filter fun f : T → ZMod 3 =>
        (Finset.univ.filter fun t : T => f t ≠ 0).card = j) ⊆
      ((Finset.univ : Finset T).powersetCard j).biUnion fun S =>
        Finset.univ.filter fun f : T → ZMod 3 =>
          (Finset.univ.filter fun t : T => f t ≠ 0) = S := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rw [Finset.mem_biUnion]
    exact ⟨Finset.univ.filter fun t : T => f t ≠ 0,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hf⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ f, rfl⟩⟩
  calc
    (Finset.univ.filter fun f : T → ZMod 3 =>
        (Finset.univ.filter fun t : T => f t ≠ 0).card = j).card
      ≤ (((Finset.univ : Finset T).powersetCard j).biUnion fun S =>
          Finset.univ.filter fun f : T → ZMod 3 =>
            (Finset.univ.filter fun t : T => f t ≠ 0) = S).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ S ∈ (Finset.univ : Finset T).powersetCard j,
          (Finset.univ.filter fun f : T → ZMod 3 =>
            (Finset.univ.filter fun t : T => f t ≠ 0) = S).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ (Finset.univ : Finset T).powersetCard j, 2 ^ j :=
        Finset.sum_le_sum fun S hS => hfixed S (Finset.mem_powersetCard.mp hS).2
    _ = (Fintype.card T).choose j * 2 ^ j := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]

/-- Hamming ball bound over `ZMod 3`: at most `∑_{j=0}^w (card T choose j) * 2^j` functions
`f : T → ZMod 3` have support size `≤ w`. -/
theorem card_support_le_sum_choose {T : Type} [Fintype T] [DecidableEq T] (w : ℕ) :
    (Finset.univ.filter fun f : T → ZMod 3 =>
      (Finset.univ.filter fun t : T => f t ≠ 0).card ≤ w).card ≤
      ∑ j ∈ Finset.range (w + 1), (Fintype.card T).choose j * 2 ^ j := by
  have hsub :
      (Finset.univ.filter fun f : T → ZMod 3 =>
        (Finset.univ.filter fun t : T => f t ≠ 0).card ≤ w) ⊆
      (Finset.range (w + 1)).biUnion fun j =>
        Finset.univ.filter fun f : T → ZMod 3 =>
          (Finset.univ.filter fun t : T => f t ≠ 0).card = j := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rw [Finset.mem_biUnion]
    exact ⟨(Finset.univ.filter fun t : T => f t ≠ 0).card,
      Finset.mem_range.mpr (Nat.lt_succ_of_le hf),
      Finset.mem_filter.mpr ⟨Finset.mem_univ f, rfl⟩⟩
  calc
    (Finset.univ.filter fun f : T → ZMod 3 =>
        (Finset.univ.filter fun t : T => f t ≠ 0).card ≤ w).card
      ≤ ((Finset.range (w + 1)).biUnion fun j =>
          Finset.univ.filter fun f : T → ZMod 3 =>
            (Finset.univ.filter fun t : T => f t ≠ 0).card = j).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range (w + 1),
          (Finset.univ.filter fun f : T → ZMod 3 =>
            (Finset.univ.filter fun t : T => f t ≠ 0).card = j).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range (w + 1), (Fintype.card T).choose j * 2 ^ j :=
        Finset.sum_le_sum fun j _ => card_support_eq_le j

/-- Rational binomial tail inequality: for `W ≤ N` and `1 ≤ K`,
`∑_{j=0}^W (N choose j) * 2^j ≤ K^W * (1 + 2 / K)^N` in `ℚ`. -/
theorem sum_choose_two_pow_le_rat (N W K : ℕ) (hWN : W ≤ N) (hK : 1 ≤ K) :
    ((∑ j ∈ Finset.range (W + 1), N.choose j * 2 ^ j : ℕ) : ℚ) ≤
      (K : ℚ) ^ W * (1 + 2 / (K : ℚ)) ^ N := by
  have hK_pos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hK_ge1 : (1 : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK
  let z : ℚ := 1 / (K : ℚ)
  have hz_pos : 0 < z := one_div_pos.mpr hK_pos
  have hz_le1 : z ≤ 1 := div_le_one_of_le₀ hK_ge1 (le_of_lt hK_pos)
  have hmul :
      z ^ W * ((∑ j ∈ Finset.range (W + 1), N.choose j * 2 ^ j : ℕ) : ℚ) ≤
        (1 + 2 * z) ^ N := by
    push_cast
    rw [Finset.mul_sum]
    calc
      ∑ j ∈ Finset.range (W + 1), z ^ W * ((N.choose j : ℚ) * (2 : ℚ) ^ j)
        ≤ ∑ j ∈ Finset.range (W + 1), z ^ j * ((N.choose j : ℚ) * (2 : ℚ) ^ j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjW : j ≤ W := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          have hpow : z ^ W ≤ z ^ j :=
            pow_le_pow_of_le_one (le_of_lt hz_pos) hz_le1 hjW
          have hnn : (0 : ℚ) ≤ (N.choose j : ℚ) * (2 : ℚ) ^ j := by positivity
          exact mul_le_mul_of_nonneg_right hpow hnn
      _ = ∑ j ∈ Finset.range (W + 1), (2 * z) ^ j * (1 : ℚ) ^ (N - j) * (N.choose j : ℚ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_pow, one_pow, mul_one]
          ring
      _ ≤ ∑ j ∈ Finset.range (N + 1), (2 * z) ^ j * (1 : ℚ) ^ (N - j) * (N.choose j : ℚ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.add_le_add_right hWN 1)) ?_
          intro j _ _
          have hnn : (0 : ℚ) ≤ (2 * z) ^ j * (1 : ℚ) ^ (N - j) * (N.choose j : ℚ) := by
            positivity
          exact hnn
      _ = (2 * z + 1) ^ N := (add_pow (2 * z) (1 : ℚ) N).symm
      _ = (1 + 2 * z) ^ N := by ring
  have hKz : (K : ℚ) ^ W * z ^ W = 1 := by
    rw [← mul_pow]
    dsimp only [z]
    rw [mul_one_div_cancel (ne_of_gt hK_pos), one_pow]
  have hKw_nn : (0 : ℚ) ≤ (K : ℚ) ^ W := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hmul hKw_nn
  rw [← mul_assoc, hKz, one_mul] at hscaled
  simpa [z, div_eq_mul_inv, mul_comm] using hscaled

/-- Vector Hamming ball bound at `Δ = 256 * u`, `w = 2 * u`:
`#{v : Idx → ZMod 3 | vecWt v ≤ 2 * u} ≤ 3 ^ (13 * u)`. -/
theorem card_vecWt_le_2u {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (u : ℕ) (hcard : Fintype.card Idx = 256 * u) :
    (Finset.univ.filter fun v : Idx → ZMod 3 => vecWt v ≤ 2 * u).card ≤ 3 ^ (13 * u) := by
  have h1 : (Finset.univ.filter fun v : Idx → ZMod 3 => vecWt v ≤ 2 * u).card ≤
      ∑ j ∈ Finset.range (2 * u + 1), (256 * u).choose j * 2 ^ j := by
    have h0 := card_support_le_sum_choose (T := Idx) (2 * u)
    simpa [vecWt, hcard] using h0
  have hrat : ((∑ j ∈ Finset.range (2 * u + 1), (256 * u).choose j * 2 ^ j : ℕ) : ℚ) ≤
      ((3 ^ (13 * u) : ℕ) : ℚ) := by
    have hbin := sum_choose_two_pow_le_rat (256 * u) (2 * u) 128 (by omega) (by decide)
    have h64 : ((65 / 64 : ℚ) ^ 64) ≤ 3 := by norm_num
    have h256 : ((65 / 64 : ℚ) ^ 256) ≤ 81 := by
      have hpow4 : (((65 / 64 : ℚ) ^ 64) ^ 4) ≤ (3 : ℚ) ^ 4 :=
        pow_le_pow_left₀ (by positivity) h64 4
      have heq : ((65 / 64 : ℚ) ^ 64) ^ 4 = (65 / 64 : ℚ) ^ 256 := by norm_num
      have h81 : (3 : ℚ) ^ 4 = 81 := by norm_num
      linarith
    have hbase : (128 : ℚ) ^ 2 * ((65 / 64 : ℚ) ^ 256) ≤ (3 : ℚ) ^ 13 := by
      have h3_13 : (128 : ℚ) ^ 2 * 81 ≤ (3 : ℚ) ^ 13 := by norm_num
      nlinarith
    have hrew : (128 : ℚ) ^ (2 * u) * (1 + 2 / (128 : ℚ)) ^ (256 * u) =
        ((128 : ℚ) ^ 2 * ((65 / 64 : ℚ) ^ 256)) ^ u := by
      have h128 : (1 + 2 / (128 : ℚ)) = (65 / 64 : ℚ) := by norm_num
      rw [h128, pow_mul, pow_mul, ← mul_pow]
    calc
      ((∑ j ∈ Finset.range (2 * u + 1), (256 * u).choose j * 2 ^ j : ℕ) : ℚ)
        ≤ (128 : ℚ) ^ (2 * u) * (1 + 2 / (128 : ℚ)) ^ (256 * u) := hbin
      _ = ((128 : ℚ) ^ 2 * ((65 / 64 : ℚ) ^ 256)) ^ u := hrew
      _ ≤ ((3 : ℚ) ^ 13) ^ u := pow_le_pow_left₀ (by positivity) hbase u
      _ = ((3 ^ (13 * u) : ℕ) : ℚ) := by push_cast; rw [← pow_mul]
  exact h1.trans (Nat.cast_le.mp hrat)

/-- Matrix entry-weight ball bound at `Δ = 256 * u`, `W = u * u`:
`#{x : Matrix Idx Idx (ZMod 3) | matEntryWt x ≤ u * u} ≤ 3 ^ (518 * (u * u))`. -/
theorem card_matEntryWt_le_u2 {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (u : ℕ) (hcard : Fintype.card Idx = 256 * u) :
    (Finset.univ.filter fun x : Matrix Idx Idx (ZMod 3) => matEntryWt x ≤ u * u).card ≤
      3 ^ (518 * (u * u)) := by
  let eqv : Matrix Idx Idx (ZMod 3) ≃ (Idx × Idx → ZMod 3) :=
    { toFun := fun x p => x p.1 p.2
      invFun := fun f => Matrix.of fun i j => f (i, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard_eq :
      (Finset.univ.filter fun x : Matrix Idx Idx (ZMod 3) => matEntryWt x ≤ u * u).card =
      (Finset.univ.filter fun f : Idx × Idx → ZMod 3 =>
        (Finset.univ.filter fun p : Idx × Idx => f p ≠ 0).card ≤ u * u).card := by
    refine Finset.card_bij (fun x _ => eqv x) ?_ ?_ ?_
    · intro x hx
      have hx' : matEntryWt x ≤ u * u := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩
    · intro x₁ _ x₂ _ h; exact eqv.injective h
    · intro f hf
      have hf' : (Finset.univ.filter fun p : Idx × Idx => f p ≠ 0).card ≤ u * u :=
        (Finset.mem_filter.mp hf).2
      refine ⟨eqv.symm f, ?_, eqv.apply_symm_apply f⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'⟩
  have hcard_prod : Fintype.card (Idx × Idx) = 65536 * (u * u) := by
    rw [Fintype.card_prod, hcard]
    ring
  have h1 :
      (Finset.univ.filter fun x : Matrix Idx Idx (ZMod 3) => matEntryWt x ≤ u * u).card ≤
        ∑ j ∈ Finset.range (u * u + 1), (65536 * (u * u)).choose j * 2 ^ j := by
    rw [hcard_eq]
    have h0 := card_support_le_sum_choose (T := Idx × Idx) (u * u)
    simpa [hcard_prod] using h0
  have hrat : ((∑ j ∈ Finset.range (u * u + 1), (65536 * (u * u)).choose j * 2 ^ j : ℕ) : ℚ) ≤
      ((3 ^ (518 * (u * u)) : ℕ) : ℚ) := by
    have hbin :=
      sum_choose_two_pow_le_rat (65536 * (u * u)) (u * u) 256 (by omega) (by decide)
    have h128 : ((129 / 128 : ℚ) ^ 128) ≤ 3 := by norm_num
    have hpow512 : (((129 / 128 : ℚ) ^ 128) ^ 512) ≤ (3 : ℚ) ^ 512 :=
      pow_le_pow_left₀ (by positivity) h128 512
    have h65536 : ((129 / 128 : ℚ) ^ 65536) ≤ (3 : ℚ) ^ 512 := by
      have heq : (((129 / 128 : ℚ) ^ 128) ^ 512) = (129 / 128 : ℚ) ^ 65536 := by
        rw [← pow_mul]
      rwa [heq] at hpow512
    have hbase : (256 : ℚ) * ((129 / 128 : ℚ) ^ 65536) ≤ (3 : ℚ) ^ 518 := by
      have h256 : (256 : ℚ) ≤ (3 : ℚ) ^ 6 := by norm_num
      calc
        (256 : ℚ) * ((129 / 128 : ℚ) ^ 65536)
          ≤ (3 : ℚ) ^ 6 * (3 : ℚ) ^ 512 :=
            mul_le_mul h256 h65536 (by positivity) (by positivity)
        _ = (3 : ℚ) ^ 518 := by rw [← pow_add]
    have hrew : (256 : ℚ) ^ (u * u) * (1 + 2 / (256 : ℚ)) ^ (65536 * (u * u)) =
        ((256 : ℚ) * ((129 / 128 : ℚ) ^ 65536)) ^ (u * u) := by
      have hfrac : (1 + 2 / (256 : ℚ)) = (129 / 128 : ℚ) := by norm_num
      rw [hfrac, pow_mul ((129 / 128 : ℚ)) 65536 (u * u), ← mul_pow]
    calc
      ((∑ j ∈ Finset.range (u * u + 1), (65536 * (u * u)).choose j * 2 ^ j : ℕ) : ℚ)
        ≤ (256 : ℚ) ^ (u * u) * (1 + 2 / (256 : ℚ)) ^ (65536 * (u * u)) := hbin
      _ = ((256 : ℚ) * ((129 / 128 : ℚ) ^ 65536)) ^ (u * u) := hrew
      _ ≤ ((3 : ℚ) ^ 518) ^ (u * u) := pow_le_pow_left₀ (by positivity) hbase (u * u)
      _ = ((3 ^ (518 * (u * u)) : ℕ) : ℚ) := by push_cast; rw [← pow_mul]
  exact h1.trans (Nat.cast_le.mp hrat)

/-- Exact count of `r × Idx` matrices over `ZMod 3` annihilating a `k`-element linearly independent
tuple `v : Fin k → (Idx → ZMod 3)`: `3 ^ (r * (card Idx - k))`. -/
theorem card_matrices_annihilating_indep {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {k : ℕ} (r : ℕ) (v : Fin k → (Idx → ZMod 3)) (hv : LinearIndependent (ZMod 3) v) :
    (Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
      Submodule.span (ZMod 3) (Set.range v) ≤ LinearMap.ker H.mulVecLin).card =
      3 ^ (r * (Fintype.card Idx - k)) := by
  let W := Submodule.span (ZMod 3) (Set.range v)
  let _ : Fintype ↥(dualSubcode W) := Fintype.ofFinite ↥(dualSubcode W)
  have hfinW : Module.finrank (ZMod 3) ↥W = k := by
    simpa [W] using finrank_span_eq_card hv
  have hk_le : k ≤ Fintype.card Idx := by
    have h1 := Submodule.finrank_le W
    rw [hfinW, Module.finrank_pi] at h1
    exact h1
  have hfin_perp : Module.finrank (ZMod 3) ↥(dualSubcode W) = Fintype.card Idx - k := by
    have h := finrank_dualSubcode_add W
    omega
  have hiff : ∀ H : Matrix (Fin r) Idx (ZMod 3),
      W ≤ LinearMap.ker H.mulVecLin ↔ ∀ i : Fin r, (fun j => H i j) ∈ dualSubcode W := by
    intro H
    constructor
    · intro hW i u hu
      have h0 : H *ᵥ u = 0 := hW hu
      exact congrFun h0 i
    · intro hrows u hu
      change H *ᵥ u = 0
      ext i
      exact hrows i u hu
  let eqv : {H : Matrix (Fin r) Idx (ZMod 3) // W ≤ LinearMap.ker H.mulVecLin} ≃
      (Fin r → ↥(dualSubcode W)) :=
    { toFun := fun ⟨H, hH⟩ i => ⟨fun j => H i j, (hiff H).mp hH i⟩
      invFun := fun f => ⟨Matrix.of fun i j => (f i).1 j, (hiff _).mpr fun i => (f i).2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hcard1 :
      (Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
        W ≤ LinearMap.ker H.mulVecLin).card =
      Fintype.card {H : Matrix (Fin r) Idx (ZMod 3) // W ≤ LinearMap.ker H.mulVecLin} :=
    (Fintype.card_subtype _).symm
  rw [hcard1, Fintype.card_congr eqv, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, card_submodule_zmod3 (dualSubcode W), hfin_perp, ← pow_mul, mul_comm]

/-- Canonical pivot-reduced `k`-tuple on `Fin m → ZMod 3` associated with a `k`-element pivot set
`I : Finset (Fin m)` (`hI : I.card = k`) and free entries `M : Fin k → (↥Iᶜ → ZMod 3)`. -/
def canonicalPivotVec {m k : ℕ} (I : Finset (Fin m)) (hI : I.card = k)
    (M : Fin k → (↥Iᶜ → ZMod 3)) : Fin k → (Fin m → ZMod 3) :=
  let e_I : Fin k ≃ ↥I := (Fintype.equivFinOfCardEq ((Fintype.card_coe I).trans hI)).symm
  fun s j =>
    if hj : j ∈ I then
      if ⟨j, hj⟩ = e_I s then 1 else 0
    else
      M s ⟨j, Finset.mem_compl.mpr hj⟩

theorem canonicalPivotVec_linearIndependent {m k : ℕ} (I : Finset (Fin m)) (hI : I.card = k)
    (M : Fin k → (↥Iᶜ → ZMod 3)) :
    LinearIndependent (ZMod 3) (canonicalPivotVec I hI M) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s₀
  let e_I : Fin k ≃ ↥I := (Fintype.equivFinOfCardEq ((Fintype.card_coe I).trans hI)).symm
  have heval := congrFun hc (e_I s₀).1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  have hterm : ∀ s : Fin k,
      c s * canonicalPivotVec I hI M s (e_I s₀).1 = if s = s₀ then c s₀ else 0 := by
    intro s
    have hj : (e_I s₀).1 ∈ I := (e_I s₀).2
    unfold canonicalPivotVec
    simp only [hj, ↓reduceDIte]
    have hsub_s₀ : (⟨(e_I s₀).1, hj⟩ : ↥I) = e_I s₀ := Subtype.ext rfl
    change c s * (if (⟨(e_I s₀).1, hj⟩ : ↥I) = e_I s then 1 else 0) = _
    rw [hsub_s₀]
    by_cases hss : s = s₀
    · subst hss; simp
    · have hne : e_I s₀ ≠ e_I s := fun hEq => hss (e_I.injective hEq).symm
      simp [hne, hss]
  simp_rw [hterm] at heval
  simpa using heval

/-- Elementary Gauss-Jordan pivot extraction on `Fin m → ZMod 3`: any submodule `U₀` with
`k ≤ finrank U₀` contains `canonicalPivotVec I hI M` for some `k`-element `I` and free matrix `M`. -/
theorem exists_canonicalPivotVec_mem {m : ℕ} :
    ∀ (k : ℕ) (U₀ : Submodule (ZMod 3) (Fin m → ZMod 3)),
      k ≤ Module.finrank (ZMod 3) ↥U₀ →
      ∃ (I : Finset (Fin m)) (hI : I.card = k) (M : Fin k → (↥Iᶜ → ZMod 3)),
        ∀ s : Fin k, canonicalPivotVec I hI M s ∈ U₀
  | 0, U₀, _ =>
    ⟨∅, Finset.card_empty, Fin.elim0, fun s => Fin.elim0 s⟩
  | k + 1, U₀, hk1 => by
    let d := Module.finrank (ZMod 3) ↥U₀
    let bU := Module.finBasis (ZMod 3) ↥U₀
    let w : Fin m → ZMod 3 := (bU ⟨k, Nat.lt_of_succ_le hk1⟩).1
    have hw_U₀ : w ∈ U₀ := (bU ⟨k, Nat.lt_of_succ_le hk1⟩).2
    let fSub : Fin k → ↥U₀ := fun s => bU ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.le_of_succ_le hk1)⟩
    have hf_li : LinearIndependent (ZMod 3) (fun s : Fin k => (fSub s).1) := by
      have h1 : LinearIndependent (ZMod 3) fSub :=
        bU.linearIndependent.comp (fun s : Fin k => ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.le_of_succ_le hk1)⟩)
          (fun s₁ s₂ h => Fin.ext (by simpa using congrArg Fin.val h))
      exact h1.map' U₀.subtype U₀.ker_subtype
    let U' : Submodule (ZMod 3) (Fin m → ZMod 3) :=
      Submodule.span (ZMod 3) (Set.range fun s : Fin k => (fSub s).1)
    have hU'_le : U' ≤ U₀ := by
      rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      exact (fSub s).2
    have hU'_rk : k ≤ Module.finrank (ZMod 3) ↥U' := by
      rw [finrank_span_eq_card hf_li, Fintype.card_fin]
    have hw_not_U' : w ∉ U' := by
      intro hw_mem
      let b' : Module.Basis (Fin k) (ZMod 3) ↥U' := Module.Basis.span hf_li
      let c : Fin k → ZMod 3 := fun s => (b'.repr ⟨w, hw_mem⟩) s
      have hc_val : ∑ s : Fin k, c s • (fSub s).1 = w := by
        have hrepr := b'.sum_repr ⟨w, hw_mem⟩
        have hval := congrArg Subtype.val hrepr
        rw [AddSubmonoidClass.coe_finsetSum] at hval
        refine (Finset.sum_congr rfl fun s _ => ?_).trans hval
        have hbs : (b' s).1 = (fSub s).1 := congrArg Subtype.val (Module.Basis.span_apply hf_li s)
        change c s • (fSub s).1 = ((b'.repr ⟨w, hw_mem⟩) s • b' s).1
        rw [SetLike.val_smul, hbs]
      have hc : ∑ s : Fin k, c s • fSub s = ⟨w, hw_U₀⟩ := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum]
        exact hc_val
      let g : Fin d → ZMod 3 := fun idx =>
        if hlt : idx.1 < k then c ⟨idx.1, hlt⟩
        else if idx.1 = k then -1 else 0
      have hsum_g : ∑ idx : Fin d, g idx • bU idx = 0 := by
        have hsplit :
            ∑ idx : Fin d, g idx • bU idx =
              (∑ s : Fin k, c s • fSub s) + (-1 : ZMod 3) • bU ⟨k, Nat.lt_of_succ_le hk1⟩ := by
          have hsub_eq :
              ∑ idx : Fin d, g idx • bU idx =
                ∑ idx ∈ (Finset.univ : Finset (Fin d)).filter (fun idx => idx.1 ≤ k),
                  g idx • bU idx := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro idx _ hnot
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            have hgt : k < idx.1 := Nat.lt_of_not_ge hnot
            have h1 : ¬ idx.1 < k := by omega
            have h2 : idx.1 ≠ k := by omega
            simp [g, h1, h2]
          rw [hsub_eq]
          let emb : Fin (k + 1) ↪ Fin d :=
            ⟨fun t => ⟨t.1, Nat.lt_of_lt_of_le t.2 hk1⟩,
              fun t₁ t₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
          have hfilter_eq :
              (Finset.univ : Finset (Fin d)).filter (fun idx => idx.1 ≤ k) =
                (Finset.univ : Finset (Fin (k + 1))).map emb := by
            ext idx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
            constructor
            · intro hle
              exact ⟨⟨idx.1, Nat.lt_succ_of_le hle⟩, rfl⟩
            · rintro ⟨t, rfl⟩
              exact Nat.le_of_lt_succ t.2
          rw [hfilter_eq, Finset.sum_map, Fin.sum_univ_castSucc]
          congr 1
          · refine Finset.sum_congr rfl fun s _ => ?_
            have hlt : (emb s.castSucc).1 < k := s.2
            change g (emb s.castSucc) • bU (emb s.castSucc) = c s • fSub s
            have hg_val : g (emb s.castSucc) = c s := by
              dsimp only [g]
              simp only [hlt, ↓reduceDIte]
              rfl
            rw [hg_val]
            rfl
          · have hg_last : g (emb (Fin.last k)) = -1 := by
              change (if h : k < k then c ⟨k, h⟩ else if k = k then -1 else 0) = -1
              simp
            rw [hg_last]
            rfl
        rw [hsplit, hc]
        change (⟨w, hw_U₀⟩ : ↥U₀) + (-1 : ZMod 3) • (⟨w, hw_U₀⟩ : ↥U₀) = 0
        simp
      have hg0 := Fintype.linearIndependent_iff.mp bU.linearIndependent g hsum_g ⟨k, Nat.lt_of_succ_le hk1⟩
      have hgk : g ⟨k, Nat.lt_of_succ_le hk1⟩ = -1 := by simp [g]
      rw [hgk] at hg0
      exact absurd hg0 (by decide)
    obtain ⟨I, hI, M, hM⟩ := exists_canonicalPivotVec_mem k U' hU'_rk
    let u' := canonicalPivotVec I hI M
    let e_I : Fin k ≃ ↥I := (Fintype.equivFinOfCardEq ((Fintype.card_coe I).trans hI)).symm
    have hu'_I : ∀ (s : Fin k) (a : ↥I), u' s a.1 = if a = e_I s then 1 else 0 := by
      intro s a
      have ha : a.1 ∈ I := a.2
      dsimp only [u', canonicalPivotVec]
      simp only [ha, ↓reduceDIte]
      rfl
    let w₀ : Fin m → ZMod 3 := w - ∑ s : Fin k, w (e_I s).1 • u' s
    have hw₀_U₀ : w₀ ∈ U₀ :=
      Submodule.sub_mem _ hw_U₀
        (Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (hU'_le (hM s)))
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0
      have hw_eq : w = ∑ s : Fin k, w (e_I s).1 • u' s := sub_eq_zero.mp h0
      apply hw_not_U'
      rw [hw_eq]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (hM s)
    have hw₀_on_I : ∀ j ∈ I, w₀ j = 0 := by
      intro j hj
      let a : ↥I := ⟨j, hj⟩
      dsimp only [w₀]
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : ∀ s : Fin k, w (e_I s).1 * u' s j = if e_I.symm a = s then w j else 0 := by
        intro s
        have hu := hu'_I s a
        change u' s j = if a = e_I s then 1 else 0 at hu
        rw [hu]
        by_cases hs : e_I.symm a = s
        · have ha : a = e_I s := by rw [← hs]; simp
          have h_if1 : (if a = e_I s then (1 : ZMod 3) else 0) = 1 := by simp [ha]
          have h_if2 : (if e_I.symm a = s then w j else 0) = w j := by simp [hs]
          rw [h_if1, mul_one, h_if2]
          exact congrArg w (congrArg Subtype.val ha.symm)
        · have ha : a ≠ e_I s := fun hEq => hs (by rw [hEq]; simp)
          simp only [ha, hs, ↓reduceIte, mul_zero]
      simp_rw [h1]
      simp
    obtain ⟨j_star, hj_ne⟩ : ∃ j, w₀ j ≠ 0 := Function.ne_iff.mp hw₀_ne
    have hj_not_I : j_star ∉ I := fun hjI => hj_ne (hw₀_on_I j_star hjI)
    let w₁ : Fin m → ZMod 3 := (w₀ j_star)⁻¹ • w₀
    have hw₁_U₀ : w₁ ∈ U₀ := Submodule.smul_mem _ _ hw₀_U₀
    have hw₁_jstar : w₁ j_star = 1 := by
      change (w₀ j_star)⁻¹ * w₀ j_star = 1
      exact inv_mul_cancel₀ hj_ne
    have hw₁_on_I : ∀ j ∈ I, w₁ j = 0 := fun j hj => by
      change (w₀ j_star)⁻¹ * w₀ j = 0
      rw [hw₀_on_I j hj, mul_zero]
    let I' : Finset (Fin m) := insert j_star I
    have hI' : I'.card = k + 1 := by
      rw [Finset.card_insert_of_notMem hj_not_I, hI]
    let e_I' : Fin (k + 1) ≃ ↥I' := (Fintype.equivFinOfCardEq ((Fintype.card_coe I').trans hI')).symm
    let rawVec : ↥I' → (Fin m → ZMod 3) := fun a =>
      if hEq : a.1 = j_star then
        w₁
      else
        have haI : a.1 ∈ I := (Finset.mem_insert.mp a.2).resolve_left hEq
        let s := e_I.symm ⟨a.1, haI⟩
        u' s - (u' s j_star) • w₁
    have hraw_mem : ∀ a : ↥I', rawVec a ∈ U₀ := by
      intro a
      dsimp only [rawVec]
      by_cases hEq : a.1 = j_star
      · simp only [hEq, ↓reduceDIte]; exact hw₁_U₀
      · simp only [hEq, ↓reduceDIte]
        exact Submodule.sub_mem _ (hU'_le (hM _)) (Submodule.smul_mem _ _ hw₁_U₀)
    have hraw_on_I' : ∀ (a b : ↥I'), rawVec a b.1 = if b = a then 1 else 0 := by
      intro a b
      dsimp only [rawVec]
      by_cases ha : a.1 = j_star
      · simp only [ha, ↓reduceDIte]
        by_cases hb : b.1 = j_star
        · have hba : b = a := Subtype.ext (hb.trans ha.symm)
          simp only [hba, ↓reduceIte]
          rw [ha, hw₁_jstar]
        · have hba : b ≠ a := fun h => hb (congrArg Subtype.val h ▸ ha)
          have hbI : b.1 ∈ I := (Finset.mem_insert.mp b.2).resolve_left hb
          simp only [hba, ↓reduceIte, hw₁_on_I b.1 hbI]
      · simp only [ha, ↓reduceDIte]
        have haI : a.1 ∈ I := (Finset.mem_insert.mp a.2).resolve_left ha
        let s := e_I.symm ⟨a.1, haI⟩
        by_cases hb : b.1 = j_star
        · have hba : b ≠ a := fun h => ha (hb ▸ (congrArg Subtype.val h).symm)
          simp only [hba, ↓reduceIte, hb]
          change u' s j_star - u' s j_star * w₁ j_star = 0
          rw [hw₁_jstar, mul_one, sub_self]
        · have hbI : b.1 ∈ I := (Finset.mem_insert.mp b.2).resolve_left hb
          have hw₁b : w₁ b.1 = 0 := hw₁_on_I b.1 hbI
          change u' s b.1 - u' s j_star * w₁ b.1 = if b = a then 1 else 0
          rw [hw₁b, mul_zero, sub_zero]
          have hu_val := hu'_I s ⟨b.1, hbI⟩
          change u' s b.1 = if (⟨b.1, hbI⟩ : ↥I) = e_I s then 1 else 0 at hu_val
          rw [hu_val]
          have hes : e_I s = ⟨a.1, haI⟩ := e_I.apply_symm_apply ⟨a.1, haI⟩
          rw [hes]
          by_cases hba : b = a
          · have hval : b.1 = a.1 := congrArg (fun x : ↥I' => x.1) hba
            have hsub_eq : (⟨b.1, hbI⟩ : ↥I) = ⟨a.1, haI⟩ := Subtype.ext hval
            rw [hsub_eq]
            simp only [hba, ↓reduceIte]
          · have hsub_ne : (⟨b.1, hbI⟩ : ↥I) ≠ ⟨a.1, haI⟩ := fun h =>
              hba (Subtype.ext (congrArg (fun x : ↥I => x.1) h))
            simp only [hba, hsub_ne, ↓reduceIte]
    let M' : Fin (k + 1) → (↥I'ᶜ → ZMod 3) := fun t j => rawVec (e_I' t) j.1
    refine ⟨I', hI', M', ?_⟩
    intro t
    have hEq : canonicalPivotVec I' hI' M' t = rawVec (e_I' t) := by
      ext j
      unfold canonicalPivotVec
      by_cases hj : j ∈ I'
      · simp only [hj, ↓reduceDIte]
        have hr := hraw_on_I' (e_I' t) ⟨j, hj⟩
        exact hr.symm
      · simp only [hj, ↓reduceDIte, M']
    rw [hEq]
    exact hraw_mem (e_I' t)

/-- Pivot-coordinate upper bound (KP23 Lemma 3 without Grassmannians): for any linearly independent
`v : Fin m → (Idx → ZMod 3)` and `1 ≤ k ≤ m`,
`#{H : Matrix (Fin r) Idx (ZMod 3) | k ≤ finrank (ker H ⊓ span (range v))}
  ≤ 2 ^ m * 3 ^ (k * (m - k)) * 3 ^ (r * (card Idx - k))`. -/
theorem card_matrices_ker_inter_ge {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {m k : ℕ} (r : ℕ) (hkm : k ≤ m)
    (v : Fin m → (Idx → ZMod 3)) (hv : LinearIndependent (ZMod 3) v) :
    (Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
      k ≤ Module.finrank (ZMod 3) ↥(LinearMap.ker H.mulVecLin ⊓
        Submodule.span (ZMod 3) (Set.range v))).card ≤
      2 ^ m * 3 ^ (k * (m - k)) * 3 ^ (r * (Fintype.card Idx - k)) := by
  let V := Submodule.span (ZMod 3) (Set.range v)
  let bV : Module.Basis (Fin m) (ZMod 3) ↥V := Module.Basis.span hv
  let liftLin : (Fin m → ZMod 3) →ₗ[ZMod 3] (Idx → ZMod 3) :=
    V.subtype.comp bV.equivFun.symm.toLinearMap
  have hlift_inj : Function.Injective liftLin :=
    V.injective_subtype.comp bV.equivFun.symm.injective
  have hfixed_I : ∀ (I : Finset (Fin m)), I ∈ (Finset.univ : Finset (Fin m)).powersetCard k →
      ∀ (hI : I.card = k),
      ((Finset.univ : Finset (Fin k → (↥Iᶜ → ZMod 3))).biUnion fun M =>
        Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
          Submodule.span (ZMod 3) (Set.range fun s => liftLin (canonicalPivotVec I hI M s)) ≤
            LinearMap.ker H.mulVecLin).card ≤
        3 ^ (k * (m - k)) * 3 ^ (r * (Fintype.card Idx - k)) := by
    intro I _ hI
    have hIc_card : Iᶜ.card = m - k := by
      rw [Finset.card_compl, Fintype.card_fin, hI]
    have hM_card : Fintype.card (Fin k → (↥Iᶜ → ZMod 3)) = 3 ^ (k * (m - k)) := by
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        hIc_card, ZMod.card, ← pow_mul, mul_comm]
    calc
      ((Finset.univ : Finset (Fin k → (↥Iᶜ → ZMod 3))).biUnion fun M =>
          Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
            Submodule.span (ZMod 3) (Set.range fun s => liftLin (canonicalPivotVec I hI M s)) ≤
              LinearMap.ker H.mulVecLin).card
        ≤ ∑ M : (Fin k → (↥Iᶜ → ZMod 3)),
            (Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
              Submodule.span (ZMod 3) (Set.range fun s => liftLin (canonicalPivotVec I hI M s)) ≤
                LinearMap.ker H.mulVecLin).card :=
          Finset.card_biUnion_le
      _ = ∑ _M : (Fin k → (↥Iᶜ → ZMod 3)), 3 ^ (r * (Fintype.card Idx - k)) := by
          refine Finset.sum_congr rfl fun M _ => ?_
          have hli_u := canonicalPivotVec_linearIndependent I hI M
          have hli_w : LinearIndependent (ZMod 3) (fun s => liftLin (canonicalPivotVec I hI M s)) :=
            hli_u.map' liftLin (LinearMap.ker_eq_bot.mpr hlift_inj)
          exact card_matrices_annihilating_indep r _ hli_w
      _ = 3 ^ (k * (m - k)) * 3 ^ (r * (Fintype.card Idx - k)) := by
          rw [Finset.sum_const, Finset.card_univ, hM_card, smul_eq_mul]
  let PS := (Finset.univ : Finset (Fin m)).powersetCard k
  have hsub :
      (Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
        k ≤ Module.finrank (ZMod 3) ↥(LinearMap.ker H.mulVecLin ⊓ V)) ⊆
      PS.attach.biUnion fun ⟨I, hImem⟩ =>
        (Finset.univ : Finset (Fin k → (↥Iᶜ → ZMod 3))).biUnion fun M =>
          Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
            Submodule.span (ZMod 3)
              (Set.range fun s => liftLin (canonicalPivotVec I (Finset.mem_powersetCard.mp hImem).2 M s)) ≤
              LinearMap.ker H.mulVecLin := by
    intro H hH
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH
    let K_in_V : Submodule (ZMod 3) ↥V := (LinearMap.ker H.mulVecLin ⊓ V).comap V.subtype
    have hK_rk : Module.finrank (ZMod 3) ↥K_in_V =
        Module.finrank (ZMod 3) ↥(LinearMap.ker H.mulVecLin ⊓ V) :=
      LinearEquiv.finrank_eq
        (Submodule.comapSubtypeEquivOfLe (inf_le_right : LinearMap.ker H.mulVecLin ⊓ V ≤ V))
    let U₀ : Submodule (ZMod 3) (Fin m → ZMod 3) := K_in_V.map bV.equivFun.toLinearMap
    have hU₀_rk : k ≤ Module.finrank (ZMod 3) ↥U₀ := by
      have heq : Module.finrank (ZMod 3) ↥U₀ = Module.finrank (ZMod 3) ↥K_in_V :=
        (LinearEquiv.finrank_eq (bV.equivFun.submoduleMap K_in_V)).symm
      omega
    obtain ⟨I, hI, M, hM⟩ := exists_canonicalPivotVec_mem k U₀ hU₀_rk
    have hImem : I ∈ PS := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩
    rw [Finset.mem_biUnion]
    refine ⟨⟨I, hImem⟩, Finset.mem_attach _ _, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨M, Finset.mem_univ M, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ H, ?_⟩
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    have hmem_U₀ : canonicalPivotVec I hI M s ∈ U₀ := hM s
    rcases hmem_U₀ with ⟨y, hyK, hy_eq⟩
    have hsymm : bV.equivFun.symm (canonicalPivotVec I hI M s) = y := by
      rw [← hy_eq]; simp
    have hproof : (Finset.mem_powersetCard.mp hImem).2 = hI := Subsingleton.elim _ _
    rw [hproof]
    change (V.subtype (bV.equivFun.symm (canonicalPivotVec I hI M s))) ∈ LinearMap.ker H.mulVecLin
    rw [hsymm]
    exact hyK.1
  have hPS_le : PS.card ≤ 2 ^ m := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have h1 := Nat.sum_range_choose m
    have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)
    have hle_sum : m.choose k ≤ ∑ i ∈ Finset.range (m + 1), m.choose i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    omega
  calc
    (Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
        k ≤ Module.finrank (ZMod 3) ↥(LinearMap.ker H.mulVecLin ⊓ V)).card
      ≤ (PS.attach.biUnion fun ⟨I, hImem⟩ =>
          (Finset.univ : Finset (Fin k → (↥Iᶜ → ZMod 3))).biUnion fun M =>
            Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
              Submodule.span (ZMod 3)
                (Set.range fun s =>
                  liftLin (canonicalPivotVec I (Finset.mem_powersetCard.mp hImem).2 M s)) ≤
                LinearMap.ker H.mulVecLin).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ x ∈ PS.attach,
          ((Finset.univ : Finset (Fin k → (↥x.1ᶜ → ZMod 3))).biUnion fun M =>
            Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
              Submodule.span (ZMod 3)
                (Set.range fun s =>
                  liftLin (canonicalPivotVec x.1 (Finset.mem_powersetCard.mp x.2).2 M s)) ≤
                LinearMap.ker H.mulVecLin).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ PS.attach, 3 ^ (k * (m - k)) * 3 ^ (r * (Fintype.card Idx - k)) :=
        Finset.sum_le_sum fun ⟨I, hImem⟩ _ =>
          hfixed_I I hImem (Finset.mem_powersetCard.mp hImem).2
    _ = PS.card * (3 ^ (k * (m - k)) * 3 ^ (r * (Fintype.card Idx - k))) := by
        rw [Finset.sum_const, Finset.card_attach, smul_eq_mul]
    _ ≤ 2 ^ m * (3 ^ (k * (m - k)) * 3 ^ (r * (Fintype.card Idx - k))) :=
        Nat.mul_le_mul_right _ hPS_le
    _ = 2 ^ m * 3 ^ (k * (m - k)) * 3 ^ (r * (Fintype.card Idx - k)) :=
        (Nat.mul_assoc _ _ _).symm

/-- Number of non-row-surjective `r × Idx` matrices over `ZMod 3` (`1 ≤ r ≤ card Idx`) is at most
`3 ^ r * 3 ^ (card Idx * (r - 1))`. -/
theorem card_nonsurjective_matrices_le {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (r : ℕ) (hr : 1 ≤ r) :
    (Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
      ¬ Function.Surjective H.mulVec).card ≤
      3 ^ r * 3 ^ (Fintype.card Idx * (r - 1)) := by
  have hchar : ∀ H : Matrix (Fin r) Idx (ZMod 3),
      ¬ Function.Surjective H.mulVec →
      ∃ y : Fin r → ZMod 3, y ≠ 0 ∧ H.transpose *ᵥ y = 0 := by
    intro H hnot
    by_contra hall
    apply hnot
    have hker_t : LinearMap.ker H.transpose.mulVecLin = ⊥ := by
      ext y
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_bot]
      constructor
      · intro hy
        by_contra hne
        exact hall ⟨y, hne, hy⟩
      · rintro rfl; simp
    have hker_dual : LinearMap.ker H.transpose.mulVecLin =
        dualSubcode (LinearMap.range H.mulVecLin) := by
      ext y
      constructor
      · intro hy
        have hy' : H.transpose *ᵥ y = 0 := hy
        rintro _ ⟨v, rfl⟩
        change y ⬝ᵥ (H *ᵥ v) = 0
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hy', zero_dotProduct]
      · intro hy
        change H.transpose *ᵥ y = 0
        ext j
        have h0 : y ⬝ᵥ (H *ᵥ Pi.single j 1) = 0 :=
          hy (H *ᵥ Pi.single j 1) ⟨Pi.single j 1, rfl⟩
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at h0
        simpa using h0
    have hfin_rng : Module.finrank (ZMod 3) ↥(LinearMap.range H.mulVecLin) = r := by
      have h1 := finrank_dualSubcode_add (LinearMap.range H.mulVecLin)
      rw [← hker_dual, hker_t, finrank_bot, Fintype.card_fin] at h1
      omega
    have hrng_top : LinearMap.range H.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hfin_rng, Module.finrank_pi, Fintype.card_fin])
    intro w
    have hmem : w ∈ LinearMap.range H.mulVecLin := hrng_top ▸ Submodule.mem_top
    exact hmem
  let NZ := (Finset.univ : Finset (Fin r → ZMod 3)).filter fun y => y ≠ 0
  have hsub :
      (Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
        ¬ Function.Surjective H.mulVec) ⊆
      NZ.biUnion fun y =>
        Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
          H.transpose *ᵥ y = 0 := by
    intro H hH
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH
    obtain ⟨y, hy_ne, hy0⟩ := hchar H hH
    rw [Finset.mem_biUnion]
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_ne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ H, hy0⟩⟩
  have hfixed_y : ∀ y ∈ NZ,
      (Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
        H.transpose *ᵥ y = 0).card = 3 ^ (Fintype.card Idx * (r - 1)) := by
    intro y hy
    have hy_ne : y ≠ 0 := (Finset.mem_filter.mp hy).2
    let vy : Fin 1 → (Fin r → ZMod 3) := fun _ => y
    have hli : LinearIndependent (ZMod 3) vy := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have hgy : g 0 • y = 0 := by simpa [vy] using hg
      exact (smul_eq_zero.mp hgy).resolve_right hy_ne
    let eIdx : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
    let trEquiv : Matrix (Fin r) Idx (ZMod 3) ≃ Matrix (Fin (Fintype.card Idx)) (Fin r) (ZMod 3) :=
      { toFun := fun H => Matrix.of fun a i => H i (eIdx a)
        invFun := fun M => Matrix.of fun i j => M (eIdx.symm j) i
        left_inv := fun H => by ext i j; simp
        right_inv := fun M => by ext a i; simp }
    have hbij :
        (Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
          H.transpose *ᵥ y = 0).card =
        (Finset.univ.filter fun M : Matrix (Fin (Fintype.card Idx)) (Fin r) (ZMod 3) =>
          Submodule.span (ZMod 3) (Set.range vy) ≤ LinearMap.ker M.mulVecLin).card := by
      refine Finset.card_bij (fun H _ => trEquiv H) ?_ ?_ ?_
      · intro H hH
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
        rw [Submodule.span_le]
        rintro _ ⟨_, rfl⟩
        change trEquiv H *ᵥ y = 0
        ext a
        exact congrFun hH (eIdx a)
      · intro H₁ _ H₂ _ h; exact trEquiv.injective h
      · intro M hM
        refine ⟨trEquiv.symm M, ?_, trEquiv.apply_symm_apply M⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
        have hyM : M *ᵥ y = 0 := hM (Submodule.subset_span ⟨0, rfl⟩)
        ext j
        simpa [trEquiv, Matrix.mulVec, dotProduct] using congrFun hyM (eIdx.symm j)
    rw [hbij, card_matrices_annihilating_indep (Fintype.card Idx) vy hli, Fintype.card_fin]
  have hNZ_le : NZ.card ≤ 3 ^ r := by
    calc
      NZ.card ≤ (Finset.univ : Finset (Fin r → ZMod 3)).card := Finset.card_filter_le _ _
      _ = 3 ^ r := by simp [Fintype.card_pi, ZMod.card]
  have _ := hr
  calc
    (Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
        ¬ Function.Surjective H.mulVec).card
      ≤ (NZ.biUnion fun y =>
          Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
            H.transpose *ᵥ y = 0).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ y ∈ NZ,
          (Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
            H.transpose *ᵥ y = 0).card :=
        Finset.card_biUnion_le
    _ = ∑ _y ∈ NZ, 3 ^ (Fintype.card Idx * (r - 1)) :=
        Finset.sum_congr rfl fun y hy => hfixed_y y hy
    _ = NZ.card * 3 ^ (Fintype.card Idx * (r - 1)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 3 ^ r * 3 ^ (Fintype.card Idx * (r - 1)) :=
        Nat.mul_le_mul_right _ hNZ_le

/-- Exact geometric sum `8 * (∑_{t < N} 9^t) + 1 = 9^N` in `ℕ`. -/
theorem eight_mul_sum_nine_pow_add_one (N : ℕ) :
    8 * (∑ t ∈ Finset.range N, 9 ^ t) + 1 = 9 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, Nat.add_right_comm, ih, pow_succ]
    omega

/-- KP23 Lemma 5 finite matrix count: for `Δ = 256 * u` (`1 ≤ u`) and `64 * u ≤ r`,
`8 * #{H : Matrix (Fin r) Idx (ZMod 3) | ¬ HasPropertyStar (ker H) (2 * u) (64 * u)}
  < 3 ^ (r * (256 * u))`. -/
theorem eight_mul_card_bad_propertyStar_lt {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {u r : ℕ} (hu : 1 ≤ u) (hr : 64 * u ≤ r) (hcard : Fintype.card Idx = 256 * u) :
    8 * (Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
      ¬ HasPropertyStar (LinearMap.ker H.mulVecLin) (2 * u) (64 * u)).card <
      3 ^ (r * (256 * u)) := by
  let Ball := Finset.univ.filter fun w : Idx → ZMod 3 => vecWt w ≤ 2 * u
  have hBall : Ball.card ≤ 3 ^ (13 * u) := card_vecWt_le_2u u hcard
  let BadM (m : ℕ) : Finset (Matrix (Fin r) Idx (ZMod 3)) :=
    Finset.univ.filter fun H =>
      ∃ v : Fin m → ↥Ball,
        LinearIndependent (ZMod 3) (fun t => (v t).1) ∧
        (m + 1) / 2 ≤ Module.finrank (ZMod 3) ↥(LinearMap.ker H.mulVecLin ⊓
          Submodule.span (ZMod 3) (Set.range fun t => (v t).1))
  have hsub :
      (Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
        ¬ HasPropertyStar (LinearMap.ker H.mulVecLin) (2 * u) (64 * u)) ⊆
      (Finset.Icc 1 (64 * u)).biUnion BadM := by
    intro H hH
    have hnot : ¬ HasPropertyStar (LinearMap.ker H.mulVecLin) (2 * u) (64 * u) :=
      (Finset.mem_filter.mp hH).2
    unfold HasPropertyStar at hnot
    push Not at hnot
    rcases hnot with ⟨m, hm1, hm_le, v, hv_li, hv_wt, hge⟩
    rw [Finset.mem_biUnion]
    refine ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ H,
      ⟨fun t => ⟨v t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_wt t⟩⟩, hv_li, ?_⟩⟩
    change (m + 1) / 2 ≤ Module.finrank (ZMod 3)
      ↥(H.mulVecLin.ker ⊓ Submodule.span (ZMod 3) (Set.range v))
    omega
  have hBadM_le : ∀ m ∈ Finset.Icc 1 (64 * u),
      (BadM m).card ≤ 3 ^ (r * (256 * u) - 2 * m) := by
    intro m hm
    obtain ⟨hm1, hm_le⟩ := Finset.mem_Icc.mp hm
    let k := (m + 1) / 2
    have hkm : k ≤ m := by omega
    have hsub_m : BadM m ⊆
        ((Finset.univ : Finset (Fin m → ↥Ball)).filter fun v =>
          LinearIndependent (ZMod 3) (fun t => (v t).1)).biUnion fun v =>
            Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
              k ≤ Module.finrank (ZMod 3) ↥(LinearMap.ker H.mulVecLin ⊓
                Submodule.span (ZMod 3) (Set.range fun t => (v t).1)) := by
      intro H hH
      simp only [BadM, Finset.mem_filter, Finset.mem_univ, true_and] at hH
      rcases hH with ⟨v, hv_li, hge⟩
      rw [Finset.mem_biUnion]
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_li⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ H, hge⟩⟩
    have htuple_card :
        ((Finset.univ : Finset (Fin m → ↥Ball)).filter fun v =>
          LinearIndependent (ZMod 3) (fun t => (v t).1)).card ≤ 3 ^ (13 * m * u) := by
      calc
        ((Finset.univ : Finset (Fin m → ↥Ball)).filter _).card
          ≤ (Finset.univ : Finset (Fin m → ↥Ball)).card := Finset.card_filter_le _ _
        _ = Ball.card ^ m := by
            rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin, Fintype.card_coe]
        _ ≤ (3 ^ (13 * u)) ^ m := Nat.pow_le_pow_left hBall m
        _ = 3 ^ (13 * m * u) := by rw [← pow_mul]; ring_nf
    have hexp_bound :
        13 * m * u + (m + (k * (m - k) + r * (256 * u - k))) ≤ r * (256 * u) - 2 * m := by
      have hk_lb : m ≤ 2 * k := by omega
      have hmk_ub : m - k ≤ 32 * u := by omega
      have hk_ub : k ≤ 256 * u := by omega
      have h1 : k * (m - k) ≤ k * (32 * u) := Nat.mul_le_mul_left k hmk_ub
      have h2 : 16 * m * u ≤ k * (32 * u) := by
        have : 16 * m ≤ 32 * k := by omega
        calc
          16 * m * u ≤ (32 * k) * u := Nat.mul_le_mul_right u this
          _ = k * (32 * u) := by ring
      have h3 : k * (64 * u) ≤ r * k := by
        rw [Nat.mul_comm r k]
        exact Nat.mul_le_mul_left k hr
      have h4 : k * (m - k) + 16 * m * u ≤ r * k := by
        calc
          k * (m - k) + 16 * m * u ≤ k * (32 * u) + k * (32 * u) := Nat.add_le_add h1 h2
          _ = k * (64 * u) := by ring
          _ ≤ r * k := h3
      have h5 : m + 2 * m ≤ 3 * m * u := by
        have hmu : m ≤ m * u := Nat.le_mul_of_pos_right m (Nat.lt_of_lt_of_le Nat.zero_lt_one hu)
        nlinarith
      have hsub_r : r * (256 * u - k) = r * (256 * u) - r * k := Nat.mul_sub_left_distrib r _ k
      have hrk_le : r * k ≤ r * (256 * u) := Nat.mul_le_mul_left r hk_ub
      have h13_3 : 13 * m * u + 3 * m * u = 16 * m * u := by ring
      rw [hsub_r]
      omega
    calc
      (BadM m).card
        ≤ (((Finset.univ : Finset (Fin m → ↥Ball)).filter fun v =>
            LinearIndependent (ZMod 3) (fun t => (v t).1)).biUnion fun v =>
              Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
                k ≤ Module.finrank (ZMod 3) ↥(LinearMap.ker H.mulVecLin ⊓
                  Submodule.span (ZMod 3) (Set.range fun t => (v t).1))).card :=
          Finset.card_le_card hsub_m
      _ ≤ ∑ v ∈ (Finset.univ : Finset (Fin m → ↥Ball)).filter
            (fun v => LinearIndependent (ZMod 3) (fun t => (v t).1)),
            (Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
              k ≤ Module.finrank (ZMod 3) ↥(LinearMap.ker H.mulVecLin ⊓
                Submodule.span (ZMod 3) (Set.range fun t => (v t).1))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ (Finset.univ : Finset (Fin m → ↥Ball)).filter
            (fun v => LinearIndependent (ZMod 3) (fun t => (v t).1)),
            (2 ^ m * 3 ^ (k * (m - k)) * 3 ^ (r * (256 * u - k))) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hv_li : LinearIndependent (ZMod 3) (fun t => (v t).1) :=
            (Finset.mem_filter.mp hv).2
          have h0 := card_matrices_ker_inter_ge r hkm (fun t => (v t).1) hv_li
          simpa [hcard] using h0
      _ = ((Finset.univ : Finset (Fin m → ↥Ball)).filter _).card *
            (2 ^ m * 3 ^ (k * (m - k)) * 3 ^ (r * (256 * u - k))) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 3 ^ (13 * m * u) * (3 ^ m * 3 ^ (k * (m - k)) * 3 ^ (r * (256 * u - k))) := by
          refine Nat.mul_le_mul htuple_card ?_
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) m))
      _ = 3 ^ (13 * m * u + (m + (k * (m - k) + r * (256 * u - k)))) := by
          simp only [← pow_add, Nat.add_assoc]
      _ ≤ 3 ^ (r * (256 * u) - 2 * m) :=
          Nat.pow_le_pow_right (by decide) hexp_bound
  let N := 64 * u
  let E := r * (256 * u)
  have h2N_le_E : 2 * N ≤ E := by
    dsimp only [N, E]
    nlinarith
  have hsum_geom :
      ∑ m ∈ Finset.Icc 1 N, 3 ^ (E - 2 * m) =
        3 ^ (E - 2 * N) * ∑ t ∈ Finset.range N, 9 ^ t := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => N - m) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
      exact Finset.mem_range.mpr (by omega)
    · intro m₁ hm₁ m₂ hm₂ hEq
      obtain ⟨_, hm₁N⟩ := Finset.mem_Icc.mp hm₁
      obtain ⟨_, hm₂N⟩ := Finset.mem_Icc.mp hm₂
      omega
    · intro t ht
      have htN : t < N := Finset.mem_range.mp ht
      exact ⟨N - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
      have h9 : 9 ^ (N - m) = 3 ^ (2 * (N - m)) := by
        change (3 ^ 2) ^ (N - m) = 3 ^ (2 * (N - m))
        rw [← pow_mul]
      rw [h9, ← pow_add]
      congr 1
      omega
  have htotal_le :
      (Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
        ¬ HasPropertyStar (LinearMap.ker H.mulVecLin) (2 * u) (64 * u)).card ≤
      3 ^ (E - 2 * N) * ∑ t ∈ Finset.range N, 9 ^ t := by
    calc
      (Finset.univ.filter _).card
        ≤ ((Finset.Icc 1 N).biUnion BadM).card := Finset.card_le_card hsub
      _ ≤ ∑ m ∈ Finset.Icc 1 N, (BadM m).card := Finset.card_biUnion_le
      _ ≤ ∑ m ∈ Finset.Icc 1 N, 3 ^ (E - 2 * m) := Finset.sum_le_sum hBadM_le
      _ = 3 ^ (E - 2 * N) * ∑ t ∈ Finset.range N, 9 ^ t := hsum_geom
  have hpos_pow : 0 < 3 ^ (E - 2 * N) := Nat.pos_of_ne_zero (by positivity)
  have hident := eight_mul_sum_nine_pow_add_one N
  have h9N : 9 ^ N = 3 ^ (2 * N) := by
    change (3 ^ 2) ^ N = 3 ^ (2 * N)
    rw [← pow_mul]
  calc
    8 * (Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
        ¬ HasPropertyStar (LinearMap.ker H.mulVecLin) (2 * u) (64 * u)).card
      ≤ 8 * (3 ^ (E - 2 * N) * ∑ t ∈ Finset.range N, 9 ^ t) :=
        Nat.mul_le_mul_left 8 htotal_le
    _ = 3 ^ (E - 2 * N) * (8 * ∑ t ∈ Finset.range N, 9 ^ t) := by ring
    _ < 3 ^ (E - 2 * N) * (8 * ∑ t ∈ Finset.range N, 9 ^ t + 1) :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hpos_pow
    _ = 3 ^ (E - 2 * N) * 3 ^ (2 * N) := by rw [hident, h9N]
    _ = 3 ^ E := by rw [← pow_add, Nat.sub_add_cancel h2N_le_E]

/-- KP23 Lemma 4 finite matrix-pair count: for `Δ = 256 * u` (`1 ≤ u`), `64 * u ≤ r₁`, and
`64 * u ≤ r₂`,
`16 * #{ (H₁, H₂) | ∃ x, matEntryWt x ≤ u * u ∧ 64 * u ≤ matFinrank x ∧ H₁ * x * H₂ᵀ = 0 }
  < 3 ^ ((r₁ + r₂) * (256 * u))`. -/
theorem sixteen_mul_card_bad_highRank_lt {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {u r₁ r₂ : ℕ} (hu : 1 ≤ u) (hr₁ : 64 * u ≤ r₁) (hr₂ : 64 * u ≤ r₂)
    (hcard : Fintype.card Idx = 256 * u) :
    16 * (Finset.univ.filter
      fun p : Matrix (Fin r₁) Idx (ZMod 3) × Matrix (Fin r₂) Idx (ZMod 3) =>
        ∃ x : Matrix Idx Idx (ZMod 3),
          matEntryWt x ≤ u * u ∧ 64 * u ≤ matFinrank x ∧ p.1 * x * p.2.transpose = 0).card <
      3 ^ ((r₁ + r₂) * (256 * u)) := by
  let XSet := Finset.univ.filter fun x : Matrix Idx Idx (ZMod 3) =>
    matEntryWt x ≤ u * u ∧ 64 * u ≤ matFinrank x
  have hXSet_le : XSet.card ≤ 3 ^ (518 * (u * u)) := by
    calc
      XSet.card
        ≤ (Finset.univ.filter fun x : Matrix Idx Idx (ZMod 3) => matEntryWt x ≤ u * u).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [XSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx.1
      _ ≤ 3 ^ (518 * (u * u)) := card_matEntryWt_le_u2 u hcard
  have hfixed_x : ∀ x ∈ XSet,
      (Finset.univ.filter
        fun p : Matrix (Fin r₁) Idx (ZMod 3) × Matrix (Fin r₂) Idx (ZMod 3) =>
          p.1 * x * p.2.transpose = 0).card ≤
        2 * 3 ^ ((r₁ + r₂) * (256 * u) - 960 * (u * u)) := by
    intro x hx
    have hrk : 64 * u ≤ matFinrank x := (Finset.mem_filter.mp hx).2.2
    let bCol := Module.finBasis (ZMod 3) ↥(colSpace x)
    let v : Fin (64 * u) → (Idx → ZMod 3) :=
      fun t => (bCol ⟨t.1, Nat.lt_of_lt_of_le t.2 hrk⟩).1
    have hv_li : LinearIndependent (ZMod 3) v := by
      have h1 : LinearIndependent (ZMod 3)
          (fun t : Fin (64 * u) => bCol ⟨t.1, Nat.lt_of_lt_of_le t.2 hrk⟩) :=
        bCol.linearIndependent.comp
          (fun t : Fin (64 * u) => ⟨t.1, Nat.lt_of_lt_of_le t.2 hrk⟩)
          (fun t₁ t₂ h => Fin.ext (by simpa using congrArg Fin.val h))
      exact h1.map' (colSpace x).subtype (colSpace x).ker_subtype
    let V₀ := Submodule.span (ZMod 3) (Set.range v)
    have hV₀_le : V₀ ≤ colSpace x := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact (bCol ⟨t.1, Nat.lt_of_lt_of_le t.2 hrk⟩).2
    have hV₀_rk : Module.finrank (ZMod 3) ↥V₀ = 64 * u := by
      simpa [V₀] using finrank_span_eq_card hv_li
    let H₁Low : Finset (Matrix (Fin r₁) Idx (ZMod 3)) :=
      Finset.univ.filter fun H₁ =>
        32 * u ≤ Module.finrank (ZMod 3) ↥(LinearMap.ker H₁.mulVecLin ⊓ V₀)
    let H₁High : Finset (Matrix (Fin r₁) Idx (ZMod 3)) :=
      Finset.univ.filter fun H₁ =>
        Module.finrank (ZMod 3) ↥(LinearMap.ker H₁.mulVecLin ⊓ V₀) < 32 * u
    have hsub_split :
        (Finset.univ.filter
          fun p : Matrix (Fin r₁) Idx (ZMod 3) × Matrix (Fin r₂) Idx (ZMod 3) =>
            p.1 * x * p.2.transpose = 0) ⊆
        (H₁Low ×ˢ (Finset.univ : Finset (Matrix (Fin r₂) Idx (ZMod 3)))) ∪
        (H₁High.biUnion fun H₁ =>
          (Finset.univ.filter fun H₂ : Matrix (Fin r₂) Idx (ZMod 3) =>
            H₁ * x * H₂.transpose = 0).map
            ⟨fun H₂ => (H₁, H₂), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      by_cases hlow : 32 * u ≤ Module.finrank (ZMod 3) ↥(LinearMap.ker p.1.mulVecLin ⊓ V₀)
      · apply Finset.mem_union_left
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, hlow⟩, Finset.mem_univ p.2⟩
      · apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        refine ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, Nat.lt_of_not_ge hlow⟩, ?_⟩
        rw [Finset.mem_map]
        exact ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, hp⟩, Prod.eta p⟩
    have hLow_card :
        (H₁Low ×ˢ (Finset.univ : Finset (Matrix (Fin r₂) Idx (ZMod 3)))).card ≤
          3 ^ ((r₁ + r₂) * (256 * u) - 960 * (u * u)) := by
      rw [Finset.card_product, Finset.card_univ, card_matrix_zmod3 r₂, hcard]
      have h1 := card_matrices_ker_inter_ge r₁ (by omega : 32 * u ≤ 64 * u) v hv_li
      rw [hcard] at h1
      have hsub_32 : 256 * u - 32 * u = 224 * u := by omega
      have hsub_64 : 64 * u - 32 * u = 32 * u := by omega
      rw [hsub_32, hsub_64] at h1
      have hexp :
          64 * u + ((32 * u) * (32 * u) + r₁ * (224 * u)) + r₂ * (256 * u) ≤
            (r₁ + r₂) * (256 * u) - 960 * (u * u) := by
        have hu2 : u ≤ u * u := Nat.le_mul_of_pos_right u (Nat.lt_of_lt_of_le Nat.zero_lt_one hu)
        have hr1_mul : 32 * u * (64 * u) ≤ 32 * u * r₁ := Nat.mul_le_mul_left (32 * u) hr₁
        have hadd :
            64 * u + ((32 * u) * (32 * u) + r₁ * (224 * u)) + r₂ * (256 * u) + 960 * (u * u) ≤
              (r₁ + r₂) * (256 * u) := by
          nlinarith
        omega
      calc
        H₁Low.card * 3 ^ (r₂ * (256 * u))
          ≤ (2 ^ (64 * u) * 3 ^ ((32 * u) * (32 * u)) * 3 ^ (r₁ * (224 * u))) *
              3 ^ (r₂ * (256 * u)) :=
            Nat.mul_le_mul_right _ h1
        _ ≤ (3 ^ (64 * u) * 3 ^ ((32 * u) * (32 * u)) * 3 ^ (r₁ * (224 * u))) *
              3 ^ (r₂ * (256 * u)) := by
            refine Nat.mul_le_mul_right _
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_))
            exact Nat.pow_le_pow_left (by decide) (64 * u)
        _ = 3 ^ (64 * u + ((32 * u) * (32 * u) + r₁ * (224 * u)) + r₂ * (256 * u)) := by
            simp only [← pow_add, Nat.add_assoc]
        _ ≤ 3 ^ ((r₁ + r₂) * (256 * u) - 960 * (u * u)) :=
            Nat.pow_le_pow_right (by decide) hexp
    have hHigh_fiber : ∀ H₁ ∈ H₁High,
        (Finset.univ.filter fun H₂ : Matrix (Fin r₂) Idx (ZMod 3) =>
          H₁ * x * H₂.transpose = 0).card ≤ 3 ^ (r₂ * (224 * u)) := by
      intro H₁ hH₁
      have hlt : Module.finrank (ZMod 3) ↥(LinearMap.ker H₁.mulVecLin ⊓ V₀) < 32 * u :=
        (Finset.mem_filter.mp hH₁).2
      let f₀ : ↥V₀ →ₗ[ZMod 3] (Fin r₁ → ZMod 3) := H₁.mulVecLin.comp V₀.subtype
      have hker_f₀ : Module.finrank (ZMod 3) ↥(LinearMap.ker f₀) =
          Module.finrank (ZMod 3) ↥(LinearMap.ker H₁.mulVecLin ⊓ V₀) := by
        have hk : LinearMap.ker f₀ = (LinearMap.ker H₁.mulVecLin ⊓ V₀).comap V₀.subtype := by
          ext ⟨y, hy⟩; simp [f₀, inf_comm]
        rw [hk]
        exact LinearEquiv.finrank_eq
          (Submodule.comapSubtypeEquivOfLe (inf_le_right : _ ⊓ V₀ ≤ V₀))
      have hrng_le : LinearMap.range f₀ ≤ LinearMap.range (H₁ * x).mulVecLin := by
        rintro _ ⟨⟨y, hy⟩, rfl⟩
        rcases hV₀_le hy with ⟨z, rfl⟩
        exact ⟨z, (Matrix.mulVec_mulVec z H₁ x).symm⟩
      have hrk_Hx_col : 32 * u ≤ Module.finrank (ZMod 3) ↥(LinearMap.range (H₁ * x).mulVecLin) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker f₀
        have hmono := Submodule.finrank_mono hrng_le
        omega
      have hrk_Hx_row :
          32 * u ≤ Module.finrank (ZMod 3) ↥(LinearMap.range (H₁ * x).transpose.mulVecLin) := by
        have h1 := LinearMap.finrank_range_add_finrank_ker (H₁ * x).transpose.mulVecLin
        have hker_t : LinearMap.ker (H₁ * x).transpose.mulVecLin =
            dualSubcode (LinearMap.range (H₁ * x).mulVecLin) := by
          ext y
          constructor
          · intro hy
            have hy' : (H₁ * x).transpose *ᵥ y = 0 := hy
            rintro _ ⟨z, rfl⟩
            change y ⬝ᵥ ((H₁ * x) *ᵥ z) = 0
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hy', zero_dotProduct]
          · intro hy
            change (H₁ * x).transpose *ᵥ y = 0
            ext k
            have h0 : y ⬝ᵥ ((H₁ * x) *ᵥ Pi.single k 1) = 0 :=
              hy ((H₁ * x) *ᵥ Pi.single k 1) ⟨Pi.single k 1, rfl⟩
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at h0
            simpa using h0
        rw [hker_t, Module.finrank_pi] at h1
        have h2 := finrank_dualSubcode_add (LinearMap.range (H₁ * x).mulVecLin)
        omega
      let bRow := Module.finBasis (ZMod 3) ↥(LinearMap.range (H₁ * x).transpose.mulVecLin)
      let w : Fin (32 * u) → (Idx → ZMod 3) :=
        fun t => (bRow ⟨t.1, Nat.lt_of_lt_of_le t.2 hrk_Hx_row⟩).1
      have hw_li : LinearIndependent (ZMod 3) w := by
        have h1 : LinearIndependent (ZMod 3)
            (fun t : Fin (32 * u) => bRow ⟨t.1, Nat.lt_of_lt_of_le t.2 hrk_Hx_row⟩) :=
          bRow.linearIndependent.comp
            (fun t : Fin (32 * u) => ⟨t.1, Nat.lt_of_lt_of_le t.2 hrk_Hx_row⟩)
            (fun t₁ t₂ h => Fin.ext (by simpa using congrArg Fin.val h))
        exact h1.map' (LinearMap.range (H₁ * x).transpose.mulVecLin).subtype
          (LinearMap.range (H₁ * x).transpose.mulVecLin).ker_subtype
      have hsub_H₂ :
          (Finset.univ.filter fun H₂ : Matrix (Fin r₂) Idx (ZMod 3) =>
            H₁ * x * H₂.transpose = 0) ⊆
          (Finset.univ.filter fun H₂ : Matrix (Fin r₂) Idx (ZMod 3) =>
            Submodule.span (ZMod 3) (Set.range w) ≤ LinearMap.ker H₂.mulVecLin) := by
        intro H₂ hH₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH₂ ⊢
        rw [Submodule.span_le]
        rintro _ ⟨t, rfl⟩
        rcases (bRow ⟨t.1, Nat.lt_of_lt_of_le t.2 hrk_Hx_row⟩).2 with ⟨z, hz⟩
        change H₂ *ᵥ w t = 0
        have hwt : w t = (H₁ * x).transpose *ᵥ z := hz.symm
        rw [hwt, Matrix.mulVec_mulVec]
        have h0 : H₂ * (H₁ * x).transpose = 0 := by
          have ht := congrArg Matrix.transpose hH₂
          simpa [Matrix.transpose_mul] using ht
        rw [h0, Matrix.zero_mulVec]
      have hcard_w := card_matrices_annihilating_indep r₂ w hw_li
      rw [hcard, show 256 * u - 32 * u = 224 * u by omega] at hcard_w
      exact (Finset.card_le_card hsub_H₂).trans (le_of_eq hcard_w)
    have hHigh_card :
        (H₁High.biUnion fun H₁ =>
          (Finset.univ.filter fun H₂ : Matrix (Fin r₂) Idx (ZMod 3) =>
            H₁ * x * H₂.transpose = 0).map
            ⟨fun H₂ => (H₁, H₂), fun _ _ h => (Prod.mk.inj h).2⟩).card ≤
          3 ^ ((r₁ + r₂) * (256 * u) - 960 * (u * u)) := by
      have hH₁High_le : H₁High.card ≤ 3 ^ (r₁ * (256 * u)) := by
        calc
          H₁High.card ≤ (Finset.univ : Finset (Matrix (Fin r₁) Idx (ZMod 3))).card :=
            Finset.card_filter_le _ _
          _ = 3 ^ (r₁ * (256 * u)) := by rw [Finset.card_univ, card_matrix_zmod3 r₁, hcard]
      have hexp2 :
          r₁ * (256 * u) + r₂ * (224 * u) ≤ (r₁ + r₂) * (256 * u) - 960 * (u * u) := by
        have h960 : 960 * (u * u) ≤ r₂ * (32 * u) := by
          have hr2_mul : (64 * u) * (32 * u) ≤ r₂ * (32 * u) := Nat.mul_le_mul_right (32 * u) hr₂
          nlinarith
        have hsplit_r : r₁ * (256 * u) + r₂ * (224 * u) + r₂ * (32 * u) =
            (r₁ + r₂) * (256 * u) := by ring
        omega
      calc
        (H₁High.biUnion _).card
          ≤ ∑ H₁ ∈ H₁High,
              ((Finset.univ.filter fun H₂ : Matrix (Fin r₂) Idx (ZMod 3) =>
                H₁ * x * H₂.transpose = 0).map _).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _H₁ ∈ H₁High, 3 ^ (r₂ * (224 * u)) := by
            refine Finset.sum_le_sum fun H₁ hH₁ => ?_
            rw [Finset.card_map]
            exact hHigh_fiber H₁ hH₁
        _ = H₁High.card * 3 ^ (r₂ * (224 * u)) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 3 ^ (r₁ * (256 * u)) * 3 ^ (r₂ * (224 * u)) :=
            Nat.mul_le_mul_right _ hH₁High_le
        _ = 3 ^ (r₁ * (256 * u) + r₂ * (224 * u)) := (pow_add _ _ _).symm
        _ ≤ 3 ^ ((r₁ + r₂) * (256 * u) - 960 * (u * u)) :=
            Nat.pow_le_pow_right (by decide) hexp2
    calc
      (Finset.univ.filter
          fun p : Matrix (Fin r₁) Idx (ZMod 3) × Matrix (Fin r₂) Idx (ZMod 3) =>
            p.1 * x * p.2.transpose = 0).card
        ≤ ((H₁Low ×ˢ _) ∪ (H₁High.biUnion _)).card := Finset.card_le_card hsub_split
      _ ≤ (H₁Low ×ˢ _).card + (H₁High.biUnion _).card := Finset.card_union_le _ _
      _ ≤ 3 ^ ((r₁ + r₂) * (256 * u) - 960 * (u * u)) +
            3 ^ ((r₁ + r₂) * (256 * u) - 960 * (u * u)) :=
          Nat.add_le_add hLow_card hHigh_card
      _ = 2 * 3 ^ ((r₁ + r₂) * (256 * u) - 960 * (u * u)) := (Nat.two_mul _).symm
  have hsub_all :
      (Finset.univ.filter
        fun p : Matrix (Fin r₁) Idx (ZMod 3) × Matrix (Fin r₂) Idx (ZMod 3) =>
          ∃ x : Matrix Idx Idx (ZMod 3),
            matEntryWt x ≤ u * u ∧ 64 * u ≤ matFinrank x ∧ p.1 * x * p.2.transpose = 0) ⊆
      XSet.biUnion fun x =>
        Finset.univ.filter
          fun p : Matrix (Fin r₁) Idx (ZMod 3) × Matrix (Fin r₂) Idx (ZMod 3) =>
            p.1 * x * p.2.transpose = 0 := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨x, hwt, hrk, h0⟩
    rw [Finset.mem_biUnion]
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hwt, hrk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, h0⟩⟩
  have h960_le : 960 * (u * u) ≤ (r₁ + r₂) * (256 * u) := by nlinarith
  have h4_le : 4 ≤ (r₁ + r₂) * (256 * u) := by nlinarith
  have hexp_final :
      518 * (u * u) + ((r₁ + r₂) * (256 * u) - 960 * (u * u)) ≤
        (r₁ + r₂) * (256 * u) - 4 := by
    have hu2_ge1 : 1 ≤ u * u := Nat.mul_le_mul hu hu
    omega
  calc
    16 * (Finset.univ.filter
        fun p : Matrix (Fin r₁) Idx (ZMod 3) × Matrix (Fin r₂) Idx (ZMod 3) =>
          ∃ x : Matrix Idx Idx (ZMod 3),
            matEntryWt x ≤ u * u ∧ 64 * u ≤ matFinrank x ∧ p.1 * x * p.2.transpose = 0).card
      ≤ 16 * (XSet.biUnion _).card := Nat.mul_le_mul_left 16 (Finset.card_le_card hsub_all)
    _ ≤ 16 * ∑ x ∈ XSet,
          (Finset.univ.filter
            fun p : Matrix (Fin r₁) Idx (ZMod 3) × Matrix (Fin r₂) Idx (ZMod 3) =>
              p.1 * x * p.2.transpose = 0).card :=
        Nat.mul_le_mul_left 16 Finset.card_biUnion_le
    _ ≤ 16 * ∑ _x ∈ XSet, (2 * 3 ^ ((r₁ + r₂) * (256 * u) - 960 * (u * u))) :=
        Nat.mul_le_mul_left 16 (Finset.sum_le_sum hfixed_x)
    _ = 32 * (XSet.card * 3 ^ ((r₁ + r₂) * (256 * u) - 960 * (u * u))) := by
        rw [Finset.sum_const, smul_eq_mul]; ring
    _ ≤ 32 * (3 ^ (518 * (u * u)) * 3 ^ ((r₁ + r₂) * (256 * u) - 960 * (u * u))) :=
        Nat.mul_le_mul_left 32 (Nat.mul_le_mul_right _ hXSet_le)
    _ = 32 * 3 ^ (518 * (u * u) + ((r₁ + r₂) * (256 * u) - 960 * (u * u))) := by
        rw [← pow_add]
    _ ≤ 32 * 3 ^ ((r₁ + r₂) * (256 * u) - 4) :=
        Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right (by decide) hexp_final)
    _ < 3 ^ 4 * 3 ^ ((r₁ + r₂) * (256 * u) - 4) := by
        refine Nat.mul_lt_mul_of_pos_right (by decide) ?_
        exact Nat.pos_of_ne_zero (by positivity)
    _ = 3 ^ ((r₁ + r₂) * (256 * u)) := by
        rw [← pow_add, Nat.add_sub_of_le h4_le]

/-- Cardinality of row-surjective `r × r` matrices over `ZMod 3` (`|GL_r(𝔽₃)|`). -/
def glCard (r : ℕ) : ℕ :=
  Fintype.card {M : Matrix (Fin r) (Fin r) (ZMod 3) // Function.Surjective M.mulVec}

theorem glCard_pos (r : ℕ) : 0 < glCard r := by
  unfold glCard
  have h1 : Function.Surjective (1 : Matrix (Fin r) (Fin r) (ZMod 3)).mulVec := by
    intro v; exact ⟨v, Matrix.one_mulVec v⟩
  exact Fintype.card_pos_iff.mpr ⟨⟨1, h1⟩⟩

/-- Full-rank fiber uniformity: for every submodule `C ⊆ (Idx → ZMod 3)` of dimension
`card Idx - r` (`r ≤ card Idx`), the number of row-surjective `r × Idx` matrices `H` with
`ker H = C` equals `glCard r`. -/
theorem card_surjective_fiber_eq {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (r : ℕ) (hr_le : r ≤ Fintype.card Idx)
    (C : Submodule (ZMod 3) (Idx → ZMod 3))
    (hfinC : Module.finrank (ZMod 3) ↥C = Fintype.card Idx - r) :
    (Finset.univ.filter fun H : Matrix (Fin r) Idx (ZMod 3) =>
      Function.Surjective H.mulVec ∧ LinearMap.ker H.mulVecLin = C).card = glCard r := by
  have hfin_perp : Module.finrank (ZMod 3) ↥(dualSubcode C) = r := by
    have h := finrank_dualSubcode_add C
    omega
  let b_perp : Module.Basis (Fin r) (ZMod 3) ↥(dualSubcode C) :=
    Module.finBasisOfFinrankEq (ZMod 3) ↥(dualSubcode C) hfin_perp
  let H₀ : Matrix (Fin r) Idx (ZMod 3) := Matrix.of fun i j => (b_perp i).1 j
  have hH₀t_inj : Function.Injective H₀.transpose.mulVec := by
    intro y₁ y₂ hy
    have hdiff : H₀.transpose *ᵥ (y₁ - y₂) = 0 := by
      rw [Matrix.mulVec_sub, hy, sub_self]
    have hsum : ∑ i : Fin r, (y₁ - y₂) i • b_perp i = 0 := by
      apply Subtype.ext
      ext j
      have hj := congrFun hdiff j
      rw [AddSubmonoidClass.coe_finsetSum]
      simpa [H₀, Matrix.mulVec, dotProduct, mul_comm] using hj
    have h0 := Fintype.linearIndependent_iff.mp b_perp.linearIndependent (y₁ - y₂) hsum
    ext i
    exact sub_eq_zero.mp (h0 i)
  have hH₀_surj : Function.Surjective H₀.mulVec := by
    have hker_t : LinearMap.ker H₀.transpose.mulVecLin = ⊥ :=
      LinearMap.ker_eq_bot.mpr hH₀t_inj
    have hker_dual : LinearMap.ker H₀.transpose.mulVecLin =
        dualSubcode (LinearMap.range H₀.mulVecLin) := by
      ext y
      constructor
      · intro hy
        have hy' : H₀.transpose *ᵥ y = 0 := hy
        rintro _ ⟨v, rfl⟩
        change y ⬝ᵥ (H₀ *ᵥ v) = 0
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hy', zero_dotProduct]
      · intro hy
        change H₀.transpose *ᵥ y = 0
        ext j
        have h0 : y ⬝ᵥ (H₀ *ᵥ Pi.single j 1) = 0 :=
          hy (H₀ *ᵥ Pi.single j 1) ⟨Pi.single j 1, rfl⟩
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at h0
        simpa using h0
    have hfin_rng : Module.finrank (ZMod 3) ↥(LinearMap.range H₀.mulVecLin) = r := by
      have h1 := finrank_dualSubcode_add (LinearMap.range H₀.mulVecLin)
      rw [← hker_dual, hker_t, finrank_bot, Fintype.card_fin] at h1
      omega
    have hrng_top : LinearMap.range H₀.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hfin_rng, Module.finrank_pi, Fintype.card_fin])
    intro w
    have hmem : w ∈ LinearMap.range H₀.mulVecLin := hrng_top ▸ Submodule.mem_top
    exact hmem
  have hrepr_vecMul : ∀ (v : Idx → ZMod 3) (hv : v ∈ dualSubcode C),
      v = (fun i : Fin r => (b_perp.repr ⟨v, hv⟩) i) ᵥ* H₀ := by
    intro v hv
    have h := congrArg Subtype.val (b_perp.sum_repr ⟨v, hv⟩)
    rw [AddSubmonoidClass.coe_finsetSum] at h
    ext j'
    have hj' : v j' = (∑ i : Fin r, ((b_perp.repr ⟨v, hv⟩) i • b_perp i).1) j' :=
      congrFun h.symm j'
    rw [hj', Finset.sum_apply]
    rfl
  have hH₀_ker : LinearMap.ker H₀.mulVecLin = C := by
    have hker_eq : LinearMap.ker H₀.mulVecLin = dualSubcode (dualSubcode C) := by
      ext u
      constructor
      · intro hu w hw
        have hu' : H₀ *ᵥ u = 0 := hu
        change u ⬝ᵥ w = 0
        rw [dotProduct_comm, hrepr_vecMul w hw, ← Matrix.dotProduct_mulVec, hu', dotProduct_zero]
      · intro hu
        change H₀ *ᵥ u = 0
        ext i
        have h0 : u ⬝ᵥ (b_perp i).1 = 0 := hu (b_perp i).1 (b_perp i).2
        rw [dotProduct_comm] at h0
        exact h0
    rw [hker_eq, dualSubcode_dualSubcode]
  obtain ⟨L₀, hL₀, _⟩ := exists_leftInverse_transpose_matrix H₀ hH₀_surj
  have hL₀t : H₀ * L₀.transpose = 1 := by
    simpa using congrArg Matrix.transpose hL₀
  have hHM_id : ∀ H : Matrix (Fin r) Idx (ZMod 3),
      LinearMap.ker H.mulVecLin = C → (H * L₀.transpose) * H₀ = H := by
    intro H hH_ker
    ext i j
    have hrow_mem : (fun j' => H i j') ∈ dualSubcode C := by
      intro u hu
      rw [← hH_ker] at hu
      have hu' : H *ᵥ u = 0 := hu
      exact congrFun hu' i
    have hrow_eq := hrepr_vecMul (fun j' => H i j') hrow_mem
    have h1 : ((H * L₀.transpose) * H₀) i j =
        ((fun j' => H i j') ᵥ* (L₀.transpose * H₀)) j := by
      rw [Matrix.mul_assoc]; rfl
    rw [h1, hrow_eq, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hL₀t, Matrix.one_mul]
    exact (congrFun hrow_eq j).symm
  let eqv :
      {M : Matrix (Fin r) (Fin r) (ZMod 3) // Function.Surjective M.mulVec} ≃
      {H : Matrix (Fin r) Idx (ZMod 3) //
        Function.Surjective H.mulVec ∧ LinearMap.ker H.mulVecLin = C} :=
    { toFun := fun ⟨M, hM⟩ =>
        ⟨M * H₀, by
          refine ⟨?_, ?_⟩
          · intro w
            obtain ⟨y, rfl⟩ := hM w
            obtain ⟨x, rfl⟩ := hH₀_surj y
            exact ⟨x, (Matrix.mulVec_mulVec x M H₀).symm⟩
          · have hMinj : Function.Injective M.mulVecLin :=
              LinearMap.injective_iff_surjective.mpr hM
            ext u
            simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
            rw [← Matrix.mulVec_mulVec, ← hH₀_ker]
            constructor
            · intro h0
              have hMu : M.mulVecLin (H₀ *ᵥ u) = M.mulVecLin 0 := by simpa using h0
              exact hMinj hMu
            · intro hu
              have hu' : H₀ *ᵥ u = 0 := hu
              rw [hu', Matrix.mulVec_zero]⟩
      invFun := fun ⟨H, hH_surj, hH_ker⟩ =>
        ⟨H * L₀.transpose, by
          intro w
          obtain ⟨u, rfl⟩ := hH_surj w
          refine ⟨H₀ *ᵥ u, ?_⟩
          rw [Matrix.mulVec_mulVec, hHM_id H hH_ker]⟩
      left_inv := fun ⟨M, _⟩ => by
        apply Subtype.ext
        dsimp
        rw [Matrix.mul_assoc, hL₀t, Matrix.mul_one]
      right_inv := fun ⟨H, _, hH_ker⟩ =>
        Subtype.ext (hHM_id H hH_ker) }
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr eqv).symm

/-- Existence of a dual-compatible two-sided product-expanding ternary inner code pair of
blocklength `Δ = 256 * u` (`m_a = 64 * u`, `m_b = 192 * u`) for every `u ≥ 1` (`u₀ = 1`). -/
theorem exists_ternaryInnerCodePair :
    ∃ u₀ : ℕ, 1 ≤ u₀ ∧
      ∀ (u : ℕ), u₀ ≤ u →
        ∀ (Idx : Type) [Fintype Idx] [DecidableEq Idx],
          Fintype.card Idx = 256 * u →
          Nonempty (TernaryInnerCodePair Idx (64 * u) (192 * u)) := by
  refine ⟨1, le_rfl, ?_⟩
  intro u hu Idx _ _ hcard
  let _ : Fintype (Submodule (ZMod 3) (Idx → ZMod 3)) :=
    Fintype.ofInjective (fun C : Submodule (ZMod 3) (Idx → ZMod 3) => (C : Set (Idx → ZMod 3)))
      SetLike.coe_injective
  let Δ := 256 * u
  let r_a := 64 * u
  let r_b := 192 * u
  have hdim_sum : r_a + r_b = Δ := by dsimp only [r_a, r_b, Δ]; omega
  let CodePair := Submodule (ZMod 3) (Idx → ZMod 3) × Submodule (ZMod 3) (Idx → ZMod 3)
  let AllPairs (r₁ r₂ : ℕ) : Finset CodePair :=
    Finset.univ.filter fun p =>
      Module.finrank (ZMod 3) ↥p.1 = Δ - r₁ ∧ Module.finrank (ZMod 3) ↥p.2 = Δ - r₂
  let IsBadCodePair (p : CodePair) : Prop :=
    ¬ HasPropertyStar p.1 (2 * u) (64 * u) ∨
    ¬ HasPropertyStar p.2 (2 * u) (64 * u) ∨
    ∃ x : Matrix Idx Idx (ZMod 3),
      matEntryWt x ≤ u * u ∧ 64 * u ≤ matFinrank x ∧
      ∃ (c r : Matrix Idx Idx (ZMod 3)),
        (∀ j, (fun i => c i j) ∈ p.1) ∧ (∀ i, (fun j => r i j) ∈ p.2) ∧ x = c + r
  let BadPairs (r₁ r₂ : ℕ) : Finset CodePair :=
    (AllPairs r₁ r₂).filter IsBadCodePair
  let SurjMatPair (r₁ r₂ : ℕ) : Finset (Matrix (Fin r₁) Idx (ZMod 3) × Matrix (Fin r₂) Idx (ZMod 3)) :=
    Finset.univ.filter fun p => Function.Surjective p.1.mulVec ∧ Function.Surjective p.2.mulVec
  have hsurj_rk : ∀ {r : ℕ} (H : Matrix (Fin r) Idx (ZMod 3)),
      Function.Surjective H.mulVec → Module.finrank (ZMod 3) ↥(LinearMap.ker H.mulVecLin) = Δ - r := by
    intro r H hsurj
    have hrn := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin,
      Module.finrank_pi, hcard] at hrn
    dsimp only [Δ]; omega
  have hfiber_pair : ∀ (r₁ r₂ : ℕ), r₁ ≤ Δ → r₂ ≤ Δ →
      ∀ S : Finset CodePair, S ⊆ AllPairs r₁ r₂ →
        S.card * (glCard r₁ * glCard r₂) =
          ((SurjMatPair r₁ r₂).filter fun H =>
            (LinearMap.ker H.1.mulVecLin, LinearMap.ker H.2.mulVecLin) ∈ S).card := by
    intro r₁ r₂ hr₁_le hr₂_le S hS
    have hpart :
        ((SurjMatPair r₁ r₂).filter fun H =>
          (LinearMap.ker H.1.mulVecLin, LinearMap.ker H.2.mulVecLin) ∈ S) =
        S.biUnion fun p =>
          (Finset.univ.filter fun H₁ : Matrix (Fin r₁) Idx (ZMod 3) =>
            Function.Surjective H₁.mulVec ∧ LinearMap.ker H₁.mulVecLin = p.1) ×ˢ
          (Finset.univ.filter fun H₂ : Matrix (Fin r₂) Idx (ZMod 3) =>
            Function.Surjective H₂.mulVec ∧ LinearMap.ker H₂.mulVecLin = p.2) := by
      ext H
      simp only [SurjMatPair, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product]
      constructor
      · rintro ⟨⟨hs₁, hs₂⟩, hmem⟩
        exact ⟨(LinearMap.ker H.1.mulVecLin, LinearMap.ker H.2.mulVecLin), hmem,
          ⟨hs₁, rfl⟩, ⟨hs₂, rfl⟩⟩
      · rintro ⟨p, hpS, ⟨hs₁, hk₁⟩, ⟨hs₂, hk₂⟩⟩
        refine ⟨⟨hs₁, hs₂⟩, ?_⟩
        rwa [hk₁, hk₂]
    rw [hpart, Finset.card_biUnion]
    · have hconst : ∀ p ∈ S,
          ((Finset.univ.filter fun H₁ : Matrix (Fin r₁) Idx (ZMod 3) =>
            Function.Surjective H₁.mulVec ∧ LinearMap.ker H₁.mulVecLin = p.1) ×ˢ
          (Finset.univ.filter fun H₂ : Matrix (Fin r₂) Idx (ZMod 3) =>
            Function.Surjective H₂.mulVec ∧ LinearMap.ker H₂.mulVecLin = p.2)).card =
          glCard r₁ * glCard r₂ := by
        intro p hp
        obtain ⟨hfin₁, hfin₂⟩ := (Finset.mem_filter.mp (hS hp)).2
        rw [Finset.card_product]
        have hc₁ := card_surjective_fiber_eq (Idx := Idx) r₁ (by rw [hcard]; exact hr₁_le) p.1
          (by rw [hcard]; exact hfin₁)
        have hc₂ := card_surjective_fiber_eq (Idx := Idx) r₂ (by rw [hcard]; exact hr₂_le) p.2
          (by rw [hcard]; exact hfin₂)
        rw [hc₁, hc₂]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    · intro p₁ _ p₂ _ hpne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro H h₁ h₂
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      apply hpne
      exact Prod.ext (h₁.1.2.symm.trans h₂.1.2) (h₁.2.2.symm.trans h₂.2.2)
  have hBad_bound : ∀ (r₁ r₂ : ℕ), 64 * u ≤ r₁ → 64 * u ≤ r₂ → r₁ + r₂ = Δ →
      16 * ((BadPairs r₁ r₂).card * (glCard r₁ * glCard r₂)) < 5 * 3 ^ (Δ * Δ) := by
    intro r₁ r₂ hr₁ hr₂ hsum
    have hr₁_le : r₁ ≤ Δ := by omega
    have hr₂_le : r₂ ≤ Δ := by omega
    rw [hfiber_pair r₁ r₂ hr₁_le hr₂_le (BadPairs r₁ r₂) (Finset.filter_subset _ _)]
    let B₁ := (Finset.univ.filter fun H₁ : Matrix (Fin r₁) Idx (ZMod 3) =>
      ¬ HasPropertyStar (LinearMap.ker H₁.mulVecLin) (2 * u) (64 * u)) ×ˢ
      (Finset.univ : Finset (Matrix (Fin r₂) Idx (ZMod 3)))
    let B₂ := (Finset.univ : Finset (Matrix (Fin r₁) Idx (ZMod 3))) ×ˢ
      (Finset.univ.filter fun H₂ : Matrix (Fin r₂) Idx (ZMod 3) =>
        ¬ HasPropertyStar (LinearMap.ker H₂.mulVecLin) (2 * u) (64 * u))
    let B₃ := Finset.univ.filter
      fun p : Matrix (Fin r₁) Idx (ZMod 3) × Matrix (Fin r₂) Idx (ZMod 3) =>
        ∃ x : Matrix Idx Idx (ZMod 3),
          matEntryWt x ≤ u * u ∧ 64 * u ≤ matFinrank x ∧ p.1 * x * p.2.transpose = 0
    have hsub_B :
        ((SurjMatPair r₁ r₂).filter fun H =>
          (LinearMap.ker H.1.mulVecLin, LinearMap.ker H.2.mulVecLin) ∈ BadPairs r₁ r₂) ⊆
        B₁ ∪ B₂ ∪ B₃ := by
      intro H hH
      simp only [SurjMatPair, BadPairs, AllPairs, IsBadCodePair, Finset.mem_filter,
        Finset.mem_univ, true_and] at hH
      rcases hH with ⟨⟨hs₁, _⟩, _, hbad⟩
      rcases hbad with hb₁ | hb₂ | ⟨x, hwt, hrk, c, r, hc, hr, hxeq⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ H.1, hb₁⟩,
            Finset.mem_univ H.2⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_univ H.1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ H.2, hb₂⟩⟩))
      · apply Finset.mem_union_right
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ H, x, hwt, hrk, ?_⟩
        exact (mem_dualTensor_iff_mul_eq_zero H.1 H.2 hs₁ x).mp ⟨c, r, hc, hr, hxeq⟩
    have hpow_tot : 3 ^ (r₁ * Δ) * 3 ^ (r₂ * Δ) = 3 ^ (Δ * Δ) := by
      rw [← pow_add, ← Nat.add_mul, hsum]
    have hB₁_lt : 16 * B₁.card < 2 * 3 ^ (Δ * Δ) := by
      rw [Finset.card_product, Finset.card_univ, card_matrix_zmod3 r₂, hcard]
      have h8 := eight_mul_card_bad_propertyStar_lt (Idx := Idx) hu hr₁ hcard
      have hpos2 : 0 < 3 ^ (r₂ * Δ) := Nat.pos_of_ne_zero (by positivity)
      calc
        16 * ((Finset.univ.filter _).card * 3 ^ (r₂ * Δ))
          = 2 * ((8 * (Finset.univ.filter _).card) * 3 ^ (r₂ * Δ)) := by ring
        _ < 2 * (3 ^ (r₁ * Δ) * 3 ^ (r₂ * Δ)) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h8 hpos2) (by decide)
        _ = 2 * 3 ^ (Δ * Δ) := by rw [hpow_tot]
    have hB₂_lt : 16 * B₂.card < 2 * 3 ^ (Δ * Δ) := by
      rw [Finset.card_product, Finset.card_univ, card_matrix_zmod3 r₁, hcard]
      have h8 := eight_mul_card_bad_propertyStar_lt (Idx := Idx) hu hr₂ hcard
      have hpos1 : 0 < 3 ^ (r₁ * Δ) := Nat.pos_of_ne_zero (by positivity)
      calc
        16 * (3 ^ (r₁ * Δ) * (Finset.univ.filter _).card)
          = 2 * (3 ^ (r₁ * Δ) * (8 * (Finset.univ.filter _).card)) := by ring
        _ < 2 * (3 ^ (r₁ * Δ) * 3 ^ (r₂ * Δ)) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h8 hpos1) (by decide)
        _ = 2 * 3 ^ (Δ * Δ) := by rw [hpow_tot]
    have hB₃_lt : 16 * B₃.card < 3 ^ (Δ * Δ) := by
      have h16 := sixteen_mul_card_bad_highRank_lt (Idx := Idx) hu hr₁ hr₂ hcard
      simpa [B₃, Δ, hsum] using h16
    have hunion_le :
        ((SurjMatPair r₁ r₂).filter fun H =>
          (LinearMap.ker H.1.mulVecLin, LinearMap.ker H.2.mulVecLin) ∈ BadPairs r₁ r₂).card ≤
        B₁.card + B₂.card + B₃.card := by
      calc
        ((SurjMatPair r₁ r₂).filter _).card
          ≤ (B₁ ∪ B₂ ∪ B₃).card := Finset.card_le_card hsub_B
        _ ≤ (B₁ ∪ B₂).card + B₃.card := Finset.card_union_le _ _
        _ ≤ B₁.card + B₂.card + B₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    omega
  have hAll_lower :
      15 * 3 ^ (Δ * Δ) < 16 * ((AllPairs r_a r_b).card * (glCard r_a * glCard r_b)) := by
    have hra_le : r_a ≤ Δ := by dsimp only [r_a, Δ]; omega
    have hrb_le : r_b ≤ Δ := by dsimp only [r_b, Δ]; omega
    rw [hfiber_pair r_a r_b hra_le hrb_le (AllPairs r_a r_b) (Finset.Subset.refl _)]
    have hfilter_eq :
        ((SurjMatPair r_a r_b).filter fun H =>
          (LinearMap.ker H.1.mulVecLin, LinearMap.ker H.2.mulVecLin) ∈ AllPairs r_a r_b) =
        SurjMatPair r_a r_b := by
      ext H
      simp only [SurjMatPair, AllPairs, Finset.mem_filter, Finset.mem_univ, true_and,
        and_iff_left_iff_imp]
      rintro ⟨hs₁, hs₂⟩
      exact ⟨hsurj_rk H.1 hs₁, hsurj_rk H.2 hs₂⟩
    rw [hfilter_eq]
    let NS₁ := (Finset.univ.filter fun H₁ : Matrix (Fin r_a) Idx (ZMod 3) =>
      ¬ Function.Surjective H₁.mulVec) ×ˢ
      (Finset.univ : Finset (Matrix (Fin r_b) Idx (ZMod 3)))
    let NS₂ := (Finset.univ : Finset (Matrix (Fin r_a) Idx (ZMod 3))) ×ˢ
      (Finset.univ.filter fun H₂ : Matrix (Fin r_b) Idx (ZMod 3) =>
        ¬ Function.Surjective H₂.mulVec)
    have hcover :
        (Finset.univ : Finset (Matrix (Fin r_a) Idx (ZMod 3) × Matrix (Fin r_b) Idx (ZMod 3))) ⊆
        SurjMatPair r_a r_b ∪ NS₁ ∪ NS₂ := by
      intro H _
      by_cases hs₁ : Function.Surjective H.1.mulVec
      · by_cases hs₂ : Function.Surjective H.2.mulVec
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ H, hs₁, hs₂⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_product.mpr ⟨Finset.mem_univ H.1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ H.2, hs₂⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ H.1, hs₁⟩,
            Finset.mem_univ H.2⟩))
    have htot_card :
        (Finset.univ :
          Finset (Matrix (Fin r_a) Idx (ZMod 3) × Matrix (Fin r_b) Idx (ZMod 3))).card =
        3 ^ (Δ * Δ) := by
      rw [Finset.card_univ, Fintype.card_prod, card_matrix_zmod3 r_a, card_matrix_zmod3 r_b,
        hcard, ← pow_add, ← Nat.add_mul, hdim_sum]
    have hNS₁_le : NS₁.card ≤ 3 ^ (Δ * Δ - 64) := by
      rw [Finset.card_product, Finset.card_univ, card_matrix_zmod3 r_b, hcard]
      have hns := card_nonsurjective_matrices_le (Idx := Idx) r_a (by dsimp only [r_a]; omega)
      rw [hcard] at hns
      calc
        (Finset.univ.filter _).card * 3 ^ (r_b * Δ)
          ≤ (3 ^ r_a * 3 ^ (Δ * (r_a - 1))) * 3 ^ (r_b * Δ) :=
            Nat.mul_le_mul_right _ hns
        _ = 3 ^ (r_a + Δ * (r_a - 1) + r_b * Δ) := by simp only [← pow_add, Nat.add_assoc]
        _ ≤ 3 ^ (Δ * Δ - 64) := by
            apply Nat.pow_le_pow_right (by decide)
            dsimp only [r_a, r_b, Δ]
            have h1 : (256 * u) * (64 * u - 1) + 256 * u = (256 * u) * (64 * u) := by
              cases h64 : 64 * u with
              | zero => omega
              | succ n => simp; ring
            have hadd :
                64 * u + 256 * u * (64 * u - 1) + 192 * u * (256 * u) + 64 ≤
                  (256 * u) * (256 * u) := by
              nlinarith
            omega
    have hNS₂_le : NS₂.card ≤ 3 ^ (Δ * Δ - 64) := by
      rw [Finset.card_product, Finset.card_univ, card_matrix_zmod3 r_a, hcard]
      have hns := card_nonsurjective_matrices_le (Idx := Idx) r_b (by dsimp only [r_b]; omega)
      rw [hcard] at hns
      calc
        3 ^ (r_a * Δ) * (Finset.univ.filter _).card
          ≤ 3 ^ (r_a * Δ) * (3 ^ r_b * 3 ^ (Δ * (r_b - 1))) :=
            Nat.mul_le_mul_left _ hns
        _ = 3 ^ (r_a * Δ + (r_b + Δ * (r_b - 1))) := by simp only [← pow_add]
        _ ≤ 3 ^ (Δ * Δ - 64) := by
            apply Nat.pow_le_pow_right (by decide)
            dsimp only [r_a, r_b, Δ]
            have h1 : (256 * u) * (192 * u - 1) + 256 * u = (256 * u) * (192 * u) := by
              cases h192 : 192 * u with
              | zero => omega
              | succ n => simp; ring
            have hadd :
                64 * u * (256 * u) + (192 * u + 256 * u * (192 * u - 1)) + 64 ≤
                  (256 * u) * (256 * u) := by
              nlinarith
            omega
    have h64_le : 64 ≤ Δ * Δ := by dsimp only [Δ]; nlinarith
    have hNS_lt : 16 * (NS₁.card + NS₂.card) < 3 ^ (Δ * Δ) := by
      have hpos : 0 < 3 ^ (Δ * Δ - 64) := Nat.pos_of_ne_zero (by positivity)
      calc
        16 * (NS₁.card + NS₂.card)
          ≤ 16 * (3 ^ (Δ * Δ - 64) + 3 ^ (Δ * Δ - 64)) :=
            Nat.mul_le_mul_left 16 (Nat.add_le_add hNS₁_le hNS₂_le)
        _ = 32 * 3 ^ (Δ * Δ - 64) := by ring
        _ < 3 ^ 64 * 3 ^ (Δ * Δ - 64) := Nat.mul_lt_mul_of_pos_right (by decide) hpos
        _ = 3 ^ (Δ * Δ) := by rw [← pow_add, Nat.add_sub_of_le h64_le]
    have hsum_cards :
        3 ^ (Δ * Δ) ≤ (SurjMatPair r_a r_b).card + NS₁.card + NS₂.card := by
      rw [← htot_card]
      calc
        (Finset.univ : Finset _).card
          ≤ (SurjMatPair r_a r_b ∪ NS₁ ∪ NS₂).card := Finset.card_le_card hcover
        _ ≤ (SurjMatPair r_a r_b ∪ NS₁).card + NS₂.card := Finset.card_union_le _ _
        _ ≤ (SurjMatPair r_a r_b).card + NS₁.card + NS₂.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
    omega
  -- Map `BadPairs r_b r_a` back to `AllPairs r_a r_b` via the involution `(dualSubcode, dualSubcode)`
  let dualMap : CodePair → CodePair := fun p => (dualSubcode p.1, dualSubcode p.2)
  have hdual_invol : ∀ p : CodePair, dualMap (dualMap p) = p := fun p =>
    Prod.ext (dualSubcode_dualSubcode p.1) (dualSubcode_dualSubcode p.2)
  let BadDualPull : Finset CodePair :=
    (AllPairs r_a r_b).filter fun p => dualMap p ∈ BadPairs r_b r_a
  have hBadDualPull_card : BadDualPull.card = (BadPairs r_b r_a).card := by
    refine Finset.card_bij (fun p _ => dualMap p) ?_ ?_ ?_
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro p₁ _ p₂ _ hEq
      rw [← hdual_invol p₁, ← hdual_invol p₂, hEq]
    · intro q hq
      have hq_all : q ∈ AllPairs r_b r_a := (Finset.mem_filter.mp hq).1
      obtain ⟨hfq₁, hfq₂⟩ := (Finset.mem_filter.mp hq_all).2
      refine ⟨dualMap q, ?_, hdual_invol q⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · dsimp only [dualMap]
        have h1 := finrank_dualSubcode_add q.1
        rw [hcard] at h1; dsimp only [r_a, r_b, Δ] at hfq₁ ⊢; omega
      · dsimp only [dualMap]
        have h2 := finrank_dualSubcode_add q.2
        rw [hcard] at h2; dsimp only [r_a, r_b, Δ] at hfq₂ ⊢; omega
      · rwa [hdual_invol]
  have hBadPrimal_lt :=
    hBad_bound r_a r_b (by dsimp only [r_a]; omega) (by dsimp only [r_b]; omega) hdim_sum
  have hBadDual_lt :=
    hBad_bound r_b r_a (by dsimp only [r_b]; omega) (by dsimp only [r_a]; omega)
      (by dsimp only [r_a, r_b, Δ]; omega)
  rw [← hBadDualPull_card, Nat.mul_comm (glCard r_b) (glCard r_a)] at hBadDual_lt
  have hunion_lt : (BadPairs r_a r_b ∪ BadDualPull).card < (AllPairs r_a r_b).card := by
    have hgl_pos : 0 < glCard r_a * glCard r_b :=
      Nat.mul_pos (glCard_pos r_a) (glCard_pos r_b)
    have hunion_le :
        (BadPairs r_a r_b ∪ BadDualPull).card ≤ (BadPairs r_a r_b).card + BadDualPull.card :=
      Finset.card_union_le _ _
    by_contra hnot_lt
    have hge : (AllPairs r_a r_b).card ≤ (BadPairs r_a r_b).card + BadDualPull.card :=
      (Nat.le_of_not_lt hnot_lt).trans hunion_le
    have hmul_ge :
        16 * ((AllPairs r_a r_b).card * (glCard r_a * glCard r_b)) ≤
          16 * ((BadPairs r_a r_b).card * (glCard r_a * glCard r_b)) +
            16 * (BadDualPull.card * (glCard r_a * glCard r_b)) := by
      have h1 := Nat.mul_le_mul_right (glCard r_a * glCard r_b) hge
      have h2 := Nat.mul_le_mul_left 16 h1
      nlinarith
    omega
  have hsdiff_pos : 0 < ((AllPairs r_a r_b) \ (BadPairs r_a r_b ∪ BadDualPull)).card := by
    have hsub_u : BadPairs r_a r_b ∪ BadDualPull ⊆ AllPairs r_a r_b :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard_sdiff := Finset.card_sdiff (s := BadPairs r_a r_b ∪ BadDualPull) (t := AllPairs r_a r_b)
    rw [Finset.inter_eq_left.mpr hsub_u] at hcard_sdiff
    omega
  obtain ⟨⟨C_A, C_B⟩, hmem_good⟩ := Finset.card_pos.mp hsdiff_pos
  rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hmem_good
  obtain ⟨hCA_CB_all, hnot_bad_primal, hnot_bad_dual⟩ := hmem_good
  obtain ⟨hfin_CA, hfin_CB⟩ := (Finset.mem_filter.mp hCA_CB_all).2
  have hgood_primal : ¬ IsBadCodePair (C_A, C_B) := fun hb =>
    hnot_bad_primal (Finset.mem_filter.mpr ⟨hCA_CB_all, hb⟩)
  have hdual_all : (dualSubcode C_A, dualSubcode C_B) ∈ AllPairs r_b r_a := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · have h1 := finrank_dualSubcode_add C_A
      rw [hcard] at h1; dsimp only [r_a, r_b, Δ] at hfin_CA ⊢; omega
    · have h2 := finrank_dualSubcode_add C_B
      rw [hcard] at h2; dsimp only [r_a, r_b, Δ] at hfin_CB ⊢; omega
  have hgood_dual : ¬ IsBadCodePair (dualSubcode C_A, dualSubcode C_B) := fun hb =>
    hnot_bad_dual (Finset.mem_filter.mpr ⟨hCA_CB_all, Finset.mem_filter.mpr ⟨hdual_all, hb⟩⟩)
  -- Pick row-surjective parity-check matrices in the non-empty fibers of `C_A, C_B, C_A^⊥, C_B^⊥`
  have hfib_A :
      0 < (Finset.univ.filter fun H : Matrix (Fin r_a) Idx (ZMod 3) =>
        Function.Surjective H.mulVec ∧ LinearMap.ker H.mulVecLin = C_A).card := by
    rw [card_surjective_fiber_eq r_a (by rw [hcard]; dsimp only [r_a]; omega) C_A
      (by rw [hcard]; exact hfin_CA)]
    exact glCard_pos r_a
  have hfib_B :
      0 < (Finset.univ.filter fun H : Matrix (Fin r_b) Idx (ZMod 3) =>
        Function.Surjective H.mulVec ∧ LinearMap.ker H.mulVecLin = C_B).card := by
    rw [card_surjective_fiber_eq r_b (by rw [hcard]; dsimp only [r_b]; omega) C_B
      (by rw [hcard]; exact hfin_CB)]
    exact glCard_pos r_b
  obtain ⟨hfin_CAp, hfin_CBp⟩ := (Finset.mem_filter.mp hdual_all).2
  have hfib_Ap :
      0 < (Finset.univ.filter fun H : Matrix (Fin r_b) Idx (ZMod 3) =>
        Function.Surjective H.mulVec ∧ LinearMap.ker H.mulVecLin = dualSubcode C_A).card := by
    rw [card_surjective_fiber_eq r_b (by rw [hcard]; dsimp only [r_b]; omega) (dualSubcode C_A)
      (by rw [hcard]; exact hfin_CAp)]
    exact glCard_pos r_b
  have hfib_Bp :
      0 < (Finset.univ.filter fun H : Matrix (Fin r_a) Idx (ZMod 3) =>
        Function.Surjective H.mulVec ∧ LinearMap.ker H.mulVecLin = dualSubcode C_B).card := by
    rw [card_surjective_fiber_eq r_a (by rw [hcard]; dsimp only [r_a]; omega) (dualSubcode C_B)
      (by rw [hcard]; exact hfin_CBp)]
    exact glCard_pos r_a
  obtain ⟨H_A, hH_A_mem⟩ := Finset.card_pos.mp hfib_A
  obtain ⟨H_B, hH_B_mem⟩ := Finset.card_pos.mp hfib_B
  obtain ⟨H_A_perp, hH_Ap_mem⟩ := Finset.card_pos.mp hfib_Ap
  obtain ⟨H_B_perp, hH_Bp_mem⟩ := Finset.card_pos.mp hfib_Bp
  obtain ⟨hsurj_A, hker_A⟩ := (Finset.mem_filter.mp hH_A_mem).2
  obtain ⟨hsurj_B, hker_B⟩ := (Finset.mem_filter.mp hH_B_mem).2
  obtain ⟨hsurj_Ap, hker_Ap⟩ := (Finset.mem_filter.mp hH_Ap_mem).2
  obtain ⟨hsurj_Bp, hker_Bp⟩ := (Finset.mem_filter.mp hH_Bp_mem).2
  have hstar_CA : HasPropertyStar C_A (2 * u) (64 * u) := by
    by_contra h; exact hgood_primal (Or.inl h)
  have hstar_CB : HasPropertyStar C_B (2 * u) (64 * u) := by
    by_contra h; exact hgood_primal (Or.inr (Or.inl h))
  have hno_primal : ∀ x : Matrix Idx Idx (ZMod 3),
      matEntryWt x ≤ u * u → 64 * u ≤ matFinrank x → H_A * x * H_B.transpose ≠ 0 := by
    intro x hwt hrk h0
    obtain ⟨c, r, hc, hr, hxeq⟩ :=
      (mem_dualTensor_iff_mul_eq_zero H_A H_B hsurj_A x).mpr h0
    rw [hker_A] at hc
    rw [hker_B] at hr
    exact hgood_primal (Or.inr (Or.inr ⟨x, hwt, hrk, c, r, hc, hr, hxeq⟩))
  have hstar_CAp : HasPropertyStar (dualSubcode C_A) (2 * u) (64 * u) := by
    by_contra h; exact hgood_dual (Or.inl h)
  have hstar_CBp : HasPropertyStar (dualSubcode C_B) (2 * u) (64 * u) := by
    by_contra h; exact hgood_dual (Or.inr (Or.inl h))
  have hno_dual : ∀ x : Matrix Idx Idx (ZMod 3),
      matEntryWt x ≤ u * u → 64 * u ≤ matFinrank x →
      H_A_perp * x * H_B_perp.transpose ≠ 0 := by
    intro x hwt hrk h0
    obtain ⟨c, r, hc, hr, hxeq⟩ :=
      (mem_dualTensor_iff_mul_eq_zero H_A_perp H_B_perp hsurj_Ap x).mpr h0
    rw [hker_Ap] at hc
    rw [hker_Bp] at hr
    exact hgood_dual (Or.inr (Or.inr ⟨x, hwt, hrk, c, r, hc, hr, hxeq⟩))
  have hdual_mul : ∀ {m₁ m₂ : ℕ} {C : Submodule (ZMod 3) (Idx → ZMod 3)}
      (M₁ : Matrix (Fin m₁) Idx (ZMod 3)) (M₂ : Matrix (Fin m₂) Idx (ZMod 3)),
      LinearMap.ker M₁.mulVecLin = C → LinearMap.ker M₂.mulVecLin = dualSubcode C →
      M₁ * M₂.transpose = 0 := by
    intro m₁ m₂ C M₁ M₂ hk₁ hk₂
    ext i k
    have hrow_M₂ : (fun j => M₂ k j) ∈ dualSubcode (dualSubcode C) := by
      intro w hw
      rw [← hk₂] at hw
      have hw' : M₂ *ᵥ w = 0 := hw
      exact congrFun hw' k
    rw [dualSubcode_dualSubcode, ← hk₁] at hrow_M₂
    have h0 : M₁ *ᵥ (fun j => M₂ k j) = 0 := hrow_M₂
    exact congrFun h0 i
  have hdist_cast : ∀ {m : ℕ} (M : Matrix (Fin m) Idx (ZMod 3)),
      HasPropertyStar (LinearMap.ker M.mulVecLin) (2 * u) (64 * u) →
      ∀ v : Idx → ZMod 3, v ≠ 0 → M.mulVec v = 0 →
        innerRelDist * (Fintype.card Idx : ℝ) < (vecWt v : ℝ) := by
    intro m M hstar v hv h0
    have hlt_nat : 2 * u < vecWt v :=
      dist_gt_of_hasPropertyStar (by omega) hstar v hv h0
    have hlt_r : (2 : ℝ) * (u : ℝ) < (vecWt v : ℝ) := by exact_mod_cast hlt_nat
    rw [hcard]
    unfold innerRelDist
    push_cast
    linarith
  exact ⟨{
    H_A := H_A
    H_B := H_B
    H_A_perp := H_A_perp
    H_B_perp := H_B_perp
    h_dim := by rw [hcard]; exact hdim_sum
    surj_H_A := hsurj_A
    surj_H_B := hsurj_B
    surj_H_A_perp := hsurj_Ap
    surj_H_B_perp := hsurj_Bp
    dual_A := hdual_mul H_A H_A_perp hker_A hker_Ap
    dual_B := hdual_mul H_B H_B_perp hker_B hker_Bp
    dist_H_A := hdist_cast H_A (by rwa [hker_A])
    dist_H_B := hdist_cast H_B (by rwa [hker_B])
    dist_H_A_perp := hdist_cast H_A_perp (by rwa [hker_Ap])
    dist_H_B_perp := hdist_cast H_B_perp (by rwa [hker_Bp])
    rob_primal := isProductExpanding_of_criteria hu hcard H_A H_B hsurj_A
      (by rwa [hker_A]) (by rwa [hker_B]) hno_primal
    rob_dual := isProductExpanding_of_criteria hu hcard H_A_perp H_B_perp hsurj_Ap
      (by rwa [hker_Ap]) (by rwa [hker_Bp]) hno_dual
  }⟩

end MatrixCounting

end TruthMines.Results.TwoSidedNLTM
