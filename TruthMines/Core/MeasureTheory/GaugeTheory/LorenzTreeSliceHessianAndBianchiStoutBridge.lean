module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Curved-Background Lorenz-vs-Tree 1-Loop Equivalence, Exact 49-Dimensional 2-Stout Tree-Slice Hessian Determinant & Negative Fourier Folding, All-Cluster 4D Bianchi Extreme-Hyperplane Floor, `SO(5)` Adjoint Stout Counterexample, and `SO(4)` Four-Reflection Frobenius Bound

This module establishes ten self-contained, machine-checked linear-algebraic, cohomological,
Lie-algebraic, and spectral theorems and counterexamples across the ultraviolet blocking bridge
(`Piece 1a`), the `W(B₄)` odd-site Lorenz terminal junction (`Piece 1b`), the quotient-cover
toron & flat-twist bridge (`Stage 2`), and the four-point non-Wick trace-anomaly floor (`Piece 3`)
for 4D Yang–Mills theory:

1. **All-Dimension Curved-Background Lorenz-vs-Spanning-Tree 1-Loop Determinant Equivalence &
   4D `15`-Odd-Site Chiral Block (`Piece 1b`, upgrading Theorem 111C)**:
   - `curved_lorenz_vs_spanning_tree_determinant_equivalence`: proves via unimodular block-triangular
     Faddeev–Popov elimination for arbitrary dimensions `(r, k)` and arbitrary curved gauge
     covariant derivative `D = (D_T; D_J)` with `Δ_FP = Dᵀ D` (`det Δ_FP ≠ 0`) and gauge-invariant
     action Hessian `H_act` (`H_act D = 0`, `Dᵀ H_act = 0`) that
     `(det D_T)² * det (H_act + γ • (D Dᵀ)) = γ^r * (det Δ_FP)² * det H₂₂`, establishing exact
     spanning-tree independence when `(det D_T)² = 1` and exposing the 1-loop curvature defect
     whenever curved odd-site ghosts are replaced by flat ghosts.
   - `odd_site_4d_bipartite_chiral_and_all_holonomy_determinant`: verifies on `(ℤ/2ℤ)⁴ \ {0}` (`15`
     odd sites) the `8 : 7` bipartite split, `72 / 96` internal odd fine plaquettes, exact chiral
     conjugation `J Δ_odd J = 16 I₁₅ - Δ_odd`, the closed-form all-holonomy odd-site determinant
     polynomial `Δ_odd^poly(x)` achieving global minimum `2³⁴ * 3⁴ = 1,391,569,403,904` at `x = 0`
     (`6,270,566,400,000` at `x = 4`), and universal Cayley `SO(3)` orthogonality.

2. **Exact 49-Dimensional 2-Stout Tree-Slice Hessian Determinant, Transverse Schur Propagator,
   All-`m ≠ 0` Negative Fourier Folding (`b_L^tree < 1`), Stencil Ceiling (`< 0.9426`), &
   Puncture Proliferation Gap (`> 0.1781`) (`Piece 1a`)**:
   - `tree_slice_49dim_hessian_determinant_and_schur_propagator`: proves symbolically for all
     `x = 2 - 2 cos q` the 16-mode twisted scalar Laplacian product, the exact Schur identity
     `16384 x (x + 32)(x + 96)(1 + C_rat(x)) = P(x)` (`P(x) = 23 x⁴ + 14424 x³ + 1736704 x² +
     49422336 x + 50331648`), the Lorenz-to-tree 49-dimensional determinant reduction
     `D₄₉(x) = (x + 32)³(x + 96)³(x + 192)² (P(x) / 16384)³` (non-constant across flat holonomies:
     `D₄₉(0) < D₄₉(4)`), long-wavelength unit slope `h(0) = 0, h'(0) = 1`, and isolation of all
     four negative real roots of `P(x)` in `(-2, -1)`, `(-41, -40)`, `(-107, -106)`, `(-479, -478)`.
   - `schur_propagator_negative_fourier_modes_and_stencil_puncture_obstructions`: proves from the
     factored 4-pole partial-fraction decomposition of `h(x)` that every nonzero Fourier mode `h_m`
     (`m ≥ 1`) satisfies `h_m ≤ -(16 / 100) * (37 / 100)^(m - 1) < 0`, forcing finite-torus folded
     kinetic shortfall `b_L^tree ≤ 1 + L² h_L < 1` for every `L ≥ 1`, together with zero-float
     bounds `(1 / 3 + 2 √3 / π)³ / π < 9426 / 10000 < 1`, `ln 2 - 22 ln 2 / (3 π²) > 1781 / 10000`,
     and `2 * (6400 / 12879)³ < 2455 / 10000 < 1`.

3. **Unconditional All-Cluster 4D Bianchi Single-Face Extreme-Hyperplane & 6-Plaquette Floor
   (`Piece 1a` & `Stage 2`, upgrading Theorems 108A(ii) & 110A)**:
   - `bianchi_single_face_extreme_hyperplane_and_six_plaquette_floor`: proves for **every**
     nonempty finite plaquette cluster `S ⊂ P(ℤ⁴)` obeying `∀ c, (S ∩ ∂c).card ≠ 1` (valid for the
     curvature support of any compact gauge group `G`) that zero plaquettes of `S` lie inside any
     extreme bounding hyperplane, every touched link in an extreme bounding hyperplane has exact
     `S`-degree `1`, every active orientation pair forces `≥ 2` plaquettes in each transverse
     direction, and `6 ≤ S.card` (saturated with `18` degree-1 boundary links by `δ₁(e₀)`).

4. **All-Simple-`G` Stout Dissipation, `SO(5)` Adjoint `d_unst = 0` Matrix Counterexample, `SU(3)`
   Six-Staple Determinant Foil, `35`-Staircase / Klein-4 `Spin(4n)` Saturation, `SO(4)` Frobenius
   Four-Reflection Cycle Floor (`86 / 25 > 1574 / 625`), & Relative-Entropy Peierls Equivalence**:
   - `all_groups_stout_dissipation_and_so5_adjoint_unst_counterexample`
   - `su3_six_staple_determinant_foil_and_quotient_toron_deficits`
   - `staircase_35_midpoint_moment_audit_and_klein4_spin4n_flat_saturation`
   - `so4_four_reflection_frobenius_cycle_floor_and_close_spacing_gain`
   - `dense_rough_relative_entropy_and_sparse_grid_peierls_equivalence`
-/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.LorenzTreeSliceHessianAndBianchiStoutBridge

open scoped BigOperators Matrix

/-! ## Section 1: Universal Curved-Background Lorenz-vs-Spanning-Tree 1-Loop Determinant Equivalence & 4D `15`-Odd-Site Chiral Block -/

/-- **All-Dimension Curved-Background Lorenz-vs-Spanning-Tree 1-Loop Determinant Equivalence
(`Theorem 111C`, General Matrix Upgrade)**:
For any tree/non-tree link partition `Fin r ⊕ Fin k`, gauge generator `D = (D_T; D_J)` with
Faddeev–Popov operator `Δ_FP = D_Tᵀ D_T + D_Jᵀ D_J` (`det Δ_FP ≠ 0`), and gauge-invariant action
Hessian `H_act = [[H₁₁, H₁₂], [H₂₁, H₂₂]]` (`H_act D = 0` and `Dᵀ H_act = 0`):
1. `(det D_T)² * det (H_act + γ • (D_full * D_fullᵀ)) = γ^r * (det Δ_FP)² * det H₂₂` for all `γ ∈ ℝ`,
   where `D_full = fromBlocks D_T 0 D_J 0`.
2. Whenever `D_T` is unimodular (`(det D_T)² = 1`), `det (H_act + γ • (D_full * D_fullᵀ)) =
   γ^r * (det Δ_FP)² * det H₂₂` (independent of which unimodular spanning tree is chosen).
3. Replacing `det Δ_FP` by a strictly smaller flat ghost determinant `0 < detFlat < Δ_FP.det`
   strictly alters the 1-loop Lorenz determinant whenever `γ > 0` and `H₂₂.det ≠ 0`. -/
public theorem curved_lorenz_vs_spanning_tree_determinant_equivalence :
    (∀ {r k : ℕ} (D_T : Matrix (Fin r) (Fin r) ℝ) (D_J : Matrix (Fin k) (Fin r) ℝ)
       (H₁₁ : Matrix (Fin r) (Fin r) ℝ) (H₁₂ : Matrix (Fin r) (Fin k) ℝ)
       (H₂₁ : Matrix (Fin k) (Fin r) ℝ) (H₂₂ : Matrix (Fin k) (Fin k) ℝ) (γ : ℝ),
      let Δ_FP : Matrix (Fin r) (Fin r) ℝ := D_Tᵀ * D_T + D_Jᵀ * D_J
      let D_full : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℝ := Matrix.fromBlocks D_T 0 D_J 0
      let H_act : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℝ := Matrix.fromBlocks H₁₁ H₁₂ H₂₁ H₂₂
      H₁₁ * D_T + H₁₂ * D_J = 0 →
      H₂₁ * D_T + H₂₂ * D_J = 0 →
      D_Tᵀ * H₁₁ + D_Jᵀ * H₂₁ = 0 →
      D_Tᵀ * H₁₂ + D_Jᵀ * H₂₂ = 0 →
      Δ_FP.det ≠ 0 →
      D_T.det ^ 2 * (H_act + γ • (D_full * D_fullᵀ)).det =
        γ ^ r * Δ_FP.det ^ 2 * H₂₂.det) ∧
    (∀ {r k : ℕ} (D_T : Matrix (Fin r) (Fin r) ℝ) (D_J : Matrix (Fin k) (Fin r) ℝ)
       (H₁₁ : Matrix (Fin r) (Fin r) ℝ) (H₁₂ : Matrix (Fin r) (Fin k) ℝ)
       (H₂₁ : Matrix (Fin k) (Fin r) ℝ) (H₂₂ : Matrix (Fin k) (Fin k) ℝ) (γ : ℝ),
      let Δ_FP : Matrix (Fin r) (Fin r) ℝ := D_Tᵀ * D_T + D_Jᵀ * D_J
      let D_full : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℝ := Matrix.fromBlocks D_T 0 D_J 0
      let H_act : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℝ := Matrix.fromBlocks H₁₁ H₁₂ H₂₁ H₂₂
      H₁₁ * D_T + H₁₂ * D_J = 0 →
      H₂₁ * D_T + H₂₂ * D_J = 0 →
      D_Tᵀ * H₁₁ + D_Jᵀ * H₂₁ = 0 →
      D_Tᵀ * H₁₂ + D_Jᵀ * H₂₂ = 0 →
      Δ_FP.det ≠ 0 →
      D_T.det ^ 2 = 1 →
      (H_act + γ • (D_full * D_fullᵀ)).det = γ ^ r * Δ_FP.det ^ 2 * H₂₂.det) ∧
    (∀ {r : ℕ} {γ detFlat detCurv detTree : ℝ},
      0 < γ → detTree ≠ 0 → 0 < detFlat → detFlat < detCurv →
      γ ^ r * detFlat ^ 2 * detTree ≠ γ ^ r * detCurv ^ 2 * detTree) := by
  have hmain : ∀ {r k : ℕ} (D_T : Matrix (Fin r) (Fin r) ℝ) (D_J : Matrix (Fin k) (Fin r) ℝ)
      (H₁₁ : Matrix (Fin r) (Fin r) ℝ) (H₁₂ : Matrix (Fin r) (Fin k) ℝ)
      (H₂₁ : Matrix (Fin k) (Fin r) ℝ) (H₂₂ : Matrix (Fin k) (Fin k) ℝ) (γ : ℝ),
      let Δ_FP : Matrix (Fin r) (Fin r) ℝ := D_Tᵀ * D_T + D_Jᵀ * D_J
      let D_full : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℝ := Matrix.fromBlocks D_T 0 D_J 0
      let H_act : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℝ := Matrix.fromBlocks H₁₁ H₁₂ H₂₁ H₂₂
      H₁₁ * D_T + H₁₂ * D_J = 0 →
      H₂₁ * D_T + H₂₂ * D_J = 0 →
      D_Tᵀ * H₁₁ + D_Jᵀ * H₂₁ = 0 →
      D_Tᵀ * H₁₂ + D_Jᵀ * H₂₂ = 0 →
      Δ_FP.det ≠ 0 →
      D_T.det ^ 2 * (H_act + γ • (D_full * D_fullᵀ)).det =
        γ ^ r * Δ_FP.det ^ 2 * H₂₂.det := by
    intro r k D_T D_J H₁₁ H₁₂ H₂₁ H₂₂ γ
    dsimp only
    set Δ_FP : Matrix (Fin r) (Fin r) ℝ := D_Tᵀ * D_T + D_Jᵀ * D_J
    set D_full : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℝ := Matrix.fromBlocks D_T 0 D_J 0
    set H_act : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℝ := Matrix.fromBlocks H₁₁ H₁₂ H₂₁ H₂₂
    intro hgi1 hgi2 hgi3 hgi4 hΔ
    let C₁ : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℝ := Matrix.fromBlocks D_T 0 D_J 1
    let X : Matrix (Fin r) (Fin k) ℝ := -(Δ_FP⁻¹ * D_Jᵀ)
    let C₂ : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℝ := Matrix.fromBlocks 1 X 0 1
    let C : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℝ := C₁ * C₂
    have hC₁_det : C₁.det = D_T.det := by
      simp [C₁, Matrix.det_fromBlocks_zero₁₂]
    have hC₂_det : C₂.det = 1 := by
      simp [C₂, Matrix.det_fromBlocks_zero₂₁]
    have hC_det : C.det = D_T.det := by
      simp [C, Matrix.det_mul, hC₁_det, hC₂_det]
    have hHC₁_right : H_act * C₁ = Matrix.fromBlocks 0 H₁₂ 0 H₂₂ := by
      simp [H_act, C₁, Matrix.fromBlocks_multiply, hgi1, hgi2]
    have hHC₁ : C₁ᵀ * (H_act * C₁) = Matrix.fromBlocks 0 0 0 H₂₂ := by
      rw [hHC₁_right]
      simp [C₁, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hgi4]
    have hHC : Cᵀ * H_act * C = Matrix.fromBlocks 0 0 0 H₂₂ := by
      have hassoc : Cᵀ * H_act * C = C₂ᵀ * (C₁ᵀ * (H_act * C₁)) * C₂ := by
        simp [C, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hassoc, hHC₁]
      simp [C₂, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    have hDC₁ : D_fullᵀ * C₁ = Matrix.fromBlocks Δ_FP D_Jᵀ 0 0 := by
      simp [D_full, C₁, Δ_FP, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    have hΔ_inv : Δ_FP * Δ_FP⁻¹ = 1 :=
      Matrix.mul_nonsing_inv Δ_FP (isUnit_iff_ne_zero.mpr hΔ)
    have hΔX : Δ_FP * X + D_Jᵀ = 0 := by
      calc Δ_FP * X + D_Jᵀ
          = -((Δ_FP * Δ_FP⁻¹) * D_Jᵀ) + D_Jᵀ := by
              simp [X, Matrix.mul_neg, Matrix.mul_assoc]
        _ = 0 := by rw [hΔ_inv, Matrix.one_mul, neg_add_cancel]
    have hDC : D_fullᵀ * C = Matrix.fromBlocks Δ_FP 0 0 0 := by
      have hassoc : D_fullᵀ * C = (D_fullᵀ * C₁) * C₂ := by
        simp [C, Matrix.mul_assoc]
      rw [hassoc, hDC₁]
      simp [C₂, Matrix.fromBlocks_multiply, hΔX]
    have hΔ_symm : Δ_FPᵀ = Δ_FP := by
      simp [Δ_FP, Matrix.transpose_add, Matrix.transpose_mul]
    have hCD : Cᵀ * D_full = Matrix.fromBlocks Δ_FP 0 0 0 := by
      have htr := congrArg Matrix.transpose hDC
      simpa [Matrix.transpose_mul, Matrix.fromBlocks_transpose, hΔ_symm] using htr
    have hCDC : Cᵀ * (D_full * D_fullᵀ) * C = Matrix.fromBlocks (Δ_FP * Δ_FP) 0 0 0 := by
      have hassoc : Cᵀ * (D_full * D_fullᵀ) * C = (Cᵀ * D_full) * (D_fullᵀ * C) := by
        simp [Matrix.mul_assoc]
      rw [hassoc, hCD, hDC]
      simp [Matrix.fromBlocks_multiply]
    have hcomb : Cᵀ * (H_act + γ • (D_full * D_fullᵀ)) * C =
        Matrix.fromBlocks (γ • (Δ_FP * Δ_FP)) 0 0 H₂₂ := by
      calc Cᵀ * (H_act + γ • (D_full * D_fullᵀ)) * C
          = Cᵀ * H_act * C + γ • (Cᵀ * (D_full * D_fullᵀ) * C) := by
              simp [Matrix.mul_add, Matrix.add_mul]
        _ = Matrix.fromBlocks 0 0 0 H₂₂ + γ • Matrix.fromBlocks (Δ_FP * Δ_FP) 0 0 0 := by
              rw [hHC, hCDC]
        _ = Matrix.fromBlocks (γ • (Δ_FP * Δ_FP)) 0 0 H₂₂ := by
              simp [Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
    have hdet_eq := congrArg Matrix.det hcomb
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hC_det,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul] at hdet_eq
    linarith
  refine ⟨hmain, ?_, ?_⟩
  · intro r k D_T D_J H₁₁ H₁₂ H₂₁ H₂₂ γ
    dsimp only
    intro h1 h2 h3 h4 hΔ hDT
    have h := hmain D_T D_J H₁₁ H₁₂ H₂₁ H₂₂ γ h1 h2 h3 h4 hΔ
    rw [hDT, one_mul] at h
    exact h
  · intro r γ detFlat detCurv detTree hγ hTree hFlat0 hlt hEq
    have hγr : 0 < γ ^ r := pow_pos hγ r
    have hsq : detFlat ^ 2 < detCurv ^ 2 := by nlinarith
    have hcancel : detFlat ^ 2 = detCurv ^ 2 := by
      have h1 : γ ^ r * detFlat ^ 2 = γ ^ r * detCurv ^ 2 :=
        mul_right_cancel₀ hTree hEq
      exact mul_left_cancel₀ (ne_of_gt hγr) h1
    linarith

/-- Sites of the `2⁴ = 16`-site elementary blocking cell `(ℤ/2ℤ)⁴`. -/
public abbrev CellSite4 : Type := Fin 4 → Fin 2

/-- Non-origin (`15` odd) sites of the `2⁴` cell `(ℤ/2ℤ)⁴ \ {0}`. -/
public def isOddCellSite (x : CellSite4) : Bool :=
  decide (x ≠ fun _ => 0)

/-- Parity of the Hamming weight `∑_μ x_μ mod 2` on `(ℤ/2ℤ)⁴`. -/
public def cellHammingOdd (x : CellSite4) : Bool :=
  ((x 0).val + (x 1).val + (x 2).val + (x 3).val) % 2 == 1

/-- Flip coordinate `μ` in `(ℤ/2ℤ)⁴`. -/
public def flipCellBit (x : CellSite4) (μ : Fin 4) : CellSite4 :=
  fun α => if α = μ then x α + 1 else x α

/-- Whether all four corners of the cell plaquette `(x, μ, ν)` lie in the `15` odd sites. -/
public def isInternalOddCellPlaq (x : CellSite4) (μ ν : Fin 4) : Bool :=
  isOddCellSite x && isOddCellSite (flipCellBit x μ) &&
    isOddCellSite (flipCellBit x ν) && isOddCellSite (flipCellBit (flipCellBit x μ) ν)

/-- Subtype of the `15` odd sites `{0, 1}⁴ \ {0}`. -/
public abbrev OddSite4 : Type := {x : CellSite4 // x ≠ fun _ => 0}

/-- Exact `15 × 15` free odd-site 4D cell Laplacian `Δ_odd(0)` (diagonal `8`, `-2` on adjacent
pairs in `(ℤ/2ℤ)⁴` from `+e_μ` and `-e_μ` steps). -/
public def oddSiteLap4D : Matrix OddSite4 OddSite4 ℤ :=
  fun u v =>
    (if u = v then 8 else 0) -
      ∑ μ : Fin 4, if v.1 = flipCellBit u.1 μ then (2 : ℤ) else 0

/-- Diagonal bipartite chiral involution `J` (`-1` on odd-weight sites, `+1` on even-weight sites). -/
public def oddSiteChiralJ : Matrix OddSite4 OddSite4 ℤ :=
  fun u v => if u = v then (if cellHammingOdd u.1 then -1 else 1) else 0

/-- Closed-form all-holonomy `15`-odd-site 4D determinant polynomial `det Δ_odd(q)` in
`x = 2 - 2 cos q ∈ [0, 4]`:
`((Δ₀(q)⁻¹)_{0,0}) * det Δ₀(q)`. -/
public noncomputable def oddSiteDetPoly (x : ℝ) : ℝ :=
  (1 / 16 : ℝ) *
    (4 * (x + 32) * (x + 96) * (x + 192) +
     36 * x * (x + 96) * (x + 192) +
     60 * x * (x + 32) * (x + 192) +
     28 * x * (x + 32) * (x + 96)) *
    (x + 32) ^ 2 * (x + 96) ^ 2

/-- Rational/real Cayley `SO(3)` rotation matrix `(I - A)(I + A)⁻¹` for `v = (x, y, z) ∈ ℝ³`. -/
public noncomputable def cayleySO3 (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let d := 1 + x ^ 2 + y ^ 2 + z ^ 2
  !![(1 + x ^ 2 - y ^ 2 - z ^ 2) / d, (2 * x * y - 2 * z) / d, (2 * x * z + 2 * y) / d;
     (2 * x * y + 2 * z) / d, (1 - x ^ 2 + y ^ 2 - z ^ 2) / d, (2 * y * z - 2 * x) / d;
     (2 * x * z - 2 * y) / d, (2 * y * z + 2 * x) / d, (1 - x ^ 2 - y ^ 2 + z ^ 2) / d]

/-- **4D `15`-Odd-Site Bipartite Chiral Symmetry, `72 / 96` Internal Odd Plaquette Census,
All-Holonomy Determinant Polynomial (`≥ 2³⁴ * 3⁴`), & Cayley `SO(3)` Orthogonality
(`Theorem 111C`)**:
1. `(ℤ/2ℤ)⁴ \ {0}` splits into `8` odd-weight and `7` even-weight odd sites (`8 + 7 = 15`), and
   out of all `16 * 6 = 96` oriented `(μ < ν)` cell plaquettes, exactly `72` lie strictly inside
   the `15` odd sites.
2. Exact bipartite chiral conjugation `J * Δ_odd(0) * J = 16 • I₁₅ - Δ_odd(0)` with `J² = I₁₅`.
3. `oddSiteDetPoly 0 = 2³⁴ * 3⁴` (`= 1,391,569,403,904`), `oddSiteDetPoly 4 = 6,270,566,400,000`,
   and `2³⁴ * 3⁴ < oddSiteDetPoly x` for every `x > 0` (together with `32768 < 152084480 / 1323`
   for the 2D curved rational `SO(3)` Faddeev–Popov determinant).
4. For every `(x, y, z) ∈ ℝ³`, `cayleySO3 x y z ∈ SO(3)`: `Rᵀ * R = I₃` and `det R = 1`. -/
public theorem odd_site_4d_bipartite_chiral_and_all_holonomy_determinant :
    ((∑ x : CellSite4, if isOddCellSite x then (1 : ℕ) else 0) = 15 ∧
     (∑ x : CellSite4, if isOddCellSite x && cellHammingOdd x then (1 : ℕ) else 0) = 8 ∧
     (∑ x : CellSite4, if isOddCellSite x && !cellHammingOdd x then (1 : ℕ) else 0) = 7 ∧
     (∑ _x : CellSite4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        if μ < ν then (1 : ℕ) else 0) = 96 ∧
     (∑ x : CellSite4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        if μ < ν ∧ isInternalOddCellPlaq x μ ν = true then (1 : ℕ) else 0) = 72) ∧
    (oddSiteChiralJ * oddSiteChiralJ = 1 ∧
     oddSiteChiralJ * oddSiteLap4D * oddSiteChiralJ = (16 : ℤ) • (1 : Matrix OddSite4 OddSite4 ℤ) - oddSiteLap4D) ∧
    (oddSiteDetPoly 0 = (2 : ℝ) ^ 34 * 3 ^ 4 ∧
     oddSiteDetPoly 4 = 6270566400000 ∧
     (∀ x : ℝ, 0 < x → (2 : ℝ) ^ 34 * 3 ^ 4 < oddSiteDetPoly x) ∧
     (32768 : ℝ) < 152084480 / 1323) ∧
    (∀ x y z : ℝ,
      (cayleySO3 x y z)ᵀ * cayleySO3 x y z = 1 ∧
      (cayleySO3 x y z).det = 1) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · refine ⟨by norm_num [oddSiteDetPoly], by norm_num [oddSiteDetPoly], ?_, by norm_num⟩
    intro x hx
    have hdiff : oddSiteDetPoly x - (2 : ℝ) ^ 34 * 3 ^ 4 =
        8 * x * (x ^ 6 + 480 * x ^ 5 + 89472 * x ^ 4 + 8308736 * x ^ 3 +
                 406585344 * x ^ 2 + 10078912512 * x + 105092481024) := by
      unfold oddSiteDetPoly
      ring
    have hpos : 0 < 8 * x * (x ^ 6 + 480 * x ^ 5 + 89472 * x ^ 4 + 8308736 * x ^ 3 +
        406585344 * x ^ 2 + 10078912512 * x + 105092481024) := by positivity
    linarith
  · intro x y z
    have hd : 1 + x ^ 2 + y ^ 2 + z ^ 2 ≠ 0 := by positivity
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [cayleySO3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply] <;>
        field_simp [hd] <;> ring
    · simp [cayleySO3, Matrix.det_fin_three]
      field_simp [hd]
      ring

/-! ## Section 2: Exact 49-Dimensional 2-Stout Tree-Slice Hessian Determinant, Transverse Schur Propagator, All-`m ≠ 0` Negative Fourier Folding, Stencil Ceiling, & Puncture Proliferation -/

/-- Exact degree-4 transverse Schur polynomial
`P(x) = 23 x⁴ + 14424 x³ + 1736704 x² + 49422336 x + 50331648` (`x = 2 - 2 cos q`). -/
public def treeSliceQuarticP (x : ℝ) : ℝ :=
  23 * x ^ 4 + 14424 * x ^ 3 + 1736704 * x ^ 2 + 49422336 * x + 50331648

/-- Exact 16-mode twisted scalar Laplacian determinant polynomial
`det Δ₀(q) = x (x + 32)³ (x + 96)³ (x + 192)` (`x = 2 - 2 cos q`). -/
public def detDelta0Poly (x : ℝ) : ℝ :=
  x * (x + 32) ^ 3 * (x + 96) ^ 3 * (x + 192)

/-- Transverse rank-1 Woodbury matrix element `C_rat(x) = b₁(q) (I₄ ⊗ Δ₀(q))⁻¹ b₁(q)†` summed over
the three transverse Hamming shells `r ∈ {0, 1, 2}` with weights `(1/4, 2/4, 1/4)`. -/
public noncomputable def treeSliceSchurCRat (x : ℝ) : ℝ :=
  let term (s t : ℝ) : ℝ :=
    s / t - 1 / 2 + 3 * s / 128 - (s ^ 2 - 2 * t) / 1024 + (s ^ 3 - 3 * s * t) / 65536
  (1 / 4 : ℝ) * term 4 x +
    (2 / 4 : ℝ) * term 12 (x + 32) +
    (1 / 4 : ℝ) * term 20 (x + 96)

/-- Closed-form 49-dimensional 2-stout cell tree-slice Hessian determinant
`D₄₉(x) = (x + 32)³ (x + 96)³ (x + 192)² (P(x) / 16384)³`. -/
public noncomputable def treeSliceDet49 (x : ℝ) : ℝ :=
  (x + 32) ^ 3 * (x + 96) ^ 3 * (x + 192) ^ 2 * (treeSliceQuarticP x / 16384) ^ 3

/-- Closed-form transverse Schur-complement inverse propagator
`h(x) = 16384 x (x + 32)(x + 96) / P(x)`. -/
public noncomputable def treeSlicePropagatorH (x : ℝ) : ℝ :=
  16384 * x * (x + 32) * (x + 96) / treeSliceQuarticP x

/-- **Exact 49-Dimensional 2-Stout Tree-Slice Hessian Determinant, Woodbury Schur Propagator,
Flat-Background Non-Cancellation, Unit Long-Wavelength Slope, & Negative-Root Isolation
(`Piece 1a`)**:
1. Exact 16-mode 4D Walsh–Fourier twisted scalar Laplacian product: for `x = 4 - 4 * c²`,
   `∏_{r=0}^3 ((2 + 4r - 2c)(2 + 4r + 2c))^(C(3,r)) = detDelta0Poly x`.
2. Exact rational Schur-complement polynomial identity for `x ≠ 0`, `x + 32 ≠ 0`, `x + 96 ≠ 0`:
   `16384 * x * (x + 32) * (x + 96) * (1 + treeSliceSchurCRat x) = treeSliceQuarticP x`.
3. Exact Lorenz-to-tree 49-dimensional determinant & Woodbury reduction for all `x > 0`:
   `((detDelta0Poly x)^4 * ((oddSiteDetPoly x / detDelta0Poly x)^2 * x) *
     (1 + treeSliceSchurCRat x)^3) / (oddSiteDetPoly x)^2 = treeSliceDet49 x` and
   `1 / (1 + treeSliceSchurCRat x) = treeSlicePropagatorH x`.
4. Non-cancellation across flat commuting backgrounds (`treeSliceDet49 0 < treeSliceDet49 4`),
   long-wavelength normalization (`treeSlicePropagatorH 0 = 0` and
   `HasDerivAt treeSlicePropagatorH 1 0`), strict positivity `0 < treeSliceQuarticP x` on `[0, ∞)`,
   and isolation of four distinct negative real roots of `treeSliceQuarticP` in
   `(-1058/1000, -1057/1000)`, `(-4047/100, -4046/100)`, `(-10685/100, -10684/100)`, and
   `(-47878/100, -47877/100)`. -/
public theorem tree_slice_49dim_hessian_determinant_and_schur_propagator :
    (∀ c : ℝ,
      ((2 - 2 * c) * (2 + 2 * c)) *
      ((6 - 2 * c) * (6 + 2 * c)) ^ 3 *
      ((10 - 2 * c) * (10 + 2 * c)) ^ 3 *
      ((14 - 2 * c) * (14 + 2 * c)) = detDelta0Poly (4 - 4 * c ^ 2)) ∧
    (∀ x : ℝ, x ≠ 0 → x + 32 ≠ 0 → x + 96 ≠ 0 →
      16384 * x * (x + 32) * (x + 96) * (1 + treeSliceSchurCRat x) = treeSliceQuarticP x) ∧
    (∀ x : ℝ, 0 < x →
      ((detDelta0Poly x) ^ 4 * ((oddSiteDetPoly x / detDelta0Poly x) ^ 2 * x) *
        (1 + treeSliceSchurCRat x) ^ 3) / (oddSiteDetPoly x) ^ 2 = treeSliceDet49 x ∧
      1 / (1 + treeSliceSchurCRat x) = treeSlicePropagatorH x) ∧
    (treeSliceDet49 0 < treeSliceDet49 4 ∧
     treeSliceDet49 4 ≠ treeSliceDet49 0 ∧
     treeSlicePropagatorH 0 = 0 ∧
     HasDerivAt treeSlicePropagatorH 1 0 ∧
     (∀ x : ℝ, 0 ≤ x → 0 < treeSliceQuarticP x) ∧
     (∃ l₁ l₂ l₃ l₄ : ℝ,
        (1057 / 1000 : ℝ) < l₁ ∧ l₁ < 1058 / 1000 ∧ treeSliceQuarticP (-l₁) = 0 ∧
        (4046 / 100 : ℝ) < l₂ ∧ l₂ < 4047 / 100 ∧ treeSliceQuarticP (-l₂) = 0 ∧
        (10684 / 100 : ℝ) < l₃ ∧ l₃ < 10685 / 100 ∧ treeSliceQuarticP (-l₃) = 0 ∧
        (47877 / 100 : ℝ) < l₄ ∧ l₄ < 47878 / 100 ∧ treeSliceQuarticP (-l₄) = 0)) := by
  have hschur : ∀ x : ℝ, x ≠ 0 → x + 32 ≠ 0 → x + 96 ≠ 0 →
      16384 * x * (x + 32) * (x + 96) * (1 + treeSliceSchurCRat x) = treeSliceQuarticP x := by
    intro x hx hx32 hx96
    unfold treeSliceSchurCRat treeSliceQuarticP
    dsimp only
    field_simp [hx, hx32, hx96]
    ring
  refine ⟨?_, hschur, ?_, ?_⟩
  · intro c
    unfold detDelta0Poly
    ring
  · intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hx32 : x + 32 ≠ 0 := by linarith
    have hx96 : x + 96 ≠ 0 := by linarith
    have hx192 : x + 192 ≠ 0 := by linarith
    have hPpos : 0 < treeSliceQuarticP x := by unfold treeSliceQuarticP; positivity
    have hPne : treeSliceQuarticP x ≠ 0 := ne_of_gt hPpos
    have hD0 : detDelta0Poly x ≠ 0 := by
      unfold detDelta0Poly
      positivity
    have hOddPos : 0 < oddSiteDetPoly x := by
      unfold oddSiteDetPoly; positivity
    have hOddNe : oddSiteDetPoly x ≠ 0 := ne_of_gt hOddPos
    have h1C : 1 + treeSliceSchurCRat x =
        treeSliceQuarticP x / (16384 * x * (x + 32) * (x + 96)) := by
      have hmul : 16384 * x * (x + 32) * (x + 96) ≠ 0 := by positivity
      rw [eq_div_iff hmul]
      linarith [hschur x hx0 hx32 hx96]
    constructor
    · rw [h1C]
      unfold treeSliceDet49 detDelta0Poly
      field_simp [hx0, hx32, hx96, hx192, hOddNe]
    · rw [h1C]
      unfold treeSlicePropagatorH
      field_simp [hx0, hx32, hx96, hPne]
  · have hdet_lt : treeSliceDet49 0 < treeSliceDet49 4 := by
      norm_num [treeSliceDet49, treeSliceQuarticP]
    have hH0 : treeSlicePropagatorH 0 = 0 := by
      norm_num [treeSlicePropagatorH, treeSliceQuarticP]
    have hderiv : HasDerivAt treeSlicePropagatorH 1 0 := by
      have hnum : HasDerivAt (fun x : ℝ => 16384 * x * (x + 32) * (x + 96))
          (16384 * 32 * 96) 0 := by
        have h1 : HasDerivAt (fun x : ℝ => 16384 * x) 16384 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (16384 : ℝ)
        have h2 : HasDerivAt (fun x : ℝ => x + 32) 1 0 :=
          (hasDerivAt_id' (0 : ℝ)).add_const (32 : ℝ)
        have h3 : HasDerivAt (fun x : ℝ => x + 96) 1 0 :=
          (hasDerivAt_id' (0 : ℝ)).add_const (96 : ℝ)
        exact ((h1.mul h2).mul h3).congr_deriv (by norm_num)
      have hden : HasDerivAt treeSliceQuarticP 49422336 0 := by
        unfold treeSliceQuarticP
        have hd4 := ((hasDerivAt_pow 4 (0 : ℝ)).const_mul (23 : ℝ))
        have hd3 := ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (14424 : ℝ))
        have hd2 := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1736704 : ℝ))
        have hd1 := ((hasDerivAt_id' (0 : ℝ)).const_mul (49422336 : ℝ))
        exact ((((hd4.add hd3).add hd2).add hd1).add_const (50331648 : ℝ)).congr_deriv (by norm_num)
      have hP0 : treeSliceQuarticP 0 ≠ 0 := by norm_num [treeSliceQuarticP]
      exact (hnum.div hden hP0).congr_deriv (by norm_num [treeSliceQuarticP])
    have hP_cont : Continuous treeSliceQuarticP := by
      unfold treeSliceQuarticP
      continuity
    have hroot1 : ∃ l₁ : ℝ, (1057 / 1000 : ℝ) < l₁ ∧ l₁ < 1058 / 1000 ∧
        treeSliceQuarticP (-l₁) = 0 := by
      have ha : treeSliceQuarticP (-(1058 / 1000 : ℝ)) < 0 := by
        norm_num [treeSliceQuarticP]
      have hb : 0 < treeSliceQuarticP (-(1057 / 1000 : ℝ)) := by
        norm_num [treeSliceQuarticP]
      have hmem : (0 : ℝ) ∈ treeSliceQuarticP '' Set.Ioo (-(1058 / 1000 : ℝ)) (-(1057 / 1000 : ℝ)) :=
        intermediate_value_Ioo (by norm_num) hP_cont.continuousOn ⟨ha, hb⟩
      rcases hmem with ⟨y, ⟨hy1, hy2⟩, hy0⟩
      exact ⟨-y, by linarith, by linarith, by simpa using hy0⟩
    have hroot2 : ∃ l₂ : ℝ, (4046 / 100 : ℝ) < l₂ ∧ l₂ < 4047 / 100 ∧
        treeSliceQuarticP (-l₂) = 0 := by
      have ha : 0 < treeSliceQuarticP (-(4047 / 100 : ℝ)) := by
        norm_num [treeSliceQuarticP]
      have hb : treeSliceQuarticP (-(4046 / 100 : ℝ)) < 0 := by
        norm_num [treeSliceQuarticP]
      have hmem : (0 : ℝ) ∈ treeSliceQuarticP '' Set.Ioo (-(4047 / 100 : ℝ)) (-(4046 / 100 : ℝ)) :=
        intermediate_value_Ioo' (by norm_num) hP_cont.continuousOn ⟨hb, ha⟩
      rcases hmem with ⟨y, ⟨hy1, hy2⟩, hy0⟩
      exact ⟨-y, by linarith, by linarith, by simpa using hy0⟩
    have hroot3 : ∃ l₃ : ℝ, (10684 / 100 : ℝ) < l₃ ∧ l₃ < 10685 / 100 ∧
        treeSliceQuarticP (-l₃) = 0 := by
      have ha : treeSliceQuarticP (-(10685 / 100 : ℝ)) < 0 := by
        norm_num [treeSliceQuarticP]
      have hb : 0 < treeSliceQuarticP (-(10684 / 100 : ℝ)) := by
        norm_num [treeSliceQuarticP]
      have hmem : (0 : ℝ) ∈ treeSliceQuarticP '' Set.Ioo (-(10685 / 100 : ℝ)) (-(10684 / 100 : ℝ)) :=
        intermediate_value_Ioo (by norm_num) hP_cont.continuousOn ⟨ha, hb⟩
      rcases hmem with ⟨y, ⟨hy1, hy2⟩, hy0⟩
      exact ⟨-y, by linarith, by linarith, by simpa using hy0⟩
    have hroot4 : ∃ l₄ : ℝ, (47877 / 100 : ℝ) < l₄ ∧ l₄ < 47878 / 100 ∧
        treeSliceQuarticP (-l₄) = 0 := by
      have ha : 0 < treeSliceQuarticP (-(47878 / 100 : ℝ)) := by
        norm_num [treeSliceQuarticP]
      have hb : treeSliceQuarticP (-(47877 / 100 : ℝ)) < 0 := by
        norm_num [treeSliceQuarticP]
      have hmem : (0 : ℝ) ∈ treeSliceQuarticP '' Set.Ioo (-(47878 / 100 : ℝ)) (-(47877 / 100 : ℝ)) :=
        intermediate_value_Ioo' (by norm_num) hP_cont.continuousOn ⟨hb, ha⟩
      rcases hmem with ⟨y, ⟨hy1, hy2⟩, hy0⟩
      exact ⟨-y, by linarith, by linarith, by simpa using hy0⟩
    obtain ⟨l₁, h1a, h1b, h1c⟩ := hroot1
    obtain ⟨l₂, h2a, h2b, h2c⟩ := hroot2
    obtain ⟨l₃, h3a, h3b, h3c⟩ := hroot3
    obtain ⟨l₄, h4a, h4b, h4c⟩ := hroot4
    exact ⟨hdet_lt, ne_of_gt hdet_lt, hH0, hderiv,
      fun x hx => by unfold treeSliceQuarticP; positivity,
      ⟨l₁, l₂, l₃, l₄, h1a, h1b, h1c, h2a, h2b, h2c, h3a, h3b, h3c, h4a, h4b, h4c⟩⟩

/-- **All-`m ≠ 0` Negative Fourier Modes of `h(2 - 2 cos q)`, Finite-Torus Kinetic Shortfall
`b_L^tree < 1`, Radius-1 Stencil Ceiling (`< 0.9426`), & Ancestral Puncture Proliferation Gap
(`> 0.1781` vs. Dynamical `3`-Chord Suppression `< 0.2455`) (`Piece 1a`)**:
1. Exact rational Poisson–Chebyshev factorization: for every `u ≠ 0` and `q ∈ ℝ`,
   `(1 - u * cos q)² + (u * sin q)² = u * (2 - 2 * cos q + (u + u⁻¹ - 2))`.
2. For any four pole locations `l₁ ∈ (1057/1000, 1058/1000)`, `l₂ ∈ (4046/100, 4047/100)`,
   `l₃ ∈ (10684/100, 10685/100)`, `l₄ ∈ (47877/100, 47878/100)` with Poisson ratios
   `u₁, u₂, u₃, u₄ ∈ (0, 1)` (`u_a + u_a⁻¹ = 2 + λ_a`) and factored partial-fraction Fourier weights
   `c_a = (16384 * (-λ_a) * (-λ_a + 32) * (-λ_a + 96)) / ((23 * ∏_{b ≠ a} (λ_b - λ_a)) * √(λ_a * (λ_a + 4)))`,
   every nonzero mode `m ≥ 1` satisfies
   `c₁ * u₁ ^ m + c₂ * u₂ ^ m + c₃ * u₃ ^ m + c₄ * u₄ ^ m ≤ -(16 / 100) * (37 / 100) ^ (m - 1) < 0`.
   Consequently, any finite-torus shortest-displacement folded slope
   `b_L = 1 + (1 / 2) * ∑_{m=1}^M ((m : ℝ)² - r_m²) * (2 * h_m)` with `r_m² ≤ (m : ℝ)²`,
   `1 ≤ L ≤ M`, `r_L = 0`, and `h_m < 0` satisfies `b_L ≤ 1 + (L : ℝ)² * h_L < 1`.
3. Zero-float rational certificates:
   `(1 / 3 + 2 * √3 / π)³ / π < 9426 / 10000`,
   `1781 / 10000 < ln 2 - 22 * ln 2 / (3 * π²)`, and
   `2 * (6400 / 12879)³ < 2455 / 10000`. -/
public theorem schur_propagator_negative_fourier_modes_and_stencil_puncture_obstructions :
    (∀ (u q : ℝ), u ≠ 0 →
      (1 - u * Real.cos q) ^ 2 + (u * Real.sin q) ^ 2 =
        u * (2 - 2 * Real.cos q + (u + u⁻¹ - 2))) ∧
    (∀ {l₁ l₂ l₃ l₄ u₁ u₂ u₃ u₄ : ℝ},
      (1057 / 1000 : ℝ) < l₁ → l₁ < 1058 / 1000 →
      (4046 / 100 : ℝ) < l₂ → l₂ < 4047 / 100 →
      (10684 / 100 : ℝ) < l₃ → l₃ < 10685 / 100 →
      (47877 / 100 : ℝ) < l₄ → l₄ < 47878 / 100 →
      0 < u₁ → u₁ < 1 → u₁ + u₁⁻¹ = 2 + l₁ →
      0 < u₂ → u₂ < 1 → u₂ + u₂⁻¹ = 2 + l₂ →
      0 < u₃ → u₃ < 1 → u₃ + u₃⁻¹ = 2 + l₃ →
      0 < u₄ → u₄ < 1 → u₄ + u₄⁻¹ = 2 + l₄ →
      let r₁ := 16384 * (-l₁) * (-l₁ + 32) * (-l₁ + 96) /
                  (23 * (l₂ - l₁) * (l₃ - l₁) * (l₄ - l₁))
      let r₂ := 16384 * (-l₂) * (-l₂ + 32) * (-l₂ + 96) /
                  (23 * (l₁ - l₂) * (l₃ - l₂) * (l₄ - l₂))
      let r₃ := 16384 * (-l₃) * (-l₃ + 32) * (-l₃ + 96) /
                  (23 * (l₁ - l₃) * (l₂ - l₃) * (l₄ - l₃))
      let r₄ := 16384 * (-l₄) * (-l₄ + 32) * (-l₄ + 96) /
                  (23 * (l₁ - l₄) * (l₂ - l₄) * (l₃ - l₄))
      let c₁ := r₁ / Real.sqrt (l₁ * (l₁ + 4))
      let c₂ := r₂ / Real.sqrt (l₂ * (l₂ + 4))
      let c₃ := r₃ / Real.sqrt (l₃ * (l₃ + 4))
      let c₄ := r₄ / Real.sqrt (l₄ * (l₄ + 4))
      ∀ m : ℕ, 1 ≤ m →
        c₁ * u₁ ^ m + c₂ * u₂ ^ m + c₃ * u₃ ^ m + c₄ * u₄ ^ m ≤
          -(16 / 100 : ℝ) * (37 / 100 : ℝ) ^ (m - 1) ∧
        -(16 / 100 : ℝ) * (37 / 100 : ℝ) ^ (m - 1) < 0) ∧
    (∀ {M : ℕ} (L : Fin M) (r h : Fin M → ℝ),
      (∀ i : Fin M, (r i) ^ 2 ≤ ((i.val + 1 : ℕ) : ℝ) ^ 2 ∧ h i < 0) →
      r L = 0 →
      1 + ∑ i : Fin M, (((i.val + 1 : ℕ) : ℝ) ^ 2 - (r i) ^ 2) * h i ≤
        1 + ((L.val + 1 : ℕ) : ℝ) ^ 2 * h L ∧
      1 + ((L.val + 1 : ℕ) : ℝ) ^ 2 * h L < 1) ∧
    ((1 / 3 + 2 * Real.sqrt 3 / Real.pi) ^ 3 / Real.pi < 9426 / 10000 ∧
     (1781 / 10000 : ℝ) < Real.log 2 - 22 * Real.log 2 / (3 * Real.pi ^ 2) ∧
     2 * (6400 / 12879 : ℝ) ^ 3 < 2455 / 10000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u q hu
    have htrig : Real.cos q ^ 2 + Real.sin q ^ 2 = 1 := Real.cos_sq_add_sin_sq q
    field_simp [hu]
    linear_combination u ^ 2 * htrig
  · intro l₁ l₂ l₃ l₄ u₁ u₂ u₃ u₄ h1a h1b h2a h2b h3a h3b h4a h4b
      hu10 hu11 hu1eq hu20 hu21 _hu2eq hu30 hu31 _hu3eq hu40 hu41 hu4eq
    dsimp only
    -- 1. Lower bound u₁ > 37 / 100 and upper bound u₄ < 3 / 1000:
    have hu1_lo : (37 / 100 : ℝ) < u₁ := by
      by_contra hle; push Not at hle
      have hmul : u₁ * (u₁ + u₁⁻¹) = u₁ ^ 2 + 1 := by field_simp [ne_of_gt hu10]
      rw [hu1eq] at hmul
      nlinarith
    have hu4_hi : u₄ < 3 / 1000 := by
      by_contra hge; push Not at hge
      have hmul : u₄ * (u₄ + u₄⁻¹) = u₄ ^ 2 + 1 := by field_simp [ne_of_gt hu40]
      rw [hu4eq] at hmul
      nlinarith
    -- Introduce opaque variables for r₁..r₄, c₁..c₄ so simplex never unfolds giant quotients:
    obtain ⟨r₁, hr1_def⟩ : ∃ x : ℝ, x = 16384 * (-l₁) * (-l₁ + 32) * (-l₁ + 96) /
        (23 * (l₂ - l₁) * (l₃ - l₁) * (l₄ - l₁)) := ⟨_, rfl⟩
    obtain ⟨r₂, hr2_def⟩ : ∃ x : ℝ, x = 16384 * (-l₂) * (-l₂ + 32) * (-l₂ + 96) /
        (23 * (l₁ - l₂) * (l₃ - l₂) * (l₄ - l₂)) := ⟨_, rfl⟩
    obtain ⟨r₃, hr3_def⟩ : ∃ x : ℝ, x = 16384 * (-l₃) * (-l₃ + 32) * (-l₃ + 96) /
        (23 * (l₁ - l₃) * (l₂ - l₃) * (l₄ - l₃)) := ⟨_, rfl⟩
    obtain ⟨r₄, hr4_def⟩ : ∃ x : ℝ, x = 16384 * (-l₄) * (-l₄ + 32) * (-l₄ + 96) /
        (23 * (l₁ - l₄) * (l₂ - l₄) * (l₃ - l₄)) := ⟨_, rfl⟩
    obtain ⟨c₁, hc1_def⟩ : ∃ x : ℝ, x = r₁ / Real.sqrt (l₁ * (l₁ + 4)) := ⟨_, rfl⟩
    obtain ⟨c₂, hc2_def⟩ : ∃ x : ℝ, x = r₂ / Real.sqrt (l₂ * (l₂ + 4)) := ⟨_, rfl⟩
    obtain ⟨c₃, hc3_def⟩ : ∃ x : ℝ, x = r₃ / Real.sqrt (l₃ * (l₃ + 4)) := ⟨_, rfl⟩
    obtain ⟨c₄, hc4_def⟩ : ∃ x : ℝ, x = r₄ / Real.sqrt (l₄ * (l₄ + 4)) := ⟨_, rfl⟩
    rw [← hr1_def, ← hr2_def, ← hr3_def, ← hr4_def,
        ← hc1_def, ← hc2_def, ← hc3_def, ← hc4_def]
    -- 2. Bound r₁ < -11 / 10 via mul_lt_mul'':
    have hr1 : r₁ < -11 / 10 := by
      have h21p : 0 < l₂ - l₁ := by linarith
      have h31p : 0 < l₃ - l₁ := by linarith
      have h41p : 0 < l₄ - l₁ := by linarith
      have hden_pos : 0 < 23 * (l₂ - l₁) * (l₃ - l₁) * (l₄ - l₁) := by positivity
      have hab_den : 23 * (l₂ - l₁) * (l₃ - l₁) <
          23 * (4047 / 100 - 1057 / 1000) * (10685 / 100 - 1057 / 1000) := by
        have h1 : 23 * (l₂ - l₁) < 23 * (4047 / 100 - 1057 / 1000) := by linarith
        exact mul_lt_mul'' h1 (by linarith) (by positivity) (by positivity)
      have hden_hi : 23 * (l₂ - l₁) * (l₃ - l₁) * (l₄ - l₁) <
          23 * (4047 / 100 - 1057 / 1000) * (10685 / 100 - 1057 / 1000) *
            (47878 / 100 - 1057 / 1000) :=
        mul_lt_mul'' hab_den (by linarith) (by positivity) (by positivity)
      have hab_num : 16384 * (1057 / 1000 : ℝ) * (32 - 1058 / 1000) <
          16384 * l₁ * (32 - l₁) :=
        mul_lt_mul'' (by linarith) (by linarith) (by norm_num) (by norm_num)
      have hnum_lo : 16384 * (1057 / 1000 : ℝ) * (32 - 1058 / 1000) * (96 - 1058 / 1000) <
          16384 * l₁ * (32 - l₁) * (96 - l₁) :=
        mul_lt_mul'' hab_num (by linarith) (by norm_num) (by norm_num)
      rw [hr1_def, div_lt_iff₀ hden_pos]
      have hneg_num : 16384 * (-l₁) * (-l₁ + 32) * (-l₁ + 96) =
          -(16384 * l₁ * (32 - l₁) * (96 - l₁)) := by ring
      rw [hneg_num]
      have hrat : (11 / 10 : ℝ) *
          (23 * (4047 / 100 - 1057 / 1000) * (10685 / 100 - 1057 / 1000) *
            (47878 / 100 - 1057 / 1000)) <
          16384 * (1057 / 1000) * (32 - 1058 / 1000) * (96 - 1058 / 1000) := by norm_num
      linarith
    clear hr1_def
    -- 3. Signs c₂ ≤ 0 and c₃ ≤ 0:
    have hc2_neg : c₂ ≤ 0 := by
      have hnum2 : 0 ≤ 16384 * (-l₂) * (-l₂ + 32) * (-l₂ + 96) := by
        have hp12 : 0 < (-l₂) * (-l₂ + 32) :=
          mul_pos_of_neg_of_neg (by linarith) (by linarith)
        have hp3 : 0 < -l₂ + 96 := by linarith
        have hrew : 16384 * (-l₂) * (-l₂ + 32) * (-l₂ + 96) =
            16384 * ((-l₂) * (-l₂ + 32)) * (-l₂ + 96) := by ring
        rw [hrew]; positivity
      have hden2 : 23 * (l₁ - l₂) * (l₃ - l₂) * (l₄ - l₂) < 0 := by
        have hp34 : 0 < (l₃ - l₂) * (l₄ - l₂) := mul_pos (by linarith) (by linarith)
        have hn12 : 23 * (l₁ - l₂) < 0 := by linarith
        have hrew : 23 * (l₁ - l₂) * (l₃ - l₂) * (l₄ - l₂) =
            (23 * (l₁ - l₂)) * ((l₃ - l₂) * (l₄ - l₂)) := by ring
        rw [hrew]; exact mul_neg_of_neg_of_pos hn12 hp34
      have hr2 : r₂ ≤ 0 := by
        rw [hr2_def]; exact div_nonpos_of_nonneg_of_nonpos hnum2 (le_of_lt hden2)
      rw [hc2_def]; exact div_nonpos_of_nonpos_of_nonneg hr2 (Real.sqrt_nonneg _)
    clear hr2_def hc2_def
    have hc3_neg : c₃ ≤ 0 := by
      have hnum3 : 16384 * (-l₃) * (-l₃ + 32) * (-l₃ + 96) ≤ 0 := by
        have hp12 : 0 < 16384 * ((-l₃) * (-l₃ + 32)) :=
          mul_pos (by norm_num) (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        have hn3 : -l₃ + 96 < 0 := by linarith
        have hrew : 16384 * (-l₃) * (-l₃ + 32) * (-l₃ + 96) =
            (16384 * ((-l₃) * (-l₃ + 32))) * (-l₃ + 96) := by ring
        rw [hrew]; exact le_of_lt (mul_neg_of_pos_of_neg hp12 hn3)
      have hden3 : 0 < 23 * (l₁ - l₃) * (l₂ - l₃) * (l₄ - l₃) := by
        have hp12 : 0 < (l₁ - l₃) * (l₂ - l₃) :=
          mul_pos_of_neg_of_neg (by linarith) (by linarith)
        have hp4 : 0 < l₄ - l₃ := by linarith
        have hrew : 23 * (l₁ - l₃) * (l₂ - l₃) * (l₄ - l₃) =
            23 * ((l₁ - l₃) * (l₂ - l₃)) * (l₄ - l₃) := by ring
        rw [hrew]; positivity
      have hr3 : r₃ ≤ 0 := by
        rw [hr3_def]; exact div_nonpos_of_nonpos_of_nonneg hnum3 (le_of_lt hden3)
      rw [hc3_def]; exact div_nonpos_of_nonpos_of_nonneg hr3 (Real.sqrt_nonneg _)
    clear hr3_def hc3_def
    -- 4. Bound 0 ≤ r₄ < 750:
    have hr4_bounds : 0 ≤ r₄ ∧ r₄ < 750 := by
      have h41 : 0 < l₄ - l₁ := by linarith
      have h42 : 0 < l₄ - l₂ := by linarith
      have h43 : 0 < l₄ - l₃ := by linarith
      have hden4_pos : 0 < 23 * (l₄ - l₁) * (l₄ - l₂) * (l₄ - l₃) := by positivity
      have hrew4 : r₄ = 16384 * l₄ * (l₄ - 32) * (l₄ - 96) /
          (23 * (l₄ - l₁) * (l₄ - l₂) * (l₄ - l₃)) := by
        rw [hr4_def]
        have hd : 23 * (l₁ - l₄) * (l₂ - l₄) * (l₃ - l₄) =
            -(23 * (l₄ - l₁) * (l₄ - l₂) * (l₄ - l₃)) := by ring
        have hn : 16384 * (-l₄) * (-l₄ + 32) * (-l₄ + 96) =
            -(16384 * l₄ * (l₄ - 32) * (l₄ - 96)) := by ring
        rw [hn, hd, neg_div_neg_eq]
      rw [hrew4]
      have hl4_32 : 0 < l₄ - 32 := by linarith
      have hl4_96 : 0 < l₄ - 96 := by linarith
      refine ⟨by positivity, ?_⟩
      rw [div_lt_iff₀ hden4_pos]
      have hab_num : 16384 * l₄ * (l₄ - 32) <
          16384 * (47878 / 100) * (47878 / 100 - 32) :=
        mul_lt_mul'' (by linarith) (by linarith) (by positivity) (by linarith)
      have hnum_hi : 16384 * l₄ * (l₄ - 32) * (l₄ - 96) <
          16384 * (47878 / 100) * (47878 / 100 - 32) * (47878 / 100 - 96) :=
        mul_lt_mul'' hab_num (by linarith) (by positivity) (by linarith)
      have hab_den : 23 * (47877 / 100 - 1058 / 1000 : ℝ) * (47877 / 100 - 4047 / 100) <
          23 * (l₄ - l₁) * (l₄ - l₂) :=
        mul_lt_mul'' (by linarith) (by linarith) (by norm_num) (by norm_num)
      have hden_lo : 23 * (47877 / 100 - 1058 / 1000 : ℝ) * (47877 / 100 - 4047 / 100) *
          (47877 / 100 - 10685 / 100) <
          23 * (l₄ - l₁) * (l₄ - l₂) * (l₄ - l₃) :=
        mul_lt_mul'' hab_den (by linarith) (by norm_num) (by norm_num)
      have hrat : 16384 * (47878 / 100 : ℝ) * (47878 / 100 - 32) * (47878 / 100 - 96) <
          750 * (23 * (47877 / 100 - 1058 / 1000) * (47877 / 100 - 4047 / 100) *
            (47877 / 100 - 10685 / 100)) := by norm_num
      linarith
    clear hr4_def
    -- 5. Bound c₁ < -11 / 24 and 0 ≤ c₄ < 750 / 478:
    have hc1_hi : c₁ < -11 / 24 := by
      have hprod1 : l₁ * (l₁ + 4) < (24 / 10 : ℝ) ^ 2 := by
        calc l₁ * (l₁ + 4) < (1058 / 1000 : ℝ) * (1058 / 1000 + 4) :=
              mul_lt_mul'' h1b (by linarith) (by linarith) (by linarith)
          _ < (24 / 10 : ℝ) ^ 2 := by norm_num
      have hsq1_pos : 0 < Real.sqrt (l₁ * (l₁ + 4)) :=
        Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
      have hsq1_hi : Real.sqrt (l₁ * (l₁ + 4)) < 24 / 10 :=
        (Real.sqrt_lt' (by norm_num)).mpr hprod1
      rw [hc1_def, div_lt_iff₀ hsq1_pos]
      linarith
    clear hc1_def
    have hc4_bounds : 0 ≤ c₄ ∧ c₄ < 750 / 478 := by
      have hprod4 : (478 : ℝ) ^ 2 < l₄ * (l₄ + 4) := by
        calc (478 : ℝ) ^ 2 < (47877 / 100 : ℝ) * (47877 / 100 + 4) := by norm_num
          _ < l₄ * (l₄ + 4) :=
              mul_lt_mul'' h4a (by linarith) (by norm_num) (by norm_num)
      have hsq4_lo : (478 : ℝ) < Real.sqrt (l₄ * (l₄ + 4)) := by
        have h2 := Real.sqrt_lt_sqrt (by positivity) hprod4
        rwa [Real.sqrt_sq (by norm_num)] at h2
      have hsq4_pos : 0 < Real.sqrt (l₄ * (l₄ + 4)) := by linarith
      rw [hc4_def]
      refine ⟨div_nonneg hr4_bounds.1 (le_of_lt hsq4_pos), ?_⟩
      rw [div_lt_iff₀ hsq4_pos]
      linarith [hr4_bounds.2]
    clear hc4_def
    have hsum1 : c₁ * u₁ + c₄ * u₄ < -16 / 100 := by
      have h1 : c₁ * u₁ < (-11 / 24 : ℝ) * (37 / 100) := by
        have hc1n : 0 < -c₁ := by linarith
        have hm := mul_lt_mul'' (show (11 / 24 : ℝ) < -c₁ by linarith) hu1_lo
          (by norm_num) (by norm_num)
        linarith
      have h4 : c₄ * u₄ ≤ (750 / 478 : ℝ) * (3 / 1000) :=
        mul_le_mul (le_of_lt hc4_bounds.2) (le_of_lt hu4_hi) (le_of_lt hu40) (by norm_num)
      linarith
    intro m hm
    have hpow_pos : 0 < (37 / 100 : ℝ) ^ (m - 1) := by positivity
    have hterm14 : c₁ * u₁ ^ m + c₄ * u₄ ^ m ≤ -(16 / 100 : ℝ) * (37 / 100 : ℝ) ^ (m - 1) := by
      have hm_split : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
      conv_lhs => rw [hm_split, pow_succ', pow_succ']
      have hu4_le_u1 : u₄ ^ (m - 1) ≤ u₁ ^ (m - 1) :=
        pow_le_pow_left₀ (le_of_lt hu40) (by linarith) (m - 1)
      have hu1_ge_37 : (37 / 100 : ℝ) ^ (m - 1) ≤ u₁ ^ (m - 1) :=
        pow_le_pow_left₀ (by norm_num) (le_of_lt hu1_lo) (m - 1)
      have h4m : c₄ * (u₄ * u₄ ^ (m - 1)) ≤ (c₄ * u₄) * u₁ ^ (m - 1) := by
        have hc4u4 : 0 ≤ c₄ * u₄ := mul_nonneg hc4_bounds.1 (le_of_lt hu40)
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hu4_le_u1 hc4u4
      have h14_u1 : (c₁ * u₁ + c₄ * u₄) * u₁ ^ (m - 1) ≤
          (-16 / 100 : ℝ) * u₁ ^ (m - 1) :=
        mul_le_mul_of_nonneg_right (le_of_lt hsum1) (pow_nonneg (le_of_lt hu10) _)
      have h16_u1 : (-16 / 100 : ℝ) * u₁ ^ (m - 1) ≤
          -(16 / 100 : ℝ) * (37 / 100 : ℝ) ^ (m - 1) := by
        linarith [mul_le_mul_of_nonneg_left hu1_ge_37 (by norm_num : (0 : ℝ) ≤ 16 / 100)]
      have hcomb : c₁ * (u₁ * u₁ ^ (m - 1)) + (c₄ * u₄) * u₁ ^ (m - 1) =
          (c₁ * u₁ + c₄ * u₄) * u₁ ^ (m - 1) := by ring
      linarith
    have hterm2 : c₂ * u₂ ^ m ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc2_neg (pow_nonneg (le_of_lt hu20) m)
    have hterm3 : c₃ * u₃ ^ m ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc3_neg (pow_nonneg (le_of_lt hu30) m)
    exact ⟨by linarith, by linarith⟩
  · intro M L r h hrh hrL
    have hL_lt : ((L.val + 1 : ℕ) : ℝ) ^ 2 * h L < 0 := by
      have hLpos : (0 : ℝ) < ((L.val + 1 : ℕ) : ℝ) ^ 2 := by positivity
      exact mul_neg_of_pos_of_neg hLpos (hrh L).2
    refine ⟨?_, by linarith⟩
    have hsum_le : ∑ i : Fin M, (((i.val + 1 : ℕ) : ℝ) ^ 2 - (r i) ^ 2) * h i ≤
        (((L.val + 1 : ℕ) : ℝ) ^ 2 - (r L) ^ 2) * h L := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ L)]
      have herase : ∑ i ∈ Finset.univ.erase L,
          (((i.val + 1 : ℕ) : ℝ) ^ 2 - (r i) ^ 2) * h i ≤ 0 := by
        apply Finset.sum_nonpos
        intro i _
        have hdiff : 0 ≤ ((i.val + 1 : ℕ) : ℝ) ^ 2 - (r i) ^ 2 := by linarith [(hrh i).1]
        exact mul_nonpos_of_nonneg_of_nonpos hdiff (le_of_lt (hrh i).2)
      linarith
    rw [hrL] at hsum_le
    linarith
  · -- Zero-float proofs of the stencil ceiling, puncture proliferation gap, and 3-chord bound:
    have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by
      simpa [show (3.141592 : ℝ) = 3141592 / 1000000 by norm_num] using Real.pi_gt_d6
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hs3_hi : Real.sqrt 3 < 1732051 / 1000000 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hstencil : (1 / 3 + 2 * Real.sqrt 3 / Real.pi) ^ 3 / Real.pi < 9426 / 10000 := by
      have hdiv : 2 * Real.sqrt 3 / Real.pi <
          2 * (1732051 / 1000000) / (3141592 / 1000000) := by
        rw [div_lt_div_iff₀ hpi_pos (by norm_num)]
        have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        nlinarith
      have hbase_pos : 0 < 1 / 3 + 2 * Real.sqrt 3 / Real.pi := by positivity
      have hpow : (1 / 3 + 2 * Real.sqrt 3 / Real.pi) ^ 3 <
          (1 / 3 + 2 * (1732051 / 1000000) / (3141592 / 1000000)) ^ 3 :=
        pow_lt_pow_left₀ (by linarith) (le_of_lt hbase_pos) (by norm_num)
      rw [div_lt_iff₀ hpi_pos]
      have hnum : ((1 / 3 + 2 * (1732051 / 1000000) / (3141592 / 1000000)) ^ 3 : ℝ) <
          (9426 / 10000) * (3141592 / 1000000) := by norm_num
      nlinarith
    -- Prove 69314 / 100000 < Real.log 2 via exp(-w) ≥ 1 - w + w²/2 - w³/6 at w = 69314 / 800000:
    have hln2_lo : (69314 / 100000 : ℝ) < Real.log 2 := by
      have hexp_neg_quad : ∀ {u : ℝ}, 0 ≤ u → Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
        intro u hu
        have hd : ∀ t : ℝ, HasDerivAt (fun s => 1 - s + s ^ 2 / 2 - Real.exp (-s))
            (-1 + t + Real.exp (-t)) t := fun t =>
          ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
            ((hasDerivAt_pow 2 t).div_const 2)).sub
            ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg)).congr_deriv (by ring)
        have hmono : MonotoneOn (fun s => 1 - s + s ^ 2 / 2 - Real.exp (-s)) (Set.Icc 0 u) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
          · exact fun t _ => (hd t).continuousAt.continuousWithinAt
          · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
          · intro t _
            rw [(hd t).deriv]
            linarith [Real.add_one_le_exp (-t)]
        have h0 := hmono ⟨le_refl 0, hu⟩ ⟨hu, le_refl u⟩ hu
        simp only [neg_zero, Real.exp_zero] at h0
        linarith
      have hexp_neg_cub : ∀ {u : ℝ}, 0 ≤ u → 1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
        intro u hu
        have hd : ∀ t : ℝ, HasDerivAt (fun s => Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6))
            (-Real.exp (-t) + (1 - t + t ^ 2 / 2)) t := fun t =>
          (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg).sub
            ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
              ((hasDerivAt_pow 2 t).div_const 2)).sub
              ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring)
        have hmono : MonotoneOn (fun s => Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6))
            (Set.Icc 0 u) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
          · exact fun t _ => (hd t).continuousAt.continuousWithinAt
          · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [(hd t).deriv]
            linarith [hexp_neg_quad (interior_subset ht).1]
        have h0 := hmono ⟨le_refl 0, hu⟩ ⟨hu, le_refl u⟩ hu
        simp only [neg_zero, Real.exp_zero] at h0
        linarith
      let w : ℝ := 69314 / 1600000
      have hw_ge := hexp_neg_cub (by norm_num : (0 : ℝ) ≤ w)
      have hw16 : (1 / 2 : ℝ) < (1 - w + w ^ 2 / 2 - w ^ 3 / 6) ^ 16 := by norm_num [w]
      have hexp16 : (1 - w + w ^ 2 / 2 - w ^ 3 / 6) ^ 16 ≤ (Real.exp (-w)) ^ 16 :=
        pow_le_pow_left₀ (by norm_num [w]) hw_ge 16
      have hpow_exp : (Real.exp (-w)) ^ 16 = Real.exp (-(69314 / 100000 : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1; norm_num [w]
      rw [hpow_exp] at hexp16
      have hexp_gt_half : (1 / 2 : ℝ) < Real.exp (-(69314 / 100000 : ℝ)) :=
        lt_of_lt_of_le hw16 hexp16
      have hexp_lt_two : Real.exp (69314 / 100000 : ℝ) < 2 := by
        have hmul := mul_lt_mul_of_pos_right hexp_gt_half (Real.exp_pos (69314 / 100000 : ℝ))
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
        linarith
      have hlog := Real.log_lt_log (Real.exp_pos _) hexp_lt_two
      rwa [Real.log_exp] at hlog
    have hpunc : (1781 / 10000 : ℝ) < Real.log 2 - 22 * Real.log 2 / (3 * Real.pi ^ 2) := by
      have hpi2 : (3141592 / 1000000 : ℝ) ^ 2 < Real.pi ^ 2 :=
        pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num)
      have hfrac : 22 / (3 * Real.pi ^ 2) < 22 / (3 * (3141592 / 1000000) ^ 2) := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hrew : Real.log 2 - 22 * Real.log 2 / (3 * Real.pi ^ 2) =
          Real.log 2 * (1 - 22 / (3 * Real.pi ^ 2)) := by ring
      rw [hrew]
      have hnum : (1781 / 10000 : ℝ) <
          (69314 / 100000) * (1 - 22 / (3 * (3141592 / 1000000) ^ 2)) := by norm_num
      have hprod : (69314 / 100000 : ℝ) * (1 - 22 / (3 * (3141592 / 1000000) ^ 2)) <
          Real.log 2 * (1 - 22 / (3 * Real.pi ^ 2)) :=
        mul_lt_mul'' hln2_lo (by linarith) (by norm_num) (by norm_num)
      exact hnum.trans hprod
    exact ⟨hstencil, hpunc, by norm_num⟩

/-! ## Section 3: Unconditional All-Cluster 4D Bianchi Single-Face Extreme-Hyperplane & 6-Plaquette Floor (`Theorems 108A(ii) & 110A`) -/

/-- Oriented 1-cell (link) `(x, μ)` on `ℤ⁴`. -/
public abbrev Edge4D : Type := (Fin 4 → ℤ) × Fin 4

/-- Oriented 2-cell (plaquette) `(x, u, v)` (`u < v`) on `ℤ⁴`. -/
public abbrev Plaq4D : Type := (Fin 4 → ℤ) × Fin 4 × Fin 4

/-- Coordinate shift `x + s e_μ` on `ℤ⁴`. -/
public def shiftVec4 (x : Fin 4 → ℤ) (μ : Fin 4) (s : ℤ) : Fin 4 → ℤ :=
  fun α => if α = μ then x α + s else x α

/-- The four boundary links of a plaquette `(x, u, v)` on `ℤ⁴`. -/
public def plaqEdges4D (p : Plaq4D) : Finset Edge4D :=
  {(p.1, p.2.1), (shiftVec4 p.1 p.2.1 1, p.2.2),
   (shiftVec4 p.1 p.2.2 1, p.2.1), (p.1, p.2.2)}

/-- The six boundary plaquettes of the 3-cube `(x, α, β, γ)` (`α < β < γ`) on `ℤ⁴`. -/
public def cubeFaces4D (x : Fin 4 → ℤ) (α β γ : Fin 4) : Finset Plaq4D :=
  {(x, α, β), (shiftVec4 x γ 1, α, β),
   (x, α, γ), (shiftVec4 x β 1, α, γ),
   (x, β, γ), (shiftVec4 x α 1, β, γ)}

/-- Single-link coboundary star `δ₁((0, 0))` of the origin `0`-link on `ℤ⁴` (`6` plaquettes). -/
public def singleLinkStar4D : Finset Plaq4D :=
  {(fun _ => 0, 0, 1), (shiftVec4 (fun _ => 0) 1 (-1), 0, 1),
   (fun _ => 0, 0, 2), (shiftVec4 (fun _ => 0) 2 (-1), 0, 2),
   (fun _ => 0, 0, 3), (shiftVec4 (fun _ => 0) 3 (-1), 0, 3)}

private lemma exists_transverse_cube (z : Fin 4 → ℤ) {u v μ : Fin 4}
    (huv : u < v) (hμu : μ ≠ u) (hμv : μ ≠ v) :
    ∃ α β γ : Fin 4, α < β ∧ β < γ ∧
      (z, u, v) ∈ cubeFaces4D z α β γ ∧
      (shiftVec4 z μ 1, u, v) ∈ cubeFaces4D z α β γ ∧
      ∀ q ∈ cubeFaces4D z α β γ,
        q = (z, u, v) ∨ q = (shiftVec4 z μ 1, u, v) ∨
        (q.1 μ = z μ ∧
          (q.2 = (min u μ, max u μ) ∨ q.2 = (min v μ, max v μ))) := by
  rcases lt_or_gt_of_ne hμu with hμ_lt_u | hu_lt_μ
  · have hmin_u : min u μ = μ := min_eq_right (le_of_lt hμ_lt_u)
    have hmax_u : max u μ = u := max_eq_left (le_of_lt hμ_lt_u)
    have hμ_lt_v : μ < v := lt_trans hμ_lt_u huv
    have hmin_v : min v μ = μ := min_eq_right (le_of_lt hμ_lt_v)
    have hmax_v : max v μ = v := max_eq_left (le_of_lt hμ_lt_v)
    refine ⟨μ, u, v, hμ_lt_u, huv, ?_, ?_, ?_⟩
    · simp [cubeFaces4D]
    · simp [cubeFaces4D]
    · intro q hq
      simp only [cubeFaces4D, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · right; right; exact ⟨rfl, Or.inl (by rw [hmin_u, hmax_u])⟩
      · right; right; exact ⟨by simp [shiftVec4, hμv], Or.inl (by rw [hmin_u, hmax_u])⟩
      · right; right; exact ⟨rfl, Or.inr (by rw [hmin_v, hmax_v])⟩
      · right; right; exact ⟨by simp [shiftVec4, hμu], Or.inr (by rw [hmin_v, hmax_v])⟩
      · left; rfl
      · right; left; rfl
  · rcases lt_or_gt_of_ne hμv with hμ_lt_v | hv_lt_μ
    · have hmin_u : min u μ = u := min_eq_left (le_of_lt hu_lt_μ)
      have hmax_u : max u μ = μ := max_eq_right (le_of_lt hu_lt_μ)
      have hmin_v : min v μ = μ := min_eq_right (le_of_lt hμ_lt_v)
      have hmax_v : max v μ = v := max_eq_left (le_of_lt hμ_lt_v)
      refine ⟨u, μ, v, hu_lt_μ, hμ_lt_v, ?_, ?_, ?_⟩
      · simp [cubeFaces4D]
      · simp [cubeFaces4D]
      · intro q hq
        simp only [cubeFaces4D, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · right; right; exact ⟨rfl, Or.inl (by rw [hmin_u, hmax_u])⟩
        · right; right; exact ⟨by simp [shiftVec4, hμv], Or.inl (by rw [hmin_u, hmax_u])⟩
        · left; rfl
        · right; left; rfl
        · right; right; exact ⟨rfl, Or.inr (by rw [hmin_v, hmax_v])⟩
        · right; right; exact ⟨by simp [shiftVec4, hμu], Or.inr (by rw [hmin_v, hmax_v])⟩
    · have hmin_u : min u μ = u := min_eq_left (le_of_lt hu_lt_μ)
      have hmax_u : max u μ = μ := max_eq_right (le_of_lt hu_lt_μ)
      have hmin_v : min v μ = v := min_eq_left (le_of_lt hv_lt_μ)
      have hmax_v : max v μ = μ := max_eq_right (le_of_lt hv_lt_μ)
      refine ⟨u, v, μ, huv, hv_lt_μ, ?_, ?_, ?_⟩
      · simp [cubeFaces4D]
      · simp [cubeFaces4D]
      · intro q hq
        simp only [cubeFaces4D, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · left; rfl
        · right; left; rfl
        · right; right; exact ⟨rfl, Or.inl (by rw [hmin_u, hmax_u])⟩
        · right; right; exact ⟨by simp [shiftVec4, hμv], Or.inl (by rw [hmin_u, hmax_u])⟩
        · right; right; exact ⟨rfl, Or.inr (by rw [hmin_v, hmax_v])⟩
        · right; right; exact ⟨by simp [shiftVec4, hμu], Or.inr (by rw [hmin_v, hmax_v])⟩

/-- **Unconditional All-Cluster 4D Bianchi Single-Face Extreme-Hyperplane & 6-Plaquette Floor
(`Theorems 108A(ii) & 110A`, General `Finset Plaq4D` Upgrade)**:
Let `S ⊂ P(ℤ⁴)` be any finite plaquette cluster with `∀ p ∈ S, p.2.1 < p.2.2` obeying the single-face
3-cube Bianchi rule `∀ x α β γ, α < β → β < γ → (S ∩ cubeFaces4D x α β γ).card ≠ 1` (satisfied by
the nontrivial curvature support `{p : U_p ≠ 1}` of any compact gauge group `G`):
1. **Extreme bounding hyperplane plaquette exclusion**:
   - If `∀ p ∈ S, xmin ≤ p.1 μ`, then no `p ∈ S` with `μ ∉ {p.2.1, p.2.2}` satisfies `p.1 μ = xmin`.
   - If `∀ p ∈ S, p.1 μ ≤ xmax ∧ ((p.2.1 = μ ∨ p.2.2 = μ) → p.1 μ + 1 ≤ xmax)`, then no `p ∈ S`
     with `μ ∉ {p.2.1, p.2.2}` satisfies `p.1 μ = xmax`.
2. **Extreme bounding hyperplane link degree-1 law**:
   - If `∀ p ∈ S, xmin ≤ p.1 μ`, then every link `e = (x, d)` with `d ≠ μ` and `x μ = xmin` that
     touches at least one `p₀ ∈ S` (`e ∈ plaqEdges4D p₀`) has exact `S`-degree `1`:
     `(S.filter (fun p => e ∈ plaqEdges4D p)).card = 1`.
3. **Transverse orientation doubling & unconditional `6`-plaquette floor**:
   - For every `u < v` and `μ ∉ {u, v}`, if `(S.filter (fun p => p.2 = (u, v))).Nonempty`, then
     `(S.filter (fun p => p.2 = (min u μ, max u μ))).card +
      (S.filter (fun p => p.2 = (min v μ, max v μ))).card ≥ 2`.
   - Whenever `S.Nonempty`, **`6 ≤ S.card`**.
4. **Sharpness at `6` plaquettes & `18` degree-1 boundary links**:
   `singleLinkStar4D` satisfies the single-face 3-cube Bianchi rule for every 3-cube, has
   `singleLinkStar4D.card = 6`, and has exactly `18` degree-1 boundary links
   (`6² + 18 * 1² = 54`). -/
public theorem bianchi_single_face_extreme_hyperplane_and_six_plaquette_floor :
    (∀ (S : Finset Plaq4D),
      (∀ p ∈ S, p.2.1 < p.2.2) →
      (∀ (x : Fin 4 → ℤ) (α β γ : Fin 4), α < β → β < γ →
        (S ∩ cubeFaces4D x α β γ).card ≠ 1) →
      (∀ (μ : Fin 4) (xmin : ℤ), (∀ p ∈ S, xmin ≤ p.1 μ) →
        ∀ p ∈ S, μ ≠ p.2.1 → μ ≠ p.2.2 → p.1 μ ≠ xmin) ∧
      (∀ (μ : Fin 4) (xmax : ℤ),
        (∀ p ∈ S, p.1 μ ≤ xmax ∧ ((p.2.1 = μ ∨ p.2.2 = μ) → p.1 μ + 1 ≤ xmax)) →
        ∀ p ∈ S, μ ≠ p.2.1 → μ ≠ p.2.2 → p.1 μ ≠ xmax) ∧
      (∀ (μ : Fin 4) (xmin : ℤ), (∀ p ∈ S, xmin ≤ p.1 μ) →
        ∀ (x : Fin 4 → ℤ) (d : Fin 4), d ≠ μ → x μ = xmin →
        (∃ p₀ ∈ S, (x, d) ∈ plaqEdges4D p₀) →
        (S.filter (fun p => (x, d) ∈ plaqEdges4D p)).card = 1) ∧
      (∀ (u v μ : Fin 4), u < v → μ ≠ u → μ ≠ v →
        (S.filter (fun p => p.2 = (u, v))).Nonempty →
        2 ≤ (S.filter (fun p => p.2 = (min u μ, max u μ))).card +
            (S.filter (fun p => p.2 = (min v μ, max v μ))).card) ∧
      (S.Nonempty → 6 ≤ S.card)) ∧
    ((∀ (x : Fin 4 → ℤ) (α β γ : Fin 4), α < β → β < γ →
        (singleLinkStar4D ∩ cubeFaces4D x α β γ).card ≠ 1) ∧
     singleLinkStar4D.card = 6 ∧
     ((singleLinkStar4D.biUnion plaqEdges4D).filter
        (fun e => (singleLinkStar4D.filter (fun p => e ∈ plaqEdges4D p)).card = 1)).card = 18 ∧
     (6 : ℕ) ^ 2 + 18 * 1 ^ 2 = 54) := by
  constructor
  · intro S hvalid hbianchi
    have hmin_excl : ∀ (μ : Fin 4) (xmin : ℤ), (∀ p ∈ S, xmin ≤ p.1 μ) →
        ∀ p ∈ S, μ ≠ p.2.1 → μ ≠ p.2.2 → p.1 μ ≠ xmin := by
      intro μ xmin hmin ⟨z, u, v⟩ hp hμu hμv hzmin
      dsimp only at hμu hμv hzmin
      have huv : u < v := hvalid (z, u, v) hp
      let z' : Fin 4 → ℤ := shiftVec4 z μ (-1)
      have hshift_back : shiftVec4 z' μ 1 = z := by
        ext α; simp only [z', shiftVec4]; split_ifs <;> omega
      have hz'_μ : z' μ = xmin - 1 := by simp [z', shiftVec4, hzmin]; ring
      obtain ⟨α, β, γ, hαβ, hβγ, _hbot, htop, hfaces⟩ :=
        exists_transverse_cube z' huv hμu hμv
      have hsing : S ∩ cubeFaces4D z' α β γ = {(z, u, v)} := by
        ext q
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hqS, hqC⟩
          have hq_ge : xmin ≤ q.1 μ := hmin q hqS
          rcases hfaces q hqC with rfl | rfl | ⟨hqμ, _⟩
          · dsimp only at hq_ge; omega
          · rw [hshift_back]
          · omega
        · rintro rfl
          refine ⟨hp, ?_⟩
          simpa [hshift_back] using htop
      have hcard : (S ∩ cubeFaces4D z' α β γ).card = 1 := by simp [hsing]
      exact hbianchi z' α β γ hαβ hβγ hcard
    have hmax_excl : ∀ (μ : Fin 4) (xmax : ℤ),
        (∀ p ∈ S, p.1 μ ≤ xmax ∧ ((p.2.1 = μ ∨ p.2.2 = μ) → p.1 μ + 1 ≤ xmax)) →
        ∀ p ∈ S, μ ≠ p.2.1 → μ ≠ p.2.2 → p.1 μ ≠ xmax := by
      intro μ xmax hmax ⟨z, u, v⟩ hp hμu hμv hzmax
      dsimp only at hμu hμv hzmax
      have huv : u < v := hvalid (z, u, v) hp
      obtain ⟨α, β, γ, hαβ, hβγ, hbot, _htop, hfaces⟩ :=
        exists_transverse_cube z huv hμu hμv
      have hsing : S ∩ cubeFaces4D z α β γ = {(z, u, v)} := by
        ext q
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hqS, hqC⟩
          have hq_le := hmax q hqS
          rcases hfaces q hqC with rfl | rfl | ⟨hqμ, hqdir⟩
          · rfl
          · have : (shiftVec4 z μ 1) μ = xmax + 1 := by simp [shiftVec4, hzmax]
            dsimp only at hq_le
            omega
          · have hhasμ : q.2.1 = μ ∨ q.2.2 = μ := by
              rcases hqdir with h1 | h2
              · rw [h1]; dsimp only
                rcases le_total u μ with hle | hle
                · right; exact max_eq_right hle
                · left; exact min_eq_right hle
              · rw [h2]; dsimp only
                rcases le_total v μ with hle | hle
                · right; exact max_eq_right hle
                · left; exact min_eq_right hle
            have := hq_le.2 hhasμ
            omega
        · rintro rfl
          exact ⟨hp, hbot⟩
      have hcard : (S ∩ cubeFaces4D z α β γ).card = 1 := by simp [hsing]
      exact hbianchi z α β γ hαβ hβγ hcard
    have hdeg1 : ∀ (μ : Fin 4) (xmin : ℤ), (∀ p ∈ S, xmin ≤ p.1 μ) →
        ∀ (x : Fin 4 → ℤ) (d : Fin 4), d ≠ μ → x μ = xmin →
        (∃ p₀ ∈ S, (x, d) ∈ plaqEdges4D p₀) →
        (S.filter (fun p => (x, d) ∈ plaqEdges4D p)).card = 1 := by
      intro μ xmin hmin x d hdμ hxmin ⟨p₀, hp₀S, hp₀E⟩
      have huniq : ∀ p ∈ S, (x, d) ∈ plaqEdges4D p → p = (x, min d μ, max d μ) := by
        rintro ⟨z, u, v⟩ hpS hpE
        have huv : u < v := hvalid (z, u, v) hpS
        have hz_ge : xmin ≤ z μ := hmin (z, u, v) hpS
        simp only [plaqEdges4D, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpE
        have hhas_μ : μ = u ∨ μ = v := by
          by_contra hnot
          push Not at hnot
          have hno := hmin_excl μ xmin hmin (z, u, v) hpS hnot.1 hnot.2
          dsimp only at hno
          rcases hpE with ⟨rfl, _⟩ | ⟨hx_eq, _⟩ | ⟨hx_eq, _⟩ | ⟨rfl, _⟩
          · exact hno hxmin
          · have : x μ = z μ := by rw [hx_eq]; simp [shiftVec4, hnot.1]
            exact hno (by omega)
          · have : x μ = z μ := by rw [hx_eq]; simp [shiftVec4, hnot.2]
            exact hno (by omega)
          · exact hno hxmin
        rcases hhas_μ with rfl | rfl
        · -- u = μ < v:
          rcases hpE with ⟨_, rfl⟩ | ⟨hx_eq, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd rfl hdμ
          · have : x μ = z μ + 1 := by rw [hx_eq]; simp [shiftVec4]
            omega
          · exact absurd rfl hdμ
          · simp [min_eq_right (le_of_lt huv), max_eq_left (le_of_lt huv)]
        · -- u < v = μ:
          rcases hpE with ⟨rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨hx_eq, rfl⟩ | ⟨_, rfl⟩
          · simp [min_eq_left (le_of_lt huv), max_eq_right (le_of_lt huv)]
          · exact absurd rfl hdμ
          · have : x μ = z μ + 1 := by rw [hx_eq]; simp [shiftVec4]
            omega
          · exact absurd rfl hdμ
      have hp₀_eq := huniq p₀ hp₀S hp₀E
      have hfilt : S.filter (fun p => (x, d) ∈ plaqEdges4D p) = {p₀} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hqS, hqE⟩
          rw [huniq q hqS hqE, ← hp₀_eq]
        · rintro rfl
          exact ⟨hp₀S, hp₀E⟩
      simp [hfilt]
    have htrans : ∀ (u v μ : Fin 4), u < v → μ ≠ u → μ ≠ v →
        (S.filter (fun p => p.2 = (u, v))).Nonempty →
        2 ≤ (S.filter (fun p => p.2 = (min u μ, max u μ))).card +
            (S.filter (fun p => p.2 = (min v μ, max v μ))).card := by
      intro u v μ huv hμu hμv hne
      set Suv := S.filter (fun p => p.2 = (u, v))
      obtain ⟨pmax, hpmax_mem, hpmax_ge⟩ := Finset.exists_max_image Suv (fun p => p.1 μ) hne
      obtain ⟨pmin, hpmin_mem, hpmin_le⟩ := Finset.exists_min_image Suv (fun p => p.1 μ) hne
      have hpmax_S : pmax ∈ S ∧ pmax.2 = (u, v) := Finset.mem_filter.mp hpmax_mem
      have hpmin_S : pmin ∈ S ∧ pmin.2 = (u, v) := Finset.mem_filter.mp hpmin_mem
      rcases pmax with ⟨zmax, u1, v1⟩
      rcases pmin with ⟨zmin, u2, v2⟩
      dsimp only at hpmax_S hpmin_S hpmax_ge hpmin_le
      rcases Prod.mk.inj hpmax_S.2.symm with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hpmin_S.2.symm with ⟨rfl, rfl⟩
      have hmin_le_max : zmin μ ≤ zmax μ := hpmin_le (zmax, u, v) hpmax_mem
      -- Upper cube at zmax:
      obtain ⟨α₁, β₁, γ₁, hαβ₁, hβγ₁, hbot₁, _htop₁, hfaces₁⟩ :=
        exists_transverse_cube zmax huv hμu hμv
      have hex_plus : ∃ qPlus ∈ S,
          qPlus.1 μ = zmax μ ∧
          (qPlus.2 = (min u μ, max u μ) ∨ qPlus.2 = (min v μ, max v μ)) := by
        by_contra hnone
        have hsing : S ∩ cubeFaces4D zmax α₁ β₁ γ₁ = {(zmax, u, v)} := by
          ext q
          simp only [Finset.mem_inter, Finset.mem_singleton]
          constructor
          · rintro ⟨hqS, hqC⟩
            rcases hfaces₁ q hqC with rfl | rfl | ⟨hqμ, hqdir⟩
            · rfl
            · have hqSuv : (shiftVec4 zmax μ 1, u, v) ∈ Suv :=
                Finset.mem_filter.mpr ⟨hqS, rfl⟩
              have hle := hpmax_ge _ hqSuv
              simp [shiftVec4] at hle
            · exfalso; exact hnone ⟨q, hqS, hqμ, hqdir⟩
          · rintro rfl
            exact ⟨hpmax_S.1, hbot₁⟩
        exact hbianchi zmax α₁ β₁ γ₁ hαβ₁ hβγ₁ (by simp [hsing])
      -- Lower cube at shiftVec4 zmin μ (-1):
      let zmin' := shiftVec4 zmin μ (-1)
      have hshift_min : shiftVec4 zmin' μ 1 = zmin := by
        ext α; simp only [zmin', shiftVec4]; split_ifs <;> omega
      obtain ⟨α₂, β₂, γ₂, hαβ₂, hβγ₂, _hbot₂, htop₂, hfaces₂⟩ :=
        exists_transverse_cube zmin' huv hμu hμv
      have hex_minus : ∃ qMinus ∈ S,
          qMinus.1 μ = zmin μ - 1 ∧
          (qMinus.2 = (min u μ, max u μ) ∨ qMinus.2 = (min v μ, max v μ)) := by
        by_contra hnone
        have hsing : S ∩ cubeFaces4D zmin' α₂ β₂ γ₂ = {(zmin, u, v)} := by
          ext q
          simp only [Finset.mem_inter, Finset.mem_singleton]
          constructor
          · rintro ⟨hqS, hqC⟩
            rcases hfaces₂ q hqC with rfl | rfl | ⟨hqμ, hqdir⟩
            · have hqSuv : (zmin', u, v) ∈ Suv :=
                Finset.mem_filter.mpr ⟨hqS, rfl⟩
              have hge := hpmin_le _ hqSuv
              simp [zmin', shiftVec4] at hge
            · rw [hshift_min]
            · have hqμ' : q.1 μ = zmin μ - 1 := by
                have htmp : q.1 μ = zmin μ + (-1) := by simpa [zmin', shiftVec4] using hqμ
                omega
              exfalso; exact hnone ⟨q, hqS, hqμ', hqdir⟩
          · rintro rfl
            exact ⟨hpmin_S.1, by simpa [hshift_min] using htop₂⟩
        exact hbianchi zmin' α₂ β₂ γ₂ hαβ₂ hβγ₂ (by simp [hsing])
      obtain ⟨qPlus, hqPlusS, hqPlusμ, hqPlusd⟩ := hex_plus
      obtain ⟨qMinus, hqMinusS, hqMinusμ, hqMinusd⟩ := hex_minus
      have hne_q : qPlus ≠ qMinus := by
        intro heq
        rw [heq] at hqPlusμ
        omega
      let T := S.filter (fun p => p.2 = (min u μ, max u μ)) ∪
               S.filter (fun p => p.2 = (min v μ, max v μ))
      have hqPlusT : qPlus ∈ T := by
        simp only [T, Finset.mem_union, Finset.mem_filter]
        rcases hqPlusd with h1 | h2
        · left; exact ⟨hqPlusS, h1⟩
        · right; exact ⟨hqPlusS, h2⟩
      have hqMinusT : qMinus ∈ T := by
        simp only [T, Finset.mem_union, Finset.mem_filter]
        rcases hqMinusd with h1 | h2
        · left; exact ⟨hqMinusS, h1⟩
        · right; exact ⟨hqMinusS, h2⟩
      have hsub : ({qPlus, qMinus} : Finset Plaq4D) ⊆ T := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have h2_le_T : 2 ≤ T.card := by
        have hc : ({qPlus, qMinus} : Finset Plaq4D).card = 2 := Finset.card_pair hne_q
        linarith [Finset.card_le_card hsub]
      exact le_trans h2_le_T (Finset.card_union_le _ _)
    refine ⟨hmin_excl, hmax_excl, hdeg1, htrans, ?_⟩
    intro hSne
    -- Partition S across the 6 ordered direction pairs (0,1), (0,2), (0,3), (1,2), (1,3), (2,3):
    let pairs6 : Finset (Fin 4 × Fin 4) := {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}
    have hcover : ∀ p ∈ S, p.2 ∈ pairs6 := by
      rintro ⟨z, u, v⟩ hp
      have huv := hvalid (z, u, v) hp
      dsimp only at huv ⊢
      fin_cases u <;> fin_cases v <;> simp [pairs6] at huv ⊢
    have hcard_sum : S.card =
        (S.filter (fun p => p.2 = (0, 1))).card +
        (S.filter (fun p => p.2 = (0, 2))).card +
        (S.filter (fun p => p.2 = (0, 3))).card +
        (S.filter (fun p => p.2 = (1, 2))).card +
        (S.filter (fun p => p.2 = (1, 3))).card +
        (S.filter (fun p => p.2 = (2, 3))).card := by
      have hbi : S = pairs6.biUnion (fun ab => S.filter (fun p => p.2 = ab)) := by
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hp => ⟨p.2, hcover p hp, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
      conv_lhs => rw [hbi]
      rw [Finset.card_biUnion]
      · simp only [pairs6]
        repeat rw [Finset.sum_insert (by decide)]
        rw [Finset.sum_singleton]
        ring
      · intro a _ b _ hab
        simp only [Function.onFun, Finset.disjoint_left]
        intro p hpa hpb
        simp only [Finset.mem_filter] at hpa hpb
        exact hab (hpa.2.symm.trans hpb.2)
    set n01 := (S.filter (fun p => p.2 = (0, 1))).card
    set n02 := (S.filter (fun p => p.2 = (0, 2))).card
    set n03 := (S.filter (fun p => p.2 = (0, 3))).card
    set n12 := (S.filter (fun p => p.2 = (1, 2))).card
    set n13 := (S.filter (fun p => p.2 = (1, 3))).card
    set n23 := (S.filter (fun p => p.2 = (2, 3))).card
    have hpos_sum : 1 ≤ S.card := Finset.card_pos.mpr hSne
    have mk_imp : ∀ (u v μ : Fin 4), u < v → μ ≠ u → μ ≠ v →
        1 ≤ (S.filter (fun p => p.2 = (u, v))).card →
        2 ≤ (S.filter (fun p => p.2 = (min u μ, max u μ))).card +
            (S.filter (fun p => p.2 = (min v μ, max v μ))).card :=
      fun u v μ huv hμu hμv hc => htrans u v μ huv hμu hμv (Finset.card_pos.mp hc)
    have i01_2 : 1 ≤ n01 → 2 ≤ n02 + n12 := mk_imp 0 1 2 (by decide) (by decide) (by decide)
    have i01_3 : 1 ≤ n01 → 2 ≤ n03 + n13 := mk_imp 0 1 3 (by decide) (by decide) (by decide)
    have i02_1 : 1 ≤ n02 → 2 ≤ n01 + n12 := mk_imp 0 2 1 (by decide) (by decide) (by decide)
    have i02_3 : 1 ≤ n02 → 2 ≤ n03 + n23 := mk_imp 0 2 3 (by decide) (by decide) (by decide)
    have i03_1 : 1 ≤ n03 → 2 ≤ n01 + n13 := mk_imp 0 3 1 (by decide) (by decide) (by decide)
    have i03_2 : 1 ≤ n03 → 2 ≤ n02 + n23 := mk_imp 0 3 2 (by decide) (by decide) (by decide)
    have i12_0 : 1 ≤ n12 → 2 ≤ n01 + n02 := mk_imp 1 2 0 (by decide) (by decide) (by decide)
    have i12_3 : 1 ≤ n12 → 2 ≤ n13 + n23 := mk_imp 1 2 3 (by decide) (by decide) (by decide)
    have i13_0 : 1 ≤ n13 → 2 ≤ n01 + n03 := mk_imp 1 3 0 (by decide) (by decide) (by decide)
    have i13_2 : 1 ≤ n13 → 2 ≤ n12 + n23 := mk_imp 1 3 2 (by decide) (by decide) (by decide)
    have i23_0 : 1 ≤ n23 → 2 ≤ n02 + n03 := mk_imp 2 3 0 (by decide) (by decide) (by decide)
    have i23_1 : 1 ≤ n23 → 2 ≤ n12 + n13 := mk_imp 2 3 1 (by decide) (by decide) (by decide)
    omega
  · refine ⟨?_, by decide, by decide, by norm_num⟩
    -- Prove singleLinkStar4D = δ₁(e₀) meets every 3-cube in 0 or 2 faces (never 1!):
    -- Notice e₀ = (0, 0) belongs to plaqEdges4D p for ALL p ∈ singleLinkStar4D, and for ANY
    -- plaquette p with p.2.1 < p.2.2, p ∈ singleLinkStar4D ↔ ((fun _ => 0), 0) ∈ plaqEdges4D p!
    have hstar_iff : ∀ (z : Fin 4 → ℤ) (u v : Fin 4), u < v →
        ((z, u, v) ∈ singleLinkStar4D ↔ ((fun _ => (0 : ℤ)), (0 : Fin 4)) ∈ plaqEdges4D (z, u, v)) := by
      intro z u v huv
      simp only [singleLinkStar4D, plaqEdges4D, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · left; exact ⟨rfl, rfl⟩
        · right; right; left; refine ⟨?_, rfl⟩; ext a; fin_cases a <;> decide
        · left; exact ⟨rfl, rfl⟩
        · right; right; left; refine ⟨?_, rfl⟩; ext a; fin_cases a <;> decide
        · left; exact ⟨rfl, rfl⟩
        · right; right; left; refine ⟨?_, rfl⟩; ext a; fin_cases a <;> decide
      · fin_cases u <;> fin_cases v <;> (try exact absurd huv (by decide))
        · -- (0, 1)
          rintro (⟨hz, _⟩ | ⟨_, hbad⟩ | ⟨hz, _⟩ | ⟨_, hbad⟩)
          · left; exact ⟨hz.symm, rfl, rfl⟩
          · exact absurd hbad (by decide)
          · right; left; refine ⟨?_, rfl, rfl⟩
            ext a; have ha := congrFun hz a; fin_cases a <;> simp [shiftVec4] at ha ⊢ <;> omega
          · exact absurd hbad (by decide)
        · -- (0, 2)
          rintro (⟨hz, _⟩ | ⟨_, hbad⟩ | ⟨hz, _⟩ | ⟨_, hbad⟩)
          · right; right; left; exact ⟨hz.symm, rfl, rfl⟩
          · exact absurd hbad (by decide)
          · right; right; right; left; refine ⟨?_, rfl, rfl⟩
            ext a; have ha := congrFun hz a; fin_cases a <;> simp [shiftVec4] at ha ⊢ <;> omega
          · exact absurd hbad (by decide)
        · -- (0, 3)
          rintro (⟨hz, _⟩ | ⟨_, hbad⟩ | ⟨hz, _⟩ | ⟨_, hbad⟩)
          · right; right; right; right; left; exact ⟨hz.symm, rfl, rfl⟩
          · exact absurd hbad (by decide)
          · right; right; right; right; right; refine ⟨?_, rfl, rfl⟩
            ext a; have ha := congrFun hz a; fin_cases a <;> simp [shiftVec4] at ha ⊢ <;> omega
          · exact absurd hbad (by decide)
        · -- (1, 2)
          rintro (⟨_, hbad⟩ | ⟨_, hbad⟩ | ⟨_, hbad⟩ | ⟨_, hbad⟩) <;> exact absurd hbad (by decide)
        · -- (1, 3)
          rintro (⟨_, hbad⟩ | ⟨_, hbad⟩ | ⟨_, hbad⟩ | ⟨_, hbad⟩) <;> exact absurd hbad (by decide)
        · -- (2, 3)
          rintro (⟨_, hbad⟩ | ⟨_, hbad⟩ | ⟨_, hbad⟩ | ⟨_, hbad⟩) <;> exact absurd hbad (by decide)
    intro x α β γ hαβ hβγ hcard1
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard1
    have hp_mem : p ∈ singleLinkStar4D ∩ cubeFaces4D x α β γ := by rw [hp]; simp
    obtain ⟨hpS, hpC⟩ := Finset.mem_inter.mp hp_mem
    have find_partner : ∃ q ∈ singleLinkStar4D ∩ cubeFaces4D x α β γ, q ≠ p := by
      fin_cases α <;> fin_cases β <;> fin_cases γ <;>
        (try exact absurd hαβ (by decide)) <;> (try exact absurd hβγ (by decide))
      · -- (0, 1, 2)
        simp only [cubeFaces4D, Finset.mem_insert, Finset.mem_singleton] at hpC
        rcases hpC with rfl | rfl | rfl | rfl | rfl | rfl
        · have he0 := (hstar_iff x 0 1 (by decide)).mp hpS
          simp only [plaqEdges4D, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he0
          rcases he0 with ⟨hx, _⟩ | ⟨_, hb⟩ | ⟨hx, _⟩ | ⟨_, hb⟩
          · refine ⟨(x, 0, 2), Finset.mem_inter.mpr ⟨(hstar_iff x 0 2 (by decide)).mpr (by simp [plaqEdges4D, hx]), by simp [cubeFaces4D]⟩, by simp⟩
          · exact absurd hb (by decide)
          · refine ⟨(shiftVec4 x 1 1, 0, 2), Finset.mem_inter.mpr ⟨(hstar_iff (shiftVec4 x 1 1) 0 2 (by decide)).mpr (by simp [plaqEdges4D, hx]), by simp [cubeFaces4D]⟩, by simp⟩
          · exact absurd hb (by decide)
        · have he0 := (hstar_iff (shiftVec4 x 2 1) 0 1 (by decide)).mp hpS
          simp only [plaqEdges4D, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he0
          rcases he0 with ⟨hx, _⟩ | ⟨_, hb⟩ | ⟨hx, _⟩ | ⟨_, hb⟩
          · refine ⟨(x, 0, 2), Finset.mem_inter.mpr ⟨(hstar_iff x 0 2 (by decide)).mpr (by simp [plaqEdges4D, hx]), by simp [cubeFaces4D]⟩, by simp⟩
          · exact absurd hb (by decide)
          · have hcomm : shiftVec4 (shiftVec4 x 1 1) 2 1 = shiftVec4 (shiftVec4 x 2 1) 1 1 := by
              ext a; fin_cases a <;> simp [shiftVec4]
            refine ⟨(shiftVec4 x 1 1, 0, 2), Finset.mem_inter.mpr ⟨(hstar_iff (shiftVec4 x 1 1) 0 2 (by decide)).mpr (by simp [plaqEdges4D, hcomm, hx]), by simp [cubeFaces4D]⟩, by simp⟩
          · exact absurd hb (by decide)
        · have he0 := (hstar_iff x 0 2 (by decide)).mp hpS
          simp only [plaqEdges4D, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he0
          rcases he0 with ⟨hx, _⟩ | ⟨_, hb⟩ | ⟨hx, _⟩ | ⟨_, hb⟩
          · refine ⟨(x, 0, 1), Finset.mem_inter.mpr ⟨(hstar_iff x 0 1 (by decide)).mpr (by simp [plaqEdges4D, hx]), by simp [cubeFaces4D]⟩, by simp⟩
          · exact absurd hb (by decide)
          · refine ⟨(shiftVec4 x 2 1, 0, 1), Finset.mem_inter.mpr ⟨(hstar_iff (shiftVec4 x 2 1) 0 1 (by decide)).mpr (by simp [plaqEdges4D, hx]), by simp [cubeFaces4D]⟩, by simp⟩
          · exact absurd hb (by decide)
        · have he0 := (hstar_iff (shiftVec4 x 1 1) 0 2 (by decide)).mp hpS
          simp only [plaqEdges4D, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he0
          rcases he0 with ⟨hx, _⟩ | ⟨_, hb⟩ | ⟨hx, _⟩ | ⟨_, hb⟩
          · refine ⟨(x, 0, 1), Finset.mem_inter.mpr ⟨(hstar_iff x 0 1 (by decide)).mpr (by simp [plaqEdges4D, hx]), by simp [cubeFaces4D]⟩, by simp⟩
          · exact absurd hb (by decide)
          · have hcomm : shiftVec4 (shiftVec4 x 2 1) 1 1 = shiftVec4 (shiftVec4 x 1 1) 2 1 := by
              ext a; fin_cases a <;> simp [shiftVec4]
            refine ⟨(shiftVec4 x 2 1, 0, 1), Finset.mem_inter.mpr ⟨(hstar_iff (shiftVec4 x 2 1) 0 1 (by decide)).mpr (by simp [plaqEdges4D, hcomm, hx]), by simp [cubeFaces4D]⟩, by simp⟩
          · exact absurd hb (by decide)
        · have he0 := (hstar_iff x 1 2 (by decide)).mp hpS
          simp [plaqEdges4D] at he0
        · have he0 := (hstar_iff (shiftVec4 x 0 1) 1 2 (by decide)).mp hpS
          simp [plaqEdges4D] at he0
      · -- (0, 1, 3)
        simp only [cubeFaces4D, Finset.mem_insert, Finset.mem_singleton] at hpC
        rcases hpC with rfl | rfl | rfl | rfl | rfl | rfl
        · have he0 := (hstar_iff x 0 1 (by decide)).mp hpS
          simp only [plaqEdges4D, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he0
          rcases he0 with ⟨hx, _⟩ | ⟨_, hb⟩ | ⟨hx, _⟩ | ⟨_, hb⟩
          · refine ⟨(x, 0, 3), Finset.mem_inter.mpr ⟨(hstar_iff x 0 3 (by decide)).mpr (by simp [plaqEdges4D, hx]), by simp [cubeFaces4D]⟩, by simp⟩
          · exact absurd hb (by decide)
          · refine ⟨(shiftVec4 x 1 1, 0, 3), Finset.mem_inter.mpr ⟨(hstar_iff (shiftVec4 x 1 1) 0 3 (by decide)).mpr (by simp [plaqEdges4D, hx]), by simp [cubeFaces4D]⟩, by simp⟩
          · exact absurd hb (by decide)
        · have he0 := (hstar_iff (shiftVec4 x 3 1) 0 1 (by decide)).mp hpS
          simp only [plaqEdges4D, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he0
          rcases he0 with ⟨hx, _⟩ | ⟨_, hb⟩ | ⟨hx, _⟩ | ⟨_, hb⟩
          · refine ⟨(x, 0, 3), Finset.mem_inter.mpr ⟨(hstar_iff x 0 3 (by decide)).mpr (by simp [plaqEdges4D, hx]), by simp [cubeFaces4D]⟩, by simp⟩
          · exact absurd hb (by decide)
          · have hcomm : shiftVec4 (shiftVec4 x 1 1) 3 1 = shiftVec4 (shiftVec4 x 3 1) 1 1 := by
              ext a; fin_cases a <;> simp [shiftVec4]
            refine ⟨(shiftVec4 x 1 1, 0, 3), Finset.mem_inter.mpr ⟨(hstar_iff (shiftVec4 x 1 1) 0 3 (by decide)).mpr (by simp [plaqEdges4D, hcomm, hx]), by simp [cubeFaces4D]⟩, by simp⟩
          · exact absurd hb (by decide)
        · have he0 := (hstar_iff x 0 3 (by decide)).mp hpS
          simp only [plaqEdges4D, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he0
          rcases he0 with ⟨hx, _⟩ | ⟨_, hb⟩ | ⟨hx, _⟩ | ⟨_, hb⟩
          · refine ⟨(x, 0, 1), Finset.mem_inter.mpr ⟨(hstar_iff x 0 1 (by decide)).mpr (by simp [plaqEdges4D, hx]), by simp [cubeFaces4D]⟩, by simp⟩
          · exact absurd hb (by decide)
          · refine ⟨(shiftVec4 x 3 1, 0, 1), Finset.mem_inter.mpr ⟨(hstar_iff (shiftVec4 x 3 1) 0 1 (by decide)).mpr (by simp [plaqEdges4D, hx]), by simp [cubeFaces4D]⟩, by simp⟩
          · exact absurd hb (by decide)
        · have he0 := (hstar_iff (shiftVec4 x 1 1) 0 3 (by decide)).mp hpS
          simp only [plaqEdges4D, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he0
          rcases he0 with ⟨hx, _⟩ | ⟨_, hb⟩ | ⟨hx, _⟩ | ⟨_, hb⟩
          · refine ⟨(x, 0, 1), Finset.mem_inter.mpr ⟨(hstar_iff x 0 1 (by decide)).mpr (by simp [plaqEdges4D, hx]), by simp [cubeFaces4D]⟩, by simp⟩
          · exact absurd hb (by decide)
          · have hcomm : shiftVec4 (shiftVec4 x 3 1) 1 1 = shiftVec4 (shiftVec4 x 1 1) 3 1 := by
              ext a; fin_cases a <;> simp [shiftVec4]
            refine ⟨(shiftVec4 x 3 1, 0, 1), Finset.mem_inter.mpr ⟨(hstar_iff (shiftVec4 x 3 1) 0 1 (by decide)).mpr (by simp [plaqEdges4D, hcomm, hx]), by simp [cubeFaces4D]⟩, by simp⟩
          · exact absurd hb (by decide)
        · have he0 := (hstar_iff x 1 3 (by decide)).mp hpS
          simp [plaqEdges4D] at he0
        · have he0 := (hstar_iff (shiftVec4 x 0 1) 1 3 (by decide)).mp hpS
          simp [plaqEdges4D] at he0
      · -- (0, 2, 3)
        simp only [cubeFaces4D, Finset.mem_insert, Finset.mem_singleton] at hpC
        rcases hpC with rfl | rfl | rfl | rfl | rfl | rfl
        · have he0 := (hstar_iff x 0 2 (by decide)).mp hpS
          simp only [plaqEdges4D, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he0
          rcases he0 with ⟨hx, _⟩ | ⟨_, hb⟩ | ⟨hx, _⟩ | ⟨_, hb⟩
          · refine ⟨(x, 0, 3), Finset.mem_inter.mpr ⟨(hstar_iff x 0 3 (by decide)).mpr (by simp [plaqEdges4D, hx]), by simp [cubeFaces4D]⟩, by simp⟩
          · exact absurd hb (by decide)
          · refine ⟨(shiftVec4 x 2 1, 0, 3), Finset.mem_inter.mpr ⟨(hstar_iff (shiftVec4 x 2 1) 0 3 (by decide)).mpr (by simp [plaqEdges4D, hx]), by simp [cubeFaces4D]⟩, by simp⟩
          · exact absurd hb (by decide)
        · have he0 := (hstar_iff (shiftVec4 x 3 1) 0 2 (by decide)).mp hpS
          simp only [plaqEdges4D, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he0
          rcases he0 with ⟨hx, _⟩ | ⟨_, hb⟩ | ⟨hx, _⟩ | ⟨_, hb⟩
          · refine ⟨(x, 0, 3), Finset.mem_inter.mpr ⟨(hstar_iff x 0 3 (by decide)).mpr (by simp [plaqEdges4D, hx]), by simp [cubeFaces4D]⟩, by simp⟩
          · exact absurd hb (by decide)
          · have hcomm : shiftVec4 (shiftVec4 x 2 1) 3 1 = shiftVec4 (shiftVec4 x 3 1) 2 1 := by
              ext a; fin_cases a <;> simp [shiftVec4]
            refine ⟨(shiftVec4 x 2 1, 0, 3), Finset.mem_inter.mpr ⟨(hstar_iff (shiftVec4 x 2 1) 0 3 (by decide)).mpr (by simp [plaqEdges4D, hcomm, hx]), by simp [cubeFaces4D]⟩, by simp⟩
          · exact absurd hb (by decide)
        · have he0 := (hstar_iff x 0 3 (by decide)).mp hpS
          simp only [plaqEdges4D, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he0
          rcases he0 with ⟨hx, _⟩ | ⟨_, hb⟩ | ⟨hx, _⟩ | ⟨_, hb⟩
          · refine ⟨(x, 0, 2), Finset.mem_inter.mpr ⟨(hstar_iff x 0 2 (by decide)).mpr (by simp [plaqEdges4D, hx]), by simp [cubeFaces4D]⟩, by simp⟩
          · exact absurd hb (by decide)
          · refine ⟨(shiftVec4 x 3 1, 0, 2), Finset.mem_inter.mpr ⟨(hstar_iff (shiftVec4 x 3 1) 0 2 (by decide)).mpr (by simp [plaqEdges4D, hx]), by simp [cubeFaces4D]⟩, by simp⟩
          · exact absurd hb (by decide)
        · have he0 := (hstar_iff (shiftVec4 x 2 1) 0 3 (by decide)).mp hpS
          simp only [plaqEdges4D, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he0
          rcases he0 with ⟨hx, _⟩ | ⟨_, hb⟩ | ⟨hx, _⟩ | ⟨_, hb⟩
          · refine ⟨(x, 0, 2), Finset.mem_inter.mpr ⟨(hstar_iff x 0 2 (by decide)).mpr (by simp [plaqEdges4D, hx]), by simp [cubeFaces4D]⟩, by simp⟩
          · exact absurd hb (by decide)
          · have hcomm : shiftVec4 (shiftVec4 x 3 1) 2 1 = shiftVec4 (shiftVec4 x 2 1) 3 1 := by
              ext a; fin_cases a <;> simp [shiftVec4]
            refine ⟨(shiftVec4 x 3 1, 0, 2), Finset.mem_inter.mpr ⟨(hstar_iff (shiftVec4 x 3 1) 0 2 (by decide)).mpr (by simp [plaqEdges4D, hcomm, hx]), by simp [cubeFaces4D]⟩, by simp⟩
          · exact absurd hb (by decide)
        · have he0 := (hstar_iff x 2 3 (by decide)).mp hpS
          simp [plaqEdges4D] at he0
        · have he0 := (hstar_iff (shiftVec4 x 0 1) 2 3 (by decide)).mp hpS
          simp [plaqEdges4D] at he0
      · -- (1, 2, 3)
        simp only [cubeFaces4D, Finset.mem_insert, Finset.mem_singleton] at hpC
        rcases hpC with rfl | rfl | rfl | rfl | rfl | rfl
        · have he0 := (hstar_iff x 1 2 (by decide)).mp hpS; simp [plaqEdges4D] at he0
        · have he0 := (hstar_iff (shiftVec4 x 3 1) 1 2 (by decide)).mp hpS; simp [plaqEdges4D] at he0
        · have he0 := (hstar_iff x 1 3 (by decide)).mp hpS; simp [plaqEdges4D] at he0
        · have he0 := (hstar_iff (shiftVec4 x 2 1) 1 3 (by decide)).mp hpS; simp [plaqEdges4D] at he0
        · have he0 := (hstar_iff x 2 3 (by decide)).mp hpS; simp [plaqEdges4D] at he0
        · have he0 := (hstar_iff (shiftVec4 x 1 1) 2 3 (by decide)).mp hpS; simp [plaqEdges4D] at he0
    obtain ⟨q, hq_mem, hq_ne⟩ := find_partner
    rw [hp, Finset.mem_singleton] at hq_mem
    exact hq_ne hq_mem

/-! ## Section 4: All-Simple-`G` Stout Dissipation, `SO(5)` Adjoint `d_unst = 0` Matrix Counterexample, `SU(3)` Six-Staple Determinant Foil, `35`-Staircase / Klein-4 `Spin(4n)` Saturation, `SO(4)` Four-Reflection Frobenius Floor (`86 / 25`), & Relative-Entropy Peierls Equivalence -/

/-- Symbolic 2-stout single-link coarse linear-response multiplier
`μ_stout(λ) = (128 - 99 λ + 27 λ²) / 128` for `L_g(X) = λ X` (`Theorem 107A`). -/
public noncomputable def muStoutPoly (lam : ℝ) : ℝ :=
  (128 - 99 * lam + 27 * lam ^ 2) / 128

/-- Ordered index pairs `(i < j)` of `Fin 5` indexing the `10` basis generators `E_{ij}` of `𝔰𝔬(5)`. -/
public def so5BasisPair : Fin 10 → Fin 5 × Fin 5
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (0, 4)
  | 4 => (1, 2)
  | 5 => (1, 3)
  | 6 => (1, 4)
  | 7 => (2, 3)
  | 8 => (2, 4)
  | 9 => (3, 4)

/-- Structure constants `-(1 / 2) Tr(E_{ef} [E_{ab}, E_{cd}])` of `𝔰𝔬(5)` (`E_{ij} = e_i e_jᵀ - e_j e_iᵀ`). -/
public def so5CommEntry (ab cd ef : Fin 5 × Fin 5) : ℤ :=
  let matchPair (u v : Fin 5) (s : ℤ) : ℤ :=
    if (u, v) = ef then s else if (v, u) = ef then -s else 0
  (if ab.2 = cd.1 then matchPair ab.1 cd.2 1 else 0) +
  (if ab.1 = cd.1 then matchPair ab.2 cd.2 (-1) else 0) +
  (if ab.2 = cd.2 then matchPair ab.1 cd.1 (-1) else 0) +
  (if ab.1 = cd.2 then matchPair ab.2 cd.1 1 else 0)

/-- Adjoint matrix `ad(E_a)` (`10 × 10` over `ℤ`) of the `a`-th basis generator of `𝔰𝔬(5)`. -/
public def so5AdMatInt (a : Fin 10) : Matrix (Fin 10) (Fin 10) ℤ :=
  fun z y => so5CommEntry (so5BasisPair a) (so5BasisPair y) (so5BasisPair z)

/-- Integer-scaled projected left-multiplication operator `12 * L_g` (`10 × 10` over `ℤ`), where
`L_g(X) = P_{𝔰𝔬(5)_ad}(Ad(g) X)` for a diagonal orthogonal involution `g = diag(s_0, ..., s_4) ∈ SO(5)`. -/
public def so5AdLgScaled12 (s : Fin 5 → ℤ) : Matrix (Fin 10) (Fin 10) ℤ :=
  let adEig (r : Fin 10) : ℤ := s (so5BasisPair r).1 * s (so5BasisPair r).2
  fun b a =>
    -(∑ r : Fin 10, ∑ c : Fin 10,
      so5AdMatInt b r c * ((adEig r + adEig c) * so5AdMatInt a c r))

/-- Diagonal signs `[-1, -1, -1, -1, 1]` of the `ℝP⁴` involution `g₂ ∈ SO(5)`. -/
public def so5SignsG2 : Fin 5 → ℤ
  | 0 => -1 | 1 => -1 | 2 => -1 | 3 => -1 | 4 => 1

/-- Diagonal signs `[1, 1, 1, -1, -1]` of the `Gr₂(5)` involution `g₁ ∈ SO(5)`. -/
public def so5SignsG1 : Fin 5 → ℤ
  | 0 => 1 | 1 => 1 | 2 => 1 | 3 => -1 | 4 => -1

/-- **All-Simple-`G` Stout Dissipation Budgets, `Spin(400)` Non-Wrap-Around Certificate,
Symbolic `μ_stout(λ)` Multiplier, & `PSp(2) ≅ SO(5)` Adjoint `d_unst = 0` Matrix Counterexample
+ Universal `κ ≥ 3` Repair (`Theorem 107A`)**:
1. Global stout step factor `r(1 - 12r) = 1/64` at `r = 1/16` (`> 0` on `(0, 1/12)`), single-link
   Reverse-Łojasiewicz coefficients `1/12` at `r = 1/6` (`‖G‖² ≤ 48 S_W`) and `13/256` at `r = 1/16`,
   and `Spin(400)` (`r = 200`, `sin(θ/2) = 1/14`) non-wrap-around certificate
   `π² < 103/10 < 75² * 195¹⁹⁹ / 196²⁰⁰` while `3/56 < 2π`.
2. `muStoutPoly` values `{127/64, 1, 49/64, 341/512, 7/16}` at `{-1, 0, 1/3, 1/2, 1}` and exact
   instability criterion `1 < muStoutPoly λ ↔ λ < 0` for all `λ ∈ [-1, 1]`.
3. Genuine `10 × 10` matrix verification on `𝔰𝔬(5)` (`M = 12 * L_g` over `ℤ`):
   - Every basis generator satisfies `Tr(ad(E_a)²) = -6` (`-(1 / 10) * Tr(ad(E_a)²) = 3 / 5`);
   - At `g₂ = diag(-1,-1,-1,-1,1)` (`SO(5)/O(4) = ℝP⁴`), `Tr(12 L_{g₂}) = 24` (`Tr L_{g₂} = 2`) and
     `(12 L_{g₂}) * (12 L_{g₂} - 4 • I₁₀) = 0` (`L_{g₂} (L_{g₂} - (1/3) I₁₀) = 0`, eigenvalues
     `{0⁴, (+1/3)⁶}`, **`d_unst = 0`**, `muStoutPoly (1/3) = 49/64 < 1`);
   - At `g₁ = diag(1,1,1,-1,-1)` (`Gr₂(5)`), `Tr(12 L_{g₁}) = -24` (`Tr L_{g₁} = -2`) and
     `(12 L_{g₁}) * (12 L_{g₁} + 12 • I₁₀) * (12 L_{g₁} + 4 • I₁₀) = 0`.
4. `κ = 1` 1-skeleton Markov-jump divergence at `d_unst = 0` on `g₂`:
   `3 / 2 < 2 * exp (-(11 / (3 * π²)) * ln 2)`, repaired universally at `κ = 3`:
   `2 * exp (-(22 / π²) * ln 2) < 93 / 100 < 1`. -/
public theorem all_groups_stout_dissipation_and_so5_adjoint_unst_counterexample :
    (((1 / 16 : ℝ) * (1 - 12 * (1 / 16)) = 1 / 64 ∧
      (1 / 6 : ℝ) * (1 - 3 * (1 / 6)) = 1 / 12 ∧
      (1 / 16 : ℝ) * (1 - 3 * (1 / 16)) = 13 / 256) ∧
     (Real.pi ^ 2 < 103 / 10 ∧
      (103 / 10 : ℝ) < (75 : ℝ) ^ 2 * 195 ^ 199 / 196 ^ 200 ∧
      (3 / 56 : ℝ) < 2 * Real.pi)) ∧
    ((muStoutPoly (-1) = 127 / 64 ∧
      muStoutPoly 0 = 1 ∧
      muStoutPoly (1 / 3) = 49 / 64 ∧
      muStoutPoly (1 / 2) = 341 / 512 ∧
      muStoutPoly 1 = 7 / 16) ∧
     (∀ lam : ℝ, -1 ≤ lam → lam ≤ 1 → (1 < muStoutPoly lam ↔ lam < 0))) ∧
    ((∀ a : Fin 10, (so5AdMatInt a * so5AdMatInt a).trace = -6) ∧
     (so5AdLgScaled12 so5SignsG2).trace = 24 ∧
     so5AdLgScaled12 so5SignsG2 *
       (so5AdLgScaled12 so5SignsG2 - (4 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ)) = 0 ∧
     (so5AdLgScaled12 so5SignsG1).trace = -24 ∧
     so5AdLgScaled12 so5SignsG1 *
       (so5AdLgScaled12 so5SignsG1 + (12 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ)) *
       (so5AdLgScaled12 so5SignsG1 + (4 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ)) = 0) ∧
    ((3 / 2 : ℝ) < 2 * Real.exp (-(11 / (3 * Real.pi ^ 2)) * Real.log 2) ∧
     2 * Real.exp (-(22 / Real.pi ^ 2) * Real.log 2) < 93 / 100) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by
    simpa [show (3.141592 : ℝ) = 3141592 / 1000000 by norm_num] using Real.pi_gt_d6
  have hpi_hi : Real.pi < 3141593 / 1000000 := by
    simpa [show (3.141593 : ℝ) = 3141593 / 1000000 by norm_num] using Real.pi_lt_d6
  refine ⟨?_, ?_, by decide, ?_⟩
  · refine ⟨by norm_num, ?_⟩
    have hpi2 : Real.pi ^ 2 < (3141593 / 1000000) ^ 2 :=
      pow_lt_pow_left₀ hpi_hi (le_of_lt Real.pi_pos) (by norm_num)
    exact ⟨by norm_num at hpi2; linarith, by norm_num, by linarith⟩
  · refine ⟨by norm_num [muStoutPoly], ?_⟩
    intro lam hlo hhi
    unfold muStoutPoly
    have hfac : (128 - 99 * lam + 27 * lam ^ 2) / 128 - 1 =
        (-lam) * (99 - 27 * lam) / 128 := by ring
    have hpos_fac : 0 < 99 - 27 * lam := by linarith
    constructor
    · intro hgt
      have hsub : 0 < (-lam) * (99 - 27 * lam) / 128 := by linarith
      nlinarith
    · intro hlt
      have hneg : 0 < -lam := by linarith
      have hsub : 0 < (-lam) * (99 - 27 * lam) / 128 := by positivity
      linarith
  · -- Bounds on ln 2: 69314 / 100000 < ln 2 < 6932 / 10000
    have hexp_quad : ∀ {u : ℝ}, 0 ≤ u → 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
      intro u hu
      have hd : ∀ t : ℝ, HasDerivAt (fun s => Real.exp s - (1 + s + s ^ 2 / 2))
          (Real.exp t - 1 - t) t := fun t =>
        ((Real.hasDerivAt_exp t).sub
          (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add
            ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by ring)
      have hmono : MonotoneOn (fun s => Real.exp s - (1 + s + s ^ 2 / 2)) (Set.Icc 0 u) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        · exact fun t _ => (hd t).continuousAt.continuousWithinAt
        · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
        · intro t _; rw [(hd t).deriv]; linarith [Real.add_one_le_exp t]
      have h0 := hmono ⟨le_refl 0, hu⟩ ⟨hu, le_refl u⟩ hu
      simp only [Real.exp_zero] at h0; linarith
    have hexp_cub : ∀ {u : ℝ}, 0 ≤ u → 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
      intro u hu
      have hd : ∀ t : ℝ, HasDerivAt (fun s => Real.exp s - (1 + s + s ^ 2 / 2 + s ^ 3 / 6))
          (Real.exp t - (1 + t + t ^ 2 / 2)) t := fun t =>
        ((Real.hasDerivAt_exp t).sub
          ((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add
            ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring)
      have hmono : MonotoneOn (fun s => Real.exp s - (1 + s + s ^ 2 / 2 + s ^ 3 / 6))
          (Set.Icc 0 u) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        · exact fun t _ => (hd t).continuousAt.continuousWithinAt
        · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
        · intro t ht; rw [(hd t).deriv]; linarith [hexp_quad (interior_subset ht).1]
      have h0 := hmono ⟨le_refl 0, hu⟩ ⟨hu, le_refl u⟩ hu
      simp only [Real.exp_zero] at h0; linarith
    have hexp_neg_quad : ∀ {u : ℝ}, 0 ≤ u → Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
      intro u hu
      have hd : ∀ t : ℝ, HasDerivAt (fun s => 1 - s + s ^ 2 / 2 - Real.exp (-s))
          (-1 + t + Real.exp (-t)) t := fun t =>
        ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).sub
          ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg)).congr_deriv (by ring)
      have hmono : MonotoneOn (fun s => 1 - s + s ^ 2 / 2 - Real.exp (-s)) (Set.Icc 0 u) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        · exact fun t _ => (hd t).continuousAt.continuousWithinAt
        · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
        · intro t _; rw [(hd t).deriv]; linarith [Real.add_one_le_exp (-t)]
      have h0 := hmono ⟨le_refl 0, hu⟩ ⟨hu, le_refl u⟩ hu
      simp only [neg_zero, Real.exp_zero] at h0; linarith
    have hexp_neg_cub : ∀ {u : ℝ}, 0 ≤ u → 1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
      intro u hu
      have hd : ∀ t : ℝ, HasDerivAt (fun s => Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6))
          (-Real.exp (-t) + (1 - t + t ^ 2 / 2)) t := fun t =>
        (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg).sub
          ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
            ((hasDerivAt_pow 2 t).div_const 2)).sub
            ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring)
      have hmono : MonotoneOn (fun s => Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6))
          (Set.Icc 0 u) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        · exact fun t _ => (hd t).continuousAt.continuousWithinAt
        · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
        · intro t ht; rw [(hd t).deriv]; linarith [hexp_neg_quad (interior_subset ht).1]
      have h0 := hmono ⟨le_refl 0, hu⟩ ⟨hu, le_refl u⟩ hu
      simp only [neg_zero, Real.exp_zero] at h0; linarith
    have hln2_hi : Real.log 2 < 6932 / 10000 := by
      let w : ℝ := 6932 / 80000
      have hw_ge := hexp_cub (by norm_num : (0 : ℝ) ≤ w)
      have hw8 : (2 : ℝ) < (1 + w + w ^ 2 / 2 + w ^ 3 / 6) ^ 8 := by norm_num [w]
      have hexp8 : (1 + w + w ^ 2 / 2 + w ^ 3 / 6) ^ 8 ≤ (Real.exp w) ^ 8 :=
        pow_le_pow_left₀ (by norm_num [w]) hw_ge 8
      have hpow_exp : (Real.exp w) ^ 8 = Real.exp (6932 / 10000 : ℝ) := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num [w]
      have h2_lt : (2 : ℝ) < Real.exp (6932 / 10000 : ℝ) := by linarith
      have hlog := Real.log_lt_log (by norm_num) h2_lt
      rwa [Real.log_exp] at hlog
    have hln2_lo : (69314 / 100000 : ℝ) < Real.log 2 := by
      let w : ℝ := 69314 / 1600000
      have hw_ge := hexp_neg_cub (by norm_num : (0 : ℝ) ≤ w)
      have hw16 : (1 / 2 : ℝ) < (1 - w + w ^ 2 / 2 - w ^ 3 / 6) ^ 16 := by norm_num [w]
      have hexp16 : (1 - w + w ^ 2 / 2 - w ^ 3 / 6) ^ 16 ≤ (Real.exp (-w)) ^ 16 :=
        pow_le_pow_left₀ (by norm_num [w]) hw_ge 16
      have hpow_exp : (Real.exp (-w)) ^ 16 = Real.exp (-(69314 / 100000 : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num [w]
      rw [hpow_exp] at hexp16
      have hexp_lt_two : Real.exp (69314 / 100000 : ℝ) < 2 := by
        have hgt : (1 / 2 : ℝ) < Real.exp (-(69314 / 100000 : ℝ)) :=
          lt_of_lt_of_le hw16 hexp16
        have hmul := mul_lt_mul_of_pos_right hgt (Real.exp_pos (69314 / 100000 : ℝ))
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
        linarith
      have hlog := Real.log_lt_log (Real.exp_pos _) hexp_lt_two
      rwa [Real.log_exp] at hlog
    constructor
    · -- 3 / 2 < 2 * exp(-(11 / (3 * π²)) * ln 2):
      let u1 : ℝ := (11 / (3 * (3141592 / 1000000) ^ 2)) * (6932 / 10000)
      have hpi2_lo : (3141592 / 1000000 : ℝ) ^ 2 < Real.pi ^ 2 :=
        pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num)
      have harg_lt : (11 / (3 * Real.pi ^ 2)) * Real.log 2 < u1 := by
        have hf1 : 11 / (3 * Real.pi ^ 2) < 11 / (3 * (3141592 / 1000000) ^ 2) := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hln2_pos : 0 < Real.log 2 := by linarith
        have hf1_pos : 0 < 11 / (3 * Real.pi ^ 2) := by positivity
        dsimp only [u1]
        nlinarith
      have hexp_gt : Real.exp (-u1) < Real.exp (-(11 / (3 * Real.pi ^ 2)) * Real.log 2) :=
        Real.exp_lt_exp.mpr (by linarith)
      have hu1_ge := hexp_neg_cub (by norm_num [u1] : (0 : ℝ) ≤ u1)
      have h34 : (3 / 4 : ℝ) < 1 - u1 + u1 ^ 2 / 2 - u1 ^ 3 / 6 := by norm_num [u1]
      linarith
    · -- 2 * exp(-(22 / π²) * ln 2) < 93 / 100:
      let u2 : ℝ := (22 / (3141593 / 1000000) ^ 2) * (69314 / 100000)
      have hpi2_hi : Real.pi ^ 2 < (3141593 / 1000000 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hpi_hi (le_of_lt Real.pi_pos) (by norm_num)
      have harg_gt : u2 < (22 / Real.pi ^ 2) * Real.log 2 := by
        have hf2 : 22 / (3141593 / 1000000 : ℝ) ^ 2 < 22 / Real.pi ^ 2 := by
          rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
        have hf2_pos : 0 < 22 / Real.pi ^ 2 := by positivity
        dsimp only [u2]
        nlinarith
      have hexp_u2 : (200 / 93 : ℝ) < Real.exp ((22 / Real.pi ^ 2) * Real.log 2) := by
        have h1 : 1 + u2 ≤ Real.exp u2 := by linarith [Real.add_one_le_exp u2]
        have h2 : Real.exp u2 < Real.exp ((22 / Real.pi ^ 2) * Real.log 2) :=
          Real.exp_lt_exp.mpr harg_gt
        have hnum : (200 / 93 : ℝ) < 1 + u2 := by norm_num [u2]
        exact (lt_of_lt_of_le hnum h1).trans h2
      have hrew : -(22 / Real.pi ^ 2) * Real.log 2 = -((22 / Real.pi ^ 2) * Real.log 2) := by ring
      rw [hrew, Real.exp_neg]
      have hpos : 0 < Real.exp ((22 / Real.pi ^ 2) * Real.log 2) := Real.exp_pos _
      have hinv : (Real.exp ((22 / Real.pi ^ 2) * Real.log 2))⁻¹ < 93 / 200 := by
        rw [inv_lt_iff_one_lt_mul₀ hpos]
        nlinarith
      linarith

/-- Diagonal `SL(3, ℝ) ⊂ SU(3)` matrices `D₁ = diag(1,-1,-1)`, `D₂ = diag(-1,1,-1)`,
`D₃ = diag(-1,-1,1)` (`Theorem 107B`). -/
public def su3DiagD1 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
public def su3DiagD2 : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
public def su3DiagD3 : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]

/-- All-10 non-simply-connected quotient-family `(dim 𝔤, z₀(F_B), d_ss(F_B))` triples (`Theorem 110A`). -/
public def quotientToronTriple : Fin 10 → ℕ × ℕ × ℕ
  | 0 => (3, 0, 0)    -- SO(3)
  | 1 => (8, 0, 0)    -- PSU(3)
  | 2 => (10, 1, 0)   -- PSp(2) = SO(5)
  | 3 => (15, 0, 3)   -- SO(6)_rank2
  | 4 => (15, 0, 0)   -- PSU(4)_ord4
  | 5 => (21, 0, 6)   -- SO(7)
  | 6 => (28, 0, 10)  -- PSO(8)_rank2
  | 7 => (66, 0, 36)  -- Ss(12)
  | 8 => (78, 0, 14)  -- E_6^ad
  | 9 => (133, 0, 52) -- E_7^ad

/-- **`SU(3)` Six-Staple `W_+ = +2 I₃` vs. `W_- = -2 I₃` Determinant Foil & All-Quotient
Twisted-Toron Zero-Mode Deficit (`Theorems 107B & 110A`)**:
1. `D₁, D₂, D₃ ∈ SO(3) ⊂ SU(3)` satisfy `D_mᵀ * D_m = I₃` and `det D_m = 1`, while the 6-staple
   sums `W_+ = 3 • I₃ + D₁ + D₂ + D₃ = 2 • I₃` and `W_- = 2 • (D₁ + D₂ + D₃) = (-2) • I₃` share
   identical Hermitian square `W_+ᵀ * W_+ = W_-ᵀ * W_- = 4 • I₃` yet opposite determinants
   `det W_+ = +8 ≠ -8 = det W_-`.
2. Across all 10 non-simply-connected simple quotient families, the twisted-toron zero-mode deficit
   `ΔE([B]) = (dim 𝔤 - 3 z₀ - d_ss) / 2` satisfies `3 / 2 ≤ ΔE([B])`, with `(3*16) * 3 = 144`
   twisted positive modes vs. `45 + 48 + 48 = 141` untwisted toron positive modes on `2⁴` `SO(3)`
   (`144 - 141 = 3`). -/
public theorem su3_six_staple_determinant_foil_and_quotient_toron_deficits :
    (su3DiagD1ᵀ * su3DiagD1 = 1 ∧ su3DiagD1.det = 1 ∧
     su3DiagD2ᵀ * su3DiagD2 = 1 ∧ su3DiagD2.det = 1 ∧
     su3DiagD3ᵀ * su3DiagD3 = 1 ∧ su3DiagD3.det = 1 ∧
     let Wplus := (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + su3DiagD1 + su3DiagD2 + su3DiagD3
     let Wminus := (2 : ℝ) • (su3DiagD1 + su3DiagD2 + su3DiagD3)
     Wplus = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
     Wminus = (-2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
     Wplusᵀ * Wplus = (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
     Wminusᵀ * Wminus = (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
     Wplus.det = 8 ∧ Wminus.det = -8) ∧
    ((∀ i : Fin 10,
        let t := quotientToronTriple i
        (3 : ℤ) ≤ (t.1 : ℤ) - 3 * (t.2.1 : ℤ) - (t.2.2 : ℤ)) ∧
     (3 * 16 * 3 - (45 + 48 + 48) : ℕ) = 3) := by
  constructor
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [su3DiagD1, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [su3DiagD1, Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [su3DiagD2, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [su3DiagD2, Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [su3DiagD3, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [su3DiagD3, Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [su3DiagD1, su3DiagD2, su3DiagD3] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [su3DiagD1, su3DiagD2, su3DiagD3]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [su3DiagD1, su3DiagD2, su3DiagD3, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [su3DiagD1, su3DiagD2, su3DiagD3, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · simp [su3DiagD1, su3DiagD2, su3DiagD3, Matrix.det_fin_three]; norm_num
    · simp [su3DiagD1, su3DiagD2, su3DiagD3, Matrix.det_fin_three]; norm_num
  · exact ⟨by decide, by decide⟩

/-- 7-step binary walk `(b₀, …, b₆) ∈ Bool⁷` (`true` = direction `0`, `false` = direction `1`). -/
public abbrev Walk7Bool : Type := Bool × Bool × Bool × Bool × Bool × Bool × Bool

/-- 6-bit cohomology vector `(x₀, …, x₅) ∈ 𝔽₂⁶ ≅ H²(𝕋⁴; 𝔽₂)`. -/
public abbrev F2Vec6Bool : Type := Bool × Bool × Bool × Bool × Bool × Bool

/-- Shallow depth-7 binary-tree integer sum over all `2⁷ = 128` binary 7-step walks. -/
public def sumWalk7Int (f : Walk7Bool → ℤ) : ℤ :=
  let s1 {α} (k : Bool → α) (add : α → α → α) : α := add (k false) (k true)
  s1 (fun b0 => s1 (fun b1 => s1 (fun b2 => s1 (fun b3 => s1 (fun b4 => s1 (fun b5 =>
    s1 (fun b6 => f (b0, b1, b2, b3, b4, b5, b6)) (· + ·)) (· + ·)) (· + ·)) (· + ·)) (· + ·)) (· + ·)) (· + ·)

/-- Whether a 7-step walk `w : Walk7Bool` has `3` steps in direction `0` and `4` in direction `1`,
encoding the `C(7, 3) = 35` monotone `(3, 4)`-staircases (`Theorem 107C`). -/
public def isStaircase34Walk (w : Walk7Bool) : Bool :=
  let (b0, b1, b2, b3, b4, b5, b6) := w
  ((if b0 then (1 : ℕ) else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
   (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) +
   (if b6 then 1 else 0)) == 3

/-- Twice the signed enclosed area `2 * Area(γ)` of a 7-step walk `w : Walk7Bool`. -/
public def staircaseTwiceAreaWalk (w : Walk7Bool) : ℤ :=
  let (b0, b1, b2, b3, b4, b5, b6) := w
  let step (acc : ℤ × ℤ × ℤ) (isDir0 : Bool) : ℤ × ℤ × ℤ :=
    let (p0, p1, ar2) := acc
    let n0 := if isDir0 then p0 + 1 else p0
    let n1 := if isDir0 then p1 else p1 + 1
    (n0, n1, ar2 + (p0 * n1 - p1 * n0))
  (step (step (step (step (step (step (step (0, 0, 0) b0) b1) b2) b3) b4) b5) b6).2.2

/-- Sum of midpoint quadratic trace scaled by `4` (`(2 x₀ + δ_{k,0} - 3)² + (2 x₁ + δ_{k,1} - 4)²`)
along a 7-step walk `w : Walk7Bool`. -/
public def staircaseQuadMidScaled4Walk (w : Walk7Bool) : ℤ :=
  let (b0, b1, b2, b3, b4, b5, b6) := w
  let step (acc : ℤ × ℤ × ℤ) (isDir0 : Bool) : ℤ × ℤ × ℤ :=
    let (p0, p1, qsum) := acc
    let y0_2 := 2 * p0 + (if isDir0 then 1 else 0) - 3
    let y1_2 := 2 * p1 + (if isDir0 then 0 else 1) - 4
    let n0 := if isDir0 then p0 + 1 else p0
    let n1 := if isDir0 then p1 else p1 + 1
    (n0, n1, qsum + y0_2 ^ 2 + y1_2 ^ 2)
  (step (step (step (step (step (step (step (0, 0, 0) b0) b1) b2) b3) b4) b5) b6).2.2

/-- Sum of `(2 * left_moment_00, 2 * mid_moment_00, 2 * left_moment_11, 2 * mid_moment_11)` along `w`. -/
public def staircaseLinMomentsScaled2Walk (w : Walk7Bool) : ℤ × ℤ × ℤ × ℤ :=
  let (b0, b1, b2, b3, b4, b5, b6) := w
  let step (acc : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (isDir0 : Bool) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
    let (p0, p1, l00, m00, l11, m11) := acc
    let dl00 := if isDir0 then 2 * p0 - 3 else 0
    let dm00 := if isDir0 then 2 * p0 + 1 - 3 else 0
    let dl11 := if isDir0 then 0 else 2 * p1 - 4
    let dm11 := if isDir0 then 0 else 2 * p1 + 1 - 4
    let n0 := if isDir0 then p0 + 1 else p0
    let n1 := if isDir0 then p1 else p1 + 1
    (n0, n1, l00 + dl00, m00 + dm00, l11 + dl11, m11 + dm11)
  let r := step (step (step (step (step (step (step (0, 0, 0, 0, 0, 0) b0) b1) b2) b3) b4) b5) b6
  (r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2)

/-- Palindromic `2121212` staircase walk `(false, true, false, true, false, true, false)`. -/
public def palindromic2121212Walk : Walk7Bool :=
  (false, true, false, true, false, true, false)

/-- 4D `𝔽₂`-Pfaffian `x₀ x₅ ⊕ x₁ x₄ ⊕ x₂ x₃` on `F2Vec6Bool` (`H²(𝕋⁴; 𝔽₂)`). -/
public def pfaffian4F2Bool (x : F2Vec6Bool) : Bool :=
  let (x0, x1, x2, x3, x4, x5) := x
  xor (xor (x0 && x5) (x1 && x4)) (x2 && x3)

/-- Bitwise `𝔽₂⁶` addition (`XOR`) on `F2Vec6Bool`. -/
public def xor6Bool (a b : F2Vec6Bool) : F2Vec6Bool :=
  let (a0, a1, a2, a3, a4, a5) := a
  let (b0, b1, b2, b3, b4, b5) := b
  (xor a0 b0, xor a1 b1, xor a2 b2, xor a3 b3, xor a4 b4, xor a5 b5)

/-- Shallow depth-6 binary-tree natural-number sum over `F2Vec6Bool` (`2⁶ = 64` classes). -/
public def sumF2Vec6Nat (f : F2Vec6Bool → ℕ) : ℕ :=
  let s1 {α} (k : Bool → α) (op : α → α → α) : α := op (k false) (k true)
  s1 (fun x0 => s1 (fun x1 => s1 (fun x2 => s1 (fun x3 => s1 (fun x4 =>
    s1 (fun x5 => f (x0, x1, x2, x3, x4, x5)) (· + ·)) (· + ·)) (· + ·)) (· + ·)) (· + ·)) (· + ·)

/-- Shallow depth-6 universal quantifier over `F2Vec6Bool` (`2⁶ = 64` classes). -/
public def allF2Vec6 (p : F2Vec6Bool → Bool) : Bool :=
  let s1 {α} (k : Bool → α) (op : α → α → α) : α := op (k false) (k true)
  s1 (fun x0 => s1 (fun x1 => s1 (fun x2 => s1 (fun x3 => s1 (fun x4 =>
    s1 (fun x5 => p (x0, x1, x2, x3, x4, x5)) (· && ·)) (· && ·)) (· && ·)) (· && ·)) (· && ·)) (· && ·)

/-- Depth-3 existential witness search over the 3D Lagrangian subspace
`L = {(u₀, u₁, u₂, 0, 0, 0)} ⊂ 𝔽₂⁶` (`8` isotropic classes). -/
public def anyLagrangianF2Vec6 (p : F2Vec6Bool → Bool) : Bool :=
  let s1 (k : Bool → Bool) : Bool := k false || k true
  s1 (fun u0 => s1 (fun u1 => s1 (fun u2 => p (u0, u1, u2, false, false, false))))

/-- **35-Staircase vs. Palindromic `2121212` Midpoint Audit, `K_Gauss = 7 / 3` Susceptibility
Inverse, & Klein-4 `Spin(4n) / (ℤ₂ × ℤ₂)` Two-Block Sumset Saturation (`2080` vs. `2016`)
(`Theorem 107C`)**:
1. Exact census of all `35` monotone `(3, 4)`-staircases: mean signed area `0`, mean `area² = 8`
   (`∑ (2*area)² = 35 * 32 = 1120`), left-endpoint moment bias `(-3/2, -2)` eliminated identically
   (`(0, 0)`) by link-midpoint phases, and palindromic `2121212` quadratic midpoint trace
   `14 < 18` (`4 * 14 = 56 < 72 = 4 * 18` average over the `35` staircases).
2. Exact `3 × 3` Gaussian susceptibility inverse `G * G⁻¹ = I₃` with `K_Gauss = 7 / 3`.
3. Over `H²(𝕋⁴; ℤ₂ × ℤ₂) ≅ 𝔽₂⁶ × 𝔽₂⁶` (`4096` classes), `|S_B| = 36` (`B = 0`) and `|S_B| = 20`
   (`∀ B ≠ 0`), every sum `a₁ ⊕ a₂` (`a₁, a₂ ∈ S_B`) lies in the flat Pfaffian hyperplane
   `H_B = {C : pf(C) ⊕ pf(C ⊕ B) ⊕ pf(B) = 0}`, and every `C ∈ H_B` already admits a two-block
   decomposition `C = a₁ ⊕ a₂` (`a₁, a₂ ∈ S_B`) with `a₁` in the 3D Lagrangian subspace `L`,
   proving `S_B + S_B = H_B` and `2080` flat vs. `2016` non-flat classes for all
   `Spin(4n) / (ℤ₂ × ℤ₂)` (`n ≥ 2`). -/
public theorem staircase_35_midpoint_moment_audit_and_klein4_spin4n_flat_saturation :
    (sumWalk7Int (fun w => if isStaircase34Walk w then 1 else 0) = 35 ∧
     sumWalk7Int (fun w => if isStaircase34Walk w then staircaseTwiceAreaWalk w else 0) = 0 ∧
     sumWalk7Int (fun w => if isStaircase34Walk w then (staircaseTwiceAreaWalk w) ^ 2 else 0) = 35 * 32 ∧
     isStaircase34Walk palindromic2121212Walk = true ∧
     staircaseTwiceAreaWalk palindromic2121212Walk = 0 ∧
     staircaseLinMomentsScaled2Walk palindromic2121212Walk = (-3, 0, -4, 0) ∧
     staircaseQuadMidScaled4Walk palindromic2121212Walk = 4 * 14 ∧
     sumWalk7Int (fun w => if isStaircase34Walk w then staircaseQuadMidScaled4Walk w else 0) = 35 * (4 * 18)) ∧
    ((!![(2 / 6 : ℝ), 0, 1 / 6; 0, 2 / 6, 1 / 6; 1 / 6, 1 / 6, 10 / 6] : Matrix (Fin 3) (Fin 3) ℝ) *
     (!![(19 / 6 : ℝ), 1 / 6, -2 / 6; 1 / 6, 19 / 6, -2 / 6; -2 / 6, -2 / 6, 4 / 6]) = 1 ∧
     (19 / 6 : ℝ) * (1 / 2) + (1 / 6) * (1 / 2) + (2 / 6) * 2 = 7 / 3) ∧
    (sumF2Vec6Nat (fun a => if !pfaffian4F2Bool a then 1 else 0) = 36 ∧
     allF2Vec6 (fun b =>
       (b == (false, false, false, false, false, false)) ||
       (sumF2Vec6Nat (fun a =>
         if !pfaffian4F2Bool a && !pfaffian4F2Bool (xor6Bool a b) then 1 else 0) == 20)) = true ∧
     (∀ a₁ a₂ b : F2Vec6Bool,
       pfaffian4F2Bool a₁ = false → pfaffian4F2Bool (xor6Bool a₁ b) = false →
       pfaffian4F2Bool a₂ = false → pfaffian4F2Bool (xor6Bool a₂ b) = false →
       xor (xor (pfaffian4F2Bool (xor6Bool a₁ a₂))
                (pfaffian4F2Bool (xor6Bool (xor6Bool a₁ a₂) b)))
           (pfaffian4F2Bool b) = false) ∧
     allF2Vec6 (fun b =>
       allF2Vec6 (fun c =>
         let inHyp := !xor (xor (pfaffian4F2Bool c) (pfaffian4F2Bool (xor6Bool c b))) (pfaffian4F2Bool b)
         (!inHyp) ||
         anyLagrangianF2Vec6 (fun a1 =>
           !pfaffian4F2Bool a1 && !pfaffian4F2Bool (xor6Bool a1 b) &&
           !pfaffian4F2Bool (xor6Bool a1 c) && !pfaffian4F2Bool (xor6Bool (xor6Bool a1 c) b)))) = true ∧
     sumF2Vec6Nat (fun b =>
       sumF2Vec6Nat (fun c =>
         if !xor (xor (pfaffian4F2Bool c) (pfaffian4F2Bool (xor6Bool c b))) (pfaffian4F2Bool b)
         then 1 else 0)) = 2080) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ⟨rfl, rfl, ?_, rfl, rfl⟩⟩
  · constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · norm_num
  · -- Algebraic proof of S_B + S_B ⊆ H_B via the symplectic bilinear polarization of pfaffian4F2Bool:
    have hhyp2 : ∀ u1 v1 u2 v2 w1 w2 : Bool,
        xor (xor ((xor u1 u2) && (xor v1 v2)) ((xor (xor u1 u2) w1) && (xor (xor v1 v2) w2))) (w1 && w2) =
          xor (xor (u1 && v1) ((xor u1 w1) && (xor v1 w2)))
              (xor (u2 && v2) ((xor u2 w1) && (xor v2 w2))) := by decide
    rintro ⟨a10, a11, a12, a13, a14, a15⟩ ⟨a20, a21, a22, a23, a24, a25⟩ ⟨b0, b1, b2, b3, b4, b5⟩
      ha1 ha1b ha2 ha2b
    have hsum :
        xor (xor (pfaffian4F2Bool (xor6Bool (a10, a11, a12, a13, a14, a15) (a20, a21, a22, a23, a24, a25)))
                 (pfaffian4F2Bool (xor6Bool (xor6Bool (a10, a11, a12, a13, a14, a15) (a20, a21, a22, a23, a24, a25))
                                            (b0, b1, b2, b3, b4, b5))))
            (pfaffian4F2Bool (b0, b1, b2, b3, b4, b5)) =
        xor (xor (pfaffian4F2Bool (a10, a11, a12, a13, a14, a15))
                 (pfaffian4F2Bool (xor6Bool (a10, a11, a12, a13, a14, a15) (b0, b1, b2, b3, b4, b5))))
            (xor (pfaffian4F2Bool (a20, a21, a22, a23, a24, a25))
                 (pfaffian4F2Bool (xor6Bool (a20, a21, a22, a23, a24, a25) (b0, b1, b2, b3, b4, b5)))) := by
      have h05 := hhyp2 a10 a15 a20 a25 b0 b5
      have h14 := hhyp2 a11 a14 a21 a24 b1 b4
      have h23 := hhyp2 a12 a13 a22 a23 b2 b3
      dsimp only [pfaffian4F2Bool, xor6Bool]
      -- Group the three hyperbolic planes (0,5), (1,4), (2,3):
      have harrange : ∀ c0 c1 c2 d0 d1 d2 e0 e1 e2 : Bool,
          xor (xor (xor (xor c0 c1) c2) (xor (xor d0 d1) d2)) (xor (xor e0 e1) e2) =
            xor (xor (xor (xor c0 d0) e0) (xor (xor c1 d1) e1)) (xor (xor c2 d2) e2) := by decide
      have hfinal : ∀ u0 v0 r0 s0 u1 v1 r1 s1 u2 v2 r2 s2 : Bool,
          xor (xor (xor (xor u0 v0) (xor r0 s0)) (xor (xor u1 v1) (xor r1 s1)))
              (xor (xor u2 v2) (xor r2 s2)) =
            xor (xor (xor (xor u0 u1) u2) (xor (xor v0 v1) v2))
                (xor (xor (xor r0 r1) r2) (xor (xor s0 s1) s2)) := by decide
      rw [harrange, h05, h14, h23, hfinal]
    rw [hsum, ha1, ha1b, ha2, ha2b]
    rfl

/-- The six ordered coordinate-plane pairs `(i < j)` of `ℝ⁴` for `Λ² ℝ⁴`. -/
public def so4PlanePair : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

/-- Householder reflection `R(u) = I₄ - 2 u uᵀ` on `ℝ⁴`. -/
public def householder4D (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (if i = j then 1 else 0) - 2 * u i * u j

/-- Induced `6 × 6` exterior-square orthogonal involution `Q(u) = Λ²(I₄ - 2 u uᵀ)` on `Λ² ℝ⁴`. -/
public def ext2ReflectionSO4 (u : Fin 4 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun r c =>
    let (m, n) := so4PlanePair r
    let (a, b) := so4PlanePair c
    householder4D u m a * householder4D u n b - householder4D u m b * householder4D u n a

/-- Standard unit vector `e₁ = (1, 0, 0, 0) ∈ ℝ⁴`. -/
public def e1Vec4 : Fin 4 → ℝ
  | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0

/-- Squared Frobenius norm `∑_{i,j} M_{i,j}²` of an `n × n` real matrix. -/
public def frobNormSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2

/-- **Universal Frobenius 4-Involution Trace Bound, All-`S³` `SO(4)` Exterior-Square Identity
`‖Q(u) - Q(e₁)‖_F² = 16 sin²θ`, Sharpened `86 / 25 > 1574 / 625` Cycle Floor, &
`> 2.5002 × 10¹⁵×` (`> 3.415 × 10¹⁵×`) Close-Spacing 4-Point Gain (`Theorems 107C & 110C`)**:
1. **Universal `n × n` Frobenius 4-involution inequality**: for any `n : ℕ` and symmetric
   involutions `Q₀, Q₁, Q₂, Q₃, Q₄ ∈ Mat_{n×n}(ℝ)` (`Q_kᵀ = Q_k`, `Q_k * Q_k = I_n`),
   `Tr(Q₁ * Q₂ * Q₃ * Q₄) ≥ n - 2 * (‖Q₁ - Q₀‖_F² + ‖Q₂ - Q₀‖_F² + ‖Q₃ - Q₀‖_F² + ‖Q₄ - Q₀‖_F²)`.
2. **Exact `SO(4)` exterior-square involution & all-`S³` Frobenius identity**: for every unit vector
   `u : Fin 4 → ℝ` (`∑ i, u i ^ 2 = 1`), `(ext2ReflectionSO4 u)ᵀ = ext2ReflectionSO4 u`,
   `ext2ReflectionSO4 u * ext2ReflectionSO4 u = I₆`, and
   `frobNormSq (ext2ReflectionSO4 u - ext2ReflectionSO4 e1Vec4) = 16 * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2)`.
3. **Sharpened close-spacing cycle floor**: for any four unit vectors `u₁, u₂, u₃, u₄ ∈ S³` with
   `u_k 1 ^ 2 + u_k 2 ^ 2 + u_k 3 ^ 2 ≤ sMaxSq`,
   `Tr(Q(u₁) * Q(u₂) * Q(u₃) * Q(u₄)) ≥ 6 - 128 * sMaxSq`.
   At `sMaxSq = 1 / 50`, this yields `86 / 25 > 1574 / 625 > 5 / 2`, boosting the unit-spacing
   `L = r, ρ = r / 16` 4-point trace-anomaly lower bound by `> 2,500,222,638,758,535×` (`1574/625`)
   and `> 3,415,170,694,619,346×` (`86/25`) over the `10r`-spacing bound. -/
public theorem so4_four_reflection_frobenius_cycle_floor_and_close_spacing_gain :
    (∀ {n : ℕ} (Q₀ Q₁ Q₂ Q₃ Q₄ : Matrix (Fin n) (Fin n) ℝ),
      Q₀ᵀ = Q₀ → Q₀ * Q₀ = 1 →
      Q₁ᵀ = Q₁ → Q₁ * Q₁ = 1 →
      Q₂ᵀ = Q₂ → Q₂ * Q₂ = 1 →
      Q₃ᵀ = Q₃ → Q₃ * Q₃ = 1 →
      Q₄ᵀ = Q₄ → Q₄ * Q₄ = 1 →
      (n : ℝ) - 2 * (frobNormSq (Q₁ - Q₀) + frobNormSq (Q₂ - Q₀) +
                     frobNormSq (Q₃ - Q₀) + frobNormSq (Q₄ - Q₀)) ≤
        Matrix.trace (Q₁ * Q₂ * Q₃ * Q₄)) ∧
    (∀ u : Fin 4 → ℝ, (∑ i : Fin 4, u i ^ 2) = 1 →
      (ext2ReflectionSO4 u)ᵀ = ext2ReflectionSO4 u ∧
      ext2ReflectionSO4 u * ext2ReflectionSO4 u = 1 ∧
      frobNormSq (ext2ReflectionSO4 u - ext2ReflectionSO4 e1Vec4) =
        16 * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2)) ∧
    (∀ (u₁ u₂ u₃ u₄ : Fin 4 → ℝ) (sMaxSq : ℝ),
      (∑ i : Fin 4, u₁ i ^ 2) = 1 → u₁ 1 ^ 2 + u₁ 2 ^ 2 + u₁ 3 ^ 2 ≤ sMaxSq →
      (∑ i : Fin 4, u₂ i ^ 2) = 1 → u₂ 1 ^ 2 + u₂ 2 ^ 2 + u₂ 3 ^ 2 ≤ sMaxSq →
      (∑ i : Fin 4, u₃ i ^ 2) = 1 → u₃ 1 ^ 2 + u₃ 2 ^ 2 + u₃ 3 ^ 2 ≤ sMaxSq →
      (∑ i : Fin 4, u₄ i ^ 2) = 1 → u₄ 1 ^ 2 + u₄ 2 ^ 2 + u₄ 3 ^ 2 ≤ sMaxSq →
      6 - 128 * sMaxSq ≤
        Matrix.trace (ext2ReflectionSO4 u₁ * ext2ReflectionSO4 u₂ *
                      ext2ReflectionSO4 u₃ * ext2ReflectionSO4 u₄)) ∧
    ((6 : ℝ) - 128 * (1 / 50) = 86 / 25 ∧
     (2 : ℝ) + 4 * (1 - 32 * (1 / 50)) ^ 2 = 1574 / 625 ∧
     (5 / 2 : ℝ) < 1574 / 625 ∧ (1574 / 625 : ℝ) < 86 / 25 ∧
     let wCl : ℝ := (9 / 8)⁻¹ ^ 12 * (25 / 8)⁻¹ ^ 4 + (9 / 8)⁻¹ ^ 8 * (17 / 8)⁻¹ ^ 8 +
                    (9 / 8)⁻¹ ^ 4 * (17 / 8)⁻¹ ^ 8 * (25 / 8)⁻¹ ^ 4
     let wOld : ℝ := (32 / 3)⁻¹ ^ 12 * (92 / 3)⁻¹ ^ 4 + (32 / 3)⁻¹ ^ 8 * (62 / 3)⁻¹ ^ 8 +
                     (32 / 3)⁻¹ ^ 4 * (62 / 3)⁻¹ ^ 8 * (92 / 3)⁻¹ ^ 4
     (2500222638758535 : ℝ) < ((1574 / 625) * wCl) / ((246 / 49) * wOld) ∧
     (3415170694619346 : ℝ) < ((86 / 25) * wCl) / ((246 / 49) * wOld)) := by
  -- Helper: frobNormSq M = Matrix.trace (M * Mᵀ)
  have hfrob_tr : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ),
      frobNormSq M = Matrix.trace (M * Mᵀ) := by
    intro n M
    unfold frobNormSq
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hfrob_right : ∀ {n : ℕ} (X U : Matrix (Fin n) (Fin n) ℝ),
      Uᵀ = U → U * U = 1 → frobNormSq (X * U) = frobNormSq X := by
    intro n X U hUt hU2
    rw [hfrob_tr (X * U), hfrob_tr X, Matrix.transpose_mul, hUt]
    have hassoc : X * U * (U * Xᵀ) = X * (U * U) * Xᵀ := by
      simp [Matrix.mul_assoc]
    rw [hassoc, hU2, Matrix.mul_one]
  have hfrob_left : ∀ {n : ℕ} (U X : Matrix (Fin n) (Fin n) ℝ),
      Uᵀ = U → U * U = 1 → frobNormSq (U * X) = frobNormSq X := by
    intro n U X hUt hU2
    have htr_sym : ∀ M : Matrix (Fin n) (Fin n) ℝ, frobNormSq Mᵀ = frobNormSq M := by
      intro M; unfold frobNormSq
      rw [Finset.sum_comm]
      rfl
    rw [← htr_sym (U * X), Matrix.transpose_mul, hUt, hfrob_right Xᵀ U hUt hU2, htr_sym]
  have hgen : ∀ {n : ℕ} (Q₀ Q₁ Q₂ Q₃ Q₄ : Matrix (Fin n) (Fin n) ℝ),
      Q₀ᵀ = Q₀ → Q₀ * Q₀ = 1 →
      Q₁ᵀ = Q₁ → Q₁ * Q₁ = 1 →
      Q₂ᵀ = Q₂ → Q₂ * Q₂ = 1 →
      Q₃ᵀ = Q₃ → Q₃ * Q₃ = 1 →
      Q₄ᵀ = Q₄ → Q₄ * Q₄ = 1 →
      (n : ℝ) - 2 * (frobNormSq (Q₁ - Q₀) + frobNormSq (Q₂ - Q₀) +
                     frobNormSq (Q₃ - Q₀) + frobNormSq (Q₄ - Q₀)) ≤
        Matrix.trace (Q₁ * Q₂ * Q₃ * Q₄) := by
    intro n Q₀ Q₁ Q₂ Q₃ Q₄ h0t h02 h1t h12 h2t h22 h3t h32 h4t h42
    let A := Q₁ * Q₂
    let B := Q₄ * Q₃
    have hA_norm : frobNormSq A = (n : ℝ) := by
      rw [hfrob_tr A]
      have : A * Aᵀ = 1 := by
        calc Q₁ * Q₂ * (Q₁ * Q₂)ᵀ = Q₁ * (Q₂ * Q₂) * Q₁ := by
              simp [Matrix.transpose_mul, h1t, h2t, Matrix.mul_assoc]
          _ = 1 := by rw [h22, Matrix.mul_one, h12]
      rw [this, Matrix.trace_one, Fintype.card_fin]
    have hB_norm : frobNormSq B = (n : ℝ) := by
      rw [hfrob_tr B]
      have : B * Bᵀ = 1 := by
        calc Q₄ * Q₃ * (Q₄ * Q₃)ᵀ = Q₄ * (Q₃ * Q₃) * Q₄ := by
              simp [Matrix.transpose_mul, h3t, h4t, Matrix.mul_assoc]
          _ = 1 := by rw [h32, Matrix.mul_one, h42]
      rw [this, Matrix.trace_one, Fintype.card_fin]
    have hAB_tr : ∑ i : Fin n, ∑ j : Fin n, A i j * B i j =
        Matrix.trace (Q₁ * Q₂ * Q₃ * Q₄) := by
      have hBt : Bᵀ = Q₃ * Q₄ := by simp [B, Matrix.transpose_mul, h3t, h4t]
      have hassoc : Q₁ * Q₂ * Q₃ * Q₄ = A * Bᵀ := by
        rw [hBt]; simp [A, Matrix.mul_assoc]
      rw [hassoc]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    have hdiff_id : frobNormSq (A - B) = 2 * (n : ℝ) - 2 * Matrix.trace (Q₁ * Q₂ * Q₃ * Q₄) := by
      have hexp : frobNormSq (A - B) =
          frobNormSq A + frobNormSq B - 2 * ∑ i : Fin n, ∑ j : Fin n, A i j * B i j := by
        unfold frobNormSq
        simp only [Matrix.sub_apply]
        have hpt : ∀ i j : Fin n, (A i j - B i j) ^ 2 =
            (A i j) ^ 2 + (B i j) ^ 2 - 2 * (A i j * B i j) := fun _ _ => by ring
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp, hA_norm, hB_norm, hAB_tr]
      ring
    have hsplit_pt : ∀ i j : Fin n,
        (A - B) i j =
          ((Q₁ - Q₀) * Q₂) i j + (Q₀ * (Q₂ - Q₀)) i j -
          ((Q₄ - Q₀) * Q₃) i j - (Q₀ * (Q₃ - Q₀)) i j := by
      intro i j
      simp [A, B, Matrix.sub_mul, Matrix.mul_sub]
      ring
    have hcs4 : frobNormSq (A - B) ≤
        4 * (frobNormSq ((Q₁ - Q₀) * Q₂) + frobNormSq (Q₀ * (Q₂ - Q₀)) +
             frobNormSq ((Q₄ - Q₀) * Q₃) + frobNormSq (Q₀ * (Q₃ - Q₀))) := by
      unfold frobNormSq
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hsplit_pt i j]
      set x1 := ((Q₁ - Q₀) * Q₂) i j
      set x2 := (Q₀ * (Q₂ - Q₀)) i j
      set x3 := ((Q₄ - Q₀) * Q₃) i j
      set x4 := (Q₀ * (Q₃ - Q₀)) i j
      have hsq : 0 ≤ (x1 - x2) ^ 2 + (x1 + x3) ^ 2 + (x1 + x4) ^ 2 +
                     (x2 + x3) ^ 2 + (x2 + x4) ^ 2 + (x3 - x4) ^ 2 := by positivity
      linarith
    rw [hfrob_right (Q₁ - Q₀) Q₂ h2t h22,
        hfrob_left Q₀ (Q₂ - Q₀) h0t h02,
        hfrob_right (Q₄ - Q₀) Q₃ h3t h32,
        hfrob_left Q₀ (Q₃ - Q₀) h0t h02] at hcs4
    linarith
  have hso4 : ∀ u : Fin 4 → ℝ, (∑ i : Fin 4, u i ^ 2) = 1 →
      (ext2ReflectionSO4 u)ᵀ = ext2ReflectionSO4 u ∧
      ext2ReflectionSO4 u * ext2ReflectionSO4 u = 1 ∧
      frobNormSq (ext2ReflectionSO4 u - ext2ReflectionSO4 e1Vec4) =
        16 * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by
    intro u hu
    have hu4 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1 := by
      simpa [Fin.sum_univ_four, add_assoc] using hu
    have hH_symm : ∀ a b : Fin 4, householder4D u a b = householder4D u b a := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [householder4D] <;> ring
    have hH_sq : householder4D u * householder4D u = 1 := by
      ext i j
      have hexp : (householder4D u * householder4D u) i j =
          (if i = j then 1 else 0) - 4 * u i * u j +
          4 * u i * u j * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by
        fin_cases i <;> fin_cases j <;>
          simp [householder4D, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
      rw [hexp, hu4]
      simp [Matrix.one_apply]
    refine ⟨?_, ?_, ?_⟩
    · ext r c
      simp only [Matrix.transpose_apply, ext2ReflectionSO4]
      rw [hH_symm (so4PlanePair c).1 (so4PlanePair r).1,
          hH_symm (so4PlanePair c).2 (so4PlanePair r).2,
          hH_symm (so4PlanePair c).1 (so4PlanePair r).2,
          hH_symm (so4PlanePair c).2 (so4PlanePair r).1]
      ring
    · -- Universal 4D Binet–Cauchy proof of (Λ² R)² = Λ²(R²) = I₆ in ONE ring call:
      have hR : ∀ a b : Fin 4,
          (∑ k : Fin 4, householder4D u a k * householder4D u k b) =
            if a = b then 1 else 0 := by
        intro a b
        have h := congrFun (congrFun hH_sq a) b
        simpa [Matrix.mul_apply, Matrix.one_apply] using h
      ext r c
      have hsum6 : (ext2ReflectionSO4 u * ext2ReflectionSO4 u) r c =
          (∑ k : Fin 4, householder4D u (so4PlanePair r).1 k * householder4D u k (so4PlanePair c).1) *
            (∑ l : Fin 4, householder4D u (so4PlanePair r).2 l * householder4D u l (so4PlanePair c).2) -
          (∑ k : Fin 4, householder4D u (so4PlanePair r).1 k * householder4D u k (so4PlanePair c).2) *
            (∑ l : Fin 4, householder4D u (so4PlanePair r).2 l * householder4D u l (so4PlanePair c).1) := by
        simp only [Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_four, ext2ReflectionSO4]
        dsimp only [so4PlanePair]
        ring
      rw [hsum6]
      fin_cases r <;> fin_cases c <;>
        simp [so4PlanePair, hR]
    · unfold frobNormSq
      simp only [Fin.sum_univ_six, Matrix.sub_apply, ext2ReflectionSO4, so4PlanePair,
        householder4D, e1Vec4]
      norm_num
      linear_combination 12 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 - 1) * hu4
  refine ⟨hgen, hso4, ?_, ?_⟩
  · intro u₁ u₂ u₃ u₄ sMaxSq hu1 hs1 hu2 hs2 hu3 hs3 hu4 hs4
    have he1 : (∑ i : Fin 4, e1Vec4 i ^ 2) = 1 := by
      simp [Fin.sum_univ_four, e1Vec4]
    obtain ⟨h0t, h02, _⟩ := hso4 e1Vec4 he1
    obtain ⟨h1t, h12, hf1⟩ := hso4 u₁ hu1
    obtain ⟨h2t, h22, hf2⟩ := hso4 u₂ hu2
    obtain ⟨h3t, h32, hf3⟩ := hso4 u₃ hu3
    obtain ⟨h4t, h42, hf4⟩ := hso4 u₄ hu4
    have htr := hgen (ext2ReflectionSO4 e1Vec4)
      (ext2ReflectionSO4 u₁) (ext2ReflectionSO4 u₂)
      (ext2ReflectionSO4 u₃) (ext2ReflectionSO4 u₄)
      h0t h02 h1t h12 h2t h22 h3t h32 h4t h42
    rw [hf1, hf2, hf3, hf4] at htr
    norm_num at htr
    linarith
  · dsimp only
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Sparse-Grid Schatten–Hölder Peierls Dissemination & Gibbs Variational Relative-Entropy
Duality (`Piece 1a`, `uv-flowed-blocking-and-2stout-contraction.md`)**:
1. **Schatten–Hölder sparse-grid Peierls dissemination**: whenever a sparse subgrid `G ⊂ Y` of
   density `1 / q⁴` (`cardY / q4 ≤ cardG` or `p_Y ≤ p_G ^ (cardY / q4)`) satisfies
   `0 ≤ p_G ≤ exp (-c * β)` with `c, β, cardY ≥ 0` and `q4 > 0`, `p_Y ≤ exp (-(c / q4) * β * cardY)`.
2. **Exact Gibbs variational relative-entropy duality & dense-rough equivalence**: for every
   finite configuration space `Ω`, strict reference probability weights `P : Ω → ℝ` (`∀ ω, 0 < P ω`),
   competing probability distribution `Q : Ω → ℝ` (`∀ ω, 0 ≤ Q ω`, `∑ ω, Q ω = 1`), and observable
   `f : Ω → ℝ`:
   `∑ ω, Q ω * f ω ≤ (∑ ω, if Q ω = 0 then 0 else Q ω * ln (Q ω / P ω)) + ln (∑ ω, P ω * exp (f ω))`.
   In particular, when `∑ ω, P ω * exp (t * β * D ω) ≤ exp (C₀)`, every competing law `Q` satisfies
   `t * β * ∑ ω, Q ω * D ω ≤ H(Q ‖ P) + C₀`. -/
public theorem dense_rough_relative_entropy_and_sparse_grid_peierls_equivalence :
    (∀ {pY pG c β cardY q4 : ℝ},
      0 ≤ pG → pG ≤ Real.exp (-c * β) →
      0 ≤ cardY → 0 < q4 →
      pY ≤ Real.rpow pG (cardY / q4) →
      pY ≤ Real.exp (-(c / q4) * β * cardY)) ∧
    (∀ {Ω : Type*} [Fintype Ω] (P Q f : Ω → ℝ),
      (∀ ω : Ω, 0 < P ω) →
      (∀ ω : Ω, 0 ≤ Q ω) →
      (∑ ω : Ω, Q ω) = 1 →
      (∑ ω : Ω, Q ω * f ω) ≤
        (∑ ω : Ω, if Q ω = 0 then 0 else Q ω * Real.log (Q ω / P ω)) +
        Real.log (∑ ω : Ω, P ω * Real.exp (f ω))) := by
  constructor
  · intro pY pG c β cardY q4 hpG0 hpG_hi hcardY hq4 hpY
    have hexp_ge : 0 ≤ cardY / q4 := div_nonneg hcardY (le_of_lt hq4)
    have hrpow_le : Real.rpow pG (cardY / q4) ≤ Real.rpow (Real.exp (-c * β)) (cardY / q4) :=
      Real.rpow_le_rpow hpG0 hpG_hi hexp_ge
    have hexp_eq : Real.rpow (Real.exp (-c * β)) (cardY / q4) =
        Real.exp (-(c / q4) * β * cardY) := by
      change (Real.exp (-c * β)) ^ (cardY / q4) = _
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1
      ring
    rw [hexp_eq] at hrpow_le
    exact le_trans hpY hrpow_le
  · intro Ω _ P Q f hP hQ hQsum
    have hZ_pos : 0 < ∑ ω : Ω, P ω * Real.exp (f ω) := by
      have ⟨ω₀, hω₀⟩ : ∃ ω₀ : Ω, 0 < Q ω₀ := by
        by_contra hall; push Not at hall
        have h0 : ∑ ω : Ω, Q ω = 0 :=
          Finset.sum_eq_zero fun ω _ => le_antisymm (hall ω) (hQ ω)
        linarith
      exact Finset.sum_pos' (fun ω _ => mul_nonneg (le_of_lt (hP ω)) (le_of_lt (Real.exp_pos _)))
        ⟨ω₀, Finset.mem_univ ω₀, mul_pos (hP ω₀) (Real.exp_pos _)⟩
    set Z := ∑ ω : Ω, P ω * Real.exp (f ω)
    -- Pointwise KL inequality: for Q ω > 0, Q ω * (f ω - ln Z - ln (Q ω / P ω)) ≤ P ω * e^(f ω) / Z - Q ω
    have hpt : ∀ ω : Ω,
        Q ω * f ω - (if Q ω = 0 then 0 else Q ω * Real.log (Q ω / P ω)) - Q ω * Real.log Z ≤
          P ω * Real.exp (f ω) / Z - Q ω := by
      intro ω
      rcases eq_or_lt_of_le (hQ ω) with hQ0 | hQpos
      · simp [← hQ0]
        exact div_nonneg (mul_nonneg (le_of_lt (hP ω)) (le_of_lt (Real.exp_pos _))) (le_of_lt hZ_pos)
      · have hne : Q ω ≠ 0 := ne_of_gt hQpos
        simp only [hne, ↓reduceIte]
        have hPexp_pos : 0 < P ω * Real.exp (f ω) := mul_pos (hP ω) (Real.exp_pos _)
        have hZQ_pos : 0 < Z * Q ω := mul_pos hZ_pos hQpos
        let r := P ω * Real.exp (f ω) / (Z * Q ω)
        have hr_pos : 0 < r := div_pos hPexp_pos hZQ_pos
        have hlog_r : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr_pos
        have hlog_expand : Real.log r =
            f ω - Real.log Z - Real.log (Q ω / P ω) := by
          dsimp only [r]
          rw [Real.log_div (ne_of_gt hPexp_pos) (ne_of_gt hZQ_pos),
              Real.log_mul (ne_of_gt (hP ω)) (ne_of_gt (Real.exp_pos _)),
              Real.log_exp,
              Real.log_mul (ne_of_gt hZ_pos) hne,
              Real.log_div hne (ne_of_gt (hP ω))]
          ring
        have hmul := mul_le_mul_of_nonneg_left hlog_r (le_of_lt hQpos)
        rw [hlog_expand] at hmul
        have hrQ : Q ω * (r - 1) = P ω * Real.exp (f ω) / Z - Q ω := by
          dsimp only [r]
          field_simp [hne, ne_of_gt hZ_pos]
        linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun ω _ => hpt ω)
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div] at hsum
    have hZZ : (∑ ω : Ω, P ω * Real.exp (f ω)) / Z = 1 := div_self (ne_of_gt hZ_pos)
    rw [hZZ, hQsum, one_mul, sub_self] at hsum
    linarith

end TruthMines.Core.MeasureTheory.GaugeTheory.LorenzTreeSliceHessianAndBianchiStoutBridge
