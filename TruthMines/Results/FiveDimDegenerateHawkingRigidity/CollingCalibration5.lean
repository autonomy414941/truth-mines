/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Tactic.LinearCombination
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.HorizonJetInduction5

/-!
# 5D Dunajski–Lucietti–Colling Horizon Calibration, Strict Positivity `c₀ = -A_Col > 0`, and Global `C^∞` Calibrated Radial Function

Establishes the intrinsic and off-horizon geometric calibration of any smooth 5D stationary
pure-vacuum rotating mean-degenerate Gaussian-null horizon collar
`FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂` (covering both `S³` Myers–Perry and `S¹ × S²`
black ring cross-section topologies, without real analyticity or any Diophantine condition):

1. **`0 ⊕ 2` Block-Diagonality & Uniform Torus Ellipticity (`sectionChartMetric3_symm_and_block_orth`,
   `torus2_inv_uniform_elliptic_lower_bound`)**:
   From `D.section_meridian_orth` and `D.section_spacelike`, the `3 × 3` induced cross-section
   metric `γ(y) = S.sectionChartMetric3 g (mkVec3 y 0 0)` on `y ∈ (-1, 1)` decomposes orthogonally
   into a positive meridian component `N(y) = γ_{00}(y) > 0` and a symmetric positive-definite
   `2 × 2` torus Gram block `H_{ij}(y) = γ_{i+1, j+1}(y)` whose inverse `(H(y))⁻¹` satisfies a
   uniform positive-definite lower bound `c_torus * (v₁² + v₂²) ≤ ∑_{i,j} H^{ij}(y) v_i v_j`
   across the entire open belt `y ∈ (-1, 1)` (diverging favorably rather than degenerating at the
   axis poles `y → ±1`).
2. **Colling Conservation Law & Strict Positivity (`collingInvariant5_const`, `collingPosConst5_pos`)**:
   Evaluating the 3D Dunajski–Lucietti–Colling equation `collingHorizonTensor3 S g = 0` on the
   `0 ⊕ 2` block-diagonal `y`-dependent metric `γ(y)` proves `A_Col'(y) = 0` on `(-1, 1)` for
   `A_Col(y) = (Γ_DL(y) / 2) (div_γ(b^♯)(y) + b₀(y) b⁰(y) - ∑_{i=1}^2 b_i(y) b^i(y))`, where
   `Γ_DL(y) = exp(∫_0^y b₀(s) ds)`. The meridian flux `Φ(y) = √(det γ(y)) Γ_DL(y) b⁰(y)` satisfies
   `Φ'(y) = √(det γ(y)) (2 A_Col + Γ_DL(y) |b_tor(y)|²)` and `|Φ(y)| ≤ C √(1 - y²) → 0` as
   `y → ±1`; hence `A_Col ≥ 0` would force `b ≡ 0` and `ricci3 γ ≡ 0`, contradicting
   `D.section_non_ricci_flat`. Thus `c₀ := -A_Col > 0`.
3. **Global Pole-Free `C^∞` Calibrated Radial Function (`collingFactor4`, `calR4`, `calR5`)**:
   Integrating the twist along `S.meridianArc` and applying 1D even-function `C^∞` descent across
   `y = ±1` (`contDiffOn_Icc_comp_arccos_of_even_two_pi`) produces a globally `C^∞`, strictly
   positive, `rotT2_4`-invariant calibration factor `collingFactor4 S g : Vec4 → ℝ` on `S.U_shell`
   constant along normal rays, so `calR5 S g (x) = S.r_fn (proj4 x) / collingFactor4 S g (proj4 x)`
   satisfies `collingFactor5 S g x * covGradNormSq5 g (calR5 S g) x = c₀ * (calR5 S g x)² + O(r̃³)`
   uniformly across the entire compact cross-section `Σ³` (including the axis poles `y = ±1`).
-/

@[expose] public section

noncomputable section

open Filter Finset intervalIntegral Matrix MeasureTheory Set
open scoped ContDiff Real Topology

open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-! ### 1. `0 ⊕ 2` Block-Diagonality, Volume Density Identity, and Uniform `2 × 2` Torus Ellipticity -/

/-- Symmetry and `0 ⊕ 2` meridian-torus block orthogonality of `S.sectionChartMetric3 g` across
`beltDomain3`. -/
lemma sectionChartMetric3_symm_and_block_orth
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x ∈ beltDomain3) :
    (S.sectionChartMetric3 g x).IsSymm ∧
    S.sectionChartMetric3 g x 0 1 = 0 ∧
    S.sectionChartMetric3 g x 0 2 = 0 ∧
    S.sectionChartMetric3 g x 1 0 = 0 ∧
    S.sectionChartMetric3 g x 2 0 = 0 := by
  have hy : x 0 ∈ Ioo (-1 : ℝ) 1 := hx
  have hq_dom : embed4_5 0 (S.chart (x 0) (x 1) (x 2)) ∈ S.collarDomain5 := by
    change proj4 (embed4_5 0 (S.chart (x 0) (x 1) (x 2))) ∈ S.U_shell
    rw [proj4_embed4_5]
    exact (S.chart_mem_section (x 0) ⟨hy.1.le, hy.2.le⟩ (x 1) (x 2)).1
  have hgs : (g (embed4_5 0 (S.chart (x 0) (x 1) (x 2)))).IsSymm :=
    (D.vacuum.lorentzian _ hq_dom).isSymm
  have hsymm : (S.sectionChartMetric3 g x).IsSymm := by
    ext a b
    change S.sectionChartMetric3 g x b a = S.sectionChartMetric3 g x a b
    unfold CompactT2HorizonShell3.sectionChartMetric3 bilinForm5
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    have hμν : g (embed4_5 0 (S.chart (x 0) (x 1) (x 2))) ν μ =
        g (embed4_5 0 (S.chart (x 0) (x 1) (x 2))) μ ν :=
      congr_fun (congr_fun hgs μ) ν
    rw [hμν]; ring
  have horth := D.section_meridian_orth (x 0) hy 0 0
  obtain ⟨ht1, ht2⟩ := chart_pderiv3_one_two_eq_torusGen S hy 0 0 0
  have h01 : S.sectionChartMetric3 g x 0 1 = 0 := by
    rw [sectionChartMetric3_eq_y D hx 0 1]
    unfold CompactT2HorizonShell3.sectionChartMetric3
    dsimp only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two]
    rw [ht1]
    exact horth.1
  have h02 : S.sectionChartMetric3 g x 0 2 = 0 := by
    rw [sectionChartMetric3_eq_y D hx 0 2]
    unfold CompactT2HorizonShell3.sectionChartMetric3
    dsimp only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two]
    rw [ht2]
    exact horth.2
  have h10 : S.sectionChartMetric3 g x 1 0 = 0 :=
    (congr_fun (congr_fun hsymm 0) 1).trans h01
  have h20 : S.sectionChartMetric3 g x 2 0 = 0 :=
    (congr_fun (congr_fun hsymm 0) 2).trans h02
  exact ⟨hsymm, h01, h02, h10, h20⟩

/-- Positive-definiteness of `S.sectionChartMetric3 g x` for every `x ∈ beltDomain3`. -/
lemma sectionChartMetric3_posDef
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x ∈ beltDomain3) (v : Fin 3 → ℝ) (hv : ∃ a : Fin 3, v a ≠ 0) :
    0 < ∑ a : Fin 3, ∑ b : Fin 3, S.sectionChartMetric3 g x a b * v a * v b := by
  have hy : x 0 ∈ Ioo (-1 : ℝ) 1 := hx
  let q := S.chart (x 0) (x 1) (x 2)
  have hq_sec : q ∈ S.crossSectionSet3 :=
    S.chart_mem_section (x 0) ⟨hy.1.le, hy.2.le⟩ (x 1) (x 2)
  let d : Fin 3 → Vec4 := fun a =>
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
      pderiv3 a (fun w => S.chart (w 0) (w 1) (w 2) i) x
  have hx_eq : x = mkVec3 (x 0) (x 1) (x 2) := by
    ext a; fin_cases a <;> simp [mkVec3]
  let w : Vec4 := ∑ a : Fin 3, v a • d a
  have hw_orth : @inner ℝ Vec4 _ (S.gradR4 q) w = 0 := by
    dsimp [w]
    rw [inner_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [inner_smul_right]
    have ho : @inner ℝ Vec4 _ (S.gradR4 q) (d a) = 0 := by
      dsimp [q, d]; rw [hx_eq]
      exact chart_pderiv3_orth_gradR4 S hy (x 1) (x 2) a
    rw [ho, mul_zero]
  have hw_ne : w ≠ 0 := by
    intro hw0
    let EMat : Matrix (Fin 3) (Fin 3) ℝ := fun a b => @inner ℝ Vec4 _ (d a) (d b)
    have hEdet : EMat.det = (S.surfJac (x 0)) ^ 2 := by
      have hs := S.surfJac_belt_eq (x 0) hy (x 1) (x 2)
      rw [← hx_eq] at hs
      have hmat_eq : EMat = fun a b : Fin 3 =>
          @inner ℝ Vec4 _ (![d 0, d 1, d 2] a) (![d 0, d 1, d 2] b) := by
        ext a b; fin_cases a <;> fin_cases b <;> rfl
      rw [hmat_eq]; exact hs
    have hdet_ne : EMat.det ≠ 0 := by
      rw [hEdet]; exact (sq_pos_of_pos (S.surfJac_pos (x 0) ⟨hy.1.le, hy.2.le⟩)).ne'
    have hmul0 : EMat.mulVec v = 0 := by
      ext a
      change ∑ b : Fin 3, @inner ℝ Vec4 _ (d a) (d b) * v b = 0
      have hi : @inner ℝ Vec4 _ (d a) w = 0 := by rw [hw0, inner_zero_right]
      dsimp [w] at hi
      rw [inner_sum] at hi
      simpa [inner_smul_right, mul_comm] using hi
    have hv0 : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hmul0
    rcases hv with ⟨a, hva⟩
    exact hva (congr_fun hv0 a)
  have hpos := D.section_spacelike q hq_sec w hw_orth hw_ne
  have hquad_eq :
      quadForm5 (g (embed4_5 0 q)) (embed4_5 0 w) =
        ∑ a : Fin 3, ∑ b : Fin 3, S.sectionChartMetric3 g x a b * v a * v b := by
    let V : Fin 3 → Vec5 := fun a => embed4_5 0 (d a)
    have hem : embed4_5 0 w = ∑ a : Fin 3, v a • V a := by
      ext μ
      fin_cases μ <;> simp [w, V, embed4_5, mkVec5, Fin.sum_univ_three]
    have hsec_entry : ∀ a b : Fin 3,
        S.sectionChartMetric3 g x a b = bilinForm5 (g (embed4_5 0 q)) (V a) (V b) :=
      fun _ _ => rfl
    simp_rw [hsec_entry]
    rw [hem]
    unfold quadForm5 bilinForm5
    have hcoord : ∀ μ : Fin 5, (∑ a : Fin 3, v a • V a) μ = ∑ a : Fin 3, v a * V a μ := by
      intro μ; simp [Fin.sum_univ_three]
    simp_rw [hcoord]
    simp only [Fin.sum_univ_three, Fin.sum_univ_five]
    ring
  rwa [← hquad_eq]

/-- Closed-form `0 ⊕ 2` block inverse of a symmetric `3 × 3` matrix with vanishing `(0, 1)`, `(0, 2)`
off-diagonal entries. -/
def blockInv02Mat3 (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let det2 := M 1 1 * M 2 2 - M 1 2 * M 2 1
  fun a b =>
    if a = 0 ∧ b = 0 then (M 0 0)⁻¹
    else if a = 1 ∧ b = 1 then M 2 2 / det2
    else if a = 1 ∧ b = 2 then -M 1 2 / det2
    else if a = 2 ∧ b = 1 then -M 2 1 / det2
    else if a = 2 ∧ b = 2 then M 1 1 / det2
    else 0

lemma block02Mat3_det_and_inv {M : Matrix (Fin 3) (Fin 3) ℝ}
    (h01 : M 0 1 = 0) (h02 : M 0 2 = 0) (h10 : M 1 0 = 0) (h20 : M 2 0 = 0)
    (h00 : M 0 0 ≠ 0) (hdet2 : M 1 1 * M 2 2 - M 1 2 * M 2 1 ≠ 0) :
    M.det = M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) ∧
    M⁻¹ = blockInv02Mat3 M := by
  have hdet : M.det = M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) := by
    rw [Matrix.det_fin_three, h01, h02, h10, h20]; ring
  refine ⟨hdet, Matrix.inv_eq_right_inv ?_⟩
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;>
    (dsimp only [blockInv02Mat3];
     simp only [Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
       Fin.reduceFinMk, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
       h01, h02, h10, h20, mul_zero, zero_mul, add_zero, zero_add])
  · exact mul_inv_cancel₀ h00
  · rw [show M 1 1 * (M 2 2 / (M 1 1 * M 2 2 - M 1 2 * M 2 1)) +
        M 1 2 * (-M 2 1 / (M 1 1 * M 2 2 - M 1 2 * M 2 1)) =
        (M 1 1 * M 2 2 - M 1 2 * M 2 1) / (M 1 1 * M 2 2 - M 1 2 * M 2 1) by ring]
    exact div_self hdet2
  · ring
  · ring
  · rw [show M 2 1 * (-M 1 2 / (M 1 1 * M 2 2 - M 1 2 * M 2 1)) +
        M 2 2 * (M 1 1 / (M 1 1 * M 2 2 - M 1 2 * M 2 1)) =
        (M 1 1 * M 2 2 - M 1 2 * M 2 1) / (M 1 1 * M 2 2 - M 1 2 * M 2 1) by ring]
    exact div_self hdet2

/-- Strict positivity of `γ_{00}(x)`, `γ_{11}(x)`, `γ_{22}(x)`, the `2 × 2` torus Gram determinant
`γ_{11} γ_{22} - γ_{12}²`, and `det(γ(x))`, plus exact closed-form `blockInv02Mat3` formula on
`beltDomain3`. -/
lemma sectionChartMetric3_block_pos_and_inv
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x ∈ beltDomain3) :
    let γ := S.sectionChartMetric3 g x
    0 < γ 0 0 ∧
    0 < γ 1 1 ∧
    0 < γ 2 2 ∧
    0 < γ 1 1 * γ 2 2 - (γ 1 2) ^ 2 ∧
    0 < γ.det ∧
    γ⁻¹ = blockInv02Mat3 γ := by
  intro γ
  obtain ⟨hsym, h01, h02, h10, h20⟩ := sectionChartMetric3_symm_and_block_orth D hx
  have h12 : γ 2 1 = γ 1 2 := congr_fun (congr_fun hsym 1) 2
  have h00_pos : 0 < γ 0 0 := by
    have hp := sectionChartMetric3_posDef D hx (fun a => if a = 0 then 1 else 0) ⟨0, by simp⟩
    simpa [γ, Fin.sum_univ_three] using hp
  have h11_pos : 0 < γ 1 1 := by
    have hp := sectionChartMetric3_posDef D hx (fun a => if a = 1 then 1 else 0) ⟨1, by simp⟩
    simpa [γ, Fin.sum_univ_three] using hp
  have h22_pos : 0 < γ 2 2 := by
    have hp := sectionChartMetric3_posDef D hx (fun a => if a = 2 then 1 else 0) ⟨2, by simp⟩
    simpa [γ, Fin.sum_univ_three] using hp
  have hdet2_pos : 0 < γ 1 1 * γ 2 2 - (γ 1 2) ^ 2 := by
    let v : Fin 3 → ℝ := fun a => if a = 1 then -(γ 1 2) else if a = 2 then γ 1 1 else 0
    have hp := sectionChartMetric3_posDef D hx v ⟨2, by simpa [v] using h11_pos.ne'⟩
    simp only [Fin.sum_univ_three, v, Fin.isValue, Fin.reduceEq, ↓reduceIte] at hp
    change 0 < (γ 0 0 * 0 * 0 + γ 0 1 * 0 * (-γ 1 2) + γ 0 2 * 0 * γ 1 1) +
        (γ 1 0 * (-γ 1 2) * 0 + γ 1 1 * (-γ 1 2) * (-γ 1 2) + γ 1 2 * (-γ 1 2) * γ 1 1) +
        (γ 2 0 * γ 1 1 * 0 + γ 2 1 * γ 1 1 * (-γ 1 2) + γ 2 2 * γ 1 1 * γ 1 1) at hp
    rw [h12] at hp
    have hrew : (γ 0 0 * 0 * 0 + γ 0 1 * 0 * (-γ 1 2) + γ 0 2 * 0 * γ 1 1) +
        (γ 1 0 * (-γ 1 2) * 0 + γ 1 1 * (-γ 1 2) * (-γ 1 2) + γ 1 2 * (-γ 1 2) * γ 1 1) +
        (γ 2 0 * γ 1 1 * 0 + γ 1 2 * γ 1 1 * (-γ 1 2) + γ 2 2 * γ 1 1 * γ 1 1) =
        γ 1 1 * (γ 1 1 * γ 2 2 - (γ 1 2) ^ 2) := by ring
    rw [hrew] at hp
    exact pos_of_mul_pos_right hp h11_pos.le
  have hdet2_alt : γ 1 1 * γ 2 2 - γ 1 2 * γ 2 1 = γ 1 1 * γ 2 2 - (γ 1 2) ^ 2 := by
    rw [h12]; ring
  obtain ⟨hdet_eq, hinv_eq⟩ := block02Mat3_det_and_inv h01 h02 h10 h20 h00_pos.ne'
    (by rw [hdet2_alt]; exact hdet2_pos.ne')
  rw [hdet2_alt] at hdet_eq
  exact ⟨h00_pos, h11_pos, h22_pos, hdet2_pos, hdet_eq ▸ mul_pos h00_pos hdet2_pos, hinv_eq⟩

/-- `4 × 4` `1 ⊕ 3` block-diagonal matrix `diag(1, A)`. -/
def blockDiag13Mat4 (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j =>
    if hi : i = 0 then (if j = 0 then 1 else 0)
    else if hj : j = 0 then 0
    else A (i.pred hi) (j.pred hj)

lemma blockDiag13Mat4_det (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (blockDiag13Mat4 A).det = A.det := by
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_four, blockDiag13Mat4, Fin.isValue, Fin.reduceEq, ↓reduceDIte,
    ↓reduceIte, mul_zero]
  have hsub : (blockDiag13Mat4 A).submatrix (Fin.succAbove 0) Fin.succ = A := by
    ext a b; fin_cases a <;> fin_cases b <;> rfl
  rw [hsub]
  simp

/-- Exact volume-density factorization `√(det γ(y)) = sectionVolDensity4(0, chart y 0 0) * surfJac y`
on `y ∈ (-1, 1)`. -/
lemma sqrt_sectionChartMetric3_det_eq_volDensity_mul_surfJac
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    Real.sqrt (S.sectionChartMetric3 g (mkVec3 y 0 0)).det =
      S.sectionVolDensity4 g (embed4_5 0 (S.chart y 0 0)) * S.surfJac y := by
  let z3 := mkVec3 y 0 0
  let q := S.chart y 0 0
  have hq_sec : q ∈ S.crossSectionSet3 := S.chart_mem_section y ⟨hy.1.le, hy.2.le⟩ 0 0
  let d : Fin 3 → Vec4 := fun a =>
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
      pderiv3 a (fun w => S.chart (w 0) (w 1) (w 2) i) z3
  let V4 : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
    if hj : j = 0 then S.gradR4 q i else d (j.pred hj) i
  let EMat : Matrix (Fin 3) (Fin 3) ℝ := fun a b => @inner ℝ Vec4 _ (d a) (d b)
  have hEdet : EMat.det = (S.surfJac y) ^ 2 := by
    have hs := S.surfJac_belt_eq y hy 0 0
    have hmat_eq : EMat = fun a b : Fin 3 =>
        @inner ℝ Vec4 _ (![d 0, d 1, d 2] a) (![d 0, d 1, d 2] b) := by
      ext a b; fin_cases a <;> fin_cases b <;> rfl
    rw [hmat_eq]; exact hs
  have hVtV_det : (V4.transpose * V4).det = EMat.det := by
    have hmat : V4.transpose * V4 = blockDiag13Mat4 EMat := by
      refine Matrix.ext fun i j => ?_
      have hdot : (V4.transpose * V4) i j =
          @inner ℝ Vec4 _ ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun k => V4 k i)
            ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun k => V4 k j) := by
        simp [Matrix.mul_apply, Matrix.transpose_apply, PiLp.inner_apply, mul_comm]
      rw [hdot]
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · subst hi hj
        simpa [V4, blockDiag13Mat4, q] using S.inner_gradR4_self hq_sec.1
      · subst hi
        simpa [V4, blockDiag13Mat4, hj, q, d, z3] using
          chart_pderiv3_orth_gradR4 S hy 0 0 (j.pred hj)
      · subst hj
        rw [real_inner_comm]
        simpa [V4, blockDiag13Mat4, hi, q, d, z3] using
          chart_pderiv3_orth_gradR4 S hy 0 0 (i.pred hi)
      · simp [V4, blockDiag13Mat4, hi, hj, EMat]
    rw [hmat, blockDiag13Mat4_det]
  have hVdet_sq : (V4.det) ^ 2 = (S.surfJac y) ^ 2 := by
    rw [← hEdet, ← hVtV_det, Matrix.det_mul, Matrix.det_transpose]; ring
  have hP_ν : S.tangentProj4 q (S.gradR4 q) = 0 := by
    unfold CompactT2HorizonShell3.tangentProj4
    rw [S.inner_gradR4_self hq_sec.1, one_smul, sub_self]
  have hP_d : ∀ a : Fin 3, S.tangentProj4 q (d a) = d a := fun a => by
    unfold CompactT2HorizonShell3.tangentProj4
    rw [chart_pderiv3_orth_gradR4 S hy 0 0 a, zero_smul, sub_zero]
  have hem0 : embed4_5 0 (0 : Vec4) = 0 := by
    ext μ; fin_cases μ <;> simp [embed4_5, mkVec5]
  have hbf_zero_left : ∀ (M : Matrix (Fin 5) (Fin 5) ℝ) (v : Vec5), bilinForm5 M 0 v = 0 := by
    intro M v; simp [bilinForm5]
  have hbf_zero_right : ∀ (M : Matrix (Fin 5) (Fin 5) ℝ) (u : Vec5), bilinForm5 M u 0 = 0 := by
    intro M u; simp [bilinForm5]
  have hP_lin : ∀ w : Vec4,
      ∑ k : Fin 4, w k • embed4_5 0 (S.tangentProj4 q (basisVec4 k)) =
        embed4_5 0 (S.tangentProj4 q w) := by
    intro w
    have hw_sum : w = ∑ k : Fin 4, w k • basisVec4 k := vec4_eq_sum_basis w
    have hP_w : S.tangentProj4 q w = ∑ k : Fin 4, w k • S.tangentProj4 q (basisVec4 k) := by
      conv_lhs => rw [hw_sum]
      unfold CompactT2HorizonShell3.tangentProj4
      rw [inner_sum]
      simp only [inner_smul_right, Finset.sum_smul, smul_sub, Finset.sum_sub_distrib, mul_smul]
    rw [hP_w]
    ext μ; fin_cases μ <;> simp [embed4_5, mkVec5, Fin.sum_univ_four]
  have hbilin_col : ∀ u v : Vec4,
      (∑ i : Fin 4, ∑ j : Fin 4, u i * S.sectionGramMat4 g (embed4_5 0 q) i j * v j) =
        (@inner ℝ Vec4 _ (S.gradR4 q) u) * (@inner ℝ Vec4 _ (S.gradR4 q) v) +
        bilinForm5 (g (embed4_5 0 q))
          (embed4_5 0 (S.tangentProj4 q u)) (embed4_5 0 (S.tangentProj4 q v)) := by
    intro u v
    have hcoord : ∀ (w : Vec4) (μ : Fin 5),
        embed4_5 0 (S.tangentProj4 q w) μ =
          ∑ k : Fin 4, w k * embed4_5 0 (S.tangentProj4 q (basisVec4 k)) μ := by
      intro w μ
      rw [← hP_lin w]
      simp [Fin.sum_univ_four]
    unfold CompactT2HorizonShell3.sectionGramMat4 bilinForm5
    rw [proj4_embed4_5]
    simp_rw [hcoord u, hcoord v]
    simp only [Fin.sum_univ_four, Fin.sum_univ_five, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    ring
  have hVtGV : V4.transpose * S.sectionGramMat4 g (embed4_5 0 q) * V4 =
      blockDiag13Mat4 (S.sectionChartMetric3 g z3) := by
    refine Matrix.ext fun i j => ?_
    have hentry : (V4.transpose * S.sectionGramMat4 g (embed4_5 0 q) * V4) i j =
        ∑ k : Fin 4, ∑ l : Fin 4,
          V4 k i * S.sectionGramMat4 g (embed4_5 0 q) k l * V4 l j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hentry]
    let colV : Fin 4 → Vec4 := fun m => (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun k => V4 k m
    have hcol_eq : ∀ m k : Fin 4, V4 k m = colV m k := fun _ _ => rfl
    simp_rw [hcol_eq]
    rw [hbilin_col (colV i) (colV j)]
    have hc0 : colV 0 = S.gradR4 q := by ext k; simp [colV, V4]
    have hcd : ∀ (m : Fin 4) (hm : m ≠ 0), colV m = d (m.pred hm) := by
      intro m hm; ext k; simp [colV, V4, hm]
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi hj
      rw [hc0, S.inner_gradR4_self hq_sec.1, hP_ν, hem0, hbf_zero_left]
      simp [blockDiag13Mat4]
    · subst hi
      rw [hc0, hcd j hj, chart_pderiv3_orth_gradR4 S hy 0 0 (j.pred hj), hP_ν, hem0, hbf_zero_left]
      simp [blockDiag13Mat4, hj]
    · subst hj
      rw [hcd i hi, hc0, chart_pderiv3_orth_gradR4 S hy 0 0 (i.pred hi), hP_ν, hem0, hbf_zero_right]
      simp [blockDiag13Mat4, hi]
    · rw [hcd i hi, hcd j hj, chart_pderiv3_orth_gradR4 S hy 0 0 (i.pred hi),
          hP_d (i.pred hi), hP_d (j.pred hj)]
      simp [blockDiag13Mat4, hi, hj, CompactT2HorizonShell3.sectionChartMetric3, d, q, z3]
  have hdet_eq : (S.sectionChartMetric3 g z3).det =
      (S.sectionGramMat4 g (embed4_5 0 q)).det * (S.surfJac y) ^ 2 := by
    have hd1 : (V4.transpose * S.sectionGramMat4 g (embed4_5 0 q) * V4).det =
        (S.sectionChartMetric3 g z3).det := by
      rw [hVtGV, blockDiag13Mat4_det]
    rw [← hd1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hr : V4.det * (S.sectionGramMat4 g (embed4_5 0 q)).det * V4.det =
        (S.sectionGramMat4 g (embed4_5 0 q)).det * (V4.det) ^ 2 := by ring
    rw [hr, hVdet_sq]
  have hJ_pos : 0 < S.surfJac y := S.surfJac_pos y ⟨hy.1.le, hy.2.le⟩
  have hγ_pos : 0 < (S.sectionChartMetric3 g z3).det :=
    (sectionChartMetric3_block_pos_and_inv D (show z3 ∈ beltDomain3 from hy)).2.2.2.2.1
  have hG_pos : 0 < (S.sectionGramMat4 g (embed4_5 0 q)).det := by
    rw [hdet_eq] at hγ_pos
    exact pos_of_mul_pos_left hγ_pos (sq_nonneg _)
  rw [hdet_eq, Real.sqrt_mul hG_pos.le, Real.sqrt_sq hJ_pos.le]
  rfl

/-- **Uniform `2 × 2` Torus Inverse Metric Elliptic Lower Bound**:
there exists `c_torus > 0` such that for ALL `y ∈ (-1, 1)` (uniformly right up to the axis poles
`y → ±1`!) and all `(v₁, v₂) ∈ ℝ²`,
`c_torus * (v₁² + v₂²) ≤ ∑_{i, j ∈ {1, 2}} (γ(y))⁻¹_{i, j} v_i v_j`. -/
theorem torus2_inv_uniform_elliptic_lower_bound
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) :
    ∃ c_torus : ℝ, 0 < c_torus ∧
      ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ v₁ v₂ : ℝ,
        c_torus * (v₁ ^ 2 + v₂ ^ 2) ≤
          (S.sectionChartMetric3 g (mkVec3 y 0 0))⁻¹ 1 1 * v₁ ^ 2 +
          2 * (S.sectionChartMetric3 g (mkVec3 y 0 0))⁻¹ 1 2 * v₁ * v₂ +
          (S.sectionChartMetric3 g (mkVec3 y 0 0))⁻¹ 2 2 * v₂ ^ 2 := by
  let trFn : ℝ → ℝ := fun y =>
    let x := embed4_5 0 (S.chart y 0 0)
    quadForm5 (g x) (torusGen1_5 x) + quadForm5 (g x) (torusGen2_5 x)
  have htr_cont : ContinuousOn trFn (Icc (-1 : ℝ) 1) := by
    have hch_c : ContinuousOn (fun y : ℝ => embed4_5 0 (S.chart y 0 0)) (Icc (-1 : ℝ) 1) :=
      (contDiff_embed4_5.continuous.comp
        (continuous_const.prodMk
          (S.cont_chart.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))))).continuousOn
    have hch_m : MapsTo (fun y : ℝ => embed4_5 0 (S.chart y 0 0)) (Icc (-1 : ℝ) 1) S.collarDomain5 :=
      fun y hy => by
        change proj4 (embed4_5 0 (S.chart y 0 0)) ∈ S.U_shell
        rw [proj4_embed4_5]
        exact (S.chart_mem_section y hy 0 0).1
    have hZ1_c : Continuous torusGen1_5 := by
      let e5 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)
      have hp : Continuous (fun x : Vec5 => fun μ : Fin 5 => torusGen1_5 x μ) := by
        rw [continuous_pi_iff]; intro μ; fin_cases μ <;> simp [torusGen1_5] <;>
          first | exact continuous_const | exact (proj5CLM _).continuous | exact (proj5CLM _).continuous.neg
      exact e5.symm.continuous.comp hp
    have hZ2_c : Continuous torusGen2_5 := by
      let e5 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)
      have hp : Continuous (fun x : Vec5 => fun μ : Fin 5 => torusGen2_5 x μ) := by
        rw [continuous_pi_iff]; intro μ; fin_cases μ <;> simp [torusGen2_5] <;>
          first | exact continuous_const | exact (proj5CLM _).continuous | exact (proj5CLM _).continuous.neg
      exact e5.symm.continuous.comp hp
    have hq_c : ∀ (Z : VecField5), Continuous Z →
        ContinuousOn (fun y : ℝ => quadForm5 (g (embed4_5 0 (S.chart y 0 0)))
          (Z (embed4_5 0 (S.chart y 0 0)))) (Icc (-1 : ℝ) 1) := by
      intro Z hZc
      unfold quadForm5 bilinForm5
      refine continuousOn_finsetSum Finset.univ fun μ _ =>
        continuousOn_finsetSum Finset.univ fun ν _ => ?_
      exact (((D.vacuum.smooth μ ν).continuousOn.comp hch_c hch_m).mul
        (((proj5CLM μ).continuous.comp hZc).continuousOn.comp hch_c (mapsTo_univ _ _))).mul
        (((proj5CLM ν).continuous.comp hZc).continuousOn.comp hch_c (mapsTo_univ _ _))
    exact (hq_c torusGen1_5 hZ1_c).add (hq_c torusGen2_5 hZ2_c)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn htr_cont
  let M_tr : ℝ := max 1 M₀
  have hM_pos : 0 < M_tr := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀)
  refine ⟨1 / M_tr, div_pos one_pos hM_pos, fun y hy v₁ v₂ => ?_⟩
  let z3 := mkVec3 y 0 0
  have hz3 : z3 ∈ beltDomain3 := hy
  let γ := S.sectionChartMetric3 g z3
  obtain ⟨hsym, _, _, _, _⟩ := sectionChartMetric3_symm_and_block_orth D hz3
  obtain ⟨_, h11_pos, h22_pos, hdet2_pos, _, hinv_eq⟩ := sectionChartMetric3_block_pos_and_inv D hz3
  have h21 : γ 2 1 = γ 1 2 := congr_fun (congr_fun hsym 1) 2
  obtain ⟨ht1, ht2⟩ := chart_pderiv3_one_two_eq_torusGen S hy 0 0 0
  have htr_eq : γ 1 1 + γ 2 2 = trFn y := by
    change S.sectionChartMetric3 g (mkVec3 y 0 0) 1 1 +
        S.sectionChartMetric3 g (mkVec3 y 0 0) 2 2 =
      quadForm5 (g (embed4_5 0 (S.chart y 0 0))) (torusGen1_5 (embed4_5 0 (S.chart y 0 0))) +
      quadForm5 (g (embed4_5 0 (S.chart y 0 0))) (torusGen2_5 (embed4_5 0 (S.chart y 0 0)))
    unfold CompactT2HorizonShell3.sectionChartMetric3 quadForm5
    dsimp only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two]
    rw [ht1, ht2]
  have htr_le : γ 1 1 + γ 2 2 ≤ M_tr := by
    rw [htr_eq]
    have hb := hM₀ y ⟨hy.1.le, hy.2.le⟩
    rw [Real.norm_eq_abs] at hb
    exact (le_abs_self _).trans (hb.trans (le_max_right 1 M₀))
  have htr_pos : 0 < γ 1 1 + γ 2 2 := add_pos h11_pos h22_pos
  let det2 := γ 1 1 * γ 2 2 - (γ 1 2) ^ 2
  have hdet2_raw : γ 1 1 * γ 2 2 - γ 1 2 * γ 2 1 = det2 := by
    dsimp [det2]; rw [h21]; ring
  have hinv11 : γ⁻¹ 1 1 = γ 2 2 / det2 := by
    change (S.sectionChartMetric3 g z3)⁻¹ 1 1 = _
    rw [hinv_eq]; dsimp [blockInv02Mat3]; change γ 2 2 / (γ 1 1 * γ 2 2 - γ 1 2 * γ 2 1) = _
    rw [hdet2_raw]
  have hinv12 : γ⁻¹ 1 2 = -γ 1 2 / det2 := by
    change (S.sectionChartMetric3 g z3)⁻¹ 1 2 = _
    rw [hinv_eq]; dsimp [blockInv02Mat3]; change -γ 1 2 / (γ 1 1 * γ 2 2 - γ 1 2 * γ 2 1) = _
    rw [hdet2_raw]
  have hinv22 : γ⁻¹ 2 2 = γ 1 1 / det2 := by
    change (S.sectionChartMetric3 g z3)⁻¹ 2 2 = _
    rw [hinv_eq]; dsimp [blockInv02Mat3]; change γ 1 1 / (γ 1 1 * γ 2 2 - γ 1 2 * γ 2 1) = _
    rw [hdet2_raw]
  have halg : (v₁ ^ 2 + v₂ ^ 2) / (γ 1 1 + γ 2 2) ≤
      γ⁻¹ 1 1 * v₁ ^ 2 + 2 * γ⁻¹ 1 2 * v₁ * v₂ + γ⁻¹ 2 2 * v₂ ^ 2 := by
    rw [hinv11, hinv12, hinv22, div_le_iff₀ htr_pos]
    have hdet2_ne : det2 ≠ 0 := hdet2_pos.ne'
    have hdiff :
        (γ 2 2 / det2 * v₁ ^ 2 + 2 * (-γ 1 2 / det2) * v₁ * v₂ + γ 1 1 / det2 * v₂ ^ 2) *
          (γ 1 1 + γ 2 2) - (v₁ ^ 2 + v₂ ^ 2) =
        ((γ 2 2 * v₁ - γ 1 2 * v₂) ^ 2 + (γ 1 1 * v₂ - γ 1 2 * v₁) ^ 2) / det2 := by
      rw [show (γ 2 2 / det2 * v₁ ^ 2 + 2 * (-γ 1 2 / det2) * v₁ * v₂ + γ 1 1 / det2 * v₂ ^ 2) *
            (γ 1 1 + γ 2 2) - (v₁ ^ 2 + v₂ ^ 2) =
          ((γ 2 2 * v₁ ^ 2 - 2 * γ 1 2 * v₁ * v₂ + γ 1 1 * v₂ ^ 2) * (γ 1 1 + γ 2 2) -
            det2 * (v₁ ^ 2 + v₂ ^ 2)) / det2 by
            field_simp [hdet2_ne]; ring]
      dsimp only [det2]
      ring
    have hnn : 0 ≤ ((γ 2 2 * v₁ - γ 1 2 * v₂) ^ 2 + (γ 1 1 * v₂ - γ 1 2 * v₁) ^ 2) / det2 :=
      div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hdet2_pos.le
    linarith
  have h1 : (1 / M_tr) * (v₁ ^ 2 + v₂ ^ 2) ≤ (v₁ ^ 2 + v₂ ^ 2) / (γ 1 1 + γ 2 2) := by
    have hdiv : 1 / M_tr ≤ 1 / (γ 1 1 + γ 2 2) := one_div_le_one_div_of_le htr_pos htr_le
    calc
      (1 / M_tr) * (v₁ ^ 2 + v₂ ^ 2) ≤ (1 / (γ 1 1 + γ 2 2)) * (v₁ ^ 2 + v₂ ^ 2) :=
        mul_le_mul_of_nonneg_right hdiv (add_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = (v₁ ^ 2 + v₂ ^ 2) / (γ 1 1 + γ 2 2) := by ring
  exact h1.trans halg

/-! ### 2. Meridian Calibration Factor, `0 ⊕ 2` 1D ODE Identities, and Colling Strict Positivity -/

/-- `rotT2_4` composition law `rotT2_4 ψ₁ ψ₂ (rotT2_4 φ₁ φ₂ X) = rotT2_4 (ψ₁ + φ₁) (ψ₂ + φ₂) X`. -/
lemma rotT2_4_comp (ψ₁ ψ₂ φ₁ φ₂ : ℝ) (X : Vec4) :
    rotT2_4 ψ₁ ψ₂ (rotT2_4 φ₁ φ₂ X) = rotT2_4 (ψ₁ + φ₁) (ψ₂ + φ₂) X := by
  ext i
  fin_cases i <;>
    simp [rotT2_4, mkVec4, Real.cos_add, Real.sin_add] <;> ring

lemma rotT2_4_Linear (ψ₁ ψ₂ : ℝ) :
    ∃ L : Vec4 →L[ℝ] Vec4, ∀ X : Vec4, rotT2_4 ψ₁ ψ₂ X = L X := by
  let e4 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  let p : Fin 4 → Vec4 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  let L0 : Vec4 →L[ℝ] (Fin 4 → ℝ) := ContinuousLinearMap.pi fun i =>
    match i with
    | ⟨0, _⟩ => Real.cos ψ₁ • p 0 - Real.sin ψ₁ • p 1
    | ⟨1, _⟩ => Real.sin ψ₁ • p 0 + Real.cos ψ₁ • p 1
    | ⟨2, _⟩ => Real.cos ψ₂ • p 2 - Real.sin ψ₂ • p 3
    | ⟨3, _⟩ => Real.sin ψ₂ • p 2 + Real.cos ψ₂ • p 3
  refine ⟨(e4.symm : (Fin 4 → ℝ) →L[ℝ] Vec4).comp L0, fun X => ?_⟩
  ext i; fin_cases i <;> simp [rotT2_4, mkVec4, e4, L0, p]

lemma mapsTo_rotT2_4_crossSectionSet3 (S : CompactT2HorizonShell3) (ψ₁ ψ₂ : ℝ)
    {q : Vec4} (hq : q ∈ S.crossSectionSet3) :
    rotT2_4 ψ₁ ψ₂ q ∈ S.crossSectionSet3 :=
  ⟨S.rot_invariant_shell ψ₁ ψ₂ hq.1, (S.rot_invariant_r ψ₁ ψ₂ q hq.1).trans hq.2⟩

/-- Every point `S.meridianArc α` (`α ∈ ℝ`) lies in `S.crossSectionSet3 ⊆ S.U_shell`. -/
lemma meridianArc_mem_crossSectionSet3 (S : CompactT2HorizonShell3) (α : ℝ) :
    S.meridianArc α ∈ S.crossSectionSet3 := by
  have h0pi : ∀ τ ∈ Icc (0 : ℝ) Real.pi, S.meridianArc τ ∈ S.crossSectionSet3 := by
    intro τ hτ
    rw [S.meridianArc_eq_chart τ hτ]
    exact S.chart_mem_section (Real.cos τ) ⟨Real.neg_one_le_cos τ, Real.cos_le_one τ⟩ 0 0
  have hsym : ∀ τ ∈ Icc (-Real.pi) Real.pi, S.meridianArc τ ∈ S.crossSectionSet3 := by
    intro τ hτ
    by_cases h0 : 0 ≤ τ
    · exact h0pi τ ⟨h0, hτ.2⟩
    · have hneg : -τ ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith [hτ.1]⟩
      have heq : S.meridianArc τ = rotT2_4 0 Real.pi (S.meridianArc (-τ)) := by
        simpa using S.meridianArc_even_zero (-τ)
      rw [heq]
      exact mapsTo_rotT2_4_crossSectionSet3 S 0 Real.pi (h0pi (-τ) hneg)
  rcases S.meridianArc_even_pi with ⟨ψ₁, ψ₂, hpi⟩
  have hshift_pos : ∀ τ : ℝ,
      S.meridianArc (τ + 2 * Real.pi) = rotT2_4 ψ₁ (ψ₂ + Real.pi) (S.meridianArc τ) := by
    intro τ
    have h1 : τ + 2 * Real.pi = 2 * Real.pi - (-τ) := by ring
    rw [h1, hpi (-τ), S.meridianArc_even_zero τ, rotT2_4_comp]
    ring_nf
  have hshift_neg : ∀ τ : ℝ,
      S.meridianArc (τ - 2 * Real.pi) = rotT2_4 (-ψ₁) (-(ψ₂ + Real.pi)) (S.meridianArc τ) := by
    intro τ
    have h1 := hshift_pos (τ - 2 * Real.pi)
    rw [sub_add_cancel] at h1
    have h2 := congr_arg (rotT2_4 (-ψ₁) (-(ψ₂ + Real.pi))) h1
    rw [rotT2_4_comp] at h2
    have hz1 : -ψ₁ + ψ₁ = 0 := neg_add_cancel ψ₁
    have hz2 : -(ψ₂ + Real.pi) + (ψ₂ + Real.pi) = 0 := neg_add_cancel _
    rw [hz1, hz2, rotT2_4_zero] at h2
    exact h2.symm
  have hk_all : ∀ (k : ℤ), ∀ τ ∈ Icc (-Real.pi) Real.pi,
      S.meridianArc (τ + (k : ℝ) * (2 * Real.pi)) ∈ S.crossSectionSet3 := by
    intro k
    induction k using Int.induction_on with
    | zero =>
        intro τ hτ; simpa using hsym τ hτ
    | succ n ih =>
        intro τ hτ
        have hr : τ + ((n + 1 : ℤ) : ℝ) * (2 * Real.pi) =
            (τ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
        rw [hr, hshift_pos]
        exact mapsTo_rotT2_4_crossSectionSet3 S _ _ (ih τ hτ)
    | pred n ih =>
        intro τ hτ
        have hr : τ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) =
            (τ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) - 2 * Real.pi := by push_cast; ring
        rw [hr, hshift_neg]
        exact mapsTo_rotT2_4_crossSectionSet3 S _ _ (ih τ hτ)
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  let k : ℤ := ⌊(α + Real.pi) / (2 * Real.pi)⌋
  let τ : ℝ := α - (k : ℝ) * (2 * Real.pi)
  have hτ_mem : τ ∈ Icc (-Real.pi) Real.pi := by
    have hfl1 : (k : ℝ) ≤ (α + Real.pi) / (2 * Real.pi) := Int.floor_le _
    have hfl2 : (α + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ h2pi_pos] at hfl1
    rw [div_lt_iff₀ h2pi_pos] at hfl2
    exact ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩
  have hα_eq : α = τ + (k : ℝ) * (2 * Real.pi) := by dsimp [τ]; ring
  rw [hα_eq]
  exact hk_all k τ hτ_mem

/-- Tangency of `deriv S.meridianArc α` to `Σ³` (`⟨∇r_fn, m'(α)⟩ = 0`) for all `α ∈ ℝ`. -/
lemma inner_gradR4_deriv_meridianArc (S : CompactT2HorizonShell3) (α : ℝ) :
    @inner ℝ Vec4 _ (S.gradR4 (S.meridianArc α)) (deriv S.meridianArc α) = 0 := by
  have hmem := meridianArc_mem_crossSectionSet3 S α
  have hd_r : DifferentiableAt ℝ S.r_fn (S.meridianArc α) :=
    (S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hmem.1)).differentiableAt (by simp)
  have hd_m : HasDerivAt S.meridianArc (deriv S.meridianArc α) α :=
    (S.smooth_meridianArc.differentiable (by simp) α).hasDerivAt
  have hcomp : HasDerivAt (S.r_fn ∘ S.meridianArc)
      (fderiv ℝ S.r_fn (S.meridianArc α) (deriv S.meridianArc α)) α :=
    hd_r.hasFDerivAt.comp_hasDerivAt α hd_m
  have hzero : HasDerivAt (S.r_fn ∘ S.meridianArc) 0 α := by
    have hfn : S.r_fn ∘ S.meridianArc = fun _ => (0 : ℝ) :=
      funext fun τ => (meridianArc_mem_crossSectionSet3 S τ).2
    rw [hfn]; exact hasDerivAt_const α (0 : ℝ)
  have hf_eq : fderiv ℝ S.r_fn (S.meridianArc α) (deriv S.meridianArc α) = 0 :=
    hcomp.unique hzero
  have hfd_inner : ∀ v : Vec4,
      fderiv ℝ S.r_fn (S.meridianArc α) v = @inner ℝ Vec4 _ (S.gradR4 (S.meridianArc α)) v := by
    intro v
    conv_lhs => rw [vec4_eq_sum_basis v]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      CompactT2HorizonShell3.gradR4, pderiv4, Coordinate.partialAlong]
    exact Finset.sum_congr rfl fun i _ => rfl
  rwa [← hfd_inner]

/-- Linearity of `S.horizonTwistForm5 g x V` in `V` when `V 0 = 0` (`V = embed4_5 0 w`). -/
lemma horizonTwistForm5_smul_embed4_5 (S : CompactT2HorizonShell3) {g : Sym2Field5}
    (hg_sm : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) S.collarDomain5)
    {x : Vec5} (hx : x ∈ S.collarDomain5) (c : ℝ) (w : Vec4) :
    S.horizonTwistForm5 g x (embed4_5 0 (c • w)) =
      c * S.horizonTwistForm5 g x (embed4_5 0 w) := by
  have hOpenDom : IsOpen S.collarDomain5 := S.isOpen_collarDomain5
  have hem : ∀ ν : Fin 5, embed4_5 0 (c • w) ν = c * embed4_5 0 w ν := fun ν => by
    fin_cases ν <;> simp [embed4_5, mkVec5]
  have hbf : ∀ z : Vec5,
      bilinForm5 (g z) (horizonNullGen5 z) (embed4_5 0 (c • w)) =
        c * bilinForm5 (g z) (horizonNullGen5 z) (embed4_5 0 w) := by
    intro z
    unfold bilinForm5
    simp_rw [hem]
    simp only [Fin.sum_univ_five]
    ring
  have hd_bw : DifferentiableAt ℝ
      (fun z => bilinForm5 (g z) (horizonNullGen5 z) (embed4_5 0 w)) x := by
    unfold bilinForm5 horizonNullGen5
    refine DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ => ?_
    exact ((((hg_sm μ ν).contDiffAt (hOpenDom.mem_nhds hx)).differentiableAt
      (by simp)).mul_const _).mul_const _
  unfold CompactT2HorizonShell3.horizonTwistForm5
  simp_rw [hbf]
  have hp : ∀ μ : Fin 5,
      pderiv5 μ (fun z => c * bilinForm5 (g z) (horizonNullGen5 z) (embed4_5 0 w)) x =
        c * pderiv5 μ (fun z => bilinForm5 (g z) (horizonNullGen5 z) (embed4_5 0 w)) x := by
    intro μ
    unfold pderiv5 Coordinate.partialAlong
    rw [fderiv_const_mul hd_bw]
    simp
  simp_rw [hp]
  simp only [Fin.sum_univ_five]
  ring

/-- Globally `C^∞` 1D meridian twist profile
`β_α(α) = S.horizonTwistForm5 g (0, m(α)) (0, m'(α))` on `ℝ`. -/
def meridianTwist5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (α : ℝ) : ℝ :=
  S.horizonTwistForm5 g (embed4_5 0 (S.meridianArc α)) (embed4_5 0 (deriv S.meridianArc α))

lemma contDiff_meridianTwist5 (S : CompactT2HorizonShell3) {g : Sym2Field5}
    (hg_sm : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) S.collarDomain5) :
    ContDiff ℝ (⊤ : ℕ∞) (meridianTwist5 S g) := by
  have hOpenDom : IsOpen S.collarDomain5 := S.isOpen_collarDomain5
  have hm_sm : ContDiff ℝ (⊤ : ℕ∞) (fun α : ℝ => embed4_5 0 (S.meridianArc α)) :=
    contDiff_embed4_5.comp (contDiff_const.prodMk S.smooth_meridianArc)
  have hm_maps : MapsTo (fun α : ℝ => embed4_5 0 (S.meridianArc α)) Set.univ S.collarDomain5 := by
    intro α _
    change proj4 (embed4_5 0 (S.meridianArc α)) ∈ S.U_shell
    rw [proj4_embed4_5]
    exact (meridianArc_mem_crossSectionSet3 S α).1
  have hdm_sm : ContDiff ℝ (⊤ : ℕ∞) (fun α : ℝ => embed4_5 0 (deriv S.meridianArc α)) := by
    have hderiv_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv S.meridianArc) := by
      have heq : deriv S.meridianArc = fun α => fderiv ℝ S.meridianArc α 1 :=
        funext fun _ => rfl
      rw [heq]
      exact (S.smooth_meridianArc.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    exact contDiff_embed4_5.comp (contDiff_const.prodMk hderiv_sm)
  have htw_eq : meridianTwist5 S g = fun α : ℝ =>
      - ∑ μ : Fin 5, S.radialDir5 (embed4_5 0 (S.meridianArc α)) μ *
        ∑ ν : Fin 5,
          pderiv5 μ (fun z => g z 0 ν) (embed4_5 0 (S.meridianArc α)) *
            embed4_5 0 (deriv S.meridianArc α) ν := by
    ext α
    have hx : embed4_5 0 (S.meridianArc α) ∈ S.collarDomain5 := hm_maps trivial
    unfold meridianTwist5 CompactT2HorizonShell3.horizonTwistForm5
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    congr 1
    have hbf_eq : ∀ z : Vec5,
        bilinForm5 (g z) (horizonNullGen5 z) (embed4_5 0 (deriv S.meridianArc α)) =
          ∑ ν : Fin 5, g z 0 ν * embed4_5 0 (deriv S.meridianArc α) ν := by
      intro z
      unfold bilinForm5 horizonNullGen5
      simp [Fin.sum_univ_five, basisVec5, EuclideanSpace.single]
    simp_rw [hbf_eq]
    unfold pderiv5 Coordinate.partialAlong
    rw [fderiv_fun_sum fun ν _ =>
      (((hg_sm 0 ν).contDiffAt (hOpenDom.mem_nhds hx)).differentiableAt (by simp)).mul_const _]
    rw [_root_.sum_apply]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [fderiv_mul_const
      (((hg_sm 0 ν).contDiffAt (hOpenDom.mem_nhds hx)).differentiableAt (by simp))]
    simp [mul_comm]
  rw [htw_eq]
  rw [← contDiffOn_univ]
  refine ContDiffOn.neg (ContDiffOn.sum fun μ _ => ?_)
  have hr_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S.radialDir5 x μ) S.collarDomain5 := by
    unfold CompactT2HorizonShell3.radialDir5
    exact (proj5CLM μ).contDiff.comp_contDiffOn
      (contDiff_embed4_5.comp_contDiffOn
        (contDiffOn_const.prodMk
          (S.contDiffOn_gradR4.comp contDiff_proj4.contDiffOn fun _ hx => hx)))
  refine (hr_sm.comp hm_sm.contDiffOn hm_maps).mul (ContDiffOn.sum fun ν _ => ?_)
  have hpg : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv5 μ (fun z => g z 0 ν)) S.collarDomain5 :=
    contDiffOn_pderiv5_of_isOpen hOpenDom (hg_sm 0 ν) μ
  exact (hpg.comp hm_sm.contDiffOn hm_maps).mul
    ((proj5CLM ν).contDiff.comp hdm_sm).contDiffOn

/-- Oddness of `meridianTwist5 S g` at `α = 0` and `α = π`:
`β_α(-α) = -β_α(α)` and `β_α(2π - α) = -β_α(α)` for all `α ∈ ℝ`. -/
lemma meridianTwist5_symm
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) :
    (∀ α : ℝ, meridianTwist5 S g (-α) = - meridianTwist5 S g α) ∧
    (∀ α : ℝ, meridianTwist5 S g (2 * Real.pi - α) = - meridianTwist5 S g α) := by
  have hrefl : ∀ (c : ℝ) (ψ₁ ψ₂ : ℝ),
      (∀ τ : ℝ, S.meridianArc (c - τ) = rotT2_4 ψ₁ ψ₂ (S.meridianArc τ)) →
      ∀ α : ℝ, meridianTwist5 S g (c - α) = - meridianTwist5 S g α := by
    intro c ψ₁ ψ₂ hrel α
    rcases rotT2_4_Linear ψ₁ ψ₂ with ⟨L, hL⟩
    have hd_lhs : HasDerivAt (fun τ => S.meridianArc (c - τ)) (- deriv S.meridianArc (c - α)) α := by
      have hd1 : HasDerivAt S.meridianArc (deriv S.meridianArc (c - α)) (c - α) :=
        (S.smooth_meridianArc.differentiable (by simp) (c - α)).hasDerivAt
      have hd2 : HasDerivAt (fun τ : ℝ => c - τ) (-1) α := by
        simpa using (hasDerivAt_const α c).fun_sub (hasDerivAt_id α)
      exact (hd1.scomp α hd2).congr_deriv (by simp)
    have hd_rhs : HasDerivAt (fun τ => L (S.meridianArc τ)) (L (deriv S.meridianArc α)) α :=
      L.hasFDerivAt.comp_hasDerivAt α
        ((S.smooth_meridianArc.differentiable (by simp) α).hasDerivAt)
    have hfn_eq : (fun τ => S.meridianArc (c - τ)) = fun τ => L (S.meridianArc τ) :=
      funext fun τ => (hrel τ).trans (hL _)
    rw [hfn_eq] at hd_lhs
    have hderiv_eq : deriv S.meridianArc (c - α) = (-1 : ℝ) • rotT2_4 ψ₁ ψ₂ (deriv S.meridianArc α) := by
      have hu := hd_lhs.unique hd_rhs
      rw [hL]
      simpa using neg_eq_iff_eq_neg.mp hu
    have hq_sec : S.meridianArc α ∈ S.crossSectionSet3 := meridianArc_mem_crossSectionSet3 S α
    have hx_dom : embed4_5 0 (S.meridianArc (c - α)) ∈ S.collarDomain5 := by
      change proj4 (embed4_5 0 (S.meridianArc (c - α))) ∈ S.U_shell
      rw [proj4_embed4_5]
      exact (meridianArc_mem_crossSectionSet3 S (c - α)).1
    unfold meridianTwist5
    rw [hderiv_eq, horizonTwistForm5_smul_embed4_5 S D.vacuum.smooth hx_dom (-1), hrel α]
    rw [D.horizon_twist_torus_invariant (S.meridianArc α) hq_sec ψ₁ ψ₂ (deriv S.meridianArc α)
      (inner_gradR4_deriv_meridianArc S α)]
    ring
  refine ⟨?_, ?_⟩
  · intro α
    simpa using hrefl 0 0 Real.pi (fun τ => by simpa using S.meridianArc_even_zero τ) α
  · rcases S.meridianArc_even_pi with ⟨ψ₁, ψ₂, hpi⟩
    exact hrefl (2 * Real.pi) ψ₁ ψ₂ hpi

/-- On `α ∈ (0, π)`, `meridianTwist5 S g α = -Real.sin α * horizonTwist3 S g (mkVec3 (Real.cos α) 0 0) 0`. -/
lemma meridianTwist5_eq_neg_sin_mul_horizonTwist3
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Real.pi) :
    meridianTwist5 S g α =
      -Real.sin α * horizonTwist3 S g (mkVec3 (Real.cos α) 0 0) 0 := by
  have hcos_mem : Real.cos α ∈ Ioo (-1 : ℝ) 1 := by
    have hlt1 : Real.cos α < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hα.1.le, hα.2.le⟩ hα.1
    have hgt1 : Real.cos Real.pi < Real.cos α :=
      Real.strictAntiOn_cos ⟨hα.1.le, hα.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hα.2
    rw [Real.cos_zero] at hlt1
    rw [Real.cos_pi] at hgt1
    exact ⟨hgt1, hlt1⟩
  have hz_belt : mkVec3 (Real.cos α) 0 0 ∈ beltDomain3 := hcos_mem
  have hev : S.meridianArc =ᶠ[𝓝 α] fun τ => S.chart (Real.cos τ) 0 0 := by
    filter_upwards [Ioo_mem_nhds hα.1 hα.2] with τ hτ
    exact S.meridianArc_eq_chart τ ⟨hτ.1.le, hτ.2.le⟩
  have hdm : deriv S.meridianArc α = (-Real.sin α) • S.chartDy (Real.cos α) 0 0 := by
    ext i
    have hci : deriv ((fun q : Vec4 => q i) ∘ S.meridianArc) α = deriv S.meridianArc α i := by
      have hp := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt α
        ((S.smooth_meridianArc.differentiable (by simp) α).hasDerivAt))
      exact hp.deriv
    rw [← hci, (hev.fun_comp (fun q : Vec4 => q i)).deriv_eq]
    let Φi : Vec3 → ℝ := fun z => S.chart (z 0) (z 1) (z 2) i
    have hΦi_d : DifferentiableAt ℝ Φi (mkVec3 (Real.cos α) 0 0) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
        S.smooth_chart_belt).contDiffAt (isOpen_beltDomain3.mem_nhds hz_belt)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun τ : ℝ => mkVec3 (Real.cos τ) 0 0)
        ((-Real.sin α) • basisVec3 0) α := by
      have hmk : (fun τ : ℝ => mkVec3 (Real.cos τ) 0 0) =
          fun τ : ℝ => (Real.cos τ) • basisVec3 0 := by
        ext τ a; fin_cases a <;> simp [mkVec3, basisVec3, EuclideanSpace.single]
      rw [hmk]
      exact (Real.hasDerivAt_cos α).smul_const (basisVec3 0)
    have hchain := hΦi_d.hasFDerivAt.comp_hasDerivAt α hγ
    have hfn : Φi ∘ (fun τ : ℝ => mkVec3 (Real.cos τ) 0 0) =
        (fun q : Vec4 => q i) ∘ (fun τ : ℝ => S.chart (Real.cos τ) 0 0) := rfl
    rw [← hfn, hchain.deriv, map_smul, smul_eq_mul]
    simp [CompactT2HorizonShell3.chartDy, pderiv3, Coordinate.partialAlong, Φi]
  have hx_dom : embed4_5 0 (S.meridianArc α) ∈ S.collarDomain5 := by
    change proj4 (embed4_5 0 (S.meridianArc α)) ∈ S.U_shell
    rw [proj4_embed4_5]
    exact (meridianArc_mem_crossSectionSet3 S α).1
  unfold meridianTwist5
  rw [hdm, horizonTwistForm5_smul_embed4_5 S D.vacuum.smooth hx_dom (-Real.sin α),
      S.meridianArc_eq_chart α ⟨hα.1.le, hα.2.le⟩]
  unfold horizonTwist3 beltTwist1Jet CompactT2HorizonShell3.chartDy
  simp [mkVec3]

/-- Global `C^∞` meridian Dunajski–Lucietti–Colling calibration factor
`Γ_α(α) = exp(∫_{π/2}^α β_α(τ) dτ)` on `ℝ`. -/
def collingMeridianFactor5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (α : ℝ) : ℝ :=
  Real.exp (∫ τ in (Real.pi / 2)..α, meridianTwist5 S g τ)

lemma contDiff_collingMeridianFactor5 (S : CompactT2HorizonShell3) {g : Sym2Field5}
    (hg_sm : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) S.collarDomain5) :
    ContDiff ℝ (⊤ : ℕ∞) (collingMeridianFactor5 S g) := by
  have htw := contDiff_meridianTwist5 S hg_sm
  let I_fn : ℝ → ℝ := fun α => ∫ τ in (Real.pi / 2)..α, meridianTwist5 S g τ
  have hI_deriv : ∀ α : ℝ, HasDerivAt I_fn (meridianTwist5 S g α) α := fun α =>
    (intervalIntegral.integral_hasStrictDerivAt_right
      (htw.continuous.intervalIntegrable _ _)
      (htw.continuous.stronglyMeasurableAtFilter _ _)
      htw.continuous.continuousAt).hasDerivAt
  have hI_sm : ContDiff ℝ (⊤ : ℕ∞) I_fn := by
    rw [contDiff_infty]
    intro n
    induction n with
    | zero =>
        exact contDiff_zero.mpr
          (continuous_iff_continuousAt.mpr fun α => (hI_deriv α).continuousAt)
    | succ k _ =>
        change ContDiff ℝ ((k : WithTop ℕ∞) + 1) I_fn
        rw [contDiff_succ_iff_fderiv]
        refine ⟨fun α => (hI_deriv α).differentiableAt, by simp, ?_⟩
        have hfd : fderiv ℝ I_fn = fun α => (meridianTwist5 S g α) • ContinuousLinearMap.id ℝ ℝ := by
          ext α
          rw [(hI_deriv α).hasFDerivAt.fderiv]
          simp
        rw [hfd]
        exact (htw.of_le (by simp)).smul contDiff_const
  exact Real.contDiff_exp.comp hI_sm

lemma collingMeridianFactor5_pos (S : CompactT2HorizonShell3) (g : Sym2Field5) (α : ℝ) :
    0 < collingMeridianFactor5 S g α :=
  Real.exp_pos _

/-- Evenness at `0` and `(2π - α)`-reflection invariance of `collingMeridianFactor5 S g`. -/
lemma collingMeridianFactor5_symm
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) :
    (∀ α : ℝ, collingMeridianFactor5 S g (-α) = collingMeridianFactor5 S g α) ∧
    (∀ α : ℝ, collingMeridianFactor5 S g (2 * Real.pi - α) = collingMeridianFactor5 S g α) := by
  have htw_c : Continuous (meridianTwist5 S g) := (contDiff_meridianTwist5 S D.vacuum.smooth).continuous
  obtain ⟨hodd0, hoddPi⟩ := meridianTwist5_symm D
  refine ⟨?_, ?_⟩
  · intro α
    unfold collingMeridianFactor5
    congr 1
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (a := Real.pi / 2) (b := 0) (c := -α)
          (htw_c.intervalIntegrable _ _) (htw_c.intervalIntegrable _ _),
        ← intervalIntegral.integral_add_adjacent_intervals
          (a := Real.pi / 2) (b := 0) (c := α)
          (htw_c.intervalIntegrable _ _) (htw_c.intervalIntegrable _ _)]
    congr 1
    have hcomp := intervalIntegral.integral_comp_neg (f := meridianTwist5 S g) (a := 0) (b := -α)
    rw [neg_zero, neg_neg] at hcomp
    have heq : (fun x => meridianTwist5 S g (-x)) = fun x => - meridianTwist5 S g x :=
      funext hodd0
    rw [heq, intervalIntegral.integral_neg, intervalIntegral.integral_symm 0 α] at hcomp
    linarith
  · intro α
    unfold collingMeridianFactor5
    congr 1
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (a := Real.pi / 2) (b := Real.pi) (c := 2 * Real.pi - α)
          (htw_c.intervalIntegrable _ _) (htw_c.intervalIntegrable _ _),
        ← intervalIntegral.integral_add_adjacent_intervals
          (a := Real.pi / 2) (b := Real.pi) (c := α)
          (htw_c.intervalIntegrable _ _) (htw_c.intervalIntegrable _ _)]
    congr 1
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := meridianTwist5 S g) (d := 2 * Real.pi) (a := Real.pi) (b := α)
    have hpi : 2 * Real.pi - Real.pi = Real.pi := by ring
    rw [hpi] at hcomp
    have heq : (fun x => meridianTwist5 S g (2 * Real.pi - x)) = fun x => - meridianTwist5 S g x :=
      funext hoddPi
    rw [heq, intervalIntegral.integral_neg,
        intervalIntegral.integral_symm Real.pi (2 * Real.pi - α)] at hcomp
    linarith

/-- 1D belt Dunajski–Lucietti–Colling calibration factor
`Γ_DL(y) = collingMeridianFactor5 S g (Real.arccos y)` on `[-1, 1]`. -/
def collingBeltFactor5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (y : ℝ) : ℝ :=
  collingMeridianFactor5 S g (Real.arccos y)

lemma collingBeltFactor5_pos (S : CompactT2HorizonShell3) (g : Sym2Field5) (y : ℝ) :
    0 < collingBeltFactor5 S g y :=
  collingMeridianFactor5_pos S g (Real.arccos y)

lemma continuous_collingBeltFactor5 (S : CompactT2HorizonShell3) {g : Sym2Field5}
    (hg_sm : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) S.collarDomain5) :
    Continuous (collingBeltFactor5 S g) :=
  (contDiff_collingMeridianFactor5 S hg_sm).continuous.comp Real.continuous_arccos

/-- On `y ∈ (-1, 1)`, `Γ_DL'(y) = b₀(y) * Γ_DL(y)`. -/
lemma hasDerivAt_collingBeltFactor5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (collingBeltFactor5 S g)
      (horizonTwist3 S g (mkVec3 y 0 0) 0 * collingBeltFactor5 S g y) y := by
  have htw_c : Continuous (meridianTwist5 S g) := (contDiff_meridianTwist5 S D.vacuum.smooth).continuous
  have hα_Ioo : Real.arccos y ∈ Ioo (0 : ℝ) Real.pi :=
    ⟨Real.arccos_pos.mpr hy.2, Real.arccos_lt_pi.mpr hy.1⟩
  have hd_int : HasDerivAt (fun α => ∫ τ in (Real.pi / 2)..α, meridianTwist5 S g τ)
      (meridianTwist5 S g (Real.arccos y)) (Real.arccos y) :=
    (intervalIntegral.integral_hasStrictDerivAt_right
      (htw_c.intervalIntegrable _ _)
      (htw_c.stronglyMeasurableAtFilter _ _)
      htw_c.continuousAt).hasDerivAt
  have hd_G : HasDerivAt (collingMeridianFactor5 S g)
      (Real.exp (∫ τ in (Real.pi / 2)..(Real.arccos y), meridianTwist5 S g τ) *
        meridianTwist5 S g (Real.arccos y)) (Real.arccos y) := by
    unfold collingMeridianFactor5
    exact hd_int.exp
  have hd_arc : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - y ^ 2))) y :=
    Real.hasDerivAt_arccos (ne_of_gt hy.1) (ne_of_lt hy.2)
  have hcomp : HasDerivAt (collingBeltFactor5 S g)
      ((Real.exp (∫ τ in (Real.pi / 2)..(Real.arccos y), meridianTwist5 S g τ) *
        meridianTwist5 S g (Real.arccos y)) * (-(1 / Real.sqrt (1 - y ^ 2)))) y :=
    hd_G.comp y hd_arc
  refine hcomp.congr_deriv ?_
  change (collingBeltFactor5 S g y * meridianTwist5 S g (Real.arccos y)) *
      (-(1 / Real.sqrt (1 - y ^ 2))) = _
  rw [meridianTwist5_eq_neg_sin_mul_horizonTwist3 D hα_Ioo,
      Real.sin_arccos, Real.cos_arccos hy.1.le hy.2.le]
  have hsq_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])
  field_simp [hsq_pos.ne']

/-- Partial derivatives on `beltDomain3` of a function `F(x) = f(x 0)` depending only on `y = x 0`. -/
lemma pderiv3_of_fn_y {F : Vec3 → ℝ} {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Ioo (-1 : ℝ) 1))
    (hF : ∀ x ∈ beltDomain3, F x = f (x 0))
    {x : Vec3} (hx : x ∈ beltDomain3) :
    pderiv3 0 F x = deriv f (x 0) ∧
    pderiv3 1 F x = 0 ∧
    pderiv3 2 F x = 0 := by
  have hy : x 0 ∈ Ioo (-1 : ℝ) 1 := hx
  have hdf : DifferentiableAt ℝ f (x 0) :=
    hf.differentiableAt (isOpen_Ioo.mem_nhds hy)
  have hev : F =ᶠ[𝓝 x] fun z : Vec3 => f (proj3CLM 0 z) := by
    filter_upwards [isOpen_beltDomain3.mem_nhds hx] with z hz
    exact hF z hz
  have hcomp_fd : HasFDerivAt (fun z : Vec3 => f (proj3CLM 0 z))
      ((fderiv ℝ f (x 0)).comp (proj3CLM 0)) x :=
    hdf.hasFDerivAt.comp x (proj3CLM 0).hasFDerivAt
  have hfd_eq : fderiv ℝ F x = (fderiv ℝ f (x 0)).comp (proj3CLM 0) :=
    hev.fderiv_eq.trans hcomp_fd.fderiv
  refine ⟨?_, ?_, ?_⟩
  · unfold pderiv3 Coordinate.partialAlong
    rw [hfd_eq, ContinuousLinearMap.comp_apply]
    have hb0 : proj3CLM 0 (basisVec3 0) = 1 := by
      simp [proj3CLM, basisVec3, EuclideanSpace.single]
    rw [hb0]; rfl
  · unfold pderiv3 Coordinate.partialAlong
    rw [hfd_eq, ContinuousLinearMap.comp_apply]
    have hb1 : proj3CLM 0 (basisVec3 1) = 0 := by
      simp [proj3CLM, basisVec3, EuclideanSpace.single]
    rw [hb1, map_zero]
  · unfold pderiv3 Coordinate.partialAlong
    rw [hfd_eq, ContinuousLinearMap.comp_apply]
    have hb2 : proj3CLM 0 (basisVec3 2) = 0 := by
      simp [proj3CLM, basisVec3, EuclideanSpace.single]
    rw [hb2, map_zero]

/-- Smoothness on `Ioo (-1, 1)` of `y ↦ F (mkVec3 y 0 0)` from `ContDiffOn ℝ ⊤ F beltDomain3`. -/
lemma contDiffOn_Ioo_mkVec3 {F : Vec3 → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F beltDomain3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y : ℝ => F (mkVec3 y 0 0)) (Ioo (-1 : ℝ) 1) := by
  have hmk_sm : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => mkVec3 y 0 0) := by
    have heq : (fun y : ℝ => mkVec3 y 0 0) = fun y : ℝ => y • basisVec3 0 := by
      ext y a; fin_cases a <;> simp [mkVec3, basisVec3, EuclideanSpace.single]
    rw [heq]
    exact contDiff_id.smul contDiff_const
  have hm : MapsTo (fun y : ℝ => mkVec3 y 0 0) (Ioo (-1 : ℝ) 1) beltDomain3 :=
    fun y hy => hy
  exact hF.comp hmk_sm.contDiffOn hm

/-- Closed-form `0 ⊕ 2` block Christoffel symbols for a `y`-dependent metric `diag(N(y), H(y))`. -/
def chrBlock02 (N dN : ℝ) (Hinv dH : Matrix (Fin 2) (Fin 2) ℝ) (c a b : Fin 3) : ℝ :=
  let K := (1 / 2 : ℝ) • (Hinv * dH)
  if hc : c = 0 then
    if ha : a = 0 then
      if b = 0 then dN / (2 * N) else 0
    else
      if hb : b = 0 then 0 else - dH (a.pred ha) (b.pred hb) / (2 * N)
  else
    if ha : a = 0 then
      if hb : b = 0 then 0 else K (c.pred hc) (b.pred hb)
    else
      if b = 0 then K (c.pred hc) (a.pred ha) else 0

/-- Exact evaluation of `christoffel3 (S.sectionChartMetric3 g) x` on `beltDomain3` as
`chrBlock02` depending solely on `y = x 0`. -/
lemma christoffel3_sectionChartMetric3_eq_chrBlock02
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x ∈ beltDomain3) (c a b : Fin 3) :
    let y := x 0
    let γ₀ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun u => S.sectionChartMetric3 g (mkVec3 u 0 0)
    let N := γ₀ y 0 0
    let dN := deriv (fun u => γ₀ u 0 0) y
    let H : Matrix (Fin 2) (Fin 2) ℝ := fun i j => γ₀ y i.succ j.succ
    let dH : Matrix (Fin 2) (Fin 2) ℝ := fun i j => deriv (fun u => γ₀ u i.succ j.succ) y
    christoffel3 (S.sectionChartMetric3 g) x c a b = chrBlock02 N dN H⁻¹ dH c a b := by
  intro y γ₀ N dN H dH
  have hy : y ∈ Ioo (-1 : ℝ) 1 := hx
  have hγ₀_sm : ∀ p q : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => γ₀ u p q) (Ioo (-1 : ℝ) 1) :=
    fun p q => contDiffOn_Ioo_mkVec3 (contDiffOn_sectionChartMetric3 D p q)
  have hpd : ∀ p q : Fin 3,
      pderiv3 0 (fun z => S.sectionChartMetric3 g z p q) x = deriv (fun u => γ₀ u p q) y ∧
      pderiv3 1 (fun z => S.sectionChartMetric3 g z p q) x = 0 ∧
      pderiv3 2 (fun z => S.sectionChartMetric3 g z p q) x = 0 := fun p q =>
    pderiv3_of_fn_y ((hγ₀_sm p q).differentiableOn (by simp))
      (fun z hz => sectionChartMetric3_eq_y D hz p q) hx
  have hd_zero : ∀ u ∈ Ioo (-1 : ℝ) 1,
      γ₀ u 0 1 = 0 ∧ γ₀ u 0 2 = 0 ∧ γ₀ u 1 0 = 0 ∧ γ₀ u 2 0 = 0 := fun u hu => by
    obtain ⟨_, h1, h2, h3, h4⟩ := sectionChartMetric3_symm_and_block_orth D (show mkVec3 u 0 0 ∈ beltDomain3 from hu)
    exact ⟨h1, h2, h3, h4⟩
  have hderiv_off :
      deriv (fun u => γ₀ u 0 1) y = 0 ∧
      deriv (fun u => γ₀ u 0 2) y = 0 ∧
      deriv (fun u => γ₀ u 1 0) y = 0 ∧
      deriv (fun u => γ₀ u 2 0) y = 0 := by
    have h0 : ∀ (φ : ℝ → ℝ), (∀ u ∈ Ioo (-1 : ℝ) 1, φ u = 0) → deriv φ y = 0 := fun φ hφ => by
      have hev : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with u hu using hφ u hu
      rw [hev.deriv_eq, deriv_const]
    exact ⟨h0 _ fun u hu => (hd_zero u hu).1,
           h0 _ fun u hu => (hd_zero u hu).2.1,
           h0 _ fun u hu => (hd_zero u hu).2.2.1,
           h0 _ fun u hu => (hd_zero u hu).2.2.2⟩
  have hdH_sym : dH 1 0 = dH 0 1 := by
    change deriv (fun u => γ₀ u 2 1) y = deriv (fun u => γ₀ u 1 2) y
    have hev : (fun u => γ₀ u 2 1) =ᶠ[𝓝 y] fun u => γ₀ u 1 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with u hu
      have hs := (sectionChartMetric3_symm_and_block_orth D (show mkVec3 u 0 0 ∈ beltDomain3 from hu)).1
      exact congr_fun (congr_fun hs 1) 2
    exact hev.deriv_eq
  obtain ⟨hsym_y, _, _, _, _⟩ := sectionChartMetric3_symm_and_block_orth D (show mkVec3 y 0 0 ∈ beltDomain3 from hy)
  obtain ⟨h00_pos, _, _, hdet2_pos, _, hinv_y⟩ :=
    sectionChartMetric3_block_pos_and_inv D (show mkVec3 y 0 0 ∈ beltDomain3 from hy)
  have h21_y : γ₀ y 2 1 = γ₀ y 1 2 := congr_fun (congr_fun hsym_y 1) 2
  have hγ_eq_y : S.sectionChartMetric3 g x = γ₀ y := by
    ext p q; exact sectionChartMetric3_eq_y D hx p q
  have hHinv : ∀ i j : Fin 2, H⁻¹ i j = (γ₀ y)⁻¹ i.succ j.succ := by
    have hmat : H⁻¹ = Matrix.of fun i j => (γ₀ y)⁻¹ i.succ j.succ := by
      refine Matrix.inv_eq_right_inv ?_
      refine Matrix.ext fun i j => ?_
      have hm := congr_fun (congr_fun (Matrix.mul_nonsing_inv (γ₀ y)
        (isUnit_iff_ne_zero.mpr
          (sectionChartMetric3_det_ne_zero D (show mkVec3 y 0 0 ∈ beltDomain3 from hy)))) i.succ) j.succ
      rw [Matrix.mul_apply, Fin.sum_univ_three] at hm
      have h_i0 : γ₀ y i.succ 0 = 0 := by fin_cases i <;> simp [(hd_zero y hy).2.2]
      rw [h_i0, zero_mul, zero_add] at hm
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simpa [H, Matrix.of_apply, Matrix.one_apply] using hm
    intro i j
    simpa [Matrix.of_apply] using congr_fun (congr_fun hmat i) j
  unfold christoffel3 Coordinate.christoffel
  rw [hγ_eq_y]
  have hinv_off : (γ₀ y)⁻¹ 0 1 = 0 ∧ (γ₀ y)⁻¹ 0 2 = 0 ∧ (γ₀ y)⁻¹ 1 0 = 0 ∧ (γ₀ y)⁻¹ 2 0 = 0 := by
    rw [hinv_y]; simp [blockInv02Mat3]
  have hinv00 : (γ₀ y)⁻¹ 0 0 = N⁻¹ := by
    rw [hinv_y]; simp [blockInv02Mat3]; rfl
  have h11_1 : ((1 : Fin 3).pred (by decide)) = 0 := rfl
  have h22_2 : ((2 : Fin 3).pred (by decide)) = 1 := rfl
  rw [Fin.sum_univ_three]
  fin_cases c <;> fin_cases a <;> fin_cases b <;>
    (dsimp only [chrBlock02];
     simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
       (hpd _ _).1, (hpd _ _).2.1, (hpd _ _).2.2,
       hderiv_off.1, hderiv_off.2.1, hderiv_off.2.2.1, hderiv_off.2.2.2,
       hinv_off.1, hinv_off.2.1, hinv_off.2.2.1, hinv_off.2.2.2, hinv00,
       Fin.reduceEq, ↓reduceDIte, ↓reduceIte, h11_1, h22_2,
       Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul,
       hHinv, Fin.succ_zero_eq_one, Fin.succ_one_eq_two];
     (try dsimp only [dH, dN]);
     (try simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]);
     (try rw [show deriv (fun u => γ₀ u 2 1) y = deriv (fun u => γ₀ u 1 2) y from hdH_sym]);
     ring)

/-- The 1D Dunajski–Lucietti–Colling horizon invariant
`A_Col(y) = (Γ_DL(y) / 2) (div_γ(b^♯)(y) + b₀(y) b⁰(y) - (b₁(y) b¹(y) + b₂(y) b²(y)))`
for `y ∈ (-1, 1)`. -/
def collingInvariant5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (y : ℝ) : ℝ :=
  let z := mkVec3 y 0 0
  (collingBeltFactor5 S g y / 2) *
    (divVec3 (S.sectionChartMetric3 g) (horizonTwistUpper3 S g) z +
      horizonTwist3 S g z 0 * horizonTwistUpper3 S g z 0 -
      (horizonTwist3 S g z 1 * horizonTwistUpper3 S g z 1 +
        horizonTwist3 S g z 2 * horizonTwistUpper3 S g z 2))

/-- Positive Colling calibration constant `c₀ := - A_Col(0)`. -/
def collingPosConst5 (S : CompactT2HorizonShell3) (g : Sym2Field5) : ℝ :=
  - collingInvariant5 S g 0

private def beltMetric0_5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (u : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  S.sectionChartMetric3 g (mkVec3 u 0 0)

private def beltN5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (u : ℝ) : ℝ :=
  beltMetric0_5 S g u 0 0

private def beltdN5 (S : CompactT2HorizonShell3) (g : Sym2Field5) : ℝ → ℝ :=
  deriv (beltN5 S g)

private def beltH5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (u : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => beltMetric0_5 S g u i.succ j.succ

private def beltdH5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (u : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => deriv (fun s => beltMetric0_5 S g s i.succ j.succ) u

private def beltK5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (u : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • ((beltH5 S g u)⁻¹ * beltdH5 S g u)

private def beltKtr5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (u : ℝ) : ℝ :=
  beltK5 S g u 0 0 + beltK5 S g u 1 1

private def beltTrK2_5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (u : ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, beltK5 S g u i j * beltK5 S g u j i

private def beltB0_5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (u : ℝ) : ℝ :=
  horizonTwist3 S g (mkVec3 u 0 0) 0

private def beltBtor5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (u : ℝ) (i : Fin 2) : ℝ :=
  horizonTwist3 S g (mkVec3 u 0 0) i.succ

private def beltBtorUp5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (u : ℝ) (i : Fin 2) : ℝ :=
  ∑ j : Fin 2, (beltH5 S g u)⁻¹ i j * beltBtor5 S g u j

private def beltBtorSq5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (u : ℝ) : ℝ :=
  ∑ i : Fin 2, beltBtor5 S g u i * beltBtorUp5 S g u i

private def beltM5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (u : ℝ) : ℝ :=
  (beltKtr5 S g u) ^ 2 - beltTrK2_5 S g u + 2 * beltKtr5 S g u * beltB0_5 S g u +
    (1 / 2 : ℝ) * (beltB0_5 S g u) ^ 2 - (1 / 2 : ℝ) * beltN5 S g u * beltBtorSq5 S g u

private lemma belt_1d_smooth_and_ode
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) :
    ContDiffOn ℝ (⊤ : ℕ∞) (beltN5 S g) (Ioo (-1 : ℝ) 1) ∧
    (∀ i j : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => beltH5 S g u i j) (Ioo (-1 : ℝ) 1)) ∧
    (∀ i j : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => (beltH5 S g u)⁻¹ i j) (Ioo (-1 : ℝ) 1)) ∧
    (∀ i j : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => beltK5 S g u i j) (Ioo (-1 : ℝ) 1)) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (beltB0_5 S g) (Ioo (-1 : ℝ) 1) ∧
    (∀ i : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => beltBtor5 S g u i) (Ioo (-1 : ℝ) 1)) ∧
    (∀ u ∈ Ioo (-1 : ℝ) 1, 0 < (beltH5 S g u).det) ∧
    (∀ u ∈ Ioo (-1 : ℝ) 1, beltH5 S g u 1 0 = beltH5 S g u 0 1) ∧
    (∀ u ∈ Ioo (-1 : ℝ) 1, (beltH5 S g u)⁻¹ 1 0 = (beltH5 S g u)⁻¹ 0 1) ∧
    (∀ u ∈ Ioo (-1 : ℝ) 1, ∀ i m : Fin 2,
      beltdH5 S g u i m = 2 * ∑ l : Fin 2, beltH5 S g u i l * beltK5 S g u l m) ∧
    (∀ y ∈ Ioo (-1 : ℝ) 1,
      let aN := beltdN5 S g y / (2 * beltN5 S g y)
      (∀ i j : Fin 2,
        HasDerivAt (fun u => (beltH5 S g u)⁻¹ i j)
          (-2 * ∑ m : Fin 2, beltK5 S g y i m * (beltH5 S g y)⁻¹ m j) y) ∧
      (∀ k j : Fin 2,
        deriv (fun u => beltK5 S g u k j) y =
          -(beltKtr5 S g y - aN + beltB0_5 S g y) * beltK5 S g y k j -
            (beltN5 S g y / 2) * beltBtorUp5 S g y k * beltBtor5 S g y j) ∧
      (∀ j : Fin 2,
        deriv (fun u => beltBtor5 S g u j) y =
          2 * (beltK5 S g y 0 j * beltBtor5 S g y 0 + beltK5 S g y 1 j * beltBtor5 S g y 1) -
            beltB0_5 S g y * beltBtor5 S g y j) ∧
      deriv (beltB0_5 S g) y =
        aN * beltB0_5 S g y - (1 / 2 : ℝ) * (beltB0_5 S g y) ^ 2 +
          ((beltKtr5 S g y - aN + beltB0_5 S g y) * beltKtr5 S g y +
            (beltN5 S g y / 2) * beltBtorSq5 S g y) +
          aN * beltKtr5 S g y - beltTrK2_5 S g y ∧
      divVec3 (S.sectionChartMetric3 g) (horizonTwistUpper3 S g) (mkVec3 y 0 0) =
        deriv (fun u => beltB0_5 S g u / beltN5 S g u) y +
          (aN + beltKtr5 S g y) * (beltB0_5 S g y / beltN5 S g y) ∧
      2 * collingInvariant5 S g y =
        (collingBeltFactor5 S g y / beltN5 S g y) * beltM5 S g y) := by
  have hγ₀_sm : ∀ p q : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => beltMetric0_5 S g u p q) (Ioo (-1 : ℝ) 1) :=
    fun p q => contDiffOn_Ioo_mkVec3 (contDiffOn_sectionChartMetric3 D p q)
  have hN_sm : ContDiffOn ℝ (⊤ : ℕ∞) (beltN5 S g) (Ioo (-1 : ℝ) 1) := hγ₀_sm 0 0
  have hd_Ioo : ∀ {φ : ℝ → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) φ (Ioo (-1 : ℝ) 1) →
      ContDiffOn ℝ (⊤ : ℕ∞) (deriv φ) (Ioo (-1 : ℝ) 1) := by
    intro φ hφ
    have h1 := (hφ.fderiv_of_isOpen isOpen_Ioo (n := (⊤ : ℕ∞)) (by simp)).clm_apply
      (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ => (1 : ℝ)) (Ioo (-1 : ℝ) 1))
    exact h1.congr fun u _ => rfl
  have hdN_sm : ContDiffOn ℝ (⊤ : ℕ∞) (beltdN5 S g) (Ioo (-1 : ℝ) 1) := hd_Ioo hN_sm
  have hH_sm : ∀ i j : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => beltH5 S g u i j) (Ioo (-1 : ℝ) 1) :=
    fun i j => hγ₀_sm i.succ j.succ
  have hdH_sm : ∀ i j : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => beltdH5 S g u i j) (Ioo (-1 : ℝ) 1) :=
    fun i j => hd_Ioo (hH_sm i j)
  have hH_det_pos : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 < (beltH5 S g u).det := fun u hu => by
    obtain ⟨hsym_u, _, _, _, _⟩ :=
      sectionChartMetric3_symm_and_block_orth D (show mkVec3 u 0 0 ∈ beltDomain3 from hu)
    obtain ⟨_, _, _, hdet2_u, _, _⟩ :=
      sectionChartMetric3_block_pos_and_inv D (show mkVec3 u 0 0 ∈ beltDomain3 from hu)
    have h21 : beltMetric0_5 S g u 2 1 = beltMetric0_5 S g u 1 2 := congr_fun (congr_fun hsym_u 1) 2
    rw [Matrix.det_fin_two]
    dsimp [beltH5, beltMetric0_5] at h21 hdet2_u ⊢
    rw [h21]
    linarith [hdet2_u, sq (S.sectionChartMetric3 g (mkVec3 u 0 0) 1 2)]
  have hHinv_sm : ∀ i j : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => (beltH5 S g u)⁻¹ i j) (Ioo (-1 : ℝ) 1) :=
    fun i j => Coordinate.smooth_inv hH_sm (fun u hu => (hH_det_pos u hu).ne') i j
  have hHinv_eq_γ : ∀ u ∈ Ioo (-1 : ℝ) 1, ∀ i j : Fin 2,
      (beltH5 S g u)⁻¹ i j = (beltMetric0_5 S g u)⁻¹ i.succ j.succ := by
    intro u hu i j
    have hinv_mat : (beltH5 S g u)⁻¹ = Matrix.of fun p q => (beltMetric0_5 S g u)⁻¹ p.succ q.succ := by
      refine Matrix.inv_eq_right_inv (Matrix.ext fun p q => ?_)
      have hm := congr_fun (congr_fun (Matrix.mul_nonsing_inv (beltMetric0_5 S g u)
        (isUnit_iff_ne_zero.mpr
          (sectionChartMetric3_det_ne_zero D (show mkVec3 u 0 0 ∈ beltDomain3 from hu)))) p.succ) q.succ
      rw [Matrix.mul_apply, Fin.sum_univ_three] at hm
      obtain ⟨_, _, _, h10, h20⟩ :=
        sectionChartMetric3_symm_and_block_orth D (show mkVec3 u 0 0 ∈ beltDomain3 from hu)
      have hp0 : beltMetric0_5 S g u p.succ 0 = 0 := by fin_cases p <;> assumption
      rw [hp0, zero_mul, zero_add] at hm
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases p <;> fin_cases q <;> simpa [beltH5, Matrix.of_apply, Matrix.one_apply] using hm
    simpa [Matrix.of_apply] using congr_fun (congr_fun hinv_mat i) j
  have hK_sm : ∀ i j : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => beltK5 S g u i j) (Ioo (-1 : ℝ) 1) := by
    intro i j
    have hfn : (fun u => beltK5 S g u i j) =
        fun u => (1 / 2 : ℝ) * ∑ l : Fin 2, (beltH5 S g u)⁻¹ i l * beltdH5 S g u l j := by
      ext u; simp [beltK5, Matrix.mul_apply]
    rw [hfn]
    exact contDiffOn_const.mul (ContDiffOn.sum fun l _ => (hHinv_sm i l).mul (hdH_sm l j))
  have hb0_sm : ContDiffOn ℝ (⊤ : ℕ∞) (beltB0_5 S g) (Ioo (-1 : ℝ) 1) :=
    contDiffOn_Ioo_mkVec3 (contDiffOn_horizonTwist3 D 0)
  have hbtor_sm : ∀ i : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => beltBtor5 S g u i) (Ioo (-1 : ℝ) 1) :=
    fun i => contDiffOn_Ioo_mkVec3 (contDiffOn_horizonTwist3 D i.succ)
  have hH_sym : ∀ u ∈ Ioo (-1 : ℝ) 1, beltH5 S g u 1 0 = beltH5 S g u 0 1 := fun u hu => by
    have hs := (sectionChartMetric3_symm_and_block_orth D (show mkVec3 u 0 0 ∈ beltDomain3 from hu)).1
    exact congr_fun (congr_fun hs 1) 2
  have hHinv_sym : ∀ u ∈ Ioo (-1 : ℝ) 1, (beltH5 S g u)⁻¹ 1 0 = (beltH5 S g u)⁻¹ 0 1 := fun u hu => by
    rw [hHinv_eq_γ u hu 1 0, hHinv_eq_γ u hu 0 1]
    obtain ⟨_, _, _, _, _, hinv_u⟩ :=
      sectionChartMetric3_block_pos_and_inv D (show mkVec3 u 0 0 ∈ beltDomain3 from hu)
    have h21 : beltMetric0_5 S g u 2 1 = beltMetric0_5 S g u 1 2 := hH_sym u hu
    dsimp [beltMetric0_5] at hinv_u h21 ⊢
    rw [hinv_u]; dsimp [blockInv02Mat3]
    rw [h21]
  have hdH_eq_2HK : ∀ u ∈ Ioo (-1 : ℝ) 1, ∀ i m : Fin 2,
      beltdH5 S g u i m = 2 * ∑ l : Fin 2, beltH5 S g u i l * beltK5 S g u l m := by
    intro u hu i m
    have hm := Matrix.mul_nonsing_inv (beltH5 S g u) (isUnit_iff_ne_zero.mpr (hH_det_pos u hu).ne')
    have hId : beltH5 S g u * (beltH5 S g u)⁻¹ * beltdH5 S g u = beltdH5 S g u := by
      rw [hm, Matrix.one_mul]
    have h0 := congr_fun (congr_fun hId i) m
    simp only [beltK5, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul] at h0 ⊢
    linarith
  have hbup_eq : ∀ w ∈ beltDomain3,
      horizonTwistUpper3 S g w 0 = beltB0_5 S g (w 0) / beltN5 S g (w 0) ∧
      horizonTwistUpper3 S g w 1 = beltBtorUp5 S g (w 0) 0 ∧
      horizonTwistUpper3 S g w 2 = beltBtorUp5 S g (w 0) 1 := by
    intro w hw
    have hw0 : w 0 ∈ Ioo (-1 : ℝ) 1 := hw
    have hγ_w : S.sectionChartMetric3 g w = beltMetric0_5 S g (w 0) := by
      ext p q; exact sectionChartMetric3_eq_y D hw p q
    obtain ⟨_, _, _, _, _, hinv_w⟩ :=
      sectionChartMetric3_block_pos_and_inv D (show mkVec3 (w 0) 0 0 ∈ beltDomain3 from hw0)
    have hinv_off : (beltMetric0_5 S g (w 0))⁻¹ 0 1 = 0 ∧ (beltMetric0_5 S g (w 0))⁻¹ 0 2 = 0 ∧
        (beltMetric0_5 S g (w 0))⁻¹ 1 0 = 0 ∧ (beltMetric0_5 S g (w 0))⁻¹ 2 0 = 0 := by
      dsimp [beltMetric0_5]; rw [hinv_w]; simp [blockInv02Mat3]
    have hinv00 : (beltMetric0_5 S g (w 0))⁻¹ 0 0 = (beltN5 S g (w 0))⁻¹ := by
      dsimp [beltMetric0_5, beltN5]; rw [hinv_w]; simp [blockInv02Mat3]
    have htw_w : ∀ a : Fin 3, horizonTwist3 S g w a = horizonTwist3 S g (mkVec3 (w 0) 0 0) a :=
      fun a => by simp [horizonTwist3, mkVec3]
    unfold horizonTwistUpper3
    rw [hγ_w]
    simp only [Fin.sum_univ_three, htw_w, hinv_off.1, hinv_off.2.1, hinv_off.2.2.1,
      hinv_off.2.2.2, hinv00]
    refine ⟨by dsimp [beltB0_5]; ring, ?_, ?_⟩
    · dsimp [beltBtorUp5, beltBtor5]
      rw [Fin.sum_univ_two, hHinv_eq_γ (w 0) hw0 0 0, hHinv_eq_γ (w 0) hw0 0 1]
      simp
    · dsimp [beltBtorUp5, beltBtor5]
      rw [Fin.sum_univ_two, hHinv_eq_γ (w 0) hw0 1 0, hHinv_eq_γ (w 0) hw0 1 1]
      simp
  have hcol0 := (collingHorizonTensor3_eq_zero_and_base_uFlat1 D).1
  refine ⟨hN_sm, hH_sm, hHinv_sm, hK_sm, hb0_sm, hbtor_sm, hH_det_pos, hH_sym, hHinv_sym,
    hdH_eq_2HK, fun y hy => ?_⟩
  let z := mkVec3 y 0 0
  have hz : z ∈ beltDomain3 := hy
  have hN_pos : 0 < beltN5 S g y := (sectionChartMetric3_block_pos_and_inv D hz).1
  have hN_ne : beltN5 S g y ≠ 0 := hN_pos.ne'
  let aN : ℝ := beltdN5 S g y / (2 * beltN5 S g y)
  have hdN_eq : deriv (beltN5 S g) y = 2 * aN * beltN5 S g y := by
    dsimp [aN, beltdN5]; field_simp [hN_ne]
  have hhd : ∀ {φ : ℝ → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) φ (Ioo (-1 : ℝ) 1) →
      HasDerivAt φ (deriv φ y) y :=
    fun hφ => ((hφ.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt (by simp)).hasDerivAt
  let chrY : Fin 3 → Fin 3 → Fin 3 → ℝ → ℝ :=
    fun c a b u => chrBlock02 (beltN5 S g u) (beltdN5 S g u) (beltH5 S g u)⁻¹ (beltdH5 S g u) c a b
  have hchrY_sm : ∀ c a b : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (chrY c a b) (Ioo (-1 : ℝ) 1) := by
    intro c a b
    fin_cases c <;> fin_cases a <;> fin_cases b <;>
      dsimp only [chrY, chrBlock02, Fin.isValue, Fin.reduceEq, ↓reduceDIte, ↓reduceIte,
        Fin.pred_succ]
    · exact hdN_sm.div (contDiffOn_const.mul hN_sm)
        fun u hu => mul_ne_zero two_ne_zero
          (sectionChartMetric3_block_pos_and_inv D (show mkVec3 u 0 0 ∈ beltDomain3 from hu)).1.ne'
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact (hdH_sm 0 0).neg.div (contDiffOn_const.mul hN_sm)
        fun u hu => mul_ne_zero two_ne_zero
          (sectionChartMetric3_block_pos_and_inv D (show mkVec3 u 0 0 ∈ beltDomain3 from hu)).1.ne'
    · exact (hdH_sm 0 1).neg.div (contDiffOn_const.mul hN_sm)
        fun u hu => mul_ne_zero two_ne_zero
          (sectionChartMetric3_block_pos_and_inv D (show mkVec3 u 0 0 ∈ beltDomain3 from hu)).1.ne'
    · exact contDiffOn_const
    · exact (hdH_sm 1 0).neg.div (contDiffOn_const.mul hN_sm)
        fun u hu => mul_ne_zero two_ne_zero
          (sectionChartMetric3_block_pos_and_inv D (show mkVec3 u 0 0 ∈ beltDomain3 from hu)).1.ne'
    · exact (hdH_sm 1 1).neg.div (contDiffOn_const.mul hN_sm)
        fun u hu => mul_ne_zero two_ne_zero
          (sectionChartMetric3_block_pos_and_inv D (show mkVec3 u 0 0 ∈ beltDomain3 from hu)).1.ne'
    · exact contDiffOn_const
    · exact hK_sm 0 0
    · exact hK_sm 0 1
    · exact hK_sm 0 0
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact hK_sm 0 1
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact hK_sm 1 0
    · exact hK_sm 1 1
    · exact hK_sm 1 0
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact hK_sm 1 1
    · exact contDiffOn_const
    · exact contDiffOn_const
  have hp_chr : ∀ c a b : Fin 3,
      pderiv3 0 (fun w => christoffel3 (S.sectionChartMetric3 g) w c a b) z = deriv (chrY c a b) y ∧
      pderiv3 1 (fun w => christoffel3 (S.sectionChartMetric3 g) w c a b) z = 0 ∧
      pderiv3 2 (fun w => christoffel3 (S.sectionChartMetric3 g) w c a b) z = 0 := fun c a b =>
    pderiv3_of_fn_y ((hchrY_sm c a b).differentiableOn (by simp))
      (fun w hw => christoffel3_sectionChartMetric3_eq_chrBlock02 D hw c a b) hz
  have hdH_sym : beltdH5 S g y 1 0 = beltdH5 S g y 0 1 := by
    change deriv (fun u => beltH5 S g u 1 0) y = deriv (fun u => beltH5 S g u 0 1) y
    have hev : (fun u => beltH5 S g u 1 0) =ᶠ[𝓝 y] fun u => beltH5 S g u 0 1 := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with u hu using hH_sym u hu
    exact hev.deriv_eq
  have hd_Hinv : ∀ i j : Fin 2,
      HasDerivAt (fun u => (beltH5 S g u)⁻¹ i j)
        (-2 * ∑ m : Fin 2, beltK5 S g y i m * (beltH5 S g y)⁻¹ m j) y := by
    have hmul_zero : ∀ i l : Fin 2,
        ∑ m : Fin 2, (deriv (fun u => (beltH5 S g u)⁻¹ i m) y * beltH5 S g y m l +
          (beltH5 S g y)⁻¹ i m * beltdH5 S g y m l) = 0 := by
      intro i l
      have hd_prod : HasDerivAt (fun u => ∑ m : Fin 2, (beltH5 S g u)⁻¹ i m * beltH5 S g u m l)
          (∑ m : Fin 2, (deriv (fun u => (beltH5 S g u)⁻¹ i m) y * beltH5 S g y m l +
            (beltH5 S g y)⁻¹ i m * beltdH5 S g y m l)) y :=
        HasDerivAt.fun_sum fun m _ => (hhd (hHinv_sm i m)).fun_mul (hhd (hH_sm m l))
      have hev_one : (fun u => ∑ m : Fin 2, (beltH5 S g u)⁻¹ i m * beltH5 S g u m l) =ᶠ[𝓝 y]
          fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ) i l := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with u hu
        have hm := Matrix.nonsing_inv_mul (beltH5 S g u)
          (isUnit_iff_ne_zero.mpr (hH_det_pos u hu).ne')
        simpa [Matrix.mul_apply] using congr_fun (congr_fun hm i) l
      exact hd_prod.unique ((hasDerivAt_const y _).congr_of_eventuallyEq hev_one)
    intro i j
    refine (hhd (hHinv_sm i j)).congr_deriv ?_
    have h1 : deriv (fun u => (beltH5 S g u)⁻¹ i j) y =
        ∑ l : Fin 2, (∑ m : Fin 2, deriv (fun u => (beltH5 S g u)⁻¹ i m) y * beltH5 S g y m l) *
          (beltH5 S g y)⁻¹ l j := by
      have hm := Matrix.mul_nonsing_inv (beltH5 S g y)
        (isUnit_iff_ne_zero.mpr (hH_det_pos y hy).ne')
      have hId : ∀ m : Fin 2, ∑ l : Fin 2, beltH5 S g y m l * (beltH5 S g y)⁻¹ l j =
          (1 : Matrix (Fin 2) (Fin 2) ℝ) m j := fun m => by
        simpa [Matrix.mul_apply] using congr_fun (congr_fun hm m) j
      calc
        deriv (fun u => (beltH5 S g u)⁻¹ i j) y
            = ∑ m : Fin 2, deriv (fun u => (beltH5 S g u)⁻¹ i m) y *
                (1 : Matrix (Fin 2) (Fin 2) ℝ) m j := by
              fin_cases j <;> simp [Matrix.one_apply]
        _ = ∑ m : Fin 2, deriv (fun u => (beltH5 S g u)⁻¹ i m) y *
              (∑ l : Fin 2, beltH5 S g y m l * (beltH5 S g y)⁻¹ l j) := by
              simp_rw [hId]
        _ = ∑ l : Fin 2, (∑ m : Fin 2, deriv (fun u => (beltH5 S g u)⁻¹ i m) y * beltH5 S g y m l) *
              (beltH5 S g y)⁻¹ l j := by
              simp only [Fin.sum_univ_two]; ring
    rw [h1]
    have h2 : ∀ l : Fin 2,
        ∑ m : Fin 2, deriv (fun u => (beltH5 S g u)⁻¹ i m) y * beltH5 S g y m l =
          -2 * beltK5 S g y i l := by
      intro l
      have hz0 := hmul_zero i l
      simp only [Fin.sum_univ_two] at hz0 ⊢
      dsimp [beltK5]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      linarith
    simp_rw [h2]
    simp only [Fin.sum_univ_two]; ring
  have hdH_eq_HK : ∀ i j : Fin 2,
      deriv (fun u => - beltdH5 S g u i j / (2 * beltN5 S g u)) y =
        2 * aN * (∑ m : Fin 2, beltH5 S g y i m * beltK5 S g y m j) / beltN5 S g y -
        (∑ m : Fin 2, (beltdH5 S g y i m * beltK5 S g y m j +
          beltH5 S g y i m * deriv (fun u => beltK5 S g u m j) y)) / beltN5 S g y := by
    intro i j
    have hHK_ev : (fun u => - beltdH5 S g u i j / (2 * beltN5 S g u)) =ᶠ[𝓝 y]
        fun u => - (∑ m : Fin 2, beltH5 S g u i m * beltK5 S g u m j) / beltN5 S g u := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with u hu
      rw [hdH_eq_2HK u hu i j]; ring
    rw [hHK_ev.deriv_eq]
    have hd_num : HasDerivAt (fun u => - ∑ m : Fin 2, beltH5 S g u i m * beltK5 S g u m j)
        (- ∑ m : Fin 2, (beltdH5 S g y i m * beltK5 S g y m j +
          beltH5 S g y i m * deriv (fun u => beltK5 S g u m j) y)) y :=
      (HasDerivAt.fun_sum fun m _ => (hhd (hH_sm i m)).fun_mul (hhd (hK_sm m j))).fun_neg
    have hd_quo := hd_num.fun_div (hhd hN_sm) hN_ne
    rw [hd_quo.deriv, hdN_eq]
    field_simp [hN_ne]
    ring
  have hdH_y_eq : ∀ i m : Fin 2,
      beltdH5 S g y i m = 2 * ∑ l : Fin 2, beltH5 S g y i l * beltK5 S g y l m :=
    hdH_eq_2HK y hy
  have hHinv_mul_H : ∀ k m : Fin 2,
      ∑ i : Fin 2, (beltH5 S g y)⁻¹ k i * beltH5 S g y i m =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) k m := fun k m => by
    have hm := Matrix.nonsing_inv_mul (beltH5 S g y)
      (isUnit_iff_ne_zero.mpr (hH_det_pos y hy).ne')
    simpa [Matrix.mul_apply] using congr_fun (congr_fun hm k) m
  have hp_tw : ∀ a : Fin 3,
      pderiv3 0 (fun w => horizonTwist3 S g w a) z =
        deriv (fun u => horizonTwist3 S g (mkVec3 u 0 0) a) y ∧
      pderiv3 1 (fun w => horizonTwist3 S g w a) z = 0 ∧
      pderiv3 2 (fun w => horizonTwist3 S g w a) z = 0 := by
    intro a
    have hsm_a : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u => horizonTwist3 S g (mkVec3 u 0 0) a) (Ioo (-1 : ℝ) 1) :=
      contDiffOn_Ioo_mkVec3 (contDiffOn_horizonTwist3 D a)
    exact pderiv3_of_fn_y (hsm_a.differentiableOn (by simp))
      (fun w _ => by simp [horizonTwist3, mkVec3]) hz
  have hchr_z : ∀ c a b : Fin 3,
      christoffel3 (S.sectionChartMetric3 g) z c a b = chrY c a b y :=
    fun c a b => christoffel3_sectionChartMetric3_eq_chrBlock02 D hz c a b
  have hderiv_chr_zero : ∀ c a b : Fin 3,
      (∀ u ∈ Ioo (-1 : ℝ) 1, chrY c a b u = 0) → deriv (chrY c a b) y = 0 := by
    intro c a b h0
    have hev : chrY c a b =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with u hu using h0 u hu
    rw [hev.deriv_eq, deriv_const]
  have h11_1 : ((1 : Fin 3).pred (by decide)) = 0 := rfl
  have h22_2 : ((2 : Fin 3).pred (by decide)) = 1 := rfl
  have hK_def : ∀ i j : Fin 2,
      ((1 / 2 : ℝ) • ((beltH5 S g y)⁻¹ * beltdH5 S g y)) i j = beltK5 S g y i j :=
    fun _ _ => rfl
  have hE00 :
      (- (deriv (fun u => beltK5 S g u 0 0) y + deriv (fun u => beltK5 S g u 1 1) y) +
        aN * beltKtr5 S g y - beltTrK2_5 S g y) -
        (deriv (beltB0_5 S g) y - aN * beltB0_5 S g y) -
        (1 / 2 : ℝ) * (beltB0_5 S g y) ^ 2 = 0 := by
    have h0 := hcol0 z hz 0 0
    unfold collingHorizonTensor3 ricci3 Coordinate.ricci riemann3 Coordinate.riemann covDerivCovec3 at h0
    simp only [Fin.sum_univ_three, Fin.isValue,
      (hp_chr _ _ _).1, (hp_chr _ _ _).2.1, (hp_chr _ _ _).2.2,
      (hp_tw _).1, hchr_z] at h0
    have hc000 : deriv (chrY 0 0 0) y - deriv (chrY 0 0 0) y = 0 := sub_self _
    have hc110 : deriv (chrY 1 1 0) y = deriv (fun u => beltK5 S g u 0 0) y := rfl
    have hc220 : deriv (chrY 2 2 0) y = deriv (fun u => beltK5 S g u 1 1) y := rfl
    rw [hc000, hc110, hc220] at h0
    dsimp only [chrY, chrBlock02, aN, beltKtr5, beltTrK2_5, beltB0_5, z] at h0 ⊢
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceDIte, ↓reduceIte, h11_1, h22_2,
      hK_def, Fin.sum_univ_two] at h0 ⊢
    have hb0_d : deriv (fun u => horizonTwist3 S g (mkVec3 u 0 0) 0) y =
        deriv (beltB0_5 S g) y := rfl
    rw [hb0_d] at h0
    nlinarith [sq (horizonTwist3 S g (mkVec3 y 0 0) 0)]
  have hE0j : ∀ j : Fin 2,
      deriv (fun u => beltBtor5 S g u j) y =
        2 * (beltK5 S g y 0 j * beltBtor5 S g y 0 + beltK5 S g y 1 j * beltBtor5 S g y 1) -
          beltB0_5 S g y * beltBtor5 S g y j := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have h0 := hcol0 z hz 0 1
      unfold collingHorizonTensor3 ricci3 Coordinate.ricci riemann3 Coordinate.riemann covDerivCovec3 at h0
      simp only [Fin.sum_univ_three, Fin.isValue,
        (hp_chr _ _ _).1, (hp_chr _ _ _).2.1, (hp_chr _ _ _).2.2,
        (hp_tw _).1, (hp_tw _).2.1, hchr_z] at h0
      have hz1 : deriv (chrY 0 1 0) y = 0 := hderiv_chr_zero 0 1 0 fun _ _ => rfl
      rw [hz1] at h0
      dsimp only [chrY, chrBlock02, beltB0_5, beltBtor5, z] at h0 ⊢
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceDIte, ↓reduceIte, h11_1, h22_2,
        hK_def, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h0 ⊢
      linarith
    · have h0 := hcol0 z hz 0 2
      unfold collingHorizonTensor3 ricci3 Coordinate.ricci riemann3 Coordinate.riemann covDerivCovec3 at h0
      simp only [Fin.sum_univ_three, Fin.isValue,
        (hp_chr _ _ _).1, (hp_chr _ _ _).2.1, (hp_chr _ _ _).2.2,
        (hp_tw _).1, (hp_tw _).2.2, hchr_z] at h0
      have hz1 : deriv (chrY 0 2 0) y = 0 := hderiv_chr_zero 0 2 0 fun _ _ => rfl
      rw [hz1] at h0
      dsimp only [chrY, chrBlock02, beltB0_5, beltBtor5, z] at h0 ⊢
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceDIte, ↓reduceIte, h11_1, h22_2,
        hK_def, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h0 ⊢
      linarith
  have hHK_sym : beltH5 S g y 0 1 * beltK5 S g y 0 0 + beltH5 S g y 1 1 * beltK5 S g y 1 0 =
      beltH5 S g y 0 0 * beltK5 S g y 0 1 + beltH5 S g y 0 1 * beltK5 S g y 1 1 := by
    have h := hdH_sym
    rw [hdH_y_eq 1 0, hdH_y_eq 0 1] at h
    simp only [Fin.sum_univ_two, Fin.isValue, hH_sym y hy] at h
    linarith
  have hEij_raw : ∀ i j : Fin 2,
      - (∑ m : Fin 2, beltH5 S g y i m * deriv (fun u => beltK5 S g u m j) y) / beltN5 S g y -
        ((beltKtr5 S g y - aN + beltB0_5 S g y) / beltN5 S g y) *
          (∑ m : Fin 2, beltH5 S g y i m * beltK5 S g y m j) -
        (1 / 2 : ℝ) * beltBtor5 S g y i * beltBtor5 S g y j = 0 := by
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · have h0 := hcol0 z hz 1 1
      unfold collingHorizonTensor3 ricci3 Coordinate.ricci riemann3 Coordinate.riemann covDerivCovec3 at h0
      simp only [Fin.sum_univ_three, Fin.isValue,
        (hp_chr _ _ _).1, (hp_chr _ _ _).2.1, (hp_chr _ _ _).2.2,
        (hp_tw _).2.1, hchr_z] at h0
      have hc0 : deriv (chrY 0 1 1) y = deriv (fun u => - beltdH5 S g u 0 0 / (2 * beltN5 S g u)) y := rfl
      rw [hc0, hdH_eq_HK 0 0] at h0
      dsimp only [chrY, chrBlock02, aN, beltKtr5, beltB0_5, beltBtor5, z] at h0 ⊢
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceDIte, ↓reduceIte, h11_1, h22_2,
        hK_def, Fin.sum_univ_two, Fin.succ_zero_eq_one] at h0 ⊢
      simp_rw [hdH_y_eq] at h0
      simp only [Fin.sum_univ_two, Fin.isValue, hH_sym y hy] at h0 ⊢
      field_simp [hN_ne] at h0 ⊢
      linear_combination h0 - 2 * beltN5 S g y * beltK5 S g y 1 0 * hHK_sym
    · have h0 := hcol0 z hz 2 1
      unfold collingHorizonTensor3 ricci3 Coordinate.ricci riemann3 Coordinate.riemann covDerivCovec3 at h0
      simp only [Fin.sum_univ_three, Fin.isValue,
        (hp_chr _ _ _).1, (hp_chr _ _ _).2.1, (hp_chr _ _ _).2.2,
        (hp_tw _).2.1, (hp_tw _).2.2, hchr_z] at h0
      have hc0 : deriv (chrY 0 1 2) y = deriv (fun u => - beltdH5 S g u 0 1 / (2 * beltN5 S g u)) y := rfl
      rw [hc0, hdH_eq_HK 0 1] at h0
      dsimp only [chrY, chrBlock02, aN, beltKtr5, beltB0_5, beltBtor5, z] at h0 ⊢
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceDIte, ↓reduceIte, h11_1, h22_2,
        hK_def, Fin.sum_univ_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h0 ⊢
      simp_rw [hdH_y_eq] at h0
      simp only [Fin.sum_univ_two, Fin.isValue, hH_sym y hy] at h0 ⊢
      field_simp [hN_ne] at h0 ⊢
      linear_combination h0 - (2 * beltN5 S g y * beltK5 S g y 1 1 -
        beltN5 S g y * horizonTwist3 S g (mkVec3 y 0 0) 0) * hHK_sym
    · have h0 := hcol0 z hz 1 2
      unfold collingHorizonTensor3 ricci3 Coordinate.ricci riemann3 Coordinate.riemann covDerivCovec3 at h0
      simp only [Fin.sum_univ_three, Fin.isValue,
        (hp_chr _ _ _).1, (hp_chr _ _ _).2.1, (hp_chr _ _ _).2.2,
        (hp_tw _).2.1, (hp_tw _).2.2, hchr_z] at h0
      have hc0 : deriv (chrY 0 2 1) y = deriv (fun u => - beltdH5 S g u 1 0 / (2 * beltN5 S g u)) y := rfl
      rw [hc0, hdH_eq_HK 1 0] at h0
      dsimp only [chrY, chrBlock02, aN, beltKtr5, beltB0_5, beltBtor5, z] at h0 ⊢
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceDIte, ↓reduceIte, h11_1, h22_2,
        hK_def, Fin.sum_univ_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h0 ⊢
      simp_rw [hdH_y_eq] at h0
      simp only [Fin.sum_univ_two, Fin.isValue, hH_sym y hy] at h0 ⊢
      field_simp [hN_ne] at h0 ⊢
      linear_combination h0 + (2 * beltN5 S g y * beltK5 S g y 0 0 -
        beltN5 S g y * horizonTwist3 S g (mkVec3 y 0 0) 0) * hHK_sym
    · have h0 := hcol0 z hz 2 2
      unfold collingHorizonTensor3 ricci3 Coordinate.ricci riemann3 Coordinate.riemann covDerivCovec3 at h0
      simp only [Fin.sum_univ_three, Fin.isValue,
        (hp_chr _ _ _).1, (hp_chr _ _ _).2.1, (hp_chr _ _ _).2.2,
        (hp_tw _).2.2, hchr_z] at h0
      have hc0 : deriv (chrY 0 2 2) y = deriv (fun u => - beltdH5 S g u 1 1 / (2 * beltN5 S g u)) y := rfl
      rw [hc0, hdH_eq_HK 1 1] at h0
      dsimp only [chrY, chrBlock02, aN, beltKtr5, beltB0_5, beltBtor5, z] at h0 ⊢
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceDIte, ↓reduceIte, h11_1, h22_2,
        hK_def, Fin.sum_univ_two, Fin.succ_one_eq_two] at h0 ⊢
      simp_rw [hdH_y_eq] at h0
      simp only [Fin.sum_univ_two, Fin.isValue, hH_sym y hy] at h0 ⊢
      field_simp [hN_ne] at h0 ⊢
      linear_combination h0 + 2 * beltN5 S g y * beltK5 S g y 0 1 * hHK_sym
  have hEK : ∀ k j : Fin 2,
      deriv (fun u => beltK5 S g u k j) y =
        -(beltKtr5 S g y - aN + beltB0_5 S g y) * beltK5 S g y k j -
          (beltN5 S g y / 2) * beltBtorUp5 S g y k * beltBtor5 S g y j := by
    have hrow : ∀ k j : Fin 2,
        (∑ m : Fin 2, (∑ i : Fin 2, (beltH5 S g y)⁻¹ k i * beltH5 S g y i m) *
          deriv (fun u => beltK5 S g u m j) y) +
        (beltKtr5 S g y - aN + beltB0_5 S g y) *
          (∑ m : Fin 2, (∑ i : Fin 2, (beltH5 S g y)⁻¹ k i * beltH5 S g y i m) * beltK5 S g y m j) +
        (beltN5 S g y / 2) * beltBtorUp5 S g y k * beltBtor5 S g y j = 0 := by
      intro k j
      have hsum0 : ∑ i : Fin 2, (-beltN5 S g y * (beltH5 S g y)⁻¹ k i) *
          (- (∑ m : Fin 2, beltH5 S g y i m * deriv (fun u => beltK5 S g u m j) y) / beltN5 S g y -
            ((beltKtr5 S g y - aN + beltB0_5 S g y) / beltN5 S g y) *
              (∑ m : Fin 2, beltH5 S g y i m * beltK5 S g y m j) -
            (1 / 2 : ℝ) * beltBtor5 S g y i * beltBtor5 S g y j) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hEij_raw i j, mul_zero]
      have hrew : ∑ i : Fin 2, (-beltN5 S g y * (beltH5 S g y)⁻¹ k i) *
          (- (∑ m : Fin 2, beltH5 S g y i m * deriv (fun u => beltK5 S g u m j) y) / beltN5 S g y -
            ((beltKtr5 S g y - aN + beltB0_5 S g y) / beltN5 S g y) *
              (∑ m : Fin 2, beltH5 S g y i m * beltK5 S g y m j) -
            (1 / 2 : ℝ) * beltBtor5 S g y i * beltBtor5 S g y j) =
          (∑ m : Fin 2, (∑ i : Fin 2, (beltH5 S g y)⁻¹ k i * beltH5 S g y i m) *
            deriv (fun u => beltK5 S g u m j) y) +
          (beltKtr5 S g y - aN + beltB0_5 S g y) *
            (∑ m : Fin 2, (∑ i : Fin 2, (beltH5 S g y)⁻¹ k i * beltH5 S g y i m) * beltK5 S g y m j) +
          (beltN5 S g y / 2) * beltBtorUp5 S g y k * beltBtor5 S g y j := by
        dsimp [beltBtorUp5]
        simp only [Fin.sum_univ_two]
        field_simp [hN_ne]
        ring
      rwa [hrew] at hsum0
    refine Fin.forall_fin_two.mpr ⟨fun j => ?_, fun j => ?_⟩
    · have h0 := hrow 0 j
      simp_rw [hHinv_mul_H] at h0
      simp only [Fin.sum_univ_two, Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h0
      linarith
    · have h0 := hrow 1 j
      simp_rw [hHinv_mul_H] at h0
      simp only [Fin.sum_univ_two, Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h0
      linarith
  have hdiv_raw :
      divVec3 (S.sectionChartMetric3 g) (horizonTwistUpper3 S g) z =
        deriv (fun u => beltB0_5 S g u / beltN5 S g u) y +
          (aN + beltKtr5 S g y) * (beltB0_5 S g y / beltN5 S g y) := by
    have hb0N_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => beltB0_5 S g u / beltN5 S g u) (Ioo (-1 : ℝ) 1) :=
      hb0_sm.div hN_sm fun u hu =>
        (sectionChartMetric3_block_pos_and_inv D (show mkVec3 u 0 0 ∈ beltDomain3 from hu)).1.ne'
    have hbup1_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => beltBtorUp5 S g u 0) (Ioo (-1 : ℝ) 1) :=
      ContDiffOn.sum fun j _ => (hHinv_sm 0 j).mul (hbtor_sm j)
    have hbup2_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => beltBtorUp5 S g u 1) (Ioo (-1 : ℝ) 1) :=
      ContDiffOn.sum fun j _ => (hHinv_sm 1 j).mul (hbtor_sm j)
    have hp0 := (pderiv3_of_fn_y (hb0N_sm.differentiableOn (by simp))
      (fun w hw => (hbup_eq w hw).1) hz).1
    have hp1 := (pderiv3_of_fn_y (hbup1_sm.differentiableOn (by simp))
      (fun w hw => (hbup_eq w hw).2.1) hz).2.1
    have hp2 := (pderiv3_of_fn_y (hbup2_sm.differentiableOn (by simp))
      (fun w hw => (hbup_eq w hw).2.2) hz).2.2
    unfold divVec3
    simp only [Fin.sum_univ_three, Fin.isValue,
      hp0, hp1, hp2, hchr_z,
      (hbup_eq z hz).1, (hbup_eq z hz).2.1, (hbup_eq z hz).2.2]
    dsimp only [chrY, chrBlock02, z, aN, beltKtr5]
    simp only [mkVec3_apply_zero, Fin.isValue, Fin.reduceEq, ↓reduceDIte, ↓reduceIte,
      h11_1, h22_2, hK_def]
    ring
  have hktr_p : deriv (fun u => beltK5 S g u 0 0) y + deriv (fun u => beltK5 S g u 1 1) y =
      -(beltKtr5 S g y - aN + beltB0_5 S g y) * beltKtr5 S g y -
        (beltN5 S g y / 2) * beltBtorSq5 S g y := by
    rw [hEK 0 0, hEK 1 1]
    dsimp [beltKtr5, beltBtorSq5]
    simp only [Fin.sum_univ_two]
    ring
  have hb0_p : deriv (beltB0_5 S g) y =
      aN * beltB0_5 S g y - (1 / 2 : ℝ) * (beltB0_5 S g y) ^ 2 +
        ((beltKtr5 S g y - aN + beltB0_5 S g y) * beltKtr5 S g y +
          (beltN5 S g y / 2) * beltBtorSq5 S g y) +
        aN * beltKtr5 S g y - beltTrK2_5 S g y := by
    linarith [hE00, hktr_p]
  have hA_alg : 2 * collingInvariant5 S g y =
      (collingBeltFactor5 S g y / beltN5 S g y) * beltM5 S g y := by
    have hd_quo := (hhd hb0_sm).fun_div (hhd hN_sm) hN_ne
    unfold collingInvariant5
    change 2 * ((collingBeltFactor5 S g y / 2) *
        (divVec3 (S.sectionChartMetric3 g) (horizonTwistUpper3 S g) z +
          horizonTwist3 S g z 0 * horizonTwistUpper3 S g z 0 -
          (horizonTwist3 S g z 1 * horizonTwistUpper3 S g z 1 +
            horizonTwist3 S g z 2 * horizonTwistUpper3 S g z 2))) = _
    rw [hdiv_raw, hd_quo.deriv, hdN_eq,
        (hbup_eq z hz).1, (hbup_eq z hz).2.1, (hbup_eq z hz).2.2]
    have hz0 : z 0 = y := by simp [z, mkVec3]
    have htw_z : horizonTwist3 S g z 0 = beltB0_5 S g y ∧
        horizonTwist3 S g z 1 = beltBtor5 S g y 0 ∧
        horizonTwist3 S g z 2 = beltBtor5 S g y 1 := ⟨rfl, rfl, rfl⟩
    rw [hz0, htw_z.1, htw_z.2.1, htw_z.2.2, hb0_p]
    dsimp only [beltM5, beltBtorSq5]
    simp only [Fin.sum_univ_two]
    field_simp [hN_ne]
    ring
  exact ⟨hd_Hinv, hEK, hE0j, hb0_p, hdiv_raw, hA_alg⟩

/-- **Colling Conservation Law (`A_Col'(y) = 0`)**:
For every smooth 5D mean-degenerate pure-vacuum horizon collar
`FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂`, `collingInvariant5 S g y = collingInvariant5 S g 0`
for all `y ∈ (-1, 1)`. -/
theorem collingInvariant5_const
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) :
    ∀ y ∈ Ioo (-1 : ℝ) 1, collingInvariant5 S g y = collingInvariant5 S g 0 := by
  obtain ⟨hN_sm, _, _, hK_sm, hb0_sm, hbtor_sm, _, _, hHinv_sym, _, hode⟩ :=
    belt_1d_smooth_and_ode D
  let A_fn : ℝ → ℝ := fun u => (collingBeltFactor5 S g u / (2 * beltN5 S g u)) * beltM5 S g u
  have hA_deriv : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt A_fn 0 y := by
    intro y hy
    obtain ⟨hd_Hinv, hEK, hE0j, hb0_p, _, _⟩ := hode y hy
    have hN_ne : beltN5 S g y ≠ 0 :=
      (sectionChartMetric3_block_pos_and_inv D (show mkVec3 y 0 0 ∈ beltDomain3 from hy)).1.ne'
    let aN : ℝ := beltdN5 S g y / (2 * beltN5 S g y)
    have hdN_eq : deriv (beltN5 S g) y = 2 * aN * beltN5 S g y := by
      dsimp [aN, beltdN5]; field_simp [hN_ne]
    have hhd : ∀ {φ : ℝ → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) φ (Ioo (-1 : ℝ) 1) →
        HasDerivAt φ (deriv φ y) y :=
      fun hφ => ((hφ.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt (by simp)).hasDerivAt
    let bKb : ℝ := ∑ i : Fin 2, ∑ j : Fin 2,
      beltBtor5 S g y i * beltK5 S g y i j * beltBtorUp5 S g y j
    have hktr_p : deriv (fun u => beltK5 S g u 0 0) y + deriv (fun u => beltK5 S g u 1 1) y =
        -(beltKtr5 S g y - aN + beltB0_5 S g y) * beltKtr5 S g y -
          (beltN5 S g y / 2) * beltBtorSq5 S g y := by
      rw [hEK 0 0, hEK 1 1]
      dsimp [beltKtr5, beltBtorSq5, aN]
      simp only [Fin.sum_univ_two]
      ring
    have hd_ktr : HasDerivAt (beltKtr5 S g)
        (-(beltKtr5 S g y - aN + beltB0_5 S g y) * beltKtr5 S g y -
          (beltN5 S g y / 2) * beltBtorSq5 S g y) y := by
      unfold beltKtr5
      exact ((hhd (hK_sm 0 0)).fun_add (hhd (hK_sm 1 1))).congr_deriv hktr_p
    have hd_trK2 : HasDerivAt (beltTrK2_5 S g)
        (-2 * (beltKtr5 S g y - aN + beltB0_5 S g y) * beltTrK2_5 S g y -
          beltN5 S g y * bKb) y := by
      have hd_raw : HasDerivAt (beltTrK2_5 S g)
          (∑ i : Fin 2, ∑ j : Fin 2,
            (deriv (fun u => beltK5 S g u i j) y * beltK5 S g y j i +
              beltK5 S g y i j * deriv (fun u => beltK5 S g u j i) y)) y := by
        unfold beltTrK2_5
        exact HasDerivAt.fun_sum fun i _ =>
          HasDerivAt.fun_sum fun j _ => (hhd (hK_sm i j)).fun_mul (hhd (hK_sm j i))
      refine hd_raw.congr_deriv ?_
      simp only [Fin.sum_univ_two, Fin.isValue,
        hEK 0 0, hEK 0 1, hEK 1 0, hEK 1 1]
      dsimp [beltTrK2_5, bKb, beltBtorUp5, aN]
      simp only [Fin.sum_univ_two, Fin.isValue, hHinv_sym y hy]
      ring
    have hd_btorSq : HasDerivAt (beltBtorSq5 S g)
        (2 * bKb - 2 * beltB0_5 S g y * beltBtorSq5 S g y) y := by
      have hfn : beltBtorSq5 S g = fun u => ∑ i : Fin 2, ∑ j : Fin 2,
          beltBtor5 S g u i * (beltH5 S g u)⁻¹ i j * beltBtor5 S g u j := by
        ext u; dsimp [beltBtorSq5, beltBtorUp5]; simp only [Fin.sum_univ_two]; ring
      have hd_raw : HasDerivAt (beltBtorSq5 S g)
          (∑ i : Fin 2, ∑ j : Fin 2,
            ((deriv (fun u => beltBtor5 S g u i) y * (beltH5 S g y)⁻¹ i j +
              beltBtor5 S g y i * (-2 * ∑ m : Fin 2, beltK5 S g y i m * (beltH5 S g y)⁻¹ m j)) *
                beltBtor5 S g y j +
              beltBtor5 S g y i * (beltH5 S g y)⁻¹ i j *
                deriv (fun u => beltBtor5 S g u j) y)) y := by
        rw [hfn]
        exact HasDerivAt.fun_sum fun i _ =>
          HasDerivAt.fun_sum fun j _ =>
            (((hhd (hbtor_sm i)).fun_mul (hd_Hinv i j)).fun_mul (hhd (hbtor_sm j)))
      refine hd_raw.congr_deriv ?_
      simp only [Fin.sum_univ_two, Fin.isValue, hE0j 0, hE0j 1]
      dsimp [beltBtorSq5, bKb, beltBtorUp5]
      simp only [Fin.sum_univ_two, Fin.isValue, hHinv_sym y hy]
      ring
    have hd_b0 : HasDerivAt (beltB0_5 S g) (deriv (beltB0_5 S g) y) y := hhd hb0_sm
    have hd_N : HasDerivAt (beltN5 S g) (2 * aN * beltN5 S g y) y :=
      (hhd hN_sm).congr_deriv hdN_eq
    have hd_M : HasDerivAt (beltM5 S g) ((2 * aN - beltB0_5 S g y) * beltM5 S g y) y := by
      have hd_ktr2 : HasDerivAt (fun u => (beltKtr5 S g u) ^ 2) (2 * beltKtr5 S g y *
          (-(beltKtr5 S g y - aN + beltB0_5 S g y) * beltKtr5 S g y -
            (beltN5 S g y / 2) * beltBtorSq5 S g y)) y := by
        simpa [pow_one] using hd_ktr.fun_pow 2
      have hd_2kb : HasDerivAt (fun u => 2 * beltKtr5 S g u * beltB0_5 S g u)
          ((2 * (-(beltKtr5 S g y - aN + beltB0_5 S g y) * beltKtr5 S g y -
            (beltN5 S g y / 2) * beltBtorSq5 S g y)) * beltB0_5 S g y +
            (2 * beltKtr5 S g y) * deriv (beltB0_5 S g) y) y :=
        (hd_ktr.const_mul 2).fun_mul hd_b0
      have hd_b02 : HasDerivAt (fun u => (1 / 2 : ℝ) * (beltB0_5 S g u) ^ 2)
          ((1 / 2 : ℝ) * (2 * beltB0_5 S g y * deriv (beltB0_5 S g) y)) y := by
        simpa [pow_one] using (hd_b0.fun_pow 2).const_mul (1 / 2 : ℝ)
      have hd_Nb : HasDerivAt (fun u => (1 / 2 : ℝ) * beltN5 S g u * beltBtorSq5 S g u)
          (((1 / 2 : ℝ) * (2 * aN * beltN5 S g y)) * beltBtorSq5 S g y +
            ((1 / 2 : ℝ) * beltN5 S g y) * (2 * bKb - 2 * beltB0_5 S g y * beltBtorSq5 S g y)) y :=
        (hd_N.const_mul (1 / 2 : ℝ)).fun_mul hd_btorSq
      have htot := (((hd_ktr2.fun_sub hd_trK2).fun_add hd_2kb).fun_add hd_b02).fun_sub hd_Nb
      change HasDerivAt (beltM5 S g) _ y at htot
      refine htot.congr_deriv ?_
      rw [hb0_p]
      dsimp only [beltM5, aN]
      ring
    have hd_Γ : HasDerivAt (collingBeltFactor5 S g)
        (beltB0_5 S g y * collingBeltFactor5 S g y) y :=
      hasDerivAt_collingBeltFactor5 D hy
    have hd_2N : HasDerivAt (fun u => 2 * beltN5 S g u) (2 * (2 * aN * beltN5 S g y)) y :=
      hd_N.const_mul 2
    have h2N_ne : 2 * beltN5 S g y ≠ 0 := mul_ne_zero two_ne_zero hN_ne
    have hd_prod := (hd_Γ.fun_div hd_2N h2N_ne).fun_mul hd_M
    change HasDerivAt A_fn _ y at hd_prod
    refine hd_prod.congr_deriv ?_
    field_simp [hN_ne]
    ring
  have hA_fn_eq : ∀ u ∈ Ioo (-1 : ℝ) 1, collingInvariant5 S g u = A_fn u := by
    intro u hu
    have hNu : beltN5 S g u ≠ 0 :=
      (sectionChartMetric3_block_pos_and_inv D (show mkVec3 u 0 0 ∈ beltDomain3 from hu)).1.ne'
    have h2 := (hode u hu).2.2.2.2.2
    dsimp only [A_fn]
    field_simp [hNu] at h2 ⊢
    linarith
  have h0_mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  intro y hy
  rw [hA_fn_eq y hy, hA_fn_eq 0 h0_mem]
  rcases lt_trichotomy 0 y with hlt | rfl | hgt
  · have hsub : Icc 0 y ⊆ Ioo (-1 : ℝ) 1 :=
      fun u hu => ⟨by linarith [hu.1], lt_of_le_of_lt hu.2 hy.2⟩
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope A_fn (fun _ => 0) hlt
      (fun u hu => (hA_deriv u (hsub hu)).continuousAt.continuousWithinAt)
      (fun u hu => hA_deriv u (hsub ⟨hu.1.le, hu.2.le⟩))
    have h0 : A_fn y - A_fn 0 = 0 :=
      (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
    linarith
  · rfl
  · have hsub : Icc y 0 ⊆ Ioo (-1 : ℝ) 1 :=
      fun u hu => ⟨lt_of_lt_of_le hy.1 hu.1, by linarith [hu.2]⟩
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope A_fn (fun _ => 0) hgt
      (fun u hu => (hA_deriv u (hsub hu)).continuousAt.continuousWithinAt)
      (fun u hu => hA_deriv u (hsub ⟨hu.1.le, hu.2.le⟩))
    have h0 : A_fn 0 - A_fn y = 0 :=
      (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hgt.ne')
    linarith

private def meridianNorm5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (α : ℝ) : ℝ :=
  quadForm5 (g (embed4_5 0 (S.meridianArc α))) (embed4_5 0 (deriv S.meridianArc α))

private lemma meridianNorm5_cont_pos_and_belt
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) :
    Continuous (meridianNorm5 S g) ∧
    (∀ α ∈ Icc (0 : ℝ) Real.pi, 0 < meridianNorm5 S g α) ∧
    (∀ y ∈ Ioo (-1 : ℝ) 1,
      meridianNorm5 S g (Real.arccos y) = (1 - y ^ 2) * beltN5 S g y) := by
  have hm_sm : ContDiff ℝ (⊤ : ℕ∞) (fun α : ℝ => embed4_5 0 (S.meridianArc α)) :=
    contDiff_embed4_5.comp (contDiff_const.prodMk S.smooth_meridianArc)
  have hm_maps : MapsTo (fun α : ℝ => embed4_5 0 (S.meridianArc α)) Set.univ S.collarDomain5 :=
    fun α _ => by
      change proj4 (embed4_5 0 (S.meridianArc α)) ∈ S.U_shell
      rw [proj4_embed4_5]
      exact (meridianArc_mem_crossSectionSet3 S α).1
  have hderiv_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv S.meridianArc) := by
    have heq : deriv S.meridianArc = fun α => fderiv ℝ S.meridianArc α 1 :=
      funext fun _ => rfl
    rw [heq]
    exact (S.smooth_meridianArc.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hdm_sm : ContDiff ℝ (⊤ : ℕ∞) (fun α : ℝ => embed4_5 0 (deriv S.meridianArc α)) :=
    contDiff_embed4_5.comp (contDiff_const.prodMk hderiv_sm)
  have hcont : Continuous (meridianNorm5 S g) := by
    rw [← continuousOn_univ]
    unfold meridianNorm5 quadForm5 bilinForm5
    refine continuousOn_finsetSum Finset.univ fun μ _ =>
      continuousOn_finsetSum Finset.univ fun ν _ => ?_
    exact (((D.vacuum.smooth μ ν).continuousOn.comp hm_sm.continuous.continuousOn hm_maps).mul
      ((proj5CLM μ).continuous.comp hdm_sm.continuous).continuousOn).mul
      ((proj5CLM ν).continuous.comp hdm_sm.continuous).continuousOn
  have hdm_belt : ∀ α ∈ Ioo (0 : ℝ) Real.pi,
      deriv S.meridianArc α = (-Real.sin α) • S.chartDy (Real.cos α) 0 0 := by
    intro α hα
    have hcos_mem : Real.cos α ∈ Ioo (-1 : ℝ) 1 := by
      have hlt1 : Real.cos α < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hα.1.le, hα.2.le⟩ hα.1
      have hgt1 : Real.cos Real.pi < Real.cos α :=
        Real.strictAntiOn_cos ⟨hα.1.le, hα.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hα.2
      rw [Real.cos_zero] at hlt1; rw [Real.cos_pi] at hgt1
      exact ⟨hgt1, hlt1⟩
    have hz_belt : mkVec3 (Real.cos α) 0 0 ∈ beltDomain3 := hcos_mem
    have hev : S.meridianArc =ᶠ[𝓝 α] fun τ => S.chart (Real.cos τ) 0 0 := by
      filter_upwards [Ioo_mem_nhds hα.1 hα.2] with τ hτ
      exact S.meridianArc_eq_chart τ ⟨hτ.1.le, hτ.2.le⟩
    ext i
    have hci : deriv ((fun q : Vec4 => q i) ∘ S.meridianArc) α = deriv S.meridianArc α i :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt α
        ((S.smooth_meridianArc.differentiable (by simp) α).hasDerivAt))).deriv
    rw [← hci, (hev.fun_comp (fun q : Vec4 => q i)).deriv_eq]
    let Φi : Vec3 → ℝ := fun z => S.chart (z 0) (z 1) (z 2) i
    have hΦi_d : DifferentiableAt ℝ Φi (mkVec3 (Real.cos α) 0 0) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
        S.smooth_chart_belt).contDiffAt (isOpen_beltDomain3.mem_nhds hz_belt)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun τ : ℝ => mkVec3 (Real.cos τ) 0 0)
        ((-Real.sin α) • basisVec3 0) α := by
      have hmk : (fun τ : ℝ => mkVec3 (Real.cos τ) 0 0) =
          fun τ : ℝ => (Real.cos τ) • basisVec3 0 := by
        ext τ a; fin_cases a <;> simp [mkVec3, basisVec3, EuclideanSpace.single]
      rw [hmk]
      exact (Real.hasDerivAt_cos α).smul_const (basisVec3 0)
    have hchain := hΦi_d.hasFDerivAt.comp_hasDerivAt α hγ
    have hfn : Φi ∘ (fun τ : ℝ => mkVec3 (Real.cos τ) 0 0) =
        (fun q : Vec4 => q i) ∘ (fun τ : ℝ => S.chart (Real.cos τ) 0 0) := rfl
    rw [← hfn, hchain.deriv, map_smul, smul_eq_mul]
    simp [CompactT2HorizonShell3.chartDy, pderiv3, Coordinate.partialAlong, Φi]
  have hnorm_Ioo : Set.EqOn (fun α : ℝ => ∑ i : Fin 4, (deriv S.meridianArc α i) ^ 2)
      (fun _ => 1 / S.c_mer) (Ioo (0 : ℝ) Real.pi) := by
    intro α hα
    dsimp only
    let y := Real.cos α
    have hy : y ∈ Ioo (-1 : ℝ) 1 := by
      have hlt1 : Real.cos α < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hα.1.le, hα.2.le⟩ hα.1
      have hgt1 : Real.cos Real.pi < Real.cos α :=
        Real.strictAntiOn_cos ⟨hα.1.le, hα.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hα.2
      rw [Real.cos_zero] at hlt1; rw [Real.cos_pi] at hgt1
      exact ⟨hgt1, hlt1⟩
    have h1my2_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hc_ne : S.c_mer ≠ 0 := S.hc_mer.ne'
    have h1my2_ne : 1 - y ^ 2 ≠ 0 := h1my2_pos.ne'
    have hdy_eq : S.chartDy y 0 0 =
        (1 / (S.c_mer * (1 - y ^ 2))) •
          ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i => pderiv4 i S.y_fn (S.chart y 0 0)) :=
      S.chartDy_eq_gradY y hy 0 0
    have hsec := S.chart_mem_section y ⟨hy.1.le, hy.2.le⟩ 0 0
    have hyfn : S.y_fn (S.chart y 0 0) = y := S.chart_y_fn y ⟨hy.1.le, hy.2.le⟩ 0 0
    have hgrad_sq := S.gradY_norm_sq (S.chart y 0 0) hsec.1 hsec.2
    rw [hyfn] at hgrad_sq
    have hsin_sq : (Real.sin α) ^ 2 = 1 - y ^ 2 := by
      dsimp [y]; linarith [Real.sin_sq_add_cos_sq α]
    rw [hdm_belt α hα]
    change ∑ i : Fin 4, (((-Real.sin α) • S.chartDy y 0 0) i) ^ 2 = 1 / S.c_mer
    rw [hdy_eq]
    have hsum_eq :
        ∑ i : Fin 4,
          (((-Real.sin α) • ((1 / (S.c_mer * (1 - y ^ 2))) •
            ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun j => pderiv4 j S.y_fn (S.chart y 0 0)))) i) ^ 2 =
        (Real.sin α) ^ 2 * (1 / (S.c_mer * (1 - y ^ 2))) ^ 2 *
          ∑ i : Fin 4, (pderiv4 i S.y_fn (S.chart y 0 0)) ^ 2 := by
      simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      change (-Real.sin α * (1 / (S.c_mer * (1 - y ^ 2)) * pderiv4 0 S.y_fn (S.chart y 0 0))) ^ 2 +
        (-Real.sin α * (1 / (S.c_mer * (1 - y ^ 2)) * pderiv4 1 S.y_fn (S.chart y 0 0))) ^ 2 +
        (-Real.sin α * (1 / (S.c_mer * (1 - y ^ 2)) * pderiv4 2 S.y_fn (S.chart y 0 0))) ^ 2 +
        (-Real.sin α * (1 / (S.c_mer * (1 - y ^ 2)) * pderiv4 3 S.y_fn (S.chart y 0 0))) ^ 2 = _
      ring
    rw [hsum_eq, hgrad_sq, hsin_sq]
    field_simp [hc_ne, h1my2_ne]
  have hnorm_Icc : ∀ α ∈ Icc (0 : ℝ) Real.pi,
      ∑ i : Fin 4, (deriv S.meridianArc α i) ^ 2 = 1 / S.c_mer := by
    have hc_lhs : Continuous (fun α : ℝ => ∑ i : Fin 4, (deriv S.meridianArc α i) ^ 2) :=
      continuous_finsetSum Finset.univ fun i _ =>
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hderiv_sm.continuous).pow 2)
    have hcl := hnorm_Ioo.closure hc_lhs continuous_const
    rwa [closure_Ioo Real.pi_pos.ne] at hcl
  refine ⟨hcont, ?_, ?_⟩
  · intro α hα
    have hne : deriv S.meridianArc α ≠ 0 := by
      intro h0
      have hs := hnorm_Icc α hα
      rw [h0] at hs
      simp at hs
      linarith [S.hc_mer, div_pos one_pos S.hc_mer]
    exact D.section_spacelike (S.meridianArc α) (meridianArc_mem_crossSectionSet3 S α)
      (deriv S.meridianArc α) (inner_gradR4_deriv_meridianArc S α) hne
  · intro y hy
    have hα : Real.arccos y ∈ Ioo (0 : ℝ) Real.pi :=
      ⟨Real.arccos_pos.mpr hy.2, Real.arccos_lt_pi.mpr hy.1⟩
    unfold meridianNorm5 beltN5 beltMetric0_5 CompactT2HorizonShell3.sectionChartMetric3
      quadForm5 bilinForm5
    rw [hdm_belt (Real.arccos y) hα, S.meridianArc_eq_chart (Real.arccos y) ⟨hα.1.le, hα.2.le⟩,
        Real.cos_arccos hy.1.le hy.2.le, Real.sin_arccos]
    have hem : ∀ ν : Fin 5,
        embed4_5 0 ((-Real.sqrt (1 - y ^ 2)) • S.chartDy y 0 0) ν =
          (-Real.sqrt (1 - y ^ 2)) * embed4_5 0 (S.chartDy y 0 0) ν := fun ν => by
      fin_cases ν <;> simp [embed4_5, mkVec5]
    simp_rw [hem]
    have hsq : (-Real.sqrt (1 - y ^ 2)) ^ 2 = 1 - y ^ 2 := by
      rw [neg_sq, Real.sq_sqrt (by nlinarith [hy.1, hy.2])]
    dsimp only [CompactT2HorizonShell3.chartDy, mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two]
    calc
      ∑ μ : Fin 5, ∑ ν : Fin 5,
          g (embed4_5 0 (S.chart y 0 0)) μ ν *
            (-Real.sqrt (1 - y ^ 2) * embed4_5 0 (S.chartDy y 0 0) μ) *
            (-Real.sqrt (1 - y ^ 2) * embed4_5 0 (S.chartDy y 0 0) ν) =
        (-Real.sqrt (1 - y ^ 2)) ^ 2 *
          ∑ μ : Fin 5, ∑ ν : Fin 5,
            g (embed4_5 0 (S.chart y 0 0)) μ ν *
              embed4_5 0 (S.chartDy y 0 0) μ * embed4_5 0 (S.chartDy y 0 0) ν := by
        simp only [Fin.sum_univ_five]; ring
      _ = (1 - y ^ 2) *
          ∑ μ : Fin 5, ∑ ν : Fin 5,
            g (embed4_5 0 (S.chart y 0 0)) μ ν *
              embed4_5 0 (S.chartDy y 0 0) μ * embed4_5 0 (S.chartDy y 0 0) ν := by
        rw [hsq]

/-- **Strict Positivity of the Colling Horizon Constant (`c₀ = -A_Col(0) > 0`)**:
on any non-Ricci-flat compact `T²`-fibered 3-manifold `(Σ³, γ)` satisfying the 5D vacuum
Dunajski–Lucietti–Colling near-horizon system, `0 < collingPosConst5 S g`. -/
theorem collingPosConst5_pos
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) :
    0 < collingPosConst5 S g := by
  obtain ⟨hN_sm, hH_sm, _, hK_sm, hb0_sm, _, hH_det_pos, _, _, hdH_eq_2HK, hode⟩ :=
    belt_1d_smooth_and_ode D
  obtain ⟨hmn_cont, hmn_pos, hmn_belt⟩ := meridianNorm5_cont_pos_and_belt D
  obtain ⟨c_torus, hc_torus_pos, htor_ell⟩ := torus2_inv_uniform_elliptic_lower_bound D
  let Φ_ext : ℝ → ℝ := fun y =>
    -Real.sqrt (1 - y ^ 2) *
      S.sectionVolDensity4 g (embed4_5 0 (S.chart y 0 0)) *
      S.surfJac y *
      collingBeltFactor5 S g y *
      (meridianTwist5 S g (Real.arccos y) / meridianNorm5 S g (Real.arccos y))
  have hΦ_m1 : Φ_ext (-1) = 0 := by simp [Φ_ext]
  have hΦ_p1 : Φ_ext 1 = 0 := by simp [Φ_ext]
  have hΦ_cont : ContinuousOn Φ_ext (Icc (-1 : ℝ) 1) := by
    have hch_c : ContinuousOn (fun y : ℝ => embed4_5 0 (S.chart y 0 0)) (Icc (-1 : ℝ) 1) :=
      (contDiff_embed4_5.continuous.comp
        (continuous_const.prodMk
          (S.cont_chart.comp
            (continuous_id.prodMk (continuous_const.prodMk continuous_const))))).continuousOn
    have hch_m : MapsTo (fun y : ℝ => embed4_5 0 (S.chart y 0 0)) (Icc (-1 : ℝ) 1) S.collarDomain5 :=
      fun y hy => by
        change proj4 (embed4_5 0 (S.chart y 0 0)) ∈ S.U_shell
        rw [proj4_embed4_5]
        exact (S.chart_mem_section y hy 0 0).1
    have hvol_c : ContinuousOn
        (fun y : ℝ => S.sectionVolDensity4 g (embed4_5 0 (S.chart y 0 0))) (Icc (-1 : ℝ) 1) :=
      (continuousOn_sectionVolDensity4 S D.vacuum.smooth).comp hch_c hch_m
    have hsq_c : Continuous (fun y : ℝ => -Real.sqrt (1 - y ^ 2)) :=
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).neg
    have htw_c : Continuous (fun y : ℝ => meridianTwist5 S g (Real.arccos y)) :=
      (contDiff_meridianTwist5 S D.vacuum.smooth).continuous.comp Real.continuous_arccos
    have hmn_c : Continuous (fun y : ℝ => meridianNorm5 S g (Real.arccos y)) :=
      hmn_cont.comp Real.continuous_arccos
    have hmn_ne : ∀ y ∈ Icc (-1 : ℝ) 1, meridianNorm5 S g (Real.arccos y) ≠ 0 := fun y hy =>
      (hmn_pos (Real.arccos y)
        ⟨Real.arccos_nonneg y, Real.arccos_le_pi y⟩).ne'
    exact ((((hsq_c.continuousOn.mul hvol_c).mul S.cont_surfJac.continuousOn).mul
      (continuous_collingBeltFactor5 S D.vacuum.smooth).continuousOn).mul
      (htw_c.continuousOn.div hmn_c.continuousOn hmn_ne))
  let V_belt : ℝ → ℝ := fun u => Real.sqrt (beltN5 S g u * (beltH5 S g u).det)
  let Φ_belt : ℝ → ℝ := fun u =>
    V_belt u * collingBeltFactor5 S g u * (beltB0_5 S g u / beltN5 S g u)
  have hγ_det_eq : ∀ u ∈ Ioo (-1 : ℝ) 1,
      (S.sectionChartMetric3 g (mkVec3 u 0 0)).det = beltN5 S g u * (beltH5 S g u).det := by
    intro u hu
    obtain ⟨_, h01, h02, h10, h20⟩ :=
      sectionChartMetric3_symm_and_block_orth D (show mkVec3 u 0 0 ∈ beltDomain3 from hu)
    rw [Matrix.det_fin_three, Matrix.det_fin_two]
    dsimp [beltN5, beltH5, beltMetric0_5]
    rw [h01, h02, h10, h20]
    ring
  have hΦ_eq_belt : ∀ u ∈ Ioo (-1 : ℝ) 1, Φ_ext u = Φ_belt u := by
    intro u hu
    have hα : Real.arccos u ∈ Ioo (0 : ℝ) Real.pi :=
      ⟨Real.arccos_pos.mpr hu.2, Real.arccos_lt_pi.mpr hu.1⟩
    have hNu_pos : 0 < beltN5 S g u :=
      (sectionChartMetric3_block_pos_and_inv D (show mkVec3 u 0 0 ∈ beltDomain3 from hu)).1
    have h1mu2_pos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hvol := sqrt_sectionChartMetric3_det_eq_volDensity_mul_surfJac D hu
    rw [hγ_det_eq u hu] at hvol
    dsimp only [Φ_ext, Φ_belt, V_belt]
    rw [meridianTwist5_eq_neg_sin_mul_horizonTwist3 D hα,
        Real.sin_arccos, Real.cos_arccos hu.1.le hu.2.le,
        hmn_belt u hu]
    change -Real.sqrt (1 - u ^ 2) * S.sectionVolDensity4 g (embed4_5 0 (S.chart u 0 0)) *
        S.surfJac u * collingBeltFactor5 S g u *
        ((-Real.sqrt (1 - u ^ 2) * beltB0_5 S g u) / ((1 - u ^ 2) * beltN5 S g u)) =
      Real.sqrt (beltN5 S g u * (beltH5 S g u).det) * collingBeltFactor5 S g u *
        (beltB0_5 S g u / beltN5 S g u)
    rw [hvol]
    have h1mu2_ne : 1 - u ^ 2 ≠ 0 := h1mu2_pos.ne'
    have hNu_ne : beltN5 S g u ≠ 0 := hNu_pos.ne'
    field_simp [h1mu2_ne, hNu_ne]
    rw [Real.sq_sqrt h1mu2_pos.le]
  have hbtorSq_lb : ∀ y ∈ Ioo (-1 : ℝ) 1,
      c_torus * ((beltBtor5 S g y 0) ^ 2 + (beltBtor5 S g y 1) ^ 2) ≤ beltBtorSq5 S g y := by
    intro y hy
    have hHinv_eq_γ : ∀ i j : Fin 2,
        (beltH5 S g y)⁻¹ i j = (S.sectionChartMetric3 g (mkVec3 y 0 0))⁻¹ i.succ j.succ := by
      intro i j
      have hinv_mat : (beltH5 S g y)⁻¹ =
          Matrix.of fun p q => (S.sectionChartMetric3 g (mkVec3 y 0 0))⁻¹ p.succ q.succ := by
        refine Matrix.inv_eq_right_inv (Matrix.ext fun p q => ?_)
        have hm := congr_fun (congr_fun (Matrix.mul_nonsing_inv (S.sectionChartMetric3 g (mkVec3 y 0 0))
          (isUnit_iff_ne_zero.mpr
            (sectionChartMetric3_det_ne_zero D (show mkVec3 y 0 0 ∈ beltDomain3 from hy)))) p.succ) q.succ
        rw [Matrix.mul_apply, Fin.sum_univ_three] at hm
        obtain ⟨_, _, _, h10, h20⟩ :=
          sectionChartMetric3_symm_and_block_orth D (show mkVec3 y 0 0 ∈ beltDomain3 from hy)
        have hp0 : S.sectionChartMetric3 g (mkVec3 y 0 0) p.succ 0 = 0 := by
          fin_cases p <;> assumption
        rw [hp0, zero_mul, zero_add] at hm
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases p <;> fin_cases q <;> simpa [beltH5, beltMetric0_5, Matrix.of_apply, Matrix.one_apply] using hm
      simpa [Matrix.of_apply] using congr_fun (congr_fun hinv_mat i) j
    have h21 : (S.sectionChartMetric3 g (mkVec3 y 0 0))⁻¹ 2 1 =
        (S.sectionChartMetric3 g (mkVec3 y 0 0))⁻¹ 1 2 := by
      have hs := (sectionChartMetric3_symm_and_block_orth D (show mkVec3 y 0 0 ∈ beltDomain3 from hy)).1.inv
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hs 1) 2
    have hbeq : beltBtorSq5 S g y =
        (S.sectionChartMetric3 g (mkVec3 y 0 0))⁻¹ 1 1 * (beltBtor5 S g y 0) ^ 2 +
        2 * (S.sectionChartMetric3 g (mkVec3 y 0 0))⁻¹ 1 2 * beltBtor5 S g y 0 * beltBtor5 S g y 1 +
        (S.sectionChartMetric3 g (mkVec3 y 0 0))⁻¹ 2 2 * (beltBtor5 S g y 1) ^ 2 := by
      dsimp [beltBtorSq5, beltBtorUp5]
      simp only [Fin.sum_univ_two, Fin.isValue, hHinv_eq_γ]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      rw [h21]
      ring
    rw [hbeq]
    exact htor_ell y hy (beltBtor5 S g y 0) (beltBtor5 S g y 1)
  have hΦ_deriv : ∀ y ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt Φ_ext
        (V_belt y * (-2 * collingPosConst5 S g + collingBeltFactor5 S g y * beltBtorSq5 S g y)) y := by
    intro y hy
    have hhd : ∀ {φ : ℝ → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) φ (Ioo (-1 : ℝ) 1) →
        HasDerivAt φ (deriv φ y) y :=
      fun hφ => ((hφ.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt (by simp)).hasDerivAt
    have hN_pos : 0 < beltN5 S g y :=
      (sectionChartMetric3_block_pos_and_inv D (show mkVec3 y 0 0 ∈ beltDomain3 from hy)).1
    have hN_ne : beltN5 S g y ≠ 0 := hN_pos.ne'
    have hH_pos : 0 < (beltH5 S g y).det := hH_det_pos y hy
    have hNH_pos : 0 < beltN5 S g y * (beltH5 S g y).det := mul_pos hN_pos hH_pos
    have hV_pos : 0 < V_belt y := Real.sqrt_pos.mpr hNH_pos
    let aN : ℝ := beltdN5 S g y / (2 * beltN5 S g y)
    have hd_N : HasDerivAt (beltN5 S g) (2 * aN * beltN5 S g y) y :=
      (hhd hN_sm).congr_deriv (by dsimp [aN, beltdN5]; field_simp [hN_ne])
    have hd_detH : HasDerivAt (fun u => (beltH5 S g u).det)
        (2 * beltKtr5 S g y * (beltH5 S g y).det) y := by
      have hfn : (fun u => (beltH5 S g u).det) =
          fun u => beltH5 S g u 0 0 * beltH5 S g u 1 1 - beltH5 S g u 0 1 * beltH5 S g u 1 0 := by
        ext u; exact Matrix.det_fin_two _
      rw [hfn]
      have hd_raw := ((hhd (hH_sm 0 0)).fun_mul (hhd (hH_sm 1 1))).fun_sub
        ((hhd (hH_sm 0 1)).fun_mul (hhd (hH_sm 1 0)))
      refine hd_raw.congr_deriv ?_
      have hk00 := hdH_eq_2HK y hy 0 0
      have hk01 := hdH_eq_2HK y hy 0 1
      have hk10 := hdH_eq_2HK y hy 1 0
      have hk11 := hdH_eq_2HK y hy 1 1
      dsimp only [beltdH5, beltH5] at hk00 hk01 hk10 hk11
      change deriv (fun s => beltMetric0_5 S g s 1 1) y * beltH5 S g y 1 1 +
          beltH5 S g y 0 0 * deriv (fun s => beltMetric0_5 S g s 2 2) y -
          (deriv (fun s => beltMetric0_5 S g s 1 2) y * beltH5 S g y 1 0 +
            beltH5 S g y 0 1 * deriv (fun s => beltMetric0_5 S g s 2 1) y) =
        2 * beltKtr5 S g y * (beltH5 S g y).det
      rw [Matrix.det_fin_two]
      simp only [Fin.sum_univ_two, Fin.isValue] at hk00 hk01 hk10 hk11
      dsimp [beltH5, beltKtr5] at hk00 hk01 hk10 hk11 ⊢
      rw [hk00, hk01, hk10, hk11]
      ring
    have hd_NH : HasDerivAt (fun u => beltN5 S g u * (beltH5 S g u).det)
        (2 * (aN + beltKtr5 S g y) * (beltN5 S g y * (beltH5 S g y).det)) y :=
      (hd_N.fun_mul hd_detH).congr_deriv (by ring)
    have hd_V : HasDerivAt V_belt ((aN + beltKtr5 S g y) * V_belt y) y := by
      refine (hd_NH.sqrt hNH_pos.ne').congr_deriv ?_
      dsimp only [V_belt]
      field_simp [hV_pos.ne']
      rw [Real.sq_sqrt hNH_pos.le]
      ring
    have hd_Γ : HasDerivAt (collingBeltFactor5 S g)
        (beltB0_5 S g y * collingBeltFactor5 S g y) y :=
      hasDerivAt_collingBeltFactor5 D hy
    have hd_b0N : HasDerivAt (fun u => beltB0_5 S g u / beltN5 S g u)
        (deriv (fun u => beltB0_5 S g u / beltN5 S g u) y) y :=
      hhd (hb0_sm.div hN_sm fun u hu =>
        (sectionChartMetric3_block_pos_and_inv D (show mkVec3 u 0 0 ∈ beltDomain3 from hu)).1.ne')
    have hd_Φbelt := ((hd_V.fun_mul hd_Γ).fun_mul hd_b0N)
    change HasDerivAt Φ_belt _ y at hd_Φbelt
    have hev : Φ_belt =ᶠ[𝓝 y] Φ_ext := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with u hu using (hΦ_eq_belt u hu).symm
    refine (hd_Φbelt.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    have hdiv_y := (hode y hy).2.2.2.2.1
    have hcol_const := collingInvariant5_const D y hy
    have hbup : horizonTwistUpper3 S g (mkVec3 y 0 0) 0 = beltB0_5 S g y / beltN5 S g y ∧
        horizonTwistUpper3 S g (mkVec3 y 0 0) 1 = beltBtorUp5 S g y 0 ∧
        horizonTwistUpper3 S g (mkVec3 y 0 0) 2 = beltBtorUp5 S g y 1 := by
      obtain ⟨_, _, _, _, _, hinv_y⟩ :=
        sectionChartMetric3_block_pos_and_inv D (show mkVec3 y 0 0 ∈ beltDomain3 from hy)
      have hHinv_γ : ∀ i j : Fin 2,
          (beltH5 S g y)⁻¹ i j = (S.sectionChartMetric3 g (mkVec3 y 0 0))⁻¹ i.succ j.succ := by
        intro i j
        have hinv_mat : (beltH5 S g y)⁻¹ =
            Matrix.of fun p q => (S.sectionChartMetric3 g (mkVec3 y 0 0))⁻¹ p.succ q.succ := by
          refine Matrix.inv_eq_right_inv (Matrix.ext fun p q => ?_)
          have hm := congr_fun (congr_fun (Matrix.mul_nonsing_inv (S.sectionChartMetric3 g (mkVec3 y 0 0))
            (isUnit_iff_ne_zero.mpr
              (sectionChartMetric3_det_ne_zero D (show mkVec3 y 0 0 ∈ beltDomain3 from hy)))) p.succ) q.succ
          rw [Matrix.mul_apply, Fin.sum_univ_three] at hm
          obtain ⟨_, _, _, h10, h20⟩ :=
            sectionChartMetric3_symm_and_block_orth D (show mkVec3 y 0 0 ∈ beltDomain3 from hy)
          have hp0 : S.sectionChartMetric3 g (mkVec3 y 0 0) p.succ 0 = 0 := by
            fin_cases p <;> assumption
          rw [hp0, zero_mul, zero_add] at hm
          rw [Matrix.mul_apply, Fin.sum_univ_two]
          fin_cases p <;> fin_cases q <;>
            simpa [beltH5, beltMetric0_5, Matrix.of_apply, Matrix.one_apply] using hm
        simpa [Matrix.of_apply] using congr_fun (congr_fun hinv_mat i) j
      refine ⟨?_, ?_, ?_⟩
      · unfold horizonTwistUpper3
        rw [Fin.sum_univ_three, hinv_y]
        dsimp [blockInv02Mat3, beltB0_5, beltN5, beltMetric0_5]
        ring
      · unfold horizonTwistUpper3 beltBtorUp5 beltBtor5
        rw [Fin.sum_univ_three, Fin.sum_univ_two, hHinv_γ 0 0, hHinv_γ 0 1, hinv_y]
        dsimp [blockInv02Mat3]
        ring
      · unfold horizonTwistUpper3 beltBtorUp5 beltBtor5
        rw [Fin.sum_univ_three, Fin.sum_univ_two, hHinv_γ 1 0, hHinv_γ 1 1, hinv_y]
        dsimp [blockInv02Mat3]
        ring
    have hA_def : 2 * collingInvariant5 S g y =
        collingBeltFactor5 S g y *
          (divVec3 (S.sectionChartMetric3 g) (horizonTwistUpper3 S g) (mkVec3 y 0 0) +
            beltB0_5 S g y * (beltB0_5 S g y / beltN5 S g y) - beltBtorSq5 S g y) := by
      dsimp only [collingInvariant5, beltBtorSq5]
      rw [Fin.sum_univ_two, hbup.1, hbup.2.1, hbup.2.2]
      dsimp [beltB0_5, beltBtor5]
      ring
    have hc0_eq : -2 * collingPosConst5 S g = 2 * collingInvariant5 S g y := by
      unfold collingPosConst5
      linarith [hcol_const]
    rw [hc0_eq, hA_def, hdiv_y]
    ring
  by_contra hnot_pos
  have hc0_le : collingPosConst5 S g ≤ 0 := not_lt.mp hnot_pos
  have hmono : MonotoneOn Φ_ext (Icc (-1 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (-1 : ℝ) 1) hΦ_cont
      (fun y hy => by
        rw [interior_Icc] at hy
        exact (hΦ_deriv y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => ?_)
    rw [interior_Icc] at hy
    rw [(hΦ_deriv y hy).deriv]
    have hV_nn : 0 ≤ V_belt y := Real.sqrt_nonneg _
    have hΓ_nn : 0 ≤ collingBeltFactor5 S g y := (collingBeltFactor5_pos S g y).le
    have hbt_nn : 0 ≤ beltBtorSq5 S g y :=
      le_trans (mul_nonneg hc_torus_pos.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (hbtorSq_lb y hy)
    exact mul_nonneg hV_nn (add_nonneg (by linarith) (mul_nonneg hΓ_nn hbt_nn))
  have hΦ_zero : ∀ y ∈ Icc (-1 : ℝ) 1, Φ_ext y = 0 := by
    intro y hy
    have h1 := hmono (left_mem_Icc.mpr (by norm_num)) hy hy.1
    have h2 := hmono hy (right_mem_Icc.mpr (by norm_num)) hy.2
    rw [hΦ_m1] at h1; rw [hΦ_p1] at h2
    linarith
  have hb_all_zero : ∀ z ∈ beltDomain3, ∀ a : Fin 3, horizonTwist3 S g z a = 0 := by
    intro z hz a
    let y := z 0
    have hy : y ∈ Ioo (-1 : ℝ) 1 := hz
    have hN_pos : 0 < beltN5 S g y :=
      (sectionChartMetric3_block_pos_and_inv D (show mkVec3 y 0 0 ∈ beltDomain3 from hy)).1
    have hH_pos : 0 < (beltH5 S g y).det := hH_det_pos y hy
    have hV_pos : 0 < V_belt y := Real.sqrt_pos.mpr (mul_pos hN_pos hH_pos)
    have hΓ_pos : 0 < collingBeltFactor5 S g y := collingBeltFactor5_pos S g y
    have hΦy : Φ_belt y = 0 := by
      rw [← hΦ_eq_belt y hy]
      exact hΦ_zero y ⟨hy.1.le, hy.2.le⟩
    have hb0_z : beltB0_5 S g y = 0 := by
      dsimp only [Φ_belt] at hΦy
      have h1 : beltB0_5 S g y / beltN5 S g y = 0 :=
        (mul_eq_zero.mp hΦy).resolve_left (mul_ne_zero hV_pos.ne' hΓ_pos.ne')
      exact (div_eq_zero_iff.mp h1).resolve_right hN_pos.ne'
    have hdy0 : deriv Φ_ext y = 0 := by
      have hev0 : Φ_ext =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with u hu
        exact hΦ_zero u ⟨hu.1.le, hu.2.le⟩
      rw [hev0.deriv_eq, deriv_const]
    have hdy_val := (hΦ_deriv y hy).deriv
    rw [hdy0] at hdy_val
    have hsum0 : -2 * collingPosConst5 S g + collingBeltFactor5 S g y * beltBtorSq5 S g y = 0 :=
      (mul_eq_zero.mp hdy_val.symm).resolve_left hV_pos.ne'
    have hbt_nn : 0 ≤ beltBtorSq5 S g y :=
      le_trans (mul_nonneg hc_torus_pos.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (hbtorSq_lb y hy)
    have hΓbt_nn : 0 ≤ collingBeltFactor5 S g y * beltBtorSq5 S g y :=
      mul_nonneg hΓ_pos.le hbt_nn
    have hbt0 : beltBtorSq5 S g y = 0 := by
      have hprod0 : collingBeltFactor5 S g y * beltBtorSq5 S g y = 0 := by
        linarith [hc0_le, hsum0, hΓbt_nn]
      exact (mul_eq_zero.mp hprod0).resolve_left hΓ_pos.ne'
    have hlb := hbtorSq_lb y hy
    rw [hbt0] at hlb
    have hsq_sum_le : (beltBtor5 S g y 0) ^ 2 + (beltBtor5 S g y 1) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hlb hc_torus_pos
    have hbt0_z : beltBtor5 S g y 0 = 0 := by
      nlinarith [sq_nonneg (beltBtor5 S g y 0), sq_nonneg (beltBtor5 S g y 1), hsq_sum_le]
    have hbt1_z : beltBtor5 S g y 1 = 0 := by
      nlinarith [sq_nonneg (beltBtor5 S g y 0), sq_nonneg (beltBtor5 S g y 1), hsq_sum_le]
    have hdep : horizonTwist3 S g z a = horizonTwist3 S g (mkVec3 y 0 0) a := by
      simp [horizonTwist3, y, mkVec3]
    rw [hdep]
    fin_cases a
    · exact hb0_z
    · exact hbt0_z
    · exact hbt1_z
  obtain ⟨z₀, hz₀_Ioo, a₀, b₀, hric_ne⟩ := D.section_non_ricci_flat
  have hz₀ : z₀ ∈ beltDomain3 := hz₀_Ioo
  have hcol0 := (collingHorizonTensor3_eq_zero_and_base_uFlat1 D).1 z₀ hz₀ a₀ b₀
  have hcov_zero : ∀ p q : Fin 3,
      covDerivCovec3 (S.sectionChartMetric3 g) (horizonTwist3 S g) z₀ p q = 0 := by
    intro p q
    unfold covDerivCovec3
    have hev : (fun u : Vec3 => horizonTwist3 S g u q) =ᶠ[𝓝 z₀] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_beltDomain3.mem_nhds hz₀] with u hu using hb_all_zero u hu q
    have hp0 : pderiv3 p (fun u => horizonTwist3 S g u q) z₀ = 0 := by
      unfold pderiv3
      rw [partialAlong_congr_nhds basisVec3 hev p, partialAlong_const]
    rw [hp0]
    simp [hb_all_zero z₀ hz₀]
  unfold collingHorizonTensor3 at hcol0
  rw [hcov_zero a₀ b₀, hcov_zero b₀ a₀, hb_all_zero z₀ hz₀ a₀, hb_all_zero z₀ hz₀ b₀] at hcol0
  refine hric_ne ?_
  linarith

/-! ### 3. Global Pole-Free `C^∞` Calibration Factor, Calibrated Radial Function, and Radial Hadamard Quotients -/

/-- Smoothness (`ContDiffOn ℝ (⊤ : ℕ∞)`) of `x ↦ ∫ s in a..b, F (x, s)` on any open subset `U`
of a finite-dimensional real normed space `H`. -/
theorem contDiffOn_intervalIntegral_finiteDim
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {U : Set H} (hOpen : IsOpen U) {a b ε_s : ℝ} (hab : a ≤ b) (hε_s : 0 < ε_s) :
    ∀ {F : H × ℝ → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ Ioo (a - ε_s) (b + ε_s)) →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∫ s in a..b, F (x, s)) U := by
  have : ProperSpace H := FiniteDimensional.proper ℝ H
  have hOpenP : IsOpen (U ×ˢ Ioo (a - ε_s) (b + ε_s)) := hOpen.prod isOpen_Ioo
  have hIcc_sub : Icc a b ⊆ Ioo (a - ε_s) (b + ε_s) :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hdiff_eval : ∀ {F : H × ℝ → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ Ioo (a - ε_s) (b + ε_s)) →
      ∀ x₀ ∈ U, DifferentiableAt ℝ (fun x => ∫ s in a..b, F (x, s)) x₀ ∧
        ∀ v : H, fderiv ℝ (fun x => ∫ s in a..b, F (x, s)) x₀ v =
          ∫ s in a..b, fderiv ℝ F (x₀, s) (v, 0) := by
    intro F hF x₀ hx₀
    rcases Metric.isOpen_iff.mp hOpen x₀ hx₀ with ⟨r_U, hr_U, hball_U⟩
    let δ : ℝ := r_U / 2
    have hδ_pos : 0 < δ := half_pos hr_U
    let B : Set H := Metric.closedBall x₀ δ
    have hB_sub : B ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hr_U)).trans hball_U
    have hB_nhds : B ∈ 𝓝 x₀ := Metric.closedBall_mem_nhds x₀ hδ_pos
    have hB_comp : IsCompact B := isCompact_closedBall x₀ δ
    let F' : H → ℝ → H →L[ℝ] ℝ :=
      fun x s => (fderiv ℝ F (x, s)).comp (ContinuousLinearMap.inl ℝ H ℝ)
    let inlComp : ((H × ℝ) →L[ℝ] ℝ) →L[ℝ] (H →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ H (H × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ H ℝ)
    have hF'_cont : ContinuousOn (fun p : H × ℝ => F' p.1 p.2) (U ×ˢ Ioo (a - ε_s) (b + ε_s)) := by
      have hc0 := inlComp.continuous.comp_continuousOn
        (hF.continuousOn_fderiv_of_isOpen hOpenP (by simp))
      exact hc0.congr fun p _ => rfl
    obtain ⟨M, hM⟩ := (hB_comp.prod isCompact_Icc).exists_bound_of_continuousOn
      (hF'_cont.mono (Set.prod_mono hB_sub hIcc_sub))
    have hF_meas : ∀ᶠ x in 𝓝 x₀,
        AEStronglyMeasurable (fun s => F (x, s)) (volume.restrict (Set.uIoc a b)) := by
      filter_upwards [hOpen.mem_nhds hx₀] with x hx
      rw [Set.uIoc_of_le hab]
      have hc : ContinuousOn (fun s => F (x, s)) (Icc a b) :=
        hF.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs => ⟨hx, hIcc_sub hs⟩
      exact (hc.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
    have hF_int : IntervalIntegrable (fun s => F (x₀, s)) volume a b := by
      have hc : ContinuousOn (fun s => F (x₀, s)) (Icc a b) :=
        hF.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs => ⟨hx₀, hIcc_sub hs⟩
      exact hc.intervalIntegrable_of_Icc hab
    have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Set.uIoc a b)) := by
      rw [Set.uIoc_of_le hab]
      have hc : ContinuousOn (F' x₀) (Icc a b) :=
        hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs => ⟨hx₀, hIcc_sub hs⟩
      exact (hc.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
    have h_bound : ∀ᵐ s ∂volume, s ∈ Set.uIoc a b → ∀ x ∈ B, ‖F' x s‖ ≤ M := by
      filter_upwards with s hs x hx
      rw [Set.uIoc_of_le hab] at hs
      exact hM (x, s) ⟨hx, ⟨hs.1.le, hs.2⟩⟩
    have h_diff : ∀ᵐ s ∂volume, s ∈ Set.uIoc a b → ∀ x ∈ B,
        HasFDerivAt (fun y => F (y, s)) (F' x s) x := by
      filter_upwards with s hs x hx
      rw [Set.uIoc_of_le hab] at hs
      have hp : (x, s) ∈ U ×ˢ Ioo (a - ε_s) (b + ε_s) := ⟨hB_sub hx, hIcc_sub ⟨hs.1.le, hs.2⟩⟩
      have hd : DifferentiableAt ℝ F (x, s) :=
        (hF.contDiffAt (hOpenP.mem_nhds hp)).differentiableAt (by simp)
      exact hd.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const s x))
    have hfd := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (𝕜 := ℝ) hB_nhds hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff
    refine ⟨hfd.differentiableAt, fun v => ?_⟩
    -- Directional 1D derivative along `τ ↦ x₀ + τ • v`:
    let η : ℝ := δ / (‖v‖ + 1)
    have hη_pos : 0 < η := div_pos hδ_pos (by positivity)
    have hτ_mem : ∀ τ ∈ Metric.closedBall (0 : ℝ) η, x₀ + τ • v ∈ B := by
      intro τ hτ
      have hτ_abs : |τ| ≤ η := by simpa [Metric.mem_closedBall, Real.dist_eq] using hτ
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      calc
        |τ| * ‖v‖ ≤ η * (‖v‖ + 1) :=
          mul_le_mul hτ_abs (by linarith) (norm_nonneg _) hη_pos.le
        _ = δ := by dsimp [η]; field_simp
    let G1 : ℝ → ℝ → ℝ := fun τ s => F (x₀ + τ • v, s)
    let G1' : ℝ → ℝ → ℝ := fun τ s => fderiv ℝ F (x₀ + τ • v, s) (v, 0)
    have hG1_meas : ∀ᶠ τ in 𝓝 (0 : ℝ),
        AEStronglyMeasurable (G1 τ) (volume.restrict (Set.uIoc a b)) := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hη_pos] with τ hτ
      rw [Set.uIoc_of_le hab]
      have hc : ContinuousOn (G1 τ) (Icc a b) :=
        hF.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs => ⟨hB_sub (hτ_mem τ hτ), hIcc_sub hs⟩
      exact (hc.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
    have hG1_int : IntervalIntegrable (G1 0) volume a b := by
      simpa [G1] using hF_int
    have hG1'_meas : AEStronglyMeasurable (G1' 0) (volume.restrict (Set.uIoc a b)) := by
      rw [Set.uIoc_of_le hab]
      let ev_v : ((H × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (v, 0)
      have hc : ContinuousOn (G1' 0) (Icc a b) := by
        have hc0 := (ev_v.continuous.comp_continuousOn
          (hF.continuousOn_fderiv_of_isOpen hOpenP (by simp))).comp
          (continuousOn_const.prodMk continuousOn_id)
          (fun s hs => ⟨hx₀, hIcc_sub hs⟩)
        exact hc0.congr fun s _ => by simp [G1', ev_v]
      exact (hc.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
    have hG1_bound : ∀ᵐ s ∂volume, s ∈ Set.uIoc a b →
        ∀ τ ∈ Metric.closedBall (0 : ℝ) η, ‖G1' τ s‖ ≤ M * ‖v‖ := by
      filter_upwards with s hs τ hτ
      rw [Set.uIoc_of_le hab] at hs
      have h1 : G1' τ s = F' (x₀ + τ • v) s v := rfl
      rw [h1]
      calc
        ‖F' (x₀ + τ • v) s v‖ ≤ ‖F' (x₀ + τ • v) s‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖v‖ :=
          mul_le_mul_of_nonneg_right (hM (x₀ + τ • v, s) ⟨hτ_mem τ hτ, ⟨hs.1.le, hs.2⟩⟩)
            (norm_nonneg _)
    have hG1_diff : ∀ᵐ s ∂volume, s ∈ Set.uIoc a b →
        ∀ τ ∈ Metric.closedBall (0 : ℝ) η, HasDerivAt (fun z => G1 z s) (G1' τ s) τ := by
      filter_upwards with s hs τ hτ
      rw [Set.uIoc_of_le hab] at hs
      have hp : (x₀ + τ • v, s) ∈ U ×ˢ Ioo (a - ε_s) (b + ε_s) :=
        ⟨hB_sub (hτ_mem τ hτ), hIcc_sub ⟨hs.1.le, hs.2⟩⟩
      have hd : DifferentiableAt ℝ F (x₀ + τ • v, s) :=
        (hF.contDiffAt (hOpenP.mem_nhds hp)).differentiableAt (by simp)
      have hγ : HasDerivAt (fun z : ℝ => (x₀ + z • v, s)) (v, 0) τ := by
        have h1 := ((hasDerivAt_const τ x₀).fun_add ((hasDerivAt_id τ).smul_const v))
        rw [zero_add, one_smul] at h1
        exact h1.prodMk (hasDerivAt_const τ s)
      exact hd.hasFDerivAt.comp_hasDerivAt τ hγ
    have hd_1d := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℝ) (Metric.closedBall_mem_nhds (0 : ℝ) hη_pos)
      hG1_meas hG1_int hG1'_meas hG1_bound intervalIntegrable_const hG1_diff).2
    have hγ0 : HasDerivAt (fun z : ℝ => x₀ + z • v) v 0 := by
      have h1 := ((hasDerivAt_const (0 : ℝ) x₀).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v))
      rwa [zero_add, one_smul] at h1
    have hfd0 : HasFDerivAt (fun x => ∫ s in a..b, F (x, s))
        (fderiv ℝ (fun x => ∫ s in a..b, F (x, s)) x₀) (x₀ + (0 : ℝ) • v) := by
      simpa using hfd.differentiableAt.hasFDerivAt
    have hd_chain := hfd0.comp_hasDerivAt (0 : ℝ) hγ0
    change HasDerivAt (fun τ => ∫ s in a..b, G1 τ s)
        (fderiv ℝ (fun x => ∫ s in a..b, F (x, s)) x₀ v) 0 at hd_chain
    simpa [G1'] using hd_chain.unique hd_1d
  have hind : ∀ (n : ℕ) {F : H × ℝ → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ Ioo (a - ε_s) (b + ε_s)) →
      ContDiffOn ℝ n (fun x => ∫ s in a..b, F (x, s)) U := by
    intro n
    induction n with
    | zero =>
        intro F hF
        change ContDiffOn ℝ (0 : WithTop ℕ∞) (fun x => ∫ s in a..b, F (x, s)) U
        rw [contDiffOn_zero]
        intro x₀ hx₀
        exact (hdiff_eval hF x₀ hx₀).1.continuousAt.continuousWithinAt
    | succ k ih =>
        intro F hF
        change ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) (fun x => ∫ s in a..b, F (x, s)) U
        refine contDiffOn_succ_of_fderiv_apply
          (fun x hx => (hdiff_eval hF x hx).1.differentiableWithinAt) (by simp) fun v => ?_
        let ev_v : ((H × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (v, 0)
        have hFv_sm : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun p : H × ℝ => fderiv ℝ F p (v, 0)) (U ×ˢ Ioo (a - ε_s) (b + ε_s)) :=
          ev_v.contDiff.comp_contDiffOn (hF.fderiv_of_isOpen hOpenP (by simp))
        refine (ih hFv_sm).congr fun x hx => ?_
        rw [fderivWithin_of_isOpen hOpen hx]
        exact (hdiff_eval hF x hx).2 v
  intro F hF
  rw [contDiffOn_infty]
  exact fun n => hind n hF

/-- Smooth even-function square-root descent (`C^∞` on `[0, ∞)`):
if `h : ℝ → ℝ` is `ContDiff ℝ ⊤` and even (`h(-t) = h(t)`), then `u ↦ h(√u)` is
`ContDiffOn ℝ ⊤` on `Ici 0`. -/
theorem contDiffOn_Ici_comp_sqrt_of_even :
    ∀ {h : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) h → (∀ t : ℝ, h (-t) = h t) →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ => h (Real.sqrt u)) (Ici (0 : ℝ)) := by
  have hstep : ∀ (n : ℕ) {h : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) h → (∀ t : ℝ, h (-t) = h t) →
      ContDiffOn ℝ n (fun u : ℝ => h (Real.sqrt u)) (Ici (0 : ℝ)) := by
    intro n
    induction n with
    | zero =>
        intro h hh _
        change ContDiffOn ℝ (0 : WithTop ℕ∞) (fun u : ℝ => h (Real.sqrt u)) (Ici (0 : ℝ))
        rw [contDiffOn_zero]
        exact (hh.continuous.comp Real.continuous_sqrt).continuousOn
    | succ k ih =>
        intro h hh heven
        have hh1_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv h) := by
          have heq : deriv h = fun t => fderiv ℝ h t 1 := funext fun _ => rfl
          rw [heq]
          exact (hh.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
        have hh2_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv h)) := by
          have heq : deriv (deriv h) = fun t => fderiv ℝ (deriv h) t 1 := funext fun _ => rfl
          rw [heq]
          exact (hh1_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
        have hh1_odd : ∀ t : ℝ, deriv h (-t) = - deriv h t := by
          intro t
          have hd_l : HasDerivAt (fun x : ℝ => h (-x)) (- deriv h (-t)) t :=
            (((hh.differentiable (by simp) (-t)).hasDerivAt).scomp t
              ((hasDerivAt_id t).neg)).congr_deriv (by simp)
          have hd_r : HasDerivAt h (deriv h t) t :=
            (hh.differentiable (by simp) t).hasDerivAt
          have hfn : (fun x : ℝ => h (-x)) = h := funext heven
          rw [hfn] at hd_l
          linarith [hd_l.unique hd_r]
        have hh1_zero : deriv h 0 = 0 := by
          have h0 := hh1_odd 0; rw [neg_zero] at h0; linarith
        have hh2_even : ∀ t : ℝ, deriv (deriv h) (-t) = deriv (deriv h) t := by
          intro t
          have hd_l : HasDerivAt (fun x : ℝ => deriv h (-x)) (- deriv (deriv h) (-t)) t :=
            (((hh1_sm.differentiable (by simp) (-t)).hasDerivAt).scomp t
              ((hasDerivAt_id t).neg)).congr_deriv (by simp)
          have hd_r : HasDerivAt (fun x : ℝ => - deriv h x) (- deriv (deriv h) t) t :=
            ((hh1_sm.differentiable (by simp) t).hasDerivAt).neg
          have hfn : (fun x : ℝ => deriv h (-x)) = fun x => - deriv h x := funext hh1_odd
          rw [hfn] at hd_l
          linarith [hd_l.unique hd_r]
        let g₁ : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, deriv (deriv h) (s * t)
        have hg₁_sm : ContDiff ℝ (⊤ : ℕ∞) g₁ := by
          have hint : ContDiffOn ℝ (⊤ : ℕ∞)
              (fun t : ℝ => ∫ s in (0 : ℝ)..1, deriv (deriv h) (s * t)) Set.univ :=
            contDiffOn_intervalIntegral_finiteDim isOpen_univ zero_le_one one_pos
              ((hh2_sm.comp (contDiff_snd.mul contDiff_fst)).contDiffOn)
          exact contDiff_const.mul (contDiffOn_univ.mp hint)
        have hg₁_even : ∀ t : ℝ, g₁ (-t) = g₁ t := by
          intro t
          dsimp [g₁]
          congr 1
          refine intervalIntegral.integral_congr fun s _ => ?_
          rw [mul_neg, hh2_even (s * t)]
        have hh1_eq : ∀ t : ℝ, deriv h t = 2 * t * g₁ t := by
          intro t
          have hd_s : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun u : ℝ => deriv h (u * t)) (t * deriv (deriv h) (s * t)) s := by
            intro s _
            have h1 := ((hh1_sm.differentiable (by simp) (s * t)).hasDerivAt).comp s
              ((hasDerivAt_id s).mul_const t)
            exact h1.congr_deriv (by ring)
          have hcont_s : Continuous (fun s : ℝ => t * deriv (deriv h) (s * t)) :=
            continuous_const.mul (hh2_sm.continuous.comp (continuous_id.mul continuous_const))
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_s
            (hcont_s.intervalIntegrable 0 1)
          rw [one_mul, zero_mul, hh1_zero, sub_zero, intervalIntegral.integral_const_mul] at hftc
          dsimp [g₁]
          linarith
        let f : ℝ → ℝ := fun u => h (Real.sqrt u)
        have hf_pos : ∀ u : ℝ, 0 < u → HasDerivAt f (g₁ (Real.sqrt u)) u := by
          intro u hu
          have hsq_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
          have hc := ((hh.differentiable (by simp) (Real.sqrt u)).hasDerivAt).comp u
            (Real.hasDerivAt_sqrt hu.ne')
          change HasDerivAt f (deriv h (Real.sqrt u) * (1 / (2 * Real.sqrt u))) u at hc
          refine hc.congr_deriv ?_
          rw [hh1_eq (Real.sqrt u)]
          field_simp [hsq_ne]
        have hf_within : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt f (g₁ (Real.sqrt u)) (Ici 0) u := by
          intro u hu
          rcases lt_or_eq_of_le (show 0 ≤ u from hu) with hpos | rfl
          · exact (hf_pos u hpos).hasDerivWithinAt
          · rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]
            intro ε hε
            have hgc : ContinuousAt (fun x : ℝ => g₁ (Real.sqrt x)) 0 :=
              (hg₁_sm.continuous.comp Real.continuous_sqrt).continuousAt
            rcases Metric.continuousAt_iff.mp hgc ε hε with ⟨δ, hδ_pos, hδ⟩
            refine ⟨δ, hδ_pos, fun x hx_mem hx_lt => ?_⟩
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
            rcases lt_or_eq_of_le (show 0 ≤ x from hx_mem) with hx_pos | rfl
            · have hf_c : ContinuousOn f (Icc 0 x) :=
                (hh.continuous.comp Real.continuous_sqrt).continuousOn
              obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f
                (fun v => g₁ (Real.sqrt v)) hx_pos hf_c
                (fun v hv => hf_pos v hv.1)
              have hc_dist : dist c 0 < δ := by
                rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
                rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hx_lt
                exact lt_trans hc.2 hx_lt
              have hgb : |g₁ (Real.sqrt c) - g₁ (Real.sqrt 0)| < ε := by
                simpa [Real.dist_eq] using hδ hc_dist
              have hrew : ‖x - 0‖⁻¹ * ‖f x - f 0 - (x - 0) • g₁ (Real.sqrt 0)‖ =
                  |(f x - f 0) / (x - 0) - g₁ (Real.sqrt 0)| := by
                simp only [Real.norm_eq_abs, sub_zero, abs_of_pos hx_pos, smul_eq_mul]
                have h1 : (f x - f 0) / x - g₁ (Real.sqrt 0) =
                    x⁻¹ * (f x - f 0 - x * g₁ (Real.sqrt 0)) := by
                  field_simp [hx_pos.ne']
                rw [h1, abs_mul, abs_inv, abs_of_pos hx_pos]
              rw [hrew, ← hslope]
              exact hgb
            · simp [hε]
        change ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) f (Ici (0 : ℝ))
        rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici (0 : ℝ))]
        refine ⟨fun u hu => (hf_within u hu).differentiableWithinAt, by simp, ?_⟩
        refine (ih hg₁_sm hg₁_even).congr fun u hu => ?_
        exact (hf_within u hu).derivWithin (uniqueDiffOn_Ici (0 : ℝ) u hu)
  intro h hh heven
  rw [contDiffOn_infty]
  exact fun n => hstep n hh heven

/-- Global `C^∞` regularity of `collingBeltFactor5 S g` across `Icc (-1, 1)`, including both
axis endpoints `y = -1` and `y = +1`. -/
theorem contDiffOn_collingBeltFactor5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) :
    ContDiffOn ℝ (⊤ : ℕ∞) (collingBeltFactor5 S g) (Icc (-1 : ℝ) 1) := by
  have hG_sm : ContDiff ℝ (⊤ : ℕ∞) (collingMeridianFactor5 S g) :=
    contDiff_collingMeridianFactor5 S D.vacuum.smooth
  obtain ⟨hG_even0, hG_symPi⟩ := collingMeridianFactor5_symm D
  let σ : ℝ → ℝ := fun t => t / Real.sqrt (1 + t ^ 2)
  have h1pt2_pos : ∀ t : ℝ, 0 < 1 + t ^ 2 := fun t => by positivity
  have hσ_sm : ContDiff ℝ (⊤ : ℕ∞) σ := by
    refine contDiff_id.div ?_ (fun t => (Real.sqrt_pos.mpr (h1pt2_pos t)).ne')
    rw [← contDiffOn_univ]
    exact (contDiffOn_const.add (contDiffOn_id.pow 2)).sqrt
      (fun t _ => (h1pt2_pos t).ne')
  have hσ_odd : ∀ t : ℝ, σ (-t) = -σ t := fun t => by
    dsimp [σ]; rw [neg_sq, neg_div]
  have hσ_lt1 : ∀ t : ℝ, σ t ≠ -1 ∧ σ t ≠ 1 := by
    intro t
    have hsq_lt : (σ t) ^ 2 < 1 := by
      dsimp [σ]
      rw [div_pow, Real.sq_sqrt (h1pt2_pos t).le, div_lt_one (h1pt2_pos t)]
      linarith
    exact ⟨fun h => by rw [h] at hsq_lt; norm_num at hsq_lt,
           fun h => by rw [h] at hsq_lt; norm_num at hsq_lt⟩
  have harcsin_σ_sm : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.arcsin (σ t)) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    exact (Real.contDiffAt_arcsin (hσ_lt1 t).1 (hσ_lt1 t).2).comp t hσ_sm.contDiffAt
  let h_plus : ℝ → ℝ := fun t => collingMeridianFactor5 S g (2 * Real.arcsin (σ t))
  let h_minus : ℝ → ℝ := fun t => collingMeridianFactor5 S g (Real.pi - 2 * Real.arcsin (σ t))
  have hh_plus_sm : ContDiff ℝ (⊤ : ℕ∞) h_plus :=
    hG_sm.comp (contDiff_const.mul harcsin_σ_sm)
  have hh_minus_sm : ContDiff ℝ (⊤ : ℕ∞) h_minus :=
    hG_sm.comp (contDiff_const.sub (contDiff_const.mul harcsin_σ_sm))
  have hh_plus_even : ∀ t : ℝ, h_plus (-t) = h_plus t := by
    intro t
    dsimp [h_plus]
    rw [hσ_odd t, Real.arcsin_neg, mul_neg, hG_even0]
  have hh_minus_even : ∀ t : ℝ, h_minus (-t) = h_minus t := by
    intro t
    dsimp [h_minus]
    rw [hσ_odd t, Real.arcsin_neg]
    have hr : Real.pi - 2 * (-Real.arcsin (σ t)) =
        2 * Real.pi - (Real.pi - 2 * Real.arcsin (σ t)) := by ring
    rw [hr, hG_symPi]
  have hsqrt_plus : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => h_plus (Real.sqrt u)) (Ici (0 : ℝ)) :=
    contDiffOn_Ici_comp_sqrt_of_even hh_plus_sm hh_plus_even
  have hsqrt_minus : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => h_minus (Real.sqrt u)) (Ici (0 : ℝ)) :=
    contDiffOn_Ici_comp_sqrt_of_even hh_minus_sm hh_minus_even
  -- Upper chart `Ioc (-1, 1]` via `w_+(y) = (1 - y) / (1 + y) ≥ 0`:
  have h_upper : ContDiffOn ℝ (⊤ : ℕ∞) (collingBeltFactor5 S g) (Ioc (-1 : ℝ) 1) := by
    let w_p : ℝ → ℝ := fun y => (1 - y) / (1 + y)
    have hw_sm : ContDiffOn ℝ (⊤ : ℕ∞) w_p (Ioc (-1 : ℝ) 1) :=
      (contDiffOn_const.sub contDiffOn_id).div
        (contDiffOn_const.add contDiffOn_id) (fun y hy => by linarith [hy.1])
    have hw_maps : MapsTo w_p (Ioc (-1 : ℝ) 1) (Ici (0 : ℝ)) :=
      fun y hy => div_nonneg (by linarith [hy.2]) (by linarith [hy.1])
    refine (hsqrt_plus.comp hw_sm hw_maps).congr fun y hy => ?_
    dsimp [collingBeltFactor5, h_plus, σ, w_p]
    congr 1
    have h1py_pos : 0 < 1 + y := by linarith [hy.1]
    have h1my_nn : 0 ≤ 1 - y := by linarith [hy.2]
    have hw_nn : 0 ≤ (1 - y) / (1 + y) := div_nonneg h1my_nn h1py_pos.le
    have hσ_eq : Real.sqrt ((1 - y) / (1 + y)) /
        Real.sqrt (1 + (Real.sqrt ((1 - y) / (1 + y))) ^ 2) =
        Real.sqrt ((1 - y) / 2) := by
      rw [Real.sq_sqrt hw_nn, ← Real.sqrt_div hw_nn]
      congr 1
      field_simp [h1py_pos.ne']
      ring
    rw [hσ_eq]
    have hu_nn : 0 ≤ (1 - y) / 2 := by linarith [hy.2]
    have hu_lt1 : (1 - y) / 2 < 1 := by linarith [hy.1]
    have hsq_le1 : Real.sqrt ((1 - y) / 2) ≤ 1 := by
      calc
        Real.sqrt ((1 - y) / 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hu_lt1.le
        _ = 1 := Real.sqrt_one
    have hsq_nn : 0 ≤ Real.sqrt ((1 - y) / 2) := Real.sqrt_nonneg _
    let θ := 2 * Real.arcsin (Real.sqrt ((1 - y) / 2))
    have hθ_nn : 0 ≤ θ := by
      dsimp [θ]; exact mul_nonneg (by norm_num) (Real.arcsin_nonneg.mpr hsq_nn)
    have hθ_le_pi : θ ≤ Real.pi := by
      dsimp [θ]; linarith [Real.arcsin_le_pi_div_two (Real.sqrt ((1 - y) / 2))]
    have hcos_θ : Real.cos θ = y := by
      dsimp [θ]
      rw [Real.cos_two_mul,
          show 2 * (Real.cos (Real.arcsin (Real.sqrt ((1 - y) / 2)))) ^ 2 - 1 =
            1 - 2 * (Real.sin (Real.arcsin (Real.sqrt ((1 - y) / 2)))) ^ 2 by
            linarith [Real.sin_sq_add_cos_sq (Real.arcsin (Real.sqrt ((1 - y) / 2)))],
          Real.sin_arcsin (by linarith) hsq_le1, Real.sq_sqrt hu_nn]
      ring
    have harc : Real.arccos y = θ := by
      rw [← hcos_θ]; exact Real.arccos_cos hθ_nn hθ_le_pi
    rw [harc]
  -- Lower chart `Ico [-1, 1)` via `w_-(y) = (1 + y) / (1 - y) ≥ 0`:
  have h_lower : ContDiffOn ℝ (⊤ : ℕ∞) (collingBeltFactor5 S g) (Ico (-1 : ℝ) 1) := by
    let w_m : ℝ → ℝ := fun y => (1 + y) / (1 - y)
    have hw_sm : ContDiffOn ℝ (⊤ : ℕ∞) w_m (Ico (-1 : ℝ) 1) :=
      (contDiffOn_const.add contDiffOn_id).div
        (contDiffOn_const.sub contDiffOn_id) (fun y hy => by linarith [hy.2])
    have hw_maps : MapsTo w_m (Ico (-1 : ℝ) 1) (Ici (0 : ℝ)) :=
      fun y hy => div_nonneg (by linarith [hy.1]) (by linarith [hy.2])
    refine (hsqrt_minus.comp hw_sm hw_maps).congr fun y hy => ?_
    dsimp [collingBeltFactor5, h_minus, σ, w_m]
    congr 1
    have h1my_pos : 0 < 1 - y := by linarith [hy.2]
    have h1py_nn : 0 ≤ 1 + y := by linarith [hy.1]
    have hw_nn : 0 ≤ (1 + y) / (1 - y) := div_nonneg h1py_nn h1my_pos.le
    have hσ_eq : Real.sqrt ((1 + y) / (1 - y)) /
        Real.sqrt (1 + (Real.sqrt ((1 + y) / (1 - y))) ^ 2) =
        Real.sqrt ((1 + y) / 2) := by
      rw [Real.sq_sqrt hw_nn, ← Real.sqrt_div hw_nn]
      congr 1
      field_simp [h1my_pos.ne']
      ring
    rw [hσ_eq]
    have hu_nn : 0 ≤ (1 + y) / 2 := by linarith [hy.1]
    have hu_lt1 : (1 + y) / 2 < 1 := by linarith [hy.2]
    have hsq_le1 : Real.sqrt ((1 + y) / 2) ≤ 1 := by
      calc
        Real.sqrt ((1 + y) / 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hu_lt1.le
        _ = 1 := Real.sqrt_one
    have hsq_nn : 0 ≤ Real.sqrt ((1 + y) / 2) := Real.sqrt_nonneg _
    let θ := Real.pi - 2 * Real.arcsin (Real.sqrt ((1 + y) / 2))
    have hθ_nn : 0 ≤ θ := by
      dsimp [θ]; linarith [Real.arcsin_le_pi_div_two (Real.sqrt ((1 + y) / 2))]
    have hθ_le_pi : θ ≤ Real.pi := by
      dsimp [θ]
      have ha : 0 ≤ Real.arcsin (Real.sqrt ((1 + y) / 2)) := Real.arcsin_nonneg.mpr hsq_nn
      linarith
    have hcos_θ : Real.cos θ = y := by
      dsimp [θ]
      rw [Real.cos_pi_sub, Real.cos_two_mul,
          show 2 * (Real.cos (Real.arcsin (Real.sqrt ((1 + y) / 2)))) ^ 2 - 1 =
            1 - 2 * (Real.sin (Real.arcsin (Real.sqrt ((1 + y) / 2)))) ^ 2 by
            linarith [Real.sin_sq_add_cos_sq (Real.arcsin (Real.sqrt ((1 + y) / 2)))],
          Real.sin_arcsin (by linarith) hsq_le1, Real.sq_sqrt hu_nn]
      ring
    have harc : Real.arccos y = θ := by
      rw [← hcos_θ]; exact Real.arccos_cos hθ_nn hθ_le_pi
    rw [harc]
  intro y hy
  by_cases hy0 : -1 < y
  · have hcw := h_upper y ⟨hy0, hy.2⟩
    have hset : Ioc (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 ∩ Ioi (-1 : ℝ) := by
      ext z; simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi]
      exact ⟨fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    rw [hset] at hcw
    exact (contDiffWithinAt_inter (isOpen_Ioi.mem_nhds hy0)).mp hcw
  · have hy_lt1 : y < 1 := by linarith [hy.1]
    have hcw := h_lower y ⟨hy.1, hy_lt1⟩
    have hset : Ico (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 ∩ Iio (1 : ℝ) := by
      ext z; simp only [Set.mem_Ico, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio]
      exact ⟨fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [hset] at hcw
    exact (contDiffWithinAt_inter (isOpen_Iio.mem_nhds hy_lt1)).mp hcw

/-- Spatial pole-free `C^∞` Dunajski–Lucietti–Colling calibration factor
`Γ_DL(X) = collingBeltFactor5 S g (S.y_fn X)` on `S.U_shell ⊆ ℝ⁴`. -/
def collingFactor4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (X : Vec4) : ℝ :=
  collingBeltFactor5 S g (S.y_fn X)

/-- Spacetime pole-free `C^∞` calibration factor `Γ_DL(x) = collingFactor4 S g (proj4 x)` on
`S.collarDomain5 ⊆ ℝ⁵`. -/
def collingFactor5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec5) : ℝ :=
  collingFactor4 S g (proj4 x)

/-- Spatial calibrated radial function `r̃(X) = S.r_fn X / collingFactor4 S g X` on `S.U_shell`. -/
def calR4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (X : Vec4) : ℝ :=
  S.r_fn X / collingFactor4 S g X

/-- Spacetime calibrated radial function `r̃(x) = calR4 S g (proj4 x)` on `S.collarDomain5`. -/
def calR5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec5) : ℝ :=
  calR4 S g (proj4 x)

lemma collingFactor4_pos (S : CompactT2HorizonShell3) (g : Sym2Field5) (X : Vec4) :
    0 < collingFactor4 S g X :=
  collingBeltFactor5_pos S g (S.y_fn X)

lemma collingFactor5_pos (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec5) :
    0 < collingFactor5 S g x :=
  collingFactor4_pos S g (proj4 x)

theorem contDiffOn_collingFactor4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) :
    ContDiffOn ℝ (⊤ : ℕ∞) (collingFactor4 S g) S.U_shell :=
  (contDiffOn_collingBeltFactor5 D).comp S.smooth_y S.y_bounds

theorem contDiffOn_collingFactor5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) :
    ContDiffOn ℝ (⊤ : ℕ∞) (collingFactor5 S g) S.collarDomain5 :=
  (contDiffOn_collingFactor4 D).comp contDiff_proj4.contDiffOn fun _ hx => hx

theorem contDiffOn_calR4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) :
    ContDiffOn ℝ (⊤ : ℕ∞) (calR4 S g) S.U_shell :=
  S.smooth_r.div (contDiffOn_collingFactor4 D) fun X _ => (collingFactor4_pos S g X).ne'

theorem contDiffOn_calR5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) :
    ContDiffOn ℝ (⊤ : ℕ∞) (calR5 S g) S.collarDomain5 :=
  (contDiffOn_calR4 D).comp contDiff_proj4.contDiffOn fun _ hx => hx

lemma calR5_eq_zero_iff (S : CompactT2HorizonShell3) (g : Sym2Field5) {x : Vec5} :
    calR5 S g x = 0 ↔ S.r_fn (proj4 x) = 0 := by
  unfold calR5 calR4
  exact div_eq_zero_iff.trans (or_iff_left (collingFactor4_pos S g (proj4 x)).ne')

lemma calR5_rotT2_5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (ψ₁ ψ₂ : ℝ)
    {x : Vec5} (hx : x ∈ S.collarDomain5) :
    calR5 S g (rotT2_5 ψ₁ ψ₂ x) = calR5 S g x := by
  have hX : proj4 x ∈ S.U_shell := hx
  have hpr : proj4 (rotT2_5 ψ₁ ψ₂ x) = rotT2_4 ψ₁ ψ₂ (proj4 x) := by
    ext i; fin_cases i <;> rfl
  unfold calR5 calR4 collingFactor4
  rw [hpr, S.rot_invariant_r ψ₁ ψ₂ (proj4 x) hX, S.rot_invariant_y ψ₁ ψ₂ (proj4 x) hX]

lemma calR5_stationaryFlow5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ s : ℝ)
    {x : Vec5} (hx : x ∈ S.collarDomain5) :
    calR5 S g (stationaryFlow5 Ω₁ Ω₂ s x) = calR5 S g x := by
  have hX : proj4 x ∈ S.U_shell := hx
  have hpr : proj4 (stationaryFlow5 Ω₁ Ω₂ s x) = rotT2_4 (s * Ω₁) (s * Ω₂) (proj4 x) := by
    simp [stationaryFlow5, proj4_embed4_5]
  unfold calR5 calR4 collingFactor4
  rw [hpr, S.rot_invariant_r _ _ (proj4 x) hX, S.rot_invariant_y _ _ (proj4 x) hX]


end TruthMines.Results.FiveDimDegenerateHawkingRigidity
