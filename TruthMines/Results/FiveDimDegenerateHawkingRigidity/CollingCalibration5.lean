/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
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
   satisfies `collingFactor4(X) * gradNormSq5 g (calR5 S g) x = 2 * c₀ * (calR5 S g x)² + O(r̃³)`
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

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
