module

public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.OpticalScreenCurrentTransfer
public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.CollarTidalBridge
public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.UnderGraphComponentBoundary
public import TruthMines.Results.StrongCosmicCensorship.CauchyHorizonScreenCurrentBase
public import TruthMines.Results.StrongCosmicCensorship.CauchyHorizonScreenCurrentLift
public import TruthMines.Results.StrongCosmicCensorship.CauchyHorizonScreenCurrentFlux

/-!
# Chart Transition Diffeomorphism, Koszul Log-Lapse Identities & `b_v dv` Screen-Current Divergence

Establishes the coordinate-transition diffeomorphism, Koszul log-lapse inequalities (avoiding
`∂_v Ω_sq` and `∂_v b_v`), `b_v dv` screen-current divergence coercivity, and zero-shift slice
Rademacher integration by parts on `SphericalSpin2CauchyHorizon4`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle FiberBundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix

namespace TruthMines.Results.BlackHoleCauchyHorizonInextendibility

open TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4 (spatialProj4)

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ChartFrame
open TruthMines.Results.AsymptoticallyKasnerInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₂" => 𝓘(ℝ, Vec2)

/-! ## Section 1: `sphericalDoubleNullMat4` Algebra, Smooth `χ_chart` & Strip Derivative Bounds -/

/-- Matrix form `Matrix (Fin 2) (Fin 2) ℝ` of `γ_chart H i z`. -/
def γ_mat2
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) (z : Vec4) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (γ_chart H i z)

lemma sphericalDoubleNullMat4_isSymm
    (Ω_sq : ℝ) (γ : Fin 2 → Fin 2 → ℝ) (hγ : ∀ A B, γ A B = γ B A) (b : Vec2) :
    (sphericalDoubleNullMat4 Ω_sq γ b).IsSymm := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [sphericalDoubleNullMat4, Fin.sum_univ_two, Matrix.transpose_apply, hγ 1 0]

lemma sphericalDoubleNullMat4_det
    (Ω_sq : ℝ) (γ : Fin 2 → Fin 2 → ℝ) (b : Vec2) :
    (sphericalDoubleNullMat4 Ω_sq γ b).det =
      -4 * Ω_sq ^ 2 * (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.submatrix_apply, Matrix.det_fin_three]
  dsimp only [Fin.succAbove]
  simp [sphericalDoubleNullMat4, Fin.sum_univ_two]
  ring

/-- Smooth closed-form coordinate incoming second fundamental form `χ_chart H i z A B` on
`(collarChart4 H i).target`. -/
def χ_chart
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    (z : Vec4) (A B : Fin 2) : ℝ :=
  (2 * Ω_chart H i z)⁻¹ *
    (pderiv4 1 (fun w => γ_chart H i w A B) z +
      bv_chart H i z 0 * pderiv4 2 (fun w => γ_chart H i w A B) z +
      bv_chart H i z 1 * pderiv4 3 (fun w => γ_chart H i w A B) z +
      (pderiv4 (angIdx4 A) (fun w => bv_chart H i w 0) z * γ_chart H i z 0 B +
       pderiv4 (angIdx4 A) (fun w => bv_chart H i w 1) z * γ_chart H i z 1 B) +
      (pderiv4 (angIdx4 B) (fun w => bv_chart H i w 0) z * γ_chart H i z A 0 +
       pderiv4 (angIdx4 B) (fun w => bv_chart H i w 1) z * γ_chart H i z A 1))

lemma χ_chart_symm
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    (z : Vec4) (A B : Fin 2) :
    χ_chart H i z A B = χ_chart H i z B A := by
  have hsym : ∀ w : Vec4, γ_chart H i w A B = γ_chart H i w B A :=
    fun w => γ_chart_symm H i w A B
  have hfun : (fun w => γ_chart H i w A B) = (fun w => γ_chart H i w B A) := funext hsym
  unfold χ_chart
  rw [hfun, γ_chart_symm H i z 0 B, γ_chart_symm H i z 1 B,
    γ_chart_symm H i z A 0, γ_chart_symm H i z A 1]
  ring

lemma contDiffAt_pderiv4_top {μ : Fin 4} {f : Vec4 → ℝ} {z : Vec4}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f z) :
    ContDiffAt ℝ (⊤ : ℕ∞) (pderiv4 μ f) z := by
  unfold pderiv4
  exact (ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).contDiff.contDiffAt.comp z
    (hf.fderiv_right (by simp))

lemma contDiffAt_χ_chart
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {z : Vec4} (hz : z ∈ (collarChart4 H i).target) (A B : Fin 2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w => χ_chart H i w A B) z := by
  have hΩ_ne : 2 * Ω_chart H i z ≠ 0 := by linarith [Ω_chart_pos H i hz]
  have hΩ := (contDiff_const.contDiffAt.mul (contDiffAt_Ω_chart H i hz)).inv hΩ_ne
  have hγAB : ∀ C D : Fin 2, ContDiffAt ℝ (⊤ : ℕ∞) (fun w => γ_chart H i w C D) z :=
    fun C D => contDiffAt_γ_chart H i C D hz
  have hbv : ∀ C : Fin 2, ContDiffAt ℝ (⊤ : ℕ∞) (fun w => bv_chart H i w C) z :=
    fun C => contDiffAt_bv_chart_coord H i C hz
  unfold χ_chart
  refine hΩ.mul ?_
  refine (((((contDiffAt_pderiv4_top (hγAB A B)).add
    ((hbv 0).mul (contDiffAt_pderiv4_top (hγAB A B)))).add
      ((hbv 1).mul (contDiffAt_pderiv4_top (hγAB A B)))).add
    (((contDiffAt_pderiv4_top (hbv 0)).mul (hγAB 0 B)).add
      ((contDiffAt_pderiv4_top (hbv 1)).mul (hγAB 1 B)))).add
    (((contDiffAt_pderiv4_top (hbv 0)).mul (hγAB A 0)).add
      ((contDiffAt_pderiv4_top (hbv 1)).mul (hγAB A 1))))

/-- Exact agreement `χ_chart H i z A B = H.χ_incoming (z 0) (z 1) ϑ w_A w_B` on
`(collarChart4 H i).target`. -/
lemma χ_chart_eq_χ_incoming
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {z : Vec4} (hz : z ∈ (collarChart4 H i).target) (A B : Fin 2) :
    let y := angProj4 z
    let ϑ := (H.e_chart i).symm y
    let dsymm := mfderiv I₂ I₂ (H.e_chart i).symm y
    χ_chart H i z A B =
      H.χ_incoming (z 0) (z 1) ϑ
        (dsymm (EuclideanSpace.single A (1 : ℝ)))
        (dsymm (EuclideanSpace.single B (1 : ℝ))) := by
  intro y ϑ dsymm
  rcases hz with ⟨hu, hv, hy⟩
  have hϑ : ϑ ∈ (H.e_chart i).source := (H.e_chart i).map_target hy
  let q := H.Φ (z 0) (z 1) ϑ
  have hq : q ∈ (collarChart4 H i).source := collarChart4_mem_source_of_Φ H i hu hv hϑ
  have hcq : collarChart4 H i q = z := by
    dsimp [q]; rw [collarChart4_apply_Φ H i hu hv, (H.e_chart i).right_inv hy, mkCollarVec4_eta]
  have h1 := two_mul_Ω_mul_coord_chi_eq H i hq A B
  dsimp at h1
  rw [hcq] at h1
  have h2 := coord_chi_eq_χ_incoming H i hu hv hy A B
  have hΩ_ne : 2 * Ω_chart H i z ≠ 0 := by
    linarith [Ω_chart_pos H i ⟨hu, hv, hy⟩]
  unfold χ_chart
  rw [← h1, inv_mul_cancel_left₀ hΩ_ne]
  exact h2

/-! ## Section 2: Chart Transition Diffeomorphism `collarTransitionPhi4` on `collarUnderGraphOpen4` -/

/-- Open subset `U_i ⊆ underGraphOpen4 B` mapping under `B.c.symm` into
`ι '' (collarChart4 H i).source`. -/
def collarUnderGraphOpen4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) : Set Vec4 :=
  {w ∈ underGraphOpen4 B | B.c.symm w ∈ ι '' (collarChart4 H i).source}

/-- Explicit inverse transition map `Φ_inv(z) = B.c (ι ((collarChart4 H i).symm z))`. -/
def collarTransitionPhiInv4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) (z : Vec4) : Vec4 :=
  B.c (ι ((collarChart4 H i).symm z))

open scoped Classical in
/-- Forward transition map `Φ(w) = collarChart4 H i q` (where `ι q = B.c.symm w`) on
`collarUnderGraphOpen4 B H i`, extended by `0` outside. -/
def collarTransitionPhi4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) (w : Vec4) : Vec4 :=
  if hw : w ∈ collarUnderGraphOpen4 B H i then
    collarChart4 H i (Classical.choose hw.2)
  else 0

set_option maxHeartbeats 600000 in
/-- Diffeomorphism, pullback metric, future-timelike velocity positivity, observer vector-norm
bounds, and Jacobian determinant bounds for `collarTransitionPhi4 B H i`. -/
lemma collarTransitionPhi4_properties
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) :
    let U_i := collarUnderGraphOpen4 B H i
    let Φ := collarTransitionPhi4 B H i
    let Φ_inv := collarTransitionPhiInv4 B H i
    let c_col := collarChart4 H i
    IsOpen U_i ∧
    IsOpen (Φ '' U_i) ∧
    Φ '' U_i = {z ∈ c_col.target | ι (c_col.symm z) ∈ B.c.source ∧ Φ_inv z ∈ underGraphOpen4 B} ∧
    Φ '' U_i ⊆ c_col.target ∧
    Set.InjOn Φ U_i ∧
    (∀ w ∈ U_i, Φ_inv (Φ w) = w) ∧
    (∀ z ∈ Φ '' U_i, Φ (Φ_inv z) = z ∧ Φ_inv z ∈ U_i) ∧
    (∀ w ∈ U_i, ∀ q : M, ι q = B.c.symm w →
      q ∈ c_col.source ∧ Φ w = c_col q) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) Φ U_i ∧
    ContDiffOn ℝ (⊤ : ℕ∞) Φ_inv (Φ '' U_i) ∧
    (∀ w ∈ U_i, ∀ a b : Fin 4,
      cMetricInChart4 g_ext B.c w a b =
        ∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 a (fun r => Φ r α) w *
            sphericalDoubleNullMat4 (Ω_chart H i (Φ w)) (γ_chart H i (Φ w))
              (bv_chart H i (Φ w)) α β *
            pderiv4 b (fun r => Φ r β) w) ∧
    (∀ w ∈ U_i,
      0 < pderiv4 0 (fun r => Φ r 0) w ∧ 0 < pderiv4 0 (fun r => Φ r 1) w) := by
  classical
  intro U_i Φ Φ_inv c_col
  have hc_col_atl := collarChart4_mem_maximalAtlas H i
  have hUG_open := isOpen_underGraphOpen4 B
  have hUG_tgt : underGraphOpen4 B ⊆ B.c.target :=
    (underGraphOpen4_subset_box B).trans (underGraphBox4_subset_target B)
  have hU_open : IsOpen U_i := by
    have himg_open : IsOpen (ι '' c_col.source) := hc0.isOpenMap _ c_col.open_source
    exact (B.c.continuousOn_symm.mono hUG_tgt).isOpen_inter_preimage hUG_open himg_open
  have hΦ_apply : ∀ w (hw : w ∈ U_i), Φ w = c_col (Classical.choose hw.2) := by
    intro w hw
    dsimp only [Φ, c_col, collarTransitionPhi4]
    exact dite_eq_left_of_eq_true (eq_true hw)
  have hΦ_eq_q : ∀ w (hw : w ∈ U_i) (q : M), ι q = B.c.symm w →
      q ∈ c_col.source ∧ Φ w = c_col q := by
    intro w hw q hq_eq
    have hch := Classical.choose_spec hw.2
    have hqe : q = Classical.choose hw.2 := hc0.injective (hq_eq.trans hch.2.symm)
    rw [hqe]
    exact ⟨hch.1, hΦ_apply w hw⟩
  have hleft : ∀ w ∈ U_i, Φ_inv (Φ w) = w := by
    intro w hw
    have hch := Classical.choose_spec hw.2
    let q := Classical.choose hw.2
    have hq_src : q ∈ c_col.source := hch.1
    have hΦw : Φ w = c_col q := hΦ_apply w hw
    rw [hΦw]
    dsimp only [Φ_inv, collarTransitionPhiInv4, c_col] at hq_src ⊢
    rw [(collarChart4 H i).left_inv hq_src, hch.2, B.c.right_inv (hUG_tgt hw.1)]
  have hinj : Set.InjOn Φ U_i := by
    intro w₁ hw₁ w₂ hw₂ hEq
    rw [← hleft w₁ hw₁, ← hleft w₂ hw₂, hEq]
  let V_desc : Set Vec4 :=
    {z ∈ c_col.target | ι (c_col.symm z) ∈ B.c.source ∧ Φ_inv z ∈ underGraphOpen4 B}
  have himg_eq : Φ '' U_i = V_desc := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      have hch := Classical.choose_spec hw.2
      have hΦw : Φ w = c_col (Classical.choose hw.2) := hΦ_apply w hw
      refine ⟨hΦw ▸ c_col.map_source hch.1, ?_, ?_⟩
      · rw [hΦw, c_col.left_inv hch.1, hch.2]
        exact B.c.map_target (hUG_tgt hw.1)
      · rw [hleft w hw]; exact hw.1
    · rintro ⟨hz_tgt, hι_src, hinv_ug⟩
      let w := Φ_inv z
      have hw_tgt : w ∈ B.c.target := hUG_tgt hinv_ug
      have hsymm_w : B.c.symm w = ι (c_col.symm z) := B.c.left_inv hι_src
      have hq_src : c_col.symm z ∈ c_col.source := c_col.map_target hz_tgt
      have hw_U : w ∈ U_i := ⟨hinv_ug, ⟨c_col.symm z, hq_src, hsymm_w.symm⟩⟩
      refine ⟨w, hw_U, ?_⟩
      rw [(hΦ_eq_q w hw_U (c_col.symm z) hsymm_w.symm).2, c_col.right_inv hz_tgt]
  have hV_open : IsOpen (Φ '' U_i) := by
    rw [himg_eq]
    have h1 : ContinuousOn (fun z => ι (c_col.symm z)) c_col.target :=
      hc0.smooth_emb.continuous.comp_continuousOn c_col.continuousOn_symm
    let W1 : Set Vec4 := {z ∈ c_col.target | ι (c_col.symm z) ∈ B.c.source}
    have hW1_open : IsOpen W1 := h1.isOpen_inter_preimage c_col.open_target B.c.open_source
    have h2 : ContinuousOn Φ_inv W1 :=
      B.c.continuousOn.comp (h1.mono fun _ hz => hz.1) (fun _ hz => hz.2)
    have hV_eq : V_desc = {z ∈ W1 | Φ_inv z ∈ underGraphOpen4 B} := by
      ext z; dsimp [V_desc, W1]; tauto
    rw [hV_eq]
    exact h2.isOpen_inter_preimage hW1_open hUG_open
  have hright : ∀ z ∈ Φ '' U_i, Φ (Φ_inv z) = z ∧ Φ_inv z ∈ U_i := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hleft w hw]
    exact ⟨rfl, hw⟩
  have hΦ_inv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ_inv (Φ '' U_i) := by
    intro z hz
    rw [himg_eq] at hz
    rcases hz with ⟨hz_tgt, hι_src, _⟩
    have hc1 : ContMDiffAt I₄ I₄ ∞ c_col.symm z :=
      contMDiffAt_symm_of_mem_maximalAtlas hc_col_atl hz_tgt
    have hc2 : ContMDiffAt I₄ I₄ ∞ ι (c_col.symm z) := hc0.smooth_emb.contMDiffAt
    have hc3 : ContMDiffAt I₄ I₄ ∞ B.c (ι (c_col.symm z)) :=
      contMDiffAt_of_mem_maximalAtlas B.hc_atlas hι_src
    have hcm : ContMDiffAt I₄ I₄ ∞ Φ_inv z := hc3.comp z (hc2.comp z hc1)
    exact (contMDiffAt_iff_contDiffAt.mp hcm).contDiffWithinAt
  -- Local agreement of Φ with c_col ∘ cp.symm around each w₀ ∈ U_i
  have hΦ_local_cp : ∀ w₀ ∈ U_i, ∃ q₀ : M,
      w₀ ∈ (pullbackChart4 hc0 B.c B.hc_atlas q₀).target ∧
      (∀ᶠ w in 𝓝 w₀, w ∈ U_i ∧ w ∈ (pullbackChart4 hc0 B.c B.hc_atlas q₀).target ∧
        (pullbackChart4 hc0 B.c B.hc_atlas q₀).symm w ∈ c_col.source ∧
        Φ w = c_col ((pullbackChart4 hc0 B.c B.hc_atlas q₀).symm w)) := by
    intro w₀ hw₀
    obtain ⟨q₀, hq₀_src, hq₀_eq⟩ := hw₀.2
    let cp := pullbackChart4 hc0 B.c B.hc_atlas q₀
    have hw₀_cp : w₀ ∈ cp.target := ⟨hUG_tgt hw₀.1, ⟨q₀, hq₀_eq⟩⟩
    have hcp_symm_w₀ : cp.symm w₀ = q₀ :=
      hc0.injective ((pullbackChart4_symm_ι hc0 B.c B.hc_atlas q₀ hw₀_cp).trans hq₀_eq.symm)
    have hpre_open : IsOpen {w ∈ cp.target | cp.symm w ∈ c_col.source} :=
      cp.continuousOn_symm.isOpen_inter_preimage cp.open_target c_col.open_source
    have hw₀_pre : w₀ ∈ {w ∈ cp.target | cp.symm w ∈ c_col.source} :=
      ⟨hw₀_cp, hcp_symm_w₀ ▸ hq₀_src⟩
    refine ⟨q₀, hw₀_cp, ?_⟩
    filter_upwards [hU_open.mem_nhds hw₀, hpre_open.mem_nhds hw₀_pre] with w hwU ⟨hw_cp, hsymm_src⟩
    have hι_eq : ι (cp.symm w) = B.c.symm w :=
      pullbackChart4_symm_ι hc0 B.c B.hc_atlas q₀ hw_cp
    exact ⟨hwU, hw_cp, hsymm_src, (hΦ_eq_q w hwU (cp.symm w) hι_eq).2⟩
  have hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_i := by
    intro w₀ hw₀
    obtain ⟨q₀, hw₀_cp, hev⟩ := hΦ_local_cp w₀ hw₀
    let cp := pullbackChart4 hc0 B.c B.hc_atlas q₀
    have hcp_atl := pullbackChart4_mem_maximalAtlas hc0 B.c B.hc_atlas q₀
    have hq_src : cp.symm w₀ ∈ c_col.source := hev.self_of_nhds.2.2.1
    have hcm1 : ContMDiffAt I₄ I₄ ∞ cp.symm w₀ :=
      contMDiffAt_symm_of_mem_maximalAtlas hcp_atl hw₀_cp
    have hcm2 : ContMDiffAt I₄ I₄ ∞ c_col (cp.symm w₀) :=
      contMDiffAt_of_mem_maximalAtlas hc_col_atl hq_src
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => c_col (cp.symm w)) w₀ :=
      contMDiffAt_iff_contDiffAt.mp (hcm2.comp w₀ hcm1)
    have hev_eq : Φ =ᶠ[𝓝 w₀] fun w => c_col (cp.symm w) := by
      filter_upwards [hev] with w hw; exact hw.2.2.2
    exact (hcd.congr_of_eventuallyEq hev_eq).contDiffWithinAt
  -- Pushforward of AtlasChart.field cp (basisVec4 a) (cp.symm w) into c_col basis
  have hpush_basis : ∀ (w₀ : Vec4) (q₀ : M),
      w₀ ∈ U_i →
      w₀ ∈ (pullbackChart4 hc0 B.c B.hc_atlas q₀).target →
      (∀ᶠ w in 𝓝 w₀, w ∈ U_i ∧ w ∈ (pullbackChart4 hc0 B.c B.hc_atlas q₀).target ∧
        (pullbackChart4 hc0 B.c B.hc_atlas q₀).symm w ∈ c_col.source ∧
        Φ w = c_col ((pullbackChart4 hc0 B.c B.hc_atlas q₀).symm w)) →
      ∀ a : Fin 4,
        AtlasChart.field (pullbackChart4 hc0 B.c B.hc_atlas q₀) (basisVec4 a)
          ((pullbackChart4 hc0 B.c B.hc_atlas q₀).symm w₀) =
        ∑ α : Fin 4, pderiv4 a (fun r => Φ r α) w₀ •
          AtlasChart.field c_col (basisVec4 α)
            ((pullbackChart4 hc0 B.c B.hc_atlas q₀).symm w₀) := by
    intro w₀ q₀ _hw₀ hw₀_cp hev a
    let cp := pullbackChart4 hc0 B.c B.hc_atlas q₀
    have hcp_atl := pullbackChart4_mem_maximalAtlas hc0 B.c B.hc_atlas q₀
    let p := cp.symm w₀
    have hp_cp : p ∈ cp.source := cp.map_target hw₀_cp
    have hp_col : p ∈ c_col.source := hev.self_of_nhds.2.2.1
    obtain ⟨B_col, hB_eq, hB_repr⟩ := exists_chartBasis4 c_col hc_col_atl hp_col
    let X_a := AtlasChart.field cp (basisVec4 a) p
    change X_a = ∑ α : Fin 4, pderiv4 a (fun r => Φ r α) w₀ • AtlasChart.field c_col (basisVec4 α) p
    conv_lhs => rw [← B_col.sum_repr X_a]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hB_eq α, ← B_col.equivFun_apply, hB_repr X_a α]
    congr 1
    have hcp_symm_cm : ContMDiffAt I₄ I₄ ∞ cp.symm w₀ :=
      contMDiffAt_symm_of_mem_maximalAtlas hcp_atl hw₀_cp
    have hcol_cm : ContMDiffAt I₄ I₄ ∞ c_col p :=
      contMDiffAt_of_mem_maximalAtlas hc_col_atl hp_col
    -- Compare via mfderiv of c_col ∘ cp.symm at w₀ applied to basisVec4 a
    have hpush_cp : mfderiv I₄ I₄ cp p X_a = basisVec4 a :=
      AtlasChart.push_field cp hcp_atl (basisVec4 a) hp_cp
    have hsymm_deriv : mfderiv I₄ I₄ cp.symm w₀ (basisVec4 a) = X_a := by
      apply (AtlasChart.deriv_invertible cp hcp_atl hp_cp).injective
      have hcomp := mfderiv_comp w₀
        ((contMDiffAt_of_mem_maximalAtlas hcp_atl hp_cp).mdifferentiableAt (by simp))
        (hcp_symm_cm.mdifferentiableAt (by simp))
      have happ := congrArg (fun L => L (basisVec4 a)) hcomp
      change mfderiv I₄ I₄ (cp ∘ cp.symm) w₀ (basisVec4 a) =
        mfderiv I₄ I₄ cp p (mfderiv I₄ I₄ cp.symm w₀ (basisVec4 a)) at happ
      have hid : (cp ∘ cp.symm) =ᶠ[𝓝 w₀] id := by
        filter_upwards [cp.open_target.mem_nhds hw₀_cp] with z hz
        exact cp.right_inv hz
      rw [hid.mfderiv_eq, mfderiv_id] at happ
      exact happ.symm.trans hpush_cp.symm
    have hcomp2 := mfderiv_comp w₀ (hcol_cm.mdifferentiableAt (by simp))
      (hcp_symm_cm.mdifferentiableAt (by simp))
    have happ2 := congrArg (fun L => L (basisVec4 a)) hcomp2
    change mfderiv I₄ I₄ (c_col ∘ cp.symm) w₀ (basisVec4 a) =
      mfderiv I₄ I₄ c_col p (mfderiv I₄ I₄ cp.symm w₀ (basisVec4 a)) at happ2
    rw [hsymm_deriv, mfderiv_eq_fderiv] at happ2
    have hev_fn : (fun r => Φ r α) =ᶠ[𝓝 w₀] fun r => (c_col (cp.symm r)) α := by
      filter_upwards [hev] with r hr; rw [hr.2.2.2]
    have hproj_fd : fderiv ℝ (fun r => (c_col (cp.symm r)) α) w₀ (basisVec4 a) =
        (fderiv ℝ (c_col ∘ cp.symm) w₀ (basisVec4 a)) α := by
      have hcd_comp : ContDiffAt ℝ (⊤ : ℕ∞) (c_col ∘ cp.symm) w₀ :=
        contMDiffAt_iff_contDiffAt.mp (hcol_cm.comp w₀ hcp_symm_cm)
      have h1 := (EuclideanSpace.proj α : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp w₀
        (hcd_comp.differentiableAt (by simp)).hasFDerivAt
      exact congrArg (fun L => L (basisVec4 a)) h1.fderiv
    change (mvfderiv I₄ c_col p X_a) α = pderiv4 a (fun r => Φ r α) w₀
    unfold pderiv4
    rw [hev_fn.fderiv_eq, hproj_fd]
    exact congrArg (fun v : Vec4 => v α) happ2.symm
  have hpull_metric : ∀ w ∈ U_i, ∀ a b : Fin 4,
      cMetricInChart4 g_ext B.c w a b =
        ∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 a (fun r => Φ r α) w *
            sphericalDoubleNullMat4 (Ω_chart H i (Φ w)) (γ_chart H i (Φ w))
              (bv_chart H i (Φ w)) α β *
            pderiv4 b (fun r => Φ r β) w := by
    intro w hw a b
    obtain ⟨q₀, hw_cp, hev⟩ := hΦ_local_cp w hw
    let cp := pullbackChart4 hc0 B.c B.hc_atlas q₀
    let p := cp.symm w
    have hp_cp : p ∈ cp.source := cp.map_target hw_cp
    have hp_col : p ∈ c_col.source := hev.self_of_nhds.2.2.1
    have hΦw : Φ w = c_col p := hev.self_of_nhds.2.2.2
    have hz_tgt : Φ w ∈ c_col.target := hΦw ▸ c_col.map_source hp_col
    have hsymm_ι : ι p = B.c.symm w := pullbackChart4_symm_ι hc0 B.c B.hc_atlas q₀ hw_cp
    have hmf_a := mfderiv_ι_field_pullbackChart4 hc0 B.c B.hc_atlas q₀ hp_cp (basisVec4 a)
    have hmf_b := mfderiv_ι_field_pullbackChart4 hc0 B.c B.hc_atlas q₀ hp_cp (basisVec4 b)
    dsimp [cMetricInChart4, ContinuousLorentzianMetric.chartComponents]
    rw [← hsymm_ι, ← hmf_a, ← hmf_b, hc0.isometry p,
      hpush_basis w q₀ hw hw_cp hev a, hpush_basis w q₀ hw hw_cp hev b]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    refine Finset.sum_congr rfl fun β _ => ?_
    have hm := metricInChart4_collarChart4 H i hz_tgt α β
    dsimp [metricInChart4] at hm
    have hcol_symm : (collarChart4 H i).symm (Φ w) = p := by
      rw [hΦw]; exact (collarChart4 H i).left_inv hp_col
    rw [hcol_symm] at hm
    change pderiv4 b (fun r => Φ r β) w *
        (pderiv4 a (fun r => Φ r α) w *
          g.form p (AtlasChart.field (collarChart4 H i) (basisVec4 α) p)
            (AtlasChart.field (collarChart4 H i) (basisVec4 β) p)) = _
    rw [hm]; ring
  have hpos_time : ∀ w ∈ U_i,
      0 < pderiv4 0 (fun r => Φ r 0) w ∧ 0 < pderiv4 0 (fun r => Φ r 1) w := by
    intro w hw
    obtain ⟨q₀, hw_cp, hev⟩ := hΦ_local_cp w hw
    let cp := pullbackChart4 hc0 B.c B.hc_atlas q₀
    let p := cp.symm w
    have hp_cp : p ∈ cp.source := cp.map_target hw_cp
    have hp_col : p ∈ c_col.source := hev.self_of_nhds.2.2.1
    have hΦw : Φ w = c_col p := hev.self_of_nhds.2.2.2
    have hz_tgt : c_col p ∈ c_col.target := c_col.map_source hp_col
    have hsymm_ι : ι p = B.c.symm w := pullbackChart4_symm_ι hc0 B.c B.hc_atlas q₀ hw_cp
    let X₀ := AtlasChart.field cp (basisVec4 0) p
    have hmf0 := mfderiv_ι_field_pullbackChart4 hc0 B.c B.hc_atlas q₀ hp_cp (basisVec4 0)
    have hX₀_time : g.form p X₀ X₀ < 0 := by
      rw [← hc0.isometry p, hmf0, hsymm_ι,
        cMetricInChart4_form_field4 g_ext B.c hw_cp.1 (basisVec4 0) (basisVec4 0)]
      obtain ⟨ht, hx⟩ := (mem_underGraphBox4_iff B w).mp (underGraphOpen4_subset_box B hw.1)
      have h00 := B.hdt_timelike (w 0) ht (spatialProj4 w) hx
      rw [joinTimeSpatial4_eta_local] at h00
      simpa [Fin.sum_univ_four, basisVec4_apply] using h00
    have hT_X₀ : g.form p (T.field p) X₀ < 0 := by
      rw [← hc0.isometry p, hmf0]
      have hι_src : ι p ∈ B.c.source := by rw [hsymm_ι]; exact B.c.map_target hw_cp.1
      have hc_ι : B.c (ι p) = w := by rw [hsymm_ι]; exact B.c.right_inv hw_cp.1
      refine B.hdt_future p hι_src ?_ ?_ ?_
      · rw [hc_ι]; exact hw.1.1
      · rw [hc_ι]; exact hw.1.2.1
      · rw [hc_ι]; exact hw.1.2.2
    have hT_time : g.form p (T.field p) (T.field p) < 0 := T.timelike p
    have hdu_and_L :
        g.form p (AtlasChart.field c_col (basisVec4 0) p)
          (AtlasChart.field c_col (basisVec4 0) p) = 0 ∧
        g.form p (T.field p) (AtlasChart.field c_col (basisVec4 0) p) < 0 ∧
        g.form p (L_field H i p) (L_field H i p) = 0 ∧
        g.form p (T.field p) (L_field H i p) < 0 := by
      have haux : ∀ (q : M) (hq : q ∈ c_col.source),
          g.form q (AtlasChart.field c_col (basisVec4 0) q)
            (AtlasChart.field c_col (basisVec4 0) q) = 0 ∧
          g.form q (T.field q) (AtlasChart.field c_col (basisVec4 0) q) < 0 ∧
          g.form q (L_field H i q) (L_field H i q) = 0 ∧
          g.form q (T.field q) (L_field H i q) < 0 := by
        intro q hq
        obtain ⟨hu_q, hv_q, hΦ_q⟩ := H.hΦ_right_inv q hq.1
        have hϑ_q : H.ϑ_coord q ∈ (H.e_chart i).source := hq.2
        let uq := H.u_coord q; let vq := H.v_coord q; let ϑq := H.ϑ_coord q
        have hΦ_q' : H.Φ uq vq ϑq = q := hΦ_q
        rw [← hΦ_q']
        have hmet := H.hmetric uq hu_q vq hv_q ϑq
        dsimp at hmet
        rw [collarChart4_field_zero H i hu_q hv_q hϑ_q,
          (frame_eq_statement_at_Φ H i hu_q hv_q hϑ_q).1]
        exact ⟨hmet.2.1, hmet.2.2.2.2.2.2, hmet.1, hmet.2.2.2.2.2.1⟩
      exact haux p hp_col
    have hL_X₀ : g.form p (L_field H i p) X₀ < 0 := by
      rw [g.symmetric]
      exact timelike_causal_same_cone_neg g hT_time hX₀_time hdu_and_L.2.2.1.le hT_X₀ hdu_and_L.2.2.2
    have hdu_X₀ : g.form p (AtlasChart.field c_col (basisVec4 0) p) X₀ < 0 := by
      rw [g.symmetric]
      exact timelike_causal_same_cone_neg g hT_time hX₀_time hdu_and_L.1.le hT_X₀ hdu_and_L.2.1
    obtain ⟨hLb0, hLb1, hLb2, hLb3⟩ := form_L_field_basis H i hp_col
    have hdecomp : X₀ = ∑ α : Fin 4, pderiv4 0 (fun r => Φ r α) w •
        AtlasChart.field c_col (basisVec4 α) p := hpush_basis w q₀ hw hw_cp hev 0
    have hL_val : g.form p (L_field H i p) X₀ =
        -2 * Ω_chart H i (c_col p) * pderiv4 0 (fun r => Φ r 0) w := by
      rw [hdecomp]
      dsimp only [c_col]
      simp only [Fin.sum_univ_four, map_add, map_smul, smul_eq_mul, hLb0, hLb1, hLb2, hLb3]
      ring
    have hm_0 : ∀ α : Fin 4,
        g.form p (AtlasChart.field c_col (basisVec4 0) p)
          (AtlasChart.field c_col (basisVec4 α) p) =
          sphericalDoubleNullMat4 (Ω_chart H i (c_col p))
            (γ_chart H i (c_col p)) (bv_chart H i (c_col p)) 0 α := by
      intro α
      have h1 := metricInChart4_collarChart4 H i hz_tgt 0 α
      dsimp [metricInChart4] at h1
      rwa [c_col.left_inv hp_col] at h1
    have hdu_val : g.form p (AtlasChart.field c_col (basisVec4 0) p) X₀ =
        -2 * Ω_chart H i (c_col p) * pderiv4 0 (fun r => Φ r 1) w := by
      rw [hdecomp]
      simp only [Fin.sum_univ_four, map_add, map_smul, smul_eq_mul, hm_0,
        sphericalDoubleNullMat4_zero_zero, sphericalDoubleNullMat4_zero_one,
        sphericalDoubleNullMat4_zero_two, sphericalDoubleNullMat4_zero_three]
      ring
    have hΩ_pos : 0 < Ω_chart H i (c_col p) := Ω_chart_pos H i hz_tgt
    rw [hL_val] at hL_X₀
    rw [hdu_val] at hdu_X₀
    exact ⟨by nlinarith, by nlinarith⟩
  exact ⟨hU_open, hV_open, himg_eq, fun _ hz => (himg_eq ▸ hz).1, hinj, hleft, hright,
    hΦ_eq_q, hΦ_smooth, hΦ_inv_smooth, hpull_metric, hpos_time⟩

/-! ## Section 3: Strip Regularity Translation & `b_v dv` Screen-Current Fields -/

private lemma pderiv4_zero_eq_deriv_u
    {F : Vec4 → ℝ} {z : Vec4} (hF : DifferentiableAt ℝ F z) :
    pderiv4 0 F z = deriv (fun s_u : ℝ => F (mkCollarVec4 s_u (z 1) (angProj4 z))) (z 0) := by
  let γ_u : ℝ → Vec4 := fun s_u => z + (s_u - z 0) • basisVec4 0
  have hγ_eq : ∀ s_u : ℝ, γ_u s_u = mkCollarVec4 s_u (z 1) (angProj4 z) := by
    intro s_u; ext μ; fin_cases μ <;> simp [γ_u, mkCollarVec4, mkVec4, basisVec4_apply]
  have hγ0 : γ_u (z 0) = z := by simp [γ_u]
  have hγ_hd : HasDerivAt γ_u (basisVec4 0) (z 0) := by
    simpa [γ_u] using (((hasDerivAt_id (z 0)).sub_const (z 0)).smul_const (basisVec4 0)).const_add z
  have hF' : HasFDerivAt F (fderiv ℝ F z) (γ_u (z 0)) := by rw [hγ0]; exact hF.hasFDerivAt
  have hcomp : HasDerivAt (fun s_u => F (γ_u s_u)) (fderiv ℝ F z (basisVec4 0)) (z 0) :=
    hF'.comp_hasDerivAt (z 0) hγ_hd
  simp only [hγ_eq] at hcomp
  exact hcomp.deriv.symm

private lemma abs_pderiv4_ang_le_opNorm_fderiv_y
    {F : Vec4 → ℝ} {z : Vec4} (hF : DifferentiableAt ℝ F z) (C : Fin 2) :
    |pderiv4 (angIdx4 C) F z| ≤
      ‖fderiv ℝ (fun y' : Vec2 => F (mkCollarVec4 (z 0) (z 1) y')) (angProj4 z)‖ := by
  let L_ang : Vec2 →L[ℝ] Vec4 :=
    ContinuousLinearMap.smulRight (EuclideanSpace.proj (0 : Fin 2) : Vec2 →L[ℝ] ℝ) (basisVec4 2) +
    ContinuousLinearMap.smulRight (EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ) (basisVec4 3)
  have hι_eq : (fun y' : Vec2 => mkCollarVec4 (z 0) (z 1) y') =
      fun y' : Vec2 => mkCollarVec4 (z 0) (z 1) 0 + L_ang y' := by
    ext y' μ; fin_cases μ <;> simp [L_ang, mkCollarVec4, mkVec4, basisVec4_apply]
  have hι_at : mkCollarVec4 (z 0) (z 1) 0 + L_ang (angProj4 z) = z := by
    rw [← congrFun hι_eq (angProj4 z), mkCollarVec4_eta]
  have hfd_ι : HasFDerivAt (fun y' : Vec2 => mkCollarVec4 (z 0) (z 1) y') L_ang (angProj4 z) := by
    rw [hι_eq]
    simpa using (L_ang.hasFDerivAt (x := angProj4 z)).const_add (mkCollarVec4 (z 0) (z 1) 0)
  have hF' : HasFDerivAt F (fderiv ℝ F z) (mkCollarVec4 (z 0) (z 1) (angProj4 z)) := by
    rw [mkCollarVec4_eta]; exact hF.hasFDerivAt
  have hcomp := hF'.comp (angProj4 z) hfd_ι
  have hLe : L_ang (EuclideanSpace.single C (1 : ℝ)) = basisVec4 (angIdx4 C) := by
    ext μ; fin_cases C <;> fin_cases μ <;> simp [L_ang, angIdx4, basisVec4_apply]
  have happ : fderiv ℝ (fun y' : Vec2 => F (mkCollarVec4 (z 0) (z 1) y')) (angProj4 z)
      (EuclideanSpace.single C (1 : ℝ)) = pderiv4 (angIdx4 C) F z := by
    change (fderiv ℝ (F ∘ fun y' : Vec2 => mkCollarVec4 (z 0) (z 1) y') (angProj4 z))
      (EuclideanSpace.single C (1 : ℝ)) = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hLe]; rfl
  have hnorm_e : ‖(EuclideanSpace.single C (1 : ℝ) : Vec2)‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  calc |pderiv4 (angIdx4 C) F z|
      = ‖fderiv ℝ (fun y' : Vec2 => F (mkCollarVec4 (z 0) (z 1) y')) (angProj4 z)
          (EuclideanSpace.single C (1 : ℝ))‖ := by rw [happ, Real.norm_eq_abs]
    _ ≤ ‖fderiv ℝ (fun y' : Vec2 => F (mkCollarVec4 (z 0) (z 1) y')) (angProj4 z)‖ *
          ‖(EuclideanSpace.single C (1 : ℝ) : Vec2)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ (fun y' : Vec2 => F (mkCollarVec4 (z 0) (z 1) y')) (angProj4 z)‖ := by
          rw [hnorm_e, mul_one]

/-- Coordinate-level translation of `H.hchart_regularity` onto `Ω_chart`, `γ_chart`, `bv_chart`,
and `χ_chart` on any compact `(u, y)` strip `[u₁', u₂'] × [v₁, 0) × K_ang`. -/
lemma collar_strip_pderiv_bounds4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {v₁ u₁' u₂' : ℝ} {K_ang : Set Vec2}
    (hv₁_lo : -H.δ₀ < v₁) (hv₁_hi : v₁ < 0)
    (hu₁_lo : H.u_min < u₁') (hu_le : u₁' ≤ u₂') (hu₂_hi : u₂' < H.u_f)
    (hK_comp : IsCompact K_ang) (hK_ne : K_ang.Nonempty) (hK_sub : K_ang ⊆ (H.e_chart i).target) :
    ∃ (c_0 c_γ C_H : ℝ) (h_env : ℝ → ℝ),
      0 < c_0 ∧ c_0 ≤ C_H ∧ 0 < c_γ ∧ c_γ ≤ C_H ∧
      ContinuousOn h_env (Set.Ico v₁ 0) ∧
      IntegrableOn h_env (Set.Ico v₁ 0) ∧
      IntegrableOn (fun v => |v| * (h_env v) ^ 2) (Set.Ico v₁ 0) ∧
      (∀ v ∈ Set.Ico v₁ 0, 1 ≤ h_env v) ∧
      ∀ z : Vec4, z 0 ∈ Set.Icc u₁' u₂' → z 1 ∈ Set.Ico v₁ 0 → angProj4 z ∈ K_ang →
        z ∈ (collarChart4 H i).target ∧
        c_0 ≤ Ω_chart H i z ∧ Ω_chart H i z ≤ C_H ∧
        (∀ v : Fin 2 → ℝ,
          c_γ * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ A : Fin 2, ∑ B : Fin 2, γ_chart H i z A B * v A * v B ∧
          ∑ A : Fin 2, ∑ B : Fin 2, γ_chart H i z A B * v A * v B ≤ C_H * (v 0 ^ 2 + v 1 ^ 2)) ∧
        (∀ A : Fin 2,
          |bv_chart H i z A| ≤ C_H ∧
          |pderiv4 0 (fun w => bv_chart H i w A) z| ≤ C_H ∧
          ∀ B : Fin 2, |pderiv4 (angIdx4 B) (fun w => bv_chart H i w A) z| ≤ C_H) ∧
        |pderiv4 0 (Ω_chart H i) z| ≤ C_H ∧
        (∀ A : Fin 2, |pderiv4 (angIdx4 A) (Ω_chart H i) z| ≤ C_H) ∧
        (∀ A B : Fin 2,
          |pderiv4 0 (fun w => γ_chart H i w A B) z| ≤ C_H ∧
          ∀ C : Fin 2, |pderiv4 (angIdx4 C) (fun w => γ_chart H i w A B) z| ≤ C_H) ∧
        (∀ A B : Fin 2,
          |χ_chart H i z A B| ≤ h_env (z 1) ∧
          (∀ C : Fin 2, |pderiv4 (angIdx4 C) (fun w => χ_chart H i w A B) z| ≤ h_env (z 1)) ∧
          |pderiv4 0 (fun w => χ_chart H i w A B) z| ≤
            C_H * (1 + ∑ C : Fin 2, ∑ D : Fin 2, |χ_chart H i z C D|)) := by
  obtain ⟨c_0, c_γ, C_H, h_env, hc0_pos, hcγ_pos, hCH_pos, h_cont, h_l1, h_mom, h_ge1, hreg⟩ :=
    H.hchart_regularity i v₁ u₁' u₂' K_ang hv₁_lo hv₁_hi hu₁_lo hu_le hu₂_hi hK_comp hK_sub
  dsimp only at hreg
  obtain ⟨y₀, hy₀⟩ := hK_ne
  have hsample := hreg v₁ ⟨le_rfl, hv₁_hi⟩ u₁' ⟨le_rfl, hu_le⟩ y₀ hy₀
  have hc0_le : c_0 ≤ C_H := hsample.1.trans hsample.2.1
  have hcγ_le : c_γ ≤ C_H := by
    let e0 : Vec2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hn : ‖e0‖ ^ 2 = 1 := by simp [e0, PiLp.norm_single]
    have hq := hsample.2.2.1 e0
    rw [hn, mul_one, mul_one] at hq
    exact hq.1.trans hq.2
  refine ⟨c_0, c_γ, C_H, h_env, hc0_pos, hc0_le, hcγ_pos, hcγ_le, h_cont, h_l1, h_mom, h_ge1, ?_⟩
  intro z hu hv hy
  have hz_t : z ∈ (collarChart4 H i).target :=
    ⟨⟨lt_of_lt_of_le hu₁_lo hu.1, lt_of_le_of_lt hu.2 hu₂_hi⟩,
      ⟨lt_of_lt_of_le hv₁_lo hv.1, hv.2⟩, hK_sub hy⟩
  obtain ⟨hΩ_lo, hΩ_hi, hγ_q, hbv_n, hdbv_u, hdbv_y, hdΩ_u, hdΩ_y, hrest⟩ :=
    hreg (z 1) hv (z 0) hu (angProj4 z) hy
  have hγ_quad : ∀ v : Fin 2 → ℝ,
      c_γ * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ A : Fin 2, ∑ B : Fin 2, γ_chart H i z A B * v A * v B ∧
      ∑ A : Fin 2, ∑ B : Fin 2, γ_chart H i z A B * v A * v B ≤ C_H * (v 0 ^ 2 + v 1 ^ 2) := by
    intro v
    let w : Vec2 := WithLp.toLp 2 v
    have hn : ‖w‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [w]
    have hq := hγ_q w
    rw [hn] at hq
    exact hq
  have hbv_all : ∀ A : Fin 2,
      |bv_chart H i z A| ≤ C_H ∧
      |pderiv4 0 (fun w => bv_chart H i w A) z| ≤ C_H ∧
      ∀ B : Fin 2, |pderiv4 (angIdx4 B) (fun w => bv_chart H i w A) z| ≤ C_H := by
    intro A
    have h1 : |bv_chart H i z A| ≤ C_H := by
      rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (bv_chart H i z) A).trans hbv_n
    have hd_at : DifferentiableAt ℝ (fun w => bv_chart H i w A) z :=
      (contDiffAt_bv_chart_coord H i A hz_t).differentiableAt (by simp)
    have h2 : |pderiv4 0 (fun w => bv_chart H i w A) z| ≤ C_H := by
      rw [pderiv4_zero_eq_deriv_u hd_at]
      let bv_u : ℝ → Vec2 := fun s_u => bv_chart H i (mkCollarVec4 s_u (z 1) (angProj4 z))
      have hbv_u_cd : ∀ C : Fin 2, ContDiffAt ℝ (⊤ : ℕ∞) (fun s_u => bv_u s_u C) (z 0) := by
        intro C
        have hmk : ContDiff ℝ (⊤ : ℕ∞) (fun s_u : ℝ => mkCollarVec4 s_u (z 1) (angProj4 z)) :=
          contDiff_mkCollarVec4.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
        exact (contDiffAt_bv_chart_coord H i C (by simpa [mkCollarVec4_eta] using hz_t)).comp
          (z 0) hmk.contDiffAt
      let e2_0 : Vec2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
      let e2_1 : Vec2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
      have hbv_decomp : bv_u = fun s_u => bv_u s_u 0 • e2_0 + bv_u s_u 1 • e2_1 := by
        ext s_u C; fin_cases C <;> simp [e2_0, e2_1]
      have hbv_vec_hd : HasDerivAt bv_u
          (deriv (fun s_u => bv_u s_u 0) (z 0) • e2_0 +
            deriv (fun s_u => bv_u s_u 1) (z 0) • e2_1) (z 0) := by
        conv => arg 1; rw [hbv_decomp]
        exact (((hbv_u_cd 0).differentiableAt (by simp)).hasDerivAt.smul_const e2_0).add
          (((hbv_u_cd 1).differentiableAt (by simp)).hasDerivAt.smul_const e2_1)
      have hd_coord : deriv bv_u (z 0) A = deriv (fun s_u => bv_u s_u A) (z 0) := by
        rw [hbv_vec_hd.deriv]
        fin_cases A <;> simp [e2_0, e2_1]
      have hle_A : |deriv (fun s_u => bv_u s_u A) (z 0)| ≤ ‖deriv bv_u (z 0)‖ := by
        rw [← hd_coord, ← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (deriv bv_u (z 0)) A
      have hbv_eq : bv_u = fun s_u =>
          mfderiv I₂ I₂ (H.e_chart i) ((H.e_chart i).symm (angProj4 z))
            (H.b_v s_u (z 1) ((H.e_chart i).symm (angProj4 z))) := by
        ext s_u C
        dsimp only [bv_u, bv_chart]
        rw [mkCollarVec4_zero, mkCollarVec4_one, angProj4_mkCollarVec4]
      rw [hbv_eq] at hle_A
      exact hle_A.trans hdbv_u
    have h3 : ∀ B : Fin 2, |pderiv4 (angIdx4 B) (fun w => bv_chart H i w A) z| ≤ C_H := by
      intro B
      refine (abs_pderiv4_ang_le_opNorm_fderiv_y hd_at B).trans ?_
      let bv_y : Vec2 → Vec2 := fun y' => bv_chart H i (mkCollarVec4 (z 0) (z 1) y')
      let e2_0 : Vec2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
      let e2_1 : Vec2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
      have hbv_y_decomp : bv_y = fun y' => bv_y y' 0 • e2_0 + bv_y y' 1 • e2_1 := by
        ext y' C; fin_cases C <;> simp [e2_0, e2_1]
      have hbv_y_c : ∀ C : Fin 2, DifferentiableAt ℝ (fun y' => bv_y y' C) (angProj4 z) := by
        intro C
        have hmk : ContDiff ℝ (⊤ : ℕ∞) (fun y' : Vec2 => mkCollarVec4 (z 0) (z 1) y') :=
          contDiff_mkCollarVec4.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
        exact ((contDiffAt_bv_chart_coord H i C (by simpa [mkCollarVec4_eta] using hz_t)).comp
          (angProj4 z) hmk.contDiffAt).differentiableAt (by simp)
      have hbv_y_diff : DifferentiableAt ℝ bv_y (angProj4 z) := by
        rw [hbv_y_decomp]
        exact ((hbv_y_c 0).smul_const e2_0).add ((hbv_y_c 1).smul_const e2_1)
      have hproj_fd := ((EuclideanSpace.proj A : Vec2 →L[ℝ] ℝ).hasFDerivAt.comp
        (angProj4 z) hbv_y_diff.hasFDerivAt).fderiv
      change ‖fderiv ℝ ((EuclideanSpace.proj A : Vec2 →L[ℝ] ℝ) ∘ bv_y) (angProj4 z)‖ ≤ C_H
      rw [hproj_fd]
      have hproj_norm : ‖(EuclideanSpace.proj A : Vec2 →L[ℝ] ℝ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
          simpa [one_mul] using PiLp.norm_apply_le v A
      have hbv_y_eq : bv_y = fun y' =>
          mfderiv I₂ I₂ (H.e_chart i) ((H.e_chart i).symm y')
            (H.b_v (z 0) (z 1) ((H.e_chart i).symm y')) := by
        ext y' C
        dsimp only [bv_y, bv_chart]
        rw [mkCollarVec4_zero, mkCollarVec4_one, angProj4_mkCollarVec4]
      calc ‖(EuclideanSpace.proj A : Vec2 →L[ℝ] ℝ).comp (fderiv ℝ bv_y (angProj4 z))‖
          ≤ ‖(EuclideanSpace.proj A : Vec2 →L[ℝ] ℝ)‖ * ‖fderiv ℝ bv_y (angProj4 z)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * ‖fderiv ℝ bv_y (angProj4 z)‖ :=
            mul_le_mul_of_nonneg_right hproj_norm (norm_nonneg _)
        _ = ‖fderiv ℝ bv_y (angProj4 z)‖ := one_mul _
        _ ≤ C_H := by rw [hbv_y_eq]; exact hdbv_y
    exact ⟨h1, h2, h3⟩
  have hdΩ_at : DifferentiableAt ℝ (Ω_chart H i) z :=
    (contDiffAt_Ω_chart H i hz_t).differentiableAt (by simp)
  have hdΩ_0 : |pderiv4 0 (Ω_chart H i) z| ≤ C_H := by
    rw [pderiv4_zero_eq_deriv_u hdΩ_at]
    have heq_fn : (fun s_u => Ω_chart H i (mkCollarVec4 s_u (z 1) (angProj4 z))) =
        fun s_u => H.Ω_sq s_u (z 1) ((H.e_chart i).symm (angProj4 z)) := by
      ext s_u; dsimp only [Ω_chart]; rw [mkCollarVec4_zero, mkCollarVec4_one, angProj4_mkCollarVec4]
    rw [heq_fn]; exact hdΩ_u
  have hdΩ_ang : ∀ A : Fin 2, |pderiv4 (angIdx4 A) (Ω_chart H i) z| ≤ C_H := by
    intro A
    refine (abs_pderiv4_ang_le_opNorm_fderiv_y hdΩ_at A).trans ?_
    have heq_fn : (fun y' => Ω_chart H i (mkCollarVec4 (z 0) (z 1) y')) =
        fun y' => H.Ω_sq (z 0) (z 1) ((H.e_chart i).symm y') := by
      ext y'; dsimp only [Ω_chart]; rw [mkCollarVec4_zero, mkCollarVec4_one, angProj4_mkCollarVec4]
    rw [heq_fn]; exact hdΩ_y
  have hdγ_all : ∀ A B : Fin 2,
      |pderiv4 0 (fun w => γ_chart H i w A B) z| ≤ C_H ∧
      ∀ C : Fin 2, |pderiv4 (angIdx4 C) (fun w => γ_chart H i w A B) z| ≤ C_H := by
    intro A B
    have hd_at : DifferentiableAt ℝ (fun w => γ_chart H i w A B) z :=
      (contDiffAt_γ_chart H i A B hz_t).differentiableAt (by simp)
    refine ⟨?_, fun C => ?_⟩
    · rw [pderiv4_zero_eq_deriv_u hd_at]
      have heq_fn : (fun s_u => γ_chart H i (mkCollarVec4 s_u (z 1) (angProj4 z)) A B) =
          fun s_u => H.γ_screen s_u (z 1) ((H.e_chart i).symm (angProj4 z))
            (mfderiv I₂ I₂ (H.e_chart i).symm (angProj4 z) (EuclideanSpace.single A (1 : ℝ)))
            (mfderiv I₂ I₂ (H.e_chart i).symm (angProj4 z) (EuclideanSpace.single B (1 : ℝ))) := by
        ext s_u; dsimp only [γ_chart]; rw [mkCollarVec4_zero, mkCollarVec4_one, angProj4_mkCollarVec4]
      rw [heq_fn]; exact (hrest A B).1
    · refine (abs_pderiv4_ang_le_opNorm_fderiv_y hd_at C).trans ?_
      have heq_fn : (fun y' => γ_chart H i (mkCollarVec4 (z 0) (z 1) y') A B) =
          fun y' => H.γ_screen (z 0) (z 1) ((H.e_chart i).symm y')
            (mfderiv I₂ I₂ (H.e_chart i).symm y' (EuclideanSpace.single A (1 : ℝ)))
            (mfderiv I₂ I₂ (H.e_chart i).symm y' (EuclideanSpace.single B (1 : ℝ))) := by
        ext y'; dsimp only [γ_chart]; rw [mkCollarVec4_zero, mkCollarVec4_one, angProj4_mkCollarVec4]
      rw [heq_fn]; exact (hrest A B).2.1
  have hχ_eq_at : ∀ u' ∈ Set.Ioo H.u_min H.u_f, ∀ v' ∈ Set.Ioo (-H.δ₀) 0,
      ∀ y' ∈ (H.e_chart i).target, ∀ C D : Fin 2,
      χ_chart H i (mkCollarVec4 u' v' y') C D =
        H.χ_incoming u' v' ((H.e_chart i).symm y')
          (mfderiv I₂ I₂ (H.e_chart i).symm y' (EuclideanSpace.single C (1 : ℝ)))
          (mfderiv I₂ I₂ (H.e_chart i).symm y' (EuclideanSpace.single D (1 : ℝ))) := by
    intro u' hu' v' hv' y' hy' C D
    have hzt' : mkCollarVec4 u' v' y' ∈ (collarChart4 H i).target :=
      ⟨hu', hv', by simpa using hy'⟩
    have h := χ_chart_eq_χ_incoming H i hzt' C D
    dsimp only at h
    rw [mkCollarVec4_zero, mkCollarVec4_one, angProj4_mkCollarVec4] at h
    exact h
  have hχ_all : ∀ A B : Fin 2,
      |χ_chart H i z A B| ≤ h_env (z 1) ∧
      (∀ C : Fin 2, |pderiv4 (angIdx4 C) (fun w => χ_chart H i w A B) z| ≤ h_env (z 1)) ∧
      |pderiv4 0 (fun w => χ_chart H i w A B) z| ≤
        C_H * (1 + ∑ C : Fin 2, ∑ D : Fin 2, |χ_chart H i z C D|) := by
    intro A B
    have hd_at : DifferentiableAt ℝ (fun w => χ_chart H i w A B) z :=
      (contDiffAt_χ_chart H i hz_t A B).differentiableAt (by simp)
    obtain ⟨_, _, hχ_b, hdχ_y, hdχ_u⟩ := hrest A B
    have hχ_z : ∀ C D : Fin 2,
        χ_chart H i z C D =
          H.χ_incoming (z 0) (z 1) ((H.e_chart i).symm (angProj4 z))
            (mfderiv I₂ I₂ (H.e_chart i).symm (angProj4 z) (EuclideanSpace.single C (1 : ℝ)))
            (mfderiv I₂ I₂ (H.e_chart i).symm (angProj4 z) (EuclideanSpace.single D (1 : ℝ))) :=
      fun C D => χ_chart_eq_χ_incoming H i hz_t C D
    refine ⟨?_, fun C => ?_, ?_⟩
    · rw [hχ_z A B]; exact hχ_b
    · refine (abs_pderiv4_ang_le_opNorm_fderiv_y hd_at C).trans ?_
      have hev_y : (fun y' : Vec2 => χ_chart H i (mkCollarVec4 (z 0) (z 1) y') A B) =ᶠ[𝓝 (angProj4 z)]
          fun y' : Vec2 => H.χ_incoming (z 0) (z 1) ((H.e_chart i).symm y')
            (mfderiv I₂ I₂ (H.e_chart i).symm y' (EuclideanSpace.single A (1 : ℝ)))
            (mfderiv I₂ I₂ (H.e_chart i).symm y' (EuclideanSpace.single B (1 : ℝ))) := by
        filter_upwards [(H.e_chart i).open_target.mem_nhds hz_t.2.2] with y' hy'
        exact hχ_eq_at (z 0) hz_t.1 (z 1) hz_t.2.1 y' hy' A B
      rw [hev_y.fderiv_eq]
      exact hdχ_y
    · rw [pderiv4_zero_eq_deriv_u hd_at]
      have hev_u : (fun s_u : ℝ => χ_chart H i (mkCollarVec4 s_u (z 1) (angProj4 z)) A B) =ᶠ[𝓝 (z 0)]
          fun s_u : ℝ => H.χ_incoming s_u (z 1) ((H.e_chart i).symm (angProj4 z))
            (mfderiv I₂ I₂ (H.e_chart i).symm (angProj4 z) (EuclideanSpace.single A (1 : ℝ)))
            (mfderiv I₂ I₂ (H.e_chart i).symm (angProj4 z) (EuclideanSpace.single B (1 : ℝ))) := by
        filter_upwards [isOpen_Ioo.mem_nhds hz_t.1] with s_u hs_u
        exact hχ_eq_at s_u hs_u (z 1) hz_t.2.1 (angProj4 z) hz_t.2.2 A B
      rw [hev_u.deriv_eq]
      have hsum_eq : (∑ C : Fin 2, ∑ D : Fin 2, |χ_chart H i z C D|) =
          ∑ C : Fin 2, ∑ D : Fin 2,
            |H.χ_incoming (z 0) (z 1) ((H.e_chart i).symm (angProj4 z))
              (mfderiv I₂ I₂ (H.e_chart i).symm (angProj4 z) (EuclideanSpace.single C (1 : ℝ)))
              (mfderiv I₂ I₂ (H.e_chart i).symm (angProj4 z) (EuclideanSpace.single D (1 : ℝ)))| := by
        refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => by rw [hχ_z C D]
      rw [hsum_eq]
      exact hdχ_u
  exact ⟨hz_t, hΩ_lo, hΩ_hi, hγ_quad, hbv_all, hdΩ_0, hdΩ_ang, hdγ_all, hχ_all⟩

/-! ## Section 4: `b_v dv` Screen-Current Definitions, Observer/Jacobian Bounds & Koszul Identities -/

/-- Directional derivative `∑ α, X α * pderiv4 α f z` matching `SCC.dirDeriv4`. -/
def sphDirDeriv4 (X : Fin 4 → ℝ) (f : Vec4 → ℝ) (z : Vec4) : ℝ :=
  ∑ α : Fin 4, X α * pderiv4 α f z

lemma sphDirDeriv4_eq_scc (X : Fin 4 → ℝ) (f : Vec4 → ℝ) (z : Vec4) :
    sphDirDeriv4 X f z = TruthMines.StrongCosmicCensorship.dirDeriv4 X f z := by
  unfold sphDirDeriv4 TruthMines.StrongCosmicCensorship.dirDeriv4
  refine Finset.sum_congr rfl fun α _ => by rw [pderiv4_eq_bhu]

/-- Pullback observer velocity `v_vel(z)^α = (∂_0 Φ^α)(Φ_inv z)` in `(u, v, y⁰, y¹)` coordinates. -/
def sphVel4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    (z : Vec4) (α : Fin 4) : ℝ :=
  pderiv4 0 (fun r => collarTransitionPhi4 B H i r α) (collarTransitionPhiInv4 B H i z)

/-- Transverse null-lapse scalar `b_T(z) = 2 Ω_sq(z) v_vel^1(z)`. -/
def sphLapseBT4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) (z : Vec4) : ℝ :=
  2 * Ω_chart H i z * sphVel4 B H i z 1

/-- Shift-compensated angular velocity `tilde_v^A(z) = v_vel^{2+A}(z) - b_v^A(z) v_vel^1(z)`. -/
def sphTildeVel4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    (z : Vec4) (A : Fin 2) : ℝ :=
  sphVel4 B H i z (angIdx4 A) - bv_chart H i z A * sphVel4 B H i z 1

/-- Lowered screen velocity `w_cov_A(z) = ∑_B γ_{AB}(z) tilde_v^B(z)`. -/
def sphCovW4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    (z : Vec4) (A : Fin 2) : ℝ :=
  ∑ D : Fin 2, γ_chart H i z A D * sphTildeVel4 B H i z D

/-- Normalized screen boost covector `Z_A(z) = w_cov_A(z) / b_T(z)`. -/
def sphBoostZ4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    (z : Vec4) (A : Fin 2) : ℝ :=
  sphCovW4 B H i z A / sphLapseBT4 B H i z

/-- Quadratic screen boost energy `q(z) = ∑_{A,B} γ^{AB}(z) Z_A(z) Z_B(z)`. -/
def sphBoostQ4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) (z : Vec4) : ℝ :=
  ∑ C : Fin 2, ∑ D : Fin 2,
    TruthMines.StrongCosmicCensorship.mat2Inv (γ_mat2 H i z) C D *
      sphBoostZ4 B H i z C * sphBoostZ4 B H i z D

/-- Observer-orthogonal `v`-tangential screen lift `S̃_A(z) = ∂_{y^A} + Z_A(z) ∂_u`. -/
def sphScreenLift4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    (z : Vec4) (A : Fin 2) : Fin 4 → ℝ :=
  ![sphBoostZ4 B H i z A, 0, if A = 0 then 1 else 0, if A = 1 then 1 else 0]

/-- Half incoming second fundamental form matrix `C_{AB}(z) = ½ χ_chart H i z A B`. -/
def sphShearC4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) (z : Vec4) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun A B => (1 / 2 : ℝ) * χ_chart H i z A B)

/-- Normalized screen endomorphism `Q_0(z)^A_C = -(∑_B γ^{AB} C_{BC}) / √(1 + ‖C‖_γ²)`. -/
def sphEndoQ04
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    (z : Vec4) (A C : Fin 2) : ℝ :=
  -(∑ B : Fin 2,
      TruthMines.StrongCosmicCensorship.mat2Inv (γ_mat2 H i z) A B *
        sphShearC4 H i z B C) /
    Real.sqrt (1 + TruthMines.StrongCosmicCensorship.mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z))

/-- Normalized screen boost vector `R^C(z) = (∑_D γ^{CD} Z_D) / √(1 + q(z))`. -/
def sphBoostR4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    (z : Vec4) (C : Fin 2) : ℝ :=
  (∑ D : Fin 2,
      TruthMines.StrongCosmicCensorship.mat2Inv (γ_mat2 H i z) C D *
        sphBoostZ4 B H i z D) /
    Real.sqrt (1 + sphBoostQ4 B H i z)

/-- Screen current angular coefficients `ξ^A(z) = ∑_C Q_0(z)^A_C R^C(z)`. -/
def sphCoeffXi4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    (z : Vec4) (A : Fin 2) : ℝ :=
  ∑ C : Fin 2, sphEndoQ04 H i z A C * sphBoostR4 B H i z C

/-- `v`-tangential 4D screen current `U^α(z) = ∑_A ξ^A(z) S̃_A^α(z)` (`U^1 = 0`). -/
def sphCurrentU4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    (z : Vec4) (α : Fin 4) : ℝ :=
  ∑ A : Fin 2, sphCoeffXi4 B H i z A * sphScreenLift4 B H i z A α

lemma sphCurrentU4_one_eq_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) (z : Vec4) :
    sphCurrentU4 B H i z 1 = 0 := by
  simp [sphCurrentU4, sphScreenLift4]

/-- Double-null volume density `ρ_DN(z) = 2 Ω_sq(z) √(det γ(z))`. -/
def sphDensity4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) (z : Vec4) : ℝ :=
  2 * Ω_chart H i z * Real.sqrt (γ_mat2 H i z).det

/-- Box-localized smooth screen-current weight
`W(z) = χ_{u,y}(z) * χ_ug(Φ_inv z) * χ_{b_T}(b_T(z)) * ρ_DN(z)`. -/
def sphBoxedWeightW4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    (χ_ug : Vec4 → ℝ) (u_0 : ℝ) (θ_0 : ℝ × ℝ) (δ_u δ_y b_min b_max : ℝ) (z : Vec4) : ℝ :=
  TruthMines.StrongCosmicCensorship.dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_y z *
    χ_ug (collarTransitionPhiInv4 B H i z) *
    TruthMines.StrongCosmicCensorship.boostWindowCutoff4 b_min b_max (sphLapseBT4 B H i z) *
    sphDensity4 H i z

set_option maxHeartbeats 1600000 in
/-- Uniform observer inverse-Jacobian norm bounds and two-sided Jacobian determinant bounds on any
compact `(u, y)` strip inside `collarUnderGraphOpen4 B H i`. -/
lemma sph_observer_and_jacobian_bounds4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {c_0 c_γ C_H : ℝ}
    (hc0_pos : 0 < c_0) (hc0_le : c_0 ≤ C_H) (hcγ_pos : 0 < c_γ) (hcγ_le : c_γ ≤ C_H) :
    ∃ (c_g00 C_g00 c_jac C_jac C_obs : ℝ),
      0 < c_g00 ∧ c_g00 ≤ C_g00 ∧ 0 < c_jac ∧ c_jac ≤ C_jac ∧ 0 < C_obs ∧
      ∀ w ∈ collarUnderGraphOpen4 B H i,
        let z := collarTransitionPhi4 B H i w
        c_0 ≤ Ω_chart H i z → Ω_chart H i z ≤ C_H →
        (∀ v : Fin 2 → ℝ,
          c_γ * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ A : Fin 2, ∑ B : Fin 2, γ_chart H i z A B * v A * v B ∧
          ∑ A : Fin 2, ∑ B : Fin 2, γ_chart H i z A B * v A * v B ≤ C_H * (v 0 ^ 2 + v 1 ^ 2)) →
        0 < sphLapseBT4 B H i z ∧
        0 ≤ sphBoostQ4 B H i z ∧
        c_g00 ≤ 2 * sphLapseBT4 B H i z * sphVel4 B H i z 0 -
          (sphLapseBT4 B H i z) ^ 2 * sphBoostQ4 B H i z ∧
        2 * sphLapseBT4 B H i z * sphVel4 B H i z 0 -
          (sphLapseBT4 B H i z) ^ 2 * sphBoostQ4 B H i z ≤ C_g00 ∧
        (sphTildeVel4 B H i z 0) ^ 2 + (sphTildeVel4 B H i z 1) ^ 2 ≤
          c_γ⁻¹ * (sphLapseBT4 B H i z) ^ 2 * sphBoostQ4 B H i z ∧
        (sphTildeVel4 B H i z 0) ^ 2 + (sphTildeVel4 B H i z 1) ^ 2 ≤
          2 * c_γ⁻¹ * sphLapseBT4 B H i z * sphVel4 B H i z 0 ∧
        c_jac ≤ |(fderiv ℝ (collarTransitionPhi4 B H i) w).det| ∧
        |(fderiv ℝ (collarTransitionPhi4 B H i) w).det| ≤ C_jac ∧
        (∑ ν : Fin 4, |pderiv4 0 (fun z' => collarTransitionPhiInv4 B H i z' ν) z|) ≤
          C_obs * sphLapseBT4 B H i z ∧
        (∑ ν : Fin 4, |∑ β : Fin 4,
            pderiv4 β (fun z' => collarTransitionPhiInv4 B H i z' ν) z *
              (![(0 : ℝ), (2 * Ω_chart H i z)⁻¹,
                (2 * Ω_chart H i z)⁻¹ * bv_chart H i z 0,
                (2 * Ω_chart H i z)⁻¹ * bv_chart H i z 1] β)|) ≤
          C_obs * sphVel4 B H i z 0 ∧
        (∀ A : Fin 2,
          (∑ ν : Fin 4, |∑ β : Fin 4,
              pderiv4 β (fun z' => collarTransitionPhiInv4 B H i z' ν) z *
                sphScreenLift4 B H i z A β|) ≤ C_obs) := by
  obtain ⟨_, c_g00, C_g00, c_gdet, c_obs, hc_g00_pos, hcC_g00, hc_gdet_pos, hc_obs_pos, hbox_obs⟩ :=
    underGraph_metric_smooth_and_coercive hc0 B
  obtain ⟨hU_open, hV_open, _, _, _, hleft, _, _, hΦ_smooth, hΦ_inv_smooth, hpull, hpos_time⟩ :=
    collarTransitionPhi4_properties hc0 B H i
  -- Upper determinant bound on compact underGraphBox4 B
  have hK_comp := isCompact_underGraphBox4 B
  have hK_sub := underGraphBox4_subset_target B
  have h0_mem : (0 : Vec4) ∈ underGraphBox4 B := by
    rw [mem_underGraphBox4_iff]
    refine ⟨⟨by simp [B.hε₀_pos.le], by simp [B.hε₀_pos.le]⟩, ?_⟩
    have h0s : spatialProj4 (0 : Vec4) = 0 := by ext j; simp [spatialProj4]
    rw [h0s]; exact Metric.mem_closedBall_self B.hr_pos.le
  have hdet_cont : ContinuousOn
      (fun w => |(Matrix.of (cMetricInChart4 g_ext B.c w)).det|) (underGraphBox4 B) := by
    have hmat : ContinuousOn (fun w => Matrix.of (cMetricInChart4 g_ext B.c w)) (underGraphBox4 B) :=
      continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b =>
        (C0ExtensionChart.chartComponents_continuousOn g_ext B.c B.hc_atlas basisVec4 a b).mono hK_sub
    exact (Continuous.matrix_det continuous_id).comp_continuousOn hmat |>.abs
  obtain ⟨w_maxd, hw_maxd, hmax_det⟩ := hK_comp.exists_isMaxOn ⟨0, h0_mem⟩ hdet_cont
  let C_gdet : ℝ := |(Matrix.of (cMetricInChart4 g_ext B.c w_maxd)).det|
  have hcC_gdet : c_gdet ≤ C_gdet := (hbox_obs w_maxd hw_maxd).2.2.1
  have hCH_pos : 0 < C_H := lt_of_lt_of_le hc0_pos hc0_le
  let c_jac : ℝ := Real.sqrt (c_gdet / (16 * C_H ^ 4))
  let C_jac : ℝ := Real.sqrt (C_gdet / (4 * c_0 ^ 2 * c_γ ^ 2))
  have hc_jac_pos : 0 < c_jac :=
    Real.sqrt_pos.mpr (div_pos hc_gdet_pos (by positivity))
  have hcC_jac : c_jac ≤ C_jac := by
    refine Real.sqrt_le_sqrt ?_
    have h1 : 4 * c_0 ^ 2 * c_γ ^ 2 ≤ 16 * C_H ^ 4 := by
      have h02 : c_0 ^ 2 ≤ C_H ^ 2 := sq_le_sq' (by linarith) hc0_le
      have hγ2 : c_γ ^ 2 ≤ C_H ^ 2 := sq_le_sq' (by linarith) hcγ_le
      nlinarith [sq_nonneg c_0, sq_nonneg C_H]
    exact div_le_div₀ (lt_of_lt_of_le hc_gdet_pos hcC_gdet).le hcC_gdet
      (by positivity) h1
  let C_obs : ℝ := 4 * Real.sqrt (2 / (c_obs * c_g00)) + 4 * Real.sqrt (2 * C_H / c_obs) + 1
  have hC_obs_pos : 0 < C_obs := by positivity
  refine ⟨c_g00, C_g00, c_jac, C_jac, C_obs, hc_g00_pos, hcC_g00, hc_jac_pos, hcC_jac, hC_obs_pos, ?_⟩
  intro w hw z hΩ_lo hΩ_hi hγ_b
  let Φ := collarTransitionPhi4 B H i
  let Φ_inv := collarTransitionPhiInv4 B H i
  have hw_box : w ∈ underGraphBox4 B := underGraphOpen4_subset_box B hw.1
  obtain ⟨hg00_lo, hg00_hi, hdet_lo_w, hQ_obs⟩ := hbox_obs w hw_box
  have hdet_hi_w : |(Matrix.of (cMetricInChart4 g_ext B.c w)).det| ≤ C_gdet := hmax_det hw_box
  have hγ_sym : (γ_mat2 H i z).IsSymm := by
    ext A D; simp [γ_mat2, Matrix.transpose_apply, γ_chart_symm H i z D A]
  obtain ⟨_, _, hγ_entry_b, hγ_det_lo, hγ_det_hi, hγi_sym, _, hγi_mul_γ, _, hγi_quad⟩ :=
    TruthMines.StrongCosmicCensorship.mat2Inv_properties hγ_sym hcγ_pos hcγ_le hγ_b
  have hvel_eq : ∀ α : Fin 4, sphVel4 B H i z α = pderiv4 0 (fun r => Φ r α) w := by
    intro α; dsimp [sphVel4, z, Φ, Φ_inv]; rw [hleft w hw]
  obtain ⟨hv0_pos_w, hv1_pos_w⟩ := hpos_time w hw
  have hv0_pos : 0 < sphVel4 B H i z 0 := by rw [hvel_eq 0]; exact hv0_pos_w
  have hv1_pos : 0 < sphVel4 B H i z 1 := by rw [hvel_eq 1]; exact hv1_pos_w
  have hΩ_pos : 0 < Ω_chart H i z := lt_of_lt_of_le hc0_pos hΩ_lo
  have hbT_pos : 0 < sphLapseBT4 B H i z := by
    unfold sphLapseBT4; positivity
  -- Relate q(z), w_cov(z), tilde_v(z), and g_ext(e_0, e_0)
  have hZ_quad := hγi_quad (sphBoostZ4 B H i z)
  have hq_nn : 0 ≤ sphBoostQ4 B H i z :=
    le_trans
      (mul_nonneg (div_nonneg hcγ_pos.le (by positivity)) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      hZ_quad.2.2.1
  have hw_quad := hγi_quad (sphCovW4 B H i z)
  -- u_w A = ∑ D, γi A D * w_cov D = tilde_v A!
  have hu_w_eq : ∀ A : Fin 2,
      (∑ D : Fin 2, TruthMines.StrongCosmicCensorship.mat2Inv (γ_mat2 H i z) A D *
        sphCovW4 B H i z D) = sphTildeVel4 B H i z A := by
    intro A
    have h00 := congrFun (congrArg (fun M => M A) hγi_mul_γ) 0
    have h01 := congrFun (congrArg (fun M => M A) hγi_mul_γ) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, γ_mat2, Matrix.of_apply] at h00 h01
    unfold sphCovW4
    simp only [Fin.sum_univ_two, γ_mat2]
    fin_cases A
    · dsimp only at h00 h01
      simp only [Fin.zero_eta, Fin.isValue] at h00 h01 ⊢
      have e0 : TruthMines.StrongCosmicCensorship.mat2Inv (Matrix.of (γ_chart H i z)) 0 0 *
          γ_chart H i z 0 0 +
          TruthMines.StrongCosmicCensorship.mat2Inv (Matrix.of (γ_chart H i z)) 0 1 *
          γ_chart H i z 1 0 = 1 := by simpa [Matrix.one_apply] using h00
      have e1 : TruthMines.StrongCosmicCensorship.mat2Inv (Matrix.of (γ_chart H i z)) 0 0 *
          γ_chart H i z 0 1 +
          TruthMines.StrongCosmicCensorship.mat2Inv (Matrix.of (γ_chart H i z)) 0 1 *
          γ_chart H i z 1 1 = 0 := by simpa [Matrix.one_apply] using h01
      linear_combination (sphTildeVel4 B H i z 0) * e0 + (sphTildeVel4 B H i z 1) * e1
    · dsimp only at h00 h01
      simp only [Fin.mk_one, Fin.isValue] at h00 h01 ⊢
      have e0 : TruthMines.StrongCosmicCensorship.mat2Inv (Matrix.of (γ_chart H i z)) 1 0 *
          γ_chart H i z 0 0 +
          TruthMines.StrongCosmicCensorship.mat2Inv (Matrix.of (γ_chart H i z)) 1 1 *
          γ_chart H i z 1 0 = 0 := by simpa [Matrix.one_apply] using h00
      have e1 : TruthMines.StrongCosmicCensorship.mat2Inv (Matrix.of (γ_chart H i z)) 1 0 *
          γ_chart H i z 0 1 +
          TruthMines.StrongCosmicCensorship.mat2Inv (Matrix.of (γ_chart H i z)) 1 1 *
          γ_chart H i z 1 1 = 1 := by simpa [Matrix.one_apply] using h01
      linear_combination (sphTildeVel4 B H i z 0) * e0 + (sphTildeVel4 B H i z 1) * e1
  have hbt_sq_q : (sphLapseBT4 B H i z) ^ 2 * sphBoostQ4 B H i z =
      ∑ A : Fin 2, ∑ D : Fin 2, γ_chart H i z A D *
        sphTildeVel4 B H i z A * sphTildeVel4 B H i z D := by
    have h1 : (sphLapseBT4 B H i z) ^ 2 * sphBoostQ4 B H i z =
        ∑ A : Fin 2, ∑ D : Fin 2,
          TruthMines.StrongCosmicCensorship.mat2Inv (γ_mat2 H i z) A D *
            sphCovW4 B H i z A * sphCovW4 B H i z D := by
      unfold sphBoostQ4 sphBoostZ4
      simp only [Fin.sum_univ_two]
      field_simp [hbT_pos.ne']
    rw [h1, hw_quad.2.1]
    simp_rw [hu_w_eq]
    rfl
  have hg00_pull : -cMetricInChart4 g_ext B.c w 0 0 =
      2 * sphLapseBT4 B H i z * sphVel4 B H i z 0 -
        (sphLapseBT4 B H i z) ^ 2 * sphBoostQ4 B H i z := by
    have hvel_eq' : ∀ α : Fin 4,
        pderiv4 0 (fun r => (collarTransitionPhi4 B H i r) α) w = sphVel4 B H i z α :=
      fun α => (hvel_eq α).symm
    rw [hpull w hw 0 0, hbt_sq_q]
    simp_rw [hvel_eq']
    dsimp only [z, Φ] at *
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      sphLapseBT4, sphTildeVel4, angIdx4, sphericalDoubleNullMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have htv_le_q : (sphTildeVel4 B H i z 0) ^ 2 + (sphTildeVel4 B H i z 1) ^ 2 ≤
      c_γ⁻¹ * (sphLapseBT4 B H i z) ^ 2 * sphBoostQ4 B H i z := by
    have hlow := (hγ_b (sphTildeVel4 B H i z)).1
    rw [← hbt_sq_q] at hlow
    have hmul := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hcγ_pos.le)
    rwa [inv_mul_cancel_left₀ hcγ_pos.ne', ← mul_assoc] at hmul
  have htv_le_v0 : (sphTildeVel4 B H i z 0) ^ 2 + (sphTildeVel4 B H i z 1) ^ 2 ≤
      2 * c_γ⁻¹ * sphLapseBT4 B H i z * sphVel4 B H i z 0 := by
    have hlt : (sphLapseBT4 B H i z) ^ 2 * sphBoostQ4 B H i z ≤
        2 * sphLapseBT4 B H i z * sphVel4 B H i z 0 := by
      linarith [hg00_lo, hg00_pull]
    calc (sphTildeVel4 B H i z 0) ^ 2 + (sphTildeVel4 B H i z 1) ^ 2
        ≤ c_γ⁻¹ * ((sphLapseBT4 B H i z) ^ 2 * sphBoostQ4 B H i z) := by linarith [htv_le_q]
      _ ≤ c_γ⁻¹ * (2 * sphLapseBT4 B H i z * sphVel4 B H i z 0) :=
          mul_le_mul_of_nonneg_left hlt (inv_nonneg.mpr hcγ_pos.le)
      _ = 2 * c_γ⁻¹ * sphLapseBT4 B H i z * sphVel4 B H i z 0 := by ring
  -- Jacobian determinant identity det(g_ext w) = det(G z) * (det(fderiv Φ w))^2
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hΦ_d : DifferentiableAt ℝ Φ w :=
    ((hΦ_smooth.of_le hle1).contDiffAt (hU_open.mem_nhds hw)).differentiableAt one_ne_zero
  let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let J_mat : Matrix (Fin 4) (Fin 4) ℝ := LinearMap.toMatrix b4 b4 (fderiv ℝ Φ w).toLinearMap
  have hJ_det : J_mat.det = (fderiv ℝ Φ w).det :=
    LinearMap.det_toMatrix b4 (fderiv ℝ Φ w).toLinearMap
  have hb4_eq : ∀ a : Fin 4, b4 a = basisVec4 a := by
    intro a; ext k; fin_cases a <;> fin_cases k <;>
      simp [b4, basisVec4_apply, EuclideanSpace.basisFun_apply]
  have hJ_entry : ∀ α a : Fin 4, J_mat α a = pderiv4 a (fun r => Φ r α) w := by
    intro α a
    dsimp [J_mat]
    rw [LinearMap.toMatrix_apply, hb4_eq a]
    have hrepr : b4.repr ((fderiv ℝ Φ w) (basisVec4 a)) α = ((fderiv ℝ Φ w) (basisVec4 a)) α := by
      simp [b4, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [ContinuousLinearMap.coe_coe, hrepr]
    have hp := ((EuclideanSpace.proj α : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp w hΦ_d.hasFDerivAt).fderiv
    change (EuclideanSpace.proj α : Vec4 →L[ℝ] ℝ) ((fderiv ℝ Φ w) (basisVec4 a)) =
      fderiv ℝ ((EuclideanSpace.proj α : Vec4 →L[ℝ] ℝ) ∘ Φ) w (basisVec4 a)
    rw [hp, ContinuousLinearMap.comp_apply]
  let G_z := sphericalDoubleNullMat4 (Ω_chart H i z) (γ_chart H i z) (bv_chart H i z)
  have hM_eq : Matrix.of (cMetricInChart4 g_ext B.c w) = J_matᵀ * G_z * J_mat := by
    ext a b
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, hJ_entry]
    rw [hpull w hw a b]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_mul]
  have hdet_rel : |(Matrix.of (cMetricInChart4 g_ext B.c w)).det| =
      |G_z.det| * |(fderiv ℝ Φ w).det| ^ 2 := by
    have h1 := congrArg Matrix.det hM_eq
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hJ_det] at h1
    rw [h1, abs_mul, abs_mul]
    ring
  have hG_det_eq : |G_z.det| = 4 * (Ω_chart H i z) ^ 2 * (γ_mat2 H i z).det := by
    have hd := sphericalDoubleNullMat4_det (Ω_chart H i z) (γ_chart H i z) (bv_chart H i z)
    have hγd : (γ_mat2 H i z).det =
        γ_chart H i z 0 0 * γ_chart H i z 1 1 - γ_chart H i z 0 1 * γ_chart H i z 1 0 := by
      rw [Matrix.det_fin_two]; rfl
    have hγd_pos : 0 < (γ_mat2 H i z).det := lt_of_lt_of_le (sq_pos_of_pos hcγ_pos) hγ_det_lo
    dsimp [G_z]; rw [hd, ← hγd]
    have hneg : -4 * Ω_chart H i z ^ 2 * (γ_mat2 H i z).det ≤ 0 := by nlinarith
    rw [abs_of_nonpos hneg]; ring
  have hG_det_bounds : 4 * c_0 ^ 2 * c_γ ^ 2 ≤ |G_z.det| ∧ |G_z.det| ≤ 16 * C_H ^ 4 := by
    rw [hG_det_eq]
    have h0_sq : c_0 ^ 2 ≤ (Ω_chart H i z) ^ 2 := sq_le_sq' (by linarith) hΩ_lo
    have h1_sq : (Ω_chart H i z) ^ 2 ≤ C_H ^ 2 := sq_le_sq' (by linarith) hΩ_hi
    refine ⟨?_, ?_⟩
    · nlinarith [hγ_det_lo, sq_nonneg c_0, sq_nonneg c_γ]
    · nlinarith [hγ_det_hi, sq_nonneg (Ω_chart H i z), sq_nonneg C_H]
  have hjac_lo : c_jac ≤ |(fderiv ℝ Φ w).det| := by
    have hsq : c_gdet / (16 * C_H ^ 4) ≤ |(fderiv ℝ Φ w).det| ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      calc c_gdet ≤ |(Matrix.of (cMetricInChart4 g_ext B.c w)).det| := hdet_lo_w
        _ = |G_z.det| * |(fderiv ℝ Φ w).det| ^ 2 := hdet_rel
        _ ≤ (16 * C_H ^ 4) * |(fderiv ℝ Φ w).det| ^ 2 :=
            mul_le_mul_of_nonneg_right hG_det_bounds.2 (sq_nonneg _)
        _ = |(fderiv ℝ Φ w).det| ^ 2 * (16 * C_H ^ 4) := mul_comm _ _
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (abs_nonneg _)] at hrt
  have hjac_hi : |(fderiv ℝ Φ w).det| ≤ C_jac := by
    have hsq : |(fderiv ℝ Φ w).det| ^ 2 ≤ C_gdet / (4 * c_0 ^ 2 * c_γ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      calc |(fderiv ℝ Φ w).det| ^ 2 * (4 * c_0 ^ 2 * c_γ ^ 2)
          = (4 * c_0 ^ 2 * c_γ ^ 2) * |(fderiv ℝ Φ w).det| ^ 2 := mul_comm _ _
        _ ≤ |G_z.det| * |(fderiv ℝ Φ w).det| ^ 2 :=
            mul_le_mul_of_nonneg_right hG_det_bounds.1 (sq_nonneg _)
        _ = |(Matrix.of (cMetricInChart4 g_ext B.c w)).det| := hdet_rel.symm
        _ ≤ C_gdet := hdet_hi_w
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (abs_nonneg _)] at hrt
  -- General observer bound for x_vec ν = ∑ β, pderiv4 β (Φ_inv · ν) z * W_ch β
  have hz_img : z ∈ Φ '' collarUnderGraphOpen4 B H i := ⟨w, hw, rfl⟩
  have hdelta : ∀ γ β : Fin 4,
      (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q γ) w *
        pderiv4 β (fun z' => Φ_inv z' ν) z) = if γ = β then 1 else 0 := by
    intro γ β
    have hd := TruthMines.StrongCosmicCensorship.pderiv4_comp_inv_eq_delta4
      hU_open hV_open (hΦ_smooth.of_le hle1) (hΦ_inv_smooth.of_le hle1)
      (Set.mapsTo_image Φ _) hleft hw γ β
    simpa only [← pderiv4_eq_bhu] using hd
  have hobs_vec : ∀ W_ch : Fin 4 → ℝ,
      let x_vec : Fin 4 → ℝ := fun ν =>
        ∑ β : Fin 4, pderiv4 β (fun z' => Φ_inv z' ν) z * W_ch β
      c_obs * (∑ ν : Fin 4, (x_vec ν) ^ 2) ≤
        (∑ α : Fin 4, ∑ β : Fin 4, G_z α β * W_ch α * W_ch β) +
          2 * c_g00⁻¹ * (∑ α : Fin 4, ∑ β : Fin 4, sphVel4 B H i z α * G_z α β * W_ch β) ^ 2 := by
    intro W_ch x_vec
    have hpush_x : ∀ α : Fin 4,
        (∑ ν : Fin 4, pderiv4 ν (fun r => Φ r α) w * x_vec ν) = W_ch α := by
      intro α
      dsimp only [x_vec]
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hdelta]
      simp
    have hquad_eq : (∑ a : Fin 4, ∑ b : Fin 4, cMetricInChart4 g_ext B.c w a b * x_vec a * x_vec b) =
        ∑ α : Fin 4, ∑ β : Fin 4, G_z α β * W_ch α * W_ch β := by
      calc ∑ a : Fin 4, ∑ b : Fin 4, cMetricInChart4 g_ext B.c w a b * x_vec a * x_vec b
          = ∑ a : Fin 4, ∑ b : Fin 4,
              (∑ α : Fin 4, ∑ β : Fin 4, pderiv4 a (fun r => Φ r α) w * G_z α β *
                pderiv4 b (fun r => Φ r β) w) * x_vec a * x_vec b := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
                rw [hpull w hw a b]
        _ = ∑ α : Fin 4, ∑ β : Fin 4, G_z α β *
              (∑ a : Fin 4, pderiv4 a (fun r => Φ r α) w * x_vec a) *
              (∑ b : Fin 4, pderiv4 b (fun r => Φ r β) w * x_vec b) := by
              simp only [Fin.sum_univ_four]; ring
        _ = ∑ α : Fin 4, ∑ β : Fin 4, G_z α β * W_ch α * W_ch β := by
              simp_rw [hpush_x]
    have h0_eq : (∑ b : Fin 4, cMetricInChart4 g_ext B.c w 0 b * x_vec b) =
        ∑ α : Fin 4, ∑ β : Fin 4, sphVel4 B H i z α * G_z α β * W_ch β := by
      calc ∑ b : Fin 4, cMetricInChart4 g_ext B.c w 0 b * x_vec b
          = ∑ b : Fin 4,
              (∑ α : Fin 4, ∑ β : Fin 4, pderiv4 0 (fun r => Φ r α) w * G_z α β *
                pderiv4 b (fun r => Φ r β) w) * x_vec b := by
              refine Finset.sum_congr rfl fun b _ => by rw [hpull w hw 0 b]
        _ = ∑ α : Fin 4, ∑ β : Fin 4, pderiv4 0 (fun r => Φ r α) w * G_z α β *
              (∑ b : Fin 4, pderiv4 b (fun r => Φ r β) w * x_vec b) := by
              simp only [Fin.sum_univ_four]; ring
        _ = ∑ α : Fin 4, ∑ β : Fin 4, sphVel4 B H i z α * G_z α β * W_ch β := by
              simp_rw [hpush_x, hvel_eq]
    have hcoerc := hQ_obs x_vec
    rw [hquad_eq, h0_eq] at hcoerc
    have hinv_le : (-cMetricInChart4 g_ext B.c w 0 0)⁻¹ ≤ c_g00⁻¹ :=
      inv_anti₀ hc_g00_pos hg00_lo
    have hmul_le : 2 * (-cMetricInChart4 g_ext B.c w 0 0)⁻¹ *
        (∑ α : Fin 4, ∑ β : Fin 4, sphVel4 B H i z α * G_z α β * W_ch β) ^ 2 ≤
        2 * c_g00⁻¹ *
        (∑ α : Fin 4, ∑ β : Fin 4, sphVel4 B H i z α * G_z α β * W_ch β) ^ 2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv_le zero_le_two) (sq_nonneg _)
    linarith
  have hl1_le_l2 : ∀ x_vec : Fin 4 → ℝ,
      (∑ ν : Fin 4, |x_vec ν|) ≤ 2 * Real.sqrt (∑ ν : Fin 4, (x_vec ν) ^ 2) := by
    intro x_vec
    have hcs : (∑ ν : Fin 4, |x_vec ν|) ^ 2 ≤ (2 : ℝ) ^ 2 * (∑ ν : Fin 4, (x_vec ν) ^ 2) := by
      simp only [Fin.sum_univ_four]
      have h0 : |x_vec 0| ^ 2 = (x_vec 0) ^ 2 := sq_abs _
      have h1 : |x_vec 1| ^ 2 = (x_vec 1) ^ 2 := sq_abs _
      have h2 : |x_vec 2| ^ 2 = (x_vec 2) ^ 2 := sq_abs _
      have h3 : |x_vec 3| ^ 2 = (x_vec 3) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|x_vec 0| - |x_vec 1|), sq_nonneg (|x_vec 0| - |x_vec 2|),
        sq_nonneg (|x_vec 0| - |x_vec 3|), sq_nonneg (|x_vec 1| - |x_vec 2|),
        sq_nonneg (|x_vec 1| - |x_vec 3|), sq_nonneg (|x_vec 2| - |x_vec 3|)]
    have hnn : 0 ≤ ∑ ν : Fin 4, |x_vec ν| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hsq_rt := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq hnn, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at hsq_rt
    exact hsq_rt
  -- 1. P = ![1, 0, 0, 0]
  have hobs_P : (∑ ν : Fin 4, |pderiv4 0 (fun z' => Φ_inv z' ν) z|) ≤
      C_obs * sphLapseBT4 B H i z := by
    let P_ch : Fin 4 → ℝ := ![1, 0, 0, 0]
    have hob := hobs_vec P_ch
    dsimp only at hob
    have hPP : (∑ α : Fin 4, ∑ β : Fin 4, G_z α β * P_ch α * P_ch β) = 0 := by
      simp only [G_z, P_ch, Fin.sum_univ_four, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, sphericalDoubleNullMat4, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    have hvP : (∑ α : Fin 4, ∑ β : Fin 4, sphVel4 B H i z α * G_z α β * P_ch β) =
        -sphLapseBT4 B H i z := by
      simp only [G_z, P_ch, sphLapseBT4, Fin.sum_univ_four, Fin.sum_univ_two, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, sphericalDoubleNullMat4, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hPP, hvP, zero_add, neg_sq] at hob
    have hsq_le : (∑ ν : Fin 4, (∑ β : Fin 4, pderiv4 β (fun z' => Φ_inv z' ν) z * P_ch β) ^ 2) ≤
        (2 / (c_obs * c_g00)) * (sphLapseBT4 B H i z) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc_obs_pos hc_g00_pos)]
      have hmul := mul_le_mul_of_nonneg_right hob hc_g00_pos.le
      calc (∑ ν : Fin 4, (∑ β : Fin 4, pderiv4 β (fun z' => Φ_inv z' ν) z * P_ch β) ^ 2) *
              (c_obs * c_g00)
          = (c_obs * ∑ ν : Fin 4, (∑ β : Fin 4, pderiv4 β (fun z' => Φ_inv z' ν) z * P_ch β) ^ 2) *
              c_g00 := by ring
        _ ≤ (2 * c_g00⁻¹ * sphLapseBT4 B H i z ^ 2) * c_g00 := hmul
        _ = 2 * sphLapseBT4 B H i z ^ 2 := by field_simp [hc_g00_pos.ne']
    have hsum_P : ∀ ν : Fin 4,
        (∑ β : Fin 4, pderiv4 β (fun z' => Φ_inv z' ν) z * P_ch β) =
          pderiv4 0 (fun z' => Φ_inv z' ν) z := by
      intro ν
      simp only [P_ch, Fin.sum_univ_four, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    calc ∑ ν : Fin 4, |pderiv4 0 (fun z' => Φ_inv z' ν) z|
        = ∑ ν : Fin 4, |∑ β : Fin 4, pderiv4 β (fun z' => Φ_inv z' ν) z * P_ch β| := by
            simp_rw [hsum_P]
      _ ≤ 2 * Real.sqrt (∑ ν : Fin 4,
            (∑ β : Fin 4, pderiv4 β (fun z' => Φ_inv z' ν) z * P_ch β) ^ 2) := hl1_le_l2 _
      _ ≤ 2 * Real.sqrt ((2 / (c_obs * c_g00)) * (sphLapseBT4 B H i z) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq_le) zero_le_two
      _ = 2 * Real.sqrt (2 / (c_obs * c_g00)) * sphLapseBT4 B H i z := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hbT_pos.le]; ring
      _ ≤ C_obs * sphLapseBT4 B H i z := by
            refine mul_le_mul_of_nonneg_right ?_ hbT_pos.le
            dsimp [C_obs]
            have h1 : 0 ≤ Real.sqrt (2 / (c_obs * c_g00)) := Real.sqrt_nonneg _
            have h2 : 0 ≤ Real.sqrt (2 * C_H / c_obs) := Real.sqrt_nonneg _
            linarith
  -- 2. L̃ = ![0, (2 Ω)⁻¹, (2 Ω)⁻¹ bv 0, (2 Ω)⁻¹ bv 1]
  have hobs_L : (∑ ν : Fin 4, |∑ β : Fin 4,
      pderiv4 β (fun z' => Φ_inv z' ν) z *
        (![(0 : ℝ), (2 * Ω_chart H i z)⁻¹,
          (2 * Ω_chart H i z)⁻¹ * bv_chart H i z 0,
          (2 * Ω_chart H i z)⁻¹ * bv_chart H i z 1] β)|) ≤
      C_obs * sphVel4 B H i z 0 := by
    let L_ch : Fin 4 → ℝ := ![(0 : ℝ), (2 * Ω_chart H i z)⁻¹,
      (2 * Ω_chart H i z)⁻¹ * bv_chart H i z 0,
      (2 * Ω_chart H i z)⁻¹ * bv_chart H i z 1]
    have hob := hobs_vec L_ch
    dsimp only at hob
    have hLL : (∑ α : Fin 4, ∑ β : Fin 4, G_z α β * L_ch α * L_ch β) = 0 := by
      simp only [G_z, L_ch, Fin.sum_univ_four, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, sphericalDoubleNullMat4, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    have hvL : (∑ α : Fin 4, ∑ β : Fin 4, sphVel4 B H i z α * G_z α β * L_ch β) =
        -sphVel4 B H i z 0 := by
      have h2Ω : 2 * Ω_chart H i z ≠ 0 := by linarith
      simp only [G_z, L_ch, Fin.sum_univ_four, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, sphericalDoubleNullMat4, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      field_simp [h2Ω]; ring
    rw [hLL, hvL, zero_add, neg_sq] at hob
    have hsq_le : (∑ ν : Fin 4, (∑ β : Fin 4, pderiv4 β (fun z' => Φ_inv z' ν) z * L_ch β) ^ 2) ≤
        (2 / (c_obs * c_g00)) * (sphVel4 B H i z 0) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc_obs_pos hc_g00_pos)]
      have hmul := mul_le_mul_of_nonneg_right hob hc_g00_pos.le
      calc (∑ ν : Fin 4, (∑ β : Fin 4, pderiv4 β (fun z' => Φ_inv z' ν) z * L_ch β) ^ 2) *
              (c_obs * c_g00)
          = (c_obs * ∑ ν : Fin 4, (∑ β : Fin 4, pderiv4 β (fun z' => Φ_inv z' ν) z * L_ch β) ^ 2) *
              c_g00 := by ring
        _ ≤ (2 * c_g00⁻¹ * (sphVel4 B H i z 0) ^ 2) * c_g00 := hmul
        _ = 2 * (sphVel4 B H i z 0) ^ 2 := by field_simp [hc_g00_pos.ne']
    calc ∑ ν : Fin 4, |∑ β : Fin 4, pderiv4 β (fun z' => Φ_inv z' ν) z * L_ch β|
        ≤ 2 * Real.sqrt (∑ ν : Fin 4,
            (∑ β : Fin 4, pderiv4 β (fun z' => Φ_inv z' ν) z * L_ch β) ^ 2) := hl1_le_l2 _
      _ ≤ 2 * Real.sqrt ((2 / (c_obs * c_g00)) * (sphVel4 B H i z 0) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq_le) zero_le_two
      _ = 2 * Real.sqrt (2 / (c_obs * c_g00)) * sphVel4 B H i z 0 := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hv0_pos.le]; ring
      _ ≤ C_obs * sphVel4 B H i z 0 := by
            refine mul_le_mul_of_nonneg_right ?_ hv0_pos.le
            dsimp [C_obs]
            have h1 : 0 ≤ Real.sqrt (2 / (c_obs * c_g00)) := Real.sqrt_nonneg _
            have h2 : 0 ≤ Real.sqrt (2 * C_H / c_obs) := Real.sqrt_nonneg _
            linarith
  -- 3. S̃_A = sphScreenLift4 B H i z A
  have hobs_S : ∀ A : Fin 2,
      (∑ ν : Fin 4, |∑ β : Fin 4, pderiv4 β (fun z' => Φ_inv z' ν) z *
        sphScreenLift4 B H i z A β|) ≤ C_obs := by
    intro A
    let S_ch := sphScreenLift4 B H i z A
    have hob := hobs_vec S_ch
    dsimp only at hob
    have hvS : (∑ α : Fin 4, ∑ β : Fin 4, sphVel4 B H i z α * G_z α β * S_ch β) = 0 := by
      have hsym : γ_chart H i z 1 0 = γ_chart H i z 0 1 := γ_chart_symm H i z 1 0
      fin_cases A
      · simp only [G_z, S_ch, sphScreenLift4, sphBoostZ4, sphCovW4, sphTildeVel4, sphLapseBT4,
          angIdx4, Fin.sum_univ_four, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.reduceEq,
          ↓reduceIte, sphericalDoubleNullMat4, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        try rw [hsym]
        field_simp [hbT_pos.ne']; ring
      · simp only [G_z, S_ch, sphScreenLift4, sphBoostZ4, sphCovW4, sphTildeVel4, sphLapseBT4,
          angIdx4, Fin.sum_univ_four, Fin.sum_univ_two, Fin.mk_one, Fin.isValue, Fin.reduceEq,
          ↓reduceIte, sphericalDoubleNullMat4, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        try rw [hsym]
        field_simp [hbT_pos.ne']; ring
    have hSS_le : (∑ α : Fin 4, ∑ β : Fin 4, G_z α β * S_ch α * S_ch β) ≤ 2 * C_H := by
      have hle : γ_chart H i z A A ≤ 2 * C_H := (le_abs_self _).trans (hγ_entry_b A A)
      fin_cases A
      · have heq : (∑ α : Fin 4, ∑ β : Fin 4, G_z α β * S_ch α * S_ch β) = γ_chart H i z 0 0 := by
          simp only [G_z, S_ch, sphScreenLift4, Fin.sum_univ_four, Fin.sum_univ_two,
            Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte, sphericalDoubleNullMat4,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          ring
        simp only [Fin.zero_eta, Fin.isValue] at hle
        linarith
      · have heq : (∑ α : Fin 4, ∑ β : Fin 4, G_z α β * S_ch α * S_ch β) = γ_chart H i z 1 1 := by
          simp only [G_z, S_ch, sphScreenLift4, Fin.sum_univ_four, Fin.sum_univ_two,
            Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, sphericalDoubleNullMat4,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          ring
        simp only [Fin.mk_one, Fin.isValue] at hle
        linarith
    rw [hvS] at hob
    have hsq_le : (∑ ν : Fin 4, (∑ β : Fin 4, pderiv4 β (fun z' => Φ_inv z' ν) z * S_ch β) ^ 2) ≤
        2 * C_H / c_obs := by
      rw [le_div_iff₀ hc_obs_pos, mul_comm]
      linarith
    calc ∑ ν : Fin 4, |∑ β : Fin 4, pderiv4 β (fun z' => Φ_inv z' ν) z * S_ch β|
        ≤ 2 * Real.sqrt (∑ ν : Fin 4,
            (∑ β : Fin 4, pderiv4 β (fun z' => Φ_inv z' ν) z * S_ch β) ^ 2) := hl1_le_l2 _
      _ ≤ 2 * Real.sqrt (2 * C_H / c_obs) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq_le) zero_le_two
      _ ≤ C_obs := by
            dsimp [C_obs]
            have h1 : 0 ≤ Real.sqrt (2 / (c_obs * c_g00)) := Real.sqrt_nonneg _
            have h2 : 0 ≤ Real.sqrt (2 * C_H / c_obs) := Real.sqrt_nonneg _
            linarith
  exact ⟨hbT_pos, hq_nn, hg00_pull ▸ hg00_lo, hg00_pull ▸ hg00_hi, htv_le_q, htv_le_v0,
    hjac_lo, hjac_hi, hobs_P, hobs_L, hobs_S⟩

/-- Closed-form coordinate partial derivative matrix `∂_σ G(z)` of
`G(w) = sphericalDoubleNullMat4 (Ω_chart H i w) (γ_chart H i w) (bv_chart H i w)`. -/
def sphDoubleNullDerivMat4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    (σ : Fin 4) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let du : Fin 4 → ℝ := ![1, 0, 0, 0]
  let dv : Fin 4 → ℝ := ![0, 1, 0, 0]
  let dy : Fin 2 → Fin 4 → ℝ := fun A =>
    if A = 0 then ![0, -bv_chart H i z 0, 1, 0] else ![0, -bv_chart H i z 1, 0, 1]
  let ddy : Fin 2 → Fin 4 → ℝ := fun A =>
    if A = 0 then ![0, -pderiv4 σ (fun w => bv_chart H i w 0) z, 0, 0]
    else ![0, -pderiv4 σ (fun w => bv_chart H i w 1) z, 0, 0]
  Matrix.of (fun α β =>
    -2 * pderiv4 σ (Ω_chart H i) z * (du α * dv β + dv α * du β) +
      ∑ A : Fin 2, ∑ D : Fin 2,
        (pderiv4 σ (fun w => γ_chart H i w A D) z * dy A α * dy D β +
          γ_chart H i z A D * ddy A α * dy D β +
          γ_chart H i z A D * dy A α * ddy D β))

lemma pderiv4_sphericalDoubleNullMat4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {z : Vec4} (hz : z ∈ (collarChart4 H i).target) (σ α β : Fin 4) :
    pderiv4 σ (fun w =>
      sphericalDoubleNullMat4 (Ω_chart H i w) (γ_chart H i w) (bv_chart H i w) α β) z =
      sphDoubleNullDerivMat4 H i σ z α β := by
  have hΩ : HasFDerivAt (Ω_chart H i) (fderiv ℝ (Ω_chart H i) z) z :=
    ((contDiffAt_Ω_chart H i hz).differentiableAt (by simp)).hasFDerivAt
  have hγ : ∀ A D : Fin 2,
      HasFDerivAt (fun w => γ_chart H i w A D) (fderiv ℝ (fun w => γ_chart H i w A D) z) z :=
    fun A D => ((contDiffAt_γ_chart H i A D hz).differentiableAt (by simp)).hasFDerivAt
  have hbv : ∀ A : Fin 2,
      HasFDerivAt (fun w => bv_chart H i w A) (fderiv ℝ (fun w => bv_chart H i w A) z) z :=
    fun A => ((contDiffAt_bv_chart_coord H i A hz).differentiableAt (by simp)).hasFDerivAt
  let du : Fin 4 → ℝ := ![1, 0, 0, 0]
  let dv : Fin 4 → ℝ := ![0, 1, 0, 0]
  let dy_w : Vec4 → Fin 2 → Fin 4 → ℝ := fun w A =>
    if A = 0 then ![0, -bv_chart H i w 0, 1, 0] else ![0, -bv_chart H i w 1, 0, 1]
  let ddy_L : Fin 2 → Fin 4 → (Vec4 →L[ℝ] ℝ) := fun A μ =>
    if A = 0 then
      if μ = 1 then -fderiv ℝ (fun w => bv_chart H i w 0) z else 0
    else
      if μ = 1 then -fderiv ℝ (fun w => bv_chart H i w 1) z else 0
  have hdy : ∀ (A : Fin 2) (μ : Fin 4), HasFDerivAt (fun w => dy_w w A μ) (ddy_L A μ) z := by
    intro A μ
    fin_cases A <;> fin_cases μ <;>
      dsimp [dy_w, ddy_L] <;>
      first
      | exact hasFDerivAt_const _ z
      | exact (hbv 0).neg
      | exact (hbv 1).neg
  have hddy_apply : ∀ (A : Fin 2) (μ : Fin 4),
      ddy_L A μ (basisVec4 σ) =
        (if A = 0 then ![(0 : ℝ), -pderiv4 σ (fun w => bv_chart H i w 0) z, 0, 0]
         else ![(0 : ℝ), -pderiv4 σ (fun w => bv_chart H i w 1) z, 0, 0]) μ := by
    intro A μ
    fin_cases A <;> fin_cases μ <;> simp [ddy_L, pderiv4]
  have hprod_AD : ∀ A D : Fin 2,
      pderiv4 σ (fun w => γ_chart H i w A D * dy_w w A α * dy_w w D β) z =
        pderiv4 σ (fun w => γ_chart H i w A D) z * dy_w z A α * dy_w z D β +
        γ_chart H i z A D * (ddy_L A α (basisVec4 σ)) * dy_w z D β +
        γ_chart H i z A D * dy_w z A α * (ddy_L D β (basisVec4 σ)) := by
    intro A D
    have h12 := (hγ A D).mul (hdy A α)
    have h123 := h12.mul (hdy D β)
    change HasFDerivAt (fun w => γ_chart H i w A D * dy_w w A α * dy_w w D β) _ z at h123
    unfold pderiv4
    rw [h123.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Pi.mul_apply]
    ring
  have hG_eq : (fun w => sphericalDoubleNullMat4 (Ω_chart H i w) (γ_chart H i w) (bv_chart H i w) α β) =
      fun w => (-2 * (du α * dv β + dv α * du β)) * Ω_chart H i w +
        ∑ A : Fin 2, ∑ D : Fin 2, γ_chart H i w A D * dy_w w A α * dy_w w D β := by
    ext w
    dsimp [sphericalDoubleNullMat4, dy_w, du, dv]
    ring
  have hsum_diff : ∀ A D : Fin 2,
      DifferentiableAt ℝ (fun w => γ_chart H i w A D * dy_w w A α * dy_w w D β) z :=
    fun A D => (((hγ A D).differentiableAt.mul (hdy A α).differentiableAt).mul (hdy D β).differentiableAt)
  have hpderiv_add : ∀ {f₁ f₂ : Vec4 → ℝ}, DifferentiableAt ℝ f₁ z → DifferentiableAt ℝ f₂ z →
      pderiv4 σ (fun w => f₁ w + f₂ w) z = pderiv4 σ f₁ z + pderiv4 σ f₂ z := by
    intro f₁ f₂ hd1 hd2
    have h12 := hd1.hasFDerivAt.add hd2.hasFDerivAt
    change HasFDerivAt (fun w => f₁ w + f₂ w) _ z at h12
    unfold pderiv4; rw [h12.fderiv]; simp
  have hpderiv_sum2 : ∀ {F : Fin 2 → Vec4 → ℝ}, (∀ A, DifferentiableAt ℝ (F A) z) →
      pderiv4 σ (fun w => ∑ A : Fin 2, F A w) z = ∑ A : Fin 2, pderiv4 σ (F A) z := by
    intro F hdF
    have hfn : (fun w => ∑ A : Fin 2, F A w) = fun w => F 0 w + F 1 w := by
      ext w; simp [Fin.sum_univ_two]
    rw [hfn, hpderiv_add (hdF 0) (hdF 1), Fin.sum_univ_two]
  have hpderiv_cmul : ∀ (c : ℝ) {f₁ : Vec4 → ℝ}, DifferentiableAt ℝ f₁ z →
      pderiv4 σ (fun w => c * f₁ w) z = c * pderiv4 σ f₁ z := by
    intro c f₁ hd1
    have h1 := hd1.hasFDerivAt.const_mul c
    change HasFDerivAt (fun w => c * f₁ w) _ z at h1
    unfold pderiv4; rw [h1.fderiv]; simp
  have hsum_inner : ∀ A : Fin 2,
      pderiv4 σ (fun w => ∑ D : Fin 2, γ_chart H i w A D * dy_w w A α * dy_w w D β) z =
        ∑ D : Fin 2, pderiv4 σ (fun w => γ_chart H i w A D * dy_w w A α * dy_w w D β) z :=
    fun A => hpderiv_sum2 (fun D => hsum_diff A D)
  rw [hG_eq, hpderiv_add (hΩ.differentiableAt.const_mul _)
    (DifferentiableAt.fun_sum fun A _ => DifferentiableAt.fun_sum fun D _ => hsum_diff A D),
    hpderiv_cmul _ hΩ.differentiableAt,
    hpderiv_sum2 (fun A => DifferentiableAt.fun_sum fun D _ => hsum_diff A D)]
  rw [Fin.sum_univ_two, hsum_inner 0, hsum_inner 1, Fin.sum_univ_two, Fin.sum_univ_two,
    hprod_AD 0 0, hprod_AD 0 1, hprod_AD 1 0, hprod_AD 1 1]
  simp only [hddy_apply, sphDoubleNullDerivMat4, Fin.sum_univ_two, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, Matrix.of_apply, dy_w, du, dv]
  ring

lemma pderiv4_one_γ_chart_eq_χ_chart
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {z : Vec4} (hz : z ∈ (collarChart4 H i).target) (A D : Fin 2) :
    pderiv4 1 (fun w => γ_chart H i w A D) z =
      2 * Ω_chart H i z * χ_chart H i z A D -
      (bv_chart H i z 0 * pderiv4 2 (fun w => γ_chart H i w A D) z +
       bv_chart H i z 1 * pderiv4 3 (fun w => γ_chart H i w A D) z +
       (pderiv4 (angIdx4 A) (fun w => bv_chart H i w 0) z * γ_chart H i z 0 D +
        pderiv4 (angIdx4 A) (fun w => bv_chart H i w 1) z * γ_chart H i z 1 D) +
       (pderiv4 (angIdx4 D) (fun w => bv_chart H i w 0) z * γ_chart H i z A 0 +
        pderiv4 (angIdx4 D) (fun w => bv_chart H i w 1) z * γ_chart H i z A 1)) := by
  have h2Ω : 2 * Ω_chart H i z ≠ 0 := by linarith [Ω_chart_pos H i hz]
  have hmul : 2 * Ω_chart H i z * χ_chart H i z A D =
      2 * Ω_chart H i z * ((2 * Ω_chart H i z)⁻¹ *
        (pderiv4 1 (fun w => γ_chart H i w A D) z +
          bv_chart H i z 0 * pderiv4 2 (fun w => γ_chart H i w A D) z +
          bv_chart H i z 1 * pderiv4 3 (fun w => γ_chart H i w A D) z +
          (pderiv4 (angIdx4 A) (fun w => bv_chart H i w 0) z * γ_chart H i z 0 D +
            pderiv4 (angIdx4 A) (fun w => bv_chart H i w 1) z * γ_chart H i z 1 D) +
          (pderiv4 (angIdx4 D) (fun w => bv_chart H i w 0) z * γ_chart H i z A 0 +
            pderiv4 (angIdx4 D) (fun w => bv_chart H i w 1) z * γ_chart H i z A 1))) := rfl
  rw [mul_inv_cancel_left₀ h2Ω] at hmul
  linarith

set_option maxHeartbeats 800000 in
/-- Master Koszul–Leibniz identity in `(u, v, y⁰, y¹)` collar coordinates for any vector `u_ch` at
`z = Φ w` and any vector field `W_field` differentiable at `z`. -/
lemma koszul_master_dirDeriv4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {w : Vec4} (hw : w ∈ collarUnderGraphOpen4 B H i)
    (u : Fin 4 → ℝ) (W_field : Vec4 → Fin 4 → ℝ)
    (hW_diff : ∀ γ : Fin 4, DifferentiableAt ℝ (fun z' => W_field z' γ)
      (collarTransitionPhi4 B H i w)) :
    let Φ := collarTransitionPhi4 B H i
    let Φ_inv := collarTransitionPhiInv4 B H i
    let z := Φ w
    let G : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := fun z' =>
      sphericalDoubleNullMat4 (Ω_chart H i z') (γ_chart H i z') (bv_chart H i z')
    let u_ch : Fin 4 → ℝ := fun α => ∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) w * u μ
    let x_vec : Fin 4 → ℝ := fun ν => ∑ γ : Fin 4, pderiv4 γ (fun z' => Φ_inv z' ν) z * W_field z γ
    let pair_v : Vec4 → ℝ := fun z' =>
      ∑ α : Fin 4, ∑ γ : Fin 4, sphVel4 B H i z' α * G z' α γ * W_field z' γ
    |2 * sphDirDeriv4 u_ch pair_v z -
      2 * (∑ α : Fin 4, ∑ γ : Fin 4,
            sphVel4 B H i z α * G z α γ * sphDirDeriv4 u_ch (fun z' => W_field z' γ) z) +
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        u_ch α * sphVel4 B H i z β * W_field z γ *
          (pderiv4 β (fun z' => G z' α γ) z -
            pderiv4 γ (fun z' => G z' α β) z -
            pderiv4 α (fun z' => G z' γ β) z))| ≤
      3 * (∑ μ : Fin 4, |u μ|) * (∑ ν : Fin 4, |x_vec ν|) *
        extMetricDerivSum4 g_ext B.c w := by
  intro Φ Φ_inv z G u_ch x_vec pair_v
  obtain ⟨hU_open, hV_open, _, hV_sub, _, hleft, _, _, hΦ_smooth, hΦ_inv_smooth, hpull, _⟩ :=
    collarTransitionPhi4_properties hc0 B H i
  have hz_img : z ∈ Φ '' collarUnderGraphOpen4 B H i := ⟨w, hw, rfl⟩
  have hz_t : z ∈ (collarChart4 H i).target := hV_sub hz_img
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hle2 : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hG_c1 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun z' => G z' α β) (collarChart4 H i).target := by
    intro α β z' hz'
    have hΩ := (contDiffAt_Ω_chart H i hz').of_le hle1
    have hγ : ∀ A D : Fin 2, ContDiffAt ℝ 1 (fun r => γ_chart H i r A D) z' :=
      fun A D => (contDiffAt_γ_chart H i A D hz').of_le hle1
    have hbv : ∀ A : Fin 2, ContDiffAt ℝ 1 (fun r => bv_chart H i r A) z' :=
      fun A => (contDiffAt_bv_chart_coord H i A hz').of_le hle1
    dsimp [G, sphericalDoubleNullMat4]
    refine (ContDiffAt.add
      ((contDiffAt_const.mul hΩ).mul contDiffAt_const) ?_).contDiffWithinAt
    refine ContDiffAt.sum fun A _ => ContDiffAt.sum fun D _ => ?_
    have hdyA : ContDiffAt ℝ 1
        (fun r => (if A = (0 : Fin 2) then ![(0 : ℝ), -bv_chart H i r 0, 1, 0]
          else ![(0 : ℝ), -bv_chart H i r 1, 0, 1]) α) z' := by
      fin_cases A <;> fin_cases α <;> dsimp <;>
        first | exact contDiffAt_const | exact (hbv 0).neg | exact (hbv 1).neg
    have hdyD : ContDiffAt ℝ 1
        (fun r => (if D = (0 : Fin 2) then ![(0 : ℝ), -bv_chart H i r 0, 1, 0]
          else ![(0 : ℝ), -bv_chart H i r 1, 0, 1]) β) z' := by
      fin_cases D <;> fin_cases β <;> dsimp <;>
        first | exact contDiffAt_const | exact (hbv 0).neg | exact (hbv 1).neg
    exact ((hγ A D).mul hdyA).mul hdyD
  have hG_symm : ∀ z' ∈ (collarChart4 H i).target, (G z').IsSymm :=
    fun z' _ => sphericalDoubleNullMat4_isSymm _ _ (fun A D => γ_chart_symm H i z' A D) _
  have hmaps_t : Set.MapsTo Φ (collarUnderGraphOpen4 B H i) (collarChart4 H i).target :=
    fun q hq => hV_sub ⟨q, hq, rfl⟩
  have hG_c1_bhu : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun z' => G z' α β) (collarChart4 H i).target :=
    hG_c1
  have hpull_bhu : ∀ y ∈ collarUnderGraphOpen4 B H i, ∀ a b : Fin 4,
      cMetricInChart4 g_ext B.c y a b =
        ∑ α : Fin 4, ∑ β : Fin 4,
          TruthMines.BlackHoleUniqueness.pderiv4 a (fun r => Φ r α) y * G (Φ y) α β *
            TruthMines.BlackHoleUniqueness.pderiv4 b (fun r => Φ r β) y := by
    intro y hy a b
    simp_rw [← pderiv4_eq_bhu]
    exact hpull y hy a b
  have hkos := TruthMines.StrongCosmicCensorship.koszul_pullback_identity4
    hU_open (collarChart4 H i).open_target (hΦ_smooth.of_le hle2) hmaps_t
    hG_c1_bhu hG_symm hpull_bhu hw u x_vec
  dsimp only at hkos
  simp_rw [← pderiv4_eq_bhu] at hkos
  have hdelta : ∀ γ β : Fin 4,
      (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q γ) w *
        pderiv4 β (fun z' => Φ_inv z' ν) z) = if γ = β then 1 else 0 := by
    intro γ β
    have hd := TruthMines.StrongCosmicCensorship.pderiv4_comp_inv_eq_delta4
      hU_open hV_open (hΦ_smooth.of_le hle1) (hΦ_inv_smooth.of_le hle1)
      (Set.mapsTo_image Φ _) hleft hw γ β
    simpa only [← pderiv4_eq_bhu] using hd
  have hw_ch_eq : ∀ γ : Fin 4,
      (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q γ) w * x_vec ν) = W_field z γ := by
    intro γ
    dsimp only [x_vec]
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hdelta]
    simp
  have hv_eq : ∀ β : Fin 4, sphVel4 B H i z β = pderiv4 0 (fun q => Φ q β) w := by
    intro β; dsimp [sphVel4, z, Φ_inv]; rw [hleft w hw]
  -- Chain rule: sphDirDeriv4 u_ch (sphVel4 · α) z = ∑ μ, u μ * pderiv4 μ (pderiv4 0 (Φ · α)) w
  have hΦ_inv_at : ContDiffAt ℝ (⊤ : ℕ∞) Φ_inv z :=
    hΦ_inv_smooth.contDiffAt (hV_open.mem_nhds hz_img)
  have hΦ_at : ContDiffAt ℝ (⊤ : ℕ∞) Φ w :=
    hΦ_smooth.contDiffAt (hU_open.mem_nhds hw)
  have hΦ_inv_w : Φ_inv z = w := hleft w hw
  have hvel_diff_w : ∀ α : Fin 4, DifferentiableAt ℝ (fun q => pderiv4 0 (fun r => Φ r α) q) w := by
    intro α
    have hα : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => Φ r α) w :=
      (EuclideanSpace.proj α : Vec4 →L[ℝ] ℝ).contDiff.contDiffAt.comp w hΦ_at
    exact (contDiffAt_pderiv4_top hα).differentiableAt (by simp)
  have hvel_diff_z : ∀ α : Fin 4, DifferentiableAt ℝ (fun z' => sphVel4 B H i z' α) z := by
    intro α
    exact (hΦ_inv_w.symm ▸ hvel_diff_w α).comp z (hΦ_inv_at.differentiableAt (by simp))
  have hG_diff_z : ∀ α γ : Fin 4, DifferentiableAt ℝ (fun z' => G z' α γ) z :=
    fun α γ => ((hG_c1 α γ).contDiffAt ((collarChart4 H i).open_target.mem_nhds hz_t)).differentiableAt one_ne_zero
  -- Decompose fderiv ℝ Φ_inv z (basisVec4 β) in basisVec4
  have hfd_inv_decomp : ∀ β : Fin 4,
      fderiv ℝ Φ_inv z (basisVec4 β) =
        ∑ μ : Fin 4, pderiv4 β (fun z' => Φ_inv z' μ) z • basisVec4 μ := by
    intro β
    have hinv_d := hΦ_inv_at.differentiableAt (by simp)
    ext μ
    simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply]
    have hcoord : ∀ ν : Fin 4, pderiv4 β (fun z' => Φ_inv z' ν) z =
        (fderiv ℝ Φ_inv z (basisVec4 β)) ν := by
      intro ν
      have hp := ((EuclideanSpace.proj ν : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp z hinv_d.hasFDerivAt).fderiv
      exact congrArg (fun L => L (basisVec4 β)) hp
    fin_cases μ <;> simp [hcoord]
  -- Also ∑ β, u_ch β * pderiv4 β (Φ_inv · μ) z = u μ!
  have hdelta_rev : ∀ μ ν : Fin 4,
      (∑ β : Fin 4, pderiv4 β (fun z' => Φ_inv z' μ) z *
        pderiv4 ν (fun q => Φ q β) w) = if μ = ν then 1 else 0 := by
    intro μ ν
    have hright_ev : ∀ᶠ q in 𝓝 w, Φ_inv (Φ q) = q := by
      filter_upwards [hU_open.mem_nhds hw] with q hq; exact hleft q hq
    have hcomp_fd := ((hΦ_inv_at.differentiableAt (by simp)).hasFDerivAt.comp
      w (hΦ_at.differentiableAt (by simp)).hasFDerivAt)
    have hid_fd : HasFDerivAt (fun q => Φ_inv (Φ q)) (ContinuousLinearMap.id ℝ Vec4) w :=
      (hasFDerivAt_id w).congr_of_eventuallyEq hright_ev
    have heq_clm := hcomp_fd.unique hid_fd
    have happ := congrArg (fun L => (L (basisVec4 ν)) μ) heq_clm
    dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at happ
    have hΦ_decomp : fderiv ℝ Φ w (basisVec4 ν) =
        ∑ β : Fin 4, pderiv4 ν (fun q => Φ q β) w • basisVec4 β := by
      have hd := hΦ_at.differentiableAt (by simp)
      ext β
      simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply]
      have hc : ∀ γ : Fin 4, pderiv4 ν (fun q => Φ q γ) w = (fderiv ℝ Φ w (basisVec4 ν)) γ := by
        intro γ
        have hp := ((EuclideanSpace.proj γ : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp w hd.hasFDerivAt).fderiv
        exact congrArg (fun L => L (basisVec4 ν)) hp
      fin_cases β <;> simp [hc]
    have hinv_coord : ∀ β : Fin 4,
        (fderiv ℝ Φ_inv z (basisVec4 β)) μ = pderiv4 β (fun z' => Φ_inv z' μ) z := by
      intro β
      have hinv_d := hΦ_inv_at.differentiableAt (by simp)
      have hp := ((EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp z hinv_d.hasFDerivAt).fderiv
      exact (congrArg (fun L => L (basisVec4 β)) hp).symm
    rw [hΦ_decomp, map_sum] at happ
    simp only [map_smul, Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, hinv_coord, basisVec4_apply] at happ
    rw [← happ, Fin.sum_univ_four]
    ring
  have hu_back : ∀ μ : Fin 4,
      (∑ β : Fin 4, u_ch β * pderiv4 β (fun z' => Φ_inv z' μ) z) = u μ := by
    intro μ
    dsimp only [u_ch]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hrew : ∀ ν : Fin 4,
        (∑ β : Fin 4, pderiv4 ν (fun q => Φ q β) w * u ν *
          pderiv4 β (fun z' => Φ_inv z' μ) z) =
        u ν * (∑ β : Fin 4, pderiv4 β (fun z' => Φ_inv z' μ) z *
          pderiv4 ν (fun q => Φ q β) w) := by
      intro ν; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by ring
    simp_rw [hrew, hdelta_rev]
    simp
  have hchain_vel : ∀ α : Fin 4,
      sphDirDeriv4 u_ch (fun z' => sphVel4 B H i z' α) z =
        ∑ μ : Fin 4, u μ * pderiv4 μ (fun q => pderiv4 0 (fun r => Φ r α) q) w := by
    intro α
    unfold sphDirDeriv4
    have h1 : ∀ β : Fin 4,
        pderiv4 β (fun z' => sphVel4 B H i z' α) z =
          ∑ μ : Fin 4, pderiv4 β (fun z' => Φ_inv z' μ) z *
            pderiv4 μ (fun q => pderiv4 0 (fun r => Φ r α) q) w := by
      intro β
      have hvd : HasFDerivAt (fun q => (fderiv ℝ (fun r => Φ r α) q) (basisVec4 0))
          (fderiv ℝ (fun q => (fderiv ℝ (fun r => Φ r α) q) (basisVec4 0)) (Φ_inv z)) (Φ_inv z) := by
        rw [hΦ_inv_w]; exact (hvel_diff_w α).hasFDerivAt
      have hcomp := (hvd.comp z (hΦ_inv_at.differentiableAt (by simp)).hasFDerivAt).fderiv
      unfold pderiv4 sphVel4
      change fderiv ℝ ((fun q => (fderiv ℝ (fun r => Φ r α) q) (basisVec4 0)) ∘ Φ_inv) z (basisVec4 β) = _
      rw [hcomp, ContinuousLinearMap.comp_apply, hfd_inv_decomp β, map_sum, hΦ_inv_w]
      refine Finset.sum_congr rfl fun μ _ => by rw [map_smul, smul_eq_mul]; rfl
    simp_rw [h1, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hu_back]
  -- Expand sphDirDeriv4 u_ch pair_v z via HasFDerivAt
  have hleibniz : sphDirDeriv4 u_ch pair_v z =
      (∑ α : Fin 4, ∑ γ : Fin 4,
        sphDirDeriv4 u_ch (fun z' => sphVel4 B H i z' α) z * G z α γ * W_field z γ) +
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        u_ch α * sphVel4 B H i z β * W_field z γ * pderiv4 α (fun z' => G z' β γ) z) +
      (∑ α : Fin 4, ∑ γ : Fin 4,
        sphVel4 B H i z α * G z α γ * sphDirDeriv4 u_ch (fun z' => W_field z' γ) z) := by
    have hterm_fd : ∀ α γ : Fin 4,
        HasFDerivAt (fun z' => sphVel4 B H i z' α * G z' α γ * W_field z' γ)
          (((sphVel4 B H i z α * G z α γ) • fderiv ℝ (fun z' => W_field z' γ) z) +
            W_field z γ • (sphVel4 B H i z α • fderiv ℝ (fun z' => G z' α γ) z +
              G z α γ • fderiv ℝ (fun z' => sphVel4 B H i z' α) z)) z := by
      intro α γ
      have h12 := (hvel_diff_z α).hasFDerivAt.mul (hG_diff_z α γ).hasFDerivAt
      have h123 := h12.mul (hW_diff γ).hasFDerivAt
      change HasFDerivAt (fun z' => sphVel4 B H i z' α * G z' α γ * W_field z' γ) _ z at h123
      exact h123
    have hrow_fd : ∀ α : Fin 4,
        HasFDerivAt (fun z' => ∑ γ : Fin 4, sphVel4 B H i z' α * G z' α γ * W_field z' γ)
          (∑ γ : Fin 4, (((sphVel4 B H i z α * G z α γ) • fderiv ℝ (fun z' => W_field z' γ) z) +
            W_field z γ • (sphVel4 B H i z α • fderiv ℝ (fun z' => G z' α γ) z +
              G z α γ • fderiv ℝ (fun z' => sphVel4 B H i z' α) z))) z :=
      fun α => HasFDerivAt.fun_sum fun γ _ => hterm_fd α γ
    have hpair_fd : HasFDerivAt pair_v
        (∑ α : Fin 4, ∑ γ : Fin 4,
          (((sphVel4 B H i z α * G z α γ) • fderiv ℝ (fun z' => W_field z' γ) z) +
            W_field z γ • (sphVel4 B H i z α • fderiv ℝ (fun z' => G z' α γ) z +
              G z α γ • fderiv ℝ (fun z' => sphVel4 B H i z' α) z))) z :=
      HasFDerivAt.fun_sum fun α _ => hrow_fd α
    unfold sphDirDeriv4 pderiv4
    rw [hpair_fd.fderiv]
    simp only [Fin.sum_univ_four, add_apply, smul_apply, smul_eq_mul]
    ring
  have hG_pderiv_sym : ∀ σ β γ : Fin 4,
      pderiv4 σ (fun z' => G z' β γ) z = pderiv4 σ (fun z' => G z' γ β) z := by
    intro σ β γ
    have hfun : (fun z' => G z' β γ) = (fun z' => G z' γ β) := by
      ext z'
      have hs := congrArg (fun M => M γ β) (sphericalDoubleNullMat4_isSymm
        (Ω_chart H i z') (γ_chart H i z') (fun A D => γ_chart_symm H i z' A D) (bv_chart H i z'))
      simpa only [Matrix.transpose_apply] using hs
    rw [hfun]
  -- Rewrite LHS to match hkos
  have hlhs_eq :
      2 * sphDirDeriv4 u_ch pair_v z -
        2 * (∑ α : Fin 4, ∑ γ : Fin 4,
              sphVel4 B H i z α * G z α γ * sphDirDeriv4 u_ch (fun z' => W_field z' γ) z) +
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          u_ch α * sphVel4 B H i z β * W_field z γ *
            (pderiv4 β (fun z' => G z' α γ) z -
              pderiv4 γ (fun z' => G z' α β) z -
              pderiv4 α (fun z' => G z' γ β) z)) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, u μ * x_vec ν *
        (pderiv4 μ (fun q => cMetricInChart4 g_ext B.c q 0 ν) w +
          pderiv4 0 (fun q => cMetricInChart4 g_ext B.c q μ ν) w -
          pderiv4 ν (fun q => cMetricInChart4 g_ext B.c q μ 0) w) := by
    rw [hleibniz]
    have hchain' : ∀ α : Fin 4,
        (∑ μ : Fin 4, u μ * pderiv4 μ (fun q => pderiv4 0 (fun r => (collarTransitionPhi4 B H i r) α) q) w) =
          sphDirDeriv4 u_ch (fun z' => sphVel4 B H i z' α) z :=
      fun α => (hchain_vel α).symm
    have hw_ch' : ∀ γ : Fin 4,
        (∑ ν : Fin 4, pderiv4 ν (fun q => (collarTransitionPhi4 B H i q) γ) w * x_vec ν) = W_field z γ :=
      hw_ch_eq
    have hv' : ∀ β : Fin 4,
        pderiv4 0 (fun q => (collarTransitionPhi4 B H i q) β) w = sphVel4 B H i z β :=
      fun β => (hv_eq β).symm
    have hu_ch' : ∀ α : Fin 4,
        (∑ μ : Fin 4, pderiv4 μ (fun q => (collarTransitionPhi4 B H i q) α) w * u μ) = u_ch α :=
      fun _ => rfl
    simp_rw [hchain', hw_ch', hv', hu_ch'] at hkos
    change 2 * (∑ α : Fin 4, ∑ γ : Fin 4,
          sphDirDeriv4 u_ch (fun z' => sphVel4 B H i z' α) z * G z α γ * W_field z γ) +
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          (u_ch α * sphVel4 B H i z β * W_field z γ) *
            (pderiv4 α (fun z' => G z' γ β) z +
              pderiv4 β (fun z' => G z' α γ) z -
              pderiv4 γ (fun z' => G z' α β) z)) = _ at hkos
    have hmid : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        u_ch α * sphVel4 B H i z β * W_field z γ * pderiv4 α (fun z' => G z' β γ) z) =
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        u_ch α * sphVel4 B H i z β * W_field z γ * pderiv4 α (fun z' => G z' γ β) z) := by
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun γ _ => by rw [hG_pderiv_sym α β γ]
    rw [hmid]
    have hcomb : 2 * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          u_ch α * sphVel4 B H i z β * W_field z γ * pderiv4 α (fun z' => G z' γ β) z) +
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          u_ch α * sphVel4 B H i z β * W_field z γ *
            (pderiv4 β (fun z' => G z' α γ) z -
              pderiv4 γ (fun z' => G z' α β) z -
              pderiv4 α (fun z' => G z' γ β) z)) =
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          (u_ch α * sphVel4 B H i z β * W_field z γ) *
            (pderiv4 α (fun z' => G z' γ β) z +
              pderiv4 β (fun z' => G z' α γ) z -
              pderiv4 γ (fun z' => G z' α β) z)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ _ => by ring
    linarith [hkos, hcomb]
  rw [hlhs_eq]
  -- Bound Koszul RHS by 3 * (∑ |u|) * (∑ |x_vec|) * extMetricDerivSum4
  have hdg_le : ∀ σ a b : Fin 4,
      |pderiv4 σ (fun q => cMetricInChart4 g_ext B.c q a b) w| ≤
        extMetricDerivSum4 g_ext B.c w := by
    intro σ a b
    unfold extMetricDerivSum4
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun σ' => ∑ a' : Fin 4, ∑ b' : Fin 4,
        |pderiv4 σ' (fun q => cMetricInChart4 g_ext B.c q a' b') w|)
      (fun σ' _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ σ))
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun a' => ∑ b' : Fin 4,
        |pderiv4 σ (fun q => cMetricInChart4 g_ext B.c q a' b') w|)
      (fun a' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a))
    exact Finset.single_le_sum
      (f := fun b' => |pderiv4 σ (fun q => cMetricInChart4 g_ext B.c q a b') w|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
  calc |∑ μ : Fin 4, ∑ ν : Fin 4, u μ * x_vec ν *
        (pderiv4 μ (fun q => cMetricInChart4 g_ext B.c q 0 ν) w +
          pderiv4 0 (fun q => cMetricInChart4 g_ext B.c q μ ν) w -
          pderiv4 ν (fun q => cMetricInChart4 g_ext B.c q μ 0) w)|
      ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, |u μ * x_vec ν *
          (pderiv4 μ (fun q => cMetricInChart4 g_ext B.c q 0 ν) w +
            pderiv4 0 (fun q => cMetricInChart4 g_ext B.c q μ ν) w -
            pderiv4 ν (fun q => cMetricInChart4 g_ext B.c q μ 0) w)| :=
        le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum fun μ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ μ : Fin 4, ∑ ν : Fin 4,
          |u μ| * |x_vec ν| * (3 * extMetricDerivSum4 g_ext B.c w) := by
        refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
        rw [abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        have h1 := hdg_le μ 0 ν
        have h2 := hdg_le 0 μ ν
        have h3 := hdg_le ν μ 0
        have habs : |pderiv4 μ (fun q => cMetricInChart4 g_ext B.c q 0 ν) w +
            pderiv4 0 (fun q => cMetricInChart4 g_ext B.c q μ ν) w -
            pderiv4 ν (fun q => cMetricInChart4 g_ext B.c q μ 0) w| ≤
          |pderiv4 μ (fun q => cMetricInChart4 g_ext B.c q 0 ν) w| +
            |pderiv4 0 (fun q => cMetricInChart4 g_ext B.c q μ ν) w| +
            |pderiv4 ν (fun q => cMetricInChart4 g_ext B.c q μ 0) w| := by
          refine le_trans (abs_sub _ _) (add_le_add (abs_add_le _ _) le_rfl)
        linarith
    _ = 3 * (∑ μ : Fin 4, |u μ|) * (∑ ν : Fin 4, |x_vec ν|) *
          extMetricDerivSum4 g_ext B.c w := by
        simp only [Fin.sum_univ_four]; ring

/-- Nonnegativity of `γ⁻¹` quadratic form and `mat2NormSq` at any target point of `collarChart4`
via Sylvester's completing-the-square identity (`γ_{00} > 0` and `det γ > 0`). -/
lemma sph_mat2Inv_pos_semidef
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {z : Vec4} (hz_t : z ∈ (collarChart4 H i).target) :
    0 < (γ_mat2 H i z).det ∧
    (∀ v : Fin 2 → ℝ,
      0 ≤ ∑ a : Fin 2, ∑ b : Fin 2,
        TruthMines.StrongCosmicCensorship.mat2Inv (γ_mat2 H i z) a b * v a * v b) ∧
    (∀ S : Matrix (Fin 2) (Fin 2) ℝ,
      0 ≤ TruthMines.StrongCosmicCensorship.mat2NormSq (γ_mat2 H i z) S) := by
  have hg00 : 0 < γ_chart H i z 0 0 := γ_chart_zero_zero_pos H i hz_t
  have hdet_raw : 0 < γ_chart H i z 0 0 * γ_chart H i z 1 1 -
      (γ_chart H i z 0 1) ^ 2 := γ_chart_det_pos H i hz_t
  have hsym : γ_chart H i z 1 0 = γ_chart H i z 0 1 := γ_chart_symm H i z 1 0
  have hdet_eq : (γ_mat2 H i z).det =
      γ_chart H i z 0 0 * γ_chart H i z 1 1 - (γ_chart H i z 0 1) ^ 2 := by
    rw [Matrix.det_fin_two]; dsimp [γ_mat2]; rw [hsym]; ring
  have hdet_eq' : (Matrix.of (γ_chart H i z)).det =
      γ_chart H i z 0 0 * γ_chart H i z 1 1 - (γ_chart H i z 0 1) ^ 2 := hdet_eq
  have hdet_pos : 0 < (γ_mat2 H i z).det := hdet_eq.symm ▸ hdet_raw
  refine ⟨hdet_pos, fun v => ?_, fun S => ?_⟩
  · have hid : (∑ a : Fin 2, ∑ b : Fin 2,
        TruthMines.StrongCosmicCensorship.mat2Inv (γ_mat2 H i z) a b * v a * v b) =
      ((γ_mat2 H i z).det * (v 0) ^ 2 +
        (γ_chart H i z 0 0 * v 1 - γ_chart H i z 0 1 * v 0) ^ 2) /
      ((γ_mat2 H i z).det * γ_chart H i z 0 0) := by
      unfold TruthMines.StrongCosmicCensorship.mat2Inv
      simp only [Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.of_apply,
        γ_mat2, hdet_eq', hsym]
      have hd_ne : γ_chart H i z 0 0 * γ_chart H i z 1 1 - (γ_chart H i z 0 1) ^ 2 ≠ 0 :=
        hdet_raw.ne'
      field_simp [hd_ne, hg00.ne']; ring
    rw [hid]
    positivity
  · have hid : TruthMines.StrongCosmicCensorship.mat2NormSq (γ_mat2 H i z) S =
      (((γ_mat2 H i z).det) ^ 2 * (S 0 0) ^ 2 +
        (γ_mat2 H i z).det * (-γ_chart H i z 0 1 * S 0 0 + γ_chart H i z 0 0 * S 0 1) ^ 2 +
        (γ_mat2 H i z).det * (-γ_chart H i z 0 1 * S 0 0 + γ_chart H i z 0 0 * S 1 0) ^ 2 +
        ((γ_chart H i z 0 1) ^ 2 * S 0 0 - γ_chart H i z 0 0 * γ_chart H i z 0 1 * S 0 1 -
          γ_chart H i z 0 0 * γ_chart H i z 0 1 * S 1 0 +
          (γ_chart H i z 0 0) ^ 2 * S 1 1) ^ 2) /
      ((γ_mat2 H i z).det * γ_chart H i z 0 0) ^ 2 := by
      unfold TruthMines.StrongCosmicCensorship.mat2NormSq TruthMines.StrongCosmicCensorship.mat2Inv
      simp only [Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.of_apply,
        γ_mat2, hdet_eq', hsym]
      have hd_ne : γ_chart H i z 0 0 * γ_chart H i z 1 1 - (γ_chart H i z 0 1) ^ 2 ≠ 0 :=
        hdet_raw.ne'
      field_simp [hd_ne, hg00.ne']; ring
    rw [hid]
    positivity

/-- Smoothness (`ContDiffAt ℝ ⊤`) of all spherical screen-current fields on
`collarTransitionPhi4 B H i '' collarUnderGraphOpen4 B H i`. -/
lemma contDiffAt_sphCurrent_fields4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {z : Vec4} (hz_img : z ∈ collarTransitionPhi4 B H i '' collarUnderGraphOpen4 B H i) :
    (∀ α : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun r => sphVel4 B H i r α) z) ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (sphLapseBT4 B H i) z ∧
    (∀ A : Fin 2, ContDiffAt ℝ (⊤ : ℕ∞) (fun r => sphBoostZ4 B H i r A) z) ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (sphBoostQ4 B H i) z ∧
    (∀ C : Fin 2, ContDiffAt ℝ (⊤ : ℕ∞) (fun r => sphBoostR4 B H i r C) z) ∧
    (∀ A D : Fin 2, ContDiffAt ℝ (⊤ : ℕ∞) (fun r => sphShearC4 H i r A D) z) ∧
    (∀ A C : Fin 2, ContDiffAt ℝ (⊤ : ℕ∞) (fun r => sphEndoQ04 H i r A C) z) ∧
    (∀ A : Fin 2, ContDiffAt ℝ (⊤ : ℕ∞) (fun r => sphCoeffXi4 B H i r A) z) ∧
    (∀ α : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun r => sphCurrentU4 B H i r α) z) ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (sphDensity4 H i) z := by
  obtain ⟨hU_open, hV_open, _, hV_sub, _, hleft, _, _, hΦ_smooth, hΦ_inv_smooth, _, hpos_time⟩ :=
    collarTransitionPhi4_properties hc0 B H i
  obtain ⟨w, hw, rfl⟩ := hz_img
  let Φ := collarTransitionPhi4 B H i
  let Φ_inv := collarTransitionPhiInv4 B H i
  have hz_img' : Φ w ∈ Φ '' collarUnderGraphOpen4 B H i := ⟨w, hw, rfl⟩
  have hz_t : Φ w ∈ (collarChart4 H i).target := hV_sub hz_img'
  have hΦ_inv_cd : ContDiffAt ℝ (⊤ : ℕ∞) Φ_inv (Φ w) :=
    hΦ_inv_smooth.contDiffAt (hV_open.mem_nhds hz_img')
  have hΦ_cd : ContDiffAt ℝ (⊤ : ℕ∞) Φ w :=
    hΦ_smooth.contDiffAt (hU_open.mem_nhds hw)
  have hΦ_inv_w : Φ_inv (Φ w) = w := hleft w hw
  have hvel_cd : ∀ α : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun r => sphVel4 B H i r α) (Φ w) := by
    intro α
    have hα : ContDiffAt ℝ (⊤ : ℕ∞) (fun q => Φ q α) w :=
      (EuclideanSpace.proj α : Vec4 →L[ℝ] ℝ).contDiff.contDiffAt.comp w hΦ_cd
    have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun q => pderiv4 0 (fun s => Φ s α) q) (Φ_inv (Φ w)) := by
      rw [hΦ_inv_w]; exact contDiffAt_pderiv4_top hα
    exact hp.comp (Φ w) hΦ_inv_cd
  have hΩ_cd : ContDiffAt ℝ (⊤ : ℕ∞) (Ω_chart H i) (Φ w) := contDiffAt_Ω_chart H i hz_t
  have hγ_cd : ∀ A D : Fin 2, ContDiffAt ℝ (⊤ : ℕ∞) (fun r => γ_chart H i r A D) (Φ w) :=
    fun A D => contDiffAt_γ_chart H i A D hz_t
  have hbv_cd : ∀ A : Fin 2, ContDiffAt ℝ (⊤ : ℕ∞) (fun r => bv_chart H i r A) (Φ w) :=
    fun A => contDiffAt_bv_chart_coord H i A hz_t
  have hχ_cd : ∀ A D : Fin 2, ContDiffAt ℝ (⊤ : ℕ∞) (fun r => χ_chart H i r A D) (Φ w) :=
    fun A D => contDiffAt_χ_chart H i hz_t A D
  have hΩ_pos : 0 < Ω_chart H i (Φ w) := Ω_chart_pos H i hz_t
  have hv1_pos : 0 < sphVel4 B H i (Φ w) 1 := by
    dsimp [sphVel4, Φ]; rw [hleft w hw]; exact (hpos_time w hw).2
  have hbT_pos : 0 < sphLapseBT4 B H i (Φ w) := by
    unfold sphLapseBT4; positivity
  have hbT_cd : ContDiffAt ℝ (⊤ : ℕ∞) (sphLapseBT4 B H i) (Φ w) :=
    ((contDiffAt_const.mul hΩ_cd).mul (hvel_cd 1))
  have htv_cd : ∀ A : Fin 2, ContDiffAt ℝ (⊤ : ℕ∞) (fun r => sphTildeVel4 B H i r A) (Φ w) :=
    fun A => (hvel_cd (angIdx4 A)).sub ((hbv_cd A).mul (hvel_cd 1))
  have hcov_cd : ∀ A : Fin 2, ContDiffAt ℝ (⊤ : ℕ∞) (fun r => sphCovW4 B H i r A) (Φ w) :=
    fun A => ContDiffAt.sum fun D _ => (hγ_cd A D).mul (htv_cd D)
  have hZ_cd : ∀ A : Fin 2, ContDiffAt ℝ (⊤ : ℕ∞) (fun r => sphBoostZ4 B H i r A) (Φ w) :=
    fun A => (hcov_cd A).div hbT_cd hbT_pos.ne'
  obtain ⟨hdet_pos, hq_psd, hnsq_psd⟩ := sph_mat2Inv_pos_semidef H i hz_t
  have hdet_fn : (fun r => (γ_mat2 H i r).det) =
      fun r => γ_chart H i r 0 0 * γ_chart H i r 1 1 - γ_chart H i r 0 1 * γ_chart H i r 1 0 := by
    ext r; exact Matrix.det_fin_two (γ_mat2 H i r)
  have hdet_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => (γ_mat2 H i r).det) (Φ w) := by
    rw [hdet_fn]
    exact ((hγ_cd 0 0).mul (hγ_cd 1 1)).sub ((hγ_cd 0 1).mul (hγ_cd 1 0))
  have hγi_cd : ∀ A D : Fin 2, ContDiffAt ℝ (⊤ : ℕ∞)
      (fun r => TruthMines.StrongCosmicCensorship.mat2Inv (γ_mat2 H i r) A D) (Φ w) := by
    intro A D
    have hnum : ContDiffAt ℝ (⊤ : ℕ∞) (fun r =>
        if A = 0 then (if D = 0 then γ_chart H i r 1 1 else -γ_chart H i r 0 1)
        else (if D = 0 then -γ_chart H i r 1 0 else γ_chart H i r 0 0)) (Φ w) := by
      fin_cases A <;> fin_cases D <;> dsimp
      · exact hγ_cd 1 1
      · exact (hγ_cd 0 1).neg
      · exact (hγ_cd 1 0).neg
      · exact hγ_cd 0 0
    have hfn : (fun r => TruthMines.StrongCosmicCensorship.mat2Inv (γ_mat2 H i r) A D) =
        fun r => ((γ_mat2 H i r).det)⁻¹ *
          (if A = 0 then (if D = 0 then γ_chart H i r 1 1 else -γ_chart H i r 0 1)
           else (if D = 0 then -γ_chart H i r 1 0 else γ_chart H i r 0 0)) := by
      ext r; rfl
    rw [hfn]
    exact (hdet_cd.inv hdet_pos.ne').mul hnum
  have hQ_cd : ContDiffAt ℝ (⊤ : ℕ∞) (sphBoostQ4 B H i) (Φ w) :=
    ContDiffAt.sum fun C _ => ContDiffAt.sum fun D _ =>
      ((hγi_cd C D).mul (hZ_cd C)).mul (hZ_cd D)
  have h1q_pos : 0 < 1 + sphBoostQ4 B H i (Φ w) :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (hq_psd (sphBoostZ4 B H i (Φ w))))
  have hR_cd : ∀ C : Fin 2, ContDiffAt ℝ (⊤ : ℕ∞) (fun r => sphBoostR4 B H i r C) (Φ w) := by
    intro C
    have hnum : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun r => ∑ D : Fin 2,
          TruthMines.StrongCosmicCensorship.mat2Inv (γ_mat2 H i r) C D *
            sphBoostZ4 B H i r D) (Φ w) :=
      ContDiffAt.sum fun D _ => (hγi_cd C D).mul (hZ_cd D)
    have hden : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => Real.sqrt (1 + sphBoostQ4 B H i r)) (Φ w) :=
      (contDiffAt_const.add hQ_cd).sqrt h1q_pos.ne'
    exact hnum.div hden (Real.sqrt_pos.mpr h1q_pos).ne'
  have hC_cd : ∀ A D : Fin 2, ContDiffAt ℝ (⊤ : ℕ∞) (fun r => sphShearC4 H i r A D) (Φ w) :=
    fun A D => contDiffAt_const.mul (hχ_cd A D)
  have hnsq_cd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun r => TruthMines.StrongCosmicCensorship.mat2NormSq (γ_mat2 H i r) (sphShearC4 H i r))
      (Φ w) :=
    ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
      ContDiffAt.sum fun c _ => ContDiffAt.sum fun d _ =>
        (((hγi_cd a c).mul (hγi_cd b d)).mul (hC_cd a b)).mul (hC_cd c d)
  have h1c_pos : 0 < 1 + TruthMines.StrongCosmicCensorship.mat2NormSq
      (γ_mat2 H i (Φ w)) (sphShearC4 H i (Φ w)) :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (hnsq_psd (sphShearC4 H i (Φ w))))
  have hQ0_cd : ∀ A C : Fin 2, ContDiffAt ℝ (⊤ : ℕ∞) (fun r => sphEndoQ04 H i r A C) (Φ w) := by
    intro A C
    have hnum : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun r => -(∑ D : Fin 2,
          TruthMines.StrongCosmicCensorship.mat2Inv (γ_mat2 H i r) A D *
            sphShearC4 H i r D C)) (Φ w) :=
      (ContDiffAt.sum fun D _ => (hγi_cd A D).mul (hC_cd D C)).neg
    have hden : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun r => Real.sqrt (1 +
          TruthMines.StrongCosmicCensorship.mat2NormSq (γ_mat2 H i r) (sphShearC4 H i r))) (Φ w) :=
      (contDiffAt_const.add hnsq_cd).sqrt h1c_pos.ne'
    exact hnum.div hden (Real.sqrt_pos.mpr h1c_pos).ne'
  have hXi_cd : ∀ A : Fin 2, ContDiffAt ℝ (⊤ : ℕ∞) (fun r => sphCoeffXi4 B H i r A) (Φ w) :=
    fun A => ContDiffAt.sum fun C _ => (hQ0_cd A C).mul (hR_cd C)
  have hSL_cd : ∀ A : Fin 2, ∀ α : Fin 4,
      ContDiffAt ℝ (⊤ : ℕ∞) (fun r => sphScreenLift4 B H i r A α) (Φ w) := by
    intro A α
    fin_cases α <;> dsimp [sphScreenLift4]
    · exact hZ_cd A
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact contDiffAt_const
  have hU_cd : ∀ α : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun r => sphCurrentU4 B H i r α) (Φ w) :=
    fun α => ContDiffAt.sum fun A _ => (hXi_cd A).mul (hSL_cd A α)
  have hρ_cd : ContDiffAt ℝ (⊤ : ℕ∞) (sphDensity4 H i) (Φ w) :=
    ((contDiffAt_const.mul hΩ_cd).mul (hdet_cd.sqrt hdet_pos.ne'))
  exact ⟨hvel_cd, hbT_cd, hZ_cd, hQ_cd, hR_cd, hC_cd, hQ0_cd, hXi_cd, hU_cd, hρ_cd⟩

set_option maxHeartbeats 1600000 in
private lemma sph_koszul5_poly_id
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {z : Vec4} (hz_t : z ∈ (collarChart4 H i).target)
    (hv1_ne : sphVel4 B H i z 1 ≠ 0) (A D : Fin 2) :
    let G : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := fun z' =>
      sphericalDoubleNullMat4 (Ω_chart H i z') (γ_chart H i z') (bv_chart H i z')
    let K5 := ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
      sphScreenLift4 B H i z A α * sphVel4 B H i z β * sphScreenLift4 B H i z D γ *
        (pderiv4 β (fun z' => G z' α γ) z -
          pderiv4 γ (fun z' => G z' α β) z -
          pderiv4 α (fun z' => G z' γ β) z)
    Ω_chart H i z * sphLapseBT4 B H i z *
        (K5 - sphLapseBT4 B H i z * χ_chart H i z A D) =
      Ω_chart H i z * sphLapseBT4 B H i z *
        pderiv4 0 (fun r => γ_chart H i r A D) z * sphVel4 B H i z 0 +
      Ω_chart H i z * sphLapseBT4 B H i z *
        (∑ E : Fin 2,
          (pderiv4 (angIdx4 E) (fun r => γ_chart H i r A D) z -
            pderiv4 (angIdx4 D) (fun r => γ_chart H i r A E) z -
            pderiv4 (angIdx4 A) (fun r => γ_chart H i r E D) z) *
          sphTildeVel4 B H i z E) +
      sphLapseBT4 B H i z *
        (pderiv4 (angIdx4 A) (Ω_chart H i) z * sphCovW4 B H i z D +
          pderiv4 (angIdx4 D) (Ω_chart H i) z * sphCovW4 B H i z A) +
      (sphLapseBT4 B H i z / 2) *
        (sphCovW4 B H i z D *
          (pderiv4 0 (fun r => bv_chart H i r 0) z * γ_chart H i z A 0 +
            pderiv4 0 (fun r => bv_chart H i r 1) z * γ_chart H i z A 1) +
         sphCovW4 B H i z A *
          (pderiv4 0 (fun r => bv_chart H i r 0) z * γ_chart H i z D 0 +
            pderiv4 0 (fun r => bv_chart H i r 1) z * γ_chart H i z D 1)) -
      Ω_chart H i z *
        (sphCovW4 B H i z D *
          (pderiv4 0 (fun r => γ_chart H i r A 0) z * sphTildeVel4 B H i z 0 +
            pderiv4 0 (fun r => γ_chart H i r A 1) z * sphTildeVel4 B H i z 1) +
         sphCovW4 B H i z A *
          (pderiv4 0 (fun r => γ_chart H i r D 0) z * sphTildeVel4 B H i z 0 +
            pderiv4 0 (fun r => γ_chart H i r D 1) z * sphTildeVel4 B H i z 1)) +
      2 * pderiv4 0 (Ω_chart H i) z * sphCovW4 B H i z A * sphCovW4 B H i z D := by
  intro G K5
  have hΩ_ne : Ω_chart H i z ≠ 0 := (Ω_chart_pos H i hz_t).ne'
  have hγ10 : γ_chart H i z 1 0 = γ_chart H i z 0 1 := γ_chart_symm H i z 1 0
  have hdγ10 : ∀ σ : Fin 4,
      pderiv4 σ (fun r => γ_chart H i r 1 0) z = pderiv4 σ (fun r => γ_chart H i r 0 1) z := by
    intro σ
    have hfn : (fun r => γ_chart H i r 1 0) = fun r => γ_chart H i r 0 1 := by
      ext r; exact γ_chart_symm H i r 1 0
    rw [hfn]
  have hdG_eq : ∀ σ α β : Fin 4,
      pderiv4 σ (fun z' => G z' α β) z = sphDoubleNullDerivMat4 H i σ z α β :=
    fun σ α β => pderiv4_sphericalDoubleNullMat4 H i hz_t σ α β
  have hd1γ_eq : ∀ E F : Fin 2,
      pderiv4 1 (fun r => γ_chart H i r E F) z =
        2 * Ω_chart H i z * χ_chart H i z E F -
        (bv_chart H i z 0 * pderiv4 2 (fun r => γ_chart H i r E F) z +
         bv_chart H i z 1 * pderiv4 3 (fun r => γ_chart H i r E F) z +
         (pderiv4 (angIdx4 E) (fun r => bv_chart H i r 0) z * γ_chart H i z 0 F +
          pderiv4 (angIdx4 E) (fun r => bv_chart H i r 1) z * γ_chart H i z 1 F) +
         (pderiv4 (angIdx4 F) (fun r => bv_chart H i r 0) z * γ_chart H i z E 0 +
          pderiv4 (angIdx4 F) (fun r => bv_chart H i r 1) z * γ_chart H i z E 1)) :=
    fun E F => pderiv4_one_γ_chart_eq_χ_chart H i hz_t E F
  have hv2_eq : sphVel4 B H i z 2 =
      sphTildeVel4 B H i z 0 + bv_chart H i z 0 * sphVel4 B H i z 1 := by
    unfold sphTildeVel4 angIdx4; simp
  have hv3_eq : sphVel4 B H i z 3 =
      sphTildeVel4 B H i z 1 + bv_chart H i z 1 * sphVel4 B H i z 1 := by
    unfold sphTildeVel4 angIdx4; simp
  dsimp only [K5]
  fin_cases A <;> fin_cases D <;>
    (simp only [sphScreenLift4, sphBoostZ4, sphCovW4, sphLapseBT4,
        Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, mul_one]
     simp only [hdG_eq, sphDoubleNullDerivMat4, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
     simp only [hd1γ_eq, angIdx4, Fin.isValue, ↓reduceIte, Fin.reduceEq, hγ10, hdγ10,
        hv2_eq, hv3_eq]
     field_simp [hΩ_ne, hv1_ne]; ring)

set_option maxHeartbeats 3200000 in
/-- The four zero-`∂_v Ω_sq` / zero-`∂_v b_v` Koszul bounds on any compact `(u, y)` strip inside
`collarUnderGraphOpen4 B H i`:
1. Vertical-ray lapse ODE bound `|∂_0 (b_T ∘ Φ) w| ≤ C_kosz * b_T * (v_0 + v_1 + extMetricDerivSum4)`;
2. Boost covector norm `|Z_A| ≤ C_kosz * √q`;
3. Screen-lift lapse derivative `|sphDirDeriv4 (S̃_A z) b_T z| ≤ C_kosz * b_T * (1 + √q + extMetricDerivSum4)`;
4. Null-generator boost derivative `|pderiv4 0 (Z · A) z| ≤ C_kosz * (1 + √q + extMetricDerivSum4)`;
5. Transverse shear-boost Koszul equation
   `|sphDirDeriv4 (S̃_A z) (Z · D) z + sphShearC4 H i z A D| ≤
      C_kosz * (1 + (b_T z)⁻¹ ^ 2 + q z + (b_T z)⁻¹ * extMetricDerivSum4)`. -/
lemma sph_four_koszul_bounds4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {c_0 c_γ C_H : ℝ}
    (hc0_pos : 0 < c_0) (hc0_le : c_0 ≤ C_H) (hcγ_pos : 0 < c_γ) (hcγ_le : c_γ ≤ C_H) :
    ∃ C_kosz : ℝ, 0 < C_kosz ∧
      ∀ w ∈ collarUnderGraphOpen4 B H i,
        let Φ := collarTransitionPhi4 B H i
        let z := Φ w
        c_0 ≤ Ω_chart H i z → Ω_chart H i z ≤ C_H →
        (∀ v : Fin 2 → ℝ,
          c_γ * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ A : Fin 2, ∑ D : Fin 2, γ_chart H i z A D * v A * v D ∧
          ∑ A : Fin 2, ∑ D : Fin 2, γ_chart H i z A D * v A * v D ≤ C_H * (v 0 ^ 2 + v 1 ^ 2)) →
        (∀ A : Fin 2,
          |bv_chart H i z A| ≤ C_H ∧
          |pderiv4 0 (fun r => bv_chart H i r A) z| ≤ C_H ∧
          ∀ D : Fin 2, |pderiv4 (angIdx4 D) (fun r => bv_chart H i r A) z| ≤ C_H) →
        (|pderiv4 0 (Ω_chart H i) z| ≤ C_H ∧
          ∀ A : Fin 2, |pderiv4 (angIdx4 A) (Ω_chart H i) z| ≤ C_H) →
        (∀ A D : Fin 2,
          |pderiv4 0 (fun r => γ_chart H i r A D) z| ≤ C_H ∧
          ∀ E : Fin 2, |pderiv4 (angIdx4 E) (fun r => γ_chart H i r A D) z| ≤ C_H) →
        (|pderiv4 0 (fun q => sphLapseBT4 B H i (Φ q)) w| ≤
          C_kosz * sphLapseBT4 B H i z *
            (sphVel4 B H i z 0 + sphVel4 B H i z 1 + extMetricDerivSum4 g_ext B.c w)) ∧
        (∀ A : Fin 2, |sphBoostZ4 B H i z A| ≤ C_kosz * Real.sqrt (sphBoostQ4 B H i z)) ∧
        (∀ A : Fin 2,
          |sphDirDeriv4 (sphScreenLift4 B H i z A) (sphLapseBT4 B H i) z| ≤
            C_kosz * sphLapseBT4 B H i z *
              (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w)) ∧
        (∀ A : Fin 2,
          |pderiv4 0 (fun r => sphBoostZ4 B H i r A) z| ≤
            C_kosz * (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w)) ∧
        (∀ A D : Fin 2,
          |sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphBoostZ4 B H i r D) z +
            sphShearC4 H i z A D| ≤
            C_kosz * (1 + (sphLapseBT4 B H i z)⁻¹ ^ 2 + sphBoostQ4 B H i z +
              (sphLapseBT4 B H i z)⁻¹ * extMetricDerivSum4 g_ext B.c w)) := by
  obtain ⟨hU_open, hV_open, _, hV_sub, _, hleft, hright, _, hΦ_smooth, hΦ_inv_smooth, _, hpos_time⟩ :=
    collarTransitionPhi4_properties hc0 B H i
  obtain ⟨c_g00, C_g00, c_jac, C_jac, C_obs, hc_g00_pos, hcC_g00, _, _, hC_obs_pos, hobs_all⟩ :=
    sph_observer_and_jacobian_bounds4 hc0 B H i hc0_pos hc0_le hcγ_pos hcγ_le
  have hCH_pos : 0 < C_H := lt_of_lt_of_le hc0_pos hc0_le
  have hC_g00_pos : 0 < C_g00 := lt_of_lt_of_le hc_g00_pos hcC_g00
  let C_Z : ℝ := 4 * C_H / Real.sqrt c_γ + 1
  let C_tv : ℝ := (Real.sqrt c_γ)⁻¹ + 1
  let C_tv01 : ℝ := Real.sqrt (2 * c_γ⁻¹ * C_H) + 1
  let C_1 : ℝ := 2 * C_H / c_0 + 8 * C_H ^ 2 * C_tv01 / c_0 + 4 * C_H * c_γ⁻¹ + 3 * C_obs + 1
  let C_34 : ℝ := C_H / c_0 + 2 * C_H ^ 2 / c_0 + 2 * C_H * C_tv + 8 * C_H ^ 2 * C_tv / c_0 +
    3 * C_obs ^ 2 + 1
  let C_5 : ℝ := C_H * C_g00 + C_H + 6 * C_H * C_tv + 2 * C_H * C_Z / c_0 +
    4 * C_H ^ 2 * C_Z / c_0 + 4 * C_H * C_Z * C_tv + 2 * C_H * C_Z ^ 2 / c_0 +
    3 * C_obs ^ 2 + 1
  let C_kosz : ℝ := C_Z + C_1 + C_34 + C_5 + 1
  have hCZ_pos : 0 < C_Z := by dsimp [C_Z]; positivity
  have hCtv_pos : 0 < C_tv := by dsimp [C_tv]; positivity
  have hCtv01_pos : 0 < C_tv01 := by dsimp [C_tv01]; positivity
  have hC1_pos : 0 < C_1 := by dsimp [C_1]; positivity
  have hC34_pos : 0 < C_34 := by dsimp [C_34]; positivity
  have hC5_pos : 0 < C_5 := by dsimp [C_5]; positivity
  have hCk_pos : 0 < C_kosz := by dsimp [C_kosz]; positivity
  refine ⟨C_kosz, hCk_pos, ?_⟩
  intro w hw Φ z hΩ_lo hΩ_hi hγ_b hbv_b hdΩ_b hdγ_b
  let Φ_inv := collarTransitionPhiInv4 B H i
  let G : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := fun z' =>
    sphericalDoubleNullMat4 (Ω_chart H i z') (γ_chart H i z') (bv_chart H i z')
  have hz_img : z ∈ Φ '' collarUnderGraphOpen4 B H i := ⟨w, hw, rfl⟩
  have hz_t : z ∈ (collarChart4 H i).target := hV_sub hz_img
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  obtain ⟨_, hbT_cd, hZ_cd, _, _, _, _, _, _, _⟩ :=
    contDiffAt_sphCurrent_fields4 hc0 B H i hz_img
  obtain ⟨hbT_pos, hq_nn, _, hg00_hi, htv_le_q, htv_le_v0, _, _, hobs_P, _, hobs_S⟩ :=
    hobs_all w hw hΩ_lo hΩ_hi hγ_b
  have hγ_sym : (γ_mat2 H i z).IsSymm := by
    ext A D; simp [γ_mat2, Matrix.transpose_apply, γ_chart_symm H i z D A]
  obtain ⟨_, _, hγ_entry, _, _, _, _, _, _, hγi_quad⟩ :=
    TruthMines.StrongCosmicCensorship.mat2Inv_properties hγ_sym hcγ_pos hcγ_le hγ_b
  have hΩ_pos : 0 < Ω_chart H i z := lt_of_lt_of_le hc0_pos hΩ_lo
  have hvel_eq : ∀ α : Fin 4, sphVel4 B H i z α = pderiv4 0 (fun q => Φ q α) w := by
    intro α; dsimp [sphVel4, z, Φ, Φ_inv]; rw [hleft w hw]
  have hv0_pos : 0 < sphVel4 B H i z 0 := by rw [hvel_eq 0]; exact (hpos_time w hw).1
  have hv1_pos : 0 < sphVel4 B H i z 1 := by rw [hvel_eq 1]; exact (hpos_time w hw).2
  have hv1_eq : sphVel4 B H i z 1 = sphLapseBT4 B H i z / (2 * Ω_chart H i z) := by
    unfold sphLapseBT4; field_simp [hΩ_pos.ne']
  have hv1_le_bT : sphVel4 B H i z 1 ≤ (2 * c_0)⁻¹ * sphLapseBT4 B H i z := by
    rw [hv1_eq, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (by positivity) (by linarith)) hbT_pos.le
  have hdg_ext_nn : 0 ≤ extMetricDerivSum4 g_ext B.c w :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      abs_nonneg _
  -- Bound |Z_A| ≤ C_Z * √q
  have hZ_bound : ∀ A : Fin 2,
      |sphBoostZ4 B H i z A| ≤ C_Z * Real.sqrt (sphBoostQ4 B H i z) := by
    intro A
    have hlow := (hγi_quad (sphBoostZ4 B H i z)).2.2.1
    have hsqA : (sphBoostZ4 B H i z A) ^ 2 ≤
        (sphBoostZ4 B H i z 0) ^ 2 + (sphBoostZ4 B H i z 1) ^ 2 := by
      fin_cases A <;> simp [sq_nonneg]
    have h1 : (sphBoostZ4 B H i z A) ^ 2 ≤
        (16 * C_H ^ 2 / c_γ) * sphBoostQ4 B H i z := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hcγ_pos]
      have hm := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 16 * C_H ^ 2)
      have hlhs : (16 * C_H ^ 2) * ((c_γ / (16 * C_H ^ 2)) *
          ((sphBoostZ4 B H i z 0) ^ 2 + (sphBoostZ4 B H i z 1) ^ 2)) =
          ((sphBoostZ4 B H i z 0) ^ 2 + (sphBoostZ4 B H i z 1) ^ 2) * c_γ := by
        field_simp [hCH_pos.ne']
      rw [hlhs] at hm
      exact le_trans (mul_le_mul_of_nonneg_right hsqA hcγ_pos.le) hm
    have hrt := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
      show (16 * C_H ^ 2 : ℝ) = (4 * C_H) ^ 2 by ring,
      Real.sqrt_sq (by positivity)] at hrt
    refine hrt.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    dsimp [C_Z]; linarith
  have hZ_bound_Ck : ∀ A : Fin 2,
      |sphBoostZ4 B H i z A| ≤ C_kosz * Real.sqrt (sphBoostQ4 B H i z) := by
    intro A
    refine (hZ_bound A).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    dsimp [C_kosz]; linarith
  -- Bound |tv_A| ≤ C_tv * b_T * √q and |tv_A| ≤ C_tv01 * (v_0 + v_1)
  have htv_bound_q : ∀ A : Fin 2,
      |sphTildeVel4 B H i z A| ≤
        C_tv * sphLapseBT4 B H i z * Real.sqrt (sphBoostQ4 B H i z) := by
    intro A
    have hsqA : (sphTildeVel4 B H i z A) ^ 2 ≤
        (sphTildeVel4 B H i z 0) ^ 2 + (sphTildeVel4 B H i z 1) ^ 2 := by
      fin_cases A <;> simp [sq_nonneg]
    have h1 := le_trans hsqA htv_le_q
    have hrt := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (inv_nonneg.mpr hcγ_pos.le), Real.sqrt_inv,
      Real.sqrt_sq hbT_pos.le] at hrt
    refine hrt.trans ?_
    have hle : (Real.sqrt c_γ)⁻¹ ≤ C_tv := by dsimp [C_tv]; linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle hbT_pos.le) (Real.sqrt_nonneg _)
  have htv_bound_01 : ∀ A : Fin 2,
      |sphTildeVel4 B H i z A| ≤ C_tv01 * (sphVel4 B H i z 0 + sphVel4 B H i z 1) := by
    intro A
    have hsqA : (sphTildeVel4 B H i z A) ^ 2 ≤
        (sphTildeVel4 B H i z 0) ^ 2 + (sphTildeVel4 B H i z 1) ^ 2 := by
      fin_cases A <;> simp [sq_nonneg]
    have hbT_hi : sphLapseBT4 B H i z ≤ 2 * C_H * sphVel4 B H i z 1 := by
      unfold sphLapseBT4; nlinarith
    have h2v : 2 * sphVel4 B H i z 1 * sphVel4 B H i z 0 ≤
        (sphVel4 B H i z 0 + sphVel4 B H i z 1) ^ 2 := by
      nlinarith [sq_nonneg (sphVel4 B H i z 0), sq_nonneg (sphVel4 B H i z 1)]
    have h1 : (sphTildeVel4 B H i z A) ^ 2 ≤
        (2 * c_γ⁻¹ * C_H) * (sphVel4 B H i z 0 + sphVel4 B H i z 1) ^ 2 := by
      calc (sphTildeVel4 B H i z A) ^ 2
          ≤ 2 * c_γ⁻¹ * sphLapseBT4 B H i z * sphVel4 B H i z 0 := le_trans hsqA htv_le_v0
        _ ≤ 2 * c_γ⁻¹ * (2 * C_H * sphVel4 B H i z 1) * sphVel4 B H i z 0 := by
            have hc : 0 ≤ 2 * c_γ⁻¹ := by positivity
            nlinarith
        _ = (2 * c_γ⁻¹ * C_H) * (2 * sphVel4 B H i z 1 * sphVel4 B H i z 0) := by ring
        _ ≤ (2 * c_γ⁻¹ * C_H) * (sphVel4 B H i z 0 + sphVel4 B H i z 1) ^ 2 :=
            mul_le_mul_of_nonneg_left h2v (by positivity)
    have hrt := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)] at hrt
    refine hrt.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    dsimp [C_tv01]; linarith
  -- Inverse-Jacobian pushback helper: u μ = ∑_β ∂_β Φ_inv^μ(z) * target_uch β => ∑_μ ∂_μ Φ^α(w) u_μ = target_uch α
  have hdelta : ∀ γ β : Fin 4,
      (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q γ) w *
        pderiv4 β (fun z' => Φ_inv z' ν) z) = if γ = β then 1 else 0 := by
    intro γ β
    have hd := TruthMines.StrongCosmicCensorship.pderiv4_comp_inv_eq_delta4
      hU_open hV_open (hΦ_smooth.of_le hle1) (hΦ_inv_smooth.of_le hle1)
      (Set.mapsTo_image Φ _) hleft hw γ β
    simpa only [← pderiv4_eq_bhu] using hd
  have hpush_uch : ∀ target_uch : Fin 4 → ℝ, ∀ α : Fin 4,
      (∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) w *
        (∑ β : Fin 4, pderiv4 β (fun z' => Φ_inv z' μ) z * target_uch β)) = target_uch α := by
    intro target_uch α
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hdelta]
    simp
  -- Symmetry helpers for γ_chart and its partial derivatives at z
  have hγ10 : γ_chart H i z 1 0 = γ_chart H i z 0 1 := γ_chart_symm H i z 1 0
  have hdγ10 : ∀ σ : Fin 4,
      pderiv4 σ (fun r => γ_chart H i r 1 0) z = pderiv4 σ (fun r => γ_chart H i r 0 1) z := by
    intro σ
    have hfn : (fun r => γ_chart H i r 1 0) = fun r => γ_chart H i r 0 1 := by
      ext r; exact γ_chart_symm H i r 1 0
    rw [hfn]
  have hdG_eq : ∀ σ α β : Fin 4,
      pderiv4 σ (fun z' => G z' α β) z = sphDoubleNullDerivMat4 H i σ z α β :=
    fun σ α β => pderiv4_sphericalDoubleNullMat4 H i hz_t σ α β
  have hd1γ_eq : ∀ E F : Fin 2,
      pderiv4 1 (fun r => γ_chart H i r E F) z =
        2 * Ω_chart H i z * χ_chart H i z E F -
        (bv_chart H i z 0 * pderiv4 2 (fun r => γ_chart H i r E F) z +
         bv_chart H i z 1 * pderiv4 3 (fun r => γ_chart H i r E F) z +
         (pderiv4 (angIdx4 E) (fun r => bv_chart H i r 0) z * γ_chart H i z 0 F +
          pderiv4 (angIdx4 E) (fun r => bv_chart H i r 1) z * γ_chart H i z 1 F) +
         (pderiv4 (angIdx4 F) (fun r => bv_chart H i r 0) z * γ_chart H i z E 0 +
          pderiv4 (angIdx4 F) (fun r => bv_chart H i r 1) z * γ_chart H i z E 1)) :=
    fun E F => pderiv4_one_γ_chart_eq_χ_chart H i hz_t E F
  have hv2_eq : sphVel4 B H i z 2 =
      sphTildeVel4 B H i z 0 + bv_chart H i z 0 * sphVel4 B H i z 1 := by
    unfold sphTildeVel4 angIdx4; simp
  have hv3_eq : sphVel4 B H i z 3 =
      sphTildeVel4 B H i z 1 + bv_chart H i z 1 * sphVel4 B H i z 1 := by
    unfold sphTildeVel4 angIdx4; simp
  -- Global pairing identity pair_v(P)(z') = -sphLapseBT4 z'
  let P_field : Vec4 → Fin 4 → ℝ := fun _ => ![(1 : ℝ), 0, 0, 0]
  have hP_diff : ∀ γ : Fin 4, DifferentiableAt ℝ (fun z' => P_field z' γ) z :=
    fun _ => differentiableAt_const _
  have hpair_P : (fun z' => ∑ α : Fin 4, ∑ γ : Fin 4,
      sphVel4 B H i z' α * G z' α γ * P_field z' γ) = fun z' => -sphLapseBT4 B H i z' := by
    ext z'
    simp only [G, P_field, sphLapseBT4, Fin.sum_univ_four, Fin.sum_univ_two, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, sphericalDoubleNullMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  -- Local pairing identity pair_v(S̃_D) =ᶠ[𝓝 z] 0
  let S_field : Fin 2 → Vec4 → Fin 4 → ℝ := fun D z' => sphScreenLift4 B H i z' D
  have hS_diff : ∀ (D : Fin 2) (γ : Fin 4), DifferentiableAt ℝ (fun z' => S_field D z' γ) z := by
    intro D γ
    fin_cases γ <;> dsimp [S_field, sphScreenLift4]
    · exact (hZ_cd D).differentiableAt (by simp)
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact differentiableAt_const _
  have hpair_S_dir0 : ∀ (u_vec : Fin 4 → ℝ) (D : Fin 2),
      sphDirDeriv4 u_vec
        (fun z' => ∑ α : Fin 4, ∑ γ : Fin 4, sphVel4 B H i z' α * G z' α γ * S_field D z' γ) z =
        0 := by
    intro u_vec D
    have hev : (fun z' => ∑ α : Fin 4, ∑ γ : Fin 4,
        sphVel4 B H i z' α * G z' α γ * S_field D z' γ) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hV_open.mem_nhds hz_img] with z' hz'
      obtain ⟨w', hw', rfl⟩ := hz'
      have hz'_t : Φ w' ∈ (collarChart4 H i).target := hV_sub ⟨w', hw', rfl⟩
      have hΩ' : 0 < Ω_chart H i (collarTransitionPhi4 B H i w') := Ω_chart_pos H i hz'_t
      have hv1' : 0 < sphVel4 B H i (collarTransitionPhi4 B H i w') 1 := by
        dsimp [sphVel4]; rw [hleft w' hw']; exact (hpos_time w' hw').2
      have hsym' : γ_chart H i (collarTransitionPhi4 B H i w') 1 0 =
          γ_chart H i (collarTransitionPhi4 B H i w') 0 1 :=
        γ_chart_symm H i (collarTransitionPhi4 B H i w') 1 0
      fin_cases D
      · dsimp only [Φ, G, S_field]
        simp only [sphScreenLift4, sphBoostZ4, sphCovW4, sphTildeVel4, sphLapseBT4,
          angIdx4, Fin.sum_univ_four, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.reduceEq,
          ↓reduceIte, sphericalDoubleNullMat4, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        try rw [hsym']
        field_simp [hΩ'.ne', hv1'.ne']; ring
      · dsimp only [Φ, G, S_field]
        simp only [sphScreenLift4, sphBoostZ4, sphCovW4, sphTildeVel4, sphLapseBT4,
          angIdx4, Fin.sum_univ_four, Fin.sum_univ_two, Fin.mk_one, Fin.isValue, Fin.reduceEq,
          ↓reduceIte, sphericalDoubleNullMat4, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        try rw [hsym']
        field_simp [hΩ'.ne', hv1'.ne']; ring
    unfold sphDirDeriv4 pderiv4
    have hfd : fderiv ℝ (fun z' => ∑ α : Fin 4, ∑ γ : Fin 4,
        sphVel4 B H i z' α * G z' α γ * S_field D z' γ) z = 0 := by
      rw [hev.fderiv_eq]; simp
    simp [hfd]
  -- Helper: sphDirDeriv4 u_vec (fun z' => -sphLapseBT4 z') z = -sphDirDeriv4 u_vec sphLapseBT4 z
  have hdir_neg_bT : ∀ u_vec : Fin 4 → ℝ,
      sphDirDeriv4 u_vec (fun z' => -sphLapseBT4 B H i z') z =
        -sphDirDeriv4 u_vec (sphLapseBT4 B H i) z := by
    intro u_vec
    have hd : fderiv ℝ (fun z' => -sphLapseBT4 B H i z') z =
        -fderiv ℝ (sphLapseBT4 B H i) z :=
      (hbT_cd.differentiableAt (by simp)).hasFDerivAt.neg.fderiv
    change (∑ σ : Fin 4, u_vec σ * fderiv ℝ (fun z' => -sphLapseBT4 B H i z') z (basisVec4 σ)) = _
    unfold sphDirDeriv4 pderiv4
    rw [hd]; simp [Fin.sum_univ_four]
  -- Helper: second term of master Koszul for W = P is 0, and for W = S̃_D is -b_T * dirDeriv(u_vec, Z_D)
  have hWderiv_P : ∀ u_vec : Fin 4 → ℝ,
      (∑ α : Fin 4, ∑ γ : Fin 4,
        sphVel4 B H i z α * G z α γ * sphDirDeriv4 u_vec (fun z' => P_field z' γ) z) = 0 := by
    intro u_vec
    have h0 : ∀ γ : Fin 4, sphDirDeriv4 u_vec (fun z' => P_field z' γ) z = 0 := by
      intro γ; unfold sphDirDeriv4 pderiv4; simp [P_field]
    simp [h0]
  have hWderiv_S : ∀ (u_vec : Fin 4 → ℝ) (D : Fin 2),
      (∑ α : Fin 4, ∑ γ : Fin 4,
        sphVel4 B H i z α * G z α γ * sphDirDeriv4 u_vec (fun z' => S_field D z' γ) z) =
        -sphLapseBT4 B H i z * sphDirDeriv4 u_vec (fun z' => sphBoostZ4 B H i z' D) z := by
    intro u_vec D
    have h1 : sphDirDeriv4 u_vec (fun z' => S_field D z' 1) z = 0 := by
      unfold sphDirDeriv4 pderiv4; simp [S_field, sphScreenLift4]
    have h2 : sphDirDeriv4 u_vec (fun z' => S_field D z' 2) z = 0 := by
      unfold sphDirDeriv4 pderiv4; simp [S_field, sphScreenLift4]
    have h3 : sphDirDeriv4 u_vec (fun z' => S_field D z' 3) z = 0 := by
      unfold sphDirDeriv4 pderiv4; simp [S_field, sphScreenLift4]
    have h0 : sphDirDeriv4 u_vec (fun z' => S_field D z' 0) z =
        sphDirDeriv4 u_vec (fun z' => sphBoostZ4 B H i z' D) z := rfl
    simp only [Fin.sum_univ_four, h0, h1, h2, h3, mul_zero, add_zero]
    simp only [G, sphLapseBT4, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      sphericalDoubleNullMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  -- Helper substituting u_target into koszul_master_dirDeriv4 while preserving local G, z, Φ_inv
  have hkm_subst : ∀ (u : Fin 4 → ℝ) (u_target : Fin 4 → ℝ)
      (W_field : Vec4 → Fin 4 → ℝ),
      (∀ γ : Fin 4, DifferentiableAt ℝ (fun z' => W_field z' γ) z) →
      (∀ α : Fin 4, (∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) w * u μ) = u_target α) →
      |2 * sphDirDeriv4 u_target
            (fun z' => ∑ α : Fin 4, ∑ γ : Fin 4, sphVel4 B H i z' α * G z' α γ * W_field z' γ) z -
        2 * (∑ α : Fin 4, ∑ γ : Fin 4,
              sphVel4 B H i z α * G z α γ *
                sphDirDeriv4 u_target (fun z' => W_field z' γ) z) +
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          u_target α * sphVel4 B H i z β * W_field z γ *
            (pderiv4 β (fun z' => G z' α γ) z -
              pderiv4 γ (fun z' => G z' α β) z -
              pderiv4 α (fun z' => G z' γ β) z))| ≤
        3 * (∑ μ : Fin 4, |u μ|) *
          (∑ ν : Fin 4, |∑ γ : Fin 4, pderiv4 γ (fun z' => Φ_inv z' ν) z * W_field z γ|) *
          extMetricDerivSum4 g_ext B.c w := by
    intro u u_target W_field hWd hu_eq
    have hfn : (fun α => ∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) w * u μ) = u_target :=
      funext hu_eq
    have hk : |2 * sphDirDeriv4 (fun α => ∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) w * u μ)
            (fun z' => ∑ α : Fin 4, ∑ γ : Fin 4, sphVel4 B H i z' α * G z' α γ * W_field z' γ) z -
        2 * (∑ α : Fin 4, ∑ γ : Fin 4,
              sphVel4 B H i z α * G z α γ *
                sphDirDeriv4 (fun α => ∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) w * u μ)
                  (fun z' => W_field z' γ) z) +
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          (∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) w * u μ) * sphVel4 B H i z β * W_field z γ *
            (pderiv4 β (fun z' => G z' α γ) z -
              pderiv4 γ (fun z' => G z' α β) z -
              pderiv4 α (fun z' => G z' γ β) z))| ≤
        3 * (∑ μ : Fin 4, |u μ|) *
          (∑ ν : Fin 4, |∑ γ : Fin 4, pderiv4 γ (fun z' => Φ_inv z' ν) z * W_field z γ|) *
          extMetricDerivSum4 g_ext B.c w :=
      koszul_master_dirDeriv4 hc0 B H i hw u W_field hWd
    simpa only [hfn, hu_eq] using hk
  -- ===== Bound 1: |pderiv4 0 (b_T ∘ Φ) w| =====
  have hbound1 : |pderiv4 0 (fun q => sphLapseBT4 B H i (Φ q)) w| ≤
      C_kosz * sphLapseBT4 B H i z *
        (sphVel4 B H i z 0 + sphVel4 B H i z 1 + extMetricDerivSum4 g_ext B.c w) := by
    let u1 : Fin 4 → ℝ := ![(1 : ℝ), 0, 0, 0]
    have huch1 : ∀ α : Fin 4,
        (∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) w * u1 μ) = sphVel4 B H i z α := by
      intro α
      simp only [u1, Fin.sum_univ_four, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, add_zero]
      exact (hvel_eq α).symm
    have hkm1 := hkm_subst u1 (sphVel4 B H i z) P_field hP_diff huch1
    have hchain_bT : sphDirDeriv4 (sphVel4 B H i z) (sphLapseBT4 B H i) z =
        pderiv4 0 (fun q => sphLapseBT4 B H i (Φ q)) w := by
      have hΦ_d := (hΦ_smooth.contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by simp)
      have hbT_d := hbT_cd.differentiableAt (by simp)
      have hcomp := (hbT_d.hasFDerivAt.comp w hΦ_d.hasFDerivAt).fderiv
      have hΦ_dec : fderiv ℝ Φ w (basisVec4 0) =
          ∑ α : Fin 4, pderiv4 0 (fun q => Φ q α) w • basisVec4 α := by
        ext α
        simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply]
        have hc : ∀ γ : Fin 4, pderiv4 0 (fun q => Φ q γ) w = (fderiv ℝ Φ w (basisVec4 0)) γ := by
          intro γ
          have hp := ((EuclideanSpace.proj γ : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp w hΦ_d.hasFDerivAt).fderiv
          exact congrArg (fun L => L (basisVec4 0)) hp
        fin_cases α <;> simp [hc]
      unfold pderiv4 sphDirDeriv4
      change _ = fderiv ℝ ((sphLapseBT4 B H i) ∘ Φ) w (basisVec4 0)
      rw [hcomp, ContinuousLinearMap.comp_apply, hΦ_dec, map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_smul, smul_eq_mul, hvel_eq α]; rfl
    rw [hpair_P, hdir_neg_bT, hWderiv_P, hchain_bT] at hkm1
    have hK1 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        sphVel4 B H i z α * sphVel4 B H i z β * P_field z γ *
          (pderiv4 β (fun z' => G z' α γ) z -
            pderiv4 γ (fun z' => G z' α β) z -
            pderiv4 α (fun z' => G z' γ β) z)) =
        4 * pderiv4 0 (Ω_chart H i) z * sphVel4 B H i z 0 * sphVel4 B H i z 1 +
        2 * sphVel4 B H i z 1 *
          (pderiv4 0 (fun r => bv_chart H i r 0) z *
            (γ_chart H i z 0 0 * sphTildeVel4 B H i z 0 +
              γ_chart H i z 0 1 * sphTildeVel4 B H i z 1) +
           pderiv4 0 (fun r => bv_chart H i r 1) z *
            (γ_chart H i z 0 1 * sphTildeVel4 B H i z 0 +
              γ_chart H i z 1 1 * sphTildeVel4 B H i z 1)) -
        (pderiv4 0 (fun r => γ_chart H i r 0 0) z * (sphTildeVel4 B H i z 0) ^ 2 +
          2 * pderiv4 0 (fun r => γ_chart H i r 0 1) z *
            sphTildeVel4 B H i z 0 * sphTildeVel4 B H i z 1 +
          pderiv4 0 (fun r => γ_chart H i r 1 1) z * (sphTildeVel4 B H i z 1) ^ 2) := by
      simp only [P_field, Fin.sum_univ_four, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, mul_one]
      simp only [hdG_eq, sphDoubleNullDerivMat4, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      simp only [hd1γ_eq, angIdx4, Fin.isValue, ↓reduceIte, Fin.reduceEq, hγ10, hdγ10,
        hv2_eq, hv3_eq]
      ring
    have hu1_norm : (∑ μ : Fin 4, |u1 μ|) = 1 := by
      simp only [u1, Fin.sum_univ_four, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      norm_num
    have hx1_norm : (∑ ν : Fin 4, |∑ γ : Fin 4, pderiv4 γ (fun z' => Φ_inv z' ν) z * P_field z γ|) ≤
        C_obs * sphLapseBT4 B H i z := by
      have heq : ∀ ν : Fin 4,
          (∑ γ : Fin 4, pderiv4 γ (fun z' => Φ_inv z' ν) z * P_field z γ) =
            pderiv4 0 (fun z' => Φ_inv z' ν) z := by
        intro ν
        simp only [P_field, Fin.sum_univ_four, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        ring
      simp_rw [heq]; exact hobs_P
    rw [hK1, hu1_norm] at hkm1
    have hrhs1 : 3 * 1 *
        (∑ ν : Fin 4, |∑ γ : Fin 4, pderiv4 γ (fun z' => Φ_inv z' ν) z * P_field z γ|) *
        extMetricDerivSum4 g_ext B.c w ≤
        3 * C_obs * sphLapseBT4 B H i z * extMetricDerivSum4 g_ext B.c w := by
      calc 3 * 1 *
            (∑ ν : Fin 4, |∑ γ : Fin 4, pderiv4 γ (fun z' => Φ_inv z' ν) z * P_field z γ|) *
            extMetricDerivSum4 g_ext B.c w
          ≤ 3 * 1 * (C_obs * sphLapseBT4 B H i z) * extMetricDerivSum4 g_ext B.c w :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hx1_norm (by norm_num)) hdg_ext_nn
        _ = 3 * C_obs * sphLapseBT4 B H i z * extMetricDerivSum4 g_ext B.c w := by ring
    -- Bound |K1| ≤ (2 * C_H / c_0 + 8 * C_H^2 * C_tv01 / c_0 + 4 * C_H * c_γ⁻¹) * b_T * (v_0 + v_1)
    have hK1_t1 : |4 * pderiv4 0 (Ω_chart H i) z * sphVel4 B H i z 0 * sphVel4 B H i z 1| ≤
        (2 * C_H / c_0) * sphLapseBT4 B H i z * (sphVel4 B H i z 0 + sphVel4 B H i z 1) := by
      rw [abs_mul, abs_mul, abs_mul, show |(4 : ℝ)| = 4 by norm_num,
        abs_of_pos hv0_pos, abs_of_pos hv1_pos]
      calc 4 * |pderiv4 0 (Ω_chart H i) z| * sphVel4 B H i z 0 * sphVel4 B H i z 1
          ≤ 4 * C_H * sphVel4 B H i z 0 * ((2 * c_0)⁻¹ * sphLapseBT4 B H i z) := by
            have h1 := hdΩ_b.1
            exact mul_le_mul
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hv0_pos.le)
              hv1_le_bT hv1_pos.le (by positivity)
        _ = (2 * C_H / c_0) * sphLapseBT4 B H i z * sphVel4 B H i z 0 := by
            field_simp [hc0_pos.ne']; ring
        _ ≤ (2 * C_H / c_0) * sphLapseBT4 B H i z *
              (sphVel4 B H i z 0 + sphVel4 B H i z 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hK1_t2 : |2 * sphVel4 B H i z 1 *
        (pderiv4 0 (fun r => bv_chart H i r 0) z *
          (γ_chart H i z 0 0 * sphTildeVel4 B H i z 0 +
            γ_chart H i z 0 1 * sphTildeVel4 B H i z 1) +
         pderiv4 0 (fun r => bv_chart H i r 1) z *
          (γ_chart H i z 0 1 * sphTildeVel4 B H i z 0 +
            γ_chart H i z 1 1 * sphTildeVel4 B H i z 1))| ≤
        (8 * C_H ^ 2 * C_tv01 / c_0) * sphLapseBT4 B H i z *
          (sphVel4 B H i z 0 + sphVel4 B H i z 1) := by
      have hg00_b : |γ_chart H i z 0 0| ≤ 2 * C_H := hγ_entry 0 0
      have hg01_b : |γ_chart H i z 0 1| ≤ 2 * C_H := hγ_entry 0 1
      have hg11_b : |γ_chart H i z 1 1| ≤ 2 * C_H := hγ_entry 1 1
      have htv0 := htv_bound_01 0
      have htv1 := htv_bound_01 1
      have hbv0 := (hbv_b 0).2.1
      have hbv1 := (hbv_b 1).2.1
      have hw0 : |γ_chart H i z 0 0 * sphTildeVel4 B H i z 0 +
          γ_chart H i z 0 1 * sphTildeVel4 B H i z 1| ≤
          4 * C_H * C_tv01 * (sphVel4 B H i z 0 + sphVel4 B H i z 1) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have m0 := mul_le_mul hg00_b htv0 (abs_nonneg _) (by positivity)
        have m1 := mul_le_mul hg01_b htv1 (abs_nonneg _) (by positivity)
        linarith
      have hw1 : |γ_chart H i z 0 1 * sphTildeVel4 B H i z 0 +
          γ_chart H i z 1 1 * sphTildeVel4 B H i z 1| ≤
          4 * C_H * C_tv01 * (sphVel4 B H i z 0 + sphVel4 B H i z 1) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have m0 := mul_le_mul hg01_b htv0 (abs_nonneg _) (by positivity)
        have m1 := mul_le_mul hg11_b htv1 (abs_nonneg _) (by positivity)
        linarith
      have hmid : |pderiv4 0 (fun r => bv_chart H i r 0) z *
          (γ_chart H i z 0 0 * sphTildeVel4 B H i z 0 +
            γ_chart H i z 0 1 * sphTildeVel4 B H i z 1) +
         pderiv4 0 (fun r => bv_chart H i r 1) z *
          (γ_chart H i z 0 1 * sphTildeVel4 B H i z 0 +
            γ_chart H i z 1 1 * sphTildeVel4 B H i z 1)| ≤
          8 * C_H ^ 2 * C_tv01 * (sphVel4 B H i z 0 + sphVel4 B H i z 1) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have m0 := mul_le_mul hbv0 hw0 (abs_nonneg _) hCH_pos.le
        have m1 := mul_le_mul hbv1 hw1 (abs_nonneg _) hCH_pos.le
        linarith
      rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hv1_pos]
      calc 2 * sphVel4 B H i z 1 * _
          ≤ (2 * ((2 * c_0)⁻¹ * sphLapseBT4 B H i z)) *
              (8 * C_H ^ 2 * C_tv01 * (sphVel4 B H i z 0 + sphVel4 B H i z 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hv1_le_bT zero_le_two) hmid
              (abs_nonneg _) (by positivity)
        _ = (8 * C_H ^ 2 * C_tv01 / c_0) * sphLapseBT4 B H i z *
              (sphVel4 B H i z 0 + sphVel4 B H i z 1) := by
            rw [mul_inv_rev, div_eq_mul_inv]; ring
    have hK1_t3 : |pderiv4 0 (fun r => γ_chart H i r 0 0) z * (sphTildeVel4 B H i z 0) ^ 2 +
        2 * pderiv4 0 (fun r => γ_chart H i r 0 1) z *
          sphTildeVel4 B H i z 0 * sphTildeVel4 B H i z 1 +
        pderiv4 0 (fun r => γ_chart H i r 1 1) z * (sphTildeVel4 B H i z 1) ^ 2| ≤
        (4 * C_H * c_γ⁻¹) * sphLapseBT4 B H i z *
          (sphVel4 B H i z 0 + sphVel4 B H i z 1) := by
      have h2ab : 2 * |sphTildeVel4 B H i z 0| * |sphTildeVel4 B H i z 1| ≤
          (sphTildeVel4 B H i z 0) ^ 2 + (sphTildeVel4 B H i z 1) ^ 2 := by
        nlinarith [sq_nonneg (|sphTildeVel4 B H i z 0| - |sphTildeVel4 B H i z 1|),
          sq_abs (sphTildeVel4 B H i z 0), sq_abs (sphTildeVel4 B H i z 1)]
      have htri : |pderiv4 0 (fun r => γ_chart H i r 0 0) z * (sphTildeVel4 B H i z 0) ^ 2 +
          2 * pderiv4 0 (fun r => γ_chart H i r 0 1) z *
            sphTildeVel4 B H i z 0 * sphTildeVel4 B H i z 1 +
          pderiv4 0 (fun r => γ_chart H i r 1 1) z * (sphTildeVel4 B H i z 1) ^ 2| ≤
          2 * C_H * ((sphTildeVel4 B H i z 0) ^ 2 + (sphTildeVel4 B H i z 1) ^ 2) := by
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
          abs_of_nonneg (sq_nonneg (sphTildeVel4 B H i z 0)),
          abs_of_nonneg (sq_nonneg (sphTildeVel4 B H i z 1))]
        have m00 := mul_le_mul_of_nonneg_right (hdγ_b 0 0).1 (sq_nonneg (sphTildeVel4 B H i z 0))
        have m11 := mul_le_mul_of_nonneg_right (hdγ_b 1 1).1 (sq_nonneg (sphTildeVel4 B H i z 1))
        have m01 : 2 * |pderiv4 0 (fun r => γ_chart H i r 0 1) z| *
            |sphTildeVel4 B H i z 0| * |sphTildeVel4 B H i z 1| ≤
            C_H * ((sphTildeVel4 B H i z 0) ^ 2 + (sphTildeVel4 B H i z 1) ^ 2) := by
          calc 2 * |pderiv4 0 (fun r => γ_chart H i r 0 1) z| *
                |sphTildeVel4 B H i z 0| * |sphTildeVel4 B H i z 1|
              = |pderiv4 0 (fun r => γ_chart H i r 0 1) z| *
                  (2 * |sphTildeVel4 B H i z 0| * |sphTildeVel4 B H i z 1|) := by ring
            _ ≤ C_H * ((sphTildeVel4 B H i z 0) ^ 2 + (sphTildeVel4 B H i z 1) ^ 2) :=
                mul_le_mul (hdγ_b 0 1).1 h2ab (by positivity) hCH_pos.le
        linarith only [m00, m01, m11]
      calc _ ≤ 2 * C_H * (2 * c_γ⁻¹ * sphLapseBT4 B H i z * sphVel4 B H i z 0) :=
            htri.trans (mul_le_mul_of_nonneg_left htv_le_v0 (by positivity))
        _ = (4 * C_H * c_γ⁻¹) * sphLapseBT4 B H i z * sphVel4 B H i z 0 := by ring
        _ ≤ (4 * C_H * c_γ⁻¹) * sphLapseBT4 B H i z *
              (sphVel4 B H i z 0 + sphVel4 B H i z 1) :=
            mul_le_mul_of_nonneg_left (by linarith only [hv1_pos]) (by positivity)
    have h2b : 2 * |pderiv4 0 (fun q => sphLapseBT4 B H i (Φ q)) w| ≤
        2 * (C_1 * sphLapseBT4 B H i z *
          (sphVel4 B H i z 0 + sphVel4 B H i z 1 + extMetricDerivSum4 g_ext B.c w)) := by
      have htri_main := abs_le.mp (hkm1.trans hrhs1)
      have ht1 := abs_le.mp hK1_t1
      have ht2 := abs_le.mp hK1_t2
      have ht3 := abs_le.mp hK1_t3
      have hextra : 0 ≤ (1 + 2 * C_H / c_0 + 8 * C_H ^ 2 * C_tv01 / c_0 + 4 * C_H * c_γ⁻¹) *
          sphLapseBT4 B H i z * extMetricDerivSum4 g_ext B.c w := by positivity
      have hextra2 : 0 ≤ (1 + 3 * C_obs) * sphLapseBT4 B H i z *
          (sphVel4 B H i z 0 + sphVel4 B H i z 1) := by positivity
      dsimp [C_1]
      rcases le_total 0 (pderiv4 0 (fun q => sphLapseBT4 B H i (Φ q)) w) with hp | hn
      · rw [abs_of_nonneg hp]
        linarith only [htri_main.1, htri_main.2, ht1.1, ht1.2, ht2.1, ht2.2, ht3.1, ht3.2,
          hextra, hextra2]
      · rw [abs_of_nonpos hn]
        linarith only [htri_main.1, htri_main.2, ht1.1, ht1.2, ht2.1, ht2.2, ht3.1, ht3.2,
          hextra, hextra2]
    have hc1_le : |pderiv4 0 (fun q => sphLapseBT4 B H i (Φ q)) w| ≤
        C_1 * sphLapseBT4 B H i z *
          (sphVel4 B H i z 0 + sphVel4 B H i z 1 + extMetricDerivSum4 g_ext B.c w) := by
      linarith only [h2b]
    refine hc1_le.trans ?_
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ hbT_pos.le) (by positivity)
    dsimp [C_kosz]; linarith only [hCZ_pos, hC34_pos, hC5_pos]
  -- ===== Shared Koszul polynomial K34(A) for (S̃_A, P) and (P, S̃_A) =====
  have hK34_bound : ∀ A : Fin 2,
      let K_SP := ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        sphScreenLift4 B H i z A α * sphVel4 B H i z β * P_field z γ *
          (pderiv4 β (fun z' => G z' α γ) z -
            pderiv4 γ (fun z' => G z' α β) z -
            pderiv4 α (fun z' => G z' γ β) z)
      let K_PS := ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        P_field z α * sphVel4 B H i z β * sphScreenLift4 B H i z A γ *
          (pderiv4 β (fun z' => G z' α γ) z -
            pderiv4 γ (fun z' => G z' α β) z -
            pderiv4 α (fun z' => G z' γ β) z)
      K_PS = K_SP ∧
      |K_SP| ≤ (C_H / c_0 + 2 * C_H ^ 2 / c_0 + 2 * C_H * C_tv + 8 * C_H ^ 2 * C_tv / c_0) *
        sphLapseBT4 B H i z * (1 + Real.sqrt (sphBoostQ4 B H i z)) := by
    intro A K_SP K_PS
    have hform : Ω_chart H i z * K_SP =
        Ω_chart H i z * (2 * pderiv4 (angIdx4 A) (Ω_chart H i) z * sphVel4 B H i z 1 +
          (pderiv4 0 (fun r => bv_chart H i r 0) z * γ_chart H i z A 0 +
            pderiv4 0 (fun r => bv_chart H i r 1) z * γ_chart H i z A 1) * sphVel4 B H i z 1 -
          (pderiv4 0 (fun r => γ_chart H i r A 0) z * sphTildeVel4 B H i z 0 +
            pderiv4 0 (fun r => γ_chart H i r A 1) z * sphTildeVel4 B H i z 1)) +
        2 * pderiv4 0 (Ω_chart H i) z *
          (γ_chart H i z A 0 * sphTildeVel4 B H i z 0 +
            γ_chart H i z A 1 * sphTildeVel4 B H i z 1) ∧
        K_PS = K_SP := by
      dsimp only [K_SP, K_PS]
      fin_cases A
      · constructor
        · simp only [P_field, sphScreenLift4, sphBoostZ4, sphCovW4, sphLapseBT4,
            Fin.sum_univ_four, Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, mul_one]
          simp only [hdG_eq, sphDoubleNullDerivMat4, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq,
            ↓reduceIte, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons]
          simp only [hd1γ_eq, angIdx4, Fin.isValue, ↓reduceIte, Fin.reduceEq, hγ10, hdγ10,
            hv2_eq, hv3_eq]
          field_simp [hΩ_pos.ne', hv1_pos.ne']; ring
        · simp only [P_field, sphScreenLift4, sphBoostZ4, sphCovW4, sphLapseBT4,
            Fin.sum_univ_four, Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, mul_one]
          simp only [hdG_eq, sphDoubleNullDerivMat4, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq,
            ↓reduceIte, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons]
          simp only [hd1γ_eq, angIdx4, Fin.isValue, ↓reduceIte, Fin.reduceEq, hγ10, hdγ10,
            hv2_eq, hv3_eq]
          field_simp [hΩ_pos.ne', hv1_pos.ne']; ring
      · constructor
        · simp only [P_field, sphScreenLift4, sphBoostZ4, sphCovW4, sphLapseBT4,
            Fin.sum_univ_four, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, mul_one]
          simp only [hdG_eq, sphDoubleNullDerivMat4, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq,
            ↓reduceIte, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons]
          simp only [hd1γ_eq, angIdx4, Fin.isValue, ↓reduceIte, Fin.reduceEq, hγ10, hdγ10,
            hv2_eq, hv3_eq]
          field_simp [hΩ_pos.ne', hv1_pos.ne']; ring
        · simp only [P_field, sphScreenLift4, sphBoostZ4, sphCovW4, sphLapseBT4,
            Fin.sum_univ_four, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, mul_one]
          simp only [hdG_eq, sphDoubleNullDerivMat4, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq,
            ↓reduceIte, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons]
          simp only [hd1γ_eq, angIdx4, Fin.isValue, ↓reduceIte, Fin.reduceEq, hγ10, hdγ10,
            hv2_eq, hv3_eq]
          field_simp [hΩ_pos.ne', hv1_pos.ne']; ring
    refine ⟨hform.2, ?_⟩
    have hK_eq : K_SP =
        2 * pderiv4 (angIdx4 A) (Ω_chart H i) z * sphVel4 B H i z 1 +
        (pderiv4 0 (fun r => bv_chart H i r 0) z * γ_chart H i z A 0 +
          pderiv4 0 (fun r => bv_chart H i r 1) z * γ_chart H i z A 1) * sphVel4 B H i z 1 -
        (pderiv4 0 (fun r => γ_chart H i r A 0) z * sphTildeVel4 B H i z 0 +
          pderiv4 0 (fun r => γ_chart H i r A 1) z * sphTildeVel4 B H i z 1) +
        (Ω_chart H i z)⁻¹ * (2 * pderiv4 0 (Ω_chart H i) z *
          (γ_chart H i z A 0 * sphTildeVel4 B H i z 0 +
            γ_chart H i z A 1 * sphTildeVel4 B H i z 1)) := by
      have hm := congrArg (fun t => (Ω_chart H i z)⁻¹ * t) hform.1
      dsimp only at hm
      rw [inv_mul_cancel_left₀ hΩ_pos.ne'] at hm
      rw [hm]; field_simp [hΩ_pos.ne']
    rw [hK_eq]
    have hsq_nn : 0 ≤ Real.sqrt (sphBoostQ4 B H i z) := Real.sqrt_nonneg _
    have p1 : |2 * pderiv4 (angIdx4 A) (Ω_chart H i) z * sphVel4 B H i z 1| ≤
        (C_H / c_0) * sphLapseBT4 B H i z := by
      rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hv1_pos]
      calc 2 * |pderiv4 (angIdx4 A) (Ω_chart H i) z| * sphVel4 B H i z 1
          ≤ 2 * C_H * ((2 * c_0)⁻¹ * sphLapseBT4 B H i z) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hdΩ_b.2 A) zero_le_two) hv1_le_bT
              hv1_pos.le (by positivity)
        _ = (C_H / c_0) * sphLapseBT4 B H i z := by rw [mul_inv_rev, div_eq_mul_inv]; ring
    have p2 : |(pderiv4 0 (fun r => bv_chart H i r 0) z * γ_chart H i z A 0 +
        pderiv4 0 (fun r => bv_chart H i r 1) z * γ_chart H i z A 1) * sphVel4 B H i z 1| ≤
        (2 * C_H ^ 2 / c_0) * sphLapseBT4 B H i z := by
      rw [abs_mul, abs_of_pos hv1_pos]
      have hm : |pderiv4 0 (fun r => bv_chart H i r 0) z * γ_chart H i z A 0 +
          pderiv4 0 (fun r => bv_chart H i r 1) z * γ_chart H i z A 1| ≤ 4 * C_H ^ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have m0 := mul_le_mul (hbv_b 0).2.1 (hγ_entry A 0) (abs_nonneg _) hCH_pos.le
        have m1 := mul_le_mul (hbv_b 1).2.1 (hγ_entry A 1) (abs_nonneg _) hCH_pos.le
        dsimp [γ_mat2] at m0 m1
        have hr1 : C_H * (2 * C_H) = 2 * C_H ^ 2 := by ring
        rw [hr1] at m0 m1
        linarith only [m0, m1]
      calc _ ≤ (4 * C_H ^ 2) * ((2 * c_0)⁻¹ * sphLapseBT4 B H i z) :=
            mul_le_mul hm hv1_le_bT hv1_pos.le (by positivity)
        _ = (2 * C_H ^ 2 / c_0) * sphLapseBT4 B H i z := by rw [mul_inv_rev, div_eq_mul_inv]; ring
    have p3 : |pderiv4 0 (fun r => γ_chart H i r A 0) z * sphTildeVel4 B H i z 0 +
        pderiv4 0 (fun r => γ_chart H i r A 1) z * sphTildeVel4 B H i z 1| ≤
        (2 * C_H * C_tv) * sphLapseBT4 B H i z * Real.sqrt (sphBoostQ4 B H i z) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have m0 := mul_le_mul (hdγ_b A 0).1 (htv_bound_q 0) (abs_nonneg _) hCH_pos.le
      have m1 := mul_le_mul (hdγ_b A 1).1 (htv_bound_q 1) (abs_nonneg _) hCH_pos.le
      linarith only [m0, m1]
    have p4 : |(Ω_chart H i z)⁻¹ * (2 * pderiv4 0 (Ω_chart H i) z *
        (γ_chart H i z A 0 * sphTildeVel4 B H i z 0 +
          γ_chart H i z A 1 * sphTildeVel4 B H i z 1))| ≤
        (8 * C_H ^ 2 * C_tv / c_0) * sphLapseBT4 B H i z * Real.sqrt (sphBoostQ4 B H i z) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hΩ_pos),
        show |(2 : ℝ)| = 2 by norm_num]
      have hwA : |γ_chart H i z A 0 * sphTildeVel4 B H i z 0 +
          γ_chart H i z A 1 * sphTildeVel4 B H i z 1| ≤
          4 * C_H * C_tv * sphLapseBT4 B H i z * Real.sqrt (sphBoostQ4 B H i z) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have m0 := mul_le_mul (hγ_entry A 0) (htv_bound_q 0) (abs_nonneg _) (by positivity)
        have m1 := mul_le_mul (hγ_entry A 1) (htv_bound_q 1) (abs_nonneg _) (by positivity)
        dsimp [γ_mat2] at m0 m1
        linarith only [m0, m1]
      have hinv : (Ω_chart H i z)⁻¹ ≤ c_0⁻¹ := inv_anti₀ hc0_pos hΩ_lo
      calc (Ω_chart H i z)⁻¹ * (2 * |pderiv4 0 (Ω_chart H i) z| * _)
          ≤ c_0⁻¹ * (2 * C_H *
              (4 * C_H * C_tv * sphLapseBT4 B H i z * Real.sqrt (sphBoostQ4 B H i z))) :=
            mul_le_mul hinv
              (mul_le_mul (mul_le_mul_of_nonneg_left hdΩ_b.1 zero_le_two) hwA
                (abs_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = (8 * C_H ^ 2 * C_tv / c_0) * sphLapseBT4 B H i z *
              Real.sqrt (sphBoostQ4 B H i z) := by
            rw [div_eq_mul_inv]; ring
    have htri := (abs_add_le _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add p1 p2)) p3)) p4)
    refine htri.trans ?_
    have hex1 : 0 ≤ (C_H / c_0 + 2 * C_H ^ 2 / c_0) * sphLapseBT4 B H i z *
        Real.sqrt (sphBoostQ4 B H i z) := by positivity
    have hex2 : 0 ≤ (2 * C_H * C_tv + 8 * C_H ^ 2 * C_tv / c_0) * sphLapseBT4 B H i z := by
      positivity
    linarith only [hex1, hex2]
  -- ===== Bound 3: |sphDirDeriv4 (S̃_A z) b_T z| =====
  have hbound3 : ∀ A : Fin 2,
      |sphDirDeriv4 (sphScreenLift4 B H i z A) (sphLapseBT4 B H i) z| ≤
        C_kosz * sphLapseBT4 B H i z *
          (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) := by
    intro A
    let u3 : Fin 4 → ℝ := fun μ =>
      ∑ β : Fin 4, pderiv4 β (fun z' => Φ_inv z' μ) z * sphScreenLift4 B H i z A β
    have hkm3 := hkm_subst u3 (sphScreenLift4 B H i z A) P_field hP_diff
      (hpush_uch (sphScreenLift4 B H i z A))
    rw [hpair_P, hdir_neg_bT, hWderiv_P] at hkm3
    have hu3_norm : (∑ μ : Fin 4, |u3 μ|) ≤ C_obs := hobs_S A
    have hx3_norm : (∑ ν : Fin 4, |∑ γ : Fin 4, pderiv4 γ (fun z' => Φ_inv z' ν) z * P_field z γ|) ≤
        C_obs * sphLapseBT4 B H i z := by
      have heq : ∀ ν : Fin 4,
          (∑ γ : Fin 4, pderiv4 γ (fun z' => Φ_inv z' ν) z * P_field z γ) =
            pderiv4 0 (fun z' => Φ_inv z' ν) z := by
        intro ν
        simp only [P_field, Fin.sum_univ_four, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        ring
      simp_rw [heq]; exact hobs_P
    have hrhs3 : 3 * (∑ μ : Fin 4, |u3 μ|) *
        (∑ ν : Fin 4, |∑ γ : Fin 4, pderiv4 γ (fun z' => Φ_inv z' ν) z * P_field z γ|) *
        extMetricDerivSum4 g_ext B.c w ≤
        3 * C_obs ^ 2 * sphLapseBT4 B H i z * extMetricDerivSum4 g_ext B.c w := by
      calc 3 * (∑ μ : Fin 4, |u3 μ|) * _ * extMetricDerivSum4 g_ext B.c w
          ≤ 3 * C_obs * (C_obs * sphLapseBT4 B H i z) * extMetricDerivSum4 g_ext B.c w :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hu3_norm (by norm_num)) hx3_norm
                (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) hdg_ext_nn
        _ = 3 * C_obs ^ 2 * sphLapseBT4 B H i z * extMetricDerivSum4 g_ext B.c w := by ring
    have hK3 := (hK34_bound A).2
    have h1 := abs_le.mp (hkm3.trans hrhs3)
    have h2 := abs_le.mp hK3
    have hex1 : 0 ≤ (1 + C_H / c_0 + 2 * C_H ^ 2 / c_0 + 2 * C_H * C_tv + 8 * C_H ^ 2 * C_tv / c_0) *
        sphLapseBT4 B H i z * extMetricDerivSum4 g_ext B.c w := by positivity
    have hex2 : 0 ≤ (1 + 3 * C_obs ^ 2) * sphLapseBT4 B H i z *
        (1 + Real.sqrt (sphBoostQ4 B H i z)) := by positivity
    have hc34_le : |sphDirDeriv4 (sphScreenLift4 B H i z A) (sphLapseBT4 B H i) z| ≤
        C_34 * sphLapseBT4 B H i z *
          (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) := by
      dsimp [C_34]
      rcases le_total 0 (sphDirDeriv4 (sphScreenLift4 B H i z A) (sphLapseBT4 B H i) z) with hp | hn
      · rw [abs_of_nonneg hp]; linarith only [h1.1, h1.2, h2.1, h2.2, hex1, hex2]
      · rw [abs_of_nonpos hn]; linarith only [h1.1, h1.2, h2.1, h2.2, hex1, hex2]
    refine hc34_le.trans ?_
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ hbT_pos.le) (by positivity)
    dsimp [C_kosz]; linarith only [hCZ_pos, hC1_pos, hC5_pos]
  -- ===== Bound 4: |pderiv4 0 (Z · A) z| =====
  have hbound4 : ∀ A : Fin 2,
      |pderiv4 0 (fun r => sphBoostZ4 B H i r A) z| ≤
        C_kosz * (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) := by
    intro A
    let u4 : Fin 4 → ℝ := fun μ => pderiv4 0 (fun z' => Φ_inv z' μ) z
    have huch4 : ∀ α : Fin 4,
        (∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) w * u4 μ) = P_field z α := by
      intro α
      have hp := hpush_uch (P_field z) α
      have hsum : ∀ μ : Fin 4,
          (∑ β : Fin 4, pderiv4 β (fun z' => Φ_inv z' μ) z * P_field z β) = u4 μ := by
        intro μ
        simp only [P_field, u4, Fin.sum_univ_four, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        ring
      simp_rw [hsum] at hp; exact hp
    have hkm4 := hkm_subst u4 (P_field z) (S_field A) (hS_diff A) huch4
    have hdir_P_Z : sphDirDeriv4 (P_field z) (fun z' => sphBoostZ4 B H i z' A) z =
        pderiv4 0 (fun r => sphBoostZ4 B H i r A) z := by
      unfold sphDirDeriv4
      simp only [P_field, Fin.sum_univ_four, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hpair_S_dir0, hWderiv_S, hdir_P_Z] at hkm4
    have hrhs4 : 3 * (∑ μ : Fin 4, |u4 μ|) *
        (∑ ν : Fin 4, |∑ γ : Fin 4, pderiv4 γ (fun z' => Φ_inv z' ν) z * S_field A z γ|) *
        extMetricDerivSum4 g_ext B.c w ≤
        3 * C_obs ^ 2 * sphLapseBT4 B H i z * extMetricDerivSum4 g_ext B.c w := by
      calc 3 * (∑ μ : Fin 4, |u4 μ|) * _ * extMetricDerivSum4 g_ext B.c w
          ≤ 3 * (C_obs * sphLapseBT4 B H i z) * C_obs * extMetricDerivSum4 g_ext B.c w :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hobs_P (by norm_num)) (hobs_S A)
                (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) hdg_ext_nn
        _ = 3 * C_obs ^ 2 * sphLapseBT4 B H i z * extMetricDerivSum4 g_ext B.c w := by ring
    obtain ⟨hK_eq_SP, hK4⟩ := hK34_bound A
    change (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
      P_field z α * sphVel4 B H i z β * S_field A z γ *
        (pderiv4 β (fun z' => G z' α γ) z -
          pderiv4 γ (fun z' => G z' α β) z -
          pderiv4 α (fun z' => G z' γ β) z)) = _ at hK_eq_SP
    rw [hK_eq_SP] at hkm4
    have h1 := abs_le.mp (hkm4.trans hrhs4)
    have h2 := abs_le.mp hK4
    have hex1 : 0 ≤ (1 + C_H / c_0 + 2 * C_H ^ 2 / c_0 + 2 * C_H * C_tv + 8 * C_H ^ 2 * C_tv / c_0) *
        sphLapseBT4 B H i z * extMetricDerivSum4 g_ext B.c w := by positivity
    have hex2 : 0 ≤ (1 + 3 * C_obs ^ 2) * sphLapseBT4 B H i z *
        (1 + Real.sqrt (sphBoostQ4 B H i z)) := by positivity
    have h2bT_le : 2 * sphLapseBT4 B H i z * |pderiv4 0 (fun r => sphBoostZ4 B H i r A) z| ≤
        (2 * sphLapseBT4 B H i z) * (C_34 *
          (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w)) := by
      dsimp [C_34]
      rcases le_total 0 (pderiv4 0 (fun r => sphBoostZ4 B H i r A) z) with hp | hn
      · rw [abs_of_nonneg hp]; linarith only [h1.1, h1.2, h2.1, h2.2, hex1, hex2]
      · rw [abs_of_nonpos hn]; linarith only [h1.1, h1.2, h2.1, h2.2, hex1, hex2]
    have hdiv := le_of_mul_le_mul_left h2bT_le (mul_pos two_pos hbT_pos)
    refine hdiv.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    dsimp [C_kosz]; linarith only [hCZ_pos, hC1_pos, hC5_pos]
  -- ===== Bound 5: |sphDirDeriv4 (S̃_A z) (Z · D) z + sphShearC4 H i z A D| =====
  have hbound5 : ∀ A D : Fin 2,
      |sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphBoostZ4 B H i r D) z +
        sphShearC4 H i z A D| ≤
        C_kosz * (1 + (sphLapseBT4 B H i z)⁻¹ ^ 2 + sphBoostQ4 B H i z +
          (sphLapseBT4 B H i z)⁻¹ * extMetricDerivSum4 g_ext B.c w) := by
    intro A D
    let u5 : Fin 4 → ℝ := fun μ =>
      ∑ β : Fin 4, pderiv4 β (fun z' => Φ_inv z' μ) z * sphScreenLift4 B H i z A β
    have hkm5 := hkm_subst u5 (sphScreenLift4 B H i z A) (S_field D) (hS_diff D)
      (hpush_uch (sphScreenLift4 B H i z A))
    rw [hpair_S_dir0, hWderiv_S] at hkm5
    have hrhs5 : 3 * (∑ μ : Fin 4, |u5 μ|) *
        (∑ ν : Fin 4, |∑ γ : Fin 4, pderiv4 γ (fun z' => Φ_inv z' ν) z * S_field D z γ|) *
        extMetricDerivSum4 g_ext B.c w ≤
        3 * C_obs ^ 2 * extMetricDerivSum4 g_ext B.c w := by
      calc 3 * (∑ μ : Fin 4, |u5 μ|) * _ * extMetricDerivSum4 g_ext B.c w
          ≤ 3 * C_obs * C_obs * extMetricDerivSum4 g_ext B.c w :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left (hobs_S A) (by norm_num)) (hobs_S D)
                (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) hdg_ext_nn
        _ = 3 * C_obs ^ 2 * extMetricDerivSum4 g_ext B.c w := by ring
    let K5 := ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
      sphScreenLift4 B H i z A α * sphVel4 B H i z β * S_field D z γ *
        (pderiv4 β (fun z' => G z' α γ) z -
          pderiv4 γ (fun z' => G z' α β) z -
          pderiv4 α (fun z' => G z' γ β) z)
    have hK5_id : Ω_chart H i z * sphLapseBT4 B H i z *
        (K5 - sphLapseBT4 B H i z * χ_chart H i z A D) =
        Ω_chart H i z * sphLapseBT4 B H i z *
          pderiv4 0 (fun r => γ_chart H i r A D) z * sphVel4 B H i z 0 +
        Ω_chart H i z * sphLapseBT4 B H i z *
          (∑ E : Fin 2,
            (pderiv4 (angIdx4 E) (fun r => γ_chart H i r A D) z -
              pderiv4 (angIdx4 D) (fun r => γ_chart H i r A E) z -
              pderiv4 (angIdx4 A) (fun r => γ_chart H i r E D) z) *
            sphTildeVel4 B H i z E) +
        sphLapseBT4 B H i z *
          (pderiv4 (angIdx4 A) (Ω_chart H i) z * sphCovW4 B H i z D +
            pderiv4 (angIdx4 D) (Ω_chart H i) z * sphCovW4 B H i z A) +
        (sphLapseBT4 B H i z / 2) *
          (sphCovW4 B H i z D *
            (pderiv4 0 (fun r => bv_chart H i r 0) z * γ_chart H i z A 0 +
              pderiv4 0 (fun r => bv_chart H i r 1) z * γ_chart H i z A 1) +
           sphCovW4 B H i z A *
            (pderiv4 0 (fun r => bv_chart H i r 0) z * γ_chart H i z D 0 +
              pderiv4 0 (fun r => bv_chart H i r 1) z * γ_chart H i z D 1)) -
        Ω_chart H i z *
          (sphCovW4 B H i z D *
            (pderiv4 0 (fun r => γ_chart H i r A 0) z * sphTildeVel4 B H i z 0 +
              pderiv4 0 (fun r => γ_chart H i r A 1) z * sphTildeVel4 B H i z 1) +
           sphCovW4 B H i z A *
            (pderiv4 0 (fun r => γ_chart H i r D 0) z * sphTildeVel4 B H i z 0 +
              pderiv4 0 (fun r => γ_chart H i r D 1) z * sphTildeVel4 B H i z 1)) +
        2 * pderiv4 0 (Ω_chart H i) z * sphCovW4 B H i z A * sphCovW4 B H i z D :=
      sph_koszul5_poly_id B H i hz_t hv1_pos.ne' A D
    let utv : Fin 2 → ℝ := fun E => sphTildeVel4 B H i z E / sphLapseBT4 B H i z
    have hK5_div : (K5 - sphLapseBT4 B H i z * χ_chart H i z A D) / sphLapseBT4 B H i z =
        pderiv4 0 (fun r => γ_chart H i r A D) z * (sphVel4 B H i z 0 / sphLapseBT4 B H i z) +
        (∑ E : Fin 2,
          (pderiv4 (angIdx4 E) (fun r => γ_chart H i r A D) z -
            pderiv4 (angIdx4 D) (fun r => γ_chart H i r A E) z -
            pderiv4 (angIdx4 A) (fun r => γ_chart H i r E D) z) * utv E) +
        (Ω_chart H i z)⁻¹ *
          (pderiv4 (angIdx4 A) (Ω_chart H i) z * sphBoostZ4 B H i z D +
            pderiv4 (angIdx4 D) (Ω_chart H i) z * sphBoostZ4 B H i z A) +
        (2 * Ω_chart H i z)⁻¹ *
          (sphBoostZ4 B H i z D *
            (pderiv4 0 (fun r => bv_chart H i r 0) z * γ_chart H i z A 0 +
              pderiv4 0 (fun r => bv_chart H i r 1) z * γ_chart H i z A 1) +
           sphBoostZ4 B H i z A *
            (pderiv4 0 (fun r => bv_chart H i r 0) z * γ_chart H i z D 0 +
              pderiv4 0 (fun r => bv_chart H i r 1) z * γ_chart H i z D 1)) -
        (sphBoostZ4 B H i z D *
          (pderiv4 0 (fun r => γ_chart H i r A 0) z * utv 0 +
            pderiv4 0 (fun r => γ_chart H i r A 1) z * utv 1) +
         sphBoostZ4 B H i z A *
          (pderiv4 0 (fun r => γ_chart H i r D 0) z * utv 0 +
            pderiv4 0 (fun r => γ_chart H i r D 1) z * utv 1)) +
        2 * (Ω_chart H i z)⁻¹ * pderiv4 0 (Ω_chart H i) z *
          sphBoostZ4 B H i z A * sphBoostZ4 B H i z D := by
      have hm := congrArg (fun t => (Ω_chart H i z * (sphLapseBT4 B H i z) ^ 2)⁻¹ * t) hK5_id
      dsimp only [utv] at hm ⊢
      unfold sphBoostZ4
      simp only [Fin.sum_univ_two] at hm ⊢
      have hlhs_s : (Ω_chart H i z * (sphLapseBT4 B H i z) ^ 2)⁻¹ *
          (Ω_chart H i z * sphLapseBT4 B H i z *
            (K5 - sphLapseBT4 B H i z * χ_chart H i z A D)) =
          (K5 - sphLapseBT4 B H i z * χ_chart H i z A D) / sphLapseBT4 B H i z := by
        field_simp [hΩ_pos.ne', hbT_pos.ne']
      rw [← hlhs_s, hm]
      field_simp [hΩ_pos.ne', hbT_pos.ne']
    have hutv_b : ∀ E : Fin 2, |utv E| ≤ C_tv * Real.sqrt (sphBoostQ4 B H i z) := by
      intro E
      dsimp [utv]; rw [abs_div, abs_of_pos hbT_pos]
      rw [div_le_iff₀ hbT_pos]
      simpa only [mul_assoc, mul_comm (sphLapseBT4 B H i z)] using htv_bound_q E
    have hsqrt_le_1q : Real.sqrt (sphBoostQ4 B H i z) ≤ 1 + sphBoostQ4 B H i z := by
      have hsq1 : 0 ≤ (Real.sqrt (sphBoostQ4 B H i z)) ^ 2 -
          2 * Real.sqrt (sphBoostQ4 B H i z) + 1 := by
        linear_combination sq_nonneg (Real.sqrt (sphBoostQ4 B H i z) - 1)
      have hsq2 := Real.sq_sqrt hq_nn
      have hrt_nn := Real.sqrt_nonneg (sphBoostQ4 B H i z)
      linarith only [hsq1, hsq2, hrt_nn]
    have hv0_div_bT : sphVel4 B H i z 0 / sphLapseBT4 B H i z ≤
        C_g00 * (sphLapseBT4 B H i z)⁻¹ ^ 2 + sphBoostQ4 B H i z := by
      have h1 : 2 * sphLapseBT4 B H i z * sphVel4 B H i z 0 ≤
          C_g00 + (sphLapseBT4 B H i z) ^ 2 * sphBoostQ4 B H i z := by linarith only [hg00_hi]
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 * (sphLapseBT4 B H i z) ^ 2)⁻¹)
      have hl : (2 * (sphLapseBT4 B H i z) ^ 2)⁻¹ *
          (2 * sphLapseBT4 B H i z * sphVel4 B H i z 0) =
          sphVel4 B H i z 0 / sphLapseBT4 B H i z := by
        field_simp [hbT_pos.ne']
      have hr : (2 * (sphLapseBT4 B H i z) ^ 2)⁻¹ *
          (C_g00 + (sphLapseBT4 B H i z) ^ 2 * sphBoostQ4 B H i z) =
          (C_g00 / 2) * (sphLapseBT4 B H i z)⁻¹ ^ 2 + (1 / 2 : ℝ) * sphBoostQ4 B H i z := by
        have hb2 : (sphLapseBT4 B H i z) ^ 2 * ((sphLapseBT4 B H i z)⁻¹ ^ 2) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hbT_pos.ne', one_pow]
        rw [mul_inv_rev, inv_pow]
        linear_combination (1 / 2 : ℝ) * sphBoostQ4 B H i z * hb2
      rw [hl, hr] at hm
      have hb2_nn : 0 ≤ (sphLapseBT4 B H i z)⁻¹ ^ 2 := sq_nonneg _
      have hcg_nn : 0 ≤ C_g00 * (sphLapseBT4 B H i z)⁻¹ ^ 2 := mul_nonneg hC_g00_pos.le hb2_nn
      linarith only [hm, hcg_nn, hq_nn]
    -- Bound |(K5 - b_T * χ_{AD}) / b_T| term-by-term
    have ht1 : |pderiv4 0 (fun r => γ_chart H i r A D) z *
        (sphVel4 B H i z 0 / sphLapseBT4 B H i z)| ≤
        C_H * (C_g00 * (sphLapseBT4 B H i z)⁻¹ ^ 2 + sphBoostQ4 B H i z) := by
      rw [abs_mul, abs_of_pos (div_pos hv0_pos hbT_pos)]
      exact mul_le_mul (hdγ_b A D).1 hv0_div_bT (div_nonneg hv0_pos.le hbT_pos.le) hCH_pos.le
    have ht2 : |∑ E : Fin 2,
        (pderiv4 (angIdx4 E) (fun r => γ_chart H i r A D) z -
          pderiv4 (angIdx4 D) (fun r => γ_chart H i r A E) z -
          pderiv4 (angIdx4 A) (fun r => γ_chart H i r E D) z) * utv E| ≤
        6 * C_H * C_tv * (1 + sphBoostQ4 B H i z) := by
      have heach : ∀ E : Fin 2,
          |(pderiv4 (angIdx4 E) (fun r => γ_chart H i r A D) z -
            pderiv4 (angIdx4 D) (fun r => γ_chart H i r A E) z -
            pderiv4 (angIdx4 A) (fun r => γ_chart H i r E D) z) * utv E| ≤
          3 * C_H * C_tv * Real.sqrt (sphBoostQ4 B H i z) := by
        intro E
        rw [abs_mul]
        have h3g : |pderiv4 (angIdx4 E) (fun r => γ_chart H i r A D) z -
            pderiv4 (angIdx4 D) (fun r => γ_chart H i r A E) z -
            pderiv4 (angIdx4 A) (fun r => γ_chart H i r E D) z| ≤ 3 * C_H := by
          have b1 := (hdγ_b A D).2 E
          have b2 := (hdγ_b A E).2 D
          have b3 := (hdγ_b E D).2 A
          refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
          linarith only [b1, b2, b3]
        calc |(pderiv4 (angIdx4 E) (fun r => γ_chart H i r A D) z -
                pderiv4 (angIdx4 D) (fun r => γ_chart H i r A E) z -
                pderiv4 (angIdx4 A) (fun r => γ_chart H i r E D) z)| * |utv E|
            ≤ (3 * C_H) * (C_tv * Real.sqrt (sphBoostQ4 B H i z)) :=
              mul_le_mul h3g (hutv_b E) (abs_nonneg _) (by positivity)
          _ = 3 * C_H * C_tv * Real.sqrt (sphBoostQ4 B H i z) := by ring
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc (∑ E : Fin 2, |((pderiv4 (angIdx4 E) (fun r => γ_chart H i r A D) z -
              pderiv4 (angIdx4 D) (fun r => γ_chart H i r A E) z -
              pderiv4 (angIdx4 A) (fun r => γ_chart H i r E D) z) * utv E)|)
          ≤ ∑ _E : Fin 2, (3 * C_H * C_tv * Real.sqrt (sphBoostQ4 B H i z)) :=
            Finset.sum_le_sum fun E _ => heach E
        _ = 6 * C_H * C_tv * Real.sqrt (sphBoostQ4 B H i z) := by
            simp; ring
        _ ≤ 6 * C_H * C_tv * (1 + sphBoostQ4 B H i z) :=
            mul_le_mul_of_nonneg_left hsqrt_le_1q (by positivity)
    have hΩinv_le : (Ω_chart H i z)⁻¹ ≤ c_0⁻¹ := inv_anti₀ hc0_pos hΩ_lo
    have ht3 : |(Ω_chart H i z)⁻¹ *
        (pderiv4 (angIdx4 A) (Ω_chart H i) z * sphBoostZ4 B H i z D +
          pderiv4 (angIdx4 D) (Ω_chart H i) z * sphBoostZ4 B H i z A)| ≤
        (2 * C_H * C_Z / c_0) * (1 + sphBoostQ4 B H i z) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hΩ_pos)]
      have hm : |pderiv4 (angIdx4 A) (Ω_chart H i) z * sphBoostZ4 B H i z D +
          pderiv4 (angIdx4 D) (Ω_chart H i) z * sphBoostZ4 B H i z A| ≤
          2 * C_H * C_Z * Real.sqrt (sphBoostQ4 B H i z) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have m0 := mul_le_mul (hdΩ_b.2 A) (hZ_bound D) (abs_nonneg _) hCH_pos.le
        have m1 := mul_le_mul (hdΩ_b.2 D) (hZ_bound A) (abs_nonneg _) hCH_pos.le
        linarith only [m0, m1]
      calc (Ω_chart H i z)⁻¹ * _
          ≤ c_0⁻¹ * (2 * C_H * C_Z * Real.sqrt (sphBoostQ4 B H i z)) :=
            mul_le_mul hΩinv_le hm (abs_nonneg _) (by positivity)
        _ = (2 * C_H * C_Z / c_0) * Real.sqrt (sphBoostQ4 B H i z) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ (2 * C_H * C_Z / c_0) * (1 + sphBoostQ4 B H i z) :=
            mul_le_mul_of_nonneg_left hsqrt_le_1q (by positivity)
    have ht4 : |(2 * Ω_chart H i z)⁻¹ *
        (sphBoostZ4 B H i z D *
          (pderiv4 0 (fun r => bv_chart H i r 0) z * γ_chart H i z A 0 +
            pderiv4 0 (fun r => bv_chart H i r 1) z * γ_chart H i z A 1) +
         sphBoostZ4 B H i z A *
          (pderiv4 0 (fun r => bv_chart H i r 0) z * γ_chart H i z D 0 +
            pderiv4 0 (fun r => bv_chart H i r 1) z * γ_chart H i z D 1))| ≤
        (4 * C_H ^ 2 * C_Z / c_0) * (1 + sphBoostQ4 B H i z) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr (mul_pos two_pos hΩ_pos))]
      have hbg : ∀ E : Fin 2,
          |pderiv4 0 (fun r => bv_chart H i r 0) z * γ_chart H i z E 0 +
            pderiv4 0 (fun r => bv_chart H i r 1) z * γ_chart H i z E 1| ≤ 4 * C_H ^ 2 := by
        intro E
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have m0 := mul_le_mul (hbv_b 0).2.1 (hγ_entry E 0) (abs_nonneg _) hCH_pos.le
        have m1 := mul_le_mul (hbv_b 1).2.1 (hγ_entry E 1) (abs_nonneg _) hCH_pos.le
        dsimp [γ_mat2] at m0 m1
        have hr1 : C_H * (2 * C_H) = 2 * C_H ^ 2 := by ring
        rw [hr1] at m0 m1
        linarith only [m0, m1]
      have hm : |sphBoostZ4 B H i z D *
          (pderiv4 0 (fun r => bv_chart H i r 0) z * γ_chart H i z A 0 +
            pderiv4 0 (fun r => bv_chart H i r 1) z * γ_chart H i z A 1) +
         sphBoostZ4 B H i z A *
          (pderiv4 0 (fun r => bv_chart H i r 0) z * γ_chart H i z D 0 +
            pderiv4 0 (fun r => bv_chart H i r 1) z * γ_chart H i z D 1)| ≤
          8 * C_H ^ 2 * C_Z * Real.sqrt (sphBoostQ4 B H i z) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have m0 := mul_le_mul (hZ_bound D) (hbg A) (abs_nonneg _) (by positivity)
        have m1 := mul_le_mul (hZ_bound A) (hbg D) (abs_nonneg _) (by positivity)
        have hr2 : (C_Z * Real.sqrt (sphBoostQ4 B H i z)) * (4 * C_H ^ 2) =
            4 * C_H ^ 2 * C_Z * Real.sqrt (sphBoostQ4 B H i z) := by ring
        rw [hr2] at m0 m1
        linarith only [m0, m1]
      have h2inv : (2 * Ω_chart H i z)⁻¹ ≤ (2 * c_0)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith only [hΩ_lo])
      calc (2 * Ω_chart H i z)⁻¹ * _
          ≤ (2 * c_0)⁻¹ * (8 * C_H ^ 2 * C_Z * Real.sqrt (sphBoostQ4 B H i z)) :=
            mul_le_mul h2inv hm (abs_nonneg _) (by positivity)
        _ = (4 * C_H ^ 2 * C_Z / c_0) * Real.sqrt (sphBoostQ4 B H i z) := by
            rw [mul_inv_rev, div_eq_mul_inv]; ring
        _ ≤ (4 * C_H ^ 2 * C_Z / c_0) * (1 + sphBoostQ4 B H i z) :=
            mul_le_mul_of_nonneg_left hsqrt_le_1q (by positivity)
    have ht5 : |sphBoostZ4 B H i z D *
        (pderiv4 0 (fun r => γ_chart H i r A 0) z * utv 0 +
          pderiv4 0 (fun r => γ_chart H i r A 1) z * utv 1) +
       sphBoostZ4 B H i z A *
        (pderiv4 0 (fun r => γ_chart H i r D 0) z * utv 0 +
          pderiv4 0 (fun r => γ_chart H i r D 1) z * utv 1)| ≤
        4 * C_H * C_Z * C_tv * sphBoostQ4 B H i z := by
      have hgu : ∀ E : Fin 2,
          |pderiv4 0 (fun r => γ_chart H i r E 0) z * utv 0 +
            pderiv4 0 (fun r => γ_chart H i r E 1) z * utv 1| ≤
          2 * C_H * C_tv * Real.sqrt (sphBoostQ4 B H i z) := by
        intro E
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have m0 := mul_le_mul (hdγ_b E 0).1 (hutv_b 0) (abs_nonneg _) hCH_pos.le
        have m1 := mul_le_mul (hdγ_b E 1).1 (hutv_b 1) (abs_nonneg _) hCH_pos.le
        linarith only [m0, m1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have m0 := mul_le_mul (hZ_bound D) (hgu A) (abs_nonneg _) (by positivity)
      have m1 := mul_le_mul (hZ_bound A) (hgu D) (abs_nonneg _) (by positivity)
      have hsq : Real.sqrt (sphBoostQ4 B H i z) * Real.sqrt (sphBoostQ4 B H i z) =
          sphBoostQ4 B H i z := Real.mul_self_sqrt hq_nn
      have hprod_eq : (C_Z * Real.sqrt (sphBoostQ4 B H i z)) *
          (2 * C_H * C_tv * Real.sqrt (sphBoostQ4 B H i z)) =
          2 * C_H * C_Z * C_tv * sphBoostQ4 B H i z := by
        calc (C_Z * Real.sqrt (sphBoostQ4 B H i z)) *
              (2 * C_H * C_tv * Real.sqrt (sphBoostQ4 B H i z))
            = 2 * C_H * C_Z * C_tv *
                (Real.sqrt (sphBoostQ4 B H i z) * Real.sqrt (sphBoostQ4 B H i z)) := by ring
          _ = 2 * C_H * C_Z * C_tv * sphBoostQ4 B H i z := by rw [hsq]
      rw [hprod_eq] at m0 m1
      linarith only [m0, m1]
    have ht6 : |2 * (Ω_chart H i z)⁻¹ * pderiv4 0 (Ω_chart H i) z *
        sphBoostZ4 B H i z A * sphBoostZ4 B H i z D| ≤
        (2 * C_H * C_Z ^ 2 / c_0) * sphBoostQ4 B H i z := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
        abs_of_pos (inv_pos.mpr hΩ_pos)]
      have mZ := mul_le_mul (hZ_bound A) (hZ_bound D) (abs_nonneg _) (by positivity)
      have hsq : Real.sqrt (sphBoostQ4 B H i z) * Real.sqrt (sphBoostQ4 B H i z) =
          sphBoostQ4 B H i z := Real.mul_self_sqrt hq_nn
      have mΩ := mul_le_mul hΩinv_le hdΩ_b.1 (abs_nonneg _) (by positivity)
      calc 2 * (Ω_chart H i z)⁻¹ * |pderiv4 0 (Ω_chart H i) z| *
            |sphBoostZ4 B H i z A| * |sphBoostZ4 B H i z D|
          = 2 * ((Ω_chart H i z)⁻¹ * |pderiv4 0 (Ω_chart H i) z|) *
              (|sphBoostZ4 B H i z A| * |sphBoostZ4 B H i z D|) := by ring
        _ ≤ 2 * (c_0⁻¹ * C_H) *
              ((C_Z * Real.sqrt (sphBoostQ4 B H i z)) *
                (C_Z * Real.sqrt (sphBoostQ4 B H i z))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left mΩ zero_le_two) mZ (by positivity) (by positivity)
        _ = (2 * C_H * C_Z ^ 2 / c_0) *
              (Real.sqrt (sphBoostQ4 B H i z) * Real.sqrt (sphBoostQ4 B H i z)) := by
            rw [div_eq_mul_inv]; ring
        _ = (2 * C_H * C_Z ^ 2 / c_0) * sphBoostQ4 B H i z := by rw [hsq]
    have hK5_abs : |(K5 - sphLapseBT4 B H i z * χ_chart H i z A D) / sphLapseBT4 B H i z| ≤
        C_H * (C_g00 * (sphLapseBT4 B H i z)⁻¹ ^ 2 + sphBoostQ4 B H i z) +
        6 * C_H * C_tv * (1 + sphBoostQ4 B H i z) +
        (2 * C_H * C_Z / c_0) * (1 + sphBoostQ4 B H i z) +
        (4 * C_H ^ 2 * C_Z / c_0) * (1 + sphBoostQ4 B H i z) +
        4 * C_H * C_Z * C_tv * sphBoostQ4 B H i z +
        (2 * C_H * C_Z ^ 2 / c_0) * sphBoostQ4 B H i z := by
      rw [hK5_div]
      refine (abs_add_le _ _).trans (add_le_add ?_ ht6)
      refine (abs_sub _ _).trans (add_le_add ?_ ht5)
      refine (abs_add_le _ _).trans (add_le_add ?_ ht4)
      refine (abs_add_le _ _).trans (add_le_add ?_ ht3)
      exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
    -- Combine hkm5 and hK5_abs:
    -- hkm5 says |2 * 0 - 2 * (-b_T * dirDeriv(S̃_A, Z_D)) + K5| ≤ 3 * C_obs^2 * extMetricDerivSum4
    have hmain_id : sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphBoostZ4 B H i r D) z +
        sphShearC4 H i z A D =
        (2 * sphLapseBT4 B H i z)⁻¹ *
          (2 * 0 - 2 * (-sphLapseBT4 B H i z *
            sphDirDeriv4 (sphScreenLift4 B H i z A) (fun z' => sphBoostZ4 B H i z' D) z) + K5) -
        (1 / 2 : ℝ) * ((K5 - sphLapseBT4 B H i z * χ_chart H i z A D) / sphLapseBT4 B H i z) := by
      unfold sphShearC4
      simp only [Matrix.of_apply]
      have hb_inv : sphLapseBT4 B H i z * (sphLapseBT4 B H i z)⁻¹ = 1 :=
        mul_inv_cancel₀ hbT_pos.ne'
      rw [mul_inv_rev, div_eq_mul_inv]
      linear_combination
        -(sphDirDeriv4 (sphScreenLift4 B H i z A) (fun z' => sphBoostZ4 B H i z' D) z) * hb_inv -
        (1 / 2 : ℝ) * χ_chart H i z A D * hb_inv
    rw [hmain_id]
    have hkm5' : |2 * 0 - 2 * (-sphLapseBT4 B H i z *
        sphDirDeriv4 (sphScreenLift4 B H i z A) (fun z' => sphBoostZ4 B H i z' D) z) + K5| ≤
        3 * C_obs ^ 2 * extMetricDerivSum4 g_ext B.c w := hkm5.trans hrhs5
    have hpart1 : |(2 * sphLapseBT4 B H i z)⁻¹ *
        (2 * 0 - 2 * (-sphLapseBT4 B H i z *
          sphDirDeriv4 (sphScreenLift4 B H i z A) (fun z' => sphBoostZ4 B H i z' D) z) + K5)| ≤
        3 * C_obs ^ 2 * ((sphLapseBT4 B H i z)⁻¹ * extMetricDerivSum4 g_ext B.c w) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr (mul_pos two_pos hbT_pos))]
      calc (2 * sphLapseBT4 B H i z)⁻¹ * _
          ≤ (2 * sphLapseBT4 B H i z)⁻¹ * (3 * C_obs ^ 2 * extMetricDerivSum4 g_ext B.c w) :=
            mul_le_mul_of_nonneg_left hkm5' (by positivity)
        _ ≤ (sphLapseBT4 B H i z)⁻¹ * (3 * C_obs ^ 2 * extMetricDerivSum4 g_ext B.c w) :=
            mul_le_mul_of_nonneg_right
              (inv_anti₀ hbT_pos (by linarith only [hbT_pos])) (by positivity)
        _ = 3 * C_obs ^ 2 * ((sphLapseBT4 B H i z)⁻¹ * extMetricDerivSum4 g_ext B.c w) := by ring
    have hpart2 : |(1 / 2 : ℝ) *
        ((K5 - sphLapseBT4 B H i z * χ_chart H i z A D) / sphLapseBT4 B H i z)| ≤
        |(K5 - sphLapseBT4 B H i z * χ_chart H i z A D) / sphLapseBT4 B H i z| := by
      rw [abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
      have habs_nn := abs_nonneg ((K5 - sphLapseBT4 B H i z * χ_chart H i z A D) / sphLapseBT4 B H i z)
      linarith only [habs_nn]
    refine (abs_sub _ _).trans ((add_le_add hpart1 (hpart2.trans hK5_abs)).trans ?_)
    have hb2_nn : 0 ≤ (sphLapseBT4 B H i z)⁻¹ ^ 2 := sq_nonneg _
    have hbdg_nn : 0 ≤ (sphLapseBT4 B H i z)⁻¹ * extMetricDerivSum4 g_ext B.c w :=
      mul_nonneg (inv_nonneg.mpr hbT_pos.le) hdg_ext_nn
    have hC5_le : C_5 ≤ C_kosz := by dsimp [C_kosz]; linarith only [hCZ_pos, hC1_pos, hC34_pos]
    have hstep5 :
        3 * C_obs ^ 2 * ((sphLapseBT4 B H i z)⁻¹ * extMetricDerivSum4 g_ext B.c w) +
          (C_H * (C_g00 * (sphLapseBT4 B H i z)⁻¹ ^ 2 + sphBoostQ4 B H i z) +
            6 * C_H * C_tv * (1 + sphBoostQ4 B H i z) +
            (2 * C_H * C_Z / c_0) * (1 + sphBoostQ4 B H i z) +
            (4 * C_H ^ 2 * C_Z / c_0) * (1 + sphBoostQ4 B H i z) +
            4 * C_H * C_Z * C_tv * sphBoostQ4 B H i z +
            (2 * C_H * C_Z ^ 2 / c_0) * sphBoostQ4 B H i z) ≤
        C_5 * (1 + (sphLapseBT4 B H i z)⁻¹ ^ 2 + sphBoostQ4 B H i z +
          (sphLapseBT4 B H i z)⁻¹ * extMetricDerivSum4 g_ext B.c w) := by
      dsimp [C_5]
      have e1 : 0 ≤ (C_H * C_g00) * (1 + sphBoostQ4 B H i z +
          (sphLapseBT4 B H i z)⁻¹ * extMetricDerivSum4 g_ext B.c w) := by positivity
      have e2 : 0 ≤ (C_H + 4 * C_H * C_Z * C_tv + 2 * C_H * C_Z ^ 2 / c_0) *
          (1 + (sphLapseBT4 B H i z)⁻¹ ^ 2 +
            (sphLapseBT4 B H i z)⁻¹ * extMetricDerivSum4 g_ext B.c w) := by positivity
      have e3 : 0 ≤ (6 * C_H * C_tv + 2 * C_H * C_Z / c_0 + 4 * C_H ^ 2 * C_Z / c_0) *
          ((sphLapseBT4 B H i z)⁻¹ ^ 2 +
            (sphLapseBT4 B H i z)⁻¹ * extMetricDerivSum4 g_ext B.c w) := by positivity
      have e4 : 0 ≤ (3 * C_obs ^ 2) *
          (1 + (sphLapseBT4 B H i z)⁻¹ ^ 2 + sphBoostQ4 B H i z) := by positivity
      have e5 : 0 ≤ 1 * (1 + (sphLapseBT4 B H i z)⁻¹ ^ 2 + sphBoostQ4 B H i z +
          (sphLapseBT4 B H i z)⁻¹ * extMetricDerivSum4 g_ext B.c w) := by positivity
      linarith only [e1, e2, e3, e4, e5]
    exact hstep5.trans (mul_le_mul_of_nonneg_right hC5_le (by positivity))
  exact ⟨hbound1, hZ_bound_Ck, hbound3, hbound4, hbound5⟩

end TruthMines.Results.BlackHoleCauchyHorizonInextendibility
