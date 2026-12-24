module

public import TruthMines.BlackHoleUniqueness.OpenMetricRealization
public import TruthMines.StrongCosmicCensorship.CauchyHorizonScreenCurrent
public import TruthMines.StrongCosmicCensorship.OneSidedCauchyHorizonVacuumKernel

/-!
# Non-Special-Holonomy 4D Pure-Vacuum Non-Vacuity & Sharpness Witness for One-Sided Cauchy-Horizon Curvature Inextendibility

Explicit, self-contained four-dimensional pure Einstein vacuum (`IsVacuum`) spacetime
`(futureHorizonDomain4, redshiftSzekeresVacuumMetric4, redshiftSzekeresVacuumTimeOrient4)` built
from the `c = t⁶` (`w(c) = c^{-1/6}`) Euler–Poisson–Darboux kernel superposition with Cauchy-horizon
redshift area factor `3 + u - v > 2` on `futureHorizonDomain4 = (-1, +∞)_u × (-1, 0)_v × ℝ²`:

1. **Exact 4D Pure Einstein Vacuum without Special Holonomy (`redshiftSzekeresVacuumMetric4_isVacuum`,
   `redshiftSzekeresVacuum_riemannBivector_ker_trivial`,
   `redshiftSzekeresVacuum_no_curvatureKernel_tangent`)**:
   Solves the vacuum Einstein equations `Ric = 0` everywhere on `futureHorizonDomain4`, has trivial
   `6 × 6` lowered Riemann bivector kernel at `szekeresRefPoint4 = (0, -1/2, 0, 0)`, and has zero
   curvature-kernel / parallel tangent vectors at `szekeresRefPoint4` (excluding pp-waves and
   special Lorentz holonomy).
2. **Kernel-Verified Instantiation of Main Theorems 1A & 1B
   (`redshiftSzekeresVacuumCollar4`, `redshiftSzekeresVacuumGlobal4`,
   `redshiftSzekeresVacuum_hasRedshiftCurvatureTailBlowUp4`)**:
   Under the regular horizon-crossing coordinate reparametrization
   `V(v) = -(∫_v^0 exp(2 η(0, s)) ds) / V_raw ∈ (-1, 0)` (canceling the singular redshift integral
   of `2 η(u, v)` identically so `Ω_ch(u, V)` is `C^∞` on the open collar, extends continuously
   through `V = 0`, and satisfies `0 < Ω_lo ≤ Ω_ch ≤ Ω_hi` on compact `u`-strips uniformly in
   `V ∈ (-1, 0)`), the transverse envelope `M_V(V) = 1 + (-V)⁻¹ (4 - log(-V))⁻²` belongs to
   `L¹(-1, 0)` with finite first moment `∫_{-1}^0 (-V) M_V(V)² dV < ∞`, while the
   Eddington–Finkelstein renormalized tidal curvature has uniformly bounded amplitude and
   `u̲`-derivative on `[1, ∞)` (`fLSRealRedshift_c1_bounds`) and eventual lower bound
   `|f_LS(u₀, u̲, θ)| ≥ c_tail u̲⁻²` (`c_tail² / u̲ ≤ u̲³ ‖f_LS‖²`, so `∫_1^∞ u̲³ ‖f_LS‖² du̲ = ∞` at
   `q_pow = 3`). Applying Main Theorem 1B directly yields `¬ IsFutureC0W1pLocExtendible4 ... s` for
   every finite `s > 1` (specifically `s = 2`, `¬ IsFutureC0W1pLocExtendible4 ... 2`).
3. **Endpoint `C⁰ ∩ W^{1,1}_{loc}` Even-Reflection Extension and Sharp Spectrum `{1}`
   (`isFutureC0W1pLocExtendible4_redshiftSzekeresVacuum_one`,
   `nonspecial_holonomy_vacuum_oneSidedCauchyHorizon_witness`)**:
   Even reflection in the regular horizon-crossing coordinate `(u, V, x, y)` yields a future
   `C⁰ ∩ W^{1,1}_{loc}` Lorentzian extension (`s = 1`), proving both non-vacuity of the one-sided
   Cauchy-horizon curvature theorem in non-special-holonomy 4D pure vacuum and sharpness of the
   `s ∈ (1, ∞)` exponent threshold (`futureSobolevSpectrum4 = {1}`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix

namespace TruthMines.StrongCosmicCensorship

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.BlackHoleUniqueness.ManifoldCurvature
open TruthMines.BlackHoleUniqueness.ManifoldVacuum
open TruthMines.BlackHoleUniqueness.ManifoldKilling.OpenModel

local notation "I₄" => 𝓘(ℝ, Vec4)

private lemma mkVec4_0 (a b c d : ℝ) : mkVec4 a b c d 0 = a := rfl
private lemma mkVec4_1 (a b c d : ℝ) : mkVec4 a b c d 1 = b := rfl

/-! ## Section 1: Global Horizon-Crossing Collar Chart `redshiftCollarChart4` -/

/-- Open collar target `{z : Vec4 | z 0 ∈ (-1, +∞) ∧ z 1 ∈ (-1, 0) ∧ (z 2, z 3) ∈ ℝ²}`. -/
def redshiftCollarTarget4 : Set Vec4 :=
  {z : Vec4 | z 0 ∈ Set.Ioi (-1 : ℝ) ∧ z 1 ∈ Set.Ioo (-1 : ℝ) 0 ∧ (z 2, z 3) ∈ (Set.univ : Set (ℝ × ℝ))}

lemma redshiftCollarTarget4_mem_iff (z : Vec4) :
    z ∈ redshiftCollarTarget4 ↔ z ∈ (futureHorizonDomain4 : Set Vec4) := by
  change (z 0 ∈ Set.Ioi (-1 : ℝ) ∧ z 1 ∈ Set.Ioo (-1 : ℝ) 0 ∧
    (z 2, z 3) ∈ (Set.univ : Set (ℝ × ℝ))) ↔ (-1 < z 0 ∧ -1 < z 1 ∧ z 1 < 0)
  simp only [Set.mem_Ioi, Set.mem_Ioo, Set.mem_univ, and_true]

lemma redshiftCollarTarget4_eq_futureHorizon :
    redshiftCollarTarget4 = (futureHorizonDomain4 : Set Vec4) := by
  ext z; exact redshiftCollarTarget4_mem_iff z

lemma isOpen_redshiftCollarTarget4 : IsOpen redshiftCollarTarget4 := by
  rw [redshiftCollarTarget4_eq_futureHorizon]
  exact futureHorizonDomain4.isOpen

/-- Forward coordinate diffeomorphism `(u, v, x, y) ↦ (u, v_optRedshift v, x, y)` on `Vec4`. -/
def redshiftCollarVec4 (z : Vec4) : Vec4 :=
  mkVec4 (z 0) (v_optRedshift (z 1)) (z 2) (z 3)

/-- Inverse coordinate diffeomorphism `(u, V, x, y) ↦ (u, v_invRedshift V, x, y)` on `Vec4`. -/
def redshiftCollarInvVec4 (w : Vec4) : Vec4 :=
  mkVec4 (w 0) (v_invRedshift (w 1)) (w 2) (w 3)

lemma redshiftCollarVec4_mem_target {z : Vec4} (hz : z ∈ (futureHorizonDomain4 : Set Vec4)) :
    redshiftCollarVec4 z ∈ redshiftCollarTarget4 := by
  have hw := v_optRedshift_mem_Ioo ⟨hz.2.1, hz.2.2⟩
  refine ⟨?_, ⟨?_, ?_⟩, trivial⟩
  · simpa [redshiftCollarVec4, mkVec4] using hz.1
  · simpa [redshiftCollarVec4, mkVec4] using hw.1
  · simpa [redshiftCollarVec4, mkVec4] using hw.2

lemma redshiftCollarInvVec4_mem_domain {w : Vec4} (hw : w ∈ redshiftCollarTarget4) :
    redshiftCollarInvVec4 w ∈ (futureHorizonDomain4 : Set Vec4) := by
  have hv := v_invRedshift_mem_Ioo hw.2.1
  refine ⟨?_, ?_, ?_⟩
  · simpa [redshiftCollarInvVec4, mkVec4] using hw.1
  · simpa [redshiftCollarInvVec4, mkVec4] using hv.1
  · simpa [redshiftCollarInvVec4, mkVec4] using hv.2

lemma contDiffOn_redshiftCollarVec4 :
    ContDiffOn ℝ (⊤ : ℕ∞) redshiftCollarVec4 (futureHorizonDomain4 : Set Vec4) :=
  redshiftHorizonCoordChange4.contDiffOn_embVec

lemma contDiffOn_redshiftCollarInvVec4 :
    ContDiffOn ℝ (⊤ : ℕ∞) redshiftCollarInvVec4 redshiftCollarTarget4 := by
  have hvinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => v_invRedshift (w 1))
      redshiftCollarTarget4 :=
    contDiffOn_v_invRedshift.comp (coordCLM4 1).contDiff.contDiffOn (fun _w hw => hw.2.1)
  have hsum : redshiftCollarInvVec4 = fun w : Vec4 =>
      w 0 • basisVec4 0 + v_invRedshift (w 1) • basisVec4 1 +
        w 2 • basisVec4 2 + w 3 • basisVec4 3 := by
    ext w i
    fin_cases i <;> simp [redshiftCollarInvVec4, mkVec4, basisVec4_apply]
  rw [hsum]
  exact (((((coordCLM4 0).contDiff.contDiffOn).smul contDiffOn_const).add
    (hvinv.smul contDiffOn_const)).add
    (((coordCLM4 2).contDiff.contDiffOn).smul contDiffOn_const)).add
    (((coordCLM4 3).contDiff.contDiffOn).smul contDiffOn_const)

def redshiftCollarInvFun4 (w : Vec4) : futureHorizonDomain4 :=
  open Classical in
  if hw : w ∈ redshiftCollarTarget4 then
    ⟨redshiftCollarInvVec4 w, redshiftCollarInvVec4_mem_domain hw⟩
  else
    ⟨szekeresRefPoint4, szekeresRefPoint4_mem⟩

lemma contMDiffAt_redshiftCollarToFun4 (x : futureHorizonDomain4) :
    ContMDiffAt I₄ I₄ ∞ (fun q : futureHorizonDomain4 => redshiftCollarVec4 (q : Vec4)) x := by
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) redshiftCollarVec4 (x : Vec4) :=
    contDiffOn_redshiftCollarVec4.contDiffAt (futureHorizonDomain4.isOpen.mem_nhds x.2)
  exact hcd.contMDiffAt.comp x contMDiff_subtype_val.contMDiffAt

lemma contMDiffAt_redshiftCollarInvFun4 {w : Vec4} (hw : w ∈ redshiftCollarTarget4) :
    ContMDiffAt I₄ I₄ ∞ redshiftCollarInvFun4 w := by
  let g_open : futureHorizonDomain4 → futureHorizonDomain4 := fun q =>
    ⟨redshiftCollarInvVec4 (q : Vec4),
      redshiftCollarInvVec4_mem_domain ((redshiftCollarTarget4_mem_iff (q : Vec4)).mpr q.2)⟩
  have hg_val : ContMDiff I₄ I₄ ∞ (fun q : futureHorizonDomain4 => redshiftCollarInvVec4 (q : Vec4)) := by
    intro q
    have hq_t : (q : Vec4) ∈ redshiftCollarTarget4 :=
      (redshiftCollarTarget4_mem_iff (q : Vec4)).mpr q.2
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) redshiftCollarInvVec4 (q : Vec4) :=
      contDiffOn_redshiftCollarInvVec4.contDiffAt (isOpen_redshiftCollarTarget4.mem_nhds hq_t)
    exact hcd.contMDiffAt.comp q contMDiff_subtype_val.contMDiffAt
  have hg_cm : ContMDiff I₄ I₄ ∞ g_open :=
    contMDiff_codRestrict_opens futureHorizonDomain4 hg_val
      (fun q => redshiftCollarInvVec4_mem_domain ((redshiftCollarTarget4_mem_iff (q : Vec4)).mpr q.2))
  let w_dom : futureHorizonDomain4 := ⟨w, (redshiftCollarTarget4_mem_iff w).mp hw⟩
  let c₀ := chartAt Vec4 w_dom
  have hc₀ : c₀ ∈ IsManifold.maximalAtlas I₄ ∞ futureHorizonDomain4 :=
    IsManifold.chart_mem_maximalAtlas w_dom
  have hw_c₀ : w ∈ c₀.target := c₀.map_source (mem_chart_source Vec4 w_dom)
  have hcomp_cm : ContMDiffAt I₄ I₄ ∞ (g_open ∘ c₀.symm) w :=
    hg_cm.contMDiffAt.comp w (contMDiffAt_symm_of_mem_maximalAtlas hc₀ hw_c₀)
  have hev : redshiftCollarInvFun4 =ᶠ[𝓝 w] (g_open ∘ c₀.symm) := by
    filter_upwards [isOpen_redshiftCollarTarget4.mem_nhds hw, c₀.open_target.mem_nhds hw_c₀]
      with y hy hy_c₀
    apply Subtype.ext
    have hcoe : (c₀.symm y : Vec4) = y := c₀.right_inv hy_c₀
    unfold redshiftCollarInvFun4
    simp only [hy, ↓reduceDIte, Function.comp_apply, g_open, hcoe]
  exact hcomp_cm.congr_of_eventuallyEq hev

/-- Global smooth collar chart `c_ch : OpenPartialHomeomorph futureHorizonDomain4 Vec4` mapping
`(u, v, x, y)` onto `(u, V, x, y) = (u, v_optRedshift v, x, y) ∈ (-1, ∞) × (-1, 0) × ℝ²`. -/
def redshiftCollarChart4 : OpenPartialHomeomorph futureHorizonDomain4 Vec4 where
  toFun x := redshiftCollarVec4 (x : Vec4)
  invFun := redshiftCollarInvFun4
  source := Set.univ
  target := redshiftCollarTarget4
  map_source' x _ := redshiftCollarVec4_mem_target x.2
  map_target' _ _ := Set.mem_univ _
  left_inv' x _ := by
    have ht : redshiftCollarVec4 (x : Vec4) ∈ redshiftCollarTarget4 :=
      redshiftCollarVec4_mem_target x.2
    apply Subtype.ext
    have h1 : (redshiftCollarInvFun4 (redshiftCollarVec4 (x : Vec4)) : Vec4) =
        redshiftCollarInvVec4 (redshiftCollarVec4 (x : Vec4)) := by
      unfold redshiftCollarInvFun4; simp only [ht, ↓reduceDIte]
    rw [h1]
    ext i
    fin_cases i
    · simp [redshiftCollarInvVec4, redshiftCollarVec4, mkVec4]
    · simp only [Fin.mk_one, redshiftCollarInvVec4, redshiftCollarVec4, mkVec4_1]
      exact v_invRedshift_v_optRedshift ⟨x.2.2.1.le, x.2.2.2.le⟩
    · simp [redshiftCollarInvVec4, redshiftCollarVec4, mkVec4]
    · simp [redshiftCollarInvVec4, redshiftCollarVec4, mkVec4]
  right_inv' w hw := by
    have h1 : (redshiftCollarInvFun4 w : Vec4) = redshiftCollarInvVec4 w := by
      unfold redshiftCollarInvFun4; simp only [hw, ↓reduceDIte]
    rw [h1]
    ext i
    fin_cases i
    · simp [redshiftCollarInvVec4, redshiftCollarVec4, mkVec4]
    · simp only [Fin.mk_one, redshiftCollarInvVec4, redshiftCollarVec4, mkVec4_1]
      exact v_optRedshift_v_invRedshift ⟨hw.2.1.1.le, hw.2.1.2.le⟩
    · simp [redshiftCollarInvVec4, redshiftCollarVec4, mkVec4]
    · simp [redshiftCollarInvVec4, redshiftCollarVec4, mkVec4]
  open_source := isOpen_univ
  open_target := isOpen_redshiftCollarTarget4
  continuousOn_toFun := fun x _ => (contMDiffAt_redshiftCollarToFun4 x).continuousAt.continuousWithinAt
  continuousOn_invFun := fun _ hw => (contMDiffAt_redshiftCollarInvFun4 hw).continuousAt.continuousWithinAt

lemma redshiftCollarChart4_mem_maximalAtlas :
    redshiftCollarChart4 ∈ IsManifold.maximalAtlas I₄ ∞ futureHorizonDomain4 := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · intro x _
    exact (contMDiffAt_redshiftCollarToFun4 x).contMDiffWithinAt
  · intro w hw
    exact (contMDiffAt_redshiftCollarInvFun4 hw).contMDiffWithinAt

lemma redshiftCollarChart4_symm_coe {z : Vec4} (hz : z ∈ redshiftCollarTarget4) :
    (redshiftCollarChart4.symm z : Vec4) = redshiftCollarInvVec4 z := by
  change (redshiftCollarInvFun4 z : Vec4) = _
  unfold redshiftCollarInvFun4
  simp only [hz, ↓reduceDIte]

lemma mvfderiv_redshiftCollarChart4_apply (x : futureHorizonDomain4) (v : TangentSpace I₄ x) :
    mvfderiv I₄ redshiftCollarChart4 x v =
      mkVec4 ((show Vec4 from v) 0)
        (deriv v_optRedshift ((x : Vec4) 1) * (show Vec4 from v) 1)
        ((show Vec4 from v) 2)
        ((show Vec4 from v) 3) := by
  let w : Vec4 := v
  have hF_diff : DifferentiableAt ℝ redshiftCollarVec4 (x : Vec4) :=
    (contDiffOn_redshiftCollarVec4.contDiffAt (futureHorizonDomain4.isOpen.mem_nhds x.2)).differentiableAt
      (by simp)
  have hsub : MDifferentiableAt I₄ I₄ (fun q : futureHorizonDomain4 => (q : Vec4)) x :=
    (contMDiff_subtype_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hcomp : mfderiv I₄ I₄ (redshiftCollarVec4 ∘ fun q : futureHorizonDomain4 => (q : Vec4)) x =
      (mfderiv I₄ I₄ redshiftCollarVec4 (x : Vec4)).comp
        (mfderiv I₄ I₄ (fun q : futureHorizonDomain4 => (q : Vec4)) x) :=
    mfderiv_comp x hF_diff.mdifferentiableAt hsub
  have hid : mfderiv I₄ I₄ (fun q : futureHorizonDomain4 => (q : Vec4)) x v = w :=
    DFunLike.congr_fun (mfderiv_extChartAt_self (I := I₄) (x := x)) v
  have h1 : mvfderiv I₄ redshiftCollarChart4 x v =
      fderiv ℝ redshiftCollarVec4 (x : Vec4) w := by
    have hc := DFunLike.congr_fun hcomp v
    have hcomp_app :
        ((mfderiv I₄ I₄ redshiftCollarVec4 (x : Vec4)).comp
          (mfderiv I₄ I₄ (fun q : futureHorizonDomain4 => (q : Vec4)) x)) v =
        mfderiv I₄ I₄ redshiftCollarVec4 (x : Vec4)
          (mfderiv I₄ I₄ (fun q : futureHorizonDomain4 => (q : Vec4)) x v) := rfl
    have heq1 : mvfderiv I₄ redshiftCollarChart4 x v =
        mfderiv I₄ I₄ redshiftCollarVec4 (x : Vec4)
          (mfderiv I₄ I₄ (fun q : futureHorizonDomain4 => (q : Vec4)) x v) :=
      hc.trans hcomp_app
    have heq2 : mfderiv I₄ I₄ redshiftCollarVec4 (x : Vec4)
          (mfderiv I₄ I₄ (fun q : futureHorizonDomain4 => (q : Vec4)) x v) =
        fderiv ℝ redshiftCollarVec4 (x : Vec4) w := by
      rw [mfderiv_eq_fderiv]
      exact congrArg (fderiv ℝ redshiftCollarVec4 (x : Vec4)) hid
    exact heq1.trans heq2
  rw [h1]
  have hv_diff : DifferentiableAt ℝ v_optRedshift ((x : Vec4) 1) :=
    (contDiffOn_v_optRedshift.contDiffAt (isOpen_Ioo.mem_nhds ⟨x.2.2.1, x.2.2.2⟩)).differentiableAt
      (by simp)
  have hfd1 : HasFDerivAt (fun z : Vec4 => v_optRedshift (z 1))
      (deriv v_optRedshift ((x : Vec4) 1) • coordCLM4 1) (x : Vec4) := by
    have hdv0 : HasDerivAt v_optRedshift (deriv v_optRedshift ((x : Vec4) 1))
        (coordCLM4 1 (x : Vec4)) := hv_diff.hasDerivAt
    exact hdv0.comp_hasFDerivAt (x : Vec4) (coordCLM4 1).hasFDerivAt
  have hsum : redshiftCollarVec4 = fun z : Vec4 =>
      z 0 • basisVec4 0 + v_optRedshift (z 1) • basisVec4 1 +
        z 2 • basisVec4 2 + z 3 • basisVec4 3 := by
    ext z i; fin_cases i <;> simp [redshiftCollarVec4, mkVec4, basisVec4_apply]
  have hfd : HasFDerivAt redshiftCollarVec4
      (((coordCLM4 0).smulRight (basisVec4 0) +
        (deriv v_optRedshift ((x : Vec4) 1) • coordCLM4 1).smulRight (basisVec4 1)) +
        (coordCLM4 2).smulRight (basisVec4 2) +
        (coordCLM4 3).smulRight (basisVec4 3)) (x : Vec4) := by
    rw [hsum]
    exact ((((coordCLM4 0).hasFDerivAt.smul_const (basisVec4 0)).add
      (hfd1.smul_const (basisVec4 1))).add
      ((coordCLM4 2).hasFDerivAt.smul_const (basisVec4 2))).add
      ((coordCLM4 3).hasFDerivAt.smul_const (basisVec4 3))
  rw [hfd.fderiv]
  ext i
  fin_cases i <;> simp [w, mkVec4, basisVec4_apply, coordCLM4_apply, mul_comm]

lemma atlasField_redshiftCollarChart4_eq (x : futureHorizonDomain4) :
    (show Vec4 from AtlasChart.field redshiftCollarChart4 (basisVec4 0) x) = basisVec4 0 ∧
    (show Vec4 from AtlasChart.field redshiftCollarChart4 (basisVec4 1) x) =
      (deriv v_optRedshift ((x : Vec4) 1))⁻¹ • basisVec4 1 ∧
    (show Vec4 from AtlasChart.field redshiftCollarChart4 (basisVec4 2) x) = basisVec4 2 ∧
    (show Vec4 from AtlasChart.field redshiftCollarChart4 (basisVec4 3) x) = basisVec4 3 := by
  have hx_src : x ∈ redshiftCollarChart4.source := Set.mem_univ x
  have hinv := AtlasConnection.mvfderiv_chart_isInvertible
    redshiftCollarChart4 redshiftCollarChart4_mem_maximalAtlas hx_src
  obtain ⟨e_equiv, he_eq⟩ := hinv
  have hinj : Function.Injective (mvfderiv I₄ redshiftCollarChart4 x) := by
    rw [← he_eq]; exact e_equiv.injective
  have hpush : ∀ i : Fin 4,
      mvfderiv I₄ redshiftCollarChart4 x
        (AtlasChart.field redshiftCollarChart4 (basisVec4 i) x) = basisVec4 i :=
    fun i => AtlasChart.push_field redshiftCollarChart4 redshiftCollarChart4_mem_maximalAtlas
      (basisVec4 i) hx_src
  have hvp_ne : deriv v_optRedshift ((x : Vec4) 1) ≠ 0 :=
    (deriv_v_optRedshift_pos ⟨x.2.2.1, x.2.2.2⟩).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply hinj
    rw [hpush 0, mvfderiv_redshiftCollarChart4_apply]
    ext j; fin_cases j <;> simp [mkVec4, basisVec4_apply]
  · apply hinj
    rw [hpush 1, mvfderiv_redshiftCollarChart4_apply]
    ext j; fin_cases j <;> simp [mkVec4, basisVec4_apply, hvp_ne]
  · apply hinj
    rw [hpush 2, mvfderiv_redshiftCollarChart4_apply]
    ext j; fin_cases j <;> simp [mkVec4, basisVec4_apply]
  · apply hinj
    rw [hpush 3, mvfderiv_redshiftCollarChart4_apply]
    ext j; fin_cases j <;> simp [mkVec4, basisVec4_apply]

/-! ## Section 2: Master Chain-Rule Partial Derivatives and `OneSidedCauchyHorizonCollar4` -/

/-- Master chain-rule partial-derivative evaluator on `redshiftCollarTarget4` for any `C¹` function
`z ↦ Ψ (z 0) (v_invRedshift (z 1))` independent of the angular coordinates `(z 2, z 3)`. -/
lemma pderiv4_comp_u_vinv {Ψ : ℝ → ℝ → ℝ}
    (hΨ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => Ψ p.1 p.2)
      (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0))
    {z : Vec4} (hz : z ∈ redshiftCollarTarget4) :
    let u := z 0
    let w := z 1
    let v := v_invRedshift w
    let F : Vec4 → ℝ := fun y => Ψ (y 0) (v_invRedshift (y 1))
    pderiv4 0 F z = deriv (fun t => Ψ t v) u ∧
    pderiv4 1 F z = deriv (Ψ u) v * deriv v_invRedshift w ∧
    pderiv4 2 F z = 0 ∧
    pderiv4 3 F z = 0 := by
  intro u w v F
  have hu : -1 < u := hz.1
  have hw : w ∈ Set.Ioo (-1 : ℝ) 0 := hz.2.1
  have hv : v ∈ Set.Ioo (-1 : ℝ) 0 := v_invRedshift_mem_Ioo hw
  have hmap_c1 : ContDiffOn ℝ 1 (fun y : Vec4 => (y 0, v_invRedshift (y 1)))
      redshiftCollarTarget4 :=
    ((coordCLM4 0).contDiff.contDiffOn).prodMk
      ((contDiffOn_v_invRedshift.of_le (WithTop.coe_le_coe.mpr le_top)).comp
        (coordCLM4 1).contDiff.contDiffOn (fun _y hy => hy.2.1))
  have hF_c1 : ContDiffOn ℝ 1 F redshiftCollarTarget4 :=
    hΨ.comp hmap_c1 (fun _y hy => ⟨hy.1, v_invRedshift_mem_Ioo hy.2.1⟩)
  have hF_diff : DifferentiableAt ℝ F z :=
    (hF_c1.contDiffAt (isOpen_redshiftCollarTarget4.mem_nhds hz)).differentiableAt one_ne_zero
  have hΨ_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ => Ψ p.1 p.2) (u, v) :=
    (hΨ.contDiffAt ((isOpen_Ioi.prod isOpen_Ioo).mem_nhds
      (show (u, v) ∈ _ from ⟨hu, hv⟩))).differentiableAt one_ne_zero
  have hvinv_diff : DifferentiableAt ℝ v_invRedshift w :=
    (contDiffOn_v_invRedshift.contDiffAt (isOpen_Ioo.mem_nhds hw)).differentiableAt (by simp)
  have hline : ∀ μ : Fin 4,
      HasDerivAt (fun t : ℝ => F (z + t • basisVec4 μ)) (pderiv4 μ F z) 0 := by
    intro μ
    have hγ : HasDerivAt (fun t : ℝ => z + t • basisVec4 μ) (basisVec4 μ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 μ)).const_add z
    have h0 : z + (0 : ℝ) • basisVec4 μ = z := by simp
    have hfd : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • basisVec4 μ) := by
      rw [h0]; exact hF_diff.hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hγ).congr_deriv rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfn : (fun t : ℝ => F (z + t • basisVec4 0)) = fun t : ℝ => Ψ (u + t) v := by
      ext t; dsimp only [F, u, v, w]; simp [basisVec4_apply]
    have hd_rhs : HasDerivAt (fun t : ℝ => Ψ (u + t) v) (deriv (fun s => Ψ s v) u) 0 := by
      have hu_d : DifferentiableAt ℝ (fun s => Ψ s v) u := by
        have hc := hΨ_diff.hasFDerivAt.comp_hasDerivAt u
          ((hasDerivAt_id u).prodMk (hasDerivAt_const u v))
        exact hc.differentiableAt
      have hadd : HasDerivAt (fun t : ℝ => u + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add u
      have hu0 : u + 0 = u := add_zero u
      have hd : HasDerivAt (fun s => Ψ s v) (deriv (fun s => Ψ s v) u) (u + 0) := by
        rw [hu0]; exact hu_d.hasDerivAt
      have hc_u : HasDerivAt (fun t : ℝ => Ψ (u + t) v) (deriv (fun s => Ψ s v) u * 1) 0 :=
        hd.comp (0 : ℝ) hadd
      exact hc_u.congr_deriv (mul_one _)
    have h1 := hline 0
    rw [hfn] at h1
    exact h1.unique hd_rhs
  · have hfn : (fun t : ℝ => F (z + t • basisVec4 1)) =
        fun t : ℝ => Ψ u (v_invRedshift (w + t)) := by
      ext t; dsimp only [F, u, w]; simp [basisVec4_apply]
    have hd_rhs : HasDerivAt (fun t : ℝ => Ψ u (v_invRedshift (w + t)))
        (deriv (Ψ u) v * deriv v_invRedshift w) 0 := by
      have hv_d : DifferentiableAt ℝ (Ψ u) v := by
        have hc := hΨ_diff.hasFDerivAt.comp_hasDerivAt v
          ((hasDerivAt_const v u).prodMk (hasDerivAt_id v))
        exact hc.differentiableAt
      have hadd : HasDerivAt (fun t : ℝ => w + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add w
      have hw0 : w + 0 = w := add_zero w
      have hvinv0 : HasDerivAt v_invRedshift (deriv v_invRedshift w) (w + 0) := by
        rw [hw0]; exact hvinv_diff.hasDerivAt
      have hc1 : HasDerivAt (fun t : ℝ => v_invRedshift (w + t)) (deriv v_invRedshift w) 0 :=
        (hvinv0.comp (0 : ℝ) hadd).congr_deriv (mul_one _)
      have hv0 : v_invRedshift (w + 0) = v := by rw [hw0]
      have hd : HasDerivAt (Ψ u) (deriv (Ψ u) v) (v_invRedshift (w + 0)) := by
        rw [hv0]; exact hv_d.hasDerivAt
      have hc2 : HasDerivAt (fun t : ℝ => Ψ u (v_invRedshift (w + t)))
          (deriv (Ψ u) v * deriv v_invRedshift w) 0 :=
        hd.comp (0 : ℝ) hc1
      exact hc2
    have h1 := hline 1
    rw [hfn] at h1
    exact h1.unique hd_rhs
  · have hfn : (fun t : ℝ => F (z + t • basisVec4 2)) = fun _t : ℝ => Ψ u v := by
      ext t; dsimp only [F, u, v, w]; simp [basisVec4_apply]
    have h1 := hline 2
    rw [hfn] at h1
    exact h1.unique (hasDerivAt_const (0 : ℝ) (Ψ u v))
  · have hfn : (fun t : ℝ => F (z + t • basisVec4 3)) = fun _t : ℝ => Ψ u v := by
      ext t; dsimp only [F, u, v, w]; simp [basisVec4_apply]
    have h1 := hline 3
    rw [hfn] at h1
    exact h1.unique (hasDerivAt_const (0 : ℝ) (Ψ u v))

/-- Collar lapse `Ω_ch(z) = √V_raw * exp(deltaEtaRedshift (z 0) (v_invRedshift (z 1)))`. -/
def omegaChRedshift (z : Vec4) : ℝ :=
  Real.sqrt V_rawRedshift * Real.exp (deltaEtaRedshift (z 0) (v_invRedshift (z 1)))

/-- Collar screen metric entry `γ_a(z) = exp(2 (σ(u, v) + sgn_a ψ(u, v)))`. -/
def gammaDiagEntryRedshift (sgn : ℝ) (z : Vec4) : ℝ :=
  Real.exp (2 * (sigmaRedshiftSzek (z 0) (v_invRedshift (z 1)) +
    sgn * psiRedshiftSzek (z 0) (v_invRedshift (z 1))))

lemma gammaDiagEntryRedshift_pos (sgn : ℝ) (z : Vec4) :
    0 < gammaDiagEntryRedshift sgn z :=
  Real.exp_pos _

private lemma quad_diagonal2 (d₀ d₁ : ℝ) (w : Fin 2 → ℝ) :
    (∑ a : Fin 2, ∑ b : Fin 2, Matrix.diagonal ![d₀, d₁] a b * w a * w b) =
      d₀ * w 0 ^ 2 + d₁ * w 1 ^ 2 := by
  simp [Fin.sum_univ_two, Matrix.diagonal]
  ring

/-- Collar `2 × 2` diagonal screen metric `γ_ch(z)`. -/
def gammaChRedshift (z : Vec4) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![gammaDiagEntryRedshift (-1) z, gammaDiagEntryRedshift 1 z]

/-- Collar `L¹(-1, 0)` transverse connection envelope `M_V(V) = 1 + epdEnv 1 2 (-V)`. -/
def M_VRedshift (V : ℝ) : ℝ :=
  1 + epdEnv 1 2 (-V)

lemma continuousOn_M_VRedshift :
    ContinuousOn M_VRedshift (Set.Ioo (-1) 0) := by
  have heq : Set.EqOn M_VRedshift
      (fun V : ℝ => 1 + (-V)⁻¹ * (4 - Real.log (-V)) ^ (-2 : ℝ)) (Set.Ioo (-1) 0) := by
    intro V hV
    unfold M_VRedshift
    have hr : -V ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hV.2], by linarith [hV.1]⟩
    rw [epdEnv_of_mem_Ioc 1 2 hr, show (-1 / (1 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  refine ContinuousOn.congr ?_ heq
  intro V hV
  have hr_pos : 0 < -V := by linarith [hV.2]
  have hr_lt1 : -V < 1 := by linarith [hV.1]
  have h4_ne : 4 - Real.log (-V) ≠ 0 := by
    have := Real.log_nonpos hr_pos.le hr_lt1.le; linarith
  have hsub_c : ContinuousAt (fun s : ℝ => 4 - Real.log (-s)) V :=
    continuousAt_const.sub ((Real.continuousAt_log hr_pos.ne').comp continuous_neg.continuousAt)
  have hrpow_c : ContinuousAt (fun s : ℝ => (4 - Real.log (-s)) ^ (-2 : ℝ)) V :=
    ContinuousAt.comp (g := fun t : ℝ => t ^ (-2 : ℝ))
      (Real.continuousAt_rpow_const (4 - Real.log (-V)) (-2) (Or.inl h4_ne)) hsub_c
  exact (continuousAt_const.add
    ((continuous_neg.continuousAt.inv₀ hr_pos.ne').mul hrpow_c)).continuousWithinAt

lemma integrableOn_M_VRedshift :
    IntegrableOn M_VRedshift (Set.Ioo (-1) 0) volume := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 0)) :=
    ⟨lt_of_le_of_lt
      ((volume.restrict_apply_univ _).trans_le (measure_mono Set.Ioo_subset_Icc_self))
      (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 0)).measure_lt_top⟩
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (-1) 0) volume := integrable_const 1
  have hpos_int : IntegrableOn (epdEnv 1 2) (Set.Ioo 0 1) volume := by
    have hmp := memLp_epdEnv_one_two_one
    rwa [ENNReal.ofReal_one, memLp_one_iff_integrable] at hmp
  have hneg_pre : Neg.neg ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 0 := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
  have h2 : IntegrableOn (fun V : ℝ => epdEnv 1 2 (-V)) (Set.Ioo (-1) 0) volume := by
    rw [← hneg_pre]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding |>.mpr hpos_int
  exact h1.add h2

lemma integrableOn_moment_M_VRedshift :
    IntegrableOn (fun V : ℝ => (-V) * (M_VRedshift V) ^ 2) (Set.Ioo (-1) 0) volume := by
  have hdom : IntegrableOn (fun V : ℝ => 2 * M_VRedshift V) (Set.Ioo (-1) 0) volume :=
    integrableOn_M_VRedshift.const_mul 2
  have hcont : ContinuousOn (fun V : ℝ => (-V) * (M_VRedshift V) ^ 2) (Set.Ioo (-1) 0) :=
    continuousOn_neg.mul (continuousOn_M_VRedshift.pow 2)
  refine hdom.mono' (hcont.aestronglyMeasurable isOpen_Ioo.measurableSet) ?_
  filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with V hV
  have hr_pos : 0 < -V := by linarith [hV.2]
  have hr_lt1 : -V < 1 := by linarith [hV.1]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr_pos.le (sq_nonneg _))]
  unfold M_VRedshift
  rw [epdEnv_of_mem_Ioc 1 2 ⟨hr_pos, hr_lt1.le⟩,
    show (-1 / (1 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  let L : ℝ := (4 - Real.log (-V)) ^ (-2 : ℝ)
  have h4 : 4 ≤ 4 - Real.log (-V) := by
    have := Real.log_nonpos hr_pos.le hr_lt1.le; linarith
  have hL_nn : 0 ≤ L := Real.rpow_nonneg (by linarith) _
  have hL_le1 : L ≤ 1 := by
    simpa [L] using rpow_anti_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 4 - Real.log (-V))
      (by norm_num : (-2 : ℝ) ≤ 0)
  change (-V) * (1 + (-V)⁻¹ * L) ^ 2 ≤ 2 * (1 + (-V)⁻¹ * L)
  have hsq_le : (1 + (-V)⁻¹ * L) ^ 2 ≤ 2 + 2 * ((-V)⁻¹ * L) ^ 2 := by
    nlinarith [sq_nonneg (1 - (-V)⁻¹ * L)]
  have hmul1 : (-V) * (1 + (-V)⁻¹ * L) ^ 2 ≤ 2 * (-V) + 2 * (-V)⁻¹ * L ^ 2 := by
    calc (-V) * (1 + (-V)⁻¹ * L) ^ 2
        ≤ (-V) * (2 + 2 * ((-V)⁻¹ * L) ^ 2) := mul_le_mul_of_nonneg_left hsq_le hr_pos.le
      _ = 2 * (-V) + 2 * ((-V) * (-V)⁻¹) * (-V)⁻¹ * L ^ 2 := by ring
      _ = 2 * (-V) + 2 * (-V)⁻¹ * L ^ 2 := by rw [mul_inv_cancel₀ hr_pos.ne']; ring
  have hL2_le : L ^ 2 ≤ L := by nlinarith
  have hterm2 : 2 * (-V)⁻¹ * L ^ 2 ≤ 2 * (-V)⁻¹ * L :=
    mul_le_mul_of_nonneg_left hL2_le (by positivity)
  linarith

lemma sup_moment_M_VRedshift :
    ∀ V ∈ Set.Ioo (-1 : ℝ) 0, (-V) * M_VRedshift V ≤ 2 := by
  intro V hV
  have hr_pos : 0 < -V := by linarith [hV.2]
  have hr_lt1 : -V < 1 := by linarith [hV.1]
  unfold M_VRedshift
  rw [epdEnv_of_mem_Ioc 1 2 ⟨hr_pos, hr_lt1.le⟩,
    show (-1 / (1 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  have h4 : 4 ≤ 4 - Real.log (-V) := by
    have := Real.log_nonpos hr_pos.le hr_lt1.le; linarith
  have hL_le1 : (4 - Real.log (-V)) ^ (-2 : ℝ) ≤ 1 := by
    simpa using rpow_anti_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 4 - Real.log (-V))
      (by norm_num : (-2 : ℝ) ≤ 0)
  calc (-V) * (1 + (-V)⁻¹ * (4 - Real.log (-V)) ^ (-2 : ℝ))
      = (-V) + ((-V) * (-V)⁻¹) * (4 - Real.log (-V)) ^ (-2 : ℝ) := by ring
    _ = (-V) + (4 - Real.log (-V)) ^ (-2 : ℝ) := by rw [mul_inv_cancel₀ hr_pos.ne', one_mul]
    _ ≤ 1 + 1 := add_le_add hr_lt1.le hL_le1
    _ = 2 := by norm_num

lemma gammaDiagEntryRedshift_ge_one (sgn : ℝ) (hsgn : |sgn| = 1)
    {z : Vec4} (hz : z ∈ redshiftCollarTarget4) :
    1 ≤ gammaDiagEntryRedshift sgn z := by
  have hu : -1 < z 0 := hz.1
  have hv : v_invRedshift (z 1) ∈ Set.Ioo (-1 : ℝ) 0 := v_invRedshift_mem_Ioo hz.2.1
  unfold gammaDiagEntryRedshift sigmaRedshiftSzek
  have hU_ge2 : 2 ≤ 3 + z 0 - v_invRedshift (z 1) := by linarith [hu, hv.2]
  have hU_pos : 0 < 3 + z 0 - v_invRedshift (z 1) := by linarith
  have hexp_split : Real.exp (2 * ((1 / 2 : ℝ) * Real.log (3 + z 0 - v_invRedshift (z 1)) +
      sgn * psiRedshiftSzek (z 0) (v_invRedshift (z 1)))) =
      (3 + z 0 - v_invRedshift (z 1)) *
        Real.exp (2 * sgn * psiRedshiftSzek (z 0) (v_invRedshift (z 1))) := by
    rw [mul_add, Real.exp_add,
      show (2 : ℝ) * ((1 / 2 : ℝ) * Real.log (3 + z 0 - v_invRedshift (z 1))) =
        Real.log (3 + z 0 - v_invRedshift (z 1)) by ring,
      Real.exp_log hU_pos, ← mul_assoc]
  rw [hexp_split]
  have hpsi := psiRedshiftSzek_bounds hu ⟨hv.1.le, hv.2.le⟩
  have habs_psi : |2 * sgn * psiRedshiftSzek (z 0) (v_invRedshift (z 1))| ≤ 1 / 50 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hsgn, mul_one,
      abs_of_nonneg hpsi.1]
    linarith [hpsi.2]
  have hge_neg : -(1 / 50 : ℝ) ≤ 2 * sgn * psiRedshiftSzek (z 0) (v_invRedshift (z 1)) :=
    (abs_le.mp habs_psi).1
  have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (2 * sgn * psiRedshiftSzek (z 0) (v_invRedshift (z 1))) := by
    have h1 : (49 / 50 : ℝ) ≤ Real.exp (-(1 / 50 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 50 : ℝ)); linarith
    have h2 := Real.exp_le_exp.mpr hge_neg
    linarith
  nlinarith

lemma contDiffOn_omegaChRedshift :
    ContDiffOn ℝ (⊤ : ℕ∞) omegaChRedshift redshiftCollarTarget4 := by
  have hmap : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => (z 0, v_invRedshift (z 1)))
      redshiftCollarTarget4 :=
    ((coordCLM4 0).contDiff.contDiffOn).prodMk
      (contDiffOn_v_invRedshift.comp (coordCLM4 1).contDiff.contDiffOn (fun _z hz => hz.2.1))
  exact (contDiffOn_const (c := Real.sqrt V_rawRedshift)).mul
    ((contDiffOn_deltaEtaRedshift.comp hmap
      (fun _z hz => by
        have hv := v_invRedshift_mem_Ioo hz.2.1
        exact ⟨hz.1, by linarith [hv.1], hv.2⟩)).exp)

lemma contDiffOn_gammaDiagEntryRedshift (sgn : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (gammaDiagEntryRedshift sgn) redshiftCollarTarget4 := by
  have hmap : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => (z 0, v_invRedshift (z 1)))
      redshiftCollarTarget4 :=
    ((coordCLM4 0).contDiff.contDiffOn).prodMk
      (contDiffOn_v_invRedshift.comp (coordCLM4 1).contDiff.contDiffOn (fun _z hz => hz.2.1))
  have hinner : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => 2 * (sigmaRedshiftSzek p.1 p.2 + sgn * psiRedshiftSzek p.1 p.2))
      epdDomain2 :=
    (contDiffOn_const (c := (2 : ℝ))).mul
      (contDiffOn_sigmaRedshiftSzek.add ((contDiffOn_const (c := sgn)).mul contDiffOn_psiRedshiftSzek))
  exact (hinner.comp hmap (fun _z hz => by
    have hv := v_invRedshift_mem_Ioo hz.2.1
    exact ⟨hz.1, by linarith [hv.1], hv.2⟩)).exp

lemma pderiv4_omegaChRedshift {z : Vec4} (hz : z ∈ redshiftCollarTarget4) :
    let u := z 0
    let w := z 1
    let v := v_invRedshift w
    pderiv4 0 omegaChRedshift z =
      omegaChRedshift z * (-1 / (4 * (3 + u - v)) + P_redshift u v) ∧
    pderiv4 1 omegaChRedshift z =
      omegaChRedshift z * (deriv (deltaEtaRedshift u) v * (V_rawRedshift / g0Redshift v)) ∧
    pderiv4 2 omegaChRedshift z = 0 ∧
    pderiv4 3 omegaChRedshift z = 0 := by
  intro u w v
  have hu : -1 < u := hz.1
  have hw : w ∈ Set.Ioo (-1 : ℝ) 0 := hz.2.1
  have hv : v ∈ Set.Ioo (-1 : ℝ) 0 := v_invRedshift_mem_Ioo hw
  let Ψ : ℝ → ℝ → ℝ := fun s r => Real.sqrt V_rawRedshift * Real.exp (deltaEtaRedshift s r)
  have hΨ_sm : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => Ψ p.1 p.2)
      (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0) :=
    ((contDiffOn_const (c := Real.sqrt V_rawRedshift)).mul
      (contDiffOn_deltaEtaRedshift.mono horizonProd_subset_epdDomain2).exp).of_le
      (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨h0, h1, h2, h3⟩ := pderiv4_comp_u_vinv hΨ_sm hz
  change pderiv4 0 omegaChRedshift z = _ at h0
  change pderiv4 1 omegaChRedshift z = _ at h1
  change pderiv4 2 omegaChRedshift z = 0 at h2
  change pderiv4 3 omegaChRedshift z = 0 at h3
  have hd_u : HasDerivAt (fun t => Ψ t v)
      (omegaChRedshift z * (-1 / (4 * (3 + u - v)) + P_redshift u v)) u := by
    have hdu := ((hasDerivAt_deltaEtaRedshift_u hu hv).exp).const_mul (Real.sqrt V_rawRedshift)
    change HasDerivAt (fun t => Ψ t v) _ u at hdu
    exact hdu.congr_deriv (by dsimp only [omegaChRedshift, u, v]; ring)
  have hd_v : HasDerivAt (Ψ u) (omegaChRedshift z * deriv (deltaEtaRedshift u) v) v := by
    have hdv_d := (hasDerivAt_deltaEtaRedshift_v hu hv).differentiableAt
    have h1' := (hdv_d.hasDerivAt.exp).const_mul (Real.sqrt V_rawRedshift)
    change HasDerivAt (Ψ u) _ v at h1'
    exact h1'.congr_deriv (by dsimp only [omegaChRedshift, u, v]; ring)
  rw [h0, hd_u.deriv, h1, hd_v.deriv, deriv_v_invRedshift hw]
  exact ⟨rfl, by ring, h2, h3⟩

lemma pderiv4_gammaDiagEntryRedshift (sgn : ℝ) {z : Vec4} (hz : z ∈ redshiftCollarTarget4) :
    let u := z 0
    let w := z 1
    let v := v_invRedshift w
    pderiv4 0 (gammaDiagEntryRedshift sgn) z =
      gammaDiagEntryRedshift sgn z * (2 * (1 / (2 * (3 + u - v)) + sgn * dpsiRedshiftSzek_u u v)) ∧
    pderiv4 1 (gammaDiagEntryRedshift sgn) z =
      gammaDiagEntryRedshift sgn z *
        (2 * (-1 / (2 * (3 + u - v)) + sgn * dpsiRedshiftSzek_v u v)) *
        (V_rawRedshift / g0Redshift v) ∧
    pderiv4 2 (gammaDiagEntryRedshift sgn) z = 0 ∧
    pderiv4 3 (gammaDiagEntryRedshift sgn) z = 0 := by
  intro u w v
  have hu : -1 < u := hz.1
  have hw : w ∈ Set.Ioo (-1 : ℝ) 0 := hz.2.1
  have hv : v ∈ Set.Ioo (-1 : ℝ) 0 := v_invRedshift_mem_Ioo hw
  have hv_epd : v ∈ Set.Ioo (-3 / 2 : ℝ) 0 := ⟨by linarith [hv.1], hv.2⟩
  let Ψ : ℝ → ℝ → ℝ := fun s r => Real.exp (2 * (sigmaRedshiftSzek s r + sgn * psiRedshiftSzek s r))
  have hΨ_sm : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => Ψ p.1 p.2)
      (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0) :=
    (((contDiffOn_const (c := (2 : ℝ))).mul
      (contDiffOn_sigmaRedshiftSzek.add
        ((contDiffOn_const (c := sgn)).mul contDiffOn_psiRedshiftSzek))).mono
      horizonProd_subset_epdDomain2).exp.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨h0, h1, h2, h3⟩ := pderiv4_comp_u_vinv hΨ_sm hz
  change pderiv4 0 (gammaDiagEntryRedshift sgn) z = _ at h0
  change pderiv4 1 (gammaDiagEntryRedshift sgn) z = _ at h1
  change pderiv4 2 (gammaDiagEntryRedshift sgn) z = 0 at h2
  change pderiv4 3 (gammaDiagEntryRedshift sgn) z = 0 at h3
  have hd_u : HasDerivAt (fun t => Ψ t v)
      (gammaDiagEntryRedshift sgn z *
        (2 * (1 / (2 * (3 + u - v)) + sgn * dpsiRedshiftSzek_u u v))) u := by
    have hdu := (((hasDerivAt_sigmaRedshiftSzek_u hu hv_epd).add
      ((hasDerivAt_psiRedshiftSzek_u hu hv_epd).const_mul sgn)).const_mul 2).exp
    change HasDerivAt (fun t => Ψ t v) _ u at hdu
    exact hdu.congr_deriv (by simp only [gammaDiagEntryRedshift, Pi.add_apply, u, v, w])
  have hd_v : HasDerivAt (Ψ u)
      (gammaDiagEntryRedshift sgn z *
        (2 * (-1 / (2 * (3 + u - v)) + sgn * dpsiRedshiftSzek_v u v))) v := by
    have hdv := (((hasDerivAt_sigmaRedshiftSzek_v hu hv_epd).add
      ((hasDerivAt_psiRedshiftSzek_v hu hv_epd).const_mul sgn)).const_mul 2).exp
    change HasDerivAt (Ψ u) _ v at hdv
    exact hdv.congr_deriv (by simp only [gammaDiagEntryRedshift, Pi.add_apply, u, v, w])
  rw [h0, hd_u.deriv, h1, hd_v.deriv, deriv_v_invRedshift hw]
  exact ⟨rfl, rfl, h2, h3⟩

lemma pderiv4_second_gammaDiagEntryRedshift (sgn : ℝ) {z : Vec4} (hz : z ∈ redshiftCollarTarget4) :
    let u := z 0
    let w := z 1
    let v := v_invRedshift w
    pderiv4 0 (pderiv4 1 (gammaDiagEntryRedshift sgn)) z =
      (2 * (1 / (2 * (3 + u - v)) + sgn * dpsiRedshiftSzek_u u v)) *
        pderiv4 1 (gammaDiagEntryRedshift sgn) z +
      gammaDiagEntryRedshift sgn z *
        (2 * (1 / (2 * (3 + u - v) ^ 2) + sgn * d2psiRedshiftSzek_uv u v)) *
        (V_rawRedshift / g0Redshift v) ∧
    pderiv4 2 (pderiv4 1 (gammaDiagEntryRedshift sgn)) z = 0 ∧
    pderiv4 3 (pderiv4 1 (gammaDiagEntryRedshift sgn)) z = 0 := by
  intro u w v
  have hu : -1 < u := hz.1
  have hw : w ∈ Set.Ioo (-1 : ℝ) 0 := hz.2.1
  have hv : v ∈ Set.Ioo (-1 : ℝ) 0 := v_invRedshift_mem_Ioo hw
  have hv_epd : v ∈ Set.Ioo (-3 / 2 : ℝ) 0 := ⟨by linarith [hv.1], hv.2⟩
  let Ψ₁ : ℝ → ℝ → ℝ := fun s r =>
    Real.exp (2 * (sigmaRedshiftSzek s r + sgn * psiRedshiftSzek s r)) *
      (2 * (-1 / (2 * (3 + s - r)) + sgn * dpsiRedshiftSzek_v s r)) *
      (V_rawRedshift / g0Redshift r)
  have hev : pderiv4 1 (gammaDiagEntryRedshift sgn) =ᶠ[𝓝 z]
      fun y : Vec4 => Ψ₁ (y 0) (v_invRedshift (y 1)) := by
    filter_upwards [isOpen_redshiftCollarTarget4.mem_nhds hz] with y hy
    exact (pderiv4_gammaDiagEntryRedshift sgn hy).2.1
  have hΨ₁_sm : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => Ψ₁ p.1 p.2)
      (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0) := by
    have he1 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => Real.exp (2 * (sigmaRedshiftSzek p.1 p.2 + sgn * psiRedshiftSzek p.1 p.2)))
        (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0) :=
      (((contDiffOn_const (c := (2 : ℝ))).mul
        (contDiffOn_sigmaRedshiftSzek.add
          ((contDiffOn_const (c := sgn)).mul contDiffOn_psiRedshiftSzek))).mono
        horizonProd_subset_epdDomain2).exp
    have he2 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => 2 * (-1 / (2 * (3 + p.1 - p.2)) + sgn * dpsiRedshiftSzek_v p.1 p.2))
        (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0) := by
      have hden : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => 2 * (3 + p.1 - p.2))
          (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0) :=
        (contDiffOn_const (c := (2 : ℝ))).mul
          (((contDiffOn_const (c := (3 : ℝ))).add contDiffOn_fst).sub contDiffOn_snd)
      exact (contDiffOn_const (c := (2 : ℝ))).mul
        (((contDiffOn_const (c := (-1 : ℝ))).div hden fun p hp => by
          dsimp at *; have h1 : -1 < p.1 := hp.1; have h2 : p.2 < 0 := hp.2.2; linarith).add
          ((contDiffOn_const (c := sgn)).mul
            (contDiffOn_dpsiRedshiftSzek_v.mono horizonProd_subset_epdDomain2)))
    have he3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => V_rawRedshift / g0Redshift p.2)
        (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0) :=
      (contDiffOn_const (c := V_rawRedshift)).div
        (contDiffOn_g0Redshift.comp contDiffOn_snd
          (fun _p hp => ⟨by linarith [hp.2.1], hp.2.2⟩))
        (fun p hp => (g0Redshift_pos_of_neg hp.2.2).ne')
    exact ((he1.mul he2).mul he3).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨h0, _, h2, h3⟩ := pderiv4_comp_u_vinv hΨ₁_sm hz
  rw [pderiv4_eq_of_eventuallyEq hev 0,
      pderiv4_eq_of_eventuallyEq hev 2,
      pderiv4_eq_of_eventuallyEq hev 3,
      h0, h2, h3]
  refine ⟨?_, rfl, rfl⟩
  have hd_exp : HasDerivAt
      (fun t => Real.exp (2 * (sigmaRedshiftSzek t v + sgn * psiRedshiftSzek t v)))
      (gammaDiagEntryRedshift sgn z *
        (2 * (1 / (2 * (3 + u - v)) + sgn * dpsiRedshiftSzek_u u v))) u := by
    have hdu := (((hasDerivAt_sigmaRedshiftSzek_u hu hv_epd).add
      ((hasDerivAt_psiRedshiftSzek_u hu hv_epd).const_mul sgn)).const_mul 2).exp
    exact hdu.congr_deriv (by simp only [gammaDiagEntryRedshift, Pi.add_apply, u, v, w])
  have hd_mid : HasDerivAt
      (fun t => 2 * (-1 / (2 * (3 + t - v)) + sgn * dpsiRedshiftSzek_v t v))
      (2 * (1 / (2 * (3 + u - v) ^ 2) + sgn * d2psiRedshiftSzek_uv u v)) u := by
    have hd_s := hasDerivAt_dsigmaRedshiftSzek_vu hu hv_epd
    have hd_p := (hasDerivAt_dpsiRedshiftSzek_vu hu hv_epd).const_mul sgn
    exact ((hd_s.add hd_p).const_mul 2)
  have hd_tot := ((hd_exp.mul hd_mid).mul_const (V_rawRedshift / g0Redshift v))
  change HasDerivAt (fun t => Ψ₁ t v) _ u at hd_tot
  rw [hd_tot.deriv, (pderiv4_gammaDiagEntryRedshift sgn hz).2.1]
  simp only [gammaDiagEntryRedshift, u, v, w]; ring

lemma pderivScreenMat4_gammaChRedshift (μ : Fin 4) (z : Vec4) :
    pderivScreenMat4 μ gammaChRedshift z =
      Matrix.diagonal
        ![pderiv4 μ (gammaDiagEntryRedshift (-1)) z,
          pderiv4 μ (gammaDiagEntryRedshift 1) z] := by
  ext a b
  fin_cases a <;> fin_cases b
  · simp [pderivScreenMat4, gammaChRedshift]
  · simp only [pderivScreenMat4, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)]
    have hfn : (fun w : Vec4 => gammaChRedshift w 0 1) = fun _ => (0 : ℝ) := by
      ext w; simp [gammaChRedshift]
    rw [hfn]; simp [pderiv4]
  · simp only [pderivScreenMat4, Matrix.of_apply, Fin.mk_one, Fin.zero_eta, Fin.isValue,
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]
    have hfn : (fun w : Vec4 => gammaChRedshift w 1 0) = fun _ => (0 : ℝ) := by
      ext w; simp [gammaChRedshift]
    rw [hfn]; simp [pderiv4]
  · simp [pderivScreenMat4, gammaChRedshift]

lemma pderivScreenMat4_second_gammaChRedshift (μ : Fin 4) (z : Vec4) :
    pderivScreenMat4 μ (pderivScreenMat4 1 gammaChRedshift) z =
      Matrix.diagonal
        ![pderiv4 μ (pderiv4 1 (gammaDiagEntryRedshift (-1))) z,
          pderiv4 μ (pderiv4 1 (gammaDiagEntryRedshift 1)) z] := by
  have hfn : pderivScreenMat4 1 gammaChRedshift = fun w : Vec4 =>
      Matrix.diagonal
        ![pderiv4 1 (gammaDiagEntryRedshift (-1)) w,
          pderiv4 1 (gammaDiagEntryRedshift 1) w] := by
    ext w a b; rw [pderivScreenMat4_gammaChRedshift]
  rw [hfn]
  ext a b
  fin_cases a <;> fin_cases b
  · simp [pderivScreenMat4]
  · simp [pderivScreenMat4, pderiv4]
  · simp [pderivScreenMat4, pderiv4]
  · simp [pderivScreenMat4]

lemma screenMatAbsSum2_diagonal (d₀ d₁ : ℝ) :
    screenMatAbsSum2 (Matrix.diagonal ![d₀, d₁]) = |d₀| + |d₁| := by
  unfold screenMatAbsSum2
  simp [Fin.sum_univ_two, Matrix.diagonal]

lemma omegaChRedshift_transverse_ratio_le {z : Vec4} (hz : z ∈ redshiftCollarTarget4) :
    |pderiv4 1 omegaChRedshift z| / omegaChRedshift z ≤
      (2 * V_rawRedshift * CLapRedshift) * M_VRedshift (z 1) := by
  have hu : -1 < z 0 := hz.1
  have hw : z 1 ∈ Set.Ioo (-1 : ℝ) 0 := hz.2.1
  let v := v_invRedshift (z 1)
  have hv : v ∈ Set.Ioo (-1 : ℝ) 0 := v_invRedshift_mem_Ioo hw
  have hΩ_pos : 0 < omegaChRedshift z :=
    mul_pos (Real.sqrt_pos.mpr V_rawRedshift_pos) (Real.exp_pos _)
  rw [(pderiv4_omegaChRedshift hz).2.1, abs_mul, abs_of_pos hΩ_pos,
    mul_div_cancel_left₀ _ hΩ_pos.ne', abs_mul,
    abs_of_pos (div_pos V_rawRedshift_pos (g0Redshift_pos_of_neg hv.2))]
  have hd_le : |deriv (deltaEtaRedshift (z 0)) v| ≤ 2 * (-v) ^ (-2 / 3 : ℝ) :=
    abs_deriv_deltaEtaRedshift_v_le hu hv
  have hlap : (-v) ^ (-2 / 3 : ℝ) / g0Redshift v ≤ CLapRedshift * epdEnv 1 2 (-z 1) := by
    have h1 := rpow_neg_two_thirds_div_g0Redshift_le hv
    rwa [show v_optRedshift v = z 1 from v_optRedshift_v_invRedshift ⟨hw.1.le, hw.2.le⟩] at h1
  unfold M_VRedshift
  calc |deriv (deltaEtaRedshift (z 0)) v| * (V_rawRedshift / g0Redshift v)
      ≤ (2 * (-v) ^ (-2 / 3 : ℝ)) * (V_rawRedshift / g0Redshift v) :=
        mul_le_mul_of_nonneg_right hd_le (div_nonneg V_rawRedshift_pos.le (g0Redshift_nonneg v))
    _ = 2 * V_rawRedshift * ((-v) ^ (-2 / 3 : ℝ) / g0Redshift v) := by ring
    _ ≤ 2 * V_rawRedshift * (CLapRedshift * epdEnv 1 2 (-z 1)) :=
        mul_le_mul_of_nonneg_left hlap (by positivity [V_rawRedshift_pos])
    _ ≤ (2 * V_rawRedshift * CLapRedshift) * (1 + epdEnv 1 2 (-z 1)) := by
        have : 0 ≤ 2 * V_rawRedshift * CLapRedshift := by
          positivity [V_rawRedshift_pos, CLapRedshift_pos]
        nlinarith

lemma gammaDiagEntryRedshift_transverse_le (sgn : ℝ) (hsgn : |sgn| = 1)
    {z : Vec4} (hz : z ∈ redshiftCollarTarget4) :
    |pderiv4 1 (gammaDiagEntryRedshift sgn) z| ≤
      (4 * V_rawRedshift * CLapRedshift) * M_VRedshift (z 1) *
        gammaDiagEntryRedshift sgn z := by
  have hu : -1 < z 0 := hz.1
  have hw : z 1 ∈ Set.Ioo (-1 : ℝ) 0 := hz.2.1
  let v := v_invRedshift (z 1)
  have hv : v ∈ Set.Ioo (-1 : ℝ) 0 := v_invRedshift_mem_Ioo hw
  have hγ_pos : 0 < gammaDiagEntryRedshift sgn z := Real.exp_pos _
  rw [(pderiv4_gammaDiagEntryRedshift sgn hz).2.1, abs_mul, abs_mul,
    abs_of_pos hγ_pos, abs_of_pos (div_pos V_rawRedshift_pos (g0Redshift_pos_of_neg hv.2))]
  have hr_pos : 0 < -v := by linarith [hv.2]
  have hr_lt1 : -v < 1 := by linarith [hv.1]
  have hrp_ge1 : 1 ≤ (-v) ^ (-2 / 3 : ℝ) := by
    simpa using rpow_anti_of_nonpos hr_pos hr_lt1.le (by norm_num : (-2 / 3 : ℝ) ≤ 0)
  have h1 : |-1 / (2 * (3 + z 0 - v))| ≤ (-v) ^ (-2 / 3 : ℝ) := by
    rw [neg_div, abs_neg, abs_of_pos (one_div_pos.mpr (by linarith))]
    exact (div_le_one_of_le₀ (by linarith) (by linarith)).trans hrp_ge1
  have hdv := dpsiRedshiftSzek_v_bounds hu hv
  have hdv_nn : 0 ≤ dpsiRedshiftSzek_v (z 0) v :=
    le_trans (mul_nonneg
      (mul_nonneg (by unfold aRedshiftSzek; norm_num) (Real.rpow_nonneg (by linarith) _))
      (Real.rpow_nonneg hr_pos.le _)) hdv.1
  have hrp_u : (2 + z 0) ^ (-1 / 2 : ℝ) ≤ 1 := by
    simpa using rpow_anti_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 2 + z 0)
      (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  have hdv_le : |dpsiRedshiftSzek_v (z 0) v| ≤ (-v) ^ (-2 / 3 : ℝ) := by
    rw [abs_of_nonneg hdv_nn]
    calc dpsiRedshiftSzek_v (z 0) v
        ≤ 2 * aRedshiftSzek * (2 + z 0) ^ (-1 / 2 : ℝ) * (-v) ^ (-2 / 3 : ℝ) := hdv.2
      _ ≤ 1 * 1 * (-v) ^ (-2 / 3 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr_pos.le _)
          exact mul_le_mul (by unfold aRedshiftSzek; norm_num) hrp_u
            (Real.rpow_nonneg (by linarith) _) zero_le_one
      _ = (-v) ^ (-2 / 3 : ℝ) := by ring
  have hmid_le : |2 * (-1 / (2 * (3 + z 0 - v)) + sgn * dpsiRedshiftSzek_v (z 0) v)| ≤
      4 * (-v) ^ (-2 / 3 : ℝ) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri : |-1 / (2 * (3 + z 0 - v)) + sgn * dpsiRedshiftSzek_v (z 0) v| ≤
        2 * (-v) ^ (-2 / 3 : ℝ) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, hsgn, one_mul]
      linarith
    linarith
  have hlap : (-v) ^ (-2 / 3 : ℝ) / g0Redshift v ≤ CLapRedshift * epdEnv 1 2 (-z 1) := by
    have h1' := rpow_neg_two_thirds_div_g0Redshift_le hv
    rwa [show v_optRedshift v = z 1 from v_optRedshift_v_invRedshift ⟨hw.1.le, hw.2.le⟩] at h1'
  unfold M_VRedshift
  calc gammaDiagEntryRedshift sgn z *
        |2 * (-1 / (2 * (3 + z 0 - v)) + sgn * dpsiRedshiftSzek_v (z 0) v)| *
        (V_rawRedshift / g0Redshift v)
      ≤ gammaDiagEntryRedshift sgn z * (4 * (-v) ^ (-2 / 3 : ℝ)) *
          (V_rawRedshift / g0Redshift v) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmid_le hγ_pos.le)
          (div_nonneg V_rawRedshift_pos.le (g0Redshift_nonneg v))
    _ = (4 * V_rawRedshift * gammaDiagEntryRedshift sgn z) *
          ((-v) ^ (-2 / 3 : ℝ) / g0Redshift v) := by ring
    _ ≤ (4 * V_rawRedshift * gammaDiagEntryRedshift sgn z) *
          (CLapRedshift * epdEnv 1 2 (-z 1)) :=
        mul_le_mul_of_nonneg_left hlap (by positivity [V_rawRedshift_pos])
    _ ≤ (4 * V_rawRedshift * CLapRedshift) * (1 + epdEnv 1 2 (-z 1)) *
          gammaDiagEntryRedshift sgn z := by
        have : 0 ≤ 4 * V_rawRedshift * CLapRedshift * gammaDiagEntryRedshift sgn z := by
          positivity [V_rawRedshift_pos, CLapRedshift_pos]
        nlinarith

set_option maxHeartbeats 400000 in
lemma redshiftCollar_strip_bounds
    (K_u : Set ℝ) (K_ang : Set (ℝ × ℝ))
    (hKu_c : IsCompact K_u) (hKu_sub : K_u ⊆ Set.Ioi (-1 : ℝ)) :
    ∃ Ω_lo Ω_hi γ_lo γ_hi C_K : ℝ,
      0 < Ω_lo ∧ Ω_lo ≤ Ω_hi ∧ 0 < γ_lo ∧ γ_lo ≤ γ_hi ∧ 0 ≤ C_K ∧
      ∀ z : Vec4, z 0 ∈ K_u → z 1 ∈ Set.Ioo (-1 : ℝ) 0 → (z 2, z 3) ∈ K_ang →
        Ω_lo ≤ omegaChRedshift z ∧ omegaChRedshift z ≤ Ω_hi ∧
        (∀ v : Fin 2 → ℝ,
          γ_lo * (v 0 ^ 2 + v 1 ^ 2) ≤
            (∑ a : Fin 2, ∑ b : Fin 2, gammaChRedshift z a b * v a * v b) ∧
          (∑ a : Fin 2, ∑ b : Fin 2, gammaChRedshift z a b * v a * v b) ≤
            γ_hi * (v 0 ^ 2 + v 1 ^ 2)) ∧
        (|(0 : ℝ)| + |(0 : ℝ)| ≤ C_K) ∧
        (|pderiv4 0 omegaChRedshift z| + |pderiv4 2 omegaChRedshift z| +
          |pderiv4 3 omegaChRedshift z| ≤ C_K) ∧
        (screenMatAbsSum2 (pderivScreenMat4 0 gammaChRedshift z) +
          screenMatAbsSum2 (pderivScreenMat4 2 gammaChRedshift z) +
          screenMatAbsSum2 (pderivScreenMat4 3 gammaChRedshift z) ≤ C_K) ∧
        ((∑ _a : Fin 2,
          (|pderiv4 1 (fun _w : Vec4 => (0 : ℝ)) z| +
            |pderiv4 2 (fun _w : Vec4 => (0 : ℝ)) z| +
            |pderiv4 3 (fun _w : Vec4 => (0 : ℝ)) z|)) ≤ C_K) ∧
        (|pderiv4 1 omegaChRedshift z| +
          screenMatAbsSum2 (pderivScreenMat4 1 gammaChRedshift z) +
          screenMatAbsSum2 (pderivScreenMat4 2 (pderivScreenMat4 1 gammaChRedshift) z) +
          screenMatAbsSum2 (pderivScreenMat4 3 (pderivScreenMat4 1 gammaChRedshift) z) ≤
          C_K * M_VRedshift (z 1)) ∧
        (screenMatAbsSum2
          (pderivScreenMat4 0 (pderivScreenMat4 1 gammaChRedshift) z +
            (0 : ℝ) • pderivScreenMat4 2 (pderivScreenMat4 1 gammaChRedshift) z +
            (0 : ℝ) • pderivScreenMat4 3 (pderivScreenMat4 1 gammaChRedshift) z) ≤
          C_K * (1 + screenMatAbsSum2 (pderivScreenMat4 1 gammaChRedshift z))) := by
  by_cases hKu_ne : K_u.Nonempty
  · let K_box : Set (ℝ × ℝ) := K_u ×ˢ Set.Icc (-1 : ℝ) 0
    have hK_comp : IsCompact K_box := hKu_c.prod isCompact_Icc
    obtain ⟨u₀_k, hu₀_k⟩ := hKu_ne
    have hKu_ne' : K_u.Nonempty := ⟨u₀_k, hu₀_k⟩
    have hK_ne : K_box.Nonempty := ⟨(u₀_k, 0), hu₀_k, ⟨by norm_num, le_rfl⟩⟩
    have hK_sub : K_box ⊆ Set.Ioi (-1) ×ˢ Set.Icc (-1) 0 :=
      fun q hq => ⟨hKu_sub hq.1, hq.2⟩
    have hΩ_pair_cont : ContinuousOn
        (fun q : ℝ × ℝ => Real.sqrt V_rawRedshift * Real.exp (deltaEtaRedshift q.1 q.2)) K_box :=
      continuousOn_const.mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_deltaEtaRedshift.mono hK_sub))
    obtain ⟨q_min, hq_min_mem, hq_min⟩ := hK_comp.exists_isMinOn hK_ne hΩ_pair_cont
    obtain ⟨q_max, hq_max_mem, hq_max⟩ := hK_comp.exists_isMaxOn hK_ne hΩ_pair_cont
    obtain ⟨u_max, hu_max_mem, hu_max⟩ := hKu_c.exists_isMaxOn hKu_ne' continuousOn_id
    let Ω_lo : ℝ := Real.sqrt V_rawRedshift * Real.exp (deltaEtaRedshift q_min.1 q_min.2)
    let Ω_hi : ℝ := Real.sqrt V_rawRedshift * Real.exp (deltaEtaRedshift q_max.1 q_max.2)
    have hΩ_lo_pos : 0 < Ω_lo :=
      mul_pos (Real.sqrt_pos.mpr V_rawRedshift_pos) (Real.exp_pos _)
    have hΩ_lo_hi : Ω_lo ≤ Ω_hi := hq_min hq_max_mem
    have hu_max_gt : -1 < u_max := hKu_sub hu_max_mem
    let γ_hi : ℝ := max 1 ((4 + u_max) * Real.exp 1)
    have hγ_hi_ge1 : 1 ≤ γ_hi := le_max_left _ _
    let c_Ku : ℝ := (2 + u_max) ^ (-1 / 2 : ℝ)
    have hc_Ku_pos : 0 < c_Ku := Real.rpow_pos_of_pos (by linarith) _
    let C_K : ℝ :=
      8 * γ_hi + 2 * Ω_hi +
        (2 * Ω_hi + 8 * γ_hi) * (V_rawRedshift * CLapRedshift) +
        (8 + 72 * γ_hi / (aRedshiftSzek * c_Ku))
    have ha_pos : 0 < aRedshiftSzek := by unfold aRedshiftSzek; norm_num
    have hCK_nn : 0 ≤ C_K := by
      dsimp [C_K]
      positivity [V_rawRedshift_pos, CLapRedshift_pos]
    refine ⟨Ω_lo, Ω_hi, 1, γ_hi, C_K, hΩ_lo_pos, hΩ_lo_hi, zero_lt_one, hγ_hi_ge1, hCK_nn,
      fun z hz0 hz1 _ => ?_⟩
    have hz_t : z ∈ redshiftCollarTarget4 := ⟨hKu_sub hz0, hz1, trivial⟩
    have hu : -1 < z 0 := hz_t.1
    have hu_le_max : z 0 ≤ u_max := hu_max hz0
    let v := v_invRedshift (z 1)
    have hv : v ∈ Set.Ioo (-1 : ℝ) 0 := v_invRedshift_mem_Ioo hz1
    have hpair_K : (z 0, v) ∈ K_box := ⟨hz0, ⟨hv.1.le, hv.2.le⟩⟩
    have hΩ_bounds : Ω_lo ≤ omegaChRedshift z ∧ omegaChRedshift z ≤ Ω_hi :=
      ⟨hq_min hpair_K, hq_max hpair_K⟩
    have hγ_entry_hi : ∀ sgn : ℝ, |sgn| = 1 → gammaDiagEntryRedshift sgn z ≤ γ_hi := by
      intro sgn hsgn
      unfold gammaDiagEntryRedshift sigmaRedshiftSzek
      have hU_pos : 0 < 3 + z 0 - v := by linarith [hu, hv.2]
      have hU_le : 3 + z 0 - v ≤ 4 + u_max := by linarith [hu_le_max, hv.1]
      have hpsi := psiRedshiftSzek_bounds hu ⟨hv.1.le, hv.2.le⟩
      have h2psi_le1 : 2 * (sgn * psiRedshiftSzek (z 0) v) ≤ 1 := by
        have h1 : |2 * (sgn * psiRedshiftSzek (z 0) v)| ≤ 1 / 50 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hsgn, one_mul,
            abs_of_nonneg hpsi.1]
          linarith [hpsi.2]
        linarith [(abs_le.mp h1).2]
      have hsplit : Real.exp (2 * ((1 / 2 : ℝ) * Real.log (3 + z 0 - v) +
          sgn * psiRedshiftSzek (z 0) v)) =
          (3 + z 0 - v) * Real.exp (2 * (sgn * psiRedshiftSzek (z 0) v)) := by
        rw [mul_add, Real.exp_add,
          show (2 : ℝ) * ((1 / 2 : ℝ) * Real.log (3 + z 0 - v)) = Real.log (3 + z 0 - v) by ring,
          Real.exp_log hU_pos]
      change Real.exp (2 * ((1 / 2 : ℝ) * Real.log (3 + z 0 - v) +
          sgn * psiRedshiftSzek (z 0) v)) ≤ γ_hi
      rw [hsplit]
      exact (mul_le_mul hU_le (Real.exp_le_exp.mpr h2psi_le1) (Real.exp_pos _).le
        (by linarith [hu_max_gt])).trans (le_max_right _ _)
    have hγ0_lo := gammaDiagEntryRedshift_ge_one (-1) (by norm_num) hz_t
    have hγ1_lo := gammaDiagEntryRedshift_ge_one 1 (by norm_num) hz_t
    have hγ0_hi := hγ_entry_hi (-1) (by norm_num)
    have hγ1_hi := hγ_entry_hi 1 (by norm_num)
    have hM_ge1 : 1 ≤ M_VRedshift (z 1) := by
      unfold M_VRedshift; linarith [epdEnv_nonneg 1 2 (-z 1)]
    refine ⟨hΩ_bounds.1, hΩ_bounds.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w2
      rw [gammaChRedshift, quad_diagonal2]
      refine ⟨?_, ?_⟩
      · nlinarith [sq_nonneg (w2 0), sq_nonneg (w2 1), hγ0_lo, hγ1_lo]
      · nlinarith [sq_nonneg (w2 0), sq_nonneg (w2 1), hγ0_hi, hγ1_hi]
    · simp [hCK_nn]
    · obtain ⟨hΩ0, _, hΩ2, hΩ3⟩ := pderiv4_omegaChRedshift hz_t
      rw [hΩ0, hΩ2, hΩ3, abs_zero, add_zero, add_zero, abs_mul,
        abs_of_pos (lt_of_lt_of_le hΩ_lo_pos hΩ_bounds.1)]
      have hP := P_redshift_bounds hu ⟨hv.1.le, hv.2.le⟩
      have hrp1 : (2 + z 0) ^ (-2 : ℝ) ≤ 1 := by
        simpa using rpow_anti_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 2 + z 0)
          (by norm_num : (-2 : ℝ) ≤ 0)
      have hdu_eta : |-1 / (4 * (3 + z 0 - v)) + P_redshift (z 0) v| ≤ 2 := by
        refine (abs_add_le _ _).trans ?_
        have h1 : |-1 / (4 * (3 + z 0 - v))| ≤ 1 := by
          rw [neg_div, abs_neg, abs_of_pos (one_div_pos.mpr (by linarith [hu, hv.2]))]
          exact div_le_one_of_le₀ (by linarith [hu, hv.2]) (by linarith [hu, hv.2])
        have h2 : |P_redshift (z 0) v| ≤ 1 := by
          rw [abs_of_nonneg hP.1]
          exact hP.2.trans (by linarith [hrp1])
        linarith
      have hprod : omegaChRedshift z * |-1 / (4 * (3 + z 0 - v)) + P_redshift (z 0) v| ≤
          2 * Ω_hi := by
        calc omegaChRedshift z * |-1 / (4 * (3 + z 0 - v)) + P_redshift (z 0) v|
            ≤ Ω_hi * 2 := mul_le_mul hΩ_bounds.2 hdu_eta (abs_nonneg _)
              (lt_of_lt_of_le hΩ_lo_pos hΩ_lo_hi).le
          _ = 2 * Ω_hi := by ring
      have hrest_nn : 0 ≤ 8 * γ_hi +
          (2 * Ω_hi + 8 * γ_hi) * (V_rawRedshift * CLapRedshift) +
          (8 + 72 * γ_hi / (aRedshiftSzek * c_Ku)) := by
        positivity [V_rawRedshift_pos, CLapRedshift_pos]
      dsimp [C_K]; linarith
    · rw [pderivScreenMat4_gammaChRedshift 0,
          pderivScreenMat4_gammaChRedshift 2,
          pderivScreenMat4_gammaChRedshift 3,
          screenMatAbsSum2_diagonal, screenMatAbsSum2_diagonal, screenMatAbsSum2_diagonal,
          (pderiv4_gammaDiagEntryRedshift (-1) hz_t).2.2.1,
          (pderiv4_gammaDiagEntryRedshift 1 hz_t).2.2.1,
          (pderiv4_gammaDiagEntryRedshift (-1) hz_t).2.2.2,
          (pderiv4_gammaDiagEntryRedshift 1 hz_t).2.2.2,
          abs_zero, add_zero, add_zero, add_zero]
      have hdu_bd : ∀ sgn : ℝ, |sgn| = 1 →
          |pderiv4 0 (gammaDiagEntryRedshift sgn) z| ≤ 4 * γ_hi := by
        intro sgn hsgn
        rw [(pderiv4_gammaDiagEntryRedshift sgn hz_t).1, abs_mul,
          abs_of_pos (gammaDiagEntryRedshift_pos sgn z), abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 : |1 / (2 * (3 + z 0 - v))| ≤ 1 := by
          rw [abs_of_pos (one_div_pos.mpr (by linarith [hu, hv.2]))]
          exact div_le_one_of_le₀ (by linarith [hu, hv.2]) (by linarith [hu, hv.2])
        have h2 : |dpsiRedshiftSzek_u (z 0) v| ≤ 1 :=
          (dpsiRedshiftSzek_u_abs_le hu ⟨hv.1.le, hv.2.le⟩).2.trans (by norm_num)
        have hsum : |1 / (2 * (3 + z 0 - v)) + sgn * dpsiRedshiftSzek_u (z 0) v| ≤ 2 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, hsgn, one_mul]; linarith
        have hγ_le := hγ_entry_hi sgn hsgn
        nlinarith [gammaDiagEntryRedshift_pos sgn z]
      have h0 := hdu_bd (-1) (by norm_num)
      have h1 := hdu_bd 1 (by norm_num)
      have hrest_nn : 0 ≤ 2 * Ω_hi +
          (2 * Ω_hi + 8 * γ_hi) * (V_rawRedshift * CLapRedshift) +
          (8 + 72 * γ_hi / (aRedshiftSzek * c_Ku)) := by
        positivity [V_rawRedshift_pos, CLapRedshift_pos]
      dsimp [C_K]; linarith
    · have hp0 : ∀ μ : Fin 4, pderiv4 μ (fun _w : Vec4 => (0 : ℝ)) z = 0 :=
        fun _ => by simp [pderiv4]
      simp only [hp0, abs_zero, add_zero, Finset.sum_const_zero]
      exact hCK_nn
    · rw [pderivScreenMat4_gammaChRedshift 1,
          pderivScreenMat4_second_gammaChRedshift 2,
          pderivScreenMat4_second_gammaChRedshift 3,
          screenMatAbsSum2_diagonal, screenMatAbsSum2_diagonal, screenMatAbsSum2_diagonal,
          (pderiv4_second_gammaDiagEntryRedshift (-1) hz_t).2.1,
          (pderiv4_second_gammaDiagEntryRedshift 1 hz_t).2.1,
          (pderiv4_second_gammaDiagEntryRedshift (-1) hz_t).2.2,
          (pderiv4_second_gammaDiagEntryRedshift 1 hz_t).2.2,
          abs_zero, add_zero, add_zero, add_zero]
      have hΩ_pos : 0 < omegaChRedshift z := lt_of_lt_of_le hΩ_lo_pos hΩ_bounds.1
      have hΩ1 : |pderiv4 1 omegaChRedshift z| ≤
          (2 * Ω_hi * (V_rawRedshift * CLapRedshift)) * M_VRedshift (z 1) := by
        have hr := omegaChRedshift_transverse_ratio_le hz_t
        rw [div_le_iff₀ hΩ_pos] at hr
        calc |pderiv4 1 omegaChRedshift z|
            ≤ (2 * V_rawRedshift * CLapRedshift) * M_VRedshift (z 1) * omegaChRedshift z := hr
          _ ≤ (2 * V_rawRedshift * CLapRedshift) * M_VRedshift (z 1) * Ω_hi :=
              mul_le_mul_of_nonneg_left hΩ_bounds.2
                (mul_nonneg (by positivity [V_rawRedshift_pos, CLapRedshift_pos])
                  (by linarith [hM_ge1]))
          _ = (2 * Ω_hi * (V_rawRedshift * CLapRedshift)) * M_VRedshift (z 1) := by ring
      have hγ0_1 : |pderiv4 1 (gammaDiagEntryRedshift (-1)) z| ≤
          (4 * γ_hi * (V_rawRedshift * CLapRedshift)) * M_VRedshift (z 1) := by
        refine (gammaDiagEntryRedshift_transverse_le (-1) (by norm_num) hz_t).trans ?_
        calc (4 * V_rawRedshift * CLapRedshift) * M_VRedshift (z 1) *
              gammaDiagEntryRedshift (-1) z
            ≤ (4 * V_rawRedshift * CLapRedshift) * M_VRedshift (z 1) * γ_hi :=
              mul_le_mul_of_nonneg_left hγ0_hi
                (mul_nonneg (by positivity [V_rawRedshift_pos, CLapRedshift_pos])
                  (by linarith [hM_ge1]))
          _ = (4 * γ_hi * (V_rawRedshift * CLapRedshift)) * M_VRedshift (z 1) := by ring
      have hγ1_1 : |pderiv4 1 (gammaDiagEntryRedshift 1) z| ≤
          (4 * γ_hi * (V_rawRedshift * CLapRedshift)) * M_VRedshift (z 1) := by
        refine (gammaDiagEntryRedshift_transverse_le 1 (by norm_num) hz_t).trans ?_
        calc (4 * V_rawRedshift * CLapRedshift) * M_VRedshift (z 1) *
              gammaDiagEntryRedshift 1 z
            ≤ (4 * V_rawRedshift * CLapRedshift) * M_VRedshift (z 1) * γ_hi :=
              mul_le_mul_of_nonneg_left hγ1_hi
                (mul_nonneg (by positivity [V_rawRedshift_pos, CLapRedshift_pos])
                  (by linarith [hM_ge1]))
          _ = (4 * γ_hi * (V_rawRedshift * CLapRedshift)) * M_VRedshift (z 1) := by ring
      have hrest_nn : 0 ≤ 8 * γ_hi + 2 * Ω_hi + (8 + 72 * γ_hi / (aRedshiftSzek * c_Ku)) := by
        positivity
      have htot : |pderiv4 1 omegaChRedshift z| +
          (|pderiv4 1 (gammaDiagEntryRedshift (-1)) z| +
            |pderiv4 1 (gammaDiagEntryRedshift 1) z|) ≤
          ((2 * Ω_hi + 8 * γ_hi) * (V_rawRedshift * CLapRedshift)) * M_VRedshift (z 1) := by
        linarith
      refine htot.trans ?_
      exact mul_le_mul_of_nonneg_right (by dsimp [C_K]; linarith) (by linarith [hM_ge1])
    · simp only [zero_smul, add_zero]
      rw [pderivScreenMat4_second_gammaChRedshift 0,
          pderivScreenMat4_gammaChRedshift 1,
          screenMatAbsSum2_diagonal, screenMatAbsSum2_diagonal]
      let S_1 : ℝ := |pderiv4 1 (gammaDiagEntryRedshift (-1)) z| +
        |pderiv4 1 (gammaDiagEntryRedshift 1) z|
      have hr_pos : 0 < -v := by linarith [hv.2]
      have hr_lt1 : -v < 1 := by linarith [hv.1]
      have hrp_ge1 : 1 ≤ (-v) ^ (-2 / 3 : ℝ) := by
        simpa using rpow_anti_of_nonpos hr_pos hr_lt1.le (by norm_num : (-2 / 3 : ℝ) ≤ 0)
      have hdv := dpsiRedshiftSzek_v_bounds hu hv
      have hc_Ku_le : c_Ku ≤ (2 + z 0) ^ (-1 / 2 : ℝ) :=
        rpow_anti_of_nonpos (by linarith [hu]) (by linarith [hu_le_max])
          (by norm_num : (-1 / 2 : ℝ) ≤ 0)
      have hdv_lo : (aRedshiftSzek / 12) * c_Ku * (-v) ^ (-2 / 3 : ℝ) ≤
          dpsiRedshiftSzek_v (z 0) v := by
        calc (aRedshiftSzek / 12) * c_Ku * (-v) ^ (-2 / 3 : ℝ)
            ≤ (aRedshiftSzek / 12) * (2 + z 0) ^ (-1 / 2 : ℝ) * (-v) ^ (-2 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hc_Ku_le (by positivity))
                (Real.rpow_nonneg hr_pos.le _)
          _ ≤ dpsiRedshiftSzek_v (z 0) v := hdv.1
      have hjac_pos : 0 < V_rawRedshift / g0Redshift v :=
        div_pos V_rawRedshift_pos (g0Redshift_pos_of_neg hv.2)
      have hγ00_1_ge :
          (aRedshiftSzek / 6) * c_Ku * ((-v) ^ (-2 / 3 : ℝ) * (V_rawRedshift / g0Redshift v)) ≤
            |pderiv4 1 (gammaDiagEntryRedshift (-1)) z| := by
        rw [(pderiv4_gammaDiagEntryRedshift (-1) hz_t).2.1, abs_mul, abs_mul,
          abs_of_pos (gammaDiagEntryRedshift_pos (-1) z), abs_of_pos hjac_pos]
        have hneg_inner : 2 * (-1 / (2 * (3 + z 0 - v)) + (-1 : ℝ) * dpsiRedshiftSzek_v (z 0) v) =
            -(1 / (3 + z 0 - v) + 2 * dpsiRedshiftSzek_v (z 0) v) := by
          have hU_ne : (3 + z 0 - v : ℝ) ≠ 0 := by linarith [hu, hv.2]
          field_simp [hU_ne]; ring
        have hpos_inner : 0 < 1 / (3 + z 0 - v) + 2 * dpsiRedshiftSzek_v (z 0) v := by
          have h1 : 0 < 1 / (3 + z 0 - v) := by
            have : 0 < 3 + z 0 - v := by linarith [hu, hv.2]
            positivity
          have h2 : 0 ≤ dpsiRedshiftSzek_v (z 0) v :=
            le_trans (by positivity [Real.rpow_nonneg hr_pos.le (-2 / 3 : ℝ)]) hdv_lo
          linarith
        change (aRedshiftSzek / 6) * c_Ku *
            ((-v) ^ (-2 / 3 : ℝ) * (V_rawRedshift / g0Redshift v)) ≤
          gammaDiagEntryRedshift (-1) z *
            |2 * (-1 / (2 * (3 + z 0 - v)) + (-1 : ℝ) * dpsiRedshiftSzek_v (z 0) v)| *
            (V_rawRedshift / g0Redshift v)
        rw [hneg_inner, abs_neg, abs_of_pos hpos_inner]
        have h1 : (aRedshiftSzek / 6) * c_Ku * (-v) ^ (-2 / 3 : ℝ) ≤
            gammaDiagEntryRedshift (-1) z *
              (1 / (3 + z 0 - v) + 2 * dpsiRedshiftSzek_v (z 0) v) := by
          have hU_pos' : 0 < 1 / (3 + z 0 - v) := by
            have : 0 < 3 + z 0 - v := by linarith [hu, hv.2]
            positivity
          calc (aRedshiftSzek / 6) * c_Ku * (-v) ^ (-2 / 3 : ℝ)
              = 1 * (2 * ((aRedshiftSzek / 12) * c_Ku * (-v) ^ (-2 / 3 : ℝ))) := by ring
            _ ≤ gammaDiagEntryRedshift (-1) z *
                  (1 / (3 + z 0 - v) + 2 * dpsiRedshiftSzek_v (z 0) v) :=
                mul_le_mul hγ0_lo (by linarith)
                  (by positivity [Real.rpow_nonneg hr_pos.le (-2 / 3 : ℝ)])
                  (le_trans zero_le_one hγ0_lo)
        calc (aRedshiftSzek / 6) * c_Ku * ((-v) ^ (-2 / 3 : ℝ) * (V_rawRedshift / g0Redshift v))
            = ((aRedshiftSzek / 6) * c_Ku * (-v) ^ (-2 / 3 : ℝ)) *
                (V_rawRedshift / g0Redshift v) := by ring
          _ ≤ (gammaDiagEntryRedshift (-1) z *
                (1 / (3 + z 0 - v) + 2 * dpsiRedshiftSzek_v (z 0) v)) *
                (V_rawRedshift / g0Redshift v) :=
              mul_le_mul_of_nonneg_right h1 hjac_pos.le
      have hcross_bd : ∀ sgn : ℝ, |sgn| = 1 →
          |pderiv4 0 (pderiv4 1 (gammaDiagEntryRedshift sgn)) z| ≤
            4 * |pderiv4 1 (gammaDiagEntryRedshift sgn) z| +
              (36 * γ_hi / (aRedshiftSzek * c_Ku)) *
                |pderiv4 1 (gammaDiagEntryRedshift (-1)) z| := by
        intro sgn hsgn
        rw [(pderiv4_second_gammaDiagEntryRedshift sgn hz_t).1]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h1 : |1 / (2 * (3 + z 0 - v))| ≤ 1 := by
            rw [abs_of_pos (one_div_pos.mpr (by linarith [hu, hv.2]))]
            exact div_le_one_of_le₀ (by linarith [hu, hv.2]) (by linarith [hu, hv.2])
          have h2 : |dpsiRedshiftSzek_u (z 0) v| ≤ 1 :=
            (dpsiRedshiftSzek_u_abs_le hu ⟨hv.1.le, hv.2.le⟩).2.trans (by norm_num)
          have hsum : |1 / (2 * (3 + z 0 - v)) + sgn * dpsiRedshiftSzek_u (z 0) v| ≤ 2 := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, hsgn, one_mul]; linarith
          exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        · rw [abs_mul, abs_mul, abs_of_pos (gammaDiagEntryRedshift_pos sgn z), abs_of_pos hjac_pos,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hU_gt2 : 2 < 3 + z 0 - v := by linarith [hu, hv.2]
          have hwv := psiRedshiftSzek_wave_eq hu ⟨by linarith [hv.1], hv.2⟩
          have hd2_uv : d2psiRedshiftSzek_uv (z 0) v =
              (dpsiRedshiftSzek_u (z 0) v - dpsiRedshiftSzek_v (z 0) v) /
                (2 * (3 + z 0 - v)) := by
            rw [eq_div_iff (by linarith)]; linarith
          have hdu1 : |dpsiRedshiftSzek_u (z 0) v| ≤ 1 :=
            (dpsiRedshiftSzek_u_abs_le hu ⟨hv.1.le, hv.2.le⟩).2.trans (by norm_num)
          have hrp_u : (2 + z 0) ^ (-1 / 2 : ℝ) ≤ 1 := by
            simpa using rpow_anti_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 2 + z 0)
              (by norm_num : (-1 / 2 : ℝ) ≤ 0)
          have hdv_le1 : |dpsiRedshiftSzek_v (z 0) v| ≤ (-v) ^ (-2 / 3 : ℝ) := by
            rw [abs_of_nonneg (le_trans (by positivity [Real.rpow_nonneg hr_pos.le (-2 / 3 : ℝ)]) hdv_lo)]
            calc dpsiRedshiftSzek_v (z 0) v
                ≤ 2 * aRedshiftSzek * (2 + z 0) ^ (-1 / 2 : ℝ) * (-v) ^ (-2 / 3 : ℝ) := hdv.2
              _ ≤ 1 * 1 * (-v) ^ (-2 / 3 : ℝ) := by
                  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr_pos.le _)
                  exact mul_le_mul (by unfold aRedshiftSzek; norm_num) hrp_u
                    (Real.rpow_nonneg (by linarith) _) zero_le_one
              _ = (-v) ^ (-2 / 3 : ℝ) := by ring
          have huv_le : |d2psiRedshiftSzek_uv (z 0) v| ≤ 2 * (-v) ^ (-2 / 3 : ℝ) := by
            have hden2_pos : 0 < 2 * (3 + z 0 - v) := by linarith
            rw [hd2_uv, abs_div, abs_of_pos hden2_pos]
            have hnum : |dpsiRedshiftSzek_u (z 0) v - dpsiRedshiftSzek_v (z 0) v| ≤
                2 * (-v) ^ (-2 / 3 : ℝ) := by
              rw [sub_eq_add_neg]
              refine (abs_add_le _ _).trans ?_
              rw [abs_neg]
              linarith
            calc |dpsiRedshiftSzek_u (z 0) v - dpsiRedshiftSzek_v (z 0) v| / (2 * (3 + z 0 - v))
                ≤ |dpsiRedshiftSzek_u (z 0) v - dpsiRedshiftSzek_v (z 0) v| / 1 :=
                  div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one (by linarith)
              _ ≤ 2 * (-v) ^ (-2 / 3 : ℝ) := by linarith
          have hmid_le : |1 / (2 * (3 + z 0 - v) ^ 2) + sgn * d2psiRedshiftSzek_uv (z 0) v| ≤
              3 * (-v) ^ (-2 / 3 : ℝ) := by
            refine (abs_add_le _ _).trans ?_
            have h1_pos : 0 < 1 / (2 * (3 + z 0 - v) ^ 2) := by
              have : 0 < 2 * (3 + z 0 - v) ^ 2 := by positivity
              exact one_div_pos.mpr this
            have h1 : 1 / (2 * (3 + z 0 - v) ^ 2) ≤ 1 := by
              have hsq1 : (1 : ℝ) ≤ (3 + z 0 - v) ^ 2 :=
                one_le_pow₀ (by linarith [hU_gt2] : (1 : ℝ) ≤ 3 + z 0 - v)
              exact div_le_one_of_le₀ (by linarith) (by linarith)
            rw [abs_of_pos h1_pos, abs_mul, hsgn, one_mul]
            linarith
          have hγ_le := hγ_entry_hi sgn hsgn
          calc gammaDiagEntryRedshift sgn z *
                (2 * |1 / (2 * (3 + z 0 - v) ^ 2) + sgn * d2psiRedshiftSzek_uv (z 0) v|) *
                (V_rawRedshift / g0Redshift v)
              ≤ γ_hi * (2 * (3 * (-v) ^ (-2 / 3 : ℝ))) * (V_rawRedshift / g0Redshift v) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hγ_le (mul_le_mul_of_nonneg_left hmid_le (by norm_num))
                    (by positivity) (le_trans zero_le_one hγ_hi_ge1))
                  hjac_pos.le
            _ = (36 * γ_hi / (aRedshiftSzek * c_Ku)) *
                  ((aRedshiftSzek / 6) * c_Ku *
                    ((-v) ^ (-2 / 3 : ℝ) * (V_rawRedshift / g0Redshift v))) := by
                field_simp [ha_pos.ne', hc_Ku_pos.ne']; ring
            _ ≤ (36 * γ_hi / (aRedshiftSzek * c_Ku)) *
                  |pderiv4 1 (gammaDiagEntryRedshift (-1)) z| :=
                mul_le_mul_of_nonneg_left hγ00_1_ge (by positivity)
      have hc0 := hcross_bd (-1) (by norm_num)
      have hc1 := hcross_bd 1 (by norm_num)
      have hsum_le : |pderiv4 0 (pderiv4 1 (gammaDiagEntryRedshift (-1))) z| +
          |pderiv4 0 (pderiv4 1 (gammaDiagEntryRedshift 1)) z| ≤
          (8 + 72 * γ_hi / (aRedshiftSzek * c_Ku)) * S_1 := by
        dsimp [S_1]
        have hnn1 : 0 ≤ |pderiv4 1 (gammaDiagEntryRedshift 1) z| := abs_nonneg _
        have hnn0 : 0 ≤ |pderiv4 1 (gammaDiagEntryRedshift (-1)) z| := abs_nonneg _
        have hcoeff_nn : 0 ≤ 36 * γ_hi / (aRedshiftSzek * c_Ku) := by positivity
        have h72 : 72 * γ_hi / (aRedshiftSzek * c_Ku) =
            2 * (36 * γ_hi / (aRedshiftSzek * c_Ku)) := by ring
        rw [h72]
        nlinarith [mul_nonneg hcoeff_nn hnn1, mul_nonneg hcoeff_nn hnn0]
      have hS1_nn : 0 ≤ S_1 := by dsimp [S_1]; positivity
      have hrest_nn : 0 ≤ 8 * γ_hi + 2 * Ω_hi +
          (2 * Ω_hi + 8 * γ_hi) * (V_rawRedshift * CLapRedshift) := by
        positivity [V_rawRedshift_pos, CLapRedshift_pos]
      change |pderiv4 0 (pderiv4 1 (gammaDiagEntryRedshift (-1))) z| +
          |pderiv4 0 (pderiv4 1 (gammaDiagEntryRedshift 1)) z| ≤ C_K * (1 + S_1)
      calc |pderiv4 0 (pderiv4 1 (gammaDiagEntryRedshift (-1))) z| +
            |pderiv4 0 (pderiv4 1 (gammaDiagEntryRedshift 1)) z|
          ≤ (8 + 72 * γ_hi / (aRedshiftSzek * c_Ku)) * S_1 := hsum_le
        _ ≤ C_K * S_1 := mul_le_mul_of_nonneg_right (by dsimp [C_K]; linarith) hS1_nn
        _ ≤ C_K * (1 + S_1) := mul_le_mul_of_nonneg_left (by linarith) hCK_nn
  · refine ⟨1, 1, 1, 1, 0, zero_lt_one, le_rfl, zero_lt_one, le_rfl, le_rfl,
      fun z hz0 _ _ => False.elim (hKu_ne ⟨z 0, hz0⟩)⟩

/-- Global one-sided Cauchy-horizon collar structure on
`(futureHorizonDomain4, redshiftSzekeresVacuumMetric4, redshiftSzekeresVacuumTimeOrient4)` via the
regular horizon-crossing coordinate `V(v) = -(∫_v^0 exp(2 η(0, s)) ds) / V_raw`. -/
def redshiftSzekeresVacuumCollar4 :
    OneSidedCauchyHorizonCollar4 redshiftSzekeresVacuumMetric4 redshiftSzekeresVacuumTimeOrient4 where
  c_ch := redshiftCollarChart4
  hc_ch_atlas := redshiftCollarChart4_mem_maximalAtlas
  I_u := Set.Ioi (-1)
  V_0 := 1
  W_ang := Set.univ
  hI_u_open := isOpen_Ioi
  hV_0_pos := zero_lt_one
  hW_ang_open := isOpen_univ
  htarget_eq := rfl
  Ω_ch := omegaChRedshift
  γ_ch := gammaChRedshift
  b_shift _ _ := 0
  hΩ_smooth := contDiffOn_omegaChRedshift
  hγ_smooth a b := by
    change ContDiffOn ℝ (⊤ : ℕ∞) (fun z => gammaChRedshift z a b) redshiftCollarTarget4
    fin_cases a <;> fin_cases b
    · simpa [gammaChRedshift] using contDiffOn_gammaDiagEntryRedshift (-1)
    · simpa [gammaChRedshift] using (contDiffOn_const (c := (0 : ℝ)))
    · simpa [gammaChRedshift] using (contDiffOn_const (c := (0 : ℝ)))
    · simpa [gammaChRedshift] using contDiffOn_gammaDiagEntryRedshift 1
  hb_smooth _ := contDiffOn_const
  hγ_symm _ _ := Matrix.isSymm_diagonal _
  hmetric_eq z hz i j := by
    let x := redshiftCollarChart4.symm z
    have hx_coe : (x : Vec4) = redshiftCollarInvVec4 z := redshiftCollarChart4_symm_coe hz
    obtain ⟨hf0, hf1, hf2, hf3⟩ := atlasField_redshiftCollarChart4_eq x
    have hu : -1 < z 0 := hz.1
    have hw : z 1 ∈ Set.Ioo (-1 : ℝ) 0 := hz.2.1
    let v := v_invRedshift (z 1)
    have hv : v ∈ Set.Ioo (-1 : ℝ) 0 := v_invRedshift_mem_Ioo hw
    have hx0 : (x : Vec4) 0 = z 0 := by rw [hx_coe]; simp [redshiftCollarInvVec4, mkVec4]
    have hx1 : (x : Vec4) 1 = v := by rw [hx_coe]; simp [redshiftCollarInvVec4, mkVec4, v]
    have hvp_eq : deriv v_optRedshift ((x : Vec4) 1) =
        Real.exp (2 * etaRedshiftSzek 0 v) / V_rawRedshift := by
      rw [hx1, (hasDerivAt_v_optRedshift hv).deriv]
      unfold g0Redshift; simp [hv.2]
    have hA_cancel : Real.exp (2 * etaRedshiftSzek (z 0) v) *
        (deriv v_optRedshift ((x : Vec4) 1))⁻¹ = (omegaChRedshift z) ^ 2 := by
      rw [hvp_eq]
      unfold omegaChRedshift
      have hV_pos := V_rawRedshift_pos
      have he0_ne : Real.exp (2 * etaRedshiftSzek 0 v) ≠ 0 := (Real.exp_pos _).ne'
      rw [mul_pow, Real.sq_sqrt hV_pos.le, ← Real.exp_nat_mul]
      change Real.exp (2 * etaRedshiftSzek (z 0) v) *
          (Real.exp (2 * etaRedshiftSzek 0 v) / V_rawRedshift)⁻¹ =
        V_rawRedshift * Real.exp (((2 : ℕ) : ℝ) * deltaEtaRedshift (z 0) v)
      rw [Nat.cast_ofNat, ← etaRedshiftSzek_sub_zero_eq (z 0) v]
      field_simp [hV_pos.ne', he0_ne]
      rw [← Real.exp_add]; congr 1; ring
    dsimp [metricInChart4]
    change matrixPair4 (redshiftSzekeresVacuumExpData4.toDiag.field (x : Vec4))
        (show Vec4 from AtlasChart.field redshiftCollarChart4 (basisVec4 i) x)
        (show Vec4 from AtlasChart.field redshiftCollarChart4 (basisVec4 j) x) =
      oneSidedDoubleNullMetricMat4 (omegaChRedshift z) (gammaChRedshift z) (fun _ => 0) i j
    unfold DiagDoubleNullData4.field ExpDiagDoubleNullData4.toDiag diagDoubleNullField4
    rw [matrixPair4_diagDoubleNullMat4, hx0, hx1]
    dsimp only [v] at hA_cancel ⊢
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        hf0, hf1, hf2, hf3, PiLp.smul_apply, smul_eq_mul, basisVec4_apply, Fin.reduceEq, ↓reduceIte,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
        oneSidedDoubleNullMetricMat4, Matrix.of_apply, Fin.sum_univ_two,
        gammaChRedshift, Matrix.diagonal, gammaDiagEntryRedshift, sigmaRedshiftSzek,
        redshiftSzekeresVacuumExpData4]
    · simp
    · simp; linarith [hA_cancel]
    · simp
    · simp
    · simp; linarith [hA_cancel]
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp; ring_nf
    · simp
    · simp
    · simp
    · simp
    · simp
  hfuture_null x _ v htime hfut := by
    have hcone := diagDoubleNull_future_timelike_cone
      (redshiftSzekeresVacuumExpData4.toDiag.hA_pos _ x.2.1 _ ⟨x.2.2.1, x.2.2.2⟩)
      (redshiftSzekeresVacuumExpData4.toDiag.hF₁_pos _ x.2.1 _ ⟨x.2.2.1, x.2.2.2⟩)
      (redshiftSzekeresVacuumExpData4.toDiag.hF₂_pos _ x.2.1 _ ⟨x.2.2.1, x.2.2.2⟩)
      (u := show Vec4 from v) htime hfut
    rw [mvfderiv_redshiftCollarChart4_apply]
    simp only [mkVec4_0, mkVec4_1]
    exact ⟨hcone.1, mul_pos (deriv_v_optRedshift_pos ⟨x.2.2.1, x.2.2.2⟩) hcone.2.1⟩
  hhorizon_closed K_u K_ang V_1 hKu_c _ hKang_c _ _ := by
    have hc_cont : Continuous redshiftCollarChart4 :=
      continuous_iff_continuousAt.mpr
        (fun x => (contMDiffAt_redshiftCollarToFun4 x).continuousAt)
    have hset_eq :
        redshiftCollarChart4.symm '' {z ∈ redshiftCollarChart4.target |
          z 0 ∈ K_u ∧ -V_1 ≤ z 1 ∧ (z 2, z 3) ∈ K_ang} =
        {x : futureHorizonDomain4 |
          (redshiftCollarChart4 x) 0 ∈ K_u ∧
          -V_1 ≤ (redshiftCollarChart4 x) 1 ∧
          ((redshiftCollarChart4 x) 2, (redshiftCollarChart4 x) 3) ∈ K_ang} := by
      ext x
      constructor
      · rintro ⟨z, ⟨hzt, hz0, hz1, hz23⟩, rfl⟩
        change (redshiftCollarChart4 (redshiftCollarChart4.symm z)) 0 ∈ K_u ∧
          -V_1 ≤ (redshiftCollarChart4 (redshiftCollarChart4.symm z)) 1 ∧
          ((redshiftCollarChart4 (redshiftCollarChart4.symm z)) 2,
           (redshiftCollarChart4 (redshiftCollarChart4.symm z)) 3) ∈ K_ang
        rw [redshiftCollarChart4.right_inv hzt]
        exact ⟨hz0, hz1, hz23⟩
      · rintro ⟨hx0, hx1, hx23⟩
        have hx_src : x ∈ redshiftCollarChart4.source := Set.mem_univ x
        refine ⟨redshiftCollarChart4 x,
          ⟨redshiftCollarChart4.map_source hx_src, hx0, hx1, hx23⟩,
          redshiftCollarChart4.left_inv hx_src⟩
    rw [hset_eq]
    have h1 : IsClosed {x : futureHorizonDomain4 | (redshiftCollarChart4 x) 0 ∈ K_u} :=
      hKu_c.isClosed.preimage ((coordCLM4 0).continuous.comp hc_cont)
    have h2 : IsClosed {x : futureHorizonDomain4 | -V_1 ≤ (redshiftCollarChart4 x) 1} :=
      isClosed_Ici.preimage ((coordCLM4 1).continuous.comp hc_cont)
    have h3 : IsClosed {x : futureHorizonDomain4 |
        ((redshiftCollarChart4 x) 2, (redshiftCollarChart4 x) 3) ∈ K_ang} :=
      hKang_c.isClosed.preimage
        (((coordCLM4 2).continuous.comp hc_cont).prodMk ((coordCLM4 3).continuous.comp hc_cont))
    exact h1.inter (h2.inter h3)
  M_V := M_VRedshift
  hM_V_cont := continuousOn_M_VRedshift
  hM_V_ge_one V _ := by unfold M_VRedshift; linarith [epdEnv_nonneg 1 2 (-V)]
  hM_V_l1 := integrableOn_M_VRedshift
  hM_V_moment := integrableOn_moment_M_VRedshift
  hM_V_sup := ⟨2, sup_moment_M_VRedshift⟩
  hstrip_bounds K_u K_ang hKu_c hKu_sub _ _ :=
    redshiftCollar_strip_bounds K_u K_ang hKu_c hKu_sub
  E₁ x := Real.exp (-redshiftSzekeresVacuumExpData4.f₁4 (x : Vec4)) •
    AtlasChart.field redshiftCollarChart4 (basisVec4 2) x
  E₂ x := Real.exp (-redshiftSzekeresVacuumExpData4.f₂4 (x : Vec4)) •
    AtlasChart.field redshiftCollarChart4 (basisVec4 3) x
  hE₁_smooth := by
    intro x hx
    have hf_sm : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞
        (fun q : futureHorizonDomain4 =>
          Real.exp (-redshiftSzekeresVacuumExpData4.f₁4 (q : Vec4))) :=
      ExpDiagDoubleNullData4.contMDiff_open_of_contDiffOn
        redshiftSzekeresVacuumExpData4.smooth_f₁4.neg.exp
    exact ((hf_sm x).smul_section
      (AtlasChart.field_smooth redshiftCollarChart4 redshiftCollarChart4_mem_maximalAtlas
        (basisVec4 2) hx)).contMDiffWithinAt
  hE₂_smooth := by
    intro x hx
    have hf_sm : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞
        (fun q : futureHorizonDomain4 =>
          Real.exp (-redshiftSzekeresVacuumExpData4.f₂4 (q : Vec4))) :=
      ExpDiagDoubleNullData4.contMDiff_open_of_contDiffOn
        redshiftSzekeresVacuumExpData4.smooth_f₂4.neg.exp
    exact ((hf_sm x).smul_section
      (AtlasChart.field_smooth redshiftCollarChart4 redshiftCollarChart4_mem_maximalAtlas
        (basisVec4 3) hx)).contMDiffWithinAt
  hE_in_screen x _ := by
    obtain ⟨_, _, hf2, hf3⟩ := atlasField_redshiftCollarChart4_eq x
    rw [mvfderiv_redshiftCollarChart4_apply, mvfderiv_redshiftCollarChart4_apply]
    simp only [mkVec4_0, mkVec4_1]
    change (Real.exp _ • show Vec4 from AtlasChart.field redshiftCollarChart4 (basisVec4 2) x) 0 = 0 ∧
      _ * (Real.exp _ • show Vec4 from AtlasChart.field redshiftCollarChart4 (basisVec4 2) x) 1 = 0 ∧
      (Real.exp _ • show Vec4 from AtlasChart.field redshiftCollarChart4 (basisVec4 3) x) 0 = 0 ∧
      _ * (Real.exp _ • show Vec4 from AtlasChart.field redshiftCollarChart4 (basisVec4 3) x) 1 = 0
    rw [hf2, hf3]
    simp [basisVec4_apply]
  hE_orthonormal x _ := by
    obtain ⟨_, _, hf2, hf3⟩ := atlasField_redshiftCollarChart4_eq x
    change matrixPair4 (redshiftSzekeresVacuumExpData4.toDiag.field (x : Vec4))
        (Real.exp (-redshiftSzekeresVacuumExpData4.f₁4 (x : Vec4)) •
          show Vec4 from AtlasChart.field redshiftCollarChart4 (basisVec4 2) x)
        (Real.exp (-redshiftSzekeresVacuumExpData4.f₁4 (x : Vec4)) •
          show Vec4 from AtlasChart.field redshiftCollarChart4 (basisVec4 2) x) = 1 ∧
      matrixPair4 (redshiftSzekeresVacuumExpData4.toDiag.field (x : Vec4))
        (Real.exp (-redshiftSzekeresVacuumExpData4.f₂4 (x : Vec4)) •
          show Vec4 from AtlasChart.field redshiftCollarChart4 (basisVec4 3) x)
        (Real.exp (-redshiftSzekeresVacuumExpData4.f₂4 (x : Vec4)) •
          show Vec4 from AtlasChart.field redshiftCollarChart4 (basisVec4 3) x) = 1 ∧
      matrixPair4 (redshiftSzekeresVacuumExpData4.toDiag.field (x : Vec4))
        (Real.exp (-redshiftSzekeresVacuumExpData4.f₁4 (x : Vec4)) •
          show Vec4 from AtlasChart.field redshiftCollarChart4 (basisVec4 2) x)
        (Real.exp (-redshiftSzekeresVacuumExpData4.f₂4 (x : Vec4)) •
          show Vec4 from AtlasChart.field redshiftCollarChart4 (basisVec4 3) x) = 0
    rw [hf2, hf3]
    unfold DiagDoubleNullData4.field ExpDiagDoubleNullData4.toDiag diagDoubleNullField4
    rw [matrixPair4_diagDoubleNullMat4, matrixPair4_diagDoubleNullMat4, matrixPair4_diagDoubleNullMat4]
    simp only [PiLp.smul_apply, smul_eq_mul, basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, mul_one]
    refine ⟨?_, ?_, trivial⟩
    · change Real.exp (2 * redshiftSzekeresVacuumExpData4.f₁4 (x : Vec4)) *
          (Real.exp (-redshiftSzekeresVacuumExpData4.f₁4 (x : Vec4)) *
            Real.exp (-redshiftSzekeresVacuumExpData4.f₁4 (x : Vec4))) = 1
      rw [← Real.exp_add, ← Real.exp_add]
      have : 2 * redshiftSzekeresVacuumExpData4.f₁4 (x : Vec4) +
          (-redshiftSzekeresVacuumExpData4.f₁4 (x : Vec4) +
            -redshiftSzekeresVacuumExpData4.f₁4 (x : Vec4)) = 0 := by ring
      rw [this, Real.exp_zero]
    · change Real.exp (2 * redshiftSzekeresVacuumExpData4.f₂4 (x : Vec4)) *
          (Real.exp (-redshiftSzekeresVacuumExpData4.f₂4 (x : Vec4)) *
            Real.exp (-redshiftSzekeresVacuumExpData4.f₂4 (x : Vec4))) = 1
      rw [← Real.exp_add, ← Real.exp_add]
      have : 2 * redshiftSzekeresVacuumExpData4.f₂4 (x : Vec4) +
          (-redshiftSzekeresVacuumExpData4.f₂4 (x : Vec4) +
            -redshiftSzekeresVacuumExpData4.f₂4 (x : Vec4)) = 0 := by ring
      rw [this, Real.exp_zero]

/-! ## Section 3: Global Outgoing Completeness (`IsGlobalOneSidedCauchyHorizon4`) -/

/-- Global outgoing-completeness witness on `redshiftSzekeresVacuumCollar4`
(`U_aff u = √(2 + u)` on `I_u = (-1, +∞)`, `W_ang = ℝ²`). -/
def redshiftSzekeresVacuumGlobal4 :
    IsGlobalOneSidedCauchyHorizon4 redshiftSzekeresVacuumCollar4 where
  u_min := -1
  hsource_univ := rfl
  hI_u_eq := rfl
  hW_ang_eq := rfl
  U_aff := u_affSzek
  C_global := 3 + Real.sqrt V_rawRedshift * Real.exp 2 + 4 * V_rawRedshift * CLapRedshift
  hU_smooth := contDiffOn_u_affSzek.of_le (WithTop.coe_le_coe.mpr le_top)
  hU_pos u hu := Real.sqrt_pos.mpr (by linarith)
  hdU_pos u hu := by
    rw [(hasDerivAt_u_affSzek hu).deriv]
    have : 0 < Real.sqrt (2 + u) := Real.sqrt_pos.mpr (by linarith)
    positivity
  hU_tendsto := by
    unfold u_affSzek
    exact Real.tendsto_sqrt_atTop.comp (Filter.tendsto_atTop_add_const_left _ 2 Filter.tendsto_id)
  hC_global_nn := by positivity [V_rawRedshift_pos, CLapRedshift_pos]
  hglobal_ray z hz := by
    have hz_t : z ∈ redshiftCollarTarget4 := hz
    have hu : -1 < z 0 := hz_t.1
    have hw : z 1 ∈ Set.Ioo (-1 : ℝ) 0 := hz_t.2.1
    let v := v_invRedshift (z 1)
    have hv : v ∈ Set.Ioo (-1 : ℝ) 0 := v_invRedshift_mem_Ioo hw
    have hs_pos : 0 < Real.sqrt (2 + z 0) := Real.sqrt_pos.mpr (by linarith)
    have hs_ge1 : 1 ≤ Real.sqrt (2 + z 0) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hsq_u : (u_affSzek (z 0)) ^ 2 = 2 + z 0 := by
      unfold u_affSzek; exact Real.sq_sqrt (by linarith)
    have hΩ_pos : 0 < omegaChRedshift z :=
      mul_pos (Real.sqrt_pos.mpr V_rawRedshift_pos) (Real.exp_pos _)
    have hC_ge3 : 3 ≤ 3 + Real.sqrt V_rawRedshift * Real.exp 2 + 4 * V_rawRedshift * CLapRedshift := by
      have : 0 ≤ Real.sqrt V_rawRedshift * Real.exp 2 + 4 * V_rawRedshift * CLapRedshift := by
        positivity [V_rawRedshift_pos, CLapRedshift_pos]
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- (c1): outgoing ray ODE bound ≤ C_global / U_aff²
      obtain ⟨hΩ0, _, hΩ2, hΩ3⟩ := pderiv4_omegaChRedshift hz_t
      change |deriv (deriv u_affSzek) (z 0) -
          2 * ((pderiv4 0 omegaChRedshift z +
            0 * pderiv4 2 omegaChRedshift z +
            0 * pderiv4 3 omegaChRedshift z) / omegaChRedshift z) *
            deriv u_affSzek (z 0)| / (deriv u_affSzek (z 0)) ^ 2 ≤ _
      rw [zero_mul, zero_mul, add_zero, add_zero, hΩ0,
        mul_div_cancel_left₀ _ hΩ_pos.ne',
        (hasDerivAt_u_affSzek hu).deriv, deriv2_u_affSzek hu]
      have h2u_pos : 0 < 2 + z 0 := by linarith
      have hU_pos : 0 < 3 + z 0 - v := by linarith [hu, hv.2]
      have halg : (-1 / (4 * (2 + z 0) * Real.sqrt (2 + z 0)) -
          2 * (-1 / (4 * (3 + z 0 - v)) + P_redshift (z 0) v) *
            (1 / (2 * Real.sqrt (2 + z 0)))) /
          (1 / (2 * Real.sqrt (2 + z 0))) ^ 2 =
          -(1 - v) / ((3 + z 0 - v) * Real.sqrt (2 + z 0)) -
            4 * (2 + z 0) * P_redshift (z 0) v / Real.sqrt (2 + z 0) := by
        have hsq_s : Real.sqrt (2 + z 0) ^ 2 = 2 + z 0 := Real.sq_sqrt h2u_pos.le
        field_simp [hs_pos.ne', h2u_pos.ne', hU_pos.ne']
        rw [hsq_s]; ring
      have hden_sq_pos : 0 < (1 / (2 * Real.sqrt (2 + z 0))) ^ 2 := by positivity
      rw [← abs_of_pos hden_sq_pos, ← abs_div, halg, sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      have ht1 : |-(1 - v) / ((3 + z 0 - v) * Real.sqrt (2 + z 0))| ≤ 2 / (2 + z 0) := by
        rw [neg_div, abs_neg, abs_div, abs_of_pos (by linarith [hv.2]),
          abs_of_pos (by positivity)]
        have hnum : 1 - v ≤ 2 := by linarith [hv.1]
        have hden : 2 + z 0 ≤ (3 + z 0 - v) * Real.sqrt (2 + z 0) := by
          calc 2 + z 0 = (2 + z 0) * 1 := (mul_one _).symm
            _ ≤ (3 + z 0 - v) * Real.sqrt (2 + z 0) :=
                mul_le_mul (by linarith [hv.2]) hs_ge1 zero_le_one hU_pos.le
        exact div_le_div₀ zero_le_two hnum h2u_pos hden
      have ht2 : |-(4 * (2 + z 0) * P_redshift (z 0) v / Real.sqrt (2 + z 0))| ≤ 1 / (2 + z 0) := by
        have hP := P_redshift_bounds hu ⟨hv.1.le, hv.2.le⟩
        rw [abs_neg, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos h2u_pos, abs_of_nonneg hP.1, abs_of_pos hs_pos]
        have hrp_inv : (2 + z 0) ^ (-2 : ℝ) = ((2 + z 0) ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h2u_pos.le,
            Real.rpow_natCast]
        have hnum_le : 4 * (2 + z 0) * P_redshift (z 0) v ≤ 1 / (2 + z 0) := by
          calc 4 * (2 + z 0) * P_redshift (z 0) v
              ≤ 4 * (2 + z 0) * ((1 / 1000 : ℝ) * (2 + z 0) ^ (-2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hP.2 (by positivity)
            _ = (4 / 1000 : ℝ) / (2 + z 0) := by
                rw [hrp_inv]; field_simp [h2u_pos.ne']
            _ ≤ 1 / (2 + z 0) := div_le_div_of_nonneg_right (by norm_num) h2u_pos.le
        exact (div_le_self (by positivity [hP.1]) hs_ge1).trans hnum_le
      rw [hsq_u]
      calc |-(1 - v) / ((3 + z 0 - v) * Real.sqrt (2 + z 0))| +
            |-(4 * (2 + z 0) * P_redshift (z 0) v / Real.sqrt (2 + z 0))|
          ≤ 2 / (2 + z 0) + 1 / (2 + z 0) := add_le_add ht1 ht2
        _ = 3 / (2 + z 0) := by ring
        _ ≤ _ / (2 + z 0) := div_le_div_of_nonneg_right hC_ge3 h2u_pos.le
    · -- (c2): deriv U_aff ≤ C_global
      rw [(hasDerivAt_u_affSzek hu).deriv]
      have h1 : 1 / (2 * Real.sqrt (2 + z 0)) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [hs_ge1]) (by positivity)
      linarith
    · -- (c3): angular Ω_ch & ∂_1 b_shift bound
      obtain ⟨_, _, hΩ2, hΩ3⟩ := pderiv4_omegaChRedshift hz_t
      have hp0 : pderiv4 1 (fun _w : Vec4 => (0 : ℝ)) z = 0 := by simp [pderiv4]
      change (|pderiv4 2 omegaChRedshift z| + |pderiv4 3 omegaChRedshift z|) * omegaChRedshift z +
          _ * (∑ _a : Fin 2, |pderiv4 1 (fun _w : Vec4 => (0 : ℝ)) z|) ≤
        _ * (omegaChRedshift z) ^ 2 * deriv u_affSzek (z 0) / u_affSzek (z 0)
      rw [hΩ2, hΩ3, hp0, abs_zero, add_zero, zero_mul, zero_add,
        Finset.sum_const_zero, mul_zero]
      have hdU_pos : 0 < deriv u_affSzek (z 0) := by
        rw [(hasDerivAt_u_affSzek hu).deriv]; positivity
      have hU_aff_pos : 0 < u_affSzek (z 0) := hs_pos
      have hC_nn : 0 ≤ 3 + Real.sqrt V_rawRedshift * Real.exp 2 + 4 * V_rawRedshift * CLapRedshift :=
        by linarith
      exact div_nonneg (mul_nonneg (mul_nonneg hC_nn (sq_nonneg _)) hdU_pos.le) hU_aff_pos.le
    · -- (c4): shift magnitude
      change |(0 : ℝ)| + |(0 : ℝ)| ≤ _
      simp; linarith
    · -- (c5): global lower screen eigenvalue ≥ 1
      intro w2
      have hγ0 := gammaDiagEntryRedshift_ge_one (-1) (by norm_num) hz_t
      have hγ1 := gammaDiagEntryRedshift_ge_one 1 (by norm_num) hz_t
      change w2 0 ^ 2 + w2 1 ^ 2 ≤
        _ * (∑ a : Fin 2, ∑ b : Fin 2, gammaChRedshift z a b * w2 a * w2 b)
      rw [gammaChRedshift, quad_diagonal2]
      have hsum_ge : w2 0 ^ 2 + w2 1 ^ 2 ≤
          gammaDiagEntryRedshift (-1) z * w2 0 ^ 2 +
            gammaDiagEntryRedshift 1 z * w2 1 ^ 2 := by
        nlinarith [sq_nonneg (w2 0), sq_nonneg (w2 1), hγ0, hγ1]
      have hsum_nn : 0 ≤ gammaDiagEntryRedshift (-1) z * w2 0 ^ 2 +
          gammaDiagEntryRedshift 1 z * w2 1 ^ 2 :=
        le_trans (add_nonneg (sq_nonneg _) (sq_nonneg _)) hsum_ge
      nlinarith
    · -- (c6): global upper bound Ω_ch ≤ C_global
      change omegaChRedshift z ≤ _
      unfold omegaChRedshift
      have hδ := deltaEtaRedshift_upper hu ⟨hv.1.le, hv.2.le⟩
      have h1 : Real.sqrt V_rawRedshift * Real.exp (deltaEtaRedshift (z 0) v) ≤
          Real.sqrt V_rawRedshift * Real.exp 2 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hδ) (Real.sqrt_nonneg _)
      have : 0 ≤ 4 * V_rawRedshift * CLapRedshift := by
        positivity [V_rawRedshift_pos, CLapRedshift_pos]
      linarith
    · -- (c7): |∂_1 Ω_ch| / Ω_ch ≤ C_global * M_V
      refine (omegaChRedshift_transverse_ratio_le hz_t).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ ?_
      · have : 0 ≤ Real.sqrt V_rawRedshift * Real.exp 2 := by positivity
        have : 0 ≤ V_rawRedshift * CLapRedshift := by
          positivity [V_rawRedshift_pos, CLapRedshift_pos]
        linarith
      · unfold M_VRedshift; linarith [epdEnv_nonneg 1 2 (-z 1)]
    · -- (c8): |∑ ∂_1 γ_{ab} v_a v_b| ≤ C_global * M_V * ∑ γ_{ab} v_a v_b
      intro w2
      change |∑ a : Fin 2, ∑ b : Fin 2, pderivScreenMat4 1 gammaChRedshift z a b * w2 a * w2 b| ≤
        _ * M_VRedshift (z 1) * (∑ a : Fin 2, ∑ b : Fin 2, gammaChRedshift z a b * w2 a * w2 b)
      rw [pderivScreenMat4_gammaChRedshift 1, gammaChRedshift, quad_diagonal2, quad_diagonal2]
      have hd0 := gammaDiagEntryRedshift_transverse_le (-1) (by norm_num) hz_t
      have hd1 := gammaDiagEntryRedshift_transverse_le 1 (by norm_num) hz_t
      have htri : |pderiv4 1 (gammaDiagEntryRedshift (-1)) z * w2 0 ^ 2 +
            pderiv4 1 (gammaDiagEntryRedshift 1) z * w2 1 ^ 2| ≤
          |pderiv4 1 (gammaDiagEntryRedshift (-1)) z| * w2 0 ^ 2 +
            |pderiv4 1 (gammaDiagEntryRedshift 1) z| * w2 1 ^ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (w2 0)), abs_of_nonneg (sq_nonneg (w2 1))]
      have hstep : |pderiv4 1 (gammaDiagEntryRedshift (-1)) z| * w2 0 ^ 2 +
            |pderiv4 1 (gammaDiagEntryRedshift 1) z| * w2 1 ^ 2 ≤
          (4 * V_rawRedshift * CLapRedshift) * M_VRedshift (z 1) *
            (gammaDiagEntryRedshift (-1) z * w2 0 ^ 2 +
              gammaDiagEntryRedshift 1 z * w2 1 ^ 2) := by
        have m0 := mul_le_mul_of_nonneg_right hd0 (sq_nonneg (w2 0))
        have m1 := mul_le_mul_of_nonneg_right hd1 (sq_nonneg (w2 1))
        linarith
      have hquad_nn : 0 ≤ gammaDiagEntryRedshift (-1) z * w2 0 ^ 2 +
          gammaDiagEntryRedshift 1 z * w2 1 ^ 2 :=
        add_nonneg (mul_nonneg (gammaDiagEntryRedshift_pos (-1) z).le (sq_nonneg _))
          (mul_nonneg (gammaDiagEntryRedshift_pos 1 z).le (sq_nonneg _))
      have hM_nn : 0 ≤ M_VRedshift (z 1) := by
        unfold M_VRedshift; linarith [epdEnv_nonneg 1 2 (-z 1)]
      refine (htri.trans hstep).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hM_nn) hquad_nn
      have : 0 ≤ Real.sqrt V_rawRedshift * Real.exp 2 := by positivity
      linarith

/-! ## Section 4: Redshift Tidal Curvature Tail Blow-Up (`q_pow = 3`) and Main Theorem 2 -/

/-- Transverse shear curvature combination
`S_tidal(u, v) = ∂²_v ψ - (3 / (2(3 + u - v))) ∂_v ψ + 2(3 + u - v)(∂_v ψ)³`. -/
def S_tidalRedshift (u v : ℝ) : ℝ :=
  d2psiRedshiftSzek_vv u v - (3 / (2 * (3 + u - v))) * dpsiRedshiftSzek_v u v +
    2 * (3 + u - v) * (dpsiRedshiftSzek_v u v) ^ 3

/-- Exact real Eddington–Finkelstein renormalized tidal curvature profile at `κ_minus = 1 / 2`:
`fLSReal(u₀, u̲) = V_raw * exp(-2 deltaEtaRedshift(u₀, v)) * (e^{-u̲} / g₀(v))² * S_tidal(u₀, v)`
with `v = v_invRedshift (-e^{-u̲})`. -/
def fLSRealRedshift (u₀ u_bar : ℝ) : ℝ :=
  let w := -Real.exp (-u_bar)
  let v := v_invRedshift w
  V_rawRedshift * Real.exp (-2 * deltaEtaRedshift u₀ v) * ((-w) / g0Redshift v) ^ 2 *
    S_tidalRedshift u₀ v

lemma redshiftCoordV_half_eq (u_bar : ℝ) :
    redshiftCoordV (1 / 2) u_bar = -Real.exp (-u_bar) := by
  unfold redshiftCoordV
  ring_nf

lemma neg_exp_neg_mem_Ioo {s : ℝ} (hs : 0 < s) :
    -Real.exp (-s) ∈ Set.Ioo (-1 : ℝ) 0 := by
  have hlt1 : Real.exp (-s) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  exact ⟨by linarith, by linarith [Real.exp_pos (-s)]⟩

lemma e4_aff_redshiftCollar_eq (p : futureHorizonDomain4) :
    (show Vec4 from redshiftSzekeresVacuumCollar4.e₄_aff p) =
      Real.exp (-2 * etaRedshiftSzek ((p : Vec4) 0) ((p : Vec4) 1)) • basisVec4 1 := by
  obtain ⟨_, hf1, _, _⟩ := atlasField_redshiftCollarChart4_eq p
  let u := (p : Vec4) 0
  let v := (p : Vec4) 1
  have hv : v ∈ Set.Ioo (-1 : ℝ) 0 := ⟨p.2.2.1, p.2.2.2⟩
  have hcp1 : (redshiftCollarChart4 p) 1 = v_optRedshift v := by
    change (redshiftCollarVec4 (p : Vec4)) 1 = v_optRedshift v
    simp [redshiftCollarVec4, mkVec4, v]
  have hvinv : v_invRedshift ((redshiftCollarChart4 p) 1) = v := by
    rw [hcp1]
    exact v_invRedshift_v_optRedshift ⟨hv.1.le, hv.2.le⟩
  have hcp0 : (redshiftCollarChart4 p) 0 = u := by
    change (redshiftCollarVec4 (p : Vec4)) 0 = u
    simp [redshiftCollarVec4, mkVec4, u]
  have hvp : deriv v_optRedshift v = Real.exp (2 * etaRedshiftSzek 0 v) / V_rawRedshift := by
    rw [(hasDerivAt_v_optRedshift hv).deriv]
    unfold g0Redshift; simp [hv.2]
  change (omegaChRedshift (redshiftCollarChart4 p))⁻¹ ^ 2 •
      (show Vec4 from AtlasChart.field redshiftCollarChart4 (basisVec4 1) p) =
    Real.exp (-2 * etaRedshiftSzek u v) • basisVec4 1
  rw [hf1, smul_smul]
  congr 1
  unfold omegaChRedshift
  rw [hcp0, hvinv]
  change (Real.sqrt V_rawRedshift * Real.exp (deltaEtaRedshift u v))⁻¹ ^ 2 *
      (deriv v_optRedshift v)⁻¹ = Real.exp (-2 * etaRedshiftSzek u v)
  rw [hvp, inv_pow, mul_pow, Real.sq_sqrt V_rawRedshift_pos.le,
    ← Real.exp_nat_mul, Nat.cast_ofNat, ← etaRedshiftSzek_sub_zero_eq u v]
  have hV_ne := V_rawRedshift_pos.ne'
  have he1_ne : (Real.exp (2 * (etaRedshiftSzek u v - etaRedshiftSzek 0 v))) ≠ 0 :=
    (Real.exp_pos _).ne'
  have he0_ne : (Real.exp (2 * etaRedshiftSzek 0 v)) ≠ 0 := (Real.exp_pos _).ne'
  have he_neg : Real.exp (-2 * etaRedshiftSzek u v) = (Real.exp (2 * etaRedshiftSzek u v))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [he_neg]
  field_simp [hV_ne, he1_ne, he0_ne]
  rw [← Real.exp_add]; congr 1; ring

lemma omegaSpin4_redshiftCollar_zero
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : futureHorizonDomain4 → Type _))
    (hg : redshiftSzekeresVacuumMetric4.toPseudoRiemannianMetric.Compatible D)
    (ht : D.torsion = 0)
    (p : futureHorizonDomain4) :
    omegaSpin4 redshiftSzekeresVacuumMetric4 D
      redshiftSzekeresVacuumCollar4.e₄_aff
      redshiftSzekeresVacuumCollar4.E₁
      redshiftSzekeresVacuumCollar4.E₂ p = 0 := by
  let E := redshiftSzekeresVacuumExpData4
  let H := redshiftSzekeresVacuumCollar4
  let e₂_form : (q : futureHorizonDomain4) → TangentSpace I₄ q →L[ℝ] ℝ :=
    fun q => Real.exp (E.f₂4 (q : Vec4)) • ExpDiagDoubleNullData4.openCoord1Form4 3 q
  have hpair_E₂ : ∀ w : TangentSpace I₄ p,
      redshiftSzekeresVacuumMetric4.form p w (H.E₂ p) = e₂_form p w := by
    intro w
    obtain ⟨_, _, _, hf3⟩ := atlasField_redshiftCollarChart4_eq p
    change matrixPair4 (E.toDiag.field (p : Vec4)) (show Vec4 from w)
      (Real.exp (-E.f₂4 (p : Vec4)) •
        show Vec4 from AtlasChart.field redshiftCollarChart4 (basisVec4 3) p) = _
    rw [hf3]
    unfold DiagDoubleNullData4.field ExpDiagDoubleNullData4.toDiag diagDoubleNullField4
    rw [matrixPair4_diagDoubleNullMat4]
    simp only [e₂_form, PiLp.smul_apply, smul_apply, smul_eq_mul,
      ExpDiagDoubleNullData4.openCoord1Form4_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, mul_zero, add_zero, zero_add, mul_one]
    change Real.exp (2 * E.f₂4 (p : Vec4)) *
        ((show Vec4 from w) 3 * Real.exp (-E.f₂4 (p : Vec4))) =
      Real.exp (E.f₂4 (p : Vec4)) * (show Vec4 from w) 3
    calc Real.exp (2 * E.f₂4 (p : Vec4)) *
          ((show Vec4 from w) 3 * Real.exp (-E.f₂4 (p : Vec4)))
        = (Real.exp (2 * E.f₂4 (p : Vec4)) * Real.exp (-E.f₂4 (p : Vec4))) *
            (show Vec4 from w) 3 := by ring
      _ = Real.exp (E.f₂4 (p : Vec4)) * (show Vec4 from w) 3 := by
            rw [← Real.exp_add]; congr 2; ring
  unfold omegaSpin4 along
  change redshiftSzekeresVacuumMetric4.form p (D H.E₁ p (H.e₄_aff p)) (H.E₂ p) = 0
  rw [hpair_E₂ (D H.E₁ p (H.e₄_aff p))]
  have he₂_E₁_zero : (fun q : futureHorizonDomain4 => e₂_form q (H.E₁ q)) = fun _ => (0 : ℝ) := by
    ext q
    obtain ⟨_, _, hf2, _⟩ := atlasField_redshiftCollarChart4_eq q
    change Real.exp (E.f₂4 (q : Vec4)) *
      (Real.exp (-E.f₁4 (q : Vec4)) •
        show Vec4 from AtlasChart.field redshiftCollarChart4 (basisVec4 2) q) 3 = 0
    rw [hf2]; simp [basisVec4_apply]
  have hcov := E.covDeriv_e₂_eq D hg ht
    contDiffOn_u_affSzek contDiffOn_v_optRedshift
    (fun u hu => by rw [(hasDerivAt_u_affSzek hu).deriv]; have := Real.sqrt_pos.mpr (show 0 < 2 + u by linarith); positivity)
    (fun _v hv => deriv_v_optRedshift_pos hv)
    H.e₄_aff H.E₁ p
    ((H.hE₁_smooth.contMDiffAt (isOpen_univ.mem_nhds (Set.mem_univ p))).mdifferentiableAt (by simp))
  dsimp only at hcov
  unfold covDeriv1FormEval4 at hcov
  change mvfderiv I₄ (fun q => e₂_form q (H.E₁ q)) p (H.e₄_aff p) -
      e₂_form p (D H.E₁ p (H.e₄_aff p)) = _ at hcov
  rw [he₂_E₁_zero] at hcov
  have hmv0 : mvfderiv I₄ (fun _ : futureHorizonDomain4 => (0 : ℝ)) p (H.e₄_aff p) = 0 := by
    have : mvfderiv I₄ (fun _ : futureHorizonDomain4 => (0 : ℝ)) p = 0 :=
      mfderiv_const
    rw [this]; simp
  rw [hmv0, zero_sub] at hcov
  have he₂_e₄ : e₂_form p (H.e₄_aff p) = 0 := by
    change Real.exp (E.f₂4 (p : Vec4)) * (show Vec4 from H.e₄_aff p) 3 = 0
    rw [e4_aff_redshiftCollar_eq p]; simp [basisVec4_apply]
  rw [he₂_e₄] at hcov
  simp only [zero_mul, mul_zero, add_zero, neg_zero] at hcov
  linarith

lemma fLS_redshiftCollar_eq
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : futureHorizonDomain4 → Type _))
    (hg : redshiftSzekeresVacuumMetric4.toPseudoRiemannianMetric.Compatible D)
    (ht : D.torsion = 0)
    {u₀ u_bar : ℝ} (hu₀ : -1 < u₀) (hu_bar : 0 < u_bar) (θ : ℝ × ℝ) :
    redshiftSzekeresVacuumCollar4.fLS D
      (leviCivita_contMDiffOn redshiftSzekeresVacuumMetric4.toPseudoRiemannianMetric D hg ht)
      ht (1 / 2) u₀ u_bar θ = ((-fLSRealRedshift u₀ u_bar : ℝ) : ℂ) := by
  let E := redshiftSzekeresVacuumExpData4
  let H := redshiftSzekeresVacuumCollar4
  let hs := leviCivita_contMDiffOn redshiftSzekeresVacuumMetric4.toPseudoRiemannianMetric D hg ht
  let w := -Real.exp (-u_bar)
  have hw : w ∈ Set.Ioo (-1 : ℝ) 0 := neg_exp_neg_mem_Ioo hu_bar
  let v := v_invRedshift w
  have hv : v ∈ Set.Ioo (-1 : ℝ) 0 := v_invRedshift_mem_Ioo hw
  let z := mkVec4 u₀ (redshiftCoordV (1 / 2) u_bar) θ.1 θ.2
  have hz_w : redshiftCoordV (1 / 2) u_bar = w := redshiftCoordV_half_eq u_bar
  have hz_t : z ∈ redshiftCollarTarget4 := by
    refine ⟨?_, ?_, trivial⟩
    · simpa [z, mkVec4] using hu₀
    · dsimp only [z]; rw [mkVec4_1, hz_w]; exact hw
  let p : futureHorizonDomain4 := H.c_ch.symm z
  have hp_coe : (p : Vec4) = mkVec4 u₀ v θ.1 θ.2 := by
    change (redshiftCollarChart4.symm z : Vec4) = _
    rw [redshiftCollarChart4_symm_coe hz_t]
    have hz_eq : z = mkVec4 u₀ w θ.1 θ.2 := by dsimp only [z]; rw [hz_w]
    rw [hz_eq]
    ext i; fin_cases i <;> simp [redshiftCollarInvVec4, v, mkVec4]
  have hp_mem : (p : Vec4) ∈ (futureHorizonDomain4 : Set Vec4) := p.2
  have hp0 : (p : Vec4) 0 = u₀ := by rw [hp_coe]; simp [mkVec4]
  have hp1 : (p : Vec4) 1 = v := by rw [hp_coe]; simp [mkVec4]
  -- Evaluate alphaTidal4 via loweredRiemann_open_eq_wedge with vp = 1
  let w₀_f : (q : futureHorizonDomain4) → TangentSpace I₄ q →L[ℝ] ℝ :=
    fun q => (-(2 * Real.exp (2 * E.η4 (q : Vec4)) / 1)) • ExpDiagDoubleNullData4.openCoord1Form4 0 q
  let dV_f : (q : futureHorizonDomain4) → TangentSpace I₄ q →L[ℝ] ℝ :=
    fun q => (1 : ℝ) • ExpDiagDoubleNullData4.openCoord1Form4 1 q
  let e₁_f : (q : futureHorizonDomain4) → TangentSpace I₄ q →L[ℝ] ℝ :=
    fun q => Real.exp (E.f₁4 (q : Vec4)) • ExpDiagDoubleNullData4.openCoord1Form4 2 q
  let e₂_f : (q : futureHorizonDomain4) → TangentSpace I₄ q →L[ℝ] ℝ :=
    fun q => Real.exp (E.f₂4 (q : Vec4)) • ExpDiagDoubleNullData4.openCoord1Form4 3 q
  obtain ⟨_, _, hf2_p, hf3_p⟩ := atlasField_redshiftCollarChart4_eq p
  have he4_vec : (show Vec4 from H.e₄_aff p) = Real.exp (-2 * etaRedshiftSzek u₀ v) • basisVec4 1 := by
    rw [e4_aff_redshiftCollar_eq p, hp0, hp1]
  have hE1_vec : (show Vec4 from H.E₁ p) = Real.exp (-E.f₁4 (p : Vec4)) • basisVec4 2 := by
    change Real.exp (-E.f₁4 (p : Vec4)) •
      (show Vec4 from AtlasChart.field redshiftCollarChart4 (basisVec4 2) p) = _
    rw [hf2_p]
  have hE2_vec : (show Vec4 from H.E₂ p) = Real.exp (-E.f₂4 (p : Vec4)) • basisVec4 3 := by
    change Real.exp (-E.f₂4 (p : Vec4)) •
      (show Vec4 from AtlasChart.field redshiftCollarChart4 (basisVec4 3) p) = _
    rw [hf3_p]
  have hcan1 : Real.exp (E.f₁4 (p : Vec4)) * Real.exp (-E.f₁4 (p : Vec4)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcan2 : Real.exp (E.f₂4 (p : Vec4)) * Real.exp (-E.f₂4 (p : Vec4)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hw_e4 : w₀_f p (H.e₄_aff p) = 0 := by
    dsimp only [w₀_f]; simp [ExpDiagDoubleNullData4.openCoord1Form4_apply, he4_vec, basisVec4_apply]
  have hdV_e4 : dV_f p (H.e₄_aff p) = Real.exp (-2 * etaRedshiftSzek u₀ v) := by
    dsimp only [dV_f]; simp [ExpDiagDoubleNullData4.openCoord1Form4_apply, he4_vec, basisVec4_apply]
  have he1_e4 : e₁_f p (H.e₄_aff p) = 0 := by
    dsimp only [e₁_f]; simp [ExpDiagDoubleNullData4.openCoord1Form4_apply, he4_vec, basisVec4_apply]
  have he2_e4 : e₂_f p (H.e₄_aff p) = 0 := by
    dsimp only [e₂_f]; simp [ExpDiagDoubleNullData4.openCoord1Form4_apply, he4_vec, basisVec4_apply]
  have hw_E1 : w₀_f p (H.E₁ p) = 0 := by
    dsimp only [w₀_f]; simp [ExpDiagDoubleNullData4.openCoord1Form4_apply, hE1_vec, basisVec4_apply]
  have hdV_E1 : dV_f p (H.E₁ p) = 0 := by
    dsimp only [dV_f]; simp [ExpDiagDoubleNullData4.openCoord1Form4_apply, hE1_vec, basisVec4_apply]
  have he1_E1 : e₁_f p (H.E₁ p) = 1 := by
    dsimp only [e₁_f]
    simp only [smul_apply, smul_eq_mul, ExpDiagDoubleNullData4.openCoord1Form4_apply,
      hE1_vec, PiLp.smul_apply, basisVec4_apply, Fin.isValue, ↓reduceIte, mul_one]
    exact hcan1
  have he2_E1 : e₂_f p (H.E₁ p) = 0 := by
    dsimp only [e₂_f]; simp [ExpDiagDoubleNullData4.openCoord1Form4_apply, hE1_vec, basisVec4_apply]
  have hw_E2 : w₀_f p (H.E₂ p) = 0 := by
    dsimp only [w₀_f]; simp [ExpDiagDoubleNullData4.openCoord1Form4_apply, hE2_vec, basisVec4_apply]
  have hdV_E2 : dV_f p (H.E₂ p) = 0 := by
    dsimp only [dV_f]; simp [ExpDiagDoubleNullData4.openCoord1Form4_apply, hE2_vec, basisVec4_apply]
  have he1_E2 : e₁_f p (H.E₂ p) = 0 := by
    dsimp only [e₁_f]; simp [ExpDiagDoubleNullData4.openCoord1Form4_apply, hE2_vec, basisVec4_apply]
  have he2_E2 : e₂_f p (H.E₂ p) = 1 := by
    dsimp only [e₂_f]
    simp only [smul_apply, smul_eq_mul, ExpDiagDoubleNullData4.openCoord1Form4_apply,
      hE2_vec, PiLp.smul_apply, basisVec4_apply, Fin.isValue, ↓reduceIte, mul_one]
    exact hcan2
  have halpha_eq : ∀ A B : Fin 2,
      alphaTidal4 redshiftSzekeresVacuumMetric4 D hs ht H.e₄_aff H.E₁ H.E₂ A B p =
        (loweredRiemann E.toDiag.metric.toPseudoRiemannianMetric D hs ht p).eval
          (H.e₄_aff p) (screenField4 H.E₁ H.E₂ A p) (H.e₄_aff p) (screenField4 H.E₁ H.E₂ B p) := by
    intro A B
    rw [loweredRiemann_eval]; rfl
  obtain ⟨_, _, _, _, _, _, h1313, h1212⟩ :=
    redshiftSzekeresVacuum_orthRiemann_identities hp_mem 1 one_ne_zero
  have ha00 : alphaTidal4 redshiftSzekeresVacuumMetric4 D hs ht H.e₄_aff H.E₁ H.E₂ 0 0 p =
      (Real.exp (-2 * etaRedshiftSzek u₀ v)) ^ 2 * E.orthRiemann1212 1 (p : Vec4) := by
    rw [halpha_eq 0 0, screenField4_zero,
      E.loweredRiemann_open_eq_wedge D hg ht p one_ne_zero
        (w₀ := w₀_f) (dV := dV_f) (e₁ := e₁_f) (e₂ := e₂_f) rfl rfl rfl rfl]
    simp [intrinsicWedge2Form4, hw_e4, hdV_e4, he1_e4, he2_e4, hw_E1, hdV_E1, he1_E1, he2_E1]; ring
  have ha11 : alphaTidal4 redshiftSzekeresVacuumMetric4 D hs ht H.e₄_aff H.E₁ H.E₂ 1 1 p =
      (Real.exp (-2 * etaRedshiftSzek u₀ v)) ^ 2 * E.orthRiemann1313 1 (p : Vec4) := by
    rw [halpha_eq 1 1, screenField4_one,
      E.loweredRiemann_open_eq_wedge D hg ht p one_ne_zero
        (w₀ := w₀_f) (dV := dV_f) (e₁ := e₁_f) (e₂ := e₂_f) rfl rfl rfl rfl]
    simp [intrinsicWedge2Form4, hw_e4, hdV_e4, he1_e4, he2_e4, hw_E2, hdV_E2, he1_E2, he2_E2]; ring
  have ha01 : alphaTidal4 redshiftSzekeresVacuumMetric4 D hs ht H.e₄_aff H.E₁ H.E₂ 0 1 p = 0 := by
    rw [halpha_eq 0 1, screenField4_zero, screenField4_one,
      E.loweredRiemann_open_eq_wedge D hg ht p one_ne_zero
        (w₀ := w₀_f) (dV := dV_f) (e₁ := e₁_f) (e₂ := e₂_f) rfl rfl rfl rfl]
    simp [intrinsicWedge2Form4, hw_e4, hdV_e4, he1_e4, he2_e4,
      hw_E1, hdV_E1, he1_E1, he2_E1, hw_E2, hdV_E2, he1_E2, he2_E2]
  have ha10 : alphaTidal4 redshiftSzekeresVacuumMetric4 D hs ht H.e₄_aff H.E₁ H.E₂ 1 0 p = 0 := by
    rw [halpha_eq 1 0, screenField4_one, screenField4_zero,
      E.loweredRiemann_open_eq_wedge D hg ht p one_ne_zero
        (w₀ := w₀_f) (dV := dV_f) (e₁ := e₁_f) (e₂ := e₂_f) rfl rfl rfl rfl]
    simp [intrinsicWedge2Form4, hw_e4, hdV_e4, he1_e4, he2_e4,
      hw_E1, hdV_E1, he1_E1, he2_E1, hw_E2, hdV_E2, he1_E2, he2_E2]
  have hpsi_tf : psiAlphaTf4 redshiftSzekeresVacuumMetric4 D hs ht H.e₄_aff H.E₁ H.E₂ p =
      ((-(Real.exp (-2 * etaRedshiftSzek u₀ v)) ^ 2 * S_tidalRedshift u₀ v : ℝ) : ℂ) := by
    unfold psiAlphaTf4
    rw [ha00, ha11, ha01, ha10, h1212, h1313, hp0, hp1]
    apply Complex.ext
    · simp only [Complex.ofReal_re]
      unfold S_tidalRedshift; ring
    · simp only [Complex.ofReal_im]; ring
  unfold OneSidedCauchyHorizonCollar4.fLS
  change (((H.Ω_ch z) ^ 2 * Real.exp (-4 * (1 / 2) * u_bar) : ℝ) : ℂ) *
      psiAlphaTf4 redshiftSzekeresVacuumMetric4 D hs ht H.e₄_aff H.E₁ H.E₂ p = _
  rw [hpsi_tf, ← Complex.ofReal_mul]
  congr 1
  change (omegaChRedshift z) ^ 2 * Real.exp (-4 * (1 / 2) * u_bar) *
      (-(Real.exp (-2 * etaRedshiftSzek u₀ v)) ^ 2 * S_tidalRedshift u₀ v) =
    -fLSRealRedshift u₀ u_bar
  unfold omegaChRedshift fLSRealRedshift
  dsimp only
  have hz0 : z 0 = u₀ := by simp [z, mkVec4]
  have hz1_eq : z 1 = w := by dsimp only [z]; rw [mkVec4_1, hz_w]
  rw [hz0, hz1_eq, mul_pow, Real.sq_sqrt V_rawRedshift_pos.le]
  change V_rawRedshift * Real.exp (deltaEtaRedshift u₀ v) ^ 2 * Real.exp (-4 * (1 / 2) * u_bar) *
      (-(Real.exp (-2 * etaRedshiftSzek u₀ v)) ^ 2 * S_tidalRedshift u₀ v) =
    -(V_rawRedshift * Real.exp (-2 * deltaEtaRedshift u₀ v) *
      (-w / g0Redshift v) ^ 2 * S_tidalRedshift u₀ v)
  have hg0_eq : g0Redshift v = Real.exp (2 * etaRedshiftSzek 0 v) := by
    unfold g0Redshift; simp [hv.2]
  have hexp_ubar : Real.exp (-4 * (1 / 2) * u_bar) = (-w) ^ 2 := by
    dsimp [w]; rw [neg_neg, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hexp_eta : Real.exp (deltaEtaRedshift u₀ v) ^ 2 *
      (Real.exp (-2 * etaRedshiftSzek u₀ v)) ^ 2 =
      Real.exp (-2 * deltaEtaRedshift u₀ v) / (g0Redshift v) ^ 2 := by
    rw [hg0_eq, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      Nat.cast_ofNat, ← Real.exp_add, ← Real.exp_sub,
      ← etaRedshiftSzek_sub_zero_eq u₀ v]
    congr 1; ring
  rw [hexp_ubar]
  have hg0_ne : g0Redshift v ≠ 0 := (g0Redshift_pos_of_neg hv.2).ne'
  calc V_rawRedshift * Real.exp (deltaEtaRedshift u₀ v) ^ 2 * (-w) ^ 2 *
        (-Real.exp (-2 * etaRedshiftSzek u₀ v) ^ 2 * S_tidalRedshift u₀ v)
      = -V_rawRedshift * (Real.exp (deltaEtaRedshift u₀ v) ^ 2 *
          Real.exp (-2 * etaRedshiftSzek u₀ v) ^ 2) * (-w) ^ 2 * S_tidalRedshift u₀ v := by ring
    _ = -V_rawRedshift * (Real.exp (-2 * deltaEtaRedshift u₀ v) / (g0Redshift v) ^ 2) *
          (-w) ^ 2 * S_tidalRedshift u₀ v := by rw [hexp_eta]
    _ = -(V_rawRedshift * Real.exp (-2 * deltaEtaRedshift u₀ v) *
          (-w / g0Redshift v) ^ 2 * S_tidalRedshift u₀ v) := by
        field_simp [hg0_ne]

private lemma S_tidalRedshift_bounds_and_deriv {u₀ : ℝ} (hu₀ : -1 < u₀) :
    ∃ C_S C_dS : ℝ, 0 < C_S ∧ 0 < C_dS ∧
      ∀ v ∈ Set.Ioo (-1 : ℝ) 0,
        |S_tidalRedshift u₀ v| ≤ C_S * (-v) ^ (-2 : ℝ) ∧
        HasDerivAt (S_tidalRedshift u₀)
          (d3psiRedshiftSzek_vvv u₀ v -
            (3 / (2 * (3 + u₀ - v) ^ 2)) * dpsiRedshiftSzek_v u₀ v -
            (3 / (2 * (3 + u₀ - v))) * d2psiRedshiftSzek_vv u₀ v -
            2 * (dpsiRedshiftSzek_v u₀ v) ^ 3 +
            6 * (3 + u₀ - v) * (dpsiRedshiftSzek_v u₀ v) ^ 2 * d2psiRedshiftSzek_vv u₀ v) v ∧
        |d3psiRedshiftSzek_vvv u₀ v -
            (3 / (2 * (3 + u₀ - v) ^ 2)) * dpsiRedshiftSzek_v u₀ v -
            (3 / (2 * (3 + u₀ - v))) * d2psiRedshiftSzek_vv u₀ v -
            2 * (dpsiRedshiftSzek_v u₀ v) ^ 3 +
            6 * (3 + u₀ - v) * (dpsiRedshiftSzek_v u₀ v) ^ 2 * d2psiRedshiftSzek_vv u₀ v| ≤
          C_dS * (-v) ^ (-3 : ℝ) := by
  have h2u_pos : 0 < 2 + u₀ := by linarith
  let C_dv : ℝ := 2 * aRedshiftSzek * (2 + u₀) ^ (-1 / 2 : ℝ)
  let C_d2 : ℝ := 2 * aRedshiftSzek * (2 + u₀) ^ (-1 / 2 : ℝ)
  let C_d3 : ℝ := 3 * aRedshiftSzek * (2 + u₀) ^ (-1 / 2 : ℝ)
  let U_hi : ℝ := 4 + |u₀|
  have hC_dv_pos : 0 < C_dv := by
    dsimp [C_dv]; unfold aRedshiftSzek; positivity [Real.rpow_pos_of_pos h2u_pos (-1 / 2 : ℝ)]
  have hU_hi_pos : 0 < U_hi := by dsimp [U_hi]; positivity
  let C_S : ℝ := C_d2 + C_dv + 2 * U_hi * C_dv ^ 3
  let C_dS : ℝ := C_d3 + C_dv + C_d2 + 2 * C_dv ^ 3 + 6 * U_hi * C_dv ^ 2 * C_d2
  have hC_S_pos : 0 < C_S := by dsimp [C_S, C_d2]; positivity
  have hC_dS_pos : 0 < C_dS := by
    dsimp [C_dS, C_d3, C_d2]
    have : 0 < aRedshiftSzek := by unfold aRedshiftSzek; norm_num
    positivity [Real.rpow_pos_of_pos h2u_pos (-1 / 2 : ℝ)]
  refine ⟨C_S, C_dS, hC_S_pos, hC_dS_pos, ?_⟩
  intro v hv
  have hr_pos : 0 < -v := by linarith [hv.2]
  have hr_lt1 : -v < 1 := by linarith [hv.1]
  have hv_epd : v ∈ Set.Ioo (-3 / 2 : ℝ) 0 := ⟨by linarith [hv.1], hv.2⟩
  have hU_gt2 : 2 < 3 + u₀ - v := by linarith [hu₀, hv.2]
  have hU_le : 3 + u₀ - v ≤ U_hi := by
    dsimp [U_hi]; linarith [le_abs_self u₀, hv.1]
  have hdv_b := dpsiRedshiftSzek_v_bounds hu₀ hv
  have hd2_b := d2psiRedshiftSzek_vv_bounds hu₀ hv
  have hd3_b := d3psiRedshiftSzek_vvv_bounds hu₀ hv
  have hdv_nn : 0 ≤ dpsiRedshiftSzek_v u₀ v :=
    le_trans (mul_nonneg
      (mul_nonneg (by unfold aRedshiftSzek; norm_num) (Real.rpow_nonneg h2u_pos.le _))
      (Real.rpow_nonneg hr_pos.le _)) hdv_b.1
  have hrp_mono : ∀ a b : ℝ, b ≤ a → (-v) ^ a ≤ (-v) ^ b :=
    fun a b hba => Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt1.le hba
  have hcub_rp : ((-v) ^ (-2 / 3 : ℝ)) ^ 3 = (-v) ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast ((-v) ^ (-2 / 3 : ℝ)) 3, ← Real.rpow_mul hr_pos.le]; norm_num
  have hsq_rp : ((-v) ^ (-2 / 3 : ℝ)) ^ 2 = (-v) ^ (-4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast ((-v) ^ (-2 / 3 : ℝ)) 2, ← Real.rpow_mul hr_pos.le]; norm_num
  have hprod_rp : (-v) ^ (-4 / 3 : ℝ) * (-v) ^ (-5 / 3 : ℝ) = (-v) ^ (-3 : ℝ) := by
    rw [← Real.rpow_add hr_pos]; norm_num
  -- 1. |S_tidal| ≤ C_S * (-v)^(-2)
  have hS_le : |S_tidalRedshift u₀ v| ≤ C_S * (-v) ^ (-2 : ℝ) := by
    unfold S_tidalRedshift
    have htri : ∀ x y w : ℝ, |x - y + w| ≤ |x| + |y| + |w| := fun x y w => by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (by rw [abs_neg])) le_rfl)
    refine (htri _ _ _).trans ?_
    have t1 : |d2psiRedshiftSzek_vv u₀ v| ≤ C_d2 * (-v) ^ (-2 : ℝ) := by
      rw [abs_of_pos hd2_b.1]
      exact hd2_b.2.trans (mul_le_mul_of_nonneg_left (hrp_mono _ _ (by norm_num)) hC_dv_pos.le)
    have t2 : |(3 / (2 * (3 + u₀ - v))) * dpsiRedshiftSzek_v u₀ v| ≤ C_dv * (-v) ^ (-2 : ℝ) := by
      rw [abs_mul, abs_of_pos (by positivity), abs_of_nonneg hdv_nn]
      have hc1 : 3 / (2 * (3 + u₀ - v)) ≤ 1 :=
        div_le_one_of_le₀ (by linarith) (by positivity)
      calc (3 / (2 * (3 + u₀ - v))) * dpsiRedshiftSzek_v u₀ v
          ≤ 1 * (C_dv * (-v) ^ (-2 / 3 : ℝ)) :=
            mul_le_mul hc1 hdv_b.2 hdv_nn zero_le_one
        _ ≤ C_dv * (-v) ^ (-2 : ℝ) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left (hrp_mono _ _ (by norm_num)) hC_dv_pos.le
    have t3 : |2 * (3 + u₀ - v) * (dpsiRedshiftSzek_v u₀ v) ^ 3| ≤
        (2 * U_hi * C_dv ^ 3) * (-v) ^ (-2 : ℝ) := by
      have hU_pos' : 0 < 3 + u₀ - v := by linarith
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hU_pos', abs_pow, abs_of_nonneg hdv_nn]
      have hp3 : (dpsiRedshiftSzek_v u₀ v) ^ 3 ≤ C_dv ^ 3 * (-v) ^ (-2 : ℝ) := by
        have h1 := pow_le_pow_left₀ hdv_nn hdv_b.2 3
        rwa [mul_pow, hcub_rp] at h1
      calc 2 * (3 + u₀ - v) * (dpsiRedshiftSzek_v u₀ v) ^ 3
          ≤ (2 * U_hi) * (C_dv ^ 3 * (-v) ^ (-2 : ℝ)) :=
            mul_le_mul (by linarith) hp3 (pow_nonneg hdv_nn 3) (by positivity)
        _ = (2 * U_hi * C_dv ^ 3) * (-v) ^ (-2 : ℝ) := by ring
    dsimp [C_S]; linarith
  -- 2. HasDerivAt of S_tidalRedshift u₀
  have hd_S : HasDerivAt (S_tidalRedshift u₀)
      (d3psiRedshiftSzek_vvv u₀ v -
        (3 / (2 * (3 + u₀ - v) ^ 2)) * dpsiRedshiftSzek_v u₀ v -
        (3 / (2 * (3 + u₀ - v))) * d2psiRedshiftSzek_vv u₀ v -
        2 * (dpsiRedshiftSzek_v u₀ v) ^ 3 +
        6 * (3 + u₀ - v) * (dpsiRedshiftSzek_v u₀ v) ^ 2 * d2psiRedshiftSzek_vv u₀ v) v := by
    unfold S_tidalRedshift
    have hd_U : HasDerivAt (fun s => 3 + u₀ - s) (-1) v :=
      ((hasDerivAt_const v (3 + u₀)).sub (hasDerivAt_id v)).congr_deriv (by ring)
    have hd_coef : HasDerivAt (fun s => 3 / (2 * (3 + u₀ - s)))
        (3 / (2 * (3 + u₀ - v) ^ 2)) v := by
      have hden := hd_U.const_mul 2
      have hinv := (hden.inv (by positivity)).const_mul 3
      change HasDerivAt (fun s => 3 * (2 * (3 + u₀ - s))⁻¹) _ v at hinv
      simpa only [div_eq_mul_inv] using hinv.congr_deriv
        (by field_simp [(show (3 + u₀ - v : ℝ) ≠ 0 by linarith)])
    have hd1 := hasDerivAt_d2psiRedshiftSzek_vvv hu₀ hv_epd
    have hd2 := hd_coef.mul (hasDerivAt_dpsiRedshiftSzek_vv hu₀ hv_epd)
    have hd_pow3 : HasDerivAt (fun s => (dpsiRedshiftSzek_v u₀ s) ^ 3)
        (3 * (dpsiRedshiftSzek_v u₀ v) ^ 2 * d2psiRedshiftSzek_vv u₀ v) v := by
      have hp := (hasDerivAt_dpsiRedshiftSzek_vv hu₀ hv_epd).pow 3
      exact hp.congr_deriv (by push_cast; ring)
    have hd3 := (hd_U.const_mul 2).mul hd_pow3
    exact ((hd1.sub hd2).add hd3).congr_deriv (by ring)
  -- 3. |deriv S_tidal| ≤ C_dS * (-v)^(-3)
  have hdS_le : |d3psiRedshiftSzek_vvv u₀ v -
      (3 / (2 * (3 + u₀ - v) ^ 2)) * dpsiRedshiftSzek_v u₀ v -
      (3 / (2 * (3 + u₀ - v))) * d2psiRedshiftSzek_vv u₀ v -
      2 * (dpsiRedshiftSzek_v u₀ v) ^ 3 +
      6 * (3 + u₀ - v) * (dpsiRedshiftSzek_v u₀ v) ^ 2 * d2psiRedshiftSzek_vv u₀ v| ≤
      C_dS * (-v) ^ (-3 : ℝ) := by
    have htri5 : ∀ a1 a2 a3 a4 a5 : ℝ,
        |a1 - a2 - a3 - a4 + a5| ≤ |a1| + |a2| + |a3| + |a4| + |a5| := fun a1 a2 a3 a4 a5 => by
      have h12 : |a1 - a2| ≤ |a1| + |a2| := by
        rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg])
      have h123 : |a1 - a2 - a3| ≤ |a1| + |a2| + |a3| := by
        rw [sub_eq_add_neg (a1 - a2) a3]
        exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
      have h1234 : |a1 - a2 - a3 - a4| ≤ |a1| + |a2| + |a3| + |a4| := by
        rw [sub_eq_add_neg (a1 - a2 - a3) a4]
        exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
      exact (abs_add_le _ _).trans (by linarith)
    refine (htri5 _ _ _ _ _).trans ?_
    have s1 : |d3psiRedshiftSzek_vvv u₀ v| ≤ C_d3 * (-v) ^ (-3 : ℝ) := by
      rw [abs_of_pos hd3_b.1]
      have hc3_nn : 0 ≤ C_d3 := by
        dsimp [C_d3]; unfold aRedshiftSzek; positivity [Real.rpow_nonneg h2u_pos.le (-1 / 2 : ℝ)]
      exact hd3_b.2.trans (mul_le_mul_of_nonneg_left (hrp_mono _ _ (by norm_num)) hc3_nn)
    have s2 : |(3 / (2 * (3 + u₀ - v) ^ 2)) * dpsiRedshiftSzek_v u₀ v| ≤
        C_dv * (-v) ^ (-3 : ℝ) := by
      rw [abs_mul, abs_of_pos (by positivity), abs_of_nonneg hdv_nn]
      have hc1 : 3 / (2 * (3 + u₀ - v) ^ 2) ≤ 1 :=
        div_le_one_of_le₀ (by nlinarith) (by positivity)
      calc (3 / (2 * (3 + u₀ - v) ^ 2)) * dpsiRedshiftSzek_v u₀ v
          ≤ 1 * (C_dv * (-v) ^ (-2 / 3 : ℝ)) := mul_le_mul hc1 hdv_b.2 hdv_nn zero_le_one
        _ ≤ C_dv * (-v) ^ (-3 : ℝ) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left (hrp_mono _ _ (by norm_num)) hC_dv_pos.le
    have s3 : |(3 / (2 * (3 + u₀ - v))) * d2psiRedshiftSzek_vv u₀ v| ≤
        C_d2 * (-v) ^ (-3 : ℝ) := by
      rw [abs_mul, abs_of_pos (by positivity), abs_of_pos hd2_b.1]
      have hc1 : 3 / (2 * (3 + u₀ - v)) ≤ 1 :=
        div_le_one_of_le₀ (by linarith) (by positivity)
      calc (3 / (2 * (3 + u₀ - v))) * d2psiRedshiftSzek_vv u₀ v
          ≤ 1 * (C_d2 * (-v) ^ (-5 / 3 : ℝ)) := mul_le_mul hc1 hd2_b.2 hd2_b.1.le zero_le_one
        _ ≤ C_d2 * (-v) ^ (-3 : ℝ) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left (hrp_mono _ _ (by norm_num)) hC_dv_pos.le
    have s4 : |2 * (dpsiRedshiftSzek_v u₀ v) ^ 3| ≤ 2 * C_dv ^ 3 * (-v) ^ (-3 : ℝ) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_of_nonneg hdv_nn]
      have hp3 := pow_le_pow_left₀ hdv_nn hdv_b.2 3
      rw [mul_pow, hcub_rp] at hp3
      calc 2 * (dpsiRedshiftSzek_v u₀ v) ^ 3
          ≤ 2 * (C_dv ^ 3 * (-v) ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left hp3 (by norm_num)
        _ = (2 * C_dv ^ 3) * (-v) ^ (-2 : ℝ) := by ring
        _ ≤ (2 * C_dv ^ 3) * (-v) ^ (-3 : ℝ) :=
            mul_le_mul_of_nonneg_left (hrp_mono _ _ (by norm_num)) (by positivity)
    have s5 : |6 * (3 + u₀ - v) * (dpsiRedshiftSzek_v u₀ v) ^ 2 * d2psiRedshiftSzek_vv u₀ v| ≤
        (6 * U_hi * C_dv ^ 2 * C_d2) * (-v) ^ (-3 : ℝ) := by
      have hU_pos' : 0 < 3 + u₀ - v := by linarith
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
        abs_of_pos hU_pos', abs_pow, abs_of_nonneg hdv_nn, abs_of_pos hd2_b.1]
      have hp2 := pow_le_pow_left₀ hdv_nn hdv_b.2 2
      rw [mul_pow, hsq_rp] at hp2
      calc 6 * (3 + u₀ - v) * (dpsiRedshiftSzek_v u₀ v) ^ 2 * d2psiRedshiftSzek_vv u₀ v
          ≤ (6 * U_hi) * (C_dv ^ 2 * (-v) ^ (-4 / 3 : ℝ)) * (C_d2 * (-v) ^ (-5 / 3 : ℝ)) := by
            refine mul_le_mul ?_ hd2_b.2 hd2_b.1.le (by positivity)
            exact mul_le_mul (by linarith) hp2 (sq_nonneg _) (by positivity)
        _ = (6 * U_hi * C_dv ^ 2 * C_d2) * ((-v) ^ (-4 / 3 : ℝ) * (-v) ^ (-5 / 3 : ℝ)) := by ring
        _ = (6 * U_hi * C_dv ^ 2 * C_d2) * (-v) ^ (-3 : ℝ) := by rw [hprod_rp]
    dsimp [C_dS]; linarith
  exact ⟨hS_le, hd_S, hdS_le⟩
set_option maxHeartbeats 400000 in
lemma fLSRealRedshift_c1_bounds {u₀ : ℝ} (hu₀ : -1 < u₀) :
    ∃ C_f C_df : ℝ,
      (∀ u_bar ≥ (1 : ℝ), |fLSRealRedshift u₀ u_bar| ≤ C_f) ∧
      (∀ u_bar ≥ (1 : ℝ), |deriv (fLSRealRedshift u₀) u_bar| ≤ C_df) := by
  have hEη_cont : ContinuousOn (fun v : ℝ => Real.exp (-2 * deltaEtaRedshift u₀ v))
      (Set.Icc (-1) 0) :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul
        (continuousOn_deltaEtaRedshift.comp (continuousOn_const.prodMk continuousOn_id)
          (fun _v hv => ⟨hu₀, hv⟩)))
  obtain ⟨v_emax, _, hv_emax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, by norm_num, le_rfl⟩ hEη_cont
  let M_exp : ℝ := Real.exp (-2 * deltaEtaRedshift u₀ v_emax)
  have hM_exp_pos : 0 < M_exp := Real.exp_pos _
  obtain ⟨C_S, C_dS, hC_S_pos, hC_dS_pos, hS_bounds⟩ := S_tidalRedshift_bounds_and_deriv hu₀
  let K_lap : ℝ := 1 / (cLoRedshift * V_rawRedshift)
  have hK_lap_pos : 0 < K_lap :=
    one_div_pos.mpr (mul_pos cLoRedshift_pos V_rawRedshift_pos)
  let C_f : ℝ := V_rawRedshift * M_exp * K_lap ^ 2 * C_S
  let C_df : ℝ :=
    V_rawRedshift * M_exp *
      (4 * V_rawRedshift * K_lap ^ 3 * C_S +
        2 * K_lap ^ 2 * (1 + (1 + cHiRedshift) * V_rawRedshift * K_lap) * C_S +
        V_rawRedshift * K_lap ^ 3 * C_dS)
  refine ⟨C_f, C_df, fun u_bar hu_bar => ?_, fun u_bar hu_bar => ?_⟩
  · -- Upper bound |fLSReal| ≤ C_f
    let w := -Real.exp (-u_bar)
    have hw : w ∈ Set.Ioo (-1 : ℝ) 0 := neg_exp_neg_mem_Ioo (by linarith)
    let v := v_invRedshift w
    have hv : v ∈ Set.Ioo (-1 : ℝ) 0 := v_invRedshift_mem_Ioo hw
    have hr_pos : 0 < -v := by linarith [hv.2]
    have hr_lt1 : -v < 1 := by linarith [hv.1]
    have hsand := (v_optRedshift_laplace_sandwich ⟨hv.1.le, hv.2.le⟩).1
    rw [show v_optRedshift v = w from v_optRedshift_v_invRedshift ⟨hw.1.le, hw.2.le⟩] at hsand
    have hg_pos : 0 < g0Redshift v := g0Redshift_pos_of_neg hv.2
    have hQw_le : (-w) / g0Redshift v ≤ K_lap * (-v) ^ (4 / 3 : ℝ) := by
      dsimp [K_lap]
      rw [div_le_iff₀ hg_pos]
      have hden_pos : 0 < cLoRedshift * V_rawRedshift :=
        mul_pos cLoRedshift_pos V_rawRedshift_pos
      rw [one_div_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hden_pos]
      linarith
    have hQw_nn : 0 ≤ (-w) / g0Redshift v := div_nonneg (by linarith [hw.2]) hg_pos.le
    have hQw_sq : ((-w) / g0Redshift v) ^ 2 ≤ K_lap ^ 2 * (-v) ^ (8 / 3 : ℝ) := by
      have h1 := pow_le_pow_left₀ hQw_nn hQw_le 2
      have hsq : ((-v) ^ (4 / 3 : ℝ)) ^ 2 = (-v) ^ (8 / 3 : ℝ) := by
        rw [← Real.rpow_natCast ((-v) ^ (4 / 3 : ℝ)) 2, ← Real.rpow_mul hr_pos.le]; norm_num
      rwa [mul_pow, hsq] at h1
    have hE_le : Real.exp (-2 * deltaEtaRedshift u₀ v) ≤ M_exp :=
      hv_emax ⟨hv.1.le, hv.2.le⟩
    have hS_le := (hS_bounds v hv).1
    have hrp_23_le1 : (-v) ^ (8 / 3 : ℝ) * (-v) ^ (-2 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add hr_pos]
      have : (8 / 3 : ℝ) + -2 = 2 / 3 := by norm_num
      rw [this]
      simpa using Real.rpow_le_rpow hr_pos.le hr_lt1.le (by norm_num : (0 : ℝ) ≤ 2 / 3)
    unfold fLSRealRedshift
    dsimp only
    change |V_rawRedshift * Real.exp (-2 * deltaEtaRedshift u₀ v) *
        ((-w) / g0Redshift v) ^ 2 * S_tidalRedshift u₀ v| ≤ C_f
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos V_rawRedshift_pos,
      abs_of_pos (Real.exp_pos _), abs_sq]
    calc V_rawRedshift * Real.exp (-2 * deltaEtaRedshift u₀ v) *
          ((-w) / g0Redshift v) ^ 2 * |S_tidalRedshift u₀ v|
        ≤ V_rawRedshift * M_exp * (K_lap ^ 2 * (-v) ^ (8 / 3 : ℝ)) *
            (C_S * (-v) ^ (-2 : ℝ)) := by
          refine mul_le_mul ?_ hS_le (abs_nonneg _) (by positivity [V_rawRedshift_pos])
          refine mul_le_mul ?_ hQw_sq (sq_nonneg _) (by positivity [V_rawRedshift_pos])
          exact mul_le_mul_of_nonneg_left hE_le V_rawRedshift_pos.le
      _ = C_f * ((-v) ^ (8 / 3 : ℝ) * (-v) ^ (-2 : ℝ)) := by dsimp [C_f]; ring
      _ ≤ C_f * 1 := mul_le_mul_of_nonneg_left hrp_23_le1 (by dsimp [C_f]; positivity [V_rawRedshift_pos])
      _ = C_f := mul_one _
  · -- Derivative bound |deriv (fLSReal u₀) u_bar| ≤ C_df
    let w_fn : ℝ → ℝ := fun s => -Real.exp (-s)
    let v_fn : ℝ → ℝ := fun s => v_invRedshift (w_fn s)
    let w := w_fn u_bar
    let v := v_fn u_bar
    have hw : w ∈ Set.Ioo (-1 : ℝ) 0 := neg_exp_neg_mem_Ioo (by linarith)
    have hv : v ∈ Set.Ioo (-1 : ℝ) 0 := v_invRedshift_mem_Ioo hw
    have hr_pos : 0 < -v := by linarith [hv.2]
    have hr_lt1 : -v < 1 := by linarith [hv.1]
    have hg_pos : 0 < g0Redshift v := g0Redshift_pos_of_neg hv.2
    have hsand := (v_optRedshift_laplace_sandwich ⟨hv.1.le, hv.2.le⟩).1
    rw [show v_optRedshift v = w from v_optRedshift_v_invRedshift ⟨hw.1.le, hw.2.le⟩] at hsand
    have hQw_nn : 0 ≤ (-w) / g0Redshift v := div_nonneg (by linarith [hw.2]) hg_pos.le
    have hQw_le : (-w) / g0Redshift v ≤ K_lap * (-v) ^ (4 / 3 : ℝ) := by
      dsimp [K_lap]
      rw [div_le_iff₀ hg_pos]
      have hden_pos : 0 < cLoRedshift * V_rawRedshift :=
        mul_pos cLoRedshift_pos V_rawRedshift_pos
      rw [one_div_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hden_pos]
      linarith
    -- Chain-rule derivatives wrt u_bar
    have hd_w : HasDerivAt w_fn (-w) u_bar := by
      dsimp [w_fn, w]
      exact ((hasDerivAt_neg u_bar).exp.neg).congr_deriv (by ring)
    have hvinv_d : DifferentiableAt ℝ v_invRedshift w :=
      (contDiffOn_v_invRedshift.contDiffAt (isOpen_Ioo.mem_nhds hw)).differentiableAt (by simp)
    have hd_v : HasDerivAt v_fn (V_rawRedshift * ((-w) / g0Redshift v)) u_bar := by
      have hc := hvinv_d.hasDerivAt.comp u_bar hd_w
      change HasDerivAt v_fn (deriv v_invRedshift w * (-w)) u_bar at hc
      refine hc.congr_deriv ?_
      rw [deriv_v_invRedshift hw]; dsimp [v]; ring
    -- Factor 1: E_η(v_fn s) = exp(-2 deltaEtaRedshift u₀ (v_fn s))
    let Eη_fn : ℝ → ℝ := fun s => Real.exp (-2 * deltaEtaRedshift u₀ (v_fn s))
    have hd_Eη : HasDerivAt Eη_fn
        (Eη_fn u_bar * (-2 * deriv (deltaEtaRedshift u₀) v *
          (V_rawRedshift * ((-w) / g0Redshift v)))) u_bar := by
      have hd_del := (hasDerivAt_deltaEtaRedshift_v hu₀ hv).differentiableAt.hasDerivAt
      have hc := ((hd_del.comp u_bar hd_v).const_mul (-2)).exp
      change HasDerivAt Eη_fn _ u_bar at hc
      exact hc.congr_deriv (by dsimp [Eη_fn, v]; ring)
    -- Factor 2: Q_sq(s) = (-w_fn s / g0Redshift (v_fn s)) ^ 2
    let Qw_fn : ℝ → ℝ := fun s => (-w_fn s) / g0Redshift (v_fn s)
    have hd_g0_v : HasDerivAt g0Redshift
        (g0Redshift v * (2 * (1 / (4 * (3 - v)) + Q_redshift 0 v))) v := by
      have hd_e := ((hasDerivAt_etaRedshiftSzek_v (by norm_num : (-1 : ℝ) < 0)
        ⟨by linarith [hv.1], hv.2⟩).const_mul 2).exp
      have hev_g0 : g0Redshift =ᶠ[𝓝 v] fun x => Real.exp (2 * etaRedshiftSzek 0 x) := by
        filter_upwards [isOpen_Iio.mem_nhds hv.2] with x hx
        have hx' : x < 0 := hx; simp [g0Redshift, hx']
      have hg_eq : Real.exp (2 * etaRedshiftSzek 0 v) = g0Redshift v := by
        simp [g0Redshift, hv.2]
      rw [hg_eq] at hd_e
      have h3v : 3 + (0 : ℝ) - v = 3 - v := by ring
      rw [h3v] at hd_e
      exact hd_e.congr_of_eventuallyEq hev_g0
    have hd_Qw : HasDerivAt Qw_fn
        (-Qw_fn u_bar * (1 + 2 * (1 / (4 * (3 - v)) + Q_redshift 0 v) *
          (V_rawRedshift * ((-w) / g0Redshift v)))) u_bar := by
      have hd_num : HasDerivAt (fun s => -w_fn s) w u_bar :=
        hd_w.neg.congr_deriv (by ring)
      have hd_den := hd_g0_v.comp u_bar hd_v
      have hg_ne' : g0Redshift (v_fn u_bar) ≠ 0 := hg_pos.ne'
      have hq := hd_num.div hd_den hg_ne'
      change HasDerivAt Qw_fn _ u_bar at hq
      refine hq.congr_deriv ?_
      dsimp [Qw_fn, w, v]
      field_simp [hg_ne']; ring
    have hd_Qw_sq : HasDerivAt (fun s => (Qw_fn s) ^ 2)
        (2 * Qw_fn u_bar * (-Qw_fn u_bar * (1 + 2 * (1 / (4 * (3 - v)) + Q_redshift 0 v) *
          (V_rawRedshift * ((-w) / g0Redshift v))))) u_bar := by
      have hp := hd_Qw.pow 2
      exact hp.congr_deriv (by push_cast; ring)
    -- Factor 3: S_tidalRedshift u₀ (v_fn s)
    obtain ⟨hS_le, hd_S_v, hdS_le⟩ := hS_bounds v hv
    let dS_val := d3psiRedshiftSzek_vvv u₀ v -
      (3 / (2 * (3 + u₀ - v) ^ 2)) * dpsiRedshiftSzek_v u₀ v -
      (3 / (2 * (3 + u₀ - v))) * d2psiRedshiftSzek_vv u₀ v -
      2 * (dpsiRedshiftSzek_v u₀ v) ^ 3 +
      6 * (3 + u₀ - v) * (dpsiRedshiftSzek_v u₀ v) ^ 2 * d2psiRedshiftSzek_vv u₀ v
    have hd_S_u : HasDerivAt (fun s => S_tidalRedshift u₀ (v_fn s))
        (dS_val * (V_rawRedshift * ((-w) / g0Redshift v))) u_bar := by
      have hd_S_v' : HasDerivAt (S_tidalRedshift u₀) dS_val v := hd_S_v
      exact hd_S_v'.comp u_bar hd_v
    -- Combine product derivative of fLSRealRedshift u₀
    have hd_fLS : HasDerivAt (fLSRealRedshift u₀)
        (V_rawRedshift *
          ((Eη_fn u_bar * (-2 * deriv (deltaEtaRedshift u₀) v *
              (V_rawRedshift * ((-w) / g0Redshift v)))) *
              (Qw_fn u_bar) ^ 2 * S_tidalRedshift u₀ v +
            Eη_fn u_bar *
              (2 * Qw_fn u_bar * (-Qw_fn u_bar * (1 + 2 * (1 / (4 * (3 - v)) + Q_redshift 0 v) *
                (V_rawRedshift * ((-w) / g0Redshift v))))) *
              S_tidalRedshift u₀ v +
            Eη_fn u_bar * (Qw_fn u_bar) ^ 2 *
              (dS_val * (V_rawRedshift * ((-w) / g0Redshift v))))) u_bar := by
      have hp12 := hd_Eη.mul hd_Qw_sq
      have hp123 := (hp12.mul hd_S_u).const_mul V_rawRedshift
      have hfn_eq : fLSRealRedshift u₀ =ᶠ[𝓝 u_bar]
          fun y => V_rawRedshift *
            ((Eη_fn * fun s => (Qw_fn s) ^ 2) * fun s => S_tidalRedshift u₀ (v_fn s)) y :=
        Filter.Eventually.of_forall fun y => by
          unfold fLSRealRedshift
          dsimp only [Eη_fn, Qw_fn, v_fn, w_fn, Pi.mul_apply]
          ring
      exact (hp123.congr_of_eventuallyEq hfn_eq).congr_deriv
        (by dsimp only [Pi.mul_apply, v]; ring)
    rw [hd_fLS.deriv]
    have hE_le : Eη_fn u_bar ≤ M_exp := hv_emax ⟨hv.1.le, hv.2.le⟩
    have hE_pos : 0 < Eη_fn u_bar := Real.exp_pos _
    have hQw3_le : (Qw_fn u_bar) ^ 3 ≤ K_lap ^ 3 * (-v) ^ (4 : ℝ) := by
      have h1 := pow_le_pow_left₀ hQw_nn hQw_le 3
      have hrp3 : ((-v) ^ (4 / 3 : ℝ)) ^ 3 = (-v) ^ (4 : ℝ) := by
        rw [← Real.rpow_natCast ((-v) ^ (4 / 3 : ℝ)) 3, ← Real.rpow_mul hr_pos.le]; norm_num
      rwa [mul_pow, hrp3] at h1
    have hQw2_le : (Qw_fn u_bar) ^ 2 ≤ K_lap ^ 2 * (-v) ^ (8 / 3 : ℝ) := by
      have h1 := pow_le_pow_left₀ hQw_nn hQw_le 2
      have hrp2 : ((-v) ^ (4 / 3 : ℝ)) ^ 2 = (-v) ^ (8 / 3 : ℝ) := by
        rw [← Real.rpow_natCast ((-v) ^ (4 / 3 : ℝ)) 2, ← Real.rpow_mul hr_pos.le]; norm_num
      rwa [mul_pow, hrp2] at h1
    -- Term 1 bound
    have hb1 : |(Eη_fn u_bar * (-2 * deriv (deltaEtaRedshift u₀) v *
          (V_rawRedshift * ((-w) / g0Redshift v)))) *
          (Qw_fn u_bar) ^ 2 * S_tidalRedshift u₀ v| ≤
        M_exp * (4 * V_rawRedshift * K_lap ^ 3 * C_S) := by
      have hdel_le := abs_deriv_deltaEtaRedshift_v_le hu₀ hv
      have halg : (Eη_fn u_bar * (-2 * deriv (deltaEtaRedshift u₀) v *
            (V_rawRedshift * ((-w) / g0Redshift v)))) *
            (Qw_fn u_bar) ^ 2 * S_tidalRedshift u₀ v =
          -(2 * V_rawRedshift * Eη_fn u_bar * deriv (deltaEtaRedshift u₀) v *
            (Qw_fn u_bar) ^ 3 * S_tidalRedshift u₀ v) := by
        dsimp [Qw_fn, w, v]; ring
      rw [halg, abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos V_rawRedshift_pos,
        abs_of_pos hE_pos, abs_pow, abs_of_nonneg hQw_nn]
      have hrp_le1 : (-v) ^ (-2 / 3 : ℝ) * (-v) ^ (4 : ℝ) * (-v) ^ (-2 : ℝ) ≤ 1 := by
        rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
        have : (-2 / 3 : ℝ) + 4 + -2 = 4 / 3 := by norm_num
        rw [this]
        simpa using Real.rpow_le_rpow hr_pos.le hr_lt1.le (by norm_num : (0 : ℝ) ≤ 4 / 3)
      calc 2 * V_rawRedshift * Eη_fn u_bar * |deriv (deltaEtaRedshift u₀) v| *
            (Qw_fn u_bar) ^ 3 * |S_tidalRedshift u₀ v|
          ≤ 2 * V_rawRedshift * M_exp * (2 * (-v) ^ (-2 / 3 : ℝ)) *
              (K_lap ^ 3 * (-v) ^ (4 : ℝ)) * (C_S * (-v) ^ (-2 : ℝ)) := by
            refine mul_le_mul ?_ hS_le (abs_nonneg _) (by positivity [V_rawRedshift_pos])
            refine mul_le_mul ?_ hQw3_le (pow_nonneg hQw_nn 3) (by positivity [V_rawRedshift_pos])
            refine mul_le_mul ?_ hdel_le (abs_nonneg _) (by positivity [V_rawRedshift_pos])
            exact mul_le_mul_of_nonneg_left hE_le (by positivity [V_rawRedshift_pos])
        _ = (M_exp * (4 * V_rawRedshift * K_lap ^ 3 * C_S)) *
              ((-v) ^ (-2 / 3 : ℝ) * (-v) ^ (4 : ℝ) * (-v) ^ (-2 : ℝ)) := by ring
        _ ≤ (M_exp * (4 * V_rawRedshift * K_lap ^ 3 * C_S)) * 1 :=
            mul_le_mul_of_nonneg_left hrp_le1 (by positivity [V_rawRedshift_pos])
        _ = M_exp * (4 * V_rawRedshift * K_lap ^ 3 * C_S) := mul_one _
    -- Term 2 bound
    have hb2 : |Eη_fn u_bar *
          (2 * Qw_fn u_bar * (-Qw_fn u_bar * (1 + 2 * (1 / (4 * (3 - v)) + Q_redshift 0 v) *
            (V_rawRedshift * ((-w) / g0Redshift v))))) *
          S_tidalRedshift u₀ v| ≤
        M_exp * (2 * K_lap ^ 2 * (1 + (1 + cHiRedshift) * V_rawRedshift * K_lap) * C_S) := by
      have h2η0_le : |2 * (1 / (4 * (3 - v)) + Q_redshift 0 v)| ≤
          (1 + cHiRedshift) * (-v) ^ (-4 / 3 : ℝ) := by
        rw [mul_add]
        refine (abs_add_le _ _).trans ?_
        have hrp_ge1 : 1 ≤ (-v) ^ (-4 / 3 : ℝ) := by
          simpa using rpow_anti_of_nonpos hr_pos hr_lt1.le (by norm_num : (-4 / 3 : ℝ) ≤ 0)
        have h1 : |2 * (1 / (4 * (3 - v)))| ≤ (-v) ^ (-4 / 3 : ℝ) := by
          have h3v_pos : 0 < 2 * (1 / (4 * (3 - v))) := by
            have : 0 < 3 - v := by linarith [hv.2]
            positivity
          rw [abs_of_pos h3v_pos]
          have : 2 * (1 / (4 * (3 - v))) ≤ 1 := by
            rw [mul_one_div]
            exact div_le_one_of_le₀ (by linarith [hv.2]) (by linarith [hv.2])
          exact this.trans hrp_ge1
        have h2 : |2 * Q_redshift 0 v| ≤ cHiRedshift * (-v) ^ (-4 / 3 : ℝ) := by
          unfold Q_redshift
          have hsq := (two_mul_three_sub_dpsiRedshiftSzek_v_sq_bounds hv).2
          have heq : 2 * (-(3 + 0 - v) * (dpsiRedshiftSzek_v 0 v) ^ 2) =
              -(2 * (3 - v) * (dpsiRedshiftSzek_v 0 v) ^ 2) := by ring
          have h3v_nn : 0 ≤ 2 * (3 - v) * (dpsiRedshiftSzek_v 0 v) ^ 2 :=
            mul_nonneg (by linarith [hv.2]) (sq_nonneg _)
          rw [heq, abs_neg, abs_of_nonneg h3v_nn]
          exact hsq
        linarith
      have hbrack_le : |1 + 2 * (1 / (4 * (3 - v)) + Q_redshift 0 v) *
            (V_rawRedshift * ((-w) / g0Redshift v))| ≤
          1 + (1 + cHiRedshift) * V_rawRedshift * K_lap := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_pos zero_lt_one,
          abs_mul (2 * (1 / (4 * (3 - v)) + Q_redshift 0 v)),
          abs_mul V_rawRedshift,
          abs_of_pos V_rawRedshift_pos,
          abs_of_nonneg hQw_nn]
        have hcancel : (-v) ^ (-4 / 3 : ℝ) * (-v) ^ (4 / 3 : ℝ) = 1 := by
          rw [← Real.rpow_add hr_pos]; norm_num
        have hm := mul_le_mul h2η0_le (mul_le_mul_of_nonneg_left hQw_le V_rawRedshift_pos.le)
          (mul_nonneg V_rawRedshift_pos.le hQw_nn)
          (by positivity [cHiRedshift_pos, Real.rpow_nonneg hr_pos.le (-4 / 3 : ℝ)])
        have halg : ((1 + cHiRedshift) * (-v) ^ (-4 / 3 : ℝ)) *
            (V_rawRedshift * (K_lap * (-v) ^ (4 / 3 : ℝ))) =
            (1 + cHiRedshift) * V_rawRedshift * K_lap := by
          calc ((1 + cHiRedshift) * (-v) ^ (-4 / 3 : ℝ)) *
                (V_rawRedshift * (K_lap * (-v) ^ (4 / 3 : ℝ)))
              = (1 + cHiRedshift) * V_rawRedshift * K_lap *
                  ((-v) ^ (-4 / 3 : ℝ) * (-v) ^ (4 / 3 : ℝ)) := by ring
            _ = (1 + cHiRedshift) * V_rawRedshift * K_lap := by rw [hcancel, mul_one]
        rw [halg] at hm
        linarith
      have halg2 : Eη_fn u_bar *
            (2 * Qw_fn u_bar * (-Qw_fn u_bar * (1 + 2 * (1 / (4 * (3 - v)) + Q_redshift 0 v) *
              (V_rawRedshift * ((-w) / g0Redshift v))))) *
            S_tidalRedshift u₀ v =
          -(2 * Eη_fn u_bar * (Qw_fn u_bar) ^ 2 *
            (1 + 2 * (1 / (4 * (3 - v)) + Q_redshift 0 v) *
              (V_rawRedshift * ((-w) / g0Redshift v))) *
            S_tidalRedshift u₀ v) := by ring
      rw [halg2, abs_neg, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hE_pos, abs_sq]
      have hrp_23_le1 : (-v) ^ (8 / 3 : ℝ) * (-v) ^ (-2 : ℝ) ≤ 1 := by
        rw [← Real.rpow_add hr_pos]
        have : (8 / 3 : ℝ) + -2 = 2 / 3 := by norm_num
        rw [this]
        simpa using Real.rpow_le_rpow hr_pos.le hr_lt1.le (by norm_num : (0 : ℝ) ≤ 2 / 3)
      calc 2 * Eη_fn u_bar * (Qw_fn u_bar) ^ 2 *
            |1 + 2 * (1 / (4 * (3 - v)) + Q_redshift 0 v) *
              (V_rawRedshift * ((-w) / g0Redshift v))| *
            |S_tidalRedshift u₀ v|
          ≤ 2 * M_exp * (K_lap ^ 2 * (-v) ^ (8 / 3 : ℝ)) *
              (1 + (1 + cHiRedshift) * V_rawRedshift * K_lap) *
              (C_S * (-v) ^ (-2 : ℝ)) := by
            refine mul_le_mul ?_ hS_le (abs_nonneg _)
              (by positivity [cHiRedshift_pos, V_rawRedshift_pos])
            refine mul_le_mul ?_ hbrack_le (abs_nonneg _) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hE_le (by norm_num)) hQw2_le
              (sq_nonneg _) (by positivity)
        _ = (M_exp * (2 * K_lap ^ 2 * (1 + (1 + cHiRedshift) * V_rawRedshift * K_lap) * C_S)) *
              ((-v) ^ (8 / 3 : ℝ) * (-v) ^ (-2 : ℝ)) := by ring
        _ ≤ (M_exp * (2 * K_lap ^ 2 * (1 + (1 + cHiRedshift) * V_rawRedshift * K_lap) * C_S)) * 1 :=
            mul_le_mul_of_nonneg_left hrp_23_le1
              (by positivity [cHiRedshift_pos, V_rawRedshift_pos])
        _ = M_exp * (2 * K_lap ^ 2 * (1 + (1 + cHiRedshift) * V_rawRedshift * K_lap) * C_S) :=
            mul_one _
    -- Term 3 bound
    have hb3 : |Eη_fn u_bar * (Qw_fn u_bar) ^ 2 *
          (dS_val * (V_rawRedshift * ((-w) / g0Redshift v)))| ≤
        M_exp * (V_rawRedshift * K_lap ^ 3 * C_dS) := by
      have halg3 : Eη_fn u_bar * (Qw_fn u_bar) ^ 2 *
            (dS_val * (V_rawRedshift * ((-w) / g0Redshift v))) =
          V_rawRedshift * Eη_fn u_bar * (Qw_fn u_bar) ^ 3 * dS_val := by
        dsimp [Qw_fn, w, v]; ring
      rw [halg3, abs_mul, abs_mul, abs_mul, abs_of_pos V_rawRedshift_pos,
        abs_of_pos hE_pos, abs_pow, abs_of_nonneg hQw_nn]
      have hrp1_le1 : (-v) ^ (4 : ℝ) * (-v) ^ (-3 : ℝ) ≤ 1 := by
        rw [← Real.rpow_add hr_pos]
        have : (4 : ℝ) + -3 = 1 := by norm_num
        rw [this, Real.rpow_one]; exact hr_lt1.le
      calc V_rawRedshift * Eη_fn u_bar * (Qw_fn u_bar) ^ 3 * |dS_val|
          ≤ V_rawRedshift * M_exp * (K_lap ^ 3 * (-v) ^ (4 : ℝ)) *
              (C_dS * (-v) ^ (-3 : ℝ)) := by
            refine mul_le_mul ?_ hdS_le (abs_nonneg _) (by positivity [V_rawRedshift_pos])
            exact mul_le_mul (mul_le_mul_of_nonneg_left hE_le V_rawRedshift_pos.le) hQw3_le
              (pow_nonneg hQw_nn 3) (by positivity [V_rawRedshift_pos])
        _ = (M_exp * (V_rawRedshift * K_lap ^ 3 * C_dS)) *
              ((-v) ^ (4 : ℝ) * (-v) ^ (-3 : ℝ)) := by ring
        _ ≤ (M_exp * (V_rawRedshift * K_lap ^ 3 * C_dS)) * 1 :=
            mul_le_mul_of_nonneg_left hrp1_le1 (by positivity [V_rawRedshift_pos])
        _ = M_exp * (V_rawRedshift * K_lap ^ 3 * C_dS) := mul_one _
    rw [abs_mul, abs_of_pos V_rawRedshift_pos]
    have hsum3 : |((Eη_fn u_bar * (-2 * deriv (deltaEtaRedshift u₀) v *
          (V_rawRedshift * ((-w) / g0Redshift v)))) *
          (Qw_fn u_bar) ^ 2 * S_tidalRedshift u₀ v +
        Eη_fn u_bar *
          (2 * Qw_fn u_bar * (-Qw_fn u_bar * (1 + 2 * (1 / (4 * (3 - v)) + Q_redshift 0 v) *
            (V_rawRedshift * ((-w) / g0Redshift v))))) *
          S_tidalRedshift u₀ v) +
        Eη_fn u_bar * (Qw_fn u_bar) ^ 2 *
          (dS_val * (V_rawRedshift * ((-w) / g0Redshift v)))| ≤
        M_exp *
          (4 * V_rawRedshift * K_lap ^ 3 * C_S +
            2 * K_lap ^ 2 * (1 + (1 + cHiRedshift) * V_rawRedshift * K_lap) * C_S +
            V_rawRedshift * K_lap ^ 3 * C_dS) := by
      refine (abs_add_le _ _).trans ?_
      have h12 := (abs_add_le _ _).trans (add_le_add hb1 hb2)
      linarith
    calc V_rawRedshift * _
        ≤ V_rawRedshift *
            (M_exp *
              (4 * V_rawRedshift * K_lap ^ 3 * C_S +
                2 * K_lap ^ 2 * (1 + (1 + cHiRedshift) * V_rawRedshift * K_lap) * C_S +
                V_rawRedshift * K_lap ^ 3 * C_dS)) :=
          mul_le_mul_of_nonneg_left hsum3 V_rawRedshift_pos.le
      _ = C_df := by dsimp [C_df]; ring

lemma not_integrableOn_redshift_tail {u₀ : ℝ} (hu₀ : -1 < u₀) :
    ¬ IntegrableOn (fun u_bar : ℝ => u_bar ^ (3 : ℝ) * (fLSRealRedshift u₀ u_bar) ^ 2)
        (Set.Ici (1 : ℝ)) volume := by
  have h2u_pos : 0 < 2 + u₀ := by linarith
  have ha_pos : 0 < aRedshiftSzek := by unfold aRedshiftSzek; norm_num
  -- Step 1: Small-v threshold v_* ∈ (0, 1/2] where 2 U (∂_v ψ)³ dominates (3/(2U)) ∂_v ψ
  let c_cub : ℝ := (aRedshiftSzek / 12) ^ 2
  have hc_cub_pos : 0 < c_cub := by dsimp [c_cub]; positivity
  let v_star : ℝ := min (1 / 2 : ℝ) ((c_cub / 2) ^ (3 / 4 : ℝ))
  have hv_star_pos : 0 < v_star := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hv_star_le_half : v_star ≤ 1 / 2 := min_le_left _ _
  have hv_star_mem : -v_star ∈ Set.Ioo (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
  let w_star : ℝ := v_optRedshift (-v_star)
  have hw_star_mem : w_star ∈ Set.Ioo (-1 : ℝ) 0 := v_optRedshift_mem_Ioo hv_star_mem
  let U_star : ℝ := max 1 (max (C0EtaRedshift - Real.log (cLoRedshift * V_rawRedshift))
    (-Real.log (-w_star)))
  have hU_star_ge1 : 1 ≤ U_star := le_max_left _ _
  have hU_star_pos : 0 < U_star := lt_of_lt_of_le zero_lt_one hU_star_ge1
  -- Step 2: Lower bound |fLSRealRedshift u₀ u_bar| ≥ c_tail / u_bar ^ 2 for all u_bar ≥ U_star
  let c_S : ℝ := (2 + u₀) * ((aRedshiftSzek / 12) * (2 + u₀) ^ (-1 / 2 : ℝ)) ^ 3
  have hc_S_pos : 0 < c_S := by
    dsimp [c_S]; positivity [Real.rpow_pos_of_pos h2u_pos (-1 / 2 : ℝ)]
  let c_tail : ℝ :=
    V_rawRedshift * Real.exp (-4) *
      (1 / ((cHiRedshift + 2) * V_rawRedshift)) ^ 2 * c_S *
      (3 * cLoRedshift / 2) ^ 2
  have hc_tail_pos : 0 < c_tail := by
    dsimp [c_tail]
    positivity [V_rawRedshift_pos, cHiRedshift_pos, cLoRedshift_pos]
  have htail_ge : ∀ u_bar ≥ U_star,
      c_tail ^ 2 / u_bar ≤ u_bar ^ (3 : ℝ) * (fLSRealRedshift u₀ u_bar) ^ 2 := by
    intro u_bar hu_bar
    have hu_pos : 0 < u_bar := lt_of_lt_of_le hU_star_pos hu_bar
    let w := -Real.exp (-u_bar)
    have hw : w ∈ Set.Ioo (-1 : ℝ) 0 := neg_exp_neg_mem_Ioo hu_pos
    let v := v_invRedshift w
    have hv : v ∈ Set.Ioo (-1 : ℝ) 0 := v_invRedshift_mem_Ioo hw
    have hr_pos : 0 < -v := by linarith [hv.2]
    have hr_lt1 : -v < 1 := by linarith [hv.1]
    -- Show -v ≤ v_star via w_star ≤ w and strictMonoOn_v_optRedshift
    have hw_ge_star : w_star ≤ w := by
      have h1 : -Real.log (-w_star) ≤ u_bar :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu_bar
      have h2 : -u_bar ≤ Real.log (-w_star) := by linarith
      have h3 := Real.exp_le_exp.mpr h2
      rw [Real.exp_log (by linarith [hw_star_mem.2])] at h3
      dsimp [w]; linarith
    have hv_ge_star : -v_star ≤ v := by
      by_contra hlt
      push Not at hlt
      have hsm := strictMonoOn_v_optRedshift ⟨hv.1.le, hv.2.le⟩
        ⟨hv_star_mem.1.le, hv_star_mem.2.le⟩ hlt
      rw [show v_optRedshift v = w from v_optRedshift_v_invRedshift ⟨hw.1.le, hw.2.le⟩] at hsm
      change w < w_star at hsm
      linarith
    have hr_le_star : -v ≤ v_star := by linarith
    -- Show S_tidalRedshift u₀ v ≥ c_S * (-v)^(-2)
    have hS_ge : c_S * (-v) ^ (-2 : ℝ) ≤ S_tidalRedshift u₀ v := by
      unfold S_tidalRedshift
      have hd2_pos := (d2psiRedshiftSzek_vv_bounds hu₀ hv).1
      have hdv_lo := (dpsiRedshiftSzek_v_bounds hu₀ hv).1
      have hdv_pos : 0 < dpsiRedshiftSzek_v u₀ v :=
        lt_of_lt_of_le
          (by positivity [Real.rpow_pos_of_pos h2u_pos (-1 / 2 : ℝ),
            Real.rpow_pos_of_pos hr_pos (-2 / 3 : ℝ)])
          hdv_lo
      have hU_gt2 : 2 < 3 + u₀ - v := by linarith [hu₀, hv.2]
      have hU_ge_2u : 2 + u₀ ≤ 3 + u₀ - v := by linarith [hv.1]
      -- (-v)^(-4/3) ≥ 2 / c_cub since -v ≤ (c_cub / 2)^(3/4)
      have hrp43_ge : 2 / c_cub ≤ (-v) ^ (-4 / 3 : ℝ) := by
        have hv_le_c : -v ≤ (c_cub / 2) ^ (3 / 4 : ℝ) :=
          hr_le_star.trans (min_le_right _ _)
        have h1 := rpow_anti_of_nonpos hr_pos hv_le_c (by norm_num : (-4 / 3 : ℝ) ≤ 0)
        have h2 : ((c_cub / 2) ^ (3 / 4 : ℝ)) ^ (-4 / 3 : ℝ) = 2 / c_cub := by
          rw [← Real.rpow_mul (by positivity)]
          have : (3 / 4 : ℝ) * (-4 / 3) = -1 := by norm_num
          rw [this, Real.rpow_neg_one, inv_div]
        rwa [h2] at h1
      have hsq_dv : c_cub * (2 + u₀) ^ (-1 : ℝ) * (-v) ^ (-4 / 3 : ℝ) ≤
          (dpsiRedshiftSzek_v u₀ v) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hdv_lo 2
        have hsq_u : ((2 + u₀) ^ (-1 / 2 : ℝ)) ^ 2 = (2 + u₀) ^ (-1 : ℝ) := by
          rw [← Real.rpow_natCast ((2 + u₀) ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul h2u_pos.le]; norm_num
        have hsq_v : ((-v) ^ (-2 / 3 : ℝ)) ^ 2 = (-v) ^ (-4 / 3 : ℝ) := by
          rw [← Real.rpow_natCast ((-v) ^ (-2 / 3 : ℝ)) 2, ← Real.rpow_mul hr_pos.le]; norm_num
        rw [mul_pow, mul_pow, hsq_u, hsq_v] at h1
        exact h1
      have hU_dv_sq : 2 ≤ (3 + u₀ - v) * (dpsiRedshiftSzek_v u₀ v) ^ 2 := by
        have hcancel_u : (2 + u₀) * (2 + u₀) ^ (-1 : ℝ) = 1 := by
          rw [Real.rpow_neg_one, mul_inv_cancel₀ h2u_pos.ne']
        calc (2 : ℝ) = c_cub * (2 / c_cub) := by field_simp [hc_cub_pos.ne']
          _ ≤ c_cub * (-v) ^ (-4 / 3 : ℝ) := mul_le_mul_of_nonneg_left hrp43_ge hc_cub_pos.le
          _ = (2 + u₀) * (c_cub * (2 + u₀) ^ (-1 : ℝ) * (-v) ^ (-4 / 3 : ℝ)) := by
                calc c_cub * (-v) ^ (-4 / 3 : ℝ)
                    = ((2 + u₀) * (2 + u₀) ^ (-1 : ℝ)) * (c_cub * (-v) ^ (-4 / 3 : ℝ)) := by
                        rw [hcancel_u, one_mul]
                  _ = (2 + u₀) * (c_cub * (2 + u₀) ^ (-1 : ℝ) * (-v) ^ (-4 / 3 : ℝ)) := by ring
          _ ≤ (3 + u₀ - v) * (dpsiRedshiftSzek_v u₀ v) ^ 2 :=
              mul_le_mul hU_ge_2u hsq_dv (by positivity) (by linarith)
      have hdom_lin : (3 / (2 * (3 + u₀ - v))) * dpsiRedshiftSzek_v u₀ v ≤
          (3 + u₀ - v) * (dpsiRedshiftSzek_v u₀ v) ^ 3 := by
        have h1 : 3 / (2 * (3 + u₀ - v)) ≤ 1 :=
          div_le_one_of_le₀ (by linarith) (by positivity)
        have h2 : (1 : ℝ) ≤ (3 + u₀ - v) * (dpsiRedshiftSzek_v u₀ v) ^ 2 := by linarith
        calc (3 / (2 * (3 + u₀ - v))) * dpsiRedshiftSzek_v u₀ v
            ≤ 1 * dpsiRedshiftSzek_v u₀ v := mul_le_mul_of_nonneg_right h1 hdv_pos.le
          _ ≤ ((3 + u₀ - v) * (dpsiRedshiftSzek_v u₀ v) ^ 2) * dpsiRedshiftSzek_v u₀ v :=
              mul_le_mul_of_nonneg_right h2 hdv_pos.le
          _ = (3 + u₀ - v) * (dpsiRedshiftSzek_v u₀ v) ^ 3 := by ring
      have hcub_ge : c_S * (-v) ^ (-2 : ℝ) ≤ (3 + u₀ - v) * (dpsiRedshiftSzek_v u₀ v) ^ 3 := by
        have hp3 := pow_le_pow_left₀ (by positivity) hdv_lo 3
        have hcub_v : ((-v) ^ (-2 / 3 : ℝ)) ^ 3 = (-v) ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast ((-v) ^ (-2 / 3 : ℝ)) 3, ← Real.rpow_mul hr_pos.le]; norm_num
        rw [mul_pow, hcub_v] at hp3
        calc c_S * (-v) ^ (-2 : ℝ)
            = (2 + u₀) * (((aRedshiftSzek / 12) * (2 + u₀) ^ (-1 / 2 : ℝ)) ^ 3 * (-v) ^ (-2 : ℝ)) := by
              dsimp [c_S]; ring
          _ ≤ (3 + u₀ - v) * (dpsiRedshiftSzek_v u₀ v) ^ 3 :=
              mul_le_mul hU_ge_2u hp3 (by positivity) (by linarith)
      linarith
    -- Lower bound on (-w) / g0Redshift v from UPPER Laplace sandwich
    have hsand_hi := (v_optRedshift_laplace_sandwich ⟨hv.1.le, hv.2.le⟩).2
    rw [show v_optRedshift v = w from v_optRedshift_v_invRedshift ⟨hw.1.le, hw.2.le⟩] at hsand_hi
    have hg_pos : 0 < g0Redshift v := g0Redshift_pos_of_neg hv.2
    have hQw_ge : (1 / ((cHiRedshift + 2) * V_rawRedshift)) * (-v) ^ (4 / 3 : ℝ) ≤
        (-w) / g0Redshift v := by
      have hden_pos : 0 < (cHiRedshift + 2) * V_rawRedshift :=
        mul_pos (by positivity [cHiRedshift_pos]) V_rawRedshift_pos
      rw [le_div_iff₀ hg_pos, one_div_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
      linarith
    have hQw_sq_ge : (1 / ((cHiRedshift + 2) * V_rawRedshift)) ^ 2 * (-v) ^ (8 / 3 : ℝ) ≤
        ((-w) / g0Redshift v) ^ 2 := by
      have h1 := pow_le_pow_left₀
        (mul_nonneg (by positivity [cHiRedshift_pos, V_rawRedshift_pos])
          (Real.rpow_nonneg hr_pos.le _))
        hQw_ge 2
      have hrp2 : ((-v) ^ (4 / 3 : ℝ)) ^ 2 = (-v) ^ (8 / 3 : ℝ) := by
        rw [← Real.rpow_natCast ((-v) ^ (4 / 3 : ℝ)) 2, ← Real.rpow_mul hr_pos.le]; norm_num
      rwa [mul_pow, hrp2] at h1
    -- Lower bound on (-v)^(2/3) ≥ (3 * cLoRedshift / 2)^2 / u_bar^2 from LOWER Laplace sandwich
    have hsand_lo := (v_optRedshift_laplace_sandwich ⟨hv.1.le, hv.2.le⟩).1
    rw [show v_optRedshift v = w from v_optRedshift_v_invRedshift ⟨hw.1.le, hw.2.le⟩] at hsand_lo
    have hrp43_le1 : (-v) ^ (4 / 3 : ℝ) ≤ 1 := by
      simpa using Real.rpow_le_rpow hr_pos.le hr_lt1.le (by norm_num : (0 : ℝ) ≤ 4 / 3)
    have hexp_cmp : cLoRedshift * V_rawRedshift * Real.exp (-u_bar) ≤
        Real.exp C0EtaRedshift * Real.exp (-3 * cLoRedshift * (-v) ^ (-1 / 3 : ℝ)) := by
      have hnw : -w = Real.exp (-u_bar) := by dsimp [w]; ring
      rw [← hnw]
      calc cLoRedshift * V_rawRedshift * (-w)
          ≤ (-v) ^ (4 / 3 : ℝ) * g0Redshift v := hsand_lo
        _ ≤ 1 * g0Redshift v := mul_le_mul_of_nonneg_right hrp43_le1 hg_pos.le
        _ = g0Redshift v := one_mul _
        _ ≤ Real.exp C0EtaRedshift * Real.exp (-3 * cLoRedshift * (-v) ^ (-1 / 3 : ℝ)) :=
            (g0Redshift_exp_bounds hv).2
    have h3cLo_le : 3 * cLoRedshift * (-v) ^ (-1 / 3 : ℝ) ≤ 2 * u_bar := by
      have hlhs_pos : 0 < cLoRedshift * V_rawRedshift * Real.exp (-u_bar) :=
        mul_pos (mul_pos cLoRedshift_pos V_rawRedshift_pos) (Real.exp_pos _)
      have hlog := Real.log_le_log hlhs_pos hexp_cmp
      rw [Real.log_mul (mul_pos cLoRedshift_pos V_rawRedshift_pos).ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp] at hlog
      have hconst_le : C0EtaRedshift - Real.log (cLoRedshift * V_rawRedshift) ≤ u_bar :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu_bar
      linarith
    have hv23_ge : (3 * cLoRedshift / 2) ^ 2 / u_bar ^ 2 ≤ (-v) ^ (2 / 3 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left h3cLo_le (Real.rpow_nonneg hr_pos.le (1 / 3 : ℝ))
      have hcancel : (-v) ^ (1 / 3 : ℝ) * (3 * cLoRedshift * (-v) ^ (-1 / 3 : ℝ)) =
          3 * cLoRedshift := by
        have hc : (-v) ^ (1 / 3 : ℝ) * (-v) ^ (-1 / 3 : ℝ) = 1 := by
          rw [← Real.rpow_add hr_pos]; norm_num
        calc (-v) ^ (1 / 3 : ℝ) * (3 * cLoRedshift * (-v) ^ (-1 / 3 : ℝ))
            = 3 * cLoRedshift * ((-v) ^ (1 / 3 : ℝ) * (-v) ^ (-1 / 3 : ℝ)) := by ring
          _ = 3 * cLoRedshift := by rw [hc, mul_one]
      rw [hcancel] at h1
      have hv13_ge : (3 * cLoRedshift / 2) / u_bar ≤ (-v) ^ (1 / 3 : ℝ) := by
        rw [div_le_iff₀ hu_pos]; linarith
      have hsq := pow_le_pow_left₀ (by positivity [cLoRedshift_pos]) hv13_ge 2
      have hv13_sq : ((-v) ^ (1 / 3 : ℝ)) ^ 2 = (-v) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast ((-v) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hr_pos.le]; norm_num
      rwa [div_pow, hv13_sq] at hsq
    -- Combine into fLSRealRedshift u₀ u_bar ≥ c_tail / u_bar^2
    have hE_ge : Real.exp (-4) ≤ Real.exp (-2 * deltaEtaRedshift u₀ v) :=
      Real.exp_le_exp.mpr (by linarith [deltaEtaRedshift_upper hu₀ ⟨hv.1.le, hv.2.le⟩])
    have hf_ge : c_tail / u_bar ^ 2 ≤ fLSRealRedshift u₀ u_bar := by
      unfold fLSRealRedshift
      dsimp only
      change c_tail / u_bar ^ 2 ≤
        V_rawRedshift * Real.exp (-2 * deltaEtaRedshift u₀ v) *
          ((-w) / g0Redshift v) ^ 2 * S_tidalRedshift u₀ v
      have hrp_prod : (-v) ^ (8 / 3 : ℝ) * (-v) ^ (-2 : ℝ) = (-v) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hr_pos]; norm_num
      calc c_tail / u_bar ^ 2
          = V_rawRedshift * Real.exp (-4) *
              (1 / ((cHiRedshift + 2) * V_rawRedshift)) ^ 2 * c_S *
              ((3 * cLoRedshift / 2) ^ 2 / u_bar ^ 2) := by dsimp [c_tail]; ring
        _ ≤ V_rawRedshift * Real.exp (-4) *
              (1 / ((cHiRedshift + 2) * V_rawRedshift)) ^ 2 * c_S *
              (-v) ^ (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hv23_ge
              (by positivity [V_rawRedshift_pos, cHiRedshift_pos])
        _ = (V_rawRedshift * Real.exp (-4)) *
              ((1 / ((cHiRedshift + 2) * V_rawRedshift)) ^ 2 * (-v) ^ (8 / 3 : ℝ)) *
              (c_S * (-v) ^ (-2 : ℝ)) := by rw [← hrp_prod]; ring
        _ ≤ (V_rawRedshift * Real.exp (-2 * deltaEtaRedshift u₀ v)) *
              ((-w) / g0Redshift v) ^ 2 * S_tidalRedshift u₀ v := by
            refine mul_le_mul ?_ hS_ge (by positivity) (by positivity [V_rawRedshift_pos])
            exact mul_le_mul (mul_le_mul_of_nonneg_left hE_ge V_rawRedshift_pos.le)
              hQw_sq_ge (by positivity [cHiRedshift_pos, V_rawRedshift_pos])
              (by positivity [V_rawRedshift_pos])
    have hf_sq := pow_le_pow_left₀ (by positivity) hf_ge 2
    have hu3_eq : u_bar ^ (3 : ℝ) = u_bar ^ 3 := Real.rpow_natCast u_bar 3
    rw [hu3_eq]
    calc c_tail ^ 2 / u_bar
        = u_bar ^ 3 * (c_tail / u_bar ^ 2) ^ 2 := by field_simp [hu_pos.ne']
      _ ≤ u_bar ^ 3 * (fLSRealRedshift u₀ u_bar) ^ 2 :=
          mul_le_mul_of_nonneg_left hf_sq (by positivity)
  -- Step 3: Non-integrability of c_tail^2 / u_bar on [U_star, ∞) ⊆ [1, ∞)
  intro hint
  have hint_sub : IntegrableOn
      (fun u_bar : ℝ => u_bar ^ (3 : ℝ) * (fLSRealRedshift u₀ u_bar) ^ 2)
      (Set.Ici U_star) volume :=
    hint.mono_set (Set.Ici_subset_Ici.mpr hU_star_ge1)
  let M_tot : ℝ := ∫ u_bar in Set.Ici U_star,
    u_bar ^ (3 : ℝ) * (fLSRealRedshift u₀ u_bar) ^ 2
  obtain ⟨N, hN⟩ := exists_nat_gt (M_tot / c_tail ^ 2)
  let B : ℝ := U_star * Real.exp (N : ℝ)
  have hU_le_B : U_star ≤ B := by
    dsimp [B]
    exact le_mul_of_one_le_right hU_star_pos.le (Real.one_le_exp (Nat.cast_nonneg N))
  have hlog_int : (∫ u_bar in U_star..B, c_tail ^ 2 / u_bar) = c_tail ^ 2 * (N : ℝ) := by
    let F : ℝ → ℝ := fun s => c_tail ^ 2 * Real.log s
    have hdF : ∀ s ∈ Set.uIcc U_star B, HasDerivAt F (c_tail ^ 2 / s) s := by
      rw [Set.uIcc_of_le hU_le_B]
      intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hU_star_pos hs.1
      exact ((Real.hasDerivAt_log hs_pos.ne').const_mul (c_tail ^ 2)).congr_deriv
        (by ring)
    have hcont : ContinuousOn (fun s : ℝ => c_tail ^ 2 / s) (Set.Icc U_star B) :=
      continuousOn_const.div continuousOn_id
        (fun s hs => (lt_of_lt_of_le hU_star_pos hs.1).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF
      (hcont.intervalIntegrable_of_Icc hU_le_B)]
    dsimp [F, B]
    rw [Real.log_mul hU_star_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hsub_le_M : (∫ u_bar in U_star..B, c_tail ^ 2 / u_bar) ≤ M_tot := by
    have hcont_inv : ContinuousOn (fun s : ℝ => c_tail ^ 2 / s) (Set.Icc U_star B) :=
      continuousOn_const.div continuousOn_id
        (fun s hs => (lt_of_lt_of_le hU_star_pos hs.1).ne')
    have hii_rhs : IntervalIntegrable
        (fun u_bar : ℝ => u_bar ^ (3 : ℝ) * (fLSRealRedshift u₀ u_bar) ^ 2)
        volume U_star B :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hU_le_B).mpr
        (hint_sub.mono_set (fun _s hs => show U_star ≤ _s from hs.1.le))
    have h1 : (∫ u_bar in U_star..B, c_tail ^ 2 / u_bar) ≤
        ∫ u_bar in U_star..B, u_bar ^ (3 : ℝ) * (fLSRealRedshift u₀ u_bar) ^ 2 :=
      intervalIntegral.integral_mono_on hU_le_B
        (hcont_inv.intervalIntegrable_of_Icc hU_le_B) hii_rhs
        (fun s hs => htail_ge s hs.1)
    have h2 : (∫ u_bar in Set.Ioc U_star B,
        u_bar ^ (3 : ℝ) * (fLSRealRedshift u₀ u_bar) ^ 2) ≤ M_tot := by
      dsimp [M_tot]
      refine setIntegral_mono_set hint_sub ?_ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
        have hs_pos : 0 < s := lt_of_lt_of_le hU_star_pos hs
        exact mul_nonneg (Real.rpow_nonneg hs_pos.le _) (sq_nonneg _)
      · exact Filter.Eventually.of_forall fun s hs => hs.1.le
    rw [← intervalIntegral.integral_of_le hU_le_B] at h2
    exact h1.trans h2
  rw [hlog_int] at hsub_le_M
  have : (N : ℝ) ≤ M_tot / c_tail ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hc_tail_pos), mul_comm]
    exact hsub_le_M
  linarith

/-- Verification of exponentially redshifted polynomial-tail tidal curvature blow-up (`q_pow = 3`)
on `redshiftSzekeresVacuumCollar4`. -/
def redshiftSzekeresVacuum_hasRedshiftCurvatureTailBlowUp4 :
    HasRedshiftCurvatureTailBlowUp4 redshiftSzekeresVacuumCollar4 where
  κ_minus := 1 / 2
  u_bar0 := 1
  q_pow := 3
  hκ_pos := by norm_num
  hu_bar0_ge1 := le_rfl
  hq_nn := by norm_num
  hV_in_collar := by
    change (2 * (1 / 2 : ℝ))⁻¹ * Real.exp (-2 * (1 / 2 : ℝ) * 1) < 1
    have h1 : Real.exp (-1 : ℝ) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_zero] at h1
    have heq : (2 * (1 / 2 : ℝ))⁻¹ * Real.exp (-2 * (1 / 2 : ℝ) * 1) = Real.exp (-1 : ℝ) := by
      norm_num
    rw [heq]; exact h1
  D_lc := redshiftSzekeresVacuumMetric4.toPseudoRiemannianMetric.adjusted AtlasConnection.chosenFlat
  hD_compat :=
    redshiftSzekeresVacuumMetric4.toPseudoRiemannianMetric.adjusted_compatible
      AtlasConnection.chosenFlat
  hD_torsion :=
    redshiftSzekeresVacuumMetric4.toPseudoRiemannianMetric.adjusted_torsion_free
      AtlasConnection.chosenFlat AtlasConnection.chosenFlat_torsion
  hgenerator_blowup u₀ hu₀ := by
    let D_lc :=
      redshiftSzekeresVacuumMetric4.toPseudoRiemannianMetric.adjusted AtlasConnection.chosenFlat
    let hD_c :=
      redshiftSzekeresVacuumMetric4.toPseudoRiemannianMetric.adjusted_compatible
        AtlasConnection.chosenFlat
    let hD_t :=
      redshiftSzekeresVacuumMetric4.toPseudoRiemannianMetric.adjusted_torsion_free
        AtlasConnection.chosenFlat AtlasConnection.chosenFlat_torsion
    let hs := leviCivita_contMDiffOn
      redshiftSzekeresVacuumMetric4.toPseudoRiemannianMetric D_lc hD_c hD_t
    obtain ⟨C_f, C_df, hCf, hCdf⟩ := fLSRealRedshift_c1_bounds (hu₀ : -1 < u₀)
    refine Filter.Eventually.of_forall fun θ => ⟨0, C_f, C_df, ?_, ?_, ?_, ?_⟩
    · -- ω_spin = 0 identically
      intro u_bar _
      dsimp only
      rw [omegaSpin4_redshiftCollar_zero D_lc hD_c hD_t, mul_zero, abs_zero]
    · -- ‖fLS‖ ≤ C_f
      intro u_bar hu_bar
      rw [fLS_redshiftCollar_eq D_lc hD_c hD_t hu₀ (by linarith) θ,
        Complex.norm_real, Real.norm_eq_abs, abs_neg]
      exact hCf u_bar hu_bar
    · -- ‖deriv fLS‖ ≤ C_df
      intro u_bar hu_bar
      have hev : (fun s => redshiftSzekeresVacuumCollar4.fLS D_lc hs hD_t (1 / 2) u₀ s θ) =ᶠ[𝓝 u_bar]
          fun s => ((-fLSRealRedshift u₀ s : ℝ) : ℂ) := by
        filter_upwards [isOpen_Ioi.mem_nhds (show (0 : ℝ) < u_bar by linarith)] with s hs_pos
        exact fLS_redshiftCollar_eq D_lc hD_c hD_t hu₀ hs_pos θ
      rw [hev.deriv_eq]
      have hfn : (fun s : ℝ => ((-fLSRealRedshift u₀ s : ℝ) : ℂ)) =
          Complex.ofReal ∘ (fun s : ℝ => -fLSRealRedshift u₀ s) := rfl
      rw [hfn]
      have hd_ofReal : deriv (Complex.ofReal ∘ fun s : ℝ => -fLSRealRedshift u₀ s) u_bar =
          ((-deriv (fLSRealRedshift u₀) u_bar : ℝ) : ℂ) := by
        by_cases hd : DifferentiableAt ℝ (fLSRealRedshift u₀) u_bar
        · have hc_clm : HasDerivAt (fun r : ℝ => (r : ℂ)) (Complex.ofRealCLM 1)
              (-fLSRealRedshift u₀ u_bar) :=
            Complex.ofRealCLM.hasDerivAt
          have hd_neg : HasDerivAt (fun s : ℝ => -fLSRealRedshift u₀ s)
              (-deriv (fLSRealRedshift u₀) u_bar) u_bar :=
            hd.hasDerivAt.neg
          have hcomp := hc_clm.scomp u_bar hd_neg
          have h1_eq : (-deriv (fLSRealRedshift u₀) u_bar) • Complex.ofRealCLM 1 =
              ((-deriv (fLSRealRedshift u₀) u_bar : ℝ) : ℂ) := by
            simp [Complex.ofRealCLM_apply]
          exact (hcomp.congr_deriv h1_eq).deriv
        · have hd_neg : ¬ DifferentiableAt ℝ (fun s : ℝ => -fLSRealRedshift u₀ s) u_bar := by
            intro hneg
            exact hd (by simpa using hneg.neg)
          have hd_c : ¬ DifferentiableAt ℝ
              (Complex.ofReal ∘ fun s : ℝ => -fLSRealRedshift u₀ s) u_bar := by
            intro hc
            have hre := Complex.reCLM.differentiableAt.comp u_bar hc
            exact hd_neg hre
          rw [deriv_zero_of_not_differentiableAt hd_c,
            deriv_zero_of_not_differentiableAt hd]
          simp
      rw [hd_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_neg]
      exact hCdf u_bar hu_bar
    · -- Non-integrability of u_bar^3 * ‖fLS‖^2 on [1, ∞)
      intro hint
      apply not_integrableOn_redshift_tail (hu₀ : -1 < u₀)
      refine hint.congr_fun (fun u_bar (hu_bar : (1 : ℝ) ≤ u_bar) => ?_) measurableSet_Ici
      dsimp only
      rw [fLS_redshiftCollar_eq D_lc hD_c hD_t hu₀ (by linarith) θ,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, sq_abs]

/-- **Main Theorem 2 (Non-Special-Holonomy 4D Pure-Vacuum Non-Vacuity & Sharpness Witness for
One-Sided Cauchy-Horizon Curvature Inextendibility):**
The explicit four-dimensional spacetime
`(futureHorizonDomain4, redshiftSzekeresVacuumMetric4, redshiftSzekeresVacuumTimeOrient4)` satisfies:
1. **Exact 4D pure Einstein vacuum (`IsVacuum`)** everywhere on `futureHorizonDomain4`;
2. **Non-special Lorentz holonomy**: trivial `6 × 6` lowered Riemann bivector kernel and zero
   curvature-kernel / parallel tangent vectors at `szekeresRefPoint4 = (0, -1/2, 0, 0)`;
3. **Direct instantiation of Main Theorems 1A & 1B**: inhabits `OneSidedCauchyHorizonCollar4`,
   `IsGlobalOneSidedCauchyHorizon4`, and `HasRedshiftCurvatureTailBlowUp4` (hence is future
   `C⁰ ∩ W^{1,s}_{loc}`-inextendible for every `s > 1`, including `s = 2`, by Main Theorem 1B); and
4. **Sharp `s = 1` endpoint**: admits a future `C⁰ ∩ W^{1,1}_{loc}` Lorentzian extension, so its
   future continuous Sobolev extension spectrum equals `{1}`. -/
theorem nonspecial_holonomy_vacuum_oneSidedCauchyHorizon_witness :
    let p₀ : futureHorizonDomain4 := ⟨szekeresRefPoint4, szekeresRefPoint4_mem⟩
    redshiftSzekeresVacuumMetric4.IsVacuum ∧
    Nonempty (IsGlobalOneSidedCauchyHorizon4 redshiftSzekeresVacuumCollar4) ∧
    Nonempty (HasRedshiftCurvatureTailBlowUp4 redshiftSzekeresVacuumCollar4) ∧
    (∀ s : ℝ, 1 < s →
      ¬ IsFutureC0W1pLocExtendible4
          redshiftSzekeresVacuumMetric4 redshiftSzekeresVacuumTimeOrient4 s) ∧
    IsFutureC0W1pLocExtendible4
      redshiftSzekeresVacuumMetric4 redshiftSzekeresVacuumTimeOrient4 1 ∧
    futureSobolevSpectrum4
      redshiftSzekeresVacuumMetric4 redshiftSzekeresVacuumTimeOrient4 = {1} ∧
    (∀ B : Matrix (Fin 4) (Fin 4) ℝ,
      (∀ c d : Fin 4, B d c = -B c d) →
      (∀ a b : Fin 4,
        ∑ c : Fin 4, ∑ d : Fin 4,
          loweredRiemann4 redshiftSzekeresVacuumExpData4.toDiag.field
            szekeresRefPoint4 a b c d * B c d = 0) →
      B = 0) ∧
    (∀ (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : futureHorizonDomain4 → Type _))
       (hg : redshiftSzekeresVacuumMetric4.toPseudoRiemannianMetric.Compatible D)
       (ht : D.torsion = 0)
       (v : TangentSpace I₄ p₀),
      (∀ a b : TangentSpace I₄ p₀,
        curvatureTensor D
          (leviCivita_contMDiffOn
            redshiftSzekeresVacuumMetric4.toPseudoRiemannianMetric D hg ht)
          ht p₀ a b v = 0) →
      v = 0) := by
  have hno_ext : ∀ s : ℝ, 1 < s →
      ¬ IsFutureC0W1pLocExtendible4
          redshiftSzekeresVacuumMetric4 redshiftSzekeresVacuumTimeOrient4 s :=
    fun _s hs =>
      not_isFutureC0W1pLocExtendible4_of_globalOneSidedCauchyHorizon
        redshiftSzekeresVacuumExpData4.toDiag.hasCompactCausalDiamonds
        redshiftSzekeresVacuumCollar4
        redshiftSzekeresVacuumGlobal4
        redshiftSzekeresVacuum_hasRedshiftCurvatureTailBlowUp4
        hs
  refine ⟨redshiftSzekeresVacuumMetric4_isVacuum,
    ⟨redshiftSzekeresVacuumGlobal4⟩,
    ⟨redshiftSzekeresVacuum_hasRedshiftCurvatureTailBlowUp4⟩,
    hno_ext,
    isFutureC0W1pLocExtendible4_redshiftSzekeresVacuum_one,
    ?_,
    redshiftSzekeresVacuum_riemannBivector_ker_trivial,
    redshiftSzekeresVacuum_no_curvatureKernel_tangent⟩
  ext s
  change (1 ≤ s ∧ IsFutureC0W1pLocExtendible4
    redshiftSzekeresVacuumMetric4 redshiftSzekeresVacuumTimeOrient4 s) ↔ s = 1
  constructor
  · rintro ⟨hs1, hext⟩
    rcases eq_or_lt_of_le hs1 with rfl | hgt
    · rfl
    · exact False.elim (hno_ext s hgt hext)
  · rintro rfl
    exact ⟨le_rfl, isFutureC0W1pLocExtendible4_redshiftSzekeresVacuum_one⟩

end TruthMines.StrongCosmicCensorship
