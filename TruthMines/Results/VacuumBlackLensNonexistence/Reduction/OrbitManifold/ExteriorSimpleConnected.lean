module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.ExteriorBasicsPre
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.UniversalCoverGH
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.NullSecondVariation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem A: Unconditional Simple Connectedness of the Domain of Outer Communications

Proves `SmoothVacuumBlackHoleExterior.exterior_simplyConnected` (`SimplyConnectedSpace S.exterior`)
unconditionally for all `κ ≥ 0` from asymptotic flatness `(A1)`, global hyperbolicity of `ℰ` `(A2)`,
and vacuum Ricci-flatness `Ric(g) = 0`:

1. **Asymptotic sheet chart & Koszul bounds**: Realizes `endSheet S q ≃ₘ^∞ endDomain S.R_end`
   as a smooth maximal-atlas chart on `UnivCov S`, establishing uniform `C¹` proximity of the
   lifted metric to 5D Minkowski space on `{r ≥ R_good S / 2}`.
2. **Closedness of outer end regions (Lemma 0)**: Uses the global axial norm invariant
   `g(Φ₁, Φ₁) + g(Φ₂, Φ₂) ≥ r² / 2` and `sliceProj` to prove that
   `endSheetChart S q hq '' {x | R ≤ spatialRadius x}` is closed in `UnivCov S` for every
   `R > S.R_end`.
3. **Orbit connectivity `(1.1)`**: Connects points and large coordinate 3-spheres in each
   `endSheet S q` by future-timelike curves with uniform time shift bounds.
4. **First and second variation between large 3-spheres (Steps 1--5)**: Rules out any causal
   curve between distinct asymptotic end sheets `endSheet S q₁ ≠ endSheet S q₂` by minimizing
   arrival time `x⁰` on `T_{R, q₂} = {r = R} ⊂ endSheet S q₂` from `S_{R, q₁}(0)` and applying
   `null_geodesic_first_variation_start`, `null_geodesic_first_variation_finish`, and
   `null_geodesic_vacuum_second_variation` along great-circle families on `S_R(0)` and `S_R(t_st)`.
5. **Connectedness partition**: Partitions `UnivCov S` into disjoint open diamonds
   `I⁺(endSheet S q) ∩ I⁻(endSheet S q)`, forcing a single asymptotic end sheet and trivial
   monodromy `π₁(S.exterior) = 1`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Bundle Filter Function Metric Set Topology
open scoped Classical ContDiff Manifold ENNReal BigOperators

open TruthMines.Core.AlgebraicTopology.CoveringClassification
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction

noncomputable section

/-! ## Section 1: Smooth Maximal-Atlas Chart on `endSheet S q` & Asymptotic Metric Bounds -/

/-- Smooth coordinate chart `endSheet S q → OrbitSpace.Model5` on an asymptotic end sheet of
`UnivCov S` (`hq : covProj S q ∈ extEndSet S`). -/
def endSheetOpenPartialHomeo (S : SmoothVacuumBlackHoleExterior) (q : UnivCov S)
    (hq : covProj S q ∈ extEndSet S) :
    OpenPartialHomeomorph (UnivCov S) OrbitSpace.Model5 where
  toFun w := coord5ToEuc5 (S.endChartInv (covProjM S w))
  invFun y := endSheetChart S q hq (coord5ToEuc5.symm y)
  source := endSheet S q
  target := coord5ToEuc5.symm ⁻¹' endDomain S.R_end
  map_source' w hw := by
    simp only [mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
    exact (endSheetChart_right_inv S q hq hw).2
  map_target' y hy := endSheetChart_mem S q hq hy
  left_inv' w hw := by
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    exact (endSheetChart_right_inv S q hq hw).1
  right_inv' y hy := by
    simp only [endSheetChart_left_inv S q hq hy, ContinuousLinearEquiv.apply_symm_apply]
  open_source := isOpen_endSheet S hq
  open_target := (isOpen_endDomain S.R_end).preimage coord5ToEuc5.symm.continuous
  continuousOn_toFun := by
    refine coord5ToEuc5.continuous.comp_continuousOn ?_
    refine S.endChartInv_smooth.continuousOn.comp (continuous_covProjM S).continuousOn ?_
    intro w hw
    exact SubgroupCover.proj_mem_of_mem_basicOpen hw
  continuousOn_invFun :=
    (endSheetChart_contMDiffOn S q hq).continuousOn.comp
      coord5ToEuc5.symm.continuous.continuousOn (fun _ hy => hy)

@[simp]
theorem endSheetOpenPartialHomeo_source (S : SmoothVacuumBlackHoleExterior)
    (q : UnivCov S) (hq : covProj S q ∈ extEndSet S) :
    (endSheetOpenPartialHomeo S q hq).source = endSheet S q := rfl

@[simp]
theorem endSheetOpenPartialHomeo_target (S : SmoothVacuumBlackHoleExterior)
    (q : UnivCov S) (hq : covProj S q ∈ extEndSet S) :
    (endSheetOpenPartialHomeo S q hq).target = coord5ToEuc5.symm ⁻¹' endDomain S.R_end := rfl

@[simp]
theorem endSheetOpenPartialHomeo_apply (S : SmoothVacuumBlackHoleExterior)
    (q : UnivCov S) (hq : covProj S q ∈ extEndSet S) (w : UnivCov S) :
    endSheetOpenPartialHomeo S q hq w = coord5ToEuc5 (S.endChartInv (covProjM S w)) := rfl

@[simp]
theorem endSheetOpenPartialHomeo_symm_apply (S : SmoothVacuumBlackHoleExterior)
    (q : UnivCov S) (hq : covProj S q ∈ extEndSet S) (y : OrbitSpace.Model5) :
    (endSheetOpenPartialHomeo S q hq).symm y = endSheetChart S q hq (coord5ToEuc5.symm y) := rfl

theorem endSheetOpenPartialHomeo_mem_maximalAtlas (S : SmoothVacuumBlackHoleExterior)
    (q : UnivCov S) (hq : covProj S q ∈ extEndSet S) :
    endSheetOpenPartialHomeo S q hq ∈
      IsManifold.maximalAtlas 𝓘(ℝ, OrbitSpace.Model5) ∞ (UnivCov S) := by
  let c := endSheetOpenPartialHomeo S q hq
  have hto : ContMDiffOn 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) ∞ c c.source := by
    rw [show c.source = endSheet S q from rfl]
    have h1 : ContMDiffOn 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) ∞
        (fun w => S.endChartInv (covProjM S w)) (endSheet S q) :=
      S.endChartInv_smooth.comp (covProjM_contMDiff S).contMDiffOn
        (fun w hw => SubgroupCover.proj_mem_of_mem_basicOpen hw)
    exact coord5ToEuc5.contDiff.contMDiff.comp_contMDiffOn h1
  have hinv : ContMDiffOn 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) ∞ c.symm c.target := by
    rw [show c.target = coord5ToEuc5.symm ⁻¹' endDomain S.R_end from rfl]
    exact (endSheetChart_contMDiffOn S q hq).comp
      coord5ToEuc5.symm.contDiff.contMDiff.contMDiffOn (fun _ hy => hy)
  exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn c hto hinv

/-- Asymptotic end metric component `g_{ij}(x)` on `Coord5`. -/
def endMetricComp (S : SmoothVacuumBlackHoleExterior) (x : Coord5) (i j : Fin 5) : ℝ :=
  S.g.form (S.endChart x)
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x (Pi.single i 1))
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x (Pi.single j 1))

/-- Asymptotic end metric bilinear form on `Coord5`:
`endMetricBilin S x u v = g(d(endChart)_x u, d(endChart)_x v)`. -/
def endMetricBilin (S : SmoothVacuumBlackHoleExterior) (x u v : Coord5) : ℝ :=
  S.g.form (S.endChart x)
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x u)
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x v)

theorem endMetricBilin_expand (S : SmoothVacuumBlackHoleExterior) (x u v : Coord5) :
    endMetricBilin S x u v =
      ∑ i : Fin 5, ∑ j : Fin 5, u i * v j * endMetricComp S x i j := by
  have hu : u = ∑ i : Fin 5, u i • (Pi.single i (1 : ℝ) : Coord5) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hv : v = ∑ j : Fin 5, v j • (Pi.single j (1 : ℝ) : Coord5) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  dsimp only [endMetricBilin, endMetricComp]
  conv_lhs => rw [hu, hv]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- 5D Minkowski bilinear form `η(u, v) = -u₀ v₀ + u₁ v₁ + u₂ v₂ + u₃ v₃ + u₄ v₄` on `Coord5`. -/
def minkBilin5 (u v : Coord5) : ℝ :=
  -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4

theorem minkBilin5_expand (u v : Coord5) :
    minkBilin5 u v = ∑ i : Fin 5, ∑ j : Fin 5, u i * v j * minkowski5 i j := by
  have h1 : ∑ i : Fin 5, ∑ j : Fin 5, u i * v j * minkowski5 i j =
      ∑ i : Fin 5, u i * v i * minkowski5 i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      have : minkowski5 i j = 0 := Matrix.diagonal_apply_ne _ hji.symm
      rw [this, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [h1, Fin.sum_univ_five]
  unfold minkBilin5
  simp only [minkowski5, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Standard Euclidean `L²` norm on `Coord5 = ℝ⁵`. -/
def norm2Coord5 (u : Coord5) : ℝ :=
  Real.sqrt (∑ i : Fin 5, (u i) ^ 2)

theorem norm2Coord5_nonneg (u : Coord5) : 0 ≤ norm2Coord5 u :=
  Real.sqrt_nonneg _

theorem norm2Coord5_sq (u : Coord5) : (norm2Coord5 u) ^ 2 = ∑ i : Fin 5, (u i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem norm2Coord5_eq_zero_iff (u : Coord5) : norm2Coord5 u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hsq : ∑ i : Fin 5, (u i) ^ 2 = 0 := by
      rw [← norm2Coord5_sq, h, zero_pow two_ne_zero]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i))).mp hsq
    ext i
    exact sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
  · rintro rfl
    unfold norm2Coord5
    simp

theorem abs_coord_le_norm2Coord5 (u : Coord5) (i : Fin 5) : |u i| ≤ norm2Coord5 u := by
  unfold norm2Coord5
  exact Real.le_sqrt_of_sq_le (by
    rw [sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i))

theorem sum_abs_le_sqrt5_norm2Coord5 (u : Coord5) :
    (∑ i : Fin 5, |u i|) ^ 2 ≤ 5 * (norm2Coord5 u) ^ 2 := by
  rw [norm2Coord5_sq, Fin.sum_univ_five, Fin.sum_univ_five]
  have h0 := sq_abs (u 0); have h1 := sq_abs (u 1); have h2 := sq_abs (u 2)
  have h3 := sq_abs (u 3); have h4 := sq_abs (u 4)
  nlinarith [sq_nonneg (|u 0| - |u 1|), sq_nonneg (|u 0| - |u 2|), sq_nonneg (|u 0| - |u 3|),
    sq_nonneg (|u 0| - |u 4|), sq_nonneg (|u 1| - |u 2|), sq_nonneg (|u 1| - |u 3|),
    sq_nonneg (|u 1| - |u 4|), sq_nonneg (|u 2| - |u 3|), sq_nonneg (|u 2| - |u 4|),
    sq_nonneg (|u 3| - |u 4|)]

theorem sum_abs_mul_sum_abs_le_five (u v : Coord5) :
    (∑ i : Fin 5, |u i|) * (∑ j : Fin 5, |v j|) ≤ 5 * norm2Coord5 u * norm2Coord5 v := by
  have hsq : ((∑ i : Fin 5, |u i|) * (∑ j : Fin 5, |v j|)) ^ 2 ≤
      (5 * norm2Coord5 u * norm2Coord5 v) ^ 2 := by
    have hu := sum_abs_le_sqrt5_norm2Coord5 u
    have hv := sum_abs_le_sqrt5_norm2Coord5 v
    calc ((∑ i : Fin 5, |u i|) * (∑ j : Fin 5, |v j|)) ^ 2
        = (∑ i : Fin 5, |u i|) ^ 2 * (∑ j : Fin 5, |v j|) ^ 2 := by ring
      _ ≤ (5 * (norm2Coord5 u) ^ 2) * (5 * (norm2Coord5 v) ^ 2) :=
          mul_le_mul hu hv (sq_nonneg _) (by positivity)
      _ = (5 * norm2Coord5 u * norm2Coord5 v) ^ 2 := by ring
  have hnn : 0 ≤ 5 * norm2Coord5 u * norm2Coord5 v := by
    positivity [norm2Coord5_nonneg u, norm2Coord5_nonneg v]
  nlinarith [sq_nonneg ((∑ i : Fin 5, |u i|) * (∑ j : Fin 5, |v j|) -
    5 * norm2Coord5 u * norm2Coord5 v),
    Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (u i)),
    Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => abs_nonneg (v j))]

private theorem mfderiv_eventuallyEq_model
    (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace E₁ M₁]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace E₂ M₂]
    {f g : M₁ → M₂} {p : M₁} (hev : f =ᶠ[𝓝 p] g)
    (v : TangentSpace 𝓘(ℝ, E₁) p) :
    (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f p v : E₂) =
      (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) g p v : E₂) := by
  have hmf := congrArg (fun L => L v) (hev.mfderiv_eq (I := 𝓘(ℝ, E₁)) (I' := 𝓘(ℝ, E₂)))
  have hcast : ∀ {q₁ q₂ : M₂} (hq : q₁ = q₂) (w : TangentSpace 𝓘(ℝ, E₂) q₁),
      (tangentSpaceCast 𝓘(ℝ, E₂) q₁ q₂ w : E₂) = (w : E₂) := by
    rintro _ _ rfl _; rfl
  exact (congrArg (fun w : TangentSpace 𝓘(ℝ, E₂) (f p) => (w : E₂)) hmf).trans
    (hcast hev.self_of_nhds.symm _)

private theorem tangentSpace_eq_of_model_eq
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace E₂ M₂]
    {q : M₂} {w₁ w₂ : TangentSpace 𝓘(ℝ, E₂) q}
    (h : (w₁ : E₂) = (w₂ : E₂)) : w₁ = w₂ := h

private theorem hasDerivAt_coord5 {f : ℝ → Coord5} {v : Coord5} {t : ℝ}
    (h : ∀ i : Fin 5, HasDerivAt (fun s => f s i) (v i) t) :
    HasDerivAt f v t := by
  have h0 : HasDerivAt (fun s => (0 : Coord5)) (0 : Coord5) t := hasDerivAt_const t (0 : Coord5)
  have h01 := h0.add ((h 0).smul_const (Pi.single 0 (1 : ℝ) : Coord5))
  have h02 := h01.add ((h 1).smul_const (Pi.single 1 (1 : ℝ) : Coord5))
  have h03 := h02.add ((h 2).smul_const (Pi.single 2 (1 : ℝ) : Coord5))
  have h04 := h03.add ((h 3).smul_const (Pi.single 3 (1 : ℝ) : Coord5))
  have h05 := h04.add ((h 4).smul_const (Pi.single 4 (1 : ℝ) : Coord5))
  have hf_eq : (fun s =>
      (((((0 : Coord5) + f s 0 • (Pi.single 0 (1 : ℝ) : Coord5)) +
        f s 1 • (Pi.single 1 (1 : ℝ) : Coord5)) +
        f s 2 • (Pi.single 2 (1 : ℝ) : Coord5)) +
        f s 3 • (Pi.single 3 (1 : ℝ) : Coord5)) +
        f s 4 • (Pi.single 4 (1 : ℝ) : Coord5)) = f := by
    funext s; ext k; fin_cases k <;> simp
  have hv_eq :
      (((((0 : Coord5) + v 0 • (Pi.single 0 (1 : ℝ) : Coord5)) +
        v 1 • (Pi.single 1 (1 : ℝ) : Coord5)) +
        v 2 • (Pi.single 2 (1 : ℝ) : Coord5)) +
        v 3 • (Pi.single 3 (1 : ℝ) : Coord5)) +
        v 4 • (Pi.single 4 (1 : ℝ) : Coord5) = v := by
    ext k; fin_cases k <;> simp
  change HasDerivAt (fun s =>
      (((((0 : Coord5) + f s 0 • (Pi.single 0 (1 : ℝ) : Coord5)) +
        f s 1 • (Pi.single 1 (1 : ℝ) : Coord5)) +
        f s 2 • (Pi.single 2 (1 : ℝ) : Coord5)) +
        f s 3 • (Pi.single 3 (1 : ℝ) : Coord5)) +
        f s 4 • (Pi.single 4 (1 : ℝ) : Coord5)) _ t at h05
  rwa [hf_eq, hv_eq] at h05

private theorem mfderiv_real_to_coord5 {g : ℝ → Coord5} {t : ℝ} {v : Coord5}
    (hd : HasDerivAt g v t) :
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) g t (1 : ℝ) : Coord5) = v := by
  rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.toSpanSingleton_apply]
  have h1 : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) t) (1 : ℝ) = (1 : ℝ) := rfl
  have h2 : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := Coord5) (g t)).symm v = v := rfl
  rw [h1, one_smul]
  exact h2

theorem mfderiv_covProjM_endSheetField (S : SmoothVacuumBlackHoleExterior)
    (q : UnivCov S) (hq : covProj S q ∈ extEndSet S)
    {x : Coord5} (hx : x ∈ endDomain S.R_end) (u : Coord5) :
    let c := endSheetOpenPartialHomeo S q hq
    let p := endSheetChart S q hq x
    mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) p
      (AtlasChart.field c (coord5ToEuc5 u) p) =
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x u := by
  intro c p
  apply tangentSpace_eq_of_model_eq
  have hc := endSheetOpenPartialHomeo_mem_maximalAtlas S q hq
  have hp_src : p ∈ c.source := by
    rw [show c.source = endSheet S q from rfl]
    exact endSheetChart_mem S q hq hx
  have hcp : c p = coord5ToEuc5 x := by
    change coord5ToEuc5 (S.endChartInv (covProjM S (endSheetChart S q hq x))) = coord5ToEuc5 x
    rw [endSheetChart_left_inv S q hq hx]
  have hev : ((S.endChart ∘ coord5ToEuc5.symm) ∘ c) =ᶠ[𝓝 p] covProjM S := by
    filter_upwards [c.open_source.mem_nhds hp_src] with w hw
    simp only [Function.comp_apply, c, endSheetOpenPartialHomeo_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    exact S.endChart_right_inv (covProjM S w) (SubgroupCover.proj_mem_of_mem_basicOpen hw)
  have hmd_c : MDifferentiableAt 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) c p :=
    (contMDiffAt_of_mem_maximalAtlas hc hp_src).mdifferentiableAt (by simp)
  have hmd_inv : MDifferentiableAt 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5)
      (S.endChart ∘ coord5ToEuc5.symm) (c p) := by
    have h1 : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ S.endChart (coord5ToEuc5.symm (c p)) := by
      rw [hcp, coord5ToEuc5.symm_apply_apply]
      exact S.endChart_smooth.contMDiffAt ((isOpen_endDomain S.R_end).mem_nhds hx)
    exact (h1.comp (c p) coord5ToEuc5.symm.contDiff.contMDiff.contMDiffAt).mdifferentiableAt
      (by simp)
  have h1 := (mfderiv_eventuallyEq_model OrbitSpace.Model5 Coord5 hev
    (AtlasChart.field c (coord5ToEuc5 u) p)).symm
  have hch1 := mfderiv_comp_apply p hmd_inv hmd_c (AtlasChart.field c (coord5ToEuc5 u) p)
  have hpush : mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) c p
      (AtlasChart.field c (coord5ToEuc5 u) p) = coord5ToEuc5 u :=
    AtlasChart.push_field c hc (coord5ToEuc5 u) hp_src
  rw [hpush] at hch1
  have hpt : ∀ {y₁ y₂ : OrbitSpace.Model5} (hy : y₁ = y₂),
      (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (S.endChart ∘ coord5ToEuc5.symm) y₁
        (coord5ToEuc5 u) : Coord5) =
      (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (S.endChart ∘ coord5ToEuc5.symm) y₂
        (coord5ToEuc5 u) : Coord5) := by
    rintro _ _ rfl; rfl
  have h2 := mfderiv_comp_apply (coord5ToEuc5 x)
    ((S.endChart_smooth.contMDiffAt ((isOpen_endDomain S.R_end).mem_nhds hx)).mdifferentiableAt
      (by simp))
    ((coord5ToEuc5.symm.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) _) (coord5ToEuc5 u)
  have hsymm_d : mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) coord5ToEuc5.symm (coord5ToEuc5 x)
      (coord5ToEuc5 u) = u := by
    apply tangentSpace_eq_of_model_eq
    rw [mfderiv_eq_fderiv, coord5ToEuc5.symm.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    change coord5ToEuc5.symm (coord5ToEuc5 u) = u
    exact coord5ToEuc5.symm_apply_apply u
  have hpt2 : ∀ {z₁ z₂ : Coord5} (hz : z₁ = z₂),
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart z₁ u : Coord5) =
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart z₂ u : Coord5) := by
    rintro _ _ rfl; rfl
  rw [h1, congrArg (fun v : TangentSpace 𝓘(ℝ, Coord5) _ => (v : Coord5)) hch1,
    hpt hcp, congrArg (fun v : TangentSpace 𝓘(ℝ, Coord5) _ => (v : Coord5)) h2, hsymm_d,
    hpt2 (coord5ToEuc5.symm_apply_apply x)]

theorem endSheet_metricInChart_eq (S : SmoothVacuumBlackHoleExterior)
    (q : UnivCov S) (hq : covProj S q ∈ extEndSet S)
    {x : Coord5} (hx : x ∈ endDomain S.R_end) (u v : Coord5) :
    AtlasChart.metricInChart (gCov S).toPseudoRiemannianMetric (endSheetOpenPartialHomeo S q hq)
      (coord5ToEuc5 x) (coord5ToEuc5 u) (coord5ToEuc5 v) =
    endMetricBilin S x u v := by
  let c := endSheetOpenPartialHomeo S q hq
  let p := endSheetChart S q hq x
  have hsymm_p : c.symm (coord5ToEuc5 x) = p := by
    change endSheetChart S q hq (coord5ToEuc5.symm (coord5ToEuc5 x)) = p
    rw [coord5ToEuc5.symm_apply_apply]
  change (gCov S).form (c.symm (coord5ToEuc5 x))
    (AtlasChart.field c (coord5ToEuc5 u) (c.symm (coord5ToEuc5 x)))
    (AtlasChart.field c (coord5ToEuc5 v) (c.symm (coord5ToEuc5 x))) = endMetricBilin S x u v
  rw [hsymm_p, covProjM_metric_isometry,
    mfderiv_covProjM_endSheetField S q hq hx u,
    mfderiv_covProjM_endSheetField S q hq hx v,
    covProjM_endSheetChart S q hq hx]
  rfl

/-- Asymptotic radius threshold `R_good S > max (2 * S.R_end + 1) 2` such that for all
`x : Coord5` with `R_good S / 2 ≤ spatialRadius x`:
1. `|endMetricComp S x i j - minkowski5 i j| ≤ 1 / 500` for all `i, j : Fin 5`
   (hence `|endMetricBilin S x u v - minkBilin5 u v| ≤ (1 / 100) * norm2Coord5 u * norm2Coord5 v`);
2. `‖fderiv ℝ (fun z => endMetricComp S z i j) x‖ ≤ (1 / 50000) / spatialRadius x` for all `i, j`. -/
theorem exists_asymptotic_good_radius (S : SmoothVacuumBlackHoleExterior) :
    ∃ R_good : ℝ,
      2 * S.R_end + 2 < R_good ∧
      (∀ x : Coord5, R_good / 2 ≤ spatialRadius x →
        ∀ i j : Fin 5, |endMetricComp S x i j - minkowski5 i j| ≤ 1 / 500) ∧
      (∀ x : Coord5, R_good / 2 ≤ spatialRadius x →
        ∀ i j : Fin 5,
          ‖fderiv ℝ (fun z => endMetricComp S z i j) x‖ ≤
            (1 / 50000) / spatialRadius x) := by
  have hdec0 : ∀ p : Fin 5 × Fin 5, ∃ C : ℝ, ∀ x : Coord5, S.R_end < spatialRadius x →
      |endMetricComp S x p.1 p.2 - minkowski5 p.1 p.2| ≤
        C * (spatialRadius x) ^ (-S.α_decay) := by
    intro ⟨i, j⟩
    obtain ⟨C, hC⟩ := S.endChart_decay i j 0
    refine ⟨C, fun x hx => ?_⟩
    have h := hC x hx
    simp only [Nat.cast_zero, sub_zero, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      LinearIsometryEquiv.norm_map, Real.norm_eq_abs] at h
    exact h
  have hdec1 : ∀ p : Fin 5 × Fin 5, ∃ C : ℝ, ∀ x : Coord5, S.R_end < spatialRadius x →
      ‖fderiv ℝ (fun z => endMetricComp S z p.1 p.2) x‖ ≤
        C * (spatialRadius x) ^ (-S.α_decay - 1) := by
    intro ⟨i, j⟩
    obtain ⟨C, hC⟩ := S.endChart_decay i j 1
    refine ⟨C, fun x hx => ?_⟩
    have h := hC x hx
    simp only [Nat.cast_one] at h
    let g_ij : Coord5 → ℝ := fun z => endMetricComp S z i j - minkowski5 i j
    change ‖iteratedFDeriv ℝ 1 g_ij x‖ ≤ C * (spatialRadius x) ^ (-S.α_decay - 1) at h
    have heq_n : ‖fderiv ℝ g_ij x‖ = ‖iteratedFDeriv ℝ 1 g_ij x‖ := by
      have h0 : ‖iteratedFDeriv ℝ 0 (fderiv ℝ g_ij) x‖ = ‖fderiv ℝ g_ij x‖ := by
        simp [iteratedFDeriv_zero_eq_comp]
      rw [← h0, norm_iteratedFDeriv_fderiv]
    have hf : fderiv ℝ g_ij x = fderiv ℝ (fun z => endMetricComp S z i j) x :=
      fderiv_sub_const (minkowski5 i j)
    rwa [← heq_n, hf] at h
  choose C₀ hC₀ using hdec0
  choose C₁ hC₁ using hdec1
  let M₀ : ℝ := ∑ p : Fin 5 × Fin 5, |C₀ p|
  let M₁ : ℝ := ∑ p : Fin 5 × Fin 5, |C₁ p|
  have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun p _ => abs_nonneg _
  have hM₁_nn : 0 ≤ M₁ := Finset.sum_nonneg fun p _ => abs_nonneg _
  have hC₀_le : ∀ p : Fin 5 × Fin 5, C₀ p ≤ M₀ := fun p =>
    (le_abs_self (C₀ p)).trans
      (Finset.single_le_sum (fun q _ => abs_nonneg (C₀ q)) (Finset.mem_univ p))
  have hC₁_le : ∀ p : Fin 5 × Fin 5, C₁ p ≤ M₁ := fun p =>
    (le_abs_self (C₁ p)).trans
      (Finset.single_le_sum (fun q _ => abs_nonneg (C₁ q)) (Finset.mem_univ p))
  let r_min : ℝ := max (S.R_end + 2) (max (500 * M₀ + 1) (50000 * M₁ + 1))
  refine ⟨2 * r_min, ?_, ?_, ?_⟩
  · have : S.R_end + 2 ≤ r_min := le_max_left _ _
    linarith
  · intro x hx i j
    have hr_ge : r_min ≤ spatialRadius x := by linarith
    have hr_end : S.R_end < spatialRadius x := by
      have : S.R_end + 2 ≤ r_min := le_max_left _ _
      linarith
    have hr1 : 1 ≤ spatialRadius x := by
      have : S.R_end + 2 ≤ r_min := le_max_left _ _
      linarith [S.R_end_pos]
    have hr_pos : 0 < spatialRadius x := lt_of_lt_of_le zero_lt_one hr1
    have hbd := hC₀ (i, j) x hr_end
    have hexp : (spatialRadius x) ^ (-S.α_decay) ≤ (spatialRadius x)⁻¹ := by
      calc (spatialRadius x) ^ (-S.α_decay)
          ≤ (spatialRadius x) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hr1 (by linarith [S.α_decay_ge])
        _ = (spatialRadius x)⁻¹ := Real.rpow_neg_one _
    have hM_bound : 500 * M₀ + 1 ≤ spatialRadius x :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hr_ge
    calc |endMetricComp S x i j - minkowski5 i j|
        ≤ C₀ (i, j) * (spatialRadius x) ^ (-S.α_decay) := hbd
      _ ≤ M₀ * (spatialRadius x) ^ (-S.α_decay) := by
          have hpow_nn : 0 ≤ (spatialRadius x) ^ (-S.α_decay) := Real.rpow_nonneg hr_pos.le _
          exact mul_le_mul_of_nonneg_right (hC₀_le (i, j)) hpow_nn
      _ ≤ M₀ * (spatialRadius x)⁻¹ := mul_le_mul_of_nonneg_left hexp hM₀_nn
      _ = M₀ / spatialRadius x := div_eq_mul_inv _ _ |>.symm
      _ ≤ 1 / 500 := by
          rw [div_le_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 500)]
          linarith
  · intro x hx i j
    have hr_ge : r_min ≤ spatialRadius x := by linarith
    have hr_end : S.R_end < spatialRadius x := by
      have : S.R_end + 2 ≤ r_min := le_max_left _ _
      linarith
    have hr1 : 1 ≤ spatialRadius x := by
      have : S.R_end + 2 ≤ r_min := le_max_left _ _
      linarith [S.R_end_pos]
    have hr_pos : 0 < spatialRadius x := lt_of_lt_of_le zero_lt_one hr1
    have hbd := hC₁ (i, j) x hr_end
    have hexp : (spatialRadius x) ^ (-S.α_decay - 1) ≤ (spatialRadius x)⁻¹ * (spatialRadius x)⁻¹ := by
      calc (spatialRadius x) ^ (-S.α_decay - 1)
          ≤ (spatialRadius x) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hr1 (by linarith [S.α_decay_ge])
        _ = ((spatialRadius x) ^ (2 : ℕ))⁻¹ := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_pos.le,
              Real.rpow_natCast]
        _ = (spatialRadius x)⁻¹ * (spatialRadius x)⁻¹ := by ring
    have hM_bound : 50000 * M₁ + 1 ≤ spatialRadius x :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hr_ge
    calc ‖fderiv ℝ (fun z => endMetricComp S z i j) x‖
        ≤ C₁ (i, j) * (spatialRadius x) ^ (-S.α_decay - 1) := hbd
      _ ≤ M₁ * (spatialRadius x) ^ (-S.α_decay - 1) := by
          have hpow_nn : 0 ≤ (spatialRadius x) ^ (-S.α_decay - 1) := Real.rpow_nonneg hr_pos.le _
          exact mul_le_mul_of_nonneg_right (hC₁_le (i, j)) hpow_nn
      _ ≤ M₁ * ((spatialRadius x)⁻¹ * (spatialRadius x)⁻¹) :=
          mul_le_mul_of_nonneg_left hexp hM₁_nn
      _ = (M₁ / spatialRadius x) / spatialRadius x := by field_simp [hr_pos.ne']
      _ ≤ (1 / 50000) / spatialRadius x := by
          apply div_le_div_of_nonneg_right _ hr_pos.le
          rw [div_le_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 50000)]
          linarith

theorem endMetricBilin_approx (S : SmoothVacuumBlackHoleExterior) {x : Coord5}
    (hcomp : ∀ i j : Fin 5, |endMetricComp S x i j - minkowski5 i j| ≤ 1 / 500)
    (u v : Coord5) :
    |endMetricBilin S x u v - minkBilin5 u v| ≤
      (1 / 100) * norm2Coord5 u * norm2Coord5 v := by
  rw [endMetricBilin_expand, minkBilin5_expand]
  simp_rw [← Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin 5, ∑ j : Fin 5,
      (u i * v j * endMetricComp S x i j - u i * v j * minkowski5 i j) =
      ∑ i : Fin 5, ∑ j : Fin 5,
        (u i * v j) * (endMetricComp S x i j - minkowski5 i j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  calc |∑ i : Fin 5, ∑ j : Fin 5, (u i * v j) * (endMetricComp S x i j - minkowski5 i j)|
      ≤ ∑ i : Fin 5, |∑ j : Fin 5, (u i * v j) * (endMetricComp S x i j - minkowski5 i j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 5, ∑ j : Fin 5, |(u i * v j) * (endMetricComp S x i j - minkowski5 i j)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 5, ∑ j : Fin 5, (|u i| * |v j|) * (1 / 500) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hcomp i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (1 / 500) * ((∑ i : Fin 5, |u i|) * (∑ j : Fin 5, |v j|)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ (1 / 500) * (5 * norm2Coord5 u * norm2Coord5 v) :=
        mul_le_mul_of_nonneg_left (sum_abs_mul_sum_abs_le_five u v) (by norm_num)
    _ = (1 / 100) * norm2Coord5 u * norm2Coord5 v := by ring

/-! ## Section 2: Lemma 0 — Closedness of `{r ≥ R}` in `S.exterior` and in `endSheet S q` -/

theorem endChart_T_eq (S : SmoothVacuumBlackHoleExterior) {x : Coord5}
    (hx : x ∈ endDomain S.R_end) :
    S.T (S.endChart x) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x (Pi.single 0 1) := by
  apply tangentSpace_eq_of_model_eq
  rw [S.T_gen (S.endChart x)]
  have hev : (fun s : ℝ => S.stationFlow s (S.endChart x)) =ᶠ[𝓝 (0 : ℝ)]
      (S.endChart ∘ fun s : ℝ => timeShift5 s x) :=
    Filter.Eventually.of_forall fun s => (S.endChart_station s x hx).symm
  have hmf := mfderiv_eventuallyEq_model ℝ Coord5 hev (1 : ℝ)
  have hshift_hd : HasDerivAt (fun s : ℝ => timeShift5 s x) (Pi.single 0 1) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) x).add
      ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single 0 (1 : ℝ) : Coord5))
    rw [zero_add, one_smul] at h
    exact h
  have hx0 : timeShift5 0 x = x := by ext i; simp [timeShift5]
  have hend_md : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (timeShift5 0 x) := by
    rw [hx0]
    exact (S.endChart_smooth.contMDiffAt ((isOpen_endDomain S.R_end).mem_nhds hx)).mdifferentiableAt
      (by simp)
  have hch := mfderiv_comp_apply (0 : ℝ) hend_md hshift_hd.differentiableAt.mdifferentiableAt (1 : ℝ)
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s : ℝ => timeShift5 s x) 0 (1 : ℝ) =
      (Pi.single 0 1 : TangentSpace 𝓘(ℝ, Coord5) (timeShift5 0 x)) :=
    tangentSpace_eq_of_model_eq (mfderiv_real_to_coord5 hshift_hd)
  rw [h1] at hch
  have hpt : ∀ {y₁ y₂ : Coord5} (hy : y₁ = y₂),
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y₁ (Pi.single 0 1) : Coord5) =
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y₂ (Pi.single 0 1) : Coord5) := by
    rintro _ _ rfl; rfl
  exact hmf.trans ((congrArg (fun w : TangentSpace 𝓘(ℝ, Coord5) _ => (w : Coord5)) hch).trans
    (hpt hx0))

private theorem endChart_Φ₁_eq (S : SmoothVacuumBlackHoleExterior) {x : Coord5}
    (hx : x ∈ endDomain S.R_end) :
    S.Φ₁ (S.endChart x) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x ![0, -x 2, x 1, 0, 0] := by
  apply tangentSpace_eq_of_model_eq
  rw [S.Φ₁_gen (S.endChart x)]
  have hev : (fun θ : ℝ => S.axialFlow θ 0 (S.endChart x)) =ᶠ[𝓝 (0 : ℝ)]
      (S.endChart ∘ fun θ : ℝ => axialRot5 θ 0 x) :=
    Filter.Eventually.of_forall fun θ => (S.endChart_axial θ 0 x hx).symm
  have hmf := mfderiv_eventuallyEq_model ℝ Coord5 hev (1 : ℝ)
  have hrot_hd : HasDerivAt (fun θ : ℝ => axialRot5 θ 0 x) ![0, -x 2, x 1, 0, 0] 0 := by
    refine hasDerivAt_coord5 fun i => ?_
    fin_cases i
    · simpa [axialRot5] using hasDerivAt_const (0 : ℝ) (x 0)
    · have h := ((Real.hasDerivAt_cos 0).mul_const (x 1)).sub
        ((Real.hasDerivAt_sin 0).mul_const (x 2))
      simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, one_mul, zero_sub] at h
      exact h
    · have h := ((Real.hasDerivAt_sin 0).mul_const (x 1)).add
        ((Real.hasDerivAt_cos 0).mul_const (x 2))
      simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, one_mul, add_zero] at h
      exact h
    · simpa [axialRot5, Real.cos_zero, Real.sin_zero] using hasDerivAt_const (0 : ℝ) (x 3)
    · simpa [axialRot5, Real.cos_zero, Real.sin_zero] using hasDerivAt_const (0 : ℝ) (x 4)
  have hx0 : axialRot5 0 0 x = x := by
    ext i; fin_cases i <;> simp [axialRot5, Real.cos_zero, Real.sin_zero]
  have hend_md : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (axialRot5 0 0 x) := by
    rw [hx0]
    exact (S.endChart_smooth.contMDiffAt ((isOpen_endDomain S.R_end).mem_nhds hx)).mdifferentiableAt
      (by simp)
  have hch := mfderiv_comp_apply (0 : ℝ) hend_md hrot_hd.differentiableAt.mdifferentiableAt (1 : ℝ)
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => axialRot5 θ 0 x) 0 (1 : ℝ) =
      (![0, -x 2, x 1, 0, 0] : TangentSpace 𝓘(ℝ, Coord5) (axialRot5 0 0 x)) :=
    tangentSpace_eq_of_model_eq (mfderiv_real_to_coord5 hrot_hd)
  rw [h1] at hch
  have hpt : ∀ {y₁ y₂ : Coord5} (hy : y₁ = y₂),
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y₁ ![0, -x 2, x 1, 0, 0] : Coord5) =
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y₂ ![0, -x 2, x 1, 0, 0] : Coord5) := by
    rintro _ _ rfl; rfl
  exact hmf.trans ((congrArg (fun w : TangentSpace 𝓘(ℝ, Coord5) _ => (w : Coord5)) hch).trans
    (hpt hx0))

private theorem endChart_Φ₂_eq (S : SmoothVacuumBlackHoleExterior) {x : Coord5}
    (hx : x ∈ endDomain S.R_end) :
    S.Φ₂ (S.endChart x) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x ![0, 0, 0, -x 4, x 3] := by
  apply tangentSpace_eq_of_model_eq
  rw [S.Φ₂_gen (S.endChart x)]
  have hev : (fun θ : ℝ => S.axialFlow 0 θ (S.endChart x)) =ᶠ[𝓝 (0 : ℝ)]
      (S.endChart ∘ fun θ : ℝ => axialRot5 0 θ x) :=
    Filter.Eventually.of_forall fun θ => (S.endChart_axial 0 θ x hx).symm
  have hmf := mfderiv_eventuallyEq_model ℝ Coord5 hev (1 : ℝ)
  have hrot_hd : HasDerivAt (fun θ : ℝ => axialRot5 0 θ x) ![0, 0, 0, -x 4, x 3] 0 := by
    refine hasDerivAt_coord5 fun i => ?_
    fin_cases i
    · simpa [axialRot5] using hasDerivAt_const (0 : ℝ) (x 0)
    · simpa [axialRot5, Real.cos_zero, Real.sin_zero] using hasDerivAt_const (0 : ℝ) (x 1)
    · simpa [axialRot5, Real.cos_zero, Real.sin_zero] using hasDerivAt_const (0 : ℝ) (x 2)
    · have h := ((Real.hasDerivAt_cos 0).mul_const (x 3)).sub
        ((Real.hasDerivAt_sin 0).mul_const (x 4))
      simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, one_mul, zero_sub] at h
      exact h
    · have h := ((Real.hasDerivAt_sin 0).mul_const (x 3)).add
        ((Real.hasDerivAt_cos 0).mul_const (x 4))
      simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, one_mul, add_zero] at h
      exact h
  have hx0 : axialRot5 0 0 x = x := by
    ext i; fin_cases i <;> simp [axialRot5, Real.cos_zero, Real.sin_zero]
  have hend_md : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (axialRot5 0 0 x) := by
    rw [hx0]
    exact (S.endChart_smooth.contMDiffAt ((isOpen_endDomain S.R_end).mem_nhds hx)).mdifferentiableAt
      (by simp)
  have hch := mfderiv_comp_apply (0 : ℝ) hend_md hrot_hd.differentiableAt.mdifferentiableAt (1 : ℝ)
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => axialRot5 0 θ x) 0 (1 : ℝ) =
      (![0, 0, 0, -x 4, x 3] : TangentSpace 𝓘(ℝ, Coord5) (axialRot5 0 0 x)) :=
    tangentSpace_eq_of_model_eq (mfderiv_real_to_coord5 hrot_hd)
  rw [h1] at hch
  have hpt : ∀ {y₁ y₂ : Coord5} (hy : y₁ = y₂),
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y₁ ![0, 0, 0, -x 4, x 3] : Coord5) =
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y₂ ![0, 0, 0, -x 4, x 3] : Coord5) := by
    rintro _ _ rfl; rfl
  exact hmf.trans ((congrArg (fun w : TangentSpace 𝓘(ℝ, Coord5) _ => (w : Coord5)) hch).trans
    (hpt hx0))

/-- Global axial Killing norm `φ_ax(p) = g(Φ₁, Φ₁) + g(Φ₂, Φ₂)` on `S.M`. -/
def axialNormSum (S : SmoothVacuumBlackHoleExterior) (p : S.M) : ℝ :=
  S.g.form p (S.Φ₁ p) (S.Φ₁ p) + S.g.form p (S.Φ₂ p) (S.Φ₂ p)

theorem continuous_axialNormSum (S : SmoothVacuumBlackHoleExterior) :
    Continuous (axialNormSum S) := by
  have h1 : Continuous (fun p : S.M => S.g.form p (S.Φ₁ p) (S.Φ₁ p)) :=
    S.g.toPseudoRiemannianMetric.continuous_pair continuous_id
      (Φ₁_smooth S).continuous (Φ₁_smooth S).continuous
  have h2 : Continuous (fun p : S.M => S.g.form p (S.Φ₂ p) (S.Φ₂ p)) :=
    S.g.toPseudoRiemannianMetric.continuous_pair continuous_id
      (Φ₂_smooth S).continuous (Φ₂_smooth S).continuous
  exact h1.add h2

theorem isClosed_endChart_slice_ge (S : SmoothVacuumBlackHoleExterior) {R : ℝ}
    (hR : S.R_end < R) :
    IsClosed (S.endChart '' {y : Coord5 | y 0 = 0 ∧ R ≤ spatialRadius y}) := by
  obtain ⟨R_good, hRg_gt, hRg_comp, _⟩ := exists_asymptotic_good_radius S
  let A := S.endChart '' {y : Coord5 | y 0 = 0 ∧ R ≤ spatialRadius y}
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro z hz_not
  let M_val : ℝ := axialNormSum S z + 1
  let U₁ : Set S.M := {p : S.M | axialNormSum S p < M_val}
  have hU₁_open : IsOpen U₁ := isOpen_lt (continuous_axialNormSum S) continuous_const
  have hz_U₁ : z ∈ U₁ := by change axialNormSum S z < axialNormSum S z + 1; linarith
  let R_top : ℝ := max R (max (R_good / 2) (Real.sqrt (2 * |M_val|) + 1))
  -- For `y` with `y 0 = 0`, `R ≤ spatialRadius y`, and `S.endChart y ∈ U₁`, `spatialRadius y ≤ R_top`
  have hbound : ∀ y : Coord5, y 0 = 0 → R ≤ spatialRadius y → S.endChart y ∈ U₁ →
      spatialRadius y ≤ R_top := by
    intro y _ hyR hyU
    by_contra hgt
    push Not at hgt
    have hr_good : R_good / 2 ≤ spatialRadius y :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hgt.le
    have hy_end : y ∈ endDomain S.R_end := lt_of_lt_of_le hR hyR
    have hcomp := hRg_comp y hr_good
    let v₁ : Coord5 := ![0, -y 2, y 1, 0, 0]
    let v₂ : Coord5 := ![0, 0, 0, -y 4, y 3]
    have hv₁_sq : (norm2Coord5 v₁) ^ 2 = y 1 ^ 2 + y 2 ^ 2 := by
      rw [norm2Coord5_sq, Fin.sum_univ_five]
      simp [v₁]; ring
    have hv₂_sq : (norm2Coord5 v₂) ^ 2 = y 3 ^ 2 + y 4 ^ 2 := by
      rw [norm2Coord5_sq, Fin.sum_univ_five]
      simp [v₂]; ring
    have hmink₁ : minkBilin5 v₁ v₁ = y 1 ^ 2 + y 2 ^ 2 := by
      simp [minkBilin5, v₁]; ring
    have hmink₂ : minkBilin5 v₂ v₂ = y 3 ^ 2 + y 4 ^ 2 := by
      simp [minkBilin5, v₂]; ring
    have hap₁ := (abs_sub_le_iff.mp (endMetricBilin_approx S hcomp v₁ v₁)).2
    have hap₂ := (abs_sub_le_iff.mp (endMetricBilin_approx S hcomp v₂ v₂)).2
    have hφ_eq : axialNormSum S (S.endChart y) =
        endMetricBilin S y v₁ v₁ + endMetricBilin S y v₂ v₂ := by
      dsimp only [axialNormSum, endMetricBilin]
      rw [endChart_Φ₁_eq S hy_end, endChart_Φ₂_eq S hy_end]
    have hr_sq : (spatialRadius y) ^ 2 = y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 := by
      unfold spatialRadius
      exact Real.sq_sqrt (by positivity)
    have hφ_lb : (1 / 2) * (spatialRadius y) ^ 2 ≤ axialNormSum S (S.endChart y) := by
      rw [hφ_eq, hr_sq]
      nlinarith [hap₁, hap₂, hv₁_sq, hv₂_sq, hmink₁, hmink₂]
    have hrt_lt : Real.sqrt (2 * |M_val|) + 1 < spatialRadius y :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hgt
    have hsq_gt : 2 * |M_val| < (spatialRadius y) ^ 2 := by
      have h1 : Real.sqrt (2 * |M_val|) < spatialRadius y := by
        linarith [Real.sqrt_nonneg (2 * |M_val|)]
      calc 2 * |M_val|
          = (Real.sqrt (2 * |M_val|)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ < (spatialRadius y) ^ 2 := by
            nlinarith [Real.sqrt_nonneg (2 * |M_val|)]
    have hlt_M : axialNormSum S (S.endChart y) < M_val := hyU
    have hle_abs : M_val ≤ |M_val| := le_abs_self M_val
    linarith
  let K : Set Coord5 := {y : Coord5 | y 0 = 0 ∧ R ≤ spatialRadius y ∧ spatialRadius y ≤ R_top}
  have hK_closed : IsClosed K :=
    (isClosed_eq (continuous_apply 0) continuous_const).inter
      ((isClosed_le continuous_const continuous_spatialRadius).inter
        (isClosed_le continuous_spatialRadius continuous_const))
  have hK_sub_ball : K ⊆ Metric.closedBall (0 : Coord5) R_top := by
    intro y hy
    have hRtop_nn : 0 ≤ R_top :=
      (S.R_end_pos.le.trans hR.le).trans (le_max_left _ _)
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hRtop_nn]
    intro i
    rw [Real.norm_eq_abs]
    have hr_sq : y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 ≤ R_top ^ 2 := by
      have h1 : (spatialRadius y) ^ 2 = y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 := by
        unfold spatialRadius; exact Real.sq_sqrt (by positivity)
      have hnn : 0 ≤ spatialRadius y := Real.sqrt_nonneg _
      nlinarith [hy.2.2]
    fin_cases i
    · change |y 0| ≤ R_top; rw [hy.1, abs_zero]; exact hRtop_nn
    · change |y 1| ≤ R_top
      exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (y 2), sq_nonneg (y 3), sq_nonneg (y 4)]) hRtop_nn)
    · change |y 2| ≤ R_top
      exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (y 1), sq_nonneg (y 3), sq_nonneg (y 4)]) hRtop_nn)
    · change |y 3| ≤ R_top
      exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 4)]) hRtop_nn)
    · change |y 4| ≤ R_top
      exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]) hRtop_nn)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : Coord5) R_top).of_isClosed_subset hK_closed hK_sub_ball
  have hK_end : K ⊆ endDomain S.R_end := fun y hy => lt_of_lt_of_le hR hy.2.1
  have hAK_closed : IsClosed (S.endChart '' K) :=
    (hK_compact.image_of_continuousOn (S.endChart_smooth.continuousOn.mono hK_end)).isClosed
  have hz_not_AK : z ∉ S.endChart '' K := by
    rintro ⟨y, hy, rfl⟩
    exact hz_not ⟨y, ⟨hy.1, hy.2.1⟩, rfl⟩
  refine ⟨U₁ \ (S.endChart '' K), ?_, hU₁_open.sdiff hAK_closed, ⟨hz_U₁, hz_not_AK⟩⟩
  intro p ⟨hpU, hp_not_AK⟩ hpA
  rcases hpA with ⟨y, ⟨hy0, hyR⟩, rfl⟩
  exact hp_not_AK ⟨y, ⟨hy0, hyR, hbound y hy0 hyR hpU⟩, rfl⟩

theorem isClosed_exterior_end_ge (S : SmoothVacuumBlackHoleExterior) {R : ℝ}
    (hR : S.R_end < R) :
    IsClosed {p : S.exterior | p.1 ∈ S.endChart '' {x : Coord5 | R ≤ spatialRadius x}} := by
  let A := S.endChart '' {y : Coord5 | y 0 = 0 ∧ R ≤ spatialRadius y}
  let f : S.exterior → S.M := fun p => S.sliceMarking.map (sliceProj S p.1)
  have hf_cont : Continuous f :=
    S.sliceMarking.embedded.contMDiff.continuous.comp
      (continuousOn_iff_continuous_domRestrict.mp (sliceProj_smoothOn S).continuousOn)
  have hEq : {p : S.exterior | p.1 ∈ S.endChart '' {x : Coord5 | R ≤ spatialRadius x}} =
      f ⁻¹' A := by
    ext ⟨p, hp⟩
    change p ∈ S.endChart '' {x : Coord5 | R ≤ spatialRadius x} ↔
      S.sliceMarking.map (sliceProj S p) ∈ A
    constructor
    · rintro ⟨x, hxR, rfl⟩
      have hx_end : x ∈ endDomain S.R_end := lt_of_lt_of_le hR hxR
      let y : Coord5 := timeShift5 (-x 0) x
      have hy0 : y 0 = 0 := by simp [y, timeShift5]
      have hyr : spatialRadius y = spatialRadius x := spatialRadius_timeShift5 (-x 0) x
      have hy_end : y ∈ endDomain S.R_end := by
        change S.R_end < spatialRadius y; rw [hyr]; exact hx_end
      have hy_slice : S.endChart y ∈ S.slice ∩ S.exterior := by
        have h1 : S.endChart y ∈ S.slice ∩ S.endRegion := by
          change S.endChart y ∈ S.slice ∩ endRegionOf S.endChart S.R_end
          rw [S.slice_end_compat]
          exact ⟨y, ⟨hy_end, hy0⟩, rfl⟩
        exact ⟨h1.1, endRegion_subset_exterior S h1.2⟩
      obtain ⟨q, hq⟩ := S.sliceMarking_range.symm ▸ hy_slice
      have hxy : timeShift5 (x 0) y = x := by
        ext i; simp [y, timeShift5]
      have hflow : sliceFlow S (x 0, q) = S.endChart x := by
        dsimp only [sliceFlow]
        rw [hq, ← S.endChart_station (x 0) y hy_end, hxy]
      have hproj : sliceProj S (S.endChart x) = q := by
        have h1 := sliceFlowInv_sliceFlow S (x 0, q)
        rw [hflow] at h1
        exact congrArg Prod.snd h1
      rw [hproj, hq]
      exact ⟨y, ⟨hy0, hyr.symm ▸ hxR⟩, rfl⟩
    · rintro ⟨y, ⟨hy0, hyR⟩, hpy⟩
      have hy_end : y ∈ endDomain S.R_end := lt_of_lt_of_le hR hyR
      have hp_eq : sliceFlow S (sliceFlowInv S p) = p := sliceFlow_sliceFlowInv S hp
      have hfl_eq : sliceFlow S (sliceFlowInv S p) =
          S.endChart (timeShift5 (sliceTime S p) y) := by
        change S.stationFlow (sliceTime S p) (S.sliceMarking.map (sliceProj S p)) = _
        rw [← hpy, ← S.endChart_station (sliceTime S p) y hy_end]
      refine ⟨timeShift5 (sliceTime S p) y, ?_, hfl_eq.symm.trans hp_eq⟩
      change R ≤ spatialRadius _
      rw [spatialRadius_timeShift5]; exact hyR
  rw [hEq]
  exact (isClosed_endChart_slice_ge S hR).preimage hf_cont

/-- **Lemma 0 on `UnivCov S`**: for every `R > S.R_end` and asymptotic end sheet `endSheet S q`
(`hq : covProj S q ∈ extEndSet S`), `endSheetChart S q hq '' {x : Coord5 | R ≤ spatialRadius x}`
is closed in `UnivCov S`. -/
theorem isClosed_endSheet_ge (S : SmoothVacuumBlackHoleExterior)
    (q : UnivCov S) (hq : covProj S q ∈ extEndSet S) {R : ℝ} (hR : S.R_end < R) :
    IsClosed (endSheetChart S q hq '' {x : Coord5 | R ≤ spatialRadius x}) := by
  let E_R : Set S.exterior :=
    {p : S.exterior | p.1 ∈ S.endChart '' {x : Coord5 | R ≤ spatialRadius x}}
  let C_all : Set (UnivCov S) := covProj S ⁻¹' E_R
  have hC_closed : IsClosed C_all :=
    (isClosed_exterior_end_ge S hR).preimage (continuous_covProj S)
  have hF_char : endSheetChart S q hq '' {x : Coord5 | R ≤ spatialRadius x} =
      endSheet S q ∩ C_all := by
    ext w
    constructor
    · rintro ⟨x, hxR, rfl⟩
      have hx_end : x ∈ endDomain S.R_end := lt_of_lt_of_le hR hxR
      exact ⟨endSheetChart_mem S q hq hx_end,
        ⟨x, hxR, (covProjM_endSheetChart S q hq hx_end).symm⟩⟩
    · rintro ⟨hw_sheet, ⟨x, hxR, hwx⟩⟩
      have hx_end : x ∈ endDomain S.R_end := lt_of_lt_of_le hR hxR
      change S.endChart x = covProjM S w at hwx
      have hx_inv : S.endChartInv (covProjM S w) = x := by
        rw [← hwx]
        exact S.endChart_left_inv x hx_end
      refine ⟨x, hxR, ?_⟩
      rw [← hx_inv]
      exact (endSheetChart_right_inv S q hq hw_sheet).1
  rw [← closure_subset_iff_isClosed]
  intro w hw_cl
  have hw_C : w ∈ C_all :=
    hC_closed.closure_subset (closure_mono (by rw [hF_char]; exact inter_subset_right) hw_cl)
  have hw_end : covProj S w ∈ extEndSet S := by
    rcases hw_C with ⟨x, hxR, hwx⟩
    exact ⟨x, lt_of_lt_of_le hR hxR, hwx⟩
  obtain ⟨u, hu_w, hu_F⟩ := mem_closure_iff.mp hw_cl (endSheet S w) (isOpen_endSheet S hw_end)
    (mem_endSheet_self S hw_end)
  have hu_q : u ∈ endSheet S q := by
    rw [hF_char] at hu_F; exact hu_F.1
  have hsheet_eq : endSheet S w = endSheet S q :=
    (endSheet_eq_of_mem S hu_w).symm.trans (endSheet_eq_of_mem S hu_q)
  have hw_in_q : w ∈ endSheet S q := hsheet_eq ▸ mem_endSheet_self S hw_end
  rw [hF_char]
  exact ⟨hw_in_q, hw_C⟩

/-! ## Section 3: Lifted Stationary Flow Causality & Orbit Connectivity `(1.1)` on `endSheet S q` -/

theorem stationFlowCov_preserves_timeOrient (S : SmoothVacuumBlackHoleExterior)
    (s : ℝ) (q : UnivCov S) :
    (gCov S).form (stationFlowCov S s q)
      ((timeOrientCov S).field (stationFlowCov S s q))
      (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) (stationFlowCov S s) q
        ((timeOrientCov S).field q)) < 0 := by
  have hcomm : covProjM S ∘ stationFlowCov S s = S.stationFlow s ∘ covProjM S :=
    funext (covProjM_stationFlowCov S s)
  have hchain : mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) (stationFlowCov S s q)
      (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) (stationFlowCov S s) q
        ((timeOrientCov S).field q)) =
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) (covProjM S q)
      (S.timeOrient.field (covProjM S q)) := by
    have h1 := mfderiv_comp_apply q
      ((covProjM_contMDiff S).mdifferentiable (by simp) _)
      ((stationFlowCov_contMDiff_slice S s).mdifferentiable (by simp) _)
      ((timeOrientCov S).field q)
    have h2 := mfderiv_comp_apply q
      ((stationFlow_contMDiff S s).mdifferentiable (by simp) _)
      ((covProjM_contMDiff S).mdifferentiable (by simp) _)
      ((timeOrientCov S).field q)
    have hT : mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) q
        ((timeOrientCov S).field q) = S.timeOrient.field (covProjM S q) :=
      mfderiv_covProjM_pullFieldCov S S.timeOrient.field q
    rw [← h1, hcomm, h2, hT]
  rw [covProjM_metric_isometry]
  have hT2 : mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) (stationFlowCov S s q)
      ((timeOrientCov S).field (stationFlowCov S s q)) =
    S.timeOrient.field (S.stationFlow s (covProjM S q)) := by
    rw [show (timeOrientCov S).field (stationFlowCov S s q) =
      pullFieldCov S S.timeOrient.field (stationFlowCov S s q) from rfl,
      mfderiv_covProjM_pullFieldCov, covProjM_stationFlowCov]
  rw [hT2, hchain, covProjM_stationFlowCov]
  exact stationFlow_preserves_timeOrient S s (covProjM S q)

theorem stationFlowCov_preserves_futureCausalAt (S : SmoothVacuumBlackHoleExterior)
    (s : ℝ) (q : UnivCov S) (v : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) q)
    (hv : (gCov S).FutureCausalAt ((timeOrientCov S).field q) v) :
    (gCov S).FutureCausalAt ((timeOrientCov S).field (stationFlowCov S s q))
      (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) (stationFlowCov S s) q v) := by
  let f := stationFlowCov S s
  let w := mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) f q v
  let t₁ := mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) f q ((timeOrientCov S).field q)
  have hww : (gCov S).form (f q) w w ≤ 0 := by
    rw [stationFlowCov_isom]; exact hv.1
  have ht₁w : (gCov S).form (f q) t₁ w ≤ 0 := by
    rw [stationFlowCov_isom]; exact hv.2
  have ht₁t₁ : (gCov S).form (f q) t₁ t₁ < 0 := by
    rw [stationFlowCov_isom]; exact (timeOrientCov S).timelike q
  have hT_t₁ : (gCov S).form (f q) t₁ ((timeOrientCov S).field (f q)) < 0 := by
    rw [(gCov S).symmetric]; exact stationFlowCov_preserves_timeOrient S s q
  exact ⟨hww, (gCov S).future_pair_nonpos ht₁t₁
    ⟨((timeOrientCov S).timelike (f q)).le, hT_t₁.le⟩ ⟨hww, ht₁w⟩⟩

theorem stationFlowCov_preserves_chronological (S : SmoothVacuumBlackHoleExterior)
    (s : ℝ) {a b : UnivCov S} (h : (timeOrientCov S).Chronological a b) :
    (timeOrientCov S).Chronological (stationFlowCov S s a) (stationFlowCov S s b) := by
  induction h with
  | single hp =>
    rcases hp with ⟨c, htl⟩
    let c' : SmoothCurvePiece 𝓘(ℝ, OrbitSpace.Model5) (stationFlowCov S s a)
        (stationFlowCov S s _) :=
      { start := c.start
        finish := c.finish
        ordered := c.ordered
        curve := stationFlowCov S s ∘ c.curve
        start_eq := congrArg (stationFlowCov S s) c.start_eq
        finish_eq := congrArg (stationFlowCov S s) c.finish_eq
        smooth := fun t ht => (stationFlowCov_contMDiff_slice S s).contMDiffAt.comp t
          (c.smooth t ht) }
    refine TimeOrientation.TimelikePiece.chronological ⟨c',
      (stationFlowCov_contMDiff_slice S s).comp_contMDiffOn htl.1, fun t ht => ?_⟩
    have hvel : curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c'.curve t =
        mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) (stationFlowCov S s) (c.curve t)
          (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c.curve t) :=
      mfderiv_comp_apply t ((stationFlowCov_contMDiff_slice S s).mdifferentiable (by simp) _)
        ((c.smooth t ht).mdifferentiableAt (by simp)) (1 : ℝ)
    obtain ⟨h1, h2⟩ := htl.2 t ht
    have hv_ne : curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c.curve t ≠ 0 := by
      intro h0; rw [h0, map_zero] at h1; exact lt_irrefl 0 h1
    have hw_ne : curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c'.curve t ≠ 0 := by
      rw [hvel]
      intro h0
      have hinj : Function.Injective
          (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) (stationFlowCov S s) (c.curve t)) :=
        ((gCov S).toPseudoRiemannianMetric.mfderiv_isInvertible_of_metric_isometry
          (gCov S).toPseudoRiemannianMetric (stationFlowCov S s) rfl
          (fun r u v => (stationFlowCov_isom S s r u v).symm) _).injective
      exact hv_ne (hinj (h0.trans (map_zero _).symm))
    have hfc := stationFlowCov_preserves_futureCausalAt S s (c.curve t) _ ⟨h1.le, h2.le⟩
    rw [← hvel] at hfc
    have hnorm : (gCov S).form (c'.curve t)
        (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c'.curve t)
        (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c'.curve t) < 0 := by
      dsimp only [c', Function.comp_apply]
      rw [hvel, stationFlowCov_isom]
      exact h1
    exact ⟨hnorm, (gCov S).pair_neg_of_future ((timeOrientCov S).timelike _)
      ((timeOrientCov S).timelike _) ((timeOrientCov S).timelike _) hfc hw_ne⟩
  | tail _ hbc ih =>
    refine ih.trans ?_
    rcases hbc with ⟨c, htl⟩
    let c' : SmoothCurvePiece 𝓘(ℝ, OrbitSpace.Model5) (stationFlowCov S s _)
        (stationFlowCov S s _) :=
      { start := c.start
        finish := c.finish
        ordered := c.ordered
        curve := stationFlowCov S s ∘ c.curve
        start_eq := congrArg (stationFlowCov S s) c.start_eq
        finish_eq := congrArg (stationFlowCov S s) c.finish_eq
        smooth := fun t ht => (stationFlowCov_contMDiff_slice S s).contMDiffAt.comp t
          (c.smooth t ht) }
    refine TimeOrientation.TimelikePiece.chronological ⟨c',
      (stationFlowCov_contMDiff_slice S s).comp_contMDiffOn htl.1, fun t ht => ?_⟩
    have hvel : curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c'.curve t =
        mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) (stationFlowCov S s) (c.curve t)
          (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c.curve t) :=
      mfderiv_comp_apply t ((stationFlowCov_contMDiff_slice S s).mdifferentiable (by simp) _)
        ((c.smooth t ht).mdifferentiableAt (by simp)) (1 : ℝ)
    obtain ⟨h1, h2⟩ := htl.2 t ht
    have hv_ne : curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c.curve t ≠ 0 := by
      intro h0; rw [h0, map_zero] at h1; exact lt_irrefl 0 h1
    have hw_ne : curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c'.curve t ≠ 0 := by
      rw [hvel]
      intro h0
      have hinj : Function.Injective
          (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) (stationFlowCov S s) (c.curve t)) :=
        ((gCov S).toPseudoRiemannianMetric.mfderiv_isInvertible_of_metric_isometry
          (gCov S).toPseudoRiemannianMetric (stationFlowCov S s) rfl
          (fun r u v => (stationFlowCov_isom S s r u v).symm) _).injective
      exact hv_ne (hinj (h0.trans (map_zero _).symm))
    have hfc := stationFlowCov_preserves_futureCausalAt S s (c.curve t) _ ⟨h1.le, h2.le⟩
    rw [← hvel] at hfc
    have hnorm : (gCov S).form (c'.curve t)
        (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c'.curve t)
        (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c'.curve t) < 0 := by
      dsimp only [c', Function.comp_apply]
      rw [hvel, stationFlowCov_isom]
      exact h1
    exact ⟨hnorm, (gCov S).pair_neg_of_future ((timeOrientCov S).timelike _)
      ((timeOrientCov S).timelike _) ((timeOrientCov S).timelike _) hfc hw_ne⟩

theorem stationFlowCov_preserves_causal (S : SmoothVacuumBlackHoleExterior)
    (s : ℝ) {a b : UnivCov S} (h : (timeOrientCov S).Causal a b) :
    (timeOrientCov S).Causal (stationFlowCov S s a) (stationFlowCov S s b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    refine ih.trans (Relation.ReflTransGen.single ?_)
    rcases hbc with ⟨c, hc⟩
    let c' : SmoothCurvePiece 𝓘(ℝ, OrbitSpace.Model5) (stationFlowCov S s _)
        (stationFlowCov S s _) :=
      { start := c.start
        finish := c.finish
        ordered := c.ordered
        curve := stationFlowCov S s ∘ c.curve
        start_eq := congrArg (stationFlowCov S s) c.start_eq
        finish_eq := congrArg (stationFlowCov S s) c.finish_eq
        smooth := fun t ht => (stationFlowCov_contMDiff_slice S s).contMDiffAt.comp t
          (c.smooth t ht) }
    refine ⟨c', fun t ht => ?_⟩
    have hvel : curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c'.curve t =
        mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) (stationFlowCov S s) (c.curve t)
          (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c.curve t) :=
      mfderiv_comp_apply t ((stationFlowCov_contMDiff_slice S s).mdifferentiable (by simp) _)
        ((c.smooth t ht).mdifferentiableAt (by simp)) (1 : ℝ)
    obtain ⟨hfc, hnz⟩ := hc t ht
    refine ⟨?_, ?_⟩
    · rw [hvel]; exact stationFlowCov_preserves_futureCausalAt S s (c.curve t) _ hfc
    · rw [hvel]
      intro h0
      have hinj : Function.Injective
          (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) (stationFlowCov S s) (c.curve t)) :=
        ((gCov S).toPseudoRiemannianMetric.mfderiv_isInvertible_of_metric_isometry
          (gCov S).toPseudoRiemannianMetric (stationFlowCov S s) rfl
          (fun r u v => (stationFlowCov_isom S s r u v).symm) _).injective
      exact hnz (hinj (h0.trans (map_zero _).symm))

/-- Stationary orbit piece `τ ∈ [0, u] ↦ stationFlowCov S (τ - u) z` (`0 < u`) for `z` in an
asymptotic end sheet is future-timelike with proper time `u * √(-g(T, T)(covProjM S z))`. -/
theorem stationFlowCov_orbit_chronological_and_timeSeparation_lb
    (S : SmoothVacuumBlackHoleExterior) {p z : UnivCov S}
    (hz : covProj S z ∈ extEndSet S) {u : ℝ} (hu : 0 < u)
    (hcaus : (timeOrientCov S).Causal p (stationFlowCov S (-u) z)) :
    u * Real.sqrt (-S.g.form (covProjM S z) (S.T (covProjM S z)) (S.T (covProjM S z))) ≤
      (timeSeparation (timeOrientCov S) p z).toReal := by
  have hshift_sm : ContDiff ℝ ∞ (fun τ : ℝ => τ - u) := contDiff_id.sub contDiff_const
  let c : SmoothCurvePiece 𝓘(ℝ, OrbitSpace.Model5) (stationFlowCov S (-u) z) z :=
    { start := 0
      finish := u
      ordered := hu
      curve := fun τ => stationFlowCov S (τ - u) z
      start_eq := by simp
      finish_eq := by simp [stationFlowCov_zero]
      smooth := fun τ _ =>
        ((stationFlowCov_orbit_contMDiff S z).comp hshift_sm.contMDiff).contMDiffAt }
  have hvel_eq : ∀ τ : ℝ,
      curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c.curve τ =
        TCov S (stationFlowCov S (τ - u) z) := by
    intro τ
    have heq : c.curve = (fun s => stationFlowCov S s z) ∘ (fun r => r - u) := rfl
    unfold curveVelocity
    rw [heq, mfderiv_comp_apply τ
      ((stationFlowCov_orbit_contMDiff S z).mdifferentiable (by simp) _)
      (hshift_sm.contMDiff.mdifferentiable (by simp) _) (1 : ℝ)]
    have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r - u) τ (1 : ℝ) = (1 : ℝ) := by
      have hf : HasFDerivAt (fun r : ℝ => r - u) (ContinuousLinearMap.id ℝ ℝ) τ :=
        (hasFDerivAt_id τ).sub_const u
      rw [mfderiv_eq_fderiv, hf.fderiv]; rfl
    rw [hd]; exact stationFlowCov_curveVelocity S z (τ - u)
  have hnorm_const : ∀ τ : ℝ,
      (gCov S).form (c.curve τ)
        (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c.curve τ)
        (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c.curve τ) =
      S.g.form (covProjM S z) (S.T (covProjM S z)) (S.T (covProjM S z)) := by
    intro τ
    dsimp only [c]
    rw [hvel_eq τ, covProjM_metric_isometry, TCov, mfderiv_covProjM_pullFieldCov,
      covProjM_stationFlowCov, ← mfderiv_stationFlow_T S (τ - u) (covProjM S z),
      S.station_isom]
  have htl : c.IsFutureTimelike (timeOrientCov S) := by
    refine ⟨((stationFlowCov_orbit_contMDiff S z).comp hshift_sm.contMDiff).contMDiffOn,
      fun τ _ => ?_⟩
    have hws : covProjM S (stationFlowCov S (τ - u) z) ∈ S.endRegion := by
      rw [covProjM_stationFlowCov]
      exact stationFlow_mem_endRegion S (τ - u) hz
    obtain ⟨hTT, hToT⟩ := S.end_T_futureTimelike _ hws
    refine ⟨?_, ?_⟩
    · rw [hnorm_const τ]
      obtain ⟨hTT0, _⟩ := S.end_T_futureTimelike _ hz
      exact hTT0
    · dsimp only [c]
      rw [hvel_eq τ, covProjM_metric_isometry]
      have hf1 : mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S)
          (stationFlowCov S (τ - u) z) ((timeOrientCov S).field (stationFlowCov S (τ - u) z)) =
          S.timeOrient.field (covProjM S (stationFlowCov S (τ - u) z)) :=
        mfderiv_covProjM_pullFieldCov S S.timeOrient.field _
      have hf2 : mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S)
          (stationFlowCov S (τ - u) z) (TCov S (stationFlowCov S (τ - u) z)) =
          S.T (covProjM S (stationFlowCov S (τ - u) z)) :=
        mfderiv_covProjM_pullFieldCov S S.T _
      rw [hf1, hf2]
      exact hToT
  have hpt_eq : c.properTime (gCov S) =
      u * Real.sqrt (-S.g.form (covProjM S z) (S.T (covProjM S z)) (S.T (covProjM S z))) := by
    unfold SmoothCurvePiece.properTime
    have hfun : (fun τ => Real.sqrt (-(gCov S).form (c.curve τ)
        (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c.curve τ)
        (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c.curve τ))) =
      fun _ => Real.sqrt (-S.g.form (covProjM S z) (S.T (covProjM S z)) (S.T (covProjM S z))) := by
      funext τ; rw [hnorm_const τ]
    change (∫ τ in (0 : ℝ)..u, _) = _
    rw [hfun, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  obtain ⟨P⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
    ((TimeOrientation.causalWithin_univ_iff (timeOrientCov S)).2 hcaus)
  let Q : (timeOrientCov S).CausalChainWithin univ p z :=
    .snoc P c htl.isFutureCausal (mapsTo_univ _ _)
  have hlen_le : ENNReal.ofReal Q.length ≤ timeSeparation (timeOrientCov S) p z :=
    length_le_timeSeparation Q
  have hfin : timeSeparation (timeOrientCov S) p z ≠ ⊤ :=
    globallyHyperbolic_timeSeparation_finite (timeOrientCov_stronglyCausal S)
      (timeOrientCov_compactDiamonds S) p z
  have hQ_len : u * Real.sqrt (-S.g.form (covProjM S z) (S.T (covProjM S z)) (S.T (covProjM S z))) ≤
      Q.length := by
    simp only [Q, TimeOrientation.CausalChainWithin.length, hpt_eq]
    linarith [P.length_nonneg]
  have hnn : 0 ≤ u * Real.sqrt (-S.g.form (covProjM S z) (S.T (covProjM S z)) (S.T (covProjM S z))) :=
    mul_nonneg hu.le (Real.sqrt_nonneg _)
  have hof : ENNReal.ofReal
      (u * Real.sqrt (-S.g.form (covProjM S z) (S.T (covProjM S z)) (S.T (covProjM S z)))) ≤
      timeSeparation (timeOrientCov S) p z :=
    (ENNReal.ofReal_le_ofReal hQ_len).trans hlen_le
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hof

/-- Stationary orbit forward connectivity on `endSheet S q`: for `s > 0` and `x ∈ endDomain S.R_end`,
`endSheetChart S q hq x` chronologically precedes `endSheetChart S q hq (timeShift5 s x)`. -/
theorem endSheetChart_timeShift_chronological (S : SmoothVacuumBlackHoleExterior)
    (q : UnivCov S) (hq : covProj S q ∈ extEndSet S)
    {x : Coord5} (hx : x ∈ endDomain S.R_end) {s : ℝ} (hs : 0 < s) :
    (timeOrientCov S).Chronological (endSheetChart S q hq x)
      (endSheetChart S q hq (timeShift5 s x)) := by
  rw [endSheetChart_station S q hq s hx]
  let w := endSheetChart S q hq x
  have hw_end : covProj S w ∈ extEndSet S :=
    SubgroupCover.proj_mem_of_mem_basicOpen (endSheetChart_mem S q hq hx)
  let c : SmoothCurvePiece 𝓘(ℝ, OrbitSpace.Model5) w (stationFlowCov S s w) :=
    { start := 0
      finish := s
      ordered := hs
      curve := fun τ => stationFlowCov S τ w
      start_eq := stationFlowCov_zero S w
      finish_eq := rfl
      smooth := fun τ _ => (stationFlowCov_orbit_contMDiff S w).contMDiffAt }
  refine TimeOrientation.TimelikePiece.chronological ⟨c,
    (stationFlowCov_orbit_contMDiff S w).contMDiffOn, fun τ _ => ?_⟩
  dsimp only [c]
  rw [stationFlowCov_curveVelocity S w τ]
  have hws : covProjM S (stationFlowCov S τ w) ∈ S.endRegion := by
    rw [covProjM_stationFlowCov]
    exact stationFlow_mem_endRegion S τ hw_end
  obtain ⟨hTT, hToT⟩ := S.end_T_futureTimelike _ hws
  refine ⟨?_, ?_⟩
  · rw [covProjM_metric_isometry, TCov, mfderiv_covProjM_pullFieldCov]
    exact hTT
  · rw [covProjM_metric_isometry,
      show (timeOrientCov S).field _ = pullFieldCov S S.timeOrient.field _ from rfl,
      mfderiv_covProjM_pullFieldCov, TCov, mfderiv_covProjM_pullFieldCov]
    exact hToT

/-- Straight-segment chronological connectivity in `endSheet S q`: for any spatial curve segment
`λ ∈ [0, 1] ↦ (1 - λ) • x + λ • y` (`x 0 = 0`, `y 0 = 0`) that stays inside `endDomain S.R_end`,
there exists `s > 0` such that `endSheetChart S q hq x ≪ endSheetChart S q hq (timeShift5 s y)`.
Furthermore, when the spatial segment stays in `{r ≥ R_good / 2}` (where `|g_{ij} - η_{ij}| ≤ 1/500`),
any `s ≥ 4 * norm2Coord5 (y - x) + 1` works uniformly. -/
theorem endSheetChart_segment_chronological_of_approx (S : SmoothVacuumBlackHoleExterior)
    (q : UnivCov S) (hq : covProj S q ∈ extEndSet S)
    {x y : Coord5} (hx0 : x 0 = 0) (hy0 : y 0 = 0)
    (hend : ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) • x + τ • y ∈ endDomain S.R_end)
    (happrox : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i j : Fin 5,
      |endMetricComp S ((1 - τ) • x + τ • y) i j - minkowski5 i j| ≤ 1 / 500)
    {s : ℝ} (hs : 4 * norm2Coord5 (y - x) + 1 ≤ s) :
    (timeOrientCov S).Chronological (endSheetChart S q hq x)
      (endSheetChart S q hq (timeShift5 s y)) := by
  have hs_pos : 0 < s := by linarith [norm2Coord5_nonneg (y - x)]
  let seg : ℝ → Coord5 := fun τ => timeShift5 (τ * s) ((1 - τ) • x + τ • y)
  have hseg_sm : ContDiff ℝ ∞ seg := by
    refine contDiff_pi.mpr fun i => ?_
    dsimp only [seg, timeShift5, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    exact (((contDiff_const.sub contDiff_id).mul contDiff_const).add
      (contDiff_id.mul contDiff_const)).add ((contDiff_id.mul contDiff_const).mul contDiff_const)
  have hseg_0 : seg 0 = x := by ext i; simp [seg, timeShift5]
  have hseg_1 : seg 1 = timeShift5 s y := by ext i; simp [seg, timeShift5]
  have hseg_end : ∀ τ ∈ Icc (0 : ℝ) 1, seg τ ∈ endDomain S.R_end := by
    intro τ hτ
    change S.R_end < spatialRadius (seg τ)
    rw [spatialRadius_timeShift5]
    exact hend τ hτ
  let v : Coord5 := y - x + s • Pi.single 0 1
  have hseg_hd : ∀ τ : ℝ, HasDerivAt seg v τ := by
    intro τ
    refine hasDerivAt_coord5 fun i => ?_
    have h1 : HasDerivAt (fun r : ℝ => (1 - r) * x i + r * y i + r * s * (if i = 0 then 1 else 0))
        (y i - x i + s * (if i = 0 then 1 else 0)) τ := by
      convert ((((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id' τ)).mul_const (x i)).add
        ((hasDerivAt_id' τ).mul_const (y i))).add
        (((hasDerivAt_id' τ).mul_const s).mul_const (if i = 0 then (1 : ℝ) else 0)) using 1
      ring
    simpa [seg, v, timeShift5, Pi.single_apply] using h1
  -- Establish open neighborhood around `Icc 0 1` mapped into `endDomain S.R_end`
  have ho_seg : IsOpen (seg ⁻¹' endDomain S.R_end) :=
    (isOpen_endDomain S.R_end).preimage hseg_sm.continuous
  let c : SmoothCurvePiece 𝓘(ℝ, OrbitSpace.Model5)
      (endSheetChart S q hq x) (endSheetChart S q hq (timeShift5 s y)) :=
    { start := 0
      finish := 1
      ordered := zero_lt_one
      curve := fun τ => endSheetChart S q hq (seg τ)
      start_eq := congrArg (endSheetChart S q hq) hseg_0
      finish_eq := congrArg (endSheetChart S q hq) hseg_1
      smooth := fun τ hτ =>
        ((endSheetChart_contMDiffOn S q hq).contMDiffAt
          ((isOpen_endDomain S.R_end).mem_nhds (hseg_end τ hτ))).comp τ
          hseg_sm.contMDiff.contMDiffAt }
  refine TimeOrientation.TimelikePiece.chronological ⟨c,
    fun τ hτ => (c.smooth τ hτ).contMDiffWithinAt, fun τ hτ => ?_⟩
  -- Compute velocity of `covProjM S ∘ c.curve` at `τ ∈ Icc 0 1`
  have hev_proj : (covProjM S ∘ c.curve) =ᶠ[𝓝 τ] (S.endChart ∘ seg) := by
    filter_upwards [ho_seg.mem_nhds (hseg_end τ hτ)] with r hr
    exact covProjM_endSheetChart S q hq hr
  have hvel_proj : mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) (c.curve τ)
      (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c.curve τ) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (seg τ) v := by
    apply tangentSpace_eq_of_model_eq
    have hch := mfderiv_comp_apply τ
      ((covProjM_contMDiff S).mdifferentiable (by simp) _)
      ((c.smooth τ hτ).mdifferentiableAt (by simp)) (1 : ℝ)
    have hmf := mfderiv_eventuallyEq_model ℝ Coord5 hev_proj (1 : ℝ)
    have hch2 := mfderiv_comp_apply τ
      ((S.endChart_smooth.contMDiffAt
        ((isOpen_endDomain S.R_end).mem_nhds (hseg_end τ hτ))).mdifferentiableAt (by simp))
      (hseg_hd τ).differentiableAt.mdifferentiableAt (1 : ℝ)
    have hd_seg : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) seg τ (1 : ℝ) =
        (v : TangentSpace 𝓘(ℝ, Coord5) (seg τ)) :=
      tangentSpace_eq_of_model_eq (mfderiv_real_to_coord5 (hseg_hd τ))
    rw [hd_seg] at hch2
    exact (congrArg (fun w : TangentSpace 𝓘(ℝ, Coord5) _ => (w : Coord5)) hch.symm).trans
      (hmf.trans (congrArg (fun w : TangentSpace 𝓘(ℝ, Coord5) _ => (w : Coord5)) hch2))
  -- Notice `endMetricComp` is invariant under `timeShift5`!
  have hcomp_τ : ∀ i j : Fin 5, |endMetricComp S (seg τ) i j - minkowski5 i j| ≤ 1 / 500 := by
    intro i j
    let z_sp := (1 - τ) • x + τ • y
    have hz_end : z_sp ∈ endDomain S.R_end := hend τ hτ
    have hstat : S.endChart (seg τ) = S.stationFlow (τ * s) (S.endChart z_sp) :=
      S.endChart_station (τ * s) z_sp hz_end
    have hev_st : (S.endChart ∘ timeShift5 (τ * s)) =ᶠ[𝓝 z_sp]
        (S.stationFlow (τ * s) ∘ S.endChart) := by
      filter_upwards [(isOpen_endDomain S.R_end).mem_nhds hz_end] with w hw
      exact S.endChart_station (τ * s) w hw
    have hf_sh : HasFDerivAt (timeShift5 (τ * s)) (ContinuousLinearMap.id ℝ Coord5) z_sp :=
      (hasFDerivAt_id (𝕜 := ℝ) (E := Coord5) z_sp).add_const
        ((τ * s) • (Pi.single 0 (1 : ℝ) : Coord5))
    have hsh_d : ∀ u : Coord5,
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (timeShift5 (τ * s)) z_sp u = u := by
      intro u
      apply tangentSpace_eq_of_model_eq
      rw [mfderiv_eq_fderiv, hf_sh.fderiv]
      rfl
    have hpush_u : ∀ u : Coord5,
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (seg τ) u =
          hstat.symm ▸ mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow (τ * s)) (S.endChart z_sp)
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart z_sp u) := by
      intro u
      apply tangentSpace_eq_of_model_eq
      have h1 := mfderiv_comp_apply z_sp
        ((S.endChart_smooth.contMDiffAt
          ((isOpen_endDomain S.R_end).mem_nhds (hseg_end τ hτ))).mdifferentiableAt (by simp))
        hf_sh.differentiableAt.mdifferentiableAt u
      have h2 := mfderiv_comp_apply z_sp
        ((stationFlow_contMDiff S (τ * s)).mdifferentiable (by simp) _)
        ((S.endChart_smooth.contMDiffAt
          ((isOpen_endDomain S.R_end).mem_nhds hz_end)).mdifferentiableAt (by simp)) u
      rw [hsh_d u] at h1
      have hmf_st := mfderiv_eventuallyEq_model Coord5 Coord5 hev_st u
      have hcast_eq : ∀ {q₁ q₂ : S.M} (hq : q₁ = q₂) (w : TangentSpace 𝓘(ℝ, Coord5) q₁),
          ((hq ▸ w : TangentSpace 𝓘(ℝ, Coord5) q₂) : Coord5) = (w : Coord5) := by
        rintro _ _ rfl _; rfl
      exact (congrArg (fun w : TangentSpace 𝓘(ℝ, Coord5) _ => (w : Coord5)) h1.symm).trans
        (hmf_st.trans ((congrArg (fun w : TangentSpace 𝓘(ℝ, Coord5) _ => (w : Coord5)) h2).trans
          (hcast_eq hstat.symm _).symm))
    have hinv_g : endMetricComp S (seg τ) i j = endMetricComp S z_sp i j := by
      dsimp only [endMetricComp]
      have hpt_g : ∀ {q₁ q₂ : S.M} (hq : q₁ = q₂)
          (u₁ v₁ : TangentSpace 𝓘(ℝ, Coord5) q₁) (u₂ v₂ : TangentSpace 𝓘(ℝ, Coord5) q₂),
          (u₁ : Coord5) = (u₂ : Coord5) → (v₁ : Coord5) = (v₂ : Coord5) →
          S.g.form q₁ u₁ v₁ = S.g.form q₂ u₂ v₂ := by
        rintro _ _ rfl _ _ _ _ rfl rfl; rfl
      have hcast_eq : ∀ {q₁ q₂ : S.M} (hq : q₁ = q₂) (w : TangentSpace 𝓘(ℝ, Coord5) q₁),
          ((hq ▸ w : TangentSpace 𝓘(ℝ, Coord5) q₂) : Coord5) = (w : Coord5) := by
        rintro _ _ rfl _; rfl
      rw [hpt_g hstat _ _
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow (τ * s)) (S.endChart z_sp)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart z_sp (Pi.single i 1)))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow (τ * s)) (S.endChart z_sp)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart z_sp (Pi.single j 1)))
        ((congrArg (fun w : TangentSpace 𝓘(ℝ, Coord5) _ => (w : Coord5)) (hpush_u _)).trans
          (hcast_eq hstat.symm _))
        ((congrArg (fun w : TangentSpace 𝓘(ℝ, Coord5) _ => (w : Coord5)) (hpush_u _)).trans
          (hcast_eq hstat.symm _)),
        S.station_isom]
    rw [hinv_g]
    exact happrox τ hτ i j
  -- Evaluate `endMetricBilin S (seg τ) v v < 0` and `endMetricBilin S (seg τ) e₀ v < 0`
  let L := norm2Coord5 (y - x)
  have hv0 : v 0 = s := by simp [v, hy0, hx0]
  have hv_norm_sq : (norm2Coord5 v) ^ 2 = s ^ 2 + L ^ 2 := by
    have hL_sq : L ^ 2 = (y 1 - x 1) ^ 2 + (y 2 - x 2) ^ 2 + (y 3 - x 3) ^ 2 + (y 4 - x 4) ^ 2 := by
      rw [norm2Coord5_sq, Fin.sum_univ_five]
      simp [hy0, hx0]
    rw [norm2Coord5_sq, Fin.sum_univ_five, hL_sq]
    simp [v, hy0, hx0]; ring
  have hv_norm_le : norm2Coord5 v ≤ 2 * s := by
    have hL_le : L ≤ s / 4 := by linarith
    have hsq : (norm2Coord5 v) ^ 2 ≤ (2 * s) ^ 2 := by
      rw [hv_norm_sq]; nlinarith [norm2Coord5_nonneg (y - x)]
    nlinarith [norm2Coord5_nonneg v]
  have hmink_vv : minkBilin5 v v = -s ^ 2 + L ^ 2 := by
    have hL_sq : L ^ 2 = (y 1 - x 1) ^ 2 + (y 2 - x 2) ^ 2 + (y 3 - x 3) ^ 2 + (y 4 - x 4) ^ 2 := by
      rw [norm2Coord5_sq, Fin.sum_univ_five]
      simp [hy0, hx0]
    rw [hL_sq]
    simp [minkBilin5, v, hy0, hx0]; ring
  have hvv_neg : endMetricBilin S (seg τ) v v < 0 := by
    have hap := (abs_sub_le_iff.mp (endMetricBilin_approx S hcomp_τ v v)).1
    have hL_le : L ≤ s / 4 := by linarith
    have hprod : norm2Coord5 v * norm2Coord5 v = s ^ 2 + L ^ 2 := by
      rw [← sq, hv_norm_sq]
    nlinarith [norm2Coord5_nonneg (y - x)]
  have he₀_norm : norm2Coord5 (Pi.single 0 (1 : ℝ)) = 1 := by
    unfold norm2Coord5
    rw [Fin.sum_univ_five]; simp
  have hmink_0v : minkBilin5 (Pi.single 0 1) v = -s := by
    simp [minkBilin5, v, hy0, hx0]
  have h0v_neg : endMetricBilin S (seg τ) (Pi.single 0 1) v < 0 := by
    have hap := (abs_sub_le_iff.mp (endMetricBilin_approx S hcomp_τ (Pi.single 0 1) v)).1
    rw [hmink_0v, he₀_norm] at hap
    nlinarith
  have hnorm_c : (gCov S).form (c.curve τ)
      (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c.curve τ)
      (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c.curve τ) < 0 := by
    rw [covProjM_metric_isometry, hvel_proj]
    dsimp only [c]
    rw [covProjM_endSheetChart S q hq (hseg_end τ hτ)]
    exact hvv_neg
  have hT_c : (gCov S).form (c.curve τ)
      (TCov S (c.curve τ))
      (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c.curve τ) < 0 := by
    rw [covProjM_metric_isometry, TCov, mfderiv_covProjM_pullFieldCov, hvel_proj]
    dsimp only [c]
    rw [covProjM_endSheetChart S q hq (hseg_end τ hτ), endChart_T_eq S (hseg_end τ hτ)]
    exact h0v_neg
  have hp_end : covProjM S (c.curve τ) ∈ S.endRegion := by
    dsimp only [c]
    rw [covProjM_endSheetChart S q hq (hseg_end τ hτ)]
    exact ⟨seg τ, hseg_end τ hτ, rfl⟩
  obtain ⟨hTT, hToT⟩ := S.end_T_futureTimelike _ hp_end
  have hTCov_tl : (gCov S).form (c.curve τ) (TCov S (c.curve τ)) (TCov S (c.curve τ)) < 0 := by
    rw [covProjM_metric_isometry, TCov, mfderiv_covProjM_pullFieldCov]
    exact hTT
  have hToTCov : (gCov S).form (c.curve τ) (TCov S (c.curve τ))
      ((timeOrientCov S).field (c.curve τ)) < 0 := by
    rw [(gCov S).symmetric, covProjM_metric_isometry,
      show (timeOrientCov S).field _ = pullFieldCov S S.timeOrient.field _ from rfl,
      mfderiv_covProjM_pullFieldCov, TCov, mfderiv_covProjM_pullFieldCov]
    exact hToT
  have hc_ne : curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c.curve τ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hnorm_c; exact lt_irrefl 0 hnorm_c
  exact ⟨hnorm_c, (gCov S).pair_neg_of_future hTCov_tl ((timeOrientCov S).timelike _) hToTCov
    ⟨hnorm_c.le, hT_c.le⟩ hc_ne⟩

/-- General spatial-segment chronological connectivity on `endSheet S q`: for any `x, y : Coord5`
with `x 0 = 0`, `y 0 = 0` whose straight segment `(1 - τ) • x + τ • y` (`τ ∈ [0, 1]`) stays inside
`endDomain S.R_end`, there exists `s > 0` such that
`endSheetChart S q hq x ≪ endSheetChart S q hq (timeShift5 s y)`. -/
theorem endSheetChart_segment_exists_chronological (S : SmoothVacuumBlackHoleExterior)
    (q : UnivCov S) (hq : covProj S q ∈ extEndSet S)
    {x y : Coord5} (_hx0 : x 0 = 0) (_hy0 : y 0 = 0)
    (hend : ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) • x + τ • y ∈ endDomain S.R_end) :
    ∃ s : ℝ, 0 < s ∧
      (timeOrientCov S).Chronological (endSheetChart S q hq x)
        (endSheetChart S q hq (timeShift5 s y)) := by
  let ray : ℝ → Coord5 := fun τ => (1 - τ) • x + τ • y
  have hray_sm : ContDiff ℝ ∞ ray :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)
  let v_sp : Coord5 := y - x
  let e₀ : Coord5 := Pi.single 0 1
  -- Continuity of `g_{00}(ray τ)`, `g(e₀, v_sp)(ray τ)`, `g(v_sp, v_sp)(ray τ)` on `Icc 0 1`
  let fTT : ℝ → ℝ := fun τ => endMetricBilin S (ray τ) e₀ e₀
  let fTv : ℝ → ℝ := fun τ => endMetricBilin S (ray τ) e₀ v_sp
  let fvv : ℝ → ℝ := fun τ => endMetricBilin S (ray τ) v_sp v_sp
  have hbilin_cont : ∀ (u w : Coord5),
      ContinuousOn (fun τ => endMetricBilin S (ray τ) u w) (Icc (0 : ℝ) 1) := by
    intro u w
    let c := endSheetOpenPartialHomeo S q hq
    have hc := endSheetOpenPartialHomeo_mem_maximalAtlas S q hq
    have hB_sm := AtlasChart.metricInChart_smooth (gCov S).toPseudoRiemannianMetric c hc
    have hmaps : MapsTo (fun τ => coord5ToEuc5 (ray τ)) (Icc (0 : ℝ) 1) c.target := by
      intro τ hτ
      rw [show c.target = coord5ToEuc5.symm ⁻¹' endDomain S.R_end from rfl, mem_preimage,
        coord5ToEuc5.symm_apply_apply]
      exact hend τ hτ
    have h1 : ContinuousOn
        (fun τ => AtlasChart.metricInChart (gCov S).toPseudoRiemannianMetric c
          (coord5ToEuc5 (ray τ)) (coord5ToEuc5 u) (coord5ToEuc5 w)) (Icc (0 : ℝ) 1) :=
      ((hB_sm.continuousOn.comp (coord5ToEuc5.continuous.comp hray_sm.continuous).continuousOn
        hmaps).clm_apply continuousOn_const).clm_apply continuousOn_const
    exact h1.congr fun τ hτ => (endSheet_metricInChart_eq S q hq (hend τ hτ) u w).symm
  have hfTT_neg : ∀ τ ∈ Icc (0 : ℝ) 1, fTT τ < 0 := by
    intro τ hτ
    dsimp only [fTT, endMetricBilin, e₀]
    rw [← endChart_T_eq S (hend τ hτ)]
    exact (S.end_T_futureTimelike _ ⟨ray τ, hend τ hτ, rfl⟩).1
  obtain ⟨τ₀, hτ₀, hmaxTT⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (hbilin_cont e₀ e₀)
  let c₀ : ℝ := -fTT τ₀
  have hc₀_pos : 0 < c₀ := neg_pos.mpr (hfTT_neg τ₀ hτ₀)
  have hfTT_le : ∀ τ ∈ Icc (0 : ℝ) 1, fTT τ ≤ -c₀ := fun τ hτ => by
    have h : fTT τ ≤ fTT τ₀ := hmaxTT hτ
    dsimp [c₀]; linarith
  obtain ⟨τ₁, hτ₁, hmaxTv⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (hbilin_cont e₀ v_sp).norm
  obtain ⟨τ₂, hτ₂, hmaxvv⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (hbilin_cont v_sp v_sp).norm
  let M_b : ℝ := max 1 (max ‖fTv τ₁‖ ‖fvv τ₂‖)
  have hM_pos : 1 ≤ M_b := le_max_left _ _
  have hfTv_le : ∀ τ ∈ Icc (0 : ℝ) 1, |fTv τ| ≤ M_b := fun τ hτ => by
    have h : ‖fTv τ‖ ≤ ‖fTv τ₁‖ := hmaxTv hτ
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hfvv_le : ∀ τ ∈ Icc (0 : ℝ) 1, |fvv τ| ≤ M_b := fun τ hτ => by
    have h : ‖fvv τ‖ ≤ ‖fvv τ₂‖ := hmaxvv hτ
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_right _ _).trans (le_max_right _ _))
  let s : ℝ := (4 * M_b) / c₀ + 1
  have hs_pos : 0 < s := by positivity
  refine ⟨s, hs_pos, ?_⟩
  let seg : ℝ → Coord5 := fun τ => timeShift5 (τ * s) (ray τ)
  have hseg_sm : ContDiff ℝ ∞ seg := by
    refine contDiff_pi.mpr fun i => ?_
    dsimp only [seg, ray, timeShift5, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    exact (((contDiff_const.sub contDiff_id).mul contDiff_const).add
      (contDiff_id.mul contDiff_const)).add ((contDiff_id.mul contDiff_const).mul contDiff_const)
  have hseg_0 : seg 0 = x := by ext i; simp [seg, ray, timeShift5]
  have hseg_1 : seg 1 = timeShift5 s y := by ext i; simp [seg, ray, timeShift5]
  have hseg_end : ∀ τ ∈ Icc (0 : ℝ) 1, seg τ ∈ endDomain S.R_end := by
    intro τ hτ
    change S.R_end < spatialRadius (seg τ)
    rw [spatialRadius_timeShift5]; exact hend τ hτ
  let v : Coord5 := v_sp + s • e₀
  have hseg_hd : ∀ τ : ℝ, HasDerivAt seg v τ := by
    intro τ
    refine hasDerivAt_coord5 fun i => ?_
    have h1 : HasDerivAt (fun r : ℝ => (1 - r) * x i + r * y i + r * s * (if i = 0 then 1 else 0))
        (y i - x i + s * (if i = 0 then 1 else 0)) τ := by
      convert ((((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id' τ)).mul_const (x i)).add
        ((hasDerivAt_id' τ).mul_const (y i))).add
        (((hasDerivAt_id' τ).mul_const s).mul_const (if i = 0 then (1 : ℝ) else 0)) using 1
      ring
    simpa [seg, ray, v, v_sp, e₀, timeShift5, Pi.single_apply] using h1
  have ho_seg : IsOpen (seg ⁻¹' endDomain S.R_end) :=
    (isOpen_endDomain S.R_end).preimage hseg_sm.continuous
  let c : SmoothCurvePiece 𝓘(ℝ, OrbitSpace.Model5)
      (endSheetChart S q hq x) (endSheetChart S q hq (timeShift5 s y)) :=
    { start := 0
      finish := 1
      ordered := zero_lt_one
      curve := fun τ => endSheetChart S q hq (seg τ)
      start_eq := congrArg (endSheetChart S q hq) hseg_0
      finish_eq := congrArg (endSheetChart S q hq) hseg_1
      smooth := fun τ hτ =>
        ((endSheetChart_contMDiffOn S q hq).contMDiffAt
          ((isOpen_endDomain S.R_end).mem_nhds (hseg_end τ hτ))).comp τ
          hseg_sm.contMDiff.contMDiffAt }
  refine TimeOrientation.TimelikePiece.chronological ⟨c,
    fun τ hτ => (c.smooth τ hτ).contMDiffWithinAt, fun τ hτ => ?_⟩
  have hev_proj : (covProjM S ∘ c.curve) =ᶠ[𝓝 τ] (S.endChart ∘ seg) := by
    filter_upwards [ho_seg.mem_nhds (hseg_end τ hτ)] with r hr
    exact covProjM_endSheetChart S q hq hr
  have hvel_proj : mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) (c.curve τ)
      (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c.curve τ) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (seg τ) v := by
    apply tangentSpace_eq_of_model_eq
    have hch := mfderiv_comp_apply τ
      ((covProjM_contMDiff S).mdifferentiable (by simp) _)
      ((c.smooth τ hτ).mdifferentiableAt (by simp)) (1 : ℝ)
    have hmf := mfderiv_eventuallyEq_model ℝ Coord5 hev_proj (1 : ℝ)
    have hch2 := mfderiv_comp_apply τ
      ((S.endChart_smooth.contMDiffAt
        ((isOpen_endDomain S.R_end).mem_nhds (hseg_end τ hτ))).mdifferentiableAt (by simp))
      (hseg_hd τ).differentiableAt.mdifferentiableAt (1 : ℝ)
    have hd_seg : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) seg τ (1 : ℝ) =
        (v : TangentSpace 𝓘(ℝ, Coord5) (seg τ)) :=
      tangentSpace_eq_of_model_eq (mfderiv_real_to_coord5 (hseg_hd τ))
    rw [hd_seg] at hch2
    exact (congrArg (fun w : TangentSpace 𝓘(ℝ, Coord5) _ => (w : Coord5)) hch.symm).trans
      (hmf.trans (congrArg (fun w : TangentSpace 𝓘(ℝ, Coord5) _ => (w : Coord5)) hch2))
  -- Use `timeShift5`-invariance of `endMetricBilin`
  have hinv_bilin : ∀ u w : Coord5,
      endMetricBilin S (seg τ) u w = endMetricBilin S (ray τ) u w := by
    intro u w
    have hz_end : ray τ ∈ endDomain S.R_end := hend τ hτ
    have hstat : S.endChart (seg τ) = S.stationFlow (τ * s) (S.endChart (ray τ)) :=
      S.endChart_station (τ * s) (ray τ) hz_end
    have hev_st : (S.endChart ∘ timeShift5 (τ * s)) =ᶠ[𝓝 (ray τ)]
        (S.stationFlow (τ * s) ∘ S.endChart) := by
      filter_upwards [(isOpen_endDomain S.R_end).mem_nhds hz_end] with z hz
      exact S.endChart_station (τ * s) z hz
    have hf_sh : HasFDerivAt (timeShift5 (τ * s)) (ContinuousLinearMap.id ℝ Coord5) (ray τ) :=
      (hasFDerivAt_id (𝕜 := ℝ) (E := Coord5) (ray τ)).add_const
        ((τ * s) • (Pi.single 0 (1 : ℝ) : Coord5))
    have hpush : ∀ a : Coord5,
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (seg τ) a : Coord5) =
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow (τ * s)) (S.endChart (ray τ))
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (ray τ) a) : Coord5) := by
      intro a
      have h1 := mfderiv_comp_apply (ray τ)
        ((S.endChart_smooth.contMDiffAt
          ((isOpen_endDomain S.R_end).mem_nhds (hseg_end τ hτ))).mdifferentiableAt (by simp))
        hf_sh.differentiableAt.mdifferentiableAt a
      have h2 := mfderiv_comp_apply (ray τ)
        ((stationFlow_contMDiff S (τ * s)).mdifferentiable (by simp) _)
        ((S.endChart_smooth.contMDiffAt
          ((isOpen_endDomain S.R_end).mem_nhds hz_end)).mdifferentiableAt (by simp)) a
      have hsh : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (timeShift5 (τ * s)) (ray τ) a = a := by
        apply tangentSpace_eq_of_model_eq
        rw [mfderiv_eq_fderiv, hf_sh.fderiv]; rfl
      rw [hsh] at h1
      have hmf_st := mfderiv_eventuallyEq_model Coord5 Coord5 hev_st a
      exact (congrArg (fun z : TangentSpace 𝓘(ℝ, Coord5) _ => (z : Coord5)) h1.symm).trans
        (hmf_st.trans (congrArg (fun z : TangentSpace 𝓘(ℝ, Coord5) _ => (z : Coord5)) h2))
    dsimp only [endMetricBilin]
    have hpt_g : ∀ {q₁ q₂ : S.M} (hq : q₁ = q₂)
        (u₁ v₁ : TangentSpace 𝓘(ℝ, Coord5) q₁) (u₂ v₂ : TangentSpace 𝓘(ℝ, Coord5) q₂),
        (u₁ : Coord5) = (u₂ : Coord5) → (v₁ : Coord5) = (v₂ : Coord5) →
        S.g.form q₁ u₁ v₁ = S.g.form q₂ u₂ v₂ := by
      rintro _ _ rfl _ _ _ _ rfl rfl; rfl
    rw [hpt_g hstat _ _ _ _ (hpush u) (hpush w), S.station_isom]
  have hcs_gt : 4 * M_b < c₀ * s := by
    dsimp [s]
    have : c₀ * ((4 * M_b) / c₀ + 1) = 4 * M_b + c₀ := by field_simp [hc₀_pos.ne']
    linarith
  have hvv_neg : endMetricBilin S (seg τ) v v < 0 := by
    rw [hinv_bilin v v]
    have hexp : endMetricBilin S (ray τ) v v =
        s ^ 2 * fTT τ + 2 * s * fTv τ + fvv τ := by
      dsimp only [endMetricBilin, v, fTT, fTv, fvv]
      have hsym : S.g.form (S.endChart (ray τ))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (ray τ) v_sp)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (ray τ) e₀) =
        S.g.form (S.endChart (ray τ))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (ray τ) e₀)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (ray τ) v_sp) :=
        S.g.symmetric _ _ _
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym]
      ring
    rw [hexp]
    have h1 := hfTT_le τ hτ
    have h2 := (abs_le.mp (hfTv_le τ hτ)).2
    have h3 := (abs_le.mp (hfvv_le τ hτ)).2
    have hs1 : 1 ≤ s := by
      have : 0 < (4 * M_b) / c₀ := by positivity
      dsimp [s]; linarith
    nlinarith
  have h0v_neg : endMetricBilin S (seg τ) e₀ v < 0 := by
    rw [hinv_bilin e₀ v]
    have hexp : endMetricBilin S (ray τ) e₀ v = s * fTT τ + fTv τ := by
      dsimp only [endMetricBilin, v, fTT, fTv]
      simp only [map_add, map_smul, smul_eq_mul]
      ring
    rw [hexp]
    have h1 := hfTT_le τ hτ
    have h2 := (abs_le.mp (hfTv_le τ hτ)).2
    nlinarith
  have hnorm_c : (gCov S).form (c.curve τ)
      (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c.curve τ)
      (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c.curve τ) < 0 := by
    rw [covProjM_metric_isometry, hvel_proj]
    dsimp only [c]
    rw [covProjM_endSheetChart S q hq (hseg_end τ hτ)]
    exact hvv_neg
  have hT_c : (gCov S).form (c.curve τ)
      (TCov S (c.curve τ))
      (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c.curve τ) < 0 := by
    rw [covProjM_metric_isometry, TCov, mfderiv_covProjM_pullFieldCov, hvel_proj]
    dsimp only [c]
    rw [covProjM_endSheetChart S q hq (hseg_end τ hτ), endChart_T_eq S (hseg_end τ hτ)]
    exact h0v_neg
  have hp_end : covProjM S (c.curve τ) ∈ S.endRegion := by
    dsimp only [c]
    rw [covProjM_endSheetChart S q hq (hseg_end τ hτ)]
    exact ⟨seg τ, hseg_end τ hτ, rfl⟩
  obtain ⟨hTT, hToT⟩ := S.end_T_futureTimelike _ hp_end
  have hTCov_tl : (gCov S).form (c.curve τ) (TCov S (c.curve τ)) (TCov S (c.curve τ)) < 0 := by
    rw [covProjM_metric_isometry, TCov, mfderiv_covProjM_pullFieldCov]
    exact hTT
  have hToTCov : (gCov S).form (c.curve τ) (TCov S (c.curve τ))
      ((timeOrientCov S).field (c.curve τ)) < 0 := by
    rw [(gCov S).symmetric, covProjM_metric_isometry,
      show (timeOrientCov S).field _ = pullFieldCov S S.timeOrient.field _ from rfl,
      mfderiv_covProjM_pullFieldCov, TCov, mfderiv_covProjM_pullFieldCov]
    exact hToT
  have hc_ne : curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c.curve τ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hnorm_c; exact lt_irrefl 0 hnorm_c
  exact ⟨hnorm_c, (gCov S).pair_neg_of_future hTCov_tl ((timeOrientCov S).timelike _) hToTCov
    ⟨hnorm_c.le, hT_c.le⟩ hc_ne⟩

private theorem endSheetChart_sphere_hemisphere_chronological (S : SmoothVacuumBlackHoleExterior)
    (q : UnivCov S) (hq : covProj S q ∈ extEndSet S)
    {R : ℝ} (hR_gt : 2 * S.R_end + 2 < R)
    (happrox : ∀ x : Coord5, R / 2 ≤ spatialRadius x →
      ∀ i j : Fin 5, |endMetricComp S x i j - minkowski5 i j| ≤ 1 / 500)
    {a b : Coord5} (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (har : spatialRadius a = R) (hbr : spatialRadius b = R)
    (hdot : 0 ≤ a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4) :
    (timeOrientCov S).Chronological (endSheetChart S q hq a)
      (endSheetChart S q hq (timeShift5 (8 * R + 1) b)) := by
  have ha_sq : a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 + a 4 ^ 2 = R ^ 2 := by
    have h1 : (spatialRadius a) ^ 2 = a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 + a 4 ^ 2 := by
      unfold spatialRadius; exact Real.sq_sqrt (by positivity)
    linarith [har ▸ h1]
  have hb_sq : b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2 + b 4 ^ 2 = R ^ 2 := by
    have h1 : (spatialRadius b) ^ 2 = b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2 + b 4 ^ 2 := by
      unfold spatialRadius; exact Real.sq_sqrt (by positivity)
    linarith [hbr ▸ h1]
  have hrad_ge : ∀ τ ∈ Icc (0 : ℝ) 1, R / 2 ≤ spatialRadius ((1 - τ) • a + τ • b) := by
    intro τ hτ
    unfold spatialRadius
    apply Real.le_sqrt_of_sq_le
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hexp : ((1 - τ) * a 1 + τ * b 1) ^ 2 + ((1 - τ) * a 2 + τ * b 2) ^ 2 +
        ((1 - τ) * a 3 + τ * b 3) ^ 2 + ((1 - τ) * a 4 + τ * b 4) ^ 2 =
      ((1 - τ) ^ 2 + τ ^ 2) * R ^ 2 +
        2 * τ * (1 - τ) * (a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4) := by
      calc ((1 - τ) * a 1 + τ * b 1) ^ 2 + ((1 - τ) * a 2 + τ * b 2) ^ 2 +
            ((1 - τ) * a 3 + τ * b 3) ^ 2 + ((1 - τ) * a 4 + τ * b 4) ^ 2
          = (1 - τ) ^ 2 * (a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 + a 4 ^ 2) +
            τ ^ 2 * (b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2 + b 4 ^ 2) +
            2 * τ * (1 - τ) * (a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4) := by ring
        _ = ((1 - τ) ^ 2 + τ ^ 2) * R ^ 2 +
            2 * τ * (1 - τ) * (a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4) := by
            rw [ha_sq, hb_sq]; ring
    rw [hexp]
    have hτ_prod : 0 ≤ 2 * τ * (1 - τ) := by nlinarith [hτ.1, hτ.2]
    have hdot_nn : 0 ≤ 2 * τ * (1 - τ) * (a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4) :=
      mul_nonneg hτ_prod hdot
    have hquad : (1 / 2) * R ^ 2 ≤ ((1 - τ) ^ 2 + τ ^ 2) * R ^ 2 := by
      have : (1 / 2 : ℝ) ≤ (1 - τ) ^ 2 + τ ^ 2 := by nlinarith [sq_nonneg (2 * τ - 1)]
      exact mul_le_mul_of_nonneg_right this (sq_nonneg R)
    nlinarith
  have hend : ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) • a + τ • b ∈ endDomain S.R_end := by
    intro τ hτ
    have := hrad_ge τ hτ
    change S.R_end < spatialRadius _
    linarith
  have hdist : norm2Coord5 (b - a) ≤ 2 * R := by
    have hsq : (norm2Coord5 (b - a)) ^ 2 ≤ (2 * R) ^ 2 := by
      rw [norm2Coord5_sq, Fin.sum_univ_five]
      simp only [Pi.sub_apply, hb0, ha0, sub_self, zero_pow two_ne_zero, zero_add]
      nlinarith [ha_sq, hb_sq, hdot]
    nlinarith [norm2Coord5_nonneg (b - a), S.R_end_pos]
  exact endSheetChart_segment_chronological_of_approx S q hq ha0 hb0 hend
    (fun τ hτ => happrox _ (hrad_ge τ hτ)) (by linarith)

/-- Uniform chronological connectivity on the sphere `S_R(0)` (`R > 2 * S.R_end + 2`, with
`|endMetricComp - minkowski5| ≤ 1/500` on `{r ≥ R / 2}`): every `y` with `y 0 = 0` and
`spatialRadius y = R` chronologically precedes `timeShift5 (16 * R + 2) ![0, R, 0, 0, 0]`,
and `![0, R, 0, 0, 0]` chronologically precedes `timeShift5 (16 * R + 2) y`. -/
theorem endSheetChart_sphere_pole_uniform_chronological (S : SmoothVacuumBlackHoleExterior)
    (q : UnivCov S) (hq : covProj S q ∈ extEndSet S)
    {R : ℝ} (hR_gt : 2 * S.R_end + 2 < R)
    (happrox : ∀ x : Coord5, R / 2 ≤ spatialRadius x →
      ∀ i j : Fin 5, |endMetricComp S x i j - minkowski5 i j| ≤ 1 / 500)
    {y : Coord5} (hy0 : y 0 = 0) (hyr : spatialRadius y = R) :
    let z₀ : Coord5 := ![0, R, 0, 0, 0]
    let s₀ : ℝ := 16 * R + 2
    (timeOrientCov S).Chronological (endSheetChart S q hq y)
        (endSheetChart S q hq (timeShift5 s₀ z₀)) ∧
      (timeOrientCov S).Chronological (endSheetChart S q hq z₀)
        (endSheetChart S q hq (timeShift5 s₀ y)) := by
  intro z₀ s₀
  have hR_pos : 0 < R := by linarith [S.R_end_pos]
  have hz₀_0 : z₀ 0 = 0 := rfl
  have hz₀_r : spatialRadius z₀ = R := by
    change Real.sqrt (R ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2) = R
    rw [show R ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 = R ^ 2 by ring, Real.sqrt_sq hR_pos.le]
  have hhalf : ∀ {a b : Coord5}, a 0 = 0 → b 0 = 0 →
      spatialRadius a = R → spatialRadius b = R →
      0 ≤ a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4 →
      (timeOrientCov S).Chronological (endSheetChart S q hq a)
        (endSheetChart S q hq (timeShift5 (8 * R + 1) b)) :=
    fun ha0 hb0 har hbr hdot =>
      endSheetChart_sphere_hemisphere_chronological S q hq hR_gt happrox ha0 hb0 har hbr hdot
  -- Two-step connection via `p_mid = ![0, 0, ±R, 0, 0]` avoiding `if` inside `Coord5`
  have hex_mid : ∃ p_mid : Coord5,
      p_mid 0 = 0 ∧ spatialRadius p_mid = R ∧
      0 ≤ y 1 * p_mid 1 + y 2 * p_mid 2 + y 3 * p_mid 3 + y 4 * p_mid 4 ∧
      0 ≤ p_mid 1 * z₀ 1 + p_mid 2 * z₀ 2 + p_mid 3 * z₀ 3 + p_mid 4 * z₀ 4 := by
    by_cases hy2 : 0 ≤ y 2
    · refine ⟨![0, 0, R, 0, 0], rfl, ?_, ?_, ?_⟩
      · change Real.sqrt (0 ^ 2 + R ^ 2 + 0 ^ 2 + 0 ^ 2) = R
        rw [show (0 : ℝ) ^ 2 + R ^ 2 + 0 ^ 2 + 0 ^ 2 = R ^ 2 by ring, Real.sqrt_sq hR_pos.le]
      · change 0 ≤ y 1 * 0 + y 2 * R + y 3 * 0 + y 4 * 0
        nlinarith [hR_pos.le]
      · change (0 : ℝ) ≤ 0 * R + R * 0 + 0 * 0 + 0 * 0
        norm_num
    · refine ⟨![0, 0, -R, 0, 0], rfl, ?_, ?_, ?_⟩
      · change Real.sqrt (0 ^ 2 + (-R) ^ 2 + 0 ^ 2 + 0 ^ 2) = R
        rw [show (0 : ℝ) ^ 2 + (-R) ^ 2 + 0 ^ 2 + 0 ^ 2 = R ^ 2 by ring, Real.sqrt_sq hR_pos.le]
      · change 0 ≤ y 1 * 0 + y 2 * (-R) + y 3 * 0 + y 4 * 0
        have : y 2 < 0 := not_le.mp hy2
        nlinarith [hR_pos.le]
      · change (0 : ℝ) ≤ 0 * R + (-R) * 0 + 0 * 0 + 0 * 0
        norm_num
  obtain ⟨p_mid, hmid_0, hmid_r, hdot_ym, hdot_mz⟩ := hex_mid
  have hmid_end : p_mid ∈ endDomain S.R_end := by
    change S.R_end < spatialRadius p_mid; rw [hmid_r]; linarith [S.R_end_pos]
  have hz₀_end : z₀ ∈ endDomain S.R_end := by
    change S.R_end < spatialRadius z₀; rw [hz₀_r]; linarith [S.R_end_pos]
  have hy_end : y ∈ endDomain S.R_end := by
    change S.R_end < spatialRadius y; rw [hyr]; linarith [S.R_end_pos]
  have hts_add : ∀ w : Coord5, timeShift5 (8 * R + 1) (timeShift5 (8 * R + 1) w) = timeShift5 s₀ w := by
    intro w; ext i
    simp only [timeShift5, s₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hs_sum : timeShift5 (8 * R + 1) (timeShift5 (8 * R + 1) z₀) = timeShift5 s₀ z₀ := hts_add z₀
  have hs_sum_y : timeShift5 (8 * R + 1) (timeShift5 (8 * R + 1) y) = timeShift5 s₀ y := hts_add y
  constructor
  · have h1 := hhalf hy0 hmid_0 hyr hmid_r hdot_ym
    have h2 := stationFlowCov_preserves_chronological S (8 * R + 1)
      (hhalf hmid_0 hz₀_0 hmid_r hz₀_r hdot_mz)
    rw [← endSheetChart_station S q hq (8 * R + 1) hmid_end,
        ← endSheetChart_station S q hq (8 * R + 1) (by
          change S.R_end < spatialRadius _; rw [spatialRadius_timeShift5]; exact hz₀_end),
        hs_sum] at h2
    exact h1.trans h2
  · have h1 := hhalf hz₀_0 hmid_0 hz₀_r hmid_r (by linarith [hdot_mz])
    have hdot_my : 0 ≤ p_mid 1 * y 1 + p_mid 2 * y 2 + p_mid 3 * y 3 + p_mid 4 * y 4 := by
      linarith [hdot_ym]
    have h2 := stationFlowCov_preserves_chronological S (8 * R + 1)
      (hhalf hmid_0 hy0 hmid_r hyr hdot_my)
    rw [← endSheetChart_station S q hq (8 * R + 1) hmid_end,
        ← endSheetChart_station S q hq (8 * R + 1) (by
          change S.R_end < spatialRadius _; rw [spatialRadius_timeShift5]; exact hy_end),
        hs_sum_y] at h2
    exact h1.trans h2

/-- Pointwise orbit connectivity between `z₀ = ![0, R, 0, 0, 0]` (`R > 2 * S.R_end + 2`) and any
point `w ∈ endSheet S q`: there exist `s₁, s₂ : ℝ` such that
`endSheetChart S q hq z₀ ≪ stationFlowCov S s₁ w` and
`w ≪ endSheetChart S q hq (timeShift5 s₂ z₀)`. -/
theorem endSheet_pole_connects_all (S : SmoothVacuumBlackHoleExterior)
    (q : UnivCov S) (hq : covProj S q ∈ extEndSet S)
    {R : ℝ} (hR_gt : 2 * S.R_end + 2 < R)
    (happrox : ∀ x : Coord5, R / 2 ≤ spatialRadius x →
      ∀ i j : Fin 5, |endMetricComp S x i j - minkowski5 i j| ≤ 1 / 500)
    {w : UnivCov S} (hw : w ∈ endSheet S q) :
    let z₀ : Coord5 := ![0, R, 0, 0, 0]
    (∃ s₁ : ℝ, (timeOrientCov S).Chronological (endSheetChart S q hq z₀)
      (stationFlowCov S s₁ w)) ∧
    (∃ s₂ : ℝ, (timeOrientCov S).Chronological w
      (endSheetChart S q hq (timeShift5 s₂ z₀))) := by
  intro z₀
  have hR_pos : 0 < R := by linarith [S.R_end_pos]
  obtain ⟨hw_eq, hx_end⟩ := endSheetChart_right_inv S q hq hw
  let x := S.endChartInv (covProjM S w)
  change x ∈ endDomain S.R_end at hx_end
  change endSheetChart S q hq x = w at hw_eq
  let r_x := spatialRadius x
  have hrx_pos : 0 < r_x := lt_trans S.R_end_pos hx_end
  let x_sp : Coord5 := timeShift5 (-x 0) x
  have hx_sp0 : x_sp 0 = 0 := by simp [x_sp, timeShift5]
  have hx_spr : spatialRadius x_sp = r_x := spatialRadius_timeShift5 (-x 0) x
  have hx_sp_end : x_sp ∈ endDomain S.R_end := by
    change S.R_end < spatialRadius x_sp; rw [hx_spr]; exact hx_end
  let y_R : Coord5 := (R / r_x) • x_sp
  have hy_R0 : y_R 0 = 0 := by simp [y_R, hx_sp0]
  have hy_Rr : spatialRadius y_R = R := by
    have hpos : 0 < R / r_x := div_pos hR_pos hrx_pos
    unfold spatialRadius y_R
    simp only [Pi.smul_apply, smul_eq_mul]
    have h1 : (R / r_x * x_sp 1) ^ 2 + (R / r_x * x_sp 2) ^ 2 +
        (R / r_x * x_sp 3) ^ 2 + (R / r_x * x_sp 4) ^ 2 =
        (R / r_x) ^ 2 * (x_sp 1 ^ 2 + x_sp 2 ^ 2 + x_sp 3 ^ 2 + x_sp 4 ^ 2) := by ring
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos.le]
    change (R / r_x) * spatialRadius x_sp = R
    rw [hx_spr, div_mul_cancel₀ R hrx_pos.ne']
  have hy_R_end : y_R ∈ endDomain S.R_end := by
    change S.R_end < spatialRadius y_R; rw [hy_Rr]; linarith [S.R_end_pos]
  -- Radial segments between `x_sp` and `y_R` stay in `endDomain S.R_end`
  have hrad_seg1 : ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) • y_R + τ • x_sp ∈ endDomain S.R_end := by
    intro τ hτ
    let c_τ := (1 - τ) * (R / r_x) + τ
    have hc_pos : 0 < c_τ := by
      have : 0 < R / r_x := div_pos hR_pos hrx_pos
      rcases eq_or_lt_of_le hτ.1 with rfl | h0
      · dsimp [c_τ]; linarith
      · dsimp [c_τ]; nlinarith [hτ.2]
    have hcol : (1 - τ) • y_R + τ • x_sp = c_τ • x_sp := by
      ext i; dsimp only [y_R, c_τ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    change S.R_end < spatialRadius ((1 - τ) • y_R + τ • x_sp)
    rw [hcol]
    have hrad_c : spatialRadius (c_τ • x_sp) = c_τ * r_x := by
      unfold spatialRadius
      simp only [Pi.smul_apply, smul_eq_mul]
      have h1 : (c_τ * x_sp 1) ^ 2 + (c_τ * x_sp 2) ^ 2 +
          (c_τ * x_sp 3) ^ 2 + (c_τ * x_sp 4) ^ 2 =
          c_τ ^ 2 * (x_sp 1 ^ 2 + x_sp 2 ^ 2 + x_sp 3 ^ 2 + x_sp 4 ^ 2) := by ring
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_pos.le]
      change c_τ * spatialRadius x_sp = c_τ * r_x
      rw [hx_spr]
    rw [hrad_c]
    have : c_τ * r_x = (1 - τ) * R + τ * r_x := by
      dsimp [c_τ]; field_simp [hrx_pos.ne']
    rw [this]
    have hR_end : S.R_end < R := by linarith [S.R_end_pos]
    rcases eq_or_lt_of_le hτ.1 with rfl | h0
    · simpa using hR_end
    · nlinarith [hτ.2, show S.R_end < r_x from hx_end]
  have hrad_seg2 : ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) • x_sp + τ • y_R ∈ endDomain S.R_end := by
    intro τ hτ
    have h1m : 1 - τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have heq : (1 - τ) • x_sp + τ • y_R = (1 - (1 - τ)) • y_R + (1 - τ) • x_sp := by
      ext i; simp; ring
    rw [heq]; exact hrad_seg1 (1 - τ) h1m
  obtain ⟨h_y_to_z, h_z_to_y⟩ :=
    endSheetChart_sphere_pole_uniform_chronological S q hq hR_gt happrox hy_R0 hy_Rr
  obtain ⟨t₁, _, ht₁_chr⟩ := endSheetChart_segment_exists_chronological S q hq hy_R0 hx_sp0 hrad_seg1
  obtain ⟨t₂, _, ht₂_chr⟩ := endSheetChart_segment_exists_chronological S q hq hx_sp0 hy_R0 hrad_seg2
  have hw_shift : endSheetChart S q hq x_sp = stationFlowCov S (-x 0) w := by
    rw [← hw_eq, ← endSheetChart_station S q hq (-x 0) hx_end]
  constructor
  · -- `z₀ ≪ timeShift5 s₀ y_R`, and `y_R ≪ timeShift5 t₁ x_sp`
    let s₀ := 16 * R + 2
    have h2 := stationFlowCov_preserves_chronological S s₀ ht₁_chr
    rw [← endSheetChart_station S q hq s₀ hy_R_end,
        endSheetChart_station S q hq t₁ hx_sp_end,
        ← stationFlowCov_add, hw_shift, ← stationFlowCov_add] at h2
    exact ⟨s₀ + t₁ + (-x 0), h_z_to_y.trans h2⟩
  · -- `w = stationFlow (x 0) x_sp ≪ stationFlow (x 0 + t₂) y_R ≪ timeShift5 (x 0 + t₂ + s₀) z₀`
    let s₀ := 16 * R + 2
    have hz₀_end : z₀ ∈ endDomain S.R_end := by
      change S.R_end < Real.sqrt (R ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2)
      rw [show R ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 = R ^ 2 by ring, Real.sqrt_sq hR_pos.le]
      linarith [S.R_end_pos]
    have h1 := stationFlowCov_preserves_chronological S (x 0) ht₂_chr
    rw [hw_shift, ← stationFlowCov_add, add_neg_cancel, stationFlowCov_zero,
        endSheetChart_station S q hq t₂ hy_R_end, ← stationFlowCov_add] at h1
    have h2 := stationFlowCov_preserves_chronological S (x 0 + t₂) h_y_to_z
    rw [← endSheetChart_station S q hq (x 0 + t₂) hy_R_end,
        endSheetChart_station S q hq s₀ hz₀_end, ← stationFlowCov_add,
        ← endSheetChart_station S q hq (x 0 + t₂ + s₀) hz₀_end] at h2
    rw [← endSheetChart_station S q hq (x 0 + t₂) hy_R_end] at h1
    exact ⟨x 0 + t₂ + s₀, h1.trans h2⟩


/-! ## Section 4A: Coordinate 3-Sphere Great Circles & Koszul Acceleration Pairing -/

/-- Unit spatial radial direction `e_r(x) = (0, x₁/R, x₂/R, x₃/R, x₄/R)` in `Coord5`. -/
def eRad5 (x : Coord5) (R : ℝ) : Coord5 :=
  ![0, x 1 / R, x 2 / R, x 3 / R, x 4 / R]

/-- Tangency to the coordinate 3-sphere `S_R(x₀)`: `w 0 = 0` and `∑_{a=1}^4 x_a w_a = 0`. -/
def IsSphereTan5 (x w : Coord5) : Prop :=
  w 0 = 0 ∧ x 1 * w 1 + x 2 * w 2 + x 3 * w 3 + x 4 * w 4 = 0

theorem norm2Coord5_eRad5 {x : Coord5} {R : ℝ} (hR : 0 < R) (hr : spatialRadius x = R) :
    norm2Coord5 (eRad5 x R) = 1 := by
  have hx_sq : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 = R ^ 2 := by
    have h1 : (spatialRadius x) ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
      unfold spatialRadius; exact Real.sq_sqrt (by positivity)
    linarith [hr ▸ h1]
  have hsq : (norm2Coord5 (eRad5 x R)) ^ 2 = 1 := by
    rw [norm2Coord5_sq, Fin.sum_univ_five]
    change (0 : ℝ) ^ 2 + (x 1 / R) ^ 2 + (x 2 / R) ^ 2 + (x 3 / R) ^ 2 + (x 4 / R) ^ 2 = 1
    have hdiv : (0 : ℝ) ^ 2 + (x 1 / R) ^ 2 + (x 2 / R) ^ 2 + (x 3 / R) ^ 2 + (x 4 / R) ^ 2 =
        (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) / R ^ 2 := by
      field_simp [hR.ne']
      ring
    rw [hdiv, hx_sq, div_self (pow_ne_zero 2 hR.ne')]
  nlinarith [norm2Coord5_nonneg (eRad5 x R)]

/-- Great circle on the coordinate 3-sphere `S_R(x 0)` through `x` with velocity `u ∈ W_x`
(`norm2Coord5 u > 0`). -/
def greatCircle5 (x u : Coord5) (R : ℝ) (v : ℝ) : Coord5 :=
  let L := norm2Coord5 u
  let θ := L * v / R
  ![x 0,
    Real.cos θ * x 1 + (R / L) * Real.sin θ * u 1,
    Real.cos θ * x 2 + (R / L) * Real.sin θ * u 2,
    Real.cos θ * x 3 + (R / L) * Real.sin θ * u 3,
    Real.cos θ * x 4 + (R / L) * Real.sin θ * u 4]

/-- First coordinate derivative of `greatCircle5 x u R`. -/
def greatCircle5Vel (x u : Coord5) (R : ℝ) (v : ℝ) : Coord5 :=
  let L := norm2Coord5 u
  let θ := L * v / R
  ![0,
    -(L / R) * Real.sin θ * x 1 + Real.cos θ * u 1,
    -(L / R) * Real.sin θ * x 2 + Real.cos θ * u 2,
    -(L / R) * Real.sin θ * x 3 + Real.cos θ * u 3,
    -(L / R) * Real.sin θ * x 4 + Real.cos θ * u 4]

/-- Second coordinate derivative of `greatCircle5 x u R`. -/
def greatCircle5Acc (x u : Coord5) (R : ℝ) (v : ℝ) : Coord5 :=
  let L := norm2Coord5 u
  let θ := L * v / R
  ![0,
    -(L ^ 2 / R ^ 2) * Real.cos θ * x 1 - (L / R) * Real.sin θ * u 1,
    -(L ^ 2 / R ^ 2) * Real.cos θ * x 2 - (L / R) * Real.sin θ * u 2,
    -(L ^ 2 / R ^ 2) * Real.cos θ * x 3 - (L / R) * Real.sin θ * u 3,
    -(L ^ 2 / R ^ 2) * Real.cos θ * x 4 - (L / R) * Real.sin θ * u 4]

theorem greatCircle5_zero (x u : Coord5) (R : ℝ) :
    greatCircle5 x u R 0 = x := by
  ext i
  fin_cases i <;>
    simp [greatCircle5, Real.cos_zero, Real.sin_zero]

theorem greatCircle5_time (x u : Coord5) (R v : ℝ) :
    greatCircle5 x u R v 0 = x 0 := rfl

theorem greatCircle5_spatialRadius {x u : Coord5} {R : ℝ} (hR : 0 < R)
    (hr : spatialRadius x = R) (htan : IsSphereTan5 x u) (hu : 0 < norm2Coord5 u) (v : ℝ) :
    spatialRadius (greatCircle5 x u R v) = R := by
  let L := norm2Coord5 u
  let θ := L * v / R
  have hx_sq : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 = R ^ 2 := by
    have h1 : (spatialRadius x) ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
      unfold spatialRadius; exact Real.sq_sqrt (by positivity)
    linarith [hr ▸ h1]
  have hu_sq : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 = L ^ 2 := by
    have h1 : L ^ 2 = ∑ i : Fin 5, (u i) ^ 2 := norm2Coord5_sq u
    rw [Fin.sum_univ_five] at h1
    have hu0 : u 0 = 0 := htan.1
    rw [hu0] at h1
    linarith
  have hRL : (R / L) ^ 2 * L ^ 2 = R ^ 2 := by
    have hL_ne : L ≠ 0 := hu.ne'
    field_simp [hL_ne]
  have hsum : (greatCircle5 x u R v 1) ^ 2 + (greatCircle5 x u R v 2) ^ 2 +
      (greatCircle5 x u R v 3) ^ 2 + (greatCircle5 x u R v 4) ^ 2 = R ^ 2 := by
    change (Real.cos θ * x 1 + (R / L) * Real.sin θ * u 1) ^ 2 +
        (Real.cos θ * x 2 + (R / L) * Real.sin θ * u 2) ^ 2 +
        (Real.cos θ * x 3 + (R / L) * Real.sin θ * u 3) ^ 2 +
        (Real.cos θ * x 4 + (R / L) * Real.sin θ * u 4) ^ 2 = R ^ 2
    calc (Real.cos θ * x 1 + (R / L) * Real.sin θ * u 1) ^ 2 +
          (Real.cos θ * x 2 + (R / L) * Real.sin θ * u 2) ^ 2 +
          (Real.cos θ * x 3 + (R / L) * Real.sin θ * u 3) ^ 2 +
          (Real.cos θ * x 4 + (R / L) * Real.sin θ * u 4) ^ 2
        = (Real.cos θ) ^ 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) +
          (Real.sin θ) ^ 2 * ((R / L) ^ 2 * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2)) +
          2 * (R / L) * Real.cos θ * Real.sin θ *
            (x 1 * u 1 + x 2 * u 2 + x 3 * u 3 + x 4 * u 4) := by ring
      _ = ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) * R ^ 2 := by
          rw [hx_sq, hu_sq, hRL, htan.2]; ring
      _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
  unfold spatialRadius
  rw [hsum, Real.sqrt_sq hR.le]

theorem greatCircle5_contDiff (x u : Coord5) (R : ℝ) :
    ContDiff ℝ ∞ (greatCircle5 x u R) := by
  let L := norm2Coord5 u
  have hθ : ContDiff ℝ ∞ (fun v : ℝ => L * v / R) :=
    (contDiff_const.mul contDiff_id).div_const R
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact contDiff_const
  · exact ((Real.contDiff_cos.comp hθ).mul contDiff_const).add
      ((contDiff_const.mul (Real.contDiff_sin.comp hθ)).mul contDiff_const)
  · exact ((Real.contDiff_cos.comp hθ).mul contDiff_const).add
      ((contDiff_const.mul (Real.contDiff_sin.comp hθ)).mul contDiff_const)
  · exact ((Real.contDiff_cos.comp hθ).mul contDiff_const).add
      ((contDiff_const.mul (Real.contDiff_sin.comp hθ)).mul contDiff_const)
  · exact ((Real.contDiff_cos.comp hθ).mul contDiff_const).add
      ((contDiff_const.mul (Real.contDiff_sin.comp hθ)).mul contDiff_const)

theorem greatCircle5_hasDerivAt {x u : Coord5} {R : ℝ} (hR : 0 < R) (hu : 0 < norm2Coord5 u)
    (v : ℝ) :
    HasDerivAt (greatCircle5 x u R) (greatCircle5Vel x u R v) v ∧
      HasDerivAt (greatCircle5Vel x u R) (greatCircle5Acc x u R v) v := by
  let L := norm2Coord5 u
  have hL : L ≠ 0 := hu.ne'
  have hRn : R ≠ 0 := hR.ne'
  have hθ : HasDerivAt (fun s : ℝ => L * s / R) (L / R) v := by
    have h1 := ((hasDerivAt_id' v).const_mul L).div_const R
    rw [mul_one] at h1
    exact h1
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (L * s / R))
      (-Real.sin (L * v / R) * (L / R)) v :=
    show HasDerivAt (Real.cos ∘ fun s : ℝ => L * s / R) _ v from
      (Real.hasDerivAt_cos (L * v / R)).comp v hθ
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (L * s / R))
      (Real.cos (L * v / R) * (L / R)) v :=
    show HasDerivAt (Real.sin ∘ fun s : ℝ => L * s / R) _ v from
      (Real.hasDerivAt_sin (L * v / R)).comp v hθ
  have hcomp1 : ∀ (a b : ℝ),
      HasDerivAt (fun s : ℝ => Real.cos (L * s / R) * a + (R / L) * Real.sin (L * s / R) * b)
        (-(L / R) * Real.sin (L * v / R) * a + Real.cos (L * v / R) * b) v := by
    intro a b
    have h := (hcos.mul_const a).add ((hsin.const_mul (R / L)).mul_const b)
    have heq : (-Real.sin (L * v / R) * (L / R)) * a +
        ((R / L) * (Real.cos (L * v / R) * (L / R))) * b =
        -(L / R) * Real.sin (L * v / R) * a + Real.cos (L * v / R) * b := by
      field_simp [hL, hRn]
    rwa [heq] at h
  have hcomp2 : ∀ (a b : ℝ),
      HasDerivAt (fun s : ℝ => -(L / R) * Real.sin (L * s / R) * a + Real.cos (L * s / R) * b)
        (-(L ^ 2 / R ^ 2) * Real.cos (L * v / R) * a - (L / R) * Real.sin (L * v / R) * b) v := by
    intro a b
    have h := ((hsin.const_mul (-(L / R))).mul_const a).add (hcos.mul_const b)
    have heq : (-(L / R) * (Real.cos (L * v / R) * (L / R))) * a +
        (-Real.sin (L * v / R) * (L / R)) * b =
        -(L ^ 2 / R ^ 2) * Real.cos (L * v / R) * a - (L / R) * Real.sin (L * v / R) * b := by
      ring
    rwa [heq] at h
  constructor
  · refine hasDerivAt_coord5 fun i => ?_
    fin_cases i
    · exact hasDerivAt_const v (x 0)
    · exact hcomp1 (x 1) (u 1)
    · exact hcomp1 (x 2) (u 2)
    · exact hcomp1 (x 3) (u 3)
    · exact hcomp1 (x 4) (u 4)
  · refine hasDerivAt_coord5 fun i => ?_
    fin_cases i
    · exact hasDerivAt_const v 0
    · exact hcomp2 (x 1) (u 1)
    · exact hcomp2 (x 2) (u 2)
    · exact hcomp2 (x 3) (u 3)
    · exact hcomp2 (x 4) (u 4)

theorem greatCircle5Vel_zero {x u : Coord5} (R : ℝ) (hu0 : u 0 = 0) :
    greatCircle5Vel x u R 0 = u := by
  ext i
  fin_cases i
  · change (0 : ℝ) = u 0; exact hu0.symm
  · simp [greatCircle5Vel, Real.sin_zero, Real.cos_zero]
  · simp [greatCircle5Vel, Real.sin_zero, Real.cos_zero]
  · simp [greatCircle5Vel, Real.sin_zero, Real.cos_zero]
  · simp [greatCircle5Vel, Real.sin_zero, Real.cos_zero]

theorem greatCircle5Acc_zero (x u : Coord5) {R : ℝ} (hR : 0 < R) :
    greatCircle5Acc x u R 0 = -((norm2Coord5 u) ^ 2 / R) • eRad5 x R := by
  have hRn : R ≠ 0 := hR.ne'
  ext i
  fin_cases i
  · change (0 : ℝ) = -((norm2Coord5 u) ^ 2 / R) * 0; ring
  · change -((norm2Coord5 u) ^ 2 / R ^ 2) * Real.cos (norm2Coord5 u * 0 / R) * x 1 -
      (norm2Coord5 u / R) * Real.sin (norm2Coord5 u * 0 / R) * u 1 =
      -((norm2Coord5 u) ^ 2 / R) * (x 1 / R)
    simp only [mul_zero, zero_div, Real.cos_zero, Real.sin_zero, mul_one]
    field_simp [hRn]; ring
  · change -((norm2Coord5 u) ^ 2 / R ^ 2) * Real.cos (norm2Coord5 u * 0 / R) * x 2 -
      (norm2Coord5 u / R) * Real.sin (norm2Coord5 u * 0 / R) * u 2 =
      -((norm2Coord5 u) ^ 2 / R) * (x 2 / R)
    simp only [mul_zero, zero_div, Real.cos_zero, Real.sin_zero, mul_one]
    field_simp [hRn]; ring
  · change -((norm2Coord5 u) ^ 2 / R ^ 2) * Real.cos (norm2Coord5 u * 0 / R) * x 3 -
      (norm2Coord5 u / R) * Real.sin (norm2Coord5 u * 0 / R) * u 3 =
      -((norm2Coord5 u) ^ 2 / R) * (x 3 / R)
    simp only [mul_zero, zero_div, Real.cos_zero, Real.sin_zero, mul_one]
    field_simp [hRn]; ring
  · change -((norm2Coord5 u) ^ 2 / R ^ 2) * Real.cos (norm2Coord5 u * 0 / R) * x 4 -
      (norm2Coord5 u / R) * Real.sin (norm2Coord5 u * 0 / R) * u 4 =
      -((norm2Coord5 u) ^ 2 / R) * (x 4 / R)
    simp only [mul_zero, zero_div, Real.cos_zero, Real.sin_zero, mul_one]
    field_simp [hRn]; ring

theorem endMetricComp_differentiableAt (S : SmoothVacuumBlackHoleExterior)
    {x : Coord5} (hx : x ∈ endDomain S.R_end) (i j : Fin 5) :
    DifferentiableAt ℝ (fun z => endMetricComp S z i j) x := by
  let b₀ : UnivCov S := SubgroupCover.basepoint S.exterior (baseExtPt S) ⊥
  have hb₀ : covProj S b₀ ∈ extEndSet S := baseExtPt_mem_extEndSet S
  let c := endSheetOpenPartialHomeo S b₀ hb₀
  have hc := endSheetOpenPartialHomeo_mem_maximalAtlas S b₀ hb₀
  have hB := AtlasChart.metricInChart_smooth (gCov S).toPseudoRiemannianMetric c hc
  have hy_tgt : coord5ToEuc5 x ∈ c.target := by
    rw [show c.target = coord5ToEuc5.symm ⁻¹' endDomain S.R_end from rfl,
      mem_preimage, coord5ToEuc5.symm_apply_apply]
    exact hx
  let ui : Coord5 := Pi.single i 1
  let uj : Coord5 := Pi.single j 1
  have hsm : ContDiffAt ℝ ∞
      (fun z : Coord5 => AtlasChart.metricInChart (gCov S).toPseudoRiemannianMetric c
        (coord5ToEuc5 z) (coord5ToEuc5 ui) (coord5ToEuc5 uj)) x := by
    have h1 : ContDiffAt ℝ ∞
        (fun y : OrbitSpace.Model5 =>
          AtlasChart.metricInChart (gCov S).toPseudoRiemannianMetric c y
            (coord5ToEuc5 ui) (coord5ToEuc5 uj)) (coord5ToEuc5 x) :=
      (((hB.contDiffAt (c.open_target.mem_nhds hy_tgt)).clm_apply contDiffAt_const).clm_apply
        contDiffAt_const)
    exact h1.comp x (coord5ToEuc5.contDiff (n := ∞)).contDiffAt
  have hev : (fun z : Coord5 => AtlasChart.metricInChart (gCov S).toPseudoRiemannianMetric c
        (coord5ToEuc5 z) (coord5ToEuc5 ui) (coord5ToEuc5 uj)) =ᶠ[𝓝 x]
      (fun z : Coord5 => endMetricComp S z i j) := by
    filter_upwards [(isOpen_endDomain S.R_end).mem_nhds hx] with z hz
    exact endSheet_metricInChart_eq S b₀ hb₀ hz ui uj
  exact (hsm.congr_of_eventuallyEq hev.symm).differentiableAt (by simp)

theorem endSheet_metricRate_eq_and_bound (S : SmoothVacuumBlackHoleExterior)
    (q : UnivCov S) (hq : covProj S q ∈ extEndSet S)
    {x : Coord5} (hx : x ∈ endDomain S.R_end)
    {R : ℝ} (hR_pos : 0 < R)
    (hderiv_bd : ∀ i j : Fin 5,
      ‖fderiv ℝ (fun z => endMetricComp S z i j) x‖ ≤ (1 / 50000) / R)
    (d v₁ v₂ : Coord5) :
    let c := endSheetOpenPartialHomeo S q hq
    let p := endSheetChart S q hq x
    |(gCov S).toPseudoRiemannianMetric.metricRate
      (AtlasChart.field c (coord5ToEuc5 d))
      (AtlasChart.field c (coord5ToEuc5 v₁))
      (AtlasChart.field c (coord5ToEuc5 v₂)) p| ≤
      ((1 / 10000) / R) * norm2Coord5 d * norm2Coord5 v₁ * norm2Coord5 v₂ := by
  intro c p
  have hc := endSheetOpenPartialHomeo_mem_maximalAtlas S q hq
  have hy_tgt : coord5ToEuc5 x ∈ c.target := by
    rw [show c.target = coord5ToEuc5.symm ⁻¹' endDomain S.R_end from rfl,
      mem_preimage, coord5ToEuc5.symm_apply_apply]
    exact hx
  have hsymm_p : c.symm (coord5ToEuc5 x) = p := by
    change endSheetChart S q hq (coord5ToEuc5.symm (coord5ToEuc5 x)) = p
    rw [coord5ToEuc5.symm_apply_apply]
  have hp_src : p ∈ c.source := hsymm_p ▸ c.map_target hy_tgt
  have hcp : c p = coord5ToEuc5 x := by
    rw [← hsymm_p, c.right_inv hy_tgt]
  -- Evaluate `metricRate` via `AtlasChart.rate`
  let F : OrbitSpace.Model5 → ℝ := fun y =>
    (gCov S).toPseudoRiemannianMetric.pairField
      (AtlasChart.field c (coord5ToEuc5 v₁))
      (AtlasChart.field c (coord5ToEuc5 v₂)) (c.symm y)
  have hrate : (gCov S).toPseudoRiemannianMetric.metricRate
      (AtlasChart.field c (coord5ToEuc5 d))
      (AtlasChart.field c (coord5ToEuc5 v₁))
      (AtlasChart.field c (coord5ToEuc5 v₂)) p =
      fderiv ℝ F (coord5ToEuc5 x) (coord5ToEuc5 d) := by
    unfold PseudoRiemannianMetric.metricRate
    rw [AtlasChart.rate c hc hp_src, hcp]
  have hev_F : F =ᶠ[𝓝 (coord5ToEuc5 x)]
      ((fun z : Coord5 => endMetricBilin S z v₁ v₂) ∘ coord5ToEuc5.symm) := by
    filter_upwards [c.open_target.mem_nhds hy_tgt] with y hy
    change AtlasChart.metricInChart (gCov S).toPseudoRiemannianMetric c y
      (coord5ToEuc5 v₁) (coord5ToEuc5 v₂) = endMetricBilin S (coord5ToEuc5.symm y) v₁ v₂
    have hz : coord5ToEuc5.symm y ∈ endDomain S.R_end := hy
    have hy_eq : coord5ToEuc5 (coord5ToEuc5.symm y) = y := coord5ToEuc5.apply_symm_apply y
    conv_lhs => rw [← hy_eq]
    exact endSheet_metricInChart_eq S q hq hz v₁ v₂
  have hfd_bilin : HasFDerivAt (fun z : Coord5 => endMetricBilin S z v₁ v₂)
      (∑ i : Fin 5, ∑ j : Fin 5,
        (v₁ i * v₂ j) • fderiv ℝ (fun z => endMetricComp S z i j) x) x := by
    have hsum : HasFDerivAt
        (fun z : Coord5 => ∑ i : Fin 5, ∑ j : Fin 5, v₁ i * v₂ j * endMetricComp S z i j)
        (∑ i : Fin 5, ∑ j : Fin 5,
          (v₁ i * v₂ j) • fderiv ℝ (fun z => endMetricComp S z i j) x) x := by
      have h1 := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) =>
        HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) =>
          ((endMetricComp_differentiableAt S hx i j).hasFDerivAt.const_mul (v₁ i * v₂ j))
      have hfn : (∑ i ∈ (Finset.univ : Finset (Fin 5)),
          ∑ j ∈ (Finset.univ : Finset (Fin 5)),
          fun z : Coord5 => (v₁ i * v₂ j) * endMetricComp S z i j) =
          (fun z : Coord5 => ∑ i : Fin 5, ∑ j : Fin 5, v₁ i * v₂ j * endMetricComp S z i j) := by
        funext z
        simp [Finset.sum_apply]
      rwa [hfn] at h1
    have hfn2 : (fun z : Coord5 => ∑ i : Fin 5, ∑ j : Fin 5,
        v₁ i * v₂ j * endMetricComp S z i j) =
        (fun z : Coord5 => endMetricBilin S z v₁ v₂) :=
      funext fun z => (endMetricBilin_expand S z v₁ v₂).symm
    rwa [hfn2] at hsum
  have hfd_comp : HasFDerivAt ((fun z : Coord5 => endMetricBilin S z v₁ v₂) ∘ coord5ToEuc5.symm)
      ((∑ i : Fin 5, ∑ j : Fin 5,
        (v₁ i * v₂ j) • fderiv ℝ (fun z => endMetricComp S z i j) x).comp
        coord5ToEuc5.symm.toContinuousLinearMap) (coord5ToEuc5 x) := by
    have hpt : coord5ToEuc5.symm (coord5ToEuc5 x) = x := coord5ToEuc5.symm_apply_apply x
    exact (hpt ▸ hfd_bilin).comp (coord5ToEuc5 x) coord5ToEuc5.symm.hasFDerivAt
  have hF_eq : fderiv ℝ F (coord5ToEuc5 x) (coord5ToEuc5 d) =
      ∑ i : Fin 5, ∑ j : Fin 5,
        (v₁ i * v₂ j) * fderiv ℝ (fun z => endMetricComp S z i j) x d := by
    rw [(hfd_comp.congr_of_eventuallyEq hev_F).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      coord5ToEuc5.symm_apply_apply, sum_apply,
      smul_apply, smul_eq_mul]
  rw [hrate, hF_eq]
  have hd_norm : ‖d‖ ≤ norm2Coord5 d := by
    rw [pi_norm_le_iff_of_nonneg (norm2Coord5_nonneg d)]
    intro i
    rw [Real.norm_eq_abs]
    exact abs_coord_le_norm2Coord5 d i
  have hterm_bd : ∀ i j : Fin 5,
      |fderiv ℝ (fun z => endMetricComp S z i j) x d| ≤
        ((1 / 50000) / R) * norm2Coord5 d := by
    intro i j
    calc |fderiv ℝ (fun z => endMetricComp S z i j) x d|
        = ‖fderiv ℝ (fun z => endMetricComp S z i j) x d‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (fun z => endMetricComp S z i j) x‖ * ‖d‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((1 / 50000) / R) * norm2Coord5 d :=
          mul_le_mul (hderiv_bd i j) hd_norm (norm_nonneg d) (by positivity)
  calc |∑ i : Fin 5, ∑ j : Fin 5,
        (v₁ i * v₂ j) * fderiv ℝ (fun z => endMetricComp S z i j) x d|
      ≤ ∑ i : Fin 5, |∑ j : Fin 5,
          (v₁ i * v₂ j) * fderiv ℝ (fun z => endMetricComp S z i j) x d| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 5, ∑ j : Fin 5,
          |(v₁ i * v₂ j) * fderiv ℝ (fun z => endMetricComp S z i j) x d| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 5, ∑ j : Fin 5,
          (|v₁ i| * |v₂ j|) * (((1 / 50000) / R) * norm2Coord5 d) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hterm_bd i j)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (((1 / 50000) / R) * norm2Coord5 d) *
          ((∑ i : Fin 5, |v₁ i|) * (∑ j : Fin 5, |v₂ j|)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ (((1 / 50000) / R) * norm2Coord5 d) * (5 * norm2Coord5 v₁ * norm2Coord5 v₂) :=
        mul_le_mul_of_nonneg_left (sum_abs_mul_sum_abs_le_five v₁ v₂)
          (mul_nonneg (by positivity) (norm2Coord5_nonneg d))
    _ = ((1 / 10000) / R) * norm2Coord5 d * norm2Coord5 v₁ * norm2Coord5 v₂ := by ring

/-- Chart velocity and Koszul second-fundamental-form acceleration pairing of a great circle
`γ v = endSheetChart S q hq (greatCircle5 x u R v)` on `S_R(x 0)`. -/
theorem endSheet_greatCircle_jet_and_acc_bound (S : SmoothVacuumBlackHoleExterior)
    (q : UnivCov S) (hq : covProj S q ∈ extEndSet S)
    {R : ℝ} (hR_end : S.R_end < R)
    {x u : Coord5} (hr : spatialRadius x = R) (htan : IsSphereTan5 x u)
    (hu : 0 < norm2Coord5 u)
    (hderiv_bd : ∀ i j : Fin 5,
      ‖fderiv ℝ (fun z => endMetricComp S z i j) x‖ ≤ (1 / 50000) / R) :
    let c := endSheetOpenPartialHomeo S q hq
    let p := endSheetChart S q hq x
    let γ : ℝ → UnivCov S := fun v => endSheetChart S q hq (greatCircle5 x u R v)
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, OrbitSpace.Model5) ∞ γ ∧
      γ 0 = p ∧
      curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) γ 0 =
        AtlasChart.field c (coord5ToEuc5 u) p ∧
      ∀ (k : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) p),
        let kc : Coord5 := coord5ToEuc5.symm
          (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) c p k)
        |(gCov S).form p
          (Jacobi.alongRate (DCov S) γ (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) γ) 0) k -
          (-((norm2Coord5 u) ^ 2 / R) * endMetricBilin S x (eRad5 x R) kc)| ≤
          ((3 / 20000) / R) * (norm2Coord5 u) ^ 2 * norm2Coord5 kc := by
  intro c p γ
  have hR_pos : 0 < R := lt_trans S.R_end_pos hR_end
  have hx_end : x ∈ endDomain S.R_end := by
    change S.R_end < spatialRadius x; rw [hr]; exact hR_end
  have hσ_end : ∀ v : ℝ, greatCircle5 x u R v ∈ endDomain S.R_end := by
    intro v
    change S.R_end < spatialRadius (greatCircle5 x u R v)
    rw [greatCircle5_spatialRadius hR_pos hr htan hu v]
    exact hR_end
  have hσ_sm : ContDiff ℝ ∞ (greatCircle5 x u R) := greatCircle5_contDiff x u R
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, OrbitSpace.Model5) ∞ γ := fun v =>
    ((endSheetChart_contMDiffOn S q hq).contMDiffAt
      ((isOpen_endDomain S.R_end).mem_nhds (hσ_end v))).comp v hσ_sm.contMDiff.contMDiffAt
  have hγ0 : γ 0 = p := congrArg (endSheetChart S q hq) (greatCircle5_zero x u R)
  have hc := endSheetOpenPartialHomeo_mem_maximalAtlas S q hq
  have hp_src : p ∈ c.source := by
    rw [show c.source = endSheet S q from rfl]
    exact endSheetChart_mem S q hq hx_end
  have hγv_src : ∀ v : ℝ, γ v ∈ c.source := fun v => by
    rw [show c.source = endSheet S q from rfl]
    exact endSheetChart_mem S q hq (hσ_end v)
  -- `c (γ v) = coord5ToEuc5 (greatCircle5 x u R v)` for all `v`
  have hcγ_eq : ∀ v : ℝ, c (γ v) = coord5ToEuc5 (greatCircle5 x u R v) := fun v => by
    change coord5ToEuc5 (S.endChartInv (covProjM S (endSheetChart S q hq (greatCircle5 x u R v)))) = _
    rw [endSheetChart_left_inv S q hq (hσ_end v)]
  -- Compute `chartField c γ (curveVelocity γ) v = coord5ToEuc5 (greatCircle5Vel x u R v)`
  have hcf_vel : ∀ v : ℝ,
      GeodesicExponential.chartField c γ (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) γ) v =
        coord5ToEuc5 (greatCircle5Vel x u R v) := by
    intro v
    have hch := mfderiv_comp_apply v
      ((contMDiffAt_of_mem_maximalAtlas hc (hγv_src v)).mdifferentiableAt (by simp))
      ((hγ_sm v).mdifferentiableAt (by simp)) (1 : ℝ)
    have hfn : c ∘ γ = coord5ToEuc5 ∘ greatCircle5 x u R := funext hcγ_eq
    have hd_euc : HasDerivAt (coord5ToEuc5 ∘ greatCircle5 x u R)
        (coord5ToEuc5 (greatCircle5Vel x u R v)) v :=
      coord5ToEuc5.hasFDerivAt.comp_hasDerivAt v (greatCircle5_hasDerivAt hR_pos hu v).1
    have hmf_euc : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, OrbitSpace.Model5) (coord5ToEuc5 ∘ greatCircle5 x u R) v
        (1 : ℝ) : OrbitSpace.Model5) = coord5ToEuc5 (greatCircle5Vel x u R v) := by
      rw [mfderiv_eq_fderiv, hd_euc.hasFDerivAt.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.toSpanSingleton_apply]
      have h1 : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) v) (1 : ℝ) = (1 : ℝ) := rfl
      have h2 : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := OrbitSpace.Model5)
          ((coord5ToEuc5 ∘ greatCircle5 x u R) v)).symm
          (coord5ToEuc5 (greatCircle5Vel x u R v)) =
          coord5ToEuc5 (greatCircle5Vel x u R v) := rfl
      rw [h1, one_smul]
      exact h2
    have hm1 := congrArg (fun w : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) _ => (w : OrbitSpace.Model5))
      hch.symm
    rw [hfn, hmf_euc] at hm1
    exact hm1
  have hvel0 : curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) γ 0 =
      AtlasChart.field c (coord5ToEuc5 u) p := by
    have hγ0_src : γ 0 ∈ c.source := hγv_src 0
    have h1 : mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) c (γ 0)
        (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) γ 0) =
        coord5ToEuc5 u := by
      have h0 := hcf_vel 0
      rw [greatCircle5Vel_zero R htan.1] at h0
      exact h0
    have h2 : mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) c (γ 0)
        (AtlasChart.field c (coord5ToEuc5 u) (γ 0)) = coord5ToEuc5 u :=
      AtlasChart.push_field c hc (coord5ToEuc5 u) hγ0_src
    have heq_γ0 : curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) γ 0 =
        AtlasChart.field c (coord5ToEuc5 u) (γ 0) :=
      (AtlasChart.deriv_invertible c hc hγ0_src).injective (h1.trans h2.symm)
    have hm : (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) γ 0 : OrbitSpace.Model5) =
        (AtlasChart.field c (coord5ToEuc5 u) p : OrbitSpace.Model5) := by
      have hm0 := congrArg
        (fun w : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) (γ 0) => (w : OrbitSpace.Model5)) heq_γ0
      have hpt_f : ∀ {q₁ q₂ : UnivCov S} (hq_eq : q₁ = q₂),
          (AtlasChart.field c (coord5ToEuc5 u) q₁ : OrbitSpace.Model5) =
            (AtlasChart.field c (coord5ToEuc5 u) q₂ : OrbitSpace.Model5) := by
        rintro _ _ rfl; rfl
      exact hm0.trans (hpt_f hγ0)
    exact tangentSpace_eq_of_model_eq hm
  refine ⟨hγ_sm, hγ0, hvel0, ?_⟩
  intro k kc
  -- Express `k` and `Jacobi.alongRate (DCov S) γ (curveVelocity γ) 0` in the chart frame `AtlasChart.field c`
  have hk_eq : k = AtlasChart.field c (coord5ToEuc5 kc) p := by
    apply (AtlasChart.deriv_invertible c hc hp_src).injective
    rw [AtlasChart.push_field c hc (coord5ToEuc5 kc) hp_src]
    dsimp only [kc]
    rw [coord5ToEuc5.apply_symm_apply]
  have hV_sm : Jacobi.SmoothAt γ (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) γ) 0 := by
    let : ChartedSpace (OrbitSpace.Model5 × OrbitSpace.Model5)
        (TangentBundle 𝓘(ℝ, OrbitSpace.Model5) (UnivCov S)) :=
      GeodesicFlow.tangentProductCharts (E := OrbitSpace.Model5) (M := UnivCov S)
    let : IsManifold 𝓘(ℝ, OrbitSpace.Model5 × OrbitSpace.Model5) ∞
        (TangentBundle 𝓘(ℝ, OrbitSpace.Model5) (UnivCov S)) :=
      GeodesicFlow.tangentProductManifold (E := OrbitSpace.Model5) (M := UnivCov S)
    unfold Jacobi.SmoothAt Jacobi.fieldLift
    have h := GeodesicFlow.tangentLift_smoothAt (E := OrbitSpace.Model5) (hγ_sm 0)
    rw [modelWithCornersSelf_prod] at h
    exact h
  have hrate_c := Jacobi.alongRate_chart (DCov S) c hc (hγv_src 0) (hγ_sm 0) hV_sm
  have hd_cf : deriv (GeodesicExponential.chartField c γ
      (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) γ)) 0 =
      coord5ToEuc5 (-((norm2Coord5 u) ^ 2 / R) • eRad5 x R) := by
    rw [funext hcf_vel]
    have hd := coord5ToEuc5.hasFDerivAt.comp_hasDerivAt 0
      (greatCircle5_hasDerivAt (x := x) hR_pos hu 0).2
    rw [greatCircle5Acc_zero x u hR_pos] at hd
    exact hd.deriv
  have hcf0 : GeodesicExponential.chartField c γ
      (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) γ) 0 = coord5ToEuc5 u := by
    rw [hcf_vel 0, greatCircle5Vel_zero R htan.1]
  have hcv0 : GeodesicExponential.chartVelocity c γ 0 = coord5ToEuc5 u := hcf0
  rw [hd_cf, hcf0, hcv0] at hrate_c
  let a_vec : Coord5 := -((norm2Coord5 u) ^ 2 / R) • eRad5 x R
  let Γp := AtlasChart.connectionSymbol (Module.finBasis ℝ OrbitSpace.Model5) c (DCov S) p
  have hΓ_eq : AtlasChart.connectionSymbol (Module.finBasis ℝ OrbitSpace.Model5) c (DCov S) (γ 0)
      (coord5ToEuc5 u) (coord5ToEuc5 u) = Γp (coord5ToEuc5 u) (coord5ToEuc5 u) := by
    rw [hγ0]
  rw [hΓ_eq] at hrate_c
  -- Identify `alongRate` at `p` as `field c (coord5ToEuc5 a_vec) p + D (field c u) p (field c u p)`
  have hΓ_field : AtlasChart.field c (Γp (coord5ToEuc5 u) (coord5ToEuc5 u)) p =
      (DCov S) (AtlasChart.field c (coord5ToEuc5 u)) p
        (AtlasChart.field c (coord5ToEuc5 u) p) := by
    apply (AtlasChart.deriv_invertible c hc hp_src).injective
    rw [AtlasChart.push_field c hc _ hp_src]
    exact AtlasChart.connectionSymbol_apply (Module.finBasis ℝ OrbitSpace.Model5) c hc
      (DCov S) hp_src (coord5ToEuc5 u) (coord5ToEuc5 u)
  have hacc_p : (hγ0 ▸ Jacobi.alongRate (DCov S) γ
      (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) γ) 0 :
      TangentSpace 𝓘(ℝ, OrbitSpace.Model5) p) =
      AtlasChart.field c (coord5ToEuc5 a_vec) p +
        (DCov S) (AtlasChart.field c (coord5ToEuc5 u)) p
          (AtlasChart.field c (coord5ToEuc5 u) p) := by
    apply (AtlasChart.deriv_invertible c hc hp_src).injective
    rw [map_add, AtlasChart.push_field c hc _ hp_src, ← hΓ_field,
      AtlasChart.push_field c hc _ hp_src]
    have hcast_mf : ∀ {q₁ q₂ : UnivCov S} (hq_eq : q₁ = q₂)
        (w : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) q₁),
        mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) c q₂ (hq_eq ▸ w) =
          mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) c q₁ w := by
      rintro _ _ rfl _; rfl
    rw [hcast_mf hγ0]
    exact hrate_c
  have hform_split : (gCov S).form p
      (Jacobi.alongRate (DCov S) γ (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) γ) 0) k =
      endMetricBilin S x a_vec kc +
        (gCov S).form p ((DCov S) (AtlasChart.field c (coord5ToEuc5 u)) p
          (AtlasChart.field c (coord5ToEuc5 u) p))
          (AtlasChart.field c (coord5ToEuc5 kc) p) := by
    have heq_al : (Jacobi.alongRate (DCov S) γ
        (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) γ) 0 :
        TangentSpace 𝓘(ℝ, OrbitSpace.Model5) p) =
        AtlasChart.field c (coord5ToEuc5 a_vec) p +
          (DCov S) (AtlasChart.field c (coord5ToEuc5 u)) p
            (AtlasChart.field c (coord5ToEuc5 u) p) := by
      apply tangentSpace_eq_of_model_eq
      have hcast_m : ∀ {q₁ q₂ : UnivCov S} (hq_eq : q₁ = q₂)
          (w : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) q₁),
          ((hq_eq ▸ w : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) q₂) : OrbitSpace.Model5) =
            (w : OrbitSpace.Model5) := by
        rintro _ _ rfl _; rfl
      have hm := congrArg
        (fun w : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) p => (w : OrbitSpace.Model5)) hacc_p
      rwa [hcast_m hγ0] at hm
    rw [heq_al, hk_eq, map_add, add_apply]
    congr 1
    have hsymm_p : c.symm (coord5ToEuc5 x) = p := by
      change endSheetChart S q hq (coord5ToEuc5.symm (coord5ToEuc5 x)) = p
      rw [coord5ToEuc5.symm_apply_apply]
    have hmc := endSheet_metricInChart_eq S q hq hx_end a_vec kc
    change (gCov S).form (c.symm (coord5ToEuc5 x))
      (AtlasChart.field c (coord5ToEuc5 a_vec) (c.symm (coord5ToEuc5 x)))
      (AtlasChart.field c (coord5ToEuc5 kc) (c.symm (coord5ToEuc5 x))) = _ at hmc
    rwa [hsymm_p] at hmc
  have ha_bilin : endMetricBilin S x a_vec kc =
      -((norm2Coord5 u) ^ 2 / R) * endMetricBilin S x (eRad5 x R) kc := by
    dsimp only [endMetricBilin, a_vec]
    simp only [map_smul, smul_apply, smul_eq_mul]
  rw [hform_split, ha_bilin, add_sub_cancel_left]
  -- Bound the Koszul pairing via `AtlasChart.koszul` and `endSheet_metricRate_eq_and_bound`
  have hkos := AtlasChart.koszul c hc (gCov S).toPseudoRiemannianMetric (DCov S)
    (DCov_compatible S) (DCov_torsion S) hp_src
    (coord5ToEuc5 u) (coord5ToEuc5 u) (coord5ToEuc5 kc)
  have hr1 : |(gCov S).toPseudoRiemannianMetric.metricRate
      (AtlasChart.field c (coord5ToEuc5 u))
      (AtlasChart.field c (coord5ToEuc5 u))
      (AtlasChart.field c (coord5ToEuc5 kc)) p| ≤
      ((1 / 10000) / R) * norm2Coord5 u * norm2Coord5 u * norm2Coord5 kc :=
    endSheet_metricRate_eq_and_bound S q hq hx_end hR_pos hderiv_bd u u kc
  have hr2 : |(gCov S).toPseudoRiemannianMetric.metricRate
      (AtlasChart.field c (coord5ToEuc5 u))
      (AtlasChart.field c (coord5ToEuc5 kc))
      (AtlasChart.field c (coord5ToEuc5 u)) p| ≤
      ((1 / 10000) / R) * norm2Coord5 u * norm2Coord5 kc * norm2Coord5 u :=
    endSheet_metricRate_eq_and_bound S q hq hx_end hR_pos hderiv_bd u kc u
  have hr3 : |(gCov S).toPseudoRiemannianMetric.metricRate
      (AtlasChart.field c (coord5ToEuc5 kc))
      (AtlasChart.field c (coord5ToEuc5 u))
      (AtlasChart.field c (coord5ToEuc5 u)) p| ≤
      ((1 / 10000) / R) * norm2Coord5 kc * norm2Coord5 u * norm2Coord5 u :=
    endSheet_metricRate_eq_and_bound S q hq hx_end hR_pos hderiv_bd kc u u
  have habs2 : |2 * (gCov S).form p
      ((DCov S) (AtlasChart.field c (coord5ToEuc5 u)) p
        (AtlasChart.field c (coord5ToEuc5 u) p))
      (AtlasChart.field c (coord5ToEuc5 kc) p)| ≤
      2 * (((3 / 20000) / R) * (norm2Coord5 u) ^ 2 * norm2Coord5 kc) := by
    rw [hkos]
    calc |(gCov S).toPseudoRiemannianMetric.metricRate
            (AtlasChart.field c (coord5ToEuc5 u))
            (AtlasChart.field c (coord5ToEuc5 u))
            (AtlasChart.field c (coord5ToEuc5 kc)) p +
          (gCov S).toPseudoRiemannianMetric.metricRate
            (AtlasChart.field c (coord5ToEuc5 u))
            (AtlasChart.field c (coord5ToEuc5 kc))
            (AtlasChart.field c (coord5ToEuc5 u)) p -
          (gCov S).toPseudoRiemannianMetric.metricRate
            (AtlasChart.field c (coord5ToEuc5 kc))
            (AtlasChart.field c (coord5ToEuc5 u))
            (AtlasChart.field c (coord5ToEuc5 u)) p|
        ≤ |(gCov S).toPseudoRiemannianMetric.metricRate
            (AtlasChart.field c (coord5ToEuc5 u))
            (AtlasChart.field c (coord5ToEuc5 u))
            (AtlasChart.field c (coord5ToEuc5 kc)) p| +
          |(gCov S).toPseudoRiemannianMetric.metricRate
            (AtlasChart.field c (coord5ToEuc5 u))
            (AtlasChart.field c (coord5ToEuc5 kc))
            (AtlasChart.field c (coord5ToEuc5 u)) p| +
          |(gCov S).toPseudoRiemannianMetric.metricRate
            (AtlasChart.field c (coord5ToEuc5 kc))
            (AtlasChart.field c (coord5ToEuc5 u))
            (AtlasChart.field c (coord5ToEuc5 u)) p| := by
          refine (abs_sub _ _).trans ?_
          linarith [abs_add_le
            ((gCov S).toPseudoRiemannianMetric.metricRate
              (AtlasChart.field c (coord5ToEuc5 u))
              (AtlasChart.field c (coord5ToEuc5 u))
              (AtlasChart.field c (coord5ToEuc5 kc)) p)
            ((gCov S).toPseudoRiemannianMetric.metricRate
              (AtlasChart.field c (coord5ToEuc5 u))
              (AtlasChart.field c (coord5ToEuc5 kc))
              (AtlasChart.field c (coord5ToEuc5 u)) p)]
      _ ≤ ((1 / 10000) / R) * norm2Coord5 u * norm2Coord5 u * norm2Coord5 kc +
          ((1 / 10000) / R) * norm2Coord5 u * norm2Coord5 kc * norm2Coord5 u +
          ((1 / 10000) / R) * norm2Coord5 kc * norm2Coord5 u * norm2Coord5 u := by
          linarith [hr1, hr2, hr3]
      _ = 2 * (((3 / 20000) / R) * (norm2Coord5 u) ^ 2 * norm2Coord5 kc) := by ring
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs2
  linarith

/-! ## Section 4B: Quaternion 3-Frame, Gram--Schmidt Orthonormalization & Null-Normal Bounds -/

/-- Quaternion tangent frame on `S_R(x 0)` (`R > 0`), globally Euclidean-orthonormal on `W_x`. -/
def quatFrame5 (x : Coord5) (R : ℝ) : Fin 3 → Coord5
  | 0 => ![0, -(x 2 / R), x 1 / R, -(x 4 / R), x 3 / R]
  | 1 => ![0, -(x 3 / R), x 4 / R, x 1 / R, -(x 2 / R)]
  | 2 => ![0, -(x 4 / R), -(x 3 / R), x 2 / R, x 1 / R]

theorem quatFrame5_props {x : Coord5} {R : ℝ} (hR : 0 < R) (hr : spatialRadius x = R) :
    (∀ i : Fin 3, IsSphereTan5 x (quatFrame5 x R i)) ∧
      (∀ i j : Fin 3, minkBilin5 (quatFrame5 x R i) (quatFrame5 x R j) =
        if i = j then 1 else 0) ∧
      (∀ i : Fin 3, norm2Coord5 (quatFrame5 x R i) = 1) := by
  have hRn : R ≠ 0 := hR.ne'
  have hq_sq : (x 1 / R) ^ 2 + (x 2 / R) ^ 2 + (x 3 / R) ^ 2 + (x 4 / R) ^ 2 = 1 := by
    have hx_sq : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 = R ^ 2 := by
      have h1 : (spatialRadius x) ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
        unfold spatialRadius; exact Real.sq_sqrt (by positivity)
      linarith [hr ▸ h1]
    have hdiv : (x 1 / R) ^ 2 + (x 2 / R) ^ 2 + (x 3 / R) ^ 2 + (x 4 / R) ^ 2 =
        (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) / R ^ 2 := by
      field_simp [hRn]
    rw [hdiv, hx_sq, div_self (pow_ne_zero 2 hRn)]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨rfl, ?_⟩
      change x 1 * -(x 2 / R) + x 2 * (x 1 / R) + x 3 * -(x 4 / R) + x 4 * (x 3 / R) = 0
      ring
    · refine ⟨rfl, ?_⟩
      change x 1 * -(x 3 / R) + x 2 * (x 4 / R) + x 3 * (x 1 / R) + x 4 * -(x 2 / R) = 0
      ring
    · refine ⟨rfl, ?_⟩
      change x 1 * -(x 4 / R) + x 2 * -(x 3 / R) + x 3 * (x 2 / R) + x 4 * (x 1 / R) = 0
      ring
  · intro i j
    fin_cases i <;> fin_cases j
    · change -0 * 0 + -(x 2 / R) * -(x 2 / R) + (x 1 / R) * (x 1 / R) +
        -(x 4 / R) * -(x 4 / R) + (x 3 / R) * (x 3 / R) = 1
      linarith [hq_sq]
    · change -0 * 0 + -(x 2 / R) * -(x 3 / R) + (x 1 / R) * (x 4 / R) +
        -(x 4 / R) * (x 1 / R) + (x 3 / R) * -(x 2 / R) = 0
      ring
    · change -0 * 0 + -(x 2 / R) * -(x 4 / R) + (x 1 / R) * -(x 3 / R) +
        -(x 4 / R) * (x 2 / R) + (x 3 / R) * (x 1 / R) = 0
      ring
    · change -0 * 0 + -(x 3 / R) * -(x 2 / R) + (x 4 / R) * (x 1 / R) +
        (x 1 / R) * -(x 4 / R) + -(x 2 / R) * (x 3 / R) = 0
      ring
    · change -0 * 0 + -(x 3 / R) * -(x 3 / R) + (x 4 / R) * (x 4 / R) +
        (x 1 / R) * (x 1 / R) + -(x 2 / R) * -(x 2 / R) = 1
      linarith [hq_sq]
    · change -0 * 0 + -(x 3 / R) * -(x 4 / R) + (x 4 / R) * -(x 3 / R) +
        (x 1 / R) * (x 2 / R) + -(x 2 / R) * (x 1 / R) = 0
      ring
    · change -0 * 0 + -(x 4 / R) * -(x 2 / R) + -(x 3 / R) * (x 1 / R) +
        (x 2 / R) * -(x 4 / R) + (x 1 / R) * (x 3 / R) = 0
      ring
    · change -0 * 0 + -(x 4 / R) * -(x 3 / R) + -(x 3 / R) * (x 4 / R) +
        (x 2 / R) * (x 1 / R) + (x 1 / R) * -(x 2 / R) = 0
      ring
    · change -0 * 0 + -(x 4 / R) * -(x 4 / R) + -(x 3 / R) * -(x 3 / R) +
        (x 2 / R) * (x 2 / R) + (x 1 / R) * (x 1 / R) = 1
      linarith [hq_sq]
  · intro i
    have hsq : (norm2Coord5 (quatFrame5 x R i)) ^ 2 = 1 := by
      rw [norm2Coord5_sq, Fin.sum_univ_five]
      fin_cases i
      · change (0 : ℝ) ^ 2 + (-(x 2 / R)) ^ 2 + (x 1 / R) ^ 2 +
          (-(x 4 / R)) ^ 2 + (x 3 / R) ^ 2 = 1
        linarith [hq_sq]
      · change (0 : ℝ) ^ 2 + (-(x 3 / R)) ^ 2 + (x 4 / R) ^ 2 +
          (x 1 / R) ^ 2 + (-(x 2 / R)) ^ 2 = 1
        linarith [hq_sq]
      · change (0 : ℝ) ^ 2 + (-(x 4 / R)) ^ 2 + (-(x 3 / R)) ^ 2 +
          (x 2 / R) ^ 2 + (x 1 / R) ^ 2 = 1
        linarith [hq_sq]
    nlinarith [norm2Coord5_nonneg (quatFrame5 x R i)]

private theorem isSphereTan5_smul {x w : Coord5} (c : ℝ) (hw : IsSphereTan5 x w) :
    IsSphereTan5 x (c • w) := by
  refine ⟨by simp [hw.1], ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  calc x 1 * (c * w 1) + x 2 * (c * w 2) + x 3 * (c * w 3) + x 4 * (c * w 4)
      = c * (x 1 * w 1 + x 2 * w 2 + x 3 * w 3 + x 4 * w 4) := by ring
    _ = 0 := by rw [hw.2, mul_zero]

private theorem isSphereTan5_sub {x w₁ w₂ : Coord5}
    (h1 : IsSphereTan5 x w₁) (h2 : IsSphereTan5 x w₂) :
    IsSphereTan5 x (w₁ - w₂) := by
  refine ⟨by simp [h1.1, h2.1], ?_⟩
  simp only [Pi.sub_apply]
  linarith [h1.2, h2.2]

private theorem minkBilin5_eq_spatial_of_zero {u v : Coord5} (hu0 : u 0 = 0) :
    minkBilin5 u v = u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 := by
  unfold minkBilin5
  rw [hu0]
  ring

private theorem minkBilin5_self_of_zero {u : Coord5} (hu0 : u 0 = 0) :
    minkBilin5 u u = (norm2Coord5 u) ^ 2 := by
  rw [minkBilin5_eq_spatial_of_zero hu0, norm2Coord5_sq, Fin.sum_univ_five, hu0]
  ring

private theorem endMetricBilin_symm (S : SmoothVacuumBlackHoleExterior) (x u v : Coord5) :
    endMetricBilin S x u v = endMetricBilin S x v u :=
  S.g.symmetric (S.endChart x) _ _

/-- Gram--Schmidt `endMetricBilin S x`-orthonormal 3-frame on `W_x` with uniform Euclidean norm
bounds `(norm2Coord5 (u₀ i))² ∈ [9/10, 11/10]`. -/
theorem exists_orthonormal_sphereTan_frame (S : SmoothVacuumBlackHoleExterior)
    {x : Coord5} {R : ℝ} (hR : 0 < R) (hr : spatialRadius x = R)
    (hcomp : ∀ i j : Fin 5, |endMetricComp S x i j - minkowski5 i j| ≤ 1 / 500) :
    ∃ u₀ : Fin 3 → Coord5,
      (∀ i : Fin 3, IsSphereTan5 x (u₀ i)) ∧
      (∀ i j : Fin 3, endMetricBilin S x (u₀ i) (u₀ j) = if i = j then 1 else 0) ∧
      (∀ i : Fin 3,
        9 / 10 ≤ (norm2Coord5 (u₀ i)) ^ 2 ∧ (norm2Coord5 (u₀ i)) ^ 2 ≤ 11 / 10) := by
  obtain ⟨hb_tan, hb_orth, hb_norm⟩ := quatFrame5_props hR hr
  let b := quatFrame5 x R
  have hB_self_bounds : ∀ w : Coord5, w 0 = 0 →
      (99 / 100) * (norm2Coord5 w) ^ 2 ≤ endMetricBilin S x w w ∧
        endMetricBilin S x w w ≤ (101 / 100) * (norm2Coord5 w) ^ 2 := by
    intro w hw0
    have hap := abs_sub_le_iff.mp (endMetricBilin_approx S hcomp w w)
    rw [minkBilin5_self_of_zero hw0] at hap
    exact ⟨by nlinarith [hap.2], by nlinarith [hap.1]⟩
  have hnorm_of_unit : ∀ w : Coord5, w 0 = 0 → endMetricBilin S x w w = 1 →
      9 / 10 ≤ (norm2Coord5 w) ^ 2 ∧ (norm2Coord5 w) ^ 2 ≤ 11 / 10 := by
    intro w hw0 hBw
    obtain ⟨h1, h2⟩ := hB_self_bounds w hw0
    rw [hBw] at h1 h2
    exact ⟨by linarith, by linarith⟩
  -- Vector 0
  have hBb0 : 99 / 100 ≤ endMetricBilin S x (b 0) (b 0) := by
    have h := (hB_self_bounds (b 0) (hb_tan 0).1).1
    rw [hb_norm 0, one_pow, mul_one] at h; exact h
  let n₀ := Real.sqrt (endMetricBilin S x (b 0) (b 0))
  have hn₀_pos : 0 < n₀ := Real.sqrt_pos.mpr (by linarith)
  let e₀ : Coord5 := (1 / n₀) • b 0
  have he₀_tan : IsSphereTan5 x e₀ := isSphereTan5_smul _ (hb_tan 0)
  have he₀_unit : endMetricBilin S x e₀ e₀ = 1 := by
    have hsq : n₀ ^ 2 = endMetricBilin S x (b 0) (b 0) := Real.sq_sqrt (by linarith)
    have hexp : endMetricBilin S x e₀ e₀ = (1 / n₀) * ((1 / n₀) * endMetricBilin S x (b 0) (b 0)) := by
      dsimp only [endMetricBilin, e₀]
      simp only [map_smul, smul_apply, smul_eq_mul]
    rw [hexp, ← hsq]
    field_simp [hn₀_pos.ne']
  have he₀_n : 9 / 10 ≤ (norm2Coord5 e₀) ^ 2 ∧ (norm2Coord5 e₀) ^ 2 ≤ 11 / 10 :=
    hnorm_of_unit e₀ he₀_tan.1 he₀_unit
  -- Vector 1
  let α₁ := endMetricBilin S x (b 1) e₀
  let v₁ : Coord5 := b 1 - α₁ • e₀
  have hv₁_tan : IsSphereTan5 x v₁ := isSphereTan5_sub (hb_tan 1) (isSphereTan5_smul _ he₀_tan)
  have hv₁_orth0 : endMetricBilin S x v₁ e₀ = 0 := by
    dsimp only [endMetricBilin, v₁, α₁]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    change endMetricBilin S x (b 1) e₀ - endMetricBilin S x (b 1) e₀ * endMetricBilin S x e₀ e₀ = 0
    rw [he₀_unit, mul_one, sub_self]
  have hmink_b1_e0 : minkBilin5 (b 1) e₀ = 0 := by
    dsimp only [e₀]
    rw [minkBilin5_eq_spatial_of_zero (hb_tan 1).1]
    simp only [Pi.smul_apply, smul_eq_mul]
    have h01 : minkBilin5 (b 1) (b 0) = 0 := by simpa using hb_orth 1 0
    rw [minkBilin5_eq_spatial_of_zero (hb_tan 1).1] at h01
    calc b 1 1 * (1 / n₀ * b 0 1) + b 1 2 * (1 / n₀ * b 0 2) +
          b 1 3 * (1 / n₀ * b 0 3) + b 1 4 * (1 / n₀ * b 0 4)
        = (1 / n₀) * (b 1 1 * b 0 1 + b 1 2 * b 0 2 + b 1 3 * b 0 3 + b 1 4 * b 0 4) := by ring
      _ = 0 := by rw [h01, mul_zero]
  have hv₁_norm_pos : 1 ≤ (norm2Coord5 v₁) ^ 2 := by
    rw [← minkBilin5_self_of_zero hv₁_tan.1, minkBilin5_eq_spatial_of_zero hv₁_tan.1]
    have hb1_sq : b 1 1 ^ 2 + b 1 2 ^ 2 + b 1 3 ^ 2 + b 1 4 ^ 2 = 1 := by
      have h1 := minkBilin5_self_of_zero (hb_tan 1).1
      rw [hb_norm 1, one_pow, minkBilin5_eq_spatial_of_zero (hb_tan 1).1] at h1
      linarith
    have hdot0 : b 1 1 * e₀ 1 + b 1 2 * e₀ 2 + b 1 3 * e₀ 3 + b 1 4 * e₀ 4 = 0 := by
      have h := hmink_b1_e0
      rwa [minkBilin5_eq_spatial_of_zero (hb_tan 1).1] at h
    dsimp only [v₁]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hexp : (b 1 1 - α₁ * e₀ 1) * (b 1 1 - α₁ * e₀ 1) +
        (b 1 2 - α₁ * e₀ 2) * (b 1 2 - α₁ * e₀ 2) +
        (b 1 3 - α₁ * e₀ 3) * (b 1 3 - α₁ * e₀ 3) +
        (b 1 4 - α₁ * e₀ 4) * (b 1 4 - α₁ * e₀ 4) =
      (b 1 1 ^ 2 + b 1 2 ^ 2 + b 1 3 ^ 2 + b 1 4 ^ 2) -
        2 * α₁ * (b 1 1 * e₀ 1 + b 1 2 * e₀ 2 + b 1 3 * e₀ 3 + b 1 4 * e₀ 4) +
        ((α₁ * e₀ 1) ^ 2 + (α₁ * e₀ 2) ^ 2 + (α₁ * e₀ 3) ^ 2 + (α₁ * e₀ 4) ^ 2) := by ring
    rw [hexp, hb1_sq, hdot0]
    nlinarith [sq_nonneg (α₁ * e₀ 1), sq_nonneg (α₁ * e₀ 2),
      sq_nonneg (α₁ * e₀ 3), sq_nonneg (α₁ * e₀ 4)]
  have hBv₁ : 99 / 100 ≤ endMetricBilin S x v₁ v₁ := by
    have h := (hB_self_bounds v₁ hv₁_tan.1).1
    nlinarith
  let n₁ := Real.sqrt (endMetricBilin S x v₁ v₁)
  have hn₁_pos : 0 < n₁ := Real.sqrt_pos.mpr (by linarith)
  let e₁ : Coord5 := (1 / n₁) • v₁
  have he₁_tan : IsSphereTan5 x e₁ := isSphereTan5_smul _ hv₁_tan
  have he₁_unit : endMetricBilin S x e₁ e₁ = 1 := by
    have hsq : n₁ ^ 2 = endMetricBilin S x v₁ v₁ := Real.sq_sqrt (by linarith)
    have hexp : endMetricBilin S x e₁ e₁ = (1 / n₁) * ((1 / n₁) * endMetricBilin S x v₁ v₁) := by
      dsimp only [endMetricBilin, e₁]
      simp only [map_smul, smul_apply, smul_eq_mul]
    rw [hexp, ← hsq]
    field_simp [hn₁_pos.ne']
  have he₁_orth0 : endMetricBilin S x e₁ e₀ = 0 := by
    dsimp only [endMetricBilin, e₁]
    simp only [map_smul, smul_apply, smul_eq_mul]
    change (1 / n₁) * endMetricBilin S x v₁ e₀ = 0
    rw [hv₁_orth0, mul_zero]
  have he₁_n : 9 / 10 ≤ (norm2Coord5 e₁) ^ 2 ∧ (norm2Coord5 e₁) ^ 2 ≤ 11 / 10 :=
    hnorm_of_unit e₁ he₁_tan.1 he₁_unit
  -- Vector 2
  let β₀ := endMetricBilin S x (b 2) e₀
  let β₁ := endMetricBilin S x (b 2) e₁
  let v₂ : Coord5 := (b 2 - β₀ • e₀) - β₁ • e₁
  have hv₂_tan : IsSphereTan5 x v₂ :=
    isSphereTan5_sub (isSphereTan5_sub (hb_tan 2) (isSphereTan5_smul _ he₀_tan))
      (isSphereTan5_smul _ he₁_tan)
  have hv₂_orth0 : endMetricBilin S x v₂ e₀ = 0 := by
    dsimp only [endMetricBilin, v₂]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    change (endMetricBilin S x (b 2) e₀ - β₀ * endMetricBilin S x e₀ e₀) -
      β₁ * endMetricBilin S x e₁ e₀ = 0
    rw [he₀_unit, he₁_orth0]; dsimp [β₀]; ring
  have hv₂_orth1 : endMetricBilin S x v₂ e₁ = 0 := by
    have he₀_orth1 : endMetricBilin S x e₀ e₁ = 0 := by
      rw [endMetricBilin_symm S x e₀ e₁, he₁_orth0]
    dsimp only [endMetricBilin, v₂]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    change (endMetricBilin S x (b 2) e₁ - β₀ * endMetricBilin S x e₀ e₁) -
      β₁ * endMetricBilin S x e₁ e₁ = 0
    rw [he₀_orth1, he₁_unit]; dsimp [β₁]; ring
  have hb2_dot_e0 : b 2 1 * e₀ 1 + b 2 2 * e₀ 2 + b 2 3 * e₀ 3 + b 2 4 * e₀ 4 = 0 := by
    have h20 : minkBilin5 (b 2) (b 0) = 0 := by simpa using hb_orth 2 0
    rw [minkBilin5_eq_spatial_of_zero (hb_tan 2).1] at h20
    dsimp only [e₀]
    simp only [Pi.smul_apply, smul_eq_mul]
    calc b 2 1 * (1 / n₀ * b 0 1) + b 2 2 * (1 / n₀ * b 0 2) +
          b 2 3 * (1 / n₀ * b 0 3) + b 2 4 * (1 / n₀ * b 0 4)
        = (1 / n₀) * (b 2 1 * b 0 1 + b 2 2 * b 0 2 + b 2 3 * b 0 3 + b 2 4 * b 0 4) := by ring
      _ = 0 := by rw [h20, mul_zero]
  have hb2_dot_e1 : b 2 1 * e₁ 1 + b 2 2 * e₁ 2 + b 2 3 * e₁ 3 + b 2 4 * e₁ 4 = 0 := by
    have h21 : minkBilin5 (b 2) (b 1) = 0 := by simpa using hb_orth 2 1
    rw [minkBilin5_eq_spatial_of_zero (hb_tan 2).1] at h21
    dsimp only [e₁, v₁]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    calc b 2 1 * (1 / n₁ * (b 1 1 - α₁ * e₀ 1)) + b 2 2 * (1 / n₁ * (b 1 2 - α₁ * e₀ 2)) +
          b 2 3 * (1 / n₁ * (b 1 3 - α₁ * e₀ 3)) + b 2 4 * (1 / n₁ * (b 1 4 - α₁ * e₀ 4))
        = (1 / n₁) * ((b 2 1 * b 1 1 + b 2 2 * b 1 2 + b 2 3 * b 1 3 + b 2 4 * b 1 4) -
            α₁ * (b 2 1 * e₀ 1 + b 2 2 * e₀ 2 + b 2 3 * e₀ 3 + b 2 4 * e₀ 4)) := by ring
      _ = 0 := by rw [h21, hb2_dot_e0]; ring
  have hv₂_norm_pos : 1 ≤ (norm2Coord5 v₂) ^ 2 := by
    rw [← minkBilin5_self_of_zero hv₂_tan.1, minkBilin5_eq_spatial_of_zero hv₂_tan.1]
    have hb2_sq : b 2 1 ^ 2 + b 2 2 ^ 2 + b 2 3 ^ 2 + b 2 4 ^ 2 = 1 := by
      have h1 := minkBilin5_self_of_zero (hb_tan 2).1
      rw [hb_norm 2, one_pow, minkBilin5_eq_spatial_of_zero (hb_tan 2).1] at h1
      linarith
    let w_sub : Coord5 := β₀ • e₀ + β₁ • e₁
    have hw_dot : b 2 1 * w_sub 1 + b 2 2 * w_sub 2 + b 2 3 * w_sub 3 + b 2 4 * w_sub 4 = 0 := by
      dsimp only [w_sub]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc b 2 1 * (β₀ * e₀ 1 + β₁ * e₁ 1) + b 2 2 * (β₀ * e₀ 2 + β₁ * e₁ 2) +
            b 2 3 * (β₀ * e₀ 3 + β₁ * e₁ 3) + b 2 4 * (β₀ * e₀ 4 + β₁ * e₁ 4)
          = β₀ * (b 2 1 * e₀ 1 + b 2 2 * e₀ 2 + b 2 3 * e₀ 3 + b 2 4 * e₀ 4) +
            β₁ * (b 2 1 * e₁ 1 + b 2 2 * e₁ 2 + b 2 3 * e₁ 3 + b 2 4 * e₁ 4) := by ring
        _ = 0 := by rw [hb2_dot_e0, hb2_dot_e1]; ring
    have hv₂_eq : ∀ a : Fin 5, v₂ a = b 2 a - w_sub a := fun a => by
      dsimp only [v₂, w_sub]; simp only [Pi.sub_apply, Pi.add_apply]; ring
    simp only [hv₂_eq]
    nlinarith [sq_nonneg (w_sub 1), sq_nonneg (w_sub 2), sq_nonneg (w_sub 3), sq_nonneg (w_sub 4)]
  have hBv₂ : 99 / 100 ≤ endMetricBilin S x v₂ v₂ := by
    have h := (hB_self_bounds v₂ hv₂_tan.1).1
    nlinarith
  let n₂ := Real.sqrt (endMetricBilin S x v₂ v₂)
  have hn₂_pos : 0 < n₂ := Real.sqrt_pos.mpr (by linarith)
  let e₂ : Coord5 := (1 / n₂) • v₂
  have he₂_tan : IsSphereTan5 x e₂ := isSphereTan5_smul _ hv₂_tan
  have he₂_unit : endMetricBilin S x e₂ e₂ = 1 := by
    have hsq : n₂ ^ 2 = endMetricBilin S x v₂ v₂ := Real.sq_sqrt (by linarith)
    have hexp : endMetricBilin S x e₂ e₂ = (1 / n₂) * ((1 / n₂) * endMetricBilin S x v₂ v₂) := by
      dsimp only [endMetricBilin, e₂]
      simp only [map_smul, smul_apply, smul_eq_mul]
    rw [hexp, ← hsq]
    field_simp [hn₂_pos.ne']
  have he₂_orth0 : endMetricBilin S x e₂ e₀ = 0 := by
    dsimp only [endMetricBilin, e₂]
    simp only [map_smul, smul_apply, smul_eq_mul]
    change (1 / n₂) * endMetricBilin S x v₂ e₀ = 0
    rw [hv₂_orth0, mul_zero]
  have he₂_orth1 : endMetricBilin S x e₂ e₁ = 0 := by
    dsimp only [endMetricBilin, e₂]
    simp only [map_smul, smul_apply, smul_eq_mul]
    change (1 / n₂) * endMetricBilin S x v₂ e₁ = 0
    rw [hv₂_orth1, mul_zero]
  have he₂_n : 9 / 10 ≤ (norm2Coord5 e₂) ^ 2 ∧ (norm2Coord5 e₂) ^ 2 ≤ 11 / 10 :=
    hnorm_of_unit e₂ he₂_tan.1 he₂_unit
  let u₀ : Fin 3 → Coord5 := ![e₀, e₁, e₂]
  refine ⟨u₀, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · intro i j
    fin_cases i <;> fin_cases j
    · exact he₀_unit
    · change endMetricBilin S x e₀ e₁ = 0; rw [endMetricBilin_symm, he₁_orth0]
    · change endMetricBilin S x e₀ e₂ = 0; rw [endMetricBilin_symm, he₂_orth0]
    · exact he₁_orth0
    · exact he₁_unit
    · change endMetricBilin S x e₁ e₂ = 0; rw [endMetricBilin_symm, he₂_orth1]
    · exact he₂_orth0
    · exact he₂_orth1
    · exact he₂_unit
  · intro i; fin_cases i <;> assumption

/-- Any nonzero future-causal coordinate vector `kc` in `{r ≥ R_good / 2}` (where
`|endMetricComp - minkowski5| ≤ 1/500`, `endMetricBilin S x kc kc ≤ 0`, and
`endMetricBilin S x (Pi.single 0 1) kc < 0`) satisfies `0 < kc 0` and
`norm2Coord5 kc ≤ (3 / 2) * (kc 0)`. -/
theorem futureCausal_coord_pos_and_norm (S : SmoothVacuumBlackHoleExterior)
    {x kc : Coord5}
    (hcomp : ∀ i j : Fin 5, |endMetricComp S x i j - minkowski5 i j| ≤ 1 / 500)
    (hcaus : endMetricBilin S x kc kc ≤ 0)
    (hfut : endMetricBilin S x (Pi.single 0 1) kc < 0) :
    0 < kc 0 ∧ norm2Coord5 kc ≤ (3 / 2) * (kc 0) := by
  have hmink_self : minkBilin5 kc kc = -2 * (kc 0) ^ 2 + (norm2Coord5 kc) ^ 2 := by
    rw [norm2Coord5_sq, Fin.sum_univ_five]
    unfold minkBilin5
    ring
  have hap_self := (abs_sub_le_iff.mp (endMetricBilin_approx S hcomp kc kc)).2
  -- `-2 * (kc 0)^2 + (norm2Coord5 kc)^2 - (1/100)*(norm2Coord5 kc)^2 ≤ endMetricBilin kc kc ≤ 0`
  have hnorm_sq : (99 / 100) * (norm2Coord5 kc) ^ 2 ≤ 2 * (kc 0) ^ 2 := by
    nlinarith [hap_self, hcaus]
  have hle_abs : norm2Coord5 kc ≤ (3 / 2) * |kc 0| := by
    have hsq : (norm2Coord5 kc) ^ 2 ≤ ((3 / 2) * |kc 0|) ^ 2 := by
      rw [mul_pow, sq_abs]
      nlinarith [hnorm_sq, sq_nonneg (kc 0)]
    nlinarith [norm2Coord5_nonneg kc, abs_nonneg (kc 0)]
  have he₀_norm : norm2Coord5 (Pi.single 0 (1 : ℝ)) = 1 := by
    unfold norm2Coord5
    rw [Fin.sum_univ_five]; simp
  have hmink_0 : minkBilin5 (Pi.single 0 1) kc = -kc 0 := by
    simp [minkBilin5]
  have hap_0 := (abs_sub_le_iff.mp (endMetricBilin_approx S hcomp (Pi.single 0 1) kc)).2
  rw [hmink_0, he₀_norm] at hap_0
  -- `-kc 0 - (1/100) * norm2Coord5 kc ≤ endMetricBilin (Pi.single 0 1) kc < 0`
  have hkc0_pos : 0 < kc 0 := by
    by_contra hle
    push Not at hle
    have habs_eq : |kc 0| = -kc 0 := abs_of_nonpos hle
    rw [habs_eq] at hle_abs
    linarith
  rw [abs_of_pos hkc0_pos] at hle_abs
  exact ⟨hkc0_pos, hle_abs⟩

/-- Radial component `α_r = e_r(x) · kc` of a coordinate vector `kc`. -/
def radialComp5 (x : Coord5) (R : ℝ) (kc : Coord5) : ℝ :=
  (eRad5 x R) 1 * kc 1 + (eRad5 x R) 2 * kc 2 + (eRad5 x R) 3 * kc 3 + (eRad5 x R) 4 * kc 4

/-- Euclidean decomposition and quantitative radial pairing bounds for a nonzero future-null vector
`kc` orthogonal to `W_x` on `S_R(x 0)`. -/
theorem futureNull_sphereOrth_radial_bounds (S : SmoothVacuumBlackHoleExterior)
    {x kc : Coord5} {R : ℝ} (hR : 0 < R) (hr : spatialRadius x = R)
    (hcomp : ∀ i j : Fin 5, |endMetricComp S x i j - minkowski5 i j| ≤ 1 / 500)
    (hnull : endMetricBilin S x kc kc = 0)
    (hfut : endMetricBilin S x (Pi.single 0 1) kc < 0)
    (horth : ∀ w : Coord5, IsSphereTan5 x w → endMetricBilin S x w kc = 0) :
    (9 / 10) * (kc 0) ≤ |radialComp5 x R kc| ∧
      (radialComp5 x R kc ≤ 0 →
        endMetricBilin S x (eRad5 x R) kc ≤ -(4 / 5) * (kc 0)) ∧
      (0 ≤ radialComp5 x R kc →
        (4 / 5) * (kc 0) ≤ endMetricBilin S x (eRad5 x R) kc) := by
  obtain ⟨hkc0_pos, hkc_norm⟩ := futureCausal_coord_pos_and_norm S hcomp hnull.le hfut
  have heRad_norm : norm2Coord5 (eRad5 x R) = 1 := norm2Coord5_eRad5 hR hr
  have heRad_sq : (eRad5 x R) 1 ^ 2 + (eRad5 x R) 2 ^ 2 +
      (eRad5 x R) 3 ^ 2 + (eRad5 x R) 4 ^ 2 = 1 := by
    have h1 := norm2Coord5_sq (eRad5 x R)
    rw [heRad_norm, one_pow, Fin.sum_univ_five] at h1
    change 1 = (0 : ℝ) ^ 2 + (eRad5 x R) 1 ^ 2 + (eRad5 x R) 2 ^ 2 +
      (eRad5 x R) 3 ^ 2 + (eRad5 x R) 4 ^ 2 at h1
    linarith
  let α_r := radialComp5 x R kc
  let w_p : Coord5 :=
    ![0, kc 1 - α_r * (eRad5 x R) 1, kc 2 - α_r * (eRad5 x R) 2,
      kc 3 - α_r * (eRad5 x R) 3, kc 4 - α_r * (eRad5 x R) 4]
  have hw_tan : IsSphereTan5 x w_p := by
    refine ⟨rfl, ?_⟩
    have hxe : ∀ a : Fin 5, a ≠ 0 → x a = R * (eRad5 x R) a := by
      intro a ha
      fin_cases a
      · exact (ha rfl).elim
      · change x 1 = R * (x 1 / R); field_simp [hR.ne']
      · change x 2 = R * (x 2 / R); field_simp [hR.ne']
      · change x 3 = R * (x 3 / R); field_simp [hR.ne']
      · change x 4 = R * (x 4 / R); field_simp [hR.ne']
    rw [hxe 1 (by decide), hxe 2 (by decide), hxe 3 (by decide), hxe 4 (by decide)]
    change R * (eRad5 x R) 1 * (kc 1 - α_r * (eRad5 x R) 1) +
        R * (eRad5 x R) 2 * (kc 2 - α_r * (eRad5 x R) 2) +
        R * (eRad5 x R) 3 * (kc 3 - α_r * (eRad5 x R) 3) +
        R * (eRad5 x R) 4 * (kc 4 - α_r * (eRad5 x R) 4) = 0
    have hdef : (eRad5 x R) 1 * kc 1 + (eRad5 x R) 2 * kc 2 +
        (eRad5 x R) 3 * kc 3 + (eRad5 x R) 4 * kc 4 = α_r := rfl
    calc R * (eRad5 x R) 1 * (kc 1 - α_r * (eRad5 x R) 1) +
          R * (eRad5 x R) 2 * (kc 2 - α_r * (eRad5 x R) 2) +
          R * (eRad5 x R) 3 * (kc 3 - α_r * (eRad5 x R) 3) +
          R * (eRad5 x R) 4 * (kc 4 - α_r * (eRad5 x R) 4)
        = R * (((eRad5 x R) 1 * kc 1 + (eRad5 x R) 2 * kc 2 +
            (eRad5 x R) 3 * kc 3 + (eRad5 x R) 4 * kc 4) -
          α_r * ((eRad5 x R) 1 ^ 2 + (eRad5 x R) 2 ^ 2 +
            (eRad5 x R) 3 ^ 2 + (eRad5 x R) 4 ^ 2)) := by ring
      _ = 0 := by rw [hdef, heRad_sq]; ring
  -- `endMetricBilin S x w_p kc = 0` and `minkBilin5 w_p kc = (norm2Coord5 w_p)^2`
  have hBw_kc : endMetricBilin S x w_p kc = 0 := horth w_p hw_tan
  have hmink_w_kc : minkBilin5 w_p kc = (norm2Coord5 w_p) ^ 2 := by
    rw [minkBilin5_eq_spatial_of_zero hw_tan.1, norm2Coord5_sq, Fin.sum_univ_five]
    change (kc 1 - α_r * (eRad5 x R) 1) * kc 1 + (kc 2 - α_r * (eRad5 x R) 2) * kc 2 +
        (kc 3 - α_r * (eRad5 x R) 3) * kc 3 + (kc 4 - α_r * (eRad5 x R) 4) * kc 4 =
      (0 : ℝ) ^ 2 + (kc 1 - α_r * (eRad5 x R) 1) ^ 2 + (kc 2 - α_r * (eRad5 x R) 2) ^ 2 +
        (kc 3 - α_r * (eRad5 x R) 3) ^ 2 + (kc 4 - α_r * (eRad5 x R) 4) ^ 2
    have hdef : (eRad5 x R) 1 * kc 1 + (eRad5 x R) 2 * kc 2 +
        (eRad5 x R) 3 * kc 3 + (eRad5 x R) 4 * kc 4 = α_r := rfl
    have hdiff : ((0 : ℝ) ^ 2 + (kc 1 - α_r * (eRad5 x R) 1) ^ 2 +
        (kc 2 - α_r * (eRad5 x R) 2) ^ 2 + (kc 3 - α_r * (eRad5 x R) 3) ^ 2 +
        (kc 4 - α_r * (eRad5 x R) 4) ^ 2) -
      ((kc 1 - α_r * (eRad5 x R) 1) * kc 1 + (kc 2 - α_r * (eRad5 x R) 2) * kc 2 +
        (kc 3 - α_r * (eRad5 x R) 3) * kc 3 + (kc 4 - α_r * (eRad5 x R) 4) * kc 4) =
      α_r ^ 2 * ((eRad5 x R) 1 ^ 2 + (eRad5 x R) 2 ^ 2 +
        (eRad5 x R) 3 ^ 2 + (eRad5 x R) 4 ^ 2) -
      α_r * ((eRad5 x R) 1 * kc 1 + (eRad5 x R) 2 * kc 2 +
        (eRad5 x R) 3 * kc 3 + (eRad5 x R) 4 * kc 4) := by ring
    rw [heRad_sq, hdef] at hdiff
    linarith
  have hw_norm_bd : norm2Coord5 w_p ≤ (3 / 200) * (kc 0) := by
    have hap := abs_sub_le_iff.mp (endMetricBilin_approx S hcomp w_p kc)
    rw [hBw_kc, hmink_w_kc] at hap
    -- `(norm2Coord5 w_p)^2 ≤ (1/100) * norm2Coord5 w_p * norm2Coord5 kc`
    by_cases hw0 : norm2Coord5 w_p = 0
    · rw [hw0]; positivity
    · have hw_pos : 0 < norm2Coord5 w_p :=
        lt_of_le_of_ne (norm2Coord5_nonneg w_p) (Ne.symm hw0)
      have h1 : norm2Coord5 w_p ≤ (1 / 100) * norm2Coord5 kc := by
        nlinarith [hap.1]
      linarith
  -- Decompose `(norm2Coord5 kc)^2 = (kc 0)^2 + α_r^2 + (norm2Coord5 w_p)^2`
  have hpyth : (norm2Coord5 kc) ^ 2 = (kc 0) ^ 2 + α_r ^ 2 + (norm2Coord5 w_p) ^ 2 := by
    rw [norm2Coord5_sq, Fin.sum_univ_five, norm2Coord5_sq, Fin.sum_univ_five]
    change (kc 0) ^ 2 + (kc 1) ^ 2 + (kc 2) ^ 2 + (kc 3) ^ 2 + (kc 4) ^ 2 =
      (kc 0) ^ 2 + α_r ^ 2 + ((0 : ℝ) ^ 2 + (kc 1 - α_r * (eRad5 x R) 1) ^ 2 +
        (kc 2 - α_r * (eRad5 x R) 2) ^ 2 + (kc 3 - α_r * (eRad5 x R) 3) ^ 2 +
        (kc 4 - α_r * (eRad5 x R) 4) ^ 2)
    have hdef : (eRad5 x R) 1 * kc 1 + (eRad5 x R) 2 * kc 2 +
        (eRad5 x R) 3 * kc 3 + (eRad5 x R) 4 * kc 4 = α_r := rfl
    have hdiff : ((kc 0) ^ 2 + α_r ^ 2 + ((0 : ℝ) ^ 2 + (kc 1 - α_r * (eRad5 x R) 1) ^ 2 +
        (kc 2 - α_r * (eRad5 x R) 2) ^ 2 + (kc 3 - α_r * (eRad5 x R) 3) ^ 2 +
        (kc 4 - α_r * (eRad5 x R) 4) ^ 2)) -
      ((kc 0) ^ 2 + (kc 1) ^ 2 + (kc 2) ^ 2 + (kc 3) ^ 2 + (kc 4) ^ 2) =
      α_r ^ 2 * (1 + ((eRad5 x R) 1 ^ 2 + (eRad5 x R) 2 ^ 2 +
        (eRad5 x R) 3 ^ 2 + (eRad5 x R) 4 ^ 2)) -
      2 * α_r * ((eRad5 x R) 1 * kc 1 + (eRad5 x R) 2 * kc 2 +
        (eRad5 x R) 3 * kc 3 + (eRad5 x R) 4 * kc 4) := by ring
    rw [heRad_sq, hdef] at hdiff
    linarith
  have hnull_ap := abs_sub_le_iff.mp (endMetricBilin_approx S hcomp kc kc)
  have hmink_kc : minkBilin5 kc kc = -2 * (kc 0) ^ 2 + (norm2Coord5 kc) ^ 2 := by
    rw [norm2Coord5_sq, Fin.sum_univ_five]; unfold minkBilin5; ring
  rw [hnull, hmink_kc] at hnull_ap
  -- `2 * (kc 0)^2 ≤ (101/100) * (norm2Coord5 kc)^2`, so `(99/101) * (kc 0)^2 - (norm2Coord5 w_p)^2 ≤ α_r^2`
  have hα_lb : (9 / 10) * (kc 0) ≤ |α_r| := by
    have hα_sq : ((9 / 10) * (kc 0)) ^ 2 ≤ |α_r| ^ 2 := by
      rw [sq_abs]
      have hw_sq : (norm2Coord5 w_p) ^ 2 ≤ ((3 / 200) * (kc 0)) ^ 2 := by
        nlinarith [norm2Coord5_nonneg w_p, hw_norm_bd]
      nlinarith [hnull_ap.1, hpyth, hw_sq, sq_nonneg (kc 0)]
    nlinarith [abs_nonneg α_r]
  -- Pair `eRad5 x R` with `kc`: `minkBilin5 (eRad5 x R) kc = α_r`
  have hmink_rad : minkBilin5 (eRad5 x R) kc = α_r := by
    rw [minkBilin5_eq_spatial_of_zero rfl]; rfl
  have hap_rad := abs_sub_le_iff.mp (endMetricBilin_approx S hcomp (eRad5 x R) kc)
  rw [hmink_rad, heRad_norm] at hap_rad
  refine ⟨hα_lb, ?_, ?_⟩
  · intro hneg
    have hα_le : α_r ≤ -(9 / 10) * (kc 0) := by
      rw [abs_of_nonpos hneg] at hα_lb; linarith
    nlinarith [hap_rad.1, hkc_norm]
  · intro hpos
    have hα_ge : (9 / 10) * (kc 0) ≤ α_r := by
      rwa [abs_of_nonneg hpos] at hα_lb
    nlinarith [hap_rad.2, hkc_norm]

/-- Automatic tangency to `S_R(x 0)`: if `u 0 = 0`, `endMetricBilin S x u kc = 0`,
`∀ w, IsSphereTan5 x w → endMetricBilin S x w kc = 0`, and
`endMetricBilin S x (eRad5 x R) kc ≠ 0`, then `IsSphereTan5 x u`. -/
theorem isSphereTan5_of_zero_time_and_orth_null (S : SmoothVacuumBlackHoleExterior)
    {x kc u : Coord5} {R : ℝ} (hR : 0 < R) (hr : spatialRadius x = R)
    (hrad_ne : endMetricBilin S x (eRad5 x R) kc ≠ 0)
    (horth : ∀ w : Coord5, IsSphereTan5 x w → endMetricBilin S x w kc = 0)
    (hu0 : u 0 = 0) (hukc : endMetricBilin S x u kc = 0) :
    IsSphereTan5 x u := by
  have heRad_norm : norm2Coord5 (eRad5 x R) = 1 := norm2Coord5_eRad5 hR hr
  have heRad_sq : (eRad5 x R) 1 ^ 2 + (eRad5 x R) 2 ^ 2 +
      (eRad5 x R) 3 ^ 2 + (eRad5 x R) 4 ^ 2 = 1 := by
    have h1 := norm2Coord5_sq (eRad5 x R)
    rw [heRad_norm, one_pow, Fin.sum_univ_five] at h1
    change 1 = (0 : ℝ) ^ 2 + (eRad5 x R) 1 ^ 2 + (eRad5 x R) 2 ^ 2 +
      (eRad5 x R) 3 ^ 2 + (eRad5 x R) 4 ^ 2 at h1
    linarith
  let β := radialComp5 x R u
  let w_p : Coord5 := u - β • eRad5 x R
  have hw_tan : IsSphereTan5 x w_p := by
    refine ⟨?_, ?_⟩
    · change u 0 - β * 0 = 0
      rw [hu0]; ring
    have hxe : ∀ a : Fin 5, a ≠ 0 → x a = R * (eRad5 x R) a := by
      intro a ha
      fin_cases a
      · exact (ha rfl).elim
      · change x 1 = R * (x 1 / R); field_simp [hR.ne']
      · change x 2 = R * (x 2 / R); field_simp [hR.ne']
      · change x 3 = R * (x 3 / R); field_simp [hR.ne']
      · change x 4 = R * (x 4 / R); field_simp [hR.ne']
    dsimp only [w_p]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hxe 1 (by decide), hxe 2 (by decide), hxe 3 (by decide), hxe 4 (by decide)]
    have hdef : (eRad5 x R) 1 * u 1 + (eRad5 x R) 2 * u 2 +
        (eRad5 x R) 3 * u 3 + (eRad5 x R) 4 * u 4 = β := rfl
    calc R * (eRad5 x R) 1 * (u 1 - β * (eRad5 x R) 1) +
          R * (eRad5 x R) 2 * (u 2 - β * (eRad5 x R) 2) +
          R * (eRad5 x R) 3 * (u 3 - β * (eRad5 x R) 3) +
          R * (eRad5 x R) 4 * (u 4 - β * (eRad5 x R) 4)
        = R * (((eRad5 x R) 1 * u 1 + (eRad5 x R) 2 * u 2 +
            (eRad5 x R) 3 * u 3 + (eRad5 x R) 4 * u 4) -
          β * ((eRad5 x R) 1 ^ 2 + (eRad5 x R) 2 ^ 2 +
            (eRad5 x R) 3 ^ 2 + (eRad5 x R) 4 ^ 2)) := by ring
      _ = 0 := by rw [hdef, heRad_sq]; ring
  have hBw : endMetricBilin S x w_p kc = 0 := horth w_p hw_tan
  have hrel : endMetricBilin S x w_p kc =
      endMetricBilin S x u kc - β * endMetricBilin S x (eRad5 x R) kc := by
    dsimp only [endMetricBilin, w_p]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
  rw [hBw, hukc] at hrel
  have hprod : β * endMetricBilin S x (eRad5 x R) kc = 0 := by linarith [hrel]
  have hβ0 : β = 0 := (mul_eq_zero.mp hprod).resolve_right hrad_ne
  have hu_eq : u = w_p := by
    ext i; dsimp only [w_p]; rw [hβ0, zero_smul, sub_zero]
  rw [hu_eq]
  exact hw_tan


/-! ## Section 4C: First & Second Variation Between Asymptotic End Sheets (Steps 1--5) -/

private theorem isCompact_timeInterval_sphere (a b R : ℝ) (hR : 0 ≤ R) :
    IsCompact {y : Coord5 | a ≤ y 0 ∧ y 0 ≤ b ∧ spatialRadius y = R} := by
  let K : Set Coord5 := {y : Coord5 | a ≤ y 0 ∧ y 0 ≤ b ∧ spatialRadius y = R}
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_le (continuous_apply 0) continuous_const).inter
        (isClosed_eq continuous_spatialRadius continuous_const))
  let B : ℝ := max R (max |a| |b|)
  have hB_nn : 0 ≤ B := hR.trans (le_max_left _ _)
  have hK_sub : K ⊆ Metric.closedBall (0 : Coord5) B := by
    intro y ⟨hya, hyb, hyr⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hB_nn]
    intro i
    rw [Real.norm_eq_abs]
    have hr_sq : y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 = R ^ 2 := by
      have h1 : (spatialRadius y) ^ 2 = y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 := by
        unfold spatialRadius; exact Real.sq_sqrt (by positivity)
      linarith [hyr ▸ h1]
    have hR_le_B : R ≤ B := le_max_left _ _
    fin_cases i
    · change |y 0| ≤ B
      have ha_B : |a| ≤ B := (le_max_left _ _).trans (le_max_right _ _)
      have hb_B : |b| ≤ B := (le_max_right _ _).trans (le_max_right _ _)
      rw [abs_le] at ha_B hb_B ⊢
      exact ⟨by linarith, by linarith⟩
    · change |y 1| ≤ B
      exact (abs_le.mpr (abs_le_of_sq_le_sq'
        (by nlinarith [sq_nonneg (y 2), sq_nonneg (y 3), sq_nonneg (y 4)]) hR)).trans hR_le_B
    · change |y 2| ≤ B
      exact (abs_le.mpr (abs_le_of_sq_le_sq'
        (by nlinarith [sq_nonneg (y 1), sq_nonneg (y 3), sq_nonneg (y 4)]) hR)).trans hR_le_B
    · change |y 3| ≤ B
      exact (abs_le.mpr (abs_le_of_sq_le_sq'
        (by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 4)]) hR)).trans hR_le_B
    · change |y 4| ≤ B
      exact (abs_le.mpr (abs_le_of_sq_le_sq'
        (by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]) hR)).trans hR_le_B
  exact (isCompact_closedBall (0 : Coord5) B).of_isClosed_subset hK_closed hK_sub

private theorem isOpen_endSheet_gt (S : SmoothVacuumBlackHoleExterior)
    (q : UnivCov S) (hq : covProj S q ∈ extEndSet S) {R : ℝ} (hR : S.R_end < R) :
    IsOpen (endSheetChart S q hq '' {x : Coord5 | R < spatialRadius x}) := by
  let f : UnivCov S → ℝ := fun w => spatialRadius (S.endChartInv (covProjM S w))
  have hf_cont : ContinuousOn f (endSheet S q) :=
    continuous_spatialRadius.comp_continuousOn
      (S.endChartInv_smooth.continuousOn.comp (continuous_covProjM S).continuousOn
        fun w hw => SubgroupCover.proj_mem_of_mem_basicOpen hw)
  have hEq : endSheetChart S q hq '' {x : Coord5 | R < spatialRadius x} =
      {w ∈ endSheet S q | w ∈ f ⁻¹' Ioi R} := by
    ext w
    constructor
    · rintro ⟨x, hxR, rfl⟩
      have hx_end : x ∈ endDomain S.R_end := lt_trans hR hxR
      refine ⟨endSheetChart_mem S q hq hx_end, ?_⟩
      change R < spatialRadius (S.endChartInv (covProjM S (endSheetChart S q hq x)))
      rw [endSheetChart_left_inv S q hq hx_end]
      exact hxR
    · rintro ⟨hw_sheet, hwR⟩
      change R < spatialRadius (S.endChartInv (covProjM S w)) at hwR
      exact ⟨S.endChartInv (covProjM S w), hwR, (endSheetChart_right_inv S q hq hw_sheet).1⟩
  rw [hEq]
  exact hf_cont.isOpen_inter_preimage (isOpen_endSheet S hq) isOpen_Ioi

private theorem endSheet_nullCurve_coord_props (S : SmoothVacuumBlackHoleExterior)
    (q : UnivCov S) (hq : covProj S q ∈ extEndSet S)
    {η : ℝ → UnivCov S} {u : ℝ}
    (hη_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, OrbitSpace.Model5) ∞ η u)
    (hη_in : η u ∈ endSheet S q)
    (hnull : (gCov S).form (η u)
      (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η u)
      (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η u) = 0)
    (hfut : (gCov S).form (η u) ((timeOrientCov S).field (η u))
      (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η u) < 0) :
    let c := endSheetOpenPartialHomeo S q hq
    let x_fn : ℝ → Coord5 := fun s => S.endChartInv (covProjM S (η s))
    let kc : Coord5 := coord5ToEuc5.symm
      (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) c (η u)
        (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η u))
    HasDerivAt x_fn kc u ∧
      HasDerivAt (fun s => x_fn s 0) (kc 0) u ∧
      HasDerivAt
        (fun s => (x_fn s 1) ^ 2 + (x_fn s 2) ^ 2 + (x_fn s 3) ^ 2 + (x_fn s 4) ^ 2)
        (2 * (x_fn u 1 * kc 1 + x_fn u 2 * kc 2 + x_fn u 3 * kc 3 + x_fn u 4 * kc 4)) u ∧
      endMetricBilin S (x_fn u) kc kc = 0 ∧
      endMetricBilin S (x_fn u) (Pi.single 0 1) kc < 0 := by
  intro c x_fn kc
  have hc := endSheetOpenPartialHomeo_mem_maximalAtlas S q hq
  have hp_src : η u ∈ c.source := hη_in
  have hx_eq : endSheetChart S q hq (x_fn u) = η u ∧ x_fn u ∈ endDomain S.R_end :=
    endSheetChart_right_inv S q hq hη_in
  -- `x_fn = coord5ToEuc5.symm ∘ c ∘ η` globally by definition of `c`
  have hxfn_def : x_fn = coord5ToEuc5.symm ∘ c ∘ η := by
    funext s
    change S.endChartInv (covProjM S (η s)) =
      coord5ToEuc5.symm (coord5ToEuc5 (S.endChartInv (covProjM S (η s))))
    rw [coord5ToEuc5.symm_apply_apply]
  have hc_sm : ContMDiffAt 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) ∞ c (η u) :=
    contMDiffAt_of_mem_maximalAtlas hc hp_src
  have hcomp_sm : ContDiffAt ℝ ∞ x_fn u := by
    rw [hxfn_def]
    exact (coord5ToEuc5.symm.contDiff (n := ∞)).contDiffAt.comp u (hc_sm.comp u hη_sm).contDiffAt
  have hmf_xfn : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) x_fn u (1 : ℝ) : Coord5) = kc := by
    have hch1 := mfderiv_comp_apply u
      ((coord5ToEuc5.symm.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) _)
      ((hc_sm.comp u hη_sm).mdifferentiableAt (by simp)) (1 : ℝ)
    have hch2 := mfderiv_comp_apply u
      (hc_sm.mdifferentiableAt (by simp))
      (hη_sm.mdifferentiableAt (by simp)) (1 : ℝ)
    have hsymm_lin : ∀ (y v : OrbitSpace.Model5),
        mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) coord5ToEuc5.symm y v =
          coord5ToEuc5.symm v := by
      intro y v
      apply tangentSpace_eq_of_model_eq
      rw [mfderiv_eq_fderiv, coord5ToEuc5.symm.fderiv]
      rfl
    have hm1 := congrArg (fun w : TangentSpace 𝓘(ℝ, Coord5) _ => (w : Coord5)) hch1
    rw [← hxfn_def] at hm1
    rw [hm1, hch2, hsymm_lin]
    rfl
  have hd_xfn : HasDerivAt x_fn kc u := by
    have hd0 : HasDerivAt x_fn (deriv x_fn u) u :=
      (hcomp_sm.differentiableAt (by simp)).hasDerivAt
    have hmf0 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) x_fn u (1 : ℝ) : Coord5) = deriv x_fn u :=
      mfderiv_real_to_coord5 hd0
    rwa [← hmf0.symm.trans hmf_xfn]
  have hd_i : ∀ i : Fin 5, HasDerivAt (fun s => x_fn s i) (kc i) u := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).hasFDerivAt.comp_hasDerivAt u
      hd_xfn
  have hd_sq : HasDerivAt
      (fun s => (x_fn s 1) ^ 2 + (x_fn s 2) ^ 2 + (x_fn s 3) ^ 2 + (x_fn s 4) ^ 2)
      (2 * (x_fn u 1 * kc 1 + x_fn u 2 * kc 2 + x_fn u 3 * kc 3 + x_fn u 4 * kc 4)) u := by
    have h1 := (((hd_i 1).mul (hd_i 1)).add ((hd_i 2).mul (hd_i 2))).add
      (((hd_i 3).mul (hd_i 3)).add ((hd_i 4).mul (hd_i 4)))
    have hfn : ((((fun s => x_fn s 1) * fun s => x_fn s 1) +
          (fun s => x_fn s 2) * fun s => x_fn s 2) +
        (((fun s => x_fn s 3) * fun s => x_fn s 3) +
          (fun s => x_fn s 4) * fun s => x_fn s 4)) =
        (fun s => (x_fn s 1) ^ 2 + (x_fn s 2) ^ 2 + (x_fn s 3) ^ 2 + (x_fn s 4) ^ 2) := by
      funext s
      change (x_fn s 1 * x_fn s 1 + x_fn s 2 * x_fn s 2) +
        (x_fn s 3 * x_fn s 3 + x_fn s 4 * x_fn s 4) = _
      ring
    have hval : (kc 1 * x_fn u 1 + x_fn u 1 * kc 1 + (kc 2 * x_fn u 2 + x_fn u 2 * kc 2)) +
        (kc 3 * x_fn u 3 + x_fn u 3 * kc 3 + (kc 4 * x_fn u 4 + x_fn u 4 * kc 4)) =
        2 * (x_fn u 1 * kc 1 + x_fn u 2 * kc 2 + x_fn u 3 * kc 3 + x_fn u 4 * kc 4) := by
      ring
    rwa [hfn, hval] at h1
  -- Relate `curveVelocity η u` to `AtlasChart.field c (coord5ToEuc5 kc) (η u)`
  have hvel_field : curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η u =
      AtlasChart.field c (coord5ToEuc5 kc) (η u) := by
    apply (AtlasChart.deriv_invertible c hc hp_src).injective
    rw [AtlasChart.push_field c hc (coord5ToEuc5 kc) hp_src]
    dsimp only [kc]
    rw [coord5ToEuc5.apply_symm_apply]
  have hsymm_u : c.symm (coord5ToEuc5 (x_fn u)) = η u := by
    change endSheetChart S q hq (coord5ToEuc5.symm (coord5ToEuc5 (x_fn u))) = η u
    rw [coord5ToEuc5.symm_apply_apply, hx_eq.1]
  have hbilin_eq : ∀ w : Coord5,
      endMetricBilin S (x_fn u) w kc =
        (gCov S).form (η u) (AtlasChart.field c (coord5ToEuc5 w) (η u))
          (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η u) := by
    intro w
    have hmc := endSheet_metricInChart_eq S q hq hx_eq.2 w kc
    change (gCov S).form (c.symm (coord5ToEuc5 (x_fn u)))
      (AtlasChart.field c (coord5ToEuc5 w) (c.symm (coord5ToEuc5 (x_fn u))))
      (AtlasChart.field c (coord5ToEuc5 kc) (c.symm (coord5ToEuc5 (x_fn u)))) =
      endMetricBilin S (x_fn u) w kc at hmc
    rw [hsymm_u, ← hvel_field] at hmc
    exact hmc.symm
  have hkc_null : endMetricBilin S (x_fn u) kc kc = 0 := by
    rw [hbilin_eq kc, ← hvel_field, hnull]
  have hkc_T : endMetricBilin S (x_fn u) (Pi.single 0 1) kc < 0 := by
    rw [hbilin_eq (Pi.single 0 1), covProjM_metric_isometry]
    have hproj_p : covProjM S (η u) = S.endChart (x_fn u) := by
      rw [← hx_eq.1, covProjM_endSheetChart S q hq hx_eq.2]
    have hf0 : (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) (η u)
        (AtlasChart.field c (coord5ToEuc5 (Pi.single 0 1)) (η u)) : Coord5) =
        (S.T (covProjM S (η u)) : Coord5) := by
      have h1 : (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) (η u)
          (AtlasChart.field c (coord5ToEuc5 (Pi.single 0 1)) (η u)) : Coord5) =
          (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S)
            (endSheetChart S q hq (x_fn u))
            (AtlasChart.field c (coord5ToEuc5 (Pi.single 0 1))
              (endSheetChart S q hq (x_fn u))) : Coord5) := by
        rw [hx_eq.1]
      rw [h1, mfderiv_covProjM_endSheetField S q hq hx_eq.2 (Pi.single 0 1),
        ← endChart_T_eq S hx_eq.2]
      rw [hproj_p]
    have hf0_t : mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) (η u)
        (AtlasChart.field c (coord5ToEuc5 (Pi.single 0 1)) (η u)) =
        S.T (covProjM S (η u)) := tangentSpace_eq_of_model_eq hf0
    rw [hf0_t]
    let w_M := mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) (η u)
      (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η u)
    have hw_null : S.g.form (covProjM S (η u)) w_M w_M = 0 := by
      rw [← covProjM_metric_isometry]; exact hnull
    have hw_to : S.g.form (covProjM S (η u)) (S.timeOrient.field (covProjM S (η u))) w_M < 0 := by
      have hT : S.timeOrient.field (covProjM S (η u)) =
          mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) (η u)
            ((timeOrientCov S).field (η u)) :=
        (mfderiv_covProjM_pullFieldCov S S.timeOrient.field (η u)).symm
      rw [hT, ← covProjM_metric_isometry]; exact hfut
    have hw_ne : w_M ≠ 0 := by
      intro h0; rw [h0, map_zero] at hw_to; exact lt_irrefl 0 hw_to
    have hend_mem : covProjM S (η u) ∈ S.endRegion := by
      rw [hproj_p]; exact ⟨x_fn u, hx_eq.2, rfl⟩
    obtain ⟨hTT, hToT⟩ := S.end_T_futureTimelike (covProjM S (η u)) hend_mem
    exact S.g.pair_neg_of_future (S.timeOrient.timelike _) hTT hToT ⟨hw_null.le, hw_to.le⟩ hw_ne
  exact ⟨hd_xfn, hd_i 0, hd_sq, hkc_null, hkc_T⟩

/-- Outward radial exit lemma (Step 4a): if a future-null smooth curve `η` on `Ioo a b` (`a < 0`,
`1 < b`) starts at `η 0 = endSheetChart S q₁ hq₁ x₀` (`x₀ 0 = 0`, `spatialRadius x₀ = R`),
exits `endSheet S q₁` by `u = 1` (`η 1 ∉ endSheet S q₁`), and has strictly outward initial radial
component `0 < radialComp5 x₀ R kc₀`, then `η` crosses `{r = R} ⊂ endSheet S q₁` at some
`u_st ∈ Icc 0 1` with strictly positive arrival time `0 < z_st 0`. -/
private theorem endSheet_null_geodesic_exit_time_pos (S : SmoothVacuumBlackHoleExterior)
    (q₁ : UnivCov S) (hq₁ : covProj S q₁ ∈ extEndSet S)
    {R : ℝ} (hR_gt : 2 * S.R_end + 2 < R)
    (hR_comp : ∀ x : Coord5, R / 2 ≤ spatialRadius x →
      ∀ i j : Fin 5, |endMetricComp S x i j - minkowski5 i j| ≤ 1 / 500)
    {a b : ℝ} (ha : a < 0) (hb : 1 < b)
    {η : ℝ → UnivCov S} (hη_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, OrbitSpace.Model5) ∞ η (Ioo a b))
    {x₀ : Coord5} (hx₀_0 : x₀ 0 = 0) (hx₀_r : spatialRadius x₀ = R)
    (hη0 : η 0 = endSheetChart S q₁ hq₁ x₀)
    (hη1_out : η 1 ∉ endSheet S q₁)
    (hnull : ∀ u ∈ Ioo a b,
      (gCov S).form (η u) (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η u)
        (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η u) = 0)
    (hfut : ∀ u ∈ Icc (0 : ℝ) 1,
      (gCov S).form (η u) ((timeOrientCov S).field (η u))
        (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η u) < 0)
    (hrad_pos : 0 < radialComp5 x₀ R
      (coord5ToEuc5.symm
        (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5)
          (endSheetOpenPartialHomeo S q₁ hq₁) (η 0)
          (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 0)))) :
    ∃ (u_st : ℝ) (z_st : Coord5),
      u_st ∈ Icc (0 : ℝ) 1 ∧
      η u_st = endSheetChart S q₁ hq₁ z_st ∧
      spatialRadius z_st = R ∧
      0 < z_st 0 := by
  have hR_pos : 0 < R := by linarith [S.R_end_pos]
  have hR_end : S.R_end < R := by linarith [S.R_end_pos]
  have hR2_end : S.R_end < R / 2 := by linarith [S.R_end_pos]
  have hx₀_end : x₀ ∈ endDomain S.R_end := by
    change S.R_end < spatialRadius x₀; rw [hx₀_r]; exact hR_end
  have h0_ab : (0 : ℝ) ∈ Ioo a b := ⟨ha, zero_lt_one.trans hb⟩
  have hη0_in : η 0 ∈ endSheet S q₁ := hη0 ▸ endSheetChart_mem S q₁ hq₁ hx₀_end
  let x_fn : ℝ → Coord5 := fun s => S.endChartInv (covProjM S (η s))
  have hxfn0 : x_fn 0 = x₀ := by
    dsimp only [x_fn]; rw [hη0, endSheetChart_left_inv S q₁ hq₁ hx₀_end]
  let kc₀ := coord5ToEuc5.symm
    (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5)
      (endSheetOpenPartialHomeo S q₁ hq₁) (η 0)
      (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 0))
  obtain ⟨_, _, hd_sq0, _, _⟩ := endSheet_nullCurve_coord_props S q₁ hq₁
    (hη_sm.contMDiffAt (isOpen_Ioo.mem_nhds h0_ab)) hη0_in (hnull 0 h0_ab)
    (hfut 0 ⟨le_rfl, zero_le_one⟩)
  let ρ_sq : ℝ → ℝ := fun s =>
    (x_fn s 1) ^ 2 + (x_fn s 2) ^ 2 + (x_fn s 3) ^ 2 + (x_fn s 4) ^ 2
  have hρ_sq_eq : ∀ s : ℝ, spatialRadius (x_fn s) = Real.sqrt (ρ_sq s) := fun _ => rfl
  have hρ0 : ρ_sq 0 = R ^ 2 := by
    have h1 : (spatialRadius x₀) ^ 2 = x₀ 1 ^ 2 + x₀ 2 ^ 2 + x₀ 3 ^ 2 + x₀ 4 ^ 2 := by
      unfold spatialRadius; exact Real.sq_sqrt (by positivity)
    dsimp only [ρ_sq]; rw [hxfn0]; linarith [hx₀_r ▸ h1]
  have hd_ρ0_pos : 0 < 2 * (x_fn 0 1 * kc₀ 1 + x_fn 0 2 * kc₀ 2 +
      x_fn 0 3 * kc₀ 3 + x_fn 0 4 * kc₀ 4) := by
    rw [hxfn0]
    have hrel : x₀ 1 * kc₀ 1 + x₀ 2 * kc₀ 2 + x₀ 3 * kc₀ 3 + x₀ 4 * kc₀ 4 =
        R * radialComp5 x₀ R kc₀ := by
      unfold radialComp5 eRad5
      simp only [Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hR_pos.ne']
    rw [hrel]; exact mul_pos two_pos (mul_pos hR_pos hrad_pos)
  -- Near `u = 0`, `η u ∈ endSheet S q₁`, `R / 2 < spatialRadius (x_fn u)`, and for small `u > 0`, `R ^ 2 < ρ_sq u`
  have hη_cont0 : ContinuousAt η 0 := (hη_sm.contMDiffAt (isOpen_Ioo.mem_nhds h0_ab)).continuousAt
  have hev_in : ∀ᶠ u in 𝓝 (0 : ℝ), η u ∈ endSheet S q₁ ∧ R / 2 < spatialRadius (x_fn u) := by
    have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), η u ∈ endSheet S q₁ :=
      hη_cont0.preimage_mem_nhds ((isOpen_endSheet S hq₁).mem_nhds hη0_in)
    have h2_open := isOpen_endSheet_gt S q₁ hq₁ hR2_end
    have h0_gt : η 0 ∈ endSheetChart S q₁ hq₁ '' {x : Coord5 | R / 2 < spatialRadius x} :=
      ⟨x₀, show R / 2 < spatialRadius x₀ by rw [hx₀_r]; linarith, hη0.symm⟩
    filter_upwards [h1, hη_cont0.preimage_mem_nhds (h2_open.mem_nhds h0_gt)] with u hu1 hu2
    rcases hu2 with ⟨z, hzR, hzu⟩
    have hzx : x_fn u = z := by
      dsimp only [x_fn]; rw [← hzu, endSheetChart_left_inv S q₁ hq₁ (lt_trans hR2_end hzR)]
    rw [hzx]; exact ⟨hu1, hzR⟩
  -- Derivative positivity at `0`: `(ρ_sq u - ρ_sq 0) / u → deriv > 0` as `u → 0`
  have hev_inc : ∀ᶠ u in 𝓝[>] (0 : ℝ), R ^ 2 < ρ_sq u := by
    have hslope := hd_sq0.tendsto_slope_zero_right
    have hev_pos := hslope.eventually (Ioi_mem_nhds hd_ρ0_pos)
    filter_upwards [hev_pos, self_mem_nhdsWithin] with u hu hu_pos
    change 0 < u at hu_pos
    change 0 < u⁻¹ • (ρ_sq (0 + u) - ρ_sq 0) at hu
    rw [zero_add, smul_eq_mul, hρ0] at hu
    have hu' := mul_pos hu_pos hu
    rw [mul_inv_cancel_left₀ hu_pos.ne'] at hu'
    linarith
  obtain ⟨ε_n, hε_n, hball_n⟩ := Metric.eventually_nhds_iff.mp hev_in
  have hnhds_gt : (Ioo (0 : ℝ) (min 1 (ε_n / 2))) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Iio (min 1 (ε_n / 2)), isOpen_Iio,
      lt_min zero_lt_one (half_pos hε_n), fun _ hx => ⟨hx.2, hx.1⟩⟩
  obtain ⟨δ, hδ_inc, hδ_Ioo⟩ := (hev_inc.and hnhds_gt).exists
  have hδ_pos : 0 < δ := hδ_Ioo.1
  have hδ_lt1 : δ < 1 := lt_of_lt_of_le hδ_Ioo.2 (min_le_left _ _)
  have hδ_ε : δ < ε_n / 2 := lt_of_lt_of_le hδ_Ioo.2 (min_le_right _ _)
  have h0δ_in : ∀ u ∈ Icc (0 : ℝ) δ, η u ∈ endSheet S q₁ ∧ R / 2 ≤ spatialRadius (x_fn u) := by
    intro u hu
    have hdist : dist u 0 < ε_n := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; linarith [hu.2]
    exact ⟨(hball_n hdist).1, (hball_n hdist).2.le⟩
  let OpenOuter₁ := endSheetChart S q₁ hq₁ '' {z : Coord5 | R < spatialRadius z}
  let Outer₁ := endSheetChart S q₁ hq₁ '' {z : Coord5 | R ≤ spatialRadius z}
  have hOpenOuter₁ : IsOpen OpenOuter₁ := isOpen_endSheet_gt S q₁ hq₁ hR_end
  have hOuter₁ : IsClosed Outer₁ := isClosed_endSheet_ge S q₁ hq₁ hR_end
  have hSub_outer : OpenOuter₁ ⊆ Outer₁ := image_mono fun _ (hz : R < _) => hz.le
  have hηδ_open : η δ ∈ OpenOuter₁ := by
    have hδ_in : η δ ∈ endSheet S q₁ := (h0δ_in δ ⟨hδ_pos.le, le_rfl⟩).1
    refine ⟨x_fn δ, ?_, (endSheetChart_right_inv S q₁ hq₁ hδ_in).1⟩
    show R < spatialRadius (x_fn δ)
    rw [hρ_sq_eq δ, ← Real.sqrt_sq hR_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg R) hδ_inc
  have hη_cont_Icc : ContinuousOn η (Icc (0 : ℝ) 1) :=
    hη_sm.continuousOn.mono fun u hu => ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩
  -- Define `B_exit := {u ∈ Icc δ 1 | η u ∉ OpenOuter₁}`
  let B_exit : Set ℝ := {u ∈ Icc δ 1 | η u ∉ OpenOuter₁}
  have hB_closed : IsClosed B_exit := by
    have hη_cont_δ1 : ContinuousOn η (Icc δ 1) :=
      hη_cont_Icc.mono fun u hu => ⟨hδ_pos.le.trans hu.1, hu.2⟩
    rw [show B_exit = {u ∈ Icc δ 1 | u ∈ η ⁻¹' OpenOuter₁ᶜ} from rfl]
    exact hη_cont_δ1.preimage_isClosed_of_isClosed isClosed_Icc hOpenOuter₁.isClosed_compl
  have h1_mem_B : (1 : ℝ) ∈ B_exit := by
    refine ⟨⟨hδ_lt1.le, le_rfl⟩, fun h1 => hη1_out ?_⟩
    rcases h1 with ⟨z, hzR, hz1⟩
    rw [← hz1]; exact endSheetChart_mem S q₁ hq₁ (lt_trans hR_end hzR)
  have hB_ne : B_exit.Nonempty := ⟨1, h1_mem_B⟩
  have hB_bdd : BddBelow B_exit := ⟨δ, fun _ hu => hu.1.1⟩
  let u_st : ℝ := sInf B_exit
  have hu_mem_B : u_st ∈ B_exit := hB_closed.csInf_mem hB_ne hB_bdd
  have hδ_lt_u : δ < u_st := lt_of_le_of_ne hu_mem_B.1.1 fun heq =>
    hu_mem_B.2 (heq ▸ hηδ_open)
  have hu_Icc : u_st ∈ Icc (0 : ℝ) 1 := ⟨(hδ_pos.trans hδ_lt_u).le, hu_mem_B.1.2⟩
  -- For all `u ∈ Ico δ u_st`, `η u ∈ OpenOuter₁ ⊆ Outer₁`
  have hIco_in : ∀ u ∈ Ico δ u_st, η u ∈ Outer₁ := by
    intro u ⟨hu1, hu2⟩
    by_contra hout
    have huB : u ∈ B_exit := ⟨⟨hu1, hu2.le.trans hu_mem_B.1.2⟩, fun h => hout (hSub_outer h)⟩
    exact not_le_of_gt hu2 (csInf_le hB_bdd huB)
  -- By continuity of `η` at `u_st` and closedness of `Outer₁`, `η u_st ∈ Outer₁`
  have hηu_Outer : η u_st ∈ Outer₁ := by
    have hu_cl : u_st ∈ closure (Ico δ u_st) := by
      rw [closure_Ico hδ_lt_u.ne]; exact ⟨hδ_lt_u.le, le_rfl⟩
    have hη_at_u : ContinuousAt η u_st :=
      (hη_sm.contMDiffAt (isOpen_Ioo.mem_nhds ⟨ha.trans_le hu_Icc.1, hu_Icc.2.trans_lt hb⟩)).continuousAt
    have himg_cl : η u_st ∈ closure (η '' Ico δ u_st) :=
      mem_closure_image hη_at_u hu_cl
    have hsub_img : η '' Ico δ u_st ⊆ Outer₁ := by
      rintro _ ⟨u, hu, rfl⟩; exact hIco_in u hu
    exact hOuter₁.closure_subset (closure_mono hsub_img himg_cl)
  -- Hence `η u_st = endSheetChart S q₁ hq₁ z_st` with `z_st = x_fn u_st` and `spatialRadius z_st = R`
  rcases hηu_Outer with ⟨z_st, hz_ge, hzu_eq⟩
  have hz_end : z_st ∈ endDomain S.R_end := lt_of_lt_of_le hR_end hz_ge
  have hz_eq_xfn : x_fn u_st = z_st := by
    dsimp only [x_fn]; rw [← hzu_eq, endSheetChart_left_inv S q₁ hq₁ hz_end]
  have hz_rad : spatialRadius z_st = R := by
    refine le_antisymm ?_ hz_ge
    by_contra hgt
    push Not at hgt
    exact hu_mem_B.2 ⟨z_st, hgt, hzu_eq⟩
  -- For every `u ∈ Icc 0 u_st`, `η u ∈ endSheet S q₁` and `R / 2 ≤ spatialRadius (x_fn u)`
  have h0u_in : ∀ u ∈ Icc (0 : ℝ) u_st, η u ∈ endSheet S q₁ ∧ R / 2 ≤ spatialRadius (x_fn u) := by
    intro u hu
    by_cases hle : u ≤ δ
    · exact h0δ_in u ⟨hu.1, hle⟩
    · push Not at hle
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · refine ⟨hzu_eq ▸ endSheetChart_mem S q₁ hq₁ hz_end, ?_⟩
        rw [hz_eq_xfn, hz_rad]; linarith
      · obtain ⟨z, hzR, hzu⟩ := hIco_in u ⟨hle.le, hlt⟩
        change R ≤ spatialRadius z at hzR
        have hzend : z ∈ endDomain S.R_end := lt_of_lt_of_le hR_end hzR
        have hzx : x_fn u = z := by
          dsimp only [x_fn]; rw [← hzu, endSheetChart_left_inv S q₁ hq₁ hzend]
        refine ⟨hzu ▸ endSheetChart_mem S q₁ hq₁ hzend, ?_⟩
        rw [hzx]; linarith
  -- Strict monotonicity of `u ↦ x_fn u 0` on `Icc 0 u_st`
  have hmono_t : StrictMonoOn (fun s => x_fn s 0) (Icc (0 : ℝ) u_st) := by
    have hderiv_pos : ∀ u ∈ Icc (0 : ℝ) u_st,
        ∃ kt : ℝ, HasDerivAt (fun s => x_fn s 0) kt u ∧ 0 < kt := by
      intro u hu
      have hu_Icc1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hu_Icc.2⟩
      have hu_ab : u ∈ Ioo a b := ⟨ha.trans_le hu_Icc1.1, hu_Icc1.2.trans_lt hb⟩
      obtain ⟨hηu_sheet, hru_ge⟩ := h0u_in u hu
      obtain ⟨_, hd_t0, _, hkn, hkT⟩ := endSheet_nullCurve_coord_props S q₁ hq₁
        (hη_sm.contMDiffAt (isOpen_Ioo.mem_nhds hu_ab)) hηu_sheet (hnull u hu_ab) (hfut u hu_Icc1)
      have hkt_pos := (futureCausal_coord_pos_and_norm S (hR_comp (x_fn u) hru_ge) hkn.le hkT).1
      exact ⟨_, hd_t0, hkt_pos⟩
    have hcont_t : ContinuousOn (fun s => x_fn s 0) (Icc (0 : ℝ) u_st) := fun u hu =>
      (Classical.choose_spec (hderiv_pos u hu)).1.continuousAt.continuousWithinAt
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 u_st) hcont_t fun u hu => ?_
    have hu_cl : u ∈ Icc (0 : ℝ) u_st := interior_subset hu
    obtain ⟨kt, hd_kt, hkt_pos⟩ := hderiv_pos u hu_cl
    rwa [hd_kt.deriv]
  have hu_pos : 0 < u_st := hδ_pos.trans hδ_lt_u
  have ht_pos : 0 < z_st 0 := by
    have hlt := hmono_t ⟨le_rfl, hu_pos.le⟩ ⟨hu_pos.le, le_rfl⟩ hu_pos
    dsimp only at hlt
    rw [hxfn0, hx₀_0, hz_eq_xfn] at hlt
    exact hlt
  exact ⟨u_st, z_st, hu_Icc, hzu_eq.symm, hz_rad, ht_pos⟩

/-- Inward radial entry lemma (Step 4b): if a future-null smooth curve `η` on `Ioo a b` (`a < 0`,
`1 < b`) finishes at `η 1 = endSheetChart S q₂ hq₂ y₁` (`spatialRadius y₁ = R`), starts outside
`endSheet S q₂` (`η 0 ∉ endSheet S q₂`), and has strictly inward final radial component
`radialComp5 y₁ R kc₁ < 0`, then `η` enters `{r ≥ R} ⊂ endSheet S q₂` across `{r = R}` at some
`u_st ∈ Icc 0 1` with strictly earlier time `w_st 0 < y₁ 0`. -/
private theorem endSheet_null_geodesic_enter_time_lt (S : SmoothVacuumBlackHoleExterior)
    (q₂ : UnivCov S) (hq₂ : covProj S q₂ ∈ extEndSet S)
    {R : ℝ} (hR_gt : 2 * S.R_end + 2 < R)
    (hR_comp : ∀ x : Coord5, R / 2 ≤ spatialRadius x →
      ∀ i j : Fin 5, |endMetricComp S x i j - minkowski5 i j| ≤ 1 / 500)
    {a b : ℝ} (ha : a < 0) (hb : 1 < b)
    {η : ℝ → UnivCov S} (hη_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, OrbitSpace.Model5) ∞ η (Ioo a b))
    {y₁ : Coord5} (hy₁_r : spatialRadius y₁ = R)
    (hη1 : η 1 = endSheetChart S q₂ hq₂ y₁)
    (hη0_out : η 0 ∉ endSheet S q₂)
    (hnull : ∀ u ∈ Ioo a b,
      (gCov S).form (η u) (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η u)
        (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η u) = 0)
    (hfut : ∀ u ∈ Icc (0 : ℝ) 1,
      (gCov S).form (η u) ((timeOrientCov S).field (η u))
        (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η u) < 0)
    (hrad_neg : radialComp5 y₁ R
      (coord5ToEuc5.symm
        (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5)
          (endSheetOpenPartialHomeo S q₂ hq₂) (η 1)
          (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 1))) < 0) :
    ∃ (u_st : ℝ) (w_st : Coord5),
      u_st ∈ Icc (0 : ℝ) 1 ∧
      η u_st = endSheetChart S q₂ hq₂ w_st ∧
      spatialRadius w_st = R ∧
      w_st 0 < y₁ 0 := by
  have hR_pos : 0 < R := by linarith [S.R_end_pos]
  have hR_end : S.R_end < R := by linarith [S.R_end_pos]
  have hR2_end : S.R_end < R / 2 := by linarith [S.R_end_pos]
  have hy₁_end : y₁ ∈ endDomain S.R_end := by
    change S.R_end < spatialRadius y₁; rw [hy₁_r]; exact hR_end
  have h1_ab : (1 : ℝ) ∈ Ioo a b := ⟨ha.trans zero_lt_one, hb⟩
  have hη1_in : η 1 ∈ endSheet S q₂ := hη1 ▸ endSheetChart_mem S q₂ hq₂ hy₁_end
  let y_fn : ℝ → Coord5 := fun s => S.endChartInv (covProjM S (η s))
  have hyfn1 : y_fn 1 = y₁ := by
    dsimp only [y_fn]; rw [hη1, endSheetChart_left_inv S q₂ hq₂ hy₁_end]
  let kc₁ := coord5ToEuc5.symm
    (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5)
      (endSheetOpenPartialHomeo S q₂ hq₂) (η 1)
      (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 1))
  obtain ⟨_, _, hd_sq1, _, _⟩ := endSheet_nullCurve_coord_props S q₂ hq₂
    (hη_sm.contMDiffAt (isOpen_Ioo.mem_nhds h1_ab)) hη1_in (hnull 1 h1_ab)
    (hfut 1 ⟨zero_le_one, le_rfl⟩)
  let ρ_sq : ℝ → ℝ := fun s =>
    (y_fn s 1) ^ 2 + (y_fn s 2) ^ 2 + (y_fn s 3) ^ 2 + (y_fn s 4) ^ 2
  have hρ_sq_eq : ∀ s : ℝ, spatialRadius (y_fn s) = Real.sqrt (ρ_sq s) := fun _ => rfl
  have hρ1 : ρ_sq 1 = R ^ 2 := by
    have h1 : (spatialRadius y₁) ^ 2 = y₁ 1 ^ 2 + y₁ 2 ^ 2 + y₁ 3 ^ 2 + y₁ 4 ^ 2 := by
      unfold spatialRadius; exact Real.sq_sqrt (by positivity)
    dsimp only [ρ_sq]; rw [hyfn1]; linarith [hy₁_r ▸ h1]
  have hd_ρ1_neg : 2 * (y_fn 1 1 * kc₁ 1 + y_fn 1 2 * kc₁ 2 +
      y_fn 1 3 * kc₁ 3 + y_fn 1 4 * kc₁ 4) < 0 := by
    rw [hyfn1]
    have hrel : y₁ 1 * kc₁ 1 + y₁ 2 * kc₁ 2 + y₁ 3 * kc₁ 3 + y₁ 4 * kc₁ 4 =
        R * radialComp5 y₁ R kc₁ := by
      unfold radialComp5 eRad5
      simp only [Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hR_pos.ne']
    rw [hrel]; exact mul_neg_of_pos_of_neg two_pos (mul_neg_of_pos_of_neg hR_pos hrad_neg)
  have hη_cont1 : ContinuousAt η 1 := (hη_sm.contMDiffAt (isOpen_Ioo.mem_nhds h1_ab)).continuousAt
  have hev_in : ∀ᶠ u in 𝓝 (1 : ℝ), η u ∈ endSheet S q₂ ∧ R / 2 < spatialRadius (y_fn u) := by
    have h1 : ∀ᶠ u in 𝓝 (1 : ℝ), η u ∈ endSheet S q₂ :=
      hη_cont1.preimage_mem_nhds ((isOpen_endSheet S hq₂).mem_nhds hη1_in)
    have h2_open := isOpen_endSheet_gt S q₂ hq₂ hR2_end
    have h1_gt : η 1 ∈ endSheetChart S q₂ hq₂ '' {x : Coord5 | R / 2 < spatialRadius x} :=
      ⟨y₁, show R / 2 < spatialRadius y₁ by rw [hy₁_r]; linarith, hη1.symm⟩
    filter_upwards [h1, hη_cont1.preimage_mem_nhds (h2_open.mem_nhds h1_gt)] with u hu1 hu2
    rcases hu2 with ⟨z, hzR, hzu⟩
    have hzy : y_fn u = z := by
      dsimp only [y_fn]; rw [← hzu, endSheetChart_left_inv S q₂ hq₂ (lt_trans hR2_end hzR)]
    rw [hzy]; exact ⟨hu1, hzR⟩
  -- Derivative negativity at `1` via `s ↦ ρ_sq (1 - s)` at `s = 0`
  have hd_rev : HasDerivAt (fun s : ℝ => ρ_sq (1 - s))
      (-(2 * (y_fn 1 1 * kc₁ 1 + y_fn 1 2 * kc₁ 2 +
        y_fn 1 3 * kc₁ 3 + y_fn 1 4 * kc₁ 4))) 0 := by
    have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' (0 : ℝ))
      rw [zero_sub] at h
      exact h
    have hd_sq1' : HasDerivAt ρ_sq
        (2 * (y_fn 1 1 * kc₁ 1 + y_fn 1 2 * kc₁ 2 +
          y_fn 1 3 * kc₁ 3 + y_fn 1 4 * kc₁ 4)) (1 - (0 : ℝ)) := by
      rw [sub_zero]
      exact hd_sq1
    have hc : HasDerivAt (ρ_sq ∘ fun s : ℝ => 1 - s) _ 0 := hd_sq1'.comp (0 : ℝ) hsub
    rw [mul_neg_one] at hc
    exact hc
  have hev_inc : ∀ᶠ s in 𝓝[>] (0 : ℝ), R ^ 2 < ρ_sq (1 - s) := by
    have hslope := hd_rev.tendsto_slope_zero_right
    have hev_pos := hslope.eventually (Ioi_mem_nhds (neg_pos.mpr hd_ρ1_neg))
    filter_upwards [hev_pos, self_mem_nhdsWithin] with s hs hs_pos
    change 0 < s at hs_pos
    change 0 < s⁻¹ • (ρ_sq (1 - (0 + s)) - ρ_sq (1 - 0)) at hs
    rw [zero_add, sub_zero, smul_eq_mul, hρ1] at hs
    have hs' := mul_pos hs_pos hs
    rw [mul_inv_cancel_left₀ hs_pos.ne'] at hs'
    linarith
  obtain ⟨ε_n, hε_n, hball_n⟩ := Metric.eventually_nhds_iff.mp hev_in
  have hnhds_gt : (Ioo (0 : ℝ) (min 1 (ε_n / 2))) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Iio (min 1 (ε_n / 2)), isOpen_Iio,
      lt_min zero_lt_one (half_pos hε_n), fun _ hx => ⟨hx.2, hx.1⟩⟩
  obtain ⟨δ, hδ_inc, hδ_Ioo⟩ := (hev_inc.and hnhds_gt).exists
  have hδ_pos : 0 < δ := hδ_Ioo.1
  have hδ_lt1 : δ < 1 := lt_of_lt_of_le hδ_Ioo.2 (min_le_left _ _)
  have hδ_ε : δ < ε_n / 2 := lt_of_lt_of_le hδ_Ioo.2 (min_le_right _ _)
  let u₁ : ℝ := 1 - δ
  have hu₁_pos : 0 < u₁ := by dsimp [u₁]; linarith
  have hu₁_lt1 : u₁ < 1 := by dsimp [u₁]; linarith
  have hu₁1_in : ∀ u ∈ Icc u₁ 1, η u ∈ endSheet S q₂ ∧ R / 2 ≤ spatialRadius (y_fn u) := by
    intro u hu
    have hdist : dist u 1 < ε_n := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hu.2])]; dsimp [u₁] at hu; linarith [hu.1]
    exact ⟨(hball_n hdist).1, (hball_n hdist).2.le⟩
  let OpenOuter₂ := endSheetChart S q₂ hq₂ '' {z : Coord5 | R < spatialRadius z}
  let Outer₂ := endSheetChart S q₂ hq₂ '' {z : Coord5 | R ≤ spatialRadius z}
  have hOpenOuter₂ : IsOpen OpenOuter₂ := isOpen_endSheet_gt S q₂ hq₂ hR_end
  have hOuter₂ : IsClosed Outer₂ := isClosed_endSheet_ge S q₂ hq₂ hR_end
  have hSub_outer : OpenOuter₂ ⊆ Outer₂ := image_mono fun _ (hz : R < _) => hz.le
  have hηu₁_open : η u₁ ∈ OpenOuter₂ := by
    have hu₁_in : η u₁ ∈ endSheet S q₂ := (hu₁1_in u₁ ⟨le_rfl, hu₁_lt1.le⟩).1
    refine ⟨y_fn u₁, ?_, (endSheetChart_right_inv S q₂ hq₂ hu₁_in).1⟩
    show R < spatialRadius (y_fn u₁)
    rw [hρ_sq_eq u₁, ← Real.sqrt_sq hR_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg R) hδ_inc
  have hη_cont_Icc : ContinuousOn η (Icc (0 : ℝ) 1) :=
    hη_sm.continuousOn.mono fun u hu => ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩
  let B_enter : Set ℝ := {u ∈ Icc 0 u₁ | η u ∉ OpenOuter₂}
  have hB_closed : IsClosed B_enter := by
    have hη_cont_0u₁ : ContinuousOn η (Icc 0 u₁) :=
      hη_cont_Icc.mono fun u hu => ⟨hu.1, hu.2.trans hu₁_lt1.le⟩
    rw [show B_enter = {u ∈ Icc 0 u₁ | u ∈ η ⁻¹' OpenOuter₂ᶜ} from rfl]
    exact hη_cont_0u₁.preimage_isClosed_of_isClosed isClosed_Icc hOpenOuter₂.isClosed_compl
  have h0_mem_B : (0 : ℝ) ∈ B_enter := by
    refine ⟨⟨le_rfl, hu₁_pos.le⟩, fun h0 => hη0_out ?_⟩
    rcases h0 with ⟨z, hzR, hz0⟩
    rw [← hz0]; exact endSheetChart_mem S q₂ hq₂ (lt_trans hR_end hzR)
  have hB_ne : B_enter.Nonempty := ⟨0, h0_mem_B⟩
  have hB_bdd : BddAbove B_enter := ⟨u₁, fun _ hu => hu.1.2⟩
  let u_st : ℝ := sSup B_enter
  have hu_mem_B : u_st ∈ B_enter := hB_closed.csSup_mem hB_ne hB_bdd
  have hu_lt_u₁ : u_st < u₁ := lt_of_le_of_ne hu_mem_B.1.2 fun heq =>
    hu_mem_B.2 (heq ▸ hηu₁_open)
  have hu_Icc : u_st ∈ Icc (0 : ℝ) 1 := ⟨hu_mem_B.1.1, (hu_lt_u₁.trans hu₁_lt1).le⟩
  have hIoc_in : ∀ u ∈ Ioc u_st u₁, η u ∈ Outer₂ := by
    intro u ⟨hu1, hu2⟩
    by_contra hout
    have huB : u ∈ B_enter := ⟨⟨hu_mem_B.1.1.trans hu1.le, hu2⟩, fun h => hout (hSub_outer h)⟩
    exact not_le_of_gt hu1 (le_csSup hB_bdd huB)
  have hηu_Outer : η u_st ∈ Outer₂ := by
    have hu_cl : u_st ∈ closure (Ioc u_st u₁) := by
      rw [closure_Ioc hu_lt_u₁.ne]; exact ⟨le_rfl, hu_lt_u₁.le⟩
    have hη_at_u : ContinuousAt η u_st :=
      (hη_sm.contMDiffAt (isOpen_Ioo.mem_nhds ⟨ha.trans_le hu_Icc.1, hu_Icc.2.trans_lt hb⟩)).continuousAt
    have himg_cl : η u_st ∈ closure (η '' Ioc u_st u₁) :=
      mem_closure_image hη_at_u hu_cl
    have hsub_img : η '' Ioc u_st u₁ ⊆ Outer₂ := by
      rintro _ ⟨u, hu, rfl⟩; exact hIoc_in u hu
    exact hOuter₂.closure_subset (closure_mono hsub_img himg_cl)
  rcases hηu_Outer with ⟨w_st, hw_ge, hwu_eq⟩
  have hw_end : w_st ∈ endDomain S.R_end := lt_of_lt_of_le hR_end hw_ge
  have hw_eq_yfn : y_fn u_st = w_st := by
    dsimp only [y_fn]; rw [← hwu_eq, endSheetChart_left_inv S q₂ hq₂ hw_end]
  have hw_rad : spatialRadius w_st = R := by
    refine le_antisymm ?_ hw_ge
    by_contra hgt
    push Not at hgt
    exact hu_mem_B.2 ⟨w_st, hgt, hwu_eq⟩
  have hu1_in : ∀ u ∈ Icc u_st 1, η u ∈ endSheet S q₂ ∧ R / 2 ≤ spatialRadius (y_fn u) := by
    intro u hu
    by_cases hge : u₁ ≤ u
    · exact hu₁1_in u ⟨hge, hu.2⟩
    · push Not at hge
      rcases eq_or_lt_of_le hu.1 with heq | hlt
      · rw [← heq]
        refine ⟨hwu_eq ▸ endSheetChart_mem S q₂ hq₂ hw_end, ?_⟩
        rw [hw_eq_yfn, hw_rad]; linarith
      · obtain ⟨z, hzR, hzu⟩ := hIoc_in u ⟨hlt, hge.le⟩
        change R ≤ spatialRadius z at hzR
        have hzend : z ∈ endDomain S.R_end := lt_of_lt_of_le hR_end hzR
        have hzy : y_fn u = z := by
          dsimp only [y_fn]; rw [← hzu, endSheetChart_left_inv S q₂ hq₂ hzend]
        refine ⟨hzu ▸ endSheetChart_mem S q₂ hq₂ hzend, ?_⟩
        rw [hzy]; linarith
  have hmono_t : StrictMonoOn (fun s => y_fn s 0) (Icc u_st 1) := by
    have hderiv_pos : ∀ u ∈ Icc u_st 1,
        ∃ kt : ℝ, HasDerivAt (fun s => y_fn s 0) kt u ∧ 0 < kt := by
      intro u hu
      have hu_Icc1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu_Icc.1.trans hu.1, hu.2⟩
      have hu_ab : u ∈ Ioo a b := ⟨ha.trans_le hu_Icc1.1, hu_Icc1.2.trans_lt hb⟩
      obtain ⟨hηu_sheet, hru_ge⟩ := hu1_in u hu
      obtain ⟨_, hd_t0, _, hkn, hkT⟩ := endSheet_nullCurve_coord_props S q₂ hq₂
        (hη_sm.contMDiffAt (isOpen_Ioo.mem_nhds hu_ab)) hηu_sheet (hnull u hu_ab) (hfut u hu_Icc1)
      have hkt_pos := (futureCausal_coord_pos_and_norm S (hR_comp (y_fn u) hru_ge) hkn.le hkT).1
      exact ⟨_, hd_t0, hkt_pos⟩
    have hcont_t : ContinuousOn (fun s => y_fn s 0) (Icc u_st 1) := fun u hu =>
      (Classical.choose_spec (hderiv_pos u hu)).1.continuousAt.continuousWithinAt
    refine strictMonoOn_of_deriv_pos (convex_Icc u_st 1) hcont_t fun u hu => ?_
    have hu_cl : u ∈ Icc u_st 1 := interior_subset hu
    obtain ⟨kt, hd_kt, hkt_pos⟩ := hderiv_pos u hu_cl
    rwa [hd_kt.deriv]
  have hu_lt1 : u_st < 1 := hu_lt_u₁.trans hu₁_lt1
  have ht_lt : w_st 0 < y₁ 0 := by
    have hlt := hmono_t ⟨le_rfl, hu_lt1.le⟩ ⟨hu_lt1.le, le_rfl⟩ hu_lt1
    dsimp only at hlt
    rw [hw_eq_yfn, hyfn1] at hlt
    exact hlt
  exact ⟨u_st, w_st, hu_Icc, hwu_eq.symm, hw_rad, ht_lt⟩

/-- Helper: parallel transport of the geodesic velocity along `η` equals `curveVelocity η`. -/
private theorem parallelTransport_geodesic_vel_cov (S : SmoothVacuumBlackHoleExterior)
    {a b : ℝ} {η : ℝ → UnivCov S} (geo : GeodesicExponential.IsGeodesicOn (DCov S) η (Ioo a b))
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (ht₁ : t₁ ∈ Ioo a b) :
    MGHD.parallelTransport (DCov S) (DCov_smooth S) η isOpen_Ioo ordConnected_Ioo geo.1
        ht₀ (t₁ := t₁) (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η t₀) =
      curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η t₁ := by
  let : ChartedSpace (OrbitSpace.Model5 × OrbitSpace.Model5)
      (TangentBundle 𝓘(ℝ, OrbitSpace.Model5) (UnivCov S)) :=
    GeodesicFlow.tangentProductCharts (E := OrbitSpace.Model5) (M := UnivCov S)
  let : IsManifold 𝓘(ℝ, OrbitSpace.Model5 × OrbitSpace.Model5) ∞
      (TangentBundle 𝓘(ℝ, OrbitSpace.Model5) (UnivCov S)) :=
    GeodesicFlow.tangentProductManifold (E := OrbitSpace.Model5) (M := UnivCov S)
  have hpar : MGHD.IsParallelOn (DCov S) η
      (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η) (Ioo a b) :=
    ⟨fun t ht => by
      apply ContMDiffAt.contMDiffWithinAt
      unfold Jacobi.fieldLift
      have h := GeodesicFlow.tangentLift_smoothAt (E := OrbitSpace.Model5)
        (geo.1.contMDiffAt (isOpen_Ioo.mem_nhds ht))
      rw [modelWithCornersSelf_prod] at h
      exact h,
     fun t ht => Jacobi.alongRate_geodesic_velocity_zero (DCov S) geo isOpen_Ioo ht⟩
  exact MGHD.parallelTransport_eq_of_isParallelOn (DCov S) (DCov_smooth S) isOpen_Ioo
    ordConnected_Ioo geo.1 hpar ht₀ ht₁

/-- **Core Geometric Obstruction (Steps 1--5)**: in `(UnivCov S, gCov S, timeOrientCov S)`, no
causal curve can travel from one asymptotic end sheet `endSheet S q₁` to a distinct asymptotic
end sheet `endSheet S q₂`. -/
theorem no_causal_between_distinct_endSheets (S : SmoothVacuumBlackHoleExterior)
    {q₁ q₂ : UnivCov S} (hq₁ : covProj S q₁ ∈ extEndSet S)
    (hq₂ : covProj S q₂ ∈ extEndSet S)
    (hne_sheet : endSheet S q₁ ≠ endSheet S q₂)
    {w₁ w₂ : UnivCov S} (hw₁ : w₁ ∈ endSheet S q₁) (hw₂ : w₂ ∈ endSheet S q₂) :
    ¬ (timeOrientCov S).Causal w₁ w₂ := by
  intro hcaus_w
  have hdisj : ∀ u : UnivCov S, u ∈ endSheet S q₁ → u ∈ endSheet S q₂ → False := by
    intro u hu₁ hu₂
    exact hne_sheet ((endSheet_eq_of_mem S hu₁).symm.trans (endSheet_eq_of_mem S hu₂))
  obtain ⟨R, hR_gt, hR_comp, hR_deriv⟩ := exists_asymptotic_good_radius S
  have hR_pos : 0 < R := by linarith [S.R_end_pos]
  have hR_end : S.R_end < R := by linarith [S.R_end_pos]
  have hR2_le : R / 2 ≤ R := by linarith
  let z₀ : Coord5 := ![0, R, 0, 0, 0]
  have hz₀_0 : z₀ 0 = 0 := rfl
  have hz₀_r : spatialRadius z₀ = R := by
    change Real.sqrt (R ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2) = R
    rw [show R ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 = R ^ 2 by ring, Real.sqrt_sq hR_pos.le]
  have hz₀_end : z₀ ∈ endDomain S.R_end := by
    change S.R_end < spatialRadius z₀; rw [hz₀_r]; exact hR_end
  -- Step 1: Nonemptiness of realizable arrival times `A_times`
  let A_times : Set ℝ :=
    {t : ℝ | ∃ x y : Coord5,
      x 0 = 0 ∧ spatialRadius x = R ∧
      y 0 = t ∧ spatialRadius y = R ∧
      (timeOrientCov S).Causal (endSheetChart S q₁ hq₁ x) (endSheetChart S q₂ hq₂ y)}
  have hA_ne : A_times.Nonempty := by
    obtain ⟨s₁, hs₁⟩ := (endSheet_pole_connects_all S q₁ hq₁ hR_gt hR_comp hw₁).1
    have hw₂_s₁ : stationFlowCov S s₁ w₂ ∈ endSheet S q₂ := by
      have heq := endSheet_eq_of_mem S hw₂
      rw [← heq]
      exact stationFlowCov_mem_endSheet S s₁ (SubgroupCover.proj_mem_of_mem_basicOpen hw₂)
    obtain ⟨s₂, hs₂⟩ := (endSheet_pole_connects_all S q₂ hq₂ hR_gt hR_comp hw₂_s₁).2
    have hmid := stationFlowCov_preserves_causal S s₁ hcaus_w
    refine ⟨s₂, z₀, timeShift5 s₂ z₀, hz₀_0, hz₀_r, ?_, ?_,
      (hs₁.causal.trans hmid).trans hs₂.causal⟩
    · simp [timeShift5, hz₀_0]
    · rw [spatialRadius_timeShift5]; exact hz₀_r
  -- Step 2: Uniform lower bound `BddBelow A_times` via fixed anchors and finite `timeSeparation`
  let s₀ : ℝ := 16 * R + 2
  let p_anc : UnivCov S := endSheetChart S q₁ hq₁ (timeShift5 (-s₀) z₀)
  let z_anc : UnivCov S := endSheetChart S q₂ hq₂ (timeShift5 s₀ z₀)
  have hz_anc_in : timeShift5 s₀ z₀ ∈ endDomain S.R_end := by
    change S.R_end < spatialRadius _; rw [spatialRadius_timeShift5]; exact hz₀_end
  have hz_anc_end : covProj S z_anc ∈ extEndSet S :=
    SubgroupCover.proj_mem_of_mem_basicOpen (endSheetChart_mem S q₂ hq₂ hz_anc_in)
  let c_T : ℝ := Real.sqrt
    (-S.g.form (covProjM S z_anc) (S.T (covProjM S z_anc)) (S.T (covProjM S z_anc)))
  have hc_T_pos : 0 < c_T :=
    Real.sqrt_pos.mpr (neg_pos.mpr (S.end_T_futureTimelike _ hz_anc_end).1)
  let M_sep : ℝ := max 0 (timeSeparation (timeOrientCov S) p_anc z_anc).toReal
  have hM_sep_nn : 0 ≤ M_sep := le_max_left _ _
  have hA_bdd : BddBelow A_times := by
    refine ⟨-(M_sep / c_T), ?_⟩
    rintro t ⟨x, y, hx0, hxr, hy0, hyr, hxy⟩
    by_cases ht : 0 ≤ t
    · have : -(M_sep / c_T) ≤ 0 := neg_nonpos.mpr (div_nonneg hM_sep_nn hc_T_pos.le)
      linarith
    · push Not at ht
      let u : ℝ := -t
      have hu_pos : 0 < u := neg_pos.mpr ht
      have hx_end : x ∈ endDomain S.R_end := by
        change S.R_end < spatialRadius x; rw [hxr]; exact hR_end
      have hp_to_x : (timeOrientCov S).Chronological p_anc (endSheetChart S q₁ hq₁ x) := by
        have h1 := (endSheetChart_sphere_pole_uniform_chronological S q₁ hq₁ hR_gt hR_comp
          hx0 hxr).2
        have h2 := stationFlowCov_preserves_chronological S (-s₀) h1
        have hts : timeShift5 (-s₀) (timeShift5 s₀ x) = x := by
          ext i; simp [timeShift5]
        rw [← endSheetChart_station S q₁ hq₁ (-s₀) hz₀_end,
            ← endSheetChart_station S q₁ hq₁ (-s₀) (by
              change S.R_end < spatialRadius _; rw [spatialRadius_timeShift5]; exact hx_end),
            hts] at h2
        exact h2
      let y₀ : Coord5 := timeShift5 (-t) y
      have hy₀_0 : y₀ 0 = 0 := by simp [y₀, timeShift5, hy0]
      have hy₀_r : spatialRadius y₀ = R := by
        dsimp [y₀]; rw [spatialRadius_timeShift5]; exact hyr
      have hy₀_end : y₀ ∈ endDomain S.R_end := by
        change S.R_end < spatialRadius y₀; rw [hy₀_r]; exact hR_end
      have hy_to_z : (timeOrientCov S).Chronological (endSheetChart S q₂ hq₂ y)
          (stationFlowCov S (-u) z_anc) := by
        have h1 := (endSheetChart_sphere_pole_uniform_chronological S q₂ hq₂ hR_gt hR_comp
          hy₀_0 hy₀_r).1
        have h2 := stationFlowCov_preserves_chronological S t h1
        have hts : timeShift5 t y₀ = y := by
          ext i; simp [y₀, timeShift5]
        have hneg : stationFlowCov S t z_anc = stationFlowCov S (-u) z_anc := by
          dsimp [u]; rw [neg_neg]
        rw [← endSheetChart_station S q₂ hq₂ t hy₀_end, hts, hneg] at h2
        exact h2
      have hcaus_anc : (timeOrientCov S).Causal p_anc (stationFlowCov S (-u) z_anc) :=
        (hp_to_x.causal.trans hxy).trans hy_to_z.causal
      have hlb := stationFlowCov_orbit_chronological_and_timeSeparation_lb S hz_anc_end hu_pos
        hcaus_anc
      have hle_M : u * c_T ≤ M_sep := hlb.trans (le_max_right _ _)
      have hu_le : u ≤ M_sep / c_T := (le_div_iff₀ hc_T_pos).mpr hle_M
      dsimp [u] at hu_le
      linarith
  -- Step 3: Compact minimization of arrival time `t_st = sInf A_times`
  let t_st : ℝ := sInf A_times
  have hno_causal_lt : ∀ x y : Coord5,
      x 0 = 0 → spatialRadius x = R → y 0 < t_st → spatialRadius y = R →
      ¬ (timeOrientCov S).Causal (endSheetChart S q₁ hq₁ x) (endSheetChart S q₂ hq₂ y) := by
    intro x y hx0 hxr hylt hyr hc
    have hmem : y 0 ∈ A_times := ⟨x, y, hx0, hxr, rfl, hyr, hc⟩
    exact not_le_of_gt hylt (csInf_le hA_bdd hmem)
  have hno_chr_le : ∀ x y : Coord5,
      x 0 = 0 → spatialRadius x = R → y 0 ≤ t_st → spatialRadius y = R →
      ¬ (timeOrientCov S).Chronological (endSheetChart S q₁ hq₁ x) (endSheetChart S q₂ hq₂ y) := by
    intro x y hx0 hxr hyle hyr hchr
    have hy_end : y ∈ endDomain S.R_end := by
      change S.R_end < spatialRadius y; rw [hyr]; exact hR_end
    let f_shift : ℝ → UnivCov S × UnivCov S := fun s =>
      (endSheetChart S q₁ hq₁ x, stationFlowCov S s (endSheetChart S q₂ hq₂ y))
    have hf_cont : Continuous f_shift :=
      continuous_const.prodMk
        ((stationFlowCov_orbit_contMDiff S (endSheetChart S q₂ hq₂ y)).continuous)
    have h0_chr : f_shift 0 ∈ {z : UnivCov S × UnivCov S | (timeOrientCov S).Chronological z.1 z.2} := by
      dsimp [f_shift]; rw [stationFlowCov_zero]; exact hchr
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp
      ((timeOrientCov S).isOpen_chronological.preimage hf_cont) 0 h0_chr
    have hneg_in : -(δ / 2) ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos
    have hchr_sh : (timeOrientCov S).Chronological (endSheetChart S q₁ hq₁ x)
        (endSheetChart S q₂ hq₂ (timeShift5 (-(δ / 2)) y)) := by
      rw [endSheetChart_station S q₂ hq₂ (-(δ / 2)) hy_end]
      exact hball hneg_in
    exact hno_causal_lt x (timeShift5 (-(δ / 2)) y) hx0 hxr
      (by simp only [timeShift5, Pi.add_apply, Pi.smul_apply, Pi.single_apply, ↓reduceIte,
            smul_eq_mul, mul_one]; linarith)
      (by rw [spatialRadius_timeShift5]; exact hyr)
      hchr_sh.causal
  -- Build compact set `K_prod` and minimize `z ↦ z.2 0` over causal pairs
  let K₀ : Set Coord5 := {x : Coord5 | 0 ≤ x 0 ∧ x 0 ≤ 0 ∧ spatialRadius x = R}
  let K₁ : Set Coord5 := {y : Coord5 | t_st ≤ y 0 ∧ y 0 ≤ t_st + 1 ∧ spatialRadius y = R}
  have hK₀_compact : IsCompact K₀ := isCompact_timeInterval_sphere 0 0 R hR_pos.le
  have hK₁_compact : IsCompact K₁ := isCompact_timeInterval_sphere t_st (t_st + 1) R hR_pos.le
  have hK_prod : IsCompact (K₀ ×ˢ K₁) := hK₀_compact.prod hK₁_compact
  have hK₀_end : K₀ ⊆ endDomain S.R_end := fun x hx => by
    change S.R_end < spatialRadius x; rw [hx.2.2]; exact hR_end
  have hK₁_end : K₁ ⊆ endDomain S.R_end := fun y hy => by
    change S.R_end < spatialRadius y; rw [hy.2.2]; exact hR_end
  let Φ_pair : ↥(K₀ ×ˢ K₁) → UnivCov S × UnivCov S := fun z =>
    (endSheetChart S q₁ hq₁ z.1.1, endSheetChart S q₂ hq₂ z.1.2)
  have hΦ_cont : Continuous Φ_pair :=
    ((endSheetChart_contMDiffOn S q₁ hq₁).continuousOn.comp_continuous
      (continuous_fst.comp continuous_subtype_val) (fun z => hK₀_end z.2.1)).prodMk
    ((endSheetChart_contMDiffOn S q₂ hq₂).continuousOn.comp_continuous
      (continuous_snd.comp continuous_subtype_val) (fun z => hK₁_end z.2.2))
  let C_sub : Set ↥(K₀ ×ˢ K₁) :=
    Φ_pair ⁻¹' {w : UnivCov S × UnivCov S | (timeOrientCov S).Causal w.1 w.2}
  have hC_closed : IsClosed C_sub := (timeOrientCov_isClosed_causal S).preimage hΦ_cont
  have : CompactSpace ↥(K₀ ×ˢ K₁) := isCompact_iff_compactSpace.mp hK_prod
  have hC_compact : IsCompact C_sub := hC_closed.isCompact
  obtain ⟨t₁, ht₁_A, ht₁_lt⟩ := Real.lt_sInf_add_pos hA_ne zero_lt_one
  have ht₁_ge : t_st ≤ t₁ := csInf_le hA_bdd ht₁_A
  have hC_ne : C_sub.Nonempty := by
    rcases ht₁_A with ⟨x, y, hx0, hxr, hy0, hyr, hxy⟩
    exact ⟨⟨(x, y), ⟨⟨hx0.ge, hx0.le, hxr⟩,
      ⟨show t_st ≤ y 0 by linarith, show y 0 ≤ t_st + 1 by linarith, hyr⟩⟩⟩, hxy⟩
  let obj_t : ↥(K₀ ×ˢ K₁) → ℝ := fun z => z.1.2 0
  have hobj_cont : ContinuousOn obj_t C_sub :=
    ((continuous_apply 0).comp (continuous_snd.comp continuous_subtype_val)).continuousOn
  obtain ⟨z_min, hz_min_C, hz_min_isMin⟩ := hC_compact.exists_isMinOn hC_ne hobj_cont
  let x₀ : Coord5 := z_min.1.1
  let y₁ : Coord5 := z_min.1.2
  have hx₀_0 : x₀ 0 = 0 := le_antisymm z_min.2.1.2.1 z_min.2.1.1
  have hx₀_r : spatialRadius x₀ = R := z_min.2.1.2.2
  have hy₁_r : spatialRadius y₁ = R := z_min.2.2.2.2
  have hcaus_xy : (timeOrientCov S).Causal
      (endSheetChart S q₁ hq₁ x₀) (endSheetChart S q₂ hq₂ y₁) := hz_min_C
  have hy₁_0 : y₁ 0 = t_st := by
    refine le_antisymm ?_ z_min.2.2.1
    by_contra hgt
    push Not at hgt
    let ε_m := min (1 : ℝ) (y₁ 0 - t_st)
    have hε_m_pos : 0 < ε_m := lt_min zero_lt_one (sub_pos.mpr hgt)
    obtain ⟨t', ht'_A, ht'_lt⟩ := Real.lt_sInf_add_pos hA_ne hε_m_pos
    have ht'_ge : t_st ≤ t' := csInf_le hA_bdd ht'_A
    have ht'_le1 : t' ≤ t_st + 1 := by
      have : ε_m ≤ 1 := min_le_left _ _
      linarith
    rcases ht'_A with ⟨x', y', hx'0, hx'r, hy'0, hy'r, hx'y'⟩
    let z' : ↥(K₀ ×ˢ K₁) :=
      ⟨(x', y'), ⟨⟨hx'0.ge, hx'0.le, hx'r⟩,
        ⟨show t_st ≤ y' 0 by linarith, show y' 0 ≤ t_st + 1 by linarith, hy'r⟩⟩⟩
    have hz'_C : z' ∈ C_sub := hx'y'
    have hmin_le : y₁ 0 ≤ y' 0 := hz_min_isMin hz'_C
    have : ε_m ≤ y₁ 0 - t_st := min_le_right _ _
    linarith
  let p : UnivCov S := endSheetChart S q₁ hq₁ x₀
  let q : UnivCov S := endSheetChart S q₂ hq₂ y₁
  have hx₀_end : x₀ ∈ endDomain S.R_end := hK₀_end z_min.2.1
  have hy₁_end : y₁ ∈ endDomain S.R_end := hK₁_end z_min.2.2
  have hp_in : p ∈ endSheet S q₁ := endSheetChart_mem S q₁ hq₁ hx₀_end
  have hq_in : q ∈ endSheet S q₂ := endSheetChart_mem S q₂ hq₂ hy₁_end
  have hne_pq : p ≠ q := fun heq => hdisj p hp_in (heq ▸ hq_in)
  have hno_chr_pq : ¬ (timeOrientCov S).Chronological p q :=
    hno_chr_le x₀ y₁ hx₀_0 hx₀_r hy₁_0.le hy₁_r
  obtain ⟨a, b, η, ha, hb, geo, hη0, hη1, hnull, hfut, _, hbtw⟩ :=
    exists_maximizing_null_geodesic_unit (DCov S) (DCov_compatible S) (DCov_torsion S)
      (DCov_smooth S) (timeOrientCov_stronglyCausal S) (timeOrientCov_compactDiamonds S p q)
      hcaus_xy hne_pq hno_chr_pq
  -- Step 4: First variation on `S_R(0)` and `S_R(t_st)` + radial sign inequalities
  let c₁ := endSheetOpenPartialHomeo S q₁ hq₁
  let c₂ := endSheetOpenPartialHomeo S q₂ hq₂
  have hc₁ := endSheetOpenPartialHomeo_mem_maximalAtlas S q₁ hq₁
  have hc₂ := endSheetOpenPartialHomeo_mem_maximalAtlas S q₂ hq₂
  let kc₀ : Coord5 := coord5ToEuc5.symm
    (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) c₁ (η 0)
      (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 0))
  let kc₁ : Coord5 := coord5ToEuc5.symm
    (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) c₂ (η 1)
      (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 1))
  have h0_ab : (0 : ℝ) ∈ Ioo a b := ⟨ha, zero_lt_one.trans hb⟩
  have h1_ab : (1 : ℝ) ∈ Ioo a b := ⟨ha.trans zero_lt_one, hb⟩
  have hη0_in : η 0 ∈ endSheet S q₁ := hη0 ▸ hp_in
  have hη1_in : η 1 ∈ endSheet S q₂ := hη1 ▸ hq_in
  have hx0_fn : S.endChartInv (covProjM S (η 0)) = x₀ := by
    rw [hη0]; exact endSheetChart_left_inv S q₁ hq₁ hx₀_end
  have hy1_fn : S.endChartInv (covProjM S (η 1)) = y₁ := by
    rw [hη1]; exact endSheetChart_left_inv S q₂ hq₂ hy₁_end
  obtain ⟨_, _, _, hkc₀_null', hkc₀_T'⟩ := endSheet_nullCurve_coord_props S q₁ hq₁
    (geo.1.contMDiffAt (isOpen_Ioo.mem_nhds h0_ab)) hη0_in (hnull 0 h0_ab)
    (hfut 0 ⟨le_rfl, zero_le_one⟩)
  change endMetricBilin S (S.endChartInv (covProjM S (η 0))) kc₀ kc₀ = 0 at hkc₀_null'
  change endMetricBilin S (S.endChartInv (covProjM S (η 0))) (Pi.single 0 1) kc₀ < 0 at hkc₀_T'
  rw [hx0_fn] at hkc₀_null' hkc₀_T'
  obtain ⟨_, _, _, hkc₁_null', hkc₁_T'⟩ := endSheet_nullCurve_coord_props S q₂ hq₂
    (geo.1.contMDiffAt (isOpen_Ioo.mem_nhds h1_ab)) hη1_in (hnull 1 h1_ab)
    (hfut 1 ⟨zero_le_one, le_rfl⟩)
  change endMetricBilin S (S.endChartInv (covProjM S (η 1))) kc₁ kc₁ = 0 at hkc₁_null'
  change endMetricBilin S (S.endChartInv (covProjM S (η 1))) (Pi.single 0 1) kc₁ < 0 at hkc₁_T'
  rw [hy1_fn] at hkc₁_null' hkc₁_T'
  have hcomp_x₀ := hR_comp x₀ (by rw [hx₀_r]; exact hR2_le)
  have hcomp_y₁ := hR_comp y₁ (by rw [hy₁_r]; exact hR2_le)
  have hderiv_x₀ : ∀ i j : Fin 5,
      ‖fderiv ℝ (fun z => endMetricComp S z i j) x₀‖ ≤ (1 / 50000) / R := by
    intro i j
    have h := hR_deriv x₀ (by rw [hx₀_r]; exact hR2_le) i j
    rwa [hx₀_r] at h
  have hderiv_y₁ : ∀ i j : Fin 5,
      ‖fderiv ℝ (fun z => endMetricComp S z i j) y₁‖ ≤ (1 / 50000) / R := by
    intro i j
    have h := hR_deriv y₁ (by rw [hy₁_r]; exact hR2_le) i j
    rwa [hy₁_r] at h
  -- Helper matching chart bilinear pairing at `p = η 0` and `q = η 1`
  have hpair_p : ∀ w : Coord5,
      (gCov S).form p (AtlasChart.field c₁ (coord5ToEuc5 w) p)
        (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 0) =
      endMetricBilin S x₀ w kc₀ := by
    intro w
    have hsymm_p : c₁.symm (coord5ToEuc5 x₀) = p := by
      change endSheetChart S q₁ hq₁ (coord5ToEuc5.symm (coord5ToEuc5 x₀)) = p
      rw [coord5ToEuc5.symm_apply_apply]
    have hmc := endSheet_metricInChart_eq S q₁ hq₁ hx₀_end w kc₀
    change (gCov S).form (c₁.symm (coord5ToEuc5 x₀))
      (AtlasChart.field c₁ (coord5ToEuc5 w) (c₁.symm (coord5ToEuc5 x₀)))
      (AtlasChart.field c₁ (coord5ToEuc5 kc₀) (c₁.symm (coord5ToEuc5 x₀))) =
      endMetricBilin S x₀ w kc₀ at hmc
    rw [hsymm_p] at hmc
    have hk_eq : (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 0 : OrbitSpace.Model5) =
        (AtlasChart.field c₁ (coord5ToEuc5 kc₀) p : OrbitSpace.Model5) := by
      have h1 : curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 0 =
          AtlasChart.field c₁ (coord5ToEuc5 kc₀) (η 0) := by
        apply (AtlasChart.deriv_invertible c₁ hc₁ hη0_in).injective
        rw [AtlasChart.push_field c₁ hc₁ (coord5ToEuc5 kc₀) hη0_in]
        dsimp [kc₀]; rw [coord5ToEuc5.apply_symm_apply]
      have hpt : ∀ {z₁ z₂ : UnivCov S} (hz : z₁ = z₂),
          (AtlasChart.field c₁ (coord5ToEuc5 kc₀) z₁ : OrbitSpace.Model5) =
            (AtlasChart.field c₁ (coord5ToEuc5 kc₀) z₂ : OrbitSpace.Model5) := by
        rintro _ _ rfl; rfl
      exact (congrArg (fun v : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) (η 0) =>
        (v : OrbitSpace.Model5)) h1).trans (hpt hη0)
    have hcast : (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 0 :
        TangentSpace 𝓘(ℝ, OrbitSpace.Model5) p) =
        AtlasChart.field c₁ (coord5ToEuc5 kc₀) p := hk_eq
    rw [hcast]; exact hmc
  have hpair_q : ∀ w : Coord5,
      (gCov S).form q (AtlasChart.field c₂ (coord5ToEuc5 w) q)
        (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 1) =
      endMetricBilin S y₁ w kc₁ := by
    intro w
    have hsymm_q : c₂.symm (coord5ToEuc5 y₁) = q := by
      change endSheetChart S q₂ hq₂ (coord5ToEuc5.symm (coord5ToEuc5 y₁)) = q
      rw [coord5ToEuc5.symm_apply_apply]
    have hmc := endSheet_metricInChart_eq S q₂ hq₂ hy₁_end w kc₁
    change (gCov S).form (c₂.symm (coord5ToEuc5 y₁))
      (AtlasChart.field c₂ (coord5ToEuc5 w) (c₂.symm (coord5ToEuc5 y₁)))
      (AtlasChart.field c₂ (coord5ToEuc5 kc₁) (c₂.symm (coord5ToEuc5 y₁))) =
      endMetricBilin S y₁ w kc₁ at hmc
    rw [hsymm_q] at hmc
    have hk_eq : (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 1 : OrbitSpace.Model5) =
        (AtlasChart.field c₂ (coord5ToEuc5 kc₁) q : OrbitSpace.Model5) := by
      have h1 : curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 1 =
          AtlasChart.field c₂ (coord5ToEuc5 kc₁) (η 1) := by
        apply (AtlasChart.deriv_invertible c₂ hc₂ hη1_in).injective
        rw [AtlasChart.push_field c₂ hc₂ (coord5ToEuc5 kc₁) hη1_in]
        dsimp [kc₁]; rw [coord5ToEuc5.apply_symm_apply]
      have hpt : ∀ {z₁ z₂ : UnivCov S} (hz : z₁ = z₂),
          (AtlasChart.field c₂ (coord5ToEuc5 kc₁) z₁ : OrbitSpace.Model5) =
            (AtlasChart.field c₂ (coord5ToEuc5 kc₁) z₂ : OrbitSpace.Model5) := by
        rintro _ _ rfl; rfl
      exact (congrArg (fun v : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) (η 1) =>
        (v : OrbitSpace.Model5)) h1).trans (hpt hη1)
    have hcast : (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 1 :
        TangentSpace 𝓘(ℝ, OrbitSpace.Model5) q) =
        AtlasChart.field c₂ (coord5ToEuc5 kc₁) q := hk_eq
    rw [hcast]; exact hmc
  have horth_x₀ : ∀ w : Coord5, IsSphereTan5 x₀ w → endMetricBilin S x₀ w kc₀ = 0 := by
    intro w hw_tan
    by_cases hw0 : w = 0
    · subst hw0; simp [endMetricBilin]
    · have hw_pos : 0 < norm2Coord5 w :=
        lt_of_le_of_ne (norm2Coord5_nonneg w)
          (Ne.symm ((not_congr (norm2Coord5_eq_zero_iff w)).mpr hw0))
      obtain ⟨hγ_sm, hγ0, hγ_vel, _⟩ :=
        endSheet_greatCircle_jet_and_acc_bound S q₁ hq₁ hR_end hx₀_r hw_tan hw_pos hderiv_x₀
      let γ_w : ℝ → UnivCov S := fun v => endSheetChart S q₁ hq₁ (greatCircle5 x₀ w R v)
      have hno : ∀ v ∈ Ioo (-1 : ℝ) 1, ¬ (timeOrientCov S).Chronological (γ_w v) q := fun v _ =>
        hno_chr_le (greatCircle5 x₀ w R v) y₁
          ((greatCircle5_time x₀ w R v).trans hx₀_0)
          (greatCircle5_spatialRadius hR_pos hx₀_r hw_tan hw_pos v)
          hy₁_0.le hy₁_r
      have hfv := null_geodesic_first_variation_start (DCov S) (DCov_compatible S)
        (DCov_torsion S) (DCov_smooth S) ha hb geo hη0 hη1 hnull hfut zero_lt_one
        hγ_sm.contMDiffOn hγ0 hno
      rw [hγ_vel, hpair_p w] at hfv
      exact hfv
  have horth_y₁ : ∀ w : Coord5, IsSphereTan5 y₁ w → endMetricBilin S y₁ w kc₁ = 0 := by
    intro w hw_tan
    by_cases hw0 : w = 0
    · subst hw0; simp [endMetricBilin]
    · have hw_pos : 0 < norm2Coord5 w :=
        lt_of_le_of_ne (norm2Coord5_nonneg w)
          (Ne.symm ((not_congr (norm2Coord5_eq_zero_iff w)).mpr hw0))
      obtain ⟨hγ_sm, hγ0, hγ_vel, _⟩ :=
        endSheet_greatCircle_jet_and_acc_bound S q₂ hq₂ hR_end hy₁_r hw_tan hw_pos hderiv_y₁
      let γ_w : ℝ → UnivCov S := fun v => endSheetChart S q₂ hq₂ (greatCircle5 y₁ w R v)
      have hno : ∀ v ∈ Ioo (-1 : ℝ) 1, ¬ (timeOrientCov S).Chronological p (γ_w v) := fun v _ =>
        hno_chr_le x₀ (greatCircle5 y₁ w R v) hx₀_0 hx₀_r
          ((greatCircle5_time y₁ w R v).trans hy₁_0).le
          (greatCircle5_spatialRadius hR_pos hy₁_r hw_tan hw_pos v)
      have hfv := null_geodesic_first_variation_finish (DCov S) (DCov_compatible S)
        (DCov_torsion S) (DCov_smooth S) ha hb geo hη0 hη1 hnull hfut zero_lt_one
        hγ_sm.contMDiffOn hγ0 hno
      rw [hγ_vel, hpair_q w] at hfv
      exact hfv
  -- Radial signs: `radialComp5 x₀ R kc₀ ≤ 0` and `0 ≤ radialComp5 y₁ R kc₁`
  have hrad_x₀_le : radialComp5 x₀ R kc₀ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hη1_out : η 1 ∉ endSheet S q₁ := fun h1 => hdisj (η 1) h1 hη1_in
    obtain ⟨u_st, z_st, hu_Icc, hηu_eq, hz_rad, hz_t_pos⟩ :=
      endSheet_null_geodesic_exit_time_pos S q₁ hq₁ hR_gt hR_comp ha hb geo.1
        hx₀_0 hx₀_r hη0 hη1_out hnull hfut hpos
    have hcaus_uq : (timeOrientCov S).Causal (endSheetChart S q₁ hq₁ z_st) q := by
      rw [← hηu_eq]; exact (hbtw u_st hu_Icc).2
    have hz_end : z_st ∈ endDomain S.R_end := by
      change S.R_end < spatialRadius z_st; rw [hz_rad]; exact hR_end
    let s_st := z_st 0
    have hsh := stationFlowCov_preserves_causal S (-s_st) hcaus_uq
    rw [← endSheetChart_station S q₁ hq₁ (-s_st) hz_end,
        ← endSheetChart_station S q₂ hq₂ (-s_st) hy₁_end] at hsh
    exact hno_causal_lt (timeShift5 (-s_st) z_st) (timeShift5 (-s_st) y₁)
      (by simp [timeShift5, s_st])
      (by rw [spatialRadius_timeShift5]; exact hz_rad)
      (by simp only [timeShift5, Pi.add_apply, Pi.smul_apply, Pi.single_apply, ↓reduceIte,
            smul_eq_mul, mul_one]; linarith [hy₁_0, hz_t_pos])
      (by rw [spatialRadius_timeShift5]; exact hy₁_r)
      hsh
  have hrad_y₁_ge : 0 ≤ radialComp5 y₁ R kc₁ := by
    by_contra hneg
    push Not at hneg
    have hη0_out : η 0 ∉ endSheet S q₂ := fun h0 => hdisj (η 0) hη0_in h0
    obtain ⟨u_st, w_st, hu_Icc, hηu_eq, hw_rad, hw_t_lt⟩ :=
      endSheet_null_geodesic_enter_time_lt S q₂ hq₂ hR_gt hR_comp ha hb geo.1
        hy₁_r hη1 hη0_out hnull hfut hneg
    have hcaus_pu : (timeOrientCov S).Causal p (endSheetChart S q₂ hq₂ w_st) := by
      rw [← hηu_eq]; exact (hbtw u_st hu_Icc).1
    rw [hy₁_0] at hw_t_lt
    exact hno_causal_lt x₀ w_st hx₀_0 hx₀_r hw_t_lt hw_rad hcaus_pu
  obtain ⟨hkc₀_pos, hkc₀_norm⟩ :=
    futureCausal_coord_pos_and_norm S hcomp_x₀ hkc₀_null'.le hkc₀_T'
  obtain ⟨hkc₁_pos, hkc₁_norm⟩ :=
    futureCausal_coord_pos_and_norm S hcomp_y₁ hkc₁_null'.le hkc₁_T'
  have hrad_pair_x₀ : endMetricBilin S x₀ (eRad5 x₀ R) kc₀ ≤ -(4 / 5) * (kc₀ 0) :=
    (futureNull_sphereOrth_radial_bounds S hR_pos hx₀_r hcomp_x₀ hkc₀_null' hkc₀_T'
      horth_x₀).2.1 hrad_x₀_le
  have hrad_pair_y₁ : (4 / 5) * (kc₁ 0) ≤ endMetricBilin S y₁ (eRad5 y₁ R) kc₁ :=
    (futureNull_sphereOrth_radial_bounds S hR_pos hy₁_r hcomp_y₁ hkc₁_null' hkc₁_T'
      horth_y₁).2.2 hrad_y₁_ge
  -- Step 5: 5D Vacuum Second Variation along orthonormal great-circle families
  obtain ⟨u₀, hu₀_tan, hu₀_orth, hu₀_norm⟩ :=
    exists_orthonormal_sphereTan_frame S hR_pos hx₀_r hcomp_x₀
  let e₀ : Fin 3 → TangentSpace 𝓘(ℝ, OrbitSpace.Model5) p :=
    fun i => AtlasChart.field c₁ (coord5ToEuc5 (u₀ i)) p
  have he₀_orth : ∀ i j : Fin 3,
      (gCov S).form p (e₀ i) (e₀ j) = if i = j then 1 else 0 := by
    intro i j
    have hsymm_p : c₁.symm (coord5ToEuc5 x₀) = p := by
      change endSheetChart S q₁ hq₁ (coord5ToEuc5.symm (coord5ToEuc5 x₀)) = p
      rw [coord5ToEuc5.symm_apply_apply]
    have hmc := endSheet_metricInChart_eq S q₁ hq₁ hx₀_end (u₀ i) (u₀ j)
    change (gCov S).form (c₁.symm (coord5ToEuc5 x₀))
      (AtlasChart.field c₁ (coord5ToEuc5 (u₀ i)) (c₁.symm (coord5ToEuc5 x₀)))
      (AtlasChart.field c₁ (coord5ToEuc5 (u₀ j)) (c₁.symm (coord5ToEuc5 x₀))) = _ at hmc
    rw [hsymm_p] at hmc
    exact hmc.trans (hu₀_orth i j)
  have he₀_k : ∀ i : Fin 3,
      (gCov S).form p (e₀ i) (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 0) = 0 := fun i =>
    (hpair_p (u₀ i)).trans (horth_x₀ (u₀ i) (hu₀_tan i))
  have hu₀_pos : ∀ i : Fin 3, 0 < norm2Coord5 (u₀ i) := fun i => by
    have h := (hu₀_norm i).1
    nlinarith [norm2Coord5_nonneg (u₀ i)]
  let γ₀ : Fin 3 → ℝ → UnivCov S :=
    fun i v => endSheetChart S q₁ hq₁ (greatCircle5 x₀ (u₀ i) R v)
  -- Parallel transport `e₀ i` to `q = η 1` and project tangentially along `kc₁` so `u₁ i 0 = 0`
  let P_end : Fin 3 → TangentSpace 𝓘(ℝ, OrbitSpace.Model5) (η 1) := fun i =>
    MGHD.parallelTransport (DCov S) (DCov_smooth S) η isOpen_Ioo ordConnected_Ioo geo.1
      h0_ab (t₁ := 1) (hη0.symm ▸ e₀ i)
  let P_q : Fin 3 → TangentSpace 𝓘(ℝ, OrbitSpace.Model5) q := fun i => hη1 ▸ P_end i
  let w₁ : Fin 3 → Coord5 := fun i =>
    coord5ToEuc5.symm (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) c₂ q (P_q i))
  let c_tan : Fin 3 → ℝ := fun i => -(w₁ i 0) / (kc₁ 0)
  let u₁ : Fin 3 → Coord5 := fun i => w₁ i + (c_tan i) • kc₁
  have hPq_field : ∀ i : Fin 3, P_q i = AtlasChart.field c₂ (coord5ToEuc5 (w₁ i)) q := fun i => by
    apply (AtlasChart.deriv_invertible c₂ hc₂ hq_in).injective
    rw [AtlasChart.push_field c₂ hc₂ (coord5ToEuc5 (w₁ i)) hq_in]
    dsimp [w₁]; rw [coord5ToEuc5.apply_symm_apply]
  have hw₁_orth_k : ∀ i : Fin 3, endMetricBilin S y₁ (w₁ i) kc₁ = 0 := by
    intro i
    rw [← hpair_q (w₁ i), ← hPq_field i]
    have hpt_form : ∀ {z₁ z₂ : UnivCov S} (hz : z₁ = z₂)
        (v₁ : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) z₁)
        (v₂ : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) z₁),
        (gCov S).form z₂ (hz ▸ v₁) v₂ = (gCov S).form z₁ v₁ v₂ := by
      rintro _ _ rfl _ _; rfl
    rw [hpt_form hη1 (P_end i) (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 1)]
    dsimp only [P_end]
    rw [← parallelTransport_geodesic_vel_cov S geo h0_ab h1_ab,
      MGHD.parallelTransport_preserves_metric (G := gCov S) (DCov S) (DCov_smooth S)
        (DCov_compatible S) isOpen_Ioo ordConnected_Ioo geo.1 h0_ab h1_ab]
    rw [hpt_form hη0.symm (e₀ i)]
    exact he₀_k i
  have hw₁_unit : ∀ i : Fin 3, endMetricBilin S y₁ (w₁ i) (w₁ i) = 1 := by
    intro i
    have hsymm_q : c₂.symm (coord5ToEuc5 y₁) = q := by
      change endSheetChart S q₂ hq₂ (coord5ToEuc5.symm (coord5ToEuc5 y₁)) = q
      rw [coord5ToEuc5.symm_apply_apply]
    have hmc := endSheet_metricInChart_eq S q₂ hq₂ hy₁_end (w₁ i) (w₁ i)
    change (gCov S).form (c₂.symm (coord5ToEuc5 y₁))
      (AtlasChart.field c₂ (coord5ToEuc5 (w₁ i)) (c₂.symm (coord5ToEuc5 y₁)))
      (AtlasChart.field c₂ (coord5ToEuc5 (w₁ i)) (c₂.symm (coord5ToEuc5 y₁))) = _ at hmc
    rw [hsymm_q, ← hPq_field i] at hmc
    rw [← hmc]
    have hpt_self : ∀ {z₁ z₂ : UnivCov S} (hz : z₁ = z₂)
        (v : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) z₁),
        (gCov S).form z₂ (hz ▸ v) (hz ▸ v) = (gCov S).form z₁ v v := by
      rintro _ _ rfl _; rfl
    rw [hpt_self hη1 (P_end i)]
    dsimp only [P_end]
    rw [MGHD.parallelTransport_preserves_metric (G := gCov S) (DCov S) (DCov_smooth S)
      (DCov_compatible S) isOpen_Ioo ordConnected_Ioo geo.1 h0_ab h1_ab,
      hpt_self hη0.symm (e₀ i)]
    exact (he₀_orth i i).trans (by simp)
  have hu₁_0 : ∀ i : Fin 3, u₁ i 0 = 0 := fun i => by
    change w₁ i 0 + (-(w₁ i 0) / kc₁ 0) * kc₁ 0 = 0
    field_simp [hkc₁_pos.ne']
    ring
  have hu₁_orth_k : ∀ i : Fin 3, endMetricBilin S y₁ (u₁ i) kc₁ = 0 := fun i => by
    dsimp only [endMetricBilin, u₁]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    change endMetricBilin S y₁ (w₁ i) kc₁ + c_tan i * endMetricBilin S y₁ kc₁ kc₁ = 0
    rw [hw₁_orth_k i, hkc₁_null', mul_zero, add_zero]
  have hrad_ne_y₁ : endMetricBilin S y₁ (eRad5 y₁ R) kc₁ ≠ 0 := by
    linarith [hrad_pair_y₁, hkc₁_pos]
  have hu₁_tan : ∀ i : Fin 3, IsSphereTan5 y₁ (u₁ i) := fun i =>
    isSphereTan5_of_zero_time_and_orth_null S hR_pos hy₁_r hrad_ne_y₁ horth_y₁
      (hu₁_0 i) (hu₁_orth_k i)
  have hu₁_unit : ∀ i : Fin 3, endMetricBilin S y₁ (u₁ i) (u₁ i) = 1 := fun i => by
    have hk_w : endMetricBilin S y₁ kc₁ (w₁ i) = 0 := by
      rw [endMetricBilin_symm, hw₁_orth_k i]
    dsimp only [endMetricBilin, u₁]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    change (endMetricBilin S y₁ (w₁ i) (w₁ i) + c_tan i * endMetricBilin S y₁ kc₁ (w₁ i)) +
      c_tan i * (endMetricBilin S y₁ (w₁ i) kc₁ + c_tan i * endMetricBilin S y₁ kc₁ kc₁) = 1
    rw [hw₁_unit i, hk_w, hw₁_orth_k i, hkc₁_null']
    ring
  have hu₁_norm : ∀ i : Fin 3,
      9 / 10 ≤ (norm2Coord5 (u₁ i)) ^ 2 ∧ (norm2Coord5 (u₁ i)) ^ 2 ≤ 11 / 10 := by
    intro i
    have hap := abs_sub_le_iff.mp (endMetricBilin_approx S hcomp_y₁ (u₁ i) (u₁ i))
    rw [hu₁_unit i, minkBilin5_self_of_zero (hu₁_0 i)] at hap
    exact ⟨by nlinarith [hap.2], by nlinarith [hap.1]⟩
  have hu₁_pos : ∀ i : Fin 3, 0 < norm2Coord5 (u₁ i) := fun i => by
    have h := (hu₁_norm i).1
    nlinarith [norm2Coord5_nonneg (u₁ i)]
  let γ₁ : Fin 3 → ℝ → UnivCov S :=
    fun i v => endSheetChart S q₂ hq₂ (greatCircle5 y₁ (u₁ i) R v)
  -- Verify smoothness, endpoint values, velocities, and negative trace
  have hγ₀_props : ∀ i : Fin 3,
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, OrbitSpace.Model5) ∞ (γ₀ i) (Ioo (-1) 1) ∧
      γ₀ i 0 = p ∧
      (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) (γ₀ i) 0 : OrbitSpace.Model5) =
        (e₀ i : OrbitSpace.Model5) ∧
      0 < (gCov S).form p
        (Jacobi.alongRate (DCov S) (γ₀ i) (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) (γ₀ i)) 0)
        (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 0) := by
    intro i
    obtain ⟨hsm, h0, hvel, hacc⟩ :=
      endSheet_greatCircle_jet_and_acc_bound S q₁ hq₁ hR_end hx₀_r (hu₀_tan i) (hu₀_pos i)
        hderiv_x₀
    refine ⟨hsm.contMDiffOn, h0, congrArg (fun v : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) p =>
      (v : OrbitSpace.Model5)) hvel, ?_⟩
    have hkc_match : coord5ToEuc5.symm
        (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) c₁ p
          (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 0)) = kc₀ := by
      have hpt : ∀ {z₁ z₂ : UnivCov S} (hz : z₁ = z₂)
          (v : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) z₁),
          mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) c₁ z₂ v =
            mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) c₁ z₁ v := by
        rintro _ _ rfl _; rfl
      rw [hpt hη0]
    have hbd := (abs_sub_le_iff.mp
      (hacc (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 0))).2
    rw [hkc_match] at hbd
    have hmain_lb : (18 / 25) * (kc₀ 0 / R) ≤
        -((norm2Coord5 (u₀ i)) ^ 2 / R) * endMetricBilin S x₀ (eRad5 x₀ R) kc₀ := by
      have h1 : (4 / 5) * (kc₀ 0) ≤ -endMetricBilin S x₀ (eRad5 x₀ R) kc₀ := by
        linarith [hrad_pair_x₀]
      have h2 : (9 / 10) / R ≤ (norm2Coord5 (u₀ i)) ^ 2 / R :=
        div_le_div_of_nonneg_right (hu₀_norm i).1 hR_pos.le
      calc (18 / 25) * (kc₀ 0 / R)
          = ((9 / 10) / R) * ((4 / 5) * kc₀ 0) := by ring
        _ ≤ ((norm2Coord5 (u₀ i)) ^ 2 / R) * (-endMetricBilin S x₀ (eRad5 x₀ R) kc₀) :=
            mul_le_mul h2 h1 (by positivity) (div_nonneg (sq_nonneg _) hR_pos.le)
        _ = -((norm2Coord5 (u₀ i)) ^ 2 / R) * endMetricBilin S x₀ (eRad5 x₀ R) kc₀ := by ring
    have herr_ub : ((3 / 20000) / R) * (norm2Coord5 (u₀ i)) ^ 2 * norm2Coord5 kc₀ ≤
        (99 / 400000) * (kc₀ 0 / R) := by
      have h1 : ((3 / 20000) / R) * (norm2Coord5 (u₀ i)) ^ 2 ≤
          ((3 / 20000) / R) * (11 / 10) :=
        mul_le_mul_of_nonneg_left (hu₀_norm i).2 (div_nonneg (by norm_num) hR_pos.le)
      calc ((3 / 20000) / R) * (norm2Coord5 (u₀ i)) ^ 2 * norm2Coord5 kc₀
          ≤ (((3 / 20000) / R) * (11 / 10)) * ((3 / 2) * kc₀ 0) :=
            mul_le_mul h1 hkc₀_norm (norm2Coord5_nonneg kc₀)
              (mul_nonneg (div_nonneg (by norm_num) hR_pos.le) (by norm_num))
        _ = (99 / 400000) * (kc₀ 0 / R) := by ring
    have hpos_ratio : 0 < kc₀ 0 / R := div_pos hkc₀_pos hR_pos
    linarith
  have hγ₁_props : ∀ i : Fin 3,
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, OrbitSpace.Model5) ∞ (γ₁ i) (Ioo (-1) 1) ∧
      γ₁ i 0 = q ∧
      (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) (γ₁ i) 0 : OrbitSpace.Model5) =
        (P_end i : OrbitSpace.Model5) +
          c_tan i • (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 1 : OrbitSpace.Model5) ∧
      (gCov S).form q
        (Jacobi.alongRate (DCov S) (γ₁ i) (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) (γ₁ i)) 0)
        (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 1) < 0 := by
    intro i
    obtain ⟨hsm, h0, hvel, hacc⟩ :=
      endSheet_greatCircle_jet_and_acc_bound S q₂ hq₂ hR_end hy₁_r (hu₁_tan i) (hu₁_pos i)
        hderiv_y₁
    have hvel_eq : (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) (γ₁ i) 0 : OrbitSpace.Model5) =
        (P_end i : OrbitSpace.Model5) +
          c_tan i • (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 1 : OrbitSpace.Model5) := by
      have hm := congrArg (fun v : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) q =>
        (v : OrbitSpace.Model5)) hvel
      have hfield_add : AtlasChart.field c₂ (coord5ToEuc5 (u₁ i)) q =
          AtlasChart.field c₂ (coord5ToEuc5 (w₁ i)) q +
            c_tan i • AtlasChart.field c₂ (coord5ToEuc5 kc₁) q := by
        apply (AtlasChart.deriv_invertible c₂ hc₂ hq_in).injective
        have h1 := AtlasChart.push_field c₂ hc₂ (coord5ToEuc5 (u₁ i)) hq_in
        have h2 := AtlasChart.push_field c₂ hc₂ (coord5ToEuc5 (w₁ i)) hq_in
        have h3 := AtlasChart.push_field c₂ hc₂ (coord5ToEuc5 kc₁) hq_in
        have hrhs : mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) c₂ q
            (AtlasChart.field c₂ (coord5ToEuc5 (w₁ i)) q +
              c_tan i • AtlasChart.field c₂ (coord5ToEuc5 kc₁) q) =
            coord5ToEuc5 (w₁ i) + c_tan i • coord5ToEuc5 kc₁ := by
          rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, h2, h3]
        have hlhs : coord5ToEuc5 (u₁ i) = coord5ToEuc5 (w₁ i) + c_tan i • coord5ToEuc5 kc₁ := by
          dsimp [u₁]; rw [map_add, map_smul]
        exact (h1.trans hlhs).trans hrhs.symm
      have hk1_field : (AtlasChart.field c₂ (coord5ToEuc5 kc₁) q : OrbitSpace.Model5) =
          (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 1 : OrbitSpace.Model5) := by
        have h1 : curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 1 =
            AtlasChart.field c₂ (coord5ToEuc5 kc₁) (η 1) := by
          apply (AtlasChart.deriv_invertible c₂ hc₂ hη1_in).injective
          rw [AtlasChart.push_field c₂ hc₂ (coord5ToEuc5 kc₁) hη1_in]
          dsimp [kc₁]; rw [coord5ToEuc5.apply_symm_apply]
        have hpt : ∀ {z₁ z₂ : UnivCov S} (hz : z₁ = z₂),
            (AtlasChart.field c₂ (coord5ToEuc5 kc₁) z₁ : OrbitSpace.Model5) =
              (AtlasChart.field c₂ (coord5ToEuc5 kc₁) z₂ : OrbitSpace.Model5) := by
          rintro _ _ rfl; rfl
        have hm1 : (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 1 : OrbitSpace.Model5) =
            (AtlasChart.field c₂ (coord5ToEuc5 kc₁) (η 1) : OrbitSpace.Model5) :=
          congrArg (fun v : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) (η 1) =>
            (v : OrbitSpace.Model5)) h1
        exact (hm1.trans (hpt (z₁ := η 1) (z₂ := q) hη1)).symm
      have hP_m : (P_q i : OrbitSpace.Model5) = (P_end i : OrbitSpace.Model5) := by
        have hcast : ∀ {z₁ z₂ : UnivCov S} (hz : z₁ = z₂)
            (v : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) z₁),
            ((hz ▸ v : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) z₂) : OrbitSpace.Model5) =
              (v : OrbitSpace.Model5) := by
          rintro _ _ rfl _; rfl
        exact hcast hη1 (P_end i)
      rw [hfield_add, ← hPq_field i] at hm
      exact hm.trans (by
        change (P_q i : OrbitSpace.Model5) +
          c_tan i • (AtlasChart.field c₂ (coord5ToEuc5 kc₁) q : OrbitSpace.Model5) = _
        rw [hP_m, hk1_field])
    refine ⟨hsm.contMDiffOn, h0, hvel_eq, ?_⟩
    have hkc_match : coord5ToEuc5.symm
        (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) c₂ q
          (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 1)) = kc₁ := by
      have hpt : ∀ {z₁ z₂ : UnivCov S} (hz : z₁ = z₂)
          (v : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) z₁),
          mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) c₂ z₂ v =
            mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) c₂ z₁ v := by
        rintro _ _ rfl _; rfl
      rw [hpt hη1]
    have hbd := (abs_sub_le_iff.mp
      (hacc (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 1))).1
    rw [hkc_match] at hbd
    have hmain_ub : -((norm2Coord5 (u₁ i)) ^ 2 / R) * endMetricBilin S y₁ (eRad5 y₁ R) kc₁ ≤
        -(18 / 25) * (kc₁ 0 / R) := by
      have h2 : (9 / 10) / R ≤ (norm2Coord5 (u₁ i)) ^ 2 / R :=
        div_le_div_of_nonneg_right (hu₁_norm i).1 hR_pos.le
      have hprod : (18 / 25) * (kc₁ 0 / R) ≤
          ((norm2Coord5 (u₁ i)) ^ 2 / R) * endMetricBilin S y₁ (eRad5 y₁ R) kc₁ := by
        calc (18 / 25) * (kc₁ 0 / R)
            = ((9 / 10) / R) * ((4 / 5) * kc₁ 0) := by ring
          _ ≤ ((norm2Coord5 (u₁ i)) ^ 2 / R) * endMetricBilin S y₁ (eRad5 y₁ R) kc₁ :=
              mul_le_mul h2 hrad_pair_y₁ (by positivity) (div_nonneg (sq_nonneg _) hR_pos.le)
      linarith
    have herr_ub : ((3 / 20000) / R) * (norm2Coord5 (u₁ i)) ^ 2 * norm2Coord5 kc₁ ≤
        (99 / 400000) * (kc₁ 0 / R) := by
      have h1 : ((3 / 20000) / R) * (norm2Coord5 (u₁ i)) ^ 2 ≤
          ((3 / 20000) / R) * (11 / 10) :=
        mul_le_mul_of_nonneg_left (hu₁_norm i).2 (div_nonneg (by norm_num) hR_pos.le)
      calc ((3 / 20000) / R) * (norm2Coord5 (u₁ i)) ^ 2 * norm2Coord5 kc₁
          ≤ (((3 / 20000) / R) * (11 / 10)) * ((3 / 2) * kc₁ 0) :=
            mul_le_mul h1 hkc₁_norm (norm2Coord5_nonneg kc₁)
              (mul_nonneg (div_nonneg (by norm_num) hR_pos.le) (by norm_num))
        _ = (99 / 400000) * (kc₁ 0 / R) := by ring
    have hpos_ratio : 0 < kc₁ 0 / R := div_pos hkc₁_pos hR_pos
    linarith
  have htrace_neg : ∑ i : Fin 3,
      ((gCov S).form q
        (Jacobi.alongRate (DCov S) (γ₁ i) (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) (γ₁ i)) 0)
        (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 1) -
       (gCov S).form p
        (Jacobi.alongRate (DCov S) (γ₀ i) (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) (γ₀ i)) 0)
        (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η 0)) < 0 := by
    rw [Fin.sum_univ_three]
    linarith [(hγ₀_props 0).2.2.2, (hγ₀_props 1).2.2.2, (hγ₀_props 2).2.2.2,
      (hγ₁_props 0).2.2.2, (hγ₁_props 1).2.2.2, (hγ₁_props 2).2.2.2]
  have hdim : Module.finrank ℝ OrbitSpace.Model5 = 5 := by simp [OrbitSpace.Model5]
  have hRic : ∀ u ∈ Icc (0 : ℝ) 1,
      0 ≤ CurvatureOperator.ricciTensor (DCov S) (DCov_smooth S) (DCov_torsion S) (η u)
        (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η u)
        (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) η u) := fun u _ => by
    rw [DCov_ricci_zero S]
  obtain ⟨i, v, hv_Ioo, hchr_var⟩ :=
    null_geodesic_vacuum_second_variation hdim (DCov S) (DCov_compatible S) (DCov_torsion S)
      (DCov_smooth S) ha hb geo hη0 hη1 hnull hfut hRic e₀ he₀_orth he₀_k c_tan zero_lt_one
      (fun i => (hγ₀_props i).1) (fun i => (hγ₀_props i).2.1) (fun i => (hγ₀_props i).2.2.1)
      (fun i => (hγ₁_props i).1) (fun i => (hγ₁_props i).2.1) (fun i => (hγ₁_props i).2.2.1)
      htrace_neg
  exact hno_chr_le
    (greatCircle5 x₀ (u₀ i) R v)
    (greatCircle5 y₁ (u₁ i) R v)
    ((greatCircle5_time x₀ (u₀ i) R v).trans hx₀_0)
    (greatCircle5_spatialRadius hR_pos hx₀_r (hu₀_tan i) (hu₀_pos i) v)
    ((greatCircle5_time y₁ (u₁ i) R v).trans hy₁_0).le
    (greatCircle5_spatialRadius hR_pos hy₁_r (hu₁_tan i) (hu₁_pos i) v)
    hchr_var

/-! ## Section 5: Connectedness Partition of `UnivCov S` & Theorem A (`exterior_simplyConnected`) -/

/-- Open chronological diamond `I⁺(endSheet S q) ∩ I⁻(endSheet S q)` generated by an asymptotic
end sheet `endSheet S q` in `UnivCov S`. -/
def endSheetDiamond (S : SmoothVacuumBlackHoleExterior) (q : UnivCov S) : Set (UnivCov S) :=
  {w : UnivCov S |
    (∃ u ∈ endSheet S q, (timeOrientCov S).Chronological u w) ∧
    (∃ v ∈ endSheet S q, (timeOrientCov S).Chronological w v)}

theorem isOpen_endSheetDiamond (S : SmoothVacuumBlackHoleExterior) (q : UnivCov S) :
    IsOpen (endSheetDiamond S q) := by
  have h1 : IsOpen {w : UnivCov S | ∃ u ∈ endSheet S q, (timeOrientCov S).Chronological u w} := by
    have heq : {w : UnivCov S | ∃ u ∈ endSheet S q, (timeOrientCov S).Chronological u w} =
        ⋃ u ∈ endSheet S q, {w : UnivCov S | (timeOrientCov S).Chronological u w} := by
      ext w; simp
    rw [heq]
    exact isOpen_biUnion fun u _ =>
      (timeOrientCov S).isOpen_chronological.preimage (continuous_const.prodMk continuous_id)
  have h2 : IsOpen {w : UnivCov S | ∃ v ∈ endSheet S q, (timeOrientCov S).Chronological w v} := by
    have heq : {w : UnivCov S | ∃ v ∈ endSheet S q, (timeOrientCov S).Chronological w v} =
        ⋃ v ∈ endSheet S q, {w : UnivCov S | (timeOrientCov S).Chronological w v} := by
      ext w; simp
    rw [heq]
    exact isOpen_biUnion fun v _ =>
      (timeOrientCov S).isOpen_chronological.preimage (continuous_id.prodMk continuous_const)
  exact h1.inter h2

theorem mem_endSheetDiamond_self (S : SmoothVacuumBlackHoleExterior)
    {q : UnivCov S} (hq : covProj S q ∈ extEndSet S) :
    q ∈ endSheetDiamond S q := by
  obtain ⟨h_eq, hx_end⟩ := endSheetChart_right_inv S q hq (mem_endSheet_self S hq)
  let x := S.endChartInv (covProjM S q)
  change x ∈ endDomain S.R_end at hx_end
  change endSheetChart S q hq x = q at h_eq
  have hxm_end : timeShift5 (-1) x ∈ endDomain S.R_end := by
    change S.R_end < spatialRadius _; rw [spatialRadius_timeShift5]; exact hx_end
  have hxp_end : timeShift5 1 x ∈ endDomain S.R_end := by
    change S.R_end < spatialRadius _; rw [spatialRadius_timeShift5]; exact hx_end
  have hts_back : timeShift5 1 (timeShift5 (-1) x) = x := by ext i; simp [timeShift5]
  refine ⟨⟨endSheetChart S q hq (timeShift5 (-1) x),
    endSheetChart_mem S q hq hxm_end, ?_⟩,
    ⟨endSheetChart S q hq (timeShift5 1 x),
    endSheetChart_mem S q hq hxp_end, ?_⟩⟩
  · have h1 := endSheetChart_timeShift_chronological S q hq hxm_end zero_lt_one
    rwa [hts_back, h_eq] at h1
  · have h2 := endSheetChart_timeShift_chronological S q hq hx_end zero_lt_one
    rwa [h_eq] at h2

/-- `UnivCov S` has only a single asymptotic end sheet `endSheet S (covBase S)`. -/
theorem univCov_single_endSheet (S : SmoothVacuumBlackHoleExterior)
    {q : UnivCov S} (hq : covProj S q ∈ extEndSet S) :
    endSheet S q = endSheet S (covBase S) := by
  have hb₀ : covProj S (covBase S) ∈ extEndSet S := baseExtPt_mem_extEndSet S
  let D₀ : Set (UnivCov S) := endSheetDiamond S (covBase S)
  let D_other : Set (UnivCov S) :=
    ⋃ (r : {r : UnivCov S // covProj S r ∈ extEndSet S ∧ endSheet S r ≠ endSheet S (covBase S)}),
      endSheetDiamond S r.1
  have hD₀_open : IsOpen D₀ := isOpen_endSheetDiamond S (covBase S)
  have hD_other_open : IsOpen D_other := isOpen_iUnion fun r => isOpen_endSheetDiamond S r.1
  have hdisj : Disjoint D₀ D_other := by
    rw [Set.disjoint_left]
    intro w hw₀ hw_oth
    obtain ⟨r, hr_w⟩ := mem_iUnion.mp hw_oth
    rcases hw₀ with ⟨⟨u₀, hu₀, hu₀_w⟩, -⟩
    rcases hr_w with ⟨-, ⟨v₁, hv₁, hw_v₁⟩⟩
    exact no_causal_between_distinct_endSheets S hb₀ r.2.1 (Ne.symm r.2.2) hu₀ hv₁
      (hu₀_w.trans hw_v₁).causal
  have hcov : D₀ ∪ D_other = univ := by
    ext w
    refine ⟨fun _ => mem_univ w, fun _ => ?_⟩
    obtain ⟨q₁, q₂, hq₁, hq₂, hchr₁, hchr₂⟩ := exists_endSheets_chronological_around S w
    have hq₁_eq_q₂ : endSheet S q₁ = endSheet S q₂ := by
      by_contra hne
      exact no_causal_between_distinct_endSheets S hq₁ hq₂ hne
        (mem_endSheet_self S hq₁) (mem_endSheet_self S hq₂) (hchr₁.trans hchr₂).causal
    have hw_D₁ : w ∈ endSheetDiamond S q₁ :=
      ⟨⟨q₁, mem_endSheet_self S hq₁, hchr₁⟩,
       ⟨q₂, hq₁_eq_q₂.symm ▸ mem_endSheet_self S hq₂, hchr₂⟩⟩
    by_cases h_base : endSheet S q₁ = endSheet S (covBase S)
    · left
      dsimp only [D₀, endSheetDiamond] at hw_D₁ ⊢
      rwa [← h_base]
    · right
      exact mem_iUnion.mpr ⟨⟨q₁, hq₁, h_base⟩, hw_D₁⟩
  have hD₀_closed : IsClosed D₀ := by
    have hcompl : D₀ᶜ = D_other := by
      ext w
      constructor
      · intro hnw
        have : w ∈ D₀ ∪ D_other := hcov.symm ▸ mem_univ w
        exact this.resolve_left hnw
      · intro hw_oth hw₀
        exact Set.disjoint_left.mp hdisj hw₀ hw_oth
    rw [← isOpen_compl_iff, hcompl]
    exact hD_other_open
  have hD₀_ne : D₀.Nonempty := ⟨covBase S, mem_endSheetDiamond_self S hb₀⟩
  have hD₀_univ : D₀ = univ := IsClopen.eq_univ ⟨hD₀_closed, hD₀_open⟩ hD₀_ne
  by_contra hne
  have hq_oth : q ∈ D_other :=
    mem_iUnion.mpr ⟨⟨q, hq, hne⟩, mem_endSheetDiamond_self S hq⟩
  have hq_D₀ : q ∈ D₀ := hD₀_univ.symm ▸ mem_univ q
  exact Set.disjoint_left.mp hdisj hq_D₀ hq_oth

/-- **Theorem A (Unconditional Simple Connectedness of the Domain of Outer Communications)**:
For every `SmoothVacuumBlackHoleExterior` (`κ ≥ 0`), `S.exterior` is simply connected. -/
theorem _root_.TruthMines.Results.VacuumBlackLensNonexistence.SmoothVacuumBlackHoleExterior.exterior_simplyConnected
    (S : SmoothVacuumBlackHoleExterior) :
    SimplyConnectedSpace S.exterior := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun x γ => ?_⟩
  obtain ⟨Γ⟩ := PathConnectedSpace.joined (baseExtPt S) x
  let loop₀ : Path (baseExtPt S) (baseExtPt S) := Γ.trans (γ.trans Γ.symm)
  let q : UnivCov S := SubgroupCover.mk (baseExtPt S) (Path.Homotopic.Quotient.mk loop₀)
  have hq_proj : covProj S q = baseExtPt S := rfl
  have hb₀ : baseExtPt S ∈ extEndSet S := baseExtPt_mem_extEndSet S
  have hq_end : covProj S q ∈ extEndSet S := hq_proj ▸ hb₀
  have hq_in_base : q ∈ endSheet S (covBase S) := by
    rw [← univCov_single_endSheet S hq_end]
    exact mem_endSheet_self S hq_end
  have hq_eq_base : q = covBase S :=
    SubgroupCover.eq_of_mem_basicOpen_of_proj_eq (isElementaryOpen_extEndSet S)
      hq_in_base (mem_endSheet_self S hb₀) hq_proj
  have hmem_bot : FundamentalGroup.fromPath
      ((Path.Homotopic.Quotient.mk loop₀).trans
        (Path.Homotopic.Quotient.refl (baseExtPt S)).symm) ∈
      (⊥ : Subgroup (FundamentalGroup S.exterior (baseExtPt S))) :=
    SubgroupCover.mk_eq_mk_same_iff.mp hq_eq_base
  rw [Subgroup.mem_bot] at hmem_bot
  have hrefl_symm : (Path.Homotopic.Quotient.refl (baseExtPt S)).symm =
      Path.Homotopic.Quotient.refl (baseExtPt S) := by
    rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm]
  have hloop₀_q : Path.Homotopic.Quotient.mk loop₀ =
      Path.Homotopic.Quotient.refl (baseExtPt S) := by
    have h1 := congrArg CategoryTheory.End.asHom hmem_bot
    change (Path.Homotopic.Quotient.mk loop₀).trans
      (Path.Homotopic.Quotient.refl (baseExtPt S)).symm =
      Path.Homotopic.Quotient.refl (baseExtPt S) at h1
    rwa [hrefl_symm, Path.Homotopic.Quotient.trans_refl] at h1
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm] at hloop₀_q
  have h1 := congrArg (fun p => (Path.Homotopic.Quotient.mk Γ).symm.trans
    (p.trans (Path.Homotopic.Quotient.mk Γ))) hloop₀_q
  rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.symm_trans] at h1
  have hfin : Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.refl x := by
    calc Path.Homotopic.Quotient.mk γ
        = (Path.Homotopic.Quotient.refl x).trans
            ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.refl x)) := by
            rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
      _ = ((Path.Homotopic.Quotient.mk Γ).symm.trans (Path.Homotopic.Quotient.mk Γ)).trans
            ((Path.Homotopic.Quotient.mk γ).trans
              ((Path.Homotopic.Quotient.mk Γ).symm.trans (Path.Homotopic.Quotient.mk Γ))) := by
            rw [Path.Homotopic.Quotient.symm_trans]
      _ = (Path.Homotopic.Quotient.mk Γ).symm.trans
            (((Path.Homotopic.Quotient.mk Γ).trans
              ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk Γ).symm)).trans
              (Path.Homotopic.Quotient.mk Γ)) := by
            simp only [Path.Homotopic.Quotient.trans_assoc]
      _ = Path.Homotopic.Quotient.refl x := h1
  rw [← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq] at hfin
  exact hfin

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
