module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.ExteriorBasicsPre
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.UniversalCoverGH
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.NullSecondVariation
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
   `null_geodesic_vacuum_second_variation` along great-circle families on `S_R(0)` and `S_R(t_*)`.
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
    change S.endChartInv (covProjM S w) ∈ endDomain S.R_end
    rw [coord5ToEuc5.symm_apply_apply]
    exact (endSheetChart_right_inv S q hq hw).2
  map_target' y hy := endSheetChart_mem S q hq hy
  left_inv' w hw := by
    dsimp only
    rw [coord5ToEuc5.symm_apply_apply]
    exact (endSheetChart_right_inv S q hq hw).1
  right_inv' y hy := by
    dsimp only
    rw [endSheetChart_left_inv S q hq hy, coord5ToEuc5.apply_symm_apply]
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

theorem endSheetOpenPartialHomeo_mem_maximalAtlas (S : SmoothVacuumBlackHoleExterior)
    (q : UnivCov S) (hq : covProj S q ∈ extEndSet S) :
    endSheetOpenPartialHomeo S q hq ∈
      IsManifold.maximalAtlas 𝓘(ℝ, OrbitSpace.Model5) ∞ (UnivCov S) := by
  let c := endSheetOpenPartialHomeo S q hq
  have hto : ContMDiffOn 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) ∞ c c.source := by
    have h1 : ContMDiffOn 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) ∞
        (fun w => S.endChartInv (covProjM S w)) (endSheet S q) :=
      S.endChartInv_smooth.comp (covProjM_contMDiff S).contMDiffOn
        (fun w hw => SubgroupCover.proj_mem_of_mem_basicOpen hw)
    exact coord5ToEuc5.contDiff.contMDiff.comp_contMDiffOn h1
  have hinv : ContMDiffOn 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) ∞ c.symm c.target :=
    (endSheetChart_contMDiffOn S q hq).comp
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
  simp only [minkowski5, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Standard Euclidean `L²` norm on `Coord5 = ℝ⁵`. -/
def norm2Coord5 (u : Coord5) : ℝ :=
  Real.sqrt (∑ i : Fin 5, (u i) ^ 2)

theorem norm2Coord5_nonneg (u : Coord5) : 0 ≤ norm2Coord5 u :=
  Real.sqrt_nonneg _

theorem norm2Coord5_sq (u : Coord5) : (norm2Coord5 u) ^ 2 = ∑ i : Fin 5, (u i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)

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

theorem mfderiv_covProjM_endSheetField (S : SmoothVacuumBlackHoleExterior)
    (q : UnivCov S) (hq : covProj S q ∈ extEndSet S)
    {x : Coord5} (hx : x ∈ endDomain S.R_end) (u : Coord5) :
    let c := endSheetOpenPartialHomeo S q hq
    let p := endSheetChart S q hq x
    mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) p
      (AtlasChart.field c (coord5ToEuc5 u) p) =
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x u := by
  intro c p
  have hc := endSheetOpenPartialHomeo_mem_maximalAtlas S q hq
  have hp_src : p ∈ c.source := endSheetChart_mem S q hq hx
  have hcp : c p = coord5ToEuc5 x := by
    change coord5ToEuc5 (S.endChartInv (covProjM S (endSheetChart S q hq x))) = coord5ToEuc5 x
    rw [endSheetChart_left_inv S q hq hx]
  have hev : ((S.endChart ∘ coord5ToEuc5.symm) ∘ c) =ᶠ[𝓝 p] covProjM S := by
    filter_upwards [c.open_source.mem_nhds hp_src] with w hw
    dsimp only [Function.comp_apply, c, endSheetOpenPartialHomeo]
    rw [coord5ToEuc5.symm_apply_apply]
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
  have hcomp := hev.mfderiv_eq (I := 𝓘(ℝ, OrbitSpace.Model5)) (I' := 𝓘(ℝ, Coord5))
  have h1 := congrArg (fun L => L (AtlasChart.field c (coord5ToEuc5 u) p)) hcomp.symm
  rw [mfderiv_comp p hmd_inv hmd_c] at h1
  simp only [ContinuousLinearMap.comp_apply, AtlasChart.push_field c hc (coord5ToEuc5 u) hp_src] at h1
  have h2 := mfderiv_comp_apply (coord5ToEuc5 x)
    ((S.endChart_smooth.contMDiffAt ((isOpen_endDomain S.R_end).mem_nhds hx)).mdifferentiableAt
      (by simp))
    (coord5ToEuc5.symm.contDiff.contMDiff.mdifferentiable (by simp) _) (coord5ToEuc5 u)
  have hpt : ∀ {y₁ y₂ : OrbitSpace.Model5} (hy : y₁ = y₂),
      mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (S.endChart ∘ coord5ToEuc5.symm) y₁
        (coord5ToEuc5 u) =
      mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (S.endChart ∘ coord5ToEuc5.symm) y₂
        (coord5ToEuc5 u) := by
    rintro _ _ rfl; rfl
  have hsymm_d : mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) coord5ToEuc5.symm (coord5ToEuc5 x)
      (coord5ToEuc5 u) = u := by
    rw [mfderiv_eq_fderiv, coord5ToEuc5.symm.toContinuousLinearMap.fderiv]
    exact coord5ToEuc5.symm_apply_apply u
  rw [h1, hpt hcp, h2, hsymm_d]

theorem endSheet_metricInChart_eq (S : SmoothVacuumBlackHoleExterior)
    (q : UnivCov S) (hq : covProj S q ∈ extEndSet S)
    {x : Coord5} (hx : x ∈ endDomain S.R_end) (u v : Coord5) :
    AtlasChart.metricInChart (gCov S).toPseudoRiemannianMetric (endSheetOpenPartialHomeo S q hq)
      (coord5ToEuc5 x) (coord5ToEuc5 u) (coord5ToEuc5 v) =
    endMetricBilin S x u v := by
  let c := endSheetOpenPartialHomeo S q hq
  let p := endSheetChart S q hq x
  have hy_tgt : coord5ToEuc5 x ∈ c.target := by
    change coord5ToEuc5.symm (coord5ToEuc5 x) ∈ endDomain S.R_end
    rw [coord5ToEuc5.symm_apply_apply]; exact hx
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
    simp only [Nat.cast_one, iteratedFDeriv_one_eq_fderiv_comp, LinearIsometryEquiv.norm_comp] at h
    have hf : fderiv ℝ (fun z => endMetricComp S z i j - minkowski5 i j) x =
        fderiv ℝ (fun z => endMetricComp S z i j) x := fderiv_sub_const (minkowski5 i j)
    rwa [hf] at h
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
  rw [endMetricBilin_expand, minkBilin5_expand, ← Finset.sum_sub_distrib]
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
        simp_rw [Finset.mul_sum]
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
  rw [S.T_gen (S.endChart x)]
  have hev : (fun s : ℝ => S.stationFlow s (S.endChart x)) =ᶠ[𝓝 (0 : ℝ)]
      (S.endChart ∘ fun s : ℝ => timeShift5 s x) :=
    Filter.Eventually.of_forall fun s => (S.endChart_station s x hx).symm
  have hmf := hev.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5))
  rw [congrArg (fun L => L (1 : ℝ)) hmf]
  have hshift_hd : HasDerivAt (fun s : ℝ => timeShift5 s x) (Pi.single 0 1) 0 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;>
      simpa [timeShift5, Pi.single_apply] using
        (hasDerivAt_const (0 : ℝ) (x _)).add
          ((hasDerivAt_id' (0 : ℝ)).mul_const _)
  have hx0 : timeShift5 0 x = x := by ext i; simp [timeShift5]
  have hend_md : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (timeShift5 0 x) := by
    rw [hx0]
    exact (S.endChart_smooth.contMDiffAt ((isOpen_endDomain S.R_end).mem_nhds hx)).mdifferentiableAt
      (by simp)
  rw [mfderiv_comp_apply (0 : ℝ) hend_md hshift_hd.differentiableAt.mdifferentiableAt (1 : ℝ)]
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s : ℝ => timeShift5 s x) 0 (1 : ℝ) =
      Pi.single 0 1 := by
    rw [mfderiv_eq_fderiv, hshift_hd.hasFDerivAt.fderiv]
    simp
  have hpt : ∀ {y₁ y₂ : Coord5} (hy : y₁ = y₂),
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y₁ (Pi.single 0 1) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y₂ (Pi.single 0 1) := by
    rintro _ _ rfl; rfl
  rw [h1, hpt hx0]

theorem endChart_Φ₁_eq (S : SmoothVacuumBlackHoleExterior) {x : Coord5}
    (hx : x ∈ endDomain S.R_end) :
    S.Φ₁ (S.endChart x) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x ![0, -x 2, x 1, 0, 0] := by
  rw [S.Φ₁_gen (S.endChart x)]
  have hev : (fun θ : ℝ => S.axialFlow θ 0 (S.endChart x)) =ᶠ[𝓝 (0 : ℝ)]
      (S.endChart ∘ fun θ : ℝ => axialRot5 θ 0 x) :=
    Filter.Eventually.of_forall fun θ => (S.endChart_axial θ 0 x hx).symm
  have hmf := hev.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5))
  rw [congrArg (fun L => L (1 : ℝ)) hmf]
  have hrot_hd : HasDerivAt (fun θ : ℝ => axialRot5 θ 0 x) ![0, -x 2, x 1, 0, 0] 0 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [axialRot5] using hasDerivAt_const (0 : ℝ) (x 0)
    · convert ((Real.hasDerivAt_cos 0).mul_const (x 1)).sub
        ((Real.hasDerivAt_sin 0).mul_const (x 2)) using 1
      simp [Real.sin_zero]; ring
    · convert ((Real.hasDerivAt_sin 0).mul_const (x 1)).add
        ((Real.hasDerivAt_cos 0).mul_const (x 2)) using 1
      simp [Real.cos_zero]; ring
    · simpa [axialRot5, Real.cos_zero, Real.sin_zero] using hasDerivAt_const (0 : ℝ) (x 3)
    · simpa [axialRot5, Real.cos_zero, Real.sin_zero] using hasDerivAt_const (0 : ℝ) (x 4)
  have hx0 : axialRot5 0 0 x = x := by
    ext i; fin_cases i <;> simp [axialRot5, Real.cos_zero, Real.sin_zero]
  have hend_md : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (axialRot5 0 0 x) := by
    rw [hx0]
    exact (S.endChart_smooth.contMDiffAt ((isOpen_endDomain S.R_end).mem_nhds hx)).mdifferentiableAt
      (by simp)
  rw [mfderiv_comp_apply (0 : ℝ) hend_md hrot_hd.differentiableAt.mdifferentiableAt (1 : ℝ)]
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => axialRot5 θ 0 x) 0 (1 : ℝ) =
      ![0, -x 2, x 1, 0, 0] := by
    rw [mfderiv_eq_fderiv, hrot_hd.hasFDerivAt.fderiv]
    simp
  have hpt : ∀ {y₁ y₂ : Coord5} (hy : y₁ = y₂),
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y₁ ![0, -x 2, x 1, 0, 0] =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y₂ ![0, -x 2, x 1, 0, 0] := by
    rintro _ _ rfl; rfl
  rw [h1, hpt hx0]

theorem endChart_Φ₂_eq (S : SmoothVacuumBlackHoleExterior) {x : Coord5}
    (hx : x ∈ endDomain S.R_end) :
    S.Φ₂ (S.endChart x) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x ![0, 0, 0, -x 4, x 3] := by
  rw [S.Φ₂_gen (S.endChart x)]
  have hev : (fun θ : ℝ => S.axialFlow 0 θ (S.endChart x)) =ᶠ[𝓝 (0 : ℝ)]
      (S.endChart ∘ fun θ : ℝ => axialRot5 0 θ x) :=
    Filter.Eventually.of_forall fun θ => (S.endChart_axial 0 θ x hx).symm
  have hmf := hev.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5))
  rw [congrArg (fun L => L (1 : ℝ)) hmf]
  have hrot_hd : HasDerivAt (fun θ : ℝ => axialRot5 0 θ x) ![0, 0, 0, -x 4, x 3] 0 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [axialRot5] using hasDerivAt_const (0 : ℝ) (x 0)
    · simpa [axialRot5, Real.cos_zero, Real.sin_zero] using hasDerivAt_const (0 : ℝ) (x 1)
    · simpa [axialRot5, Real.cos_zero, Real.sin_zero] using hasDerivAt_const (0 : ℝ) (x 2)
    · convert ((Real.hasDerivAt_cos 0).mul_const (x 3)).sub
        ((Real.hasDerivAt_sin 0).mul_const (x 4)) using 1
      simp [Real.sin_zero]; ring
    · convert ((Real.hasDerivAt_sin 0).mul_const (x 3)).add
        ((Real.hasDerivAt_cos 0).mul_const (x 4)) using 1
      simp [Real.cos_zero]; ring
  have hx0 : axialRot5 0 0 x = x := by
    ext i; fin_cases i <;> simp [axialRot5, Real.cos_zero, Real.sin_zero]
  have hend_md : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (axialRot5 0 0 x) := by
    rw [hx0]
    exact (S.endChart_smooth.contMDiffAt ((isOpen_endDomain S.R_end).mem_nhds hx)).mdifferentiableAt
      (by simp)
  rw [mfderiv_comp_apply (0 : ℝ) hend_md hrot_hd.differentiableAt.mdifferentiableAt (1 : ℝ)]
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => axialRot5 0 θ x) 0 (1 : ℝ) =
      ![0, 0, 0, -x 4, x 3] := by
    rw [mfderiv_eq_fderiv, hrot_hd.hasFDerivAt.fderiv]
    simp
  have hpt : ∀ {y₁ y₂ : Coord5} (hy : y₁ = y₂),
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y₁ ![0, 0, 0, -x 4, x 3] =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y₂ ![0, 0, 0, -x 4, x 3] := by
    rintro _ _ rfl; rfl
  rw [h1, hpt hx0]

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
    rw [Metric.mem_closedBall, dist_zero_right, Pi.norm_def]
    have hRtop_nn : 0 ≤ R_top :=
      (S.R_end_pos.le.trans hR.le).trans (le_max_left _ _)
    have h0 : 0 ≤ (⟨R_top, hRtop_nn⟩ : NNReal) := zero_le _
    exact_mod_cast Finset.sup_le (b := ⟨R_top, hRtop_nn⟩) fun i _ => by
      change |y i| ≤ R_top
      have hr_sq : y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 ≤ R_top ^ 2 := by
        have h1 : (spatialRadius y) ^ 2 = y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 := by
          unfold spatialRadius; exact Real.sq_sqrt (by positivity)
        have hnn : 0 ≤ spatialRadius y := Real.sqrt_nonneg _
        nlinarith [hy.2.2]
      fin_cases i
      · rw [hy.1, abs_zero]; exact hRtop_nn
      · exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (y 2), sq_nonneg (y 3), sq_nonneg (y 4)]) hRtop_nn
      · exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (y 1), sq_nonneg (y 3), sq_nonneg (y 4)]) hRtop_nn
      · exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 4)]) hRtop_nn
      · exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]) hRtop_nn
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
        rw [hpy, ← S.endChart_station (sliceTime S p) y hy_end]
      refine ⟨timeShift5 (sliceTime S p) y, ?_, hfl_eq.symm.trans hp_eq⟩
      rw [spatialRadius_timeShift5]; exact hyR
  rw [hEq]
  exact (isClosed_endChart_slice_ge S hR).preimage hf_cont

/-- **Lemma 0 on `UnivCov S`**: for every `R > S.R_end` and asymptotic end sheet `endSheet S q`
(`hq : covProj S q ∈ extEndSet S`), `endSheetChart S q hq '' {x : Coord5 | R ≤ spatialRadius x}`
is closed in `UnivCov S`. -/
theorem isClosed_endSheet_ge (S : SmoothVacuumBlackHoleExterior)
    (q : UnivCov S) (hq : covProj S q ∈ extEndSet S) {R : ℝ} (hR : S.R_end < R) :
    IsClosed (endSheetChart S q hq '' {x : Coord5 | R ≤ spatialRadius x}) := by
  let F := endSheetChart S q hq '' {x : Coord5 | R ≤ spatialRadius x}
  let E_R : Set S.exterior :=
    {p : S.exterior | p.1 ∈ S.endChart '' {x : Coord5 | R ≤ spatialRadius x}}
  let C_all : Set (UnivCov S) := covProj S ⁻¹' E_R
  have hC_closed : IsClosed C_all :=
    (isClosed_exterior_end_ge S hR).preimage (continuous_covProj S)
  have hF_char : F = endSheet S q ∩ C_all := by
    ext w
    constructor
    · rintro ⟨x, hxR, rfl⟩
      have hx_end : x ∈ endDomain S.R_end := lt_of_lt_of_le hR hxR
      exact ⟨endSheetChart_mem S q hq hx_end,
        ⟨x, hxR, (covProjM_endSheetChart S q hq hx_end).symm⟩⟩
    · rintro ⟨hw_sheet, ⟨x, hxR, hwx⟩⟩
      have hx_end : x ∈ endDomain S.R_end := lt_of_lt_of_le hR hxR
      have hx_inv : S.endChartInv (covProjM S w) = x := by
        rw [← hwx]
        exact S.endChart_left_inv x hx_end
      refine ⟨x, hxR, ?_⟩
      rw [← hx_inv]
      exact (endSheetChart_right_inv S q hq hw_sheet).1
  rw [← closure_subset_iff_isClosed]
  intro w hw_cl
  have hw_C : w ∈ C_all := hC_closed.closure_subset (closure_mono (by rw [hF_char]; exact inter_subset_right) hw_cl)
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
    change _ ≤ P.length + c.properTime (gCov S)
    rw [hpt_eq]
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
    rw [hasDerivAt_pi]
    intro i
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
    have hch := mfderiv_comp_apply τ
      ((covProjM_contMDiff S).mdifferentiable (by simp) _)
      ((c.smooth τ hτ).mdifferentiableAt (by simp)) (1 : ℝ)
    have hmf := hev_proj.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5))
    have hch2 := mfderiv_comp_apply τ
      ((S.endChart_smooth.contMDiffAt
        ((isOpen_endDomain S.R_end).mem_nhds (hseg_end τ hτ))).mdifferentiableAt (by simp))
      (hseg_hd τ).differentiableAt.mdifferentiableAt (1 : ℝ)
    have hd_seg : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) seg τ (1 : ℝ) = v := by
      rw [mfderiv_eq_fderiv, (hseg_hd τ).hasFDerivAt.fderiv]; simp
    exact hch.symm.trans ((congrArg (fun L => L (1 : ℝ)) hmf).trans (hch2.trans (congrArg _ hd_seg)))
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
    have hmf_st := hev_st.mfderiv_eq (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, Coord5))
    have hsh_d : ∀ u : Coord5,
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (timeShift5 (τ * s)) z_sp u = u := by
      intro u
      have hf : HasFDerivAt (timeShift5 (τ * s)) (ContinuousLinearMap.id ℝ Coord5) z_sp := by
        simpa [timeShift5] using (hasFDerivAt_id z_sp).add_const ((τ * s) • Pi.single 0 (1 : ℝ))
      rw [mfderiv_eq_fderiv, hf.fderiv]; rfl
    have hpush_u : ∀ u : Coord5,
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (seg τ) u =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow (τ * s)) (S.endChart z_sp)
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart z_sp u) := by
      intro u
      have h1 := mfderiv_comp_apply z_sp
        ((S.endChart_smooth.contMDiffAt
          ((isOpen_endDomain S.R_end).mem_nhds (hseg_end τ hτ))).mdifferentiableAt (by simp))
        (by
          have hf : HasFDerivAt (timeShift5 (τ * s)) (ContinuousLinearMap.id ℝ Coord5) z_sp := by
            simpa [timeShift5] using (hasFDerivAt_id z_sp).add_const ((τ * s) • Pi.single 0 (1 : ℝ))
          exact hf.differentiableAt.mdifferentiableAt) u
      have h2 := mfderiv_comp_apply z_sp
        ((stationFlow_contMDiff S (τ * s)).mdifferentiable (by simp) _)
        ((S.endChart_smooth.contMDiffAt
          ((isOpen_endDomain S.R_end).mem_nhds hz_end)).mdifferentiableAt (by simp)) u
      rw [hsh_d u] at h1
      exact h1.symm.trans ((congrArg (fun L => L u) hmf_st).trans h2)
    have hinv_g : endMetricComp S (seg τ) i j = endMetricComp S z_sp i j := by
      dsimp only [endMetricComp]
      rw [hpush_u, hpush_u, hstat, S.station_isom]
    rw [hinv_g]
    exact happrox τ hτ i j
  -- Evaluate `endMetricBilin S (seg τ) v v < 0` and `endMetricBilin S (seg τ) e₀ v < 0`
  let L := norm2Coord5 (y - x)
  have hv0 : v 0 = s := by simp [v, hy0, hx0]
  have hv_norm_sq : (norm2Coord5 v) ^ 2 = s ^ 2 + L ^ 2 := by
    have hL_sq : L ^ 2 = (y 1 - x 1) ^ 2 + (y 2 - x 2) ^ 2 + (y 3 - x 3) ^ 2 + (y 4 - x 4) ^ 2 := by
      rw [norm2Coord5_sq, Fin.sum_univ_five]
      simp [hy0, hx0]; ring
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
      simp [hy0, hx0]; ring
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
    {x y : Coord5} (hx0 : x 0 = 0) (hy0 : y 0 = 0)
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
      change coord5ToEuc5.symm (coord5ToEuc5 (ray τ)) ∈ endDomain S.R_end
      rw [coord5ToEuc5.symm_apply_apply]; exact hend τ hτ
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
    have h := hmaxTT hτ; dsimp [c₀]; linarith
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
    rw [hasDerivAt_pi]
    intro i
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
    have hch := mfderiv_comp_apply τ
      ((covProjM_contMDiff S).mdifferentiable (by simp) _)
      ((c.smooth τ hτ).mdifferentiableAt (by simp)) (1 : ℝ)
    have hmf := hev_proj.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5))
    have hch2 := mfderiv_comp_apply τ
      ((S.endChart_smooth.contMDiffAt
        ((isOpen_endDomain S.R_end).mem_nhds (hseg_end τ hτ))).mdifferentiableAt (by simp))
      (hseg_hd τ).differentiableAt.mdifferentiableAt (1 : ℝ)
    have hd_seg : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) seg τ (1 : ℝ) = v := by
      rw [mfderiv_eq_fderiv, (hseg_hd τ).hasFDerivAt.fderiv]; simp
    exact hch.symm.trans ((congrArg (fun L => L (1 : ℝ)) hmf).trans (hch2.trans (congrArg _ hd_seg)))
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
    have hmf_st := hev_st.mfderiv_eq (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, Coord5))
    have hpush : ∀ a : Coord5,
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (seg τ) a =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow (τ * s)) (S.endChart (ray τ))
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (ray τ) a) := by
      intro a
      have hf : HasFDerivAt (timeShift5 (τ * s)) (ContinuousLinearMap.id ℝ Coord5) (ray τ) := by
        simpa [timeShift5] using (hasFDerivAt_id (ray τ)).add_const ((τ * s) • Pi.single 0 (1 : ℝ))
      have h1 := mfderiv_comp_apply (ray τ)
        ((S.endChart_smooth.contMDiffAt
          ((isOpen_endDomain S.R_end).mem_nhds (hseg_end τ hτ))).mdifferentiableAt (by simp))
        hf.differentiableAt.mdifferentiableAt a
      have h2 := mfderiv_comp_apply (ray τ)
        ((stationFlow_contMDiff S (τ * s)).mdifferentiable (by simp) _)
        ((S.endChart_smooth.contMDiffAt
          ((isOpen_endDomain S.R_end).mem_nhds hz_end)).mdifferentiableAt (by simp)) a
      have hsh : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (timeShift5 (τ * s)) (ray τ) a = a := by
        rw [mfderiv_eq_fderiv, hf.fderiv]; rfl
      rw [hsh] at h1
      exact h1.symm.trans ((congrArg (fun L => L a) hmf_st).trans h2)
    dsimp only [endMetricBilin]
    rw [hpush u, hpush w, hstat, S.station_isom]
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
    linarith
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
    unfold spatialRadius z₀
    simp only [Matrix.cons_val_one, Matrix.cons_val]
    rw [show R ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 = R ^ 2 by ring, Real.sqrt_sq hR_pos.le]
  -- Helper: any two points `a, b` on `S_R(0)` with non-negative spatial inner product connect in time `8 * R + 1`
  have hhalf : ∀ {a b : Coord5}, a 0 = 0 → b 0 = 0 →
      spatialRadius a = R → spatialRadius b = R →
      0 ≤ a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4 →
      (timeOrientCov S).Chronological (endSheetChart S q hq a)
        (endSheetChart S q hq (timeShift5 (8 * R + 1) b)) := by
    intro a b ha0 hb0 har hbr hdot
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
      nlinarith [norm2Coord5_nonneg (b - a)]
    exact endSheetChart_segment_chronological_of_approx S q hq ha0 hb0 hend
      (fun τ hτ => happrox _ (hrad_ge τ hτ)) (by linarith)
  -- Two-step connection via `p_mid := if 0 ≤ y 2 then ![0, 0, R, 0, 0] else ![0, 0, -R, 0, 0]`
  let p_mid : Coord5 := if 0 ≤ y 2 then ![0, 0, R, 0, 0] else ![0, 0, -R, 0, 0]
  have hmid_0 : p_mid 0 = 0 := by dsimp [p_mid]; split_ifs <;> rfl
  have hmid_r : spatialRadius p_mid = R := by
    dsimp [p_mid]; split_ifs <;>
    · unfold spatialRadius
      simp only [Matrix.cons_val_one, Matrix.cons_val]
      rw [show 0 ^ 2 + R ^ 2 + 0 ^ 2 + 0 ^ 2 = R ^ 2 by ring, Real.sqrt_sq hR_pos.le]
    · unfold spatialRadius
      simp only [Matrix.cons_val_one, Matrix.cons_val]
      rw [show 0 ^ 2 + (-R) ^ 2 + 0 ^ 2 + 0 ^ 2 = R ^ 2 by ring, Real.sqrt_sq hR_pos.le]
  have hdot_ym : 0 ≤ y 1 * p_mid 1 + y 2 * p_mid 2 + y 3 * p_mid 3 + y 4 * p_mid 4 := by
    dsimp [p_mid]
    split_ifs with hy2
    · simp; exact mul_nonneg hy2 hR_pos.le
    · simp; have : y 2 < 0 := not_le.mp hy2; nlinarith
  have hdot_mz : 0 ≤ p_mid 1 * z₀ 1 + p_mid 2 * z₀ 2 + p_mid 3 * z₀ 3 + p_mid 4 * z₀ 4 := by
    dsimp [p_mid, z₀]; split_ifs <;> simp
  have hmid_end : p_mid ∈ endDomain S.R_end := by
    change S.R_end < spatialRadius p_mid; rw [hmid_r]; linarith [S.R_end_pos]
  have hz₀_end : z₀ ∈ endDomain S.R_end := by
    change S.R_end < spatialRadius z₀; rw [hz₀_r]; linarith [S.R_end_pos]
  have hy_end : y ∈ endDomain S.R_end := by
    change S.R_end < spatialRadius y; rw [hyr]; linarith [S.R_end_pos]
  have hs_sum : timeShift5 (8 * R + 1) (timeShift5 (8 * R + 1) z₀) = timeShift5 s₀ z₀ := by
    ext i; dsimp [timeShift5, s₀]; simp [Pi.single_apply]; ring
  have hs_sum_y : timeShift5 (8 * R + 1) (timeShift5 (8 * R + 1) y) = timeShift5 s₀ y := by
    ext i; dsimp [timeShift5, s₀]; simp [Pi.single_apply]; ring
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
  have hrx_pos : 0 < r_x := lt_of_lt_of_le S.R_end_pos.le hx_end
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
      ext i; dsimp [y_R, c_τ]; simp; ring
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
      change S.R_end < spatialRadius z₀
      unfold spatialRadius z₀
      simp only [Matrix.cons_val_one, Matrix.cons_val]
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
