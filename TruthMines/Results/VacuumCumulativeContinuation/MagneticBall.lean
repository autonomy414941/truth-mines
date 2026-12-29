module

public import TruthMines.Results.VacuumCumulativeContinuation.FourthNorm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Codazzi integration with all terms retained on the sphere -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar
variable {M : Type*} [TopologicalSpace M] {dev : VacuumDevelopment4 M}
  {R Λ t : ℝ} {Φ : V → M} {g : Sym2Field4} {p : V}

def codazzi (g : Sym2Field4) (t : ℝ) (i : J) (x : Vec3) :=
  densitize g (magVector g) i.succ (point t x)

def codazziSide (g : Sym2Field4) (t : ℝ) (om : Sphere) :=
  ∑ i, (om : Vec3) i * restrictSide t (codazzi g t i) om

theorem codazzi_reg (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (t : ℝ) (i : J) :
    ContDiffOn ℝ 1 (codazzi (dev.pullbackMetric Φ) t i)
      (sectionAt (windowAdmOpen4 W) t) :=
  section_reg (densitized_regular W (fun _ hp => (window_region dev W).mag_regular hp)
    i.succ) t

theorem codazzi_integral (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R) :
    let g := dev.pullbackMetric Φ
    (body t).total (spatialDiv (codazzi g t)) = (skin t).total (codazziSide g t) :=
  spatial_integral (section_open W t) ht.2 (slice_sub W ht) (codazzi_reg W t)

theorem codazzi_eq (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) {x : Vec3} (hx : x ∈ ballAt t) :
    let g := dev.pullbackMetric Φ
    let p := point t x
    spatialDiv (codazzi g t) x = density g p * ((fieldB g t x ^ 2)^2 + magError g p) := by
  intro g p
  have hp := slice_sub W ht hx
  have h := window_region dev W
  have hs (i : J) := densitized_regular W (fun _ hq => h.mag_regular hq) i.succ
  unfold fieldB magneticSize
  rw [mag_squared]
  refine Eq.trans ?_ (h.mag_density hp)
  exact Finset.sum_congr rfl fun i _ => pderiv3_mkSpacetimePt4_slice t
    (((hs i).contDiffAt (h.domain.mem_nhds hp)).differentiableAt one_ne_zero) i

theorem mag_coordinate_bound (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) {x : Vec3} (hx : x ∈ ballAt t) (i : J) :
    let g := dev.pullbackMetric Φ
    |codazzi g t i x| ≤ 96 * Λ^5 * high g t * fieldB g t x ^ 3 := by
  intro g
  have hl : 0 < Λ := by linarith
  have hh : 0 ≤ high g t := high_nn W ht
  have hb : 0 ≤ fieldB g t x := fieldB_nn _ _ _
  have h := window_region dev W
  have hp := cone_pt ht hx
  have he (a : Idx) : |magVector g (point t x) a| ≤ 6*high g t * fieldB g t x ^ 3 := by
    cases a using Fin.cases with
    | zero => simp only [magVector,Fin.cases_zero,abs_zero];positivity
    | succ j =>
      simp only [magVector,Fin.cases_succ]
      refine (h.magFlux_le (adm_pt W hp) j).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (high_le_at W ht hx) (by norm_num)) (pow_nonneg hb 3)
  have hv := sum_abs4 fun a => bound_mul ((axis_estimates hΛ W hp).1 a i.succ) (he a)
  have hd := (volume_bounds hΛ W hp).2
  exact (bound_mul ((abs_of_nonneg (Real.sqrt_nonneg _)).trans_le hd) hv).trans_eq
    (by ring)

theorem codazziSide_le (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) :
    let g := dev.pullbackMetric Φ
    (skin t).total (codazziSide g t) ≤
      288 * Λ^5 * high g t * areaPower t (fieldB g t) 3 := by
  intro g
  have hs (i : J) := restrict_cont ht.2 ((codazzi_reg W t i).continuousOn.mono (slice_sub W ht))
  have hc : Continuous (codazziSide g t) := continuous_finsetSum _ fun i _ =>
    ((PiLp.continuous_apply _ _ i).comp continuous_subtype_val).mul (hs i)
  unfold areaPower
  rw [← (skin t).mul]
  refine (skin t).mono hc.continuousOn
    ((((restrict_cont ht.2 (fieldB_cont W ht)).pow 3).const_mul _).continuousOn)
    fun om _ => ?_
  have hi (i : J) : |(om : Vec3) i| ≤ 1 := by simpa using vec_coord (om : Vec3) i
  have hv := sum_abs3 fun i => bound_mul (hi i)
    (mag_coordinate_bound hΛ W ht (restrict_mem ht.2 om) i)
  exact ((le_abs_self _).trans hv).trans_eq (by unfold restrictSide g;ring)

end TruthMines.Results.VacuumCumulativeContinuation
