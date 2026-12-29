module

public import TruthMines.Results.VacuumCumulativeContinuation.BackwardSegments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Descent for the geometric derivatives with the cumulative deformation exponent -/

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

def spent (g : Sym2Field4) (R t : ℝ) := ∫ u in (-R)..t, high g u
def growth (g : Sym2Field4) (R K t : ℝ) := Real.exp (K * spent g R t)

variable {r K : ℝ} {x y : Vec3}

theorem in_past (ht : t ∈ times R) {s : ℝ} (hs : s ∈ Icc (-R) t) :
    s ∈ times R := ⟨hs.1,hs.2.trans_lt ht.2⟩

theorem spent_nn (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R) :
    0 ≤ spent (dev.pullbackMetric Φ) R t :=
  intervalIntegral.integral_nonneg ht.1 (fun _ hs => high_nn W (in_past ht hs))

theorem growth_pos (g : Sym2Field4) (R K t : ℝ) : 0 < growth g R K t := Real.exp_pos _

theorem growth_bound (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (h : Reach R t r) (hK : 0 ≤ K) :
    let g := dev.pullbackMetric Φ
    ∀ s ∈ Icc 0 r, rayFactor K (fun u => high g (t-u)) s ≤ growth g R K t := by
  intro g s hs
  have ht := h.present
  unfold rayFactor growth spent
  rw [Real.exp_le_exp,intervalIntegral.integral_comp_sub_left,sub_zero]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval (h.time hs).1
    (sub_le_self _ hs.1) le_rfl ?_ ((high_cont W ht).intervalIntegrable_of_Icc ht.1)) hK
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using
    high_nn W (in_past ht (Ioc_subset_Icc_self hu))

theorem flight_cont (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (h : Reach R t r) (j : ℕ)
    {P : Type*} [TopologicalSpace P] {D : Set P} {X Y : P → Vec3} {S : P → ℝ}
    (hX : ContinuousOn X D) (hY : ContinuousOn Y D) (hS : ContinuousOn S D)
    (hx : MapsTo X D (ballAt t)) (hy : MapsTo Y D disk) (hs : MapsTo S D (Icc 0 r)) :
    ContinuousOn (fun z => flight (dev.pullbackMetric Φ) j t (X z) (Y z) (S z)) D := by
  have hc := (contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W j).1.continuousOn.sqrt
  have hp := point_cont.comp_continuousOn
    (((continuousOn_const (c := t)).sub hS).prodMk (hX.add (hS.smul hY)))
  exact hc.comp hp fun z hz =>
    slice_sub W (h.time (hs hz)) (in_segment (hs hz).1 (hx hz) (hy hz))

theorem along_ray (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (h : Reach R t r) (j : ℕ) (hk : rateFactor Λ j ≤ K) (hx : x ∈ ballAt t) (hy : y ∈ disk) :
    let g := dev.pullbackMetric Φ
    RayStep r K (fun s => high g (t-s)) (flight g j t x y) (flight g (j+1) t x y) := by
  intro g
  have hf (i : ℕ) : ContinuousOn (flight g i t x y) (Icc 0 r) :=
    flight_cont W h i continuousOn_const continuousOn_const continuousOn_id
      (fun _ _ => hx) (fun _ _ => hy) (fun _ hs => hs)
  have hm (s : ℝ) (hs : s ∈ Icc 0 r) : t-s ∈ Icc (-R) t :=
    ⟨(h.time hs).1, sub_le_self _ hs.1⟩
  refine ⟨h.radius.le,(rateFactor_nn _ _).trans hk,hf _,hf _,
    (high_cont W h.present).comp (continuousOn_const.sub continuousOn_id) hm,
    fun s hs => ⟨curv_nn _ _ _ _,curv_nn _ _ _ _,high_nn W (h.time hs)⟩,?_⟩
  intro s hs
  have hi := Ioo_subset_Icc_self hs
  have hi' := in_segment hi.1 hx hy
  have hp := slice_sub W (h.time hi) hi'
  have hd := ((contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W j).1.contDiffAt
    ((window_region dev W).domain.mem_nhds hp)).differentiableAt (by simp)
  have he : (fun u => flight g j t x y u ^ 2) =ᶠ[𝓝 s]
      fun u => curvNormSq4 g j (point (t-u) (x+u • y)) := by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
    exact curv_sq W (cone_pt (h.time hu) (in_segment hu.1 hx hy)) j
  refine ⟨_,(path_deriv (t := t) (s := s) (x := x) (y := y) hd).congr_of_eventuallyEq he,?_⟩
  have he' := directional hΛ W (h.time hi) hi' j (point (-1) y) (direction_norm hy)
  have h₀ := curv_nn g j (t-s) (x+s • y)
  have h₁ := curv_nn g (j+1) (t-s) (x+s • y)
  have h₂ : 0 ≤ high g (t-s) := high_nn W (h.time hi)
  rw [neg_mul,neg_mul]
  apply neg_le_of_abs_le
  refine he'.trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk
    (add_nonneg h₁ (mul_nonneg h₂ h₀))) (by positivity)

end TruthMines.Results.VacuumCumulativeContinuation
