module

public import TruthMines.Results.VacuumCumulativeContinuation.FrameBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Kato estimates in the actual chart, including moving directions -/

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

def rateFactor (Λ : ℝ) (j : ℕ) := 4 * Λ^2 * (1+2*((j:ℝ)+4))

theorem rateFactor_nn (Λ : ℝ) (j : ℕ) : 0 ≤ rateFactor Λ j := by
  unfold rateFactor
  positivity

/-- No time derivative of the lapse or coordinate derivatives of the shift occur. -/
theorem directional (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) {x : Vec3} (hx : x ∈ ballAt t) (j : ℕ)
    (v : Idx → ℝ) (hv : (∑ i, v i ^ 2) ≤ 2) :
    let g := dev.pullbackMetric Φ
    |∑ i, v i * pderivE4 i (curvNormSq4 g j) (point t x)| ≤
      2 * curv g j t x * (rateFactor Λ j *
        (curv g (j+1) t x + high g t * curv g j t x)) := by
  intro g
  let p := point t x
  have hp := slice_sub W ht hx
  have h := window_region dev W
  have hu := ((windowAdmOpen4_props dev W).2.2.2.2.2.2 p hp).2.1
  have hc := directional_pderiv_genObserverNormSq4_le h.domain
    (fun a b => (h.smooth a b).of_le (by simp)) h.vacuum.lorentzian (u := admObserverVec4 g)
    hp (fun i => h.diff hp (h.axes 0 i)) hu (h.diff_jet hp j) v
  rw [unitObserverDeformationNorm4_eq_observerDeformationNorm4] at hc
  refine hc.trans ?_
  let F := curv g j t x
  let D := curv g (j+1) t x
  let H := high g t
  let k := (j:ℝ)+4
  have hv' := (axis_estimates hΛ W (cone_pt ht hx)).2 v hv
  have hx' := high_le_at W ht hx
  have hF : 0 ≤ F := curv_nn _ _ _ _
  have hD : 0 ≤ D := curv_nn _ _ _ _
  have hH : 0 ≤ H := high_nn W ht
  have hk : 1 ≤ k := by unfold k; linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [Nat.cast_add,Nat.cast_ofNat]
  change 2 * speed g p v * D * F + 4*k * speed g p v * observerDeformationNorm4 g p * F^2 ≤
    2*F * (4*Λ^2*(1+2*k) * (D + H * F))
  have hs : 0 ≤ speed g p v := Real.sqrt_nonneg _
  have hf : 0 ≤ observerDeformationNorm4 g p := Real.sqrt_nonneg _
  have hx'' : observerDeformationNorm4 g p ≤ H := hx'
  have hv'' : speed g p v ≤ 4*Λ^2 := hv'
  calc
    _ ≤ 2 * (4*Λ^2) * D * F + 4*k * (4*Λ^2) * H * F^2 := by gcongr
    _ ≤ _ := by
      linarith only [show 0 ≤ 16*k*Λ^2*D*F from by positivity,
        show 0 ≤ 8*Λ^2*H*F^2 from by positivity]

def sectionAt (U : Set V) (t : ℝ) := point t ⁻¹' U

theorem section_open (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (t : ℝ) :
    IsOpen (sectionAt (windowAdmOpen4 W) t) :=
  (window_region dev W).domain.preimage (continuous_mkSpacetimePt4_slice t)

theorem section_reg {U : Set V} {f : V → ℝ} (hf : ContDiffOn ℝ 1 f U) (t : ℝ) :
    ContDiffOn ℝ 1 (fun x => f (point t x)) (sectionAt U t) :=
  hf.comp (contDiffOn_one_mkSpacetimePt4_slice t _) (fun _ h => h)

def gradientData (Λ : ℝ) (g : Sym2Field4) (t : ℝ) (x : Vec3) :=
  576 * Λ^2 * (curv g 1 t x + high g t * curv g 0 t x)

structure SquareGradient (U : Set Vec3) (t : ℝ) (f G : Vec3 → ℝ) : Prop where
  domain : IsOpen U
  inside : ballAt t ⊆ U
  nonneg : ∀ x ∈ ballAt t, 0 ≤ f x
  cont : ContinuousOn f (ballAt t)
  major : ContinuousOn G (ballAt t)
  equation : ∃ S : Vec3 → ℝ, ContDiffOn ℝ 1 S U ∧ ∀ x ∈ ballAt t,
    S x = f x ^ 2 ∧ ∀ i : J, |pderiv3 i S x| ≤ 2*f x*G x

theorem grad_cont (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) : ContinuousOn (gradientData Λ (dev.pullbackMetric Φ) t) (ballAt t) :=
  ((curv_cont W ht 1).add ((curv_cont W ht 0).const_mul _)).const_mul _

theorem full_gradient (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) :
    let g := dev.pullbackMetric Φ
    SquareGradient (sectionAt (windowAdmOpen4 W) t) t (curv g 0 t) (gradientData Λ g t) := by
  intro g
  have hs : ContDiffOn ℝ 1 (curvNormSq4 g 0) (windowAdmOpen4 W) :=
    (contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W 0).1.of_le (by simp)
  refine ⟨section_open W t,slice_sub W ht,fun x _ => curv_nn _ _ _ x,curv_cont W ht 0,
    grad_cont W ht,_,section_reg hs t,fun x hx =>
      ⟨(curv_sq W (cone_pt ht hx) 0).symm,fun i => ?_⟩⟩
  have hd := (hs.contDiffAt ((window_region dev W).domain.mem_nhds
    (slice_sub W ht hx))).differentiableAt one_ne_zero
  rw [pderiv3_mkSpacetimePt4_slice t hd]
  have he := directional hΛ W ht hx 0 (unitCoord (spatialIdx4 i)) (norm_unitCoord _)
  simp only [unitCoord,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at he
  refine he.trans ?_
  have hh : 0 ≤ high g t := high_nn W ht
  have hx0 := curv_nn g 0 t x
  have hx1 := curv_nn g 1 t x
  unfold gradientData
  have hr : rateFactor Λ 0 ≤ 576 * Λ^2 := by norm_num [rateFactor];nlinarith [sq_nonneg Λ]
  change 2 * curv g 0 t x * (rateFactor Λ 0 * (curv g 1 t x + high g t * curv g 0 t x)) ≤ _
  gcongr

end TruthMines.Results.VacuumCumulativeContinuation
