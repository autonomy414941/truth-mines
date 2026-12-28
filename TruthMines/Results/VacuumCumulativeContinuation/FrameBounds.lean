module

public import TruthMines.Results.VacuumCumulativeContinuation.Slices
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform ADM control of directions and coframe components -/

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

def speed (g : Sym2Field4) (p : V) (X : Idx → ℝ) :=
  Real.sqrt (dotProduct X ((unitObserverMetric4 g p (admObserverVec4 g p)).mulVec X))

theorem axis_estimates (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hp : p ∈ shrinkingCone4 R) :
    let g := dev.pullbackMetric Φ
    (∀ i j, |adapted g p i j| ≤ 4 * Λ^2) ∧
    ∀ v : Idx → ℝ, (∑ i, v i ^ 2) ≤ 2 → speed g p v ≤ 4 * Λ^2 := by
  intro g
  have h := window_region dev W
  have hu := ((windowAdmOpen4_props dev W).2.2.2.2.2.2 p (adm_pt W hp)).2.1
  have he : -dotProduct (adapted g p 0) ((g p).mulVec (admObserverVec4 g p)) = 1 := by
    change -dotProduct (admObserverVec4 g p) ((g p).mulVec (admObserverVec4 g p)) = 1
    rw [hu,neg_neg]
  obtain ⟨hv,_,_,hc⟩ := orthonormal_frame_coord_bounds dev hΛ W hp
    (h.ortho p (adm_pt W hp)) (he.symm ▸ zero_lt_one)
  refine ⟨fun i j => (hc i j).trans_eq (by rw [he,mul_one]),?_⟩
  intro v h2
  apply Real.sqrt_le_iff.mpr
  have hl : 0 < Λ := by linarith
  refine ⟨by positivity,(hv v).2.trans ?_⟩
  have h1 : 3*Λ^3*2 ≤ (4*Λ^2)^2 := by
    linarith only [mul_le_mul_of_nonneg_right hΛ (show 0 ≤ Λ^3 by positivity),
      (show 0 ≤ Λ^3 by positivity)]
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1

def unitCoord (μ : Idx) : Idx → ℝ := fun i => if i = μ then 1 else 0

theorem norm_unitCoord (μ : Idx) : (∑ i, unitCoord μ i ^ 2) ≤ 2 := by
  norm_num [unitCoord,ite_pow]

theorem Region.coeff_le {U : Set V} (h : Region g U) (hp : p ∈ U)
    (v : Idx → ℝ) (i : Idx) : |coeff g p i v| ≤ speed g p v := by
  have he := (lorentzOrthonormalFrame_props h.vacuum.lorentzian hp (h.ortho p hp)).2.2.2.2.2.1 v
  have hv : (speed g p v) = Real.sqrt (∑ a, coeff g p a v ^ 2) := by
    unfold speed
    apply congrArg Real.sqrt
    refine he.trans ?_
    rw [Fin.sum_univ_succ (fun a => coeff g p a v ^ 2)]
    have hi (k : J) : spatialIdx4 k = k.succ := rfl
    simp [coeff,sign,hi]
  rw [hv,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => coeff g p j v ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem Region.unframe {U : Set V} (h : Region g U) (hp : p ∈ U)
    (f : V → ℝ) (μ : Idx) :
    pderivE4 μ f p = ∑ a, coeff g p a (unitCoord μ) * derivAlong g p a f := by
  have eq : ∑ ν, unitCoord μ ν * pderivE4 ν f p = pderivE4 μ f p := by simp [unitCoord]
  refine eq.symm.trans ?_
  unfold derivAlong
  simp_rw [fun ν => h.recover hp (unitCoord μ) ν, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem coord_le (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hp : p ∈ shrinkingCone4 R) (f : V → ℝ) (μ : Idx) {X : ℝ}
    (he : ∀ i, |derivAlong (dev.pullbackMetric Φ) p i f| ≤ X) :
    |pderivE4 μ f p| ≤ 4 * (4*Λ^2 * X) := by
  have h := window_region dev W
  rw [h.unframe (adm_pt W hp)]
  exact sum_abs4 fun i => bound_mul
    ((h.coeff_le (adm_pt W hp) _ i).trans
      ((axis_estimates hΛ W hp).2 (unitCoord μ) (norm_unitCoord μ))) (he i)

end TruthMines.Results.VacuumCumulativeContinuation
