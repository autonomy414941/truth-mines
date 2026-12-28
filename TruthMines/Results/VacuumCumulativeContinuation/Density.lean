module

public import TruthMines.Results.VacuumCumulativeContinuation.Outflow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Densitized vector fields and uniform chart constants -/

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

def density (g : Sym2Field4) (p : V) := Real.sqrt (-(g p).det)
def mass (g : Sym2Field4) (p : V) := sliceSpatialDensity4 g p
def densitize (g : Sym2Field4) (F : V → Idx → ℝ) (i : Idx) (q : V) :=
  density g q * vector g F q i

theorem volume_factor (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (hp : p ∈ windowAdmOpen4 W) :
    let g := dev.pullbackMetric Φ
    density g p = admLapse4 g p * mass g p :=
  ((windowAdmOpen4_props dev W).2.2.2.2.2.2 p hp).2.2

theorem volume_bounds (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hp : p ∈ shrinkingCone4 R) :
    let g := dev.pullbackMetric Φ
    (Λ^3)⁻¹ ≤ density g p ∧ density g p ≤ Λ^3 := by
  have hl : 0 < Λ := by linarith
  obtain ⟨_,ha,hb⟩ := W.lapse_bounds p hp
  obtain ⟨hc,hd⟩ := sliceSpatialDensity4_bounds dev hΛ W hp
  intro g
  rw [volume_factor W (adm_pt W hp),← inv_pow]
  constructor
  · exact (by ring : Λ⁻¹^3 = Λ⁻¹ * Λ⁻¹^2).trans_le
      (mul_le_mul ha hc (sq_nonneg _) (lapse_pos W hp).le)
  · exact (mul_le_mul hb hd (Real.sqrt_nonneg _) hl.le).trans_eq (by ring)

theorem mass_bounds (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hp : p ∈ shrinkingCone4 R) :
    let g := dev.pullbackMetric Φ
    (Λ^2)⁻¹ ≤ mass g p ∧ mass g p ≤ Λ^2 := by
  intro g
  rw [← inv_pow]
  exact sliceSpatialDensity4_bounds dev hΛ W hp

theorem density_regular (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) :
    ContDiffOn ℝ 1 (density (dev.pullbackMetric Φ)) (windowAdmOpen4 W) := by
  have hu := windowAdmOpen4_props dev W
  have hg := hu.2.2.2.1
  have hl := hu.2.2.1.lorentzian
  exact ((contDiffOn_det4 (fun i j => (hg i j).of_le (by simp))).neg).sqrt
    (fun q hq => ne_of_gt (neg_pos.mpr (hl.det_neg q hq)))

theorem densitized_regular (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    {F : V → Idx → ℝ}
    (hf : ∀ p ∈ windowAdmOpen4 W, ∀ a, ContDiffAt ℝ 1 (fun q => F q a) p)
    (i : Idx) : ContDiffOn ℝ 1 (densitize (dev.pullbackMetric Φ) F i) (windowAdmOpen4 W) :=
  (density_regular W).mul ((window_region dev W).smooth_vector
    (fun a p hp => (hf p hp a).contDiffWithinAt) i)

theorem normal_density (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hp : p ∈ windowAdmOpen4 W) (F : V → Idx → ℝ) :
    let g := dev.pullbackMetric Φ
    densitize g F 0 p = mass g p * F p 0 := by
  intro g
  have hn := ((windowAdmOpen4_props dev W).2.2.2.2.2.2 p hp).1
  change density g p * inChart g p (F p) 0 = _
  rw [inChart_time,volume_factor W hp]
  have hx : admLapse4 g p ≠ 0 := hn.ne'
  change admLapse4 g p * mass g p * ((admLapse4 g p)⁻¹ * F p 0) = _
  field_simp

def side (g : Sym2Field4) (F : V → Idx → ℝ) (t : ℝ) (om : Sphere) :=
  lateral om (fun i => densitize g F i (face t om))

theorem side_eq (g : Sym2Field4) (F : V → Idx → ℝ) (t : ℝ) (om : Sphere) :
    let p := face t om
    side g F t om = density g p * ∑ a, lateral om (adapted g p a) * F p a := by
  intro p
  rw [← lateral_chart]
  unfold side lateral densitize
  rw [mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end TruthMines.Results.VacuumCumulativeContinuation
