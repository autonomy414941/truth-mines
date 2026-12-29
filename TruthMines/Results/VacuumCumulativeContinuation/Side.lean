module

public import TruthMines.Results.VacuumCumulativeContinuation.Density
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Linear combination of the outgoing currents on the moving sphere -/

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

def factor (g : Sym2Field4) (t : ℝ) (om : Sphere) :=
  density g (face t om) * faceTime g t om

theorem factor_bounds (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) (om : Sphere) :
    let z := factor (dev.pullbackMetric Φ) t om
    0 ≤ z ∧ z ≤ 3*Λ^5 := by
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (face_time_nonneg W ht om),?_⟩
  have hl : 0 < Λ := by linarith
  exact (mul_le_mul (volume_bounds hΛ W (face_pt ht om)).2 (face_time_le hΛ W ht om)
    (face_time_nonneg W ht om) (by positivity)).trans_eq (by ring)

theorem side_components (g : Sym2Field4) (F : V → Idx → ℝ) (t : ℝ) (om : Sphere)
    {n : Triple} (he : ∀ i, lateral om (adapted g (face t om) i.succ) =
      faceTime g t om * n i) :
    let p := face t om
    side g F t om = factor g t om * (F p 0 + ∑ i, n i * F p i.succ) := by
  intro p
  rw [side_eq]
  rw [Fin.sum_univ_succ]
  simp_rw [he,mul_assoc,← Finset.mul_sum]
  unfold factor
  rw [mul_assoc,mul_add (faceTime g t om)]
  rfl

theorem base_out (g : Sym2Field4) (t : ℝ) (om : Sphere)
    {n : Triple} (he : ∀ i, lateral om (adapted g (face t om) i.succ) =
      faceTime g t om * n i) :
    side g (baseFlux g) t om =
      factor g t om * outgoing (modes g (face t om)) n / 2 := by
  rw [side_components g (baseFlux g) t om he]
  dsimp only [baseFlux,outgoing]
  ring

theorem side_nonneg (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) (om : Sphere) :
    let g := dev.pullbackMetric Φ
    0 ≤ side g (baseFlux g) t om := by
  intro g
  obtain ⟨n,hn,he⟩ := face_normal W ht om
  rw [base_out g t om he]
  exact div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (face_time_nonneg W ht om))
    (outgoing_nonneg _ hn)) (by norm_num)

theorem corrected_out (g : Sym2Field4) (t : ℝ) (om : Sphere)
    {n : Triple} (he : ∀ i, lateral om (adapted g (face t om) i.succ) =
      faceTime g t om * n i) :
    let p := face t om
    side g (corrected g) t om = factor g t om *
      ((∑ d, outgoing (modesD g p d) n) / 2 + 2*cubic (modes g p)) := by
  intro p
  rw [side_components g (corrected g) t om he]
  congr 1
  simp only [corrected,firstFlux,correction,Fin.succ_ne_zero,ite_false,ite_true,
    add_zero,outgoing,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i d => n i * flow (modesD g (face t om) d) i.succ)]
  simp_rw [← Finset.mul_sum]
  unfold p
  rw [Finset.sum_add_distrib]
  ring

theorem correction_only (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) (om : Sphere) :
    let g := dev.pullbackMetric Φ
    (-side g (corrected g) t om) ≤ 2 * factor g t om * |cubic (modes g (face t om))| := by
  intro g
  obtain ⟨n,hn,he⟩ := face_normal W ht om
  have hz : 0 ≤ factor g t om := mul_nonneg (Real.sqrt_nonneg _) (face_time_nonneg W ht om)
  have hh : 0 ≤ ∑ d, outgoing (modesD g (face t om) d) n :=
    Finset.sum_nonneg fun _ _ => outgoing_nonneg _ hn
  rw [corrected_out g t om he]
  have hc := neg_le_abs (cubic (modes g (face t om)))
  linarith only [mul_nonneg hz hh,mul_le_mul_of_nonneg_left hc hz]

end TruthMines.Results.VacuumCumulativeContinuation
