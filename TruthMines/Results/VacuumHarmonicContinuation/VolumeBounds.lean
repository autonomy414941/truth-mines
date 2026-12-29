module

public import TruthMines.Results.VacuumHarmonicContinuation.LowEnergy
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spacetime and slice volume comparisons on the larger cone -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {t R Λ : ℝ}
  {F : Current} {f k : V → ℝ}
theorem volume3 (m : Matrix J J ℝ) (hm : m.PosDef) (hl : 2 ≤ Λ)
    (hg : ∀ x : Vec3, let a := dotProduct (fun i => x i) (m.mulVec fun i => x i)
      Λ⁻¹ * ‖x‖ ^ 2 ≤ a ∧ a ≤ Λ * ‖x‖ ^ 2) :
    (Λ^2)⁻¹ ≤ Real.sqrt m.det ∧ Real.sqrt m.det ≤ Λ^2 := by
  have hΛ : 1 ≤ Λ := by linarith
  have hk : 0 < Λ := zero_lt_one.trans_le hΛ
  have he (i : J) : Λ⁻¹ ≤ hm.1.eigenvalues i ∧ hm.1.eigenvalues i ≤ Λ := by
    have hx := hg (hm.1.eigenvectorBasis i)
    rw [hm.1.eigenvalues_eq]
    simpa [hm.1.eigenvectorBasis.orthonormal.1 i] using hx
  have hdet : m.det = ∏ i, hm.1.eigenvalues i := by
    simpa using hm.1.det_eq_prod_eigenvalues
  have h1 : Λ⁻¹^3 ≤ m.det := by
    have hi := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun _ _ => (inv_pos.mpr hk).le) (fun i _ => (he i).1)
    rw [hdet]
    simpa [J] using hi
  have h2 : m.det ≤ Λ^3 := by
    have hi := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => (inv_pos.mpr hk).le.trans (he i).1) (fun i _ => (he i).2)
    rw [hdet]
    simpa [J] using hi
  constructor
  · rw [← inv_pow]
    apply Real.le_sqrt_of_sq_le
    exact (by ring : (Λ⁻¹^2)^2 = Λ⁻¹^3 * Λ⁻¹).trans_le
      ((mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hΛ)).trans h1)
  refine Real.sqrt_le_iff.mpr ⟨sq_nonneg _,h2.trans ?_⟩
  exact (le_mul_of_one_le_right (by positivity) hΛ).trans_eq (by ring)

namespace Patch
variable (b : Patch g U R Λ) (hp : p ∈ outer R)
include b hp

theorem split_density :
    density g p = admLapse4 g p * Real.sqrt (spatial (g p)).det := by
  have he : 0 < (admSpatialBlock4 g p).det := (b.margin.positive _ hp).det_pos
  have ha : 0 < admLapseSq4 g p := Real.sqrt_pos.mp (b.lapse_pos hp)
  rw [density,det_g4_eq_neg_admLapseSq_mul_det_spatial g p
    (b.geo.vacuum.lorentzian.symm _ (b.mem hp)) (isUnit_iff_ne_zero.mpr he.ne'),
    neg_mul,neg_neg,Real.sqrt_mul ha.le]
  rfl

theorem space_vol : (Λ^2)⁻¹ ≤ sliceDensity g p ∧ sliceDensity g p ≤ Λ^2 := by
  rw [sliceDensity,b.split_density hp,mul_comm,inv_mul_cancel_left₀ (b.lapse_pos hp).ne']
  exact volume3 _ (b.margin.positive _ hp) b.big (b.margin.lengths _ hp)

theorem spacetime_vol : (Λ^3)⁻¹ ≤ density g p ∧ density g p ≤ Λ^3 := by
  rw [b.split_density hp,pow_succ',mul_inv]
  obtain ⟨h1,h2⟩ := volume3 _ (b.margin.positive _ hp) b.big (b.margin.lengths _ hp)
  have hl := b.pos
  exact ⟨mul_le_mul (b.lower hp) h1 (by positivity) (b.lapse_pos hp).le,
    mul_le_mul (b.upper hp) h2 (Real.sqrt_nonneg _) hl.le⟩

end Patch

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
