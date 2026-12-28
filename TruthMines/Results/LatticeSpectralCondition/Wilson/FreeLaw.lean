module

public import TruthMines.Results.LatticeSpectralCondition.Wilson.Incidence
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Free Wilson laws and the exact local equations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition.Wilson

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open MeasureTheory Filter
open scoped Topology ComplexOrder

/-- The product group of links on the whole infinite lattice is compact.
Normalize Haar on the whole group. -/
def configurations (N : ℕ) : TopologicalSpace.PositiveCompacts (InfiniteGaugeConfig N) where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

def reference (N : ℕ) := Measure.haarMeasure (configurations N)

instance (N : ℕ) : IsProbabilityMeasure (reference N) := ⟨Measure.haarMeasure_self⟩

instance (N : ℕ) : (reference N).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

/-- The finite set records interacting plaquettes. All other links still
carry their product Haar law. -/
def freeLaw (N : ℕ) (S : Finset Square) (β : ℝ) : ProbabilityMeasure (InfiniteGaugeConfig N) :=
  ⟨(reference N).tilted (logWeight S β), isProbabilityMeasure_tilted
    ((Real.continuous_exp.comp (continuous_logWeight S β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))⟩

variable {N : ℕ} {β : ℝ} {S : Finset Square}

theorem freeLaw_rp (i : Fin 3) (hS : S.image (fun p => p.reflected i) = S) (hβ : 0 ≤ β) :
    DiagonalRP i (freeLaw N S β : Measure (InfiniteGaugeConfig N)) := by
  intro F hF hd
  have hp := positive_logWeight (μ := reference N) S hS hβ F hF hd
  let Z := ∫ u, Real.exp (logWeight S β u) ∂reference N
  have hz : 0 ≤ Z := integral_nonneg fun u => Real.exp_nonneg _
  change 0 ≤ ∫ u, _ ∂(reference N).tilted (logWeight S β)
  rw [integral_tilted]
  simp_rw [div_eq_inv_mul, mul_smul, integral_smul, Complex.real_smul]
  rw [← Complex.real_smul]
  exact smul_nonneg (inv_nonneg.mpr hz) hp

theorem energy_continuous (β : ℝ) (e : LinkZ4) :
    Continuous (linkEnergy (N := N) β e) :=
  continuous_const.mul (continuous_finsetSum _ fun a _ => Incident.continuous_cost e a)

theorem freeLaw_equation (e : LinkZ4) (hS : incidentSet e ⊆ S) :
    SingleSiteEquation (sunHaar N) (linkEnergy β)
      (fun f => ∫ u, f u ∂(freeLaw N S β : Measure (InfiniteGaugeConfig N))) e := by
  intro F hF _
  refine integral_siteAverage_of_rotate (energy_continuous β e) (fun r Φ _ => ?_) hF
  let T (u : InfiniteGaugeConfig N) := Function.update u e (r * u e)
  let v : InfiniteGaugeConfig N := Pi.mulSingle e r
  have hT (u : InfiniteGaugeConfig N) : T u = v * u := by
    funext l
    by_cases h : l = e
    · subst l; simp [T, v]
    · simp [T, v, h, Pi.mulSingle_eq_of_ne]
  have he (u : InfiniteGaugeConfig N) : logWeight S β u - linkEnergy β e u =
      logWeight S β (T u) - linkEnergy β e (T u) :=
    logWeight_cancel e hS β u (T u) (fun l hl => (Function.update_of_ne hl _ _).symm)
  let Z := ∫ u, Real.exp (logWeight S β u) ∂reference N
  let g (u : InfiniteGaugeConfig N) :=
    (Real.exp (logWeight S β u) / Z) * (Real.exp (-linkEnergy β e u) * Φ u)
  change (∫ u, _ ∂(reference N).tilted (logWeight S β)) =
    ∫ u, _ ∂(reference N).tilted (logWeight S β)
  rw [integral_tilted, integral_tilted]
  refine Eq.trans ?_ (integral_mul_left_eq_self (μ := reference N) g v)
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  change Real.exp (logWeight S β u) / Z * (Real.exp (-linkEnergy β e u) * Φ (T u)) = g (v*u)
  rw [← hT]
  unfold g
  simp only [← mul_assoc, div_mul_eq_mul_div, ← Real.exp_add, ← sub_eq_add_neg, he u]

end TruthMines.LatticeSpectralCondition.Wilson
