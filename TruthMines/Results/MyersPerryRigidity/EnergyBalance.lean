module
public import TruthMines.Results.MyersPerryRigidity.HorizonFace
import Mathlib.Tactic.LinearCombination
public import TruthMines.Results.MyersPerryRigidity.TransportWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pass from the exact divergence balances to one-sided integrated estimates. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open UnadaptedReslicing MeasureTheory
namespace Multiplier

variable {m : Sym2Field5} {U : Set Vec5} {R σ μ ψ M w u G rhs : Scalar} {L : VecField5}

/-- Weighted by the metric density on a full stationary section. -/
def density (m : Sym2Field5) (u : Scalar) (X : Vec4) :=
  nativeMetricDensity5 m (embed04CLM X) * u (embed04CLM X)

def estimate (m : Sym2Field5) (U : Set Vec5) (G rhs : Scalar) : Prop :=
  IntegrableOn (density m G) (embed04CLM ⁻¹' U) ∧
    IntegrableOn (density m rhs) (embed04CLM ⁻¹' U) ∧
    (∫ X in embed04CLM ⁻¹' U, density m G X) ≤ ∫ X in embed04CLM ⁻¹' U, density m rhs X

/-- Only the squared source needs a separate integrability proof. The
defect is integrable by the divergence theorem. Drop nonnegative terms
before integrating, allowing support right up to a characteristic face. -/
theorem estimate_of_balance (h : Patch m U) (hb : balance m U R)
    (he : IntegrableOn (density m rhs) (embed04CLM ⁻¹' U)) (hc : ContinuousOn G U)
    (hle : ∀ x ∈ U, x 0 = 0 → 0 ≤ G x ∧ G x ≤ rhs x - R x) :
    estimate m U G rhs := by
  let S := embed04CLM ⁻¹' U
  have hm : MeasurableSet S := (h.ho.preimage embed04CLM.continuous).measurableSet
  have hg : ContinuousOn (density m G) S :=
    ((nativeMetricDensity_smooth5 h.hg h.hd).continuousOn.mul hc).comp
      embed04CLM.continuous.continuousOn (fun _ hx => hx)
  have hr : IntegrableOn (density m R) S := hb.1
  have hd : ∀ X ∈ S, 0 ≤ density m G X ∧ density m G X ≤ (density m rhs - density m R) X := by
    intro X hx
    have ht : embed04CLM X 0 = 0 := by rw [embed04CLM_apply]; rfl
    have hp := (nativeMetricDensity_pos5 (h.hd _ hx)).le
    obtain ⟨h₀,h₁⟩ := hle _ hx ht
    refine ⟨mul_nonneg hp h₀,?_⟩
    simp only [Pi.sub_apply,density,← mul_sub]
    exact mul_le_mul_of_nonneg_left h₁ hp
  have hi : IntegrableOn (density m G) S := by
    refine Integrable.mono' (he.sub hr) (hg.aestronglyMeasurable hm) ?_
    filter_upwards [ae_restrict_mem (μ := volume) hm] with X hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hd X hx).1]
    exact (hd X hx).2
  refine ⟨hi,he,(setIntegral_mono_on hi (he.sub hr) hm (fun X hx => (hd X hx).2)).trans ?_⟩
  have hz : (∫ X in S, density m R X) = 0 := hb.2
  simp only [Pi.sub_apply]
  rw [integral_sub he hr,hz,sub_zero]

def waveSource (m : Sym2Field5) (w u : Scalar) (x : Vec5) := (w x * scalarBox m u x)^2

def transportSource (L : VecField5) (w u : Scalar) (x : Vec5) := (w x * along L u x)^2

theorem wave_estimate (h : Patch m U) (hb : balance m U (defect m R σ μ ψ M w u))
    (he : IntegrableOn (density m (waveSource m w u)) (embed04CLM ⁻¹' U))
    (hc : ContinuousOn G U)
    (hle : ∀ x ∈ U, x 0 = 0 →
      let v := fun y => w y * u y
      0 ≤ G x ∧ G x ≤ principal m R σ μ v x + potential m R σ μ ψ M x * v x^2) :
    estimate m U G (waveSource m w u) := by
  apply estimate_of_balance h hb he hc
  intro x hx ht
  obtain ⟨hp,hs⟩ := hle x hx ht
  refine ⟨hp,hs.trans ?_⟩
  simp only [waveSource,defect,sub_sub_cancel]
  rw [add_assoc]
  exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem transport_estimate (h : Patch m U) (hb : balance m U (transportDefect m L R σ w u))
    (he : IntegrableOn (density m (transportSource L w u)) (embed04CLM ⁻¹' U))
    (hc : ContinuousOn G U)
    (hle : ∀ x ∈ U, x 0 = 0 →
      0 ≤ G x ∧ G x ≤ transportPotential m L R σ x * (w x * u x)^2) :
    estimate m U G (transportSource L w u) := by
  apply estimate_of_balance h hb he hc
  intro x hx ht
  obtain ⟨hp,hs⟩ := hle x hx ht
  refine ⟨hp,hs.trans ?_⟩
  simp only [transportSource,transportDefect,sub_sub_cancel]
  exact le_add_of_nonneg_left (sq_nonneg _)

end Multiplier

end TruthMines.Results.MyersPerryRigidity
