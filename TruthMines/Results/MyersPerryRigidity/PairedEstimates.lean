module
public import TruthMines.Results.MyersPerryRigidity.EnergyBalance
import Mathlib.Tactic.LinearCombination
public import TruthMines.Results.MyersPerryRigidity.TimeInvariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Combine the stationary flux and the two integrated bounds on a common section. -/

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

variable {m : Sym2Field5} {U V : Set Vec5} {L : VecField5}
  {R σ μ ψ M w u a b c : Scalar}

theorem Patch.restrict (h : Patch m V) (ho : IsOpen U) (hi : U ⊆ V) : Patch m U :=
  ⟨ho,fun i j => (h.hg i j).mono hi,fun x hx => h.hs x (hi hx),fun x hx => h.hd x (hi hx)⟩

theorem continuous_vector (h : Patch m U) (hu : ContDiffOn ℝ ∞ u U) :
    ContinuousOn (vector m u) U := by
  have hg : ContinuousOn (grad m u) U :=
    continuousOn_pi.mpr fun i => (cd_grad h hu i).continuousOn
  exact coords.symm.continuous.comp_continuousOn hg

def waveEnergy (m : Sym2Field5) (a b v : Scalar) : Scalar :=
  fun x => a x * ‖vector m v x‖^2 + b x * v x^2

def transportEnergy (c v : Scalar) : Scalar := fun x => c x * v x^2

/-- Only the current extension and the weighted squared source need
boundary estimates. The unknown energy is integrable by domination. -/
def testData (m : Sym2Field5) (U : Set Vec5) (J : Current) (rhs : Scalar) : Prop :=
  ContDiff ℝ 1 (extension U J) ∧ HasCompactSupport (extension U J) ∧
    IntegrableOn (density m rhs) (embed04CLM ⁻¹' U)

/-- The test scalar may differ for the two estimates. -/
def estimates (m : Sym2Field5) (U : Set Vec5) (L : VecField5)
    (R σ ψ M w a b c : Scalar) : Prop :=
  ∀ u : Scalar, ContDiffOn ℝ ∞ u U → TimeInvariant U u →
    let v := fun x => w x * u x
    (testData m U (current m R σ ψ M v) (waveSource m w u) →
      estimate m U (waveEnergy m a b v) (waveSource m w u)) ∧
    (testData m U (transportCurrent m L R σ v) (transportSource L w u) →
      estimate m U (transportEnergy c v) (transportSource L w u))

theorem estimates_of_bounds (h : Patch m U) (ht : TimeInvariant U m)
    (hl : ContDiffOn ℝ ∞ L U) (htl : TimeInvariant U L)
    (hr : ContDiffOn ℝ ∞ R U) (htr : TimeInvariant U R)
    (hs : ContDiffOn ℝ ∞ σ U) (hts : TimeInvariant U σ)
    (hp : ContDiffOn ℝ ∞ ψ U) (htp : TimeInvariant U ψ)
    (hm : ContDiffOn ℝ ∞ M U) (htm : TimeInvariant U M)
    (hw : ContDiffOn ℝ ∞ w U) (htw : TimeInvariant U w)
    (he : weightLaw U w σ R)
    (hsplit : ∀ x ∈ U, μ x = ψ x + divY m R σ x ∧ M x = σ x^2 * pair m R R x + μ x)
    (hreg : (embed04CLM ⁻¹' U)ᶜ ⊆ closure (interior (embed04CLM ⁻¹' U)ᶜ))
    (ha : ContinuousOn a U) (hb : ContinuousOn b U) (hc : ContinuousOn c U)
    (hbound : ∀ x ∈ U, x 0 = 0 →
      0 ≤ a x ∧ 0 ≤ b x ∧ 0 ≤ c x ∧ c x ≤ transportPotential m L R σ x ∧
      ∀ v : Scalar, pderiv5 0 v x = 0 → waveEnergy m a b v x ≤
        principal m R σ μ v x + potential m R σ μ ψ M x * v x^2) :
    estimates m U L R σ ψ M w a b c := by
  intro u hu htu v
  have hv : ContDiffOn ℝ ∞ v U := hw.mul hu
  have htv : TimeInvariant U v := htw.mul htu
  constructor
  · rintro ⟨hJ,hK,hi⟩
    have hj := ht.wave htr hts htp htm htv h.ho
    have hd := integrated_wave h hr hs hp hm hw hu he (fun x hx => (hsplit x hx).1)
      (fun x hx => (hsplit x hx).2) hreg (fun x hx t => congrFun (hj x hx t) 0) hJ hK
    apply wave_estimate h hd hi
    · exact (ha.mul ((continuous_vector h hv).norm.pow 2)).add (hb.mul (hv.continuousOn.pow 2))
    intro x hx hx0
    obtain ⟨h₁,h₂,_,_,h₃⟩ := hbound x hx hx0
    exact ⟨add_nonneg (mul_nonneg h₁ (sq_nonneg _)) (mul_nonneg h₂ (sq_nonneg _)),
      h₃ v (time_deriv (diff h hx hv) (htv x hx))⟩
  · rintro ⟨hJ,hK,hi⟩
    have hj := ht.transport htl htr hts htv h.ho
    have hd := integrated_transport h hl hr hs hw hu he hreg
      (fun x hx t => congrFun (hj x hx t) 0) hJ hK
    apply transport_estimate h hd hi
    · exact hc.mul (hv.continuousOn.pow 2)
    intro x hx hx0
    obtain ⟨_,_,h₁,h₂,_⟩ := hbound x hx hx0
    exact ⟨mul_nonneg h₁ (sq_nonneg _),mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)⟩

end Multiplier

end TruthMines.Results.MyersPerryRigidity
