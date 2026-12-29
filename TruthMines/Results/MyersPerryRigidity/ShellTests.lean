module
public import TruthMines.Results.MyersPerryRigidity.ZeroExtension
public import TruthMines.Results.MyersPerryRigidity.Carleman
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.Ring

/-! Discharge the current and source hypotheses on full shells.
At the null face u only needs a signed quotient by s^(n+3) for the
chosen integer n. On a regular shell it is zero near both edges. -/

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

variable {m : Sym2Field5} {V U : Set Vec5} {s f u R γ : Scalar} {L : VecField5}

namespace Horizon

theorem test_data (h : Side m V U s)
    (hk : IsCompact (closure (embed04CLM ⁻¹' U)))
    (hi : closure (embed04CLM ⁻¹' U) ⊆ embed04CLM ⁻¹' V)
    (hf : ContDiffOn ℝ ∞ f V) (hl : ContDiffOn ℝ ∞ L V)
    (hb : cutoffBoundary U s u) {n : ℕ} (hu : HasPower V U s (n+3) u) :
    let w := logPower s n
    let v := fun x => w x * u x
    testData m U (current m s (sigma s n) (psi m s f n) (massTerm s f n) v)
        (waveSource m w u) ∧
    testData m U (transportCurrent m L s (sigma s n) v) (transportSource L w u) := by
  intro w v
  have hv := conjugated_power h hu
  have hb' := hb.product w
  obtain ⟨hw,ht⟩ := source_powers h hl hu
  exact ⟨testData_of_powers h hk hi (current_power h hf hv _) (hb'.wave _ _ _ _ _)
      (hw.lower h (by decide)),
    testData_of_powers h hk hi (fun i => (transport_power h hl hv n i).lower h (by decide))
      (hb'.transport _ _ _ _) (ht.lower h (by decide))⟩

end Horizon

namespace Regular

theorem test_data (h : Patch m V) (ho : IsOpen U) (huv : U ⊆ V)
    (hk : IsCompact (closure (embed04CLM ⁻¹' U)))
    (hi : closure (embed04CLM ⁻¹' U) ⊆ embed04CLM ⁻¹' V)
    (hr : ContDiffOn ℝ ∞ R V) (hg : ContDiffOn ℝ ∞ γ V) (hl : ContDiffOn ℝ ∞ L V)
    (hb : cutoffBoundary U (fun _ => 1) u) (hu : ContDiffOn ℝ ∞ u V) (β l : ℝ) :
    let w := weight R β l
    let v := fun x => w x * u x
    testData m U (current m R (sigma R β l) (psi m R γ β l) (massTerm m R γ β l) v)
        (waveSource m w u) ∧
    testData m U (transportCurrent m L R (sigma R β l) v) (transportSource L w u) := by
  intro w v
  have hs : Side m V U (fun _ => 1) :=
    ⟨h,contDiffOn_const,ho,huv,fun _ _ => one_pos⟩
  have hp {q : Scalar} (hq : ContDiffOn ℝ ∞ q V) : HasPower V U (fun _ => 1) 3 q :=
    ⟨_,hq,fun _ _ => by simp⟩
  have hw := cd_weight hr β l
  have hv : ContDiffOn ℝ ∞ v V := hw.mul hu
  have hσ := cd_sigma hr β l
  have hj := cd_current h hr hσ (cd_psi h hr hg β l) (cd_massTerm h hr hg β l) hv
  have hb' := hb.product w
  constructor
  · apply testData_of_powers hs hk hi (fun i => hp (hj i)) (hb'.wave _ _ _ _ _)
    exact HasPower.smooth ((hw.mul (cd_box h hu)).pow 2)
  · apply testData_of_powers hs hk hi _ (hb'.transport _ _ _ _)
    · exact HasPower.smooth ((hw.mul (Transport.cd_along h hl hu)).pow 2)
    exact fun i => hp ((hv.mul hv).mul (cd_driftFlux h hl hr hσ i))

end Regular

end Multiplier

end TruthMines.Results.MyersPerryRigidity
