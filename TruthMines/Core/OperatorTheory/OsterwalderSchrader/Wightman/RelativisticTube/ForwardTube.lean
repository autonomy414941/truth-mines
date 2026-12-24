module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube.ForwardConeChart

/-! The canonical holomorphic Fourier--Laplace function on the whole
relativistic forward tube, with no choice of distributional extension
or momentum cutoffs in the resulting value. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Complex Function
open scoped Topology BigOperators ContDiff SchwartzMap InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube

def ForwardConeChart.packet {k : ℕ} (C : ForwardConeChart k)
    (w : ComplexGaps k) : 𝓢(Flat (k+1),ℂ) :=
  localLaplacePacket (complexPhase k) C.cutoff C.cutoff_growth C.O
    C.A C.a C.a_pos C.margin w

theorem ForwardConeChart.packet_apply {k : ℕ} (C : ForwardConeChart k)
    {w : ComplexGaps k} (hw : w∈C.O) (p : Flat (k+1)) :
    C.packet w p=C.cutoff p*Complex.exp (complexPhase k w p) := by
  classical
  exact localLaplacePacket_eval (complexPhase k) C.cutoff C.cutoff_growth C.O C.A C.a C.a_pos C.margin hw p

theorem momentumConstraint_vanishing {T : TimeTubeFamily} {U : DistributionFamily}
    (hU : FourierLaplaceBoundary T U) (hSpec : DistributionSpectrum U)
    (hCov : ∀ (g : Poincare) (n : ℕ) (f : Test n),U n (actTest g n f)=U n f)
    (k : ℕ) (i : Option (Fin k)) :
    Distribution.IsVanishingOn (flatMomentumDistribution U (k+1)) (momentumConstraint k i)ᶜ := by
  cases i with
  | none => exact flat_fourier_total_vanishing hU hCov _ (by omega)
  | some i => exact flat_fourier_suffix_after_vanishing hU hSpec _ _ (by omega) (by omega)

theorem ForwardConeChart.remove_cutoff {k : ℕ} (C : ForwardConeChart k)
    (D : 𝓢(Flat (k+1),ℂ)→L[ℂ]ℂ)
    (hD : ∀ i,Distribution.IsVanishingOn D (momentumConstraint k i)ᶜ)
    (f : 𝓢(Flat (k+1),ℂ)) :
    D (SchwartzMap.smulLeftCLM ℂ C.cutoff f)=D f :=
  product_cutoff_preserves_distribution D Finset.univ (momentumConstraint k) C.factor
    (fun i _=>C.growth i) (fun i _=>hD i) (fun i _=>C.one_near i) f

/-- The genuine total/suffix support constraints remove *either*
chart's product cutoff even when applied to the other's full
Schwartz packet. The local holomorphic values therefore coincide. -/
theorem ForwardConeChart.eval_eq {k : ℕ} (C C' : ForwardConeChart k)
    (D : 𝓢(Flat (k+1),ℂ)→L[ℂ]ℂ)
    (hD : ∀ i,Distribution.IsVanishingOn D (momentumConstraint k i)ᶜ)
    {w : ComplexGaps k} (hw : w∈C.O) (hw' : w∈C'.O) :
    D (C.packet w)=D (C'.packet w) := by
  rw [← C'.remove_cutoff D hD (C.packet w),←C.remove_cutoff D hD (C'.packet w)]
  congr 1
  ext p
  rw [SchwartzMap.smulLeftCLM_apply_apply C'.cutoff_growth,
    SchwartzMap.smulLeftCLM_apply_apply C.cutoff_growth,C.packet_apply hw,C'.packet_apply hw']
  simp only [smul_eq_mul]
  ring

/-- The Fourier--Laplace function of the actual flattened absolute
Wightman distribution, evaluated in physical consecutive complex
coordinates. The formula outside the tube is irrelevant. -/
def relativisticTubeValue (U : DistributionFamily) (k : ℕ) (w : ComplexGaps k) : ℂ := by
  classical
  exact if hw : w∈forwardTube k then
    flatMomentumDistribution U (k+1) ((Classical.choose (exists_forwardConeChart hw)).packet w)
  else 0

theorem relativisticTubeValue_eq_chart {T : TimeTubeFamily} {U : DistributionFamily}
    (hU : FourierLaplaceBoundary T U) (hSpec : DistributionSpectrum U)
    (hCov : ∀ (g : Poincare) (n : ℕ) (f : Test n),U n (actTest g n f)=U n f)
    {k : ℕ} {w : ComplexGaps k} (hw : w∈forwardTube k)
    (C : ForwardConeChart k) (hwC : w∈C.O) :
    relativisticTubeValue U k w=flatMomentumDistribution U (k+1) (C.packet w) := by
  classical
  rw [relativisticTubeValue,dif_pos hw]
  exact (Classical.choose (exists_forwardConeChart hw)).eval_eq C _
    (momentumConstraint_vanishing hU hSpec hCov k) (Classical.choose_spec (exists_forwardConeChart hw)) hwC

/-- The full-dimensional, jointly holomorphic Wightman forward tube.
All imaginary consecutive four-vectors lie in the open physical
Lorentz cone; there is no restriction to imaginary time axes. -/
theorem relativisticTubeValue_holomorphic {T : TimeTubeFamily} {U : DistributionFamily}
    (hU : FourierLaplaceBoundary T U) (hSpec : DistributionSpectrum U)
    (hCov : ∀ (g : Poincare) (n : ℕ) (f : Test n),U n (actTest g n f)=U n f) (k : ℕ) :
    DifferentiableOn ℂ (relativisticTubeValue U k) (forwardTube k) := by
  intro w hw
  obtain ⟨C,hC⟩ := exists_forwardConeChart hw
  have h := localLaplace_differentiableOn (complexPhase k) (complexPhase_complex k)
    (flatMomentumDistribution U (k+1)) C.cutoff C.cutoff_growth C.O C.isOpen_O
      C.A C.a C.a_pos C.margin
  have h' : DifferentiableAt ℂ (fun z=>flatMomentumDistribution U (k+1) (C.packet z)) w :=
    (h w hC).differentiableAt (C.isOpen_O.mem_nhds hC)
  have he : relativisticTubeValue U k=ᶠ[𝓝 w] fun z=>flatMomentumDistribution U (k+1) (C.packet z) := by
    filter_upwards [C.isOpen_O.mem_nhds hC,(forwardTube_isOpen k).mem_nhds hw] with z hzC hz
    exact relativisticTubeValue_eq_chart hU hSpec hCov hz C hzC
  exact (h'.congr_of_eventuallyEq he).differentiableWithinAt

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube
