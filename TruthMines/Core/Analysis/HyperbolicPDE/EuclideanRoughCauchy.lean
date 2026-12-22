module

public import TruthMines.Core.Analysis.HyperbolicPDE.EuclideanSobolevGraph
public import TruthMines.Core.Analysis.HyperbolicPDE.EuclideanRoughForms
public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyCoordinates
import TruthMines.Core.Analysis.HyperbolicPDE.CauchySpacetime

/-!
# The physical H¹ × L² Cauchy theorem for spatially rough anisotropic waves
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory TemperedDistribution FourierTransform
open scoped SchwartzMap BesselPotentialSpace
open TruthMines.Core.Analysis.HyperbolicPDE.Variational TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave.Rough
attribute [local instance] TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave.realBessel TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave.realBesselTower
attribute [local instance] TruthMines.Core.Analysis.HyperbolicPDE.Variational.weakDualNorm TruthMines.Core.Analysis.HyperbolicPDE.Variational.weakDualSpace TruthMines.Core.Analysis.HyperbolicPDE.Variational.waveFormNorm TruthMines.Core.Analysis.HyperbolicPDE.Variational.waveFormSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ} {s t : ℝ}

private theorem waveOnGraph {B₀:Type*} [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
    (e:Fin n→E) (L:B₀ ≃L[ℝ] energyDomain e) (st:s<t)
    (G:PrincipalForms (V:=energyDomain e) (H:=Pivot E) (value e) s t) :
    TruthMines.Core.Analysis.HyperbolicPDE.Variational.Coordinates.TransportSpec (B:=B₀) (V:=energyDomain e) (H:=Pivot E)
      (value e) L s t st G := by
  exact @TruthMines.Core.Analysis.HyperbolicPDE.Variational.Coordinates.waveTransport B₀ (energyDomain e) (Pivot E)
    (inferInstanceAs (NormedAddCommGroup B₀)) (inferInstanceAs (NormedSpace ℝ B₀))
    (inferInstanceAs (NormedAddCommGroup (energyDomain e)))
    (inferInstanceAs (InnerProductSpace ℝ (energyDomain e)))
    (inferInstanceAs (CompleteSpace (energyDomain e)))
    (inferInstanceAs (NormedAddCommGroup (Pivot E)))
    (inferInstanceAs (InnerProductSpace ℝ (Pivot E)))
    (inferInstanceAs (CompleteSpace (Pivot E)))
    (value e) (value_injective e) (value_dense e) L s t st G

set_option maxHeartbeats 600000 in
/-- Closed-slab Euclidean strong Cauchy theory with arbitrary spatially measurable,
uniformly elliptic non-diagonal stiffness and positive varying density, C¹ as L∞
families in time, for native Bessel H¹ data and true spatial L² body forces. -/
def roughEuclideanWaveCauchy (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ {n : ℕ} {s t : ℝ} (b : OrthonormalBasis (Fin n) ℝ E) (st : s < t) (M : Medium E n s t),
    let e:=fun i=>b i
    let L := besselEnergyGraph b
    ∃ (S:(BesselPotentialSpace E ℂ 1 2 × Pivot E × TimeL2 (Pivot E) s t) →L[ℝ]
          C(Icc s t,BesselPotentialSpace E ℂ 1 2) × C(Icc s t,Pivot E)),
      (∀u,(value e (L u):𝓢'(E,ℂ))=u.toDistr) ∧
      ∀ (u₀:BesselPotentialSpace E ℂ 1 2) (w₀:Pivot E) (f:TimeL2 (Pivot E) s t),
        let pair:=S (u₀,w₀,f)
        let U:=IccExtend st.le (fun a=>pair.1 a)
        let W:=IccExtend st.le (fun a=>pair.2 a)
        U s=u₀ ∧ W s=w₀ ∧
        (∀ (u:TimeL2 (energyDomain e) s t) (w:TimeL2 (Pivot E) s t),
          IsEnergySolution (M.forms e) (L u₀) w₀ f u w ↔
          (⇑u =ᵐ[slab s t] fun r=>L (U r)) ∧ (⇑w =ᵐ[slab s t] W)) ∧
        (∀r∈Icc s t,HasDerivWithinAt (fun q=>value e (L (U q))) (W r) (Icc s t) r) ∧
        ∀ a∈Icc s t,∀ z∈Icc s t,
          physicalEnergy M e z (L (U z)) (W z) - physicalEnergy M e a (L (U a)) (W a) =
            ∫r in a..z,physicalPower M e r (L (U r)) (W r) (f r)

set_option maxHeartbeats 600000 in
/-- Strong, physically realized Cauchy evolution in a rough anisotropic medium. -/
theorem roughEuclideanWaveCauchy_holds : roughEuclideanWaveCauchy E := by
  intro n s t b st M
  let e:=fun i:Fin n=>b i
  let L := besselEnergyGraph b
  let G := M.forms e
  have result := waveOnGraph (B₀:=BesselPotentialSpace E ℂ 1 2) (E:=E) (s:=s) (t:=t) e L st G
  obtain ⟨S,solution⟩ := result
  refine ⟨S, besselEnergyGraph_value b, ?_⟩
  intro u₀ w₀ f
  obtain ⟨hu,hw,hsol,velocity,work⟩ := solution u₀ w₀ f
  refine ⟨hu,hw,hsol,velocity,?_⟩
  intro a ha z hz
  dsimp only [G] at work
  simpa only [mass_pair,stiffness_pair,massRate_pair,stiffnessRate_pair,physicalEnergy,physicalPower,L2.inner_def] using work a ha z hz

/-- Interior momentum conservation in the spatial integral formulation. This tests
with any energy-space function and a compactly supported scalar time factor. -/
theorem Medium.weak_momentum (M : Medium E n s t) (e : Fin n → E)
    {u₀ : energyDomain e} {w₀ : Pivot E} {f w : TimeL2 (Pivot E) s t}
    {u : TimeL2 (energyDomain e) s t} (h : IsEnergySolution (M.forms e) u₀ w₀ f u w)
    (q : energyDomain e) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hsupp : tsupport η ⊆ Ioo s t) :
    let mass (r : ℝ) := ∫ x, M.rho r x * inner ℝ ((w r) x) (value e q x)
    let spatial (r : ℝ) := ∫ x, ∑ i, ∑ j, M.A r i j x *
      inner ℝ ((gradient e (u r) i) x) ((gradient e q j) x)
    let load (r : ℝ) := ∫ x, inner ℝ ((f r) x) (value e q x)
    Integrable (fun r => deriv η r * mass r) ∧
      Integrable (fun r => η r * (spatial r - load r)) ∧
      (∫ r, deriv η r * mass r) = ∫ r, η r * (spatial r - load r) := by
  simpa only [Medium.mass_pairing, Medium.stiffness_pairing, L2.inner_def]
    using energySolution_separated h q hη hsupp

end TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave.Rough
