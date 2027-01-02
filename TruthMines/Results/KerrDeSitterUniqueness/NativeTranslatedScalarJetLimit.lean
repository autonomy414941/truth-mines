/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedCylinderSmoothLimit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteTrialResidualJets
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRetainedDiskScaling
public import TruthMines.Results.KerrDeSitterUniqueness.NativeBlowupFields
import Mathlib.Tactic

/-! The actual Euclidean scalar two-jets on the translated strip.
The nonlinear jet operations use the already verified product-
coordinate local jet limit, transferred by the genuine linear
packing and its inverse. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.FiniteTrialResidualJets

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem packed_first_jet {f:E₂→ℝ}{z:E₂}(hf:ContDiffAt ℝ ∞ f z)(i:Fin 2):
    orbD i (f∘microscopicEuclidean) (euclideanPlane z)=partialDeriv i f z:=by
  have hd:DifferentiableAt ℝ f (microscopicEuclidean (euclideanPlane z)):=by
    rw [microscopicEuclidean_leftInv]
    exact hf.differentiableAt (by simp)
  simpa only [microscopicEuclidean_leftInv] using retainedPacked_orbD_at hd i

private theorem packed_second_jet {f:E₂→ℝ}{z:E₂}(hf:ContDiffAt ℝ ∞ f z)(i j:Fin 2):
    orbD i (orbD j (f∘microscopicEuclidean)) (euclideanPlane z)=
      partialDeriv i (partialDeriv j f) z:=by
  let p:=euclideanPlane z
  have hp:microscopicEuclidean p=z:=microscopicEuclidean_leftInv z
  have h1:ContDiffAt ℝ 1 f (microscopicEuclidean p):=by rw [hp];exact hf.of_le (by simp)
  have E:orbD j (f∘microscopicEuclidean)=ᶠ[𝓝 p]partialDeriv j f∘microscopicEuclidean:=by
    have hE:∀ᶠ w in 𝓝 (microscopicEuclidean p),ContDiffAt ℝ 1 f w:=h1.eventually (by norm_num)
    filter_upwards [microscopicEuclidean_smooth.continuous.continuousAt.tendsto.eventually hE] with w hw
    exact retainedPacked_orbD_at (hw.differentiableAt (by norm_num)) j
  have hd:ContDiffAt ℝ ∞ (partialDeriv j f) z:=
    (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have he:orbD i (orbD j (f∘microscopicEuclidean)) p=
      orbD i (partialDeriv j f∘microscopicEuclidean) p:=by
    unfold orbD
    rw [E.fderiv_eq]
  rw [he,packed_first_jet hd i]

private theorem physical_second_iterated {f:E₂→ℝ}{z:E₂}
    (hf:ContDiffAt ℝ ∞ f z)(i j:Fin 2):
    iteratedFDeriv ℝ 2 f z ![stdBasis i,stdBasis j]=partialDeriv i (partialDeriv j f) z:=by
  rw [iteratedFDeriv_two_apply]
  unfold partialDeriv
  rw [fderiv_clm_apply ((hf.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp))
    (differentiableAt_const (stdBasis j))]
  simp [ContinuousLinearMap.flip_apply]

/-- A genuine pointwise smooth scalar two-jet limit, with the
coordinate jet representation used only through the invertible
packed meridian map. -/
structure PhysicalScalarJetsAt (u:ℕ→E₂→ℝ)(f:E₂→ℝ)(z:E₂):Prop where
  regular:∀n,ContDiffAt ℝ ∞ (u n) z
  limit_regular:ContDiffAt ℝ ∞ f z
  packed:LocalOrbitJetLimit (fun n=>u n∘microscopicEuclidean)
    (f∘microscopicEuclidean) (euclideanPlane z)

namespace PhysicalScalarJetsAt
variable {u v:ℕ→E₂→ℝ}{f g:E₂→ℝ}{z:E₂}

theorem of_iterated (hu:∀n,ContDiffAt ℝ ∞ (u n) z)(hf:ContDiffAt ℝ ∞ f z)
    (hv:Tendsto (fun n=>u n z) atTop (𝓝 (f z)))
    (hjet:∀k:ℕ,Tendsto (fun n=>iteratedFDeriv ℝ k (u n) z) atTop
      (𝓝 (iteratedFDeriv ℝ k f z))):PhysicalScalarJetsAt u f z:=by
  have hs(q:E₂→ℝ)(hq:ContDiffAt ℝ ∞ q z):
      ContDiffAt ℝ 2 (q∘microscopicEuclidean) (euclideanPlane z):=by
    have hq':ContDiffAt ℝ ∞ q (microscopicEuclidean (euclideanPlane z)):=by
      rw [microscopicEuclidean_leftInv];exact hq
    exact (hq'.comp _ microscopicEuclidean_smooth.contDiffAt).of_le (by simp)
  refine ⟨hu,hf,⟨fun n=>hs (u n) (hu n),hs f hf,?_,?_,?_⟩⟩
  · simpa only [Function.comp_apply,microscopicEuclidean_leftInv] using hv
  · intro i
    have H: Tendsto (fun n=>iteratedFDeriv ℝ 1 (u n) z (fun _=>stdBasis i)) atTop
        (𝓝 (iteratedFDeriv ℝ 1 f z (fun _=>stdBasis i))):=
      (continuous_eval_const (fun _:Fin 1=>stdBasis i)).continuousAt.tendsto.comp (hjet 1)
    simp_rw [packed_first_jet (hu _) i,packed_first_jet hf i]
    simpa only [iteratedFDeriv_one_apply,partialDeriv] using H
  · intro i j
    have H:Tendsto (fun n=>iteratedFDeriv ℝ 2 (u n) z ![stdBasis i,stdBasis j]) atTop
        (𝓝 (iteratedFDeriv ℝ 2 f z ![stdBasis i,stdBasis j])):=
      (continuous_eval_const (![stdBasis i,stdBasis j]:Fin 2→E₂)).continuousAt.tendsto.comp (hjet 2)
    simp_rw [packed_second_jet (hu _) i j,packed_second_jet hf i j]
    simpa only [physical_second_iterated (hu _) i j,physical_second_iterated hf i j] using H

theorem fixed (hf:ContDiffAt ℝ ∞ f z):PhysicalScalarJetsAt (fun _=>f) f z:=
  of_iterated (fun _=>hf) hf tendsto_const_nhds (fun _=>tendsto_const_nhds)

theorem value (h:PhysicalScalarJetsAt u f z):
    Tendsto (fun n=>u n z) atTop (𝓝 (f z)):=by
  simpa only [Function.comp_apply,microscopicEuclidean_leftInv] using h.packed.value

theorem first (h:PhysicalScalarJetsAt u f z)(i:Fin 2):
    Tendsto (fun n=>partialDeriv i (u n) z) atTop (𝓝 (partialDeriv i f z)):=by
  simpa only [packed_first_jet (h.regular _) i,packed_first_jet h.limit_regular i] using h.packed.first i

theorem second (h:PhysicalScalarJetsAt u f z)(i j:Fin 2):
    Tendsto (fun n=>partialDeriv i (partialDeriv j (u n)) z) atTop
      (𝓝 (partialDeriv i (partialDeriv j f) z)):=by
  simpa only [packed_second_jet (h.regular _) i j,packed_second_jet h.limit_regular i j] using
    h.packed.second i j

theorem lap_limit (h:PhysicalScalarJetsAt u f z):
    Tendsto (fun n=>Δ (u n) z) atTop (𝓝 (Δ f z)):=by
  simp_rw [euclidean_laplacian_eq_partial_sum (h.regular _),euclidean_laplacian_eq_partial_sum h.limit_regular,
    Fin.sum_univ_two]
  exact (h.second 0 0).add (h.second 1 1)

theorem dot_limit (h:PhysicalScalarJetsAt u f z)(k:PhysicalScalarJetsAt v g z):
    Tendsto (fun n=>physicalGradientDot (u n) (v n) z) atTop (𝓝 (physicalGradientDot f g z)):=by
  simp only [physicalGradientDot,Fin.sum_univ_two]
  exact ((h.first 0).mul (k.first 0)).add ((h.first 1).mul (k.first 1))

theorem add (h:PhysicalScalarJetsAt u f z)(k:PhysicalScalarJetsAt v g z):
    PhysicalScalarJetsAt (fun n x=>u n x+v n x) (fun x=>f x+g x) z:=
  ⟨fun n=>(h.regular n).add (k.regular n),h.limit_regular.add k.limit_regular,h.packed.add k.packed⟩

theorem mul (h:PhysicalScalarJetsAt u f z)(k:PhysicalScalarJetsAt v g z):
    PhysicalScalarJetsAt (fun n x=>u n x*v n x) (fun x=>f x*g x) z:=
  ⟨fun n=>(h.regular n).mul (k.regular n),h.limit_regular.mul k.limit_regular,h.packed.mul k.packed⟩

theorem log (h:PhysicalScalarJetsAt u f z)(hn:∀n,u n z≠0)(hf:f z≠0):
    PhysicalScalarJetsAt (fun n x=>Real.log (u n x)) (fun x=>Real.log (f x)) z:=by
  refine ⟨fun n=>(h.regular n).log (hn n),h.limit_regular.log hf,?_⟩
  exact h.packed.log (fun n=>by simpa only [Function.comp_apply,microscopicEuclidean_leftInv] using hn n)
    (by simpa only [Function.comp_apply,microscopicEuclidean_leftInv] using hf)

end PhysicalScalarJetsAt

/-- The literal planar semilinear system in the physical variables.
The positive density is not log-normalized in these equations. -/
def translatedScalarSystemAt (Λ:ℝ)(ρ p q Y:E₂→ℝ)(z:E₂):Prop:=
  let V:=Λ*Real.exp (2*(q z-p z))
  let E:=∑ i:Fin 2,(hyperbolicZ p Y i z)^2
  Δ ρ z= -2*V*ρ z ∧
  Δ p z= -physicalGradientDot ρ p z/ρ z-2*E-V ∧
  Δ q z= -physicalGradientDot p p z-E-V ∧
  Δ Y z= -physicalGradientDot ρ Y z/ρ z+4*physicalGradientDot p Y z

/-- The exact four equations are closed under the actual scalar
two-jet limits at a principal point with positive limiting density. -/
theorem translatedScalarSystemAt_of_jetLimit (Λ:ℝ)
    {ρn pn qn Yn:ℕ→E₂→ℝ}{ρ p q Y:E₂→ℝ}{z:E₂}
    (hρ:PhysicalScalarJetsAt ρn ρ z)(hp:PhysicalScalarJetsAt pn p z)
    (hq:PhysicalScalarJetsAt qn q z)(hY:PhysicalScalarJetsAt Yn Y z)
    (hpos:0<ρ z)(hEq:∀ᶠ n in atTop,translatedScalarSystemAt Λ (ρn n) (pn n) (qn n) (Yn n) z):
    translatedScalarSystemAt Λ ρ p q Y z:=by
  let V(n:ℕ):ℝ:=Λ*Real.exp (2*(qn n z-pn n z))
  let V0:ℝ:=Λ*Real.exp (2*(q z-p z))
  let E(n:ℕ):ℝ:=∑i:Fin 2,(hyperbolicZ (pn n) (Yn n) i z)^2
  let E0:ℝ:=∑i:Fin 2,(hyperbolicZ p Y i z)^2
  have hV:Tendsto V atTop (𝓝 V0):=
    ((Real.continuous_exp.continuousAt.tendsto.comp ((hq.value.sub hp.value).const_mul 2))).const_mul Λ
  have hZ(i:Fin 2):Tendsto (fun n=>hyperbolicZ (pn n) (Yn n) i z) atTop (𝓝 (hyperbolicZ p Y i z)):=by
    unfold hyperbolicZ
    exact (((Real.continuous_exp.continuousAt.tendsto.comp (hp.value.const_mul (-2))).const_mul (1/2:ℝ))).mul (hY.first i)
  have hE:Tendsto E atTop (𝓝 E0):=by
    simp only [E,E0,Fin.sum_univ_two]
    exact ((hZ 0).pow 2).add ((hZ 1).pow 2)
  have hD:=((hρ.dot_limit hp).div hρ.value hpos.ne')
  have hDp:=hp.dot_limit hp
  have hDY:=((hρ.dot_limit hY).div hρ.value hpos.ne')
  have hDYp:=hp.dot_limit hY
  have hEq':∀ᶠ n in atTop,Δ (ρn n) z= -2*V n*ρn n z ∧
      Δ (pn n) z= -physicalGradientDot (ρn n) (pn n) z/ρn n z-2*E n-V n ∧
      Δ (qn n) z= -physicalGradientDot (pn n) (pn n) z-E n-V n ∧
      Δ (Yn n) z= -physicalGradientDot (ρn n) (Yn n) z/ρn n z+4*physicalGradientDot (pn n) (Yn n) z:=hEq
  change Δ ρ z= -2*V0*ρ z∧Δ p z= -physicalGradientDot ρ p z/ρ z-2*E0-V0∧
    Δ q z= -physicalGradientDot p p z-E0-V0∧Δ Y z= -physicalGradientDot ρ Y z/ρ z+4*physicalGradientDot p Y z
  refine ⟨tendsto_nhds_unique hρ.lap_limit
    (((hV.const_mul (-2)).mul hρ.value).congr' (hEq'.mono fun _ h=>h.1.symm)),?_,?_,?_⟩
  · have H:=((hD.neg.sub (hE.const_mul 2)).sub hV)
    have H':Tendsto (fun n=>-physicalGradientDot (ρn n) (pn n) z/ρn n z-2*E n-V n) atTop
        (𝓝 (-physicalGradientDot ρ p z/ρ z-2*E0-V0)):=by simpa only [neg_div,Pi.div_apply] using H
    exact tendsto_nhds_unique hp.lap_limit (H'.congr' (hEq'.mono fun _ h=>h.2.1.symm))
  · exact tendsto_nhds_unique hq.lap_limit
      ((hDp.neg.sub hE |>.sub hV).congr' (hEq'.mono fun _ h=>h.2.2.1.symm))
  · have H:=hDY.neg.add (hDYp.const_mul 4)
    have H':Tendsto (fun n=>-physicalGradientDot (ρn n) (Yn n) z/ρn n z+4*physicalGradientDot (pn n) (Yn n) z)
      atTop (𝓝 (-physicalGradientDot ρ Y z/ρ z+4*physicalGradientDot p Y z)):=by
      simpa only [neg_div,Pi.div_apply] using H
    exact tendsto_nhds_unique hY.lap_limit (H'.congr' (hEq'.mono fun _ h=>h.2.2.2.symm))

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
