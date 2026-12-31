/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicWeightedWaveIdentity
import Mathlib.Tactic.NoncommRing

/-!
# Integrated radial multiplier and commutator completion

The auxiliary multiplier is the same logarithmic slope as enters
the conjugated operator. Keeping the full squared symmetric
piece, shifted by this multiplier, avoids loss at the small
regularized radial derivative. This is an actual integrated
identity; the leading sign and variable-coefficient estimates
are applied to its principal energies afterwards.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma bilinear_shifted_square {F:Type*} [AddCommGroup F] [Module ℝ F]
    (B:F→ₗ[ℝ] F→ₗ[ℝ] ℝ) (hB:∀ f g,B f g=B g f)
    (f a:F) :
    B f f=B (f+a) (f+a)-2*B f a-B a a := by
  simp only [map_add,LinearMap.add_apply]
  rw [hB a f]
  ring

/-- Apply the proved operator-ring commutator to the differential
endomorphisms of the genuine cylindrical test domain. -/
theorem cylCarleman_operator_commutator {P:ℝ}
    (μ:E→ℝ) (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    (X:E→E) (hX:∀ i,CylCoeff P (fun z=>X z i))
    (J:MetricField) (hJ:∀ i j,CylCoeff P (fun z=>J z i j))
    (hs:∀ z,(J z).IsSymm)
    (a:E→ℝ) (ha:CylCoeff P a)
    (hflux:∀ z,cylFlux J a z=0)
    (hflux1:∀ z,cylFlux J (cylDirection X a) z=0) :
    let Dm:=cylSkewEnd μ hμ hpos X hX
    let H:=cylDivergenceEnd μ hμ hpos J hJ
    let A0:=cylMultiplicationEnd a ha
    let A1:=cylMultiplicationEnd (cylDirection X a) (ha.direction hX)
    let A2:=cylMultiplicationEnd (cylDirection X (cylDirection X a)) ((ha.direction hX).direction hX)
    let A3:=cylMultiplicationEnd (cylDirection X (cylDirection X (cylDirection X a)))
      (((ha.direction hX).direction hX).direction hX)
    let S:=Dm^2+H+A0^2
    let T:= -2*A0*Dm-A1
    S*T-T*S= -4*Dm*A1*Dm-A3+4*A0^2*A1+2*A0*(Dm*H-H*Dm) := by
  intro Dm H A0 A1 A2 A3 S T
  exact subsonicWave_commutator Dm H A0 A1 A2 A3
    (cylSkewEnd_mul μ hμ hpos X hX a ha)
    (cylSkewEnd_mul μ hμ hpos X hX _ (ha.direction hX))
    (cylSkewEnd_mul μ hμ hpos X hX _ ((ha.direction hX).direction hX))
    (cylDivergenceEnd_mul μ hμ hpos J hJ hs a ha hflux)
    (cylDivergenceEnd_mul μ hμ hpos J hJ hs _ (ha.direction hX) hflux1)
    (cylMultiplicationEnd_comm _ _ (ha.direction hX) ha)

/-- The literal skew square multiplier paired in the true integral,
with the derivative of the radial multiplier retained. -/
lemma cylPair_radial_square_multiplier {P:ℝ} (hP:0<P)
    {μ:E→ℝ} (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    {X:E→E} (hX:∀ i,CylCoeff P (fun z=>X z i))
    {a:E→ℝ} (ha:CylCoeff P a) (u:CylTestFn P) :
    let B:=cylWeightedPair μ hμ
    let Dm:=cylSkewEnd μ hμ hpos X hX
    let A0:=cylMultiplicationEnd a ha
    let A1:=cylMultiplicationEnd (cylDirection X a) (ha.direction hX)
    B (Dm (Dm u)) (A0 u) =
      -cylMass P μ a (Dm u)-B (Dm u) (A1 u) := by
  intro B Dm A0 A1
  have hC : Dm (A0 u)=A0 (Dm u)+A1 u :=
    congrArg (fun L:Module.End ℝ (CylTestFn P)=>L u) (cylSkewEnd_mul μ hμ hpos X hX a ha)
  rw [show B (Dm (Dm u)) (A0 u)= -B (Dm u) (Dm (A0 u)) from
    cylWeightedPair_skew hP μ hμ hpos X hX _ _,hC,map_add]
  have hmass:B (Dm u) (A0 (Dm u))=cylMass P μ a (Dm u) := by
    change cylPair P μ (Dm u) (fun z=>a z*Dm u z)=_
    rw [←cylPair_mul_left_transfer,cylPair_mul_mass]
  rw [hmass]
  ring

/-- The full, signed commutator pairing, including the density
potential, with no operator-domain approximation. -/
theorem cylCarleman_commutator_pair {P:ℝ} (hP:0<P)
    (μ:E→ℝ) (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    (X:E→E) (hX:∀ i,CylCoeff P (fun z=>X z i))
    (J:MetricField) (hJ:∀ i j,CylCoeff P (fun z=>J z i j))
    (hs:∀ z,(J z).IsSymm)
    (a:E→ℝ) (ha:CylCoeff P a)
    (hflux:∀ z,cylFlux J a z=0)
    (hflux1:∀ z,cylFlux J (cylDirection X a) z=0)
    (hfluxL:∀ z,cylFlux (cylPrincipalLie X J) a z=0)
    (u:CylTestFn P) :
    let B:=cylWeightedPair μ hμ
    let Dm:=cylSkewEnd μ hμ hpos X hX
    let H:=cylDivergenceEnd μ hμ hpos J hJ
    let a1:=cylDirection X a
    let a3:=cylDirection X (cylDirection X a1)
    let A0:=cylMultiplicationEnd a ha
    let A1:=cylMultiplicationEnd a1 (ha.direction hX)
    let S:=Dm^2+H+A0^2
    let T:= -2*A0*Dm-A1
    B ((S*T-T*S) u) u=
      4*cylMass P μ a1 (Dm u)-cylMass P μ a3 u+
      4*cylMass P μ (fun z=>a z^2*a1 z) u-
      2*cylPrincipalEnergy P μ a (cylPrincipalLie X J) u-
      2*cylMass P μ (fun z=>a z*cylDivergenceOperator μ J (cylHalfDiv μ X) z) u := by
  intro B Dm H a1 a3 A0 A1 S T
  let A3:=cylMultiplicationEnd a3 (((ha.direction hX).direction hX).direction hX)
  have hOp:S*T-T*S= -4*Dm*A1*Dm-A3+4*A0^2*A1+2*A0*(Dm*H-H*Dm) :=
    cylCarleman_operator_commutator μ hμ hpos X hX J hJ hs a ha hflux hflux1
  have hD : B (Dm (A1 (Dm u))) u= -cylMass P μ a1 (Dm u) := by
    rw [show B (Dm (A1 (Dm u))) u= -B (A1 (Dm u)) (Dm u) from
      cylWeightedPair_skew hP μ hμ hpos X hX _ _]
    exact congrArg Neg.neg (cylPair_mul_mass P μ a1 (Dm u))
  have h3 : B (A3 u) u=cylMass P μ a3 u :=
    cylPair_mul_mass P μ a3 u
  have hA : B (A0 (A0 (A1 u))) u=cylMass P μ (fun z=>a z^2*a1 z) u := by
    change cylPair P μ (fun z=>a z*(a z*(a1 z*u z))) u=_
    rw [show (fun z=>a z*(a z*(a1 z*u z)))=(fun z=>(a z^2*a1 z)*u z) by
      funext z;ring,cylPair_mul_mass]
  have hL : B (A0 (Dm (H u)-H (Dm u))) u=
      -cylPrincipalEnergy P μ a (cylPrincipalLie X J) u-
      cylMass P μ (fun z=>a z*cylDivergenceOperator μ J (cylHalfDiv μ X) z) u :=
    cylPair_skew_commutator hP hμ hpos hX hJ hs ha hfluxL (cylTestFn_property u)
  have hexpand {R:Type} [Ring R] (D A K H Z:R):
      -4*D*K*D-Z+4*A^2*K+2*A*(D*H-H*D)=
      -(D*K*D+D*K*D+D*K*D+D*K*D)-Z+
      (A*A*K+A*A*K+A*A*K+A*A*K)+(A*(D*H-H*D)+A*(D*H-H*D)) := by
    noncomm_ring
  have he : S*T-T*S=
      -(Dm*A1*Dm+Dm*A1*Dm+Dm*A1*Dm+Dm*A1*Dm)-A3+
      (A0*A0*A1+A0*A0*A1+A0*A0*A1+A0*A0*A1)+
      (A0*(Dm*H-H*Dm)+A0*(Dm*H-H*Dm)) := by
    exact hOp.trans (hexpand Dm A0 A1 H A3)
  rw [he]
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.neg_apply,Module.End.mul_apply,
    map_add,map_sub,map_neg,hD,h3,hA]
  simp only [map_sub,LinearMap.sub_apply] at hL
  linarith only [hL]

/-- The full conjugated-square inequality with the added multiplier
square. All remaining mixed terms are explicit true principal
forms, ready for the pointwise leading and perturbation estimates. -/
theorem cylCarleman_shifted_lower {P:ℝ} (hP:0<P)
    (μ:E→ℝ) (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    (X:E→E) (hX:∀ i,CylCoeff P (fun z=>X z i))
    (J:MetricField) (hJ:∀ i j,CylCoeff P (fun z=>J z i j)) (hs:∀ z,(J z).IsSymm)
    (a:E→ℝ) (ha:CylCoeff P a)
    (hflux:∀ z,cylFlux J a z=0)
    (hflux1:∀ z,cylFlux J (cylDirection X a) z=0)
    (hfluxL:∀ z,cylFlux (cylPrincipalLie X J) a z=0)
    (u:CylTestFn P) :
    let B:=cylWeightedPair μ hμ
    let Dm:=cylSkewEnd μ hμ hpos X hX
    let H:=cylDivergenceEnd μ hμ hpos J hJ
    let a1:=cylDirection X a
    let a3:=cylDirection X (cylDirection X a1)
    let A0:=cylMultiplicationEnd a ha
    let A1:=cylMultiplicationEnd a1 (ha.direction hX)
    let S:=Dm^2+H+A0^2
    let T:= -2*A0*Dm-A1
    4*cylMass P μ a1 (Dm u)+2*cylMass P μ a (Dm u)+2*B (Dm u) (A1 u)
      -cylMass P μ a3 u+4*cylMass P μ (fun z=>a z^2*a1 z) u
      -2*cylPrincipalEnergy P μ a (cylPrincipalLie X J) u
      -2*cylMass P μ (fun z=>a z*cylDivergenceOperator μ J (cylHalfDiv μ X) z) u
      +2*cylPrincipalEnergy P μ a J u-2*cylMass P μ (fun z=>a z^3) u-
      cylMass P μ (fun z=>a z^2) u ≤ B ((S+T) u) ((S+T) u) := by
  intro B Dm H a1 a3 A0 A1 S T
  have hC:=cylCarleman_commutator_pair hP μ hμ hpos X hX J hJ hs a ha hflux hflux1 hfluxL u
  have hSq:=cylCarleman_square_identity hP μ hμ hpos X hX J hJ hs a ha u
  have hrad:=cylPair_radial_square_multiplier hP hμ hpos hX ha u
  have hH : B (H u) (A0 u)=-cylPrincipalEnergy P μ a J u :=
    cylPair_divergence_multiplier hP hμ hpos hJ hs ha hflux (cylTestFn_property u)
  have hA : B (A0 (A0 u)) (A0 u)=cylMass P μ (fun z=>a z^3) u := by
    change cylPair P μ (fun z=>a z*(a z*u z)) (fun z=>a z*u z)=_
    rw [←cylPair_mul_left_transfer]
    rw [show (fun z=>a z*(a z*(a z*u z)))=(fun z=>a z^3*u z) by funext z;ring,cylPair_mul_mass]
  have hAA : B (A0 u) (A0 u)=cylMass P μ (fun z=>a z^2) u := by
    change cylPair P μ (fun z=>a z*u z) (fun z=>a z*u z)=_
    rw [←cylPair_mul_left_transfer]
    rw [show (fun z=>a z*(a z*u z))=(fun z=>a z^2*u z) by funext z;ring,cylPair_mul_mass]
  have hM : B (S u) (A0 u) =
      -cylMass P μ a (Dm u)-B (Dm u) (A1 u)-cylPrincipalEnergy P μ a J u+
        cylMass P μ (fun z=>a z^3) u := by
    change B ((Dm^2+H+A0^2) u) (A0 u)=_
    simp only [pow_two,LinearMap.add_apply,Module.End.mul_apply,map_add]
    rw [hrad,hH,hA]
    ring
  have hShift:=bilinear_shifted_square B (cylWeightedPair_symm μ hμ) (S u) (A0 u)
  have hnonneg:=cylWeightedPair_self_nonneg μ hμ (fun z=>(hpos z).le) (S u+A0 u)
  have hT:=cylWeightedPair_self_nonneg μ hμ (fun z=>(hpos z).le) (T u)
  change B ((S+T) u) ((S+T) u)=B (S u) (S u)+B (T u) (T u)+B ((S*T-T*S) u) u at hSq
  rw [hShift,hM,hAA] at hSq
  change B ((S*T-T*S) u) u= _ at hC
  rw [hC] at hSq
  linarith only [hSq,hnonneg,hT]

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
