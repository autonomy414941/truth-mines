/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeHawkingShearExit5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BoostMetricQuotients5

@[expose] public noncomputable section

open Filter Function Matrix Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- Geometric exit of the actual prepared system's local field
vanishing theorem. All the reslicing, shear, quotient, preparation and
original-spacetime hypotheses are constructed from the frozen Claim 2.
The analytic argument supplied by the companion field-vanishing proof
is the only input beyond those of Claim 2. -/
theorem nativeHawking_claim2_of_vanishing5
    (hvan : ∀ {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ},
      (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) →
      (P : NativePreparedIK5 S g Ω₁ Ω₂) →
      Ω₁≠0 → Irrational (Ω₂/Ω₁) → IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂ →
      ∀ {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ},
      ContDiffOn ℝ ∞ A S.collarDomain5 →
      (∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5) →
      (∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z) →
      (∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=
        calR5 S g z*B i z) →
      ∃ r>0,r≤S.r₀/2 ∧ ∀ X∈nativeSignedShell4 S,|S.r_fn X|<r→nativePreparedFieldEnergy4 P X=0) :
    Claim.smooth_five_dim_subcritical_twist_degenerate_hawking_rigidity := by
  intro S g Ω₁ Ω₂ D hΩ hIrr hRes'
  obtain ⟨r₁,U,Φ,Ψ,hRes,hsub⟩ := hRes'
  let S₁ := hRes.affineInputShell
  let g₁ := pullbackSym2_5 Φ g
  have D₁ : FiveDimJetHorizonCollarData S₁ g₁ Ω₁ Ω₂ := hRes.affineInput_jet_data hΩ hIrr
  have hκ₁ : ∀ x∈S₁.horizonSet5,S₁.horizonSurfaceGravity5 g₁ x=0 := hRes.affineInput_pointwise_zero
  have hsub₁ : IsSubcriticalTwistHorizon5 S₁ g₁ Ω₁ Ω₂ := hRes.affineInput_subcritical hsub
  obtain ⟨Q,Dq,hsubQ,horth⟩ := exists_meridian_orthogonal_shear D₁ hΩ hIrr hκ₁ hsub₁
  let gq := Q.metric g₁
  have Dq' : FiveDimMeridianOrthogonalHorizonData S₁ gq Ω₁ Ω₂ := ⟨Dq,horth⟩
  have hκq : ∀ x∈S₁.horizonSet5,S₁.horizonSurfaceGravity5 gq x=0 := by
    intro x hx
    exact (Q.metric_surfaceGravity D₁.vacuum hx.1).trans (hκ₁ _ (Q.forward_horizon hx))
  obtain ⟨r₂,hr₂,hr₂le,⟨P⟩⟩ := exists_stationary_IK_preparation5 Dq'.toFiveDimJetHorizonCollarData
  let S₂ := S₁.restrictRadius r₂ hr₂ hr₂le
  have D₂ : FiveDimMeridianOrthogonalHorizonData S₂ gq Ω₁ Ω₂ :=
    nativeMeridian_restrict5 Dq' hκq r₂ hr₂ hr₂le
  have hκ₂ : ∀ x∈S₂.horizonSet5,S₂.horizonSurfaceGravity5 gq x=0 := by
    intro x hx
    exact hκq x ((S₁.restrictRadius_horizonSet5 r₂ hr₂ hr₂le) ▸ hx)
  obtain ⟨A,B,hAs,hBs,hA,hB⟩ := exists_smooth_boost_metric_quotients5 D₂ hκ₂
  have hsub₂ : IsSubcriticalTwistHorizon5 S₂ gq Ω₁ Ω₂ :=
    nativeSubcritical_restrict5 hsubQ r₂ hr₂ hr₂le
  obtain ⟨r,hr,hrle,hE⟩ := hvan D₂ P hΩ hIrr hsub₂ hAs hBs hA hB
  have hr₂' : r≤r₂ := by
    change r≤r₂/2 at hrle
    linarith
  have hr₁' : r≤r₁ := hr₂'.trans hr₂le
  have hK₂ := nativePrepared_adapted_killing5 D₂ P hE
  have hKq : IsKillingField5 horizonNullGen5 gq (S₁.subcollarSet5 r) := by
    intro x hx i j
    exact hK₂ x ⟨⟨hx.1,hx.2.trans_le hr₂'⟩,hx.2⟩ i j
  have hK₁ := nativeShear_killing_exit5 Q D₁ hKq
  have hK : IsKillingField5 horizonNullGen5 g₁ (S.subcollarSet5 r) := by
    intro x hx i j
    exact hK₁ x ⟨⟨hx.1,hx.2.trans_le hr₁'⟩,hx.2⟩ i j
  exact unadapted_hawking_rigidity_of_adapted_killing_K5 D hΩ hIrr hRes hr hr₁' hK

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
