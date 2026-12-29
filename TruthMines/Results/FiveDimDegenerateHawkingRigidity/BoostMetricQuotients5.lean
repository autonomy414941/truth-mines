/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.CalibratedBoostFrame5

@[expose] public noncomputable section

open Filter Finset Set Function Matrix
open scoped ContDiff InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- The genuine smooth positive spatial level projections, with no
choice of polar frame. -/
def boostTangentVec5 (S : CompactT2HorizonShell3) (i : Fin 4) (x : Vec5) : Vec5 :=
  embed4_5 0 (S.tangentProj4 (proj4 x) (basisVec4 i))

lemma boostTangentVec5_smooth (S : CompactT2HorizonShell3) (i : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (boostTangentVec5 S i) S.collarDomain5 := by
  have hP : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => S.tangentProj4 q (basisVec4 i)) S.U_shell := by
    simp_rw [←tangentProj4CLM_apply]
    exact (tangentProj4CLM_smooth S).clm_apply contDiffOn_const
  have hproj : ContDiff ℝ (⊤ : ℕ∞) proj4 := contDiff_proj4
  have hsp : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S.tangentProj4 (proj4 x) (basisVec4 i)) S.collarDomain5 :=
    hP.comp hproj.contDiffOn (fun _ hx => hx)
  exact contDiff_embed4_5.comp_contDiffOn (contDiffOn_const.prodMk hsp)

lemma boostTangentVec5_time_zero (S : CompactT2HorizonShell3) (i : Fin 4) (x : Vec5) :
    boostTangentVec5 S i x 0=0 := rfl

lemma boostTangentVec5_normal_zero (S : CompactT2HorizonShell3) (i : Fin 4) {x : Vec5}
    (hx : x∈S.collarDomain5) :
    ⟪S.gradR4 (proj4 x),proj4 (boostTangentVec5 S i x)⟫_ℝ=0 := by
  unfold boostTangentVec5
  rw [proj4_embed4_5]
  exact S.inner_gradR4_tangentProj4 hx _

/-- The degenerate lapse and mixed tangent components have their true
first and second order zero factors. Thus the boosted coefficients
extend smoothly without division by a potentially vanishing axis
radius or any additional regularity assumptions. -/
theorem exists_smooth_boost_metric_quotients5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (hκ : ∀ x∈S.horizonSet5,S.horizonSurfaceGravity5 g x=0) :
    ∃ A : Vec5→ℝ,∃ B : Fin 4→Vec5→ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) A S.collarDomain5 ∧
      (∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (B i) S.collarDomain5) ∧
      (∀ x∈S.collarDomain5,g x 0 0=(calR5 S g x)^2*A x) ∧
      ∀ i x,x∈S.collarDomain5→
        bilinForm5 (g x) (horizonNullGen5 x) (boostTangentVec5 S i x)=
          calR5 S g x*B i x := by
  have hflat : ∀ k<2,∀ x∈S.horizonSet5,
      ((TruthMines.Results.FiveDimDegenerateHawkingRigidity.radialDeriv5 S)^[k] (fun x=>g x 0 0)) x=0 := by
    intro k hk x hx
    have hk' : k=0 ∨ k=1 := by omega
    rcases hk' with rfl|rfl
    · simpa [quadForm5,bilinForm5,horizonNullGen5,basisVec5,EuclideanSpace.single,Fin.sum_univ_five]
        using D.horizon_generator_null x hx
    · have h := hκ x hx
      change S.radialDeriv5 (fun x=>g x 0 0) x=0
      unfold CompactT2HorizonShell3.horizonSurfaceGravity5 at h
      change -(1/2:ℝ)*S.radialDeriv5 (fun x=>g x 0 0) x=0 at h
      linarith only [h]
  obtain ⟨A,hA,hAeq⟩ := exists_smooth_calR5_pow_quotient D 2 (D.vacuum.smooth 0 0) hflat
  have hB (i : Fin 4) :
      ∃ B : Vec5→ℝ,ContDiffOn ℝ (⊤ : ℕ∞) B S.collarDomain5 ∧
        ∀ x∈S.collarDomain5,
          bilinForm5 (g x) (horizonNullGen5 x) (boostTangentVec5 S i x)=calR5 S g x*B x := by
    let F := fun x => bilinForm5 (g x) (horizonNullGen5 x) (boostTangentVec5 S i x)
    have he : F=fun x => ∑ j : Fin 5,g x 0 j*boostTangentVec5 S i x j := by
      funext x
      simp [F,bilinForm5,horizonNullGen5,basisVec5,EuclideanSpace.single,Fin.sum_univ_five]
    have hF : ContDiffOn ℝ (⊤ : ℕ∞) F S.collarDomain5 := by
      rw [he]
      exact ContDiffOn.sum fun j _ => (D.vacuum.smooth 0 j).mul
        ((proj5CLM j).contDiff.comp_contDiffOn (boostTangentVec5_smooth S i))
    have hFflat : ∀ k<1,∀ x∈S.horizonSet5,
        ((TruthMines.Results.FiveDimDegenerateHawkingRigidity.radialDeriv5 S)^[k] F) x=0 := by
      intro k hk x hx
      have : k=0 := by omega
      subst k
      exact D.horizon_null_normal _ hx (boostTangentVec5 S i x) (boostTangentVec5_time_zero S i x)
        (boostTangentVec5_normal_zero S i hx.1)
    obtain ⟨B,hB,hBeq⟩ := exists_smooth_calR5_pow_quotient D 1 hF hFflat
    exact ⟨B,hB,fun x hx => by simpa only [pow_one] using hBeq x hx⟩
  choose B hBsm hBeq using hB
  exact ⟨A,B,hA,hBsm,hAeq,fun i x hx => hBeq i x hx⟩

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
