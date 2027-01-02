/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualLocalWindowSourceAlgebra
import Mathlib.Tactic

/-! One quantitative coupled gain from the true scalar equations.
Each scalar promoter is the actual local strong Poisson promotion
at a fixed radius; the chart-specific Laplacian is discharged
separately. Normal derivatives are never divided by zero. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Topology ContDiff NNReal ENNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- An absent normal quotient is the literal zero field. An
active one has its actual factor identity and is continuous. -/
def WindowNormalQuotientOn (i:Option (Fin 2))(u h:E₂→ℝ)(r:ℝ):Prop:=
  match i with
  | none => h=fun _=>0
  | some j => ContinuousOn h (ball 0 r)∧∀x∈ball (0:E₂) r,partialDeriv j u x=x j*h x

theorem WindowNormalQuotientOn.rep {m:ℕ}{α:ℝ≥0}{i:Option (Fin 2)}{u h:E₂→ℝ}
    {r b b' N:ℝ}(H:WindowNormalQuotientOn i u h r)(hα:0<α)(hα₁:α≤1)
    (hbr:b≤r)(hb':b'<b)(hN:0≤N)(hu:LocalWindowHolderRep (m+2) α u b N):
    LocalWindowHolderRep m α h b' (2*N):=by
  cases i with
  | none =>
    have Hz:h=fun _=>0:=H
    subst h
    refine ⟨0,?_,by simp;positivity⟩
    intro x _;rfl
  | some j =>
    have H':ContinuousOn h (ball (0:E₂) r)∧∀x∈ball (0:E₂) r,partialDeriv j u x=x j*h x:=H
    exact hu.normalDerivativeQuotient hα hα₁ hb' j
      (H'.1.mono (ball_subset_ball hbr)) (fun x hx=>H'.2 x (ball_subset_ball hbr hx))

/-- The actual quantitative scalar promotion on a fixed signed
window. It is supplied by the strong equation and actual radial
lift (or planar identities), not by an assumption about the
regularity of the unknown. -/
def LocalWindowPoissonPromoter (m:ℕ)(α:ℝ≥0)(u f:E₂→ℝ)(r C:ℝ):Prop:=
  ∀N M:ℝ,LocalWindowHolderRep (m+1) α u r N→LocalWindowHolderRep m α f r M→
    LocalWindowHolderRep (m+2) α u (r/8) (C*(N+M))

def unitWindowPotential (Λ:ℝ)(σ:E₂→ℝ)(x:E₂):ℝ:=2*Λ*Real.exp (2*σ x)

structure WindowGainPromoters (m:ℕ)(α:ℝ≥0)(Λ:ℝ)(axial:Bool)(i:Fin 2)
    (q v z σ hq hv hX hY:E₂→ℝ)(r Cq Cv Cz Cs:ℝ):Prop where
  density:LocalWindowPoissonPromoter m α q (fun x=> -(unitWindowPotential Λ σ x)*q x) (r/2) Cq
  axialField:LocalWindowPoissonPromoter m α v
    (unitWindowRegularLogSource false q v (unitWindowPotential Λ σ)
      (unitWindowKineticSource axial i v z) hq) (r/32) Cv
  twist:LocalWindowPoissonPromoter m α z (unitWindowFourthTwistSource q v z hq hv) (r/512) Cz
  sigma:LocalWindowPoissonPromoter m α σ
    (unitWindowConformalSource v (fun x=>Real.log (q x)-v x)
      (unitWindowKineticSource axial i v z) hX hY) (r/8192) Cs

/-- A single gain chooses every bound before the original fields.
The four promotions occur in the order density, axial field,
twist, conformal field. The higher density and axial jets supply
their actual normal quotients, and the higher complementary log
is computed only after both have been promoted. -/
theorem physicalWindow_H_gain (m:ℕ){α:ℝ≥0}(hα:0<α)(hα₁:α≤1)
    {Λ r N a b Cq Cv Cz Cs:ℝ}(hr:0<r)(hr1:r≤1/16)(hN:0≤N)(ha:0<a)
    (hCq:0≤Cq)(hCv:0≤Cv)(hCz:0≤Cz)(hCs:0≤Cs)
    (axial:Bool)(i:Fin 2)(ix iy:Option (Fin 2)):
    ∃N'≥0,∀(q v z σ hq hv hX hY:E₂→ℝ),
      PhysicalWindowHolderData (m+1) α q v z σ r N a b→
      WindowNormalQuotientOn (if axial then some i else none) q hq r→
      WindowNormalQuotientOn (if axial then some i else none) v hv r→
      WindowNormalQuotientOn ix v hX r→
      WindowNormalQuotientOn iy (fun x=>Real.log (q x)-v x) hY r→
      WindowGainPromoters m α Λ axial i q v z σ hq hv hX hY r Cq Cv Cz Cs→
      PhysicalWindowHolderData (m+2) α q v z σ (r/65536) N' a b:=by
  obtain ⟨NP,hNP,HP⟩:=unitWindow_local_potential_sources_uniform (m:=m) hα₁ Λ hN
  obtain ⟨NT,hNT,HT⟩:=unitWindow_local_kinetic_source_uniform (m:=m) hα₁ axial i hN
  let Nq:=Cq*(N+NP)
  have hNq:0≤Nq:=by dsimp[Nq];positivity
  let Bv:=max N (max NP (max NT (2*Nq)))
  have hBv:0≤Bv:=hN.trans (le_max_left _ _)
  obtain ⟨NFv,hNFv,HFv⟩:=unitWindow_local_regular_log_source_uniform (m:=m) hα₁ false ha hBv
  let Nv:=Cv*(N+NFv)
  have hNv:0≤Nv:=by dsimp[Nv];positivity
  let Bz:=max N (max (2*Nq) (2*Nv))
  have hBz:0≤Bz:=hN.trans (le_max_left _ _)
  obtain ⟨NFz,hNFz,HFz⟩:=unitWindow_local_fourth_twist_source_uniform (m:=m) hα₁ ha hBz
  let Nz:=Cz*(N+NFz)
  have hNz:0≤Nz:=by dsimp[Nz];positivity
  obtain ⟨Nl,hNl,HL⟩:=exists_localWindowHolderRep_logSub_uniform (m:=m+2) (b:=b)
    (by omega) hα₁ ha hNq hNv
  let Bs:=max (2*Nv) (max (2*Nl) NT)
  have hBs:0≤Bs:=(by positivity:0≤2*Nv).trans (le_max_left _ _)
  obtain ⟨NFs,hNFs,HFs⟩:=unitWindow_local_conformal_source_uniform (m:=m) hα₁ hBs
  let Ns:=Cs*(N+NFs)
  have hNs:0≤Ns:=by dsimp[Ns];positivity
  let N':=max Nq (max Nv (max Nz Ns))
  have hN':0≤N':=hNq.trans (le_max_left _ _)
  refine ⟨N',hN',?_⟩
  intro q v z σ hq hv hX hY H hqn hvn hXn hYn P
  let Q:=unitWindowPotential Λ σ
  let T:=unitWindowKineticSource axial i v z
  let ell:=fun x=>Real.log (q x)-v x
  obtain ⟨HQ,HFq⟩:=HP q σ r (r/2) (by linarith only [hr]) H.density_rep H.sigma_rep
  have HTr:=HT v z r (r/2) (by linarith only [hr]) (by linarith only [hr1]) H.axial_rep H.twist_rep
  have hqNew:LocalWindowHolderRep (m+2) α q (r/16) Nq:=by
    have J:=P.density N NP (H.density_rep.mono (by linarith only [hr]) le_rfl) HFq
    simpa [Nq,show r/2/8=r/16 by ring] using J
  have hqRep:=hqn.rep hα hα₁ (by linarith only [hr]:r/16≤r)
    (by linarith only [hr]:r/32<r/16) hNq hqNew
  have hBvN:N≤Bv:=le_max_left _ _
  have hBvP:NP≤Bv:=(le_max_left _ _).trans (le_max_right _ _)
  have hBvT:NT≤Bv:=(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBvq:2*Nq≤Bv:=(le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hposv(x:E₂)(hx:x∈closedBall (0:E₂) (r/32)):a≤q x:=
    (H.density_range x (closedBall_subset_closedBall (by linarith only [hr]) hx)).1
  have HFv' := HFv q v Q T hq r (r/32) (by linarith only [hr])
    (H.density_rep.mono le_rfl hBvN) (H.axial_rep.mono le_rfl hBvN)
    (HQ.mono (by linarith only [hr]) hBvP) (HTr.mono (by linarith only [hr]) hBvT)
    (hqRep.mono le_rfl hBvq) hposv
  have hvNew:LocalWindowHolderRep (m+2) α v (r/256) Nv:=by
    have J:=P.axialField N NFv (H.axial_rep.mono (by linarith only [hr]) le_rfl) HFv'
    simpa [Nv,show r/32/8=r/256 by ring] using J
  have hvRep:=hvn.rep hα hα₁ (by linarith only [hr]:r/256≤r)
    (by linarith only [hr]:r/512<r/256) hNv hvNew
  have hBzN:N≤Bz:=le_max_left _ _
  have hBzq:2*Nq≤Bz:=(le_max_left _ _).trans (le_max_right _ _)
  have hBzv:2*Nv≤Bz:=(le_max_right _ _).trans (le_max_right _ _)
  have hposz(x:E₂)(hx:x∈closedBall (0:E₂) (r/512)):a≤q x:=
    (H.density_range x (closedBall_subset_closedBall (by linarith only [hr]) hx)).1
  have HFz':=HFz q v z hq hv r (r/512) (by linarith only [hr])
    (H.density_rep.mono le_rfl hBzN) (H.axial_rep.mono le_rfl hBzN) (H.twist_rep.mono le_rfl hBzN)
    (hqRep.mono (by linarith only [hr]) hBzq) (hvRep.mono le_rfl hBzv) hposz
  have hzNew:LocalWindowHolderRep (m+2) α z (r/4096) Nz:=by
    have J:=P.twist N NFz (H.twist_rep.mono (by linarith only [hr]) le_rfl) HFz'
    simpa [Nz,show r/512/8=r/4096 by ring] using J
  have hposl(x:E₂)(hx:x∈closedBall (0:E₂) (r/256)):q x∈Icc a b:=
    H.density_range x (closedBall_subset_closedBall (by linarith only [hr]) hx)
  have hlNew:LocalWindowHolderRep (m+2) α ell (r/256) Nl:=
    HL q v (r/256) (hqNew.mono (by linarith only [hr]) le_rfl) hvNew hposl
  have hXRep:=hXn.rep hα hα₁ (by linarith only [hr]:r/256≤r)
    (by linarith only [hr]:r/8192<r/256) hNv hvNew
  have hYRep:=hYn.rep hα hα₁ (by linarith only [hr]:r/256≤r)
    (by linarith only [hr]:r/8192<r/256) hNl hlNew
  have hBsv:2*Nv≤Bs:=le_max_left _ _
  have hBsl:2*Nl≤Bs:=(le_max_left _ _).trans (le_max_right _ _)
  have hBsT:NT≤Bs:=(le_max_right _ _).trans (le_max_right _ _)
  have HFs':=HFs v ell T hX hY (r/256) (r/8192) (by linarith only [hr])
    ((hvNew.lower (show m+1≤m+2 by omega) hα₁).mono le_rfl hBsv)
    ((hlNew.lower (show m+1≤m+2 by omega) hα₁).mono le_rfl hBsl)
    (HTr.mono (by linarith only [hr]) hBsT)
    (hXRep.mono le_rfl hBsv) (hYRep.mono le_rfl hBsl)
  have hsNew:LocalWindowHolderRep (m+2) α σ (r/65536) Ns:=by
    have J:=P.sigma N NFs (H.sigma_rep.mono (by linarith only [hr]) le_rfl) HFs'
    simpa [Ns,show r/8192/8=r/65536 by ring] using J
  exact ⟨fun x hx=>H.density_range x (closedBall_subset_closedBall (by linarith only [hr]) hx),
    hqNew.mono (by linarith only [hr]) (le_max_left _ _),
    hvNew.mono (by linarith only [hr]) ((le_max_left _ _).trans (le_max_right _ _)),
    hzNew.mono (by linarith only [hr]) ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    hsNew.mono le_rfl ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
