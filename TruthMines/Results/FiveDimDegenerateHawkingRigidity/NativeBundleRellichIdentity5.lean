/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBundleRellichFlux5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- The interior integrand of the exact metric-corrected multiplier.
The coefficients are evaluated in the real directional frame. -/
def nativeBundleRellichInterior4 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u w : E) (F z comm : ι→E)
    (b lam H dlam j dweight dmetric : ℝ) : ℝ :=
  (1/2:ℝ)*dmetric+(j/2+b)*(∑ i,⟪F i,z i⟫_ℝ)-
    (∑ i,⟪F i,comm i⟫_ℝ)+2*lam*⟪w,w⟫_ℝ+
    (dlam*H+lam*j-2*b*lam)*⟪u,w⟫_ℝ-
    ((dweight+j*lam^2*H)/2+b*(lam^2*H+dlam*H+lam*j))*⟪u,u⟫_ℝ

/-- The actual pointwise divergence-flux identity for the full
positive bundle fibre. Both fluxes are literal smooth vector fields,
so nothing about integration domains or unbounded adjoints is
postulated. The derivative and commutator terms are evaluated on
the true fields, prior to the lower radial cutoff. -/
theorem nativeBundleRellich_actual4 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ lam H : Vec4→ℝ} {M : Vec4→ι→ι→ℝ}
    {V : ι→Vec4→Vec4} {A : ι→Vec4→E→L[ℝ]E}
    {W : Vec4→Vec4} {K : Vec4→E→L[ℝ]E}
    {u : Vec4→E} {x : Vec4}
    (hμ : DifferentiableAt ℝ μ x) (hlam : DifferentiableAt ℝ lam x) (hH : DifferentiableAt ℝ H x)
    (hM : ∀ i j,DifferentiableAt ℝ (fun y=>M y i j) x) (hS : ∀ i j,M x i j=M x j i)
    (hV : ∀ i,DifferentiableAt ℝ (V i) x) (hW : DifferentiableAt ℝ W x)
    (hu : DifferentiableAt ℝ u x)
    (hz : ∀ i,DifferentiableAt ℝ (nativeBundleDirectional4 (V i) (A i) u) x)
    (hw : DifferentiableAt ℝ (nativeBundleDirectional4 W K u) x)
    (hA : ∀ i (p q : E),⟪A i x p,q⟫_ℝ+⟪p,A i x q⟫_ℝ=0)
    (hK : ∀ (p q : E),⟪K x p,q⟫_ℝ+⟪p,K x q⟫_ℝ=0)
    (hμ0 : μ x≠0) (b r : ℝ) :
    let z:=fun i=>nativeBundleDirectional4 (V i) (A i) u
    let w:=nativeBundleDirectional4 W K u
    let F:=nativeBundleMetricFlux4 M z
    let p:=nativeBundleDivergence4 μ V A F x
    let comm:=fun i=>nativeBundleDirectional4 (V i) (A i) w x-nativeBundleDirectional4 W K (z i) x
    let j:=nativeWeightedVectorDivergence4 μ W x
    let q:=fun y=>lam y^2*H y
    let dweight:=fderiv ℝ q x (W x)
    let dmetric:=∑ i,∑ k,fderiv ℝ (fun y=>M y i k) x (W x)*⟪z i x,z k x⟫_ℝ
    μ x*⟪p+(2*lam x) • w x+(lam x^2*H x+r*H x+lam x*j) • u x,w x-b • u x⟫_ℝ=
      nativeDivergence4 (fun y=>μ y • ∑ i,⟪F i y,w y-b • u y⟫_ℝ • V i y) x+
      (1/2:ℝ)*nativeDivergence4
        (fun y=>μ y • ((q y*⟪u y,u y⟫_ℝ-nativeBundleQuadratic4 M z y) • W y)) x+
      μ x*nativeBundleRellichInterior4 (u x) (w x) (fun i=>F i x) (fun i=>z i x) comm
        b (lam x) (H x) r j dweight dmetric := by
  intro z w F p comm j q dweight dmetric
  let v:=fun y=>w y-b • u y
  have hv : DifferentiableAt ℝ v x := hw.fun_sub
    (show DifferentiableAt ℝ (fun y=>b • u y) x from ((hasFDerivAt_const b x).smul hu.hasFDerivAt).differentiableAt)
  have hF (i : ι) : DifferentiableAt ℝ (F i) x :=
    DifferentiableAt.fun_sum fun k _=>(hM i k).smul (hz k)
  have hq : DifferentiableAt ℝ q x := (hlam.pow 2).fun_mul hH
  have hf := nativeBundleDivergence_inner4 μ V A F v hμ hV hF hv hμ0 hA
  have hvd (i : ι) : nativeBundleDirectional4 (V i) (A i) v x=
      nativeBundleDirectional4 W K (z i) x+comm i-b • z i x := by
    unfold v
    rw [nativeBundleDirectional_sub_const4 (V i) (A i) hu hw b]
    unfold comm z
    abel
  simp only [hvd] at hf
  have hQ := nativeBundleRellich_energy_flux4 K hμ hq hM hz hS hK hu hW hμ0
  change nativeDivergence4 (fun y=>μ y • ((q y*⟪u y,u y⟫_ℝ-nativeBundleQuadratic4 M z y) • W y)) x=
    μ x*(j*(lam x^2*H x*⟪u x,u x⟫_ℝ-∑ i,⟪F i x,z i x⟫_ℝ)+
      dweight*⟪u x,u x⟫_ℝ+2*(lam x^2*H x)*⟪u x,w x⟫_ℝ-
      (dmetric+2*∑ i,⟪F i x,nativeBundleDirectional4 W K (z i) x⟫_ℝ)) at hQ
  have h := metric_corrected_multiplier_pointwise p (u x) (w x) (fun i=>F i x)
    (fun i=>z i x) (fun i=>nativeBundleDirectional4 W K (z i) x) comm b (lam x) (H x) r j dweight dmetric
  change _=nativeDivergence4 (fun y=>μ y • ∑ i,⟪F i y,v y⟫_ℝ • V i y) x+_+_
  rw [hf,hQ,h]
  unfold nativeBundleRellichInterior4
  ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
