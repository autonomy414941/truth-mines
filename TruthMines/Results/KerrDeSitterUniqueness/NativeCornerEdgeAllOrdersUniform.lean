/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEdgeAllOrdersActual
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSequentialUniformMoments

/-! # Uniform actual edge moments for the fixed class -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private structure EdgeMomentInput (Λ r0 δ B d Mmax:ℝ) where
  S : Space
  T : GlobalTwist S
  t : ℝ
  lambdaEq : S.Λ=Λ
  radiusLe : r0≤S.μ*Real.pi/2
  collar : ∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B
  normalization : nativePolarNormalization S T r0 δ B d≤Mmax

/-- The actual all-order edge estimates are uniform on the fixed class
far down the logarithmic cylinder, for each of the finitely many charts. -/
theorem nativeCornerMatchedEdge_all_orders_uniform {Λ r0 δ B d Mmax k:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(hk:0<k)
    (left north upper:Bool):
    ∃tmin≥2,∃r∈Ioo (0:ℝ) (Real.pi/64),∃C≥0,
      ∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 → 
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) → 
      nativePolarNormalization S T r0 δ B d≤Mmax → 
      let σ:=nativeCornerMatchedEdgeSigma S T left north upper r0 t
      let Q:=cornerMatchedEdgePull upper t (logCornerQ S left north r0)
      IntegrableOn (fun z=>Real.exp (k*σ z)) (ball 0 r)∧
      (∫z in ball 0 r,Real.exp (k*σ z))≤C∧
      IntegrableOn (fun z=>|Q z|^(k/2)) (ball 0 r)∧
      (∫z in ball 0 r,|Q z|^(k/2))≤C:=by
  let I:=EdgeMomentInput Λ r0 δ B d Mmax
  let time (i:I):ℝ:=i.t
  let F (i:I)(z:E₂):ℝ:=Real.exp (k*nativeCornerMatchedEdgeSigma i.S i.T left north upper r0 i.t z)
  let G (i:I)(z:E₂):ℝ:=|(cornerMatchedEdgePull upper i.t (logCornerQ i.S left north r0)) z|^(k/2)
  have hF:∀i z,0≤F i z:=fun _ _=>Real.exp_nonneg _
  have hG:∀i z,0≤G i z:=fun _ _=>Real.rpow_nonneg (abs_nonneg _) _
  have hseq:∀v:ℕ → I,Tendsto (time∘v) atTop atTop → 
      ∃r∈Ioo (0:ℝ) (Real.pi/64),∃C≥0,∀ᶠ n in atTop,
        IntegrableOn (F (v n)) (ball 0 r)∧(∫z in ball 0 r,F (v n) z)≤C∧
        IntegrableOn (G (v n)) (ball 0 r)∧(∫z in ball 0 r,G (v n) z)≤C:=by
    intro v hv
    exact nativeCornerMatchedEdge_all_orders_actual_sequence hΛ hr hry hrδ hδ hδπ hB hd hMmax hk
      (fun n=>(v n).S) (fun n=>(v n).T) left north upper (fun n=>(v n).t) hv
      (Eventually.of_forall fun n=>⟨(v n).lambdaEq,(v n).radiusLe,(v n).collar,(v n).normalization⟩)
  obtain ⟨tmin,htmin,r,hr',C,hC,H⟩:=exists_uniform_local_moments_of_sequence time F G
    (R:=Real.pi/64) (by positivity) hF hG hseq
  refine ⟨tmin,htmin,r,hr',C,hC,?_⟩
  intro S T t ht hS hrx hb hM
  exact H (⟨S,T,t,hS,hrx,hb,hM⟩:I) ht

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
