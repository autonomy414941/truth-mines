/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerTraceAllOrders
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerTraceSupFromIntegral

/-! # All finite matched conformal powers at actual translated edges -/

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

/-- The actual edge trace ceiling supplies all finite exponential
powers, with no extra trace or boundary mass assumption. -/
theorem nativeCornerMatchedEdge_all_orders_actual_sequence {Λ r0 δ B d Mmax k:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(hk:0<k)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north upper:Bool)
    (time:ℕ→ℝ)(htime:Tendsto time atTop atTop)
    (hpar:∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax):
    ∃r∈Ioo (0:ℝ) (Real.pi/64),∃C≥0,∀ᶠ n in atTop,
      let σ:=nativeCornerMatchedEdgeSigma (S n) (T n) left north upper r0 (time n)
      let Q:=cornerMatchedEdgePull upper (time n) (logCornerQ (S n) left north r0)
      IntegrableOn (fun z=>Real.exp (k*σ z)) (ball 0 r)∧
      (∫z in ball 0 r,Real.exp (k*σ z))≤C∧
      IntegrableOn (fun z=>|Q z|^(k/2)) (ball 0 r)∧
      (∫z in ball 0 r,|Q z|^(k/2))≤C:=by
  obtain ⟨a,ha,haR,D,hD,H⟩:=nativeCornerMatchedEdge_trace_sup_actual_sequence
    hΛ hr hry hrδ hδ hδπ hB hd hMmax S T left north upper time htime hpar
  exact nativeCornerMatchedEdge_all_orders_from_trace_sup hΛ hr hry hrδ hδ hδπ hB hd hMmax
    ha haR hD hk S T left north upper time htime hpar H

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
