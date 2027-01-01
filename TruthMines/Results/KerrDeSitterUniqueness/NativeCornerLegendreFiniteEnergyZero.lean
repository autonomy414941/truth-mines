/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerLegendreWeakProjection
public import TruthMines.Results.KerrDeSitterUniqueness.NativeWeakDriftModeUnitMoments
import Mathlib.Tactic

/-! # Vanishing of the positive angular modes from actual finite energy

The weak angular projection provides the two true compact-test
balances, with no assumptions about edge smoothness. The centered
unit moments provide uniform quadratic data for the actual scalar
weak equation. Its classical representative therefore vanishes by
the verified bounded-drift mode theorem. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff
open TruthMines.Core.Analysis.HyperbolicPDE.Variational
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.NativeStrip

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem cornerLegendreMode_zero_of_finite_energy (j:ℕ)(hj:0<j)
    (H:ℝ→ℝ)(h:OrbitPlane→ℝ)(hH:ContDiff ℝ ∞ H)(hpos:∀t,0<H t)
    (hdrift:∀t,|deriv H t/H t|≤2)
    (hs:ContDiffOn ℝ ∞ h (univ×ˢIoo 0 (Real.pi/2)))
    (h2:∀a b:ℝ,a<b→IntegrableOn (fun p=>h p^2) (rect a b (Real.pi/2)))
    (ht2:∀a b:ℝ,a<b→IntegrableOn (fun p=>orbD 0 h p^2) (rect a b (Real.pi/2)))
    (hθ2:∀a b:ℝ,a<b→IntegrableOn (fun p=>orbD 1 h p^2) (rect a b (Real.pi/2)))
    (hEq:∀t θ,θ∈Ioo 0 (Real.pi/2)→
      Real.sin (2*θ)*(orbD 0 (orbD 0 h) (t,θ)+(deriv H t/H t)*orbD 0 h (t,θ))+
        orbD 1 (fun p=>Real.sin (2*p.2)*orbD 1 h p) (t,θ)=2*Real.sin (2*θ))
    {N:ℝ}(hN:0≤N)
    (hmom:∀s:ℝ,∃m:ℝ,(∫p in rect s (s+1) (Real.pi/2),(h p-m)^2+(orbD 0 h p)^2+(orbD 1 h p)^2)≤N):
    cornerLegendreMode h j=ᵐ[volume](fun _=>0):=by
  have hlam:3<4*(j:ℝ)*((j:ℝ)+1):=by
    have HJ:1≤(j:ℝ):=by exact_mod_cast (show 1≤j by omega)
    nlinarith [sq_nonneg (j:ℝ)]
  have hp:=cornerLegendreMode_weak_projection j hj H h hH hpos hs h2 ht2 hθ2 hEq
  obtain ⟨K,hK,hM⟩:=cornerLegendreMode_unit_square_bounds j hj hN h hs h2 ht2 hθ2 hmom
  exact bounded_weak_drift_positive_mode_zero_of_unit_sq_moments hlam hK H
    (cornerLegendreMode h j) (cornerLegendreMode (orbD 0 h) j) hH hpos hdrift
    (fun a b hab=>(hp a b hab).1) (fun a b hab=>(hp a b hab).2.1)
    (fun a b hab η hη hηs=>((hp a b hab).2.2 η hη hηs).1)
    (fun a b hab η hη hηs=>((hp a b hab).2.2 η hη hηs).2)
    (fun s=>(hM s).2.2)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
