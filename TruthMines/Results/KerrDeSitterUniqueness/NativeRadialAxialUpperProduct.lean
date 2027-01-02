/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitPhysicalAxialUpperCorrection
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPhysicalAxialProduct22
import Mathlib.Tactic

/-! True non-strict radial product inequalities on closed
meridian boxes. This uses the same regular trace formula as the
exact axial equation, with closure of the actual positive-radius
set; no divided expression is evaluated at zero radius. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff Laplacian BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem singleRadialProduct_lift3_ge {q v Q N:OrbitPlane→ℝ}
    (qs:ContDiff ℝ ∞ q)(qe:∀x y,q (-x,y)=q (x,y))
    (vs:ContDiff ℝ ∞ v)(ve:∀x y,v (-x,y)=v (x,y))
    (Qc:Continuous Q)(Nc:Continuous N)
    {X a b:ℝ}(hX:0<X)(hab:a<b)
    (hEq:∀p∈Ioo (0:ℝ) X×ˢIoo a b,
      flatRadialLaplacian true false (fun p=>q p*v p) p≥
        flatRadialDivGradient true false v q p-q p*Q p/2-N p):
    ∀z:E₃,(radialPoint z).1≤X→(radialPoint z).2∈Icc a b→
      Δ (lift3 (fun p=>q p*v p)) z≥
        conductivityDiv (lift3 v) (lift3 q) z-lift3 q z*Q (radialPoint z)/2-N (radialPoint z):=by
  have ps:ContDiff ℝ ∞ (fun p=>q p*v p):=qs.mul vs
  have pe:∀x y,(fun p=>q p*v p) (-x,y)=(fun p=>q p*v p) (x,y):=
    fun x y=>by simp [qe,ve]
  obtain ⟨g,gs,ge,hg⟩:=even_normal_derivative_quotient qs qe
  obtain ⟨h,hs,he,hh⟩:=even_normal_derivative_quotient ps pe
  let L:=regularLift3Trace (fun p=>q p*v p) h
  let R:=fun p:OrbitPlane=>v p*regularLift3Trace q g p+
    (orbD 0 v p*orbD 0 q p+orbD 1 v p*orbD 1 q p)-q p*Q p/2-N p
  have Lc:=regularLift3Trace_continuous ps hs
  have Rc:Continuous R:=(((vs.continuous.mul (regularLift3Trace_continuous qs gs)).add
    (((orbD_smooth vs 0).continuous.mul (orbD_smooth qs 0).continuous).add
      ((orbD_smooth vs 1).continuous.mul (orbD_smooth qs 1).continuous))).sub
    ((qs.continuous.mul Qc).div_const _)).sub Nc
  have HH:Ioo (0:ℝ) X×ˢIoo a b⊆{p|R p≤L p}:=by
    intro p hp
    have H:=hEq p hp
    rw [regularLift3Trace_eq hs hh hp.1.1,
      flatRadialDivGradient_eq true false (qs.of_le (by simp : (2:ℕ∞)≤∞)).contDiffAt
        (vs.differentiable (by simp) p),regularLift3Trace_eq gs hg hp.1.1] at H
    change R p≤L p
    unfold conformalDot at H
    change L p≥v p*regularLift3Trace q g p+
      ((1:ℝ)⁻¹^2*(orbD 0 q p*orbD 0 v p)+orbD 1 q p*orbD 1 v p)-q p*Q p/2-N p at H
    dsimp [R]
    norm_num at H
    linarith only [H,show orbD 0 q p*orbD 0 v p=orbD 0 v p*orbD 0 q p by ring,
      show orbD 1 q p*orbD 1 v p=orbD 1 v p*orbD 1 q p by ring]
  have HC:=closure_minimal HH (isClosed_le Rc Lc)
  rw [closure_prod_eq,closure_Ioo hX.ne,closure_Ioo hab.ne] at HC
  intro z hx hy
  have Hp:radialPoint z∈Icc (0:ℝ) X×ˢIcc a b:=⟨⟨norm_nonneg _,hx⟩,hy⟩
  rw [lift3_laplacian_regular ps pe hs he hh,lift3_divGradient_regular vs ve qs qe,
    lift3_laplacian_regular qs qe gs ge hg]
  exact HC Hp

theorem doubleRadialProduct_lift22_ge {q v Q N:OrbitPlane→ℝ}
    (qs:ContDiff ℝ ∞ q)(qe:DoublyEven q)(vs:ContDiff ℝ ∞ v)(ve:DoublyEven v)
    (Qc:Continuous Q)(Nc:Continuous N)
    {X Y:ℝ}(hX:0<X)(hY:0<Y)
    (hEq:∀p∈Ioo (0:ℝ) X×ˢIoo (0:ℝ) Y,
      flatRadialLaplacian true true (fun p=>q p*v p) p≥
        flatRadialDivGradient true true v q p-q p*Q p/2-N p):
    ∀z:E₄,(radialPoint22 z).1≤X→(radialPoint22 z).2≤Y→
      Δ (lift22 (fun p=>q p*v p)) z≥
        (∑ i:Fin 4,partialDeriv i (fun w=>lift22 v w*partialDeriv i (lift22 q) w) z)-
          lift22 q z*Q (radialPoint22 z)/2-N (radialPoint22 z):=by
  have ps:ContDiff ℝ ∞ (fun p=>q p*v p):=qs.mul vs
  have pe:DoublyEven (fun p=>q p*v p):=⟨fun x y=>by simp [qe.1,ve.1],
    fun x y=>by simp [qe.2,ve.2]⟩
  obtain ⟨g,gs,ge,hg⟩:=doublyEven_quotientX qs qe
  obtain ⟨h,hs,he,hh⟩:=doublyEven_quotientY qs qe
  obtain ⟨a,as,ae,ha⟩:=doublyEven_quotientX ps pe
  obtain ⟨b,bs,be,hb⟩:=doublyEven_quotientY ps pe
  let L:=regularLift22Trace a b
  let R:=fun p:OrbitPlane=>v p*regularLift22Trace g h p+
    (orbD 0 v p*orbD 0 q p+orbD 1 v p*orbD 1 q p)-q p*Q p/2-N p
  have Lc:=regularLift22Trace_continuous as bs
  have Rc:Continuous R:=(((vs.continuous.mul (regularLift22Trace_continuous gs hs)).add
    (((orbD_smooth vs 0).continuous.mul (orbD_smooth qs 0).continuous).add
      ((orbD_smooth vs 1).continuous.mul (orbD_smooth qs 1).continuous))).sub
    ((qs.continuous.mul Qc).div_const _)).sub Nc
  have HH:Ioo (0:ℝ) X×ˢIoo (0:ℝ) Y⊆{p|R p≤L p}:=by
    intro p hp
    have H:=hEq p hp
    rw [regularLift22Trace_eq as bs ha hb hp.1.1 hp.2.1,
      flatRadialDivGradient_eq true true (qs.of_le (by simp : (2:ℕ∞)≤∞)).contDiffAt
        (vs.differentiable (by simp) p),regularLift22Trace_eq gs hs hg hh hp.1.1 hp.2.1] at H
    change R p≤L p
    unfold conformalDot at H
    change L p≥v p*regularLift22Trace g h p+
      ((1:ℝ)⁻¹^2*(orbD 0 q p*orbD 0 v p)+orbD 1 q p*orbD 1 v p)-q p*Q p/2-N p at H
    dsimp [R]
    norm_num at H
    linarith only [H,show orbD 0 q p*orbD 0 v p=orbD 0 v p*orbD 0 q p by ring,
      show orbD 1 q p*orbD 1 v p=orbD 1 v p*orbD 1 q p by ring]
  have HC:=closure_minimal HH (isClosed_le Rc Lc)
  rw [closure_prod_eq,closure_Ioo hX.ne,closure_Ioo hY.ne] at HC
  intro z hx hy
  have Hp:radialPoint22 z∈Icc (0:ℝ) X×ˢIcc (0:ℝ) Y:=
    ⟨⟨norm_nonneg _,hx⟩,⟨norm_nonneg _,hy⟩⟩
  rw [lift22_laplacian ps pe as ae bs be ha hb,lift22_divGradient_eq vs ve qs qe,
    lift22_laplacian qs qe gs ge hs he hg hh]
  exact HC Hp

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
