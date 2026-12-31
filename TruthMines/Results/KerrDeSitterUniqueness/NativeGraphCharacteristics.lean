/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMarginalHorizonCoefficient
public import TruthMines.Core.Analysis.ODE.InvariantFlow
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeFactorization
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! # Actual smooth characteristics on the compact initial meridian

For a regular equation v_t=H(t,y,v,p), the classical characteristic
system is (1,-H_p,H-pH_p,H_y+pH_v). Construct its common short-time
smooth flow from the compact initial jet graph; retain the actual
coordinate functions and differential equations. -/

@[expose] public noncomputable section
open Set Filter Function MeasureTheory
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
open TruthMines.Core.Analysis.ODE

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

abbrev GraphCharState := ℝ×ℝ×ℝ×ℝ

def graphCharYPartial (H:GraphCharState→ℝ)(q:GraphCharState):ℝ:=
  fderiv ℝ H q (0,1,0,0)
def graphCharVPartial (H:GraphCharState→ℝ)(q:GraphCharState):ℝ:=
  fderiv ℝ H q (0,0,1,0)
def graphCharPPartial (H:GraphCharState→ℝ)(q:GraphCharState):ℝ:=
  fderiv ℝ H q (0,0,0,1)

def graphCharVector (H:GraphCharState→ℝ)(q:GraphCharState):GraphCharState:=
  (1,-graphCharPPartial H q,
    H q-q.2.2.2*graphCharPPartial H q,
    graphCharYPartial H q+q.2.2.2*graphCharVPartial H q)

theorem graphCharYPartial_smooth {H:GraphCharState→ℝ}(h:ContDiff ℝ ∞ H):
    ContDiff ℝ ∞ (graphCharYPartial H):=
  (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
theorem graphCharVPartial_smooth {H:GraphCharState→ℝ}(h:ContDiff ℝ ∞ H):
    ContDiff ℝ ∞ (graphCharVPartial H):=
  (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
theorem graphCharPPartial_smooth {H:GraphCharState→ℝ}(h:ContDiff ℝ ∞ H):
    ContDiff ℝ ∞ (graphCharPPartial H):=
  (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem graphCharVector_smooth {H:GraphCharState→ℝ}(h:ContDiff ℝ ∞ H):
    ContDiff ℝ ∞ (graphCharVector H):=by
  have p:ContDiff ℝ ∞ (fun q:GraphCharState=>q.2.2.2):=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  exact contDiff_const.prodMk ((graphCharPPartial_smooth h).neg.prodMk
    ((h.sub (p.mul (graphCharPPartial_smooth h))).prodMk
      ((graphCharYPartial_smooth h).add (p.mul (graphCharVPartial_smooth h)))))

def graphCharInitial (α:ℝ→ℝ)(s:ℝ):GraphCharState:=(0,s,α s,deriv α s)

theorem graphCharInitial_smooth {α:ℝ→ℝ}(h:ContDiff ℝ ∞ α):
    ContDiff ℝ ∞ (graphCharInitial α):=
  contDiff_const.prodMk (contDiff_id.prodMk (h.prodMk ((contDiff_infty_iff_deriv.mp h).2)))

def graphCharSource (δ:ℝ):Set OrbitPlane:=Icc (-1) (Real.pi+1)×ˢIoo (-δ) δ

/-- Common genuine characteristic solution, with label s and time t.
Regularity holds on neighborhoods of the closed angular interval. -/
structure GraphCharacteristicFamily (H:GraphCharState→ℝ)(α:ℝ→ℝ)
    (X:OrbitPlane→GraphCharState)(δ:ℝ):Prop where
  time_pos:0<δ
  regular:∀z∈graphCharSource δ,ContDiffAt ℝ ∞ X z
  initial:∀s∈Icc (-1) (Real.pi+1),X (s,0)=graphCharInitial α s
  rate:∀z∈graphCharSource δ,HasDerivAt (fun t=>X (z.1,t)) (graphCharVector H (X z)) z.2
  time_eq:∀z∈graphCharSource δ,(X z).1=z.2

theorem exists_graphCharacteristicFamily {H:GraphCharState→ℝ}{α:ℝ→ℝ}
    (hH:ContDiff ℝ ∞ H)(ha:ContDiff ℝ ∞ α):
    ∃ δ X,GraphCharacteristicFamily H α X δ := by
  let K:=graphCharInitial α '' Icc (-1) (Real.pi+1)
  have Kc:IsCompact K:=isCompact_Icc.image (graphCharInitial_smooth ha).continuous
  obtain ⟨δ,W,flow,d0,Wo,Ksub,Wsub,reg,mem,ini,ode,_⟩:=
    exists_contDiffOn_ode_flow_on_compact (Ω_E:=univ) isOpen_univ Kc (subset_univ _)
      (graphCharVector_smooth hH).contDiffOn
  let X:=fun z:OrbitPlane=>flow z.2 (graphCharInitial α z.1)
  have inW(s:ℝ)(hs:s∈Icc (-1) (Real.pi+1)):graphCharInitial α s∈W:=
    Ksub ⟨s,hs,rfl⟩
  have regular(z:OrbitPlane)(hz:z∈graphCharSource δ):ContDiffAt ℝ ∞ X z:=by
    have C:ContDiff ℝ ∞ (fun w:OrbitPlane=>(w.2,graphCharInitial α w.1)):=
      contDiff_snd.prodMk ((graphCharInitial_smooth ha).comp contDiff_fst)
    have D:=reg.contDiffAt ((isOpen_Ioo.prod Wo).mem_nhds (show
      (z.2,graphCharInitial α z.1)∈Ioo (-δ) δ×ˢW from ⟨hz.2,inW z.1 hz.1⟩))
    exact D.comp z C.contDiffAt
  have initial(s:ℝ)(hs:s∈Icc (-1) (Real.pi+1)):X (s,0)=graphCharInitial α s:=
    ini _ (inW s hs)
  have rate(z:OrbitPlane)(hz:z∈graphCharSource δ):HasDerivAt (fun t=>X (z.1,t))
      (graphCharVector H (X z)) z.2:=ode _ hz.2 _ (inW _ hz.1)
  refine ⟨δ,X,⟨d0,regular,initial,rate,?_⟩⟩
  intro z hz
  have zero:(0:ℝ)∈Ioo (-δ) δ:=⟨neg_lt_zero.mpr d0,d0⟩
  have D(t:ℝ)(ht:t∈Ioo (-δ) δ):HasDerivAt (fun r=>(X (z.1,r)).1-r) 0 t:=by
    have A:= (rate (z.1,t) ⟨hz.1,ht⟩).fst
    change HasDerivAt (fun r=>(X (z.1,r)).1) 1 t at A
    convert A.sub (hasDerivAt_id t) using 1 <;> first | rfl | norm_num
  have E:=eq_of_zero_interval_derivative (f:=fun r=>(X (z.1,r)).1-r) D hz.2 zero
  change (X z).1-z.2=(X (z.1,0)).1-0 at E
  rw [initial z.1 hz.1] at E
  change (X z).1-z.2=0-0 at E
  exact sub_eq_zero.mp (E.trans (sub_self _))

def graphCharY (X:OrbitPlane→GraphCharState)(z:OrbitPlane):ℝ:=(X z).2.1
def graphCharV (X:OrbitPlane→GraphCharState)(z:OrbitPlane):ℝ:=(X z).2.2.1
def graphCharP (X:OrbitPlane→GraphCharState)(z:OrbitPlane):ℝ:=(X z).2.2.2

theorem GraphCharacteristicFamily.component_rates
    {H:GraphCharState→ℝ}{α:ℝ→ℝ}{X:OrbitPlane→GraphCharState}{δ:ℝ}
    (F:GraphCharacteristicFamily H α X δ){z:OrbitPlane}(hz:z∈graphCharSource δ):
    HasDerivAt (fun t=>graphCharY X (z.1,t)) (-graphCharPPartial H (X z)) z.2 ∧
      HasDerivAt (fun t=>graphCharV X (z.1,t))
        (H (X z)-graphCharP X z*graphCharPPartial H (X z)) z.2 ∧
      HasDerivAt (fun t=>graphCharP X (z.1,t))
        (graphCharYPartial H (X z)+graphCharP X z*graphCharVPartial H (X z)) z.2 := by
  have D:=F.rate z hz
  exact ⟨D.snd.fst,D.snd.snd.fst,D.snd.snd.snd⟩

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
