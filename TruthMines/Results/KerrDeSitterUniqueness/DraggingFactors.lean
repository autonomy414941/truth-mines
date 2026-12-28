module

public import TruthMines.Results.KerrDeSitterUniqueness.HorizonDragging
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Higher-order sine factors of the true shift

The horizon equation gives a second-order signed lapse factor
of the meridional dragging derivative. Its remaining axial
factor comes from reflection. All quotients retain their exact
periodicity and parity, including at their removable zeros. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision
namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

abbrev quotientX := smoothSinQuotientX

theorem quotientX_signX {f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)
    (s:ℝ)(h:∀x y,f (-x,y)=s*f (x,y))(x y:ℝ):
    quotientX f (-x,y)=(-s)*quotientX f (x,y):=by
  change (if Real.sin (-x)=0 then orbD 0 f (-x,y)/Real.cos (-x) else f (-x,y)/Real.sin (-x))=
    (-s)*(if Real.sin x=0 then orbD 0 f (x,y)/Real.cos x else f (x,y)/Real.sin x)
  simp only [Real.sin_neg,neg_eq_zero,Real.cos_neg]
  split
  · rw [orbD_signX hf s h 0 x y]
    simp
    ring
  · rw [h]
    simp [div_neg_eq_neg_div]
    ring

theorem quotientX_signY {f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)
    (s:ℝ)(h:∀x y,f (x,-y)=s*f (x,y))(x y:ℝ):
    quotientX f (x,-y)=s*quotientX f (x,y):=by
  change (if Real.sin x=0 then orbD 0 f (x,-y)/Real.cos x else f (x,-y)/Real.sin x)=
    s*(if Real.sin x=0 then orbD 0 f (x,y)/Real.cos x else f (x,y)/Real.sin x)
  split
  · rw [orbD_signY hf s h 0 x y]
    simp
    ring
  · rw [h];ring

theorem quotientX_periodicX {f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)
    (h:Function.Periodic f (2*Real.pi,0)):
    Function.Periodic (quotientX f) (2*Real.pi,0):=by
  intro p
  have F:f (p.1+2*Real.pi,p.2)=f p:=by
    have E:=h p
    change f (p.1+2*Real.pi,p.2+0)=f p at E
    simpa only [add_zero] using E
  have D:orbD 0 f (p.1+2*Real.pi,p.2)=orbD 0 f p:=by
    have E:=orbD_periodicX hf h 0 p
    change orbD 0 f (p.1+2*Real.pi,p.2+0)=orbD 0 f p at E
    simpa only [add_zero] using E
  change (if Real.sin (p.1+2*Real.pi)=0 then orbD 0 f (p.1+2*Real.pi,p.2+0)/Real.cos (p.1+2*Real.pi) else
    f (p.1+2*Real.pi,p.2+0)/Real.sin (p.1+2*Real.pi))=_
  simp only [add_zero,Real.sin_add_two_pi,Real.cos_add_two_pi,F,D]
  rfl

theorem quotientX_periodicY {f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)
    (h:Function.Periodic f (0,2*Real.pi)):
    Function.Periodic (quotientX f) (0,2*Real.pi):=by
  intro p
  have F:f (p.1,p.2+2*Real.pi)=f p:=by
    have E:=h p
    change f (p.1+0,p.2+2*Real.pi)=f p at E
    simpa only [add_zero] using E
  have D:orbD 0 f (p.1,p.2+2*Real.pi)=orbD 0 f p:=by
    have E:=orbD_periodicY hf h 0 p
    change orbD 0 f (p.1+0,p.2+2*Real.pi)=orbD 0 f p at E
    simpa only [add_zero] using E
  change (if Real.sin (p.1+0)=0 then orbD 0 f (p.1+0,p.2+2*Real.pi)/Real.cos (p.1+0) else
    f (p.1+0,p.2+2*Real.pi)/Real.sin (p.1+0))=_
  simp only [add_zero,F,D]
  rfl

structure SignedPeriodic (f:OrbitPlane→ℝ)(sx sy:ℝ):Prop where
  smooth : ContDiff ℝ ∞ f
  px : Function.Periodic f (2*Real.pi,0)
  py : Function.Periodic f (0,2*Real.pi)
  signX : ∀x y,f (-x,y)=sx*f (x,y)
  signY : ∀x y,f (x,-y)=sy*f (x,y)

theorem SignedPeriodic.divX {f:OrbitPlane→ℝ}{sx sy:ℝ}
    (h:SignedPeriodic f sx sy)(hv:∀p,Real.sin p.1=0→f p=0):
    SignedPeriodic (quotientX f) (-sx) sy where
  smooth:=smooth_sin_quotient_x h.smooth hv
  px:=quotientX_periodicX h.smooth h.px
  py:=quotientX_periodicY h.smooth h.py
  signX:=quotientX_signX h.smooth sx h.signX
  signY:=quotientX_signY h.smooth sy h.signY

def swapPlane (p:OrbitPlane):OrbitPlane:=(p.2,p.1)

theorem SignedPeriodic.swap {f:OrbitPlane→ℝ}{sx sy:ℝ}(h:SignedPeriodic f sx sy):
    SignedPeriodic (f∘swapPlane) sy sx where
  smooth:=h.smooth.comp (contDiff_snd.prodMk contDiff_fst)
  px:=fun p=>by
    change f (p.2+0,p.1+2*Real.pi)=f (p.2,p.1)
    rw [add_zero]
    have E:=h.py (p.2,p.1)
    change f (p.2+0,p.1+2*Real.pi)=f (p.2,p.1) at E
    simpa only [add_zero] using E
  py:=fun p=>by
    change f (p.2+2*Real.pi,p.1+0)=f (p.2,p.1)
    rw [add_zero]
    have E:=h.px (p.2,p.1)
    change f (p.2+2*Real.pi,p.1+0)=f (p.2,p.1) at E
    simpa only [add_zero] using E
  signX:=fun x y=>h.signY y x
  signY:=fun x y=>h.signX y x

def quotientY (f:OrbitPlane→ℝ):=quotientX (f∘swapPlane)∘swapPlane

theorem SignedPeriodic.divY {f:OrbitPlane→ℝ}{sx sy:ℝ}
    (h:SignedPeriodic f sx sy)(hv:∀p,Real.sin p.2=0→f p=0):
    SignedPeriodic (quotientY f) sx (-sy) :=
  (h.swap.divX (fun p hz=>hv (swapPlane p) hz)).swap

theorem quotientY_factor {f:OrbitPlane→ℝ}
    (hv:∀p,Real.sin p.2=0→f p=0)(p:OrbitPlane):
    f p=Real.sin p.2*quotientY f p:=
  smooth_sin_factor (f:=f∘swapPlane) (fun q h=>hv (swapPlane q) h) (swapPlane p)

theorem SignedPeriodic.oddX_zero {f:OrbitPlane→ℝ}{sy:ℝ}(h:SignedPeriodic f (-1) sy)
    {p:OrbitPlane}(hz:Real.sin p.1=0):f p=0:=by
  exact odd_periodic_vanish (g:=fun x=>f (x,p.2))
    (fun x=>by simpa using h.px (x,p.2))
    (fun x=>by simpa using h.signX x p.2) hz

theorem SignedPeriodic.oddY_zero {f:OrbitPlane→ℝ}{sx:ℝ}(h:SignedPeriodic f sx (-1))
    {p:OrbitPlane}(hz:Real.sin p.2=0):f p=0:=by
  exact h.swap.oddX_zero (p:=swapPlane p) hz

theorem SignedPeriodic.derivX {f:OrbitPlane→ℝ}{sx sy:ℝ}(h:SignedPeriodic f sx sy):
    SignedPeriodic (orbD 0 f) (-sx) sy where
  smooth:=orbD_smooth h.smooth 0
  px:=orbD_periodicX h.smooth h.px 0
  py:=orbD_periodicY h.smooth h.py 0
  signX:=fun x y=>by simpa using orbD_signX h.smooth sx h.signX 0 x y
  signY:=fun x y=>by simpa using orbD_signY h.smooth sy h.signY 0 x y

theorem SignedPeriodic.derivY {f:OrbitPlane→ℝ}{sx sy:ℝ}(h:SignedPeriodic f sx sy):
    SignedPeriodic (orbD 1 f) sx (-sy) where
  smooth:=orbD_smooth h.smooth 1
  px:=orbD_periodicX h.smooth h.px 1
  py:=orbD_periodicY h.smooth h.py 1
  signX:=fun x y=>by simpa using orbD_signX h.smooth sx h.signX 1 x y
  signY:=fun x y=>by simpa using orbD_signY h.smooth sy h.signY 1 x y

theorem SignedPeriodic.of_reflected {f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)
    (h:IsReflectedEven2D f):SignedPeriodic f 1 1 where
  smooth:=hf
  px:=reflected_periodicX h
  py:=reflected_periodicY h
  signX:=fun x y=>by simpa using (h x y).1
  signY:=fun x y=>by simpa using (h x y).2.2.1

private theorem period_horizon_zero {g:ℝ→ℝ}(hp:Function.Periodic g (2*Real.pi))
    (h0:g 0=0)(hπ:g Real.pi=0){x:ℝ}(hx:Real.sin x=0):g x=0:=by
  obtain ⟨n,hn⟩:=Real.sin_eq_zero_iff.mp hx
  have E: n=2*(n/2) ∨ n=2*(n/2)+1:=by omega
  rcases E with h|h
  · have e:x=0+(n/2:ℤ)*(2*Real.pi):=by
      rw [←hn]
      have H:(n:ℝ)=2*((n/2:ℤ):ℝ):=by exact_mod_cast h
      rw [H];ring
    rw [e,(hp.int_mul (n/2)) 0,h0]
  · have e:x=Real.pi+(n/2:ℤ)*(2*Real.pi):=by
      rw [←hn]
      have H:(n:ℝ)=2*((n/2:ℤ):ℝ)+1:=by exact_mod_cast h
      rw [H];ring
    rw [e,(hp.int_mul (n/2)) Real.pi,hπ]

theorem dragY_horizon_all (S:Space) {p:OrbitPlane}(h:Real.sin p.1=0):orbD 1 S.drag p=0:=by
  have hd:SignedPeriodic (orbD 1 S.drag) 1 (-1):=
    (SignedPeriodic.of_reflected S.drag_smooth S.drag_reflected).derivY
  have hyFold:∀x:ℝ,∃y∈Icc (0:ℝ) Real.pi,|orbD 1 S.drag (x,y)|=|orbD 1 S.drag (x,p.2)|:=by
    intro x
    apply reflected_fold (f:=fun y=>|orbD 1 S.drag (x,y)|) (x:=p.2)
    · intro y; rw [hd.signY];simp
    · intro y
      have H:orbD 1 S.drag (x,2*Real.pi-y)=orbD 1 S.drag (x,-y):=by
        have F:=hd.py (x,-y)
        change orbD 1 S.drag (x+0,-y+2*Real.pi)=_ at F
        rw [add_zero,show -y+2*Real.pi=2*Real.pi-y by ring] at F
        exact F
      rw [H,hd.signY];simp
  have hz(x:ℝ)(hx:x=0∨x=Real.pi):orbD 1 S.drag (x,p.2)=0:=by
    obtain ⟨y,hy,E⟩:=hyFold x
    rw [horizon_drag_derivative_zero S hx hy,abs_zero] at E
    exact abs_eq_zero.mp E.symm
  exact period_horizon_zero (g:=fun x=>orbD 1 S.drag (x,p.2))
    (fun x=>by simpa using hd.px (x,p.2)) (hz 0 (Or.inl rfl)) (hz Real.pi (Or.inr rfl)) h

abbrev YQ1 (S:Space):=quotientX (orbD 1 S.drag)
abbrev YQ2 (S:Space):=quotientX (YQ1 S)

theorem dragYQ1_signed (S:Space):SignedPeriodic (YQ1 S) (-1) (-1):=
  (SignedPeriodic.of_reflected S.drag_smooth S.drag_reflected).derivY.divX
    (fun _ hp=>dragY_horizon_all S hp)

theorem dragYQ2_signed (S:Space):SignedPeriodic (YQ2 S) 1 (-1):=by
  have h:SignedPeriodic (YQ2 S) (-(-1)) (-1):=
    (dragYQ1_signed S).divX (fun _ hp=>(dragYQ1_signed S).oddX_zero hp)
  simpa using h

def dragYQuotient (S:Space):=quotientY (YQ2 S)

theorem dragYQuotient_signed (S:Space):SignedPeriodic (dragYQuotient S) 1 1:=by
  have H:SignedPeriodic (dragYQuotient S) 1 (-(-1)):=
    (dragYQ2_signed S).divY (fun p h=>(dragYQ2_signed S).oddY_zero h)
  simpa using H

theorem dragXQuotient_signed (S:Space):SignedPeriodic (dragXQuotient S) 1 1:=by
  have H:SignedPeriodic (dragXQuotient S) (-(-1)) 1:=
    (SignedPeriodic.of_reflected S.drag_smooth S.drag_reflected).derivX.divX
      (fun _ hz=>reflected_derivativeX_zero S.drag_smooth S.drag_reflected hz)
  simpa using H

theorem dragY_factor (S:Space)(p:OrbitPlane):
    orbD 1 S.drag p=Real.sin p.1^2*Real.sin p.2*dragYQuotient S p:=by
  have A : orbD 1 S.drag p=Real.sin p.1*YQ1 S p:=
    smooth_sin_factor (fun _ hp=>dragY_horizon_all S hp) p
  have B:YQ1 S p=Real.sin p.1*YQ2 S p:=
    smooth_sin_factor (fun _ hp=>(dragYQ1_signed S).oddX_zero hp) p
  have C:YQ2 S p=Real.sin p.2*dragYQuotient S p:=
    quotientY_factor (fun _ hp=>(dragYQ2_signed S).oddY_zero hp) p
  rw [A,B,C];ring

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
