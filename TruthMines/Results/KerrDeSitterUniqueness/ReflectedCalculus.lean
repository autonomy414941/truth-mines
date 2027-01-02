module

public import TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision
public import TruthMines.Results.KerrDeSitterUniqueness.PhysicalBlockJets
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic

/-! # Reflected analytic fields and their signed derivatives

The actual slice derivatives have the sign changes of the reflected
profiles. Positivity on the closed physical rectangle extends to the
entire reflected plane. The divisions below are genuine smooth
quotients, including at every translated horizon and axis. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision
namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

theorem sliceX_hasDeriv {f : OrbitPlane → ℝ} (hf : ContDiff ℝ ∞ f) (x y : ℝ) :
    HasDerivAt (fun z=>f (z,y)) (orbD 0 f (x,y)) x :=
  (hf.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

theorem sliceY_hasDeriv {f : OrbitPlane → ℝ} (hf : ContDiff ℝ ∞ f) (x y : ℝ) :
    HasDerivAt (fun z=>f (x,z)) (orbD 1 f (x,y)) y :=
  (hf.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

private theorem deriv_sign {g : ℝ→ℝ} {D : ℝ→ℝ} (hg : ∀ x,HasDerivAt g (D x) x)
    (s : ℝ) (hs : ∀ x,g (-x)=s*g x) (x : ℝ) : D (-x)=-(s*D x) := by
  have A := (hg (-x)).comp x ((hasDerivAt_id x).neg)
  have B := (hg x).const_mul s
  have E : g ∘ (fun z : ℝ=>-z) = fun z=>s*g z := funext hs
  change HasDerivAt (g ∘ (fun z:ℝ=>-z)) _ x at A
  rw [E] at A
  have h := A.unique B
  change D (-x) * (-1) = s*D x at h
  linarith

private theorem deriv_period {g D : ℝ→ℝ} (hg : ∀ x,HasDerivAt g (D x) x)
    {T:ℝ} (hp : Function.Periodic g T) (x:ℝ) : D (x+T)=D x := by
  have A := (hg (x+T)).comp x ((hasDerivAt_id x).add_const T)
  have E : g ∘ (fun z : ℝ=>z+T)=g:=funext hp
  change HasDerivAt (g ∘ (fun z : ℝ=>z+T)) _ x at A
  rw [E] at A
  simpa using A.unique (hg x)

theorem reflected_periodicX {f : OrbitPlane→ℝ} (h : IsReflectedEven2D f) :
    Function.Periodic f (2*Real.pi,0) := by
  intro p
  change f (p.1+2*Real.pi,p.2+0)=f p
  rw [add_zero]
  exact two_reflections_periodic (f:=fun x=>f (x,p.2)) (fun x=>(h x p.2).1)
    (fun x=>(h x p.2).2.1) p.1

theorem reflected_periodicY {f : OrbitPlane→ℝ} (h : IsReflectedEven2D f) :
    Function.Periodic f (0,2*Real.pi) := by
  intro p
  change f (p.1+0,p.2+2*Real.pi)=f p
  rw [add_zero]
  exact two_reflections_periodic (f:=fun y=>f (p.1,y)) (fun y=>(h p.1 y).2.2.1)
    (fun y=>(h p.1 y).2.2.2) p.2

theorem orbD_periodicX {f : OrbitPlane→ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*Real.pi,0)) (a : OrbitSlot) :
    Function.Periodic (orbD a f) (2*Real.pi,0) := by
  intro p
  fin_cases a
  · change orbD 0 f (p.1+2*Real.pi,p.2+0)=orbD 0 f p
    rw [add_zero]
    exact deriv_period (g:=fun x=>f (x,p.2)) (fun x=>sliceX_hasDeriv hf x p.2)
      (fun x=>by simpa using hp (x,p.2)) p.1
  · change orbD 1 f (p.1+2*Real.pi,p.2+0)=orbD 1 f p
    rw [add_zero]
    have E : (fun y=>f (p.1+2*Real.pi,y)) = fun y=>f (p.1,y) :=
      funext fun y=>by simpa using hp (p.1,y)
    have A:=sliceY_hasDeriv hf (p.1+2*Real.pi) p.2
    rw [E] at A
    exact A.unique (sliceY_hasDeriv hf p.1 p.2)

theorem orbD_periodicY {f : OrbitPlane→ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (0,2*Real.pi)) (a : OrbitSlot) :
    Function.Periodic (orbD a f) (0,2*Real.pi) := by
  intro p
  fin_cases a
  · change orbD 0 f (p.1+0,p.2+2*Real.pi)=orbD 0 f p
    rw [add_zero]
    have E : (fun x=>f (x,p.2+2*Real.pi)) = fun x=>f (x,p.2) :=
      funext fun x=>by simpa using hp (x,p.2)
    have A:=sliceX_hasDeriv hf p.1 (p.2+2*Real.pi)
    rw [E] at A
    exact A.unique (sliceX_hasDeriv hf p.1 p.2)
  · change orbD 1 f (p.1+0,p.2+2*Real.pi)=orbD 1 f p
    rw [add_zero]
    exact deriv_period (g:=fun y=>f (p.1,y)) (fun y=>sliceY_hasDeriv hf p.1 y)
      (fun y=>by simpa using hp (p.1,y)) p.2

theorem orbD_signX {f : OrbitPlane→ℝ} (hf : ContDiff ℝ ∞ f)
    (s : ℝ) (h : ∀ x y,f (-x,y)=s*f (x,y)) (a : OrbitSlot) (x y : ℝ) :
    orbD a f (-x,y) = (if a=0 then -s else s)*orbD a f (x,y) := by
  fin_cases a
  · simpa using deriv_sign (g:=fun z=>f (z,y)) (fun z=>sliceX_hasDeriv hf z y) s (fun z=>h z y) x
  · have E : (fun z=>f (-x,z))=fun z=>s*f (x,z):=funext (h x)
    have A:=sliceY_hasDeriv hf (-x) y
    rw [E] at A
    simpa using A.unique ((sliceY_hasDeriv hf x y).const_mul s)

theorem orbD_signY {f : OrbitPlane→ℝ} (hf : ContDiff ℝ ∞ f)
    (s : ℝ) (h : ∀ x y,f (x,-y)=s*f (x,y)) (a : OrbitSlot) (x y : ℝ) :
    orbD a f (x,-y) = (if a=1 then -s else s)*orbD a f (x,y) := by
  fin_cases a
  · have E : (fun z=>f (z,-y))=fun z=>s*f (z,y):=funext (fun z=>h z y)
    have A:=sliceX_hasDeriv hf x (-y)
    rw [E] at A
    simpa using A.unique ((sliceX_hasDeriv hf x y).const_mul s)
  · simpa using deriv_sign (g:=fun z=>f (x,z)) (fun z=>sliceY_hasDeriv hf x z) s (fun z=>h x z) y

theorem reflected_positive {f : OrbitPlane→ℝ} (h : IsReflectedEven2D f)
    (hp : ∀ p ∈ closedOrbitRect2,0<f p) (p:OrbitPlane) : 0<f p := by
  obtain ⟨x,hx,ex⟩:=reflected_fold (f:=fun x=>f (x,p.2)) (fun x=>(h x p.2).1)
    (fun x=>(h x p.2).2.1) p.1
  obtain ⟨y,hy,ey⟩:=reflected_fold (f:=fun y=>f (x,y)) (fun y=>(h x y).2.2.1)
    (fun y=>(h x y).2.2.2) p.2
  rw [←ex,←ey]
  exact hp (x,y) ⟨hx,hy⟩

theorem uProfile_pos (S:Space) (p:OrbitPlane) : 0<S.u₀ p :=
  reflected_positive S.u₀_reflected (fun p hp=>(S.quotient_pos p hp).1) p

theorem vProfile_pos (S:Space) (p:OrbitPlane) : 0<S.v₀ p :=
  reflected_positive S.v₀_reflected (fun p hp=>(S.quotient_pos p hp).2) p

theorem reflected_derivativeX_zero {f:OrbitPlane→ℝ} (hf:ContDiff ℝ ∞ f)
    (h:IsReflectedEven2D f) {p:OrbitPlane} (hs:Real.sin p.1=0) : orbD 0 f p=0 := by
  exact odd_periodic_vanish (g:=fun x=>orbD 0 f (x,p.2))
    (fun x=>by simpa using orbD_periodicX hf (reflected_periodicX h) 0 (x,p.2))
    (fun x=>by simpa using orbD_signX hf 1 (fun x y=>by simpa using (h x y).1) 0 x p.2) hs

theorem reflected_derivativeY_zero {f:OrbitPlane→ℝ} (hf:ContDiff ℝ ∞ f)
    (h:IsReflectedEven2D f) {p:OrbitPlane} (hs:Real.sin p.2=0) : orbD 1 f p=0 := by
  exact odd_periodic_vanish (g:=fun y=>orbD 1 f (p.1,y))
    (fun y=>by simpa using orbD_periodicY hf (reflected_periodicY h) 1 (p.1,y))
    (fun y=>by simpa using orbD_signY hf 1 (fun x y=>by simpa using (h x y).2.2.1) 1 p.1 y) hs

theorem smooth_divideX {f:OrbitPlane→ℝ} (hf:ContDiff ℝ ∞ f)
    (h:∀p,Real.sin p.1=0→f p=0):
    ∃A:OrbitPlane→ℝ,ContDiff ℝ ∞ A∧∀p,f p=Real.sin p.1*A p :=
  ⟨smoothSinQuotientX f,smooth_sin_quotient_x hf h,smooth_sin_factor h⟩

theorem smooth_divideY {f:OrbitPlane→ℝ} (hf:ContDiff ℝ ∞ f)
    (h:∀p,Real.sin p.2=0→f p=0):
    ∃A:OrbitPlane→ℝ,ContDiff ℝ ∞ A∧∀p,f p=Real.sin p.2*A p := by
  let flip := fun p:OrbitPlane=>(p.2,p.1)
  obtain ⟨B,Bs,Be⟩:=smooth_divideX (hf.comp (contDiff_snd.prodMk contDiff_fst))
    (f:=f∘flip) (fun p hp=>h (p.2,p.1) hp)
  exact ⟨B∘flip,Bs.comp (contDiff_snd.prodMk contDiff_fst),fun p=>Be (flip p)⟩

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
