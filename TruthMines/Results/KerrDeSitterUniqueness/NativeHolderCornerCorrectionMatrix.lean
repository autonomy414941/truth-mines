/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderCornerFixed
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderFirstDerivatives
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAngularHelpers
import Mathlib.Tactic

/-! # Actual variable-field corner coefficients in the Hölder spaces

The four entries use the true bounded sine-weighted first derivative,
after the actual order-lowering inclusion. The determinant, guarded
denominator and right-hand sides are the literal native quantities
as smooth functions of the high-order fields and inverse modulus. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 700000
open Set Filter
open scoped NNReal ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity.Schauder
open TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "X" => EvenPeriodic2 (m+2) α
local notation "Y" => EvenPeriodic2 m α
local notation "Z" => (Fin 4→X)×ℝ

@[no_expose] def cornerLower (ha:α≤1):X→L[ℝ]Y:=
  evenPeriodicLowerCLM (by omega) ha

@[no_expose] def cornerLowerFirst (ha:α≤1):X→L[ℝ]EvenPeriodic2 (m+1) α:=
  evenPeriodicLowerCLM (by omega) ha

@[no_expose] def cornerSineX (ha:α≤1):X→L[ℝ]Y:=
  (sineXDerivativeCLM (m:=m) ha).comp (cornerLowerFirst (m:=m) ha)

@[no_expose] def cornerSineY (ha:α≤1):X→L[ℝ]Y:=
  (sineYDerivativeCLM (m:=m) ha).comp (cornerLowerFirst (m:=m) ha)

@[simp] theorem cornerLower_apply (ha:α≤1)(u:X)(p:OrbitPlane):
    cornerLower (m:=m) ha u p=u p:=evenPeriodicLowerCLM_apply (by omega) ha u p

@[simp] theorem cornerSineX_apply (ha:α≤1)(u:X)(p:OrbitPlane):
    cornerSineX (m:=m) ha u p=Real.sin p.1*partialX u p:=by
  rw [cornerSineX,ContinuousLinearMap.comp_apply,sineXDerivativeCLM_apply]
  rw [show (cornerLowerFirst (m:=m) ha u:OrbitPlane→ℝ)=(u:OrbitPlane→ℝ) from
    funext fun q=>evenPeriodicLowerCLM_apply (by omega) ha u q]

@[simp] theorem cornerSineY_apply (ha:α≤1)(u:X)(p:OrbitPlane):
    cornerSineY (m:=m) ha u p=Real.sin p.2*partialY u p:=by
  rw [cornerSineY,ContinuousLinearMap.comp_apply,sineYDerivativeCLM_apply]
  rw [show (cornerLowerFirst (m:=m) ha u:OrbitPlane→ℝ)=(u:OrbitPlane→ℝ) from
    funext fun q=>evenPeriodicLowerCLM_apply (by omega) ha u q]

@[no_expose] def cornerCosY (ha:α≤1):Y:=swapCLM ha (evenCosX m α ha)

@[simp] theorem cornerCosY_apply (ha:α≤1)(p:OrbitPlane):
    cornerCosY (m:=m) ha p=Real.cos p.2:=by rcases p with ⟨x,y⟩;simp [cornerCosY]

private theorem cornerInput_smooth (i:Fin 4):
    ContDiff ℝ ∞ (fun z:Z=>z.1 i):=by
  let L:(Fin 4→X)→L[ℝ]X:=ContinuousLinearMap.proj i
  have h:ContDiff ℝ ∞ (fun z:Z=>z.1):=contDiff_fst
  exact L.contDiff.comp h

theorem holderCornerMul_smooth {f g:Z→Y}(ha:α≤1)
    (hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g):
    ContDiff ℝ ∞ (fun z=>evenMul (m:=m) ha (f z) (g z)):=
  (evenMul_smooth (m:=m) ha).comp (hf.prodMk hg)

/-- Row and column order is exactly (G,E) in the native real
constraint forcing matrix. The last variable is k=μ⁻¹. -/
def holderCornerMatrix (ha:α≤1)(z:Z):Fin 2→Fin 2→Y:=
  ![![(-z.2/4)•(evenCosX m α ha+cornerSineX (m:=m) ha (z.1 0)),
      (z.2/2)•cornerSineX (m:=m) ha (z.1 1)],
    ![(1/4:ℝ)•(cornerCosY (m:=m) ha+cornerSineY (m:=m) ha (z.1 0)),
      (-1/2:ℝ)•(cornerCosY (m:=m) ha+cornerSineY (m:=m) ha (z.1 1))]]

theorem holderCornerMatrix_apply (ha:α≤1)(z:Z)(p:OrbitPlane):
    holderCornerMatrix (m:=m) ha z 0 0 p=(-z.2/4)*(Real.cos p.1+Real.sin p.1*partialX (z.1 0) p)∧
    holderCornerMatrix (m:=m) ha z 0 1 p=(z.2/2)*(Real.sin p.1*partialX (z.1 1) p)∧
    holderCornerMatrix (m:=m) ha z 1 0 p=(1/4:ℝ)*(Real.cos p.2+Real.sin p.2*partialY (z.1 0) p)∧
    holderCornerMatrix (m:=m) ha z 1 1 p=(-1/2:ℝ)*(Real.cos p.2+Real.sin p.2*partialY (z.1 1) p):=by
  rcases p with ⟨x,y⟩
  simp [holderCornerMatrix,EvenPeriodic2.smul_apply,EvenPeriodic2.add_apply]
  constructor
  · ring
  · constructor
    · ring
    · ring

theorem holderCornerMatrix_smooth (ha:α≤1)(a b:Fin 2):
    ContDiff ℝ ∞ (fun z:Z=>holderCornerMatrix (m:=m) ha z a b):=by
  have x0:ContDiff ℝ ∞ (fun z:Z=>cornerSineX (m:=m) ha (z.1 0)):=
    (cornerSineX (m:=m) ha).contDiff.comp (cornerInput_smooth (m:=m) (α:=α) 0)
  have x1:ContDiff ℝ ∞ (fun z:Z=>cornerSineX (m:=m) ha (z.1 1)):=
    (cornerSineX (m:=m) ha).contDiff.comp (cornerInput_smooth (m:=m) (α:=α) 1)
  have y0:ContDiff ℝ ∞ (fun z:Z=>cornerSineY (m:=m) ha (z.1 0)):=
    (cornerSineY (m:=m) ha).contDiff.comp (cornerInput_smooth (m:=m) (α:=α) 0)
  have y1:ContDiff ℝ ∞ (fun z:Z=>cornerSineY (m:=m) ha (z.1 1)):=
    (cornerSineY (m:=m) ha).contDiff.comp (cornerInput_smooth (m:=m) (α:=α) 1)
  fin_cases a <;> fin_cases b
  · exact (contDiff_snd.neg.div_const 4).smul (contDiff_const.add x0)
  · exact (contDiff_snd.div_const 2).smul x1
  · exact (contDiff_const (c:=(1/4:ℝ))).smul ((contDiff_const (c:=cornerCosY (m:=m) ha)).add y0)
  · exact (contDiff_const (c:=(-1/2:ℝ))).smul ((contDiff_const (c:=cornerCosY (m:=m) ha)).add y1)

def holderCornerDet (ha:α≤1)(z:Z):Y:=
  evenMul (m:=m) ha (holderCornerMatrix (m:=m) ha z 0 0) (holderCornerMatrix (m:=m) ha z 1 1)-
    evenMul (m:=m) ha (holderCornerMatrix (m:=m) ha z 0 1) (holderCornerMatrix (m:=m) ha z 1 0)

@[simp] theorem holderCornerDet_apply (ha:α≤1)(z:Z)(p:OrbitPlane):
    holderCornerDet (m:=m) ha z p=
      holderCornerMatrix (m:=m) ha z 0 0 p*holderCornerMatrix (m:=m) ha z 1 1 p-
      holderCornerMatrix (m:=m) ha z 0 1 p*holderCornerMatrix (m:=m) ha z 1 0 p:=by
  simp [holderCornerDet,EvenPeriodic2.sub_apply]

theorem holderCornerDet_smooth (ha:α≤1):ContDiff ℝ ∞ (holderCornerDet (m:=m) ha):=
  (holderCornerMul_smooth (m:=m) ha (holderCornerMatrix_smooth (m:=m) ha 0 0) (holderCornerMatrix_smooth (m:=m) ha 1 1)).sub
    (holderCornerMul_smooth (m:=m) ha (holderCornerMatrix_smooth (m:=m) ha 0 1) (holderCornerMatrix_smooth (m:=m) ha 1 0))

variable {F₀:RegularTrialFields}{μ₀:ℝ}{i:Fin 4}(D:HolderCornerFixedData F₀ μ₀ i)

def holderCornerDen (ha:α≤1)(z:Z):Y:=
  evenMul (m:=m) ha (holderCornerDet (m:=m) ha z) (holderCornerDet (m:=m) ha z)+
    evenMul (m:=m) ha (evenConst (m:=m) (α:=α) 1-D.guard (m:=m) ha) (evenConst (m:=m) (α:=α) 1-D.guard (m:=m) ha)

@[simp] theorem holderCornerDen_apply (ha:α≤1)(z:Z)(p:OrbitPlane):
    holderCornerDen (m:=m) D ha z p=(holderCornerDet (m:=m) ha z p)^2+
      (1-RegularTrialFields.cornerGuard i D.ε p)^2:=by
  simp [holderCornerDen,EvenPeriodic2.add_apply,EvenPeriodic2.sub_apply,pow_two]

theorem holderCornerDen_smooth (ha:α≤1):ContDiff ℝ ∞ (holderCornerDen (m:=m) D ha):=
  (holderCornerMul_smooth (m:=m) ha (holderCornerDet_smooth (m:=m) ha) (holderCornerDet_smooth (m:=m) ha)).add contDiff_const

def holderCornerDomain (ha:α≤1):Set Z:=
  holderCornerDen (m:=m) D ha ⁻¹' evenInverseDomain (m:=m) ha

theorem holderCornerDomain_open (ha:α≤1):IsOpen (holderCornerDomain (m:=m) D ha):=
  (evenInverseDomain_open (m:=m) ha).preimage (holderCornerDen_smooth (m:=m) D ha).continuous

def holderCornerRHSx (ha:α≤1)(z:Z):Y:=
  evenMul (m:=m) ha (D.rhsXCore (m:=m) ha) (evenExp (m:=m) ha (-(cornerLower (m:=m) ha (z.1 0))))

def holderCornerRHSy (ha:α≤1)(z:Z):Y:=
  z.2•evenMul (m:=m) ha (D.rhsYCore (m:=m) ha) (evenExp (m:=m) ha (-(cornerLower (m:=m) ha (z.1 0))))

@[simp] theorem holderCornerRHSx_apply (ha:α≤1)(z:Z)(p:OrbitPlane):
    holderCornerRHSx (m:=m) D ha z p=D.rhsXCore (m:=m) ha p*Real.exp (-z.1 0 p):=by
  rw [holderCornerRHSx,evenMul_apply,evenExp_apply]
  change D.rhsXCore (m:=m) ha p*Real.exp (-(cornerLower (m:=m) ha (z.1 0) p))=_
  rw [cornerLower_apply]

@[simp] theorem holderCornerRHSy_apply (ha:α≤1)(z:Z)(p:OrbitPlane):
    holderCornerRHSy (m:=m) D ha z p=z.2*(D.rhsYCore (m:=m) ha p*Real.exp (-z.1 0 p)):=by
  rw [holderCornerRHSy,EvenPeriodic2.smul_apply,evenMul_apply,evenExp_apply]
  change z.2*(D.rhsYCore (m:=m) ha p*Real.exp (-(cornerLower (m:=m) ha (z.1 0) p)))=_
  rw [cornerLower_apply]

private theorem cornerExpNeg_smooth (ha:α≤1):
    ContDiff ℝ ∞ (fun z:Z=>evenExp (m:=m) ha (-(cornerLower (m:=m) ha (z.1 0)))):=by
  have R:ContDiff ℝ ∞ (fun z:Z=>cornerLower (m:=m) ha (z.1 0)):=
    (cornerLower (m:=m) ha).contDiff.comp (cornerInput_smooth (m:=m) (α:=α) 0)
  exact (evenExp_smooth (m:=m) ha).comp R.neg

theorem holderCornerRHSx_smooth (ha:α≤1):ContDiff ℝ ∞ (holderCornerRHSx (m:=m) D ha):=
  holderCornerMul_smooth (m:=m) ha contDiff_const (cornerExpNeg_smooth (m:=m) ha)

theorem holderCornerRHSy_smooth (ha:α≤1):ContDiff ℝ ∞ (holderCornerRHSy (m:=m) D ha):=by
  have h:ContDiff ℝ ∞ (fun z:Z=>z.2):=contDiff_snd
  exact h.smul (holderCornerMul_smooth (m:=m) ha contDiff_const (cornerExpNeg_smooth (m:=m) ha))

theorem holderCornerMatrix_background (ha:α≤1){z:Z}
    (hr:∀p:OrbitPlane,z.1 0 p=F₀.r p)(ha0:∀p:OrbitPlane,z.1 1 p=F₀.a p)
    (hk:z.2=μ₀⁻¹)(p:OrbitPlane):
    holderCornerMatrix (m:=m) ha z 0 0 p=F₀.correction00 μ₀ p∧
    holderCornerMatrix (m:=m) ha z 0 1 p=F₀.correction01 μ₀ p∧
    holderCornerMatrix (m:=m) ha z 1 0 p=F₀.correction10 p∧
    holderCornerMatrix (m:=m) ha z 1 1 p=F₀.correction11 p:=by
  obtain ⟨a,b,c,d⟩:=holderCornerMatrix_apply ha z p
  have er:((z.1 0):OrbitPlane→ℝ)=F₀.r:=funext hr
  have ea:((z.1 1):OrbitPlane→ℝ)=F₀.a:=funext ha0
  rw [er,hk] at a
  rw [ea,hk] at b
  rw [er] at c
  rw [ea] at d
  exact ⟨a,b,c,d⟩

theorem holderCornerDomain_background (ha:α≤1){z:Z}
    (hr:∀p:OrbitPlane,z.1 0 p=F₀.r p)(ha0:∀p:OrbitPlane,z.1 1 p=F₀.a p)
    (hk:z.2=μ₀⁻¹):z∈holderCornerDomain D ha:=by
  change holderCornerDen (m:=m) D ha z∈evenInverseDomain (m:=m) ha
  have E:holderCornerDen (m:=m) D ha z=D.baseDenominator (m:=m) ha:=by
    apply EvenPeriodic2.ext
    intro p
    obtain ⟨a,b,c,d⟩:=holderCornerMatrix_background (F₀:=F₀) (μ₀:=μ₀) ha hr ha0 hk p
    rw [holderCornerDen_apply,holderCornerDet_apply,a,b,c,d,D.baseDenominator_apply]
    rfl
  rw [E]
  exact D.baseDenominator_unit ha

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
