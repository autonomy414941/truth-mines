module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.ReferenceWeight
import Mathlib.Tactic

/-! # An exact joint witness, not a choice of unrelated pointwise jets

The explicit metric and a pair of oriented separated coordinates realize
every connection and weight equation on the same open rectangle. -/
@[expose] public section
noncomputable section
open Complex
open scoped ComplexConjugate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open Gauge FourCurrent

def referenceFields (l M a : ℝ) (R U : ℝ→ℝ) : Fields where
  w:=areaWeight l M a R U
  T:=fun _=>0
  U:=fun _=>0
  P:=fun _=>0
  Q:=fun _=>0
  A:=fun z=>signedFrame l M a 1 (R z.re) (U z.im)
  C:=fun z=>signedFrame l M a (-1) (R z.re) (U z.im)
  L:=fun z=>physicalL l M a (R z.re) (U z.im)
  B:=fun z=>coulombConnection l M a (R z.re) (U z.im)
  n₂:=fun z=>physicalEnergy l M a (R z.re) (U z.im)

theorem exact_jet {l M a : ℝ} (R U : ℝ→ℝ) {z : ℂ} (hl : 0≤l) (hM : 0≤M)
    (hr : 0<R z.re) (hu : (U z.im)^2<1) (hd : 0<Radial.delta l M a (R z.re))
    (rLine : HasDerivAt R (dr l M a (R z.re)) z.re)
    (uLine : HasDerivAt U (-polRoot l a (U z.im)) z.im) :
    let f:=referenceFields l M a R U
    0<f.w z ∧ Jet f z ∧ (f.A z,f.C z)=chiralPair l M a (R z.re) (U z.im) := by
  have hq : 0<Background.angular l a (U z.im) := by
    unfold Background.angular
    exact mul_pos (sub_pos.mpr hu) (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (mul_nonneg hl (sq_nonneg _)) (sq_nonneg _)))
  obtain ⟨ac,Lp,Lm,Bp,Bm⟩:=signed_identification hl hM hr hu hd
  have ap:=signedFrame_connection (t:=1) (Or.inl rfl) R U hr hd hq rLine uLine
  have cm:=signedFrame_connection (t:=-1) (Or.inr rfl) R U hr hd hq rLine uLine
  dsimp only at ap cm
  rw [Bp,Lp,Complex.conj_conj] at ap
  rw [Bm,Lm,neg_neg] at cm
  have wp:=weight_transport R U hl hd hq rLine uLine I
  have wm:=weight_transport R U hl hd hq rLine uLine (-I)
  dsimp only at wp wm
  have p : (xLog l M a (R z.re):ℂ)-I*(yLog l a (U z.im):ℂ)=conj (physicalL l M a (R z.re) (U z.im)) := by
    simpa [signedLog] using Lp
  have m : (xLog l M a (R z.re):ℂ)-(-I)*(yLog l a (U z.im):ℂ)=physicalL l M a (R z.re) (U z.im) := by
    simpa [signedLog] using Lm
  refine ⟨wp.1,?_,ac⟩
  refine ⟨wp.2.1,differentiableAt_const 0,differentiableAt_const 0,differentiableAt_const 0,
    differentiableAt_const 0,ap.1,cm.1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [referenceFields,p] using wp.2.2
  · simpa only [referenceFields,m] using wm.2.2
  · simp [referenceFields,d]
  · simp [referenceFields,d]
  · simpa only [referenceFields,Complex.ofReal_one,mul_one] using ap.2
  · simpa only [referenceFields,Complex.ofReal_neg,Complex.ofReal_one,mul_neg,mul_one] using cm.2
  · simp [referenceFields,d]
  · simp [referenceFields,d]

theorem reference_flux (l M a : ℝ) (R U : ℝ→ℝ) (i : Fin 2) :
    flux (referenceFields l M a R U).left (referenceFields l M a R U).right i=fun _=>0 := by
  fin_cases i <;> funext p <;> simp [flux,Fields.left,Fields.right,leftCurrent,rightCurrent,referenceFields]

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
