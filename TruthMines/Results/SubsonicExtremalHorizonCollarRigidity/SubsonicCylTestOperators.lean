/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCylinderSkew
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCarlemanAlgebra

/-!
# Differential operators on the invariant compact periodic test space

These are algebraic linear endomorphisms of an invariant test
submodule, not bounded operators on a completed Hilbert space.
The exact commutator algebra applies as a ring identity on this
domain. Each generator is the previously established differential
operator of the true cylindrical coordinates.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

def cylTestSpace (P:ℝ) : Submodule ℝ (E→ℝ) where
  carrier := {f | CylTest P f}
  zero_mem' := CylTest.zero P
  add_mem' := fun hf hg=>hf.add hg
  smul_mem' := fun a _ hf=>hf.const_mul a

abbrev CylTestFn (P:ℝ) := ↥(cylTestSpace P)

instance cylTestFnCoeFun (P:ℝ) : CoeFun (CylTestFn P) (fun _=>E→ℝ) :=
  ⟨fun f=>f.val⟩

lemma cylTestFn_property {P:ℝ} (f:CylTestFn P) : CylTest P (f:E→ℝ) :=
  f.property

def cylMultiplicationEnd {P:ℝ} (a:E→ℝ) (ha:CylCoeff P a) :
    Module.End ℝ (CylTestFn P) where
  toFun f:=⟨fun z=>a z*f z,(cylTestFn_property f).coeff_mul ha⟩
  map_add' f g:=by
    ext z
    change a z*(f z+g z)=a z*f z+a z*g z
    ring
  map_smul' r f:=by
    ext z
    change a z*(r*f z)=r*(a z*f z)
    ring

def cylSkewEnd {P:ℝ} (μ:E→ℝ) (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    (X:E→E) (hX:∀ i,CylCoeff P (fun z=>X z i)) :
    Module.End ℝ (CylTestFn P) where
  toFun f:=⟨cylSkewDerivative μ X f,(cylTestFn_property f).skew hμ hpos hX⟩
  map_add' f g:=by
    ext z
    change cylSkewDerivative μ X (fun y=>f y+g y) z=
      cylSkewDerivative μ X f z+cylSkewDerivative μ X g z
    unfold cylSkewDerivative
    rw [cylDirection_add isOpen_univ (X:=X) (cylTestFn_property f).smooth.contDiffOn
      (cylTestFn_property g).smooth.contDiffOn (mem_univ z)]
    ring
  map_smul' a f:=by
    ext z
    change cylSkewDerivative μ X (fun y=>a*f y) z=a*cylSkewDerivative μ X f z
    unfold cylSkewDerivative
    rw [cylDirection_mul isOpen_univ (X:=X) (f:=fun _=>a) contDiffOn_const
      (cylTestFn_property f).smooth.contDiffOn (mem_univ z)]
    have h0:cylDirection X (fun _=>a) z=0 := by
      unfold cylDirection
      simp [D,Coordinate.partialAlong_const]
    rw [h0]
    ring

def cylDivergenceEnd {P:ℝ} (μ:E→ℝ) (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    (J:MetricField) (hJ:∀ i j,CylCoeff P (fun z=>J z i j)) :
    Module.End ℝ (CylTestFn P) where
  toFun f:=⟨cylDivergenceOperator μ J f,(cylTestFn_property f).divOp hμ hpos hJ⟩
  map_add' f g:=by
    ext z
    change cylDivergenceOperator μ J (fun y=>f y+g y) z=
      cylDivergenceOperator μ J f z+cylDivergenceOperator μ J g z
    exact cylDivergenceOperator_add isOpen_univ (fun i j=>(hJ i j).smooth.contDiffOn)
      (cylTestFn_property f).smooth.contDiffOn (cylTestFn_property g).smooth.contDiffOn (mem_univ z)
  map_smul' a f:=by
    ext z
    change cylDivergenceOperator μ J (fun y=>a*f y) z=a*cylDivergenceOperator μ J f z
    unfold cylDivergenceOperator
    have he (y:E) : cylFlux J (fun p=>a*f p) y=a • cylFlux J f y := by
      funext i
      unfold cylFlux
      have h (j:I) : D j (fun p=>a*f p) y=a*D j f y := by
        unfold D
        rw [Coordinate.partialAlong_mul e (differentiableAt_const _)
          ((cylTestFn_property f).smooth.differentiable (by simp)).differentiableAt,
          Coordinate.partialAlong_const,zero_mul,zero_add]
      simp_rw [h,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _=>by ring
    rw [cylDiv_congr isOpen_univ (fun y _=>he y) (mem_univ z),
      cylDiv_smul isOpen_univ (cylFlux_smooth isOpen_univ
        (fun i j=>(hJ i j).smooth.contDiffOn) (cylTestFn_property f).smooth.contDiffOn)
        (f:=fun _=>a) contDiffOn_const (mem_univ z)]
    have h0:cylDirection (cylFlux J f) (fun _=>a) z=0 := by
      unfold cylDirection
      simp [D,Coordinate.partialAlong_const]
    rw [h0,add_zero]

/-- The exact commutator of the skew derivative and a multiplier. -/
theorem cylSkewEnd_mul {P:ℝ} (μ:E→ℝ) (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    (X:E→E) (hX:∀ i,CylCoeff P (fun z=>X z i))
    (a:E→ℝ) (ha:CylCoeff P a) :
    cylSkewEnd μ hμ hpos X hX*cylMultiplicationEnd a ha=
      cylMultiplicationEnd a ha*cylSkewEnd μ hμ hpos X hX+
      cylMultiplicationEnd (cylDirection X a) (ha.direction hX) := by
  ext f z
  change cylSkewDerivative μ X (fun y=>a y*f y) z=
    a z*cylSkewDerivative μ X f z+cylDirection X a z*f z
  exact cylSkewDerivative_product isOpen_univ ha.smooth.contDiffOn
    (cylTestFn_property f).smooth.contDiffOn (mem_univ z)

/-- The true tangential multiplier commutes with its divergence
operator whenever the actual principal flux of the multiplier is zero. -/
theorem cylDivergenceEnd_mul {P:ℝ} (μ:E→ℝ) (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    (J:MetricField) (hJ:∀ i j,CylCoeff P (fun z=>J z i j))
    (hs:∀ z,(J z).IsSymm) (a:E→ℝ) (ha:CylCoeff P a)
    (hflux:∀ z,cylFlux J a z=0) :
    cylDivergenceEnd μ hμ hpos J hJ*cylMultiplicationEnd a ha=
      cylMultiplicationEnd a ha*cylDivergenceEnd μ hμ hpos J hJ := by
  ext f z
  change cylDivergenceOperator μ J (fun y=>a y*f y) z=
    a z*cylDivergenceOperator μ J f z
  have hdiv:cylDivergenceOperator μ J a z=0 := by
    unfold cylDivergenceOperator
    rw [cylDiv_congr isOpen_univ (Y:=fun _=>0) (fun y _=>hflux y) (mem_univ z)]
    unfold cylDiv cylPlainDiv cylDirection
    simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,
      show ∀ i:I,D i (fun _ :E=>(0:ℝ)) z=0 from fun i=>Coordinate.partialAlong_const e i 0 z]
  rw [cylDivergenceOperator_mul isOpen_univ (fun i j=>(hJ i j).smooth.contDiffOn)
    (fun _ _=>hs _) ha.smooth.contDiffOn (cylTestFn_property f).smooth.contDiffOn (mem_univ z),hdiv]
  have he:cylDirection (cylFlux J f) a z=0 := by
    unfold cylDirection cylFlux
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hh (i:I):(∑ j:I,J z j i*D i f z*D j a z)=D i f z*cylFlux J a z i := by
      unfold cylFlux
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _=>by
        rw [show J z j i=J z i j from congrFun (congrFun (hs z) i) j]
        ring
    simp_rw [hh,hflux,Pi.zero_apply,mul_zero,Finset.sum_const_zero]
  rw [he]
  ring

lemma cylMultiplicationEnd_comm {P:ℝ} (a b:E→ℝ) (ha:CylCoeff P a) (hb:CylCoeff P b) :
    cylMultiplicationEnd a ha*cylMultiplicationEnd b hb=
      cylMultiplicationEnd b hb*cylMultiplicationEnd a ha := by
  ext f z
  change a z*(b z*f z)=b z*(a z*f z)
  ring

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
