module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube.PacketAnalytic

/-! The full complex relative-coordinate phase in the true physical
suffix momenta. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Complex Function
open scoped Topology BigOperators ContDiff SchwartzMap InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube

abbrev ComplexGaps (k : ℕ) := Fin k→Fin 4→ℂ

def suffixMomentumAfterCLM (n m : ℕ) : Flat n→L[ℝ]Euclidean4 :=
  ({ toFun := suffixMomentumAfter n m
     map_add' := by
       intro x y
       simp [suffixMomentumAfter,Finset.sum_add_distrib]
     map_smul' := by
       intro c x
       simp [suffixMomentumAfter,Finset.smul_sum] } : Flat n→ₗ[ℝ]Euclidean4).toContinuousLinearMap

@[simp] theorem suffixMomentumAfterCLM_apply (n m : ℕ) (p : Flat n) :
    suffixMomentumAfterCLM n m p=suffixMomentumAfter n m p := rfl

/-- Real and imaginary physical four-vector components of a relative
complex coordinate. -/
def gapRe {k : ℕ} (w : ComplexGaps k) (i : Fin k) : Euclidean4 :=
  WithLp.toLp 2 (fun μ=>(w i μ).re)

def gapIm {k : ℕ} (w : ComplexGaps k) (i : Fin k) : Euclidean4 :=
  WithLp.toLp 2 (fun μ=>(w i μ).im)

def gapImCLM (k : ℕ) (i : Fin k) : ComplexGaps k→L[ℝ]Euclidean4 :=
  ({ toFun := fun w=>gapIm w i
     map_add' := by
       intro a b
       ext μ
       simp [gapIm]
     map_smul' := by
       intro c a
       ext μ
       simp [gapIm,Complex.smul_im] } : ComplexGaps k→ₗ[ℝ]Euclidean4).toContinuousLinearMap

@[simp] theorem gapImCLM_apply (k : ℕ) (i : Fin k) (w : ComplexGaps k) :
    gapImCLM k i w=gapIm w i := rfl

def phaseValue (k : ℕ) (w : ComplexGaps k) (p : Flat (k+1)) : ℂ :=
  (((2*Real.pi : ℝ):ℂ)*Complex.I)*∑ i : Fin k,∑ μ : Fin 4,
    (suffixMomentumAfter (k+1) (i.val+1) p μ : ℂ)* w i μ

def phaseAt (k : ℕ) (w : ComplexGaps k) : Flat (k+1)→L[ℝ]ℂ :=
  ({ toFun := phaseValue k w
     map_add' := by
       intro x y
       simp only [phaseValue,←suffixMomentumAfterCLM_apply,map_add,PiLp.add_apply,
         Complex.ofReal_add,add_mul,Finset.sum_add_distrib,mul_add]
     map_smul' := by
       intro c x
       simp only [phaseValue,←suffixMomentumAfterCLM_apply,map_smul,PiLp.smul_apply,
         smul_eq_mul,Complex.ofReal_mul,RingHom.id_apply,Complex.real_smul]
       simp only [mul_assoc,←Finset.mul_sum]
       try ring } : Flat (k+1)→ₗ[ℝ]ℂ).toContinuousLinearMap

@[simp] theorem phaseAt_apply (k : ℕ) (w : ComplexGaps k) (p : Flat (k+1)) :
    phaseAt k w p=phaseValue k w p := rfl

/-- A bounded phase map into real momentum-linear functionals, whose
coordinate variable is actually complex-linear. -/
def complexPhase (k : ℕ) : ComplexGaps k→L[ℝ](Flat (k+1)→L[ℝ]ℂ) :=
  ({ toFun := phaseAt k
     map_add' := by
       intro v w
       ext p
       simp only [phaseAt_apply,phaseValue,Pi.add_apply,mul_add,Finset.sum_add_distrib,
         ContinuousLinearMap.add_apply]
     map_smul' := by
       intro c w
       ext p
       simp only [phaseAt_apply,phaseValue,Pi.smul_apply,Complex.real_smul,
         ContinuousLinearMap.smul_apply,RingHom.id_apply]
       simp only [mul_left_comm _ (c:ℂ),←Finset.mul_sum]
       try ring } : ComplexGaps k→ₗ[ℝ](Flat (k+1)→L[ℝ]ℂ)).toContinuousLinearMap

@[simp] theorem complexPhase_apply (k : ℕ) (w : ComplexGaps k) (p : Flat (k+1)) :
    complexPhase k w p=phaseValue k w p := rfl

theorem complexPhase_complex (k : ℕ) (c : ℂ) (w : ComplexGaps k) (p : Flat (k+1)) :
    complexPhase k (c•w) p=c*complexPhase k w p := by
  simp only [complexPhase_apply,phaseValue,Pi.smul_apply,smul_eq_mul]
  simp only [mul_left_comm _ c,←Finset.mul_sum]
  try ring

theorem complexPhase_real (k : ℕ) (w : ComplexGaps k) (p : Flat (k+1)) :
    (complexPhase k w p).re=-(2*Real.pi)*∑ i : Fin k,
      inner ℝ (gapIm w i) (suffixMomentumAfter (k+1) (i.val+1) p) := by
  simp only [complexPhase_apply,phaseValue,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,zero_sub,add_zero,zero_add,mul_one,
    Complex.im_sum]
  rw [←neg_mul]
  congr 1
/-- The exact forward tube, with the physical (open Lorentz cone)
condition on every imaginary consecutive four-vector. -/
def forwardTube (k : ℕ) : Set (ComplexGaps k) :=
  {w | ∀ i,gapIm w i∈openForwardCone}

theorem openForwardCone_isOpen : IsOpen openForwardCone := by
  let L : Euclidean4→L[ℝ]EuclideanSpace ℝ (Fin 3) :=
    ({ toFun := spatialPart,map_add' := spatialPart_add,
       map_smul' := spatialPart_smul } : Euclidean4→ₗ[ℝ]EuclideanSpace ℝ (Fin 3)).toContinuousLinearMap
  exact isOpen_lt L.continuous.norm (show Continuous (fun p : Euclidean4=>p 0) by fun_prop)

theorem forwardTube_isOpen (k : ℕ) : IsOpen (forwardTube k) := by
  rw [show forwardTube k=⋂ i : Fin k,(gapImCLM k i)⁻¹' openForwardCone from by
    ext w; simp [forwardTube]]
  exact isOpen_iInter_of_finite fun i=>openForwardCone_isOpen.preimage (gapImCLM k i).continuous

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube
