module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarDilation
public import TruthMines.Results.SubextremalKerrHorizonGluing.DirectionalRule

/-!
# Exact changes of the outgoing generator parameter

The change from a Killing parameter to an affine generator parameter
acts on the actual ambient double-null jet metric, not on a formal
list of surface variables. The transverse angular jets and normal
lapse jets are unchanged, the shift is multiplied by the generator
Jacobian, and the positive lapse by its square root.
-/

@[expose] public section
noncomputable section

open Set Matrix
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open Optics TruthMines.BlackHoleUniqueness

def generatorChange (f : ℝ→ℝ) (z : Vec4) : Vec4 :=
  mkVec4 (z 0) (f (z 1)) (z 2) (z 3)

@[simp] lemma generatorChange_zero (f : ℝ→ℝ) (z : Vec4) :
    generatorChange f z 0=z 0 := by simp [generatorChange]

@[simp] lemma generatorChange_one (f : ℝ→ℝ) (z : Vec4) :
    generatorChange f z 1=f (z 1) := by simp [generatorChange]

@[simp] lemma generatorChange_two (f : ℝ→ℝ) (z : Vec4) :
    generatorChange f z 2=z 2 := by simp [generatorChange]

@[simp] lemma generatorChange_three (f : ℝ→ℝ) (z : Vec4) :
    generatorChange f z 3=z 3 := by simp [generatorChange]

lemma generatorChange_proj (f : ℝ→ℝ) (z : Vec4) :
    generatorChange f (projH4 z)=projH4 (generatorChange f z) := by
  ext i
  fin_cases i <;> simp

lemma jacobian_generatorChange {f : ℝ→ℝ} {z : Vec4}
    (hf : DifferentiableAt ℝ f (z 1)) :
    jacobianMat4 (generatorChange f) z =
      !![1,0,0,0; 0,deriv f (z 1),0,0; 0,0,1,0; 0,0,0,1] := by
  have hd (j : Fin 4) :
      pderiv4 j (fun w=>f (w 1)) z=if j=1 then deriv f (z 1) else 0 := by
    by_cases hj : j=1
    · subst j
      simpa using ((PD.time z).comp hf.hasDerivAt).eq
    · simpa [hj] using ((PD.angle (z:=z) hj).comp hf.hasDerivAt).eq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobianMat4,hd,pderiv4_coord]

lemma det_generatorChange {f : ℝ→ℝ} {z : Vec4}
    (hf : DifferentiableAt ℝ f (z 1)) :
    (jacobianMat4 (generatorChange f) z).det=deriv f (z 1) := by
  rw [jacobian_generatorChange hf]
  have he : (!![1,0,0,0;0,deriv f (z 1),0,0;0,0,1,0;0,0,0,1]:Matrix (Fin 4) (Fin 4) ℝ)=
      Matrix.diagonal ![1,deriv f (z 1),1,1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  rw [he,Matrix.det_diagonal]
  simp [Fin.prod_univ_four]

def generatorJet (f : ℝ→ℝ) (J : DoubleNullJetData4) : DoubleNullJetData4 where
  Ω₀ z := Real.sqrt (deriv f (z 1))*J.Ω₀ (generatorChange f z)
  g22 z := J.g22 (generatorChange f z)
  g23 z := J.g23 (generatorChange f z)
  g33 z := J.g33 (generatorChange f z)
  b12 z := deriv f (z 1)*J.b12 (generatorChange f z)
  b13 z := deriv f (z 1)*J.b13 (generatorChange f z)
  k22 z := J.k22 (generatorChange f z)
  k23 z := J.k23 (generatorChange f z)
  k33 z := J.k33 (generatorChange f z)
  w1 z := J.w1 (generatorChange f z)
  b22 z := deriv f (z 1)*J.b22 (generatorChange f z)
  b23 z := deriv f (z 1)*J.b23 (generatorChange f z)
  h22 z := J.h22 (generatorChange f z)
  h23 z := J.h23 (generatorChange f z)
  h33 z := J.h33 (generatorChange f z)
  w2 z := J.w2 (generatorChange f z)
  b32 z := deriv f (z 1)*J.b32 (generatorChange f z)
  b33 z := deriv f (z 1)*J.b33 (generatorChange f z)
  tau3 z := J.tau3 (generatorChange f z)

lemma gamma22_generatorJet (f : ℝ→ℝ) (J : DoubleNullJetData4) (z : Vec4) :
    jetGamma22 (generatorJet f J) z=jetGamma22 J (generatorChange f z) := by
  simp [jetGamma22,generatorJet,generatorChange_proj]

lemma gamma23_generatorJet (f : ℝ→ℝ) (J : DoubleNullJetData4) (z : Vec4) :
    jetGamma23 (generatorJet f J) z=jetGamma23 J (generatorChange f z) := by
  simp [jetGamma23,generatorJet,generatorChange_proj]

lemma gamma33_generatorJet (f : ℝ→ℝ) (J : DoubleNullJetData4) (z : Vec4) :
    jetGamma33 (generatorJet f J) z=jetGamma33 J (generatorChange f z) := by
  simp [jetGamma33,generatorJet,generatorChange_proj]

lemma beta2_generatorJet (f : ℝ→ℝ) (J : DoubleNullJetData4) (z : Vec4) :
    jetBeta2 (generatorJet f J) z=deriv f (z 1)*jetBeta2 J (generatorChange f z) := by
  simp [jetBeta2,generatorJet,generatorChange_proj]
  ring

lemma beta3_generatorJet (f : ℝ→ℝ) (J : DoubleNullJetData4) (z : Vec4) :
    jetBeta3 (generatorJet f J) z=deriv f (z 1)*jetBeta3 J (generatorChange f z) := by
  simp [jetBeta3,generatorJet,generatorChange_proj]
  ring

lemma omega_generatorJet {f : ℝ→ℝ} (J : DoubleNullJetData4) (z : Vec4)
    (hf : 0≤deriv f (z 1)) :
    (jetOmega4 (generatorJet f J) z)^2=deriv f (z 1)*(jetOmega4 J (generatorChange f z))^2 := by
  simp only [jetOmega4,generatorJet,generatorChange_proj,generatorChange_zero,projH4_one]
  rw [mul_pow,mul_pow,Real.sq_sqrt hf]
  ring

theorem pullback_generatorJet {f : ℝ→ℝ} (J : DoubleNullJetData4) (z : Vec4)
    (hf : DifferentiableAt ℝ f (z 1)) (hpos : 0≤deriv f (z 1)) :
    pullbackSym2_4 (generatorChange f) (jetDoubleNullMetric4 J) z=
      jetDoubleNullMetric4 (generatorJet f J) z := by
  have hΩ := omega_generatorJet J z hpos
  ext i j
  dsimp [pullbackSym2_4]
  rw [jacobian_generatorChange hf]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      jetDoubleNullMetric4, doubleNullMetric4,gamma22_generatorJet,gamma23_generatorJet,
      gamma33_generatorJet,beta2_generatorJet,beta3_generatorJet,hΩ] <;>
    ring

end TruthMines.SubextremalKerrHorizonGluing
