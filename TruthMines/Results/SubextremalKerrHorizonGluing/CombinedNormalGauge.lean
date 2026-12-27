module

public import TruthMines.Results.SubextremalKerrHorizonGluing.DiagonalNormalCovariance
public import TruthMines.Results.SubextremalKerrHorizonGluing.GeneratorReparameterization
public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrStationarity

/-!
# Simultaneous outgoing parametrisation and transverse dilation

These are exact coordinate changes on the ambient metric. The affine Killing
boost is the special case in which the two diagonal scales are reciprocal.
-/

@[expose] public section
noncomputable section

open Set Matrix
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing
open TruthMines.BlackHoleUniqueness

def normalGauge (c : ℝ) (f : ℝ→ℝ) (z : Vec4) : Vec4 :=
  uDilation4 c (generatorChange f z)

def gaugeJet (c : ℝ) (f : ℝ→ℝ) (J : DoubleNullJetData4) : DoubleNullJetData4 :=
  generatorJet f (scaleUJetData4 c J)

lemma generatorChange_basis (f : ℝ→ℝ) :
    generatorChange f=(fun z=>z 0•basisVec4 0+f (z 1)•basisVec4 1+
      z 2•basisVec4 2+z 3•basisVec4 3) := by
  funext z; ext i; fin_cases i <;> simp [basisVec4_apply]

lemma contDiffOn_generatorChange {n : WithTop ℕ∞} {U : Set Vec4} {f : ℝ→ℝ}
    (hf : ContDiffOn ℝ n f ((fun z : Vec4=>z 1) '' U)) :
    ContDiffOn ℝ n (generatorChange f) U := by
  rw [generatorChange_basis]
  have h : ContDiffOn ℝ n (fun z:Vec4=>f (z 1)) U :=
    hf.comp (coordCLM4 1).contDiff.contDiffOn (fun z hz=>⟨z,hz,rfl⟩)
  have h0 : ContDiffOn ℝ n (fun z:Vec4=>z 0•basisVec4 0) U :=
    (coordCLM4 0).contDiff.contDiffOn.smul contDiffOn_const
  have h1 : ContDiffOn ℝ n (fun z:Vec4=>f (z 1)•basisVec4 1) U := h.smul contDiffOn_const
  have h2 : ContDiffOn ℝ n (fun z:Vec4=>z 2•basisVec4 2) U :=
    (coordCLM4 2).contDiff.contDiffOn.smul contDiffOn_const
  have h3 : ContDiffOn ℝ n (fun z:Vec4=>z 3•basisVec4 3) U :=
    (coordCLM4 3).contDiff.contDiffOn.smul contDiffOn_const
  exact ((h0.add h1).add h2).add h3

lemma differentiableAt_generatorChange {f : ℝ→ℝ} {z : Vec4}
    (hf : DifferentiableAt ℝ f (z 1)) :
    DifferentiableAt ℝ (generatorChange f) z := by
  rw [generatorChange_basis]
  have h0 : DifferentiableAt ℝ (fun w:Vec4=>w 0•basisVec4 0) z :=
    (differentiableAt_coord4 0 z).smul (differentiableAt_const _)
  have h1 : DifferentiableAt ℝ (fun w:Vec4=>f (w 1)•basisVec4 1) z :=
    (hf.comp z (differentiableAt_coord4 1 z)).smul (differentiableAt_const _)
  have h2 : DifferentiableAt ℝ (fun w:Vec4=>w 2•basisVec4 2) z :=
    (differentiableAt_coord4 2 z).smul (differentiableAt_const _)
  have h3 : DifferentiableAt ℝ (fun w:Vec4=>w 3•basisVec4 3) z :=
    (differentiableAt_coord4 3 z).smul (differentiableAt_const _)
  exact ((h0.add h1).add h2).add h3

lemma jacobian_normalGauge {c : ℝ} {f : ℝ→ℝ} {z : Vec4}
    (hf : DifferentiableAt ℝ f (z 1)) :
    jacobianMat4 (normalGauge c f) z =
      Matrix.diagonal ![c,deriv f (z 1),1,1] := by
  change jacobianMat4 (uDilation4 c ∘ generatorChange f) z = _
  rw [jacobianMat4_comp ((contDiff_uDilation4 (n:=1) c).differentiable (by norm_num) _)
    (differentiableAt_generatorChange hf),jacobianMat4_uDilation4,jacobian_generatorChange hf]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_four,Matrix.diagonal]

lemma det_normalGauge {c : ℝ} {f : ℝ→ℝ} {z : Vec4}
    (hf : DifferentiableAt ℝ f (z 1)) :
    (jacobianMat4 (normalGauge c f) z).det=c*deriv f (z 1) := by
  rw [jacobian_normalGauge hf,Matrix.det_diagonal]
  simp [Fin.prod_univ_four]

theorem pullback_gaugeJet {c : ℝ} {f : ℝ→ℝ} (J : DoubleNullJetData4) (z : Vec4)
    (hc : 0≤c) (hf : DifferentiableAt ℝ f (z 1)) (hpos : 0≤deriv f (z 1)) :
    pullbackSym2_4 (normalGauge c f) (jetDoubleNullMetric4 J) z =
      jetDoubleNullMetric4 (gaugeJet c f J) z := by
  change pullbackSym2_4 (uDilation4 c ∘ generatorChange f) _ _ = _
  rw [pullbackSym2_4_comp _ ((contDiff_uDilation4 (n:=1) c).differentiable (by norm_num) _)
      (differentiableAt_generatorChange hf)]
  have h : pullbackSym2_4 (uDilation4 c) (jetDoubleNullMetric4 J)=
      jetDoubleNullMetric4 (scaleUJetData4 c J) :=
    funext (pullback_uDilation4_jetDoubleNullMetric4 hc J)
  rw [h,pullback_generatorJet _ _ hf hpos]
  rfl

lemma normalGauge_line (c : ℝ) (f : ℝ→ℝ) (z : Vec4) (t : ℝ) :
    normalGauge c f (z+t•basisVec4 0)=normalGauge c f z+(c*t)•basisVec4 0 := by
  ext i; fin_cases i <;> simp [normalGauge,basisVec4_apply,mul_add]

lemma normalGauge_weights_line (c : ℝ) (f : ℝ→ℝ) (z : Vec4) (t : ℝ) :
    (![c,deriv f ((z+t•basisVec4 0) 1),1,1]: Fin 4→ℝ)=
      ![c,deriv f (z 1),1,1] := by
  simp [basisVec4_apply]

end TruthMines.SubextremalKerrHorizonGluing
