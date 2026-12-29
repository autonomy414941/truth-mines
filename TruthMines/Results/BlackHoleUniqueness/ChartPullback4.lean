module

public import TruthMines.Results.BlackHoleUniqueness.Calculus4

/-!
# Composition and tangent action of four-dimensional metric pullbacks

Shared by the stationary non-isometry proofs and dynamical vacuum Cauchy
comparison. All derivative statements are local at the indicated point.
-/
@[expose] public section
noncomputable section
open Filter Finset Function Matrix Set Topology
open scoped ContDiff
namespace TruthMines.BlackHoleUniqueness

lemma pullbackSym2_4_to_bilinForm4 {Φ : Vec4 → Vec4} {g₁ g₂ : Sym2Field4} {x : Vec4}
    (hΦ : DifferentiableAt ℝ Φ x) (hpb : pullbackSym2_4 Φ g₂ x = g₁ x) (u v : Vec4) :
    bilinForm4 (g₂ (Φ x)) (fderiv ℝ Φ x u) (fderiv ℝ Φ x v) = bilinForm4 (g₁ x) u v := by
  have hvec : ∀ w : Vec4, ∀ α : Fin 4,
      (fderiv ℝ Φ x w) α = ∑ μ : Fin 4, w μ * jacobianMat4 Φ x α μ := by
    intro w α
    have hcoord : HasFDerivAt (fun z => (Φ z) α) ((coordCLM4 α).comp (fderiv ℝ Φ x)) x :=
      (coordCLM4 α).hasFDerivAt.comp x hΦ.hasFDerivAt
    change ((coordCLM4 α).comp (fderiv ℝ Φ x)) w = _
    rw [← hcoord.fderiv, fderiv_apply_eq_sum_pderiv4]
    rfl
  rw [← hpb]
  unfold bilinForm4
  simp only [hvec u, hvec v, pullbackSym2_4_apply, Fin.sum_univ_four]
  ring

lemma jacobianMat4_comp {Φ₂ Φ₁ : Vec4 → Vec4} {x : Vec4}
    (h₂ : DifferentiableAt ℝ Φ₂ (Φ₁ x)) (h₁ : DifferentiableAt ℝ Φ₁ x) :
    jacobianMat4 (Φ₂ ∘ Φ₁) x = jacobianMat4 Φ₂ (Φ₁ x) * jacobianMat4 Φ₁ x := by
  ext m a
  have h2m : DifferentiableAt ℝ (fun w => Φ₂ w m) (Φ₁ x) :=
    (coordCLM4 m).differentiableAt.comp (Φ₁ x) h₂
  simp only [jacobianMat4, Matrix.mul_apply]
  exact pderiv4_comp_vec4 h2m h₁ a

lemma pullbackSym2_4_comp {Φ₂ Φ₁ : Vec4 → Vec4} {T : Sym2Field4} {x : Vec4}
    (h₂ : DifferentiableAt ℝ Φ₂ (Φ₁ x)) (h₁ : DifferentiableAt ℝ Φ₁ x) :
    pullbackSym2_4 (Φ₂ ∘ Φ₁) T x = pullbackSym2_4 Φ₁ (pullbackSym2_4 Φ₂ T) x := by
  unfold pullbackSym2_4
  simp only [Function.comp_apply, jacobianMat4_comp h₂ h₁, Matrix.transpose_mul, Matrix.mul_assoc]

end TruthMines.BlackHoleUniqueness
