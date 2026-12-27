/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Average
public import TruthMines.Results.TripleProductBasic.Statement.Convergence

/-!
# The two changes of angular and additive variables
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open Finset

variable {v}

variable (s : Perm)

private def reorder (α : Type) [MeasurableSpace α] : (B → α) ≃ᵐ (B → α) :=
  MeasurableEquiv.piCongrLeft (fun _ => α) s.symm

private lemma reorder_eq {α : Type} [MeasurableSpace α] (a : B → α) :
    reorder s α a = a ∘ s := by
  funext i
  obtain ⟨j,rfl⟩ := s.symm.surjective i
  rw [Function.comp_apply,Equiv.apply_symm_apply]
  exact Equiv.piCongrLeft_apply_apply (fun _ => α) s.symm a j

private lemma preserve {α : Type} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] :
    MeasurePreserving (reorder s α) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) :=
  measurePreserving_piCongrLeft (α := fun _ => α) (fun _ => μ) s.symm

private def change : Domain v ≃ᵐ Domain v :=
  (reorder s _).prodCongr ((reorder s _).prodCongr (MeasurableEquiv.refl _))

private lemma preserve_change : MeasurePreserving (change (v := v) s) (volume v) (volume v) := by
  unfold volume angularHaar tensorHaar angles change
  exact (preserve s _).prod ((preserve s _).prod (MeasurePreserving.id _))

variable (x : Base) (p : ℤ) (f : Section v) (χ : Scale v)

public lemma pull_orbital :
    orbital v χ (pull s f) x p = orbital v χ f (x.permute s) p := by
  have h₁ := preserve s (unitAdditiveHaar v)
  have h₂ : MeasurePreserving (reorder s _) (angularHaar v) (angularHaar v) := by
    unfold angularHaar angles
    exact preserve s _
  unfold orbital
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  dsimp only
  conv_rhs => rw [← h₂.integral_comp']
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun w => ?_
  unfold tensorHaar
  dsimp only
  conv_rhs => rw [← h₁.integral_comp']
  simp only [pull,oscillator,reorder_eq,permute_joint]

public lemma pull_norm : fiberNorm v (pull s f) x = fiberNorm v f (x.permute s) := by
  unfold fiberNorm
  conv_rhs => rw [← (preserve_change (v := v) s).integral_comp']
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun a => ?_
  change ‖f (x.permute s) (a.1 ∘ s) (a.2.1 ∘ s) a.2.2‖ =
    ‖f (x.permute s) (reorder s _ a.1) (reorder s _ a.2.1) a.2.2‖
  rw [reorder_eq,reorder_eq]

public lemma permute_weight (P : Parameters) (α : Satake) (W : Functions v) :
    weight v (P.permute s) (α ∘ s) (W ∘ s) (x.permute s) p = weight v P α W x p := by
  unfold weight
  simp_rw [Parameters.permute_Z]
  exact congrArg (P.X ^ p * ·) (Equiv.prod_comp s fun i =>
    P.Y i ^ x.κ i * P.Z (rootQ v) i ^ x.T i * radial v (α i) (W i) x p i)

public lemma Parameters.permute_integralCone {P : Parameters} {S : ℝ} (h : P.integralCone S) :
    (P.permute s).integralCone S := by
  obtain ⟨hy,r,R,u,θ,hr,hR,hD,hu,hθ,hθ',hu',hX,hY,hZ⟩ := h
  exact ⟨fun i => hy (s i),r,R,u,θ,hr,hR,fun i => hD (s i),hu,hθ,hθ',hu',hX,
    fun i => hY (s i),fun i => by rw [permute_Z]; exact hZ (s i)⟩

@[expose] public def permuteShells : Base × ℤ ≃ Base × ℤ where
  toFun t := (t.1.permute s,t.2)
  invFun t := (t.1.permute s.symm,t.2)
  left_inv t := by simp [Base.permute,Function.comp_def]
  right_inv t := by simp [Base.permute,Function.comp_def]

end TruthMines.Results.TripleProductBasic
