module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! # First jets of the scalar components of a moving tensor frame -/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Bundle
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.ScalarFirstJet
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
variable {p : M}
/-- Equality of true scalar first jets, including differentiability. In
particular this is stronger than equal values at the point. -/
structure Same (p : M) (f g : M → ℝ) : Prop where
  differentiable_left : MDifferentiableAt I 𝓘(ℝ,ℝ) f p
  differentiable_right : MDifferentiableAt I 𝓘(ℝ,ℝ) g p
  value : f p = g p
  derivative : ∀ t : TangentSpace I p, mvfderiv I f p t = mvfderiv I g p t
variable {I} {f g h k : M → ℝ}
theorem rate_sum {ι : Type*} [Fintype ι] (F : ι → M → ℝ)
    (hF : ∀ i, MDifferentiableAt I 𝓘(ℝ,ℝ) (F i) p) (t : TangentSpace I p) :
    mvfderiv I (∑ i, F i) p t = ∑ i, mvfderiv I (F i) p t := by
  classical
  have h := (HasMFDerivAt.sum (t := Finset.univ) (f := F) (f' := fun i => (mfderiv I 𝓘(ℝ,ℝ) (F i) p : TangentSpace I p →L[ℝ] ℝ))
    (fun i _ => (hF i).hasMFDerivAt)).mfderiv
  change (mfderiv I 𝓘(ℝ,ℝ) (∑ i, F i) p) t = _
  rw [h]
  let ev : (TangentSpace I p →L[ℝ] ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun L => L t
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact map_sum ev (fun i => (mfderiv I 𝓘(ℝ,ℝ) (F i) p : TangentSpace I p →L[ℝ] ℝ)) Finset.univ
theorem Same.mul (u : Same I p f g) (v : Same I p h k) : Same I p (f*h) (g*k) :=
  ⟨u.differentiable_left.mul v.differentiable_left,u.differentiable_right.mul v.differentiable_right,
   by simp [u.value,v.value],fun t => by
     simp only [mvfderiv_mul u.differentiable_left v.differentiable_left,mvfderiv_mul u.differentiable_right v.differentiable_right,
       add_apply,smul_apply,u.value,v.value,u.derivative,v.derivative]⟩
theorem Same.add (u : Same I p f g) (v : Same I p h k) : Same I p (f+h) (g+k) :=
  ⟨u.differentiable_left.add v.differentiable_left,u.differentiable_right.add v.differentiable_right,
   by simp [u.value,v.value],fun t => by
     simp only [mvfderiv_add u.differentiable_left v.differentiable_left,mvfderiv_add u.differentiable_right v.differentiable_right,
       add_apply,u.derivative,v.derivative]⟩
theorem Same.sub (u : Same I p f g) (v : Same I p h k) : Same I p (f-h) (g-k) :=
  ⟨u.differentiable_left.sub v.differentiable_left,u.differentiable_right.sub v.differentiable_right,
   by simp [u.value,v.value],fun t => by
     simp only [mvfderiv_sub u.differentiable_left v.differentiable_left,mvfderiv_sub u.differentiable_right v.differentiable_right,
       sub_apply,u.derivative,v.derivative]⟩
theorem Same.sum {ι : Type*} [Fintype ι] {F G : ι → M → ℝ}
    (h : ∀ i, Same I p (F i) (G i)) : Same I p (∑ i, F i) (∑ i, G i) :=
  ⟨.sum fun i _ => (h i).differentiable_left,.sum fun i _ => (h i).differentiable_right,
    by simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ => (h i).value,fun t => by
      rw [rate_sum F (fun i => (h i).differentiable_left),rate_sum G (fun i => (h i).differentiable_right)]
      exact Finset.sum_congr rfl fun i _ => (h i).derivative t⟩
theorem Same.const_of_zero (h : HasMFDerivAt I 𝓘(ℝ,ℝ) f p 0) : Same I p f (fun _ => f p) :=
  ⟨h.mdifferentiableAt,mdifferentiableAt_const,rfl,fun t => by unfold mvfderiv; rw [h.mfderiv,mfderiv_const]⟩
theorem Same.self (h : MDifferentiableAt I 𝓘(ℝ,ℝ) f p) : Same I p f f :=
  ⟨h,h,rfl,fun _ => rfl⟩
theorem Same.of_eventually (u : f =ᶠ[𝓝 p] g) (dg : MDifferentiableAt I 𝓘(ℝ,ℝ) g p) : Same I p f g :=
  ⟨dg.congr_of_eventuallyEq u,dg,u.self_of_nhds,fun t => DFunLike.congr_fun (Filter.EventuallyEq.mfderiv_eq u) t⟩
theorem Same.trans (u : Same I p f g) (v : Same I p g h) : Same I p f h :=
  ⟨u.differentiable_left,v.differentiable_right,u.value.trans v.value,
    fun t => (u.derivative t).trans (v.derivative t)⟩
end TruthMines.Core.Geometry.Lorentzian.ScalarFirstJet
