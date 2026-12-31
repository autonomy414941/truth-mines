module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Intrinsic
import Mathlib.Tactic.Abel

/-!
# Lifting precisely when the obstruction vanishes

A finite expansion suffices for the correction even if the coefficient
ideal has infinite dimension. The resulting cochain differs from the
input by an element of J ⊗ A¹.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity

open TensorProduct Module

variable {K B R : Type*} [Field K] [CommRing B] [Algebra K B] [Ring R] [Algebra K R]
  {P : Pair K R} {m J : Ideal B} {x y : B ⊗[K] R}

namespace Pair.Lift

private theorem correction_terms (h : P.Lift m J x)
    (hz : h.obstructionTensor = 0)
    (p : B →ₗ[K] J.restrictScalars K) :
    ∃ y ∈ coefficients J (P.degree 1),
      TensorProduct.map ((J.restrictScalars K).subtype.comp p) (LinearMap.id : R →ₗ[K] R)
        (P.defect x) - P.D.lTensor B y ∈ coefficients (⊤ : Ideal B) P.I := by
  classical
  let S := J.restrictScalars K
  let b := Module.Free.chooseBasis K S
  let u := TensorProduct.map p (LinearMap.id : R →ₗ[K] R) (P.defect x)
  obtain ⟨s,hs⟩ := sum_extract b u
  have ht := congrArg (TensorProduct.map S.subtype (LinearMap.id : R →ₗ[K] R))
    (hs s (Finset.Subset.refl s))
  have he (v : B ⊗[K] R) :
      TensorProduct.map S.subtype (LinearMap.id : R →ₗ[K] R)
        (TensorProduct.map p (LinearMap.id : R →ₗ[K] R) v) =
      TensorProduct.map (S.subtype.comp p) (LinearMap.id : R →ₗ[K] R) v := by
    induction v using TensorProduct.inductionOn with
    | tmul a c => simp
    | add a c ha hc => rw [map_add,map_add,ha,hc,map_add]
  simp only [u, map_sum, TensorProduct.map_tmul, LinearMap.id_apply,
    Submodule.subtype_apply, he] at ht
  have hp (i) : ∃ w ∈ P.degree 1, extract S (b.coord i) u - P.D w ∈ P.I := by
    have e := (h.tensor_eq_zero.mp hz) ((b.coord i).comp p)
    obtain ⟨w,hw,h'⟩ := (P.lieQuotient.toH_eq_zero 2 (h.cycle _)).mp e
    refine ⟨w,hw,?_⟩
    unfold u
    rw [extract_map B]
    exact h'
  choose w hw hw' using hp
  refine ⟨∑ i ∈ s, (b i).val ⊗ₜ[K] w i,
    Submodule.sum_mem _ (fun i _ => coefficients.tmul (b i).property (hw i)),?_⟩
  change TensorProduct.map (S.subtype.comp p) (LinearMap.id : R →ₗ[K] R) _ - _ ∈ _
  rw [← ht, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [LinearMap.lTensor_tmul, ← tmul_sub]
  exact coefficients.tmul Submodule.mem_top (hw' i)

/-- Construct a primitive with coefficients in the small ideal, up
to the Lie ideal. -/
theorem correction (h : P.Lift m J x) (hz : h.obstructionTensor = 0) :
    ∃ y ∈ coefficients J (P.degree 1),
      P.defect x - P.D.lTensor B y ∈ coefficients (⊤ : Ideal B) P.I := by
  let S := J.restrictScalars K
  obtain ⟨p,hp⟩ := retraction S
  let q := TensorProduct.map (S.subtype.comp p) (LinearMap.id : R →ₗ[K] R)
  obtain ⟨y,hy,hy'⟩ := h.correction_terms hz p
  have hv : P.defect x - q (P.defect x) ∈ coefficients (⊤ : Ideal B) P.I := by
    obtain ⟨v,hv,z,hz,he⟩ := Submodule.mem_sup.mp h.equation
    have hq : q z = z := by
      apply coefficients.induction hz
      · intro a ha c _
        have ha' : p a = ⟨a,ha⟩ := hp ⟨a,ha⟩
        simp [q,ha']
      · intro a c ha hc
        rw [map_add,ha,hc]
    rw [← he,map_add,hq,add_sub_add_right_eq_sub]
    apply Submodule.sub_mem _ hv
    apply coefficients.induction hv
    · intro a _ c hc
      unfold q
      rw [TensorProduct.map_tmul, LinearMap.id_apply]
      exact coefficients.tmul Submodule.mem_top hc
    · intro a c ha hc
      rw [map_add]
      exact Submodule.add_mem _ ha hc
  refine ⟨y,hy,?_⟩
  change q (P.defect x) - P.D.lTensor B y ∈ _ at hy'
  simpa only [sub_add_sub_cancel] using Submodule.add_mem _ hv hy'

theorem defect_sub (h : P.Lift m J x) (hy : y ∈ coefficients J (P.degree 1)) :
    P.defect (x-y) = P.defect x - P.D.lTensor B y := by
  have h₁ := coefficients.kill h.small.annihilated h.point hy
  have h₂ := coefficients.kill (show J*m = ⊥ by rw [mul_comm,h.small.annihilated]) hy h.point
  have h₃ := coefficients.kill h.small.annihilated (coefficients.mono h.small.le le_rfl hy) hy
  rw [defect, defect, map_sub, sub_mul, mul_sub, mul_sub, h₁, h₂, h₃]
  abel

theorem lift_of_tensor_eq_zero (h : P.Lift m J x) (hz : h.obstructionTensor = 0) :
    ∃ y, x - y ∈ coefficients J (P.degree 1) ∧ P.MaurerCartan m y := by
  obtain ⟨u,hu,he⟩ := h.correction hz
  refine ⟨x-u,by rwa [sub_sub_cancel],Submodule.sub_mem _ h.point
    (coefficients.mono h.small.le le_rfl hu),?_⟩
  rwa [h.defect_sub hu]

end Pair.Lift
end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity
