/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.VectorInversion
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Unitary realization on the ordinary vector fiber

Take the reflection fixing the orthogonal complement of the span of
f − ℱf. Inversion and adjointness put f + ℱf in the fixed space, so
this reflection realizes the integral transform on every test.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory
open scoped ComplexConjugate

variable {D : InducingData} {v w a b : Fiber}

private def Rel (D : InducingData) (v w : Fiber) : Prop :=
  ∃ (c : Kˣ) (f : V → ℂ), ‖c.val‖ ≤ 1 ∧ Adapted c f ∧
    (∀ᵐ x ∂vectorMass, v x = f x) ∧ ∀ᵐ x ∂vectorMass, w x = integralTransform D f x

private lemma Rel.symm (h : Rel D v w) : Rel D w v := by
  obtain ⟨c,f,hc,hf,hv,hw⟩ := h
  exact ⟨c,_,hc,hf.transform D,hw,by rw [vector_inversion D hf hc]; exact hv⟩

private lemma Rel.adjoint (h : Rel D v w) (k : Rel D a b) :
    inner ℂ v b = inner ℂ w a := by
  obtain ⟨_,f,_,hf,hv,hw⟩ := h
  obtain ⟨_,g,_,hg,ha,hb⟩ := k
  rw [L2.inner_def,L2.inner_def]
  trans ∫ x, conj (f x) * integralTransform D g x ∂vectorMass
  · apply integral_congr_ae
    filter_upwards [hv,hb] with x hx hy
    rw [RCLike.inner_apply,hx,hy,mul_comm]
  rw [vector_adjoint D hg.local_const.continuous hg.compact hf.local_const.continuous hf.compact]
  apply integral_congr_ae
  filter_upwards [hw,ha] with x hx hy
  rw [RCLike.inner_apply,hx,hy,mul_comm]

private def negativeSpace (D : InducingData) :=
  Submodule.span ℂ {x : Fiber | ∃ v w, Rel D v w ∧ x = v-w}

private lemma Rel.positive (h : Rel D v w) : v + w ∈ (negativeSpace D)ᗮ := by
  apply (Submodule.mem_orthogonal' _ _).mpr
  suffices negativeSpace D ≤ LinearMap.ker (innerSL ℂ (v+w)).toLinearMap from fun _ hu => this hu
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,k,rfl⟩
  change inner ℂ (v+w) (a-b) = 0
  rw [inner_sub_right,inner_add_left,inner_add_left,h.adjoint k,h.adjoint k.symm]
  ring

private lemma Rel.reflect (h : Rel D v w) : (negativeSpace D)ᗮ.reflection v = w := by
  have hn : v - w ∈ negativeSpace D := Submodule.subset_span ⟨v,w,h,rfl⟩
  have h₁ := Submodule.reflection_mem_subspace_eq_self h.positive
  have h₂ := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
    ((negativeSpace D).le_orthogonal_orthogonal hn)
  rw [map_add] at h₁
  rw [map_sub] at h₂
  apply smul_right_injective Fiber (two_ne_zero (α := ℂ))
  simp only [two_smul]
  calc
    _ = ((negativeSpace D)ᗮ.reflection v + (negativeSpace D)ᗮ.reflection w) +
        ((negativeSpace D)ᗮ.reflection v - (negativeSpace D)ᗮ.reflection w) := by abel
    _ = _ := by rw [h₁,h₂]; abel

public theorem fourier_exists (D : InducingData) : ∃ F, IsFourier D F := by
  refine ⟨(negativeSpace D)ᗮ.reflection,?_⟩
  intro f hf hs v hv
  obtain ⟨c,hc,ha⟩ := level_of_test hf hs
  have ht := ha.transform D
  have hm : MemLp (integralTransform D f) 2 vectorMass :=
    ht.local_const.continuous.memLp_of_hasCompactSupport ht.compact
  have he : Rel D v (hm.toLp _) := ⟨c,f,hc,ha,hv,hm.coeFn_toLp⟩
  rw [he.reflect]
  exact hm.coeFn_toLp

end TruthMines.Results.TripleProductFiberObstruction.Chart
