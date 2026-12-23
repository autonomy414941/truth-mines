module

public import TruthMines.Core.OperatorTheory.OperatorAlgebras.GroupVonNeumann

/-!
# The canonical trace of a group von Neumann algebra

The vector state `τ(T) = ⟪δ_1, T δ_1⟫` of the unit point mass is a faithful trace on `L(Γ)`, takes
the value `1` at the identity, and reads off the coefficient at the unit on group elements.

## References

* J. Dixmier, *Von Neumann Algebras*, Part III, Chapter 7.
* W. Lück, *L²-Invariants: Theory and Applications to Geometry and K-Theory*, Section 1.1.
-/

@[expose] public section

noncomputable section

open Set
open scoped InnerProductSpace ComplexOrder

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras

variable {Γ : Type*} [Group Γ]

/-- The canonical trace `τ(T) = ⟪δ_1, T δ_1⟫`. -/
def groupTrace : (lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2) →L[ℂ] ℂ :=
  (innerSL ℂ (pointMass (1 : Γ))).comp (ContinuousLinearMap.apply ℂ _ (pointMass (1 : Γ)))

theorem groupTrace_eq_inner (T : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2) :
    groupTrace T = ⟪pointMass (1 : Γ), T (pointMass 1)⟫_ℂ := rfl

theorem groupTrace_eq_apply (T : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2) :
    groupTrace T = T (pointMass 1) 1 := by
  classical
  rw [groupTrace_eq_inner, pointMass, lp.inner_single_left]
  simp

open Classical in
/-- The trace of a left translation is `1` at the unit and `0` elsewhere. -/
theorem groupTrace_leftTranslation (g : Γ) :
    groupTrace (leftTranslation g) = if g = 1 then 1 else 0 := by
  rw [groupTrace_eq_apply, leftTranslation_pointMass, mul_one, pointMass_apply]
  simp [eq_comm]

private theorem mem_centralizer_right {T : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2}
    (hT : T ∈ groupVonNeumann Γ) :
    T ∈ centralizer (range (rightTranslation (Γ := Γ))) := by
  rintro _ ⟨g, rfl⟩
  exact (mem_groupVonNeumann_iff Γ T).mp hT g

/-- **Trace property.** `τ(ab) = τ(ba)` on `L(Γ)`. -/
theorem groupTrace_mul_comm {a b : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2}
    (ha : a ∈ groupVonNeumann Γ) (hb : b ∈ groupVonNeumann Γ) :
    groupTrace (a * b) = groupTrace (b * a) := by
  rw [groupTrace_eq_apply, groupTrace_eq_apply]
  change a (b (pointMass 1)) 1 = b (a (pointMass 1)) 1
  rw [apply_eq_tsum_matrix a, apply_eq_tsum_matrix b, ← (Equiv.inv Γ).tsum_eq]
  refine tsum_congr fun h => ?_
  rw [apply_pointMass_of_mem_centralizer_right (mem_centralizer_right ha) _ 1,
    apply_pointMass_of_mem_centralizer_right (mem_centralizer_right hb) h 1]
  simp [mul_comm]

/-- Elements of `L(Γ)` are determined by their value at the unit point mass. -/
theorem groupVonNeumann_ext {S T : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2}
    (hS : S ∈ groupVonNeumann Γ) (hT : T ∈ groupVonNeumann Γ)
    (h : S (pointMass 1) = T (pointMass 1)) : S = T := by
  refine ext_pointMass fun g => ?_
  ext k
  rw [apply_pointMass_of_mem_centralizer_right (mem_centralizer_right hS) g k,
    apply_pointMass_of_mem_centralizer_right (mem_centralizer_right hT) g k, h]

/-- The canonical trace is positive. -/
theorem groupTrace_star_mul_self_nonneg
    (T : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2) : 0 ≤ groupTrace (star T * T) := by
  rw [groupTrace_eq_inner, ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right]
  exact RCLike.nonneg_iff.mpr ⟨inner_self_nonneg, inner_self_im _⟩

/-- **Faithfulness.** An element `T` of `L(Γ)` with `τ(T* T) = 0` vanishes. -/
theorem groupTrace_star_mul_self_eq_zero_iff
    {T : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2} (hT : T ∈ groupVonNeumann Γ) :
    groupTrace (star T * T) = 0 ↔ T = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  rw [groupTrace_eq_inner, ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_zero] at h
  exact groupVonNeumann_ext hT (zero_mem _) (by simpa using h)

end TruthMines.Core.OperatorTheory.OperatorAlgebras
