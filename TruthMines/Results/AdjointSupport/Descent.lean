module

public import TruthMines.Results.AdjointSupport.Statement

/-! Descent through lower degrees by orthogonality. -/

public section

namespace TruthMines.Results.AdjointSupport

open LinearMap Submodule

variable {k ι : Type*} {V : ι → Type*} [Field k]
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

namespace Stages

variable (S : Stages k ι V)

/-- Lower degrees already known to be strict and nondegenerate. -/
def Below (i : ι) : Prop :=
  ∀ j, S.degree j < S.degree i →
    S.U j = S.N j ∧ Disjoint (S.N j) ((S.Q j).orthogonal (S.N j))

theorem regular (i : ι) (ih : S.Below i) :
    Disjoint (S.N i) ((S.Q i).orthogonal (S.N i)) := by
  rcases S.primitive i with h | ⟨j, hj, L, P, ha, hl, hp, hd⟩
  · exact h
  obtain ⟨he, hr⟩ := ih j hj
  apply Submodule.disjoint_def.mpr
  intro x hx ho
  have hv : P x = 0 := by
    refine Submodule.disjoint_def.mp hr (P x) (he ▸ hp x hx) ?_
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro y hy
    rw [← ha]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp ho _ (hl y hy)
  exact Submodule.disjoint_def.mp hd x ⟨hx, LinearMap.mem_ker.mpr hv⟩
    (LinearMap.BilinForm.orthogonal_le inf_le_left ho)

/-- Every adjoint image of an inverse class perpendicular to the
desired step vanishes in the smaller space. -/
theorem back_zero (i : ι) (ih : S.Below i)
    (x : V i) (hx : x ∈ S.U i) (ho : x ∈ (S.Q i).orthogonal (S.N i))
    (a : S.source i) : S.back i a x = 0 := by
  obtain ⟨he, hr⟩ := ih _ (S.drop i a)
  refine Submodule.disjoint_def.mp hr (S.back i a x) ?_ ?_
  · rw [← he]
    exact S.backU i a x hx
  · apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro y hy
    rw [← S.adjoint]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp ho _ (S.pushN i a y hy)

theorem perpendicular (i : ι) (ih : S.Below i)
    (x : V i) (hx : x ∈ S.U i) (ho : x ∈ (S.Q i).orthogonal (S.N i)) :
    x ∈ (S.Q i).orthogonal (S.F i) := by
  have h : S.F i ≤ (S.Q i x).ker := by
    apply le_trans (S.generate i)
    refine iSup_le fun a => ?_
    rintro _ ⟨y, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply S.refl i
    rw [S.adjoint, S.back_zero i ih x hx ho a, map_zero]
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  intro y hy
  exact S.refl i x y (LinearMap.mem_ker.mp (h hy))

variable [∀ i, FiniteDimensional k (V i)]

/-- Subtract the component in the desired step. The remainder is
perpendicular to the whole first support and also belongs to it. -/
theorem equal_step (hf : S.First) (i : ι) (ih : S.Below i) :
    S.U i = S.N i := by
  rcases hf i with first | done
  · have hc := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (S.refl i)).mpr
      (S.regular i ih)
    refine le_antisymm ?_ (S.forward i)
    intro x hx
    have hs : x ∈ S.N i ⊔ (S.Q i).orthogonal (S.N i) := by
      rw [hc.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hs
    have hV : v ∈ S.U i := by
      have h : x - u = v := by rw [← huv, add_sub_cancel_left]
      exact h ▸ (S.U i).sub_mem hx (S.forward i hu)
    have hz := Submodule.disjoint_def.mp (S.firstReg i) v (first hV)
      (S.perpendicular i ih v hV hv)
    rw [← huv, hz, add_zero]
    exact hu
  · exact done

theorem strict_regular (hf : S.First) (i : ι) :
    S.U i = S.N i ∧ Disjoint (S.N i) ((S.Q i).orthogonal (S.N i)) := by
  induction i using (measure S.degree).wf.induction with
  | h i ih =>
    have hb : S.Below i := fun j hj => ih j hj
    exact ⟨S.equal_step hf i hb, S.regular i hb⟩

end Stages

end TruthMines.Results.AdjointSupport
