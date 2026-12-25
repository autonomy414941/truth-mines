module

public import TruthMines.Results.MultilinearStrength.Avoidance
public import TruthMines.Results.MultilinearStrength.Block

/-! Simultaneous test vectors in an arbitrary subspace of a direct sum. -/

@[expose] public section

namespace TruthMines.Results.MultilinearStrength
open Module LinearMap Finset
noncomputable section


variable {K I : Type} [Field K] [Fintype I]

def projSpace (X : Submodule K (Space I K)) (i : I) := X.map (proj i : Space I K →ₗ[K] V K)

theorem proj_total (X : Submodule K (Space I K)) :
    finrank K X ≤ ∑ i, finrank K (projSpace X i) := by
  let f : X →ₗ[K] (∀ i, projSpace X i) :=
    { toFun := fun x i => ⟨x.val i,x.val,x.property,rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective f :=
    fun _ _ h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  rw [← finrank_pi_fintype]
  exact finrank_le_finrank_of_injective hi

variable [Infinite K]

theorem ready_vector (X : Submodule K (Space I K)) :
    ∃ x ∈ X, ∀ i, Ready (projSpace X i) (x i) := by
  let P : I ⊕ I → Space I K → Prop :=
    Sum.elim (fun i x => x i ≠ 0) (fun i x => dot (x i).1 (x i).2 ≠ 0)
  have ho : ∀ i, OpenLine K (P i) := by
    rintro (i|i)
    · exact nonzero_open.comp (proj i : Space I K →ₗ[K] V K)
    exact dot_open.comp (proj i : Space I K →ₗ[K] V K)
  obtain ⟨x,hx,hg⟩ := choose_generic X P ho
  refine ⟨x,hx,fun i => ⟨fun h => hg (.inl i) ?_,fun h => hg (.inr i) ?_⟩⟩
  · have hh : projSpace X i ≠ ⊥ := fun he => h.ne' (Submodule.finrank_eq_zero.mpr he)
    obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hh
    obtain ⟨y,hy,rfl⟩ := hv
    exact ⟨y,hy,hne⟩
  obtain ⟨v,hv,hd⟩ := large_dot _ h
  obtain ⟨y,hy,rfl⟩ := hv
  exact ⟨y,hy,hd⟩

theorem tested_vector (x : Space I K) (Y : Submodule K (Space I K)) :
    ∃ y ∈ Y, ∀ i, Tested (x i) (projSpace Y i) (y i) := by
  let P : I ⊕ I ⊕ I → Space I K → Prop :=
    Sum.elim (fun i y => first (x i) (y i) ≠ 0)
      (Sum.elim (fun i y => second (x i) (y i) ≠ 0) (fun i y => pf (first (x i) (y i)) ≠ 0))
  have ho : ∀ i, OpenLine K (P i) := by
    rintro (i|i|i)
    · exact (nonzero_open.comp (first (x i))).comp (proj i : Space I K →ₗ[K] V K)
    · exact (nonzero_open.comp (second (x i))).comp (proj i : Space I K →ₗ[K] V K)
    exact (pf_open.comp (first (x i))).comp (proj i : Space I K →ₗ[K] V K)
  obtain ⟨y,hy,hg⟩ := choose_generic Y P ho
  refine ⟨y,hy,fun i => ⟨fun h => hg (.inl i) ?_,fun h => hg (.inr (.inl i)) ?_,
    fun h => hg (.inr (.inr i)) ?_⟩⟩
  all_goals
    obtain ⟨v,hv,hd⟩ := h
    obtain ⟨z,hz,rfl⟩ := hv
    exact ⟨z,hz,hd⟩

end
end TruthMines.Results.MultilinearStrength
