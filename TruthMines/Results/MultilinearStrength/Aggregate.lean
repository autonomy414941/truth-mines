module

public import TruthMines.Results.MultilinearStrength.Spanning

/-! The three chosen samples measure at least 3/2 times the dimension
of their source space in the flattening. -/

@[expose] public section

namespace TruthMines.Results.MultilinearStrength
open Module LinearMap Finset
noncomputable section

variable {K I : Type} [Field K]

def aggregate (x : Triple (Space I K)) : Triple (Space I K) →ₗ[K] (I → Double K) :=
  LinearMap.pi fun i => ∑ j, (raw (x j i)).comp
    ((proj i : Space I K →ₗ[K] V K).comp (proj j))

theorem aggregate_apply (x y : Triple (Space I K)) (i : I) :
    aggregate x y i = ∑ j, blades (x j i) (y j i) := by
  simp [aggregate,LinearMap.sum_apply]

variable [Fintype I]

theorem aggregate_rank (x : Triple (Space I K)) :
    (∑ i, (finrank K (range (collect (fun j => (x j i).1))) +
      finrank K (range (collect (fun j => (x j i).2))))) ≤
        finrank K (range (aggregate x)) := by
  let L (i) := collect (fun j => (x j i).1)
  let R (i) := collect (fun j => (x j i).2)
  let f : (∀ i, range (L i) × range (R i)) →ₗ[K] range (aggregate x) :=
    { toFun := fun p => ⟨fun i => ((p i).1.val,(p i).2.val),by
        choose a ha using fun i => (p i).1.property
        choose b hb using fun i => (p i).2.property
        refine ⟨fun j i => (a i j,b i j),funext fun i => ?_⟩
        rw [aggregate_apply]
        exact Prod.ext (Prod.fst_sum.trans ((collect_apply _ _).symm.trans (ha i)))
          (Prod.snd_sum.trans ((collect_apply _ _).symm.trans (hb i)))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective f := by
    intro p q he
    funext i
    have hh := congrFun (congrArg Subtype.val he) i
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (Subtype.ext (congrArg Prod.snd hh))
  have hd := finrank_le_finrank_of_injective hi
  rw [finrank_pi_fintype] at hd
  simpa only [finrank_prod,L,R] using hd

def left (i : I) : Space I K →ₗ[K] Four K :=
  (LinearMap.fst K _ _).comp (proj i)

def right (i : I) : Space I K →ₗ[K] Four K :=
  (LinearMap.snd K _ _).comp (proj i)

omit [Fintype I] in
theorem split_dim (X : Submodule K (Space I K)) (i : I) :
    finrank K (projSpace X i) ≤ finrank K (X.map (left i)) + finrank K (X.map (right i)) := by
  rw [← prod_dim]
  apply Submodule.finrank_mono
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨⟨x,hx,rfl⟩,⟨x,hx,rfl⟩⟩

theorem choose_samples [Infinite K] (X : Submodule K (Space I K)) :
    ∃ x : Triple (Space I K), (∀ j, x j ∈ X) ∧
      3 * finrank K X ≤ 2 * finrank K (range (aggregate x)) := by
  let L : I ⊕ I → Space I K →ₗ[K] Four K := Sum.elim left right
  obtain ⟨x,hx,hs⟩ := samples 3 X L
  refine ⟨x,hx,?_⟩
  have he (i) := collect_estimate _ (show finrank K (X.map (L i)) ≤ 4 by
    simpa [finrank_pi] using (X.map (L i)).finrank_le) (hs i)
  apply le_trans (Nat.mul_le_mul_left 3 (proj_total X))
  apply le_trans _ (Nat.mul_le_mul_left 2 (aggregate_rank x))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := Nat.add_le_add (he (.inl i)) (he (.inr i))
  rw [← mul_add,← mul_add] at h
  exact (Nat.mul_le_mul_left 3 (split_dim X i)).trans h

end
end TruthMines.Results.MultilinearStrength
