import TruthMines.PartitionStability.Copies
import TruthMines.SliceBoundary.Generators

/-! Compose the mixing maps before taking coordinates. The cost of the
subsequent extraction will be incurred only once. -/

open IntermediateField Module

namespace TruthMines.PartitionStability

noncomputable section

variable {K E L : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L] {n : ℕ}

theorem tower [Infinite K] [Algebra.IsAlgebraic K E] (hn : 0 < n) (s : Set E) (l : List E)
    (hs : s ⊆ (adjoin K {x | x ∈ l} : Set E)) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra K M) (_ : FiniteDimensional K M)
        (g : M →ₐ[K] E) (I : Type) (_ : Fintype I) (_ : Nonempty I) (w : I → M),
      s ⊆ Set.range g ∧ Copies n K w ∧ finrank K M ≤ n ^ l.length * Fintype.card I := by
  induction l generalizing K with
  | nil =>
    have hh : adjoin K {x : E | x ∈ ([] : List E)} = ⊥ := by simp
    rw [hh] at hs
    refine ⟨K,inferInstance,inferInstance,inferInstance,Algebra.ofId K E,Unit,inferInstance,inferInstance,fun _ => 1,
      fun _ hx => mem_bot.mp (hs hx),?_,by simp⟩
    intro ι ο _ T x o h b
    simpa [contract, mix, change, Subsingleton.elim b ()] using h
  | cons a l ih =>
    let F := K⟮a⟯
    have ha : IsIntegral K a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
    let : FiniteDimensional K F := adjoin.finiteDimensional ha
    let : Algebra.IsAlgebraic F E :=
      ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).tower_top F⟩
    have hb : adjoin K {x | x ∈ a :: l} ≤ (adjoin F {x | x ∈ l}).restrictScalars K := by
      rw [restrictScalars_adjoin_eq_sup]
      rw [show {x | x ∈ a :: l} = ({a} : Set E) ∪ {x | x ∈ l} from by ext; simp, adjoin_union]
    obtain ⟨m,hm,u,hu,hd⟩ := simple_copies hn (adjoin.powerBasis ha)
    let : Infinite F := Infinite.of_injective _ (algebraMap K F).injective
    obtain ⟨M,iM,iA,iD,g,I,iI,hI,v,hg,hv,he⟩ := ih (K := F) (fun _ hx => hb (hs hx))
    let : Algebra K M := Algebra.compHom M (algebraMap K F)
    let : IsScalarTower K F M := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let : FiniteDimensional K M := FiniteDimensional.trans K F M
    refine ⟨M,iM,inferInstance,inferInstance,g.restrictScalars K,Fin m × I,inferInstance,
      inferInstance,_,hg,hu.comp hv,?_⟩
    rw [← finrank_mul_finrank K F M, List.length_cons, pow_succ', Fintype.card_prod,
      Fintype.card_fin]
    exact (Nat.mul_le_mul hd he).trans (le_of_eq (mul_mul_mul_comm _ _ _ _))

variable {ι ο A : Type} [Fintype A]

def entries (P : A → Piece n ι ο E) : Set E :=
  Set.range (fun t : Σ a, (↥(P a).mask → ι) => (P t.1).coeff t.2) ∪
  Set.range (fun t : Σ a, ({i // i ∉ (P a).mask} → ι) × ο => (P t.1).other t.2.1 t.2.2)

omit [Field E] in
theorem entries_finite [Fintype ι] [Fintype ο] (P : A → Piece n ι ο E) :
    (entries P).Finite := by
  classical
  exact (Set.finite_range _).union (Set.finite_range _)

theorem restrict {P : A → Piece n ι ο E} {T : Tensor n ι ο K} (h : Represents P (change E T))
    (g : L →ₐ[K] E) (hs : entries P ⊆ Set.range g) :
    ∃ Q : A → Piece n ι ο L, Represents Q (change L T) := by
  choose f hf using fun a x => hs (show (P a).coeff x ∈ entries P from .inl ⟨⟨a,x⟩,rfl⟩)
  choose b hb using fun a x o => hs (show (P a).other x o ∈ entries P from .inr ⟨⟨a,x,o⟩,rfl⟩)
  let Q : A → Piece n ι ο L := fun a => ⟨⟨(P a).mask,(P a).active,f a⟩,b a⟩
  have hi : Function.Injective g := g.injective
  refine ⟨Q,fun x o => hi ?_⟩
  simp only [change, Q, Piece.entry, g.commutes, map_mul, map_sum, hf, hb]
  exact h x o

end
end TruthMines.PartitionStability
