module

public import TruthMines.Results.HaemersProduct.Product
import Mathlib.Algebra.Module.Submodule.Union

/-!
Two uses of a common complement. The first removes all local intersections
by slicing. The second cuts down the whole ambient dimension by projection.
-/

@[expose] public noncomputable section

open scoped Classical
open Module Submodule
namespace TruthMines.Results.HaemersProduct

variable {V : Type} {L E : Type*} [Field L] [Infinite L]
  [AddCommGroup E] [Module L E] [FiniteDimensional L E] [Fintype V] [Nonempty V]

/-- Simultaneously complement finitely many spaces of equal dimension. -/
theorem common_complement (X : V → Submodule L E) {d : ℕ}
    (hd : ∀ i, finrank L (X i) = d) :
    ∃ W : Submodule L E, ∀ i, IsCompl (X i) W := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have grow (k : ℕ) (hk : k + d ≤ finrank L E) :
      ∃ W : Submodule L E, finrank L W = k ∧ ∀ i, finrank L ↥(X i ⊔ W) = k + d := by
    induction k with
    | zero => exact ⟨⊥, by simp, fun i => by rw [sup_bot_eq, hd, zero_add]⟩
    | succ k ih =>
      obtain ⟨W, hw, h⟩ := ih (by omega)
      obtain ⟨z, hz⟩ := exists_forall_notMem_of_forall_ne_top (fun i => X i ⊔ W) (by
        intro i he
        have hi := h i
        rw [he, finrank_top] at hi
        omega)
      have hwz : z ∉ W := fun h' => hz v ((show W ≤ X v ⊔ W from le_sup_right) h')
      have hn : z ≠ 0 := fun he => hwz (he ▸ W.zero_mem)
      have step (U : Submodule L E) (hu : z ∉ U) :
          finrank L ↥(U ⊔ L ∙ z) = finrank L U + 1 := by
        have e := finrank_sup_add_finrank_inf_eq U (L ∙ z)
        rwa [((disjoint_span_singleton' hn).mpr hu).eq_bot, finrank_bot, add_zero,
          finrank_span_singleton hn] at e
      refine ⟨W ⊔ L ∙ z, (step W hwz).trans (by rw [hw]), fun i => ?_⟩
      rw [← sup_assoc, step _ (hz i), h]
      omega
  have hle : d ≤ finrank L E := (hd v) ▸ (X v).finrank_le
  obtain ⟨W, hw, h⟩ := grow (finrank L E - d) (by omega)
  refine ⟨W, fun i => ?_⟩
  have hf := (h i).trans (Nat.sub_add_cancel hle)
  refine ⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp ?_), codisjoint_iff.mpr
    (eq_top_of_finrank_eq hf)⟩
  have e := finrank_sup_add_finrank_inf_eq (X i) W
  rw [hf, hd, hw] at e
  omega

/-- Slicing away the common amount of overlap retains all dimensions
outside the overlap on both sides of the incidence constraints. -/
theorem slice_pair (X S : V → Submodule L E) {x s b : ℕ}
    (hx : ∀ v, finrank L (X v) = x) (hs : ∀ v, finrank L (S v) = s)
    (hb : ∀ v, finrank L ↥(X v ⊓ S v) = b) :
    ∃ W : Submodule L E, ∀ v, finrank L ↥(X v ⊓ W) = x - b ∧
      finrank L ↥(S v ⊓ W) = s - b ∧ Disjoint (X v ⊓ W) (S v ⊓ W) := by
  obtain ⟨W, h⟩ := common_complement (fun i => X i ⊓ S i) hb
  refine ⟨W, fun i => ?_⟩
  have cut (P : Submodule L E) (hp : X i ⊓ S i ≤ P) :
      finrank L ↥(P ⊓ W) = finrank L P - b := by
    have e := finrank_sup_add_finrank_inf_eq P W
    have hw := finrank_add_eq_of_isCompl (h i)
    rw [hb] at hw
    have ht : P ⊔ W = ⊤ := top_unique ((h i).sup_eq_top.ge.trans (sup_le_sup hp le_rfl))
    rw [ht, finrank_top] at e
    omega
  refine ⟨(cut _ inf_le_left).trans (by rw [hx]), (cut _ inf_le_right).trans (by rw [hs]), ?_⟩
  exact disjoint_def.mpr fun z hz hy => disjoint_def.mp (h i).disjoint z ⟨hz.1, hy.1⟩ hz.2

end TruthMines.Results.HaemersProduct
