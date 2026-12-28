module

public import TruthMines.Results.ZetaMultiplicity.EvenDegrees

/-!
# Multiplicities under generation of subgroups

If the entire space of U-invariants is fixed by each of two larger
subgroups, it is fixed by the subgroup they generate.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
    {U J K : Subgroup G}

private theorem coset_fixes (i : Irr ℂ G) (h : U ≤ K)
    (he : (cosetRep K).mult i = (cosetRep U).mult i) :
    (i.rep.restrict K).ρ.invariants = (i.rep.restrict U).ρ.invariants := by
  rw [mult, mult, pair_comm, pair_comm i.rep, cosetRep, cosetRep, pair_perm, pair_perm] at he
  apply Submodule.eq_of_le_of_finrank_eq _ he
  intro x hx g
  exact hx ⟨g.val,h g.prop⟩

theorem coset_span (i : Irr ℂ G) (hk : U ≤ K) (hj : U ≤ J)
    (h₁ : (cosetRep K).mult i = (cosetRep U).mult i)
    (h₂ : (cosetRep J).mult i = (cosetRep U).mult i) :
    (cosetRep (K ⊔ J)).mult i = (cosetRep U).mult i := by
  apply le_antisymm (coset_antitone (hk.trans le_sup_left) i)
  rw [mult, mult, pair_comm, pair_comm i.rep, cosetRep, cosetRep, pair_perm, pair_perm]
  apply Submodule.finrank_mono
  intro x hx g
  let S : Subgroup G :=
    { carrier := {a | i.rep.ρ a x = x}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change i.rep.ρ a x = x at ha
        change i.rep.ρ b x = x at hb
        change i.rep.ρ (a*b) x = x
        rw [map_mul, Module.End.mul_apply, hb, ha]
      inv_mem' := by
        intro a ha
        change i.rep.ρ a x = x at ha
        change i.rep.ρ a⁻¹ x = x
        have h := congrArg (i.rep.ρ a⁻¹) ha
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one] at h
        exact h.symm }
  have hk' : K ≤ S := by
    intro a ha
    rw [← coset_fixes i hk h₁] at hx
    exact hx ⟨a,ha⟩
  have hj' : J ≤ S := by
    intro a ha
    rw [← coset_fixes i hj h₂] at hx
    exact hx ⟨a,ha⟩
  exact (sup_le hk' hj' : K ⊔ J ≤ S) g.prop

namespace Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]
    {H : Subgroup SL(2,F)} {i : Irr ℂ SL(2,F)}

theorem repeated_degree (hn : 2 ≤ (cosetRep H).mult i) :
    i.rep.dim = Nat.card (torus F) + (cosetRep (Odd.translations F)).mult i := by
  rw [card_torus]
  refine (degree_model i).resolve_left fun he => ?_
  have h := coset_antitone (show ⊥ ≤ H from bot_le) i
  rw [regular_mult] at h
  have hp : 0 < (cosetRep (⊤ : Subgroup SL(2,F))).mult i := by omega
  have hd : i.rep.dim ≤ 1 := by
    simpa only [cosetRep, dim_perm, Subgroup.index_top] using
      (i.irred.dim_le_of_pair_pos (B := cosetRep (⊤ : Subgroup SL(2,F))) hp)
  omega

end Split
end TruthMines.ZetaMultiplicity
