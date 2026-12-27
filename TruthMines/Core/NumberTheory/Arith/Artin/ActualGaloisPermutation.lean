module

public import TruthMines.Core.NumberTheory.Arith.Artin.GaloisAPI
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Permutation characters through actual finite Galois quotients -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Arith

open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence
open scoped Classical

section Cosets

variable {G H : Type*} [Group G] [Group H] (f : G →* H) (S : Subgroup H)

/-- The natural map on left-coset spaces induced by a group map. -/
private def cosetMap : G ⧸ S.comap f → H ⧸ S :=
  Quotient.map' f (fun x y hx => by
    rw [QuotientGroup.leftRel_apply] at hx ⊢
    change _ ∈ S.comap f at hx
    simpa [map_mul,map_inv] using hx)

private theorem cosetMap_bijective (hf : Function.Surjective f) :
    Function.Bijective (cosetMap f S) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        intro h
        change (f x : H ⧸ S) = f y at h
        apply QuotientGroup.eq.mpr
        change f (x⁻¹*y) ∈ S
        rw [map_mul,map_inv]
        exact QuotientGroup.eq.mp h
  · intro y
    induction y using Quotient.inductionOn with
    | _ y =>
      obtain ⟨x,rfl⟩ := hf y
      exact ⟨x,rfl⟩

/-- Passing through a surjection identifies the actual coset spaces and
their fixed-point counts. -/
theorem cosetFixedCount_comap (hf : Function.Surjective f) (g : G) :
    Nat.card {x : G ⧸ S.comap f // g • x = x} =
      Nat.card {y : H ⧸ S // f g • y = y} := by
  let e : G ⧸ S.comap f ≃ H ⧸ S := Equiv.ofBijective (cosetMap f S) (cosetMap_bijective f S hf)
  have he (x : G ⧸ S.comap f) : e (g • x) = f g • e x := by
    induction x using Quotient.inductionOn with
    | _ x =>
      change (f (g*x) : H ⧸ S) = (f g*f x : H ⧸ S)
      rw [map_mul]
  apply Nat.card_congr (e.subtypeEquiv ?_)
  intro x
  rw [← he,e.injective.eq_iff]

end Cosets

section ActualGalois

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  (h : K ≤ L) [(GKrel K L).Normal]
  {G : Type*} [Group G] (e : letI := incAlg h; (L ≃ₐ[K] L) ≃* G)

def actualQuotient : GK K →* G := e.toMonoidHom.comp (restrictRel h)

private theorem actualQuotient_surjective : Function.Surjective (actualQuotient h e) :=
  e.surjective.comp (restrictRel_surjective h)

/-- Every subgroup of the given finite Galois group gives a genuine
intermediate number field, and the induced trivial character is its
actual finite-coset permutation character. -/
theorem exists_intermediate_with_permutation_character (S : Subgroup G) :
    ∃ (M : IntermediateField ℚ ℂ) (hNF : NumberField M),
      letI := hNF
      ∃ (hm : K ≤ M), M ≤ L ∧ GKrel K M = S.comap (actualQuotient h e) ∧ ∀ g : GK K,
      ((Artin.triv qbar (GK M)).ind hm).character g =
        (Nat.card {x : G ⧸ S // e (restrictRel h g) • x = x} : qbar) := by
  let f := actualQuotient h e
  let U := S.comap f
  have hk : GKrel K L ≤ U := by
    intro x hx
    change e (restrictRel h x) ∈ S
    have hxk : x ∈ (restrictRel h).ker := by rw [ker_restrictRel]; exact hx
    have hx' : restrictRel h x = 1 := MonoidHom.mem_ker.mp hxk
    rw [hx',map_one]
    exact S.one_mem
  have ho : IsOpen (U : Set (GK K)) := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    exact Filter.mem_of_superset ((isOpen_GKrel (K:=K) (L:=L)).mem_nhds (GKrel K L).one_mem) hk
  obtain ⟨M,hM,hm,hU⟩ := exists_GKrel_eq U ho
  letI := hM
  have hmL : M ≤ L := (GKrel_le_iff h).mp (by rw [hU]; exact hk)
  refine ⟨M,hM,hm,hmL,hU,?_⟩
  intro g
  rw [Artin.character_triv_ind hm,Artin.character_perm]
  exact_mod_cast (show Nat.card {x : GK K ⧸ GKrel K M // g • x = x} =
      Nat.card {x : G ⧸ S // f g • x = x} by
    rw [hU]; exact cosetFixedCount_comap f S (actualQuotient_surjective h e) g)

/-- For a nontrivial proper subgroup, the corresponding true intermediate
field is strictly between the base and extension fields. -/
theorem exists_strictIntermediate_exact (S : Subgroup G)
    (hbot : S ≠ ⊥) (htop : S ≠ ⊤) :
    ∃ (M : IntermediateField ℚ ℂ) (hNF : NumberField M),
      letI := hNF
      ∃ (hm : K ≤ M), K < M ∧ M < L ∧ GKrel K M = S.comap (actualQuotient h e) ∧ ∀ g : GK K,
        ((Artin.triv qbar (GK M)).ind hm).character g =
          (Nat.card {x : G ⧸ S // e (restrictRel h g) • x = x} : qbar) := by
  obtain ⟨M,hNF,hm,hmL,hU,hchar⟩ := exists_intermediate_with_permutation_character h e S
  letI := hNF
  let f := actualQuotient h e
  have hf := actualQuotient_surjective h e
  have hMK : K ≠ M := by
    intro heq
    apply htop
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := hf y
    change x ∈ S.comap f
    rw [← hU,← heq,GKrel_self]
    exact Subgroup.mem_top _
  have hML : M ≠ L := by
    intro heq
    apply hbot
    apply bot_unique
    intro y hy
    obtain ⟨x,rfl⟩ := hf y
    have hx : x ∈ S.comap f := hy
    rw [← hU,heq,← ker_restrictRel h] at hx
    change e (restrictRel h x) = 1
    rw [MonoidHom.mem_ker.mp hx,map_one]
  exact ⟨M,hNF,hm,lt_of_le_of_ne hm hMK,lt_of_le_of_ne hmL hML,hU,hchar⟩

theorem exists_strictIntermediate_with_permutation_character (S : Subgroup G)
    (hbot : S ≠ ⊥) (htop : S ≠ ⊤) :
    ∃ (M : IntermediateField ℚ ℂ) (hNF : NumberField M),
      letI := hNF
      ∃ (hm : K ≤ M), K < M ∧ M < L ∧ ∀ g : GK K,
        ((Artin.triv qbar (GK M)).ind hm).character g =
          (Nat.card {x : G ⧸ S // e (restrictRel h g) • x = x} : qbar) := by
  obtain ⟨M,nM,hm,hKM,hML,_,hc⟩ := exists_strictIntermediate_exact h e S hbot htop
  exact ⟨M,nM,hm,hKM,hML,hc⟩

/-- The degree of the actual fixed intermediate field equals the
index of its prescribed subgroup in the finite Galois group. -/
theorem fixedIntermediate_degree (S : Subgroup G)
    {M : IntermediateField ℚ ℂ} [NumberField M] (hm : K≤M)
    (hM : GKrel K M = S.comap (actualQuotient h e)) :
    letI := incAlg hm
    Module.finrank K M = S.index := by
  letI := incAlg hm
  rw [← index_GKrel hm,hM,Subgroup.index_comap_of_surjective S (actualQuotient_surjective h e)]

/-- Genuine inclusion and relative degree of two fixed fields,
as required in the actual quadratic and odd-cyclic quotient arguments. -/
theorem fixedIntermediate_relative_degree [Finite G]
    (S T : Subgroup G) (hST : S≤T)
    {M N : IntermediateField ℚ ℂ} [NumberField M] [NumberField N]
    (hm : K≤M) (hn : K≤N)
    (hM : GKrel K M = S.comap (actualQuotient h e))
    (hN : GKrel K N = T.comap (actualQuotient h e)) :
    ∃ hNM : N≤M, letI := incAlg hNM; Module.finrank N M = S.relIndex T := by
  have hNM : N≤M := (GKrel_le_iff hm).mp (by
    rw [hM,hN]; exact Subgroup.comap_mono hST)
  refine ⟨hNM,?_⟩
  letI := incAlg hn
  letI := incAlg hNM
  letI := incAlg hm
  letI : IsScalarTower K N M := tower_inc hn hNM
  have hmul := Module.finrank_mul_finrank K N M
  rw [fixedIntermediate_degree h e T hn hN,fixedIntermediate_degree h e S hm hM] at hmul
  have hidx := Subgroup.relIndex_mul_index hST
  have hpos : T.index≠0 := Subgroup.FiniteIndex.index_ne_zero
  apply mul_left_cancel₀ hpos
  rw [hmul,mul_comm T.index,hidx]

end ActualGalois

end TruthMines.Core.NumberTheory.Arith
