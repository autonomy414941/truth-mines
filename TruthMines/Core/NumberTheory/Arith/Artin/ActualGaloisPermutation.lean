module

public import TruthMines.Core.NumberTheory.Arith.Artin.GaloisAPI
public import TruthMines.Core.NumberTheory.Arith.Artin.CosetFixedPoints

/-! # Permutation characters through actual finite Galois quotients -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Arith

open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence
open scoped Classical

open CosetFixedPoints

/-- Transport the absolute-Galois permutation character to the coset
action of a surjective finite-group quotient. -/
theorem permutationCharacter_of_comap
    {K M : IntermediateField ℚ ℂ} [NumberField M] {G : Type*}
    [Group G] (π : GK K →* G) (hπ : Function.Surjective π)
    (S : Subgroup G) (hU : GKrel K M = S.comap π) (g : GK K) :
    (Artin.perm qbar (isOpen_GKrel (K := K) (L := M))).character g =
      (fixed (π g) S : qbar) := by
  rw [Artin.character_perm]
  change (fixed g (GKrel K M) : qbar) = _
  rw [hU,fixed_comap π hπ]

section ActualGalois

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  (h : K ≤ L) [(GKrel K L).Normal]
  {G : Type*} [Group G] (e : letI := incAlg h; (L ≃ₐ[K] L) ≃* G)

/-- The restriction map from the absolute Galois group to the actual finite relative Galois group, followed by the chosen group isomorphism. -/
def actualQuotient : GK K →* G := e.toMonoidHom.comp (restrictRel h)

private theorem actualQuotient_surjective : Function.Surjective (actualQuotient h e) :=
  e.surjective.comp (restrictRel_surjective h)

/-- A fixed-field subgroup identity determines the genuine finite
coset permutation character under the actual Galois quotient. -/
theorem character_of_exact_fixedField (S : Subgroup G)
    {M : IntermediateField ℚ ℂ} [NumberField M] (hm : K≤M)
    (hU : GKrel K M = S.comap (actualQuotient h e)) (g : GK K) :
    ((Artin.triv qbar (GK M)).ind hm).character g =
      (Nat.card {x : G ⧸ S // e (restrictRel h g) • x = x} : qbar) := by
  rw [Artin.character_triv_ind hm]
  exact permutationCharacter_of_comap (actualQuotient h e)
    (actualQuotient_surjective h e) S hU g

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
  exact ⟨M,hM,hm,hmL,hU,character_of_exact_fixedField h e S hm hU⟩

end ActualGalois

end TruthMines.Core.NumberTheory.Arith
