module

public import TruthMines.Results.MixedBasisBalance.Statement
public import TruthMines.Results.MixedBasisBalance.Sampling
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Data.ZMod.Basic

/-!
# Unions of bases in the binary dual space

The coordinates of each invertible change of basis are independent. Thus any
subspace of dimension d contains at most kd indexed coordinates, counting repeats.
We use this both for sampling and for grouping coordinates modulo a small subspace.
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MixedBasisBalance
open Finset
open scoped BigOperators Classical

abbrev Dual (n : ℕ) := Cube n →ₗ[F] F
abbrev Ix (k n : ℕ) := Fin k × Fin n
abbrev Frames (k n : ℕ) := Fin k → Cube n ≃ₗ[F] Cube n

scoped instance dualFintype (n : ℕ) : Fintype (Dual n) :=
  Fintype.ofInjective (fun w : Dual n => (w : Cube n → F)) DFunLike.coe_injective

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module F V] {k n : ℕ}

theorem twice_eq_zero (x : V) : x + x = 0 := by
  have he : (1:F) + 1 = 0 := by decide
  simpa [add_smul] using congrArg (fun a : F => a • x) he

/-- At most k times the dimension in any linear subspace. -/
def Thin (k : ℕ) (v : I → V) : Prop :=
  ∀ W : Submodule F V, (univ.filter fun i => v i ∈ W).card ≤ k * Module.finrank F W

theorem Thin.sparse {v : I → V} (hv : Thin k v) : Sparse k v := by
  intro s
  let W := Submodule.span F (↑(s.image v) : Set V)
  apply le_trans _ ((hv W).trans (Nat.mul_le_mul_left k
    ((finrank_span_finset_le_card (R := F) (s.image v)).trans card_image_le)))
  apply card_le_card
  intro i hi
  obtain ⟨t, ht, ht'⟩ := (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [← ht']
  exact W.sum_mem fun j hj => Submodule.subset_span (mem_image_of_mem v (ht hj))

theorem Thin.fiber {v : I → V} (hv : Thin k v) (z : V) :
    (univ.filter fun i => v i = z).card ≤ k := by
  let W := Submodule.span F (↑({z} : Finset V) : Set V)
  have hc : Module.finrank F W ≤ 1 := by
    exact (finrank_span_finset_le_card (R := F) ({z} : Finset V)).trans (by simp)
  apply le_trans _ ((hv W).trans (by simpa using Nat.mul_le_mul_left k hc))
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [(mem_filter.mp hi).2]
  exact Submodule.subset_span (by simp)

theorem Thin.group {v : I → V} (hv : Thin k v) (H : Finset V) :
    ∃ g : I → Set V, (∀ i j, v i + v j ∈ H → g i = g j) ∧
        ∀ z, (univ.filter fun i => g i = z).card ≤ k * (H.card + 1) := by
  let W := Submodule.span F (H : Set V)
  let g (i : I) := {z : V | z + v i ∈ W}
  refine ⟨g, ?_, ?_⟩
  · intro i j hij
    have hh : v i + v j ∈ W := Submodule.subset_span hij
    ext z
    constructor
    · intro hz
      have h := W.add_mem (show z + v i ∈ W from hz) hh
      rwa [← add_assoc, add_assoc z, twice_eq_zero, add_zero] at h
    · intro hz
      rw [add_comm] at hh
      have h := W.add_mem (show z + v j ∈ W from hz) hh
      rwa [← add_assoc, add_assoc z, twice_eq_zero, add_zero] at h
  · intro z
    by_cases hz : ∃ i, g i = z
    · obtain ⟨i,rfl⟩ := hz
      let S := insert (v i) H
      let U := Submodule.span F (S : Set V)
      have hs : W ≤ U := Submodule.span_mono (by intro x hx; exact mem_insert_of_mem hx)
      have hc : Module.finrank F U ≤ H.card + 1 :=
        (finrank_span_finset_le_card S).trans (card_insert_le _ _)
      apply le_trans _ ((hv U).trans (Nat.mul_le_mul_left k hc))
      apply card_le_card
      intro j hj
      have he := (mem_filter.mp hj).2
      have hx : v i ∈ g j := by rw [he]; simp [g, twice_eq_zero]
      have h := U.add_mem (show v i ∈ U from Submodule.subset_span (mem_insert_self _ _))
        (hs (show v i + v j ∈ W from hx))
      rw [← add_assoc, twice_eq_zero, zero_add] at h
      exact mem_filter.mpr ⟨mem_univ _,h⟩
    · push Not at hz
      simp [hz]

/-- The kn linear tests behind the k Hamming distances. -/
def coords (L : Frames k n) (p : Ix k n) : Dual n :=
  (LinearMap.proj p.2).comp (L p.1).toLinearMap

@[simp] theorem coords_apply (L : Frames k n) (p : Ix k n) (x : Cube n) :
    coords L p x = L p.1 x p.2 := rfl

theorem coords_thin (L : Frames k n) : Thin k (coords L) := by
  intro W
  have h (i : Fin k) :
      (univ.filter fun j => coords L (i,j) ∈ W).card ≤ Module.finrank F W := by
    let s := univ.filter fun j => coords L (i,j) ∈ W
    let b : s → W := fun j => ⟨coords L (i,j.1), (mem_filter.mp j.2).2⟩
    have hl : LinearIndependent F b := by
      apply LinearIndependent.of_comp W.subtype
      rw [linearIndependent_iff']
      intro t f he j hj
      have he' := congrArg (fun l : Dual n => l ((L i).symm (Pi.single j.val 1))) he
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
        Function.comp_apply, Submodule.subtype_apply, b, coords_apply,
        LinearEquiv.apply_symm_apply] at he'
      rw [sum_eq_single_of_mem j hj] at he'
      · simpa using he'
      · intro a _ ha
        rw [Pi.single_eq_of_ne (show a.val ≠ j.val from fun he => ha (Subtype.ext he))]
        simp
    simpa using hl.fintype_card_le_finrank
  rw [card_filter, Fintype.sum_prod_type]
  simp_rw [← card_filter]
  exact (sum_le_sum fun i _ => h i).trans (by simp)

end TruthMines.Results.MixedBasisBalance
