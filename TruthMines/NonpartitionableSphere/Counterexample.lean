module

public import TruthMines.NonpartitionableSphere.Bound

/-!
# Nonpartitionable simplicial spheres

For any prescribed deficit k there is a constructible ball whose
boundary admits no partition with all interval tops within k of the
boundary rank. The boundary consists of all subfaces of ridges of
degree one. See the accompanying README for the topological criterion.
-/

@[expose] public section

namespace TruthMines.NonpartitionableSphere

open Finset

open NonpartitionableBall StanleyIdeal

variable {V : Type} {K : Set (Finset V)} {r k : ℕ}

private theorem singleton_partition (K : Set (Finset V)) : ∃ P, Partitions K P := by
  refine ⟨{p | p.1 ∈ K ∧ p.1 = p.2}, ?_, ?_⟩
  · rintro ⟨s,t⟩ ⟨hs, he⟩
    change s = t at he
    subst t
    exact ⟨hs, hs, Subset.rfl⟩
  intro s hs
  refine ⟨(s,s), ⟨⟨hs, rfl⟩, Subset.rfl, Subset.rfl⟩, ?_⟩
  rintro ⟨t,u⟩ ⟨⟨_, he⟩, hl, hu⟩
  change t = u at he
  subst u
  rw [show t = s from Subset.antisymm hl hu]

private theorem impossible (hc : Complex K) (hr : ∀ f, Facet K f → f.card = r)
    (hs : ∀ P, Partitions K P → ∃ p ∈ P, p.2.card + k < r) : ¬Partitionable K := by
  rintro ⟨b, hb, h⟩
  let P := {p : Finset V × Finset V | Facet K p.2 ∧ p.1 = b p.2}
  have hp : Partitions K P := by
    constructor
    · rintro p ⟨hf, he⟩
      have hl : p.1 ⊆ p.2 := he ▸ hb _ hf
      exact ⟨hc.2 _ hf.1 _ hl, hf.1, hl⟩
    intro s hmem
    obtain ⟨f, ⟨hf, h₁, h₂⟩, uniq⟩ := h s hmem
    refine ⟨(b f, f), ⟨⟨hf, rfl⟩, h₁, h₂⟩, ?_⟩
    rintro p ⟨⟨hf', he⟩, hl, hu⟩
    have e := uniq p.2 ⟨hf', he ▸ hl, hu⟩
    exact Prod.ext (he.trans (congrArg b e)) e
  obtain ⟨p, hp', hlt⟩ := hs P hp
  rw [hr _ hp'.1] at hlt
  omega

/-- B has the constructible ball certificate. Its boundary is pure
of positive rank r and has an arbitrarily large partition deficit. -/
theorem exists_sphere_obstruction (k : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (B : Set (Finset W)) (r : ℕ),
      0 < r ∧ Complex B ∧ Constructible (r + 1) B ∧
      (∀ f, Facet B f → f.card = r + 1) ∧ BoundaryIncidence r B ∧
      Complex (boundary B r) ∧ (∀ f, Facet (boundary B r) f → f.card = r) ∧
      ¬Partitionable (boundary B r) ∧ (∃ P, Partitions (boundary B r) P) ∧
      ∀ P, Partitions (boundary B r) P → ∃ p ∈ P, p.2.card + k < r := by
  classical
  obtain ⟨V, _, K, d, hc, hr, hk, hb, hn⟩ := exists_nonpartitionable
  let _ := Fintype.ofFinite K
  let _ : Nonempty K := ⟨⟨∅, hc.1⟩⟩
  have hm : 0 < Fintype.card K := Fintype.card_pos
  let n := Fintype.card K * (k + 2)
  let r := sphereRank (Fin n) d
  let B := power (Option (Fin n)) K
  obtain ⟨hcon, hf, hi⟩ := join_ball hr hk hb (Fin n)
  have he : 0 < r := by
    have hn' : 0 < n := Nat.mul_pos hm (by omega)
    unfold r sphereRank
    rw [Fintype.card_fin]
    exact Nat.add_pos_right _ (Nat.mul_pos hn' (Nat.succ_pos _))
  have hs : ∀ P, Partitions (boundary B r) P → ∃ p ∈ P, p.2.card + k < r := by
    intro P hp
    obtain ⟨p, hp', hlt⟩ := sphere_bound hr hk hb hn hp
    rw [Fintype.card_fin] at hlt
    have hl : Fintype.card K * (p.2.card + (k + 2)) ≤ Fintype.card K * (r + 1) := by
      rw [Nat.mul_add]
      exact hlt
    have := Nat.le_of_mul_le_mul_left hl hm
    exact ⟨p, hp', by omega⟩
  have hbd := boundary_complex hi
  exact ⟨Option (Fin n) × V, inferInstance, B, r, he, is_complex hcon, hcon, hf, hi, hbd,
    fun _ => boundary_rank, impossible hbd (fun _ => boundary_rank) hs,
    singleton_partition _, hs⟩

end TruthMines.NonpartitionableSphere
