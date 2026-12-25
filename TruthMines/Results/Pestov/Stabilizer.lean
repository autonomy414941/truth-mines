module

public import TruthMines.Results.Pestov.Tree
public import Mathlib.Topology.Algebra.Group.Pointwise

/-! # Compactness of the stabilizer of a leaf

The image and the inverse image of each vertex under this
stabilizer range over finite sets. Thus even a pointwise limit is
onto on each level. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Set Filter Topology
namespace TruthMines.Results.Pestov

def fixLeaf : Set Tree := {g | coord g (0,0) = 0}

theorem fixLeaf_inv {g : Tree} (hg : g ∈ fixLeaf) : g⁻¹ ∈ fixLeaf := by
  change coord g (0,0) = 0 at hg
  change coord g⁻¹ (0,0) = 0
  apply coord_inj g 0
  change coord g (0,coord g⁻¹ (0,0)) = coord g (0,0)
  rw [← coord_mul, mul_inv_cancel, coord_one, hg]

theorem fixed_ray {g : Tree} (hg : g ∈ fixLeaf) (n : ℕ) : coord g (n,0) = 0 := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    rw [show coord g (n+1,0) = coord g (n,0)/2 from (parent g n 0).symm, ih]

theorem image_bound {g : Tree} (hg : g ∈ fixLeaf) (n k : ℕ) : coord g (n,k) < 2^k := by
  suffices hh : ∀ d : ℕ, k ≤ d → coord g (n,k) < 2^d from hh k le_rfl
  intro d
  induction d generalizing n k with
  | zero =>
    intro h
    rw [Nat.eq_zero_of_le_zero h, fixed_ray hg, pow_zero]
    exact Nat.zero_lt_one
  | succ d ih =>
    intro h
    have hh := ih (n+1) (k/2) (by omega)
    rw [← parent] at hh
    rw [pow_succ]
    omega

variable {p : Vertex → ℕ}

theorem approximate (hp : p ∈ closure (coord '' fixLeaf)) (F : Finset Vertex) :
    ∃ g ∈ fixLeaf, ∀ v ∈ F, coord g v = p v := by
  have hh : ∀ᶠ q in 𝓝 p, ∀ v ∈ F, q v = p v :=
    (eventually_all_finset F).mpr fun v _ => locally_eq (continuous_apply v) p
  obtain ⟨_, he, g, hg, rfl⟩ := mem_closure_iff_nhds.mp hp _ hh
  exact ⟨g, hg, he⟩

theorem level_bijective (hp : p ∈ closure (coord '' fixLeaf)) (n : ℕ) :
    Function.Bijective fun k => p (n,k) := by
  constructor
  · intro j k he
    obtain ⟨g, -, h⟩ := approximate hp {(n,j),(n,k)}
    apply coord_inj g n
    change coord g (n,j) = coord g (n,k)
    rw [h _ (by simp), h _ (by simp)]
    exact he
  · intro k
    let F := (Finset.range (2^k)).image (fun j => (n,j))
    obtain ⟨g, hg, h⟩ := approximate hp F
    let j := coord g⁻¹ (n,k)
    have hj : (n,j) ∈ F :=
      Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (image_bound (fixLeaf_inv hg) n k), rfl⟩
    refine ⟨j, ?_⟩
    change p (n,j) = k
    rw [← h _ hj, show j = coord g⁻¹ (n,k) from rfl, ← coord_mul, mul_inv_cancel, coord_one]


theorem closed_stabilizer_image : IsClosed (coord '' fixLeaf) := by
  apply isClosed_of_closure_subset
  intro p hp
  let r (n : ℕ) := Equiv.ofBijective _ (level_bijective hp n)
  have he : r ∈ treeGroup := by
    intro n k
    obtain ⟨g, -, h⟩ := approximate hp {(n,k),(n+1,k/2)}
    change p (n,k)/2 = p (n+1,k/2)
    rw [← h _ (by simp), ← h _ (by simp), parent]
  refine ⟨⟨r, he⟩, ?_, rfl⟩
  obtain ⟨g, hg, h⟩ := approximate hp {(0,0)}
  change p (0,0) = 0
  rw [← h _ (by simp)]
  exact hg

theorem compact_stabilizer : IsCompact fixLeaf := by
  rw [coord_embedding.isCompact_iff]
  have hc := isCompact_pi_infinite (fun v : Vertex => (Set.finite_Iio (2^v.2 : ℕ)).isCompact)
  refine hc.of_isClosed_subset closed_stabilizer_image ?_
  rintro _ ⟨g, hg, rfl⟩ v
  exact image_bound hg v.1 v.2

instance : LocallyCompactSpace Tree :=
  compact_stabilizer.locallyCompactSpace_of_mem_nhds_of_group
    (show fixLeaf ∈ 𝓝 (1 : Tree) from locally_eq (continuous_coord (0,0)) 1)

instance : SecondCountableTopology Tree := coord_embedding.secondCountableTopology

end TruthMines.Results.Pestov
