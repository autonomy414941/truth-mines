module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Topology.Order

/-! # A group of permutations of the binary canopy tree

There are countably many vertices on each level. The leaves are on
level zero, and the parent of (n,k) is (n+1,k/2), using integer
division. We give the level-preserving automorphisms the topology
of pointwise convergence on the discrete vertex set. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Set Filter Topology
namespace TruthMines.Pestov

abbrev Vertex := ℕ × ℕ

def treeGroup : Subgroup (ℕ → Equiv.Perm ℕ) where
  carrier := {g | ∀ n k, g n k / 2 = g (n + 1) (k / 2)}
  one_mem' := by intro n k; rfl
  mul_mem' := by
    intro g h hg hh n k
    change g n (h n k) / 2 = g (n + 1) (h (n + 1) (k / 2))
    rw [hg, hh]
  inv_mem' := by
    intro g hg n k
    change (g n).symm k / 2 = (g (n + 1)).symm (k / 2)
    apply (g (n + 1)).injective
    rw [← hg, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

abbrev Tree := ↥treeGroup

def coord (g : Tree) (v : Vertex) : ℕ := g.val v.1 v.2

@[simp] theorem coord_one (n k : ℕ) : coord 1 (n, k) = k := rfl
@[simp] theorem coord_mul (g h : Tree) (n k : ℕ) :
    coord (g * h) (n, k) = coord g (n, coord h (n, k)) := rfl

theorem parent (g : Tree) (n k : ℕ) :
    coord g (n, k) / 2 = coord g (n+1, k/2) := g.property n k

theorem coord_inj (g : Tree) (n : ℕ) :
    Function.Injective fun k => coord g (n,k) := (g.val n).injective

instance : TopologicalSpace Tree := TopologicalSpace.induced coord inferInstance

theorem coord_embedding : IsEmbedding coord := by
  refine ⟨⟨rfl⟩, ?_⟩
  intro g h he
  apply Subtype.ext
  funext n
  apply Equiv.ext
  intro k
  exact congrFun he (n,k)

instance : T2Space Tree := coord_embedding.t2Space

theorem continuous_coord (v : Vertex) : Continuous fun g => coord g v :=
  (continuous_apply v).comp coord_embedding.continuous

theorem locally_eq {X D : Type*} [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D]
    {f : X → D} (hf : Continuous f) (x : X) : ∀ᶠ y in 𝓝 x, f y = f x := by
  simpa only [ContinuousAt, nhds_discrete, tendsto_pure] using hf.continuousAt (x := x)

instance : IsTopologicalGroup Tree where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    rintro ⟨n,k⟩
    apply continuous_iff_continuousAt.mpr
    intro p
    have hc : Continuous fun q : Tree × Tree => coord q.2 (n,k) :=
      (continuous_coord (n,k)).comp continuous_snd
    apply ((continuous_coord (n, coord p.2 (n,k))).comp
      (continuous_fst (Y := Tree))).continuousAt.congr_of_eventuallyEq
    filter_upwards [locally_eq hc p] with q hq
    change coord q.1 (n, coord q.2 (n,k)) = coord q.1 (n, coord p.2 (n,k))
    rw [hq]
  continuous_inv := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    rintro ⟨n,k⟩
    apply continuous_iff_continuousAt.mpr
    intro g
    apply (continuousAt_const (y := coord g⁻¹ (n,k))).congr_of_eventuallyEq
    filter_upwards [locally_eq (continuous_coord (n, coord g⁻¹ (n,k))) g] with h hh
    apply (coord_inj h n)
    change coord h (n, coord h⁻¹ (n,k)) = coord h (n, coord g⁻¹ (n,k))
    rw [hh, ← coord_mul, ← coord_mul, mul_inv_cancel, mul_inv_cancel]


theorem finite_control {I Y : Type*} [TopologicalSpace Y]
    {U : Set (I → Y)} {x : I → Y} (h : U ∈ 𝓝 x) :
    ∃ F : Finset I, ∀ y, (∀ i ∈ F, y i = x i) → y ∈ U := by
  rw [nhds_pi, Filter.mem_pi'] at h
  obtain ⟨F, t, ht, hU⟩ := h
  refine ⟨F, fun y hy => hU ?_⟩
  intro i hi
  rw [hy i hi]
  exact mem_of_mem_nhds (ht i)

theorem stabilizer_basis {U : Set Tree} (h : U ∈ 𝓝 (1 : Tree)) :
    ∃ F : Finset Vertex, ∀ g : Tree, (∀ v ∈ F, coord g v = v.2) → g ∈ U := by
  rw [coord_embedding.toIsInducing.nhds_eq_comap, Filter.mem_comap] at h
  obtain ⟨W, hw, hW⟩ := h
  obtain ⟨F, hF⟩ := finite_control hw
  exact ⟨F, fun g hg => hW (hF (coord g) hg)⟩

end TruthMines.Pestov
