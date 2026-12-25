module

public import TruthMines.Results.Pestov.Statement

/-! # Coordinate lemmas for the binary canopy tree automorphism group -/

@[expose] public noncomputable section

open scoped Classical
open Finset Set Filter Topology
namespace TruthMines.Results.Pestov

@[simp] theorem coord_one (n k : ℕ) : coord 1 (n, k) = k := rfl
@[simp] theorem coord_mul (g h : Tree) (n k : ℕ) :
    coord (g * h) (n, k) = coord g (n, coord h (n, k)) := rfl

theorem parent (g : Tree) (n k : ℕ) :
    coord g (n, k) / 2 = coord g (n + 1, k / 2) := g.property n k

theorem coord_inj (g : Tree) (n : ℕ) :
    Function.Injective fun k => coord g (n, k) := (g.val n).injective

theorem coord_embedding : IsEmbedding coord := by
  refine ⟨⟨rfl⟩, ?_⟩
  intro g h he
  apply Subtype.ext
  funext n
  apply Equiv.ext
  intro k
  exact congrFun he (n, k)

theorem continuous_coord (v : Vertex) : Continuous fun g => coord g v :=
  (continuous_apply v).comp coord_embedding.continuous

theorem locally_eq {X D : Type*} [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D]
    {f : X → D} (hf : Continuous f) (x : X) : ∀ᶠ y in 𝓝 x, f y = f x := by
  simpa only [ContinuousAt, nhds_discrete, tendsto_pure] using hf.continuousAt (x := x)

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

end TruthMines.Results.Pestov
