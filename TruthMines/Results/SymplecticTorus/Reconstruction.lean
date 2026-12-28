module

public import TruthMines.Results.SymplecticTorus.Roots
public import TruthMines.Results.SymplecticTorus.NormalLattice
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

open scoped Classical
variable {P : Type} {D : Blocks G P} {i j : P}

def Blocks.pivot (D : Blocks G P) (i : P) : P :=
  Classical.choose (show (D.block i).Nonempty from ⟨i,D.self i⟩)

lemma Blocks.pivot_mem (D : Blocks G P) (i : P) : D.pivot i ∈ D.block i :=
  Classical.choose_spec (show (D.block i).Nonempty from ⟨i,D.self i⟩)

lemma Blocks.pivot_eq (h : j ∈ D.block i) : D.pivot j = D.pivot i := by
  unfold Blocks.pivot
  congr 1
  exact congrArg (fun s : Finset P => fun x => x ∈ s) (D.same _ _ h)

lemma Blocks.pivot_fiber (D : Blocks G P) (i j : P) :
    D.pivot i = j ↔ i ∈ D.block j ∧ D.pivot j = j := by
  constructor
  · rintro rfl
    exact ⟨Blocks.inside (D.pivot_mem i),Blocks.pivot_eq (D.pivot_mem i)⟩
  · rintro ⟨h,e⟩
    exact (Blocks.pivot_eq h).trans e

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
lemma Blocks.decompose [Fintype P] (D : Blocks G P) (f : P → V)
    (ht : ∀ i, ∑ j ∈ D.block i, f j = 0) (k : P) :
    ∑ i, pairRow i (D.pivot i) (f i) k = f k := by
  simp only [pairRow,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have e : (Finset.univ.filter fun i => D.pivot i = k) =
      if D.pivot k = k then D.block k else ∅ := by
    ext i
    by_cases he : D.pivot k = k <;> simp [he,D.pivot_fiber i k]
  rw [← Finset.sum_filter,e]
  split <;> simp [ht]

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ] {p : V} [Fintype (A.Vertex p)]

lemma Seed.reconstruct (s : A.Seed g p) (ht : A.hasThird) (f : A.Vertex p → V)
    (hf : ∀ i, f i ∈ A.normal g) (hz : ∀ i, ∑ j ∈ s.blocks.block i, f j = 0) :
    ∃ z, ((∀ i, f i ∈ Λ) → z ∈ Λ) ∧ ∀ i, A.row g i z = f i := by
  choose v hv hw using fun i => s.pair ht (hf i) (s.link.mp (s.blocks.pivot_mem i))
  refine ⟨∑ i, v i,fun hl => Λ.sum_mem (fun i _ => hv i (hl i)),?_⟩
  intro k
  rw [map_sum]
  exact (Finset.sum_congr rfl (fun i _ => hw i k)).trans (s.blocks.decompose f hz k)

def Seed.chart (s : A.Seed g p) (ht : A.hasThird) : KummerCoordinates A s.blocks where
  L := A.normal g
  rank := s.mirror.dim
  discrete := A.slice_discrete g
  lattice := A.slice_lattice g
  q := fun i => A.row g i
  target := A.row_target g
  linearI := A.row_I g
  linearJ := A.row_J g
  equivariant := A.row_equivariant g
  total := s.total ht
  injective := fun _ h => s.separates ht h
  onto := fun f hf hz => by
    obtain ⟨v,_,hv⟩ := s.reconstruct ht f hf hz
    exact ⟨v,hv⟩
  lower := fun x hx => by
    obtain ⟨v,hv,he⟩ := s.reconstruct ht (fun i => A.row g i x)
      (fun i => A.row_target _ i x) (fun i => s.total ht i x)
    have e : v - x = 0 := s.separates ht fun i => by rw [map_sub,he,sub_self]
    exact (sub_eq_zero.mp e) ▸ hv hx
  upper := fun _ hx _ _ hi => s.weight ht hx (s.link.mp hi)

end TruthMines.Results.SymplecticTorus.Action
