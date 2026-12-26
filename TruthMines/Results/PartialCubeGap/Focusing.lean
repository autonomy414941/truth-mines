module

public import TruthMines.Results.PartialCubeGap.AssemblyPaths
public import TruthMines.Results.PartialCubeGap.Products
public import TruthMines.Results.PartialCubeGap.Projection
public import TruthMines.Results.PartialCubeGap.AssemblyRank
public import TruthMines.Results.ExtremalCover.Plane
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Combinatorics.Pigeonhole

/-!
# A monochromatic projection in a partial cube

Place the blocks on nonvertical lines and use the incidence labels of
the extremal covering construction. A largest color class among the
point rows realizes every row of the seed on some block.
-/

@[expose] public section

namespace TruthMines.Results.PartialCubeGap

open Finset ExtremalCover

def Focus {Y : Type} (B : Finset (Finset Y)) (M : Type) : Prop :=
  ∀ c : Finset Y → M, ∃ (m : M) (e : Bit ↪ Y),
    ∀ b ∈ seed, ∃ y ∈ B, c y = m ∧ ∀ x, e x ∈ y ↔ x ∈ b

variable {K : Type} [Field K] [DecidableEq K]

private def entry (f : Point K × K → ↥seed) (x l : Point K) : Finset Bit :=
  if through (x,l.1) = l then (f (x,l.1)).val else ∅

private theorem meets_line {f : Point K × K → ↥seed} {x l : Point K}
    (h : (entry f x l).Nonempty) : through (x,l.1) = l := by
  by_contra hn
  exact h.ne_empty (by simp [entry, hn])

private def plane (f : Point K × K → ↥seed) : Plan (Point K) (Point K) where
  target := entry f
  good x i := by
    unfold entry
    split
    · exact (f _).property
    exact empty_seed
  sparse p q i j hi hi' hj hj' hne := by
    by_contra hn
    exact hne (unique_line hn (meets_line hi) (meets_line hi')
      (meets_line hj) (meets_line hj'))

private theorem input_graph {P I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (L : Plan P I) : Input L.graph 3 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨by simpa only [map_empty] using L.local_mem i empty_seed, ?_, L.graph_steps,
    le_antisymm L.graph_vc ?_⟩
  · rintro ⟨j,x⟩
    have live : ∀ a : Bit, ∃ t ∈ seed, a ∈ t := by decide +kernel
    obtain ⟨t,ht,ha⟩ := live x
    exact ⟨_, L.local_mem j ht, mem_line.mpr ⟨rfl,ha⟩⟩
  have sub : seed ⊆ project (atLine i) L.graph := by
    intro b hb
    refine mem_image.mpr ⟨_, L.local_mem i hb, ?_⟩
    ext x
    rw [mem_pull,mem_map']
  exact rank_seed.ge.trans ((vcDim_mono sub).trans (vc_project _ _))

theorem exists_focus (M : Type) [Fintype M] :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Finset (Finset Y)),
      Input B 3 ∧ Focus B M := by
  classical
  let A := factor (Fintype.card ↥seed)
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (A + Fintype.card M * A + 1)
  let : Fact p.Prime := ⟨prime⟩
  let : Nonempty ↥seed := ⟨⟨∅,empty_seed⟩⟩
  let F := ZMod p
  have hf : Fintype.card F = p := ZMod.card _
  obtain ⟨f, hlabel⟩ := exists_labels (P := Point F) (A := F) (R := ↥seed)
    through (Fintype.card_prod _ _) (by rw [hf]; change A ≤ p; omega)
  let L := plane f
  refine ⟨Point F × Bit, inferInstance, inferInstance, L.graph, input_graph L, ?_⟩
  intro c
  have bound : Fintype.card M * (A * Fintype.card F) < Fintype.card (Point F) := by
    rw [Fintype.card_prod, hf, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) prime.pos
  obtain ⟨m, hm⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (fun w => c (L.point w)) bound
  obtain ⟨l,hl⟩ := hlabel _ hm.le
  refine ⟨m,atLine l, fun b hb => ?_⟩
  obtain ⟨w, hw, a, ha, he⟩ := hl ⟨b,hb⟩
  have hq : a = l.1 := congrArg Prod.fst ha
  subst a
  refine ⟨L.point w, L.point_mem w, (mem_filter.mp hw).2, fun x => ?_⟩
  change (l,x) ∈ L.point w ↔ _
  rw [← mem_part, Plan.part_point]
  change x ∈ entry f w l ↔ _
  simp [entry, ha, he]

end TruthMines.Results.PartialCubeGap
