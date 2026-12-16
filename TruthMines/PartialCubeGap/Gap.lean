module

public import TruthMines.PartialCubeGap.Focusing
public import TruthMines.PartialCubeGap.Lift

/-!
# No additive bound for ample completions of partial cubes

Chepoi, Knauer and Philibert ask whether every partial cube of VC
dimension d admits an ample completion of VC dimension at most d + c
for an absolute constant c. For every n we give a partial cube of
VC dimension 3n requiring VC dimension at least 4n.
-/

@[expose] public section

namespace TruthMines.PartialCubeGap

open Finset SignedBall AmpleObstruction Function

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def Cost (C : Finset (Finset X)) (k : ℕ) : Prop :=
  ∀ D : Finset (Finset X), C ⊆ D → D.card = D.shatterer.card → k ≤ D.vcDim

variable {A : Finset (Finset X)} {B : Finset (Finset Y)}
  {D : Finset (Finset (X ⊕ Y))} {k : ℕ}

/-- Fix the second block at y, then project onto the first block. -/
private def sectionAt (D : Finset (Finset (X ⊕ Y))) (y : Finset Y) :=
  project (Embedding.inl : X ↪ X ⊕ Y)
    (face D (univ.disjSum ∅) (disjSum ∅ y))

private theorem section_mem {x : Finset X} {y : Finset Y} :
    x ∈ sectionAt D y ↔ x.disjSum y ∈ D := by
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hz,hfix⟩ := mem_face.mp hz
    have eq : (pull Embedding.inl z).disjSum y = z := by
      ext (a|a)
      · rw [inl_mem_disjSum,mem_pull]; rfl
      rw [inr_mem_disjSum]
      have he := hfix (Sum.inr a) (by rw [inr_mem_disjSum]; simp)
      rw [inr_mem_disjSum] at he
      exact he.symm
    rwa [eq]
  intro hx
  refine mem_image.mpr ⟨x.disjSum y,mem_face.mpr ⟨hx,?_⟩,?_⟩
  · rintro (a|a) hn
    · exact (hn (inl_mem_disjSum.mpr (mem_univ _))).elim
    rw [inr_mem_disjSum,inr_mem_disjSum]
  ext i
  rw [mem_pull]
  exact inl_mem_disjSum

private theorem color_exists (ha : ∅ ∈ A) (cost : Cost A k) (hsub : join A B ⊆ D)
    (hd : D.card = D.shatterer.card) (y : Finset Y) :
    ∃ s : Finset X, y ∈ B → k ≤ s.card ∧ (sectionAt D y).Shatters s := by
  by_cases hy : y ∈ B
  · have sub : A ⊆ sectionAt D y := fun _ hx => section_mem.mpr (hsub (pair_mem hx hy))
    have he := cost _ sub (project_extremal _ (section_extremal hd _ _))
    obtain ⟨s,hs,eq⟩ := (sectionAt D y).shatterer.exists_mem_eq_sup
      ⟨∅,mem_shatterer.mpr (shatters_empty.mpr ⟨_,sub ha⟩)⟩ card
    exact ⟨s,fun _ => ⟨he.trans_eq eq,mem_shatterer.mp hs⟩⟩
  exact ⟨∅,fun h => (hy h).elim⟩

private theorem join_cost (ha : ∅ ∈ A) (cost : Cost A k) (focus : Focus B (Finset X)) :
    Cost (join A B) (k + 4) := by
  intro D hsub hd
  choose c hc using color_exists ha cost hsub hd
  obtain ⟨s,e,h⟩ := focus c
  obtain ⟨y,hy,he,-⟩ := h ∅ empty_seed
  have large : k ≤ s.card := he ▸ (hc y hy).1
  have free : FreeSeed D (e.trans Embedding.inr) (s.map Embedding.inl) := by
    intro b hb z
    obtain ⟨v,hv,hc',hv'⟩ := h b hb
    have hs : (sectionAt D v).Shatters s := hc' ▸ (hc v hv).2
    obtain ⟨u,hu,hu'⟩ := hs (show s ∩ z.toLeft ⊆ s from inter_subset_left)
    refine ⟨u.disjSum v, section_mem.mp hu, fun a => ?_, fun j hj => ?_⟩
    · exact inr_mem_disjSum.trans (hv' a)
    obtain ⟨a,ha',rfl⟩ := mem_map.mp hj
    exact inl_mem_disjSum.trans ((inter_iff.mp hu' a ha').trans mem_toLeft)
  have hc' := free_cost hd free
  rw [card_map] at hc'
  exact (Nat.add_le_add_right large 4).trans hc'

private theorem build (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (C : Finset (Finset V)),
      Input C (3 * n) ∧ Cost C (4 * n) := by
  induction n with
  | zero =>
    let C : Finset (Finset Empty) := {∅}
    refine ⟨Empty,inferInstance,inferInstance,C,
      ⟨mem_singleton_self _,(fun i => nomatch i),?_,?_⟩,fun _ _ _ => Nat.zero_le _⟩
    · intro a ha b hb hn
      exact (hn ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro s _
    simpa using card_le_univ s
  | succ n ih =>
    obtain ⟨V,_,_,C,hc,cost⟩ := ih
    obtain ⟨W,_,_,E,he,hf⟩ := exists_focus (Finset V)
    rw [Nat.mul_succ, Nat.mul_succ 4]
    exact ⟨V ⊕ W,inferInstance,inferInstance,join C E,hc.join_input he,
      join_cost hc.zero cost hf⟩

/-- Finite isometric subgraphs of Hamming cubes, using all coordinates,
with an unbounded additive gap to every ample superclass. -/
theorem partial_cube_gap (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (C : Finset (Finset V)),
      ∅ ∈ C ∧ (∀ i, ∃ t ∈ C, i ∈ t) ∧ Isometric C ∧ C.vcDim = 3 * n ∧
        ∀ D : Finset (Finset V), C ⊆ D → D.card = D.shatterer.card → 4 * n ≤ D.vcDim := by
  obtain ⟨V,_,_,C,hc,hd⟩ := build n
  exact ⟨V,inferInstance,inferInstance,C,hc.zero,hc.live,hc.steps.isometric,hc.rank,hd⟩

end TruthMines.PartialCubeGap
