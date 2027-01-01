module

public import TruthMines.Results.Sandglass.Score
public import TruthMines.Results.Sandglass.Aggregate

/-!
# A finite certificate for the scalar inequality

A certificate gives a chain starting at zero, with a line for
each edge. The checks require coverage up to one and the comparison
for every pair of knots.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass

open Finset Filter Real
open scoped Classical

namespace Grid

open TruthMines.Core.InformationTheory.Grid

abbrev Edges := List (Line × Knot)

def chain : Knot → Edges → Bool
  | _, [] => false
  | a,(l,b)::rest =>
    l.good && l.fits a && l.fits b && (b.x == scale || chain b rest)

def knots (a : Knot) (e : Edges) := a :: e.map Prod.snd

def mesh (a : Knot) (e : Edges) : Bool :=
  a.x == 0 && chain a e && (knots a e).all Knot.good

def pairs (v : List Knot) : Bool := v.all fun a ↦ v.all (test a)

private theorem cover {a : Knot} {e : Edges} (hc : chain a e = true)
    (hg : ∀ b ∈ knots a e, b.good = true) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hax : a.v.x ≤ x)
    (c : Vertex) (h₁ : 0 ≤ c.x) (h₂ : 0 ≤ c.h)
    (h : ∀ b ∈ knots a e, score b.v c ≤ 0) : score (point x) c ≤ 0 := by
  induction e generalizing a with
  | nil => simp [chain] at hc
  | cons p rest ih =>
    obtain ⟨l,b⟩ := p
    simp only [chain,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hc
    obtain ⟨⟨⟨hl,ha⟩,hb⟩,he⟩ := hc
    rcases le_or_gt x b.v.x with hxb|hbx
    · exact interpolate (hg a (by simp [knots])) (hg b (by simp [knots])) hl ha hb hx hx1 hax hxb
        c h₁ h₂ (h a (by simp [knots])) (h b (by simp [knots]))
    rcases he with he|he
    · have h1 : b.v.x = 1 := by
        change TruthMines.Core.InformationTheory.Grid.val b.x = 1
        rw [he,TruthMines.Core.InformationTheory.Grid.val,div_self scale_pos.ne']
      exact False.elim (hbx.not_ge (hx1.trans_eq h1.symm))
    · have hm : ∀ d ∈ knots b rest, d ∈ knots a ((l,b)::rest) :=
        fun d hd ↦ List.mem_cons_of_mem _ hd
      exact ih he (fun d hd ↦ hg d (hm d hd)) hbx.le (fun d hd ↦ h d (hm d hd))

theorem square {a : Knot} {e : Edges} (hm : mesh a e = true) (hp : pairs (knots a e) = true)
    {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    score (point x) (point y) ≤ 0 := by
  simp only [mesh,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hm
  obtain ⟨⟨ha,hc⟩,hg⟩ := hm
  simp only [pairs,List.all_eq_true] at hp
  have he : a.v.x = 0 := by simp [Knot.v,ha,TruthMines.Core.InformationTheory.Grid.val]
  refine cover hc hg hx hx1 (he.trans_le hx) _ hy (binEntropy_nonneg hy hy1) ?_
  intro b hb
  rw [score_swap]
  refine cover hc hg hy hy1 (he.trans_le hy) _ (val_nonneg _) (val_nonneg _) ?_
  exact fun d hd ↦ test_valid (hp d hd b hb)

end Grid

def LocalBound : Prop := ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
  localCost a b + localCost b a + 0.090619*((1-a)*b + (1-b)*a) + 0.578565*(odds*a*b) ≤
    0.092649 * (1+odds*a*b)

theorem local_of_mesh {a : Grid.Knot} {e : Grid.Edges}
    (hm : Grid.mesh a e = true) (hp : Grid.pairs (Grid.knots a e) = true) : LocalBound := by
  intro x y hx hx1 hy hy1
  have hh := Grid.square hm hp hx hx1 hy hy1
  simp only [Grid.score,Grid.point] at hh
  unfold localCost
  linarith only [hh]

end TruthMines.Sandglass
