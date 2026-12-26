module

public import TruthMines.Results.CycleSeparation.Counts
public import TruthMines.Results.CycleSeparation.Central
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Putting back all unused blocks -/

@[expose] public noncomputable section

open Finset
open scoped Classical
open TruthMines.Results.TriangularCapacity
namespace TruthMines.Results.CycleSeparation

namespace Plan

variable {G I : Type} [AddCommGroup G] (a : Plan G I) (d : Design)

def spareZero : Room G := fun w => ∃ p : LeftOver (a.zeros d), small p.val.val w
def spareSide : Room G := fun w => ∃ p : LeftOver (a.sides d), pureRoom p.val.val w

theorem spareZero_border {w} (h : a.spareZero d w) : a.border w := by
  obtain ⟨p,u,hu,e⟩ := h
  exact Or.inl ⟨_,p.val.property,u,hu.1,e⟩

theorem spareSide_border {w} (h : a.spareSide d w) : a.border w := by
  obtain ⟨p,hp⟩ := h
  exact Or.inr ⟨_,p.val.property,hp⟩

theorem spare_dis {w} (h : a.spareZero d w) (k : a.spareSide d w) : False := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact a.diff_sums p.val.property q.val.property hp hq

theorem zero_free {w} (h : a.active d w) (k : a.spareZero d w) : False := by
  obtain ⟨p,hp⟩ := k
  rcases h with ⟨b,v|⟨j,v⟩⟩
  · exact p.property ⟨(b,none),Subtype.ext
      (unique_normal (p.val.property.trans (a.total b).symm) hp v).symm⟩
  rcases (a.work_cases d).mp v with t|t
  · exact p.property ⟨(b,some j),Subtype.ext
      (unique_normal (p.val.property.trans (a.ftot d b j).symm) hp t).symm⟩
  · exact a.diff_sums p.val.property ⟨j,a.mtot _ _ _⟩ hp t

theorem side_free {w} (h : a.active d w) (k : a.spareSide d w) : False := by
  obtain ⟨p,hp⟩ := k
  rcases h with ⟨b,v|⟨j,v⟩⟩
  · exact a.diff_sums (a.total _) p.val.property v hp
  rcases (a.work_cases d).mp v with t|t
  · exact a.diff_sums (a.ftot _ _ _) p.val.property t hp
  · exact p.property ⟨(b,j),Subtype.ext (pure_unique t hp)⟩

variable [Fintype I] [Fintype G]

theorem spareZero_rate : Rate (a.spareZero d) (Fintype.card (LeftOver (a.zeros d)) * 80) := by
  simpa using mix_rates (fun p : LeftOver (a.zeros d) => small p.val.val)
    (a.spareZero d) (fun p q _ h k => Subtype.ext (Subtype.ext
      (unique_normal (p.val.property.trans q.val.property.symm) h k)))
    (fun p _ h => ⟨p,h⟩) (fun _ => 80) (fun _ => normal_rate _)

theorem spareSide_rate : Rate (a.spareSide d) (Fintype.card (LeftOver (a.sides d)) * 64) := by
  simpa using mix_rates (fun p : LeftOver (a.sides d) => pureRoom p.val.val)
    (a.spareSide d) (fun _ _ _ h k => Subtype.ext (Subtype.ext (pure_unique h k)))
    (fun p _ h => ⟨p,h⟩) (fun _ => 64) (fun _ => pure_rate _)

theorem border_rate {e : ℝ} (rate : Full (Option (I × Bool)) (Fintype.card I + 1/2 - e)) :
    Rate a.border ((Fintype.card G : ℝ)^2 * (80 + 64 * Fintype.card (Job I)) +
      Fintype.card G * (2 - 96 * e)) := by
  obtain ⟨t⟩ := centralDesign
  let R : Room G := fun w => a.spareZero t w ∨ a.spareSide t w
  have rest := plus_rates (R := R) (a.spareZero_rate t) (a.spareSide_rate t)
    (fun _ => a.spare_dis t) (fun _ => Or.inl) (fun _ => Or.inr)
  have both := plus_rates (R := a.border) (a.active_rate t rate) rest
    (fun _ h k => k.elim (a.zero_free t h) (a.side_free t h))
    (fun _ => a.active_border t) (fun _ k => k.elim (a.spareZero_border t) (a.spareSide_border t))
  have z := left_count _ (a.zeros_inj t)
  have s := left_count _ (a.sides_inj t)
  rw [zero_count,Fintype.card_prod,Fintype.card_option] at z
  rw [a.side_count,Fintype.card_prod] at s
  have z' := congrArg (Nat.cast : ℕ → ℝ) z
  have s' := congrArg (Nat.cast : ℕ → ℝ) s
  push_cast at z' s'
  convert both using 1
  simp only [Job, Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at z' s' ⊢
  linear_combination -80 * z' - 64 * s'

end Plan

end TruthMines.Results.CycleSeparation
