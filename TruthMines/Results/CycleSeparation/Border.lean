module

public import TruthMines.Results.CycleSeparation.Plan

/-! # The sum layers used for the finite templates -/

@[expose] public noncomputable section

open Finset
open scoped Classical
open TruthMines.Results.TriangularCapacity
namespace TruthMines.Results.CycleSeparation

namespace Plan

variable {G I : Type} [AddCommGroup G] (a : Plan G I) (d : Design)

def border : Room G := fun w =>
  (∃ p, tot p = 0 ∧ large p w) ∨ ∃ p, (∃ j, tot p = a.step j) ∧ pureRoom p w

theorem work_cases {b : G} {j : Job I} {w} :
    d.work (a.base b) a.step j w ↔
      small (a.finalBlock d b j) w ∨ pureRoom (a.middle d b j) w := Iff.rfl

theorem diff_sums {p q : Word G} (hp : tot p = 0) (hq : ∃ j, tot q = a.step j)
    {P : Region D Small} {w} (v : localRoom p P w) (u : pureRoom q w) : False := by
  obtain ⟨j,h⟩ := hq
  rw [pure_unique u v,hp] at h
  exact a.nz _ h.symm

theorem disjoint_work {b c : G} {i j : Job I} {w}
    (hi : d.work (a.base b) a.step i w) (hj : d.work (a.base c) a.step j w) :
    b = c ∧ i = j := by
  rcases (a.work_cases d).mp hi with k|k <;> rcases (a.work_cases d).mp hj with l|l
  · exact a.end_eq d (unique_normal ((a.ftot _ _ _).trans (a.ftot _ _ _).symm) k l)
  · exact (a.diff_sums (a.ftot _ _ _) ⟨_,a.mtot _ _ _⟩ k l).elim
  · exact (a.diff_sums (a.ftot _ _ _) ⟨_,a.mtot _ _ _⟩ l k).elim
  · exact a.mid_eq d (pure_unique k l)

theorem disjoint_base {b c : G} {j : Job I} {w}
    (hi : large (a.base b) w) (hj : d.work (a.base c) a.step j w) : False := by
  rcases (a.work_cases d).mp hj with k|k
  · exact a.end_ne d c b j (unique_normal ((a.ftot _ _ _).trans (a.total _).symm) k hi)
  · exact a.diff_sums (a.total _) ⟨_,a.mtot _ _ _⟩ hi k

def active : Room G := fun w => ∃ b, d.hub (a.base b) a.step w

theorem active_border {w} (hw : a.active d w) : a.border w := by
  rcases hw with ⟨b,h|⟨j,h⟩⟩
  · exact .inl ⟨_,a.total _,h⟩
  rcases (a.work_cases d).mp h with ⟨u,hu,e⟩|k
  · exact .inl ⟨_,a.ftot d b j,u,hu.1,e⟩
  · exact .inr ⟨_,⟨_,a.mtot d b j⟩,k⟩

theorem active_rate [Fintype I] [Fintype G] {q : ℝ} (rate : Full (Option (I × Bool)) q) :
    Rate (a.active d) (Fintype.card G * (34 + 96 * (q + Fintype.card I * 143))) := by
  have ds (b c : G) (w) (h : d.hub (a.base b) a.step w) (k : d.hub (a.base c) a.step w) :
      b = c := by
    rcases h with l|⟨i,l⟩ <;> rcases k with t|⟨j,t⟩
    · exact unique_special a.unique l t
    · exact (a.disjoint_base d l t).elim
    · exact (a.disjoint_base d t l).elim
    · exact (a.disjoint_work d l t).1
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    mix_rates (fun b => d.hub (a.base b) a.step) (a.active d) ds (fun b _ h => ⟨b,h⟩)
      (fun _ => 34 + 96 * (q + Fintype.card I * 143))
      (fun b => d.hub_rate (a.base b) a.step a.char a.nz a.inj
        (fun _ _ _ h k => (a.disjoint_work d h k).2)
        (fun _ _ h k => a.disjoint_base d h k) rate)

end Plan

end TruthMines.Results.CycleSeparation
