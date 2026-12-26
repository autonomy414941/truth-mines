module

public import TruthMines.Results.VacuumLens.Statement
public import TruthMines.Results.VacuumLens.DualLimits
public import TruthMines.Results.VacuumLens.OneSided
public import TruthMines.Results.VacuumLens.InverseEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Only the standard two normalized interval structures survive
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

namespace Exterior

variable {e : Exterior}

private theorem single_site {A B : Chain} {h j k : ℝ}
    (p : A.EndConditions h B j k) (ht : ¬h < A.tip) : A.sites = {h} := by
  ext i
  rw [mem_singleton]
  refine ⟨fun hi => ?_,fun hi => hi ▸ p.horizon_mem⟩
  exact le_antisymm ((p.bounds _ hi).2.trans (le_of_not_gt ht)) (p.bounds _ hi).1

/-- If the chosen orientation has a corner, it has exactly one.
The ray following the leftmost corner is the other asymptotic ray. -/
theorem Spectral.pattern {a b : ℝ} (p : e.Spectral a b) (ha : e.Admissible) :
    e.A.inside = {e.h} ∧ e.B.sites = {e.h} ∧ e.A.rod e.h = (1,0) := by
  have hb : e.B.sites = {e.h} := single_site p.right fun h =>
    e.noRegular (p.regular h)
  have hl := p.cut.only_one hb
  have hs : ∀ i ∈ e.A.sites, i ≤ e.h ∨ e.A.tip ≤ i := by
    intro i hi
    by_cases hi' : i=e.A.tip
    · exact Or.inr hi'.ge
    have hx : i ∈ e.A.inside := mem_erase.mpr ⟨hi',hi⟩
    rw [hl,mem_singleton] at hx
    exact Or.inl hx.le
  have hn := ha.2.2.1 _ p.regular_left.horizon_inside (by simp [hl])
  rw [p.cut.direction] at hn
  have hd := ha.1.2.2 _ p.left.horizon_mem _ p.left.tip_mem p.separated hs
  rw [ha.1.1] at hd
  have hm := ha.1.2.1 _ p.left.horizon_mem
  simp [index] at hd
  exact ⟨hl,hb,Prod.ext (by dsimp; omega) hn⟩

theorem Admissible.cases (ha : e.Admissible) :
    e.diagram = ([(0,1)], [(1,0)], 1) ∨
    e.diagram = ([(0,1),(1,0)], [(1,0)], 0) := by
  obtain ⟨j,k,s⟩ := ha.2.2.2.1
  have p := s.ends
  have h₁ := ha.1.1
  have h₂ := ha.2.1.1
  by_cases ht : e.h < e.A.tip
  · right
    have q : e.Spectral j k := s.spectral ht (ha.2.2.2.2 ht)
    obtain ⟨hl,hb,hv⟩ := q.pattern ha
    have hs : e.A.sites = insert e.A.tip {e.h} := by
      rw [← hl,Chain.inside,insert_erase p.left.tip_mem]
    have hr : e.B.tip=e.h := mem_singleton.mp (hb ▸ p.right.tip_mem)
    rw [hr] at h₂
    have hd : e.A.sites.sort (· ≥ ·)=[e.A.tip,e.h] := by
      rw [hs,sort_insert (s := {e.h}) (a := e.A.tip) (r := (· ≥ ·))
        (by simpa using ht.le) (by simpa using ht.ne'),sort_singleton]
    simp [diagram,hd,hb,h₁,h₂,hv,index]
  · left
    have hl := single_site p.left ht
    have hb := single_site p.right fun h => ht (p.orientation h).1
    have hr : e.B.tip=e.h := mem_singleton.mp (hb ▸ p.right.tip_mem)
    have hs : e.A.tip=e.h := mem_singleton.mp (hl ▸ p.left.tip_mem)
    rw [hs] at h₁
    rw [hr] at h₂
    simp [diagram,hl,hb,h₁,h₂,index]

end Exterior

end TruthMines.Results.VacuumLens
