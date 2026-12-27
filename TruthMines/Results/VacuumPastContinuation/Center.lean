module

public import TruthMines.Results.VacuumPastContinuation.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A fixed normal line through arbitrarily late sections of the past -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCurvatureContinuation
open TruthMines.Results.VacuumCurvatureContinuation.Fermi
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open Travel
namespace Geometry

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  {D : Set X} {A : ℝ → ℝ} (B : Bounds P S₀ c D A)

def anchored (c : Chart X) (D : Set X) (z : Space) :=
  ∀ s ∈ Ioc (0 : ℝ) 1, z ∈ labels c D s

include B

theorem Bounds.center [T2Space X] (h : ¬ IsCompact (closure {p ∈ D | -1 ≤ c p 0})) :
    ∃ z, anchored c D z := by
  let E := Ioc (0 : ℝ) 1
  let L (s : E) := closure (labels c D s)
  have : Nonempty E := ⟨⟨1,zero_lt_one,le_rfl⟩⟩
  have hn (s : E) : (L s).Nonempty :=
    (not_not.mp (fun he => h (B.slab s.property he)) : (labels c D s).Nonempty).mono
      subset_closure
  have hd : Directed (· ⊇ ·) L := by
    intro a b
    rcases le_total a.val b.val with e|e
    · exact ⟨a,Subset.rfl,closure_mono (B.vertical a.property.1 e)⟩
    exact ⟨b,closure_mono (B.vertical b.property.1 e),Subset.rfl⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed L hd hn
    (fun s => B.compact s.property) (fun _ => isClosed_closure)
  refine ⟨z,fun s hs => ?_⟩
  have ht : s/2 ∈ E := ⟨half_pos hs.1,(half_le_self hs.1.le).trans hs.2⟩
  exact B.nested B.prior ht.1 (half_lt_self hs.1) (mem_iInter.mp hz ⟨_,ht⟩)

theorem Bounds.captured {z : Space} (hz : anchored c D z) {a b : ℝ} (ha : 0 < a)
    (hb : b ≤ 1) {v : ℝ → Space} (hr : Run (B.sound z) a b v) :
    walk a v b + z ∈ labels c D b :=
  B.predecessor B.prior ha ⟨_,hr,rfl⟩ (hz a ⟨ha,hr.1.le.trans hb⟩)

end Geometry

end TruthMines.Results.VacuumPastContinuation
