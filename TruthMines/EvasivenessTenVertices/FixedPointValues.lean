import TruthMines.EvasivenessTenVertices.LevelOneData
import TruthMines.EvasivenessTenVertices.TwoK5CoreData

/-!
# Values that fixed point statements force for graph complexes on ten vertices

`twoK5_face_and_k55_not_face`: four fixed point statements (`twoK5Core.states`) force that
two disjoint copies of `K_5` are a face and that `K_{5,5}` is none.

`levelOne_values`: the 52 statements of `levelOne.states` force the values of the 122
graphs of `levelOneDecided`.

The fixed point statements are hypotheses. That they hold for a nonevasive complex follows
from theorems of Oliver for the groups behind the states; the groups and the facts about
them are checked outside Lean (`experiments/evasiveness-ten-vertices`).

The values are not new: the README of that folder names the earlier work that contains
them. New here is that Lean checks the step from the fixed point statements to the values.
-/

namespace TruthMines.EvasivenessTenVertices

/-- Two disjoint copies of `K_5`: two vertices are adjacent when they differ and have the
same parity. -/
def twoK5 : Graph := fun a b => a != b && a.val % 2 == b.val % 2

/-- The complete bipartite graph `K_{5,5}`: two vertices are adjacent when their parities
differ. -/
def k55 : Graph := fun a b => a.val % 2 != b.val % 2

theorem ofMask_twoK5 : ofMask 210553219741031217439442641236 = twoK5 := by
  funext a b
  revert a b
  decide +kernel

theorem ofMask_k55 : ofMask 422962444173711663718899996330 = k55 := by
  funext a b
  revert a b
  decide +kernel

/-- If a nontrivial graph complex on ten vertices satisfies the four fixed point
statements of `twoK5Core`, then two disjoint copies of `K_5` are a face and `K_{5,5}` is
none. -/
theorem twoK5_face_and_k55_not_face {Δ : Graph → Bool} (hΔ : GraphComplex Δ)
    (hE : ∀ e, e ∈ twoK5Core.states → e.Holds Δ) : Δ twoK5 = true ∧ Δ k55 = false := by
  have h := twoK5Core.decided_values twoK5CoreConditions twoK5CoreConditions_eq
    twoK5CoreTrees twoK5CoreDecided twoK5CoreDecided_eq twoK5Core_checked hΔ hE
  have h1 := h (48541196103660935219628250662, true) (by decide)
  have h2 := h (584974467811081945938714386904, false) (by decide)
  have e1 : mapsOnto 8975624130 210553219741031217439442641236
      48541196103660935219628250662 = true := by decide +kernel
  have e2 : mapsOnto 8975624130 422962444173711663718899996330
      584974467811081945938714386904 = true := by decide +kernel
  rw [← ofMask_twoK5, ← ofMask_k55, face_of_mapsOnto hΔ e1, face_of_mapsOnto hΔ e2]
  exact ⟨h1, h2⟩

/-- The certificate `twoK5Core` has four states and seven covers. -/
theorem twoK5Core_size : twoK5Core.states.length = 4 ∧ twoK5Core.covers.length = 7 := by
  decide

/-- If a nontrivial graph complex on ten vertices satisfies the fixed point statements of
`levelOne`, then every graph of `levelOneDecided` has the listed value. -/
theorem levelOne_values {Δ : Graph → Bool} (hΔ : GraphComplex Δ)
    (hE : ∀ e, e ∈ levelOne.states → e.Holds Δ) :
    ∀ p, p ∈ levelOneDecided → Δ (ofMask p.1) = p.2 :=
  levelOne.decided_values levelOneConditions levelOneConditions_eq levelOneTrees
    levelOneDecided levelOneDecided_eq levelOne_checked hΔ hE

/-- `levelOne` has 52 states and 332 covers, and 122 graphs have forced values: 61 faces
and 61 graphs that are no faces. -/
theorem levelOne_size : levelOne.states.length = 52 ∧ levelOne.covers.length = 332 ∧
    levelOneDecided.length = 122 ∧ (levelOneDecided.filter fun p => p.2).length = 61 := by
  decide +kernel

end TruthMines.EvasivenessTenVertices
