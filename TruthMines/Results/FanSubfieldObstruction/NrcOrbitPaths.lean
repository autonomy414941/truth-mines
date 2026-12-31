module

public import TruthMines.Results.FanSubfieldObstruction.NrcOrbitEdgeChecks

/-!
# Spanning paths and rigidity transport across all 21,585 three-pivot chart lines
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

namespace TruthMines.FanSubfieldObstruction

namespace NrcSecant

open TruthMines.ArcMatrixKernelRigidity

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Reflexive-transitive closure of `NormalLineTransport` edges. -/
abbrev NormalOrbitPath :=
  Relation.ReflTransGen (fun a b : NormalChartLine => Nonempty (NormalLineTransport a b))

/-- Parent height rigidity over `GF(81)` at all nonrational arc evaluations of a chart line. -/
def NormalRigidOnArcs (line : NormalChartLine) : Prop :=
  ∀ (φ : F9 →+* GaloisField 3 4) (t : GaloisField 3 4),
    (∀ s : F9, t ≠ φ s) → IsArc (normalLift φ (line.eval φ t)) →
      NormalHeightRigid φ (line.eval φ t)

theorem NormalLineTransport.rigidOnArcs {source target : NormalChartLine}
    (e : NormalLineTransport source target) (hsrc : NormalRigidOnArcs source) :
    NormalRigidOnArcs target := by
  intro φ t ht ht_arc
  obtain ⟨u, hu, hclass⟩ := e.eval_class φ t ht
  obtain ⟨harc_c, hrec_c, _, hdef_c⟩ := height_class_invariants φ hclass
  have hact_arc : IsArc (normalLift φ (e.symmetry.act φ (source.eval φ u))) :=
    harc_c.mp ht_arc
  have hu_arc : IsArc (normalLift φ (source.eval φ u)) :=
    (e.symmetry.invariants φ (source.eval φ u)).1.mp hact_arc
  have hact_rig : NormalHeightRigid φ (e.symmetry.act φ (source.eval φ u)) :=
    (e.symmetry.rigid_iff φ (source.eval φ u) hu_arc).mpr (hsrc φ u hu hu_arc)
  have hswap :
      (∃ y, InChowdhuryLeftKernel (normalLift φ (target.eval φ t)) 2 y ∧
        ∃ C, C.card = 5 ∧ y C ≠ 0) ↔
      (∃ y, InChowdhuryLeftKernel (normalLift φ (e.symmetry.act φ (source.eval φ u))) 2 y ∧
        ∃ C, C.card = 5 ∧ y C ≠ 0) := by
    simpa only [and_comm] using hdef_c
  exact hswap.trans (hact_rig.trans hrec_c.symm)

theorem NormalOrbitPath.rigidOnArcs {source target : NormalChartLine}
    (path : NormalOrbitPath source target) (hsrc : NormalRigidOnArcs source) :
    NormalRigidOnArcs target := by
  induction path with
  | refl => exact hsrc
  | tail _ edge ih => exact edge.some.rigidOnArcs ih

end NrcSecant

namespace NrcOrbitTable

open NrcSecant

/-- Every node in the `21,585`-node three-pivot table connects by a certified
`NormalOrbitPath` to one of the `44` orbit representatives. -/
theorem nrc_paths (i : Fin 21585) : ∃ j : Fin 44, NormalOrbitPath (nrcRep j) (nrcNode i) := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    have hc := nrc_edge_checks i
    by_cases h : nrcPredecessor i = i
    · simp only [nrcEdgeCheck, h, ↓reduceIte] at hc
      have he : nrcNode i = nrcRep (nrcOrbit i) := by
        unfold nrcNode nrcRep
        congr 1
        · exact hc.1
        · exact hc.2
      exact ⟨nrcOrbit i, by rw [he]⟩
    · have edge := nrc_transport i hc h
      simp only [nrcEdgeCheck, h, ↓reduceIte] at hc
      obtain ⟨j, path⟩ := ih (nrcPredecessor i) hc.1
      exact ⟨j, path.tail edge⟩

end NrcOrbitTable
end TruthMines.FanSubfieldObstruction
