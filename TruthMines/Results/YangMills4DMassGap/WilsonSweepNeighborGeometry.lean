/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonHeatBath.Staples
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.SourceMeasure
import Mathlib.Tactic

/-! # The true eighteen-neighbor bound on the periodic four-torus

The existing source-face incidence bound is reused. The same
plaquette-neighbor relation also gives commuting actual singleton
conditional kernels on continuous observables. The ordered physical
fourteen-color L² realization remains a separate input.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open TruthMines.Core.MeasureTheory.GaugeTheory
open WilsonPolymer WilsonGradient Finset
namespace TruthMines.Results.YangMills4DMassGap

variable {L:Fin 4→ℕ}[∀μ,NeZero (L μ)]

def wilsonSweepNeighbors (e:Link4D L):Finset (Link4D L):=
  (sourceFaces ({e}:Finset (Link4D L))).biUnion (fun p=>(plaquetteEdgeSet p).erase e)

theorem wilsonSweepNeighbors_card_le (e:Link4D L):(wilsonSweepNeighbors e).card≤18:=by
  have hface (p:Plaquette4D L)(hp:p∈sourceFaces ({e}:Finset (Link4D L))):
      ((plaquetteEdgeSet p).erase e).card≤3:=by
    have he:= (mem_sourceFaces_singleton_iff e p).mp hp
    have hc:(plaquetteEdgeSet p).card≤4:=Finset.card_image_le.trans_eq (by simp)
    rw [card_erase_of_mem he]
    omega
  have hs:(sourceFaces ({e}:Finset (Link4D L))).card≤6:=by
    simpa using card_sourceFaces_le ({e}:Finset (Link4D L))
  unfold wilsonSweepNeighbors
  calc
    _≤∑p∈sourceFaces ({e}:Finset (Link4D L)),((plaquetteEdgeSet p).erase e).card:=card_biUnion_le
    _≤∑_p∈sourceFaces ({e}:Finset (Link4D L)),(3:ℕ):=sum_le_sum hface
    _≤18:=by simp;omega

theorem wilsonSweepNeighbors_iff (e f:Link4D L):
    f∈wilsonSweepNeighbors e↔f≠e∧∃p:Plaquette4D L,e∈plaquetteEdgeSet p∧f∈plaquetteEdgeSet p:=by
  unfold wilsonSweepNeighbors
  constructor
  · intro hf
    obtain ⟨p,hp,hf⟩:=mem_biUnion.mp hf
    exact ⟨(mem_erase.mp hf).1,p,(mem_sourceFaces_singleton_iff e p).mp hp,(mem_erase.mp hf).2⟩
  · rintro ⟨hne,p,he,hf⟩
    exact mem_biUnion.mpr ⟨p,(mem_sourceFaces_singleton_iff e p).mpr he,mem_erase.mpr ⟨hne,hf⟩⟩

theorem wilsonSweepNeighbors_symm (e f:Link4D L):
    f∈wilsonSweepNeighbors e↔e∈wilsonSweepNeighbors f:=by
  rw [wilsonSweepNeighbors_iff,wilsonSweepNeighbors_iff]
  constructor
  · rintro ⟨hne,p,he,hf⟩
    exact ⟨Ne.symm hne,p,hf,he⟩
  · rintro ⟨hne,p,he,hf⟩
    exact ⟨Ne.symm hne,p,hf,he⟩

theorem wilsonSweep_nonneighbors_commute {N:ℕ}(b:ℝ)(e f:Link4D L)
    (h: f∉wilsonSweepNeighbors e){F:GaugeConfig N L→ℝ}(hF:Continuous F)(U:GaugeConfig N L):
    blockHeatBath N b {e} (blockHeatBath N b {f} F) U=
      blockHeatBath N b {f} (blockHeatBath N b {e} F) U:=by
  by_cases hEq:f=e
  · subst f;rfl
  · apply blockHeatBath_comm N b _ hF U
    constructor
    · exact disjoint_left.mpr (fun a ha hf=>hEq ((mem_singleton.mp hf).symm.trans (mem_singleton.mp ha)))
    · intro p
      by_cases he:e∈plaquetteEdgeSet p
      · right
        exact disjoint_left.mpr (fun a ha hf=>
          h ((wilsonSweepNeighbors_iff e f).mpr ⟨hEq,p,he,(mem_singleton.mp hf) ▸ ha⟩))
      · left
        exact disjoint_left.mpr (fun a ha hf=>he ((mem_singleton.mp hf) ▸ ha))

end TruthMines.Results.YangMills4DMassGap
