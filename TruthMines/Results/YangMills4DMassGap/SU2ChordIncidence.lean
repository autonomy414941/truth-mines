/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.AxialHaarRatio

/-! Distinct boundary occurrences and the total free-link incidence budget. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Finset
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient
open TruthMines.Results.YangMills4DMassGap.AxialSweep

namespace TruthMines.Results.YangMills4DMassGap.BesselEnergy

variable (L : Fin 4 → ℕ) [∀ i, NeZero (L i)]

omit [∀ i,NeZero (L i)] in
private theorem shift_ne (hL : ∀ i, 2 ≤ L i) (x : Site4D L) (i : Fin 4) :
    shiftSite x i ≠ x := by
  intro h
  have hi := congrFun h i
  simp [shiftSite] at hi
  have h1 : (1 : ZMod (L i)) ≠ 0 := by
    intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_one'' (by have := hL i; omega),ZMod.val_zero] at hv
    omega
  exact h1 hi

omit [∀ i,NeZero (L i)] in
theorem plaquetteEdge_injective (hL : ∀ i, 2 ≤ L i) (p : Plaquette4D L) :
    Function.Injective (plaquetteEdge p) := by
  intro i j h
  have hn := p.property.ne
  have ha := shift_ne L hL p.val.1 p.val.2.1
  have hb := shift_ne L hL p.val.1 p.val.2.2
  fin_cases i <;> fin_cases j <;> simp [plaquetteEdge,hn,Ne.symm hn,ha,Ne.symm ha,hb,Ne.symm hb] at h ⊢

/-- Free edge occurrences appearing in one plaquette. -/
def activeSlots (p : Plaquette4D L) : Finset (Fin 4) :=
  univ.filter fun i => plaquetteEdge p i ∉ maximalAxialCombTree L

def slotChord (p : Plaquette4D L) (i : activeSlots L p) : ChordLinkSub (maximalAxialCombTree L) :=
  ⟨plaquetteEdge p i.val,(mem_filter.mp i.property).2⟩

theorem slotChord_injective (hL : ∀ i,2≤L i) (p : Plaquette4D L) :
    Function.Injective (slotChord L p) := by
  intro i j h
  exact Subtype.ext (plaquetteEdge_injective L hL p (congrArg Subtype.val h))

/-- The aggregate number of free link occurrences is at most six per free
link. The native six-incidence theorem counts marked boundary occurrences. -/
theorem sum_activeSlots_card_le :
    (∑ p : Plaquette4D L,(activeSlots L p).card) ≤
      6*(3*Fintype.card (Site4D L)+1) := by
  classical
  let T := maximalAxialCombTree L
  let F : Finset (Slot L) := univ.filter fun q => slotLink q ∉ T
  let Q : Finset (Link4D L) := univ \ T
  have hcard : F.card = ∑ p : Plaquette4D L,(activeSlots L p).card := by
    change (univ.filter (fun q : Plaquette4D L × Fin 4 => plaquetteEdge q.1 q.2 ∉ T)).card = _
    rw [card_filter,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro p hp
    unfold activeSlots
    rw [card_filter]
  have hmaps : ∀ q ∈ F, slotLink q ∈ Q := by
    intro q hq
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hq).2⟩
  have hfib (e : Link4D L) (he : e ∈ Q) :
      F.filter (fun q => slotLink q=e) = incidentSlots e := by
    ext q
    simp only [F,incidentSlots,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨h ▸ (mem_sdiff.mp he).2,h⟩⟩
  rw [← hcard]
  calc
    _ = ∑ e ∈ Q,(F.filter fun q => slotLink q=e).card :=
      card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _e ∈ Q,6 := sum_le_sum fun e he => by rw [hfib e he]; exact incidentSlots_card_le_six e
    _ = _ := by simp [Q,T,card_freeLinks L, mul_comm]

end TruthMines.Results.YangMills4DMassGap.BesselEnergy
