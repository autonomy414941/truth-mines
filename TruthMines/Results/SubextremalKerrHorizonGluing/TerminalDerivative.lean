module

public import TruthMines.Results.SubextremalKerrHorizonGluing.AngularSignals

/-!
# Continuous linear response of the terminal tensors
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction


open Superposition

set_option backward.isDefEq.respectTransparency false


open Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : ℝ} {hb : |b| < 1} {s : ℕ}

abbrev State (X : Type) (s : ℕ) := X × Control s

def viaS (X : Type) [NormedAddCommGroup X] (s : ℕ) (u : Potentials (s+8)) :
    State X s := (0,(u,0),0)

def viaG (X : Type) [NormedAddCommGroup X] (s : ℕ) (v : SphereEvenH (s+6)) :
    State X s := (0,(0,v),0)

def viaP (X : Type) [NormedAddCommGroup X] (s : ℕ) (w : Potentials (s+8)) :
    State X s := (0,0,w)


structure Response (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (A : State X s →L[ℝ] Sym2KillingH (s+4)) (B : State X s →L[ℝ] Sym2KillingH (s+2)) : Prop where
  first : ∀ u, ∃ F, FirstShear b hb s F u ∧ Records (by omega) (A (viaS X s u)) F K
  lapse : ∀ v, ∃ F, FirstSpeed b hb s F v ∧ Records (by omega) (A (viaG X s v)) F K
  last : ∀ w, ∃ F, LastShear b hb s F w ∧ Records (by omega) (A (viaP X s w)) F K ∧
    Records (by omega) (B (viaP X s w)) F Pulse.H

variable {A : State X s →L[ℝ] Sym2KillingH (s+4)} {B : State X s →L[ℝ] Sym2KillingH (s+2)}

lemma Response.first_shear (h : Response b hb s A B) (u : Potentials (s+8)) :
    A (viaS X s u) = kerrF2Sym2CLM b hb (s+4) (shear b hb s u) := by
  obtain ⟨v,hv,hu⟩ := approx_pair u
  have ha : Continuous (fun w => A (viaS X s w)) := by unfold viaS; fun_prop
  have hc := (kerrF2Sym2CLM b hb (s+4)).continuous.comp (shear b hb s).continuous
  refine tendsto_nhds_unique_of_eventuallyEq ((ha.tendsto u).comp hv)
    ((hc.tendsto u).comp hv) (Eventually.of_forall fun i => ?_)
  obtain ⟨F,hF,hY⟩ := h.first (v i)
  exact hF.identify hY (hu i)

lemma Response.first_speed (h : Response b hb s A B) (u : SphereEvenH (s+6)) :
    A (viaG X s u) = kerrF2OmegaCLM b hb (s+4) (speed b hb s u) := by
  obtain ⟨v,hv,hu⟩ := approx_even u
  have ha : Continuous (fun w => A (viaG X s w)) := by unfold viaG; fun_prop
  have hc := (kerrF2OmegaCLM b hb (s+4)).continuous.comp (speed b hb s).continuous
  refine tendsto_nhds_unique_of_eventuallyEq ((ha.tendsto u).comp hv)
    ((hc.tendsto u).comp hv) (Eventually.of_forall fun i => ?_)
  obtain ⟨F,hF,hY⟩ := h.lapse (v i)
  exact hF.identify hY (hu i)

lemma Response.last_shear (h : Response b hb s A B) (u : Potentials (s+8)) :
    B (viaP X s u) = kerrF5CLM b hb (s+2) (shear b hb s u) := by
  obtain ⟨v,hv,hu⟩ := approx_pair u
  have ha : Continuous (fun w => B (viaP X s w)) := by unfold viaP; fun_prop
  have hc := (kerrF5CLM b hb (s+2)).continuous.comp (shear b hb s).continuous
  refine tendsto_nhds_unique_of_eventuallyEq ((ha.tendsto u).comp hv)
    ((hc.tendsto u).comp hv) (Eventually.of_forall fun i => ?_)
  obtain ⟨F,hF,_,hY⟩ := h.last (v i)
  exact hF.identify hY (hu i)

lemma Response.top (h : Response b hb s A B) (u : FirstControl s) :
    measureK b hb s (A (0,u,0)) = subextremalQShearCLM b hb (s+2) u := by
  have he : ((0,u,0) : State X s) = viaS X s u.1 + viaG X s u.2 := by
    ext <;> simp [viaS,viaG]
  rw [he,map_add,h.first_shear,h.first_speed,first_factor]

lemma Response.bottom (h : Response b hb s A B) (v : SecondControl s) :
    (measureK b hb s (A (0,0,v)),measureH b hb s (B (0,0,v))) =
    (0,subextremalPSubCLM b hb s v) := by
  obtain ⟨F,hF,hY,_⟩ := h.last v
  change (measureK b hb s (A (viaP X s v)),measureH b hb s (B (viaP X s v))) = _
  rw [hF.quiet hY,map_zero,h.last_shear,second_factor]

end TruthMines.SubextremalKerrHorizonGluing.Correction
