module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ParametricAreaJunction

/-!
# Controlled small-width junctions

A positive area gap remains adequate when transition collars must
be shorter than the neighborhoods on which the original data are
already known to be smooth and strictly expanding.
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition AreaJunction TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P Q : Patch} {s : ℕ}
    {dL dR : Field X} {A B : Data X} {a b δ : ℝ}

lemma Rep.restrictPatch {f : Field X} (h : Rep P s f) (hc : P.chart=Q.chart) (hsub : Q.face⊆P.face) :
    Rep Q s f := by
  obtain ⟨U,hU,he⟩ := h
  refine ⟨U,hU,near_iff.mpr ?_⟩
  filter_upwards [near_iff.mp he] with x hx z hz
  simpa only [read,hc] using hx z (hsub hz)

lemma Lower.restrictPatch {f : Field X} (h : Lower P f) (hsub : Q.face⊆P.face) :
    Lower Q f := by
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d,hd,near_iff.mpr ((near_iff.mp h).mono fun x hx z hz=>hx z (hsub hz))⟩

end TruthMines.SubextremalKerrHorizonGluing.Collar
