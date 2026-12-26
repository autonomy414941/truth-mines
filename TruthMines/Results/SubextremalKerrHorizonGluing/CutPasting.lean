module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarCut
public import TruthMines.Results.SubextremalKerrHorizonGluing.DiskEvaluation

/-!
# Assembling scalar traces from compatible local representatives
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar


open Superposition TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}

lemma CutRep.paste {f : Bool → Data X} (h : ∀ c, CutRep c s (f c))
    (he : ∀ᶠ x in 𝓝 (0:X), Disk.Compatible (fun c => f c x)) :
    ∃ U : X → H s, ContDiff ℝ ∞ U ∧ ∀ᶠ x in 𝓝 0, ∀ c p, normSq2 p < 4 →
      eval (by omega) c p (U x) = f c x p := by
  unfold CutRep at h
  choose V hv hv' using h
  have hd : ContDiff ℝ ∞ (fun x => fun c => V c x) := contDiff_pi.mpr hv
  refine ⟨fun x => Disk.join (s+5) (fun c => V c x),(Disk.join _).contDiff.comp hd,?_⟩
  filter_upwards [he,eventually_all.mpr hv'] with x hx hvx
  exact Disk.eval_join _ _ hvx hx

lemma CutRep.lower {b : Bool} {f : Data X} {r : ℕ} (h : CutRep b s f) (hr : r ≤ s) :
    CutRep b r f := by
  obtain ⟨U,hU,he⟩ := h
  let L := sphereIncl (s+5) (r+5) (by omega)
  refine ⟨fun x => L (U x),L.contDiff.comp hU,?_⟩
  filter_upwards [he] with x hx
  intro p hp
  unfold L
  rw [Disk.eval_incl,hx p hp]

end TruthMines.SubextremalKerrHorizonGluing.Collar
