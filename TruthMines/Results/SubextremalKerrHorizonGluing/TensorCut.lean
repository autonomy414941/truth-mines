module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrMeasurements
public import TruthMines.Results.SubextremalKerrHorizonGluing.CutPasting

/-!
# Gluing the three covariant components of a symmetric tensor on a cut
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction


open Superposition

set_option backward.isDefEq.respectTransparency false


open Collar TruthMines.BlackHoleUniqueness

abbrev Samples (X : Type) := Fin 3 → Bool → Collar.Data X

def observe {X : Type} (F : Samples X) (a d : Fin 3) (c : Bool) (x : X) :=
  killingChartOfPlanar c (F 0 c x) (F 1 c x) (F 2 c x) a d

structure Consistent {X : Type} (F : Samples X) (x : X) : Prop where
  overlap : ∀ a d, Disk.Compatible (fun c => observe F a d c x)
  turn : ∀ i c p, normSq2 p < 4 → F i c x (halfTurn2 p) = F i c x p

structure OnCut {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s : ℕ) (F : Samples X) : Prop where
  local_rep : ∀ i c, CutRep c s (F i c)
  consistent : ∀ᶠ x in 𝓝 0, Consistent F x

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ} {F : Samples X}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma Consistent.of_covariant {x : X}
    (ht : ∀ i c p, normSq2 p < 4 → F i c x (halfTurn2 p) = F i c x p)
    (ho : ∀ p, 1/4 < normSq2 p → normSq2 p < 4 →
      let u := stereoJac2D11 p
      let v := stereoJac2D12 p
      let f := fun i => F i false x (stereoTransition2 p)
      F 0 true x p = u^2*f 0 + 2*u*v*f 1 + v^2*f 2 ∧
      F 1 true x p = u*v*f 0 + (v^2-u^2)*f 1 - u*v*f 2 ∧
      F 2 true x p = v^2*f 0 - 2*u*v*f 1 + u^2*f 2) :
    Consistent F x := by
  refine ⟨?_,ht⟩
  intro a d p hp hi
  obtain ⟨h₁,h₂,h₃⟩ := ho p hp hi
  exact killingChartOfPlanar_stereoTransition2 (fun c => F 0 c x) (fun c => F 1 c x)
    (fun c => F 2 c x) a d (by linarith : normSq2 p ≠ 0) h₁ h₂ h₃

lemma OnCut.entries (h : OnCut s F) (a d : Fin 3) :
    ∃ V : X → Collar.H s, ContDiff ℝ ∞ V ∧
      ∀ᶠ x in 𝓝 0, ∀ c p, normSq2 p < 4 → eval (by omega) c p (V x) = observe F a d c x p := by
  apply CutRep.paste (f := observe F a d)
  · intro c
    have hx := contDiff_killVecX c
    have hy := contDiff_killVecY c
    exact (((h.local_rep 0 c).coeff ((hx a).mul (hx d))).add
      ((h.local_rep 1 c).coeff (((hx a).mul (hy d)).add ((hy a).mul (hx d))))).add
      ((h.local_rep 2 c).coeff ((hy a).mul (hy d)))
  · exact h.consistent.mono fun x hx => hx.overlap a d

lemma OnCut.assemble (h : OnCut s F) :
    ∃ U : X → Sym2KillingH (s+5), ContDiff ℝ ∞ U ∧
      ∀ᶠ x in 𝓝 0, DiskTensor (by omega) (U x)
        (fun c => F 0 c x) (fun c => F 1 c x) (fun c => F 2 c x) := by
  choose V hv he using h.entries
  refine ⟨fun x a d => V a d x,contDiff_pi.mpr fun a => contDiff_pi.mpr (hv a),?_⟩
  have hall : ∀ᶠ x in 𝓝 0, ∀ a d c p, normSq2 p < 4 →
      eval (by omega) c p (V a d x) = observe F a d c x p :=
    eventually_all.mpr fun a => eventually_all.mpr (he a)
  filter_upwards [hall,h.consistent] with x hx hF
  exact ⟨fun c p hp a d => hx a d c p hp,fun c p hp =>
    ⟨hF.turn 0 c p hp,hF.turn 1 c p hp,hF.turn 2 c p hp⟩⟩

end TruthMines.SubextremalKerrHorizonGluing.Correction
