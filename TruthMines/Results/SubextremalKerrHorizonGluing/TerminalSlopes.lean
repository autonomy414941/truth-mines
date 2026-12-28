module

public import TruthMines.Results.SubextremalKerrHorizonGluing.TerminalTensor
public import TruthMines.Results.SubextremalKerrHorizonGluing.MatchCuts

/-!
# Differentiation of the two endpoint conditions along physical pulses
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction


open Superposition


open Collar Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}
    {J : X → Jets} {c : Bool} {x : X}

def shots (J : X → Jets) (w : X) : Signal :=
  fun c => ray (fun y => J y c) w

lemma slope_K {w : X} {A : Jets}
    (he : ∀ c, Experiment (shots J w c) (A c)) : Slope (diffK J) w (Flux (shots J w) K) := by
  intro i c p _ hi
  have ht : SmoothStrip (fun t => K (shots J w c t) i) := by
    fin_cases i
    · exact (he c).k22
    · exact (he c).k23
    · exact (he c).k33
  exact (variation_spec ((ht _ (terminal_mem hi)).differentiableAt (by decide))).sub_const _

lemma slope_H {b : ℝ} {hb : |b| < 1} {w : X} {l : Bool → Fin 3 → Pt2 → ℝ}
    (he : ∀ c, SecondChannel b hb c (shots J w c) (l c 0) (l c 1) (l c 2)) :
    Slope (diffH J) w (Flux (shots J w) Pulse.H) := by
  intro i c p hp hi
  have ht : SmoothStrip (fun t => Pulse.H (shots J w c t) i) := by
    fin_cases i
    · exact (he c).h22
    · exact (he c).h23
    · exact (he c).h33
  have hw := variation_spec (((he c).w1 _ (terminal_mem hi)).differentiableAt (by decide))
  have hz : variation (fun t => (shots J w c t).w1) (terminal p) = 0 := (he c).output_w hp hi
  rw [hz] at hw
  have hy := variation_spec ((ht _ (terminal_mem hi)).differentiableAt (by decide))
  have hd := (hy.sub_const (Pulse.H (J 0 c) i (terminal p))).sub
    (((hw.sub_const ((J 0 c).w1 (terminal p))).const_mul 2).mul_const (K (J 0 c) i (terminal p)))
  rw [mul_zero,zero_mul,sub_zero] at hd
  exact hd

structure PulseData (b : ℝ) (hb : |b| < 1) (s : ℕ) (J : State X s → Jets) : Prop where
  shear : ∀ u, FirstShear b hb s (shots J (viaS X s u)) u
  lapse : ∀ v, FirstSpeed b hb s (shots J (viaG X s v)) v
  final : ∀ w, LastShear b hb s (shots J (viaP X s w)) w

variable {b : ℝ} {hb : |b| < 1}

lemma PulseData.pulses {A : State X s → Jets}
    (h : PulseData b hb s A) : Pulses b hb s (diffK A) (diffH A) where
  shear u := ⟨shots A (viaS X s u),h.shear u,
    slope_K (J := A) (w := viaS X s u) (A := unitKerrVacJet b hb)
    (fun c => (h.shear u c).toExperiment)⟩
  lapse v := ⟨shots A (viaG X s v),h.lapse v,
    slope_K (J := A) (w := viaG X s v) (A := unitKerrVacJet b hb)
    (fun c => (h.lapse v c).toExperiment)⟩
  final w := ⟨shots A (viaP X s w),h.final w,
    slope_K (J := A) (w := viaP X s w) (A := unitKerrVacJet b hb)
    (fun c => (h.final w c).toExperiment),slope_H (hb := hb) (J := A) (w := viaP X s w)
      (l := plane (by omega) (Correction.shear b hb s w)) (h.final w)⟩

end TruthMines.SubextremalKerrHorizonGluing.Correction
