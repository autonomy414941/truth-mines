module

public import TruthMines.Results.SubextremalKerrHorizonGluing.MatchCuts
public import TruthMines.Results.SubextremalKerrHorizonGluing.ControlExperiment

/-!
# Normalizing the transverse jet by the lapse at the terminal cut
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction


open Superposition

set_option backward.isDefEq.respectTransparency false


open Collar Pulse TruthMines.BlackHoleUniqueness

abbrev Jets := Bool → DoubleNullJetData4

structure Compatible (lo hi : ℝ) (J : Jets) : Prop where
  turn : ∀ c, JetDataEqOn4 (cylH4 lo hi) (J c) (halfTurnJetData4 (J c))
  stereo : JetDataEqOn4 (annulusCylH4 lo hi (1/4)) (J true) (stereoPullbackJetData4 (J false))

def terminal (p : Pt2) := mkVec4 0 (5/4) p.1 p.2

lemma terminal_mem {p : Pt2} (hi : normSq2 p < 4) : terminal p ∈ Pulse.strip :=
  ⟨by norm_num [terminal],by simpa only [terminal,mkVec4_two,mkVec4_three,normSq2] using hi⟩

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}
    {J : X → Jets} {c : Bool}

def diffK (J : X → Jets) : Samples X :=
  fun i c x p => K (J x c) i (terminal p) - K (J 0 c) i (terminal p)

/-- The additive gauge term is evaluated on the reference first jet. At a
zero of the first residual this agrees with the transported first jet. -/
def diffH (J : X → Jets) : Samples X :=
  fun i c x p => Pulse.H (J x c) i (terminal p) - Pulse.H (J 0 c) i (terminal p) -
    2 * ((J x c).w1 (terminal p) - (J 0 c).w1 (terminal p)) * K (J 0 c) i (terminal p)

omit [NormedSpace ℝ X] in
lemma diffK_zero (J : X → Jets) : Vanishes (diffK J) 0 := fun _ _ _ _ => sub_self _

omit [NormedSpace ℝ X] in
lemma diffH_zero (J : X → Jets) : Vanishes (diffH J) 0 := by
  intro i c p hp
  simp only [diffH,sub_self,mul_zero,zero_mul]

lemma base {P : Patch} {f : Collar.Field X} (h : Rep P s f) :
    Rep P s (fun _ : X => f 0) := by
  obtain ⟨U,hU,hu⟩ := h
  refine ⟨fun q => U (0,q.2),hU.comp (contDiff_const.prodMk contDiff_snd),near_iff.mpr ?_⟩
  exact Eventually.of_forall fun _ => (near_iff.mp hu).self_of_nhds

lemma rep_K (h : History (Collar.center c) (s+6) (fun x => J x c)) (i : Fin 3) :
    Rep (Collar.center c) (s+4) (fun x => K (J x c) i) := by
  fin_cases i
  · exact h.orders.k22.rep _ (by omega)
  · exact h.orders.k23.rep _ (by omega)
  · exact h.orders.k33.rep _ (by omega)

lemma rep_H (h : History (Collar.center c) (s+6) (fun x => J x c)) (i : Fin 3) :
    Rep (Collar.center c) (s+2) (fun x => Pulse.H (J x c) i) := by
  fin_cases i
  · exact h.orders.h22.rep _ (by omega)
  · exact h.orders.h23.rep _ (by omega)
  · exact h.orders.h33.rep _ (by omega)

lemma local_K (h : History (Collar.center c) (s+6) (fun x => J x c)) (i : Fin 3) :
    CutRep c (s+4) (diffK J i c) :=
  ((rep_K h i).sub (base (rep_K h i))).cut (a := fun _ => 5/4) contDiff_const
    (by norm_num [Collar.center])

lemma local_H (h : History (Collar.center c) (s+6) (fun x => J x c)) (i : Fin 3) :
    CutRep c (s+2) (diffH J i c) := by
  have hw := h.orders.w1.rep (s+2) (by omega)
  have hk := (rep_K h i).lower (r := s+2) (by omega)
  exact (((rep_H h i).sub (base (rep_H h i))).sub
    (((Rep.const 2).mul (hw.sub (base hw))).mul (base hk))).cut
      (a := fun _ => 5/4) contDiff_const (by norm_num [Collar.center])

end TruthMines.SubextremalKerrHorizonGluing.Correction
