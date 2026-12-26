module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarRead

/-!
# Joint regularity of a Sobolev field in the controls and spacetime
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar


open Superposition TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch}
    {s r : ℕ} {f g : Field X}

lemma read_joint {k : ℕ} (hk : k ≤ s+2) {U : X × ℝ → H s} (hU : ContDiff ℝ ∞ U)
    (P : Patch) (x : X) {z : Vec4} (hz : z ∈ cylH4 P.lo P.hi) :
    ContDiffAt ℝ (k : WithTop ℕ∞) (Function.uncurry (read P U)) (x,z) := by
  have he := (Disk.smooth_eval k (s := s+5) (by omega) P.chart).contDiffAt
    ((Disk.isOpen 4).mem_nhds (show angle z ∈ stereoDisk2 4 from hz.2))
  have ha : ContDiff ℝ (k : WithTop ℕ∞) (fun p : X × Vec4 => angle p.2) :=
    (angle_smooth.of_le (by simp)).comp contDiff_snd
  have hV : ContDiff ℝ (k : WithTop ℕ∞) (fun p : X × Vec4 => U (p.1,p.2 1)) :=
    (hU.of_le (by simp)).comp (contDiff_fst.prodMk ((coordCLM4 1).contDiff.comp contDiff_snd))
  exact (he.comp (x,z) ha.contDiffAt).clm_apply hV.contDiffAt

lemma Rep.joint {k : ℕ} (h : Rep P s f) (hk : k ≤ s+2) {z : Vec4} (hz : z ∈ cylH4 P.lo P.hi) :
    ContDiffAt ℝ (k : WithTop ℕ∞) (fun p : X × Vec4 => f p.1 (projH4 p.2)) (0,z) := by
  obtain ⟨U,hU,hu⟩ := h
  apply (read_joint hk hU P (0:X) hz).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (near_iff.mp hu),
    continuousAt_snd.eventually ((isOpen_cylH4 P.lo P.hi).mem_nhds hz)] with p hp hp'
  exact (hp _ (Patch.project hp')).trans (read_proj P U p.1 p.2)

end TruthMines.SubextremalKerrHorizonGluing.Collar
