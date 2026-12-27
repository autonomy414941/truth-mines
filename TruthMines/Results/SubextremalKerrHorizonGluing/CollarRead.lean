module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarFields
public import TruthMines.Results.SubextremalKerrHorizonGluing.DiskEvaluation

/-!
# Classical traces and angular inclusions for smooth Sobolev families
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

lemma Patch.project {z : Vec4} (hz : z ∈ cylH4 P.lo P.hi) : projH4 z ∈ P.face := by
  rw [projH4_eq_mkVec4]
  exact ⟨hz,rfl⟩

theorem Rep.lower (hf : Rep P s f) (h : r ≤ s) : Rep P r f := by
  obtain ⟨U,hU,hu⟩ := hf
  refine ⟨_,(sphereIncl (s+5) (r+5) (by omega)).contDiff.comp hU,?_⟩
  filter_upwards [hu] with q hq
  rw [hq]
  simp only [read,Function.comp_apply,Disk.eval_incl]

lemma angle_smooth : ContDiff ℝ ∞ angle :=
  (coordCLM4 2).contDiff.prodMk (coordCLM4 3).contDiff

lemma read_smooth {k : ℕ} (hk : k ≤ s+2) {U : X × ℝ → H s} (hU : ContDiff ℝ ∞ U)
    (P : Patch) (x : X) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (read P U x) (cylH4 P.lo P.hi) := by
  have he := (Disk.smooth_eval k (s := s+5) (by omega) P.chart).comp
    (angle_smooth.of_le (by simp)).contDiffOn
    (show MapsTo angle (cylH4 P.lo P.hi) (stereoDisk2 4) from fun _ h => h.2)
  have hV : ContDiff ℝ (k : WithTop ℕ∞) (fun z => U (x,z 1) : Vec4 → H s) :=
    (hU.of_le (by simp)).comp (contDiff_const.prodMk (coordCLM4 1).contDiff)
  exact he.clm_apply hV.contDiffOn

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma read_proj (P : Patch) (U : X × ℝ → H s) (x : X) (z : Vec4) :
    read P U x (projH4 z) = read P U x z := by
  rw [projH4_eq_mkVec4]
  rfl

lemma Rep.smooth {k : ℕ} (hf : Rep P s f) (hk : k ≤ s+2) :
    ∀ᶠ x in 𝓝 (0 : X), ContDiffOn ℝ (k : WithTop ℕ∞)
      (fun z => f x (projH4 z)) (cylH4 P.lo P.hi) := by
  obtain ⟨U,hU,hu⟩ := hf
  filter_upwards [near_iff.mp hu] with x hx
  exact (read_smooth hk hU P x).congr fun z hz =>
    (hx _ (Patch.project hz)).trans (read_proj P U x z)

lemma read_differentiable {U : X × ℝ → H s} (hU : ContDiff ℝ ∞ U)
    (x : X) {z : Vec4} (hz : z ∈ P.face) : DifferentiableAt ℝ (read P U x) z :=
  ((read_smooth (k := 1) (by omega) hU P x).contDiffAt
    ((isOpen_cylH4 _ _).mem_nhds hz.1)).differentiableAt (by simp)

end TruthMines.SubextremalKerrHorizonGluing.Collar
