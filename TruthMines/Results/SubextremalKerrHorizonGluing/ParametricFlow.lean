module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PathRestriction

/-!
# Smooth dependence on parameters, initial time and terminal time
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Parametric


set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {a : X → ℝ} {A : X × ℝ → Y →L[ℝ] Y} {F : X × ℝ → Y} {y : X → Y}

def along (a : X → ℝ) (F : X × ℝ → Y) (q : (X × ℝ) × ℝ) : Y :=
  let x := q.1.1
  let d := q.1.2 - a x
  d • F (x,d*q.2 + a x)

omit [CompleteSpace Y] in
lemma along_smooth (ha : ContDiff ℝ ∞ a) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (along a F) := by unfold along; fun_prop

def sample (ha : ContDiff ℝ ∞ a) (hF : ContDiff ℝ ∞ F) : X × ℝ → Path Y :=
  paths (along_smooth ha hF).continuous

omit [CompleteSpace Y] in
lemma sample_apply (ha : ContDiff ℝ ∞ a) (hF : ContDiff ℝ ∞ F) (x : X) (t : ℝ) (s : Window) :
    sample ha hF (x,t) s = (t-a x) • F (x,(t-a x)*s.val + a x) := rfl

omit [CompleteSpace Y] in
lemma sample_shrink (ha : ContDiff ℝ ∞ a) (hF : ContDiff ℝ ∞ F)
    (x : X) (t : ℝ) (s r : Window) :
    sample ha hF (x,(t-a x)*s.val+a x) r = s.val • sample ha hF (x,t) (shrink s r) := by
  rw [sample_apply, sample_apply, add_sub_cancel_right, smul_smul, mul_comm s.val,
    mul_assoc (t-a x) s.val r.val]
  rfl

def trajectory (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A)
    (hF : ContDiff ℝ ∞ F) (y : X → Y) (q : X × ℝ) : Path Y :=
  source (sample ha hA q) (sample ha hF q) (y q.1)

def flow (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A)
    (hF : ContDiff ℝ ∞ F) (y : X → Y) (q : X × ℝ) : Y :=
  trajectory ha hA hF y q last

lemma sample_smooth (ha : ContDiff ℝ ∞ a) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (sample ha hF) :=
  paths_smooth (along_smooth ha hF)

lemma compose_three {E U V W Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : U → V → W → Z)
    (hf : ContDiff ℝ ∞ (fun z : U × V × W => f z.1 z.2.1 z.2.2))
    {u : E → U} {v : E → V} {w : E → W}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun x => f (u x) (v x) (w x)) :=
  hf.comp (hu.prodMk (hv.prodMk hw))

lemma trajectory_smooth (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A)
    (hF : ContDiff ℝ ∞ F) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (trajectory ha hA hF y) := by
  unfold trajectory
  exact compose_three (source (Y := Y)) source_smooth (sample_smooth ha hA) (sample_smooth ha hF) (hy.comp contDiff_fst)

theorem flow_smooth (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A)
    (hF : ContDiff ℝ ∞ F) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (flow ha hA hF y) := by
  exact (evaluate (F := Y) last).contDiff.comp (trajectory_smooth ha hA hF hy)

lemma flow_on_segment (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A)
    (hF : ContDiff ℝ ∞ F) (y : X → Y) (x : X) (t : ℝ) (s : Window) :
    flow ha hA hF y (x,(t-a x)*s.val+a x) = trajectory ha hA hF y (x,t) s := by
  have h := source_restrict _ _ _ _ (y x) s (sample_shrink ha hA x t s)
    (sample_shrink ha hF x t s) last
  rw [shrink_last] at h
  exact h

end TruthMines.SubextremalKerrHorizonGluing.Parametric
