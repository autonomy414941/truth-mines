module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PlanarPoisson
public import TruthMines.Results.SubextremalKerrHorizonGluing.RoundHodge

/-!
# A single-chart functional calculus on stereographic disks
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Disk


open Superposition

lemma norm_smooth : ContDiff ℝ smoothOrder normSq2 :=
  (contDiff_fst.pow 2).add (contDiff_snd.pow 2)

lemma isOpen (r : ℝ) : IsOpen (stereoDisk2 r) :=
  isOpen_lt norm_smooth.continuous continuous_const

def cut (r : ℝ) (p : Pt2) := Real.smoothTransition (r - normSq2 p)

lemma cut_smooth (r : ℝ) : ContDiff ℝ smoothOrder (cut r) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub norm_smooth)

lemma cut_one {r : ℝ} {p : Pt2} (h : normSq2 p ≤ r-1) : cut r p = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma cut_zero {r : ℝ} {p : Pt2} (h : r ≤ normSq2 p) : cut r p = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma norm_inversion {p : Pt2} (hp : normSq2 p ≠ 0) :
    normSq2 (stereoTransition2 p) ≠ 0 := by
  rw [normSq2_stereoTransition2 hp]
  exact one_div_ne_zero hp

def other (f : Pt2 → ℝ) (p : Pt2) :=
  if normSq2 p = 0 then 0 else f (stereoTransition2 p)

lemma other_smooth {f : Pt2 → ℝ} (hf : ContDiff ℝ smoothOrder f)
    (hz : ∀ p, 5 ≤ normSq2 p → f p = 0) : ContDiff ℝ smoothOrder (other f) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : normSq2 p = 0
  · have he : other f =ᶠ[𝓝 p] (fun _ => 0) := by
      filter_upwards [norm_smooth.continuous.continuousAt.eventually
        (gt_mem_nhds (show normSq2 p < 1/5 by rw [hp]; norm_num))] with q hq
      dsimp only [other]
      split
      · rfl
      · rename_i h
        apply hz
        rw [normSq2_stereoTransition2 h, le_div_iff₀ (lt_of_le_of_ne (normSq2_nonneg q) (Ne.symm h))]
        linarith
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have ho : {q | normSq2 q ≠ 0} ∈ 𝓝 p :=
      (isOpen_ne_fun norm_smooth.continuous continuous_const).mem_nhds hp
    have ht := (contDiffOn_stereoTransition2 (s := {q | normSq2 q ≠ 0}) (fun _ h => h)).contDiffAt ho
    apply (hf.contDiffAt.comp p ht).congr_of_eventuallyEq
    filter_upwards [ho] with q hq
    exact ite_eq_right hq

/-- A smooth planar function may be restricted to a disk without
requiring any behaviour at infinity. -/
def extend (b : Bool) {f : Pt2 → ℝ} (hf : ContDiff ℝ smoothOrder f) : SmoothSphereFn :=
  let g := fun p => cut 5 p * f p
  have hg := (cut_smooth 5).mul hf
  { chart := fun c => if c = b then g else other g
    smooth := by
      intro c
      split
      · exact hg
      · exact other_smooth hg fun p hp => by change cut 5 p * f p = 0; rw [cut_zero hp, zero_mul]
    transition := by
      intro p hp
      cases b <;> simp [other, hp, norm_inversion hp, stereoTransition2_involutive hp] }

lemma extend_same (b : Bool) {f : Pt2 → ℝ} (hf : ContDiff ℝ smoothOrder f)
    {p : Pt2} (hp : normSq2 p < 4) : (extend b hf).chart b p = f p := by
  simp [extend, cut_one (r := 5) (p := p) (by linarith)]

variable {s : ℕ}

def angular (s : ℕ) (b d : Bool) : SphereH (s+1) →L[ℝ] SphereH s :=
  ∑ j : Fin 3, (mulSmoothCLM (extend b (contDiff_killInvCoeff d b j)) s).comp (killLH j s)

lemma eval_angular (hs : 2 ≤ s) (b d : Bool) (u : SphereH (s+1))
    {p : Pt2} (hp : normSq2 p < 4) :
    eval hs b p (angular s b d u) = pderivDir d (evalChartH (s+1) (by omega) u b) p := by
  have hbox := stereoDisk2_four_subset_openBox2 (show p ∈ stereoDisk2 4 from hp)
  let K := evalIterPDerivCLM (s+1) [d] (by simp; omega) b p (openBox2_subset_box2 hbox)
  have he : (eval hs b p).comp (angular s b d) = K := by
    apply clm_eq_of_smoothToSphereH_eq
    intro f
    simp only [ContinuousLinearMap.comp_apply, angular, sum_apply, killLH_smooth,
      map_sum, eval_apply, evalChartH_mulSmoothCLM, extend_same b _ hp,
      evalChartH_smooth, K, evalIterPDerivCLM_smooth]
    exact (pderivDir_chart_eq_sum_killL d b f p).symm
  exact (DFunLike.congr_fun he u).trans ((OddPoisson.word_eval [d] (by simp; omega) u b hbox).symm)

end TruthMines.SubextremalKerrHorizonGluing.Disk
