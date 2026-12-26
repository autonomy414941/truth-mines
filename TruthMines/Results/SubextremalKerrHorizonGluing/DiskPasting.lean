module

public import TruthMines.Results.SubextremalKerrHorizonGluing.DiskCalculus

/-!
# A bounded linear gluing map for two local Sobolev representatives
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Disk


open Superposition TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable {s : ℕ}

def weight (b : Bool) : SmoothSphereFn where
  chart c p := if c = b then psiStereo2 p else 1 - psiStereo2 p
  smooth c := by
    by_cases h : c = b
    · simpa only [ite_eq_left h] using contDiff_psiStereo2
    · simpa only [ite_eq_right h] using (contDiff_const (c := (1:ℝ))).sub contDiff_psiStereo2
  transition p hp := by
    have h := psiStereo2_partition hp
    cases b <;> simp only [Bool.false_eq_true,Bool.true_eq_false,↓reduceIte] <;> linarith

lemma eval_switch (hs : 2 ≤ s) (c : Bool) (u : SphereH s) {p : Pt2} (hp : normSq2 p ≠ 0) :
    eval hs (!c) (stereoTransition2 p) u = eval hs c p u := by
  have he : eval hs (!c) (stereoTransition2 p) = eval hs c p := by
    apply clm_eq_of_smoothToSphereH_eq
    intro f
    rw [eval_smooth,eval_smooth]
    exact f.transition_bool c hp
  exact DFunLike.congr_fun he u

def join (s : ℕ) : (Bool → SphereH s) →L[ℝ] SphereH s :=
  (mulSmoothCLM (weight true) s).comp (ContinuousLinearMap.proj true) +
    (mulSmoothCLM (weight false) s).comp (ContinuousLinearMap.proj false)

lemma read_join (hs : 2 ≤ s) (u : Bool → SphereH s) (c : Bool) (p : Pt2) :
    eval hs c p (join s u) =
      psiStereo2 p * eval hs c p (u c) + (1 - psiStereo2 p) * eval hs c p (u (!c)) := by
  simp only [join,_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    map_add,eval_apply,evalChartH_mulSmoothCLM]
  cases c <;> simp [weight,add_comm]

def Compatible (f : Bool → Pt2 → ℝ) : Prop :=
  ∀ p, 1/4 < normSq2 p → normSq2 p < 4 → f false (stereoTransition2 p) = f true p

lemma Compatible.switch {f : Bool → Pt2 → ℝ} (h : Compatible f) (c : Bool) {p : Pt2}
    (hp : 1/4 < normSq2 p) (hi : normSq2 p < 4) :
    f (!c) (stereoTransition2 p) = f c p := by
  cases c
  · have hpos : 0 < normSq2 p := by linarith
    have he := h (stereoTransition2 p)
      (by rw [normSq2_stereoTransition2 hpos.ne',lt_div_iff₀ hpos]; linarith)
      (by rw [normSq2_stereoTransition2 hpos.ne',div_lt_iff₀ hpos]; linarith)
    rw [stereoTransition2_involutive hpos.ne'] at he
    exact he.symm
  · exact h p hp hi

lemma eval_join (hs : 2 ≤ s) (u : Bool → SphereH s) {f : Bool → Pt2 → ℝ}
    (hu : ∀ c p, normSq2 p < 4 → eval hs c p (u c) = f c p)
    (h : Compatible f) (c : Bool) (p : Pt2) (hp : normSq2 p < 4) :
    eval hs c p (join s u) = f c p := by
  rw [read_join,hu c p hp]
  by_cases hsmall : normSq2 p ≤ 1/2
  · rw [psiStereo2_eq_one_of_le hsmall]
    ring
  · have hpos : 0 < normSq2 p := by linarith
    have hi : normSq2 (stereoTransition2 p) < 4 := by
      rw [normSq2_stereoTransition2 hpos.ne',div_lt_iff₀ hpos]
      linarith
    rw [← eval_switch hs c (u (!c)) hpos.ne',hu _ _ hi,h.switch c (by linarith) hp]
    ring

end TruthMines.SubextremalKerrHorizonGluing.Disk
