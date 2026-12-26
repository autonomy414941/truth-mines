module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrPlanar
public import TruthMines.Results.SubextremalKerrHorizonGluing.SpinProjection

/-!
# Pointwise interpretation of the two uniformized tensor measurements
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction


open Superposition

set_option backward.isDefEq.respectTransparency false


open TruthMines.BlackHoleUniqueness

variable {s : ℕ} {b : ℝ} {c : Bool} {p : Pt2} {T : Sym2KillingH s}

lemma eval_theta (hs : 2 ≤ s) (hb : |b| < 1) (u : SphereH s) (c : Bool) (p : Pt2) :
    eval hs c p (thetaPullbackCLM b hb s u) = eval hs c (thetaFwd b p) u := by
  rw [eval_apply,evalChartH_thetaPullbackCLM,eval_apply]

lemma ext_theta (hs : 2 ≤ s) (hb : |b| < 1) {u v : SphereH s}
    (h : ∀ c p, normSq2 p < 4 → eval hs c (thetaFwd b p) u = eval hs c (thetaFwd b p) v) :
    u = v := by
  apply (thetaPullbackSphereEquiv b hb s).injective
  change thetaPullbackCLM b hb s u = thetaPullbackCLM b hb s v
  apply sub_eq_zero.mp
  apply eq_zero_of_evalChartH_eq_zero hs
  intro c p hp
  rw [← eval_apply,map_sub,eval_theta,eval_theta,sub_eq_zero]
  exact h _ _ (by linarith)

def Coordinates (hs : 2 ≤ s) (T : Sym2KillingH s) (c : Bool) (p : Pt2) (x y z : ℝ) : Prop :=
  ∀ a d, readMat hs T c p a d =
    killingChartOfPlanar c (fun _ => x) (fun _ => y) (fun _ => z) a d p

variable {hs : 2 ≤ s} {x y z : ℝ}

lemma Coordinates.spin (h : Coordinates hs T c p x y z) (k : ℕ) (hb : |b| < 1) :
    readMat hs (unifPushWeightedTracefreeCLM k b hb s T) c (thetaFwd b p) =
    form c (thetaFwd b p) (thetaConfFactor b p ^ k * kDiff b p x y z)
      (thetaConfFactor b p ^ k * kMixed b p x y z) := by
  funext a d
  have hc := DFunLike.congr_fun
    (thetaPullback_proj_unifPushWeightedTracefreeCLM k b hb s a d) T
  simp only [ContinuousLinearMap.comp_apply,projKillingMatCLM_apply,_root_.sum_apply] at hc
  change eval hs c (thetaFwd b p) _ = _
  rw [← eval_theta _ hb,hc]
  unfold Coordinates readMat at h
  simp only [map_sum,eval_coeff,h]
  rw [sum_unifTfOutWeight_killingChartOfPlanar]
  unfold form kDiff kMixed diagonal mixed killingChartOfPlanar
  ring

lemma Coordinates.trace (h : Coordinates hs T c p x y z) (hb : |b| < 1) :
    eval hs c (thetaFwd b p) (unifPushTraceCLM b hb s T) =
      thetaConfFactor b p ^ 3 * kTrace b p x y z := by
  have hc := DFunLike.congr_fun (thetaPullbackCLM_comp_thetaPushforwardCLM b hb s)
    (mulSmoothCLM ((thetaConfSmooth b)^3) s (kerrHorTraceCLM b s T))
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hc
  rw [← eval_theta _ hb,unifPushTraceCLM,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,hc,eval_coeff,thetaConfSmooth_pow_chart]
  unfold Coordinates readMat at h
  simp only [kerrHorTraceCLM,_root_.sum_apply,ContinuousLinearMap.comp_apply,
    projKillingMatCLM_apply,map_sum,eval_coeff,h]
  exact congrArg (fun r => thetaConfFactor b p ^ 3 * r)
    (kerrHorTrace_killingChartOfPlanar b c (fun _ => x) (fun _ => y) (fun _ => z) p)

lemma form_zero {x y : ℝ} (h : form c p x y = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨h₁,h₂,_⟩ := planarOfKilling_killingChartOfPlanar c
    (fun _ => x) (fun _ => y) (fun _ => -x) p
  have h0 (a d : Fin 3) : killingChartOfPlanar c
      (fun _ => x) (fun _ => y) (fun _ => -x) a d p = 0 :=
    congrFun (congrFun h a) d
  simp only [planar22OfKilling,planar23OfKilling,h0,mul_zero,Finset.sum_const_zero] at h₁ h₂
  exact ⟨h₁.symm,h₂.symm⟩

end TruthMines.SubextremalKerrHorizonGluing.Correction
