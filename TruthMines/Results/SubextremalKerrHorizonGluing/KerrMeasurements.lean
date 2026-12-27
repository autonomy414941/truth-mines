module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrDiskTensor

/-!
# Detection of the characteristic matching conditions
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction


open Superposition

set_option backward.isDefEq.respectTransparency false


variable {b : ℝ} {hb : |b| < 1} {s : ℕ} {k : ℕ} {x y z : Component}

lemma DiskTensor.tracefree {T : Sym2KillingH (s+2)}
    (h : DiskTensor (by omega) T x y z)
    (hz : hodge s (unifPushWeightedTracefreeCLM k b hb (s+2) T) = 0)
    (c : Bool) (p : Pt2) (hp : normSq2 p < 4) :
    let t := kTrace b p (x c p) (y c p) (z c p)
    x c p - 1/2*t*unitKerrHorG22 b p = 0 ∧
    y c p - 1/2*t*unitKerrHorG23 b p = 0 ∧
    z c p - 1/2*t*unitKerrHorG33 b p = 0 := by
  have hu := vanish_of_project (h.fixed k hb) hz
  have he := (h.chart c p hp).spin k hb
  have hzero : readMat (s := s+2) (by omega) 0 c (thetaFwd b p) = 0 := by
    funext a d
    simp only [readMat,Pi.zero_apply,map_zero]
  rw [hu,hzero] at he
  obtain ⟨h₁,h₂⟩ := form_zero he.symm
  have hq := pow_ne_zero k (thetaConfFactor_pos b p).ne'
  exact conformal_vanish ((mul_eq_zero.mp h₁).resolve_left hq)
    ((mul_eq_zero.mp h₂).resolve_left hq)

lemma DiskTensor.full {T : Sym2KillingH (s+2)}
    (h : DiskTensor (by omega) T x y z)
    (hz : hodge s (unifPushWeightedTracefreeCLM k b hb (s+2) T) = 0)
    (ht : evenRetractCLM (s+2) (unifPushTraceCLM b hb (s+2) T) = 0)
    (c : Bool) (p : Pt2) (hp : normSq2 p < 4) :
    x c p = 0 ∧ y c p = 0 ∧ z c p = 0 := by
  have he := (h.chart c p hp).trace hb
  have hm := (mem_sphereEvenSubmodule_iff (s+2) _).mpr (h.trace_invariant hb)
  have ht' : unifPushTraceCLM b hb (s+2) T = 0 :=
    (evenProjH_eq_self_of_mem hm).symm.trans (congrArg Subtype.val ht)
  rw [ht',map_zero] at he
  have ht₀ := (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero 3 (thetaConfFactor_pos b p).ne')
  have ha := h.tracefree hz c p hp
  simpa only [ht₀,mul_zero,zero_mul,sub_zero] using ha

theorem DiskTensor.match_first {T : Sym2KillingH (s+4)}
    (h : DiskTensor (by omega) T x y z) (hz : measureK b hb s T = 0)
    (c : Bool) (p : Pt2) (hp : normSq2 p < 4) :
    x c p = 0 ∧ y c p = 0 ∧ z c p = 0 := by
  simp only [measureK,ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,
    _root_.smul_apply] at hz
  have hz₁ := congrArg Prod.fst hz
  have hz₂ := congrArg Prod.snd hz
  dsimp only [Prod.fst_zero,Prod.snd_zero] at hz₁ hz₂
  exact h.full ((smul_eq_zero.mp hz₁).resolve_left (by norm_num))
    ((smul_eq_zero.mp hz₂).resolve_left (by norm_num)) c p hp

theorem DiskTensor.match_second {T : Sym2KillingH (s+2)}
    (h : DiskTensor (by omega) T x y z) (hz : measureH b hb s T = 0)
    (c : Bool) (p : Pt2) (hp : normSq2 p < 4) :
    let t := kTrace b p (x c p) (y c p) (z c p)
    x c p - 1/2*t*unitKerrHorG22 b p = 0 ∧
    y c p - 1/2*t*unitKerrHorG23 b p = 0 ∧
    z c p - 1/2*t*unitKerrHorG33 b p = 0 := by
  simp only [measureH,ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,
    _root_.smul_apply] at hz
  have hz₁ := congrArg Prod.fst hz
  have hz₂ := congrArg Prod.snd hz
  dsimp only [Prod.fst_zero,Prod.snd_zero] at hz₁ hz₂
  have he : hodge s (unifPushWeightedTracefreeCLM 3 b hb (s+2) T) = 0 := by
    rw [hodge_apply]
    exact Prod.ext ((smul_eq_zero.mp hz₁).resolve_left (by norm_num))
      ((smul_eq_zero.mp hz₂).resolve_left (by norm_num))
  exact h.tracefree he c p hp

end TruthMines.SubextremalKerrHorizonGluing.Correction
