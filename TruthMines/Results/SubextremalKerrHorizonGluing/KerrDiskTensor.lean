module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrRead
public import TruthMines.Results.SubextremalKerrHorizonGluing.HodgeCompleteness
public import TruthMines.Results.SubextremalKerrHorizonGluing.DiskEvaluation

/-!
# Faithful tensor measurements on both stereographic disks
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction


open Superposition

set_option backward.isDefEq.respectTransparency false


open TruthMines.BlackHoleUniqueness

abbrev Component := Bool → Pt2 → ℝ

structure DiskTensor {s : ℕ} (hs : 2 ≤ s) (T : Sym2KillingH s) (x y z : Component) : Prop where
  chart : ∀ c p, normSq2 p < 4 → Coordinates hs T c p (x c p) (y c p) (z c p)
  even : ∀ c p, normSq2 p < 4 → x c (halfTurn2 p) = x c p ∧
    y c (halfTurn2 p) = y c p ∧ z c (halfTurn2 p) = z c p

variable {s : ℕ} {hs : 2 ≤ s} {b : ℝ} {c : Bool} {p : Pt2} {T : Sym2KillingH s}
    {x y z : Component}

lemma turned_norm (p : Pt2) : normSq2 (halfTurn2 p) = normSq2 p := by
  simp [normSq2,halfTurn2]

lemma mixed_turn (b : ℝ) (p : Pt2) :
    kDiff b (halfTurn2 p) = kDiff b p ∧ kMixed b (halfTurn2 p) = kMixed b p := by
  obtain ⟨ha,hm,hd⟩ := dThetaFwd_halfTurn2 b p
  simp only [kDiff,kMixed,dThetaFwdInv11,dThetaFwdInv12,dThetaFwdInv22,dThetaFwdDet,ha,hm,hd,
    and_self]

lemma trace_turn (b : ℝ) (p : Pt2) :
    kTrace b (halfTurn2 p) = kTrace b p := by
  have hw : unitKerrW b (halfTurn2 p) = unitKerrW b p := by unfold unitKerrW; rw [turned_norm]
  funext a m d
  unfold kTrace unitKerrHorInv22 unitKerrHorInv23 unitKerrHorInv33
    unitKerrHorG22 unitKerrHorG23 unitKerrHorG33 unitKerrHorDet unitKerrHorA0 unitKerrHorB0
  rw [turned_norm,hw]
  dsimp [halfTurn2]
  ring

lemma DiskTensor.local_spin (h : DiskTensor hs T x y z) (k : ℕ) (hb : |b| < 1)
    (c : Bool) (p : Pt2) (hp : normSq2 p < 4) :
    let U := unifPushWeightedTracefreeCLM k b hb s T
    let q := thetaFwd b p
    Pure c q (readMat hs U c q) ∧ Pure c (halfTurn2 q) (readMat hs U c (halfTurn2 q)) ∧
      ∀ a d, readMat hs U c (halfTurn2 q) a d = parity a d * readMat hs U c q a d := by
  dsimp only
  obtain ⟨hx,hy,hz⟩ := h.even c p hp
  have hq := (h.chart c p hp).spin k hb
  have hq' := (h.chart c (halfTurn2 p) (by rw [turned_norm]; exact hp)).spin k hb
  rw [thetaFwd_halfTurn2,thetaConfFactor_halfTurn2,(mixed_turn b p).1,
    (mixed_turn b p).2,hx,hy,hz] at hq'
  refine ⟨⟨_,_,hq⟩,⟨_,_,hq'⟩,?_⟩
  intro a d
  rw [hq,hq']
  exact killingChartOfPlanar_halfTurn2 c _ _ _ a d _ rfl rfl rfl

lemma DiskTensor.fixed (h : DiskTensor hs T x y z) (k : ℕ) (hb : |b| < 1) :
    let U := sym2KillingIncl s 2 hs (unifPushWeightedTracefreeCLM k b hb s T)
    project 2 U = U := by
  intro U
  have he (c : Bool) (p : Pt2) : readMat le_rfl U c p =
      readMat hs (unifPushWeightedTracefreeCLM k b hb s T) c p := by
    funext a d
    simp only [U,readMat,sym2KillingIncl_apply,Disk.eval_incl]
  funext a d
  refine ext_theta le_rfl hb fun c p hp => ?_
  obtain ⟨ha,ht,hv⟩ := h.local_spin k hb c p hp
  change readMat le_rfl (project 2 U) c (thetaFwd b p) a d =
    readMat le_rfl U c (thetaFwd b p) a d
  rw [project,ContinuousLinearMap.comp_apply,signPart_read,round_read,round_read,
    he,he,ha.fixed,ht.fixed]
  dsimp only
  rw [hv a d,← mul_assoc (parity a d),← sq,parity_sq]
  ring

lemma DiskTensor.trace_invariant (h : DiskTensor hs T x y z) (hb : |b| < 1) :
    halfTurnCLM s (unifPushTraceCLM b hb s T) = unifPushTraceCLM b hb s T := by
  refine ext_theta hs hb fun c p hp => ?_
  obtain ⟨hx,hy,hz⟩ := h.even c p hp
  rw [eval_half,← thetaFwd_halfTurn2,(h.chart c p hp).trace hb,
    (h.chart c (halfTurn2 p) (by rw [turned_norm]; exact hp)).trace hb,
    thetaConfFactor_halfTurn2,trace_turn,hx,hy,hz]

end TruthMines.SubextremalKerrHorizonGluing.Correction
