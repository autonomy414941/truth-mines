/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TwoTrajectoryCrossover
public import TruthMines.Results.YangMills4DMassGap.TwoBoxRetainedBridge
public import TruthMines.Results.YangMills4DMassGap.FiniteRGContinuation
import Mathlib.Tactic

/-! # Native retained Wilson trajectories and volume-weighted comparison

The bare and retained partitions are related by the actual common
extensive normalization at both shapes. Hypothesis W is about the
original finite Wilson boxes at each bare coupling. It is not a
uniform statement about the terminal theory.
-/

@[expose] public noncomputable section
open Set Filter Finset
open scoped Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Results.YangMills4DMassGap.ContinuumBridge
open TruthMines.Results.YangMills4DMassGap.TwoSeam
namespace TruthMines.Results.YangMills4DMassGap.TwoTrajectory

def dyadicSide (p:ℕ):ℕ:=4*2^p

instance dyadicSide_neZero (p:ℕ):NeZero (dyadicSide p):=⟨by unfold dyadicSide;positivity⟩

theorem dyadicSide_pos (p:ℕ):0<dyadicSide p:=NeZero.pos _

theorem dyadicSide_bare (n p:ℕ):dyadicSide (n+p)=2^n*dyadicSide p:=by
  unfold dyadicSide
  rw [pow_add]
  ring

theorem dyadic_volume_weight (p:ℕ):
    32*(dyadicSide p:ℝ)^4=8192*(16:ℝ)^p:=by
  unfold dyadicSide
  push_cast
  rw [mul_pow,←pow_mul, Nat.mul_comm p 4,pow_mul]
  norm_num
  ring

structure RetainedWilsonTrajectory (beta:ℕ→ℝ) (hbeta:∀ n,0≤beta n) where
  short : ℕ→ℕ→ℝ
  double : ℕ→ℕ→ℝ
  counterterm : ℕ→ℕ→ℝ
  short_identity : ∀ n p,
    partitionFunction 2 (Fin.cons (dyadicSide (n+p)) (twoBoxStage (dyadicSide (n+p)) 0)) (beta n)=
      Real.exp (counterterm n p*shortVolume (dyadicSide p))*short n p
  double_identity : ∀ n p,
    partitionFunction 2 (Fin.cons (2*dyadicSide (n+p)) (twoBoxStage (dyadicSide (n+p)) 0)) (beta n)=
      Real.exp (counterterm n p*(2*shortVolume (dyadicSide p)))*double n p

variable {beta:ℕ→ℝ}{hbeta:∀n,0≤beta n}

def RetainedWilsonTrajectory.defect (W:RetainedWilsonTrajectory beta hbeta)(n p:ℕ):ℝ:=
  2*Real.log (W.short n p)-Real.log (W.double n p)

theorem RetainedWilsonTrajectory.short_pos (W:RetainedWilsonTrajectory beta hbeta)(n p:ℕ):
    0<W.short n p:=by
  have h:=partitionFunction_pos 2 (Fin.cons (dyadicSide (n+p)) (twoBoxStage (dyadicSide (n+p)) 0)) (beta n)
  rw [W.short_identity n p] at h
  exact pos_of_mul_pos_right h (Real.exp_pos _).le

theorem RetainedWilsonTrajectory.double_pos (W:RetainedWilsonTrajectory beta hbeta)(n p:ℕ):
    0<W.double n p:=by
  have h:=partitionFunction_pos 2 (Fin.cons (2*dyadicSide (n+p)) (twoBoxStage (dyadicSide (n+p)) 0)) (beta n)
  rw [W.double_identity n p] at h
  exact pos_of_mul_pos_right h (Real.exp_pos _).le

theorem RetainedWilsonTrajectory.defect_eq_bare (W:RetainedWilsonTrajectory beta hbeta)(n p:ℕ):
    W.defect n p=wilsonTwoBoxAlpha 2 (dyadicSide (n+p)) (hbeta n):=
  retainedDefect_eq_wilsonTwoBox 2 _ (hbeta n) _ _ _ _ (W.short_identity n p) (W.double_identity n p)

theorem RetainedWilsonTrajectory.defect_nonneg (W:RetainedWilsonTrajectory beta hbeta)(n p:ℕ):
    0≤W.defect n p:=by rw [W.defect_eq_bare];exact wilsonTwoBoxAlpha_nonneg 2 _ _

/-- Hypothesis W at the actual original dyadic Wilson volumes. Its
witness k may depend on the bare coupling and refine index. -/
def BareWilsonCrossover (beta:ℕ→ℝ)(hbeta:∀ n,0≤beta n)(k:ℕ→ℕ):Prop:=
  ∀ n j,k n≤j→wilsonTwoBoxAlpha 2 (dyadicSide j) (hbeta n)≤wilsonCrossoverEnvelope (j-k n)

theorem retained_fixedWilsonCrossover (W:RetainedWilsonTrajectory beta hbeta)(k:ℕ→ℕ)
    (hW:BareWilsonCrossover beta hbeta k):
    FixedWilsonCrossover W.defect (fun n=>k n-n):=by
  intro n p hp
  rw [W.defect_eq_bare]
  apply (hW n (n+p) (by dsimp at hp;omega)).trans
  unfold wilsonCrossoverEnvelope
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hh:p-(k n-n)≤n+p-k n:=by omega
  have H:(2:ℝ)^(p-(k n-n))≤2^(n+p-k n):=pow_le_pow_right₀ (by norm_num) hh
  nlinarith

/-- One common counterterm for both shapes and every p. The
comparison is of retained positive partitions, not assumed defect
closeness, and allows signed intermediate action representations. -/
def VolumeWeightedComparison (W:RetainedWilsonTrajectory beta hbeta)(eps:ℕ→ℝ):Prop:=
  ∀ m N,m≤N→∃ c:ℝ,∀ p,
    Real.exp (-shortVolume (dyadicSide p)*eps m)*Real.exp (-c*shortVolume (dyadicSide p))*W.short m p≤W.short N p ∧
    W.short N p≤Real.exp (shortVolume (dyadicSide p)*eps m)*Real.exp (-c*shortVolume (dyadicSide p))*W.short m p ∧
    Real.exp (-doubleVolume (dyadicSide p)*eps m)*Real.exp (-c*doubleVolume (dyadicSide p))*W.double m p≤W.double N p ∧
    W.double N p≤Real.exp (doubleVolume (dyadicSide p)*eps m)*Real.exp (-c*doubleVolume (dyadicSide p))*W.double m p

private theorem log_comparison {Z Z' V c eps:ℝ}(hZ:0<Z)(hZ':0<Z')
    (hlo:Real.exp (-V*eps)*Real.exp (-c*V)*Z≤Z')
    (hhi:Z'≤Real.exp (V*eps)*Real.exp (-c*V)*Z):
    |Real.log Z'-Real.log Z+c*V|≤V*eps:=by
  have lo:=Real.log_le_log (by positivity) hlo
  have hi:=Real.log_le_log hZ' hhi
  rw [Real.log_mul (by positivity) hZ.ne',Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
      Real.log_exp,Real.log_exp] at lo hi
  rw [abs_le]
  constructor <;> linarith

theorem volumeWeighted_defect_bound (W:RetainedWilsonTrajectory beta hbeta)(eps:ℕ→ℝ)
    (h:VolumeWeightedComparison W eps){m N:ℕ}(hm:m≤N)(p:ℕ):
    |W.defect N p-W.defect m p|≤8192*(16:ℝ)^p*eps m:=by
  obtain ⟨c,hc⟩:=h m N hm
  obtain ⟨hslo,hshi,hdlo,hdhi⟩:=hc p
  have hs:=log_comparison (W.short_pos m p) (W.short_pos N p) hslo hshi
  have hd:=log_comparison (W.double_pos m p) (W.double_pos N p) hdlo hdhi
  let rs:=Real.log (W.short N p)-Real.log (W.short m p)+c*shortVolume (dyadicSide p)
  let rd:=Real.log (W.double N p)-Real.log (W.double m p)+c*doubleVolume (dyadicSide p)
  have he:W.defect N p-W.defect m p=2*rs-rd:=by
    unfold RetainedWilsonTrajectory.defect rs rd shortVolume doubleVolume
    ring
  rw [he]
  calc
    _≤|2*rs|+|rd|:=abs_sub _ _
    _=2*|rs|+|rd|:=by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    _≤2*(shortVolume (dyadicSide p)*eps m)+doubleVolume (dyadicSide p)*eps m:=
      add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num)) hd
    _=8192*(16:ℝ)^p*eps m:=by
      unfold shortVolume doubleVolume
      rw [←dyadic_volume_weight]
      ring

/-- Theorem 7.2: comparison at an actual rate-compatible fixed
trajectory. The strict bound is on the real tail supremum. -/
theorem volumeWeighted_Wilson_bridge (W:RetainedWilsonTrajectory beta hbeta)(k:ℕ→ℕ)
    (hW:BareWilsonCrossover beta hbeta k)(eps:ℕ→ℝ)(hcmp:VolumeWeightedComparison W eps)
    (m:ℕ)(hbudget:8192*(16:ℝ)^(k m-m)*eps m≤(47/1000:ℝ)):
    tailSup W.defect m (k m-m)<(59/1000:ℝ) := by
  have hw:=retained_fixedWilsonCrossover W k hW
  have hc:wilsonCrossoverCap+47/1000<(59/1000:ℝ):=by linarith [wilsonCrossoverCap_lt]
  apply lt_of_le_of_lt (tailSup_le (C:=wilsonCrossoverCap+47/1000) ?_) hc
  intro N hN
  have h:W.defect N (k m-m)-W.defect m (k m-m)≤47/1000:=
    (le_abs_self _).trans ((volumeWeighted_defect_bound W eps hcmp hN _).trans hbudget)
  have hm:=fixedWilson_cap hw (p:=k m-m) (n:=m) le_rfl
  linarith

end TruthMines.Results.YangMills4DMassGap.TwoTrajectory
end
