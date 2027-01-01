/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TwoTrajectoryResponse
import Mathlib.Tactic

/-! # Exact partition comparison at a fixed ultraviolet endpoint

The actions below are real functions on the actual coarse
short and double gauge configurations. Their exact finite Haar
partition identities are the partition-preserving blocking
hypothesis. All shape-dependent constants remain in the actions;
only the common extensive term is canceled.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Results.YangMills4DMassGap.ContinuumBridge
open TruthMines.Results.YangMills4DMassGap.TwoSeam
open TruthMines.Results.YangMills4DMassGap.TwoTrajectory
namespace TruthMines.Results.YangMills4DMassGap.FixedUV

section Partition
variable {Ω:Type*}[MeasurableSpace Ω]

def endpointPartition (μ:Measure Ω)(H:Ω→ℝ):ℝ:=pathPartition μ (fun _=>H) 0

theorem endpoint_partition_comparison (μ:Measure Ω)(H H':Ω→ℝ){eps:ℝ}
    (hi:Integrable (fun x=>Real.exp (-H x)) μ)
    (hi':Integrable (fun x=>Real.exp (-H' x)) μ)
    (hz:0<endpointPartition μ H)(hz':0<endpointPartition μ H')
    (h:∀x,|H x-H' x|≤eps):
    |Real.log (endpointPartition μ H)-Real.log (endpointPartition μ H')|≤eps:=by
  have hlo:Real.exp (-eps)*endpointPartition μ H'≤endpointPartition μ H:=by
    unfold endpointPartition pathPartition
    rw [←integral_const_mul]
    apply integral_mono ((hi').const_mul _) hi
    intro x
    have hb: H x-H' x≤eps:=(abs_le.mp (h x)).2
    dsimp
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hhi:endpointPartition μ H≤Real.exp eps*endpointPartition μ H':=by
    unfold endpointPartition pathPartition
    rw [←integral_const_mul]
    apply integral_mono hi ((hi').const_mul _)
    intro x
    have hb:-eps≤H x-H' x:=(abs_le.mp (h x)).1
    dsimp
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have L:=Real.log_le_log (by positivity) hlo
  have U:=Real.log_le_log hz hhi
  rw [Real.log_mul (Real.exp_pos _).ne' hz'.ne',Real.log_exp] at L U
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end Partition

/-- The index of the fixed UV box. The compatibility condition is
explicit, so truncated natural subtraction is never substituted
for a negative dyadic exponent. -/
def endpointIndex (h m q r:ℕ):ℕ:=q+r+h-m

theorem endpoint_bare_index {h m N q r:ℕ}(hh:h≤m)(hm:m≤N)(hgeom:m≤q+r+h):
    N-h+endpointIndex h m q r=N-m+q+r:=by unfold endpointIndex;omega

theorem endpoint_length_identity {h m q r:ℕ}(hh:h≤m)(hgeom:m≤q+r+h):
    dyadicSide (q+r)=2^(m-h)*dyadicSide (endpointIndex h m q r):=by
  have he:(m-h)+endpointIndex h m q r=q+r:=by unfold endpointIndex;omega
  rw [←dyadicSide_bare,he]

theorem endpoint_length_uniform {h m q r C:ℕ}(hq:q≤m+C):
    dyadicSide (endpointIndex h m q r)≤dyadicSide (C+r+h):=by
  unfold dyadicSide endpointIndex
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide:0<2) (by omega))

structure FixedEndpointActions (beta:ℕ→ℝ)(h:ℕ) where
  shortAction : ∀ _N p:ℕ,GaugeConfig 2 (retainedShortLengths p)→ℝ
  doubleAction : ∀ _N p:ℕ,GaugeConfig 2 (retainedDoubleLengths p)→ℝ
  short_integrable : ∀ N p,Integrable (fun x=>Real.exp (-shortAction N p x))
    (configHaar 2 (retainedShortLengths p))
  double_integrable : ∀ N p,Integrable (fun x=>Real.exp (-doubleAction N p x))
    (configHaar 2 (retainedDoubleLengths p))
  counterterm : ℕ→ℕ→ℝ
  short_identity : ∀ N≥h,∀p,
    partitionFunction 2 (retainedShortLengths (N-h+p)) (beta N)=
      Real.exp (counterterm N p*shortVolume (dyadicSide p))*
        endpointPartition (configHaar 2 (retainedShortLengths p)) (shortAction N p)
  double_identity : ∀ N≥h,∀p,
    partitionFunction 2 (retainedDoubleLengths (N-h+p)) (beta N)=
      Real.exp (counterterm N p*doubleVolume (dyadicSide p))*
        endpointPartition (configHaar 2 (retainedDoubleLengths p)) (doubleAction N p)

variable {beta:ℕ→ℝ}{h:ℕ}
namespace FixedEndpointActions

def shortZ (F:FixedEndpointActions beta h)(N p:ℕ):ℝ:=
  endpointPartition (configHaar 2 (retainedShortLengths p)) (F.shortAction N p)
def doubleZ (F:FixedEndpointActions beta h)(N p:ℕ):ℝ:=
  endpointPartition (configHaar 2 (retainedDoubleLengths p)) (F.doubleAction N p)
def defect (F:FixedEndpointActions beta h)(N p:ℕ):ℝ:=
  2*Real.log (F.shortZ N p)-Real.log (F.doubleZ N p)

theorem shortZ_pos (F:FixedEndpointActions beta h){N:ℕ}(hN:h≤N)(p:ℕ):
    0<F.shortZ N p:=by
  have H:=partitionFunction_pos 2 (retainedShortLengths (N-h+p)) (beta N)
  rw [F.short_identity N hN p] at H
  exact pos_of_mul_pos_right H (Real.exp_pos _).le

theorem doubleZ_pos (F:FixedEndpointActions beta h){N:ℕ}(hN:h≤N)(p:ℕ):
    0<F.doubleZ N p:=by
  have H:=partitionFunction_pos 2 (retainedDoubleLengths (N-h+p)) (beta N)
  rw [F.double_identity N hN p] at H
  exact pos_of_mul_pos_right H (Real.exp_pos _).le

theorem defect_eq_bare (F:FixedEndpointActions beta h)(hbeta:∀N,0≤beta N)
    {N:ℕ}(hN:h≤N)(p:ℕ):
    F.defect N p=wilsonTwoBoxAlpha 2 (dyadicSide (N-h+p)) (hbeta N):=by
  rw [wilsonTwoBoxAlpha_log_difference]
  change _=2*Real.log (partitionFunction 2 (retainedShortLengths (N-h+p)) (beta N))-
    Real.log (partitionFunction 2 (retainedDoubleLengths (N-h+p)) (beta N))
  rw [F.short_identity N hN p,F.double_identity N hN p]
  change _=2*Real.log (Real.exp (F.counterterm N p*shortVolume (dyadicSide p))*F.shortZ N p)-
    Real.log (Real.exp (F.counterterm N p*doubleVolume (dyadicSide p))*F.doubleZ N p)
  rw [Real.log_mul (Real.exp_pos _).ne' (F.shortZ_pos hN p).ne',
      Real.log_mul (Real.exp_pos _).ne' (F.doubleZ_pos hN p).ne',
      Real.log_exp,Real.log_exp]
  unfold defect shortZ doubleZ shortVolume doubleVolume
  ring

theorem defect_comparison (F:FixedEndpointActions beta h){m N:ℕ}(hm:h≤m)(hN:h≤N)(p:ℕ)
    {eta:ℝ}
    (hs:∀x,|F.shortAction N p x-F.shortAction m p x|≤shortVolume (dyadicSide p)*eta)
    (hd:∀x,|F.doubleAction N p x-F.doubleAction m p x|≤doubleVolume (dyadicSide p)*eta):
    |F.defect N p-F.defect m p|≤32*(dyadicSide p:ℝ)^4*eta:=by
  have Hs:=endpoint_partition_comparison _ _ _
    (F.short_integrable N p) (F.short_integrable m p) (F.shortZ_pos hN p) (F.shortZ_pos hm p) hs
  have Hd:=endpoint_partition_comparison _ _ _
    (F.double_integrable N p) (F.double_integrable m p) (F.doubleZ_pos hN p) (F.doubleZ_pos hm p) hd
  let X:=Real.log (F.shortZ N p)-Real.log (F.shortZ m p)
  let Y:=Real.log (F.doubleZ N p)-Real.log (F.doubleZ m p)
  have HE:F.defect N p-F.defect m p=2*X-Y:=by unfold defect X Y;ring
  rw [HE]
  calc
    _≤|2*X|+|Y|:=abs_sub _ _
    _=2*|X|+|Y|:=by rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
    _≤2*(shortVolume (dyadicSide p)*eta)+doubleVolume (dyadicSide p)*eta:=
      add_le_add (mul_le_mul_of_nonneg_left Hs (by norm_num)) Hd
    _=_:=by unfold shortVolume doubleVolume;ring

/-- Identity (8), with two true bare Wilson boxes and a common
fixed endpoint. The endpoint actions need not be Wilson actions. -/
theorem bare_defect_comparison (F:FixedEndpointActions beta h)(hbeta:∀N,0≤beta N)
    {m N q r:ℕ}(hm:h≤m)(hN:m≤N)(hgeom:m≤q+r+h)
    {eta:ℝ}
    (hs:∀x,|F.shortAction N (endpointIndex h m q r) x-F.shortAction m (endpointIndex h m q r) x|≤
      shortVolume (dyadicSide (endpointIndex h m q r))*eta)
    (hd:∀x,|F.doubleAction N (endpointIndex h m q r) x-F.doubleAction m (endpointIndex h m q r) x|≤
      doubleVolume (dyadicSide (endpointIndex h m q r))*eta):
    |wilsonTwoBoxAlpha 2 (dyadicSide (N-m+q+r)) (hbeta N)-
      wilsonTwoBoxAlpha 2 (dyadicSide (q+r)) (hbeta m)|≤
      32*(dyadicSide (endpointIndex h m q r):ℝ)^4*eta:=by
  have H:=F.defect_comparison hm (hm.trans hN) (endpointIndex h m q r) hs hd
  rw [F.defect_eq_bare hbeta (hm.trans hN),F.defect_eq_bare hbeta hm,
     endpoint_bare_index hm hN hgeom,endpoint_bare_index hm le_rfl hgeom,Nat.sub_self,Nat.zero_add] at H
  exact H

end FixedEndpointActions

def latticeSpacing (r₀:ℝ)(N:ℕ):ℝ:=r₀/2^N

theorem latticeSpacing_pos {r₀:ℝ}(hr:0<r₀)(N:ℕ):0<latticeSpacing r₀ N:=by
  unfold latticeSpacing;positivity

theorem fixed_physical_side {r₀:ℝ}(hr:0<r₀){m N p:ℕ}(hN:m≤N):
    (latticeSpacing r₀ m*(dyadicSide p:ℝ))/latticeSpacing r₀ N=
      (dyadicSide (N-m+p):ℝ):=by
  unfold latticeSpacing
  rw [dyadicSide_bare]
  push_cast
  have hpow:(2:ℝ)^N=2^(N-m)*2^m:=by rw [←pow_add,Nat.sub_add_cancel hN]
  rw [hpow]
  field_simp [hr.ne']

/-- A single successful comparison is enough; no uniformity in
all larger p and no summability premise is needed. -/
theorem single_depth_entry (beta:ℕ→ℝ)(hbeta:∀N,0≤beta N)(q:ℕ→ℕ)
    (hW:BareWilsonCrossover beta hbeta q)(r m:ℕ){eps r₀:ℝ}
    (heps:eps<(47/1000:ℝ))(hr:0<r₀)
    (hcmp:∀N≥m,|wilsonTwoBoxAlpha 2 (dyadicSide (N-m+q m+r)) (hbeta N)-
      wilsonTwoBoxAlpha 2 (dyadicSide (q m+r)) (hbeta m)|≤eps):
    ∃R>0,∀N≥m,
      R/latticeSpacing r₀ N=(dyadicSide (N-m+q m+r):ℝ) ∧
      wilsonTwoBoxAlpha 2 (dyadicSide (N-m+q m+r)) (hbeta N)<(59/1000:ℝ):=by
  refine ⟨latticeSpacing r₀ m*(dyadicSide (q m+r):ℝ),mul_pos (latticeSpacing_pos hr _) (by exact_mod_cast dyadicSide_pos _),?_⟩
  intro N hN
  refine ⟨by simpa [Nat.add_assoc] using fixed_physical_side (p:=q m+r) hr hN,?_⟩
  have H:=hW m (q m+r) (by omega)
  have hb: wilsonCrossoverEnvelope (q m+r-q m)≤wilsonCrossoverCap:=
    wilsonCrossoverEnvelope_le _
  have Hcmp: wilsonTwoBoxAlpha 2 (dyadicSide (N-m+q m+r)) (hbeta N)-
      wilsonTwoBoxAlpha 2 (dyadicSide (q m+r)) (hbeta m)≤eps:=(le_abs_self _).trans (hcmp N hN)
  linarith [H.trans hb,wilsonCrossoverCap_lt]

end TruthMines.Results.YangMills4DMassGap.FixedUV
end
