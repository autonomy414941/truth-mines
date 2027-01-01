/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CommonLocalGasMatching
public import TruthMines.Results.YangMills4DMassGap.RetainedDefectCrossover
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # Explicit common-local-gas crossover

The bound uses the weighted cluster expansion directly; it is
at least as strong as the geometric-series version of Theorem 11.
The exact common rooted matching is required below the cutoff
ceil(ell/(2r)). It expresses the common-local-law and overlap
compatibility, rather than postulating the cancellation it
implies. Exact additional blocking into this regime is not proved. -/

@[expose] public noncomputable section
open Finset Filter Set
open scoped Topology
namespace TruthMines.Results.YangMills4DMassGap.CommonLocalGas

variable {X P X' P':Type*}
  [DecidableEq X] [Fintype X] [DecidableEq P] [Fintype P]
  [DecidableEq X'] [Fintype X'] [DecidableEq P'] [Fintype P']

omit [DecidableEq P] in
theorem real_log_partition_eq (s:P→Finset X)(z:P→ℂ)(o:P→ℕ)
    (hs:∀ p,(s p).Nonempty){q:ℝ}(hq:1<q)(hM:SiteActivityBound s z o q)
    {Z:ℝ}(hZ:0<Z)(h:gasPartition s z=Z):
    Real.log Z=(gasLog s z).re:=by
  have H:=congrArg norm (gasLog_summable_and_exp s z o hs hq hM).2
  rw [h,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg hZ.le] at H
  rw [←H,Real.log_exp]

def windingCutoff (ell:ℕ)(r:ℝ):ℕ:=Nat.ceil ((ell:ℝ)/(2*r))

def windingTailBound (ell:ℕ)(r q:ℝ):ℝ:=
  32*(ell:ℝ)^4*(q^(windingCutoff ell r))⁻¹/(1-q⁻¹)

theorem commonLocalGas_crossover (s:P→Finset X)(z:P→ℂ)(o:P→ℕ)
    (s':P'→Finset X')(z':P'→ℂ)(o':P'→ℕ)
    (hs:∀ p,(s p).Nonempty)(hs':∀ p,(s' p).Nonempty)
    [Nonempty X] [Nonempty X']
    {q r:ℝ}(hq:1<q)(ell:ℕ)
    (hM:SiteActivityBound s z o q)(hM':SiteActivityBound s' z' o' q)
    (hmatch:CommonRootedMatching s z o s' z' o' (windingCutoff ell r))
    (hv:Fintype.card X=8*ell^4)(hv':Fintype.card X'=16*ell^4)
    {Zs Zd:ℝ}(hZs:0<Zs)(hZd:0<Zd)
    (hpartS:gasPartition s z=Zs)(hpartD:gasPartition s' z'=Zd):
    |2*Real.log Zs-Real.log Zd|≤windingTailBound ell r q:=by
  have hvolume:Fintype.card X'=2*Fintype.card X:=by rw [hv,hv'];omega
  have H:=commonRooted_log_difference_bound s z o s' z' o' hs hs' hq hM hM'
    (windingCutoff ell r) hmatch hvolume
  rw [real_log_partition_eq s z o hs hq hM hZs hpartS,
    real_log_partition_eq s' z' o' hs' hq hM' hZd hpartD]
  have hR:2*(gasLog s z).re-(gasLog s' z').re=(2*gasLog s z-gasLog s' z').re:=by
    simp [Complex.mul_re]
  rw [hR]
  have hq0:0<q:=lt_trans zero_lt_one hq
  have hden:0<1-q⁻¹:=sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  have hden1:1-q⁻¹≤1:=by linarith [inv_nonneg.mpr hq0.le]
  refine (Complex.abs_re_le_norm _).trans (H.trans ?_)
  rw [hv]
  push_cast
  unfold windingTailBound
  have F:4*(8*(ell:ℝ)^4)*(q^windingCutoff ell r)⁻¹=
      32*(ell:ℝ)^4*(q^windingCutoff ell r)⁻¹:=by ring
  rw [F]
  exact le_div_self (by positivity) hden hden1

theorem windingTailBound_tendsto_zero {r q:ℝ}(hr:0<r)(hq:1<q):
    Tendsto (fun ell:ℕ=>windingTailBound ell r q) atTop (𝓝 0):=by
  let c:=Real.log q/(2*r)
  have hc:0<c:=div_pos (Real.log_pos hq) (by positivity)
  have hq0:0<q:=lt_trans zero_lt_one hq
  have hden:0<1-q⁻¹:=sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  have ht:=((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((4:ℕ):ℝ) c hc).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (32/(1-q⁻¹))
  have hE: Tendsto (fun ell:ℕ=>32/(1-q⁻¹)*(ell:ℝ)^4*Real.exp (-c*(ell:ℝ))) atTop (𝓝 0):=by
    simpa only [Real.rpow_ofNat, Real.rpow_natCast, Nat.cast_ofNat, mul_assoc, mul_zero, Function.comp_def] using ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
  · exact Eventually.of_forall fun ell=>by unfold windingTailBound; positivity
  · exact Eventually.of_forall fun ell=>by
      have hceil:((ell:ℝ)/(2*r))≤(windingCutoff ell r:ℝ):=Nat.le_ceil _
      have hpow:(q^(windingCutoff ell r))⁻¹≤Real.exp (-c*(ell:ℝ)):=by
        rw [←Real.exp_log hq0,←Real.exp_nat_mul,←Real.exp_neg]
        apply Real.exp_le_exp.mpr
        dsimp [c]
        have h:=mul_le_mul_of_nonneg_right hceil (Real.log_pos hq).le
        have he:((ell:ℝ)/(2*r))*Real.log q=Real.log q/(2*r)*(ell:ℝ):=by ring
        rw [he] at h
        linarith only [h]
      unfold windingTailBound
      calc
        _≤32*(ell:ℝ)^4*Real.exp (-c*(ell:ℝ))/(1-q⁻¹):=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hden.le
        _=_:=by ring

/-- Uniform exact coarse-gas bounds, at the available dyadic
scales with ell tending to infinity, imply a common threshold.
The assumption binds the actual retained defects to those
bounds; it is obtained by the preceding common-gas theorem and
exact common vacuum-factor cancellation, not by an ultraviolet
small-field estimate alone. -/
theorem commonLocalGas_entry_of_bounds (A:ℕ→ℕ→ℝ)(ell:ℕ→ℕ)
    (hEll:Tendsto ell atTop atTop){r q:ℝ}(hr:0<r)(hq:1<q)
    (hA:∀ N p,|A N p|≤windingTailBound (ell p) r q):
    ∃ p,∀ N,A N p≤(23/1000:ℝ):=by
  have hh:=((windingTailBound_tendsto_zero hr hq).comp hEll).eventually
    (gt_mem_nhds (show (0:ℝ)<23/1000 by norm_num))
  obtain ⟨p,hp⟩:=eventually_atTop.mp hh
  exact ⟨p,fun N=>(le_abs_self _).trans ((hA N p).trans (hp p le_rfl).le)⟩

end TruthMines.Results.YangMills4DMassGap.CommonLocalGas
end
