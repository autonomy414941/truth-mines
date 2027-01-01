/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TerminalInsertionDensity
public import TruthMines.Results.YangMills4DMassGap.RetainedDefectCrossover
import Mathlib.Tactic

/-! # Exact terminal two-box shape-response identity

For every smooth common interpolation path avoiding both
partition zero sets, the extensive contributions cancel after
using the true volume relation. The surviving term is the
difference of actual normalized rooted local densities, integrated
along that path. The density is the literal action/monomer
insertion expression, not a postulated logarithmic derivative.
The required finite-size comparison of those densities remains
an independent condition. -/

@[expose] public noncomputable section
open Set Filter Finset MeasureTheory
open scoped Topology
open TruthMines.Core.Probability.StatMech
open TruthMines.Results.YangMills4DMassGap.MandatoryCover
namespace TruthMines.Results.YangMills4DMassGap.TerminalSignedGas

variable {A B X Ω:Type*}[DecidableEq A][Fintype A][DecidableEq B][DecidableEq X]
  [Fintype X][MeasurableSpace Ω]

omit [DecidableEq A] [Fintype A] in
/-- The endpoints use the actual base measure and the original
mandatory-cover gas, irrespective of the sign of intermediate
activities. -/
theorem interpWeight_zero (G:SimpleGraph A)(Λ:Finset A)(u:InterpolationParams A):
    interpWeight G Λ 0 u=u.1:=by
  simp [interpWeight,scaledGas,polymerPartition_zero]

omit [DecidableEq A] [Fintype A] [Fintype X] in
theorem interpWeight_one_mandatory (Λ:Finset X)(polymers:Finset A)
    (support:A→Finset X)(bad:Finset X)(K:A→ℂ)(base R:ℂ)
    (hb:bad⊆Λ)(hsub:∀ p∈polymers,support p⊆Λ):
    interpWeight (supportGraph (objectSupport support)) (Λ.disjSum polymers) 1
      (base,R,signedActivity bad K)=base*Complex.exp (-R)*mandatoryGas polymers support bad K:=by
  simp only [interpWeight,scaledGas,one_mul,neg_mul,one_mul]
  rw [mandatoryGas_signed Λ polymers support bad K hb hsub]

/-- Data of one actual finite partition response. The rate is
computed from its integrand, not a field of this structure. -/
structure ResponseBox (μ:Measure Ω) where
  graph : SimpleGraph A
  objects : Finset A
  params : Ω→InterpolationParams A
  measurable_params : Measurable params
  bound : ℝ
  bounded_params : ∀ᵐ x ∂μ,‖params x‖≤bound
  actions : Finset B
  residual : B→Ω→ℂ
  measurable_residual : ∀ b∈actions,Measurable (residual b)
  bounded_residual : ∀ b∈actions,∃ C:ℝ,∀ᵐ x ∂μ,‖residual b x‖≤C
  residual_sum : ∀ᵐ x ∂μ,(params x).2.1=∑ b∈actions,residual b x
  actionSupport : B→Finset X
  polymerSupport : A→Finset X
  action_nonempty : ∀ b∈actions,(actionSupport b).Nonempty
  polymer_nonempty : ∀ a∈objects,(polymerSupport a).Nonempty

namespace ResponseBox

variable {μ:Measure Ω}[IsFiniteMeasure μ]

def partition (D:ResponseBox (A:=A) (B:=B) (X:=X) μ)(z:ℂ):ℂ:=
  terminalPartition μ D.graph D.objects D.params z

def density (D:ResponseBox (A:=A) (B:=B) (X:=X) μ)(x:X)(z:ℂ):ℂ:=
  terminalSiteDensity μ D.graph D.objects D.params D.actions D.residual
    D.actionSupport D.polymerSupport x z

omit [DecidableEq A] [DecidableEq B] in
theorem path_density (D:ResponseBox (A:=A) (B:=B) (X:=X) μ)
    (x₀:X)(γ v:ℝ→ℂ)(hγ:∀ t,HasDerivAt γ (v t) t)(hv:ContinuousOn v (Icc (0:ℝ) 1))
    (hn:∀ t∈Icc (0:ℝ) 1,D.partition (γ t)≠0)
    (hTranslation:∀ t∈Icc (0:ℝ) 1,∀ x:X,D.density x (γ t)=D.density x₀ (γ t)):
    (Fintype.card X:ℝ)*(∫ t in 0..1,(D.density x₀ (γ t)*v t).re)=
      Real.log ‖D.partition (γ 1)‖-Real.log ‖D.partition (γ 0)‖:=by
  have H:=terminalPartition_path_log μ D.graph D.objects D.params D.measurable_params
    D.bounded_params γ v hγ hv hn
  have he(t:ℝ)(ht:t∈uIcc (0:ℝ) 1):
      ((terminalPartitionRate μ D.graph D.objects D.params (γ t)/D.partition (γ t))*v t).re=
        (Fintype.card X:ℝ)*(D.density x₀ (γ t)*v t).re:=by
    have ht':t∈Icc (0:ℝ) 1:=by simpa [uIcc_of_le (by norm_num:(0:ℝ)≤1)] using ht
    have h:=terminalRate_eq_siteDensity μ D.graph D.objects D.params D.measurable_params
      D.bounded_params D.actions D.residual D.measurable_residual D.bounded_residual
      D.residual_sum D.actionSupport D.polymerSupport D.action_nonempty D.polymer_nonempty (γ t)
    change terminalPartitionRate μ D.graph D.objects D.params (γ t)/D.partition (γ t)=
      ∑ x:X,D.density x (γ t) at h
    rw [h]
    simp only [hTranslation t ht',sum_const,card_univ,nsmul_eq_mul]
    rw [mul_assoc]
    simp [Complex.mul_re]
  have H':(∫ t in 0..1,(Fintype.card X:ℝ)*(D.density x₀ (γ t)*v t).re)=
      Real.log ‖D.partition (γ 1)‖-Real.log ‖D.partition (γ 0)‖:=by
    rw [←intervalIntegral.integral_congr he]
    exact H
  rwa [intervalIntegral.integral_const_mul] at H'

omit [DecidableEq A] [DecidableEq B] in
theorem density_path_integrable (D:ResponseBox (A:=A) (B:=B) (X:=X) μ)
    (x₀:X)(γ v:ℝ→ℂ)(hγ:∀ t,HasDerivAt γ (v t) t)(hv:ContinuousOn v (Icc (0:ℝ) 1))
    (hn:∀ t∈Icc (0:ℝ) 1,D.partition (γ t)≠0)
    (hTranslation:∀ t∈Icc (0:ℝ) 1,∀ x:X,D.density x (γ t)=D.density x₀ (γ t)):
    IntervalIntegrable (fun t=>(D.density x₀ (γ t)*v t).re) volume 0 1:=by
  let W:=terminalPartitionRate μ D.graph D.objects D.params
  have hW:Continuous W:=terminalPartitionRate_continuous μ D.graph D.objects D.params
    D.measurable_params D.bounded_params
  have hZ:Continuous D.partition:=continuous_iff_continuousAt.mpr fun t=>
    (terminalPartition_hasDerivAt μ D.graph D.objects D.params D.measurable_params
      D.bounded_params t).continuousAt
  have hγC:Continuous γ:=continuous_iff_continuousAt.mpr fun t=>(hγ t).continuousAt
  have hC:ContinuousOn (fun t=>((W (γ t)/D.partition (γ t))*v t).re/
      (Fintype.card X:ℝ)) (Icc (0:ℝ) 1):=
    (Complex.continuous_re.continuousOn.comp
      (((hW.comp hγC).continuousOn.div (hZ.comp hγC).continuousOn hn).mul hv)
      (mapsTo_univ _ _)).div_const _
  have he(t:ℝ)(ht:t∈Icc (0:ℝ) 1):
      ((W (γ t)/D.partition (γ t))*v t).re/(Fintype.card X:ℝ)=
        (D.density x₀ (γ t)*v t).re:=by
    have h:=terminalRate_eq_siteDensity μ D.graph D.objects D.params D.measurable_params
      D.bounded_params D.actions D.residual D.measurable_residual D.bounded_residual
      D.residual_sum D.actionSupport D.polymerSupport D.action_nonempty D.polymer_nonempty (γ t)
    change W (γ t)/D.partition (γ t)=∑ x:X,D.density x (γ t) at h
    rw [h]
    simp only [hTranslation t ht,sum_const,card_univ,nsmul_eq_mul,mul_assoc]
    have hc:Fintype.card X≠0:=ne_of_gt (Fintype.card_pos_iff.mpr ⟨x₀⟩)
    have hcR:(Fintype.card X:ℝ)≠0:=Nat.cast_ne_zero.mpr hc
    simp [Complex.mul_re,div_eq_mul_inv,←mul_assoc]
    field_simp [hcR]
  exact (hC.congr (fun t ht=>(he t ht).symm)).intervalIntegrable_of_Icc (by norm_num)

end ResponseBox

variable {A' B' X' Ω':Type*}[DecidableEq A'][Fintype A'][DecidableEq B'][DecidableEq X']
    [Fintype X'][MeasurableSpace Ω']

omit [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B'] in
/-- The source's path-response identity on two actual finite
volumes, with the translation equalities visible for every
local density. The volume factor is twice that of the short box. -/
theorem twoBox_exact_shape_response {μ:Measure Ω}{μ':Measure Ω'}
    [IsFiniteMeasure μ][IsFiniteMeasure μ']
    (S:ResponseBox (A:=A) (B:=B) (X:=X) μ)
    (D:ResponseBox (A:=A') (B:=B') (X:=X') μ')
    (x:X)(x':X')(γ v:ℝ→ℂ)(hγ:∀ t,HasDerivAt γ (v t) t)(hv:ContinuousOn v (Icc (0:ℝ) 1))
    (hn:∀ t∈Icc (0:ℝ) 1,S.partition (γ t)≠0)
    (hn':∀ t∈Icc (0:ℝ) 1,D.partition (γ t)≠0)
    (hTS:∀ t∈Icc (0:ℝ) 1,∀ y:X,S.density y (γ t)=S.density x (γ t))
    (hTD:∀ t∈Icc (0:ℝ) 1,∀ y:X',D.density y (γ t)=D.density x' (γ t))
    (hvol:Fintype.card X'=2*Fintype.card X):
    2*Real.log ‖S.partition (γ 1)‖-Real.log ‖D.partition (γ 1)‖=
      2*Real.log ‖S.partition (γ 0)‖-Real.log ‖D.partition (γ 0)‖+
        (Fintype.card X':ℝ)*(∫ t in 0..1,((S.density x (γ t)-D.density x' (γ t))*v t).re):=by
  have HS:=S.path_density x γ v hγ hv hn hTS
  have HD:=D.path_density x' γ v hγ hv hn' hTD
  have hIS:=S.density_path_integrable x γ v hγ hv hn hTS
  have hID:=D.density_path_integrable x' γ v hγ hv hn' hTD
  have H: (∫ t in 0..1,((S.density x (γ t)-D.density x' (γ t))*v t).re)=
      (∫ t in 0..1,(S.density x (γ t)*v t).re)-
      (∫ t in 0..1,(D.density x' (γ t)*v t).re):=by
    simp only [sub_mul,Complex.sub_re]
    exact intervalIntegral.integral_sub hIS hID
  have HV:(Fintype.card X':ℝ)=2*(Fintype.card X:ℝ):=by exact_mod_cast hvol
  rw [H,HV]
  rw [HV] at HD
  linarith only [HS,HD]

omit [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B'] in
/-- The literal positive endpoints and the source's strict
0.023 crossover criterion, with shape factor 16 ell^4. -/
theorem twoBox_terminal_crossover_iff {μ:Measure Ω}{μ':Measure Ω'}
    [IsFiniteMeasure μ][IsFiniteMeasure μ']
    (S:ResponseBox (A:=A) (B:=B) (X:=X) μ)
    (D:ResponseBox (A:=A') (B:=B') (X:=X') μ')
    (x:X)(x':X')(γ v:ℝ→ℂ)(hγ:∀ t,HasDerivAt γ (v t) t)(hv:ContinuousOn v (Icc (0:ℝ) 1))
    (hn:∀ t∈Icc (0:ℝ) 1,S.partition (γ t)≠0)
    (hn':∀ t∈Icc (0:ℝ) 1,D.partition (γ t)≠0)
    (hTS:∀ t∈Icc (0:ℝ) 1,∀ y:X,S.density y (γ t)=S.density x (γ t))
    (hTD:∀ t∈Icc (0:ℝ) 1,∀ y:X',D.density y (γ t)=D.density x' (γ t))
    (ell:ℕ)(hsVol:Fintype.card X=8*ell^4)(hdVol:Fintype.card X'=16*ell^4)
    (hγ0:γ 0=0)(hγ1:γ 1=1)
    {Ws Wd Zs Zd:ℝ}(hWs:0<Ws)(hWd:0<Wd)(hZs:0<Zs)(hZd:0<Zd)
    (hWsEq:S.partition 0=Ws)(hWdEq:D.partition 0=Wd)
    (hZsEq:S.partition 1=Zs)(hZdEq:D.partition 1=Zd):
    (2*Real.log Zs-Real.log Zd<23/1000)↔
      16*(ell:ℝ)^4*(∫ t in 0..1,((S.density x (γ t)-D.density x' (γ t))*v t).re)<
        23/1000-(2*Real.log Ws-Real.log Wd):=by
  have hvol:Fintype.card X'=2*Fintype.card X:=by rw [hsVol,hdVol];omega
  have H:=twoBox_exact_shape_response S D x x' γ v hγ hv hn hn' hTS hTD hvol
  simp only [hγ0,hγ1,hWsEq,hWdEq,hZsEq,hZdEq,Complex.norm_real,Real.norm_of_nonneg hWs.le,
    Real.norm_of_nonneg hWd.le,Real.norm_of_nonneg hZs.le,Real.norm_of_nonneg hZd.le] at H
  rw [hdVol] at H
  push_cast at H
  constructor <;> intro h <;> linarith only [H,h]

end TruthMines.Results.YangMills4DMassGap.TerminalSignedGas
end
