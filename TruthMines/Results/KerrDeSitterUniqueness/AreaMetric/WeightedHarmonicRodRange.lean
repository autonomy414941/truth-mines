module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WeightedOpenCellMaximum
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.FlatBochner
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Maximum principle for the harmonic twist with singular axis weights.
The excess component is separated from the two axes by continuity.
A small increasing exponential in the vertical coordinate gives strict
positive divergence on that compact component. The horizon weight
vanishes exactly, so the open-cell flux argument handles it without a
regularity assumption on the excess-set boundary. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))

private theorem drift_constant (μ:ℝ)(w:Plane→ℝ)(p:Plane)(b:ℝ):
    drift μ w (fun _=>b) p=0 := by
  unfold drift conformalLaplacian conformalDot dxConformal dyConformal
  have E(v:Plane):directional v (fun _:Plane=>b)=fun _=>0:=funext fun _=>directional_const b
  rw [E,E]
  simp only [directional_const,mul_zero,add_zero,zero_div]

theorem vertical_exponential_drift (μ k:ℝ){W:Plane→ℝ}{p:Plane}
    (hw:DifferentiableAt ℝ W p)(W0:W p≠0)(sx:Real.sin p.1≠0):
    let w:=fun q:Plane=>Real.sin q.1*W q
    drift μ w (fun q=>Real.exp (k*q.2)) p=
      k*Real.exp (k*p.2)*(k+orbitD 1 W p/W p) := by
  let w:=fun q:Plane=>Real.sin q.1*W q
  let f:=fun q:Plane=>Real.exp (k*q.2)
  have fs:ContDiff ℝ ∞ f:=Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)
  have e(t:ℝ):HasDerivAt (fun t=>Real.exp (k*t)) (k*Real.exp (k*t)) t:=by
    simpa only [id_eq,mul_one,mul_comm] using ((hasDerivAt_id t).const_mul k).exp
  have s0(z:Plane):orbitD 0 (fun q:Plane=>q.2) z=0:=by
    unfold orbitD
    change (fderiv ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ) z) _=_
    rw [(ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fderiv]
    rfl
  have s1(z:Plane):orbitD 1 (fun q:Plane=>q.2) z=1:=by
    unfold orbitD
    change (fderiv ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ) z) _=_
    rw [(ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fderiv]
    rfl
  have f0(z:Plane):orbitD 0 f z=0:=by
    have h:=dir_chain (v:=planarBasis 0) ((ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt) (e z.2)
    change orbitD 0 f z=k*f z*orbitD 0 (fun q:Plane=>q.2) z at h
    rw [s0,mul_zero] at h;exact h
  have f1(z:Plane):orbitD 1 f z=k*f z:=by
    have h:=dir_chain (v:=planarBasis 1) ((ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt) (e z.2)
    change orbitD 1 f z=k*f z*orbitD 1 (fun q:Plane=>q.2) z at h
    rw [s1,mul_one] at h;exact h
  have f11:orbitD 1 (orbitD 1 f) p=k*(k*f p):=by
    rw [funext f1]
    have H:=directional_mul_real (planarBasis 1) (a:=fun _:Plane=>k) (differentiableAt_const k)
      (fs.differentiable (by simp) p)
    rw [directional_const,zero_mul,zero_add] at H
    change orbitD 1 (fun x=>k*f x) p=k*orbitD 1 f p at H
    rw [H,f1]
  have sy:orbitD 1 (fun q:Plane=>Real.sin q.1) p=0:=by
    have H:=dir_chain (v:=planarBasis 1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt) (Real.hasDerivAt_sin p.1)
    change orbitD 1 (fun q:Plane=>Real.sin q.1) p=Real.cos p.1*orbitD 1 (fun q:Plane=>q.1) p at H
    have Z:orbitD 1 (fun q:Plane=>q.1) p=0:=by
      unfold orbitD
      change (fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) p) _=_
      rw [(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fderiv]
      rfl
    rw [Z,mul_zero] at H;exact H
  have wy:orbitD 1 w p=Real.sin p.1*orbitD 1 W p:=by
    have H:=directional_mul_real (planarBasis 1) (a:=fun z:Plane=>Real.sin z.1)
      (((Real.contDiff_sin (n:=∞)).comp contDiff_fst).differentiable (by simp) p) hw
    change orbitD 1 w p=orbitD 1 (fun q:Plane=>Real.sin q.1) p*W p+Real.sin p.1*orbitD 1 W p at H
    rw [sy,zero_mul,zero_add] at H;exact H
  unfold drift conformalLaplacian conformalDot dxConformal dyConformal
  change μ⁻¹^2*orbitD 0 (orbitD 0 f) p+orbitD 1 (orbitD 1 f) p+
    (μ⁻¹^2*(orbitD 0 w p*orbitD 0 f p)+orbitD 1 w p*orbitD 1 f p)/w p=k*f p*(k+orbitD 1 W p/W p)
  rw [show orbitD 0 f=fun _=>0 from funext f0,show orbitD 0 (fun _:Plane=>0) p=0 from directional_const 0,
    f11,f1,wy]
  unfold w
  field_simp [sx,W0] <;> ring

theorem weighted_harmonic_rod_range {μ M:ℝ}{W f:Plane→ℝ}
    (fs:ContDiff ℝ ∞ f)
    (Ws:∀p∈Dπ,p.2∈Ioo 0 Real.pi→ContDiffAt ℝ ∞ W p)
    (Wp:∀p∈Dπ,p.2∈Ioo 0 Real.pi→0<W p)
    (harmonic:∀p∈Ωπ,conformalDiv μ (fun q=>Real.sin q.1*W q) f p=0)
    (axes:∀x∈Icc 0 Real.pi,f (x,0)≤M∧f (x,Real.pi)≤M):
    ∀p∈Dπ,f p≤M := by
  intro p hp
  by_contra! bad
  let δ:ℝ:=(f p-M)/4
  have δ0:0<δ:=by dsimp [δ];linarith only [bad]
  let cell: Set Plane:={z|δ/2<f z-M}
  have co:IsOpen cell:=isOpen_lt continuous_const (fs.continuous.sub continuous_const)
  have pc:p∈cell:=by change δ/2<f p-M;dsimp [δ];linarith only [bad]
  let K:=Dπ∩closure cell
  have cp:IsCompact K:=(isCompact_Icc.prod isCompact_Icc : IsCompact Dπ).inter_right isClosed_closure
  have pk:p∈K:=⟨hp,subset_closure pc⟩
  have closed:closure cell⊆{z|δ/2≤f z-M}:=
    closure_minimal (fun z hz=>by change δ/2<f z-M at hz;change δ/2≤f z-M;exact hz.le) (isClosed_le continuous_const (fs.continuous.sub continuous_const))
  have height(z:Plane)(hz:z∈K):z.2∈Ioo 0 Real.pi:=by
    have h:=hz.1.2
    have Δ:=closed hz.2
    constructor
    · rcases eq_or_lt_of_le h.1 with eq|lt
      · exfalso
        have H: z=(z.1,0):=Prod.ext rfl eq.symm
        have L: f z≤M:=by rw [H];exact (axes _ hz.1.1).1
        change δ/2≤f z-M at Δ
        linarith only [Δ,L,δ0]
      · exact lt
    · rcases lt_or_eq_of_le h.2 with h|h
      · exact h
      · exfalso
        have H:z=(z.1,Real.pi):=Prod.ext rfl h
        have L:f z≤M:=by rw [H];exact (axes _ hz.1.1).2
        change δ/2≤f z-M at Δ
        linarith only [Δ,L,δ0]
  let H:=fun z:Plane=>|orbitD 1 W z/W z|
  have HC:ContinuousOn H K:=fun z hz=>
    (((directional_contDiffAt (n:=1) (planarBasis 1) ((Ws z hz.1 (height z hz)).of_le (by simp))).continuousAt).div
      (Ws z hz.1 (height z hz)).continuousAt (Wp z hz.1 (height z hz)).ne').abs.continuousWithinAt
  obtain ⟨zmax,hzmax,maxz⟩:=cp.exists_isMaxOn ⟨p,pk⟩ HC
  let k:=H zmax+1
  have k0:0<k:=add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  let ε:=δ/(4*Real.exp (k*Real.pi))
  have ε0:0<ε:=div_pos δ0 (by positivity)
  let e:=fun z:Plane=>Real.exp (k*z.2)
  let q:=fun z:Plane=>ε*e z+(f z-M)
  let w:=fun z:Plane=>Real.sin z.1*W z
  have es:ContDiff ℝ ∞ e:=Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)
  have qs:ContDiff ℝ ∞ q:=(contDiff_const.mul es).add (fs.sub contDiff_const)
  have wr(z:Plane)(hz:z∈K):ContDiffAt ℝ 1 w z:=
    ((Real.contDiff_sin.comp contDiff_fst).contDiffAt.mul (Ws z hz.1 (height z hz))).of_le (by simp)
  have wz(z:Plane)(hz:z∈Dπ∩cell)(h:z.1=0∨z.1=Real.pi∨z.2=0∨z.2=Real.pi):w z=0:=by
    have ht:=height z ⟨hz.1,subset_closure hz.2⟩
    rcases h with h|h|h|h
    · simp [w,h]
    · simp [w,h,Real.sin_pi]
    · exact (ht.1.ne' h).elim
    · exact (ht.2.ne h).elim
  have wp(z:Plane)(hz:z∈Ωπ):0<w z:=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi hz.1.1 hz.1.2)
      (Wp _ ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩ hz.2)
  have frontier(z:Plane)(hz:z∈Dπ)(zc:z∈closure cell)(zn:z∉cell):q z<δ:=by
    have N:f z-M≤δ/2:=le_of_not_gt zn
    have E:ε*e z≤δ/4:=by
      have H:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.2.2 k0.le)
      calc ε*e z≤ε*Real.exp (k*Real.pi):=mul_le_mul_of_nonneg_left H ε0.le
          _=δ/4:=by unfold ε;field_simp [Real.exp_ne_zero]
    change ε*e z+(f z-M)<δ
    linarith only [E,N,δ0]
  have positive(z:Plane)(hz:z∈Ωπ∩cell)(_ :δ<q z):0<conformalDiv μ w q z:=by
    have zK:z∈K:=⟨⟨Ioo_subset_Icc_self hz.1.1,Ioo_subset_Icc_self hz.1.2⟩,subset_closure hz.2⟩
    have wz0:0<w z:=wp z hz.1
    have fs2:ContDiffAt ℝ 2 f z:=fs.contDiffAt.of_le (by simp)
    have fshift:ContDiffAt ℝ 2 (fun z=>f z-M) z:=fs2.sub contDiffAt_const
    have Hf:=harmonic z hz.1
    change conformalDiv μ w f z=0 at Hf
    rw [div_eq_drift μ ((wr z zK).differentiableAt (by norm_num)) fs2 wz0.ne'] at Hf
    have Fzero:drift μ w f z=0:=(mul_eq_zero.mp Hf).resolve_left wz0.ne'
    have Fshift:drift μ w (fun z=>f z-M) z=0:=by
      have E:=drift_linear μ (-M) w (f:=fun _=>1) contDiffAt_const fs2
      rw [drift_constant,Fzero,mul_zero,add_zero] at E
      rw [show (fun z=>f z-M)=(fun z=>(-M)*1+f z) by funext t;ring]
      exact E
    have qdr:=drift_linear μ ε w (es.contDiffAt.of_le (by simp)) fshift
    rw [Fshift,add_zero] at qdr
    change drift μ w q z=ε*drift μ w e z at qdr
    have expdr:=vertical_exponential_drift μ k ((Ws z zK.1 (height _ zK)).differentiableAt (by simp))
      (Wp z zK.1 (height _ zK)).ne' (Real.sin_pos_of_pos_of_lt_pi hz.1.1.1 hz.1.1.2).ne'
    change drift μ w e z=k*e z*(k+orbitD 1 W z/W z) at expdr
    have B:=maxz zK
    have LB:0<k+orbitD 1 W z/W z:=by
      have C:=neg_le_abs (orbitD 1 W z/W z)
      change |orbitD 1 W z/W z|≤H zmax at B
      unfold k
      linarith only [B,C]
    rw [div_eq_drift μ ((wr z zK).differentiableAt (by norm_num)) (qs.contDiffAt.of_le (by simp)) wz0.ne',qdr,expdr]
    exact mul_pos wz0 (mul_pos ε0 (mul_pos (mul_pos k0 (Real.exp_pos _)) LB))
  have R:=weighted_positive_part_on_cell (μ:=μ) (B:=δ) Real.pi_pos Real.pi_pos co
    (fun z _=>qs.contDiffAt.of_le (by simp)) frontier wr wz wp positive p ⟨hp,pc⟩
  have P:0≤ε*e p:=mul_nonneg ε0.le (Real.exp_nonneg _)
  change ε*e p+(f p-M)≤δ at R
  dsimp [δ] at R
  linarith only [R,P,bad]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
