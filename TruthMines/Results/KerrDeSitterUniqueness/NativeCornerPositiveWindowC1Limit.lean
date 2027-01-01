/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0AllClassC1Limit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerDensityLongWindowSelection
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerTurningStaticLimit
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerTurningStaticLimit
import Mathlib.Tactic

/-! # Genuine compactness of positive-density long windows

The uniform sine bounds at each translated centre give global
two-sided sine bounds for the actual compact limit: the changing
density moment is compared using the genuine positive windows and
the uniform upper bound, not a bound depending on the time offset.
The common subsequence retains the signed density and the actual
regular interior fields. No limiting equation or boundary extension
of the latter fields is asserted here.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The actual limit of the normalized densities on positive long
windows has a global two-sided sine bound. The same constants apply
at every time offset, although the eventual admissibility checks
for a given offset can depend on that offset. -/
theorem nativeCornerD0Normalized_limit_global_sine_of_positive_windows
    {Λ r0 δ B d Mmax dstar:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hdstar:0<dstar)(left north:Bool)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hwin:∀R:ℝ,0≤R→∀ᶠ n in atTop,∀s∈Icc (-R) R,
      dstar≤nativeCornerDensityMoment (S n) (T n) left north r0 (t n+s))
    (v:E₂→ℝ)
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip (-(Real.pi/2)) Real.pi→
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)) v atTop K):
    ∃c>0,∃C≥0,∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→
      c*Real.sin (2*θ)≤v (microscopicEuclidean (s,θ))∧
      v (microscopicEuclidean (s,θ))≤C*Real.sin (2*θ):=by
  obtain ⟨tmin,_,c₀,hc₀,C₀,hC₀,H₀⟩:=nativeCornerD0NormalizedDensity_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax (L:=0) le_rfl left north
  obtain ⟨tup,_,_,_,_,_,U,hU,HU⟩:=nativeCornerDensityMoment_uniform_compare
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  let M:=U+1
  have hM:0<M:=by dsimp [M];linarith
  let c:=dstar/M*c₀
  let C:=M/dstar*C₀
  refine ⟨c,by dsimp [c];positivity,C,by dsimp [C];positivity,?_⟩
  intro s θ hθ
  let z:=microscopicEuclidean (s,θ)
  let D:=fun n u=>nativeCornerDensityMoment (S n) (T n) left north r0 u
  let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
  have hz:z∈nativeCornerStrip (-(Real.pi/2)) Real.pi:=
    ⟨by change -(Real.pi/2)<θ;linarith [Real.pi_pos,hθ.1],
      by change θ<Real.pi;linarith [Real.pi_pos,hθ.2]⟩
  have hsin:0≤Real.sin (2*θ):=Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [hθ.1]) (by linarith [hθ.2])
  have hpoint:Tendsto (fun n=>q n z) atTop (𝓝 (v z)):=by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hlim {z} isCompact_singleton
      (singleton_subset_iff.mpr hz))) ε hε] with n hn
    simpa only [q,dist_comm] using hn z (by simp)
  have hbounds:∀ᶠ n in atTop,c*Real.sin (2*θ)≤q n z∧q n z≤C*Real.sin (2*θ):=by
    filter_upwards [hclass,ht.eventually_ge_atTop tup,ht.eventually_ge_atTop (tup-s),
      ht.eventually_ge_atTop (tmin-s),hwin |s| (abs_nonneg s)] with n hn htc hts ht0 hwd
    have hDlo:dstar≤D n (t n):=by simpa using hwd 0 ⟨neg_nonpos.mpr (abs_nonneg s),abs_nonneg s⟩
    have hDshift:dstar≤D n (t n+s):=hwd s ⟨neg_abs_le s,le_abs_self s⟩
    have hcD:0<D n (t n):=hdstar.trans_le hDlo
    have hsD:0<D n (t n+s):=hdstar.trans_le hDshift
    have hDu:D n (t n)≤M:=((HU (S n) (T n) (t n) htc hn.1 hn.2.1 hn.2.2.1 hn.2.2.2).2.2).trans
      (by dsimp [M];linarith)
    have hDsu:D n (t n+s)≤M:=((HU (S n) (T n) (t n+s) (by linarith) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2).2.2).trans
      (by dsimp [M];linarith)
    let j:=D n (t n+s)/D n (t n)
    have hj:0≤j:=div_nonneg hsD.le hcD.le
    have hjl:dstar/M≤j:=by
      apply (le_div_iff₀ hcD).2
      calc
        dstar/M*D n (t n)≤dstar/M*M:=mul_le_mul_of_nonneg_left hDu (by positivity)
        _=dstar:=div_mul_cancel₀ _ hM.ne'
        _≤_:=hDshift
    have hju:j≤M/dstar:=by
      apply (div_le_iff₀ hcD).2
      calc
        D n (t n+s)≤M:=hDsu
        _=M/dstar*dstar:=(div_mul_cancel₀ _ hdstar.ne').symm
        _≤M/dstar*D n (t n):=mul_le_mul_of_nonneg_left hDlo (by positivity)
    let u:=nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n+s) (microscopicEuclidean (0,θ))
    have Hu: c₀*Real.sin (2*θ)≤u∧u≤C₀*Real.sin (2*θ):=by
      have H:=(H₀ (S n) (T n) (t n+s) (by linarith) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2).2 0
        (by simp) θ hθ
      exact ⟨H.1,H.2.1⟩
    have he:q n z=j*u:=by
      dsimp [q,z,j,u]
      rw [nativeCornerD0NormalizedDensity_eval,nativeCornerD0NormalizedDensity_eval,add_zero]
      change _ / D n (t n)=D n (t n+s)/D n (t n)*(_/D n (t n+s))
      field_simp [hcD.ne',hsD.ne'] <;> ring
    rw [he]
    constructor
    · calc
        c*Real.sin (2*θ)=dstar/M*(c₀*Real.sin (2*θ)):=by dsimp [c];ring
        _≤j*(c₀*Real.sin (2*θ)):=mul_le_mul_of_nonneg_right hjl (mul_nonneg hc₀.le hsin)
        _≤j*u:=mul_le_mul_of_nonneg_left Hu.1 hj
    · calc
        j*u≤j*(C₀*Real.sin (2*θ)):=mul_le_mul_of_nonneg_left Hu.2 hj
        _≤M/dstar*(C₀*Real.sin (2*θ)):=mul_le_mul_of_nonneg_right hju (mul_nonneg hC₀ hsin)
        _=C*Real.sin (2*θ):=by dsimp [C];ring
  exact ⟨ge_of_tendsto hpoint (hbounds.mono fun n hn=>hn.1),
    le_of_tendsto hpoint (hbounds.mono fun n hn=>hn.2)⟩

/-- Explicit failure of the long positive-window exclusion yields
a genuine simultaneous C1 limit on the signed density strip and
the principal interior strip for the two other fields. All the
actual class, centre moment, and long-window information persists. -/
theorem nativeCornerD0Normalized_positive_window_C1_limit
    {Λ r0 δ B d Mmax dstar:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hdstar:0<dstar)(left north:Bool)(Tstar:ℝ)
    (hfail:∀L:ℝ,0<L→∃(S:Space)(T:GlobalTwist S)(a:ℝ),Tstar≤a∧
      S.Λ=Λ∧r0≤S.μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)∧
      nativePolarNormalization S T r0 δ B d≤Mmax∧
      ∀t∈Icc a (a+2*L),dstar≤nativeCornerDensityMoment S T left north r0 t):
    let U:=nativeCornerStrip 0 (Real.pi/2)
    let V:=nativeCornerStrip (-(Real.pi/2)) Real.pi
    ∃Dstar≥dstar,0<Dstar∧∃(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ),
      (∀n,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
        (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
        nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)∧
      Tendsto t atTop atTop∧
      Tendsto (fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 Dstar)∧
      (∀R:ℝ,0≤R→∀ᶠ n in atTop,∀s∈Icc (-R) R,
        dstar≤nativeCornerDensityMoment (S n) (T n) left north r0 (t n+s))∧
      ∃v p σ:E₂→ℝ, ContDiffOn ℝ 1 v V∧ContDiffOn ℝ 1 p U∧ContDiffOn ℝ 1 σ U∧
        (∀z∈U,0<v z)∧
        (∀s:ℝ,v (microscopicEuclidean (s,0))=0∧v (microscopicEuclidean (s,Real.pi/2))=0)∧
        (∀z∈U,∃r>0,closedBall z r⊆U∧∃Cq Cp Cσ:ℝ≥0,
          HolderOnWith Cq (1/3:ℝ≥0) (fderiv ℝ v) (closedBall z r)∧
          HolderOnWith Cp (1/3:ℝ≥0) (fderiv ℝ p) (closedBall z r)∧
          HolderOnWith Cσ (1/3:ℝ≥0) (fderiv ℝ σ) (closedBall z r))∧
        (∀K:Set E₂,IsCompact K→K⊆V→
          let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
          TendstoUniformlyOn q v atTop K∧
          TendstoUniformlyOn (fun n=>fderiv ℝ (q n)) (fderiv ℝ v) atTop K)∧
        (∀K:Set E₂,IsCompact K→K⊆U→
          let P:=fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)
          let sConf:=fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)
          TendstoUniformlyOn P p atTop K∧
          TendstoUniformlyOn (fun n=>fderiv ℝ (P n)) (fderiv ℝ p) atTop K∧
          TendstoUniformlyOn sConf σ atTop K∧
          TendstoUniformlyOn (fun n=>fderiv ℝ (sConf n)) (fderiv ℝ σ) atTop K)∧
        ∃c>0,∃C≥0,∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→
          c*Real.sin (2*θ)≤v (microscopicEuclidean (s,θ))∧
          v (microscopicEuclidean (s,θ))≤C*Real.sin (2*θ):=by
  intro U V
  have hUV:U⊆V:=by
    intro z hz
    have H:0<z 1∧z 1<Real.pi/2:=hz
    exact ⟨by linarith [H.1,Real.pi_pos],by linarith [H.2,Real.pi_pos]⟩
  obtain ⟨M,hM,Dstar,hDb,hDp,S,T,t,hclass,hstart,ht,hD,hwindow,hwin⟩:=
    nativeCornerDensityMoment_long_positive_window_sequence hΛ hr hry hrδ hδ hδπ hB hd hMmax
      hdstar left north Tstar hfail
  obtain ⟨ψ₀,hψ₀,v,g,hv,hg,hvg,hHv,hlimv⟩:=
    nativeCornerD0Normalized_C1_subsequence hΛ hr hry hrδ hδ hδπ hB hd hMmax
      left north S T t ht (Eventually.of_forall hclass)
  obtain ⟨ψ₁,hψ₁,p,σ,j,k,hp,hj,hpj,hσ,hk,hσk,hHp,hHσ,hlimP⟩:=
    nativeCornerD0Normalized_PSigma_C1_subsequence hΛ hr hry hrδ hδ hδπ hB hd hMmax
      left north (fun n=>S (ψ₀ n)) (fun n=>T (ψ₀ n)) (fun n=>t (ψ₀ n))
      (ht.comp hψ₀.tendsto_atTop) (Eventually.of_forall fun n=>hclass (ψ₀ n))
  let ψ:=fun n=>ψ₀ (ψ₁ n)
  have hψ:StrictMono ψ:=hψ₀.comp hψ₁
  let S' := fun n=>S (ψ n)
  let T' := fun n=>T (ψ n)
  let t' := fun n=>t (ψ n)
  have ht':Tendsto t' atTop atTop:=ht.comp hψ.tendsto_atTop
  have hwin':∀R:ℝ,0≤R→∀ᶠ n in atTop,∀s∈Icc (-R) R,
      dstar≤nativeCornerDensityMoment (S' n) (T' n) left north r0 (t' n+s):=
    fun R hR=>hψ.tendsto_atTop.eventually (hwin R hR)
  have hlimq:∀K:Set E₂,IsCompact K→K⊆V→
      let q:=fun n=>nativeCornerD0NormalizedDensity (S' n) (T' n) left north r0 (t' n)
      TendstoUniformlyOn q v atTop K∧TendstoUniformlyOn (fun n=>fderiv ℝ (q n)) (fderiv ℝ v) atTop K:=by
    intro K hK hKV q
    have H:=hlimv K hK hKV
    exact ⟨corner_uniform_reindex H.1 ψ₁ hψ₁,
      corner_uniform_congr_target (corner_uniform_reindex H.2 ψ₁ hψ₁)
        (fun z hz=>(hvg z (hKV hz)).fderiv.symm)⟩
  have hlimp:∀K:Set E₂,IsCompact K→K⊆U→
      let P:=fun n=>nativeCornerD0NormalizedP (S' n) (T' n) left north r0 (t' n)
      let sConf:=fun n=>nativeCornerD0NormalizedSigma (S' n) (T' n) left north r0 (t' n)
      TendstoUniformlyOn P p atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (P n)) (fderiv ℝ p) atTop K∧
      TendstoUniformlyOn sConf σ atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (sConf n)) (fderiv ℝ σ) atTop K:=by
    intro K hK hKU P sConf
    have H:=hlimP K hK hKU
    exact ⟨H.1,corner_uniform_congr_target H.2.1 (fun z hz=>(hpj z (hKU hz)).fderiv.symm),
      H.2.2.1,corner_uniform_congr_target H.2.2.2 (fun z hz=>(hσk z (hKU hz)).fderiv.symm)⟩
  obtain ⟨c,hc,C,hC,Hsin⟩:=nativeCornerD0Normalized_limit_global_sine_of_positive_windows
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar left north S' T' t' ht'
      (Eventually.of_forall fun n=>hclass (ψ n)) hwin' v (fun K hK hKV=>(hlimq K hK hKV).1)
  have hpos:∀z∈U,0<v z:=by
    intro z hz
    have E:microscopicEuclidean (z 0,z 1)=z:=by rw [←euclideanPlane_apply z,microscopicEuclidean_leftInv]
    have H:= (Hsin (z 0) (z 1) ⟨hz.1.le,hz.2.le⟩).1
    rw [E] at H
    exact (mul_pos hc (Real.sin_pos_of_pos_of_lt_pi (by linarith [hz.1]) (by linarith [hz.2]))).trans_le H
  have hedge:∀s:ℝ,v (microscopicEuclidean (s,0))=0∧v (microscopicEuclidean (s,Real.pi/2))=0:=by
    intro s
    have H0:=Hsin s 0 ⟨le_rfl,by positivity⟩
    have H1:=Hsin s (Real.pi/2) ⟨by positivity,le_rfl⟩
    simp only [mul_zero,Real.sin_zero] at H0
    simp only [show 2*(Real.pi/2)=Real.pi by ring,Real.sin_pi,mul_zero] at H1
    exact ⟨le_antisymm H0.2 H0.1,le_antisymm H1.2 H1.1⟩
  have hHolder:∀z∈U,∃r>0,closedBall z r⊆U∧∃Cq Cp Cσ:ℝ≥0,
      HolderOnWith Cq (1/3:ℝ≥0) (fderiv ℝ v) (closedBall z r)∧
      HolderOnWith Cp (1/3:ℝ≥0) (fderiv ℝ p) (closedBall z r)∧
      HolderOnWith Cσ (1/3:ℝ≥0) (fderiv ℝ σ) (closedBall z r):=by
    intro z hz
    obtain ⟨r,hr',hrU,Cq,Hq⟩:=hHv z (hUV hz)
    obtain ⟨s,hs',hsU,Cp,HP⟩:=hHp z hz
    obtain ⟨a,ha',haU,Cσ,HΣ⟩:=hHσ z hz
    let ρ:=min r (min s a)
    have hr₀:ρ≤r:=min_le_left _ _
    have hs₀:ρ≤s:=(min_le_right _ _).trans (min_le_left _ _)
    have ha₀:ρ≤a:=(min_le_right _ _).trans (min_le_right _ _)
    refine ⟨ρ,lt_min hr' (lt_min hs' ha'),(closedBall_subset_closedBall hs₀).trans hsU,Cq,Cp,Cσ,?_,?_,?_⟩
    · intro x hx y hy
      rw [(hvg x (hrU (closedBall_subset_closedBall hr₀ hx))).fderiv,
        (hvg y (hrU (closedBall_subset_closedBall hr₀ hy))).fderiv]
      exact Hq x (closedBall_subset_closedBall hr₀ hx) y (closedBall_subset_closedBall hr₀ hy)
    · intro x hx y hy
      rw [(hpj x (hsU (closedBall_subset_closedBall hs₀ hx))).fderiv,
        (hpj y (hsU (closedBall_subset_closedBall hs₀ hy))).fderiv]
      exact HP x (closedBall_subset_closedBall hs₀ hx) y (closedBall_subset_closedBall hs₀ hy)
    · intro x hx y hy
      rw [(hσk x (haU (closedBall_subset_closedBall ha₀ hx))).fderiv,
        (hσk y (haU (closedBall_subset_closedBall ha₀ hy))).fderiv]
      exact HΣ x (closedBall_subset_closedBall ha₀ hx) y (closedBall_subset_closedBall ha₀ hy)
  exact ⟨Dstar,hDb.1,hDp,S',T',t',fun n=>hclass (ψ n),ht',hD.comp hψ.tendsto_atTop,hwin',
    v,p,σ,hv,hp,hσ,hpos,hedge,hHolder,hlimq,hlimp,c,hc,C,hC,Hsin⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end

