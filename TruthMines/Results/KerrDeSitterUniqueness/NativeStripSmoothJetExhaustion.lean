/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerHolderC1StripExhaustion
public import TruthMines.Core.Analysis.HolderSpaces.CompactExtension
public import TruthMines.Core.Analysis.HolderSpaces.CompactJets
import Mathlib.Tactic

/-! # All-order pointed compactness on a signed strip

On each disk, localize by a fixed smooth cutoff with the same germ
on a smaller disk. The literal derivative bounds give a common
bounded Hölder ball of any prescribed finite order. The existing
compact jet theorem and nested diagonal extraction then produce
compatible actual smooth limits on every compact subset of the strip.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 350000
open Set Filter Metric Function
open scoped Topology ContDiff NNReal BoundedContinuousFunction
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem uniform_values_of_zero_jet {q:ℕ→E₂→ℝ}{v:E₂→ℝ}{K:Set E₂}
    (h:TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ 0 (q n))
      (iteratedFDeriv ℝ 0 v) atTop K):TendstoUniformlyOn q v atTop K:=by
  let L:=continuousMultilinearCurryFin0 ℝ E₂ ℝ
  have H:=L.isometry.uniformContinuous.comp_tendstoUniformlyOn h
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,L,
    LinearIsometryEquiv.apply_symm_apply] using H

private theorem smooth_disk_finite_jet_subseq (q:ℕ→E₂→ℝ)(c:E₂)
    {R:ℝ}(hR:0<R)(m:ℕ)(hq:∀n,ContDiff ℝ ∞ (q n))
    (hcap:∃M≥0,∀ᶠ n in atTop,∀ k≤m+1,∀z∈closedBall c (3*R),
       ‖iteratedFDeriv ℝ k (q n) z‖≤M):
    ∃ψ:ℕ→ℕ,StrictMono ψ∧∃v:E₂→ℝ,ContDiff ℝ m v∧
      TendstoUniformlyOn (fun n=>q (ψ n)) v atTop (closedBall c (2*R))∧
      ∀k≤m,TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ k (q (ψ n)))
        (iteratedFDeriv ℝ k v) atTop (closedBall c (2*R)):=by
  classical
  obtain ⟨χ,hχ,hχc,hχs,hone⟩:=exists_compact_neighborhood_cutoff
    (isCompact_closedBall c (2*R)) (isOpen_ball (x:=c) (ε:=3*R))
    (closedBall_subset_ball (by linarith : 2*R<3*R))
  obtain ⟨M,hM,hMcap⟩:=hcap
  obtain ⟨N,hN⟩:=eventually_atTop.1 hMcap
  let shift:ℕ→ℕ:=fun n=>N+n
  have hshift:StrictMono shift:=fun a b hab=>Nat.add_lt_add_left hab _
  let K:=closedBall c (3*R)
  let g:ℕ→E₂→ℝ:=fun n z=>χ z*q (shift n) z
  have hg(n:ℕ):ContDiff ℝ ∞ (g n):=hχ.mul (hq (shift n))
  have hgs(n:ℕ):tsupport (g n)⊆K:=
    tsupport_mul_subset_left.trans (hχs.trans ball_subset_closedBall)
  have hz(n k:ℕ){z:E₂}(h:z∉K):iteratedFDeriv ℝ k (g n) z=0:=
    image_eq_zero_of_notMem_tsupport (fun e=>h (hgs n (tsupport_iteratedFDeriv_subset _ e)))
  obtain ⟨B,hB,hBcap⟩:=hχc.exists_bound_iteratedFDeriv hχ (m+1)
  let C:ℝ≥0:=((2:ℝ)^(m+1)*B*M).toNNReal
  have hC: (C:ℝ)= (2:ℝ)^(m+1)*B*M:=Real.coe_toNNReal _ (by positivity)
  have hb(n k:ℕ)(hk:k≤m+1)(z:E₂):‖iteratedFDeriv ℝ k (g n) z‖≤C:=by
    by_cases h:z∈K
    · refine (norm_iteratedFDeriv_mul_le hχ (hq (shift n)) z (by simp : (k:ℕ∞ω)≤∞)).trans ?_
      calc
        _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i:ℝ)*(B*M) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi':i≤k:=by simpa using hi
          have h1:=hBcap i (hi'.trans hk) z
          have h2:=hN (shift n) (Nat.le_add_right N n) (k-i) ((Nat.sub_le _ _).trans hk) z h
          rw [mul_assoc]
          gcongr
        _ = (2:ℝ)^k*(B*M) := by
          rw [←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow]
          norm_num
        _ ≤ C := by
          rw [hC,mul_assoc]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk) (mul_nonneg hB hM)
    · rw [hz n k h,norm_zero]
      exact C.coe_nonneg
  have hL(n:ℕ):LipschitzWith C (iteratedFDeriv ℝ m (g n)):=by
    have hs:ContDiff ℝ (m+1:ℕ) (g n):=(hg n).of_le (by simp)
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜:=ℝ)
      (hs.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m))
    intro z
    rw [←NNReal.coe_le_coe,coe_nnnorm,fderiv_iteratedFDeriv,Function.comp_apply,LinearIsometryEquiv.norm_map]
    exact hb n (m+1) le_rfl z
  have hH(n:ℕ):HolderWith (2*C) (1/2:ℝ≥0) (iteratedFDeriv ℝ m (g n)):=
    BoundedHolder.holderWith_of_lipschitz_bounded (hL n) (hb n m (Nat.le_succ m)) (by norm_num)
  have hJ(n:ℕ):∀ k≤m,∀ z:E₂,‖iteratedFDeriv ℝ k (g n) z‖≤(2*C:ℝ≥0):=by
    intro k hk z
    exact (hb n k (hk.trans (Nat.le_succ m)) z).trans (by push_cast;linarith [C.coe_nonneg])
  let G(n:ℕ):BoundedHolder E₂ ℝ m (1/2:ℝ≥0):=
    BoundedHolder.ofBound (g n) ((hg n).of_le (by simp)) (2*C) (hJ n) (hH n)
  have hG(n:ℕ):(G n:E₂→ℝ)=g n:=BoundedHolder.coe_ofBound _ _ _ _ _
  have hGn(n:ℕ):‖G n‖≤(2*C:ℝ≥0):=BoundedHolder.norm_ofBound_le _ _ _ _ _
  have hreduce(a b:ℕ)(j:Fin (m+1))(z:E₂):
      ∃y∈K,dist ((G a).val.1 j z) ((G b).val.1 j z)≤
        dist ((G a).val.1 j y) ((G b).val.1 j y):=by
    by_cases h:z∈K
    · exact ⟨z,h,le_rfl⟩
    · refine ⟨c,mem_closedBall_self (by positivity),?_⟩
      rw [←(G a).iteratedFDeriv_eq_jet,←(G b).iteratedFDeriv_eq_jet,hG,hG,
        hz a j.val h,hz b j.val h,dist_self]
      exact dist_nonneg
  obtain ⟨v,φ,hφ,_,hlim⟩:=exists_subseq_uniformJets (by norm_num : 0<(1/2:ℝ≥0))
    (by norm_num) G (2*C) hGn K (isCompact_closedBall _ _) hreduce
  have hlim'(k:ℕ)(hk:k≤m):
      TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ k (q (shift (φ n))))
      (iteratedFDeriv ℝ k (v:E₂→ℝ)) atTop (closedBall c (2*R)):=by
    let j:Fin (m+1):=⟨k,by omega⟩
    have H:=BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hlim j)
    rw [Metric.tendstoUniformly_iff] at H
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [H ε hε] with n hn z hz
    have hE:g (φ n)=ᶠ[𝓝 z] q (shift (φ n)):=by
      filter_upwards [hone z hz] with y hy
      simp [g,hy]
    have hD:iteratedFDeriv ℝ k (g (φ n)) z=iteratedFDeriv ℝ k (q (shift (φ n))) z:=
      (hE.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds
    have E:=hn z
    rw [←v.iteratedFDeriv_eq_jet,←(G (φ n)).iteratedFDeriv_eq_jet,hG] at E
    change dist (iteratedFDeriv ℝ k (v:E₂→ℝ) z) (iteratedFDeriv ℝ k (g (φ n)) z)<ε at E
    rwa [hD] at E
  exact ⟨shift∘φ,hshift.comp hφ,v,v.contDiff,
    uniform_values_of_zero_jet (hlim' 0 (Nat.zero_le _)),hlim'⟩

/-- All actual derivatives on compact subsets share a single strictly
increasing subsequence. The scalar family is finite and nonempty.
No local PDE estimate is supplied by the extraction. -/
theorem exists_smooth_jet_strip_exhaustion {l u:ℝ}(hlu:l<u)
    {ι:Type*}[Finite ι][Nonempty ι](q:ℕ→ι→E₂→ℝ)
    (hq:∀ n i,ContDiff ℝ ∞ (q n i))
    (hcap:∀ (i:ι)(m:ℕ)(K:Set E₂),IsCompact K→K⊆nativeCornerStrip l u→
      ∃M≥0,∀ᶠ n in atTop,∀k≤m,∀z∈K,‖iteratedFDeriv ℝ k (q n i) z‖≤M):
    ∃ψ:ℕ→ℕ,StrictMono ψ∧∃v:ι→E₂→ℝ,
      (∀i,ContDiffOn ℝ ∞ (v i) (nativeCornerStrip l u))∧
      ∀i (K:Set E₂),IsCompact K→K⊆nativeCornerStrip l u→
        TendstoUniformlyOn (fun n=>q (ψ n) i) (v i) atTop K∧
        ∀k:ℕ,TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ k (q (ψ n) i))
          (iteratedFDeriv ℝ k (v i)) atTop K:=by
  classical
  obtain ⟨D⟩:=exists_nativeCornerStripDiskCover hlu
  let K(j:ℕ):Set E₂:=closedBall (D.center j) (2*D.radius j)
  have hsub(j:ℕ):closedBall (D.center j) (3*D.radius j)⊆nativeCornerStrip l u:=
    (closedBall_subset_closedBall (by linarith [D.positive j])).trans (D.closedBall_four_subset j)
  let P(a:ι×ℕ×ℕ)(f:ℕ→ℕ):Prop :=
    ∃v:E₂→ℝ,ContDiff ℝ a.2.2 v ∧ TendstoUniformlyOn (fun n=>q (f n) a.1) v atTop (K a.2.1) ∧
      ∀k≤a.2.2,TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ k (q (f n) a.1))
        (iteratedFDeriv ℝ k v) atTop (K a.2.1)
  obtain ⟨e,he⟩:=exists_surjective_nat (ι×ℕ×ℕ)
  have hP(a:ℕ)(f:ℕ→ℕ)(hf:StrictMono f):∃g:ℕ→ℕ,StrictMono g∧P (e a) (f∘g):=by
    obtain ⟨M,hM,h⟩:=hcap (e a).1 ((e a).2.2+1) _ (isCompact_closedBall _ _) (hsub (e a).2.1)
    exact smooth_disk_finite_jet_subseq (fun n=>q (f n) (e a).1)
      (D.center (e a).2.1) (D.positive _) (e a).2.2 (fun n=>hq _ _)
      ⟨M,hM,hf.tendsto_atTop.eventually h⟩
  obtain ⟨ψ,hψ,hdiag⟩:=exists_harmonic_diagonal (fun a f=>P (e a) f) hP
  have hloc(i:ι)(j m:ℕ):∃v:E₂→ℝ,ContDiff ℝ m v∧
      TendstoUniformlyOn (fun n=>q (ψ n) i) v atTop (K j)∧
      ∀k≤m,TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ k (q (ψ n) i))
        (iteratedFDeriv ℝ k v) atTop (K j):=by
    obtain ⟨a,ha⟩:=he (i,j,m)
    obtain ⟨f,hf,h,hfsub⟩:=hdiag a
    rw [ha] at h
    obtain ⟨v,hv,hval,hgrad⟩:=h
    exact ⟨v,hv,harmonic_diagonal_uniform (fun n=>q n i) hf hψ hfsub hval,
      fun k hk=>harmonic_diagonal_uniform (fun n=>iteratedFDeriv ℝ k (q n i)) hf hψ hfsub (hgrad k hk)⟩
  choose v hv hval hgrad using hloc
  have hagree(i:ι)(j m j' m':ℕ)(z:E₂)(h:z∈K j)(h':z∈K j'):
      v i j m z=v i j' m' z:=
    tendsto_nhds_unique ((hval i j m).tendsto_at h) ((hval i j' m').tendsto_at h')
  let V(i:ι)(z:E₂):ℝ:=if h:∃j,z∈K j then v i (Classical.choose h) 0 z else 0
  have hglue(i:ι)(j m:ℕ):EqOn (V i) (v i j m) (K j):=by
    intro z hz
    have h:∃a,z∈K a:=⟨j,hz⟩
    dsimp only [V]
    rw [dite_eq_left h]
    exact hagree i _ _ j m z (Classical.choose_spec h) hz
  have hsmall(j:ℕ):closedBall (D.center j) (D.radius j)⊆K j:=
    closedBall_subset_closedBall (by linarith [D.positive j])
  have hCD(i:ι):ContDiffOn ℝ ∞ (V i) (nativeCornerStrip l u):=by
    apply contDiffOn_infty.mpr
    intro m
    rw [←D.union_eq]
    apply ContDiffOn.iUnion_of_isOpen _ (fun _=>isOpen_ball)
    intro j
    exact (hv i j m).contDiffOn.congr
      (fun z hz=>hglue i j m (hsmall j (ball_subset_closedBall hz)))
  refine ⟨ψ,hψ,V,hCD,?_⟩
  intro i A hA hAU
  constructor
  · apply D.uniform_on_compact _ _ _ hA hAU
    intro j
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hval i j 0) ε hε] with n hn z hz
    rw [hglue i j 0 (hsmall j hz)]
    exact hn z (hsmall j hz)
  · intro k
    apply D.uniform_on_compact _ _ _ hA hAU
    intro j
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hgrad i j k k le_rfl) ε hε] with n hn z hz
    have heq:V i=ᶠ[𝓝 z] v i j k:=by
      have hz':z∈ball (D.center j) (2*D.radius j):=
        closedBall_subset_ball (by linarith [D.positive j]) hz
      filter_upwards [isOpen_ball.mem_nhds hz'] with y hy
      exact hglue i j k (ball_subset_closedBall hy)
    rw [(heq.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds]
    exact hn z (hsmall j hz)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
