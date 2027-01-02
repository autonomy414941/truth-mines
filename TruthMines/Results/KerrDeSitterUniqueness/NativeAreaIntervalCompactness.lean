/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripLipschitz
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHarmonicDiagonal
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Tactic

/-! # Countable compactness on the actual normalized interior interval

Each fixed truncated parameter interval is compact. Uniform
Lipschitz and range bounds give ordinary Arzelà--Ascoli there.
The existing countable diagonal theorem and uniqueness of actual
pointwise limits glue the local limits. No property of weighted
metric lengths is used or claimed.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Topology NNReal BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

def areaInteriorInterval (τ:ℝ):Set AreaUnitInterval:=
  {s|s.val∈Icc τ (1-τ)}

private theorem areaInteriorInterval_compact (τ:ℝ):IsCompact (areaInteriorInterval τ):=by
  let : CompactSpace AreaUnitInterval:=isCompact_iff_compactSpace.mp isCompact_Icc
  exact (isClosed_Icc.preimage continuous_subtype_val).isCompact

private theorem areaInteriorInterval_anti {τ σ:ℝ}(h:τ≤σ):
    areaInteriorInterval σ⊆areaInteriorInterval τ:=
  fun _ hs=>⟨h.trans hs.1,hs.2.trans (sub_le_sub_left h 1)⟩

private theorem area_local_lipschitz_subseq (q:ℕ→AreaUnitInterval→OrbitPlane)
    {τ L M:ℝ}(hL:0≤L)(_hM:0≤M)
    (hlip:∀n s t,s∈areaInteriorInterval τ→t∈areaInteriorInterval τ→
      dist (q n s) (q n t)≤L*|s.val-t.val|)
    (hmass:∀n s,s∈areaInteriorInterval τ→‖q n s‖≤M):
    ∃ψ:ℕ→ℕ,StrictMono ψ∧∃v:AreaUnitInterval→OrbitPlane,
      TendstoUniformlyOn (fun n=>q (ψ n)) v atTop (areaInteriorInterval τ):=by
  classical
  let K:=areaInteriorInterval τ
  let : CompactSpace K:=isCompact_iff_compactSpace.mp (areaInteriorInterval_compact τ)
  have hc(n:ℕ):ContinuousOn (q n) K:=by
    have h : LipschitzOnWith ⟨L,hL⟩ (q n) K:=
      LipschitzOnWith.of_dist_le_mul (fun s hs t ht=>by
        change dist (q n s) (q n t) ≤ L * dist s t
        simpa only [Subtype.dist_eq,Real.dist_eq] using hlip n s t hs ht)
    exact h.continuousOn
  let F₀(n:ℕ):C(K,OrbitPlane):=⟨fun s=>q n s,(hc n).domRestrict⟩
  let F(n:ℕ):K→ᵇOrbitPlane:=BoundedContinuousFunction.mkOfCompact (F₀ n)
  let A:Set (K→ᵇOrbitPlane):=range F
  have hrange:∀f:K→ᵇOrbitPlane,∀x:K,f∈A→f x∈closedBall 0 M:=by
    intro f x hf
    obtain ⟨n,rfl⟩:=hf
    change q n x.val∈closedBall 0 M
    rw [mem_closedBall,dist_zero_right]
    exact hmass n x.val x.property
  have hequi:Equicontinuous ((↑):A→K→OrbitPlane):=by
    apply UniformEquicontinuous.equicontinuous
    apply (Filter.HasBasis.uniformEquicontinuous_iff (Metric.uniformity_basis_dist (α:=K))
      (Metric.uniformity_basis_dist (α:=OrbitPlane))).2
    intro ε he
    refine ⟨ε/(L+1),by positivity,?_⟩
    intro x y hxy a
    obtain ⟨n,hn⟩:=a.property
    change dist (a.val x) (a.val y)<ε
    rw [←hn]
    change dist (q n x.val) (q n y.val)<ε
    have H:=hlip n x.val y.val x.property y.property
    have E:|x.val.val-y.val.val|=dist x y:=by simp only [Subtype.dist_eq,Real.dist_eq]
    rw [E] at H
    have V:(L+1)*dist x y<ε:=by
      have HH:dist x y*(L+1)<ε:=(lt_div_iff₀ (by positivity)).mp hxy
      linarith
    nlinarith only [H,V,dist_nonneg (x:=x) (y:=y)]
  have H:=BoundedContinuousFunction.arzela_ascoli (closedBall (0:OrbitPlane) M)
    (isCompact_closedBall _ _) A hrange hequi
  obtain ⟨v,_,ψ,hψ,hlim⟩:=H.tendsto_subseq (x:=F) (fun n=>subset_closure (mem_range_self n))
  let u:AreaUnitInterval→OrbitPlane:=fun s=>if hs:s∈K then v ⟨s,hs⟩ else 0
  refine ⟨ψ,hψ,u,?_⟩
  have HU:=BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  rw [Metric.tendstoUniformly_iff] at HU
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [HU ε he] with n hn s hs
  have U:u s=v ⟨s,hs⟩:=dite_eq_left hs
  rw [U]
  exact hn ⟨s,hs⟩

/-- One common increasing subsequence and locally uniform limit on
the whole open normalized interval from the genuine uniform
Lipschitz and range estimates on each compact interior interval. -/
theorem area_unitInterval_local_uniform_subsequence
    (q:ℕ→AreaUnitInterval→OrbitPlane)
    (hlocal:∀τ:ℝ,0<τ→τ<1/2→∃L≥0,∃M≥0,
      (∀n s t,s∈areaInteriorInterval τ→t∈areaInteriorInterval τ→
        dist (q n s) (q n t)≤L*|s.val-t.val|)∧
      ∀n s,s∈areaInteriorInterval τ→‖q n s‖≤M):
    ∃ψ:ℕ→ℕ,StrictMono ψ∧∃v:AreaUnitInterval→OrbitPlane,
      ∀τ:ℝ,0<τ→τ<1/2→
        TendstoUniformlyOn (fun n=>q (ψ n)) v atTop (areaInteriorInterval τ)∧
        ∃L≥0,∀s t,s∈areaInteriorInterval τ→t∈areaInteriorInterval τ→
          dist (v s) (v t)≤L*|s.val-t.val|:=by
  classical
  let r:ℕ→ℝ:=fun m=>1/((m:ℝ)+3)
  have rpos(m:ℕ):0<r m:=by unfold r;positivity
  have rsmall(m:ℕ):r m<1/2:=by
    unfold r
    apply (div_lt_iff₀ (by positivity)).2
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have ranti:Antitone r:=by
    intro a b hab
    unfold r
    apply one_div_le_one_div_of_le (by positivity)
    have H:(a:ℝ)≤b:=by exact_mod_cast hab
    linarith
  let K(m:ℕ):Set AreaUnitInterval:=areaInteriorInterval (r m)
  have mono:Monotone K:=fun m n h=>areaInteriorInterval_anti (ranti h)
  let P:ℕ→(ℕ→ℕ)→Prop:=fun m f=>
    ∃v:AreaUnitInterval→OrbitPlane,TendstoUniformlyOn (fun n=>q (f n)) v atTop (K m)
  have hP(m:ℕ)(f:ℕ→ℕ)(_hf:StrictMono f):∃g:ℕ→ℕ,StrictMono g∧P m (f∘g):=by
    obtain ⟨L,hL,M,hM,hl,hm⟩:=hlocal (r m) (rpos m) (rsmall m)
    exact area_local_lipschitz_subseq (q∘f) hL hM
      (fun n=>hl (f n)) (fun n=>hm (f n))
  obtain ⟨ψ,hψ,hLoc⟩:=LocalDisk.exists_harmonic_diagonal P hP
  choose f hf hv hsub using hLoc
  choose v hV using hv
  have hU(m:ℕ):TendstoUniformlyOn (fun n=>q (ψ n)) (v m) atTop (K m):=by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    obtain ⟨k,hk⟩:=eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp (hV m) ε he)
    have hp:∀ᶠ n in atTop,f m k≤ψ n:=hψ.tendsto_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [hsub m,hp] with n hn hg x hx
    obtain ⟨i,hi⟩:=hn
    have hki : k ≤ i := by
      by_contra! H
      have ht:=hf m H
      rw [hi] at ht
      exact (not_lt_of_ge hg) ht
    rw [←hi]
    exact hk i hki x hx
  have agree(m n:ℕ)(hmn:m≤n):EqOn (v m) (v n) (K m):=
    fun s hs=>tendsto_nhds_unique ((hU m).tendsto_at hs) ((hU n).tendsto_at (mono hmn hs))
  have shrink(τ:ℝ)(hτ:0<τ):∃m:ℕ,r m≤τ:=by
    obtain ⟨m,hm⟩:=exists_nat_gt (1/τ)
    refine ⟨m,?_⟩
    apply (div_le_iff₀ (by positivity)).2
    have H:=mul_lt_mul_of_pos_right hm hτ
    have E:1/τ*τ=1:=by field_simp [hτ.ne']
    rw [E] at H
    nlinarith
  let O:Set AreaUnitInterval:={s|0<s.val∧s.val<1}
  have cover(s:AreaUnitInterval)(hs:s∈O):∃m:ℕ,s∈K m:=by
    obtain ⟨m,hm⟩:=shrink (min s.val (1-s.val)) (lt_min hs.1 (sub_pos.mpr hs.2))
    exact ⟨m,⟨hm.trans (min_le_left _ _),by linarith [hm.trans (min_le_right _ _)]⟩⟩
  let idx(s:AreaUnitInterval):ℕ:=if hs:s∈O then Classical.choose (cover s hs) else 0
  have idxMem(s:AreaUnitInterval)(hs:s∈O):s∈K (idx s):=by
    unfold idx
    rw [dite_eq_left hs]
    exact Classical.choose_spec (cover s hs)
  let w(s:AreaUnitInterval):OrbitPlane:=v (idx s) s
  have glue(m:ℕ):EqOn w (v m) (K m):=by
    intro s hs
    have hO:s∈O:=⟨(rpos m).trans_le hs.1,by linarith [hs.2,rpos m]⟩
    rcases le_total (idx s) m with h|h
    · exact agree (idx s) m h (idxMem s hO)
    · exact (agree m (idx s) h hs).symm
  have allU(m:ℕ):TendstoUniformlyOn (fun n=>q (ψ n)) w atTop (K m):=by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hU m) ε he] with n hn s hs
    rw [glue m hs]
    exact hn s hs
  refine ⟨ψ,hψ,w,?_⟩
  intro τ hτ hτ'
  obtain ⟨m,hm⟩:=shrink τ hτ
  have U:= (allU m).mono (areaInteriorInterval_anti hm)
  obtain ⟨L,hL,_,_,hLip,_⟩:=hlocal τ hτ hτ'
  refine ⟨U,L,hL,?_⟩
  intro s t hs ht
  have hlim:Tendsto (fun n=>dist (q (ψ n) s) (q (ψ n) t)) atTop (𝓝 (dist (w s) (w t))):=
    (U.tendsto_at hs).dist (U.tendsto_at ht)
  exact le_of_tendsto hlim (Eventually.of_forall fun n=>hLip (ψ n) s t hs ht)

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
end
