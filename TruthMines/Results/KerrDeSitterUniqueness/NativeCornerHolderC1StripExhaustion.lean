/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerDiskCover
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHolderC1Exhaustion
import Mathlib.Tactic

/-! # Bounded-radius disk exhaustion and actual compact C1 convergence

A positive local radius cap is included before selecting the
countable disk cover. Thus the actual local first-jet estimates
apply to each selected disk. Finite subcovers of each compact
subset then give the genuine local uniform limits.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem exists_nativeCornerStripDiskCover_bounded {l u:ℝ}(hlu:l<u)
    (cap:E₂→ℝ)(hcap:∀z∈nativeCornerStrip l u,0<cap z):
    ∃D:NativeCornerStripDiskCover l u,∀j,D.radius j≤cap (D.center j):=by
  let U:=nativeCornerStrip l u
  have hp:microscopicEuclidean (0,(l+u)/2)∈U:=by
    change l<(l+u)/2∧(l+u)/2<u
    exact ⟨by linarith,by linarith⟩
  let :Nonempty U:=⟨⟨_,hp⟩⟩
  let R:U→ℝ:=fun z=>min (nativeCornerDiskRadius l u z) (cap z)
  have hr(z:U):0<R z:=lt_min (nativeCornerDiskRadius_pos z.2) (hcap z z.2)
  let V:U→Set E₂:=fun z=>ball (z:E₂) (R z)
  have hc:U⊆⋃z:U,V z:=by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hr ⟨z,hz⟩)⟩
  obtain ⟨seq,hseq⟩:=(HereditarilyLindelofSpace.isLindelof U).indexed_countable_subcover
    V (fun _=>isOpen_ball) hc
  let D:NativeCornerStripDiskCover l u:={
    center:=fun n=>(seq n:E₂)
    radius:=fun n=>R (seq n)
    positive:=fun n=>hr (seq n)
    lowerMargin:=fun n=>by
      have H:=nativeCornerDiskRadius_margin (seq n).2
      have H0:R (seq n)≤nativeCornerDiskRadius l u (seq n):=min_le_left _ _
      linarith [H.1]
    upperMargin:=fun n=>by
      have H:=nativeCornerDiskRadius_margin (seq n).2
      have H0:R (seq n)≤nativeCornerDiskRadius l u (seq n):=min_le_left _ _
      linarith [H.2]
    cover:=hseq}
  exact ⟨D,fun n=>min_le_right _ _⟩

theorem NativeCornerStripDiskCover.center_mem {l u:ℝ}
    (D:NativeCornerStripDiskCover l u)(j:ℕ):
    D.center j∈nativeCornerStrip l u:=
  ⟨by linarith [D.lowerMargin j,D.positive j],by linarith [D.upperMargin j,D.positive j]⟩

theorem NativeCornerStripDiskCover.union_eq {l u:ℝ}(D:NativeCornerStripDiskCover l u):
    (⋃j,ball (D.center j) (D.radius j))=nativeCornerStrip l u:=by
  refine subset_antisymm ?_ D.cover
  intro z hz
  obtain ⟨j,hj⟩:=mem_iUnion.mp hz
  exact D.closedBall_four_subset j
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [D.positive j])) hj)

/-- Per-disk uniform convergence implies local uniform convergence
on every actual compact subset of the strip. -/
theorem NativeCornerStripDiskCover.uniform_on_compact {a:Type*}[MetricSpace a]
    {l u:ℝ}(D:NativeCornerStripDiskCover l u)(f:ℕ→E₂→a)(v:E₂→a)
    (hD:∀j,TendstoUniformlyOn f v atTop (closedBall (D.center j) (D.radius j)))
    {K:Set E₂}(hK:IsCompact K)(hKU:K⊆nativeCornerStrip l u):
    TendstoUniformlyOn f v atTop K:=by
  obtain ⟨s,hs⟩:=D.finite_subcover hK hKU
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have H(j:ℕ):∀ᶠ n in atTop,∀z∈closedBall (D.center j) (D.radius j),
      dist (v z) (f n z)<ε:=(Metric.tendstoUniformlyOn_iff.mp (hD j)) ε hε
  filter_upwards [(eventually_all_finset s).mpr (fun j _=>H j)] with n hn z hz
  have HZ:=hs hz
  simp only [mem_iUnion] at HZ
  obtain ⟨j,hj,hzj⟩:=HZ
  exact hn j hj z (ball_subset_closedBall hzj)

/-- Actual local first-jet compactness on a strip from per-center
eventual local smoothness and true derivative Hölder bounds.
No uniform family bounds are fabricated by the covering step. -/
theorem exists_holder_C1_strip_exhaustion {l u:ℝ}(hlu:l<u)
    (q:ℕ→E₂→ℝ)
    (hlocal:∀c∈nativeCornerStrip l u,∃r>0,∃(M:ℝ)(C:ℝ≥0),0≤M∧
      ∀ᶠ n in atTop,ContDiffOn ℝ ∞ (q n) (ball c (2*r))∧
        (∀x∈closedBall c r,|q n x|≤M∧‖fderiv ℝ (q n) x‖≤M)∧
        HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ (q n)) (closedBall c r)):
    ∃ψ:ℕ→ℕ,StrictMono ψ∧∃(v:E₂→ℝ)(g:E₂→DiskJet1),
      ContDiffOn ℝ 1 v (nativeCornerStrip l u)∧
      (∀z∈nativeCornerStrip l u,HasFDerivAt v (g z) z)∧
      ∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip l u →
        TendstoUniformlyOn (fun n=>q (ψ n)) v atTop K∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (q (ψ n))) g atTop K:=by
  classical
  let cap:E₂→ℝ:=fun z=>if hz:z∈nativeCornerStrip l u then Classical.choose (hlocal z hz) else 1
  have capPos(z:E₂)(hz:z∈nativeCornerStrip l u):0<cap z:=by
    simpa only [cap,dite_eq_left hz] using (Classical.choose_spec (hlocal z hz)).1
  obtain ⟨D,hcap⟩:=exists_nativeCornerStripDiskCover_bounded hlu cap capPos
  have hloc(j:ℕ):∃(M:ℝ)(C:ℝ≥0),0≤M∧
      ∀ᶠ n in atTop,ContDiffOn ℝ ∞ (q n) (ball (D.center j) (2*D.radius j))∧
        (∀x∈closedBall (D.center j) (D.radius j),|q n x|≤M∧‖fderiv ℝ (q n) x‖≤M)∧
        HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ (q n)) (closedBall (D.center j) (D.radius j)):=by
    have hj:=D.center_mem j
    have H:∃(M:ℝ)(C:ℝ≥0),0≤M∧
      ∀ᶠ n in atTop,ContDiffOn ℝ ∞ (q n) (ball (D.center j) (2*cap (D.center j)))∧
        (∀x∈closedBall (D.center j) (cap (D.center j)),|q n x|≤M∧‖fderiv ℝ (q n) x‖≤M)∧
        HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ (q n)) (closedBall (D.center j) (cap (D.center j))):=by
      simpa only [cap,dite_eq_left hj] using (Classical.choose_spec (hlocal (D.center j) hj)).2
    obtain ⟨M,C,hM,h⟩:=H
    refine ⟨M,C,hM,?_⟩
    filter_upwards [h] with n hn
    have hs:closedBall (D.center j) (D.radius j)⊆closedBall (D.center j) (cap (D.center j)):=
      closedBall_subset_closedBall (hcap j)
    exact ⟨hn.1.mono (ball_subset_ball (by linarith [hcap j])),fun z hz=>hn.2.1 _ (hs hz),hn.2.2.mono hs⟩
  obtain ⟨ψ,hψ,v,g,hv,hder,hl⟩:=exists_holder_C1_disk_exhaustion q D.center D.radius D.positive hloc
  rw [D.union_eq] at hv hder
  refine ⟨ψ,hψ,v,g,hv,hder,?_⟩
  intro K hK hKU
  exact ⟨D.uniform_on_compact _ _ (fun j=>(hl j).2.2.1) hK hKU,
    D.uniform_on_compact _ _ (fun j=>(hl j).2.2.2) hK hKU⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
