/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerDiskCover
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Transfer of genuine disk integrals to compact strip subsets

A finite subcover of the actual named balls bounds a nonnegative
integral on any compact subset by the sum of the disk integrals.
The same covers transfer eventual integrability and local L¹
convergence. No normalized-solution bound or extraction is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric MeasureTheory Filter Finset
open scoped BigOperators Topology
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem finite_disk_union_integral_le (U:ℕ→Set E₂) (hU:∀j,MeasurableSet (U j))
    (f:E₂→ℝ) (hf:∀z,0≤f z) (s:Finset ℕ)
    (hI:∀j∈s,IntegrableOn f (U j) volume):
    (∫z in ⋃j∈s,U j,f z)≤∑j∈s,∫z in U j,f z:=by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    have hjI:=hI j (mem_insert_self _ _)
    have hsI:∀k∈s,IntegrableOn f (U k) volume:=fun k hk=>hI k (mem_insert_of_mem hk)
    let V:=⋃k∈s,U k
    have hV:MeasurableSet V:=MeasurableSet.iUnion fun k=>MeasurableSet.iUnion fun _=>hU k
    have hVI:IntegrableOn f V volume:=integrableOn_finset_iUnion.mpr hsI
    have he:(⋃k∈insert j s,U k)=U j∪V:=by
      ext z
      simp only [Set.mem_iUnion,Finset.mem_insert,Set.mem_union,V]
      constructor
      · rintro ⟨k,hk,hz⟩
        rcases hk with rfl | hk
        · exact Or.inl hz
        · exact Or.inr ⟨k,hk,hz⟩
      · rintro (hz|⟨k,hk,hz⟩)
        · exact ⟨j,Or.inl rfl,hz⟩
        · exact ⟨k,Or.inr hk,hz⟩
    have he':U j∪V=U j∪(V\U j):=by
      ext z
      simp only [Set.mem_union,Set.mem_sdiff]
      tauto
    have hd:Disjoint (U j) (V\U j):=by
      rw [Set.disjoint_left]
      intro z hz h
      exact h.2 hz
    rw [he,he',sum_insert hjs,
      setIntegral_union hd (hV.diff (hU j)) hjI (hVI.mono_set sdiff_subset)]
    have hmono := setIntegral_mono_set hVI (Eventually.of_forall hf)
      (sdiff_subset : V\U j⊆V).eventuallySubset
    exact add_le_add_right (hmono.trans (ih hsI)) _

variable {l u:ℝ} (D:NativeCornerStripDiskCover l u)

/-- A specified finite cover gives ordinary integrability and a sum
upper bound on the actual subset, without disjointness assumptions
on the original disks. -/
theorem NativeCornerStripDiskCover.integral_le_sum_of_cover {K:Set E₂}
    (s:Finset ℕ) (hK:K⊆⋃j∈s,ball (D.center j) (D.radius j))
    {f:E₂→ℝ} (hf:∀z,0≤f z)
    (hI:∀j∈s,IntegrableOn f (ball (D.center j) (D.radius j)) volume):
    IntegrableOn f K volume ∧
      (∫z in K,f z)≤∑j∈s,∫z in ball (D.center j) (D.radius j),f z:=by
  have hU:IntegrableOn f (⋃j∈s,ball (D.center j) (D.radius j)) volume:=
    integrableOn_finset_iUnion.mpr hI
  refine ⟨hU.mono_set hK,?_⟩
  exact (setIntegral_mono_set hU (Eventually.of_forall hf) hK.eventuallySubset).trans
    (finite_disk_union_integral_le (fun j=>ball (D.center j) (D.radius j))
      (fun _=>isOpen_ball.measurableSet) f hf s hI)

/-- Each compact subset of the named strip has one eventual uniform
integral bound, assembled from its finite disk subcover. -/
theorem NativeCornerStripDiskCover.eventually_integral_bound {K:Set E₂}
    (hK:IsCompact K) (hKD:K⊆nativeCornerStrip l u)
    (f:ℕ→E₂→ℝ) (hf:∀n z,0≤f n z)
    (hlocal:∀j,∃C:ℝ,0≤C∧∀ᶠ n in atTop,
      IntegrableOn (f n) (ball (D.center j) (D.radius j)) volume ∧
        (∫z in ball (D.center j) (D.radius j),f n z)≤C):
    ∃C:ℝ,0≤C∧∀ᶠ n in atTop,IntegrableOn (f n) K volume ∧
      (∫z in K,f n z)≤C:=by
  obtain ⟨s,hs⟩:=D.finite_subcover hK hKD
  choose C hC hloc using hlocal
  refine ⟨∑j∈s,C j,sum_nonneg (fun j _=>hC j),?_⟩
  filter_upwards [(eventually_all_finset s).mpr (fun j _=>hloc j)] with n hn
  have h:=D.integral_le_sum_of_cover s hs (hf n) (fun j hj=>(hn j hj).1)
  exact ⟨h.1,h.2.trans (sum_le_sum fun j hj=>(hn j hj).2)⟩

/-- Genuine local L¹ convergence of the nonnegative norm or absolute
error upgrades to L¹ convergence on every compact subset. The
integrability conclusion is derived independently of the limit. -/
theorem NativeCornerStripDiskCover.eventually_integrable_tendsto_zero {K:Set E₂}
    (hK:IsCompact K) (hKD:K⊆nativeCornerStrip l u)
    (f:ℕ→E₂→ℝ) (hf:∀n z,0≤f n z)
    (hI:∀j,∀ᶠ n in atTop,IntegrableOn (f n) (ball (D.center j) (D.radius j)) volume)
    (hT:∀j,Tendsto (fun n=>∫z in ball (D.center j) (D.radius j),f n z)
      atTop (𝓝 0)):
    (∀ᶠ n in atTop,IntegrableOn (f n) K volume) ∧
      Tendsto (fun n=>∫z in K,f n z) atTop (𝓝 0):=by
  obtain ⟨s,hs⟩:=D.finite_subcover hK hKD
  have hev:∀ᶠ n in atTop,IntegrableOn (f n) K volume ∧
      (∫z in K,f n z)≤∑j∈s,∫z in ball (D.center j) (D.radius j),f n z:=by
    filter_upwards [(eventually_all_finset s).mpr (fun j _=>hI j)] with n hn
    exact D.integral_le_sum_of_cover s hs (hf n) hn
  have hsum:Tendsto (fun n=>∑j∈s,∫z in ball (D.center j) (D.radius j),f n z)
      atTop (𝓝 0):=by
    simpa only [sum_const_zero] using tendsto_finsetSum s (fun j _=>hT j)
  exact ⟨hev.mono (fun _ h=>h.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun n=>integral_nonneg (hf n)) (hev.mono fun _ h=>h.2)⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
