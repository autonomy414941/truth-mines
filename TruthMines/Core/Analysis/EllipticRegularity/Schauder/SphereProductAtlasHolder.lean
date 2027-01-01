/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductCharts
public import TruthMines.Core.Analysis.HolderSpaces.CutoffSplit

/-! # Agreement with the genuine stereographic big Hölder atlas

The embedded norm gives exactly the usual local Hölder regularity
in the genuine product of Mathlib's two sphere charts. The converse
uses a finite compactly supported chart partition. Thus the space is
not merely a computational subclass of ambient functions.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 900000

open Set Filter Function
attribute [local instance] Classical.propDecidable
open scoped NNReal ContDiff Topology

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

private theorem exists_cutoffCompositionHolder
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {α : ℝ≥0} (hα : α≤1)
    {η : E→ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    {U : Set E} (hU : IsOpen U) (hs : tsupport η⊆U)
    {φ : E→F} (hφ : ∀ x∈U,ContDiffAt ℝ ∞ φ x)
    (u : BoundedHolder F ℝ m α) :
    ∃ w : BoundedHolder E ℝ m α,∀ x,w x=η x*u (φ x) := by
  obtain ⟨g,hg,hgc,hgEq⟩ := exists_compact_smooth_extension hc hU hs hφ
  obtain ⟨C,hC,h⟩ := exists_compactMap_Holder_bound (G:=ℝ) m α hα hg hgc
  obtain ⟨v,hv,_⟩ := h u
  let b : BoundedHolder E ℝ m α := BoundedHolder.ofFun η
      (hasBoundedHolder_of_compactSupport hα hη hc)
  refine ⟨BoundedHolder.mulHolder hα b v,?_⟩
  intro x
  rw [BoundedHolder.mulHolder_apply,congrFun (BoundedHolder.coe_ofFun _ _) x,congrFun hv x,Function.comp_apply]
  by_cases hx : x∈tsupport η
  · rw [(hgEq x hx).eq_of_nhds]
  · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,zero_mul]

variable {i j m : ℕ} {α : ℝ≥0} {k : ℝ}
local notation "P" => AngularAmbient i j
local notation "S" => sphereProduct (i:=i) (j:=j) k

/-- Local big Hölder regularity on the actual four stereographic product
charts. Every compactly supported smooth coordinate cutoff may be used. -/
def HasSphereProductHolderAtlas (hk : 0<k) (m : ℕ) (α : ℝ≥0) (f : S→ℝ) : Prop :=
  ∀ (s t : Bool) (η : chartModel i s × chartModel j t→ℝ),
    ContDiff ℝ ∞ η → HasCompactSupport η →
      HasBoundedHolder m α (fun w=>η w*f (sphereProductChartInv hk s t w))

theorem holderAtlas_of_extend (hk : 0<k) (hα : α≤1)
    (χ : SphereProductCutoff i j k) (f : S→ℝ)
    (h : HasBoundedHolder m α (SphereProductHolder.extend hk χ f)) :
    HasSphereProductHolderAtlas hk m α f := by
  obtain ⟨u,hu⟩ := (SphereProductHolder.exists_restrict_iff hk χ f).2 h
  intro s t η hη hc
  obtain ⟨w,hw⟩ := exists_cutoffCompositionHolder hα hη hc isOpen_univ
    (subset_univ _) (fun (x : chartModel i s × chartModel j t) _=>
      (sphereProductChartInv_smooth (i:=i) (j:=j) hk s t).contDiffAt) u.val
  have he : (w : chartModel i s × chartModel j t→ℝ) =
      fun x=>η x*f (sphereProductChartInv hk s t x) := by
    funext x
    rw [hw]
    exact congrArg (η x*·) (congrFun hu (sphereProductChartInv hk s t x))
  rw [← he]
  exact w.hasBoundedHolder

private theorem exists_atlasPatchHolder (hk : 0<k) (hα : α≤1) (f : S→ℝ)
    (hf : HasSphereProductHolderAtlas hk m α f) (s t : Bool)
    {η : P→ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hs : tsupport η⊆chartOpenX k s∩chartOpenY k t) :
    ∃ w : BoundedHolder P ℝ m α,∀ z,
      w z=if hz : z∈nonzeroProduct then η z*f ⟨sphereRadialProjection k z,
        sphereRadialProjection_mem hk hz⟩ else 0 := by
  classical
  let φ := sphereProductChart (i:=i) (j:=j) k s t
  have hφ : ∀ z∈chartOpenX k s∩chartOpenY k t,ContDiffAt ℝ ∞ φ z :=
    fun _ hz=>sphereProductChart_smooth k s t hz
  have hK : IsCompact (φ '' tsupport η) :=
    hc.image_of_continuousOn (fun x hx=>(hφ x (hs hx)).continuousAt.continuousWithinAt)
  obtain ⟨ζ,hζ,hζc,_,hζone⟩ := exists_compact_neighborhood_cutoff hK isOpen_univ (subset_univ _)
  let u : BoundedHolder (chartModel i s × chartModel j t) ℝ m α :=
    BoundedHolder.ofFun _ (hf s t ζ hζ hζc)
  have hu (x) : u x=ζ x*f (sphereProductChartInv hk s t x) :=
    congrFun (BoundedHolder.coe_ofFun _ _) x
  obtain ⟨w,hw⟩ := exists_cutoffCompositionHolder hα hη hc
    ((chartOpenX_open k s).inter (chartOpenY_open k t)) hs hφ u
  refine ⟨w,?_⟩
  intro z
  rw [hw,hu]
  by_cases hz : z∈tsupport η
  · have hpatch := hs hz
    have heq : sphereProductChartInv hk s t (φ z)=
        ⟨sphereRadialProjection k z,sphereRadialProjection_mem hk hpatch.1.1⟩ :=
      Subtype.ext (sphereProductChartInv_chart hk s t hpatch)
    rw [(hζone (φ z) ⟨z,hz,rfl⟩).eq_of_nhds,one_mul,heq,dite_eq_left hpatch.1.1]
  · rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]
    split <;> simp

/-- Ordinary local regularity in the native stereographic atlas
implies global regularity of the localized homogeneous extension. -/
theorem extend_of_holderAtlas (hk : 0<k) (hα : α≤1)
    (χ : SphereProductCutoff i j k) (f : S→ℝ) (hf : HasSphereProductHolderAtlas hk m α f) :
    HasBoundedHolder m α (SphereProductHolder.extend hk χ f) := by
  obtain ⟨η₀,η₁,h₀,h₁,hc₀,hc₁,hs₀,hs₁,he⟩ :=
    exists_cutoff_split χ.smooth χ.compact (chartOpenX_open k false) (chartOpenX_open k true)
      (χ.nonzero.trans (chartOpenX_cover k))
  obtain ⟨η₀₀,η₀₁,h₀₀,h₀₁,hc₀₀,hc₀₁,hs₀₀,hs₀₁,he₀⟩ :=
    exists_cutoff_split h₀ hc₀ (chartOpenY_open k false) (chartOpenY_open k true)
      ((hs₀.trans inter_subset_left).trans (χ.nonzero.trans (chartOpenY_cover k)))
  obtain ⟨η₁₀,η₁₁,h₁₀,h₁₁,hc₁₀,hc₁₁,hs₁₀,hs₁₁,he₁⟩ :=
    exists_cutoff_split h₁ hc₁ (chartOpenY_open k false) (chartOpenY_open k true)
      ((hs₁.trans inter_subset_left).trans (χ.nonzero.trans (chartOpenY_cover k)))
  obtain ⟨a,ha⟩ := exists_atlasPatchHolder hk hα f hf false false h₀₀ hc₀₀
    (fun _ hz=>⟨(hs₀ (hs₀₀ hz).1).2,(hs₀₀ hz).2⟩)
  obtain ⟨b,hb⟩ := exists_atlasPatchHolder hk hα f hf false true h₀₁ hc₀₁
    (fun _ hz=>⟨(hs₀ (hs₀₁ hz).1).2,(hs₀₁ hz).2⟩)
  obtain ⟨c,hc⟩ := exists_atlasPatchHolder hk hα f hf true false h₁₀ hc₁₀
    (fun _ hz=>⟨(hs₁ (hs₁₀ hz).1).2,(hs₁₀ hz).2⟩)
  obtain ⟨d,hd⟩ := exists_atlasPatchHolder hk hα f hf true true h₁₁ hc₁₁
    (fun _ hz=>⟨(hs₁ (hs₁₁ hz).1).2,(hs₁₁ hz).2⟩)
  let w := a+b+c+d
  have hw : (w:P→ℝ)=SphereProductHolder.extend hk χ f := by
    funext z
    change a z+b z+c z+d z=_
    rw [ha,hb,hc,hd,SphereProductHolder.extend]
    by_cases hz : z∈nonzeroProduct
    · simp only [dite_eq_left hz,he z,he₀ z,he₁ z]
      ring
    · simp only [dite_eq_right hz,add_zero]
  rw [← hw]
  exact w.hasBoundedHolder

/-- A sphere function belongs to the complete embedded big Hölder space
if and only if it has genuine local big Hölder regularity in the actual
native smooth stereographic product atlas. -/
theorem exists_sphereProductHolder_iff_atlas (hk : 0<k) (hα : α≤1)
    (χ : SphereProductCutoff i j k) (f : S→ℝ) :
    (∃ u : SphereProductHolder χ m α,SphereProductHolder.restrict u=f) ↔
      HasSphereProductHolderAtlas hk m α f := by
  rw [SphereProductHolder.exists_restrict_iff hk χ f]
  exact ⟨holderAtlas_of_extend hk hα χ f,extend_of_holderAtlas hk hα χ f⟩

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
