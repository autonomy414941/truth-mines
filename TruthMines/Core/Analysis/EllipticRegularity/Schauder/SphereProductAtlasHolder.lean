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

private theorem exists_cutoffCompositionHolder_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {α : ℝ≥0} (hα : α≤1)
    {η : E→ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    {U : Set E} (hU : IsOpen U) (hs : tsupport η⊆U)
    {φ : E→F} (hφ : ∀ x∈U,ContDiffAt ℝ ∞ φ x) :
    ∃ C : ℝ,0≤C ∧ ∀ u : BoundedHolder F ℝ m α,
      ∃ w : BoundedHolder E ℝ m α,(∀ x,w x=η x*u (φ x)) ∧ ‖w‖≤C*‖u‖ := by
  obtain ⟨g,hg,hgc,hgEq⟩ := exists_compact_smooth_extension hc hU hs hφ
  obtain ⟨C,hC,h⟩ := exists_compactMap_Holder_bound (G:=ℝ) m α hα hg hgc
  let b : BoundedHolder E ℝ m α := BoundedHolder.ofFun η
      (hasBoundedHolder_of_compactSupport hα hη hc)
  let D : ℝ := 4*2^m*‖b‖
  have hD : 0≤D := by dsimp [D]; positivity
  refine ⟨D*C,mul_nonneg hD hC,?_⟩
  intro u
  obtain ⟨v,hv,hvn⟩ := h u
  refine ⟨BoundedHolder.mulHolder hα b v,?_,?_⟩
  · intro x
    rw [BoundedHolder.mulHolder_apply,congrFun (BoundedHolder.coe_ofFun _ _) x,congrFun hv x,Function.comp_apply]
    by_cases hx : x∈tsupport η
    · rw [(hgEq x hx).eq_of_nhds]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,zero_mul]
  · exact (BoundedHolder.norm_mulHolder_le hα b v).trans
      ((mul_le_mul_of_nonneg_left hvn hD).trans_eq (by ring))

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
  obtain ⟨_,_,h⟩ := exists_cutoffCompositionHolder_bound (m:=m) hα hη hc isOpen_univ
    (subset_univ _) (fun (x : chartModel i s × chartModel j t) _=>
      (sphereProductChartInv_smooth (i:=i) (j:=j) hk s t).contDiffAt)
  obtain ⟨w,hw,_⟩ := h u.val
  have he : (w : chartModel i s × chartModel j t→ℝ) =
      fun x=>η x*f (sphereProductChartInv hk s t x) := by
    funext x
    rw [hw]
    exact congrArg (η x*·) (congrFun hu (sphereProductChartInv hk s t x))
  rw [← he]
  exact w.hasBoundedHolder

private theorem exists_atlasPatch_pullbackBound (hk : 0<k) (hα : α≤1) (s t : Bool)
    {η : P→ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hs : tsupport η⊆chartOpenX k s∩chartOpenY k t) :
    ∃ (ζ : chartModel i s × chartModel j t→ℝ) (C : ℝ),
      ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ 0≤C ∧
      ∀ (f : S→ℝ) (u : BoundedHolder (chartModel i s × chartModel j t) ℝ m α),
      (∀ x,u x=ζ x*f (sphereProductChartInv hk s t x)) →
      ∃ w : BoundedHolder P ℝ m α,(∀ z,
        w z=if hz : z∈nonzeroProduct then η z*f ⟨sphereRadialProjection k z,
          sphereRadialProjection_mem hk hz⟩ else 0) ∧ ‖w‖≤C*‖u‖ := by
  classical
  let φ := sphereProductChart (i:=i) (j:=j) k s t
  have hφ : ∀ z∈chartOpenX k s∩chartOpenY k t,ContDiffAt ℝ ∞ φ z :=
    fun _ hz=>sphereProductChart_smooth k s t hz
  have hK : IsCompact (φ '' tsupport η) :=
    hc.image_of_continuousOn (fun x hx=>(hφ x (hs hx)).continuousAt.continuousWithinAt)
  obtain ⟨ζ,hζ,hζc,_,hζone⟩ := exists_compact_neighborhood_cutoff hK isOpen_univ (subset_univ _)
  obtain ⟨C,hC,H⟩ := exists_cutoffCompositionHolder_bound (m:=m) hα hη hc
    ((chartOpenX_open k s).inter (chartOpenY_open k t)) hs hφ
  refine ⟨ζ,C,hζ,hζc,hC,?_⟩
  intro f u hu
  obtain ⟨w,hw,hwn⟩ := H u
  refine ⟨w,?_,hwn⟩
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

private theorem exists_atlasPatchHolder (hk : 0<k) (hα : α≤1) (f : S→ℝ)
    (hf : HasSphereProductHolderAtlas hk m α f) (s t : Bool)
    {η : P→ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hs : tsupport η⊆chartOpenX k s∩chartOpenY k t) :
    ∃ w : BoundedHolder P ℝ m α,∀ z,
      w z=if hz : z∈nonzeroProduct then η z*f ⟨sphereRadialProjection k z,
        sphereRadialProjection_mem hk hz⟩ else 0 := by
  obtain ⟨ζ,_C,hζ,hζc,_hC,H⟩ := exists_atlasPatch_pullbackBound (m:=m) hk hα s t hη hc hs
  let u : BoundedHolder (chartModel i s × chartModel j t) ℝ m α :=
    BoundedHolder.ofFun _ (hf s t ζ hζ hζc)
  have hu (x) : u x=ζ x*f (sphereProductChartInv hk s t x) :=
    congrFun (BoundedHolder.coe_ofFun _ _) x
  obtain ⟨w,hw,_⟩ := H f u hu
  exact ⟨w,hw⟩

private theorem exists_sphereAtlasPartition (χ : SphereProductCutoff i j k) :
    ∃ η : Bool→Bool→P→ℝ,
      (∀ s t,ContDiff ℝ ∞ (η s t) ∧ HasCompactSupport (η s t) ∧
        tsupport (η s t)⊆chartOpenX k s∩chartOpenY k t) ∧
      ∀ z,η false false z+η false true z+η true false z+η true true z=χ.toFun z := by
  obtain ⟨η₀,η₁,h₀,h₁,hc₀,hc₁,hs₀,hs₁,he⟩ :=
    exists_cutoff_split χ.smooth χ.compact (chartOpenX_open k false) (chartOpenX_open k true)
      (χ.nonzero.trans (chartOpenX_cover k))
  obtain ⟨η₀₀,η₀₁,h₀₀,h₀₁,hc₀₀,hc₀₁,hs₀₀,hs₀₁,he₀⟩ :=
    exists_cutoff_split h₀ hc₀ (chartOpenY_open k false) (chartOpenY_open k true)
      ((hs₀.trans inter_subset_left).trans (χ.nonzero.trans (chartOpenY_cover k)))
  obtain ⟨η₁₀,η₁₁,h₁₀,h₁₁,hc₁₀,hc₁₁,hs₁₀,hs₁₁,he₁⟩ :=
    exists_cutoff_split h₁ hc₁ (chartOpenY_open k false) (chartOpenY_open k true)
      ((hs₁.trans inter_subset_left).trans (χ.nonzero.trans (chartOpenY_cover k)))
  let η : Bool→Bool→P→ℝ := fun s t=>if s then if t then η₁₁ else η₁₀ else if t then η₀₁ else η₀₀
  refine ⟨η,?_,?_⟩
  · intro s t
    cases s <;> cases t
    · exact ⟨h₀₀,hc₀₀,fun _ hz=>⟨(hs₀ (hs₀₀ hz).1).2,(hs₀₀ hz).2⟩⟩
    · exact ⟨h₀₁,hc₀₁,fun _ hz=>⟨(hs₀ (hs₀₁ hz).1).2,(hs₀₁ hz).2⟩⟩
    · exact ⟨h₁₀,hc₁₀,fun _ hz=>⟨(hs₁ (hs₁₀ hz).1).2,(hs₁₀ hz).2⟩⟩
    · exact ⟨h₁₁,hc₁₁,fun _ hz=>⟨(hs₁ (hs₁₁ hz).1).2,(hs₁₁ hz).2⟩⟩
  · intro z
    change η₀₀ z+η₀₁ z+η₁₀ z+η₁₁ z=χ.toFun z
    rw [he z,he₀ z,he₁ z]
    ring

/-- Ordinary local regularity in the native stereographic atlas
implies global regularity of the localized homogeneous extension. -/
theorem extend_of_holderAtlas (hk : 0<k) (hα : α≤1)
    (χ : SphereProductCutoff i j k) (f : S→ℝ) (hf : HasSphereProductHolderAtlas hk m α f) :
    HasBoundedHolder m α (SphereProductHolder.extend hk χ f) := by
  obtain ⟨η,hη,he⟩ := exists_sphereAtlasPartition χ
  obtain ⟨a,ha⟩ := exists_atlasPatchHolder hk hα f hf false false
    (hη false false).1 (hη false false).2.1 (hη false false).2.2
  obtain ⟨b,hb⟩ := exists_atlasPatchHolder hk hα f hf false true
    (hη false true).1 (hη false true).2.1 (hη false true).2.2
  obtain ⟨c,hc⟩ := exists_atlasPatchHolder hk hα f hf true false
    (hη true false).1 (hη true false).2.1 (hη true false).2.2
  obtain ⟨d,hd⟩ := exists_atlasPatchHolder hk hα f hf true true
    (hη true true).1 (hη true true).2.1 (hη true true).2.2
  let w := a+b+c+d
  have hw : (w:P→ℝ)=SphereProductHolder.extend hk χ f := by
    funext z
    change a z+b z+c z+d z=_
    rw [ha,hb,hc,hd,SphereProductHolder.extend]
    by_cases hz : z∈nonzeroProduct
    · simp only [dite_eq_left hz]
      rw [← he z]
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

/-- A fixed finite family of actual chart cutoffs gives an equivalent
norm on the complete embedded Hölder space. The four coordinate
functions use genuine stereographic inverse charts, and their ordinary
bounded big Hölder norms are summed. Both constants and all cutoffs
are independent of the input sphere function. -/
theorem exists_sphereProductHolder_atlasNormEquivalence (hk : 0<k) (hα : α≤1)
    (χ : SphereProductCutoff i j k) (m : ℕ) :
    ∃ (ζ : ∀ s t : Bool,chartModel i s × chartModel j t→ℝ) (A B : ℝ),
      0<A ∧ 0<B ∧ (∀ s t,ContDiff ℝ ∞ (ζ s t) ∧ HasCompactSupport (ζ s t)) ∧
      ∀ u : SphereProductHolder χ m α,
      ∃ v : ∀ s t : Bool,BoundedHolder (chartModel i s × chartModel j t) ℝ m α,
        (∀ s t x,v s t x=ζ s t x*SphereProductHolder.restrict u (sphereProductChartInv hk s t x)) ∧
        ‖u‖≤A*(‖v false false‖+‖v false true‖+‖v true false‖+‖v true true‖) ∧
        ‖v false false‖+‖v false true‖+‖v true false‖+‖v true true‖≤B*‖u‖ := by
  classical
  obtain ⟨η,hη,hηsum⟩ := exists_sphereAtlasPartition χ
  have hp (s t : Bool) := exists_atlasPatch_pullbackBound (m:=m) hk hα s t
    (hη s t).1 (hη s t).2.1 (hη s t).2.2
  choose ζ C hζ hζc hC H using hp
  have hch (s t : Bool) := exists_cutoffCompositionHolder_bound (m:=m) hα (hζ s t)
    (hζc s t) isOpen_univ (subset_univ _) (fun (x : chartModel i s × chartModel j t) _=>
      (sphereProductChartInv_smooth (i:=i) (j:=j) hk s t).contDiffAt)
  choose D hD HD using hch
  let A : ℝ := 1+C false false+C false true+C true false+C true true
  let B : ℝ := 1+D false false+D false true+D true false+D true true
  have hA : ∀ s t,A≥C s t := by
    intro s t
    cases s <;> cases t <;> dsimp [A] <;>
      linarith [hC false false,hC false true,hC true false,hC true true]
  have hAp : 0<A := by
    dsimp [A]
    linarith [hC false false,hC false true,hC true false,hC true true]
  have hBp : 0<B := by
    dsimp [B]
    linarith [hD false false,hD false true,hD true false,hD true true]
  refine ⟨ζ,A,B,hAp,hBp,fun s t=>⟨hζ s t,hζc s t⟩,?_⟩
  intro u
  choose v hv hvn using fun s t=>HD s t u.val
  have hv' (s t : Bool) (x : chartModel i s × chartModel j t) :
      v s t x=ζ s t x*SphereProductHolder.restrict u (sphereProductChartInv hk s t x) := hv s t x
  choose w hw hwn using fun s t=>H s t (SphereProductHolder.restrict u) (v s t) (hv' s t)
  refine ⟨v,hv',?_,?_⟩
  · let W := w false false+w false true+w true false+w true true
    have hW : W=u.val := by
      apply BoundedHolder.ext
      intro z
      change w false false z+w false true z+w true false z+w true true z=u.val z
      rw [← congrFun (SphereProductHolder.extend_restrict hk u) z,
        hw false false z,hw false true z,hw true false z,hw true true z,SphereProductHolder.extend]
      by_cases hz : z∈nonzeroProduct
      · simp only [dite_eq_left hz]
        rw [← hηsum z]
        ring
      · simp only [dite_eq_right hz,add_zero]
    have hb (s t : Bool) : ‖w s t‖≤A*‖v s t‖ :=
      (hwn s t).trans (mul_le_mul_of_nonneg_right (hA s t) (norm_nonneg _))
    calc
      ‖u‖=‖W‖ := by change ‖u.val‖=‖W‖; rw [hW]
      _≤‖w false false+w false true+w true false‖+‖w true true‖ := norm_add_le _ _
      _≤(‖w false false+w false true‖+‖w true false‖)+‖w true true‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _≤‖w false false‖+‖w false true‖+‖w true false‖+‖w true true‖ :=
        add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _≤A*‖v false false‖+A*‖v false true‖+A*‖v true false‖+A*‖v true true‖ :=
        add_le_add (add_le_add (add_le_add (hb false false) (hb false true)) (hb true false)) (hb true true)
      _=_ := by ring
  · have hB : D false false+D false true+D true false+D true true≤B := by dsimp [B]; linarith
    calc
      ‖v false false‖+‖v false true‖+‖v true false‖+‖v true true‖
        ≤ D false false*‖u.val‖+D false true*‖u.val‖+
          D true false*‖u.val‖+D true true*‖u.val‖ :=
          add_le_add (add_le_add (add_le_add (hvn false false) (hvn false true)) (hvn true false)) (hvn true true)
      _=(D false false+D false true+D true false+D true true)*‖u.val‖ := by ring
      _≤B*‖u‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
