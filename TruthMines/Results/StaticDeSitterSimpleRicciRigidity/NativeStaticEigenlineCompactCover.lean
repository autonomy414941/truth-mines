/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticEigenlineLocalHomeomorph
public import Mathlib.Topology.Maps.Proper.Basic

/-! # Actual two sheets and compactness of the unit eigenline cover -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
variable (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
local notation "C" => StaticEigenlineCover S hgap

/-- The two local continuous sections exhaust each actual fibre, and
the two points are distinct. -/
theorem exists_two_sections (p : M) :
    ∃ (U : Set M) (sPlus sMinus : M→C), IsOpen U ∧ p∈U ∧
      ContinuousOn sPlus U ∧ ContinuousOn sMinus U ∧
      ∀ q∈U, proj S hgap (sPlus q)=q ∧ proj S hgap (sMinus q)=q ∧
        sPlus q≠sMinus q ∧
        ∀ z : C, proj S hgap z=q → z=sPlus q ∨ z=sMinus q := by
  obtain ⟨U,ν,hU,hp,hν,h⟩ := staticWeyl_exists_local_unit_eigenline S hgap p
  have hn (q : M) (hq : q∈U) := (h q hq).1
  have he (q : M) (hq : q∈U) := (h q hq).2
  have hν' : ContMDiffOn I3 I3.tangent ∞ (T% (-ν)) U := hν.neg_section
  have hn' (q : M) (hq : q∈U) : S.g.form q ((-ν) q) ((-ν) q)=1 := by
    change S.g.form q (-ν q) (-ν q)=1
    simp [hn q hq]
  have he' (q : M) (hq : q∈U) (u : TangentSpace I3 q) :
      staticWeyl3 S q ((-ν) q) u=staticWeylLargest S hgap q*S.g.form q ((-ν) q) u := by
    change staticWeyl3 S q (-ν q) u=staticWeylLargest S hgap q*S.g.form q (-ν q) u
    simp only [map_neg,neg_apply,he q hq u,mul_neg]
  let sPlus := localSection S hgap U ν hn he
  let sMinus := localSection S hgap U (-ν) hn' he'
  refine ⟨U,sPlus,sMinus,hU,hp,localSection_continuousOn S hgap ν hν hn he,
    localSection_continuousOn S hgap (-ν) hν' hn' he',?_⟩
  intro q hq
  have hPlus := localSection_proj S hgap ν hn he q
  have hMinus := localSection_proj S hgap (-ν) hn' he' q
  have hvPlus := localSection_val S hgap ν hn he hq
  have hvMinus := localSection_val S hgap (-ν) hn' he' hq
  refine ⟨hPlus,hMinus,?_,?_⟩
  · intro h
    have hval := congrArg (fun z : C=>z.1) h
    change (sPlus q).1=(sMinus q).1 at hval
    rw [hvPlus,hvMinus] at hval
    have hneg : ν q= -ν q := TotalSpace.mk_injective q hval
    have hh := hn q hq
    have h' := congrArg (fun v=>S.g.form q v (ν q)) hneg
    simp only [map_neg,neg_apply,hh] at h'
    norm_num at h'
  · intro z hz
    have hU' : proj S hgap z∈U := hz.symm ▸ hq
    rcases vec_sign S hgap z (ν (proj S hgap z)) (hn _ hU') (he _ hU') with hh | hh
    · left
      apply Subtype.ext
      rw [hvPlus]
      change TotalSpace.mk' Euc3 (proj S hgap z) (vec S hgap z)=TotalSpace.mk' Euc3 q (ν q)
      rw [hh,hz]
    · right
      apply Subtype.ext
      rw [hvMinus]
      change TotalSpace.mk' Euc3 (proj S hgap z) (vec S hgap z)=TotalSpace.mk' Euc3 q (-ν q)
      rw [hh,hz]

theorem proj_compact_fibre (p : M) : IsCompact (proj S hgap ⁻¹' {p}) := by
  obtain ⟨U,sPlus,sMinus,_,hp,_,_,h⟩ := exists_two_sections S hgap p
  have hf : proj S hgap ⁻¹' {p} = {sPlus p,sMinus p} := by
    ext z
    change proj S hgap z=p ↔ z=sPlus p ∨ z=sMinus p
    refine ⟨(h p hp).2.2.2 z,?_⟩
    intro hz
    rcases hz with rfl|rfl
    · exact (h p hp).1
    · exact (h p hp).2.1
  rw [hf]
  exact ((Set.finite_singleton _).insert _).isCompact

/-- Closedness is proved by taking the complement of a closed set on both
actual continuous local sheets. No compactness of the cover is assumed. -/
theorem proj_isClosedMap : IsClosedMap (proj S hgap) := by
  intro K hK
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨U,sPlus,sMinus,hU,hpU,hsPlus,hsMinus,h⟩ := exists_two_sections S hgap p
  have hpPlus : sPlus p∈Kᶜ := fun hpK=>hp ⟨sPlus p,hpK,(h p hpU).1⟩
  have hpMinus : sMinus p∈Kᶜ := fun hpK=>hp ⟨sMinus p,hpK,(h p hpU).2.1⟩
  have hePlus : ∀ᶠ q in 𝓝 p,sPlus q∈Kᶜ :=
    ((hsPlus p hpU).continuousAt (hU.mem_nhds hpU)).eventually (hK.isOpen_compl.mem_nhds hpPlus)
  have heMinus : ∀ᶠ q in 𝓝 p,sMinus q∈Kᶜ :=
    ((hsMinus p hpU).continuousAt (hU.mem_nhds hpU)).eventually (hK.isOpen_compl.mem_nhds hpMinus)
  filter_upwards [hU.mem_nhds hpU,hePlus,heMinus] with q hq hqPlus hqMinus
  rintro ⟨z,hz,hproj⟩
  rcases (h q hq).2.2.2 z hproj with rfl|rfl
  · exact hqPlus hz
  · exact hqMinus hz

theorem proj_proper : IsProperMap (proj S hgap) :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨proj_continuous S hgap,proj_isClosedMap S hgap,proj_compact_fibre S hgap⟩

theorem compactSpace [CompactSpace M] : CompactSpace C :=
  ⟨by simpa using (proj_proper S hgap).isCompact_preimage (isCompact_univ (X:=M))⟩

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
