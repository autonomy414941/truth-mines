/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticEigenlineCover
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! # Actual local sheets of the unit eigenline cover

The branch is selected by a continuous linear coordinate in a native
tangent trivialization, with its sign justified by the genuine rank-one
eigenprojection. The resulting inverse is the smooth unit section on its
domain, not an arbitrary pointwise orientation.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology RealInnerProductSpace
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover

variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
variable (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
local notation "C" => StaticEigenlineCover S hgap
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M

private theorem local_sheet (z : C) {U : Set M} (hU : IsOpen U)
    (ν : Fld) (hν : ContMDiffOn I3 I3.tangent ∞ (T% ν) U)
    (hn : ∀ p∈U,S.g.form p (ν p) (ν p)=1)
    (he : ∀ p∈U,∀ u,staticWeyl3 S p (ν p) u=staticWeylLargest S hgap p*S.g.form p (ν p) u)
    (hz : proj S hgap z∈U) (hzν : vec S hgap z=ν (proj S hgap z)) :
    ∃ e : OpenPartialHomeomorph C M, z∈e.source ∧ proj S hgap = e ∧
      MapsTo (proj S hgap) e.source U ∧
      ∀ y∈e.source, vec S hgap y=ν (proj S hgap y) := by
  let p := proj S hgap z
  let t := trivializationAt Euc3 (TangentSpace I3) p
  have hpt : p∈t.baseSet := mem_baseSet_trivializationAt Euc3 (TangentSpace I3) p
  let k := (t z.1).2
  let ψ (q : M) : ℝ := inner ℝ k (t (TotalSpace.mk' Euc3 q (ν q))).2
  let φ (y : C) : ℝ := inner ℝ k (t y.1).2
  let B₀ := U∩t.baseSet
  have hB₀ : IsOpen B₀ := hU.inter t.open_baseSet
  have hp₀ : p∈B₀ := ⟨hz,hpt⟩
  have htν : ContinuousOn (fun q => t (TotalSpace.mk' Euc3 q (ν q))) B₀ :=
    t.continuousOn.comp (hν.continuousOn.mono inter_subset_left)
      (fun q hq => t.mem_source.mpr hq.2)
  have hψ : ContinuousOn ψ B₀ := (innerSL ℝ k).continuous.comp_continuousOn htν.snd
  have hk : k≠0 := by
    intro hk0
    have hA : (t.continuousLinearMapAt ℝ p) (vec S hgap z)=0 := by
      rw [t.continuousLinearMapAt_apply_of_mem ℝ hpt]
      exact hk0
    let A := t.continuousLinearEquivAt ℝ p hpt
    have hz0 : vec S hgap z=0 := by
      apply A.injective
      have hAe : A.toContinuousLinearMap=t.continuousLinearMapAt ℝ p :=
        t.coe_continuousLinearEquivAt_eq' hpt
      change A.toContinuousLinearMap (vec S hgap z)=A.toContinuousLinearMap 0
      rw [hAe,hA,map_zero]
    have hunit := unit S hgap z
    rw [hz0,map_zero] at hunit
    norm_num at hunit
  have hψp : 0 < ψ p := by
    change 0 < inner ℝ k (t (TotalSpace.mk' Euc3 p (ν p))).2
    rw [show ν p=vec S hgap z from hzν.symm]
    change 0 < inner ℝ k k
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hk) _
  let B := B₀∩ψ ⁻¹' Ioi 0
  have hB : IsOpen B := hψ.isOpen_inter_preimage hB₀ isOpen_Ioi
  have hpB : p∈B := ⟨hp₀,hψp⟩
  have hφ : ContinuousOn φ (proj S hgap ⁻¹' t.baseSet) := by
    have ht : ContinuousOn (fun y : C=>t y.1) (proj S hgap ⁻¹' t.baseSet) :=
      t.continuousOn.comp continuous_subtype_val.continuousOn (fun y hy => t.mem_source.mpr hy)
    exact (innerSL ℝ k).continuous.comp_continuousOn ht.snd
  let A := (proj S hgap ⁻¹' B) ∩ φ ⁻¹' Ioi 0
  have hA : IsOpen A := (hφ.mono (fun y hy => hy.1.2)).isOpen_inter_preimage
    (hB.preimage (proj_continuous S hgap)) isOpen_Ioi
  have hzA : z∈A := by
    refine ⟨hpB,?_⟩
    change 0 < inner ℝ k k
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hk) _
  let σ := localSection S hgap U ν hn he
  have hσ (q : M) : proj S hgap (σ q)=q := localSection_proj S hgap ν hn he q
  have hσval (q : M) (hq : q∈B) : (σ q).1=TotalSpace.mk' Euc3 q (ν q) :=
    localSection_val S hgap ν hn he hq.1.1
  have hσA (q : M) (hq : q∈B) : σ q∈A := by
    refine ⟨?_,?_⟩
    · change proj S hgap (σ q)∈B
      rw [hσ]; exact hq
    · change 0 < inner ℝ k (t (σ q).1).2
      rw [hσval q hq]
      exact hq.2
  have hvec (y : C) (hy : y∈A) : vec S hgap y=ν (proj S hgap y) := by
    have hyB : proj S hgap y∈B := hy.1
    have hyU : proj S hgap y∈U := hyB.1.1
    have hyt : proj S hgap y∈t.baseSet := hyB.1.2
    rcases vec_sign S hgap y (ν (proj S hgap y)) (hn _ hyU) (he _ hyU) with h | h
    · exact h
    · have hcoord : (t y.1).2 = -(t (TotalSpace.mk' Euc3 (proj S hgap y)
          (ν (proj S hgap y)))).2 := by
        change (t (TotalSpace.mk' Euc3 (proj S hgap y) (vec S hgap y))).2=_
        rw [h,← t.continuousLinearMapAt_apply_of_mem ℝ hyt,
          ← t.continuousLinearMapAt_apply_of_mem ℝ hyt,map_neg]
      have hneg : φ y = -ψ (proj S hgap y) := by
        change inner ℝ k (t y.1).2=_
        rw [hcoord,inner_neg_right]
      have hypos : 0 < φ y := hy.2
      have hyψ : 0 < ψ (proj S hgap y) := hyB.2
      linarith
  have hinv (y : C) (hy : y∈A) : σ (proj S hgap y)=y := by
    apply Subtype.ext
    rw [hσval _ hy.1,← hvec y hy]
    rfl
  let e : OpenPartialHomeomorph C M :=
    { toFun := proj S hgap
      invFun := σ
      source := A
      target := B
      map_source' := fun y hy=>hy.1
      map_target' := hσA
      left_inv' := hinv
      right_inv' := fun q _=>hσ q
      open_source := hA
      open_target := hB
      continuousOn_toFun := (proj_continuous S hgap).continuousOn
      continuousOn_invFun := (localSection_continuousOn S hgap ν hν hn he).mono (fun q hq=>hq.1.1) }
  exact ⟨e,hzA,rfl,fun _ hy=>hy.1.1.1,hvec⟩

/-- Every oriented unit lift agrees on an entire sheet with a smooth local
unit eigenfield on the actual base. -/
theorem exists_local_smooth_sheet (z : C) :
    ∃ (U : Set M) (ν : Fld) (e : OpenPartialHomeomorph C M),
      IsOpen U ∧ z∈e.source ∧ proj S hgap=e ∧
      ContMDiffOn I3 I3.tangent ∞ (T% ν) U ∧
      (∀ p∈U,S.g.form p (ν p) (ν p)=1) ∧
      (∀ p∈U,∀ u,staticWeyl3 S p (ν p) u=staticWeylLargest S hgap p*S.g.form p (ν p) u) ∧
      MapsTo (proj S hgap) e.source U ∧
      ∀ y∈e.source, vec S hgap y=ν (proj S hgap y) := by
  obtain ⟨U,ν,hU,hz,hν,h⟩ := staticWeyl_exists_local_unit_eigenline S hgap (proj S hgap z)
  have hn (p : M) (hp : p∈U) := (h p hp).1
  have he (p : M) (hp : p∈U) := (h p hp).2
  rcases vec_sign S hgap z (ν (proj S hgap z)) (hn _ hz) (he _ hz) with h | h
  · obtain ⟨e,he0,he1,he2,he3⟩ := local_sheet S hgap z hU ν hν hn he hz h
    exact ⟨U,ν,e,hU,he0,he1,hν,hn,he,he2,he3⟩
  · have hν' : ContMDiffOn I3 I3.tangent ∞ (T% (-ν)) U := hν.neg_section
    have hn' (p : M) (hp : p∈U) : S.g.form p ((-ν) p) ((-ν) p)=1 := by
      change S.g.form p (-ν p) (-ν p)=1
      simp [hn p hp]
    have he' (p : M) (hp : p∈U) (u : TangentSpace I3 p) :
        staticWeyl3 S p ((-ν) p) u=staticWeylLargest S hgap p*S.g.form p ((-ν) p) u := by
      change staticWeyl3 S p (-ν p) u=staticWeylLargest S hgap p*S.g.form p (-ν p) u
      simp only [map_neg,neg_apply,he p hp u,mul_neg]
    obtain ⟨e,he0,he1,he2,he3⟩ := local_sheet S hgap z hU (-ν) hν' hn' he' hz h
    exact ⟨U,-ν,e,hU,he0,he1,hν',hn',he',he2,he3⟩

theorem proj_isLocalHomeomorph : IsLocalHomeomorph (proj S hgap) := by
  intro z
  obtain ⟨U,ν,e,_,hz,he,_⟩ := exists_local_smooth_sheet S hgap z
  exact ⟨e,hz,he⟩

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
