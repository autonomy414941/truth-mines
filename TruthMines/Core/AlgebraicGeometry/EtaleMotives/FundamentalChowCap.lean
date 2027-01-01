/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SectionIntersectionSupport
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleCapCycles

/-! # Evaluation of the first Chern cycle cap on a fundamental cycle
The cycle-level construction lands in the genuine integral Chow group.
A section avoiding all generic components provides an explicit representative. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order Module
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] {M : X.Modules}
local instance : Fintype (genericPoints X) :=
  (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).fintype
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem lineBundleCapCycles_point (δ : CycleDimensionFunction X) (k : ℤ)
    (x : X) (hd : δ.dim x = k+1) (hM : IsRankOneSchemeModule M) :
    lineBundleCapCycles δ k hM ⟨pointBasisOne X x,pointBasisOne_mem_degree δ _ x hd⟩ =
      (pointClosure X x).capLineBundle δ k (by simpa only [pointClosure_generic] using hd) hM := by
  simp [lineBundleCapCycles,extendPointCycles,pointBasisOne,hd]

/-- The fundamental cycle is the sum of its point cycles with the lengths
of the generic stalks, without a reducedness or equidimensionality assumption. -/
theorem fundamentalCycle_eq_sum_pointBasisOne :
    fundamentalCycle X =
      ∑ η : genericPoints X, (genericMultiplicity X η.val : ℤ) • pointBasisOne X η.val := by
  symm
  ext x
  rw [fundamentalCycle_apply]
  by_cases hx : x ∈ genericPoints X
  · rw [if_pos hx]
    have hterm (η : genericPoints X) : pointBasisOne X η.val x =
        if η = ⟨x,hx⟩ then 1 else 0 := by
      change Finsupp.single η.val (1:ℤ) x = _
      simp only [Finsupp.single_apply,Subtype.ext_iff]
    simp [Function.locallyFinsuppWithin.coe_sum,Finset.sum_apply,hterm]
  · rw [if_neg hx,Function.locallyFinsuppWithin.coe_sum,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro η _
    have hne : η.val ≠ x := fun hh ↦ hx (hh ▸ η.prop)
    change (genericMultiplicity X η.val : ℤ) • Finsupp.single η.val (1:ℤ) x = 0
    simp [Finsupp.single_apply,hne]

theorem componentSectionCycle_mem (δ : CycleDimensionFunction X) (k : ℤ)
    (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤)) (η : genericPoints X) (h : sectionOnComponent s η ≠ 0)
    (hd : δ.dim η.val=k+1) : componentSectionCycle hM s η h ∈ degreeCycles δ k := by
  let W := pointClosure X η.val
  let δW := δ.onClosed W.inclusion
  have hdim : δW.dim (genericPoint W.carrier)-1 = k := by
    change δ.dim (W.inclusion (genericPoint W.carrier))-1 = k
    rw [pointClosure_generic,hd]; omega
  have hm := cartierWeilCycle_mem W.carrier δW
    (sectionZeroCartier (isRankOneSchemeModule_pullback W.inclusion hM) (sectionOnComponent s η) h)
  rw [hdim] at hm
  exact (closedGradedPush W.inclusion δ k ⟨_,hm⟩).2

theorem capComponent_eq_section (δ : CycleDimensionFunction X) (k : ℤ)
    (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤)) (η : genericPoints X) (h : sectionOnComponent s η ≠ 0)
    (hd : δ.dim η.val=k+1) :
    (pointClosure X η.val).capLineBundle δ k (by simpa only [pointClosure_generic] using hd) hM =
      QuotientAddGroup.mk (⟨componentSectionCycle hM s η h,componentSectionCycle_mem δ k hM s η h hd⟩ :
        degreeCycles δ k) := by
  let W := pointClosure X η.val
  let δW := δ.onClosed W.inclusion
  have hdim : k = δW.dim (genericPoint W.carrier)-1 := by
    change k = δ.dim (W.inclusion (genericPoint W.carrier))-1
    rw [pointClosure_generic,hd]; omega
  subst k
  change closedChowPush W.inclusion δ _ (lineBundleChowClass δW (isRankOneSchemeModule_pullback W.inclusion hM)) = _
  rw [lineBundleChowClass_eq_section _ _ (sectionOnComponent s η) h]
  rfl

/-- Purity grades the true fundamental cycle, including all generic lengths. -/
theorem fundamentalCycle_mem_of_genericDegree (δ : CycleDimensionFunction X) (d : ℤ)
    (hd : ∀ η : genericPoints X, δ.dim η.val = d) : fundamentalCycle X ∈ degreeCycles δ d := by
  rw [fundamentalCycle_eq_sum_pointBasisOne]
  apply AddSubgroup.sum_mem
  intro η _
  exact (degreeCycles δ d).zsmul_mem (pointBasisOne_mem_degree δ d η.val (hd η)) _

/-- The cap of the true multiplicity-weighted fundamental cycle is represented
by the section on its reduced components with exactly those multiplicities. -/
theorem lineBundleCapCycles_fundamental (δ : CycleDimensionFunction X) (k : ℤ)
    (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤)) (h : ∀ η, sectionOnComponent s η ≠ 0)
    (hd : ∀ η : genericPoints X, δ.dim η.val = k+1) :
    lineBundleCapCycles δ k hM ⟨fundamentalCycle X,fundamentalCycle_mem_of_genericDegree δ (k+1) hd⟩ =
      QuotientAddGroup.mk (⟨fundamentalSectionIntersection hM s h,
        by simpa using fundamentalSectionIntersection_mem δ (k+1) hd hM s h⟩ : degreeCycles δ k) := by
  have hY := fundamentalCycle_mem_of_genericDegree δ (k+1) hd
  have hZ : fundamentalSectionIntersection hM s h ∈ degreeCycles δ k := by simpa using fundamentalSectionIntersection_mem δ (k+1) hd hM s h
  let q := QuotientAddGroup.mk' (rationalEquivalences δ k)
  let ηcycle (η : genericPoints X) : degreeCycles δ (k+1) :=
    ⟨pointBasisOne X η.val,pointBasisOne_mem_degree δ _ _ (hd η)⟩
  let cut (η : genericPoints X) : degreeCycles δ k :=
    ⟨componentSectionCycle hM s η (h η),componentSectionCycle_mem δ k hM s η (h η) (hd η)⟩
  have hy : (⟨fundamentalCycle X,hY⟩ : degreeCycles δ (k+1)) =
      ∑ η : genericPoints X, (genericMultiplicity X η.val : ℤ) • ηcycle η := by
    apply Subtype.ext
    change fundamentalCycle X = (degreeCycles δ (k+1)).subtype _
    simp only [map_sum,map_zsmul]
    exact fundamentalCycle_eq_sum_pointBasisOne
  have hz : (⟨fundamentalSectionIntersection hM s h,hZ⟩ : degreeCycles δ k) =
      ∑ η : genericPoints X, (genericMultiplicity X η.val : ℤ) • cut η := by
    apply Subtype.ext
    change fundamentalSectionIntersection hM s h = (degreeCycles δ k).subtype _
    simp only [map_sum,map_zsmul]; rfl
  change _ = q _
  rw [hy,hz,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro η _
  rw [map_zsmul,map_zsmul]
  apply congrArg (fun c : ChowGroup δ k ↦ (genericMultiplicity X η.val : ℤ) • c)
  exact (lineBundleCapCycles_point δ k η.val (hd η) hM).trans (capComponent_eq_section δ k hM s η (h η) (hd η))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
