/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.DimensionPartZeroMultiplicity
public import Mathlib.RingTheory.Regular.RegularSequence

/-! # The expected-dimensional zero-scheme formula in rank one

The regular-sequence hypothesis is imposed only in the stalks at generic
points of the zero scheme of the expected dimension, not on a whole
neighborhood, on every point, or on the lower-dimensional components.
This is Stacks, Lemma 42.25.4 in the language of integral Chow homology. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order Module IsLocalRing
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] {M : X.Modules}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Literal regular-sequence condition on the defining ideal in the ambient
stalk, restricted to generic points of dimension k on the closed subscheme. -/
def RegularZeroAtExpectedPoints (δ : CycleDimensionFunction X) (k : ℤ) (r : ℕ)
    (I : X.IdealSheafData) : Prop :=
  ∀ z : I.subscheme, z ∈ genericPoints I.subscheme → δ.dim (I.subschemeι z) = k →
    ∃ l : List (X.presheaf.stalk (I.subschemeι z)), l.length = r ∧
      RingTheory.Sequence.IsRegular (X.presheaf.stalk (I.subschemeι z)) l ∧
      Ideal.ofList l = RingHom.ker (I.subschemeι.stalkMap z).hom

private theorem regular_of_generator {R : Type*} [CommRing R] (a : R) (l : List R)
    (hl : l.length = 1) (hr : RingTheory.Sequence.IsRegular R l)
    (heq : Ideal.ofList l = Ideal.span {a}) : a ∈ nonZeroDivisors R := by
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hl
  have hb := (RingTheory.Sequence.isRegular_cons_iff R b []).mp hr |>.1
  have hm : b ∈ Ideal.span {a} := heq ▸ (Ideal.subset_span (List.mem_singleton_self b))
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hm
  apply mem_nonZeroDivisors_iff_left.mpr
  intro y hy
  apply hb (show b • y = b • (0:R) from ?_)
  change b*y=b*0
  rw [hc,mul_zero,mul_right_comm,hy,zero_mul]

private theorem isGeneric_at_bound {Z : Scheme.{u}} (δ : CycleDimensionFunction Z) (k : ℤ)
    (hZ : ∀ t,δ.dim t ≤ k) (z : Z) (hd : δ.dim z=k) : z ∈ genericPoints Z := by
  apply (mem_genericPoints_iff_coheight_zero z).mpr
  apply IsMax.coheight_eq_zero
  apply isMax_iff_forall_not_lt.mpr
  intro y hy
  have := δ.strictMono hy
  have := hZ y
  omega

private theorem section_germ_regular (δ : CycleDimensionFunction X) (k : ℤ) (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
    (hZ : ∀ t : sectionZeroScheme hM s,δ.dim (sectionZeroImmersion hM s t) ≤ k)
    (hr : RegularZeroAtExpectedPoints δ k 1 (sectionZeroIdeal hM s))
    (x : X) (hx : δ.dim x=k) (U : X.affineOpens) (hu : x ∈ U.val)
    (a : Γ(X,U.val)) (ha : (sectionZeroIdeal hM s).ideal U = Ideal.span {a}) :
    X.presheaf.germ U x hu a ∈ nonZeroDivisors (X.presheaf.stalk x) := by
  let I := sectionZeroIdeal hM s
  by_cases hw : x ∈ Set.range I.subschemeι
  · obtain ⟨z,rfl⟩ := hw
    have hgen := isGeneric_at_bound (δ.onClosed I.subschemeι) k hZ z hx
    obtain ⟨l,hl,hrl,hi⟩ := hr z hgen hx
    apply regular_of_generator _ l hl hrl
    rw [hi,closed_stalk_kernel I.subschemeι z U U.prop hu,Scheme.IdealSheafData.ker_subschemeι]
    change (Ideal.map _ ((sectionZeroIdeal hM s).ideal U)) = _
    rw [ha,Ideal.map_span,Set.image_singleton]
  · have hv : x ∉ I.support := fun h ↦ hw (I.range_subschemeι.ge h)
    have hI : I.ideal U = Ideal.span {a} := ha
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem hu,hI,X.zeroLocus_span,X.zeroLocus_singleton] at hv
    exact ((X.mem_basicOpen a x hu).mp (not_not.mp hv)).mem_nonZeroDivisors

/-- Equality with the actual embedded zero cycle, preserving the lengths of its
nilpotent generic stalks. The input fundamental cycle may be mixed-dimensional. -/
theorem lineBundleCapCycles_expectedZero (δ : CycleDimensionFunction X) (k : ℤ) (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
    (hX : ∀ t,δ.dim t ≤ k+1)
    (hZ : ∀ t : sectionZeroScheme hM s,δ.dim (sectionZeroImmersion hM s t) ≤ k)
    (hr : RegularZeroAtExpectedPoints δ k 1 (sectionZeroIdeal hM s)) :
    lineBundleCapCycles δ k hM (cycleDimensionPart δ (k+1) (fundamentalCycle X)) =
      QuotientAddGroup.mk (cycleDimensionPart δ k (closedSubschemeCycle (sectionZeroIdeal hM s))) := by
  let hn := sectionOnComponent_ne_zero_of_bound δ k hM s hZ
  rw [lineBundleCapCycles_fundamentalPart δ k hM s hn]
  apply congrArg (QuotientAddGroup.mk' (rationalEquivalences δ k))
  apply Subtype.ext
  ext x
  rw [cycleDimensionPart_apply]
  by_cases hx : δ.dim x = k
  · rw [ite_eq_left hx]
    let A := finiteFrameAtlas hM
    obtain ⟨i,hi,U,hu,a,ha,hg⟩ := zeroIdeal_germ_at A s x
    have ha' : (sectionZeroIdeal hM s).ideal U = Ideal.span {a} := ha
    have reg := section_germ_regular δ k hM s hZ hr x hx U hu a ha'
    rw [hg] at reg
    rw [dimensionSectionCut_order δ k hX hM s hn x hx (A.chart i) hi reg,
      closedSubschemeCycle_local_eq _ x U hu a ha',hg]
    rfl
  · rw [ite_eq_right hx]
    by_contra hnz
    exact hx ((mem_degreeCycles δ k _).mp (dimensionSectionIntersection δ k hM s hn).prop x hnz)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
