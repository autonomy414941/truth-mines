module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalRationalUnits
public import TruthMines.Core.RingTheory.LocalPrincipalIdeal
public import Mathlib.RingTheory.Ideal.UFD

/-! # Prime-divisor equations on locally factorial schemes
The prime of an affine chart corresponding to a height-one point
localizes to a height-one prime in the actual local ring at every
specialization. Local unique factorization makes that prime principal;
finite ideal generators spread the equation to a basic-open chart. -/
@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order Set IsLocalRing
open TruthMines.Core.RingTheory.LocalPrincipalIdeal
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem affinePrime_mem_iff {U : X.Opens} (hU : IsAffineOpen U) (x : U) (a : Γ(X,U)) :
    a ∈ (hU.primeIdealOf x).asIdeal ↔
      X.presheaf.germ U x x.prop a ∈ maximalIdeal (X.presheaf.stalk x) := by
  rw [hU.primeIdealOf_eq_map_closedPoint]
  rfl

theorem affinePrime_notMem_iff_basicOpen {U : X.Opens} (hU : IsAffineOpen U) (x : U)
    (a : Γ(X,U)) : a ∉ (hU.primeIdealOf x).asIdeal ↔ x.val ∈ X.basicOpen a := by
  rw [affinePrime_mem_iff hU, IsLocalRing.notMem_maximalIdeal, ← X.mem_basicOpen a x x.prop]

theorem affinePrime_le_of_specializes {U : X.Opens} (hU : IsAffineOpen U) (y x : U)
    (hyx : y.val ⤳ x.val) : (hU.primeIdealOf y).asIdeal ≤ (hU.primeIdealOf x).asIdeal := by
  intro a ha
  by_contra hx
  have hu := (affinePrime_notMem_iff_basicOpen hU x a).1 hx
  exact (affinePrime_notMem_iff_basicOpen hU y a).2 (hyx.mem_open (X.basicOpen a).isOpen hu) ha

theorem affinePrime_map_basicOpen {U : X.Opens} (hU : IsAffineOpen U)
    (s : Γ(X,U)) (y : U) (hy : y.val ∈ X.basicOpen s) :
    (hU.primeIdealOf y).asIdeal.map
      (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom =
    ((hU.basicOpen s).primeIdealOf ⟨y.val,hy⟩).asIdeal := by
  let B := X.basicOpen s
  let f := (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom
  letI : Algebra Γ(X,U) Γ(X,B) := f.toAlgebra
  letI : IsLocalization.Away s Γ(X,B) := hU.isLocalization_basicOpen s
  have H : (((hU.basicOpen s).primeIdealOf ⟨y.val,hy⟩).asIdeal).under Γ(X,U) =
      (hU.primeIdealOf y).asIdeal := by
    ext a
    change f a ∈ ((hU.basicOpen s).primeIdealOf ⟨y.val,hy⟩).asIdeal ↔ _
    rw [affinePrime_mem_iff (hU.basicOpen s), affinePrime_mem_iff hU]
    change X.presheaf.germ B y hy ((X.presheaf.map (homOfLE (X.basicOpen_le s)).op) a) ∈ _ ↔ _
    rw [X.presheaf.germ_res_apply]
  change (hU.primeIdealOf y).asIdeal.map f = _
  rw [← H]
  exact IsLocalization.map_under (Submonoid.powers s) Γ(X,B) _

theorem affinePrime_map_basicOpen_outside {U : X.Opens} (hU : IsAffineOpen U)
    (s : Γ(X,U)) (y : U) (hy : y.val ∉ X.basicOpen s) :
    (hU.primeIdealOf y).asIdeal.map
      (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom = ⊤ := by
  let B := X.basicOpen s
  let f := (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom
  letI : Algebra Γ(X,U) Γ(X,B) := f.toAlgebra
  letI : IsLocalization.Away s Γ(X,B) := hU.isLocalization_basicOpen s
  have hs : s ∈ (hU.primeIdealOf y).asIdeal := by
    by_contra h
    exact hy ((affinePrime_notMem_iff_basicOpen hU y s).1 h)
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem f hs)
    (IsLocalization.map_units (M := Submonoid.powers s) Γ(X,B) ⟨s,⟨1,pow_one _⟩⟩)

/-- Every specialization of a genuine codimension-one point admits
an affine neighborhood on which the affine prime is principal. -/
theorem primeDivisor_affineEquation
    (hUF : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    {y x : X} (hy : coheight y = 1) (hyx : y ⤳ x) :
    ∃ (U : X.Opens) (hU : IsAffineOpen U) (hx : x ∈ U) (hyU : y ∈ U)
      (a : Γ(X,U)), a ≠ 0 ∧ (hU.primeIdealOf ⟨y,hyU⟩).asIdeal = Ideal.span {a} := by
  obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ (⊤ : X.Opens) from trivial) (⊤ : X.Opens).isOpen
  have hyU := hyx.mem_open U.isOpen hx
  let R := Γ(X,U)
  let S := X.presheaf.stalk x
  let P := (hU.primeIdealOf ⟨y,hyU⟩).asIdeal
  let Q := (hU.primeIdealOf ⟨x,hx⟩).asIdeal
  letI : Nonempty U := ⟨⟨x,hx⟩⟩
  letI : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  letI : Algebra R S := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x,hx⟩
  letI : IsLocalization.AtPrime S Q := hU.isLocalization_stalk ⟨x,hx⟩
  letI : UniqueFactorizationMonoid S := hUF x
  letI : P.IsPrime := inferInstanceAs ((hU.primeIdealOf ⟨y,hyU⟩).asIdeal.IsPrime)
  have hp : P.height = 1 := by
    change (hU.primeIdealOf ⟨y,hyU⟩).asIdeal.height = 1
    rw [affinePrime_height U hU, hU.fromSpec_primeIdealOf ⟨y,hyU⟩,hy]
  have hd : Disjoint (Q.primeCompl : Set R) P := Set.disjoint_left.mpr
    (fun b hb hbp => hb (affinePrime_le_of_specializes hU ⟨y,hyU⟩ ⟨x,hx⟩ hyx hbp))
  letI : (P.map (algebraMap R S)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl S P inferInstance hd
  have hp' : (P.map (algebraMap R S)).height = 1 := by
    rw [← IsLocalization.height_under Q.primeCompl,
      IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl S inferInstance hd]
    exact hp
  have hpr : (P.map (algebraMap R S)).IsPrincipal :=
    UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hp'
  obtain ⟨a,ha,s,hs,H⟩ := exists_principal_basicOpen.{u,u,u} P Q S hpr
  let B := X.basicOpen s
  have hxB : x ∈ B := (affinePrime_notMem_iff_basicOpen hU ⟨x,hx⟩ s).1 hs
  have hyB := hyx.mem_open B.isOpen hxB
  letI : Nonempty B := ⟨⟨x,hxB⟩⟩
  let F := (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom
  letI : Algebra R Γ(X,B) := F.toAlgebra
  letI : IsLocalization.Away s Γ(X,B) := hU.isLocalization_basicOpen s
  let b := F a
  have he : ((hU.basicOpen s).primeIdealOf ⟨y,hyB⟩).asIdeal = Ideal.span {b} :=
    (affinePrime_map_basicOpen hU s ⟨y,hyU⟩ hyB).symm.trans (H Γ(X,B))
  have hheight : ((hU.basicOpen s).primeIdealOf ⟨y,hyB⟩).asIdeal.height = 1 := by
    rw [affinePrime_height B (hU.basicOpen s), (hU.basicOpen s).fromSpec_primeIdealOf ⟨y,hyB⟩,hy]
  have hb : b ≠ 0 := by
    intro hz
    rw [hz,Ideal.span_singleton_zero] at he
    rw [he,Ideal.height_bot] at hheight
    exact zero_ne_one hheight
  exact ⟨B,hU.basicOpen s,hxB,hyB,b,hb,he⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
