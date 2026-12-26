module
public import TruthMines.Core.Geometry.EtaleMotives.EtaleHenselianLocal
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.PurelyInseparable.Basic
/-!
# Finite algebras over henselian local rings

Stacks, Lemma 59.32.5 (03QJ) and Algebra, Lemma 10.153.3 (04GG).
Every module-finite algebra over an arbitrary henselian local ring
is a finite product of henselian local algebras. No noetherian,
flatness, or separability hypothesis on the finite algebra is used.

The existing étale neighborhood decomposition of finite fibers
descends by the henselian-local section. Chinese remaindering
gives the genuine quotient factors. To prove that a finite local
algebra is henselian, the factor of a monic root algebra containing
a simple residual root is considered: its scalar map is injective
by a unit coefficient of the idempotent in the true power basis,
and surjective by Nakayama's lemma. Strict henselianity also
passes to finite local algebras.
-/
@[expose] public section
open scoped TensorProduct
open Function
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open TruthMines.Core.Geometry.EtaleMotives.EtaleHenselianLocal
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace TruthMines.Core.Geometry.EtaleMotives.HenselianFiniteAlgebra
variable {R : Type u} [CommRing R] [HenselianLocalRing R]
variable {B : Type u} [CommRing B] [Algebra R B] [Algebra.Etale R B]

/-- A rational residue point of an actual étale algebra over a henselian
local ring lifts to an algebra retraction. -/
theorem exists_etale_retraction (f : B →ₐ[R] ResidueField R) :
    ∃ g : B →ₐ[R] R, (residue R).comp g.toRingHom = f.toRingHom := by
  let q := Spec.map (CommRingCat.ofHom (algebraMap R B))
  letI : Etale q := (HasRingHomProperty.Spec_iff (P := @Etale)).2 (RingHom.etale_algebraMap.mpr inferInstance)
  let y := Spec.map (CommRingCat.ofHom f.toRingHom)
  have hy : y ≫ q = closedResidueMap R := by
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext f.comp_algebraMap
  obtain ⟨l,hl,hr⟩ := etaleResidualPointSection q y hy
  let g : B →ₐ[R] R :=
    ⟨(Spec.preimage l).hom, by
      intro r
      have h : CommRingCat.ofHom (algebraMap R B) ≫ Spec.preimage l = 𝟙 _ := by
        apply Spec.map_injective
        rw [Spec.map_comp,Spec.map_preimage,Spec.map_id]
        exact hl
      exact congrArg (fun φ : CommRingCat.of R ⟶ CommRingCat.of R => φ r) h⟩
  refine ⟨g,?_⟩
  ext b
  have h : Spec.preimage l ≫ CommRingCat.ofHom (residue R) = CommRingCat.ofHom f.toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage]
    exact hr
  exact congrArg (fun φ : CommRingCat.of B ⟶ CommRingCat.of (ResidueField R) => φ b) h

abbrev baseMaximalIdeal := maximalIdeal R

def localResidueEquiv : ResidueField R ≃+* (baseMaximalIdeal (R:=R)).ResidueField := by
  change (R ⧸ baseMaximalIdeal (R:=R)) ≃+* (baseMaximalIdeal (R:=R)).ResidueField
  exact RingEquiv.ofBijective (algebraMap (R ⧸ baseMaximalIdeal (R:=R)) (baseMaximalIdeal (R:=R)).ResidueField)
    (Ideal.bijective_algebraMap_quotient_residueField _)

theorem localResidueEquiv_residue (r : R) :
    localResidueEquiv (R:=R) (residue R r) = algebraMap R (baseMaximalIdeal (R:=R)).ResidueField r := by
  change algebraMap (R ⧸ baseMaximalIdeal (R:=R)) (baseMaximalIdeal (R:=R)).ResidueField ((Ideal.Quotient.mk _) r) = _
  rw [IsScalarTower.algebraMap_apply R (R ⧸ baseMaximalIdeal (R:=R)) (baseMaximalIdeal (R:=R)).ResidueField]
  rfl

variable (P : Ideal B) [P.IsPrime] [P.LiesOver (baseMaximalIdeal (R:=R))]
variable (hP : Function.Bijective (Ideal.ResidueField.mapₐ (baseMaximalIdeal (R:=R)) P (Algebra.ofId _ _) (P.over_def _)))

abbrev neighborResidueEquiv : (baseMaximalIdeal (R:=R)).ResidueField ≃+* P.ResidueField :=
  RingEquiv.ofBijective (Ideal.ResidueField.mapₐ (baseMaximalIdeal (R:=R)) P (Algebra.ofId _ _) (P.over_def _)).toRingHom hP

def rationalResiduePoint : B →ₐ[R] ResidueField R where
  toRingHom := (localResidueEquiv (R:=R)).symm.toRingHom.comp
    ((neighborResidueEquiv P hP).symm.toRingHom.comp (algebraMap B P.ResidueField))
  commutes' r := by
    apply (localResidueEquiv (R:=R)).injective
    apply (neighborResidueEquiv P hP).injective
    change neighborResidueEquiv P hP (localResidueEquiv (R:=R) ((localResidueEquiv (R:=R)).symm
      ((neighborResidueEquiv P hP).symm (algebraMap B P.ResidueField (algebraMap R B r))))) =
      neighborResidueEquiv P hP (localResidueEquiv (R:=R) (algebraMap R (ResidueField R) r))
    rw [RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply,ResidueField.algebraMap_eq,localResidueEquiv_residue]
    change _ = Ideal.ResidueField.mapₐ (baseMaximalIdeal (R:=R)) P (Algebra.ofId _ _) (P.over_def _)
      (algebraMap R (baseMaximalIdeal (R:=R)).ResidueField r)
    rw [AlgHom.commutes,IsScalarTower.algebraMap_apply R B P.ResidueField]

theorem rationalResiduePoint_ker :
    RingHom.ker (rationalResiduePoint P hP).toRingHom = P := by
  ext b
  rw [RingHom.mem_ker]
  change (localResidueEquiv (R:=R)).symm ((neighborResidueEquiv P hP).symm (algebraMap B P.ResidueField b)) = 0 ↔ _
  rw [map_eq_zero_iff _ (localResidueEquiv (R:=R)).symm.injective,map_eq_zero_iff _ (neighborResidueEquiv P hP).symm.injective]
  rw [← RingHom.mem_ker,Ideal.ker_algebraMap_residueField]

include hP in
theorem exists_etale_retraction_at :
    ∃ g : B →ₐ[R] R, (maximalIdeal R).comap g.toRingHom = P := by
  obtain ⟨g,hg⟩ := exists_etale_retraction (rationalResiduePoint P hP)
  refine ⟨g,?_⟩
  rw [← IsLocalRing.ker_residue, RingHom.comap_ker, hg, rationalResiduePoint_ker P hP]


section Finite
variable (R) (S : Type v) [CommRing S] [Algebra R S] [Module.Finite R S]

private theorem finitePrimeOverMaximal (q : Ideal S) [q.IsPrime] [q.LiesOver (maximalIdeal R)] : q.IsMaximal :=
  Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R:=R) q (by rw [← Ideal.over_def q (maximalIdeal R)]; infer_instance)

private theorem finiteMaximalOver (q : Ideal S) [q.IsMaximal] : q.LiesOver (maximalIdeal R) := by
  constructor
  exact (IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R:=R) q)).symm

private theorem idempotent_zero_if_all_maximal {d : S} (hd : IsIdempotentElem d)
    (hm : ∀ q : Ideal S, q.IsMaximal → d ∈ q) : d = 0 := by
  have hu : IsUnit (1-d) := by
    by_contra h
    have hn : Ideal.span {1-d} ≠ (⊤ : Ideal S) := by
      intro hh
      exact h (Ideal.span_singleton_eq_top.mp hh)
    obtain ⟨q,hq,hle⟩ := Ideal.exists_le_maximal _ hn
    exact hq.ne_top (Ideal.eq_top_of_isUnit_mem _ (by
      have hs := hle (Ideal.subset_span (by simp : 1-d ∈ ({1-d} : Set S)))
      simpa using q.add_mem hs (hm q hq)) isUnit_one)
  have hz : d * (1-d) = 0 := by rw [mul_sub,mul_one,hd.eq,sub_self]
  obtain ⟨u,hu⟩ := hu
  calc
    d = d * (1-d) * ↑u⁻¹ := by rw [← hu,mul_assoc,Units.mul_inv,mul_one]
    _ = 0 := by rw [hz,zero_mul]

include R in
/-- Finite algebra over a henselian local ring: an actual finite
orthogonal idempotent family isolates exactly the maximal ideals. -/
theorem exists_finite_orthogonal_maximal :
    ∃ (n : ℕ) (d : Fin n → S) (hd : CompleteOrthogonalIdempotents d)
      (q : Fin n → Ideal S), (∀ i, (q i).IsMaximal ∧ d i ∉ q i) ∧
        ∀ (Q : Ideal S), Q.IsMaximal → ∀ i, d i ∉ Q → Q = q i := by
  let p := maximalIdeal R
  obtain ⟨B,_,_,_,P,_,_,n,e,he,P',hprime,hlying,hP,hnon,H⟩ :=
    Algebra.exists_etale_completeOrthogonalIdempotents_forall_liesOver_eq (S:=S) p
  obtain ⟨g,hg⟩ := exists_etale_retraction_at P hP
  let f : B →ₐ[R] S := (Algebra.ofId R S).comp g
  let θ : B ⊗[R] S →ₐ[R] S := Algebra.TensorProduct.lift f (AlgHom.id R S) (fun x y => Commute.all _ _)
  have hθL : θ.toRingHom.comp (algebraMap B (B ⊗[R] S)) = (algebraMap R S).comp g.toRingHom := by
    ext b
    change θ (b ⊗ₜ[R] (1:S)) = _
    simp [θ,f]
  have hθR : θ.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom = RingHom.id S := by
    ext z
    change θ ((1:B) ⊗ₜ[R] z) = z
    simp [θ]
  have hθover (Q : Ideal S) [Q.IsMaximal] : (Q.comap θ.toRingHom).LiesOver P := by
    have hQ : Q.LiesOver p := finiteMaximalOver R S Q
    constructor
    symm
    change (Q.comap θ.toRingHom).comap (algebraMap B (B ⊗[R] S)) = P
    rw [Ideal.comap_comap,hθL,← Ideal.comap_comap]
    change (Q.under R).comap g.toRingHom = P
    rw [← Q.over_def p]
    exact hg
  let d' := θ ∘ e
  have hd' : CompleteOrthogonalIdempotents d' := by
    change CompleteOrthogonalIdempotents (θ.toRingHom ∘ e)
    exact he.map _
  have hlast : d' (.last n) = 0 := by
    apply idempotent_zero_if_all_maximal S (hd'.idem _)
    intro Q hQ
    letI := hQ
    have h := H (Q.comap θ.toRingHom) inferInstance (hθover Q)
    exact h.1
  let d : Fin n → S := fun i => d' i.castSucc
  have hd : CompleteOrthogonalIdempotents d :=
    ⟨hd'.toOrthogonalIdempotents.embedding ⟨Fin.castSucc, Fin.castSucc_injective _⟩, by
      have h := hd'.complete
      rw [Fin.sum_univ_castSucc,hlast,add_zero] at h
      exact h⟩
  let q : Fin n → Ideal S := fun i => (P' i).comap Algebra.TensorProduct.includeRight.toRingHom
  have hqPrime (i : Fin n) : (q i).IsPrime := by
    letI := hprime i
    infer_instance
  have hqOver (i : Fin n) : (q i).LiesOver p := by
    letI := hprime i
    letI := hlying i
    let Q := (Ideal.fiberIsoOfBijectiveResidueField (S:=S) hP) ⟨P' i, hprime i,hlying i⟩
    have h : Q.1 = q i := Ideal.comap_fiberIsoOfBijectiveResidueField_apply hP _
    rw [← h]
    exact Q.2.2
  have hqMax (i : Fin n) : (q i).IsMaximal := by
    haveI := hqPrime i
    haveI := hqOver i
    exact finitePrimeOverMaximal R S (q i)
  have hqLift (i : Fin n) : (q i).comap θ.toRingHom = P' i := by
    letI := hqMax i
    letI := hprime i
    letI := hlying i
    letI := hθover (q i)
    apply Ideal.eq_of_comap_eq_comap_of_bijective_residueFieldMap hP
    rw [Ideal.comap_comap,hθR,Ideal.comap_id]
  refine ⟨n,d,hd,q,fun i => ⟨hqMax i,?_⟩,?_⟩
  · intro h
    have h' : e i.castSucc ∈ (q i).comap θ.toRingHom := h
    rw [hqLift] at h'
    exact hnon i h'
  · intro Q hQ i hQi
    letI := hQ
    have hh := (H (Q.comap θ.toRingHom) inferInstance (hθover Q)).2 i hQi
    have h' := congrArg (fun J : Ideal (B ⊗[R] S) =>
      J.comap Algebra.TensorProduct.includeRight.toRingHom) hh
    rw [Ideal.comap_comap,hθR,Ideal.comap_id] at h'
    exact h'


section LocalFactors
variable {n : ℕ} (d : Fin n → S) (hd : CompleteOrthogonalIdempotents d)
abbrev componentIdeal (i : Fin n) : Ideal S := Ideal.span {1-d i}
include hd

private theorem componentIdeal_le_of_nonmem (i : Fin n) (Q : Ideal S) [Q.IsPrime] (hQ : d i ∉ Q) :
    componentIdeal S d i ≤ Q := by
  apply Ideal.span_le.mpr
  intro x hx
  obtain rfl : x = 1 - d i := Set.mem_singleton_iff.mp hx
  have hz : d i * (1-d i) = 0 := by rw [mul_sub,mul_one,(hd.idem i).eq,sub_self]
  exact ((show Q.IsPrime from inferInstance).mem_or_mem (hz.symm ▸ Q.zero_mem)).resolve_left hQ

theorem componentIdeals_coprime : Pairwise (IsCoprime on componentIdeal S d) := by
  intro i j hij
  apply Ideal.isCoprime_iff_sup_eq.mpr
  rw [Ideal.eq_top_iff_one]
  have hi : 1-d i ∈ componentIdeal S d i := Ideal.subset_span (by simp)
  have hj : 1-d j ∈ componentIdeal S d j := Ideal.subset_span (by simp)
  have h₁ : 1-d i ∈ componentIdeal S d i ⊔ componentIdeal S d j := (show componentIdeal S d i ≤ componentIdeal S d i ⊔ componentIdeal S d j from le_sup_left) hi
  have h₂ : d i * (1-d j) ∈ componentIdeal S d i ⊔ componentIdeal S d j :=
    (show componentIdeal S d j ≤ componentIdeal S d i ⊔ componentIdeal S d j from le_sup_right) ((componentIdeal S d j).mul_mem_left _ hj)
  have h := (componentIdeal S d i ⊔ componentIdeal S d j).add_mem h₁ h₂
  rw [mul_sub,mul_one,hd.ortho hij,sub_zero,sub_add_cancel] at h
  exact h

theorem componentIdeals_inf : ⨅ i, componentIdeal S d i = ⊥ := by
  apply le_antisymm _ bot_le
  intro a ha
  rw [Ideal.mem_bot]
  have h (i : Fin n) : d i * a = 0 := by
    have hm : a ∈ componentIdeal S d i := Ideal.mem_iInf.mp ha i
    obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp hm
    rw [ht,← mul_assoc,mul_sub,mul_one,(hd.idem i).eq,sub_self,zero_mul]
  calc
    a = (∑ i, d i) * a := by rw [hd.complete,one_mul]
    _ = 0 := by simp [Finset.sum_mul,h]

/-- Canonical quotient presentation of the idempotent product decomposition as an algebra. -/
def finiteComponentEquiv : S ≃ₐ[R] Π i : Fin n, S ⧸ componentIdeal S d i :=
  AlgEquiv.ofRingEquiv (f := (RingEquiv.quotientBot S).symm.trans
    ((Ideal.quotEquivOfEq (componentIdeals_inf S d hd).symm).trans
      (Ideal.quotientInfRingEquivPiQuotient _ (componentIdeals_coprime S d hd)))) (fun _ => rfl)

@[simp] theorem finiteComponentEquiv_apply (a : S) (i : Fin n) :
    finiteComponentEquiv R S d hd a i = Ideal.Quotient.mk _ a := rfl

theorem componentIsLocal (q : Fin n → Ideal S)
    (hq : ∀ i, (q i).IsMaximal ∧ d i ∉ q i)
    (hu : ∀ Q : Ideal S, Q.IsMaximal → ∀ i, d i ∉ Q → Q = q i) (i : Fin n) :
    IsLocalRing (S ⧸ componentIdeal S d i) := by
  let I := componentIdeal S d i
  let π := Ideal.Quotient.mk I
  haveI := (hq i).1
  have hle : I ≤ q i := componentIdeal_le_of_nonmem S d hd i (q i) (hq i).2
  have hker : RingHom.ker π ≤ q i := by rw [Ideal.mk_ker]; exact hle
  have hm : ((q i).map π).IsMaximal := (hq i).1.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective hker
  apply IsLocalRing.of_unique_max_ideal ⟨(q i).map π,hm,?_⟩
  intro M hM
  haveI := hM
  have hM' : (M.comap π).IsMaximal := Ideal.comap_isMaximal_of_surjective π Ideal.Quotient.mk_surjective
  have hnon : d i ∉ M.comap π := by
    intro h
    have ha : 1-d i ∈ I := Ideal.subset_span (by simp)
    have hb : 1-d i ∈ M.comap π := by
      change π (1-d i) ∈ M
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact M.zero_mem
    apply hM'.ne_top
    rw [Ideal.eq_top_iff_one]
    simpa using (M.comap π).add_mem hb h
  have he := hu (M.comap π) hM' i hnon
  rw [← he,Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective]

end LocalFactors

include R in
theorem exists_finite_local_product :
    ∃ (n : ℕ) (d : Fin n → S) (hd : CompleteOrthogonalIdempotents d),
      (∀ i, IsLocalRing (S ⧸ componentIdeal S d i) ∧ Module.Finite R (S ⧸ componentIdeal S d i)) ∧
      Nonempty (S ≃ₐ[R] Π i : Fin n, S ⧸ componentIdeal S d i) := by
  obtain ⟨n,d,hd,q,hq,hu⟩ := exists_finite_orthogonal_maximal R S
  exact ⟨n,d,hd,fun i => ⟨componentIsLocal S d hd q hq hu i,inferInstance⟩,⟨finiteComponentEquiv R S d hd⟩⟩

end Finite

section SimpleComponent
open Polynomial
variable {C : Type v} [CommRing C] [IsLocalRing C]
variable (f : C[X]) (hf : f.Monic) (a₀ : C)
variable (ha : f.eval a₀ ∈ maximalIdeal C) (hd : IsUnit (f.derivative.eval a₀))

include ha in
theorem residualRoot : f.eval₂ (residue C) (residue C a₀) = 0 := by
  rw [Polynomial.eval₂_hom]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ha

abbrev residualEvaluation : AdjoinRoot f →+* ResidueField C :=
  AdjoinRoot.lift (residue C) (residue C a₀) (residualRoot f a₀ ha)

@[simp] theorem residualEvaluation_const (b : C) :
    residualEvaluation f a₀ ha (algebraMap C (AdjoinRoot f) b) = residue C b :=
  AdjoinRoot.lift_of _

variable (d : AdjoinRoot f) (he : IsIdempotentElem d)
abbrev rootComponent := AdjoinRoot f ⧸ Ideal.span {1-d}
abbrev componentMap : AdjoinRoot f →ₐ[C] rootComponent f d := Ideal.Quotient.mkₐ C _

variable (hn : residualEvaluation f a₀ ha d ≠ 0)

include hf he hn in
theorem rootComponent_injective :
    Function.Injective (algebraMap C (rootComponent f d)) := by
  let b := AdjoinRoot.powerBasisAux' hf
  have hcoeff : ∃ i, residue C (b.repr d i) ≠ 0 := by
    by_contra! h
    apply hn
    rw [← b.sum_repr d,map_sum]
    simp only [Algebra.smul_def,map_mul,residualEvaluation_const,h,zero_mul,Finset.sum_const_zero]
  obtain ⟨i,hi⟩ := hcoeff
  have hu : IsUnit (b.repr d i) := (residue_ne_zero_iff_isUnit _).mp hi
  apply (injective_iff_map_eq_zero (algebraMap C (rootComponent f d))).2
  intro c hc
  have hmem : algebraMap C (AdjoinRoot f) c ∈ Ideal.span ({1-d} : Set (AdjoinRoot f)) :=
    Ideal.Quotient.eq_zero_iff_mem.mp hc
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp hmem
  have hmul : c • d = 0 := by
    rw [Algebra.smul_def,ht]
    calc
      (1-d)*t*d = (d*(1-d))*t := by ring
      _ = 0 := by rw [mul_sub,mul_one,he.eq,sub_self,zero_mul]
  have hr : c * b.repr d i = 0 := by
    have hh := congrArg (fun z => b.repr z i) hmul
    simpa using hh
  obtain ⟨u,hu⟩ := hu
  calc
    c = c * b.repr d i * ↑u⁻¹ := by rw [← hu,mul_assoc,Units.mul_inv,mul_one]
    _ = 0 := by rw [hr,zero_mul]

include he hn in
theorem rootComponent_residue_lift :
    ∃ j : rootComponent f d →+* ResidueField C,
      j.comp (componentMap f d).toRingHom = residualEvaluation f a₀ ha := by
  have hker : Ideal.span ({1-d} : Set (AdjoinRoot f)) ≤ RingHom.ker (residualEvaluation f a₀ ha) := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain rfl : x = 1-d := Set.mem_singleton_iff.mp hx
    change residualEvaluation f a₀ ha (1-d) = 0
    rw [map_sub,map_one]
    have h := he.map (residualEvaluation f a₀ ha)
    have h' : residualEvaluation f a₀ ha d = 1 := by
      have hz : residualEvaluation f a₀ ha d * (residualEvaluation f a₀ ha d - 1) = 0 := by
        rw [mul_sub,mul_one,h.eq,sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)
    rw [h',sub_self]
  let j := Ideal.Quotient.lift _ (residualEvaluation f a₀ ha) hker
  exact ⟨j,rfl⟩

include hf hd he hn in
theorem rootComponent_surjective [IsLocalRing (rootComponent f d)] :
    Function.Surjective (algebraMap C (rootComponent f d)) := by
  let D := rootComponent f d
  let π := componentMap f d
  let z : D := π (AdjoinRoot.root f)
  obtain ⟨j,hj⟩ := rootComponent_residue_lift f a₀ ha d he hn
  have hjconst (c : C) : j (algebraMap C D c) = residue C c := by
    change (j.comp π.toRingHom) (algebraMap C (AdjoinRoot f) c) = _
    rw [hj,residualEvaluation_const]
  have hjSurj : Function.Surjective j := by
    intro x
    obtain ⟨c,rfl⟩ := residue_surjective x
    exact ⟨algebraMap C D c,hjconst c⟩
  letI : IsLocalRing D := inferInstanceAs (IsLocalRing (rootComponent f d))
  letI : IsLocalHom j := IsLocalHom.of_surjective j hjSurj
  let g := f /ₘ (X - Polynomial.C a₀)
  have hgeval : g.eval a₀ = f.derivative.eval a₀ := by
    have hh := congrArg (Polynomial.eval a₀) (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative f a₀)
    simpa [g] using hh
  have hgz : IsUnit (aeval z g) := by
    apply isUnit_of_map_unit j
    have hπ : aeval z g = π (AdjoinRoot.mk f g) := by
      rw [← AdjoinRoot.aeval_eq,← aeval_algHom_apply]
    rw [hπ]
    change IsUnit ((j.comp π.toRingHom) (AdjoinRoot.mk f g))
    rw [hj,AdjoinRoot.lift_mk,Polynomial.eval₂_hom,hgeval]
    exact hd.map _
  let I : Ideal D := Ideal.map (algebraMap C D) (maximalIdeal C)
  have hfz : aeval z f = 0 := AdjoinRoot.aeval_algHom_eq_zero f π
  have hroot : z - algebraMap C D a₀ ∈ I := by
    have hpol := X_sub_C_mul_divByMonic_eq_sub_modByMonic f a₀
    rw [modByMonic_X_sub_C_eq_C_eval] at hpol
    have hm := congrArg (fun p : C[X] => aeval z p) hpol
    change aeval z ((X-Polynomial.C a₀)*g) = _ at hm
    simp only [map_mul,map_sub,aeval_X,aeval_C,hfz,zero_sub] at hm
    have h₁ : (z - algebraMap C D a₀) * aeval z g ∈ I := by
      rw [hm]
      exact I.neg_mem (Ideal.mem_map_of_mem _ ha)
    obtain ⟨u,hu⟩ := hgz
    have h₂ := I.mul_mem_left (↑u⁻¹) h₁
    have hEq : (↑u⁻¹ : D) * ((z - algebraMap C D a₀) * aeval z g) =
        z - algebraMap C D a₀ := by
      rw [← hu]
      calc
        _ = (z - algebraMap C D a₀) * ((↑u⁻¹ : D) * ↑u) := by ring
        _ = _ := by simp
    exact hEq ▸ h₂
  let τ : D →ₐ[C] D ⧸ I := Ideal.Quotient.mkₐ C I
  have hz : τ z = algebraMap C (D ⧸ I) a₀ := by
    have h := Ideal.Quotient.eq.mpr hroot
    exact h
  let M := (Algebra.linearMap C D).range
  letI : Module.Finite C (AdjoinRoot f) := hf.finite_adjoinRoot
  letI : Module.Finite C D := inferInstance
  have hs : ⊤ ≤ M ⊔ maximalIdeal C • (⊤ : Submodule C D) := by
    intro y _
    obtain ⟨y',rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨t,rfl⟩ := AdjoinRoot.mk_surjective y'
    change π (AdjoinRoot.mk f t) ∈ M ⊔ _
    let c := t.eval a₀
    refine Submodule.mem_sup.mpr ⟨algebraMap C D c,⟨c,rfl⟩,π (AdjoinRoot.mk f t) - algebraMap C D c,?_,by ring⟩
    rw [Ideal.smul_top_eq_map]
    change π (AdjoinRoot.mk f t) - algebraMap C D c ∈ I
    apply Ideal.Quotient.eq.mp
    change τ (π (AdjoinRoot.mk f t)) = algebraMap C (D ⧸ I) c
    rw [← AdjoinRoot.aeval_eq,← aeval_algHom_apply,← aeval_algHom_apply,hz]
    exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval a₀ t
  have ht : M = ⊤ := top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot
    (Module.finite_def.mp inferInstance) (IsLocalRing.maximalIdeal_le_jacobson ⊥) hs)
  exact LinearMap.range_eq_top.mp ht

end SimpleComponent

section HenselianFactors
open Polynomial
variable (R) (C : Type v) [CommRing C] [Algebra R C] [Module.Finite R C] [IsLocalRing C]

include R in
/-- A finite local algebra over a henselian local ring is itself henselian. -/
theorem finiteLocal_henselian : HenselianLocalRing C where
  is_henselian f hf a₀ ha hd := by
    let A := AdjoinRoot f
    letI : Module.Finite C A := hf.finite_adjoinRoot
    letI : Module.Finite R A := Module.Finite.trans C A
    let ev := residualEvaluation f a₀ ha
    have hev : Function.Surjective ev := by
      intro x
      obtain ⟨b,rfl⟩ := residue_surjective x
      exact ⟨algebraMap C A b,residualEvaluation_const f a₀ ha b⟩
    let Q := RingHom.ker ev
    have hQ : Q.IsMaximal := RingHom.ker_isMaximal_of_surjective ev hev
    obtain ⟨n,d,he,q,hq,hu⟩ := exists_finite_orthogonal_maximal R A
    have hnon : ∃ i, d i ∉ Q := by
      by_contra! h
      have h₁ : (∑ i : Fin n, d i) ∈ Q := Q.sum_mem (fun i _ => h i)
      rw [he.complete] at h₁
      apply hQ.ne_top
      rw [Ideal.eq_top_iff_one]
      exact h₁
    obtain ⟨i,hi⟩ := hnon
    let D := rootComponent f (d i)
    let π := componentMap f (d i)
    haveI : IsLocalRing D := componentIsLocal A d he q hq hu i
    have hevnon : ev (d i) ≠ 0 := hi
    have hinj : Function.Injective (algebraMap C D) := rootComponent_injective f hf a₀ ha (d i) (he.idem i) hevnon
    have hsurj : Function.Surjective (algebraMap C D) :=
      rootComponent_surjective f hf a₀ ha hd (d i) (he.idem i) hevnon
    obtain ⟨b,hb⟩ := hsurj (π (AdjoinRoot.root f))
    refine ⟨b,?_,?_⟩
    · change f.eval b = 0
      apply hinj
      rw [map_zero,← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,hb]
      exact AdjoinRoot.aeval_algHom_eq_zero f π
    · obtain ⟨j,hj⟩ := rootComponent_residue_lift f a₀ ha (d i) (he.idem i) hevnon
      have h := congrArg j hb
      change (j.comp π.toRingHom) (algebraMap C A b) = (j.comp π.toRingHom) (AdjoinRoot.root f) at h
      rw [hj,residualEvaluation_const,AdjoinRoot.lift_root] at h
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change residue C (b-a₀) = 0
      rw [map_sub,h,sub_self]


include R in
theorem finiteLocal_isLocalHom : IsLocalHom (algebraMap R C) := by
  constructor
  intro a ha
  by_contra h
  have hm : a ∈ maximalIdeal R := h
  have hq := finiteMaximalOver R C (maximalIdeal C)
  have hm' : a ∈ (maximalIdeal C).comap (algebraMap R C) := by
    change a ∈ (maximalIdeal C).under R
    rw [← (maximalIdeal C).over_def (maximalIdeal R)]
    exact hm
  exact hm' ha

/-- A finite local algebra over a strictly henselian local ring has
separably closed residue field as well. -/
theorem finiteLocal_residue_isSepClosed [IsSepClosed (ResidueField R)] :
    IsSepClosed (ResidueField C) := by
  letI : IsLocalHom (algebraMap R C) := finiteLocal_isLocalHom R C
  letI : Module.Finite R (ResidueField C) := Module.Finite.trans C _
  letI : Module.Finite (ResidueField R) (ResidueField C) :=
    Module.Finite.of_restrictScalars_finite R _ _
  exact Algebra.IsAlgebraic.isSepClosed (F := ResidueField R) (E := ResidueField C)

variable (S : Type v) [CommRing S] [Algebra R S] [Module.Finite R S]

/-- Stacks 59.32.5: every module-finite algebra over a henselian local
ring is a finite product of henselian local algebras. -/
theorem exists_finite_henselian_product :
    ∃ (n : ℕ) (d : Fin n → S) (hd : CompleteOrthogonalIdempotents d),
      (∀ i, HenselianLocalRing (S ⧸ componentIdeal S d i) ∧ Module.Finite R (S ⧸ componentIdeal S d i)) ∧
      Nonempty (S ≃ₐ[R] Π i : Fin n, S ⧸ componentIdeal S d i) := by
  obtain ⟨n,d,hd,hLocal,e⟩ := exists_finite_local_product R S
  refine ⟨n,d,hd,?_,e⟩
  intro i
  letI := (hLocal i).1
  letI := (hLocal i).2
  exact ⟨finiteLocal_henselian R _,inferInstance⟩

end HenselianFactors
end TruthMines.Core.Geometry.EtaleMotives.HenselianFiniteAlgebra
