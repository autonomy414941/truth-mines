/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.RingTheory.ReesAlgebra
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! # The genuine affine charts of the Rees blowup

The ordinary Rees algebra uses its native embedding in the polynomial ring.
Its degree-one projective charts are computed inside localization,
without regularity assumptions on the generator. See Stacks 31.33.2. -/

@[expose] public noncomputable section
open Polynomial
namespace TruthMines.Core.AlgebraicGeometry.Blowup
variable {R : Type*} [CommRing R] (I : Ideal R)

/-- The actual homogeneous polynomial component of the native Rees algebra. -/
def reesPiece (n : ℕ) : Submodule R (reesAlgebra I) :=
  Submodule.comap (reesAlgebra I).val.toLinearMap (Polynomial.monomial n).range

theorem mem_reesPiece {n : ℕ} (x : reesAlgebra I) :
    x ∈ reesPiece I n ↔ ∃ r : R, monomial n r = x.val :=
  Iff.rfl

instance reesPiecesGradedMonoid : SetLike.GradedMonoid (reesPiece I) where
  one_mem := ⟨1, by simp⟩
  mul_mem {i j x y} hx hy := by
    obtain ⟨p,hp⟩ := (mem_reesPiece I x).mp hx
    obtain ⟨q,hq⟩ := (mem_reesPiece I y).mp hy
    refine ⟨p*q,?_⟩
    change monomial (i+j) (p*q) = x.val*y.val
    rw [← monomial_mul_monomial,hp,hq]

theorem reesPieces_internal : DirectSum.IsInternal (reesPiece I) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro i
    let c := (lcoeff R i).comp (reesAlgebra I).val.toLinearMap
    have other : (⨆ j, ⨆ (_ : j ≠ i), reesPiece I j) ≤ LinearMap.ker c := by
      refine iSup_le fun j ↦ iSup_le fun hji x hx ↦ ?_
      obtain ⟨r,hr⟩ := (mem_reesPiece I x).mp hx
      change x.val.coeff i = 0
      rw [←hr, coeff_monomial,ite_eq_right hji]
    apply Disjoint.mono_right other
    rw [Submodule.disjoint_def]
    intro x hx hz
    obtain ⟨r,hr⟩ := (mem_reesPiece I x).mp hx
    change x.val.coeff i = 0 at hz
    rw [←hr,coeff_monomial,ite_eq_left rfl] at hz
    apply Subtype.ext
    change x.val = 0
    rw [←hr,hz,map_zero]
  · apply top_unique
    intro x _
    rw [reesAlgebra.as_sum_support x]
    apply Submodule.sum_mem
    intro i _
    exact (le_iSup (reesPiece I) i) ⟨x.val.coeff i,rfl⟩

/-- This grading is that of the embedded subalgebra in R[t], including
nonreduced rings and ideals with no finite generation assumption. -/
scoped instance reesGrading : GradedAlgebra (reesPiece I) :=
  (reesPieces_internal I).gradedAlgebra

end TruthMines.Core.AlgebraicGeometry.Blowup

open scoped nonZeroDivisors
namespace TruthMines.Core.AlgebraicGeometry.Blowup
universe u
variable {R : Type u} [CommRing R] (I : Ideal R) (a : I)

def ratio (b : I) : Localization.Away (a:R) :=
  algebraMap R _ b.val * IsLocalization.Away.invSelf (a:R)

def affineAlgebra : Subalgebra R (Localization.Away (a:R)) :=
  Algebra.adjoin R (Set.range (ratio I a))

def generator (b : I) : affineAlgebra I a := ⟨ratio I a b,Algebra.subset_adjoin ⟨b,rfl⟩⟩

theorem generator_mul : ∀ b : I, generator I a b * algebraMap R (affineAlgebra I a) (a:R) =
    algebraMap R (affineAlgebra I a) (b:R) := by
  intro b
  apply Subtype.ext
  change (algebraMap R (Localization.Away (a:R)) (b:R) * IsLocalization.Away.invSelf (a:R)) *
    algebraMap R (Localization.Away (a:R)) (a:R) = _
  rw [mul_assoc,mul_comm (IsLocalization.Away.invSelf (a:R)),IsLocalization.Away.mul_invSelf,mul_one]
  rfl

/-- Even when a is a zero divisor in R, its image in the affine blowup chart is regular. -/
theorem exceptional_regular : algebraMap R (affineAlgebra I a) (a:R) ∈ (affineAlgebra I a)⁰ := by
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  apply Subtype.ext
  have h := congrArg Subtype.val hz
  change z.val * algebraMap R (Localization.Away (a:R)) (a:R) = 0 at h
  exact (IsLocalization.Away.algebraMap_isUnit (S:=Localization.Away (a:R)) (a:R)).mul_left_eq_zero.mp h

/-- Scheme-theoretic (not just set-theoretic) inverse image of the centre on this chart. -/
theorem exceptional_ideal :
    I.map (algebraMap R (affineAlgebra I a)) = Ideal.span {algebraMap R (affineAlgebra I a) (a:R)} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro y hy
    change algebraMap R (affineAlgebra I a) y ∈ Ideal.span {algebraMap R (affineAlgebra I a) (a:R)}
    rw [Ideal.mem_span_singleton']
    exact ⟨generator I a ⟨y,hy⟩,generator_mul I a ⟨y,hy⟩⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem _ a.property

variable {S : Type*} [CommRing S] (f : R →+* S)
private abbrev locMap := IsLocalization.Away.map (Localization.Away (a:R)) (Localization.Away (f a)) f (a:R)

private theorem locMap_base (r : R) :
    locMap I a f (algebraMap R _ r) = algebraMap S (Localization.Away (f a)) (f r) :=
  IsLocalization.map_eq _ r

private theorem image_in_range (hI : ∀ b : I, f a ∣ f b) (x : affineAlgebra I a) :
    locMap I a f x.val ∈ (algebraMap S (Localization.Away (f a))).range := by
  obtain ⟨x,hh⟩ := x
  change x ∈ Algebra.adjoin R (Set.range (ratio I a)) at hh
  induction hh using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨b,rfl⟩ := hy
    obtain ⟨v,hv⟩ := hI b
    refine ⟨v,?_⟩
    apply (IsLocalization.Away.algebraMap_isUnit (S:=Localization.Away (f a)) (f a)).mul_right_injective
    have h := congrArg (locMap I a f) (congrArg Subtype.val (generator_mul I a b))
    change locMap I a f (ratio I a b * algebraMap R _ (a:R)) = locMap I a f (algebraMap R _ (b:R)) at h
    rw [map_mul,locMap_base,locMap_base,hv,map_mul] at h
    simpa only [mul_comm] using h.symm
  | algebraMap r => exact ⟨f r,(locMap_base I a f r).symm⟩
  | add y z _ _ hy hz => simpa only [map_add] using add_mem hy hz
  | mul y z _ _ hy hz => simpa only [map_mul] using mul_mem hy hz

private theorem range_lift (ha : f a ∈ S⁰) (hI : ∀ b : I, f a ∣ f b) :
    ∃ g : affineAlgebra I a →+* S, g.comp (algebraMap R _) = f := by
  let h := algebraMap S (Localization.Away (f a))
  have hi : Function.Injective h := IsLocalization.injective _ (Submonoid.powers_le.mpr ha)
  let e := RingEquiv.ofLeftInverse hi.hasLeftInverse.choose_spec
  let v := (locMap I a f).comp (affineAlgebra I a).val.toRingHom
  let w := v.codRestrict h.range (image_in_range I a f hI)
  refine ⟨e.symm.toRingHom.comp w,?_⟩
  apply RingHom.ext
  intro r
  change e.symm (w (algebraMap R _ r)) = f r
  apply e.injective
  rw [e.apply_symm_apply]
  apply Subtype.ext
  exact locMap_base I a f r

/-- The affine universal property of R[I/a]: target maps on which the
extended centre is generated by the regular image of a factor uniquely
through the actual affine blowup algebra. No Noetherian or domain hypothesis. -/
theorem existsUnique_lift (ha : f a ∈ S⁰) (hI : ∀ b : I, f a ∣ f b) :
    ∃! g : affineAlgebra I a →+* S, g.comp (algebraMap R _) = f := by
  obtain ⟨g,hg⟩ := range_lift I a f ha hI
  refine ⟨g,hg,?_⟩
  intro h hh
  have base (t : R) : h (algebraMap R _ t) = f t := DFunLike.congr_fun hh t
  have basg (t : R) : g (algebraMap R _ t) = f t := DFunLike.congr_fun hg t
  apply RingHom.ext
  rintro ⟨x,hx⟩
  change x ∈ Algebra.adjoin R (Set.range (ratio I a)) at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨b,rfl⟩ := hy
    change h (generator I a b) = g (generator I a b)
    apply sub_eq_zero.mp
    apply (mem_nonZeroDivisors_iff_right.mp ha)
    have comp (k : affineAlgebra I a →+* S) (bk : ∀ t : R, k (algebraMap R _ t)=f t) :
        k (generator I a b)*f a = f b := by rw [←bk a,←map_mul,generator_mul,bk]
    rw [sub_mul,comp h base,comp g basg,sub_self]
  | algebraMap r => exact (base r).trans (basg r).symm
  | add y z ymem zmem hy hz =>
    change h (⟨y,ymem⟩+⟨z,zmem⟩) = g (⟨y,ymem⟩+⟨z,zmem⟩)
    rw [map_add,map_add,hy,hz]
  | mul y z ymem zmem hy hz =>
    change h (⟨y,ymem⟩*⟨z,zmem⟩) = g (⟨y,ymem⟩*⟨z,zmem⟩)
    rw [map_mul,map_mul,hy,hz]

end TruthMines.Core.AlgebraicGeometry.Blowup

open Polynomial
namespace TruthMines.Core.AlgebraicGeometry.Blowup
variable {R : Type*} [CommRing R] (I : Ideal R) (a : I)

def reesMonomial (n : ℕ) (c : R) (h : c ∈ I^n) : reesAlgebra I :=
  ⟨monomial n c, reesAlgebra.monomial_mem.mpr h⟩

abbrev parameter : reesAlgebra I := reesMonomial I 1 a (by simpa only [pow_one] using a.property)

theorem parameter_mem : parameter I a ∈ reesPiece I 1 := ⟨a.val,rfl⟩

abbrev standardChart := HomogeneousLocalization.Away (reesPiece I) (parameter I a)

abbrev evaluated := (algebraMap R (Localization.Away (a:R))).comp
  ((Polynomial.evalRingHom 1).comp (reesAlgebra I).val.toRingHom)

private theorem eval_mono (n : ℕ) (c : R) (hc : c ∈ I^n) :
    evaluated I a (reesMonomial I n c hc) = algebraMap R _ c := by
  change algebraMap R _ (Polynomial.eval 1 (monomial n c)) = _
  simp

def chartEvaluation : standardChart I a →+* Localization.Away (a:R) :=
  (IsLocalization.Away.lift (S:=Localization.Away (parameter I a)) (g:=evaluated I a) (parameter I a)
    (by rw [parameter,eval_mono]; exact IsLocalization.Away.algebraMap_isUnit (S:=Localization.Away (a:R)) _)).comp
    (algebraMap (standardChart I a) _)

private theorem fraction_spec (n : ℕ) (x : reesAlgebra I) (hx : x ∈ reesPiece I (n • 1)) :
    chartEvaluation I a (HomogeneousLocalization.Away.mk _ (parameter_mem I a) n x hx) *
      algebraMap R (Localization.Away (a:R)) (a^n : R) = evaluated I a x := by
  let f : Localization.Away (parameter I a) →+* Localization.Away (a:R) :=
    IsLocalization.Away.lift (g:=evaluated I a) (parameter I a)
      (by rw [parameter, eval_mono]; exact IsLocalization.Away.algebraMap_isUnit (S:=Localization.Away (a:R)) _)
  let d : Submonoid.powers (parameter I a) := ⟨(parameter I a)^n,n,rfl⟩
  have e := congrArg f (IsLocalization.mk'_spec (Localization.Away (parameter I a)) x d)
  change f (IsLocalization.mk' _ x d * algebraMap _ _ d.val) = _ at e
  rw [map_mul] at e
  have ey (v : reesAlgebra I) : f (algebraMap _ _ v) = evaluated I a v :=
    IsLocalization.Away.lift_eq _ _ _
  rw [ey,ey] at e
  change f (Localization.mk x d) * algebraMap R _ ((a:R)^n) = _
  rw [Localization.mk_eq_mk'_apply]
  convert e using 2
  dsimp only [d]
  simp only [map_pow,parameter,eval_mono]

theorem chartEvaluation_injective : Function.Injective (chartEvaluation I a) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n,x,hx,rfl⟩ := HomogeneousLocalization.Away.mk_surjective _ (parameter_mem I a) z
  obtain ⟨c,hc⟩ := (mem_reesPiece I x).mp hx
  simp only [nsmul_eq_mul,mul_one] at hc
  have e := fraction_spec I a n x hx
  rw [hz,zero_mul] at e
  have e0 : algebraMap R (Localization.Away (a:R)) c = algebraMap R _ 0 := by
    rw [map_zero, e]
    change algebraMap R _ c = algebraMap R _ (Polynomial.eval 1 x.val)
    rw [←hc,eval_monomial,one_pow,mul_one]
  obtain ⟨⟨u,j,rfl⟩,hu⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (a:R)) _).mp e0
  rw [mul_zero] at hu
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero, Localization.mk_eq_mk'_apply,
    IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨(parameter I a)^j,j,rfl⟩,?_⟩
  apply Subtype.ext
  change (monomial 1 (a:R))^j * x.val = 0
  rw [←hc,monomial_pow,monomial_mul_monomial,hu, map_zero]

private theorem ratio_pow_mem (n : ℕ) (c : R) (hc : c ∈ I^n) :
    algebraMap R (Localization.Away (a:R)) c * (IsLocalization.Away.invSelf (a:R))^n ∈
      affineAlgebra I a := by
  induction n generalizing c with
  | zero => simpa only [pow_zero,mul_one] using (affineAlgebra I a).algebraMap_mem c
  | succ n hn =>
    rw [pow_succ'] at hc
    refine Submodule.smul_induction_on hc ?_ ?_
    · intro u hu v hv
      change algebraMap R _ (u*v) * _^(n+1) ∈ _
      rw [map_mul,pow_succ']
      convert (affineAlgebra I a).mul_mem (generator I a ⟨u,hu⟩).property (hn v hv) using 1
      simp only [generator,ratio]
      ring
    · intro u v hu hv
      rw [map_add,add_mul]
      exact (affineAlgebra I a).add_mem hu hv

private theorem mono_mem (n : ℕ) (c : R) (hc : c ∈ I^n) : reesMonomial I n c hc ∈ reesPiece I (n • 1) := by
  rw [nsmul_eq_mul,Nat.cast_id,mul_one]
  exact (mem_reesPiece I _).mpr ⟨c,rfl⟩

private theorem eval_mono_fraction (n : ℕ) (c : R) (hc : c ∈ I^n) :
    chartEvaluation I a (HomogeneousLocalization.Away.mk _ (parameter_mem I a) n (reesMonomial I n c hc)
      (mono_mem I n c hc)) =
      algebraMap R (Localization.Away (a:R)) c * (IsLocalization.Away.invSelf (a:R))^n := by
  apply ((IsLocalization.Away.algebraMap_isUnit (S:=Localization.Away (a:R)) (a:R)).pow n).mul_left_injective
  dsimp only
  rw [←map_pow, fraction_spec,eval_mono, map_pow,mul_assoc,←mul_pow,mul_comm (IsLocalization.Away.invSelf (a:R)),
    IsLocalization.Away.mul_invSelf,one_pow,mul_one]

theorem chartEvaluation_mem (z : standardChart I a) : chartEvaluation I a z ∈ affineAlgebra I a := by
  obtain ⟨n,x,hx,rfl⟩ := HomogeneousLocalization.Away.mk_surjective _ (parameter_mem I a) z
  obtain ⟨c,hc⟩ := (mem_reesPiece I x).mp hx
  simp only [nsmul_eq_mul,mul_one] at hc
  have hcI : c ∈ I^n := reesAlgebra.monomial_mem.mp (hc.symm ▸ x.property)
  have eq : x = reesMonomial I n c hcI := Subtype.ext hc.symm
  subst x
  rw [eval_mono_fraction]
  exact ratio_pow_mem I a n c hcI

theorem chartEvaluation_range : Set.range (chartEvaluation I a) = (affineAlgebra I a : Set _) := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    exact chartEvaluation_mem I a z
  · intro x hx
    change x ∈ Algebra.adjoin R (Set.range (ratio I a)) at hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨b,rfl⟩ := hy
      have h : (b:R) ∈ I^1 := by simpa only [pow_one] using b.property
      exact ⟨_, (eval_mono_fraction I a 1 b h).trans (by rw [pow_one]; rfl)⟩
    | algebraMap r =>
      have h : r ∈ I^0 := by simp
      exact ⟨_,(eval_mono_fraction I a 0 r h).trans (by rw [pow_zero,mul_one])⟩
    | add u v _ _ hu hv =>
      obtain ⟨U,hU⟩ := hu; obtain ⟨V,hV⟩ := hv
      exact ⟨U+V, by rw [map_add,hU,hV]⟩
    | mul u v _ _ hu hv =>
      obtain ⟨U,hU⟩ := hu; obtain ⟨V,hV⟩ := hv
      exact ⟨U*V, by rw [map_mul,hU,hV]⟩

def chartToAffine : standardChart I a →+* affineAlgebra I a where
  toFun z := ⟨chartEvaluation I a z,chartEvaluation_mem I a z⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' u v := Subtype.ext (map_add _ u v)
  map_mul' u v := Subtype.ext (map_mul _ u v)

/-- The standard affine of Proj of the ordinary Rees algebra is R[I/a]
inside R[1/a]. Both sides retain nilpotents and may be zero rings. -/
def blowupChartEquiv : standardChart I a ≃+* affineAlgebra I a :=
  RingEquiv.ofBijective (chartToAffine I a)
    ⟨fun _ _ h ↦ chartEvaluation_injective I a (congrArg Subtype.val h),fun z ↦ by
      have hz : z.val ∈ Set.range (chartEvaluation I a) := by rw [chartEvaluation_range]; exact z.property
      obtain ⟨w,hw⟩ := hz
      exact ⟨w,Subtype.ext hw⟩⟩

/-- Evaluation of an actual homogeneous fraction through the canonical affine
chart isomorphism. This remains valid when the denominator is a zero divisor
in the original ring: the formula lives in its localization. -/
theorem blowupChartEquiv_monomial_val (n : ℕ) (c : R) (hc : c ∈ I^n)
    (hg : reesMonomial I n c hc ∈ reesPiece I (n • 1)) :
    (blowupChartEquiv I a
      (HomogeneousLocalization.Away.mk _ (parameter_mem I a) n (reesMonomial I n c hc) hg)).val =
      algebraMap R (Localization.Away (a:R)) c * (IsLocalization.Away.invSelf (a:R))^n :=
  eval_mono_fraction I a n c hc

end TruthMines.Core.AlgebraicGeometry.Blowup

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.ProjectiveSpectrum
open Polynomial HomogeneousLocalization
namespace TruthMines.Core.AlgebraicGeometry.Blowup
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)

abbrev overAffine := Proj (reesPiece I)

def scalarZero : R →+* reesPiece I 0 where
  toFun r := ⟨algebraMap R _ r,⟨r,by change monomial 0 r = C r; rfl⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' r s := Subtype.ext (map_add _ _ _)
  map_mul' r s := Subtype.ext (map_mul _ _ _)

theorem scalarZero_bijective : Function.Bijective (scalarZero I) := by
  refine ⟨fun r s h ↦ ?_, fun z ↦ ?_⟩
  · exact Polynomial.C_injective (show C r = C s from congrArg (fun x : reesPiece I 0 ↦ x.val.val) h)
  · obtain ⟨r,hr⟩ := (mem_reesPiece I z.val).mp z.property
    exact ⟨r, Subtype.ext (Subtype.ext hr)⟩

def blowupProjection : overAffine I ⟶ Spec (.of R) :=
  Proj.toSpecZero (reesPiece I) ≫ Spec.map (CommRingCat.ofHom (scalarZero I))

private theorem variablesGenerate :
    Algebra.adjoin (reesPiece I 0) (Set.range (parameter I)) = ⊤ := by
  let S := Algebra.adjoin (reesPiece I 0) (Set.range (parameter I))
  have hm (n : ℕ) (c : R) (hc : c ∈ I^n) :
      ∃ q : reesAlgebra I, q ∈ S ∧ q.val = monomial n c := by
    induction n generalizing c with
    | zero => exact ⟨algebraMap R _ c,S.algebraMap_mem (scalarZero I c),rfl⟩
    | succ n hn =>
      rw [pow_succ'] at hc
      refine Submodule.smul_induction_on hc ?_ ?_
      · intro r hr v hv
        obtain ⟨q,hq,hv'⟩ := hn v hv
        have h₁ : parameter I ⟨r,hr⟩ ∈ S := Algebra.subset_adjoin ⟨⟨r,hr⟩,rfl⟩
        refine ⟨parameter I ⟨r,hr⟩ * q,S.mul_mem h₁ hq,?_⟩
        change monomial 1 r * q.val = monomial (n+1) (r*v)
        rw [hv',monomial_mul_monomial,add_comm]
      · rintro v w ⟨q,hq,hv⟩ ⟨r,hr,hw⟩
        exact ⟨q+r,S.add_mem hq hr,by change q.val+r.val = _; rw [hv,hw,map_add]⟩
  apply top_unique
  intro x _
  rw [reesAlgebra.as_sum_support x]
  apply S.sum_mem
  intro i _
  obtain ⟨q,hq,eq⟩ := hm i _ ((mem_reesAlgebra_iff I _).mp x.property i)
  exact (show q = ⟨_,reesAlgebra.monomial_coeff_mem x i⟩ from Subtype.ext eq) ▸ hq

theorem affineCharts_cover : ⨆ a : I, Proj.basicOpen (reesPiece I) (parameter I a) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' _ _ (fun a ↦ ⟨1,parameter_mem I a⟩) (variablesGenerate I)

def chartIso (a : I) : (Proj.basicOpen (reesPiece I) (parameter I a)).toScheme ≅ Spec (.of (affineAlgebra I a)) :=
  Proj.basicOpenIsoSpec _ _ (parameter_mem I a) zero_lt_one ≪≫
    (Scheme.Spec.mapIso (blowupChartEquiv I a).toCommRingCatIso.op).symm

def chartInclusion (a : I) : Spec (.of (affineAlgebra I a)) ⟶ overAffine I :=
  (chartIso I a).inv ≫ (Proj.basicOpen (reesPiece I) (parameter I a)).ι

instance (a : I) : IsOpenImmersion (chartInclusion I a) := by unfold chartInclusion; infer_instance

theorem chartInclusion_range (a : I) :
    (chartInclusion I a).opensRange = Proj.basicOpen (reesPiece I) (parameter I a) :=
  (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.basicOpen (reesPiece I) (parameter I a)).opensRange_ι

private theorem dehomogenize_constant (a : I) (r : R) :
    blowupChartEquiv I a (fromZeroRingHom _ _ (scalarZero I r)) = algebraMap R _ r := by
  have he : fromZeroRingHom (reesPiece I) (Submonoid.powers (parameter I a)) (scalarZero I r) =
      Away.mk _ (parameter_mem I a) 0 (reesMonomial I 0 r (by simp)) (mono_mem I 0 r (by simp)) := by
    apply HomogeneousLocalization.val_injective
    apply congrArg (fun d : Submonoid.powers (parameter I a) ↦ Localization.mk (algebraMap R _ r) d)
    exact Subtype.ext (pow_zero _).symm
  rw [he]
  apply Subtype.ext
  change chartEvaluation I a _ = _
  rw [eval_mono_fraction,pow_zero,mul_one]
  rfl

set_option maxHeartbeats 600000 in
theorem chartInclusion_projection (a : I) : chartInclusion I a ≫ blowupProjection I =
    Spec.map (CommRingCat.ofHom (algebraMap R (affineAlgebra I a))) := by
  let e : Spec (.of (affineAlgebra I a)) ≅ Spec (.of (standardChart I a)) := Scheme.Spec.mapIso (blowupChartEquiv I a).toCommRingCatIso.op
  have h : chartInclusion I a = e.hom ≫ Proj.awayι (reesPiece I) _ (parameter_mem I a) zero_lt_one := by
    simp only [chartInclusion,chartIso,Iso.trans_inv,Iso.symm_inv,Proj.awayι,Category.assoc,e]
  rw [h,blowupProjection,Category.assoc,Proj.awayι_toSpecZero_assoc _ _ (parameter_mem I a) zero_lt_one]
  have ee : e.hom = Spec.map (CommRingCat.ofHom (blowupChartEquiv I a).toRingHom) := rfl
  rw [ee]
  simp only [← Spec.map_comp,← CommRingCat.ofHom_comp]
  exact congrArg (fun φ : R →+* affineAlgebra I a ↦ Spec.map (CommRingCat.ofHom φ))
    (RingHom.ext fun r ↦ dehomogenize_constant I a r)

/-- Finitely generated centres give proper blowups over arbitrary affine bases. -/
theorem blowupProjection_proper (hI : I.FG) : IsProper (blowupProjection I) := by
  let : Algebra.FiniteType R (reesAlgebra I) := ⟨(reesAlgebra I).fg_top.mpr (reesAlgebra.fg hI)⟩
  let : Algebra R (reesPiece I 0) := (scalarZero I).toAlgebra
  let : SMul R (reesPiece I 0) := (scalarZero I).toAlgebra.toSMul
  have : IsScalarTower R (reesPiece I 0) (reesAlgebra I) :=
    IsScalarTower.of_algebraMap_eq (R:=R) (S:=reesPiece I 0) (A:=reesAlgebra I) fun _ ↦ rfl
  let : Algebra.FiniteType (reesPiece I 0) (reesAlgebra I) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R (reesPiece I 0) (reesAlgebra I)
  let g : CommRingCat.of R ⟶ CommRingCat.of (reesPiece I 0) := CommRingCat.ofHom (scalarZero I)
  have : IsIso g := (ConcreteCategory.isIso_iff_bijective g).mpr (scalarZero_bijective I)
  unfold blowupProjection
  infer_instance

end TruthMines.Core.AlgebraicGeometry.Blowup

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.ProjectiveSpectrum
open Polynomial HomogeneousLocalization
namespace TruthMines.Core.AlgebraicGeometry.Blowup
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)

/-- Inverting the exceptional parameter gives back the original basic open;
the intermediate chart ring is a subalgebra, not a presentation with
spurious torsion over a non-domain. -/
instance chartLocalization (a : I) :
    IsLocalization.Away (algebraMap R (affineAlgebra I a) (a:R)) (Localization.Away (a:R)) := by
  rw [IsLocalization.Away,isLocalization_iff]
  refine ⟨?_,?_,?_⟩
  · rintro ⟨z,n,rfl⟩
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (S:=Localization.Away (a:R)) (a:R)).pow n
  · intro x
    obtain ⟨⟨r,b⟩,hr⟩ := IsLocalization.surj (.powers (a:R)) x
    obtain ⟨n,hn⟩ := b.property
    refine ⟨⟨algebraMap R _ r,⟨(algebraMap R (affineAlgebra I a) (a:R))^n,n,rfl⟩⟩,?_⟩
    change x * (algebraMap R (Localization.Away (a:R)) (a:R))^n = algebraMap R _ r
    change (a:R)^n = b.val at hn
    rwa [←map_pow,hn]
  · intro x y h
    exact ⟨1,by change 1*x = 1*y; rw [one_mul,one_mul]; exact Subtype.ext h⟩

/-- Where chart a meets chart b the transition denominator is exactly b/a. -/
theorem chartInclusion_preimage_chart (a b : I) :
    chartInclusion I a ⁻¹ᵁ (Proj.basicOpen (reesPiece I) (parameter I b)) =
      PrimeSpectrum.basicOpen (generator I a b) := by
  let e : Spec (.of (affineAlgebra I a)) ≅ Spec (.of (standardChart I a)) :=
    Scheme.Spec.mapIso (blowupChartEquiv I a).toCommRingCatIso.op
  have h : chartInclusion I a = e.hom ≫ Proj.awayι (reesPiece I) _ (parameter_mem I a) zero_lt_one := by
    simp only [chartInclusion,chartIso,Iso.trans_inv,Iso.symm_inv,Proj.awayι,Category.assoc,e]
  rw [h,Scheme.Hom.comp_base, TopologicalSpace.Opens.map_comp_obj,
    Proj.awayι_preimage_basicOpen _ (parameter_mem I a) zero_lt_one (parameter_mem I b) zero_lt_one]
  change PrimeSpectrum.basicOpen (blowupChartEquiv I a _) = _
  apply congrArg PrimeSpectrum.basicOpen
  apply Subtype.ext
  change chartEvaluation I a (Away.mk _ (parameter_mem I a) 1 ((parameter I b)^1) _) = ratio I a b
  simp only [pow_one]
  have hc : (b:R) ∈ I^1 := by simpa only [pow_one] using b.property
  exact (eval_mono_fraction I a 1 b hc).trans (by rw [pow_one]; rfl)

/-- All points over D(a) belong to the a-chart. -/
theorem preimage_baseOpen_le_chart (a : I) :
    blowupProjection I ⁻¹ᵁ (PrimeSpectrum.basicOpen (a:R)) ≤ Proj.basicOpen (reesPiece I) (parameter I a) := by
  intro x hx
  obtain ⟨b,hb⟩ := TopologicalSpace.Opens.mem_iSup.mp ((affineCharts_cover I).ge (Set.mem_univ x))
  rw [←chartInclusion_range] at hb
  obtain ⟨y,rfl⟩ := hb
  have hx' : y ∈ (chartInclusion I b ≫ blowupProjection I) ⁻¹ᵁ PrimeSpectrum.basicOpen (a:R) := hx
  rw [chartInclusion_projection] at hx'
  change algebraMap R (affineAlgebra I b) (a:R) ∉ y.asIdeal at hx'
  change y ∈ chartInclusion I b ⁻¹ᵁ Proj.basicOpen (reesPiece I) (parameter I a)
  rw [chartInclusion_preimage_chart]
  change generator I b a ∉ y.asIdeal
  intro hr
  exact hx' (generator_mul I b a ▸ y.asIdeal.mul_mem_right _ hr)

/-- The copy of D(a) inside the blowup, obtained from its actual a-chart. -/
def complementInclusion (a : I) : Spec (.of (Localization.Away (a:R))) ⟶ overAffine I :=
  Spec.map (CommRingCat.ofHom (algebraMap (affineAlgebra I a) (Localization.Away (a:R)))) ≫ chartInclusion I a

instance complementInclusion_open (a : I) : IsOpenImmersion (complementInclusion I a) := by
  have := IsOpenImmersion.of_isLocalization (S:=Localization.Away (a:R)) (algebraMap R (affineAlgebra I a) (a:R))
  unfold complementInclusion
  infer_instance

theorem complementInclusion_projection (a : I) : complementInclusion I a ≫ blowupProjection I =
    Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (a:R)))) := by
  rw [complementInclusion,Category.assoc,chartInclusion_projection,←Spec.map_comp]
  rfl

theorem complementInclusion_range (a : I) :
    (complementInclusion I a).opensRange = blowupProjection I ⁻¹ᵁ PrimeSpectrum.basicOpen (a:R) := by
  have hA := preimage_baseOpen_le_chart I a
  rw [←chartInclusion_range] at hA
  apply le_antisymm
  · rintro x ⟨y,rfl⟩
    change (complementInclusion I a ≫ blowupProjection I) y ∈ PrimeSpectrum.basicOpen (a:R)
    rw [complementInclusion_projection]
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away (a:R)) (a:R)).le ⟨y,rfl⟩
  · intro x hx
    obtain ⟨y,rfl⟩ := hA hx
    have hy : y ∈ (chartInclusion I a ≫ blowupProjection I) ⁻¹ᵁ PrimeSpectrum.basicOpen (a:R) := hx
    rw [chartInclusion_projection] at hy
    change y ∈ PrimeSpectrum.basicOpen (algebraMap R (affineAlgebra I a) (a:R)) at hy
    have hr := PrimeSpectrum.localization_away_comap_range (Localization.Away (a:R)) (algebraMap R (affineAlgebra I a) (a:R))
    obtain ⟨z,hz⟩ := hr.ge hy
    exact ⟨z,congrArg (chartInclusion I a) hz⟩

/-- Base change of the blowup to any original D(a), a in the centre, is
canonically D(a) itself. These opens cover the entire complement of V(I). -/
theorem cartesian_complement (a : I) : IsPullback
    (𝟙 (Spec (.of (Localization.Away (a:R))))) (complementInclusion I a)
    (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (a:R))))) (blowupProjection I) := by
  apply IsOpenImmersion.isPullback
  · simpa only [Category.id_comp] using complementInclusion_projection I a
  · have hr : (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (a:R))))).opensRange = PrimeSpectrum.basicOpen (a:R) :=
      TopologicalSpace.Opens.ext (PrimeSpectrum.localization_away_comap_range _ (a:R))
    rw [hr,complementInclusion_range]

end TruthMines.Core.AlgebraicGeometry.Blowup
