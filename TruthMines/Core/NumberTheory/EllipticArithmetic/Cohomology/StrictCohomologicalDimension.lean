module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.RationalConstants
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.CohomologicalDimension
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeEquivariantUnitTransport

/-!
# Strict cohomological dimension for profinite groups

For a discrete integral coefficient module, each element of positive
continuous cohomology is killed by the order of an actual finite quotient.
The canonical kernel, image and cokernel of multiplication by p give its
two short exact sequences, so the vanishing of adjacent prime-torsion
cohomology groups forces multiplication by p to be injective.

This proves the upper bound on strict p-cohomological dimension in
Poonen, *Rational Points on Varieties*, Proposition 1.4.2; in particular
a common bound d for the p-dimensions gives vanishing with arbitrary
discrete integral coefficients in degrees greater than d+1.
All groups here are the native continuous cohomology groups.
-/

@[expose] public section
open CategoryTheory Limits TopRep ContRepresentation HomologicalComplex
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

private theorem nsmul_injective_of_primeTorsion (p q : ℕ)
    (hvanish : ∀ (B : Rep.{0,0,0} ℤ G), (∀ b : B, IsLocallyConstant (fun g : G => B.ρ g b)) →
      (∀ b : B, p • b = 0) →
      Subsingleton (continuousCohomology q (discreteTopRep B)) ∧
        Subsingleton (continuousCohomology (q+1) (discreteTopRep B)))
    (A : Rep.{0,0,0} ℤ G) (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) :
    Function.Injective (fun x : continuousCohomology (q+1) (discreteTopRep A) => p • x) := by
  let f := repMultiplication A p
  let K := kernel f
  let Q := cokernel f
  let X₁ := ShortComplex.mk (kernel.ι f) (factorThruImage f) (comp_factorThruImage_eq_zero (kernel.condition f))
  let X₂ := ShortComplex.mk (image.ι f) (cokernel.π f) (image_ι_comp_eq_zero (cokernel.condition f))
  have hX₁ : X₁.ShortExact := by
    refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _
      (ShortComplex.exact_kernel f).isColimitImage) inferInstance inferInstance
  have hX₂ : X₂.ShortExact := by
    refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _
      (ShortComplex.exact_cokernel f).isLimitImage') inferInstance inferInstance
  have hiK : Function.Injective (kernel.ι f).hom :=
    (Rep.mono_iff_injective _).1 inferInstance
  have hsQ : Function.Surjective (cokernel.π f).hom :=
    (Rep.epi_iff_surjective _).1 inferInstance
  have hK_LC (a : K) : IsLocallyConstant (fun g : G => K.ρ g a) := by
    apply IsLocallyConstant.desc _ (kernel.ι f).hom _ hiK
    convert hA ((kernel.ι f).hom a) using 1
    funext g
    exact Rep.hom_comm_apply _ g a
  have hQ_LC (b : Q) : IsLocallyConstant (fun g : G => Q.ρ g b) := by
    obtain ⟨a,rfl⟩ := hsQ b
    convert ((hA a).comp (cokernel.π f).hom) using 1
    funext g
    exact (Rep.hom_comm_apply _ g a).symm
  have hKp (a : K) : p • a = 0 := by
    apply hiK
    rw [map_nsmul,map_zero]
    change (kernel.ι f ≫ f).hom a = 0
    rw [kernel.condition]
    rfl
  have hQp (b : Q) : p • b = 0 := by
    obtain ⟨a,rfl⟩ := hsQ b
    rw [← map_nsmul]
    change (f ≫ cokernel.π f).hom a = 0
    rw [cokernel.condition]
    rfl
  have ht := (hvanish (kernel f) hK_LC hKp).2
  have hc := (hvanish (cokernel f) hQ_LC hQp).1
  have h₁ := (nativeContinuousLongExact hX₁ hA (q+1)).1
  have h₂ := (nativeContinuousLongExact hX₂ hA q).2.2
  have hinj₁ : Function.Injective (nativeDiscreteCohomologyMap (factorThruImage f) (q+1)) := by
    apply (injective_iff_map_eq_zero _).2
    intro a ha
    obtain ⟨b,hb⟩ := (h₁ a).1 ha
    rw [ht.elim b 0,map_zero] at hb
    exact hb.symm
  have hinj₂ : Function.Injective (nativeDiscreteCohomologyMap (image.ι f) (q+1)) := by
    apply (injective_iff_map_eq_zero _).2
    intro a ha
    obtain ⟨b,hb⟩ := (h₂ a).1 ha
    rw [hc.elim b 0,map_zero] at hb
    exact hb.symm
  have hscalar (x : continuousCohomology (q+1) (discreteTopRep A)) :
      nativeDiscreteCohomologyMap f (q+1) x = p • x := by
    apply (nativeDiscreteHomologyEquiv A (q+1)).injective
    rw [nativeDiscreteHomologyEquiv_natural,map_nsmul]
    let F := nativeDiscreteCochainsFunctor (k := ℤ) (G := G) ⋙
      homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) (q+1)
    have h : f = p • 𝟙 A := by
      apply Rep.hom_ext
      apply DFunLike.ext
      intro a
      rfl
    have hf := congrArg F.map h
    rw [F.map_nsmul,F.map_id] at hf
    exact congrArg (fun z : F.obj A ⟶ F.obj A => z (nativeDiscreteHomologyEquiv A (q+1) x)) hf
  intro x y hxy
  apply hinj₁
  apply hinj₂
  rw [← nativeDiscreteCohomologyMap_comp_apply,← nativeDiscreteCohomologyMap_comp_apply,
      image.fac,hscalar,hscalar]
  exact hxy

/- Positive cohomology torsion follows from the genuine finite quotient
direct-limit computation; no averaging over an infinite group is used. -/
theorem nativePositiveCohomology_torsion {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (A : Rep.{0,0,0} ℤ G) (n : ℕ) (x : continuousCohomology (n+1) (discreteTopRep A)) :
    ∃ d : ℕ, 0 < d ∧ d • x = 0 := by
  classical
  let E := finiteQuotientCohomologyEquiv A (n+1)
  obtain ⟨i,y,hy⟩ := Module.DirectLimit.exists_of (E.symm x)
  let N := OrderDual.ofDual i
  let H := G ⧸ N.toSubgroup
  letI : Finite H := openNormalQuotient_finite N
  let d := Nat.card H
  have hd : 0 < d := Nat.pos_of_ne_zero (Nat.card_ne_zero.mpr ⟨inferInstance,inferInstance⟩)
  have hdy : d • y = 0 := finiteGroup_cohomology_card_nsmul _ n y
  refine ⟨d,hd,?_⟩
  apply E.symm.injective
  rw [map_nsmul, ← hy, ← map_nsmul, hdy, map_zero,map_zero]



/-- Poonen, Rational Points on Varieties, Proposition 1.4.2 (upper
bound): when the p-cohomological dimension is at most d, all
p-primary torsion in actual degree q+1 cohomology vanishes for d<q,
even for arbitrary discrete integral coefficients. -/
theorem nativeCohomology_prime_nsmul_injective_of_cd (p d q : ℕ)
    (hcd : HasPCohomologicalDimensionLE p G d) (hq : d < q)
    (A : Rep.{0,0,0} ℤ G) (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) :
    Function.Injective (fun x : continuousCohomology (q+1) (discreteTopRep A) => p • x) :=
  nsmul_injective_of_primeTorsion p q (fun B hLC ht => by
    have hpt : ∀ a : B, ∃ r : ℕ, (p^r) • a = 0 :=
      fun a => ⟨1,by simpa using ht a⟩
    exact ⟨hcd B hLC hpt q hq, hcd B hLC hpt (q+1) (Nat.lt_succ_of_lt hq)⟩) A hA

theorem nativeCohomology_primary_vanish_of_cd (p d q : ℕ)
    (hcd : HasPCohomologicalDimensionLE p G d) (hq : d < q)
    (A : Rep.{0,0,0} ℤ G) (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (r : ℕ) (x : continuousCohomology (q+1) (discreteTopRep A))
    (hx : (p^r) • x = 0) : x = 0 := by
  have hj := nativeCohomology_prime_nsmul_injective_of_cd p d q hcd hq A hA
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    apply ih
    apply hj
    have hh : p • ((p^r) • x) = 0 := by
      rw [smul_smul, ← pow_succ']
      exact hx
    simpa using hh

/-- Serre's strict cohomological dimension bound: vanishing above d for
all primary torsion coefficients gives vanishing above d+1 for arbitrary
discrete abelian coefficients. -/
theorem highNativeCohomology_subsingleton
    (d : ℕ) (hcd : ∀ p : ℕ, p.Prime → HasPCohomologicalDimensionLE p G d)
    (A : Rep.{0,0,0} ℤ G) (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (q : ℕ) (hq : d < q) :
    Subsingleton (continuousCohomology (q+1) (discreteTopRep A)) := by
  have hprime (p : ℕ) (hp : p.Prime) :
      Function.Injective (fun x : continuousCohomology (q+1) (discreteTopRep A) => p • x) :=
    nativeCohomology_prime_nsmul_injective_of_cd p d q (hcd p hp) hq A hA
  have hz (m : ℕ) : ∀ (x : continuousCohomology (q+1) (discreteTopRep A)),
      0 < m → m • x = 0 → x = 0 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro x hm hx
      by_cases h1 : m = 1
      · simpa [h1] using hx
      · obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h1
        obtain ⟨r,hr⟩ := hpd
        have hrpos : 0 < r := by
          by_contra hn
          have : r = 0 := by omega
          simp [this] at hr
          omega
        have hrlt : r < m := by
          rw [hr, Nat.mul_comm]
          simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hrpos
        have hpx : p • (r • x) = 0 := by
          rw [smul_smul, ← hr]
          exact hx
        have hrx : r • x = 0 := hprime p hp (by simpa using hpx)
        exact ih r hrlt x hrpos hrx
  have hz' (x : continuousCohomology (q+1) (discreteTopRep A)) : x = 0 := by
    obtain ⟨m,hm,hx⟩ := nativePositiveCohomology_torsion A q x
    exact hz m x hm hx
  exact ⟨fun x y => (hz' x).trans (hz' y).symm⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
