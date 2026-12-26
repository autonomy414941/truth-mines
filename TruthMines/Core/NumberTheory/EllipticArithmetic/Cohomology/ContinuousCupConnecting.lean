/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousCupNaturality
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeContinuousLongExact

/-! Connecting a native continuous cohomology class is computed by
lifting its actual homogeneous cocycle and applying the differential.
This allows the signed cup-product identities with connecting maps. -/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.PadicHodge

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

set_option backward.isDefEq.respectTransparency false
variable {k G : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- The canonical native tuple comparison is natural in the coefficient
representation, on the same algebraic cochain complexes as the LES. -/
def nativeDiscreteTupleFunctorIso :
    nativeDiscreteCochainsFunctor (k := k) (G := G) ≅ tupleCoefficientFunctor (k := k) (G := G) :=
  NatIso.ofComponents (fun A => nativeContinuousTupleComplexIso A) (by
    intro A B f
    change nativeDiscreteCochainMap f ≫ (nativeContinuousTupleComplexIso B).hom =
      (nativeContinuousTupleComplexIso A).hom ≫ tupleCoefficientMap f
    simp [tupleCoefficientMap,nativeContinuousTupleMap,nativeDiscreteCochainMap,algebraicNativeCochainMap])

variable (X : ShortComplex (Rep.{0,0,0} k G))

/-- The native short exact cochain sequence corresponds to the actual
short exact sequence of homogeneous tuple complexes. -/
def nativeTupleSequenceIso :
    X.map nativeDiscreteCochainsFunctor ≅ X.map tupleCoefficientFunctor :=
  X.mapNatIso nativeDiscreteTupleFunctorIso

variable {X}
variable (hX : X.ShortExact)
variable (hXB : ∀ b : X.X₂, IsLocallyConstant (fun g : G => X.X₂.ρ g b))
include hX hXB

theorem nativeTupleSequence_shortExact : (X.map tupleCoefficientFunctor).ShortExact :=
  ShortComplex.shortExact_of_iso (nativeTupleSequenceIso X) (nativeDiscreteCochains_shortExact hX hXB)

/-- The genuine connecting map is intertwined by the native tuple
homology equivalence. -/
theorem nativeConnecting_tuple_compare (n : ℕ)
    (a : continuousCohomology n (discreteTopRep X.X₃)) :
    nativeContinuousTupleCohomologyEquiv X.X₁ (n+1) (nativeContinuousConnecting hX hXB n a) =
      (nativeTupleSequence_shortExact hX hXB).δ n (n+1) rfl
        (nativeContinuousTupleCohomologyEquiv X.X₃ n a) := by
  let e := nativeTupleSequenceIso X
  have hn := HomologicalComplex.HomologySequence.δ_naturality e.hom
    (nativeDiscreteCochains_shortExact hX hXB) (nativeTupleSequence_shortExact hX hXB) n (n+1) rfl
  have h := congrArg (fun f => f (nativeDiscreteHomologyEquiv X.X₃ n a)) hn
  change homologyMap (nativeContinuousTupleComplexIso X.X₁).hom (n+1)
    ((nativeDiscreteCochains_shortExact hX hXB).δ n (n+1) rfl
      (nativeDiscreteHomologyEquiv X.X₃ n a)) = _
    at h
  rw [← nativeContinuousConnecting_compare] at h
  exact h

/-- Any actual tuple lift of a cocycle computes the genuine connecting
class by the ordinary cochain differential. -/
theorem nativeConnecting_tuple_class (n : ℕ)
    (a : tupleCycles X.X₃ G n)
    (b : equivariantTupleSubmodule X.X₂ G n)
    (c : tupleCycles X.X₁ G (n+1))
    (hb : (tupleCoefficientMap X.g).f n b = a.val)
    (hc : (tupleCoefficientMap X.f).f (n+1) c.val =
      (equivariantTupleComplex X.X₂ G).d n (n+1) b) :
    nativeContinuousConnecting hX hXB n (nativeTupleClass X.X₃ n a) =
      nativeTupleClass X.X₁ (n+1) c := by
  apply (nativeContinuousTupleCohomologyEquiv X.X₁ (n+1)).injective
  rw [nativeConnecting_tuple_compare,nativeTupleClass_compare,nativeTupleClass_compare,
    tupleHomologyClass_cyclesMk,tupleHomologyClass_cyclesMk]
  have h := (nativeTupleSequence_shortExact hX hXB).δ_apply n (n+1) rfl
    a.val a.prop b hb c.val hc (n+2) (tupleComplex_upNext (n+1))
  exact h


/-- Lifting any actual tuple cocycle gives a cochain and a cocycle in the
preceding coefficient, whose differential relation computes the
connecting class. -/
theorem nativeConnecting_tuple_lift (n : ℕ) (a : tupleCycles X.X₃ G n) :
    ∃ (b : equivariantTupleSubmodule X.X₂ G n) (c : tupleCycles X.X₁ G (n+1)),
      (tupleCoefficientMap X.g).f n b = a.val ∧
      (tupleCoefficientMap X.f).f (n+1) c.val =
        (equivariantTupleComplex X.X₂ G).d n (n+1) b := by
  let S := X.map tupleCoefficientFunctor
  have hs := nativeTupleSequence_shortExact hX hXB
  have hd := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hs
  have hsurj : Function.Surjective (S.g.f n) :=
    (ModuleCat.epi_iff_surjective _).1 (hd n).epi_g
  obtain ⟨b,hb⟩ := hsurj a.val
  let db := S.X₂.d n (n+1) b
  have hg : S.g.f (n+1) db = 0 := by
    have h := congrArg (fun f => f b) (S.g.comm n (n+1))
    change S.X₃.d n (n+1) (S.g.f n b) = S.g.f (n+1) db at h
    rw [hb] at h
    exact h.symm.trans a.prop
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (hd (n+1)).exact
  obtain ⟨c,hc⟩ := (hex db).1 hg
  have hz : S.X₁.d (n+1) (n+2) c = 0 :=
    hs.d_eq_zero_of_f_eq_d_apply n (n+1) b c hc (n+2)
  exact ⟨b,⟨c,hz⟩,hb,hc⟩

variable {Y : ShortComplex (Rep.{0,0,0} k G)} (hY : Y.ShortExact)
variable (hYB : ∀ b : Y.X₂, IsLocallyConstant (fun g : G => Y.X₂.ρ g b))
variable {B : Rep.{0,0,0} k G}

omit hX hXB in
/-- The coefficient maps in compatible left-factor short exact sequences
commute with the homogeneous cochain cup product. -/
theorem tupleCupAt_coefficient_left {U V M N : Rep.{0,0,0} k G}
    (P : U →ₗ[k] B →ₗ[k] M) (hP : ∀ g a b, P (U.ρ g a) (B.ρ g b) = M.ρ g (P a b))
    (Q : V →ₗ[k] B →ₗ[k] N) (hQ : ∀ g a b, Q (V.ρ g a) (B.ρ g b) = N.ρ g (Q a b))
    (f : U ⟶ V) (t : M ⟶ N) (ht : ∀ a b, t.hom (P a b) = Q (f.hom a) b)
    (p q n : ℕ) (h : p+q=n)
    (a : equivariantTupleSubmodule U G p) (b : equivariantTupleSubmodule B G q) :
    (tupleCoefficientMap t).f n (continuousTupleCupAt P hP p q n h a b) =
      continuousTupleCupAt Q hQ p q n h ((tupleCoefficientMap f).f p a) b := by
  apply Subtype.ext
  funext v
  rw [tupleCoefficientMap_eval,continuousTupleCupAt_eval,ht,continuousTupleCupAt_eval,tupleCoefficientMap_eval]

omit hX hXB in
/-- The coefficient maps in compatible right-factor short exact sequences
commute with the homogeneous cochain cup product. -/
theorem tupleCupAt_coefficient_right {U V M N : Rep.{0,0,0} k G}
    (P : B →ₗ[k] U →ₗ[k] M) (hP : ∀ g a b, P (B.ρ g a) (U.ρ g b) = M.ρ g (P a b))
    (Q : B →ₗ[k] V →ₗ[k] N) (hQ : ∀ g a b, Q (B.ρ g a) (V.ρ g b) = N.ρ g (Q a b))
    (f : U ⟶ V) (t : M ⟶ N) (ht : ∀ a b, t.hom (P a b) = Q a (f.hom b))
    (p q n : ℕ) (h : p+q=n)
    (a : equivariantTupleSubmodule B G p) (b : equivariantTupleSubmodule U G q) :
    (tupleCoefficientMap t).f n (continuousTupleCupAt P hP p q n h a b) =
      continuousTupleCupAt Q hQ p q n h a ((tupleCoefficientMap f).f q b) := by
  apply Subtype.ext
  funext v
  rw [tupleCoefficientMap_eval,continuousTupleCupAt_eval,ht,continuousTupleCupAt_eval,tupleCoefficientMap_eval]

omit hX hXB in
private theorem nativeTupleClass_zsmul (D : Rep.{0,0,0} k G) (n : ℕ)
    (r : ℤ) (a : tupleCycles D G n) :
    nativeTupleClass D n (r • a) = r • nativeTupleClass D n a := by
  change (nativeTupleQuotientEquiv D n).symm ((tupleBoundaries D G n).mkQ (r • a)) =
    r • (nativeTupleQuotientEquiv D n).symm ((tupleBoundaries D G n).mkQ a)
  rw [map_zsmul,map_zsmul]

section Left

variable (P₁ : X.X₁ →ₗ[k] B →ₗ[k] Y.X₁)
  (P₂ : X.X₂ →ₗ[k] B →ₗ[k] Y.X₂)
  (P₃ : X.X₃ →ₗ[k] B →ₗ[k] Y.X₃)
variable (hP₁ : ∀ g a b, P₁ (X.X₁.ρ g a) (B.ρ g b) = Y.X₁.ρ g (P₁ a b))
  (hP₂ : ∀ g a b, P₂ (X.X₂.ρ g a) (B.ρ g b) = Y.X₂.ρ g (P₂ a b))
  (hP₃ : ∀ g a b, P₃ (X.X₃.ρ g a) (B.ρ g b) = Y.X₃.ρ g (P₃ a b))
variable (hf : ∀ a b, Y.f.hom (P₁ a b) = P₂ (X.f.hom a) b)
  (hg : ∀ a b, Y.g.hom (P₂ a b) = P₃ (X.g.hom a) b)
include hP₂ hf hg in
/-- NSW 1.4.3(i): the genuine connecting homomorphism in the left
factor commutes with cup product. -/
theorem nativeContinuousCup_connecting_left (p q n : ℕ) (h : p+q=n)
    (a : continuousCohomology p (discreteTopRep X.X₃))
    (b : continuousCohomology q (discreteTopRep B)) :
    nativeContinuousConnecting hY hYB n (nativeContinuousCupAt P₃ hP₃ p q n h a b) =
      nativeContinuousCupAt P₁ hP₁ (p+1) q (n+1) (by omega)
        (nativeContinuousConnecting hX hXB p a) b := by
  subst n
  obtain ⟨a,rfl⟩ := nativeTupleClass_surjective X.X₃ p a
  obtain ⟨b,rfl⟩ := nativeTupleClass_surjective B q b
  obtain ⟨a',c,ha,hc⟩ := nativeConnecting_tuple_lift hX hXB p a
  rw [nativeContinuousCupAt_class,nativeConnecting_tuple_class hX hXB p a a' c ha hc,
    nativeContinuousCupAt_class]
  apply nativeConnecting_tuple_class hY hYB (p+q)
    (tupleCycleCup P₃ hP₃ p q (p+q) rfl a b)
    (continuousTupleCup P₂ hP₂ p q a' b.val)
    (tupleCycleCup P₁ hP₁ (p+1) q (p+q+1) (by omega) c b)
  · change (tupleCoefficientMap Y.g).f (p+q) (continuousTupleCupAt P₂ hP₂ p q (p+q) rfl a' b.val) =
      continuousTupleCupAt P₃ hP₃ p q (p+q) rfl a.val b.val
    rw [tupleCupAt_coefficient_left P₂ hP₂ P₃ hP₃ X.g Y.g hg,ha]
  · change (tupleCoefficientMap Y.f).f (p+q+1)
      (continuousTupleCupAt P₁ hP₁ (p+1) q (p+q+1) (by omega) c.val b.val) =
      (equivariantTupleComplex Y.X₂ G).d (p+q) (p+q+1)
        (continuousTupleCup P₂ hP₂ p q a' b.val)
    rw [tupleCupAt_coefficient_left P₁ hP₁ P₂ hP₂ X.f Y.f hf,hc,
      continuousTupleCupAt_d]
    have hb : (equivariantTupleComplex B G).d q (q+1) b.val = 0 := b.prop
    rw [hb,map_zero,smul_zero,add_zero]

end Left

section Right

variable (P₁ : B →ₗ[k] X.X₁ →ₗ[k] Y.X₁)
  (P₂ : B →ₗ[k] X.X₂ →ₗ[k] Y.X₂)
  (P₃ : B →ₗ[k] X.X₃ →ₗ[k] Y.X₃)
variable (hP₁ : ∀ g a b, P₁ (B.ρ g a) (X.X₁.ρ g b) = Y.X₁.ρ g (P₁ a b))
  (hP₂ : ∀ g a b, P₂ (B.ρ g a) (X.X₂.ρ g b) = Y.X₂.ρ g (P₂ a b))
  (hP₃ : ∀ g a b, P₃ (B.ρ g a) (X.X₃.ρ g b) = Y.X₃.ρ g (P₃ a b))
variable (hf : ∀ a b, Y.f.hom (P₁ a b) = P₂ a (X.f.hom b))
  (hg : ∀ a b, Y.g.hom (P₂ a b) = P₃ a (X.g.hom b))
include hP₂ hf hg in
/-- NSW 1.4.3(ii): the genuine connecting homomorphism in the right
factor has precisely the Koszul sign (-1)^p. -/
theorem nativeContinuousCup_connecting_right (p q n : ℕ) (h : p+q=n)
    (a : continuousCohomology p (discreteTopRep B))
    (b : continuousCohomology q (discreteTopRep X.X₃)) :
    nativeContinuousConnecting hY hYB n (nativeContinuousCupAt P₃ hP₃ p q n h a b) =
      (-1 : ℤ)^p • nativeContinuousCupAt P₁ hP₁ p (q+1) (n+1) (by omega)
        a (nativeContinuousConnecting hX hXB q b) := by
  subst n
  obtain ⟨a,rfl⟩ := nativeTupleClass_surjective B p a
  obtain ⟨b,rfl⟩ := nativeTupleClass_surjective X.X₃ q b
  obtain ⟨b',c,hb,hc⟩ := nativeConnecting_tuple_lift hX hXB q b
  rw [nativeContinuousCupAt_class,nativeConnecting_tuple_class hX hXB q b b' c hb hc,
    nativeContinuousCupAt_class,← nativeTupleClass_zsmul]
  apply nativeConnecting_tuple_class hY hYB (p+q)
    (tupleCycleCup P₃ hP₃ p q (p+q) rfl a b)
    (continuousTupleCup P₂ hP₂ p q a.val b')
    ((-1 : ℤ)^p • tupleCycleCup P₁ hP₁ p (q+1) (p+q+1) (by omega) a c)
  · change (tupleCoefficientMap Y.g).f (p+q) (continuousTupleCupAt P₂ hP₂ p q (p+q) rfl a.val b') =
      continuousTupleCupAt P₃ hP₃ p q (p+q) rfl a.val b.val
    rw [tupleCupAt_coefficient_right P₂ hP₂ P₃ hP₃ X.g Y.g hg,hb]
  · change (tupleCoefficientMap Y.f).f (p+q+1)
      ((-1 : ℤ)^p • continuousTupleCupAt P₁ hP₁ p (q+1) (p+q+1) (by omega) a.val c.val) =
      (equivariantTupleComplex Y.X₂ G).d (p+q) (p+q+1)
        (continuousTupleCup P₂ hP₂ p q a.val b')
    rw [map_zsmul ((tupleCoefficientMap Y.f).f (p+q+1)).hom,
      tupleCupAt_coefficient_right P₁ hP₁ P₂ hP₂ X.f Y.f hf,hc,
      continuousTupleCupAt_d]
    have ha : (equivariantTupleComplex B G).d p (p+1) a.val = 0 := a.prop
    rw [ha,map_zero,LinearMap.zero_apply,zero_add]

end Right

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
