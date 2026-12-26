/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.SmoothChowRing
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.NumericalPairing
public import TruthMines.Core.Geometry.EtaleMotives.TensorLineChowCharacter
public import TruthMines.Core.Geometry.EtaleMotives.RingedSitePicardTensor
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Isomorphisms
/-! # Numerical equivalence, the graded intersection algebra and its geometric degree

On a smooth proper scheme of constant dimension over a field, form the
rational scalar extension of its integral diagonal Chow ring. Quotient by
the ideal annihilating geometric degree under multiplication. Its individual
pieces are exactly the existing complementary numerical Chow groups, even
without projectivity, irreducibility, a chosen cohomology, or a finite
dimensionality hypothesis. The induced total degree pairing is separated.

The divisor homomorphism from the actual Picard group evaluates the first
Chow Chern operator of a line bundle on the fundamental cycle. No positivity
condition or conjectural identification with another equivalence is required.

Reference: S. L. Kleiman, *Algebraic cycles and the Weil conjectures*,
in *Dix exposés sur la cohomologie des schémas* (1968), §1.1, pp. 361–362. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush
@[expose] public noncomputable section
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s] [AlgebraicGeometry.IsNoetherian X]

/-- Scalar extension of the actual geometric intersection ring, not a freely
generated presentation on algebraic cycles. -/
abbrev rationalChowRing := ℚ ⊗[ℤ] chowRing s d

/-- The genuine zero-cycle degree, transported along an equality of dimensions. -/
def degreeIn (j : ℤ) (e : j=0) : ChowGroup (.ofField s) j →+ ℤ :=
  e.symm ▸ chowDegree s

/-- Projection to the dimension-zero component followed by geometric degree. -/
def chowRingDegree : chowRing s d →+ ℤ :=
  DirectSum.toAddMonoid (fun i ↦
    if e : (d:ℤ)-i=0 then degreeIn s ((d:ℤ)-i) e else 0)

theorem chowRingDegree_of (i : ℤ) (x : codimensionGroup s d i) :
    chowRingDegree s d (DirectSum.of (codimensionGroup s d) i x) =
      if e : (d:ℤ)-i=0 then degreeIn s ((d:ℤ)-i) e x else 0 := by
  unfold chowRingDegree
  rw [DirectSum.toAddMonoid_of]
  by_cases e : (d:ℤ)-i=0
  · simp [e]; rfl
  · simp [e]

private theorem degreeIn_intersection (p q o n : ℤ) (eo : o=0) (epq : p+q=d)
    (hn : n=p+q) (h : n=o+d) (x : ChowGroup (.ofField s) p) (y : ChowGroup (.ofField s) q) :
    degreeIn s o eo (intersectionAt s d p q o n hn h x y) = intersectionDegree s d p q epq x y := by
  subst o
  exact (intersectionDegree_common s d p q n epq hn h x y).symm

theorem chowRingDegree_of_mul_eq (i j : ℤ) (h : i+j=d)
    (x : codimensionGroup s d i) (y : codimensionGroup s d j) :
    chowRingDegree s d (DirectSum.of _ i x * DirectSum.of _ j y) =
      intersectionDegree s d (d-i) (d-j) (by omega) x y := by
  rw [chowRing_of_mul,chowRingDegree_of,dite_eq_left (show (d:ℤ)-(i+j)=0 from by omega)]
  exact degreeIn_intersection s d (d-i) (d-j) (d-(i+j)) ((d-(i+j))+d) (by omega) (by omega) (by omega) rfl x y

theorem chowRingDegree_of_mul_ne (i j : ℤ) (h : i+j≠d)
    (x : codimensionGroup s d i) (y : codimensionGroup s d j) :
    chowRingDegree s d (DirectSum.of _ i x * DirectSum.of _ j y) = 0 := by
  rw [chowRing_of_mul,chowRingDegree_of,dite_eq_right (show (d:ℤ)-(i+j)≠0 from by omega)]

/-- The same residue-field degree on rational cycles. -/
def rationalRingDegree : rationalChowRing s d →ₗ[ℚ] ℚ :=
  (((Int.castAddHom ℚ).comp (chowRingDegree s d)).toIntLinearMap).liftBaseChange ℚ

local instance ratIntersectionSemiring : Semiring (rationalChowRing s d) :=
  (inferInstance : CommRing (rationalChowRing s d)).toCommSemiring.toSemiring

/-- This is the multiplication radical of the actual Chow degree. -/
def geometricNumericalIdeal : Ideal (rationalChowRing s d) where
  carrier := {x | ∀ y, rationalRingDegree s d (x*y)=0}
  zero_mem' := by simp
  add_mem' hx hy y := by simp only [add_mul,map_add,hx y,hy y,add_zero]
  smul_mem' a x hx y := by
    change rationalRingDegree s d ((a*x)*y)=0
    rw [mul_comm a x,mul_assoc]
    exact hx (a*y)

abbrev numericalIntersectionRing := rationalChowRing s d ⧸ geometricNumericalIdeal s d

local instance numModule : Module ℚ (numericalIntersectionRing s d) :=
  Algebra.toModule

/-- Identify all actual rational Chow groups as the homogeneous summands. -/
def rationalComponents : rationalChowRing s d ≃ₗ[ℚ] ⨁ i : ℤ, ℚ ⊗[ℤ] codimensionGroup s d i :=
  TensorProduct.directSumRight ℤ ℚ ℚ (codimensionGroup s d)
def homogeneousIn (i : ℤ) : (ℚ ⊗[ℤ] codimensionGroup s d i) →ₗ[ℚ] rationalChowRing s d :=
  (rationalComponents s d).symm.toLinearMap ∘ₗ DirectSum.lof ℚ ℤ (fun j : ℤ ↦ ℚ ⊗[ℤ] codimensionGroup s d j) i

omit [SmoothOfRelativeDimension d s] in
@[simp] theorem homogeneousIn_tmul (i : ℤ) (c : ℚ) (x : codimensionGroup s d i) :
    homogeneousIn s d i (c ⊗ₜ x) = c ⊗ₜ[ℤ] DirectSum.of (codimensionGroup s d) i x :=
  TensorProduct.directSumRight_symm_lof_tmul ℤ ℚ c i x

@[simp] theorem rationalRingDegree_tmul (c : ℚ) (x : chowRing s d) :
    rationalRingDegree s d (c ⊗ₜ x) = c * (chowRingDegree s d x : ℚ) := by
  simp [rationalRingDegree]

private def homogeneousTrace (i j : ℤ) : (ℚ ⊗[ℤ] codimensionGroup s d i) →ₗ[ℚ]
    (ℚ ⊗[ℤ] codimensionGroup s d j) →ₗ[ℚ] ℚ :=
  ((LinearMap.mul ℚ (rationalChowRing s d)).compl₁₂ (homogeneousIn s d i)
    (homogeneousIn s d j)).compr₂ (rationalRingDegree s d)

private theorem homogeneousTrace_eq (i j : ℤ) (h : i+j=d) :
    homogeneousTrace s d i j = rationalIntersectionDegree s d (d-i) (d-j) (by omega) := by
  apply ratMap_ext_one
  intro a
  apply ratMap_ext_one
  intro b
  change rationalRingDegree s d (homogeneousIn s d i (1 ⊗ₜ a) * homogeneousIn s d j (1 ⊗ₜ b)) = _
  refine Eq.trans ?_ (rationalIntersectionDegree_tmul s d (d-i) (d-j) (by omega) 1 1 a b).symm
  simp [chowRingDegree_of_mul_eq s d i j h]

private theorem homogeneousTrace_zero (i j : ℤ) (h : i+j≠d) :
    homogeneousTrace s d i j = 0 := by
  apply ratMap_ext_one
  intro a
  apply ratMap_ext_one
  intro b
  change rationalRingDegree s d (homogeneousIn s d i (1 ⊗ₜ a) * homogeneousIn s d j (1 ⊗ₜ b)) = 0
  simp [chowRingDegree_of_mul_ne s d i j h]

theorem rationalRingDegree_homogeneous_eq (i j : ℤ) (h : i+j=d)
    (x : RationalChowGroup (.ofField s) (d-i)) (y : RationalChowGroup (.ofField s) (d-j)) :
    rationalRingDegree s d (homogeneousIn s d i x * homogeneousIn s d j y) =
      rationalIntersectionDegree s d (d-i) (d-j) (by omega) x y :=
  DFunLike.congr_fun (DFunLike.congr_fun (homogeneousTrace_eq s d i j h) x) y

theorem rationalRingDegree_homogeneous_ne (i j : ℤ) (h : i+j≠d)
    (x : RationalChowGroup (.ofField s) (d-i)) (y : RationalChowGroup (.ofField s) (d-j)) :
    rationalRingDegree s d (homogeneousIn s d i x * homogeneousIn s d j y) = 0 :=
  DFunLike.congr_fun (DFunLike.congr_fun (homogeneousTrace_zero s d i j h) x) y

omit [SmoothOfRelativeDimension d s] in
private theorem ambient_induction {P : rationalChowRing s d → Prop} (y : rationalChowRing s d)
    (hz : P 0) (ho : ∀ i x, P (homogeneousIn s d i x))
    (ha : ∀ a b, P a → P b → P (a+b)) : P y := by
  obtain ⟨z,rfl⟩ := (rationalComponents s d).symm.surjective y
  induction z using DirectSum.induction_on with
  | zero => simpa using hz
  | of i x => exact ho i x
  | add a b h₁ h₂ => simpa using ha _ _ h₁ h₂

/-- Numerical equivalence for one summand is detected by testing just its
complementary summand, in the same total intersection ring. -/
theorem homogeneousIn_mem_numerical_iff (i : ℤ) (x : ℚ ⊗[ℤ] codimensionGroup s d i) :
    homogeneousIn s d i x ∈ geometricNumericalIdeal s d ↔
    ∀ y, rationalRingDegree s d
      (homogeneousIn s d i x * homogeneousIn s d ((d:ℤ)-i) y) = 0 := by
  constructor
  · intro h y
    exact h _
  · intro h y
    induction y using ambient_induction s d with
    | hz => simp
    | ho j z =>
      by_cases e : j=(d:ℤ)-i
      · subst j; exact h z
      · exact rationalRingDegree_homogeneous_ne s d i j (by omega) x z
    | ha a b h₁ h₂ => rw [mul_add,map_add,h₁,h₂,add_zero]

omit [SmoothOfRelativeDimension d s] in
private theorem components_homogeneousIn (i : ℤ) (x : ℚ ⊗[ℤ] codimensionGroup s d i) :
    rationalComponents s d (homogeneousIn s d i x) =
    DirectSum.of (fun j : ℤ ↦ ℚ ⊗[ℤ] codimensionGroup s d j) i x :=
  (rationalComponents s d).apply_symm_apply _

private theorem trace_component_right (i j : ℤ) (h : i+j=d)
    (y : ℚ ⊗[ℤ] codimensionGroup s d j) (z : rationalChowRing s d) :
    rationalRingDegree s d (z * homogeneousIn s d j y) =
    rationalRingDegree s d
      (homogeneousIn s d i ((rationalComponents s d z) i) * homogeneousIn s d j y) := by
  induction z using ambient_induction s d with
  | hz => simp
  | ho a x =>
    rw [components_homogeneousIn]
    by_cases e : a=i
    · subst a; rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm e),map_zero,zero_mul,map_zero]
      exact rationalRingDegree_homogeneous_ne s d a j (by omega) x y
  | ha a b h₁ h₂ =>
    have ev (v w : ⨁ j : ℤ, ℚ ⊗[ℤ] codimensionGroup s d j) : (v+w) i = v i+w i := rfl
    simp only [map_add,ev,add_mul]
    rw [h₁,h₂]

/-- The kernel of the existing pairing in codimension i against its complement. -/
abbrev complementaryKernel (i : ℤ) :=
  LinearMap.ker (rationalIntersectionDegree s d (d-i) (d-(d-i)) (by omega))

/-- The total multiplication radical is homogeneous, and its degree-i summand
is the original geometric kernel of the complementary-degree intersection
pairing, not a stronger notion tested against extraneous cycles. -/
theorem geometricNumericalIdeal_mem_iff_components (z : rationalChowRing s d) :
    z ∈ geometricNumericalIdeal s d ↔
      ∀ i, (rationalComponents s d z) i ∈ complementaryKernel s d i := by
  constructor
  · intro hz i
    apply LinearMap.ext
    intro y
    exact (rationalRingDegree_homogeneous_eq s d i (d-i) (by omega) _ y).symm.trans
      ((trace_component_right s d i (d-i) (by omega) y z).symm.trans (hz _))
  · intro hk y
    induction y using ambient_induction s d with
    | hz => simp
    | ho j w =>
      have cut (i j : ℤ) (e : i+j=d) (w : ℚ ⊗[ℤ] codimensionGroup s d j) :
          rationalRingDegree s d (z * homogeneousIn s d j w) = 0 := by
        have ej : j=(d:ℤ)-i := by omega
        subst j
        exact (trace_component_right s d i (d-i) e w z).trans
          ((rationalRingDegree_homogeneous_eq s d i (d-i) e _ w).trans
            (DFunLike.congr_fun (hk i) w))
      exact cut (d-j) j (by omega) w
    | ha a b h₁ h₂ => rw [mul_add,map_add,h₁,h₂,add_zero]

/-- The degreewise projection to the existing numerical Chow groups. -/
def numericalComponents : rationalChowRing s d →ₗ[ℚ]
    ⨁ i : ℤ, NumericalChowGroup s d (d-i) :=
  DirectSum.lmap (fun i : ℤ ↦ (complementaryKernel s d i).mkQ) ∘ₗ
    (rationalComponents s d).toLinearMap

theorem numericalComponents_surjective : Function.Surjective (numericalComponents s d) :=
  ((DirectSum.lmap_surjective (fun i : ℤ ↦ (complementaryKernel s d i).mkQ)).mpr (fun i : ℤ ↦ (complementaryKernel s d i).mkQ_surjective)).comp
    (rationalComponents s d).surjective

theorem numericalComponents_zero_iff (z : rationalChowRing s d) :
    numericalComponents s d z = 0 ↔ z ∈ geometricNumericalIdeal s d := by
  rw [geometricNumericalIdeal_mem_iff_components]
  constructor
  · intro h i
    apply (Submodule.Quotient.mk_eq_zero _).mp
    exact congrArg (fun v : ⨁ i : ℤ, NumericalChowGroup s d (d-i) ↦ v i) h
  · intro h
    apply DirectSum.ext_component ℚ
    intro i
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h i)

/-- The geometric morphism of rational intersection algebras which imposes
numerical equivalence. -/
def numericalQuotientMap : rationalChowRing s d →ₐ[ℚ] numericalIntersectionRing s d :=
  Ideal.Quotient.mkₐ ℚ (geometricNumericalIdeal s d)

theorem numericalQuotientMap_surjective : Function.Surjective (numericalQuotientMap s d) :=
  Ideal.Quotient.mk_surjective

private theorem numericalKernels :
    LinearMap.ker (numericalQuotientMap s d).toLinearMap = LinearMap.ker (numericalComponents s d) := by
  ext x
  exact Ideal.Quotient.eq_zero_iff_mem.trans (numericalComponents_zero_iff s d x).symm

private def commonQuotientEquiv {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℚ A] [Module ℚ B] [Module ℚ C] (f : A →ₗ[ℚ] B) (g : A →ₗ[ℚ] C)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (hk : f.ker = g.ker) : B ≃ₗ[ℚ] C :=
  (((f.quotKerEquivOfSurjective hf).symm).trans
    (Submodule.quotEquivOfEq _ _ hk)).trans (g.quotKerEquivOfSurjective hg)

private theorem commonQuotientEquiv_apply {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℚ A] [Module ℚ B] [Module ℚ C] (f : A →ₗ[ℚ] B) (g : A →ₗ[ℚ] C)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (hk : f.ker = g.ker) (a : A) :
    commonQuotientEquiv f g hf hg hk (f a) = g a := by
  simp [commonQuotientEquiv,Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]

private theorem commonQuotient_grading {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℚ A] [Module ℚ B] [Module ℚ C] (f : A →ₗ[ℚ] B) (g : A →ₗ[ℚ] C)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (hk : f.ker = g.ker) :
    ∃ e : B ≃ₗ[ℚ] C, ∀ x, e (f x)=g x :=
  ⟨commonQuotientEquiv f g hf hg hk, commonQuotientEquiv_apply f g hf hg hk⟩

private theorem numerical_grading_exists :
    ∃ e : numericalIntersectionRing s d ≃ₗ[ℚ] ⨁ i : ℤ, NumericalChowGroup s d (d-i),
    ∀ z, e (numericalQuotientMap s d z)=numericalComponents s d z := by
  let H := commonQuotient_grading (A := rationalChowRing s d) (B := numericalIntersectionRing s d)
    (C := ⨁ i : ℤ, NumericalChowGroup s d (d-i)) (numericalQuotientMap s d).toLinearMap
    (numericalComponents s d) (numericalQuotientMap_surjective s d) (numericalComponents_surjective s d)
    (numericalKernels s d)
  obtain ⟨e,he⟩ := H
  refine ⟨e, fun z ↦ ?_⟩
  exact he z

/-- The numerical intersection algebra has precisely the classical numerical
Chow groups as its homogeneous pieces in every degree, with finite support. -/
@[no_expose] def numericalGradedEquiv : numericalIntersectionRing s d ≃ₗ[ℚ]
    ⨁ i : ℤ, NumericalChowGroup s d (d-i) := Classical.choose (numerical_grading_exists s d)

@[simp] theorem numericalGradedEquiv_mk (z : rationalChowRing s d) :
    numericalGradedEquiv s d (numericalQuotientMap s d z) = numericalComponents s d z :=
  Classical.choose_spec (numerical_grading_exists s d) z

private theorem degree_factors :
    LinearMap.ker (numericalQuotientMap s d).toLinearMap ≤ LinearMap.ker (rationalRingDegree s d) := by
  intro z hz
  have h : z ∈ geometricNumericalIdeal s d := Ideal.Quotient.eq_zero_iff_mem.mp hz
  simpa using h 1

/-- The actual degree of zero-cycles factors through the numerical ring. -/
@[no_expose] def numericalRingDegree : numericalIntersectionRing s d →ₗ[ℚ] ℚ :=
  LinearMap.liftOfSurjective (f := (numericalQuotientMap s d).toLinearMap)
    (numericalQuotientMap_surjective s d) ⟨rationalRingDegree s d,degree_factors s d⟩

@[simp] theorem numericalRingDegree_mk (z : rationalChowRing s d) :
    numericalRingDegree s d (numericalQuotientMap s d z) = rationalRingDegree s d z :=
  LinearMap.equivOfSurjective_apply (numericalQuotientMap_surjective s d) (degree_factors s d)

/-- The total pairing is separated. Surjectivity onto an algebraic dual
or finiteness of the numerical groups is not required. -/
theorem numericalRingDegree_separates (x : numericalIntersectionRing s d)
    (h : ∀ y, numericalRingDegree s d (x*y)=0) : x=0 := by
  obtain ⟨z,rfl⟩ := numericalQuotientMap_surjective s d x
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  intro y
  calc
    rationalRingDegree s d (z*y) = numericalRingDegree s d (numericalQuotientMap s d (z*y)) :=
      (numericalRingDegree_mk s d (z*y)).symm
    _ = 0 := by rw [map_mul]; exact h _

/-- The homogeneous rational product really lies entirely in the sum of
codimensions, even before passage to numerical equivalence. -/
theorem homogeneousIn_mul (i j : ℤ) (x : ℚ ⊗[ℤ] codimensionGroup s d i)
    (y : ℚ ⊗[ℤ] codimensionGroup s d j) :
    homogeneousIn s d i x * homogeneousIn s d j y =
    homogeneousIn s d (i+j) ((rationalComponents s d (homogeneousIn s d i x * homogeneousIn s d j y)) (i+j)) := by
  classical
  have ev (v w : ⨁ a : ℤ, ℚ ⊗[ℤ] codimensionGroup s d a) :
      (v+w) (i+j) = v (i+j)+w (i+j) := rfl
  induction x using TensorProduct.inductionOn with
  | tmul c a =>
    induction y using TensorProduct.inductionOn with
    | tmul e b =>
      rw [homogeneousIn_tmul,homogeneousIn_tmul,Algebra.TensorProduct.tmul_mul_tmul,chowRing_of_mul]
      rw [← homogeneousIn_tmul,components_homogeneousIn,DirectSum.of_eq_same]
    | add v w h₁ h₂ =>
      simp only [map_add,mul_add,ev]
      exact congrArg₂ (·+·) h₁ h₂
  | add v w h₁ h₂ =>
    simp only [map_add,add_mul,ev]
    exact congrArg₂ (·+·) h₁ h₂

/-- Inclusion of the *existing* numerical class in codimension i into the ring. -/
def numericalIn (i : ℤ) :
    NumericalChowGroup s d (d-i) →ₗ[ℚ] numericalIntersectionRing s d :=
  (numericalGradedEquiv s d).symm.toLinearMap ∘ₗ
    DirectSum.lof ℚ ℤ (fun j : ℤ ↦ NumericalChowGroup s d (d-j)) i

theorem numericalIn_mk (i : ℤ) (x : ℚ ⊗[ℤ] codimensionGroup s d i) :
    numericalIn s d i ((complementaryKernel s d i).mkQ x) =
      numericalQuotientMap s d (homogeneousIn s d i x) := by
  apply (numericalGradedEquiv s d).injective
  rw [numericalGradedEquiv_mk]
  change numericalGradedEquiv s d ((numericalGradedEquiv s d).symm _) =
    DirectSum.lmap _ ((rationalComponents s d) _)
  rw [LinearEquiv.apply_symm_apply,components_homogeneousIn]
  exact (DirectSum.lmap_of (fun i : ℤ ↦ (complementaryKernel s d i).mkQ) i x).symm

theorem numericalIn_mul (i j : ℤ) (a : NumericalChowGroup s d (d-i))
    (b : NumericalChowGroup s d (d-j)) :
    ∃ c : NumericalChowGroup s d (d-(i+j)),
      numericalIn s d i a * numericalIn s d j b = numericalIn s d (i+j) c := by
  obtain ⟨x,rfl⟩ := (complementaryKernel s d i).mkQ_surjective a
  obtain ⟨y,rfl⟩ := (complementaryKernel s d j).mkQ_surjective b
  refine ⟨(complementaryKernel s d (i+j)).mkQ ((rationalComponents s d
    (homogeneousIn s d i x * homogeneousIn s d j y)) (i+j)), ?_⟩
  exact (congrArg₂ (·*·) (numericalIn_mk s d i x) (numericalIn_mk s d j y)).trans
    ((map_mul (numericalQuotientMap s d) _ _).symm.trans
      ((congrArg (numericalQuotientMap s d) (homogeneousIn_mul s d i j x y)).trans
        (numericalIn_mk s d (i+j) _).symm))

/-- The canonical homogeneous subspace of the intersection algebra. -/
def numericalPart (i : ℤ) : Submodule ℚ (numericalIntersectionRing s d) :=
  LinearMap.range (numericalIn s d i)

theorem numericalPart_one : (1 : numericalIntersectionRing s d) ∈ numericalPart s d 0 := by
  refine ⟨(complementaryKernel s d 0).mkQ (1 ⊗ₜ[ℤ] codimensionOne s d),?_⟩
  refine (numericalIn_mk s d 0 (1 ⊗ₜ[ℤ] codimensionOne s d)).trans ?_
  have H : homogeneousIn s d 0 (1 ⊗ₜ[ℤ] codimensionOne s d) = (1 : rationalChowRing s d) := by
    rw [homogeneousIn_tmul,chowRing_of_fundamental]
    rfl
  exact (congrArg (numericalQuotientMap s d) H).trans (map_one _)

theorem numericalPart_mul (i j : ℤ) {x y : numericalIntersectionRing s d}
    (hx : x ∈ numericalPart s d i) (hy : y ∈ numericalPart s d j) :
    x*y ∈ numericalPart s d (i+j) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  obtain ⟨c,hc⟩ := numericalIn_mul s d i j a b
  exact ⟨c,hc.symm⟩

theorem numericalPart_pow (i : ℤ) {x : numericalIntersectionRing s d} (hx : x ∈ numericalPart s d i)
    (n : ℕ) : x^n ∈ numericalPart s d ((n:ℤ)*i) := by
  induction n with
  | zero => simpa using numericalPart_one s d
  | succ n ih =>
    simpa [pow_succ,Int.natCast_succ,add_mul] using numericalPart_mul s d ((n:ℤ)*i) i ih hx

def numericalComponent (i : ℤ) :
    numericalIntersectionRing s d →ₗ[ℚ] NumericalChowGroup s d (d-i) :=
  DirectSum.component ℚ ℤ (fun j : ℤ ↦ NumericalChowGroup s d (d-j)) i ∘ₗ
    (numericalGradedEquiv s d).toLinearMap

@[simp] theorem numericalComponent_in (i : ℤ) (a : NumericalChowGroup s d (d-i)) :
    numericalComponent s d i (numericalIn s d i a) = a := by
  change (DirectSum.component ℚ ℤ _ i) (numericalGradedEquiv s d ((numericalGradedEquiv s d).symm _)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact DirectSum.component.lof_self (M := fun j : ℤ ↦ NumericalChowGroup s d (d-j)) ℚ i a

theorem numericalIn_component {i : ℤ} {z : numericalIntersectionRing s d}
    (h : z ∈ numericalPart s d i) : numericalIn s d i (numericalComponent s d i z) = z := by
  obtain ⟨a,rfl⟩ := h
  rw [numericalComponent_in]

/-- The actual first Chow Chern class of a scheme line bundle, as a divisor
class in the numerical ring. We do not assume that the bundle is ample. -/
def numericalDivisorClass {M : X.Modules} (hM : IsRankOneSchemeModule M) :
    NumericalChowGroup s d (d-1) :=
  (complementaryKernel s d 1).mkQ (1 ⊗ₜ[ℤ]
    separatedChowCap s (d-1) hM (fundamentalAt s d ((d-1)+1) (by omega)))

private theorem numericalDivisorClass_iso {E F : X.Modules} (e : E ≅ F)
    (hE : IsRankOneSchemeModule E) (hF : IsRankOneSchemeModule F) :
    numericalDivisorClass s d hE = numericalDivisorClass s d hF := by
  unfold numericalDivisorClass
  rw [separatedChowCap_iso s (d-1) e hE hF]

private theorem numericalDivisorClass_tensor {E F : X.Modules}
    (h : IsRankOneSchemeModule E) (g : IsRankOneSchemeModule F) :
    numericalDivisorClass s d (isRankOneSchemeModule_tensor h g) =
    numericalDivisorClass s d h + numericalDivisorClass s d g := by
  have H (p : ℤ) : separatedChowCap s p (isRankOneSchemeModule_tensor h g) =
      separatedChowCap s p h + separatedChowCap s p g := by
    apply ChowGroup.hom_ext
    intro a
    exact DFunLike.congr_fun (Projectivization.capCycles_tensor (.ofField s) p h g) a
  simp only [numericalDivisorClass,H,AddMonoidHom.add_apply,TensorProduct.tmul_add,map_add]

private def picardNumericalFun : SitePicardClasses X.sheaf → NumericalChowGroup s d (d-1) :=
  Quotient.lift
    (fun M ↦ numericalDivisorClass s d ((locallyInhabited_frame_iff_scheme M.1).1 M.2))
    (fun _ _ ⟨e⟩ ↦ numericalDivisorClass_iso s d e _ _)

private theorem picardNumericalFun_add (a b : sitePicardGroup X.sheaf) :
    picardNumericalFun s d (a+b) = picardNumericalFun s d a + picardNumericalFun s d b := by
  obtain ⟨M,rfl⟩ := sitePicardMk_surjective X.sheaf a
  obtain ⟨N,rfl⟩ := sitePicardMk_surjective X.sheaf b
  change picardNumericalFun s d (sitePicardGroupMk X.sheaf M + sitePicardGroupMk X.sheaf N) = _
  exact (congrArg (picardNumericalFun s d) (sitePicard_add_mk X.sheaf M N)).trans
    (numericalDivisorClass_tensor s d ((locallyInhabited_frame_iff_scheme M.1).1 M.2)
      ((locallyInhabited_frame_iff_scheme N.1).1 N.2))

/-- The divisor-class map from the genuine Picard group, including for
reducible smooth schemes. Tensor product of sheaves is addition in N¹. -/
@[no_expose] def numericalPicardHom : (sitePicardGroup X.sheaf : Type _) →+ NumericalChowGroup s d (d-1) where
  toFun := picardNumericalFun s d
  map_add' := picardNumericalFun_add s d
  map_zero' := by
    have H := picardNumericalFun_add s d 0 0
    rw [add_zero] at H
    exact (add_left_cancel ((add_zero _).trans H)).symm

/-- On an actual invertible module the homomorphism evaluates to the
geometric divisor class of that module on the fundamental cycle. -/
@[simp] theorem numericalPicardHom_line {M : X.Modules} (hM : IsRankOneSchemeModule M) :
    numericalPicardHom s d (sitePicardGroupMk X.sheaf
      ⟨M,(locallyInhabited_frame_iff_scheme M).mpr hM⟩) = numericalDivisorClass s d hM := rfl

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
