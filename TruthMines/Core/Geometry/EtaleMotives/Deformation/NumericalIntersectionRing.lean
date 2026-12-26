/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.SmoothChowRing
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.NumericalPairing
public import TruthMines.Core.Geometry.EtaleMotives.TensorLineChowCharacter
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveTautologicalQuotient
public import TruthMines.Core.Geometry.EtaleMotives.RingedSitePicardTensor
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Isomorphisms
/-! # Numerical equivalence, the graded intersection algebra and polarizations

On a smooth proper scheme of constant dimension over a field, form the
rational scalar extension of its integral diagonal Chow ring. Quotient by
the ideal annihilating geometric degree under multiplication. Its individual
pieces are exactly the existing complementary numerical Chow groups, even
without projectivity, irreducibility, a chosen cohomology, or a finite
dimensionality hypothesis. The induced total degree pairing is separated.

A line bundle contributes its actual first Chern class on the fundamental
cycle. Numerical hard Lefschetz and primitive positivity are propositions,
not hypotheses of the algebra construction and **not** proved in general.
Their conjunction for all polarizations is equivalent to testing each
genuine projective hyperplane embedding. The primitive splitting and
orthogonality statements record exactly where hard Lefschetz is needed.

Reference: S. L. Kleiman, *Algebraic cycles and the Weil conjectures*,
§1.1 (pp. 361–362), the primitive splitting mechanism of Proposition 1.4.2,
and the numerical positivity appearing in Theorem 3.16(ii). The geometric test uses
the finite-type proper case of the Stacks Project, Tag 01VL. -/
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
def numericalPolarizingClass {M : X.Modules} (hM : IsRankOneSchemeModule M) :
    NumericalChowGroup s d (d-1) :=
  (complementaryKernel s d 1).mkQ (1 ⊗ₜ[ℤ]
    separatedChowCap s (d-1) hM (fundamentalAt s d ((d-1)+1) (by omega)))

/-- Multiplication by any power of a genuine numerical divisor class, on
the classical numerical groups in the indicated two codimensions. -/
def numericalLefschetz (L : NumericalChowGroup s d (d-1)) (i : ℤ) (n : ℕ) :
    NumericalChowGroup s d (d-i) →ₗ[ℚ] NumericalChowGroup s d (d-(i+n)) :=
  (numericalComponent s d (i+n)) ∘ₗ
    (LinearMap.mul ℚ (numericalIntersectionRing s d) ((numericalIn s d 1 L)^n)) ∘ₗ
      numericalIn s d i

theorem numericalIn_lefschetz (L : NumericalChowGroup s d (d-1)) (i : ℤ) (n : ℕ)
    (z : NumericalChowGroup s d (d-i)) :
    numericalIn s d (i+n) (numericalLefschetz s d L i n z) =
      (numericalIn s d 1 L)^n * numericalIn s d i z := by
  apply numericalIn_component
  have hp := numericalPart_pow s d 1 (x := numericalIn s d 1 L) ⟨L,rfl⟩ n
  simpa [add_comm] using numericalPart_mul s d ((n:ℤ)*1) i hp (show numericalIn s d i z ∈ numericalPart s d i from ⟨z,rfl⟩)

/-- Numerical hard Lefschetz for the specified actual numerical divisor.
This is a proposition, and not an assumed unconditional theorem. -/
def NumericalHardLefschetz (L : NumericalChowGroup s d (d-1)) : Prop :=
  ∀ r n : ℕ, 2*r+n=d →
    Set.BijOn (((numericalIn s d 1 L)^n) * ·) (numericalPart s d (r:ℤ))
      (numericalPart s d ((r:ℤ)+n))

/-- The primitive kernel in the group of *actual* codimension-r numerical classes. -/
def numericalPrimitive (L : NumericalChowGroup s d (d-1)) (r : ℕ) :=
  LinearMap.ker (numericalLefschetz s d L (r:ℤ) (d-2*r+1))

/-- The index assertion for a specified scheme line bundle via its geometric
Chow divisor. Applied to polarizations, it is the numerical Hodge-type
positivity statement; it is not asserted for every line bundle. -/
def NumericalIndexForClass (L : NumericalChowGroup s d (d-1)) : Prop :=
  ∀ (r : ℕ) (_ : 2*r ≤ d) (z : NumericalChowGroup s d (d-r)), z ≠ 0 →
    z ∈ numericalPrimitive s d L r →
    0 < (-1:ℚ)^r * numericalRingDegree s d ((numericalIn s d 1 L)^(d-2*r) * (numericalIn s d (r:ℤ) z)^2)

/-- Numerical Hodge-type positivity for the given actual line bundle. -/
abbrev NumericalHodgeIndex {M : X.Modules} (hM : IsRankOneSchemeModule M) : Prop :=
  NumericalIndexForClass s d (numericalPolarizingClass s d hM)

/-- The primitive splitting step under hard Lefschetz. For each (r+1)-class
there is exactly one r-class whose Lefschetz multiple can be subtracted to
make the result primitive. No surjectivity onto an algebraic dual is used. -/
theorem numericalPrimitive_splitting (L : NumericalChowGroup s d (d-1))
    (hL : NumericalHardLefschetz s d L) (r k : ℕ) (hd : 2*(r+1)+k=d)
    (x : numericalIntersectionRing s d) (hx : x ∈ numericalPart s d ((r:ℤ)+1)) :
    ∃! b : numericalPart s d (r:ℤ),
      (numericalIn s d 1 L)^(k+1) * (x-numericalIn s d 1 L*(b : numericalIntersectionRing s d)) = 0 := by
  let l := numericalIn s d 1 L
  obtain ⟨_,hi,hs⟩ := hL r (k+2) (by omega)
  have hp := numericalPart_pow s d 1 (x := l) ⟨L,rfl⟩ (k+1)
  have ht : l^(k+1)*x ∈ numericalPart s d ((r:ℤ)+(k+2:ℕ)) := by
    convert numericalPart_mul s d (((k+1:ℕ):ℤ)*1) ((r:ℤ)+1) hp hx using 2; push_cast; ring
  obtain ⟨b,hb,he⟩ := hs ht
  have poweq (y : numericalIntersectionRing s d) : l^(k+1)*(l*y)=l^(k+2)*y := by
    rw [← mul_assoc,← pow_succ]
  refine ⟨⟨b,hb⟩,?_,?_⟩
  · change l^(k+1)*(x-l*b)=0
    rw [mul_sub,poweq]
    exact sub_eq_zero.mpr he.symm
  · intro c hc
    apply Subtype.ext
    apply hi c.property hb
    change l^(k+1)*(x-l*(c:numericalIntersectionRing s d))=0 at hc
    rw [mul_sub,poweq] at hc
    exact (sub_eq_zero.mp hc).symm.trans he.symm

private theorem numericalPolarizingClass_iso {E F : X.Modules} (e : E ≅ F)
    (hE : IsRankOneSchemeModule E) (hF : IsRankOneSchemeModule F) :
    numericalPolarizingClass s d hE = numericalPolarizingClass s d hF := by
  unfold numericalPolarizingClass
  rw [separatedChowCap_iso s (d-1) e hE hF]

private theorem numericalPolarizingClass_tensor {E F : X.Modules}
    (h : IsRankOneSchemeModule E) (g : IsRankOneSchemeModule F) :
    numericalPolarizingClass s d (isRankOneSchemeModule_tensor h g) =
    numericalPolarizingClass s d h + numericalPolarizingClass s d g := by
  have H (p : ℤ) : separatedChowCap s p (isRankOneSchemeModule_tensor h g) =
      separatedChowCap s p h + separatedChowCap s p g := by
    apply ChowGroup.hom_ext
    intro a
    exact DFunLike.congr_fun (Projectivization.capCycles_tensor (.ofField s) p h g) a
  simp only [numericalPolarizingClass,H,AddMonoidHom.add_apply,TensorProduct.tmul_add,map_add]

private def picardNumericalFun : SitePicardClasses X.sheaf → NumericalChowGroup s d (d-1) :=
  Quotient.lift
    (fun M ↦ numericalPolarizingClass s d ((locallyInhabited_frame_iff_scheme M.1).1 M.2))
    (fun _ _ ⟨e⟩ ↦ numericalPolarizingClass_iso s d e _ _)

private theorem picardNumericalFun_add (a b : sitePicardGroup X.sheaf) :
    picardNumericalFun s d (a+b) = picardNumericalFun s d a + picardNumericalFun s d b := by
  obtain ⟨M,rfl⟩ := sitePicardMk_surjective X.sheaf a
  obtain ⟨N,rfl⟩ := sitePicardMk_surjective X.sheaf b
  change picardNumericalFun s d (sitePicardGroupMk X.sheaf M + sitePicardGroupMk X.sheaf N) = _
  exact (congrArg (picardNumericalFun s d) (sitePicard_add_mk X.sheaf M N)).trans
    (numericalPolarizingClass_tensor s d ((locallyInhabited_frame_iff_scheme M.1).1 M.2)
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

/-- The actual class in Pic(X) of a rank-one scheme module. -/
def actualPicardClass {M : X.Modules} (hM : IsRankOneSchemeModule M) : sitePicardGroup X.sheaf :=
  sitePicardGroupMk X.sheaf ⟨M,(locallyInhabited_frame_iff_scheme M).mpr hM⟩

/-- A positive tensor power is a genuine hyperplane line for a closed projective
embedding over the field. This projective criterion for ampleness does not
substitute positivity of an intersection pairing for geometric ampleness. -/
def HasVeryAmplePower {M : X.Modules} (hM : IsRankOneSchemeModule M) : Prop :=
  ∃ (m : ℕ) (_ : 0<m) (n : ℕ)
    (j : X ⟶ ProjectiveSpace.scheme (ULift.{u} (Fin (n+1))) k), IsClosedImmersion j ∧
    j ≫ ProjectiveSpace.projection (ULift.{u} (Fin (n+1))) k = s ∧
    m • actualPicardClass hM =
      actualPicardClass (isRankOneSchemeModule_pullback j
        (ProjectiveSpace.twistOne_rankOne (ULift.{u} (Fin (n+1))) k))

omit [IsProper s] [AlgebraicGeometry.IsNoetherian X] in
/-- A specified closed embedding gives an actual polarization, already in
the first tensor power. -/
theorem hasVeryAmplePower_hyperplane (n : ℕ)
    (j : X ⟶ ProjectiveSpace.scheme (ULift.{u} (Fin (n+1))) k) [IsClosedImmersion j]
    (hj : j ≫ ProjectiveSpace.projection (ULift.{u} (Fin (n+1))) k = s) :
    HasVeryAmplePower s (isRankOneSchemeModule_pullback j
      (ProjectiveSpace.twistOne_rankOne (ULift.{u} (Fin (n+1))) k)) :=
  ⟨1,by decide,n,j,inferInstance,hj,one_nsmul _⟩

/-- Both numerical standard assertions, for every geometrically ample line on
this actual smooth proper scheme. This is the formulation, not an unconditional
proof of either open assertion. -/
def NumericalStandardConjectures : Prop :=
  ∀ {M : X.Modules} (hM : IsRankOneSchemeModule M), HasVeryAmplePower s hM →
    NumericalHardLefschetz s d (numericalPolarizingClass s d hM) ∧ NumericalHodgeIndex s d hM

/-- The one-step primitive splitting is orthogonal for the actual degree
pairing. This identity needs only primitivity, not the numerical conjectures. -/
theorem numericalPrimitive_orthogonal (L : NumericalChowGroup s d (d-1))
    (r e : ℕ) (h : 2*r+e=d) (z : NumericalChowGroup s d (d-r))
    (hz : z ∈ numericalPrimitive s d L r) (b : numericalIntersectionRing s d) :
    numericalRingDegree s d ((numericalIn s d 1 L)^e * numericalIn s d (r:ℤ) z *
      (numericalIn s d 1 L * b)) = 0 := by
  let l := numericalIn s d 1 L
  let x := numericalIn s d (r:ℤ) z
  have hp := numericalIn_lefschetz s d L (r:ℤ) (d-2*r+1) z
  have hker : numericalLefschetz s d L (r:ℤ) (d-2*r+1) z = 0 := hz
  rw [hker,map_zero] at hp
  have hd : d-2*r=e := by omega
  rw [hd] at hp
  change numericalRingDegree s d (l^e*x*(l*b))=0
  have re : l^e*x*(l*b)=(l^(e+1)*x)*b := by rw [pow_succ]; ac_rfl
  rw [re,← hp,zero_mul,map_zero]

private theorem picardHom_rep {M : X.Modules} (hM : IsRankOneSchemeModule M) :
    numericalPicardHom s d (actualPicardClass hM) = numericalPolarizingClass s d hM := rfl

@[simp] theorem numericalPicardHom_actual {M : X.Modules} (hM : IsRankOneSchemeModule M) :
    numericalPicardHom s d (actualPicardClass hM) = numericalPolarizingClass s d hM :=
  picardHom_rep s d hM

private theorem num_power_smul (c : ℚ) (L : NumericalChowGroup s d (d-1)) (n : ℕ)
    (x : numericalIntersectionRing s d) :
    (numericalIn s d 1 (c • L))^n * x =
    (c^n) • ((numericalIn s d 1 L)^n * x) := by
  rw [map_smul,smul_pow,smul_mul_assoc]

private theorem gradedBijOn_smul {A : Type*} [AddCommGroup A] [Module ℚ A]
    (U W : Submodule ℚ A) (f : A → A) (hf : Set.BijOn f U W) {t : ℚ} (ht : t≠0) :
    Set.BijOn (fun x ↦ t • f x) U W := by
  refine ⟨fun _ hx ↦ W.smul_mem t (hf.1 hx), ?_,?_⟩
  · intro x hx y hy he
    apply hf.2.1 hx hy
    have h := congrArg (fun z : A ↦ t⁻¹ • z) he
    simpa only [smul_smul,inv_mul_cancel₀ ht,one_smul] using h
  · intro y hy
    obtain ⟨x,hx,he⟩ := hf.2.2 (W.smul_mem t⁻¹ hy)
    exact ⟨x,hx,by simp [he,smul_smul,mul_inv_cancel₀ ht]⟩

theorem numericalHardLefschetz_smul (L : NumericalChowGroup s d (d-1))
    {c : ℚ} (hc : c≠0) (H : NumericalHardLefschetz s d L) :
    NumericalHardLefschetz s d (c • L) := by
  intro r n h
  have eq : (((numericalIn s d 1 (c • L))^n) * ·) =
      (fun x : numericalIntersectionRing s d ↦ (c^n) • ((numericalIn s d 1 L)^n*x)) :=
    funext (num_power_smul s d c L n)
  rw [eq]
  exact gradedBijOn_smul _ _ _ (H r n h) (pow_ne_zero _ hc)

theorem primitive_iff_power_zero (L : NumericalChowGroup s d (d-1)) (r : ℕ)
    (z : NumericalChowGroup s d (d-r)) :
    z ∈ numericalPrimitive s d L r ↔
      (numericalIn s d 1 L)^(d-2*r+1) * numericalIn s d r z = 0 := by
  rw [← numericalIn_lefschetz]
  constructor
  · intro hz
    exact (congrArg (numericalIn s d ((r:ℤ)+(d-2*r+1:ℕ))) (show numericalLefschetz s d L r (d-2*r+1) z=0 from hz)).trans (map_zero _)
  · intro hz
    have ha := congrArg (numericalComponent s d ((r:ℤ)+(d-2*r+1:ℕ))) hz
    change numericalLefschetz s d L r (d-2*r+1) z = 0
    simpa only [numericalComponent_in,map_zero] using ha

theorem numericalPrimitive_smul_iff (L : NumericalChowGroup s d (d-1)) {c : ℚ} (hc : c≠0)
    (r : ℕ) (z : NumericalChowGroup s d (d-r)) :
    z ∈ numericalPrimitive s d (c • L) r ↔ z ∈ numericalPrimitive s d L r := by
  rw [primitive_iff_power_zero,primitive_iff_power_zero,num_power_smul,smul_eq_zero]
  simp [hc]

theorem numericalIndex_smul (L : NumericalChowGroup s d (d-1)) {c : ℚ} (hc : 0<c)
    (H : NumericalIndexForClass s d L) : NumericalIndexForClass s d (c • L) := by
  intro r hr z hne hp
  have hz := H r hr z hne ((numericalPrimitive_smul_iff s d L hc.ne' r z).mp hp)
  rw [num_power_smul,map_smul,Rat.smul_def,Rat.cast_id,mul_left_comm]
  exact mul_pos (pow_pos hc (d-2*r)) hz

theorem numericalConditions_smul_iff (L : NumericalChowGroup s d (d-1)) {c : ℚ} (hc : 0<c) :
    (NumericalHardLefschetz s d (c • L) ∧ NumericalIndexForClass s d (c • L)) ↔
    (NumericalHardLefschetz s d L ∧ NumericalIndexForClass s d L) := by
  constructor
  · rintro ⟨H,I⟩
    have h := numericalHardLefschetz_smul s d (c • L) (inv_ne_zero hc.ne') H
    have h' := numericalIndex_smul s d (c • L) (inv_pos.mpr hc) I
    simpa [smul_smul,inv_mul_cancel₀ hc.ne'] using And.intro h h'
  · rintro ⟨H,I⟩
    exact ⟨numericalHardLefschetz_smul s d L hc.ne' H,numericalIndex_smul s d L hc I⟩

/-- It suffices to test the two numerical assertions on actual projective
hyperplanes, over the same field. The reduction uses the geometric Picard
group and is an equivalence of statements, not a proof of their truth. -/
theorem numericalStandardConjectures_iff_hyperplanes :
    NumericalStandardConjectures s d ↔
      ∀ (n : ℕ) (j : X ⟶ ProjectiveSpace.scheme (ULift.{u} (Fin (n+1))) k)
        (_ : IsClosedImmersion j) (_ : j ≫ ProjectiveSpace.projection (ULift.{u} (Fin (n+1))) k = s),
        let h := isRankOneSchemeModule_pullback j
          (ProjectiveSpace.twistOne_rankOne (ULift.{u} (Fin (n+1))) k)
        NumericalHardLefschetz s d (numericalPolarizingClass s d h) ∧ NumericalHodgeIndex s d h := by
  constructor
  · intro H n j hclosed hj
    let _ := hclosed
    exact H _ (hasVeryAmplePower_hyperplane s n j hj)
  · intro H M hM hA
    obtain ⟨m,hm,n,j,hclosed,hj,hPic⟩ := hA
    let h := isRankOneSchemeModule_pullback j
      (ProjectiveSpace.twistOne_rankOne (ULift.{u} (Fin (n+1))) k)
    have hscale : (m:ℚ) • numericalPolarizingClass s d hM = numericalPolarizingClass s d h := by
      rw [Nat.cast_smul_eq_nsmul ℚ]
      exact (map_nsmul (numericalPicardHom s d) m (actualPicardClass hM)).symm.trans (congrArg (numericalPicardHom s d) hPic)
    obtain ⟨h₁,h₂⟩ := H n j hclosed hj
    apply (numericalConditions_smul_iff s d (numericalPolarizingClass s d hM) (c := (m:ℚ)) (by exact_mod_cast hm)).mp
    rw [hscale]
    exact ⟨h₁,h₂⟩

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
