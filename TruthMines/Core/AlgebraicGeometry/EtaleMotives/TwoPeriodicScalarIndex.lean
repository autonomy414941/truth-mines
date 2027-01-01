/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Length
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases

/-! # The Euler index of a two-periodic scalar complex

The six-term cycle is the actual homology sequence in the category of modules.
The length identity first takes values in the extended naturals; the signed integer
is used only when both homology modules have finite length. Stacks Project, §42.2. -/

@[expose] public noncomputable section
open CategoryTheory Module LinearMap
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PeriodicIndex
universe u v
variable {R : Type u} [CommRing R]

private theorem length_at_exact {A B D : ModuleCat.{v} R} (f : A ⟶ B) (g : B ⟶ D)
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).Exact) :
    length R B = length R f.hom.range + length R g.hom.range := by
  apply length_eq_add_of_exact f.hom.range.subtype g.hom.rangeRestrict
    f.hom.range.injective_subtype g.hom.surjective_rangeRestrict
  rw [LinearMap.exact_iff,LinearMap.ker_rangeRestrict,Submodule.range_subtype]
  exact h.moduleCat_range_eq_ker.symm

variable {S : ShortComplex (ChainComplex (ModuleCat.{v} R) (ZMod 2))}

/-- Additivity in cyclic form for the true even/odd homology objects. This length
identity is still meaningful if some lengths are infinite. -/
theorem alternating_length (h : S.ShortExact) :
    length R (S.X₂.homology 0) + length R (S.X₁.homology 1) + length R (S.X₃.homology 1) =
      length R (S.X₁.homology 0) + length R (S.X₃.homology 0) + length R (S.X₂.homology 1) := by
  have h01 : (ComplexShape.down (ZMod 2)).Rel 0 1 := by decide
  have h10 : (ComplexShape.down (ZMod 2)).Rel 1 0 := by decide
  rw [length_at_exact _ _ (h.homology_exact₂ 0),
      length_at_exact _ _ (h.homology_exact₁ 0 1 h01),
      length_at_exact _ _ (h.homology_exact₃ 1 0 h10),
      length_at_exact _ _ (h.homology_exact₁ 1 0 h10),
      length_at_exact _ _ (h.homology_exact₃ 0 1 h01),
      length_at_exact _ _ (h.homology_exact₂ 1)]
  ac_rfl

/-- Even-minus-odd Euler characteristic when the two homology modules have finite length.
The totalized expression uses `ENat.toNat`; it is not an Euler characteristic at infinite length. -/
def euler (K : ChainComplex (ModuleCat.{v} R) (ZMod 2)) : ℤ :=
  ((length R (K.homology 0)).toNat : ℤ) - ((length R (K.homology 1)).toNat : ℤ)

private theorem six_finite {x y z X Y Z : ℕ∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤)
    (hz : z ≠ ⊤) (hX : X ≠ ⊤) (hY : Y ≠ ⊤) (hZ : Z ≠ ⊤)
    (e : y + X + Z = x + z + Y) :
    (y.toNat : ℤ) - Y.toNat = (x.toNat : ℤ) - X.toNat + ((z.toNat : ℤ) - Z.toNat) := by
  lift x to ℕ using hx
  lift y to ℕ using hy
  lift z to ℕ using hz
  lift X to ℕ using hX
  lift Y to ℕ using hY
  lift Z to ℕ using hZ
  norm_cast at e
  simp only [ENat.toNat_natCast]
  omega

theorem euler_shortExact (h : S.ShortExact)
    (h₁ : ∀ i, IsFiniteLength R (S.X₁.homology i))
    (h₂ : ∀ i, IsFiniteLength R (S.X₂.homology i))
    (h₃ : ∀ i, IsFiniteLength R (S.X₃.homology i)) :
    euler S.X₂ = euler S.X₁ + euler S.X₃ := by
  exact six_finite (length_ne_top_iff.mpr (h₁ 0)) (length_ne_top_iff.mpr (h₂ 0))
    (length_ne_top_iff.mpr (h₃ 0)) (length_ne_top_iff.mpr (h₁ 1))
    (length_ne_top_iff.mpr (h₂ 1)) (length_ne_top_iff.mpr (h₃ 1)) (alternating_length h)

private theorem middle_term_length (D : ShortComplex (ModuleCat.{v} R)) :
    length R D.X₂ = length R D.f.hom.range + length R D.homology + length R D.g.hom.range := by
  let f := D.moduleCatToCycles
  let p := D.g.hom.ker
  have hi : f.range.map p.subtype = D.f.hom.range := by rw [←LinearMap.range_comp]; rfl
  let e := (Submodule.equivMapOfInjective p.subtype p.injective_subtype f.range).trans
    (LinearEquiv.ofEq _ _ hi)
  have hq := length_eq_add_of_exact f.range.subtype f.range.mkQ f.range.injective_subtype
    f.range.mkQ_surjective (LinearMap.exact_subtype_mkQ f.range)
  have hk := length_eq_add_of_exact p.subtype D.g.hom.rangeRestrict p.injective_subtype
    D.g.hom.surjective_rangeRestrict (by rw [LinearMap.exact_iff,ker_rangeRestrict,Submodule.range_subtype])
  have h := D.moduleCatHomologyIso.toLinearEquiv.length_eq
  change length R D.homology = length R (p ⧸ f.range) at h
  rw [hk,hq,e.length_eq,h]

variable (a b : R) (M : ModuleCat.{v} R)
def scalarDifferential (i : ZMod 2) : M ⟶ M :=
  ModuleCat.ofHom ((if i = 0 then a else b) • (LinearMap.id : M →ₗ[R] M))

/-- Matrix factorization of zero on a module: in one parity multiply by a, in the
other by b. Neither individual endomorphism need be regular. -/
def scalarComplex (hab : ∀ x : M, (a*b) • x = 0) : ChainComplex (ModuleCat.{v} R) (ZMod 2) :=
  ChainComplex.of (fun _ ↦ M) (scalarDifferential a b M) fun i ↦ by
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases hi with rfl | rfl
    · ext x
      change a • (b • x) = 0
      rw [← mul_smul, hab]
    · ext x
      change b • (a • x) = 0
      rw [← mul_smul, mul_comm b a, hab]

/-- If the module itself has finite length, the two homology objects have the same
length, so finite-length errors do not affect this index. Stacks, Lemma 42.2.5. -/
theorem scalarEuler_finite (hab : ∀ x : M, (a*b) • x = 0) (hm : IsFiniteLength R M) :
    euler (scalarComplex a b M hab) = 0 := by
  let K := scalarComplex a b M hab
  let A := scalarDifferential a b M 0
  let B := scalarDifferential a b M 1
  have h10 : (ComplexShape.down (ZMod 2)).Rel 1 0 := by decide
  have h01 : (ComplexShape.down (ZMod 2)).Rel 0 1 := by decide
  have e₀ := (K.homologyIsoSc' 1 0 1 ((ComplexShape.down _).prev_eq' h10)
    ((ComplexShape.down _).next_eq' h01)).toLinearEquiv.length_eq
  have e₁ := (K.homologyIsoSc' 0 1 0 ((ComplexShape.down _).prev_eq' h01)
    ((ComplexShape.down _).next_eq' h10)).toLinearEquiv.length_eq
  have l₀ := middle_term_length (K.sc' 1 0 1)
  have l₁ := middle_term_length (K.sc' 0 1 0)
  rw [←e₀] at l₀
  rw [←e₁] at l₁
  change length R M = length R A.hom.range + length R (K.homology 0) + length R B.hom.range at l₀
  change length R M = length R B.hom.range + length R (K.homology 1) + length R A.hom.range at l₁
  have hA : length R A.hom.range ≠ ⊤ :=
    length_ne_top_iff.mpr (hm.of_injective A.hom.range.injective_subtype)
  have hB : length R B.hom.range ≠ ⊤ :=
    length_ne_top_iff.mpr (hm.of_injective B.hom.range.injective_subtype)
  have eh : length R (K.homology 0) = length R (K.homology 1) := by
    apply ENat.add_left_injective_of_ne_top hA
    apply ENat.add_left_injective_of_ne_top hB
    change length R (K.homology 0) + length R A.hom.range + length R B.hom.range =
      length R (K.homology 1) + length R A.hom.range + length R B.hom.range
    calc
      _ = length R M := by rw [l₀]; ac_rfl
      _ = _ := by rw [l₁]; ac_rfl
  change (↑(length R (K.homology 0)).toNat : ℤ) - ↑(length R (K.homology 1)).toNat = 0
  rw [eh,sub_self]

variable {M} {N : ModuleCat.{v} R}

def scalarMap (hM : ∀ x : M, (a*b) • x = 0) (hN : ∀ x : N, (a*b) • x = 0) (f : M ⟶ N) :
    scalarComplex a b M hM ⟶ scalarComplex a b N hN :=
  ChainComplex.ofHom (fun _ ↦ f) fun i ↦ by
    simp only [scalarComplex,ChainComplex.of_d]
    ext x
    exact (f.hom.map_smul _ _).symm

variable (D : ShortComplex (ModuleCat.{v} R))
    (hA : ∀ x : D.X₁, (a*b) • x = 0) (hB : ∀ x : D.X₂, (a*b) • x = 0)
    (hC : ∀ x : D.X₃, (a*b) • x = 0)

def scalarSequence : ShortComplex (ChainComplex (ModuleCat.{v} R) (ZMod 2)) :=
  ShortComplex.mk (scalarMap a b hA hB D.f) (scalarMap a b hB hC D.g) (by
    ext i x
    exact D.zero_apply x)

/-- Every short exact sequence of modules annihilated by ab yields the actual six-term
periodic homology sequence for multiplication by a and b. -/
theorem scalarSequence_shortExact (hD : D.ShortExact) :
    (scalarSequence a b D hA hB hC).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun _ ↦ hD)

section Principal
variable (a b : R)
local notation "Q" => R ⧸ Ideal.span {a*b}

/-- The principal quotient on which the two-term factorization lives. -/
theorem annihilatesProduct : ∀ x : Q, (a*b) • x = 0 := by
  intro x
  change Ideal.Quotient.mk _ (a*b) * x = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)),zero_mul]

theorem scalarKernel_quotient {c d : R} (hc : c ∈ nonZeroDivisors R)
    {J : Ideal R} (hJ : J = Ideal.span {c*d}) (x : R ⧸ J) (hx : c • x = 0) :
    ∃ y : R ⧸ J, d • y = x := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
  have h : Ideal.Quotient.mk J (c*r) = 0 := by simpa [map_mul,Algebra.smul_def] using hx
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp h
  rw [hJ,Ideal.mem_span_singleton] at hm
  obtain ⟨z,hz⟩ := hm
  have he : r = d*z := (mul_cancel_left_mem_nonZeroDivisors hc).mp (by simpa [mul_assoc] using hz)
  refine ⟨Ideal.Quotient.mk J z,?_⟩
  simp [he,Algebra.smul_def]

/-- The actual complex of multiplication by a and b on R/(ab) is acyclic when both
are nonzerodivisors, including for a nonreduced base ring. -/
theorem scalarProduct_acyclic (ha : a ∈ nonZeroDivisors R) (hb : b ∈ nonZeroDivisors R) :
    (scalarComplex a b (ModuleCat.of R Q) (annihilatesProduct a b)).Acyclic := by
  intro i
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases hi with rfl | rfl
  · rw [HomologicalComplex.exactAt_iff' _ 1 0 1
      ((ComplexShape.down (ZMod 2)).prev_eq' (by decide : (ComplexShape.down (ZMod 2)).Rel 1 0))
      ((ComplexShape.down (ZMod 2)).next_eq' (by decide : (ComplexShape.down (ZMod 2)).Rel 0 1)),
      ShortComplex.moduleCat_exact_iff]
    exact scalarKernel_quotient (d := a) hb (by rw [mul_comm a b])
  · rw [HomologicalComplex.exactAt_iff' _ 0 1 0
      ((ComplexShape.down (ZMod 2)).prev_eq' (by decide : (ComplexShape.down (ZMod 2)).Rel 0 1))
      ((ComplexShape.down (ZMod 2)).next_eq' (by decide : (ComplexShape.down (ZMod 2)).Rel 1 0)),
      ShortComplex.moduleCat_exact_iff]
    exact scalarKernel_quotient ha rfl
/-- Hence the signed index of the principal product itself vanishes. -/
theorem scalarProduct_euler (ha : a ∈ nonZeroDivisors R) (hb : b ∈ nonZeroDivisors R) :
    euler (scalarComplex a b (ModuleCat.of R Q) (annihilatesProduct a b)) = 0 := by
  let K := scalarComplex a b (ModuleCat.of R Q) (annihilatesProduct a b)
  have h (i : ZMod 2) : Subsingleton (K.homology i) :=
    ModuleCat.isZero_iff_subsingleton.mp ((scalarProduct_acyclic a b ha hb i).isZero_homology)
  let := h 0
  let := h 1
  change (↑(length R (K.homology 0)).toNat : ℤ) - ↑(length R (K.homology 1)).toNat = 0
  simp

end Principal

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PeriodicIndex
