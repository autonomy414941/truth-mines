module

public import TruthMines.Results.ZetaMultiplicity.Density
import all TruthMines.Results.ZetaMultiplicity.Density
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import TruthMines.Core.NumberTheory.Arith.Artin.Decompose
public import TruthMines.Core.NumberTheory.Arith.Artin.Open
import Mathlib.Algebra.Group.Semiconj.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.FixedPointFree
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import TruthMines.Core.NumberTheory.Arith.Artin.BaseChange

/-!
# Projective and Special Linear Subgroup Foundations

Rank-two matrices, coset characters, Gelfand criterion, Frobenius-Schur indicator, involutions, Klein/PSL₂/PGL₂ subgroups, Frobenius identities, and odd-order structure.
-/

@[expose] public noncomputable section
/-!
## Multiplicities in permutation representations

Evaluate the character on fixed cosets, and use Frobenius reciprocity
to realize the multiplicity as a dimension of invariants.
-/

section

open TruthMines.Core.NumberTheory Artin
open scoped Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

theorem coset_character (g : G) (H : Subgroup G) :
    (cosetRep H).character g = (fixed g H : ℂ) := by
  rw [cosetRep, character_perm]
  rfl

theorem mult_identity (H₁ H₂ H₃ H₄ : Subgroup G) (a b c d : ℕ)
    (h : ∀ g, a * fixed g H₁ + b * fixed g H₂ = c * fixed g H₃ + d * fixed g H₄)
    (i : Irr ℂ G) :
    a * (cosetRep H₁).mult i + b * (cosetRep H₂).mult i =
      c * (cosetRep H₃).mult i + d * (cosetRep H₄).mult i := by
  have hc : (((cosetRep H₁).copies a).prod ((cosetRep H₂).copies b)).character =
      (((cosetRep H₃).copies c).prod ((cosetRep H₄).copies d)).character := by
    simp only [character_prod, character_copies]
    funext g
    simp only [Pi.add_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, coset_character]
    exact_mod_cast h g
  simpa only [mult_prod, mult_copies] using congrFun (mult_congr hc) i

theorem coset_antitone {I J : Subgroup G} (h : I ≤ J) (i : Irr ℂ G) : (cosetRep J).mult i ≤ (cosetRep I).mult i := by
  rw [mult, mult, pair_comm, pair_comm i.rep, cosetRep, cosetRep, pair_perm, pair_perm]
  apply Submodule.finrank_mono
  intro x hx g
  exact hx ⟨g.val, h g.property⟩

end TruthMines.ZetaMultiplicity

end

/-!
## Fibers
-/

section

/-! # A four-to-one estimate for a squared Laurent polynomial -/


open Finset
open scoped Classical

namespace TruthMines.ZetaMultiplicity.Odd

private theorem two_to_one {α β : Type*} (S : Finset α) (T : Finset β) (f : α → β)
    (hf : ∀ x ∈ S, f x ∈ T)
    (he : ∀ x y z, f x = f y → f x = f z → x ≠ y → x ≠ z → y = z) :
    S.card ≤ 2 * T.card := by
  apply card_le_mul_card_image_of_maps_to hf
  intro b _
  let U := S.filter (fun x => f x = b)
  change U.card ≤ 2
  obtain h | ⟨x, hx⟩ := U.eq_empty_or_nonempty
  · simp [h]
  obtain h | ⟨y, hy⟩ := (U.erase x).eq_empty_or_nonempty
  · have := card_erase_add_one hx
    rw [h, card_empty] at this
    omega
  have hh (z) (hz : z ∈ U.erase x) : f x = f z ∧ x ≠ z := by
    obtain ⟨hne, hz'⟩ := mem_erase.mp hz
    exact ⟨(mem_filter.mp hx).2.trans (mem_filter.mp hz').2.symm, hne.symm⟩
  have hs : U.erase x ⊆ {y} := by
    intro z hz
    exact mem_singleton.mpr (he _ _ _ (hh z hz).1 (hh y hy).1 (hh z hz).2 (hh y hy).2)
  have hc := card_le_card hs
  rw [card_singleton] at hc
  have := card_erase_add_one hx
  omega

variable {F : Type*} [Field F] [Fintype F]

/-- At most four nonzero inputs can give each value of this expression. -/
theorem four_to_one {a d m : F} (ha : a ≠ 0) (hm : m ≠ 0) (T : Finset F)
    (h : ∀ t : Fˣ, m * (a * t + d * ↑t⁻¹)^2 ∈ T) :
    Fintype.card Fˣ ≤ 4 * T.card := by
  let f (x : Fˣ) := a * x + d * ↑x⁻¹
  have hf (x y : Fˣ) (he : f x = f y) (hn : x ≠ y) : a * (x : F) * y = d := by
    have hu : (x : F) - y ≠ 0 := sub_ne_zero.mpr (fun e => hn (Units.ext e))
    dsimp only [f] at he
    have ex : (x : F) * ↑x⁻¹ = 1 := Units.mul_inv x
    have ey : (y : F) * ↑y⁻¹ = 1 := Units.mul_inv y
    apply mul_right_cancel₀ hu
    linear_combination (x : F) * y * he - d * y * ex + d * x * ey
  let S := univ.image f
  have h₁ : Fintype.card Fˣ ≤ 2 * S.card := by
    rw [← card_univ]
    apply two_to_one _ _ f (fun x hx => mem_image_of_mem f hx)
    intro x y z hxy hxz hny hnz
    apply Units.ext
    apply mul_left_cancel₀ (mul_ne_zero ha x.ne_zero)
    exact (hf x y hxy hny).trans (hf x z hxz hnz).symm
  have h₂ : S.card ≤ 2 * T.card := by
    apply two_to_one _ _ (fun x => m * x^2)
    · intro x hx
      obtain ⟨t, _, rfl⟩ := mem_image.mp hx
      exact h t
    · intro x y z hxy hxz hny hnz
      have hy := (eq_or_eq_neg_of_sq_eq_sq x y (mul_left_cancel₀ hm hxy)).resolve_left hny
      have hz := (eq_or_eq_neg_of_sq_eq_sq x z (mul_left_cancel₀ hm hxz)).resolve_left hnz
      exact neg_injective (hy.symm.trans hz)
  omega

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## A permutation identity from a Frobenius subgroup

Work inside a possibly larger group G. A subgroup C acts on U by
conjugation and each nonidentity element acts without fixed points
outside the identity. Neither group needs to be abelian.
-/

section

open Finset
open scoped Classical Pointwise

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity

variable {G : Type*} [Group G] {C U : Subgroup G}

structure FrobeniusPair (C U : Subgroup G) : Prop where
  normalizes : C ≤ Subgroup.normalizer U
  free : ∀ ⦃c u : G⦄, c ∈ C → c ≠ 1 → u ∈ U → c * u = u * c → u = 1

namespace FrobeniusPair

variable (h : FrobeniusPair C U)

include h in
theorem disjoint {c : G} (hc : c ∈ C) (hu : c ∈ U) : c = 1 := by
  by_contra hn
  exact hn (h.free hc hn hu rfl)

def equiv (h : FrobeniusPair C U) : C × U ≃ ↥(C ⊔ U) :=
  Equiv.ofBijective (fun p => ⟨p.1.val * p.2.val, Subgroup.mul_mem_sup p.1.property p.2.property⟩)
    (by
      constructor
      · rintro ⟨c, u⟩ ⟨d, v⟩ he
        replace he : c.val * u.val = d.val * v.val := congrArg Subtype.val he
        have h₁ : d.val⁻¹ * c.val = v.val * u.val⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← he, mul_inv_cancel_right]
        have h₂ := h.disjoint (C.mul_mem (C.inv_mem d.property) c.property)
          (h₁.symm ▸ U.mul_mem v.property (U.inv_mem u.property))
        obtain rfl : d = c := Subtype.ext (inv_mul_eq_one.mp h₂)
        exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
      · rintro ⟨g, hg⟩
        rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ h.normalizes] at hg
        obtain ⟨c, hc, u, hu, rfl⟩ := hg
        exact ⟨(⟨c, hc⟩, ⟨u, hu⟩), rfl⟩)

variable [Finite G]

include h in
theorem conjugate {c u : G} (hc : c ∈ C) (hn : c ≠ 1) (hu : u ∈ U) :
    IsConj (c * u) c := by
  let φ : U →* U :=
    { toFun := fun v => ⟨c * v.val * c⁻¹, ((Subgroup.mem_normalizer_iff.mp
        (h.normalizes hc)) v.val).mp v.property⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp [mul_assoc]) }
  have hf : MonoidHom.FixedPointFree φ := fun v he => Subtype.ext
    (h.free hc hn v.property (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val he)))
  obtain ⟨v, hv⟩ := hf.commutatorMap_surjective ⟨u, hu⟩
  have he : v.val * (c * v.val * c⁻¹)⁻¹ = u := by
    simpa only [MonoidHom.commutatorMap_apply, div_eq_mul_inv] using
      (show v.val / (c * v.val * c⁻¹) = u from congrArg Subtype.val hv)
  refine IsConj.symm (isConj_iff.mpr ⟨c * v.val, ?_⟩)
  rw [← he]
  group

include h in
theorem relation (x : G) :
    Nat.card C * fixed x C + fixed x U =
      1 * fixed x ⊥ + Nat.card C * fixed x (C ⊔ U) := by
  let : Fintype C := Fintype.ofFinite _
  let : Fintype U := Fintype.ofFinite _
  let : Fintype ↥(C ⊔ U) := Fintype.ofFinite _
  have he := sum_transporters x (C ⊔ U)
  rw [← Nat.card_congr h.equiv, Nat.card_prod, ← Equiv.sum_comp h.equiv, Fintype.sum_prod_type] at he
  change (∑ c : C, ∑ u : U, transporters x (c.val * u.val)) = _ at he
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := U))
  rw [mul_add, mul_add, mul_left_comm (Nat.card U) (Nat.card C) (fixed x (C ⊔ U)),
    ← mul_assoc (Nat.card C), ← he, ← sum_transporters, ← sum_transporters, mul_sum,
    ← add_sum_erase _ _ (mem_univ (1 : C)),
    ← add_sum_erase _ (fun c : C => ∑ u : U, transporters x (c.val * u.val))
      (mem_univ (1 : C)), Subgroup.coe_one, transporters_one, one_mul]
  have hs : ∑ c ∈ univ.erase (1 : C), ∑ u : U, transporters x (c.val * u.val) =
      ∑ c ∈ univ.erase (1 : C), Nat.card U * transporters x c.val := by
    refine sum_congr rfl fun c hc => ?_
    have hn : c.val ≠ 1 := fun e => (mem_erase.mp hc).1 (Subtype.ext e)
    simp [fun u : U => transporters_conj x (h.conjugate c.property hn u.property),
      Nat.card_eq_fintype_card]
  simp only [hs, one_mul]
  omega

end FrobeniusPair

end TruthMines.ZetaMultiplicity

end

/-!
## An involution criterion for multiplicity one

If every coset contains a solution of x² = 1, any pair of cosets
can be interchanged. Every equivariant matrix is then symmetric.
This makes the endomorphism algebra commutative.
-/

section

open TruthMines.Core.NumberTheory Artin
open scoped Classical

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

private theorem comm_mult (A : Artin ℂ G)
    (h : ∀ f g : A.Hom A, f.comp g = g.comp f) (i : Irr ℂ G) : A.mult i ≤ 1 := by
  by_cases hp : 0 < A.mult i
  · obtain ⟨f,hf⟩ := (A.mult_pos_iff i).mp hp
    obtain ⟨r,hr⟩ := exists_retraction f hf
    apply finrank_le_one_iff.mpr
    refine ⟨f,fun g => ?_⟩
    obtain ⟨c,hc⟩ := i.irred.scalar (r.comp g)
    refine ⟨c, Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_)⟩
    have hu := DFunLike.congr_fun (h (f.comp r) (g.comp r)) (f x)
    change f (r (g (r (f x)))) = g (r (f (r (f x)))) at hu
    rw [hr,hr] at hu
    change f ((r.comp g) x) = g x at hu
    rw [hc] at hu
    change f (c • x) = g x at hu
    rw [map_smul] at hu
    exact hu
  · omega

omit [Finite G] in
private theorem swap_comm {X : Type} [Fintype X] (σ : G →* Equiv.Perm X)
    (h : ∀ a b, ∃ g, σ g a = b ∧ σ g b = a)
    (f g : (permFun ℂ σ (isOpen_discrete _)).Hom (permFun ℂ σ (isOpen_discrete _))) :
    f.comp g = g.comp f := by
  let V := permFun ℂ σ (isOpen_discrete _)
  have he (u : V.Hom V) :
      (LinearMap.toMatrix' (R := ℂ) (n := X) (m := X) u.toLinearMap).transpose =
        LinearMap.toMatrix' u.toLinearMap := by
    ext a b
    obtain ⟨x,ha,hb⟩ := h a b
    have hp : V.ρ x (Pi.single a (1:ℂ)) = Pi.single b (1:ℂ) := by
      funext y
      change (Pi.single a 1 : X → ℂ) ((σ x)⁻¹ y) = (Pi.single b 1 : X → ℂ) y
      simp only [Pi.single_apply, Equiv.Perm.inv_eq_iff_eq, ha]
    have hu := Representation.IntertwiningMap.isIntertwining _ _ u x (Pi.single a 1)
    rw [hp] at hu
    have hc := congrFun hu a
    change u (Pi.single b 1) a = u (Pi.single a 1) ((σ x)⁻¹ a) at hc
    rw [Equiv.Perm.inv_eq_iff_eq.mpr hb.symm] at hc
    exact hc.symm
  have hh := he (f.comp g)
  change (LinearMap.toMatrix' (f.toLinearMap.comp g.toLinearMap)).transpose = _ at hh
  rw [LinearMap.toMatrix'_comp, Matrix.transpose_mul, he f, he g, ← LinearMap.toMatrix'_comp] at hh
  exact Representation.IntertwiningMap.ext (LinearMap.toMatrix'.injective hh.symm)

def Reflected (H : Subgroup G) : Prop := ∀ g : G, ∃ y ∈ H, (g*y)*(g*y) = 1

theorem Reflected.mult {H : Subgroup G} (h : Reflected H) (i : Irr ℂ G) :
    (cosetRep H).mult i ≤ 1 := by
  let X := G ⧸ H
  let σ := MulAction.toPermHom G X
  let V := permFun ℂ σ (isOpen_discrete _)
  have he : (cosetRep H).character = V.character := by
    funext g
    rw [coset_character, character_permFun]
    rfl
  rw [mult_congr he]
  let := Fintype.ofFinite X
  apply comm_mult V _ i
  apply swap_comm σ
  intro a b
  induction a using QuotientGroup.induction_on with | _ a =>
  induction b using QuotientGroup.induction_on with | _ b =>
  obtain ⟨y,hy,he⟩ := h (a⁻¹*b)
  refine ⟨a * (a⁻¹*b*y) * a⁻¹, ?_, ?_⟩
  · change (↑(a * (a⁻¹*b*y) * a⁻¹ * a) : G ⧸ H) = ↑b
    rw [inv_mul_cancel_right, ← mul_assoc, mul_inv_cancel_left]
    exact QuotientGroup.eq.mpr (by simpa using H.inv_mem hy)
  · change (↑(a * (a⁻¹*b*y) * a⁻¹ * b) : G ⧸ H) = ↑a
    have hu : a * (a⁻¹*b*y) * a⁻¹ * b * y = a := by
      rw [mul_assoc, mul_assoc, mul_assoc, ← mul_assoc a⁻¹, he, mul_one]
    apply QuotientGroup.eq.mpr
    rw [← eq_inv_mul_iff_mul_eq.mpr hu]
    exact hy

end TruthMines.ZetaMultiplicity

end

/-!
## An upper bound for the Frobenius–Schur indicator

The average of the alternating part of the tensor square is idempotent.
Its trace compares the sum of character squares with the character sum
on squares. We need only the upper bound on the indicator.
-/

section

open TruthMines.Core.NumberTheory Artin
open scoped Classical

namespace TruthMines.ZetaMultiplicity

namespace Indicator

open Matrix

variable {ι : Type} [Fintype ι]

private def alt (A : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun i j => A i.1 j.1 * A i.2 j.2 - A i.1 j.2 * A i.2 j.1

private theorem alt_trace (A : Matrix ι ι ℂ) :
    (alt A).trace = A.trace * A.trace - (A*A).trace := by
  simp only [Matrix.trace, diag_apply, alt, of_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    Fintype.sum_mul_sum, Finset.sum_sub_distrib]

private theorem alt_mul (A B : Matrix ι ι ℂ) :
    alt A * alt B = (2:ℂ) • alt (A*B) := by
  ext ⟨i,j⟩ ⟨p,q⟩
  simp only [alt, Matrix.mul_apply, of_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
    Fintype.sum_mul_sum, sub_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun k l => A i l * A j k * (B k p * B l q - B k q * B l p))]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

open LinearMap in
private theorem nonneg {M : Matrix ι ι ℂ} (h : IsIdempotentElem M) : 0 ≤ M.trace.re := by
  let e := LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ ι)
  have he : LinearMap.trace ℂ _ (e.symm M) = M.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι)]
    exact congrArg Matrix.trace (e.apply_symm_apply M)
  have hp := h.map e.symm
  rw [← he, hp.isProj_range.trace]
  simp

variable {G : Type} [Group G] [Fintype G]

private theorem alt_sum [DecidableEq ι] (A : G →* Matrix ι ι ℂ) :
    0 ≤ (∑ g : G, ((A g).trace * (A g).trace - (A (g*g)).trace)).re := by
  let S := ∑ g, alt (A g)
  let d : ℂ := (Fintype.card G : ℂ) * 2
  have hd : d ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) two_ne_zero
  have hs : S*S = d • S := by
    have hh (g : G) : alt (A g) * S = (2:ℂ) • S := by
      simp only [S, Finset.mul_sum, alt_mul, ← map_mul, ← Finset.smul_sum]
      exact congrArg ((2:ℂ) • ·) (Equiv.sum_comp (Equiv.mulLeft g) (fun i => alt (A i)))
    change (∑ g, alt (A g)) * S = _
    rw [Finset.sum_mul]
    simp only [hh, Finset.sum_const, Finset.card_univ, d, mul_smul, Nat.cast_smul_eq_nsmul]
  have hi : IsIdempotentElem (d⁻¹ • S) := by
    rw [IsIdempotentElem, smul_mul_assoc, mul_smul_comm, hs, inv_smul_smul₀ hd]
  have ht : (d⁻¹ • S).trace = d⁻¹ * ∑ g : G, ((A g).trace * (A g).trace - (A (g*g)).trace) := by
    simp only [S, Matrix.trace_smul, Matrix.trace_sum, alt_trace, smul_eq_mul, map_mul]
  have hn := nonneg hi
  have hd' : d⁻¹ = (((Fintype.card G:ℝ)*2)⁻¹:ℝ) := by simp [d]
  rw [ht, hd', Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hn
  have hc : 0 < (Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  exact nonneg_of_mul_nonneg_right hn (by positivity)

variable [TopologicalSpace G]

theorem le_one [DiscreteTopology G] (A : Artin ℂ G) (h : A.Irred) :
    (∑ g : G, A.character (g*g)).re ≤ (Nat.card G : ℝ) := by
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ A.V)
  let M := (e.toAlgHom.toRingHom.toMonoidHom).comp A.ρ
  have ht (g : G) : (M g).trace = A.character g :=
    (LinearMap.trace_eq_matrix_trace ℂ (Module.finBasis ℂ A.V) (A.ρ g)).symm
  have hp := A.dual.pair_eq_sum A
  simp only [character_dual, inv_inv] at hp
  have he := congrArg (fun z : ℂ => (Nat.card G:ℂ)*z) hp.symm
  rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at he
  have hi := alt_sum M
  simp only [ht, Finset.sum_sub_distrib, he, Complex.sub_re, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at hi
  refine (sub_nonneg.mp hi).trans ?_
  rw [h.dual.pair_eq h]
  split <;> simp

end Indicator

end TruthMines.ZetaMultiplicity

end

/-!
## Klein
-/

section

/-! # A character identity for a four group and the projective Weyl involution -/


open Matrix Finset
open scoped MatrixGroups Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity.Odd

variable {G : Type*} [Group G] [Finite G]

theorem four_group {x y : G} (hx : x ≠ 1) (hs : x * x = 1)
    (hy : IsConj x y) (hz : IsConj x (x*y)) :
    ∃ V : Subgroup G, (∀ a, a ∈ V ↔ a = 1 ∨ a = x ∨ a = y ∨ a = x*y) ∧
      Nat.card V = 4 ∧ ∀ g : G, transporters g 1 + 3 * transporters g x = 4 * fixed g V := by
  have inv {a : G} (h : IsConj x a) : a⁻¹ = a := by
    have hh := IsConj.pow 2 h
    rw [sq, sq, hs, isConj_one_right] at hh
    exact inv_eq_of_mul_eq_one_right hh
  have ix : x⁻¹ = x := inv (.refl _)
  have iy := inv hy
  have iz := inv hz
  have comm : y*x = x*y := by simpa only [_root_.mul_inv_rev, ix, iy] using iz
  have sy := inv_mul_cancel y
  rw [iy] at sy
  have sz := inv_mul_cancel (x*y)
  rw [iz] at sz
  have xz : x*(x*y) = y := by rw [← mul_assoc, hs, one_mul]
  have zy : x*y*y = x := by rw [mul_assoc, sy, mul_one]
  have yz : y*(x*y) = x := by rw [← mul_assoc, comm, zy]
  have zx : x*y*x = y := by rw [mul_assoc, comm, xz]
  let V : Subgroup G :=
    { carrier := {a | a = 1 ∨ a = x ∨ a = y ∨ a = x*y}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
          simp [hs, sy, sz, comm, xz, zy, yz, zx]
      inv_mem' := by
        rintro _ (rfl | rfl | rfl | rfl) <;> simp [ix, iy, iz] }
  have ny : y ≠ 1 := fun h => hx (isConj_one_left.mp (h ▸ hy))
  have nz : x*y ≠ 1 := fun h => hx (isConj_one_left.mp (h ▸ hz))
  have ne : x ≠ y := by rintro rfl; exact nz hs
  have nxz : x ≠ x*y := by simpa using ny
  have nyz : y ≠ x*y := by simpa using hx
  let e : Fin 4 ≃ V :=
    Equiv.ofBijective ![⟨1, V.one_mem⟩, ⟨x, Or.inr (Or.inl rfl)⟩,
      ⟨y, Or.inr (Or.inr (Or.inl rfl))⟩, ⟨x*y, Or.inr (Or.inr (Or.inr rfl))⟩] (by
        constructor
        · intro i j h
          replace h := congrArg Subtype.val h
          fin_cases i <;> fin_cases j <;>
            first | rfl | exact (hx h).elim | exact (ny h).elim | exact (nz h).elim
                  | exact (ne h).elim | exact (nxz h).elim | exact (nyz h).elim
                  | exact (hx h.symm).elim | exact (ny h.symm).elim | exact (nz h.symm).elim
                  | exact (ne h.symm).elim | exact (nxz h.symm).elim | exact (nyz h.symm).elim
        · rintro ⟨a, ha⟩
          rcases ha with rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩)
  let : Fintype V := Fintype.ofFinite V
  refine ⟨V, fun a => Iff.rfl, (Nat.card_congr e.symm).trans (Nat.card_fin 4), fun g => ?_⟩
  have hh := sum_transporters g V
  rw [← Nat.card_congr e, Nat.card_fin, ← Equiv.sum_comp e, Fin.sum_univ_four] at hh
  change transporters g 1 + transporters g x + transporters g y + transporters g (x*y) = _ at hh
  rw [← transporters_conj g hy, ← transporters_conj g hz] at hh
  rw [← hh]
  ring

variable {F : Type*} [Field F]

theorem proj_neg_one : proj F (-1) = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  exact Subgroup.mem_center_iff.mpr (fun x => by simp)

theorem proj_neg (g : SL(2, F)) : proj F (-g) = proj F g := by
  rw [← neg_one_mul, map_mul, proj_neg_one, one_mul]

theorem proj_J_ne_one : proj F (J F) ≠ 1 := by
  intro h
  have hz : J F ∈ Subgroup.center SL(2, F) := (QuotientGroup.eq_one_iff _).mp h
  have he := SpecialLinearGroup.scalar_eq_self_of_mem_center hz 0
  have := congrArg (fun m : Matrix (Fin 2) (Fin 2) F => m 0 1) he
  simp [J, form] at this

theorem proj_J_mul : proj F (J F) * proj F (J F) = 1 := by
  have hs : J F * J F = -1 := by
    apply Subtype.ext
    change (J F).val * (J F).val = (-1 : SL(2,F)).val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, form]
  rw [← map_mul, hs, proj_neg_one]

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## Permutation characters of image subgroups

One may average the transporter counts over a subgroup upstairs,
even if it does not contain the kernel. We count the same sum twice
by translating through the image.
-/

section

open scoped Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity

variable {G Γ : Type*} [Group G] [Group Γ]

theorem sum_transporters_map [Finite G] (π : Γ →* G) (x : G)
    (H : Subgroup Γ) [Fintype H] :
    ∑ y : H, transporters x (π y) = Nat.card H * fixed x (H.map π) := by
  let : Fintype (H.map π) := Fintype.ofFinite _
  let f (z : H.map π) := transporters x z.val
  let p := π.subgroupMap H
  have ha (u : H) : ∑ v : H.map π, f (p u * v) = Nat.card (H.map π) * fixed x (H.map π) :=
    (Equiv.sum_comp (Equiv.mulLeft (p u)) f).trans (sum_transporters x (H.map π))
  have hb (v : H.map π) : ∑ u : H, f (p u * v) = ∑ y : H, transporters x (π y) := by
    obtain ⟨w, rfl⟩ := π.subgroupMap_surjective H v
    change ∑ u : H, f (p u * p w) = ∑ u : H, f (p u)
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulRight w) (f ∘ p)
  have he := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun u v => f (p u * v))
  simp only [ha, hb, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at he
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥(H.map π)))
  exact he.symm.trans (mul_left_comm _ _ _)

end TruthMines.ZetaMultiplicity

end

/-!
## Projection
-/

section

/-! # The projective quotient on subgroups containing both signs -/


open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type*} [Field F]

theorem proj_ker {x : SL(2, F)} : x ∈ (proj F).ker ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    change x ∈ (QuotientGroup.mk' (Subgroup.center SL(2,F))).ker at h
    rw [QuotientGroup.ker_mk', SpecialLinearGroup.mem_center_iff] at h
    obtain ⟨r, hr, he⟩ := h
    rw [Fintype.card_fin] at hr
    rcases eq_or_eq_neg_of_sq_eq_sq r 1 (by rwa [one_pow]) with rfl | rfl
    · exact .inl (Subtype.ext (by rw [← he]; simp))
    · exact .inr (Subtype.ext (by rw [← he, map_neg, map_one]; rfl))
  · rintro (rfl | rfl)
    · exact (proj F).ker.one_mem
    · exact proj_neg_one

theorem proj_card_double (hq : (-1 : F) ≠ 1)
    (H : Subgroup SL(2,F)) (hn : -1 ∈ H) :
    2 * Nat.card (H.map (proj F)) = Nat.card H := by
  have hne : (-1 : SL(2, F)) ≠ 1 := by
    intro he
    have := congrArg (fun x : SL(2, F) => x 0 0) he
    exact hq (by simpa using this)
  have hk : (proj F).ker ≤ H := by
    intro x hx
    rcases proj_ker.mp hx with rfl | rfl
    · exact H.one_mem
    · exact hn
  let e : Bool ≃ (proj F).ker := Equiv.ofBijective
    (fun b => if b then ⟨1, (proj F).ker.one_mem⟩ else ⟨-1, proj_neg_one⟩) (by
      constructor
      · intro a b h
        replace h := congrArg Subtype.val h
        cases a <;> cases b <;> first | rfl | exact (hne h).elim | exact (hne h.symm).elim
      · rintro ⟨x, hx⟩
        rcases proj_ker.mp hx with rfl | rfl
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩)
  have he := Subgroup.card_ker_mul_card_of_surjective ((proj F).subgroupMap_surjective H)
  rwa [Subgroup.ker_subgroupMap, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hk).toEquiv,
    ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool] at he

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## ProjectiveSubgroups
-/

section

/-! # Translations and the split torus in the projective special linear group -/


open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type*} [Field F]

variable (F) in
def translations : Subgroup SL(2,F) where
  carrier := {g | ∃ b, upper 1 b = g}
  one_mem' := ⟨0, upper_one⟩
  mul_mem' := by
    rintro _ _ ⟨b, rfl⟩ ⟨d, rfl⟩
    exact ⟨_, by rw [upper_mul, one_mul]⟩
  inv_mem' := by
    rintro _ ⟨b, rfl⟩
    exact ⟨-b, by rw [upper_inv, inv_one]⟩

def translationsEquiv : F ≃ translations F :=
  Equiv.ofBijective (fun b => ⟨upper 1 b, b, rfl⟩) (by
    constructor
    · intro a b h
      exact (upper_inj (congrArg Subtype.val h)).2
    · rintro ⟨_, a, rfl⟩
      exact ⟨a, rfl⟩)

theorem upper_neg (a : Fˣ) (b : F) : upper (-a) (-b) = -upper a b := by
  apply Subtype.ext
  change (upper (-a) (-b)).val = -(upper a b).val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper]

theorem upper_neg_one : upper (-1 : Fˣ) 0 = -1 := by
  simpa only [neg_zero, upper_one] using upper_neg (1 : Fˣ) 0

variable (F) in
def U := (translations F).map (proj F)

variable [Fintype F]

theorem card_translations (F : Type*) [Field F] [Fintype F] :
    Nat.card (translations F) = Fintype.card F := by
  rw [← Nat.card_congr translationsEquiv, Nat.card_eq_fintype_card]

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## Affine
-/

section

/-! # The projective torus acts freely on nontrivial translations -/


open Matrix Finset
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type*} [Field F]

theorem proj_eq_iff {a b : SL(2,F)} :
    proj F a = proj F b ↔ a = b ∨ a = -b := by
  constructor
  · intro h
    have hh : a * b⁻¹ ∈ (proj F).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
    rcases proj_ker.mp hh with he | he
    · exact .inl (mul_inv_eq_one.mp he)
    · exact .inr (by simpa using (mul_inv_eq_iff_eq_mul.mp he))
  · rintro (rfl | rfl)
    · rfl
    · exact proj_neg _

theorem diag_range (F : Type*) [Field F] : (diagHom F).range = T F := by
  ext g
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨upper a 0, ⟨a, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩

def tr (x : F) : PSL(2,F) := proj F (upper 1 x)

theorem tr_zero : tr (0 : F) = 1 := by rw [tr, upper_one, map_one]

theorem tr_mul (x y : F) : tr x * tr y = tr (x+y) := by
  simp [tr, ← map_mul, upper_mul, add_comm]

theorem tr_mem_torus {x : F} (h : tr x ∈ T F) : x = 0 := by
  obtain ⟨_, ⟨a, rfl⟩, he⟩ := h
  rcases proj_eq_iff.mp he.symm with hh | hh
  · exact (upper_inj hh).2
  · rw [← upper_neg, neg_zero] at hh
    exact (upper_inj hh).2

theorem tr_injective : Function.Injective (tr (F := F)) := by
  intro x y h
  apply sub_eq_zero.mp
  apply tr_mem_torus
  rw [sub_eq_add_neg, ← tr_mul, h, tr_mul, add_neg_cancel, tr_zero]
  exact (T F).one_mem

def trEquiv (F : Type*) [Field F] : F ≃ U F :=
  Equiv.ofBijective (fun x => ⟨tr x, upper 1 x, ⟨x, rfl⟩, rfl⟩) (by
    constructor
    · exact fun _ _ he => tr_injective (congrArg Subtype.val he)
    · rintro ⟨_, _, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩)

theorem diag_conjugate (a : Fˣ) (x : F) :
    diagHom F a * tr x * (diagHom F a)⁻¹ = tr ((a : F)^2 * x) := by
  change proj F (upper a 0) * proj F (upper 1 x) * (proj F (upper a 0))⁻¹ = _
  rw [← map_inv, ← map_mul, ← map_mul, upper_inv, upper_mul, upper_mul, inv_inv,
    mul_one, mul_inv_cancel, neg_zero, mul_zero, zero_mul, add_zero, zero_add]
  rw [tr, mul_right_comm, sq]

variable {C : Subgroup PSL(2,F)} (hc : C ≤ T F)

include hc in
theorem affine_pair : FrobeniusPair C (U F) := by
  have act {c v : PSL(2,F)} (hc' : c ∈ C) (hv : v ∈ U F) : c * v * c⁻¹ ∈ U F := by
    obtain ⟨a, rfl⟩ : c ∈ (diagHom F).range := (diag_range F).symm ▸ hc hc'
    obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hv
    change diagHom F a * tr x * _ ∈ U F
    rw [diag_conjugate]
    exact (trEquiv F _).property
  constructor
  · intro c hc'
    refine Subgroup.mem_normalizer_iff.mpr fun v => ⟨act hc', fun h => ?_⟩
    simpa [mul_assoc] using act (C.inv_mem hc') h
  · intro c v hc' hn hv h
    obtain ⟨a, rfl⟩ : c ∈ (diagHom F).range := (diag_range F).symm ▸ hc hc'
    obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hv
    change tr x = 1
    by_cases hx : x = 0
    · exact hx ▸ tr_zero
    have he : tr ((a : F)^2 * x) = tr x := by rw [← diag_conjugate]; exact mul_inv_eq_iff_eq_mul.mpr h
    have hs : (a : F)^2 = (1 : F)^2 := mul_right_cancel₀ hx (by
      rw [one_pow, one_mul]; exact tr_injective he)
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with hp | hp
    · obtain rfl : a = 1 := Units.ext hp
      exact False.elim (hn (map_one _))
    · obtain rfl : a = -1 := Units.ext hp
      apply False.elim ∘ hn
      change proj F (upper (-1) 0) = _
      rw [upper_neg_one, proj_neg_one]

variable [Fintype F]

theorem card_translations_image (F : Type*) [Field F] [Fintype F] :
    Nat.card (U F) = Fintype.card F :=
  (Nat.card_congr (trEquiv F).symm).trans Nat.card_eq_fintype_card

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## Elementary
-/

section

/-! # Elementary matrices and generation of SL₂ -/


open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type*} [Field F] {H : Subgroup SL(2,F)} (hD : dihedral F ≤ H)

theorem det_entries (g : SL(2,F)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 :=
  (det_fin_two g.val).symm.trans g.property

theorem upper_of_zero {g : SL(2,F)} (h : g 1 0 = 0) : ∃ a : Fˣ, g = upper a (g 0 1) := by
  have he := det_entries g
  rw [h, mul_zero, sub_zero] at he
  let a : Fˣ := ⟨g 0 0, g 1 1, he, (mul_comm ..).trans he⟩
  refine ⟨a, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact h

theorem J_mem : J F ∈ dihedral F := by
  refine .inr ⟨1, ?_⟩
  apply Subtype.ext
  simp [J, form, anti]

include hD

theorem diag_mem (a : Fˣ) : upper a 0 ∈ H := hD (.inl ⟨a, rfl⟩)

private theorem full_of_translations (ht : ∀ b : F, upper 1 b ∈ H) : H = ⊤ := by
  have hu (a : Fˣ) (b : F) : upper a b ∈ H := by
    have hh := H.mul_mem (ht (b * a)) (diag_mem hD a)
    simpa [upper_mul, mul_assoc] using hh
  have hz (g : SL(2,F)) (h : g 1 0 = 0) : g ∈ H := by
    obtain ⟨a, he⟩ := upper_of_zero h
    exact he.symm ▸ hu a (g 0 1)
  apply top_unique
  intro g _
  by_cases hc : g 1 0 = 0
  · exact hz g hc
  let t := -(g 0 0) / g 1 0
  have hh : (J F * upper 1 t * g) 1 0 = 0 := by
    change ((J F).val * (upper 1 t).val * g.val) 1 0 = 0
    simp [J, form, upper, Matrix.mul_apply, Fin.sum_univ_two, t]
    field_simp
    ring
  exact (H.mul_mem_cancel_left (H.mul_mem (hD J_mem) (ht t))).mp (hz _ hh)


end TruthMines.ZetaMultiplicity.Odd

end

/-!
## ProjectiveTorus
-/

section

/-! # The order of the split projective torus in odd characteristic -/


open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type*} [Field F]

theorem inv_i {i : Fˣ} (hi : (i : F)^2 = -1) : (↑i⁻¹ : F) = -i := by
  apply mul_left_cancel₀ i.ne_zero
  rw [Units.mul_inv, mul_neg, ← sq, hi, neg_neg]

variable [Fintype F]

theorem two_ne (hq : Fintype.card F % 2 = 1) : (2 : F) ≠ 0 :=
  Ring.two_ne_zero (fun he => by rw [FiniteField.even_card_of_char_two he] at hq; omega)

theorem minus_one_ne (hq : Fintype.card F % 2 = 1) : (-1 : F) ≠ 1 :=
  fun he => two_ne hq (by linear_combination -he)

theorem card_T (hq : Fintype.card F % 2 = 1) :
    2 * Nat.card (T F) + 1 = Fintype.card F := by
  have he := proj_card_double (minus_one_ne hq) (Split.torus F) ⟨-1, upper_neg_one⟩
  rw [T, he, Split.card_torus]
  exact (Split.card_field F).symm

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## RankTwo
-/

section

/-! # The order of the special linear group in dimension two -/


open Matrix
open scoped MatrixGroups

namespace TruthMines.ZetaMultiplicity

theorem card_SL₂ (F : Type) [Field F] [Fintype F] :
    Nat.card SL(2,F) = Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Fˣ))
  rw [card_SL_mul_card_units, card_GL_field, Fin.prod_univ_two, Nat.card_units,
    Nat.card_eq_fintype_card]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ Fintype.card F from Fintype.card_pos)
  rw [hk, show (1+k)^2 - 1 = k * (k+2) by
        rw [show (1+k)^2 = k * (k+2)+1 by ring, Nat.add_sub_cancel],
      show (1+k)^2 - (1+k) = k * (1+k) by
        rw [show (1+k)^2 = k * (1+k)+(1+k) by ring, Nat.add_sub_cancel],
      Nat.add_sub_cancel_left]
  ring

end TruthMines.ZetaMultiplicity

end

/-!
## A parity identity from reflections

If the outside coset of a dihedral subgroup consists of elements in
one ambient conjugacy class, its contribution is independent of the
rotation subgroup. Comparing two rotation subgroups thus yields a
multiple of two in the integral character ring.
-/

section

open Finset
open scoped Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity

variable {G : Type*} [Group G] [Fintype G]

theorem reflection_extension {j : G} (hj : j*j = 1) (C : Subgroup G) (hn : j ∉ C)
    (hi : ∀ c ∈ C, j*c = c⁻¹*j) (hc : ∀ c ∈ C, IsConj (c*j) j) :
    ∃ D : Subgroup G, j ∈ D ∧ C ≤ D ∧ 2 * Nat.card C = Nat.card D ∧
      ∀ x : G, 2 * fixed x D = fixed x C + transporters x j := by
  let D : Subgroup G :=
    { carrier := {g | g ∈ C ∨ ∃ c ∈ C, c*j = g}
      one_mem' := Or.inl C.one_mem
      mul_mem' := by
        rintro a b (ha | ⟨a, ha, rfl⟩) (hb | ⟨b, hb, rfl⟩)
        · exact .inl (C.mul_mem ha hb)
        · exact .inr ⟨a*b, C.mul_mem ha hb, mul_assoc ..⟩
        · exact .inr ⟨a*b⁻¹, C.mul_mem ha (C.inv_mem hb), by
            rw [mul_assoc, mul_assoc, hi b hb]⟩
        · left
          rw [← mul_assoc, mul_assoc a j b, hi b hb, ← mul_assoc, mul_assoc _ j j, hj, mul_one]
          exact C.mul_mem ha (C.inv_mem hb)
      inv_mem' := by
        rintro a (ha | ⟨a, ha, rfl⟩)
        · exact .inl (C.inv_mem ha)
        · exact .inr ⟨a, ha, by
            rw [_root_.mul_inv_rev, inv_eq_of_mul_eq_one_right hj, hi _ (C.inv_mem ha), inv_inv]⟩ }
  let e : C ⊕ C ≃ D := Equiv.ofBijective
    (Sum.elim (fun a : C => (⟨a.val, Or.inl a.property⟩ : D))
      (fun a : C => (⟨a.val*j, Or.inr ⟨a.val, a.property, rfl⟩⟩ : D))) (by
    constructor
    · have h (a b : C) : a.val ≠ b.val * j :=
        fun he => hn ((C.mul_mem_cancel_left b.property).mp (he ▸ a.property))
      rintro (a | a) (b | b) he
      all_goals replace he := congrArg Subtype.val he
      all_goals
        first
        | exact congrArg Sum.inl (Subtype.ext he)
        | exact (h a b he).elim
        | exact (h b a he.symm).elim
        | exact congrArg Sum.inr (Subtype.ext (mul_right_cancel he))
    · rintro ⟨a, ha | ⟨b, hb, rfl⟩⟩
      · exact ⟨.inl ⟨a, ha⟩, rfl⟩
      · exact ⟨.inr ⟨b, hb⟩, rfl⟩)
  refine ⟨D, Or.inr ⟨1, C.one_mem, one_mul j⟩, fun _ h => Or.inl h, ?_, fun x => ?_⟩
  · rw [← Nat.card_congr e, Nat.card_sum, two_mul]
  have he := sum_transporters x D
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, ← Nat.card_congr e, Nat.card_sum] at he
  change (∑ a : C, transporters x a.val) + (∑ b : C, transporters x (b.val*j)) = _ at he
  simp only [fun b : C => transporters_conj x (hc b b.property), sum_const, card_univ,
    smul_eq_mul, ← Nat.card_eq_fintype_card, sum_transporters] at he
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := C))
  rw [mul_add, he, ← mul_assoc, mul_two]

theorem reflection_coset {j : G} (hj : j*j = 1) (C : Subgroup G) (hn : j ∉ C)
    (hi : ∀ c ∈ C, j*c = c⁻¹*j) (hc : ∀ c ∈ C, IsConj (c*j) j) :
    ∃ D : Subgroup G, ∀ x : G, 2 * fixed x D = fixed x C + transporters x j := by
  obtain ⟨D, _, _, _, h⟩ := reflection_extension hj C hn hi hc
  exact ⟨D, h⟩

end TruthMines.ZetaMultiplicity

end

/-!
## Propagating equality from one class of involutions

Suppose G is strongly real and has a single class of involutions.
Fix a nontrivial elementary abelian 2-subgroup U. Every element is
in a subgroup D with a subgroup C of index two whose outside coset
consists of involutions. The permutation characters on U, C, and D
are therefore related without reference to a character table.
-/

section

open Finset Subgroup
open scoped Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity

variable {G : Type*} [Group G] {U : Subgroup G}

structure Involutions (U : Subgroup G) : Prop where
  nontrivial : 1 < Nat.card U
  square : ∀ u ∈ U, u*u = 1
  single : ∀ {i j : G}, i ≠ 1 → i*i = 1 → j ≠ 1 → j*j = 1 → IsConj i j
  reverse : ∀ g : G, g*g ≠ 1 → ∃ j : G, j*j = 1 ∧ j*g = g⁻¹*j

namespace Involutions

variable [Fintype G] (h : Involutions U)

include h

theorem transporter {j : G} (hj : j*j = 1) (hn : j ≠ 1) (x : G) :
    Nat.card U * fixed x U =
      fixed x ⊥ + (Nat.card U - 1) * transporters x j := by
  rw [← sum_transporters, ← add_sum_erase _ _ (mem_univ (1 : U)), Subgroup.coe_one,
    transporters_one]
  congr 1
  apply Eq.trans (sum_congr rfl (g := fun _ => transporters x j) ?_)
  · rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
      Nat.card_eq_fintype_card]
  intro u hu
  exact transporters_conj x (h.single (fun he => (mem_erase.mp hu).1 (Subtype.ext he))
    (h.square _ u.property) hn hj)

private theorem dihedral {j : G} (hj : j*j = 1) (C : Subgroup G) (hn : j ∉ C)
    (hi : ∀ c ∈ C, j*c = c⁻¹*j) :
    ∃ D : Subgroup G, j ∈ D ∧ C ≤ D ∧ 2 * Nat.card C = Nat.card D ∧ ∀ x : G,
      (2*(Nat.card U-1)) * fixed x D + 1 * fixed x ⊥ =
        (Nat.card U-1) * fixed x C + Nat.card U * fixed x U := by
  have hn' : j ≠ 1 := fun e => hn (e.symm ▸ C.one_mem)
  have hc : ∀ c ∈ C, IsConj (c*j) j := by
    intro c hC
    refine h.single (fun e => hn ((eq_inv_of_mul_eq_one_right e).symm ▸ C.inv_mem hC)) ?_ hn' hj
    rw [mul_assoc, ← mul_assoc j c, hi c hC, mul_assoc, hj, mul_one, mul_inv_cancel]
  obtain ⟨D, hD, hle, hcard, he⟩ := reflection_extension hj C hn hi hc
  refine ⟨D, hD, hle, hcard, fun x => ?_⟩
  rw [mul_comm 2, mul_assoc, he, mul_add, h.transporter hj hn', one_mul]
  omega

theorem cover {g : G} (hg : g ≠ 1) :
    ∃ C D : Subgroup G, g ∈ D ∧ C ≤ D ∧ 2 * Nat.card C = Nat.card D ∧ ∀ x : G,
      (2*(Nat.card U-1)) * fixed x D + 1 * fixed x ⊥ =
        (Nat.card U-1) * fixed x C + Nat.card U * fixed x U := by
  by_cases hh : g*g = 1
  · exact ⟨⊥, h.dihedral hh ⊥ (by simpa) (by simp)⟩
  obtain ⟨j, hj, hr⟩ := h.reverse g hh
  have hn : j ∉ zpowers g := by
    intro he
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp he
    have hc : g^n * g = g * g^n := (Commute.refl g).zpow_left n
    have hx : g = g⁻¹ := mul_right_cancel (hc.symm.trans hr)
    exact hh (mul_eq_one_iff_eq_inv.mpr hx)
  have hi : ∀ c ∈ zpowers g, j*c = c⁻¹*j := by
    rintro c hc
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hc
    rw [← inv_zpow]
    exact (show SemiconjBy j g g⁻¹ from hr).zpow_right n
  obtain ⟨D, _, hD, hc, he⟩ := h.dihedral hj _ hn hi
  exact ⟨_, D, hD (mem_zpowers g), hD, hc, he⟩

end Involutions

end TruthMines.ZetaMultiplicity

end

/-!
## Transvections
-/

section

/-! # Generating SL₂ from the translations and a matrix moving infinity -/


open Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type*} [Field F] {K : Subgroup SL(2,F)}

private theorem anti_of_translations (ht : ∀ t : F, upper 1 t ∈ K)
    {g : SL(2,F)} (hg : g ∈ K) (hc : g 1 0 ≠ 0) (a : Fˣ) : anti a ∈ K := by
  let c : F := -(↑a⁻¹ : F)
  have hc' : c ≠ 0 := neg_ne_zero.mpr (a⁻¹).ne_zero
  let t := (c / g 1 0 - g 0 0 - g 1 1) / g 1 0
  let w := g * upper 1 t * g
  have hw : w ∈ K := K.mul_mem (K.mul_mem hg (ht t)) hg
  have hl : w 1 0 = c := by
    change (g.val * (upper 1 t).val * g.val) 1 0 = c
    simp [upper, Matrix.mul_apply, Fin.sum_univ_two, t]
    field_simp
    ring
  let u := -(w 0 0) / c
  let v := -(w 1 1) / c
  let z := upper 1 u * w * upper 1 v
  have h₀ : z 0 0 = 0 := by
    change ((upper 1 u).val * w.val * (upper 1 v).val) 0 0 = 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp [upper, hl, u, hc']
  have h₁ : z 1 1 = 0 := by
    change ((upper 1 u).val * w.val * (upper 1 v).val) 1 1 = 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp [upper, hl, v, hc', mul_comm c]
  have h₂ : z 1 0 = c := by
    change ((upper 1 u).val * w.val * (upper 1 v).val) 1 0 = c
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp [upper, hl]
  have h₃ : z 0 1 = a := by
    have hh := det_entries z
    rw [h₀, h₂] at hh
    simp only [c, zero_mul, mul_neg, sub_neg_eq_add, zero_add] at hh
    exact (mul_right_cancel₀ (a⁻¹).ne_zero) (hh.trans a.mul_inv.symm)
  have he : z = anti a := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃
  rw [← he]
  exact K.mul_mem (K.mul_mem (ht u) hw) (ht v)

theorem generated_by_translations (ht : ∀ t : F, upper 1 t ∈ K)
    {g : SL(2,F)} (hg : g ∈ K) (hc : g 1 0 ≠ 0) : K = ⊤ := by
  have hh := anti_of_translations ht hg hc
  refine full_of_translations ?_ ht
  rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
  · simpa [anti_mul] using K.mul_mem (hh (-a)) (hh 1)
  · exact hh a

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## Unipotent
-/

section

/-! # Conjugating a unipotent element to a translation -/


open Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F]

theorem conjugate_translation {g : SL(2,F)} (ht : g.val.trace = 2) :
    ∃ (Q : SL(2,F)) (b : F), Q * upper 1 b * Q⁻¹ = g := by
  rw [trace_fin_two] at ht
  have he := det_entries g
  by_cases hc : g 1 0 = 0
  · have ha : g 0 0 = 1 := by
      rw [hc, mul_zero] at he
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      linear_combination g 0 0 * ht - he
    have hd : g 1 1 = 1 := by linear_combination ht - ha
    refine ⟨1, g 0 1, ?_⟩
    rw [one_mul, inv_one, mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper, ha, hc, hd]
  let Q : SL(2,F) := ⟨!![g 0 0 - 1, -(g 1 0)⁻¹; g 1 0, 0], by simp [hc]⟩
  refine ⟨Q, -(g 1 0)⁻¹, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change Q.val * (upper 1 _).val = g.val * Q.val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [Q, upper, hc]
  · linear_combination -g 0 0 * ht + he
  · ring
  · linear_combination -g 1 0 * ht

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## Involutions in SL₂ in characteristic two

The conjugator that reverses a matrix can be chosen to be an upper
or lower translation unless the matrix is diagonal. In the diagonal
case one uses the nontrivial Weyl element.
-/

section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

open TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F] [CharP F 2]

private theorem involution_iff (g : SL(2,F)) : g*g = 1 ↔ g 0 0 = g 1 1 := by
  rw [mul_eq_one_iff_eq_inv]
  constructor
  · intro h
    have := congrArg (fun m : SL(2,F) => m.val 0 0) h
    simpa [SpecialLinearGroup.coe_inv, adjugate_fin_two] using this
  · intro h
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SpecialLinearGroup.coe_inv, adjugate_fin_two, CharTwo.neg_eq, h]

private theorem reverse (g : SL(2,F)) : ∃ j : SL(2,F), j*j = 1 ∧ j*g = g⁻¹*j := by
  suffices ∃ j : SL(2,F), j 0 0 = j 1 1 ∧ (j*g) 0 0 = (j*g) 1 1 by
    obtain ⟨j, hj, hjg⟩ := this
    have h := (involution_iff j).mpr hj
    refine ⟨j, h, ?_⟩
    rw [mul_eq_one_iff_eq_inv] at h
    have he := mul_eq_one_iff_eq_inv.mp ((involution_iff _).mpr hjg)
    rwa [_root_.mul_inv_rev, ← h] at he
  by_cases hc : g 1 0 = 0
  · by_cases hb : g 0 1 = 0
    · refine ⟨anti 1, rfl, ?_⟩
      simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      simp [anti, hc, hb]
    let j : SL(2,F) := ⟨!![1, 0; (g 0 0 - g 1 1) / g 0 1, 1], by simp⟩
    refine ⟨j, rfl, ?_⟩
    simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [j, div_mul_cancel₀ _ hb]
  refine ⟨upper 1 ((g 1 1 - g 0 0) / g 1 0), rfl, ?_⟩
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp [upper, div_mul_cancel₀ _ hc]

variable [Fintype F]

private theorem single {g : SL(2,F)} (hn : g ≠ 1) (hg : g*g = 1) :
    IsConj (upper 1 1) g := by
  have ht : g.val.trace = 2 := by
    rw [trace_fin_two, (involution_iff g).mp hg, CharTwo.add_self_eq_zero, CharTwo.two_eq_zero]
  obtain ⟨Q, b, he⟩ := conjugate_translation ht
  have hb : b ≠ 0 := by
    rintro rfl
    simp [upper_one] at he
    exact hn he.symm
  have hs : Function.Surjective (fun x : F => x^2) := by
    apply Finite.surjective_of_injective
    intro x y he
    exact (eq_or_eq_neg_of_sq_eq_sq x y he).elim id (fun e => e.trans (CharTwo.neg_eq _))
  obtain ⟨a, ha⟩ := hs b
  change a^2 = b at ha
  have hna : a ≠ 0 := fun h => hb (by rw [← ha, h, zero_pow (by decide : 2 ≠ 0)])
  let t : Fˣ := Units.mk0 a hna
  refine IsConj.trans (b := upper 1 b) (isConj_iff.mpr ⟨upper t 0, ?_⟩)
    (isConj_iff.mpr ⟨Q, he⟩)
  rw [upper_inv, upper_mul, upper_mul, inv_inv, mul_one, mul_inv_cancel]
  simp [t, ← sq, ha]

theorem involutions : Involutions (translations F) where
  nontrivial := by rw [card_translations]; exact Fintype.one_lt_card
  square := by
    rintro _ ⟨b, rfl⟩
    exact (involution_iff _).mpr rfl
  single := fun h₁ h₂ h₃ h₄ => (single h₁ h₂).symm.trans (single h₃ h₄)
  reverse := fun g _ => reverse g

end TruthMines.ZetaMultiplicity.Split

end

/-!
## OddOrder
-/

section

/-! # Nonzero trace implies odd order -/


open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]

private theorem central_involution {x y : SL(2,F)} (hy : y*y = 1) (hn : y ≠ 1)
    (hc : Commute x y) : x*x = 1 := by
  obtain ⟨g, hg⟩ := isConj_iff.mp (single hn hy)
  let e := (MulAut.conj g).symm
  have he : e y = upper 1 1 := by
    change (MulAut.conj g).symm y = _
    rw [MulEquiv.symm_apply_eq]
    exact hg.symm
  have hf := congrArg (fun z : SL(2,F) => z.val 0 1) (hc.map e).eq
  rw [he] at hf
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at hf
  apply e.injective
  rw [map_mul, map_one, involution_iff]
  simp [upper] at hf
  rw [add_comm _ ((e x) 1 1)] at hf
  exact add_right_cancel hf

theorem odd_order {x : SL(2,F)} (hx : x 0 0 ≠ x 1 1) : Odd (orderOf x) := by
  apply Nat.not_even_iff_odd.mp
  rintro ⟨k, hk⟩
  have hn := orderOf_pos x
  have he : x^k * x^k = 1 := by rw [← pow_add, ← hk, pow_orderOf_eq_one]
  have hu : x^k ≠ 1 := fun h => by have := orderOf_le_of_pow_eq_one (by omega : 0 < k) h; omega
  exact hx ((involution_iff x).mp (central_involution he hu (Commute.self_pow ..)))

end TruthMines.ZetaMultiplicity.Split

end
