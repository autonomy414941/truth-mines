module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer
import all TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.Geometric
import Mathlib.RingTheory.Norm.Basic

/-!
# Finite geometric torsion

Over an algebraically closed field of characteristic zero, the points of an
elliptic Weierstrass curve killed by a positive integer form a finite set.

A point with nonconstant abscissa over an extension field is the image of the
generic point under an embedding of the function field. The shifts of the
Laurent point of `Kummer/GeometricTrace.lean` by the `n`-torsion points all
have the same `n`-th multiple, so their abscissae are roots of the norm of one
fixed element of the coordinate ring. There are finitely many such roots.

The geometric `n`-torsion module of an elliptic curve over a Core number field
is therefore finite.

Reference: Silverman, *The Arithmetic of Elliptic Curves*, III.6.4(b); only
the finiteness of `E[n]` is proved here.
-/

section
open Polynomial WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine LaurentSeries

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

noncomputable section

variable {F : Type*} [Field F]

/-- If the base change of one polynomial is a multiple of the base change of a
nonzero polynomial by a constant, that constant comes from the base field. -/
private theorem exists_eq_algebraMap_of_map_eq {L : Type*} [Field L] [Algebra F L]
    {p q : F[X]} {z : L} (hq : q ≠ 0)
    (h : p.map (algebraMap F L) = C z * q.map (algebraMap F L)) :
    ∃ c : F, z = algebraMap F L c := by
  obtain ⟨k, hk⟩ : ∃ k, q.coeff k ≠ 0 := by
    by_contra! hz
    exact hq (Polynomial.ext fun k => by rw [hz k, coeff_zero])
  have e := congrArg (fun f => f.coeff k) h
  simp only [coeff_map, coeff_C_mul] at e
  refine ⟨p.coeff k / q.coeff k, ?_⟩
  rw [map_div₀, e, mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).mpr hk)]

/-- A point of the curve over an extension field with transcendental abscissa is
the image of the generic point: evaluation at it extends from the coordinate
ring to an embedding of the function field. -/
private theorem exists_functionField_lift {K : Type*} [Field K] [Algebra F K]
    (W : WeierstrassCurve.Affine F) {a b : K} (h : (W⁄K).Equation a b)
    (ha : Transcendental F a) :
    ∃ ψ : W.FunctionField →ₐ[F] K, ∀ p : F[X][X],
      ψ (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W p)) =
        p.eval₂ ((aeval a : F[X] →ₐ[F] K) : F[X] →+* K) b := by
  rw [equation_iff] at h
  change b ^ 2 + algebraMap F K W.a₁ * a * b + algebraMap F K W.a₃ * b =
    a ^ 3 + algebraMap F K W.a₂ * a ^ 2 + algebraMap F K W.a₄ * a + algebraMap F K W.a₆ at h
  let φ := AdjoinRoot.liftAlgHom W.polynomial (aeval a) b (by
    simp only [WeierstrassCurve.Affine.polynomial, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow,
      eval₂_X, eval₂_C, RingHom.coe_coe, map_add, map_mul, map_pow, aeval_X, aeval_C]
    linear_combination h)
  have hφ : Function.Injective φ := by
    have : Module.Finite F[X] W.CoordinateRing := .of_basis (CoordinateRing.basis W)
    refine (injective_iff_map_eq_zero φ).mpr fun r hr => ?_
    by_contra hr0
    obtain ⟨c, hc0, d, hd⟩ := (Algebra.IsIntegral.isIntegral (R := F[X]) r).isAlgebraic
      |>.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hr0)
    refine ha ⟨c, hc0, ?_⟩
    have hφc : φ (algebraMap F[X] W.CoordinateRing c) = 0 := by rw [hd, map_mul, hr, zero_mul]
    rwa [AdjoinRoot.algebraMap_eq, AdjoinRoot.liftAlgHom_of] at hφc
  refine ⟨IsFractionRing.liftAlgHom (K := W.FunctionField) hφ, fun p => ?_⟩
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl

variable [IsAlgClosed F] [DecidableEq F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]

/-- Let a point over an extension field have nonconstant abscissa, and let one
of its positive multiples also have nonconstant abscissa. Then the points of
the curve over the base field killed by that multiple form a finite set. -/
private theorem finite_torsion_of_multiple {L : Type*} [Field L] [Algebra F L] [DecidableEq L]
    (n : ℕ) {a₀ b₀ a₁ b₁ : L} (h₀ : (W⁄L).Nonsingular a₀ b₀) (h₁ : (W⁄L).Nonsingular a₁ b₁)
    (hn₁ : n • Point.some a₀ b₀ h₀ = Point.some a₁ b₁ h₁)
    (hnon₀ : ∀ c : F, a₀ ≠ algebraMap F L c) (hnon₁ : ∀ c : F, a₁ ≠ algebraMap F L c) :
    {P : W.Point | n • P = 0}.Finite := by
  classical
  let bc : W.Point →+ (W⁄L).Point := Point.baseChange (W' := W) F L
  have hbc (c d : F) (hcd : W.Nonsingular c d) :
      (W⁄L).Nonsingular (algebraMap F L c) (algebraMap F L d) :=
    (W.map_nonsingular (algebraMap F L).injective c d).mpr hcd
  have hbc_some (c d : F) (hcd : W.Nonsingular c d) :
      bc (Point.some c d hcd) = Point.some _ _ (hbc c d hcd) := rfl
  -- The given point is not a base change.
  have hG (s : W.Point) : bc s ≠ Point.some a₀ b₀ h₀ := by
    rcases s with _ | ⟨c, d, hcd⟩
    · exact fun e => Point.some_ne_zero h₀ e.symm
    · intro e
      rw [hbc_some, Point.some.injEq] at e
      exact hnon₀ c e.1.symm
  -- Its shifts by base-changed points are affine with nonconstant abscissae.
  have hshift (t : W.Point) : ∃ (a b : L) (hab : (W⁄L).Nonsingular a b),
      Point.some a₀ b₀ h₀ + bc t = Point.some a b hab ∧ ∀ c : F, a ≠ algebraMap F L c := by
    rcases hQ : Point.some a₀ b₀ h₀ + bc t with _ | ⟨a, b, hab⟩
    · refine (hG (-t) ?_).elim
      rw [map_neg, neg_eq_iff_add_eq_zero, add_comm]
      exact hQ
    · refine ⟨a, b, hab, rfl, fun c hc => ?_⟩
      obtain ⟨d, hd⟩ := point_of_given_x W c
      have hx : (bc (Point.some c d hd)).xRep = (Point.some a b hab).xRep := by
        rw [hbc_some, Point.xRep_some, Point.xRep_some, hc]
      rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hx with e | e
      · refine hG (Point.some c d hd - t) ?_
        rw [map_sub, e, ← hQ, add_sub_cancel_right]
      · refine hG (-Point.some c d hd - t) ?_
        rw [map_sub, map_neg, e, neg_neg, ← hQ, add_sub_cancel_right]
  choose a b hab hPt hnc using hshift
  choose ψ hψ using fun t =>
    exists_functionField_lift W (hab t).1 (transcendental_of_nonscalar (hnc t))
  have hX (t : W.Point) :
      ψ t (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X))) = a t := by
    rw [hψ, eval₂_C, RingHom.coe_coe, aeval_X]
  have hY (t : W.Point) :
      ψ t (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W X)) = b t := by
    rw [hψ, eval₂_X]
  -- The generic point.
  have hΓ : (W⁄W.FunctionField).Nonsingular
      (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)))
      (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W X)) := by
    rw [← W.baseChange_nonsingular (ψ 0).injective, hX, hY]
    exact hab 0
  have hmap (t : W.Point) :
      Point.map (ψ t) (Point.some _ _ hΓ) = Point.some a₀ b₀ h₀ + bc t := by
    rw [hPt, Point.map_some, Point.some.injEq]
    exact ⟨hX t, hY t⟩
  have hmul (t : W.Point) (ht : n • t = 0) :
      Point.map (ψ t) (n • Point.some _ _ hΓ) = Point.some a₁ b₁ h₁ := by
    rw [map_nsmul, hmap, nsmul_add, ← map_nsmul bc, ht, map_zero, add_zero, hn₁]
  obtain ⟨u, v, hu, hΓn⟩ : ∃ (u v : W.FunctionField) (hu : (W⁄W.FunctionField).Nonsingular u v),
      n • Point.some _ _ hΓ = Point.some u v hu := by
    rcases e : n • Point.some _ _ hΓ with _ | ⟨u, v, hu⟩
    · have h0 := hmul 0 (nsmul_zero n)
      rw [e] at h0
      exact absurd h0.symm (Point.some_ne_zero h₁)
    · exact ⟨u, v, hu, rfl⟩
  have hu_val (t : W.Point) (ht : n • t = 0) : ψ t u = a₁ := by
    have e := hmul t ht
    rw [hΓn, Point.map_some, Point.some.injEq] at e
    exact e.1
  -- The abscissa of the `n`-th multiple of the generic point as a fraction.
  obtain ⟨r, s, hs, hrs⟩ := IsFractionRing.div_surjective (A := W.CoordinateRing) u
  obtain ⟨r₀, r₁, rfl⟩ := CoordinateRing.exists_smul_basis_eq r
  obtain ⟨s₀, s₁, rfl⟩ := CoordinateRing.exists_smul_basis_eq s
  have hψb (t : W.Point) (p q : F[X]) :
      ψ t (algebraMap W.CoordinateRing W.FunctionField (p • 1 + q • CoordinateRing.mk W X)) =
        aeval (a t) p + aeval (a t) q * b t := by
    rw [CoordinateRing.smul, CoordinateRing.smul, mul_one, ← map_mul (CoordinateRing.mk W),
      ← map_add (CoordinateRing.mk W), hψ]
    simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, RingHom.coe_coe]
  have hden (t : W.Point) : aeval (a t) s₀ + aeval (a t) s₁ * b t ≠ 0 := by
    rw [← hψb]
    exact (_root_.map_ne_zero (ψ t)).mpr ((map_ne_zero_iff _
      (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr (nonZeroDivisors.ne_zero hs))
  have hroot (t : W.Point) (ht : n • t = 0) :
      (r₀.map (algebraMap F L) - C a₁ * s₀.map (algebraMap F L)).eval (a t) +
        (r₁.map (algebraMap F L) - C a₁ * s₁.map (algebraMap F L)).eval (a t) * b t = 0 := by
    have e := hu_val t ht
    rw [← hrs, map_div₀, hψb, hψb, div_eq_iff (hden t)] at e
    simp only [eval_sub, eval_mul, eval_C, eval_map_algebraMap]
    linear_combination e
  generalize hα : r₀.map (algebraMap F L) - C a₁ * s₀.map (algebraMap F L) = α at hroot
  generalize hβ : r₁.map (algebraMap F L) - C a₁ * s₁.map (algebraMap F L) = β at hroot
  -- The norm of `α + β Y` vanishes at the abscissae of all shifts by torsion points.
  have hαβ : α • (1 : (W⁄L).CoordinateRing) + β • CoordinateRing.mk (W⁄L) X ≠ 0 := by
    intro e
    obtain ⟨h0, h1⟩ := CoordinateRing.smul_basis_eq_zero e
    have hs0 : s₀ ≠ 0 ∨ s₁ ≠ 0 := by
      by_contra! hz
      apply nonZeroDivisors.ne_zero hs
      rw [hz.1, hz.2, zero_smul, zero_smul, add_zero]
    rcases hs0 with hs0 | hs0
    · obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_map_eq hs0 (sub_eq_zero.mp (hα.trans h0))
      exact hnon₁ c hc
    · obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_map_eq hs0 (sub_eq_zero.mp (hβ.trans h1))
      exact hnon₁ c hc
  let N := Algebra.norm L[X] (α • (1 : (W⁄L).CoordinateRing) + β • CoordinateRing.mk (W⁄L) X)
  have hN : N ≠ 0 := (Algebra.norm_ne_zero_iff_of_basis (CoordinateRing.basis (W⁄L))).mpr hαβ
  have hNroot (t : W.Point) (ht : n • t = 0) : N.IsRoot (a t) := by
    have he := (hab t).1
    rw [equation_iff] at he
    have hr := hroot t ht
    simp only [N, IsRoot.def, CoordinateRing.norm_smul_basis, eval_sub, eval_mul, eval_add,
      eval_pow, eval_C, eval_X]
    linear_combination (α.eval (a t) - β.eval (a t) * b t -
      β.eval (a t) * ((W⁄L).a₁ * a t + (W⁄L).a₃)) * hr + β.eval (a t) ^ 2 * he
  -- Finitely many roots give finitely many shifts.
  have hfin : (Point.xRep (W' := W⁄L) ⁻¹' ((fun z => ![z, 1]) '' {z | N.IsRoot z})).Finite :=
    ((finite_setOfPred_isRoot hN).image _).preimage' fun r _ => finite_xRep_fiber (W⁄L) r
  refine (hfin.preimage (f := fun t => Point.some a₀ b₀ h₀ + bc t) ?_).subset ?_
  · intro t _ t' _ e
    exact Point.map_injective _ (add_left_cancel e)
  · intro t ht
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨a t, hNroot t ht, by rw [hPt, Point.xRep_some]⟩

@[expose] public section

/-- Over an algebraically closed field of characteristic zero, the points of an
elliptic Weierstrass curve killed by a positive integer form a finite set. -/
theorem finite_torsion_algebraicallyClosed [CharZero F] {n : ℕ} (hn : n ≠ 0) :
    {P : W.Point | n • P = 0}.Finite := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  obtain ⟨x, y, h, htrace, -, -, hnon⟩ := exists_laurent_multiplication_trace W
  exact finite_torsion_of_multiple (L := F⸨X⸩) W (m + 1) (h 0) (h m) (htrace m).symm
    (hnon 0) (hnon m)

end

end
end TruthMines.Core.NumberTheory.EllipticArithmetic
end

section
namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open TruthMines.Core.NumberTheory.Transcendence
open scoped WeierstrassCurve.Affine

@[expose] public section

variable {K : IntermediateField ℚ ℂ} [NumberField K]

attribute [local instance] qbAlg

/-- The geometric `n`-torsion module of an elliptic curve over a Core number
field is finite for every positive integer `n`. -/
theorem finite_wTorsion (W : WeierstrassCurve K) [W.IsElliptic] {n : ℕ} (hn : n ≠ 0) :
    Finite (WTorsion W n) := by
  let : (W.toAffine⁄qbar).IsElliptic := inferInstanceAs (W.map (algebraMap K qbar)).IsElliptic
  exact (finite_torsion_algebraicallyClosed (W.toAffine⁄qbar) hn).to_subtype

end

end TruthMines.Core.NumberTheory.EllipticArithmetic
end
