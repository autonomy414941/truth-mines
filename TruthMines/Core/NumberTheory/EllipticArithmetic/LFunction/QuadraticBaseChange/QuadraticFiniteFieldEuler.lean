module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwistPoints
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.LangTheorem
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.QuadraticCharPointCount

/-!
# Quadratic finite-field point counts and actual good Euler-polynomial factorization

The point-count identity over a quadratic extension follows from Lang's
trace surjectivity and the actual anti-invariant twist subgroup. Over the
base field, complementary quadratic characters give the two point-count
sum. No Frobenius recurrence is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction

open WeierstrassCurve WeierstrassCurve.Affine Finset
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwist
open scoped Classical WeierstrassCurve.Affine

section QuadraticPointCount

variable {k L : Type} [Field k] [Finite k] [Field L] [Finite L] [Algebra k L]
  [FiniteDimensional k L] [IsGalois k L]

theorem trace_anti_iff (d : Module.finrank k L = 2)
    (g : L ≃ₐ[k] L) (hg : g ≠ 1) (W : WeierstrassCurve k)
    (P : (W.baseChange L).toAffine.Point) :
    finiteFieldPointTrace k L W.toAffine P = 0 ↔ pointAut W g P = -P := by
  classical
  have hcard : Nat.card (L ≃ₐ[k] L) = 2 :=
    (IsGalois.card_aut_eq_finrank k L).trans d
  obtain ⟨u, _, hu⟩ := (Nat.card_eq_two_iff' (1 : L ≃ₐ[k] L)).mp hcard
  have huniv : (Finset.univ : Finset (L ≃ₐ[k] L)) = {1, g} := by
    ext τ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases hτ : τ = 1
    · exact Or.inl hτ
    · exact Or.inr ((hu τ hτ).trans (hu g hg).symm)
  have hsum := baseChange_finiteFieldPointTrace k L W.toAffine P
  rw [huniv, Finset.sum_pair (Ne.symm hg)] at hsum
  have hsum' : Point.baseChange (W' := W.toAffine) k L
      (finiteFieldPointTrace k L W.toAffine P) = P + pointAut W g P := by
    have h₁ : Point.map (W' := W.toAffine) (1 : L ≃ₐ[k] L).toAlgHom P = P := by
      cases P <;> rfl
    simpa only [h₁,pointAut] using hsum
  constructor
  · intro h
    rw [h, map_zero] at hsum'
    exact eq_neg_of_add_eq_zero_right hsum'.symm
  · intro h
    apply (Point.map_injective (Algebra.ofId k L))
    rw [map_zero, hsum', h, add_neg_cancel]

/-- The trace kernel over the actual quadratic finite-field extension is
additively equivalent to the group of rational points of its actual twist. -/
def shortTwistTraceKernelEquiv
    (d : Module.finrank k L = 2) (g : L ≃ₐ[k] L) (hg : g ≠ 1)
    (A B e : k) [(shortWeierstrassCurve A B).IsElliptic]
    (he : e ≠ 0) (s : L) (hs0 : s ≠ 0) (hsg : g s = -s)
    (hs : s ^ 2 = algebraMap k L e) :
    (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine.Point ≃+
      (finiteFieldPointTrace k L (shortWeierstrassCurve A B).toAffine).ker := by
  classical
  let W := shortWeierstrassCurve A B
  let T := shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)
  let E := short_twist_transport A B e s hs0 hs
  let f := E.symm.toAddMonoidHom.comp (baseChangePointHom L T)
  let f' : T.toAffine.Point →+ (finiteFieldPointTrace k L W.toAffine).ker :=
    f.codRestrict _ fun Q => (trace_anti_iff d g hg W (f Q)).mpr
      (original_image_of_twist_is_anti A B e s hs0 hs g hsg Q)
  apply AddEquiv.ofBijective f'
  constructor
  · intro x y h
    exact baseChangePointHom_injective L T
      (E.symm.injective (congrArg Subtype.val h))
  · intro P
    have hP : pointAut W g P.1 = -P.1 :=
      (trace_anti_iff d g hg W P.1).mp P.2
    obtain ⟨Q, hQ⟩ := anti_fixed_short_twist_point_descent d g hg A B e he s hs0 hsg hs P.1 hP
    refine ⟨Q, Subtype.ext ?_⟩
    change E.symm (baseChangePointHom L T Q) = P.1
    exact E.symm_apply_eq.mpr hQ

/-- Lang's trace and the actual quadratic twist identify the orders of the
finite point groups multiplicatively. -/
theorem card_shortCurve_quadratic_extension
    (d : Module.finrank k L = 2) (g : L ≃ₐ[k] L) (hg : g ≠ 1)
    (A B e : k) [(shortWeierstrassCurve A B).IsElliptic]
    (he : e ≠ 0) (s : L) (hs0 : s ≠ 0) (hsg : g s = -s)
    (hs : s ^ 2 = algebraMap k L e) :
    Nat.card ((shortWeierstrassCurve A B).baseChange L).toAffine.Point =
      Nat.card (shortWeierstrassCurve A B).toAffine.Point *
        Nat.card (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine.Point := by
  classical
  let W := shortWeierstrassCurve A B
  let tr := finiteFieldPointTrace k L W.toAffine
  have ht := AddSubgroup.card_mul_index tr.ker
  have hsurj : Function.Surjective tr := finiteFieldPointTrace_surjective k L W.toAffine
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj, AddSubgroup.card_top] at ht
  have hker := Nat.card_congr (shortTwistTraceKernelEquiv d g hg A B e he s hs0 hsg hs).toEquiv
  have hbase : Nat.card (W.toAffine ⁄ k).Point = Nat.card W.toAffine.Point :=
    Nat.card_congr (affineCurveEqPointEquiv (by ext <;>
      simp [WeierstrassCurve.Affine.baseChange] :
        W.toAffine ⁄ k = W.toAffine)).toEquiv
  rw [← hker, hbase, mul_comm] at ht
  exact ht.symm

end QuadraticPointCount

section ComplementaryCounts

variable {k : Type} [Field k] [Fintype k]

private theorem card_shortCurve_eq_quadraticChar
    (hchar : ringChar k ≠ 2) (A B : k) [(shortWeierstrassCurve A B).IsElliptic] :
    (Nat.card (shortWeierstrassCurve A B).toAffine.Point : ℤ) =
      1 + ∑ x : k, (quadraticChar k (x ^ 3 + A * x + B) + 1) := by
  classical
  have h := trace_frobenius_eq_neg_sum_quadraticChar hchar (shortWeierstrassCurve A B) rfl rfl
  have h' : (Fintype.card k : ℤ) + 1 -
      (Nat.card (shortWeierstrassCurve A B).toAffine.Point : ℤ) =
      -∑ x : k, quadraticChar k (x ^ 3 + A * x + B) := by
    simpa only [shortWeierstrassCurve,zero_mul,add_zero] using h
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,mul_one]
  linarith only [h']

/-- The complementary point counts of a good short equation and its
nonsquare quadratic twist over a finite field of odd characteristic. -/
theorem card_shortCurve_add_twist (hchar : ringChar k ≠ 2)
    (A B e : k) [(shortWeierstrassCurve A B).IsElliptic]
    (he : ¬ IsSquare e) [(shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).IsElliptic] :
    (Nat.card (shortWeierstrassCurve A B).toAffine.Point : ℤ) +
      (Nat.card (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine.Point : ℤ) =
        2 * ((Nat.card k : ℤ) + 1) := by
  classical
  have he0 : e ≠ 0 := fun h => he (h ▸ IsSquare.zero)
  have hneg := quadraticChar_neg_one_iff_not_isSquare.mpr he
  have hsum : (∑ x : k, (quadraticChar k
        (x ^ 3 + (e ^ 2 * A) * x + e ^ 3 * B) + 1)) =
      ∑ x : k, (-quadraticChar k (x ^ 3 + A * x + B) + 1) := by
    calc
      _ = ∑ x : k, (quadraticChar k
          ((e*x)^3 + (e ^ 2 * A) * (e*x) + e ^ 3 * B) + 1) :=
        (Equiv.sum_comp (Equiv.mulLeft₀ e he0) (fun z : k =>
          quadraticChar k (z^3 + (e^2*A)*z + e^3*B) + 1)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [show (e*x)^3 + e^2*A*(e*x) + e^3*B =
          e^3 * (x^3 + A*x + B) by ring, map_mul, map_pow, hneg]
        ring
  rw [card_shortCurve_eq_quadraticChar hchar A B,
    card_shortCurve_eq_quadraticChar hchar (e^2*A) (e^3*B), hsum]
  rw [show Nat.card k = Fintype.card k from Nat.card_eq_fintype_card]
  let χ := fun x : k => quadraticChar k (x^3+A*x+B)
  change (1 + (∑ x : k, (χ x + 1))) + (1 + (∑ x : k, (-χ x + 1))) =
    2 * ((Fintype.card k : ℤ) + 1)
  have hs : (∑ x : k, (χ x + 1)) + (∑ x : k, (-χ x + 1)) =
      2 * (Fintype.card k : ℤ) := by
    rw [← Finset.sum_add_distrib]
    have h : (∑ x : k, (χ x + 1 + (-χ x + 1))) = ∑ _ : k, (2 : ℤ) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [h]
    simp [mul_comm]
  linarith

end ComplementaryCounts

section GoodEuler

open Polynomial

/-- The degree-two polynomial of the finite-field point count. For an
elliptic equation this is its genuine good-reduction Euler polynomial;
no smooth good-reduction interpretation is asserted for a singular equation. -/
def goodFiniteFieldEuler {k : Type} [Field k] [Finite k]
    (W : WeierstrassCurve k) : ℤ[X] :=
  1 - C ((Nat.card k : ℤ) + 1 - Nat.card W.toAffine.Point) * X +
    C (Nat.card k : ℤ) * X ^ 2

/-- The actual quadratic good Euler-polynomial factorization, with the
power substitution accounting for the degree-two residue extension. -/
theorem goodFiniteFieldEuler_quadratic
    {k L : Type} [Field k] [Fintype k] [Field L] [Finite L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
    (hchar : ringChar k ≠ 2)
    (d : Module.finrank k L = 2) (g : L ≃ₐ[k] L) (hg : g ≠ 1)
    (A B e : k) [(shortWeierstrassCurve A B).IsElliptic]
    (he : e ≠ 0) (heNS : ¬ IsSquare e)
    [(shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).IsElliptic]
    (s : L) (hs0 : s ≠ 0) (hsg : g s = -s) (hs : s ^ 2 = algebraMap k L e) :
    (goodFiniteFieldEuler ((shortWeierstrassCurve A B).baseChange L)).comp (X ^ 2) =
      goodFiniteFieldEuler (shortWeierstrassCurve A B) *
      goodFiniteFieldEuler (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) := by
  classical
  have hcard : Nat.card L = Nat.card k ^ 2 := by
    calc
      _ = Nat.card (Fin (Module.finrank k L) → k) :=
        Nat.card_congr (Module.finBasis k L).equivFun.toEquiv
      _ = _ := by simp [d]
  have hmul := card_shortCurve_quadratic_extension d g hg A B e he s hs0 hsg hs
  have hsum := card_shortCurve_add_twist hchar A B e heNS
  let q : ℤ := Nat.card k
  let n : ℤ := Nat.card (shortWeierstrassCurve A B).toAffine.Point
  let nt : ℤ := Nat.card (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine.Point
  let a := q + 1 - n
  have hr₁ : q + 1 - nt = -a := by dsimp [q,n,nt,a]; linarith
  have hr₂ : q^2 + 1 - n*nt = a^2 - 2*q := by
    dsimp only [a]
    have hh : n + nt = 2*(q+1) := hsum
    rw [show nt = 2*(q+1)-n by linarith]
    ring
  unfold goodFiniteFieldEuler
  rw [hcard,hmul,Nat.cast_pow,Nat.cast_mul]
  change (1 - C (q^2+1-n*nt) * X + C (q^2) * X^2).comp (X^2) =
    (1-C a*X+C q*X^2)*(1-C (q+1-nt)*X+C q*X^2)
  rw [hr₁,hr₂]
  simp only [Polynomial.add_comp,Polynomial.sub_comp,Polynomial.mul_comp,
    Polynomial.pow_comp,Polynomial.one_comp,Polynomial.ofNat_comp,Polynomial.C_comp,Polynomial.X_comp,map_sub,
    map_add,map_pow,map_mul,map_neg,map_ofNat]
  ring

end GoodEuler

end TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
