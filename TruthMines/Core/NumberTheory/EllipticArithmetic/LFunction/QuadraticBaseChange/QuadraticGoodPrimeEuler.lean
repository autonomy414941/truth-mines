module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.QuadraticBaseChange.QuadraticGlobalEulerProduct
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.QuadraticBaseChange.QuadraticResidueEulerCases

/-! # Exact genuine good Euler factors of a quadratic number-field base change -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction

open TruthMines.Core.NumberTheory.Arith
open NumberField Ideal IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open WeierstrassCurve Polynomial
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
open TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwist
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

/-- The actual product of good local Hasse-Weil factors over a quadratic
finite place agrees with the base and twist factors. Only primes dividing
twice the radicand or the original integral discriminant are excluded. -/
theorem quadratic_goodLocalEuler_product
    (d : Module.finrank K L = 2) (g : L ≃ₐ[K] L)
    (A₀ B₀ e₀ : 𝓞 K) (s₀ : 𝓞 L)
    (hs : s₀^2 = algebraMap (𝓞 K) (𝓞 L) e₀)
    (hsg : g • s₀ = -s₀)
    (v : HeightOneSpectrum (𝓞 K))
    (h2 : (2 : 𝓞 K) ∉ v.asIdeal) (he : e₀ ∉ v.asIdeal)
    (hΔ : (shortWeierstrassCurve A₀ B₀).Δ ∉ v.asIdeal)
    (z : ℂ) :
    localFiberEulerProduct (L := L) ((shortWeierstrassCurve A₀ B₀).baseChange K) v z =
      numberFieldEulerFactor ((shortWeierstrassCurve A₀ B₀).baseChange K) z v *
      numberFieldEulerFactor ((shortWeierstrassCurve (e₀^2*A₀) (e₀^3*B₀)).baseChange K) z v := by
  let I := shortWeierstrassCurve A₀ B₀
  let J := shortWeierstrassCurve (e₀^2*A₀) (e₀^3*B₀)
  let W := I.baseChange K
  let T := J.baseChange K
  let p := v.asIdeal
  letI : p.IsMaximal := Ideal.IsPrime.isMaximal inferInstance v.ne_bot
  let k := (𝓞 K) ⧸ p
  letI : Field k := Ideal.Quotient.field p
  letI : Fintype k := Fintype.ofFinite k
  let A : k := Ideal.Quotient.mk p A₀
  let B : k := Ideal.Quotient.mk p B₀
  let e : k := Ideal.Quotient.mk p e₀
  let U := shortWeierstrassCurve A B
  let Ut := shortWeierstrassCurve (e^2*A) (e^3*B)
  have he' : e ≠ 0 := fun h => he (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hdI : Ideal.Quotient.mk p I.Δ ≠ 0 := fun h => hΔ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hredI : I.map (Ideal.Quotient.mk p) = U := shortWeierstrassCurve_map_ringHom _ _ _
  have hredJ : J.map (Ideal.Quotient.mk p) = Ut := by
    rw [shortWeierstrassCurve_map_ringHom]
    simp [Ut,e,A,B]
  have hdU : U.Δ ≠ 0 := by
    rw [← hredI,WeierstrassCurve.map_Δ]
    exact hdI
  letI : U.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hdU⟩
  have hdJ : Ideal.Quotient.mk p J.Δ ≠ 0 := by
    change Ideal.Quotient.mk p (shortWeierstrassCurve (e₀^2*A₀) (e₀^3*B₀)).Δ ≠ 0
    rw [shortWeierstrassCurve_twist_delta,map_mul,map_pow]
    exact mul_ne_zero (pow_ne_zero _ he') hdI
  have hchar : ringChar k ≠ 2 := by
    intro h
    apply h2
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_ofNat]
    exact (ringChar.spec k 2).mpr (by rw [h])
  let x : ℂ := (v.asIdeal.absNorm:ℂ)^(-z)
  have hfW : numberFieldEulerFactor W z v =
      (Polynomial.eval x ((goodFiniteFieldEuler U).map (Int.castRingHom ℂ)))⁻¹ := by
    unfold numberFieldEulerFactor
    rw [numberField_localPolynomial_of_good_integral I v hdI,hredI]
  have hfT : numberFieldEulerFactor T z v =
      (Polynomial.eval x ((goodFiniteFieldEuler Ut).map (Int.castRingHom ℂ)))⁻¹ := by
    unfold numberFieldEulerFactor
    rw [numberField_localPolynomial_of_good_integral J v hdJ,hredJ]
  have hfactor (w : FinPlace.Above (algebraMap K L) v) :
      numberFieldEulerFactor (W.baseChange L) z w.val =
        if IsSquare e then numberFieldEulerFactor W z v
        else numberFieldEulerFactor W z v * numberFieldEulerFactor T z v := by
    let q := w.val.asIdeal
    let Q := finitePlaceAboveEquivPrimesOver v w
    letI : q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance w.val.ne_bot
    letI : q.LiesOver p := Q.property.2
    let l := (𝓞 L) ⧸ q
    letI : Field l := Ideal.Quotient.field q
    have hcases := quadratic_prime_split_or_inert d g s₀ e₀ hs hsg p v.ne_bot h2 he Q
    let IL := I.map (algebraMap (𝓞 K) (𝓞 L))
    have hWL : W.baseChange L = IL.baseChange L := by
      ext <;> simp [W,IL,WeierstrassCurve.baseChange,WeierstrassCurve.map,← IsScalarTower.algebraMap_apply]
    have hredL : IL.map (Ideal.Quotient.mk q) = U.baseChange l := by
      rw [← hredI]
      ext <;> simp only [IL,WeierstrassCurve.baseChange,WeierstrassCurve.map] <;>
        rw [Ideal.Quotient.algebraMap_mk_of_liesOver q p]
    have hdL : Ideal.Quotient.mk q IL.Δ ≠ 0 := by
      rw [map_Δ,← Ideal.Quotient.algebraMap_mk_of_liesOver q p]
      exact (map_ne_zero (algebraMap k l)).mpr hdI
    let P := goodFiniteFieldEuler (U.baseChange l)
    have hlocal : numberFieldEulerFactor (W.baseChange L) z w.val =
        (Polynomial.eval ((w.val.asIdeal.absNorm:ℂ)^(-z)) (P.map (Int.castRingHom ℂ)))⁻¹ := by
      unfold numberFieldEulerFactor
      rw [hWL,numberField_localPolynomial_of_good_integral IL w.val hdL,hredL]
    have hnorm := Ideal.absNorm_pow_inertiaDeg p q
    have hfdeg := Ideal.inertiaDeg_eq_of_isMaximal p q
    rcases hcases with ⟨hsq,_,_,hf⟩ | ⟨hsq,_,_,hf⟩
    · have hdeg : Module.finrank k l = 1 := hfdeg.symm.trans hf
      have hP : P = goodFiniteFieldEuler U := goodFiniteFieldEuler_baseChange_degree_one hdeg U
      rw [if_pos hsq,hlocal,hP,hfW]
      have hf' : q.inertiaDeg (𝓞 K) = 1 := hf
      rw [hf',pow_one] at hnorm
      change p.absNorm = w.val.asIdeal.absNorm at hnorm
      rw [← hnorm]
    · have hdeg : Module.finrank k l = 2 := hfdeg.symm.trans hf
      letI : IsGalois k l := inferInstance
      let sr : l := Ideal.Quotient.mk q s₀
      have hroot : sr^2 = algebraMap k l e := by
        change (Ideal.Quotient.mk q s₀)^2 = algebraMap k l (Ideal.Quotient.mk p e₀)
        rw [Ideal.Quotient.algebraMap_mk_of_liesOver q p,← map_pow,hs]
      have hP : P.comp (X^2) = goodFiniteFieldEuler U * goodFiniteFieldEuler Ut :=
        goodFiniteFieldEuler_quadratic_of_root hchar hdeg A B e he' hsq sr hroot
      have hp := congrArg (fun R : ℤ[X] => Polynomial.eval x (R.map (Int.castRingHom ℂ))) hP
      simp only [Polynomial.map_comp,Polynomial.map_pow,Polynomial.map_X,Polynomial.eval_comp,
        Polynomial.eval_pow,Polynomial.eval_X,map_mul,Polynomial.eval_mul] at hp
      rw [if_neg hsq,hlocal,hfW,hfT]
      have hf' : q.inertiaDeg (𝓞 K) = 2 := hf
      rw [hf'] at hnorm
      change p.absNorm ^ 2 = w.val.asIdeal.absNorm at hnorm
      rw [← hnorm,Nat.cast_pow,← Complex.natCast_cpow_natCast_mul,Complex.cpow_nat_mul,hp]
      simp [mul_inv_rev,mul_comm]
  let Q₀ : p.primesOver (𝓞 L) := Classical.choice inferInstance
  have hcases := quadratic_prime_split_or_inert d g s₀ e₀ hs hsg p v.ne_bot h2 he Q₀
  have hcard : Fintype.card (FinPlace.Above (algebraMap K L) v) = if IsSquare e then 2 else 1 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_congr (finitePlaceAboveEquivPrimesOver (L := L) v),Nat.card_coe_set_eq]
    rcases hcases with ⟨h,N,_,_⟩ | ⟨h,N,_,_⟩
    · rw [if_pos h,N]
    · rw [if_neg h,N]
  change localFiberEulerProduct (L := L) W v z = _
  unfold localFiberEulerProduct
  simp_rw [hfactor]
  rw [Finset.prod_const,Finset.card_univ,hcard]
  by_cases hsq : IsSquare e
  · rw [if_pos hsq,if_pos hsq,pow_two]
    have ht : goodFiniteFieldEuler Ut = goodFiniteFieldEuler U :=
      goodFiniteFieldEuler_square_twist A B e he' hsq
    rw [hfW,hfT,ht]
  · simp [hsq]
    rfl

end TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
