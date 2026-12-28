module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.QuadraticBaseChange.QuadraticGlobalEulerProduct
public import Mathlib.FieldTheory.Finite.GaloisField

/-! # Good elliptic Euler factors depend only on actual residue degrees -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction

open TruthMines.Core.NumberTheory.Arith
open NumberField Ideal IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open WeierstrassCurve Polynomial
open scoped Classical

variable {K L M : Type} [Field K] [Field L] [Field M]
  [NumberField K] [NumberField L] [NumberField M]
  [Algebra K L] [Algebra K M] [FiniteDimensional K L] [FiniteDimensional K M]

/-- Above a place of good integral reduction, any two actual residue
extensions of the same relative degree give the same local factor.
This uses the isomorphism of finite fields over the base residue field,
rather than assuming a formula for iterated Frobenius traces. -/
theorem goodIntegralLocalFactor_eq_of_inertiaDeg
    (I : WeierstrassCurve (𝓞 K)) (v : HeightOneSpectrum (𝓞 K))
    (w : FinPlace.Above (algebraMap K L) v) (u : FinPlace.Above (algebraMap K M) v)
    (hΔ : I.Δ ∉ v.asIdeal)
    (hdeg : w.val.asIdeal.inertiaDeg (𝓞 K) = u.val.asIdeal.inertiaDeg (𝓞 K))
    (z : ℂ) :
    numberFieldEulerFactor ((I.baseChange K).baseChange L) z w.val =
      numberFieldEulerFactor ((I.baseChange K).baseChange M) z u.val := by
  let p := v.asIdeal
  let q := w.val.asIdeal
  let r := u.val.asIdeal
  letI : p.IsMaximal := Ideal.IsPrime.isMaximal inferInstance v.ne_bot
  letI : q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance w.val.ne_bot
  letI : r.IsMaximal := Ideal.IsPrime.isMaximal inferInstance u.val.ne_bot
  letI : q.LiesOver p := (finitePlaceAboveEquivPrimesOver v w).property.2
  letI : r.LiesOver p := (finitePlaceAboveEquivPrimesOver v u).property.2
  let k := (𝓞 K) ⧸ p
  let l := (𝓞 L) ⧸ q
  let m := (𝓞 M) ⧸ r
  letI : Field k := Ideal.Quotient.field p
  letI : Field l := Ideal.Quotient.field q
  letI : Field m := Ideal.Quotient.field r
  letI : Finite l := Ring.HasFiniteQuotients.finiteQuotient w.val.ne_bot
  letI : Finite m := Ring.HasFiniteQuotients.finiteQuotient u.val.ne_bot
  have hfL : Module.finrank k l = q.inertiaDeg (𝓞 K) :=
    (Ideal.inertiaDeg_eq_of_isMaximal p q).symm
  have hfM : Module.finrank k m = r.inertiaDeg (𝓞 K) :=
    (Ideal.inertiaDeg_eq_of_isMaximal p r).symm
  have hf : Module.finrank k l = Module.finrank k m := hfL.trans (hdeg.trans hfM.symm)
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F:=k) (K:=l) (L:=m)
    (show Module.finrank k l ∣ Module.finrank k m by rw [hf])
  let E : l ≃ₐ[k] m := AlgEquiv.ofBijective f
    ⟨f.injective,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf (f := f.toLinearMap)).mp f.injective⟩
  let U := I.map (Ideal.Quotient.mk p)
  let IL := I.map (algebraMap (𝓞 K) (𝓞 L))
  let IM := I.map (algebraMap (𝓞 K) (𝓞 M))
  have hWL : (I.baseChange K).baseChange L = IL.baseChange L := by
    ext <;> simp [IL,WeierstrassCurve.baseChange,WeierstrassCurve.map,← IsScalarTower.algebraMap_apply]
  have hWM : (I.baseChange K).baseChange M = IM.baseChange M := by
    ext <;> simp [IM,WeierstrassCurve.baseChange,WeierstrassCurve.map,← IsScalarTower.algebraMap_apply]
  have hredL : IL.map (Ideal.Quotient.mk q) = U.baseChange l := by
    ext <;> simp only [IL,U,WeierstrassCurve.baseChange,WeierstrassCurve.map] <;>
      rw [Ideal.Quotient.algebraMap_mk_of_liesOver q p]
  have hredM : IM.map (Ideal.Quotient.mk r) = U.baseChange m := by
    ext <;> simp only [IM,U,WeierstrassCurve.baseChange,WeierstrassCurve.map] <;>
      rw [Ideal.Quotient.algebraMap_mk_of_liesOver r p]
  have hd : Ideal.Quotient.mk p I.Δ ≠ 0 := fun h => hΔ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hdL : Ideal.Quotient.mk q IL.Δ ≠ 0 := by
    rw [map_Δ,← Ideal.Quotient.algebraMap_mk_of_liesOver q p]
    exact (map_ne_zero (algebraMap k l)).mpr hd
  have hdM : Ideal.Quotient.mk r IM.Δ ≠ 0 := by
    rw [map_Δ,← Ideal.Quotient.algebraMap_mk_of_liesOver r p]
    exact (map_ne_zero (algebraMap k m)).mpr hd
  have hU : (U.baseChange l).map E.toRingEquiv.toRingHom = U.baseChange m := by
    ext <;> simp [WeierstrassCurve.baseChange,WeierstrassCurve.map] <;> exact E.commutes _
  have hp : goodFiniteFieldEuler (U.baseChange l) = goodFiniteFieldEuler (U.baseChange m) := by
    rw [← hU,goodFiniteFieldEuler_map_equiv]
  have hn : q.absNorm = r.absNorm := by
    rw [← Ideal.absNorm_pow_inertiaDeg p q,← Ideal.absNorm_pow_inertiaDeg p r]
    exact congrArg (fun n => p.absNorm^n) hdeg
  unfold numberFieldEulerFactor
  rw [hWL,hWM,numberField_localPolynomial_of_good_integral IL w.val hdL,
    numberField_localPolynomial_of_good_integral IM u.val hdM,hredL,hredM,hp]
  change (eval ((q.absNorm:ℂ)^(-z)) _)⁻¹ = (eval ((r.absNorm:ℂ)^(-z)) _)⁻¹
  rw [hn]

end TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
