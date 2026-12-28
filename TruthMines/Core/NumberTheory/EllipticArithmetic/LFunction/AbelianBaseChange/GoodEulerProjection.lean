module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.GoodFiniteFieldEulerRoots
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.PermutationGlobalEuler
public import TruthMines.Core.NumberTheory.Automorphic.HeckeBaseChangeKernel

/-! # Genuine elliptic abelian Euler projection at all good base places -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction

open Polynomial WeierstrassCurve NumberField Ideal IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum
open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.Thesis
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open scoped Classical

variable {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]

/-- Actual good elliptic Euler projection at every good base place.
The extension may ramify at this place: the true local Euler value
of a ramified Hecke character is zero, giving the factor one. -/
theorem ellipticGoodProjection
    (e : F≤L) [letI := incAlg e; IsGalois F L]
    [letI := incAlg e; IsMulCommutative Gal(L/F)]
    (I : WeierstrassCurve (𝓞 F)) (v : FinPlace F)
    (hΔ : I.Δ ∉ v.asIdeal) (z : ℂ) :
    fieldFiber e (I.baseChange F) v z =
      ∏ χ : heckeBaseChangeKer e,
        scaledNumberFieldEulerFactor (I.baseChange F) z v (χ.1.euler v : ℂ) := by
  letI := incAlg e
  letI : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  let p := v.asIdeal
  letI : p.IsMaximal := Ideal.IsPrime.isMaximal inferInstance v.ne_bot
  let k := (𝓞 F) ⧸ p
  letI : Field k := Ideal.Quotient.field p
  letI : Finite k := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let U := I.map (Ideal.Quotient.mk p)
  have hd : Ideal.Quotient.mk p I.Δ ≠ 0 := fun h => hΔ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  letI : U.IsElliptic := U.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr (by
    change (I.map (Ideal.Quotient.mk p)).Δ ≠ 0
    rw [map_Δ]
    exact hd))
  obtain ⟨α,β,hs,hp,_,_,_,_⟩ := finiteField_frobenius_roots.{0,0} U
  let r : ℂ := (v.asIdeal.absNorm : ℂ)^(-z)
  have hbase : (goodFiniteFieldEuler U).map (Int.castRingHom ℂ) =
      (1-C α*X)*(1-C β*X) := by
    have hs' : (Nat.card k:ℂ)+1-Nat.card U.toAffine.Point=α+β := by
      push_cast at hs
      exact hs.symm
    unfold goodFiniteFieldEuler
    simp only [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_one,Polynomial.map_X,Polynomial.map_C,Int.coe_castRingHom,
      Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_one]
    rw [hs',← hp,map_add,map_mul]
    ring
  have hloc (w : FinPlace L) (hw : w∈Artin.above e v) :
      numberFieldEulerFactor ((I.baseChange F).baseChange L) z w =
        ((1-α^(w.relF (inc e))*r^(w.relF (inc e)))*
           (1-β^(w.relF (inc e))*r^(w.relF (inc e))))⁻¹ := by
    let w' : FinPlace.Above (algebraMap F L) v := ⟨w,(Artin.mem_above e v).mp hw⟩
    let q := w.asIdeal
    letI : q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance w.ne_bot
    letI : q.LiesOver p := (finitePlaceAboveEquivPrimesOver v w').property.2
    let l := (𝓞 L) ⧸ q
    letI : Field l := Ideal.Quotient.field q
    letI : Finite l := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
    let IL := I.map (algebraMap (𝓞 F) (𝓞 L))
    have hWL : (I.baseChange F).baseChange L = IL.baseChange L := by
      ext <;> simp [IL,WeierstrassCurve.baseChange,WeierstrassCurve.map,← IsScalarTower.algebraMap_apply]
    have hredL : IL.map (Ideal.Quotient.mk q) = U.baseChange l := by
      ext <;> simp only [IL,U,WeierstrassCurve.baseChange,WeierstrassCurve.map] <;>
        rw [Ideal.Quotient.algebraMap_mk_of_liesOver q p]
    have hdL : Ideal.Quotient.mk q IL.Δ ≠ 0 := by
      rw [map_Δ,← Ideal.Quotient.algebraMap_mk_of_liesOver q p]
      exact (map_ne_zero (algebraMap k l)).mpr hd
    have hfL : Module.finrank k l = w.relF (inc e) :=
      (Ideal.inertiaDeg_eq_of_isMaximal p q).symm
    have hpow := goodFiniteFieldEuler_baseChange_eq_powerRoots (L:=l) U α β hs
      (by simpa using hp)
    unfold numberFieldEulerFactor
    rw [hWL,numberField_localPolynomial_of_good_integral IL w hdL,hredL,hpow,hfL,
      FinPlace.absNorm_relF ((Artin.mem_above e v).mp hw),Nat.cast_pow,
      ← Complex.natCast_cpow_natCast_mul,Complex.cpow_nat_mul]
    simp [r,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C]
  have htwist (χ : heckeBaseChangeKer e) :
      scaledNumberFieldEulerFactor (I.baseChange F) z v (χ.1.euler v : ℂ) =
        ((1-(χ.1.euler v:ℂ)*α*r)*(1-(χ.1.euler v:ℂ)*β*r))⁻¹ := by
    unfold scaledNumberFieldEulerFactor
    rw [numberField_localPolynomial_of_good_integral I v hd,hbase]
    simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_one]
    change ((1-α*((χ.1.euler v:ℂ)*r))*(1-β*((χ.1.euler v:ℂ)*r)))⁻¹=_
    congr 1
    ring
  have hlinear (a : ℂ) :
      (∏ w ∈ Artin.above e v, (1-a^(w.relF (inc e))*r^(w.relF (inc e)))) =
        ∏ χ : heckeBaseChangeKer e, (1-(χ.1.euler v:ℂ)*a*r) := by
    have h := congrArg (fun P : Polynomial ℂ => P.eval r)
      (localEulerLinearFactor_projection e v a)
    simpa [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_C] using h
  rw [fieldFiber_eq]
  calc
    (∏ w∈Artin.above e v, numberFieldEulerFactor ((I.baseChange F).baseChange L) z w) =
      (∏ w∈Artin.above e v,
        (1-α^(w.relF (inc e))*r^(w.relF (inc e))) *
        (1-β^(w.relF (inc e))*r^(w.relF (inc e))))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl hloc
    _ = (∏ χ : heckeBaseChangeKer e,
       (1-(χ.1.euler v:ℂ)*α*r)*(1-(χ.1.euler v:ℂ)*β*r))⁻¹ := by
      rw [Finset.prod_mul_distrib,hlinear α,hlinear β,← Finset.prod_mul_distrib]
    _ = _ := by
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun χ _ => (htwist χ).symm

end TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
