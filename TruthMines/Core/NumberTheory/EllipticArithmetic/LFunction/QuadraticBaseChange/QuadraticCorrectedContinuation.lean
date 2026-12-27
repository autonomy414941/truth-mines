module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.QuadraticBaseChange.QuadraticGoodPrimeEuler
public import Mathlib.RingTheory.DedekindDomain.Factorization

/-! # Actual quadratic Euler descent with finite central-unit corrections -/

@[expose] public noncomputable section
set_option autoImplicit false
namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open WeierstrassCurve
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

/-- The finite set of primes dividing a nonzero integral element. -/
def finitePlaceDivisors (a : 𝓞 K) (ha : a ≠ 0) : Finset (HeightOneSpectrum (𝓞 K)) :=
  (Ideal.finite_factors (I := Ideal.span {a}) (by simpa [Ideal.span_singleton_eq_bot] using ha)).toFinset

theorem mem_finitePlaceDivisors_iff (a : 𝓞 K) (ha : a ≠ 0)
    (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ finitePlaceDivisors a ha ↔ a ∈ v.asIdeal := by
  change v ∈ (Ideal.finite_factors (I:=Ideal.span {a}) (by simpa [Ideal.span_singleton_eq_bot] using ha)).toFinset ↔ _
  rw [Set.Finite.mem_toFinset,Set.mem_setOf_eq,Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]

/-- The actual exceptional finite-place set for an integral short
equation and a quadratic radicand. -/
def quadraticBadPlaces (A B e : 𝓞 K) (he : e ≠ 0)
    (hΔ : (shortWeierstrassCurve A B).Δ ≠ 0) : Finset (HeightOneSpectrum (𝓞 K)) :=
  finitePlaceDivisors (2*e*(shortWeierstrassCurve A B).Δ)
    (mul_ne_zero (mul_ne_zero (by norm_num) he) hΔ)

/-- An actual quadratic extension gives the global elliptic Euler
factorization on the Hasse half-plane after multiplication by the
finite Euler factors excluded at bad primes. -/
theorem quadratic_corrected_hasseWeil_product
    (d : Module.finrank K L = 2) (g : L ≃ₐ[K] L)
    (A B e : 𝓞 K) (s : 𝓞 L)
    (he : e ≠ 0) (hΔ : (shortWeierstrassCurve A B).Δ ≠ 0)
    (hs : s^2 = algebraMap (𝓞 K) (𝓞 L) e) (hsg : g • s = -s)
    (z : ℂ) (hz : (3:ℝ)/2 < z.re) :
    let I := shortWeierstrassCurve A B
    let J := shortWeierstrassCurve (e^2*A) (e^3*B)
    let W := I.baseChange K
    let T := J.baseChange K
    let S := quadraticBadPlaces A B e he hΔ
    (W.baseChange L).LSeries z * badBaseProduct W T S z =
      (W.LSeries z * T.LSeries z) * badFiberProduct (L := L) W S z := by
  dsimp only
  apply corrected_globalEuler_product _ _ _ hz
  intro v hv
  have hn : 2*e*(shortWeierstrassCurve A B).Δ ∉ v.asIdeal :=
    fun h => hv ((mem_finitePlaceDivisors_iff _ _ v).mpr h)
  have h2 : (2:𝓞 K) ∉ v.asIdeal := fun h =>
    hn (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_right _ h))
  have he' : e ∉ v.asIdeal := fun h =>
    hn (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_left _ h))
  have hΔ' : (shortWeierstrassCurve A B).Δ ∉ v.asIdeal :=
    fun h => hn (v.asIdeal.mul_mem_left _ h)
  exact quadratic_goodLocalEuler_product d g A B e s hs hsg v h2 he' hΔ' z

theorem badFiberProduct_unit (W : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Meromorphic (badFiberProduct (L := L) W S) ∧
      ∀ z : ℂ, (1:ℝ)/2 < z.re →
        AnalyticAt ℂ (badFiberProduct (L := L) W S) z ∧ badFiberProduct (L := L) W S z ≠ 0 := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [badFiberProduct,Finset.prod_empty]
    exact ⟨fun _ => analyticAt_const.meromorphicAt, fun _ _ => ⟨analyticAt_const,one_ne_zero⟩⟩
  | insert v S hv ih =>
    have heq : badFiberProduct (L := L) W (insert v S) =
        localFiberEulerProduct (L := L) W v * badFiberProduct (L := L) W S := by
      funext z
      simp [badFiberProduct,hv]
    rw [heq]
    have h := localFiberEulerProduct_unit (L := L) W v
    exact ⟨h.1.mul ih.1,fun z hz => ⟨((h.2 z hz).1).mul (ih.2 z hz).1,
      mul_ne_zero (h.2 z hz).2 (ih.2 z hz).2⟩⟩

theorem badBaseProduct_unit (W T : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Meromorphic (badBaseProduct W T S) ∧
      ∀ z : ℂ, (1:ℝ)/2 < z.re →
        AnalyticAt ℂ (badBaseProduct W T S) z ∧ badBaseProduct W T S z ≠ 0 := by
  have heq : badBaseProduct W T S =
      (fun z => ∏ v ∈ S, numberFieldEulerFactor W z v) *
        (fun z => ∏ v ∈ S, numberFieldEulerFactor T z v) := by
    funext z
    simp [badBaseProduct,Finset.prod_mul_distrib]
  rw [heq]
  have hW := finiteEulerFactors_meromorphic_unit W S
  have hT := finiteEulerFactors_meromorphic_unit T S
  exact ⟨hW.1.mul hT.1, fun z hz =>
    ⟨(hW.2 z hz).1.mul (hT.2 z hz).1, mul_ne_zero (hW.2 z hz).2 (hT.2 z hz).2⟩⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
