module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.HasseWeilLSeries
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Meromorphic.Basic

/-! # True finite Euler factors are analytic units on the central half-plane -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction

open NumberField WeierstrassCurve IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Polynomial
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]

/-- Every true local Hasse-Weil factor is meromorphic on the plane and
is an analytic unit on Re(s)>1/2, including the central point s=1. -/
theorem numberFieldEulerFactor_meromorphic_unit
    (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) :
    Meromorphic (fun s : ℂ => numberFieldEulerFactor W s v) ∧
      ∀ s : ℂ, (1:ℝ)/2 < s.re →
        AnalyticAt ℂ (fun t : ℂ => numberFieldEulerFactor W t v) s ∧
          numberFieldEulerFactor W s v ≠ 0 := by
  let q := v.asIdeal.absNorm
  have hq : 1 < q := by
    change 1 < v.asIdeal.absNorm
    rw [← card_residueField_adicCompletionIntegers_eq_absNorm]
    exact Finite.one_lt_card
  have hqpos : 0 < q := by omega
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
  let P : ℂ[X] := ((W.baseChange (v.adicCompletion K)).localPolynomial
    (v.adicCompletionIntegers K)).map (Int.castRingHom ℂ)
  let f : ℂ → ℂ := fun s => Polynomial.eval ((q : ℂ)^(-s)) P
  have hp (s : ℂ) : AnalyticAt ℂ f s := by
    have hpow : AnalyticAt ℂ (fun t : ℂ => (q:ℂ)^(-t)) s := by
      rw [show (fun t : ℂ => (q:ℂ)^(-t)) = fun t => Complex.exp (Complex.log q * (-t)) from
        funext fun t => Complex.cpow_def_of_ne_zero hqC (-t)]
      have hneg : AnalyticAt ℂ (fun t : ℂ => -t) s := analyticAt_id.neg
      have harg : AnalyticAt ℂ (fun t : ℂ => Complex.log (q : ℂ) * (-t)) s :=
        (show AnalyticAt ℂ (fun _ : ℂ => Complex.log (q : ℂ)) s from analyticAt_const).mul hneg
      exact AnalyticAt.comp (g := Complex.exp) (f := fun t : ℂ => Complex.log (q : ℂ) * (-t)) (x := s) (analyticAt_cexp (z := Complex.log q * (-s))) harg
    simpa [f,Polynomial.aeval_def] using hpow.aeval_polynomial P
  have hf (s : ℂ) (hs : (1:ℝ)/2 < s.re) : f s ≠ 0 := by
    intro h
    apply numberFieldEulerFactor_ne_zero W hs v
    change (f s)⁻¹ = 0
    rw [h,inv_zero]
  constructor
  · intro s
    change MeromorphicAt (fun t => (f t)⁻¹) s
    exact (hp s).meromorphicAt.inv
  · intro s hs
    change AnalyticAt ℂ (fun t => (f t)⁻¹) s ∧ (f s)⁻¹ ≠ 0
    exact ⟨(hp s).inv (hf s hs), inv_ne_zero (hf s hs)⟩

/-- A finite collection of actual local Euler factors is meromorphic
and is an analytic unit throughout the half-plane containing the central point. -/
theorem finiteEulerFactors_meromorphic_unit
    (W : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Meromorphic (fun s : ℂ => ∏ v ∈ S, numberFieldEulerFactor W s v) ∧
      ∀ s : ℂ, (1:ℝ)/2 < s.re →
        AnalyticAt ℂ (fun t : ℂ => ∏ v ∈ S, numberFieldEulerFactor W t v) s ∧
        (∏ v ∈ S, numberFieldEulerFactor W s v) ≠ 0 := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨fun x => analyticAt_const.meromorphicAt, fun _ _ => ⟨analyticAt_const,one_ne_zero⟩⟩
  | insert v S hv ih =>
    simp only [Finset.prod_insert hv]
    have h := numberFieldEulerFactor_meromorphic_unit W v
    exact ⟨h.1.mul ih.1, fun s hs =>
      ⟨(h.2 s hs).1.mul (ih.2 s hs).1,mul_ne_zero (h.2 s hs).2 (ih.2 s hs).2⟩⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
