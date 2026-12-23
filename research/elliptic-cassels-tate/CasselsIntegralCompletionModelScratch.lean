import CasselsWeierstrassVerticalPrimitiveBasisScratch
import TruthMines.Core.NumberTheory.Arith.Local.Adic

set_option autoImplicit false
noncomputable section

namespace CasselsIntegralCompletionModelScratch

open TruthMines.Core.NumberTheory.Arith.Local
open WeierstrassCurve Affine Polynomial IsLocalRing
open scoped Polynomial.Bivariate

variable {F : Type} [NormedField F] [IsUltrametricDist F]
local notation "R" => integers F

/-- Integrality is exactly integrality of the five coefficients of
this explicit Weierstrass equation. -/
structure IntegralCoefficients (C : WeierstrassCurve.Affine F) : Prop where
  h₁ : ‖C.a₁‖ ≤ 1
  h₂ : ‖C.a₂‖ ≤ 1
  h₃ : ‖C.a₃‖ ≤ 1
  h₄ : ‖C.a₄‖ ≤ 1
  h₆ : ‖C.a₆‖ ≤ 1

/-- The actual integral model for the fixed equation at a good
place, by lifting its five given coefficients unchanged. -/
def completionModel (C : WeierstrassCurve.Affine F) (h : IntegralCoefficients C) :
    WeierstrassCurve.Affine R where
  a₁ := ⟨C.a₁,h.h₁⟩
  a₂ := ⟨C.a₂,h.h₂⟩
  a₃ := ⟨C.a₃,h.h₃⟩
  a₄ := ⟨C.a₄,h.h₄⟩
  a₆ := ⟨C.a₆,h.h₆⟩

@[simp] theorem completionModel_generic (C : WeierstrassCurve.Affine F)
    (h : IntegralCoefficients C) : (completionModel C h).map (algebraMap R F) = C := by
  cases C
  rfl

theorem completionModel_elliptic (C : WeierstrassCurve.Affine F) (h : IntegralCoefficients C)
    (hΔ : ‖C.Δ‖ = 1) : (completionModel C h).IsElliptic := by
  constructor
  apply TruthMines.Core.NumberTheory.Arith.Local.isUnit_iff_norm.2
  change ‖algebraMap R F (completionModel C h).Δ‖ = 1
  have hm : (completionModel C h).map (algebraMap R F) = C := completionModel_generic C h
  exact (congrArg norm ((map_Δ _ _).symm.trans (congrArg WeierstrassCurve.Δ hm))).trans hΔ

/-- A polynomial whose coefficients are integral lifts with all
coefficients unchanged to the actual completed integer ring. -/
theorem exists_integral_polynomial (P : F[X]) (h : ∀ n ∈ P.support, ‖P.coeff n‖ ≤ 1) :
    ∃ q : R[X], q.map (algebraMap R F) = P := by
  classical
  have h₀ (n : ℕ) : ‖P.coeff n‖ ≤ 1 := by
    by_cases hn : n ∈ P.support
    · exact h n hn
    · rw [Polynomial.notMem_support_iff.mp hn,norm_zero]
      exact zero_le_one
  refine ⟨P.sum (fun n _ => monomial n (⟨P.coeff n,h₀ n⟩ : R)),?_⟩
  simp only [Polynomial.sum,Polynomial.map_sum,Polynomial.map_monomial]
  exact P.sum_monomial_eq

/-- One coefficient of absolute value one makes the reduced
polynomial nonzero. This keeps a finite exceptional set. -/
theorem reduction_ne_zero_of_unit_coefficient (P : F[X]) (q : R[X])
    (h : q.map (algebraMap R F) = P) (n : ℕ) (hn : ‖P.coeff n‖ = 1) :
    q.map (residue R) ≠ 0 := by
  intro hz
  have hz' := congrArg (fun x : (res F)[X] => x.coeff n) hz
  simp only [Polynomial.coeff_map,Polynomial.coeff_zero] at hz'
  have hlt := TruthMines.Core.NumberTheory.Arith.Local.residue_eq_zero_iff_norm.1 hz'
  have he := congrArg (fun x : F[X] => x.coeff n) h
  simp only [Polynomial.coeff_map] at he
  change ‖algebraMap R F (q.coeff n)‖ < 1 at hlt
  rw [he,hn] at hlt
  exact lt_irrefl 1 hlt

#print axioms completionModel_elliptic
#print axioms exists_integral_polynomial
#print axioms reduction_ne_zero_of_unit_coefficient

end CasselsIntegralCompletionModelScratch
