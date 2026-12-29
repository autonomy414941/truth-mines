module

public import TruthMines.Results.PeriodCodimension.Statement
public import TruthMines.Results.PeriodCodimension.Pivots
public import TruthMines.Results.PeriodCodimension.Coupling
import Mathlib.Tactic.Linarith

/-! A union bound for product spans by counting missing leading monomials. -/

public section

namespace TruthMines.Results.PeriodCodimension

open MvPolynomial Finset Function

variable {σ K : Type*} [Fintype σ] [Field K]

open scoped Classical

variable (m : MonomialOrder σ) {a b : ℕ} {U V : Submodule K (MvPolynomial σ K)}

omit [Fintype σ] in
theorem products_homogeneous (hu : U ≤ homogeneousSubmodule σ K a)
    (hv : V ≤ homogeneousSubmodule σ K b) :
    U * V ≤ homogeneousSubmodule σ K (a+b) :=
  Submodule.mul_le.mpr fun _ hp _ hq =>
    homogeneousSubmodule_mul _ _ (Submodule.mul_mem_mul (hu hp) (hv hq))

private noncomputable def missing (A : Finset (σ →₀ ℕ)) (x : σ →₀ ℕ) : ℚ :=
  1 - if x ∈ A then 1 else 0

private theorem mean_gap (hu : U ≤ homogeneousSubmodule σ K a) :
    (∑ x ∈ layer σ a, missing (pivots m a U) x) / (layer σ a).card = gap a U := by
  have hp : (layer σ a).filter (fun x => x ∈ pivots m a U) = pivots m a U := by
    ext x
    exact mem_filter.trans ⟨And.right,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  simp only [missing, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sum_boole,
    hp, count_pivots m hu, gap, cost, size_eq_card]

private theorem missing_mul (hu : U ≤ homogeneousSubmodule σ K a)
    (hv : V ≤ homogeneousSubmodule σ K b) (x y : σ →₀ ℕ) :
    missing (pivots m (a+b) (U*V)) (x+y) ≤
      missing (pivots m a U) x + missing (pivots m b V) y := by
  have h (hx : x ∈ pivots m a U) (hy : y ∈ pivots m b V) :
      x+y ∈ pivots m (a+b) (U*V) := by
    obtain ⟨p,hp,hp',rfl⟩ := (mem_pivots m hu).mp hx
    obtain ⟨q,hq,hq',rfl⟩ := (mem_pivots m hv).mp hy
    exact (mem_pivots m (products_homogeneous hu hv)).mpr
      ⟨p*q,Submodule.mul_mem_mul hp hq,mul_ne_zero hp' hq',m.degree_mul hp' hq'⟩
  unfold missing
  split_ifs <;> first | linarith | grind

theorem product_gap [Nonempty σ] (hu : U ≤ homogeneousSubmodule σ K a)
    (hv : V ≤ homogeneousSubmodule σ K b) :
    gap (a+b) (U*V) ≤ gap a U + gap b V := by
  let := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  let m : MonomialOrder σ := MonomialOrder.lex
  rw [← mean_gap m (products_homogeneous hu hv), ← mean_gap m hu, ← mean_gap m hv]
  exact split_means _ _ _ _ _ fun x _ y _ => missing_mul m hu hv x y

end TruthMines.Results.PeriodCodimension
