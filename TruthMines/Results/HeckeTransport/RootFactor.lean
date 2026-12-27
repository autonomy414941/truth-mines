module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical
public import Mathlib.Tactic.Ring

/-! # The adjacent weight at a moving zeta pole -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.HeckeTransport

open Filter Topology Set
open scoped ComplexConjugate

open Core.NumberTheory.Automorphic Polynomial

/-- A string of eigenvalues, including a common determinant twist. -/
def stringParam (a b t : ℂˣ) (n : ℕ) : SatakeParameter (n+1) :=
  ⟨(Finset.univ : Finset (Fin (n+1))).val.map
    (fun i : Fin (n+1) => (t * a^n) * (b / a)^(i:ℕ)), by simp⟩

/-- Evaluate at the reciprocal of the initial weight times an arbitrary
scalar. The whole string then depends on one root ratio. -/
theorem eval_string (a b t : ℂˣ) (n : ℕ) (z : ℂ) :
    (stringParam a b t n).eulerPolynomial.eval (z / ↑(t * a^n)) =
      ∏ i : Fin (n+1), (1 - ↑(b/a : ℂˣ)^(i:ℕ) * z) := by
  rw [SatakeParameter.eulerPolynomial, eval_multiset_prod]
  simp only [SatakeParameter.eigenvalues, stringParam, Multiset.map_map]
  change (∏ i : Fin (n+1),
    Polynomial.eval _ (1 - C (↑((t*a^n)*(b/a)^(i:ℕ)):ℂ)*X)) = _
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, Units.val_mul]
  change 1 - ↑(t*a^n) * ↑(b/a : ℂˣ)^(i:ℕ) * (z / ↑(t*a^n)) = _
  rw [mul_comm (↑(t * a^n) : ℂ), mul_assoc,
    mul_div_cancel₀ _ (t*a^n).ne_zero]

/-- The second factor persists for every positive symmetric degree.
No simplicity, irreducibility or unitarity hypothesis is needed here. -/
theorem adjacent_factor (a b t : ℂˣ) (d : ℕ) (z : ℂ) :
    (stringParam a b t (d+1)).eulerPolynomial.eval (z / ↑(t * a^(d+1))) =
      (1-z) * (1 - ↑(b/a : ℂˣ) * z) *
        ∏ i : Fin d, (1 - ↑(b/a : ℂˣ)^((i:ℕ)+2) * z) := by
  rw [eval_string, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.val_succ, Fin.val_zero, zero_add, pow_zero, pow_one,
    one_mul, mul_assoc]


/-- The four eigenvalues at a split rational prime. -/
def splitParam (a b c d : ℂˣ) : SatakeParameter 4 :=
  ⟨{a*c,b*c,a*d,b*d}, by simp⟩

theorem split_factor (a b c d : ℂˣ) (z : ℂ) :
    (splitParam a b c d).eulerPolynomial.eval (z / ↑(a*c)) =
      (1-z) * (1- ↑(b/a : ℂˣ)*z) * (1- ↑(d/c : ℂˣ)*z) *
        (1- ↑(b/a : ℂˣ) * ↑(d/c : ℂˣ) * z) := by
  rw [SatakeParameter.eulerPolynomial, eval_multiset_prod]
  simp only [SatakeParameter.eigenvalues, splitParam, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
    Multiset.insert_eq_cons, eval_sub, eval_one, eval_mul, eval_C, eval_X, Units.val_mul]
  rw [div_eq_mul_inv b a, div_eq_mul_inv d c, Units.val_mul, Units.val_mul,
    Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
  field_simp

/-- The numerator of the local series of products of two complete homogeneous
sums, after clearing the four geometric progressions and the two differences.
This identity uses no nonresonance assumption. -/
theorem split_geometric (a b c d x : ℂ) :
    a*c*(1-a*d*x)*(1-b*c*x)*(1-b*d*x)
      - a*d*(1-a*c*x)*(1-b*c*x)*(1-b*d*x)
      - b*c*(1-a*c*x)*(1-a*d*x)*(1-b*d*x)
      + b*d*(1-a*c*x)*(1-a*d*x)*(1-b*c*x) =
    (a-b)*(c-d)*(1-a*b*c*d*x^2) := by
  ring

end TruthMines.Results.HeckeTransport
