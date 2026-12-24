module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.GraphMonomial
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Nonzero equations and finite fibres in projective coordinates

The coefficients of a target coordinate ratio are actual multivariate
polynomials on the affine coordinates of the source. At least one is
nonzero, even if the first dependence found is far from minimal.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Graph

open Finset Filter Asymptotics Metric
open scoped Topology

variable {n d : ℕ}

def exponent (a : Index n d) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (a i).val)

theorem exponent_injective : Function.Injective (exponent (n := n) (d := d)) := by
  intro a b e
  funext i
  exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective e) i)

def coefficient (c : Exps n d → ℂ) (i : Fin (d+1)) : MvPolynomial (Fin n) ℂ :=
  ∑ a : Index n d, MvPolynomial.monomial (exponent a) (c (a,i))

theorem coefficient_eq (c : Exps n d → ℂ) (a : Index n d) (i : Fin (d+1)) :
    (coefficient c i).coeff (exponent a) = c (a,i) := by
  simp only [coefficient, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    exponent_injective.eq_iff]
  simp

theorem coefficient_ne {c : Exps n d → ℂ} (hc : c ≠ 0) :
    ∃ i, coefficient c i ≠ 0 := by
  by_contra! h
  apply hc
  funext z
  obtain ⟨a,i⟩ := z
  rw [← coefficient_eq c a i,h]
  rfl

theorem coefficient_eval (c : Exps n d → ℂ) (i : Fin (d+1)) (x : Chart n) :
    MvPolynomial.eval x (coefficient c i) = ∑ a : Index n d, c (a,i) * mon x a := by
  rw [coefficient,map_sum]
  apply sum_congr rfl
  intro a _
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero (x i))]
  simp only [exponent,Finsupp.equivFunOnFinite_symm_apply_apply,mon]

def specialize (c : Exps n d → ℂ) (x : Chart n) : Polynomial ℂ :=
  ∑ i : Fin (d+1), Polynomial.monomial i.val (MvPolynomial.eval x (coefficient c i))

theorem specialize_ne {c : Exps n d → ℂ} {x : Chart n} {i : Fin (d+1)}
    (h : MvPolynomial.eval x (coefficient c i) ≠ 0) : specialize c x ≠ 0 := by
  intro e
  have he := congrArg (fun p : Polynomial ℂ => p.coeff i.val) e
  simp [specialize,Polynomial.coeff_monomial, Fin.val_inj] at he
  exact h he

theorem specialize_value (c : Exps n d → ℂ) (x : Chart n) (z : ℂ) :
    (specialize c x).eval z = ∑ e : Exps n d, c e * (mon x e.1 * z ^ e.2.val) := by
  rw [specialize,Polynomial.eval_finsetSum, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Polynomial.eval_monomial,coefficient_eval,Finset.sum_mul,mul_assoc]

variable {I K : Type}

def affine (a : Fin n → I) (o : I) (x : I → ℂ) : Chart n := fun i => x (a i) / x o

theorem homogPower_div (e : Fin (d+1)) (x : ℂ) {y : ℂ} (h : y ≠ 0) :
    homogPower e x y = y^d * (x/y)^e.val := by
  have he := homogPower_scale e (x/y) 1 y
  rw [mul_div_cancel₀ _ h, mul_one] at he
  simpa only [homogPower, one_pow, mul_one] using he

theorem specialize_root (a : Fin n → I) (o : I) (j k : K) (x : I → ℂ) (y : K → ℂ)
    {c : Exps n d → ℂ} (hx : x o ≠ 0) (hy : y k ≠ 0)
    (h : ∑ e, c e * biMon a o j k e x y = 0) :
    (specialize c (affine a o x)).IsRoot (y j / y k) := by
  have aux (e : Exps n d) :
      biMon a o j k e x y =
        ((x o ^ d)^n * y k ^ d) * (mon (affine a o x) e.1 * (y j / y k)^e.2.val) := by
    simp only [biMon,homogPower_div _ _ hx,homogPower_div _ _ hy,Finset.prod_mul_distrib,
      prod_const,card_univ,Fintype.card_fin,mon,affine]
    ring
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n (pow_ne_zero d hx)) (pow_ne_zero d hy))
  rw [mul_zero, specialize_value, Finset.mul_sum, ← h]
  exact sum_congr rfl fun e _ => by rw [aux, mul_left_comm]

end Graph

end

end TruthMines.MixedRamification
