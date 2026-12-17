module

public import TruthMines.Unlinking.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Real homogeneous polynomials and their line restrictions -/

@[expose] public noncomputable section

open scoped Classical RealInnerProductSpace ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory WithLp Polynomial
namespace TruthMines.Unlinking


structure Form (f : V → ℝ) (d : ℕ) : Prop where
  pos : 0 < d
  cont : Continuous f
  nz : ∃ v, f v ≠ 0
  scale : ∀ (t : ℝ) v, f (t • v) = t^d * f v
  line : ∀ u v, ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ t : ℝ, f (t • u + v) = p.eval t

abbrev Poly := MvPolynomial (Fin 3) ℝ
def value (p : Poly) (x : V) := MvPolynomial.eval (fun i => x i) p

variable {p : Poly} {d : ℕ}

private theorem monomial_deg {k : Fin 3 →₀ ℕ} (u v : V) (r : ℝ) :
    (C r * ∏ i ∈ k.support, (X * C (u i) + C (v i)) ^ k i).natDegree ≤
      ∑ i ∈ k.support, k i := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [natDegree_pow]
  have h : (X * C (u i) + C (v i)).natDegree ≤ 1 := by
    refine natDegree_add_le_of_degree_le ?_ ?_
    · exact natDegree_mul_le.trans (by simp)
    · simp
  simpa using Nat.mul_le_mul_left (k i) h

theorem homogeneous_pieces (h : p.IsHomogeneous d) :
    Continuous (value p) ∧ (∀ (t : ℝ) v, value p (t • v) = t^d * value p v) ∧
    ∀ u v, ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧
      ∀ t : ℝ, value p (t • u + v) = q.eval t := by
  unfold MvPolynomial.IsHomogeneous at h
  induction h using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero =>
    refine ⟨by change Continuous (fun x => value 0 x); simp [value, continuous_const], by simp [value], fun _ _ => ⟨0, by simp [value]⟩⟩
  | add p q _ _ a b =>
    have he : value (p + q) = fun v => value p v + value q v := by ext; simp [value]
    rw [he]
    refine ⟨a.1.add b.1, by intro t v; simp only [a.2.1, b.2.1, mul_add], fun u v => ?_⟩
    obtain ⟨P, hd, he⟩ := a.2.2 u v
    obtain ⟨Q, hd', he'⟩ := b.2.2 u v
    exact ⟨P + Q, natDegree_add_le_of_degree_le hd hd', by simp [he, he']⟩
  | monomial k r hk =>
    have hk' : ∑ i ∈ k.support, k i = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hk
    unfold value
    simp only [MvPolynomial.eval_monomial, Finsupp.prod]
    refine ⟨by fun_prop, fun t v => ?_, fun u v => ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
        ← Finset.prod_pow_eq_pow_sum, ← hk']
      ring
    · refine ⟨C r * ∏ i ∈ k.support, (X * C (u i) + C (v i)) ^ k i,
        hk' ▸ monomial_deg (k := k) u v r, ?_⟩
      intro t
      simp [eval_prod, mul_comm t]

theorem form_value (h : p.IsHomogeneous d) (hd : 0 < d) (hp : p ≠ 0) :
    Form (value p) d := by
  obtain ⟨a, b, e⟩ := homogeneous_pieces h
  refine ⟨hd, a, ?_, b, e⟩
  by_contra! hz
  apply hp
  exact MvPolynomial.funext fun x => by simpa [value] using hz (toLp 2 x)

end TruthMines.Unlinking
