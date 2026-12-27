module

public import TruthMines.Results.AngularFrobenius.LocalDet

/-! # Evaluating monomials on one residue class -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AngularFrobenius

open Filter Topology Set
open scoped ComplexConjugate

open Polynomial Matrix

variable {F : Type} [NormedField F] [IsUltrametricDist F]

private theorem test_monomial {f g : F[X]} (hf : IntegralCoeffs f)
    (hg : IntegralCoeffs g) (i j : ℕ)
    {n x y : F} (hn : ‖n‖ ≤ 1) {ε : ℝ} (hε : ε ≤ 1)
    (hx : ‖x - f.eval n‖ ≤ ε) (hy : ‖y - g.eval n‖ ≤ ε) :
    ‖x^i * y^j - (f^i * g^j).eval n‖ ≤ ε := by
  rw [eval_mul, eval_pow, eval_pow]
  refine ultra_factor ?_ ?_ (ultra_power (hf.eval hn) hx hε i)
    (ultra_power (hg.eval hn) hy hε j)
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (integral_of_close (hf.eval hn) hx hε)
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hg.eval hn)

theorem local_det {d : ℕ} (w : Fin d → ℕ × ℕ)
    {f g : F[X]} (hf : IntegralCoeffs f) (hg : IntegralCoeffs g)
    (s : ℕ) (q m : F) (hm : ‖m‖ ≤ 1) (hq : ‖q‖ ≤ 1)
    (t x y : Fin d → F) (ht : ∀ j, ‖t j‖ ≤ 1)
    (hx : ∀ j, ‖x j - f.eval (q * t j + m)‖ ≤ ‖q‖ ^ s)
    (hy : ∀ j, ‖y j - g.eval (q * t j + m)‖ ≤ ‖q‖ ^ s) :
    ‖(Matrix.of fun i j => x j ^ (w i).1 * y j ^ (w i).2).det‖ ≤
      ‖q‖ ^ (∑ i : Fin d, min i.val s) := by
  let A := fun i j => x j ^ (w i).1 * y j ^ (w i).2
  let P := fun i => taylor m (f ^ (w i).1 * g ^ (w i).2)
  have hP i : IntegralCoeffs (P i) := ((hf.pow _).mul (hg.pow _)).shift hm
  let v := fun (k : Fin s) j => t j ^ k.val
  let a := fun i (k : Fin s) => (P i).coeff k.val * q ^ k.val
  let e := fun i j => A i j - ∑ k, a i k * v k j
  refine expanded_det_bound _ v e a (norm_nonneg _) hq ?_ ?_ ?_ ?_
  · intro k j
    unfold v
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (ht j)
  · intro i j
    unfold e
    refine ultra_triang (y := (P i).eval (q * t j)) ?_ ?_
    · unfold P
      rw [taylor_eval]
      exact test_monomial hf hg _ _
        ((IsUltrametricDist.norm_add_le_max ..).trans
          (max_le (integral_mul hq (ht j)) hm))
        (pow_le_one₀ (norm_nonneg _) hq) (hx j) (hy j)
    · have hb : ‖q * t j‖ ≤ ‖q‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (ht j)
      simpa only [mul_pow, a, v, mul_assoc] using (hP i).rem hb hq s
  · intro i k
    unfold a
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_left (by positivity) (hP i _)
  · intro i j
    exact (sub_add_cancel _ _).symm

theorem norm_prime_power (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ‖((p^k : ℕ) : PadicAlgCl p)‖ = 1 / ((p^k : ℕ) : ℝ) := by
  rw [Nat.cast_pow, norm_pow,Nat.cast_pow,one_div,← inv_pow]
  have he := PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [map_natCast, Padic.norm_p] at he
  rw [he]

end TruthMines.Results.AngularFrobenius
