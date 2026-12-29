module

public import TruthMines.Results.PeriodReconstruction.Statement
public import TruthMines.Results.PeriodReconstruction.Cofactors
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! A direct calculation of the nonzero Jacobian class. No use of local duality. -/

public section

namespace TruthMines.Results.PeriodReconstruction

open MvPolynomial Matrix Finset

variable {σ K : Type*} [Field K]

variable [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
/-- The last standard monomial for the indicated pure powers. -/
theorem topMonomial (L : ℕ) :
    (∏ i : σ, (X i : MvPolynomial σ K) ^ L) ∉ Ideal.span (Set.range fun i : σ => (X i : MvPolynomial σ K) ^ (L+1)) := by
  classical
  let z : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ : σ => L)
  have hz (i : σ) : z i = L := rfl
  have hm : (∏ i : σ, (X i : MvPolynomial σ K) ^ L) = monomial z (1 : K) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), map_one, one_mul]
    simp only [hz]
  have hs : Set.range (fun i : σ => (X i : MvPolynomial σ K) ^ (L+1)) =
      (fun t => monomial t (1 : K)) '' Set.range (fun i : σ => Finsupp.single i (L+1)) := by
    simp only [← Set.range_comp, Function.comp_def, X_pow_eq_monomial]
  rw [hm, hs, mem_ideal_span_monomial_image]
  intro h
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h z (by simp [support_monomial])
  have hl : Finsupp.single i (L+1) i ≤ z i := hi i
  simp [hz] at hl

omit [DecidableEq σ] in
theorem eulerRows (g : σ → MvPolynomial σ K) (e : σ → ℕ)
    (hg : ∀ i, (g i).IsHomogeneous (e i)) (i : σ) :
    (jac g *ᵥ X) i = ↑(e i) * g i := by
  rw [← nsmul_eq_mul, ← (hg i).sum_X_mul_pderiv]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [DecidableEq σ] in
private theorem euler_span [CharZero K] (g : σ → MvPolynomial σ K) (e : σ → ℕ)
    (he : ∀ i, 0 < e i) (hg : ∀ i, (g i).IsHomogeneous (e i)) :
    Ideal.span (Set.range g) ≤ Ideal.span (Set.range (jac g *ᵥ X)) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have hu := natUnit (σ := σ) (K := K) (he i)
  apply (Ideal.unit_mul_mem_iff_mem _ hu).mp
  rw [← eulerRows g e hg]
  exact Ideal.mem_span_range_self

/-- If a matrix takes the variables to a list spanning all high powers,
its determinant survives modulo those entries. -/
private theorem det_survives [CharZero K] (D : Matrix σ σ (MvPolynomial σ K)) (L : ℕ)
    (hp : ∀ i, (X i : MvPolynomial σ K) ^ (L+1) ∈ Ideal.span (Set.range (D *ᵥ X))) :
    D.det ∉ Ideal.span (Set.range (D *ᵥ X)) := by
  let P : σ → MvPolynomial σ K := fun i => X i ^ (L+1)
  let J := Ideal.span (Set.range P)
  let f := Ideal.Quotient.mk J
  let T : Matrix σ σ (MvPolynomial σ K) := diagonal (fun i => X i ^ L)
  have hT : T *ᵥ X = P := by
    funext i
    simp [T, P, mulVec, dotProduct, diagonal_apply, pow_succ]
  have hr (i : σ) : ∃ b : σ → MvPolynomial σ K, ∑ j, b j * (D *ᵥ X) j = P i :=
    Ideal.mem_span_range_iff_exists_fun.mp (hp i)
  choose b hb using hr
  let B := Matrix.of b
  have hB : B *ᵥ (D *ᵥ X) = P := funext hb
  have hBD : (B * D) *ᵥ X = P := by rw [← mulVec_mulVec, hB]
  have hf (i : σ) : f (P i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr Ideal.mem_span_range_self
  have hm := same_image f (B * D) T (fun i => by rw [hBD, hf]) (hBD.trans hT.symm)
  have hc (k : σ) : f B.det * f ((D *ᵥ X) k) = 0 := by
    rw [← cramer_image f B (D *ᵥ X) k]
    exact sum_eq_zero fun i _ => by rw [hB, hf, mul_zero]
  intro hd
  obtain ⟨u, hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp hd
  have hz : f T.det = 0 := by
    rw [← hm, det_mul, map_mul, ← hu, map_sum, Finset.mul_sum]
    refine sum_eq_zero fun i _ => ?_
    rw [map_mul, mul_left_comm, hc, mul_zero]
  rw [show T.det = ∏ i : σ, (X i : MvPolynomial σ K) ^ L from det_diagonal] at hz
  exact topMonomial (σ := σ) (K := K) L (Ideal.Quotient.eq_zero_iff_mem.mp hz)

theorem jacobian_nonzero : Claim.jacobianClass := by
  intro σ K _ _ _ _ g e L he hg hp
  have hi := euler_span g e he hg
  exact fun h => det_survives (jac g) L (fun i => hi (hp i)) (hi h)

end TruthMines.Results.PeriodReconstruction
