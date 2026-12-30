module

public import TruthMines.Results.JacobianF11.CubicEdge


/-!
# Support at the opposite edge

We retain the critical half-plane together with the original nonnegative
exponents before making any further Laurent substitutions. They imply the
two separate cutoffs 2 and 6 and exclude the pure extreme term.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

noncomputable section

variable {K : Type*} [Field K]

variable {m n l : ℕ} {P Q : LaurentPolyY K} {A B D E : K} {r s k : ℤ}

theorem Indices.reweight (h : Indices m n) (p : ℤ × ℕ) :
    weight (1-m) n p = ((m : ℤ) - 1) * weight (-1) 3 p + 2 * p.2 := by
  have hn : (n : ℤ) = 3*m - 1 := by have := h.rel; omega
  unfold weight
  rw [hn]
  ring

theorem Indices.cap_first (h : Indices m n) (hp : IsPolynomialSupport P)
    (hw : Bound (1-m) n (2*m) P) : Bound (-1) 3 2 P := by
  intro p he
  have hv := hw _ he
  rw [h.reweight] at hv
  have hm : 2 ≤ (m : ℤ) := by exact_mod_cast h.lower
  by_contra! hn
  have ht : 3 ≤ weight (-1) 3 p := by omega
  have hi : 1 ≤ (p.2 : ℤ) := by have := hp _ he; unfold weight at ht; omega
  linarith [mul_le_mul_of_nonneg_left ht (by omega : 0 ≤ (m : ℤ)-1)]

theorem Indices.cap_second (h : Indices m n) (hp : IsPolynomialSupport P)
    (hw : Bound (1-m) n (2*n) P) : Bound (-1) 3 6 P := by
  intro p he
  have hv := hw _ he
  rw [h.reweight] at hv
  have hm : 2 ≤ (m : ℤ) := by exact_mod_cast h.lower
  have hh : (n : ℤ) = 3*m - 1 := by have := h.rel; omega
  by_contra! hn
  have ht : 7 ≤ weight (-1) 3 p := by omega
  have hi : 3 ≤ (p.2 : ℤ) := by have := hp _ he; unfold weight at ht; omega
  linarith [mul_le_mul_of_nonneg_left ht (by omega : 0 ≤ (m : ℤ)-1)]

/-- In the variables (w,z) the second exponents of the fixed vertices are m,n.
Here `missing` controls the would-be pure quadratic term after inversion. -/
structure Strip (m n : ℕ) (P Q : LaurentPolyY K) : Prop where
  idx : Indices m n
  p : Corner 2 1 (m * 3 : ℕ) m P
  q : Corner 2 1 (n * 3 : ℕ) n Q
  bp : Bound (1-m) n (2*m) P
  bq : Bound (1-m) n (2*n) Q
  capP : Bound (-1) 3 2 P
  capQ : Bound (-1) 3 6 Q
  missing : P.coeff (-2,0) = 0
  bj : Bound 2 1 2 (laurentBracket P Q)

theorem flip_parabola (A B D E : K) :
    flip (parabola A B D E) = C A * Y ^ 2 + C B * Y + C D + C E * X := by
  let f : MvPolynomial (Fin 2) K :=
    MvPolynomial.C A * MvPolynomial.X 0 ^ 2 + MvPolynomial.C B * MvPolynomial.X 0 +
      MvPolynomial.C D + MvPolynomial.C E * MvPolynomial.X 1
  have h : parabola A B D E = ofPoly f := by
    simp only [f, parabola, map_mul, map_add, map_pow, ofPoly_X_zero, ofPoly_X_one, ofPoly_C]
  rw [h, flip_ofPoly]
  simp only [f, map_mul, map_add, map_pow, swapPoly_X_zero, swapPoly_X_one, swapPoly_C,
    ofPoly_X_zero, ofPoly_X_one, ofPoly_C]

theorem Chart.strip (h : Chart m n P Q A B D E)
    (hp : Bound n (1-m) (2*m) P) (hq : Bound n (1-m) (2*n) Q) :
    Strip m n (flip P) (flip Q) := by
  have pp := flip_poly P
  have pq := flip_poly Q
  refine ⟨h.idx, h.cp.flip_corner, h.cq.flip_corner, hp.flip_bound, hq.flip_bound,
    h.idx.cap_first pp hp.flip_bound, h.idx.cap_second pq hq.flip_bound, ?_, ?_⟩
  · apply Finsupp.notMem_support_iff.mp
    exact fun hz => (by decide : ¬(0 : ℤ) ≤ -2) (pp _ hz)
  rw [flip_bracket h.hp h.hq, h.jac, flip_parabola, ← zero_sub]
  apply (bound_zero _ _ _).sub
  have hy := bound_Y (K := K) 2 1
  exact ((((hy.pow 2).scale A).add ((hy.scale B).weaken (by decide))).add
    ((bound_C _ _ D).weaken (by decide))).add ((bound_of_homog (weighted_X 2 1)).scale E)

theorem Strip.shear (h : Strip m n P Q) (hk : 0 ≤ k) (hk' : k ≤ 2) (u : K) :
    Strip m n (shearAut k u P) (shearAut k u Q) := by
  have he : (1-(m : ℤ)) * (-k) ≤ n := by
    have hm := h.idx.lower
    have h₁ : (n : ℤ) = 3*m - 1 := by have := h.idx.rel; omega
    have h₂ := mul_le_mul_of_nonneg_left hk' (by omega : 0 ≤ (m : ℤ)-1)
    linarith
  have hcap : (-1 : ℤ) * (-k) < 3 := by omega
  refine ⟨h.idx, h.p.shear (by decide) (by omega : (2 : ℤ)*(-k)<1) u,
    h.q.shear (by decide) (by omega : (2 : ℤ)*(-k)<1) u,
    h.bp.shear he u, h.bq.shear he u, h.capP.shear hcap.le u, h.capQ.shear hcap.le u, ?_, ?_⟩
  · have e : (-1 : ℤ) * (-2) + 3 * (↑(0 : ℕ) : ℤ) = 2 := by decide
    rw [← coeff_face (by decide : (-1 : ℤ) ≠ 0) e, h.capP.strict_shear hcap,
      coeff_face (by decide : (-1 : ℤ) ≠ 0) e, h.missing]
  rw [laurentBracket_shearAut]
  exact h.bj.shear (by omega) u

end
end TruthMines.JacobianF11
