module

public import TruthMines.Results.BorderStrength.Quartic
public import Mathlib.Algebra.Polynomial.Roots

/-! A punctured affine line in a bounded-strength locus gives a point
of its coefficientwise Zariski closure. -/

@[expose] public section

open MvPolynomial TruthMines.Core.Algebra.PolynomialStrength.Quartic

namespace TruthMines.Results.BorderStrength

noncomputable section

variable {V K : Type} [Field K] [Infinite K] {r : ℕ}

theorem border_of_line (P D : MvPolynomial V K)
    (h : ∀ t : K, t ≠ 0 → Splits (P + C t * D) r) : BorderAtMost P r := by
  intro f hf
  let g (a : V →₀ ℕ) := Polynomial.C (P.coeff a) + Polynomial.X * Polynomial.C (D.coeff a)
  let e := eval₂Hom Polynomial.C g
  have he (t : K) :
      Polynomial.eval t (e f) = eval (fun a => (P + C t * D).coeff a) f := by
    have hh : (Polynomial.evalRingHom t).comp e = eval (fun a => (P + C t * D).coeff a) := by
      apply MvPolynomial.ringHom_ext
      · intro x
        simp [e]
      intro a
      simp [e,g,coeff_C_mul]
      exact mul_comm _ _
    exact DFunLike.congr_fun hh f
  have hz : e f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono
    intro t ht
    exact (he t).trans (hf _ (h t ht.2))
  have hh := he 0
  simpa [hz] using hh.symm

end
end TruthMines.Results.BorderStrength
