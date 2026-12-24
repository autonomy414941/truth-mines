module

public import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.ZeroFree
import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.PoleFreeLogDerivativeBound

/-!
# The logarithmic derivative of a Dirichlet `L`-function near the critical line

For `1 / 2 + δ ≤ Re s ≤ 2` the logarithmic derivative of `poleFreeLFunction χ` is at most
`60 (1 + log N + log (|Im s| + 2)) / δ²` (`norm_logDeriv_poleFreeLFunction_le`), uniformly in the
Dirichlet character `χ` modulo `N`.

The proof bounds `poleFreeLFunction χ` polynomially in `N` and `|s|` by partial summation, bounds it
from below on `Re s = 2`, and applies the Borel–Carathéodory theorem to its logarithm on a disc of
radius `3 / 2` centred on that line. The logarithm exists because there are no zeros with
`Re s > 1 / 2` (`poleFreeLFunction_ne_zero`).

## References

* H. Davenport, *Multiplicative Number Theory*, §§19, 20.
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, §§3.9, 14.2.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex Filter Topology DirichletCharacter MeasureTheory Set Metric Asymptotics

/-- **The logarithmic derivative near the critical line.** For every Dirichlet character `χ` modulo
`N` and `1 / 2 + δ ≤ Re s ≤ 2`, the logarithmic derivative of the pole-free `L`-function of `χ` is
at most `60 (1 + log N + log (|Im s| + 2)) / δ²`. The proof uses that there are no zeros with
`Re s > 1 / 2`. -/
theorem norm_logDeriv_poleFreeLFunction_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {δ : ℝ}
    (hδ : 0 < δ) {s : ℂ} (hs : 1 / 2 + δ ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖logDeriv (poleFreeLFunction χ) s‖ ≤
      60 * (1 + Real.log N + Real.log (|s.im| + 2)) / δ ^ 2 := by
  apply norm_logDeriv_poleFreeLFunction_le_of_disc_nonzero χ (R := 3/2)
    (by norm_num) hδ
  · intro w hw
    have hr := (Complex.abs_re_le_norm (w-(2+s.im*I))).trans_lt (mem_ball_iff_norm.mp hw)
    simp only [Complex.sub_re,Complex.add_re,re_ofNat,Complex.mul_re,ofReal_re,I_re,
      mul_zero,ofReal_im,I_im,zero_mul,sub_zero,add_zero,abs_lt] at hr
    exact poleFreeLFunction_ne_zero χ (by linarith)
  · have he : s-(2+s.im*I) = ((s.re-2:ℝ):ℂ) := by
      apply Complex.ext <;> simp
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
    linarith

end TruthMines.Core.NumberTheory.Analytic
