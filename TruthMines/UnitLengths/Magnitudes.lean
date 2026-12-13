module

public import TruthMines.UnitLengths.Reflection
public import TruthMines.Core.NumberTheory.Transcendence.Basic
import TruthMines.Core.NumberTheory.Transcendence.Proofs.IndependentLogarithms

/-!
# Logarithms of moduli of algebraic numbers

The exponential of each real logarithm is algebraic, including
at nonreal embeddings. Algebraic independence on a rational basis
therefore follows from the complex logarithm theorem.
-/

@[expose] public noncomputable section

namespace TruthMines.UnitLengths
open NumberField Core.NumberTheory.Transcendence
open scoped ComplexConjugate

lemma free_complex : FreeLogs {z : ℂ | Complex.exp z ∈ qbar} := by
  intro T ht hi
  exact (Exponential.LogAI.assembled T _ (fun t => ht t.property) hi).restrictScalars
    (algebraMap ℚ qbar).injective

lemma exp_logMag {z : ℂ} (ha : IsAlgebraic ℚ z) (hn : z ≠ 0) :
    Complex.exp (logMag z) ∈ qbar := by
  rw [logMag, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hn)]
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  exact ha.mul (ha.algHom (starRingEnd ℂ).toRatAlgHom)

variable {F : Type} [Field F] [NumberField F]

/-- Squared Euclidean length of the log vector. Complex embeddings
are counted individually, so each conjugate pair contributes twice. -/
def lengthSq (u : (𝓞 F)ˣ) : ℝ :=
  ∑ σ : F →+* ℂ, (Real.log ‖σ (unitVal u)‖)^2

def magnitudes (u : (𝓞 F)ˣ) (σ : F →+* ℂ) : ℂ :=
  logMag (σ (unitVal u))

lemma magnitudes_mem (u : (𝓞 F)ˣ) (σ : F →+* ℂ) :
    magnitudes u σ ∈ Submodule.span ℚ {z : ℂ | Complex.exp z ∈ qbar} :=
  Submodule.subset_span (exp_logMag
    (IsAlgebraic.algHom σ.toRatAlgHom (Algebra.IsAlgebraic.isAlgebraic (unitVal u)))
    ((map_ne_zero σ).mpr (unitVal_ne u)))

lemma magnitudes_sum (u : (𝓞 F)ˣ) : ∑ σ, magnitudes u σ = 0 := by
  have hn (σ : F →+* ℂ) (_ : σ ∈ Finset.univ) : ‖σ (unitVal u)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr (unitVal_ne u))
  simp only [magnitudes,logMag,← Complex.ofReal_sum, ← Real.log_prod hn, ← norm_prod]
  rcases prod_images (K := ℂ) u with h | h <;> simp [h]

lemma magnitudes_squares (u : (𝓞 F)ˣ) :
    ∑ σ, (magnitudes u σ)^2 = (lengthSq u : ℂ) := by
  simp [lengthSq, magnitudes, logMag]

end TruthMines.UnitLengths
