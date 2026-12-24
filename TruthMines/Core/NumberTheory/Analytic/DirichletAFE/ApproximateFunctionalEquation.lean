module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.CompletedContour
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Weight
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Smooth approximate functional equation for powers of primitive Dirichlet L-functions

For every native primitive character of positive conductor, every point
strictly between the lines Re s = 0 and Re s = 1, and every natural power,
the L-function power is an exact sum of two absolutely convergent smoothed
Dirichlet series in the symmetric balancing-parameter-one form. The conductor and archimedean factor are the native
normalized factors. The even test kernel removes the possible poles in
conductor one. Uniform bounds for the smooth weight at the analytic conductor
length are proved in Weight.

See Iwaniec and Kowalski, *Analytic Number Theory*, §5.2, for the classical
contour-shift approximate functional equation. Young, *The fourth moment of
Dirichlet L-functions*, Annals of Mathematics 173 (2011), §2, illustrates
related smooth weights in the mixed shifted fourth-moment setting.
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic.DirichletAFE

open Complex DirichletCharacter MeasureTheory

variable {q:ℕ} [NeZero q]

/-- Dirichlet convolution power of the actual native character. -/
noncomputable def powerCoefficients (χ:DirichletCharacter ℂ q) (k:ℕ) : ArithmeticFunction ℂ :=
  (toArithmeticFunction (fun n:ℕ=>χ n))^k

/-- The absolutely convergent native Dirichlet series of the convolution power,
on the entire half-plane Re z > 1. -/
theorem hasSum_powerCoefficients (χ:DirichletCharacter ℂ q) (k:ℕ) {z:ℂ} (hz:1<z.re) :
    LSeriesHasSum (fun n=>powerCoefficients χ k n) z ((LFunction χ z)^k) := by
  have hχ : LSeriesHasSum (fun n=>toArithmeticFunction (fun n:ℕ=>χ n) n)
      z (LFunction χ z) := by
    rw [LFunction_eq_LSeries χ hz]
    exact (LSeriesHasSum_congr z _ (fun {n} hn=>(χ.apply_eq_toArithmeticFunction_apply hn).symm)).mpr
      (LSeriesSummable_of_one_lt_re χ hz).LSeriesHasSum
  induction k with
  | zero =>
    have he : (fun n=>powerCoefficients χ 0 n)=LSeries.delta := by
      funext n; simp [powerCoefficients,ArithmeticFunction.one_apply,LSeries.delta]
    rw [he,pow_zero,LSeriesHasSum]
    change HasSum (fun n=>LSeries.term LSeries.delta z n) 1
    simp_rw [LSeries.term_delta]
    exact hasSum_ite_eq (1:ℕ) (1:ℂ)
  | succ k ih =>
    have he : powerCoefficients χ (k+1)=powerCoefficients χ k*toArithmeticFunction (fun n:ℕ=>χ n) :=
      pow_succ _ _
    rw [he,pow_succ]
    exact ArithmeticFunction.LSeriesHasSum_mul (f:=powerCoefficients χ k)
      (g:=toArithmeticFunction (fun n:ℕ=>χ n)) ih hχ

/-- A summand of the smoothed Dirichlet series, including the actual coefficient,
the complex power of n, and the Mellin weight. -/
noncomputable def smoothTerm (χ:DirichletCharacter ℂ q) (s:ℂ) (k n:ℕ) : ℂ :=
  LSeries.term (fun n=>powerCoefficients χ k n) s n*smoothWeight χ s k n

omit [NeZero q] in
theorem smoothTerm_eq (χ:DirichletCharacter ℂ q) (s:ℂ) (k n:ℕ) :
    smoothTerm χ s k n=powerCoefficients χ k n*(n:ℂ)^(-s)*smoothWeight χ s k n := by
  rw [smoothTerm,LSeries.term_def₀ ArithmeticFunction.map_zero]

/-- Expanding the right completed contour gives an absolutely convergent
smooth Dirichlet series. The exchange of the series with the Bochner
integral uses an integrable majorant and native absolute L-series summability. -/
theorem hasSum_smoothTerm {χ:DirichletCharacter ℂ q} {s:ℂ} (hs:0<s.re) (hs':s.re<1) (k:ℕ) :
    HasSum (smoothTerm χ s k)
      (verticalIntegral (fun w=>testKernel s k w*(normalizedCompletion χ (s+w))^k/w) 1/
        (archFactor χ s)^k) := by
  let δ:ℝ:=min s.re (1-s.re)
  have hδ:0<δ := lt_min hs (by linarith)
  have hδ1:δ≤1/2 := by dsimp [δ]; linarith [min_le_left s.re (1-s.re),min_le_right s.re (1-s.re)]
  have hsa:δ≤s.re := min_le_left _ _
  have hsb:s.re≤1-δ := by dsimp [δ]; linarith [min_le_right s.re (1-s.re)]
  obtain ⟨C,hC,hweight⟩:=weightLine_bound (c:=1) hδ hδ1 one_ne_zero (by linarith) k
  let H : ℝ→ℂ := fun t=>weightKernel χ s k 1 ((((1:ℝ):ℂ)+(t:ℂ)*I))/(((1:ℝ):ℂ)+(t:ℂ)*I)
  have hI : Integrable H := (hweight χ s 1 hsa hsb one_pos).1
  let coeff:ℕ→ℂ:=fun n=>powerCoefficients χ k n
  let F : ℕ→ℝ→ℂ := fun n t=>H t*LSeries.term coeff (s+(((1:ℝ):ℂ)+(t:ℂ)*I)) n
  have hright (t:ℝ) : 1<(s+(((1:ℝ):ℂ)+(t:ℂ)*I)).re := by
    simp; linarith
  have hnorm (n:ℕ) (t:ℝ) : ‖F n t‖=‖LSeries.term coeff (s+1) n‖*‖H t‖ := by
    have he : ‖LSeries.term coeff (s+(((1:ℝ):ℂ)+(t:ℂ)*I)) n‖=‖LSeries.term coeff (s+1) n‖ := by
      simp [LSeries.norm_term_eq]
    unfold F
    rw [norm_mul,he,mul_comm]
  have hcont (n:ℕ) : Continuous (fun t:ℝ=>LSeries.term coeff (s+(((1:ℝ):ℂ)+(t:ℂ)*I)) n) := by
    by_cases hn:n=0
    · subst n; simp only [LSeries.term_zero]; exact continuous_const
    · simp_rw [LSeries.term_def₀ (show coeff 0=0 from ArithmeticFunction.map_zero)]
      apply continuous_const.mul
      have hn' : (n:ℂ)≠0 := by exact_mod_cast hn
      have ht : Continuous (fun t:ℝ=>-(s+(((1:ℝ):ℂ)+(t:ℂ)*I))) := by fun_prop
      exact ht.const_cpow (Or.inl hn')
  have hFint (n:ℕ) : Integrable (F n) :=
    ((hI.norm).const_mul ‖LSeries.term coeff (s+1) n‖).mono'
      (hI.aestronglyMeasurable.mul (hcont n).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t=>(hnorm n t).le)
  have hsum : Summable (fun n=>‖LSeries.term coeff (s+1) n‖) :=
    (hasSum_powerCoefficients χ k (z:=s+1) (by simp; linarith)).summable.norm
  have hFsum : Summable (fun n=>∫ t:ℝ,‖F n t‖) := by
    simp_rw [hnorm,integral_const_mul]
    exact hsum.mul_right (∫ t:ℝ,‖H t‖)
  have htotal (t:ℝ) : (∑' n,F n t)=H t*(LFunction χ (s+(((1:ℝ):ℂ)+(t:ℂ)*I)))^k := by
    unfold F
    rw [tsum_mul_left]
    exact congrArg (H t*·) (hasSum_powerCoefficients χ k (hright t)).tsum_eq
  have hsumI := hasSum_integral_of_summable_integral_norm hFint hFsum
  simp_rw [htotal] at hsumI
  let N:ℂ:=(2*(Real.pi:ℂ))⁻¹
  have hsumI' := hsumI.mul_left N
  have hsplit (n:ℕ) (t:ℝ) : F n t=
      LSeries.term coeff s n*(weightKernel χ s k n ((((1:ℝ):ℂ)+(t:ℂ)*I))/(((1:ℝ):ℂ)+(t:ℂ)*I)) := by
    by_cases hn:n=0
    · subst n; simp [F]
    unfold F H weightKernel
    simp_rw [LSeries.term_def₀ (show coeff 0=0 from ArithmeticFunction.map_zero)]
    have hn' : (n:ℂ)≠0 := by exact_mod_cast hn
    rw [show -(s+(((1:ℝ):ℂ)+(t:ℂ)*I))=-s+(-(((1:ℝ):ℂ)+(t:ℂ)*I)) by ring,
      cpow_add _ _ hn',Complex.ofReal_one,one_cpow,mul_one]
    push_cast
    ring
  have hterm (n:ℕ) : N*(∫ t:ℝ,F n t)=smoothTerm χ s k n := by
    simp_rw [hsplit]
    rw [integral_const_mul,smoothTerm_eq,smoothWeight,verticalIntegral,
      LSeries.term_def₀ (show coeff 0=0 from ArithmeticFunction.map_zero)]
    unfold N coeff
    ring
  have heq (t:ℝ) : H t*(LFunction χ (s+(((1:ℝ):ℂ)+(t:ℂ)*I)))^k=
      (testKernel s k ((((1:ℝ):ℂ)+(t:ℂ)*I))*(normalizedCompletion χ (s+(((1:ℝ):ℂ)+(t:ℂ)*I)))^k/
        (((1:ℝ):ℂ)+(t:ℂ)*I))/(archFactor χ s)^k := by
    unfold H weightKernel
    have hpow : (((1:ℝ):ℂ))^(-(((1:ℝ):ℂ)+(t:ℂ)*I))=1 := by simp
    rw [hpow,mul_one,normalizedCompletion_eq χ (lt_trans zero_lt_one (hright t)),mul_pow,div_pow]
    ring
  have hrhs : N*(∫ t:ℝ,H t*(LFunction χ (s+(((1:ℝ):ℂ)+(t:ℂ)*I)))^k)=
      verticalIntegral (fun w=>testKernel s k w*(normalizedCompletion χ (s+w))^k/w) 1/
        (archFactor χ s)^k := by
    simp_rw [heq,div_eq_mul_inv]
    rw [integral_mul_const,verticalIntegral]
    unfold N
    ring
  simpa only [hterm,hrhs] using hsumI'

/-- **Smooth approximate functional equation for every natural power of every
primitive Dirichlet L-function**, including conductor one.

Both series are absolutely summable. The dual character and the multiplier
are exactly those of the native functional equation; at Re s = 1/2 that
multiplier has norm one. The uniform analytic-conductor estimates on the
weights, to every positive decay order, are in smoothWeight_bounds. -/
theorem smooth_approximate_functional_equation {χ:DirichletCharacter ℂ q} (hχ:χ.IsPrimitive)
    {s:ℂ} (hs:0<s.re) (hs':s.re<1) (k:ℕ) :
    Summable (fun n=>‖smoothTerm χ s k n‖) ∧
    Summable (fun n=>‖smoothTerm χ⁻¹ (1-s) k n‖) ∧
    (LFunction χ s)^k =
      (∑' n:ℕ,smoothTerm χ s k n)+(dualMultiplier χ s)^k*(∑' n:ℕ,smoothTerm χ⁻¹ (1-s) k n) := by
  have ht:0<(1-s).re := by simp; linarith
  have ht':(1-s).re<1 := by simp; linarith
  have hsum := hasSum_smoothTerm (χ:=χ) hs hs' k
  have hdual := hasSum_smoothTerm (χ:=χ⁻¹) ht ht' k
  refine ⟨hsum.summable.norm,hdual.summable.norm,?_⟩
  have h0 : (archFactor χ s)^k≠0 := pow_ne_zero _ (archFactor_ne_zero χ hs)
  have h1 : (archFactor χ⁻¹ (1-s))^k≠0 := pow_ne_zero _ (archFactor_ne_zero χ⁻¹ ht)
  have he := completed_two_contour hχ hs hs' k
  have e1 := (eq_div_iff h0).mp hsum.tsum_eq
  have e2 := (eq_div_iff h1).mp hdual.tsum_eq
  rw [← e1,← e2,normalizedCompletion_eq χ hs,mul_pow] at he
  apply mul_left_cancel₀ h0
  rw [he,dualMultiplier,div_pow,mul_pow]
  field_simp [h0,archFactor_ne_zero χ hs]

end TruthMines.Core.NumberTheory.Analytic.DirichletAFE
