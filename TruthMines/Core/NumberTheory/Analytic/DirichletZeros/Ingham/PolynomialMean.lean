module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.MollifiedRiesz
public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.Hybrid
public import TruthMines.Core.NumberTheory.Analytic.DirichletMoments.DivisorEnergy

/-!
# Hybrid mean-square input for the zero detector

The detector polynomials and their derivatives have true coefficients
independent of the character. The large sieve therefore applies to
all primitive conductors simultaneously. The relevant energy follows
from the harmonic divisor-square estimate because all retained
indices exceed the hybrid scale.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter Finset MeasureTheory
open scoped Classical

/-- A finite Dirichlet polynomial with coefficients independent of
the character. -/
noncomputable def inghamPolynomial {q:ℕ} (χ:DirichletCharacter ℂ q)
    (N:ℕ) (a:ℕ→ℂ) (s:ℂ) : ℂ :=
  ∑ n∈Icc 1 N,a n*χ (n:ZMod q)*(n:ℂ)^(-s)

theorem hasDerivAt_inghamPolynomial {q:ℕ} (χ:DirichletCharacter ℂ q)
    (N:ℕ) (a:ℕ→ℂ) (s:ℂ) :
    HasDerivAt (inghamPolynomial χ N a)
      (inghamPolynomial χ N (fun n=>a n*(-(Real.log n:ℂ))) s) s := by
  unfold inghamPolynomial
  apply HasDerivAt.fun_sum
  intro n hn
  have hn0 : (0:ℝ)<n := by exact_mod_cast (mem_Icc.mp hn).1
  have hn' : (n:ℂ)≠0 := by exact_mod_cast (show 0<n from Nat.zero_lt_one.trans_le (mem_Icc.mp hn).1).ne'
  simp_rw [cpow_def_of_ne_zero hn']
  have he : HasDerivAt (fun z:ℂ=>Complex.exp (log (n:ℂ)*(-z)))
      (Complex.exp (log (n:ℂ) * (-s)) * (-log (n:ℂ))) s := by
    have h := ((hasDerivAt_id s).neg.const_mul (log (n:ℂ))).cexp
    simpa using h
  have hlog : log (n:ℂ)=(Real.log n:ℂ) := by
    rw [← Complex.ofReal_natCast,Complex.ofReal_log hn0.le]
  rw [← hlog]
  convert he.const_mul (a n*χ (n:ZMod q)) using 1
  ring

theorem continuous_inghamPolynomial {q:ℕ} (χ:DirichletCharacter ℂ q)
    (N:ℕ) (a:ℕ→ℂ) : Continuous (inghamPolynomial χ N a) :=
  continuous_iff_continuousAt.mpr fun s=>(hasDerivAt_inghamPolynomial χ N a s).continuousAt

/-- Coefficients of the Riesz tails: their support starts strictly
after the mollifier length. -/
noncomputable def inghamTailCoeff (X:ℕ) (Y:ℝ) (k n:ℕ) : ℂ :=
  if X<n then mollifiedCoefficient X n*((max (1-(n:ℝ)/Y) 0)^k:ℝ) else 0

theorem mollifiedRieszTail_eq_polynomial {q:ℕ} (χ:DirichletCharacter ℂ q)
    {X:ℕ} (hX:1≤X) (Y:ℝ) (k:ℕ) (s:ℂ) :
    mollifiedRieszTail χ X Y k s=inghamPolynomial χ ⌊Y⌋₊ (inghamTailCoeff X Y k) s := by
  unfold mollifiedRieszTail inghamPolynomial inghamTailCoeff
  have he : Ioc X ⌊Y⌋₊=(Icc 1 ⌊Y⌋₊).filter (fun n=>X<n) := by
    ext n; simp only [mem_Ioc,mem_filter,mem_Icc]; omega
  rw [he,sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hn:X<n
  · simp [hn]; ring
  · simp [hn]

theorem norm_inghamTailCoeff_le (X:ℕ) {Y:ℝ} (hY:0<Y) (k n:ℕ) :
    ‖inghamTailCoeff X Y k n‖≤n.divisors.card := by
  by_cases h:X<n
  · have hw : 0≤max (1-(n:ℝ)/Y) 0 := le_max_right _ _
    have hw1 : max (1-(n:ℝ)/Y) 0≤1 := max_le (sub_le_self _ (by positivity)) zero_le_one
    rw [inghamTailCoeff,ite_eq_left h,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hw hw1)).trans
      (norm_mollifiedCoefficient_le X n)
  · simp [inghamTailCoeff,h]

/-- The standard primitive-conductor weight is at least one for positive levels. -/
theorem ingham_conductor_weight_ge_one {q:ℕ} (hq:1≤q) : (1:ℝ)≤(q:ℝ)/q.totient := by
  rw [le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr (Nat.zero_lt_one.trans_le hq)),one_mul]
  exact_mod_cast Nat.totient_le q

/-- The unweighted primitive hybrid mean for an actual complex
Dirichlet polynomial on a vertical line. -/
theorem exists_ingham_polynomial_mean :
    ∃ C:ℝ,0<C ∧ ∀ (N Q:ℕ),1≤Q→∀ T:ℝ,1≤T→∀ (a:ℕ→ℂ) (x:ℝ),
      (∑ q∈Icc 1 Q,∑ χ:DirichletCharacter ℂ q with χ.IsPrimitive,
        ∫ t in Set.Icc (-T) T,‖inghamPolynomial χ N a ((x:ℂ)+(t:ℂ)*I)‖^2)≤
        C*(∑ n∈Icc 1 N,((n:ℝ)+(Q:ℝ)^2*T)*‖a n‖^2*(n:ℝ)^(-2*x)) := by
  obtain ⟨C,hC,hmean⟩ := LargeSieve.hybrid_multiplicative_large_sieve
  refine ⟨C,hC,?_⟩
  intro N Q hQ T hT a x
  let b (n:ℕ):ℂ := a n*(n:ℂ)^(-(x:ℂ))
  have he (q:ℕ) (χ:DirichletCharacter ℂ q) (t:ℝ) :
      inghamPolynomial χ N a ((x:ℂ)+(t:ℂ)*I)=
        ∑ n∈Icc 1 N,b n*χ (n:ZMod q)*(n:ℂ)^(-(t:ℂ)*I) := by
    unfold inghamPolynomial b
    apply sum_congr rfl
    intro n hn
    have hn' : (n:ℂ)≠0 := by
      exact_mod_cast (show n≠0 by have:=(mem_Icc.mp hn).1; omega)
    rw [neg_add,cpow_add _ _ hn',neg_mul]
    ring
  have hb : (∑ n∈Icc 1 N,((n:ℝ)+(Q:ℝ)^2*T)*‖b n‖^2)=
      ∑ n∈Icc 1 N,((n:ℝ)+(Q:ℝ)^2*T)*‖a n‖^2*(n:ℝ)^(-2*x) := by
    apply sum_congr rfl
    intro n hn
    have hn0 : (0:ℝ)<n := by exact_mod_cast Nat.zero_lt_one.trans_le (mem_Icc.mp hn).1
    unfold b
    rw [norm_mul,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hn0,neg_re,ofReal_re,
      mul_pow,← Real.rpow_two ((n:ℝ)^(-x)),← Real.rpow_mul hn0.le,show -x*2= -2*x by ring]
    ring
  calc
    _ ≤ ∑ q∈Icc 1 Q,((q:ℝ)/q.totient)*
        ∑ χ:DirichletCharacter ℂ q with χ.IsPrimitive,
          ∫ t in Set.Icc (-T) T,‖∑ n∈Icc 1 N,b n*χ (n:ZMod q)*(n:ℂ)^(-(t:ℂ)*I)‖^2 := by
      refine sum_le_sum fun q hq=>?_
      simp_rw [he]
      exact le_mul_of_one_le_left (sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _) (ingham_conductor_weight_ge_one (mem_Icc.mp hq).1)
    _ ≤ _ := hmean N Q hQ T hT b
    _ = _ := by rw [hb]

/-- The harmonic divisor estimate controls the large-sieve energy of
either Riesz polynomial simultaneously throughout the critical strip.
No dyadic cutoff or endpoint loss is necessary. -/
theorem ingham_tail_energy {X:ℕ} {B Y σ x:ℝ} (hXB:B≤X) (hY:1≤Y)
    (hσ1:σ≤1) (hx:σ≤x) (k j:ℕ) :
    (∑ n∈Icc 1 ⌊Y⌋₊,((n:ℝ)+B)*‖inghamTailCoeff X Y k n*(-(Real.log n:ℂ))^j‖^2*
      (n:ℝ)^(-2*x))≤
      4*(1+Real.log Y)^4*Y^(2-2*σ)*(Real.log Y)^(2*j) := by
  have hN:0<⌊Y⌋₊ := Nat.zero_lt_one.trans_le (Nat.le_floor (by exact_mod_cast hY))
  have hlogY : 0≤Real.log Y := Real.log_nonneg hY
  let C:=2*Y^(2-2*σ)*(Real.log Y)^(2*j)
  have hC:0≤C := by unfold C; positivity
  have hterm (n:ℕ) (hn:n∈Icc 1 ⌊Y⌋₊) :
      ((n:ℝ)+B)*‖inghamTailCoeff X Y k n*(-(Real.log n:ℂ))^j‖^2*(n:ℝ)^(-2*x)≤
        C*((n.divisors.card:ℝ)^2/n) := by
    by_cases hnX:X<n
    · have hn1 : (1:ℝ)≤n := by exact_mod_cast (mem_Icc.mp hn).1
      have hn0 : (0:ℝ)<n := by linarith
      have hnY : (n:ℝ)≤Y := (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hn).2
      have hBn : B≤n := hXB.trans (by exact_mod_cast hnX.le)
      have hlogn := Real.log_nonneg hn1
      have hlognY := Real.log_le_log hn0 hnY
      have hp : (n:ℝ)^(-2*x)≤(n:ℝ)^(-2*σ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have hpow : (n:ℝ)^(2-2*σ)≤Y^(2-2*σ) :=
        Real.rpow_le_rpow hn0.le hnY (by linarith)
      rw [norm_mul,norm_pow,norm_neg,Complex.norm_real,Real.norm_of_nonneg hlogn,mul_pow,← pow_mul,Nat.mul_comm j 2]
      calc
        _ ≤ (2*(n:ℝ))*((n.divisors.card:ℝ)^2*(Real.log Y)^(2*j))*(n:ℝ)^(-2*σ) := by
          have h := norm_inghamTailCoeff_le X (by linarith : 0<Y) k n
          gcongr
          linarith
        _ = (2*(n:ℝ)^(2-2*σ)*(Real.log Y)^(2*j))*((n.divisors.card:ℝ)^2/n) := by
          rw [show (2-2*σ:ℝ)=(-2*σ)+2 by ring,Real.rpow_add hn0,Real.rpow_two]
          field_simp
        _ ≤ _ := by unfold C; gcongr
    · simp only [inghamTailCoeff,ite_eq_right hnX,zero_mul,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero]
      positivity
  calc
    _ ≤ ∑ n∈Icc 1 ⌊Y⌋₊,C*((n.divisors.card:ℝ)^2/n) := sum_le_sum hterm
    _ ≤ C*(2*(1+Real.log (⌊Y⌋₊:ℕ))^4) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (DirichletMoments.harmonic_divisor_square_le hN) hC
    _ ≤ _ := by
      have hN1 : (1:ℝ)≤⌊Y⌋₊ := by exact_mod_cast hN
      have hNY : (⌊Y⌋₊:ℕ)≤Y := Nat.floor_le (by linarith)
      have hlog := Real.log_le_log (by positivity : (0:ℝ)<⌊Y⌋₊) hNY
      calc
        _ ≤ C*(2*(1+Real.log Y)^4) := by
          gcongr
        _ = _ := by unfold C; ring

end TruthMines.Core.NumberTheory.Analytic
