module

public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The native Möbius mollifier and its convolution coefficients

The finite mollifier and the Dirichlet series of its product with the
actual L-function use Mathlib's Möbius function and native characters.
The coefficients are exactly the truncated divisor sum of Möbius; they
cancel up to the mollifier length.
-/

@[expose] public section

open Complex Finset ArithmeticFunction DirichletCharacter

namespace TruthMines.Core.NumberTheory.Analytic

/-- Coefficients of the product of L(s,χ) with the length-X Möbius mollifier,
before multiplication by χ(n). -/
noncomputable def mollifiedCoefficient (X n : ℕ) : ℂ :=
  ∑ d∈n.divisors with d≤X,(ArithmeticFunction.moebius d:ℂ)

/-- The actual Möbius Dirichlet polynomial, with native characters. -/
noncomputable def moebiusMollifier {q:ℕ} (χ:DirichletCharacter ℂ q) (X:ℕ) (s:ℂ) : ℂ :=
  ∑ n∈Icc 1 X,(ArithmeticFunction.moebius n:ℂ)*χ (n:ZMod q)*(n:ℂ)^(-s)

@[simp] theorem mollifiedCoefficient_zero (X:ℕ) : mollifiedCoefficient X 0=0 := by
  simp [mollifiedCoefficient]

theorem mollifiedCoefficient_one {X:ℕ} (hX:1≤X) : mollifiedCoefficient X 1=1 := by
  simp [mollifiedCoefficient,Finset.filter_singleton, hX]

theorem mollifiedCoefficient_small {X n:ℕ} (hn:1<n) (hnX:n≤X) :
    mollifiedCoefficient X n=0 := by
  classical
  have hfilter : n.divisors.filter (fun d=>d≤X)=n.divisors :=
    filter_true_of_mem fun d hd=>(Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)).trans hnX
  rw [mollifiedCoefficient,hfilter]
  have h := congrArg (fun f:ArithmeticFunction ℂ=>f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R:=ℂ))
  change (((ArithmeticFunction.moebius:ArithmeticFunction ℂ)*ArithmeticFunction.zeta) n)=
    (1:ArithmeticFunction ℂ) n at h
  rw [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply,ite_eq_right (by omega : n≠1)] at h
  simpa only [ArithmeticFunction.intCoe_apply] using h

/-- The native Möbius coefficients have complex norm at most one. -/
theorem ingham_norm_moebius_complex_le (n:ℕ) : ‖(ArithmeticFunction.moebius n:ℂ)‖≤1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n)

theorem norm_mollifiedCoefficient_le (X n:ℕ) : ‖mollifiedCoefficient X n‖≤(n.divisors.card:ℝ) := by
  unfold mollifiedCoefficient
  calc
    _ ≤ ∑ d∈n.divisors with d≤X,‖(ArithmeticFunction.moebius d:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _d∈n.divisors with _d≤X,(1:ℝ) := sum_le_sum fun d _=>ingham_norm_moebius_complex_le d
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast card_filter_le (s:=n.divisors) (p:=fun d=>d≤X)

/-- The finite mollifier is holomorphic on the whole complex plane. -/
theorem differentiable_moebiusMollifier {q:ℕ} (χ:DirichletCharacter ℂ q) (X:ℕ) :
    Differentiable ℂ (moebiusMollifier χ X) := by
  unfold moebiusMollifier
  apply Differentiable.fun_sum
  intro n hn
  have hn0 : (n:ℂ)≠0 := by exact_mod_cast (show n≠0 by have := mem_Icc.mp hn; omega)
  simp_rw [Complex.cpow_def_of_ne_zero hn0]
  fun_prop

/-- Trivial coefficient bound on the nonnegative real half-plane. -/
theorem norm_moebiusMollifier_le {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    (X:ℕ) {s:ℂ} (hs:0≤s.re) : ‖moebiusMollifier χ X s‖≤X := by
  unfold moebiusMollifier
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n∈Icc 1 X,(1:ℝ) := by
      refine sum_le_sum fun n hn=>?_
      have hn1 : (1:ℝ)≤n := by exact_mod_cast (mem_Icc.mp hn).1
      have hn0 : (0:ℝ)<n := by linarith
      have hp : ‖(n:ℂ)^(-s)‖≤1 := by
        rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hn0,Complex.neg_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
      rw [norm_mul,norm_mul]
      exact (mul_le_mul (mul_le_mul (ingham_norm_moebius_complex_le n) (χ.norm_le_one _) (norm_nonneg _) (by norm_num))
        hp (norm_nonneg _) (by positivity)).trans_eq (by norm_num)
    _ = _ := by simp [Nat.card_Icc]

private noncomputable def moebiusCharacterTruncation {q:ℕ} (χ:DirichletCharacter ℂ q) (X:ℕ) :
    ArithmeticFunction ℂ :=
  toArithmeticFunction (fun n:ℕ=>if n≤X then (ArithmeticFunction.moebius n:ℂ)*χ (n:ZMod q) else 0)

private theorem moebiusCharacterTruncation_apply {q:ℕ} (χ:DirichletCharacter ℂ q) (X n:ℕ) :
    moebiusCharacterTruncation χ X n =
      if n≤X then (ArithmeticFunction.moebius n:ℂ)*χ (n:ZMod q) else 0 := by
  by_cases hn:n=0
  · subst n; simp [moebiusCharacterTruncation]
  · simp [moebiusCharacterTruncation,toArithmeticFunction,hn]

private theorem hasSum_moebiusMollifier {q:ℕ} (χ:DirichletCharacter ℂ q) (X:ℕ) (s:ℂ) :
    LSeriesHasSum (moebiusCharacterTruncation χ X) s (moebiusMollifier χ X s) := by
  have hfin (n:ℕ) (hn:n∉Icc 1 X) :
      LSeries.term (moebiusCharacterTruncation χ X) s n=0 := by
    by_cases h0:n=0
    · simp [h0]
    · have hX : ¬n≤X := by intro h; exact hn (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h0,h⟩)
      rw [LSeries.term_def₀ ArithmeticFunction.map_zero,moebiusCharacterTruncation_apply,ite_eq_right hX,zero_mul]
  have h : HasSum (LSeries.term (moebiusCharacterTruncation χ X) s)
      (∑ n∈Icc 1 X,LSeries.term (moebiusCharacterTruncation χ X) s n) :=
    hasSum_sum_of_ne_finset_zero hfin
  have he : ∑ n∈Icc 1 X,LSeries.term (moebiusCharacterTruncation χ X) s n=moebiusMollifier χ X s := by
    exact sum_congr rfl fun n hn=>by
      rw [LSeries.term_def₀ ArithmeticFunction.map_zero,moebiusCharacterTruncation_apply,ite_eq_left (mem_Icc.mp hn).2]
  rw [LSeriesHasSum,← he]
  exact h

/-- The absolutely convergent mollified L-series has the stated truncated
Möbius divisor coefficients. -/
theorem hasSum_mollifiedLFunction {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (X:ℕ)
    {s:ℂ} (hs:1<s.re) :
    LSeriesHasSum (fun n:ℕ=>χ (n:ZMod q)*mollifiedCoefficient X n) s
      (LFunction χ s*moebiusMollifier χ X s) := by
  let F : ArithmeticFunction ℂ := toArithmeticFunction (fun n:ℕ=>χ (n:ZMod q))
  let G := moebiusCharacterTruncation χ X
  have hF : LSeriesHasSum F s (LFunction χ s) := by
    rw [LFunction_eq_LSeries χ hs]
    exact (LSeriesHasSum_congr s _ (fun {n} hn=>(χ.apply_eq_toArithmeticFunction_apply hn).symm)).mpr
      (LSeriesSummable_of_one_lt_re χ hs).LSeriesHasSum
  have hG : LSeriesHasSum G s (moebiusMollifier χ X s) := hasSum_moebiusMollifier χ X s
  have he : (fun n=>(F*G) n)=fun n:ℕ=>χ (n:ZMod q)*mollifiedCoefficient X n := by
    funext n
    rw [ArithmeticFunction.mul_apply,← Nat.map_div_left_divisors,sum_map,mollifiedCoefficient,sum_filter,mul_sum]
    refine sum_congr rfl fun d hd=>?_
    have hnd := Nat.mem_divisors.mp hd
    have hd0 : d≠0 := (Nat.pos_of_dvd_of_pos hnd.1 (Nat.pos_of_ne_zero hnd.2)).ne'
    have hdiv0 : n/d≠0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hnd.2) hnd.1)
      (Nat.pos_of_ne_zero hd0)).ne'
    change F (n/d)*G d=χ (n:ZMod q)*(if d≤X then (ArithmeticFunction.moebius d:ℂ) else 0)
    unfold F G
    rw [← χ.apply_eq_toArithmeticFunction_apply hdiv0,moebiusCharacterTruncation_apply]
    by_cases hh:d≤X
    · rw [ite_eq_left hh,ite_eq_left hh]
      rw [show χ ((n/d:ℕ):ZMod q)*((ArithmeticFunction.moebius d:ℂ)*χ (d:ZMod q)) =
        χ ((n/d:ℕ):ZMod q)*χ (d:ZMod q)*(ArithmeticFunction.moebius d:ℂ) by ring,
        ← map_mul,← Nat.cast_mul,Nat.div_mul_cancel hnd.1]
    · simp [hh]
  rw [← he]
  exact ArithmeticFunction.LSeriesHasSum_mul (f:=F) (g:=G) hF hG

end TruthMines.Core.NumberTheory.Analytic
