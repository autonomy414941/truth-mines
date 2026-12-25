module

public import TruthMines.Core.NumberTheory.Analytic.DirichletMoments.MellinMean
public import TruthMines.Core.NumberTheory.Analytic.DirichletMoments.DivisorEnergy

/-!
# Native L-square coefficients on finite Mellin blocks

These identities separate the genuine smooth AFE weight on any admissible
line from the native Dirichlet polynomial. Their mean-square majorants
will allow the short and long portions of the fourth moment to be bounded
at the correct conductor length.
-/

@[expose] public section

open Complex Finset MeasureTheory Filter

namespace TruthMines.Core.NumberTheory.Analytic.DirichletMoments

open DirichletAFE

/-- The unsmoothed block of the native coefficient series for L(s,χ)². -/
noncomputable def squareBlock {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (S : Finset ℕ) : ℂ :=
  ∑ n ∈ S, powerCoefficients χ 2 n * (n : ℂ)^(-s)

/-- The same block with the genuine weight integrated at abscissa c,
including the residue-subtracted weight when c is negative. -/
noncomputable def lineSquareBlock {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (c : ℝ) (S : Finset ℕ) : ℂ :=
  ∑ n ∈ S, powerCoefficients χ 2 n * (n : ℂ)^(-s) *
    verticalIntegral (fun w => weightKernel χ s 2 n w/w) c

/-- The coefficient energy of a finite L-square block. -/
noncomputable def squareBlockEnergy (σ : ℝ) (S : Finset ℕ) : ℝ :=
  ∑ n ∈ S, ((n.divisors.card : ℝ) * (n : ℝ)^(-σ))^2

private theorem square_term_at {q : ℕ} (χ : DirichletCharacter ℂ q)
    {n : ℕ} (hn : 0 < n) (σ t : ℝ) :
    powerCoefficients χ 2 n * (n : ℂ)^(-((σ:ℂ)+(t:ℂ)*I)) =
      (((n.divisors.card : ℝ)*(n:ℝ)^(-σ) : ℝ) : ℂ) * χ (n : ZMod q) *
        exp ((-(Real.log n) : ℝ) * I * (t:ℂ)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnR : (0 : ℝ) ≤ n := by positivity
  have he : -((σ:ℂ)+(t:ℂ)*I) = ((-σ:ℝ):ℂ)+(-(t:ℂ)*I) := by push_cast; ring
  rw [powerCoefficients_two, he, cpow_add _ _ hn0,
    show (n : ℂ)=((n:ℝ):ℂ) by exact ofReal_natCast n |>.symm,
    ← Complex.ofReal_cpow hnR, cpow_def_of_ne_zero (by simpa using hn0),
    ← Complex.ofReal_log hnR]
  have harg : ((Real.log n : ℝ) : ℂ)*(-(t:ℂ)*I) =
      ((-(Real.log n) : ℝ) : ℂ)*I*(t:ℂ) := by push_cast; ring
  rw [harg]
  push_cast
  ring

/-- Continuity of the finite native coefficient block on each vertical line. -/
theorem continuous_squareBlock {q : ℕ} (χ:DirichletCharacter ℂ q) (σ:ℝ)
    (S:Finset ℕ) (hS:∀ n∈S,0<n) :
    Continuous (fun t:ℝ=>squareBlock χ ((σ:ℂ)+(t:ℂ)*I) S) := by
  have he (t:ℝ) : squareBlock χ ((σ:ℂ)+(t:ℂ)*I) S =
      ∑ n∈S, (((n.divisors.card:ℝ)*(n:ℝ)^(-σ):ℝ):ℂ)*χ (n:ZMod q)*
        exp ((-(Real.log n):ℝ)*I*(t:ℂ)) := by
    exact sum_congr rfl fun n hn=>square_term_at χ (hS n hn) σ t
  simp_rw [he]
  fun_prop

open Classical in
/-- The unsmoothed native square block inherits the sharp fixed-conductor
polynomial mean-square bound. -/
theorem squareBlock_mean_square_le {q : ℕ} [NeZero q] {M : ℕ}
    (hM : 0 < M) (S : Finset ℕ) (hS : S ⊆ Icc 1 M) (σ : ℝ)
    {U : ℝ} (hU : 0 ≤ U) :
    (∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
      ∫ t in Set.Icc (-U) U, ‖squareBlock χ ((σ:ℂ)+(t:ℂ)*I) S‖^2) ≤
      (q.totient : ℝ)*(2*U+2*Real.pi*M/q)*squareBlockEnergy σ S := by
  let a (n : ℕ) : ℂ := (((n.divisors.card : ℝ)*(n:ℝ)^(-σ) : ℝ):ℂ)
  have ha (n : ℕ) : ‖a n‖ = (n.divisors.card : ℝ)*(n:ℝ)^(-σ) := by
    unfold a
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hpoly (χ : DirichletCharacter ℂ q) (t : ℝ) :
      squareBlock χ ((σ:ℂ)+(t:ℂ)*I) S =
        ∑ n ∈ S, a n*χ (n:ZMod q)*exp ((-(Real.log n) : ℝ)*I*(t:ℂ)) := by
    unfold squareBlock a
    exact sum_congr rfl fun n hn => square_term_at χ (mem_Icc.mp (hS hn)).1 σ t
  simp_rw [hpoly]
  simpa only [add_zero,ha,squareBlockEnergy] using dirichlet_polynomial_mean_square_le hM S hS a hU 0

private theorem lineBlock_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1/4 ≤ σ) (hσ' : σ ≤ 3/4) (t : ℝ) {c : ℝ} (hc : c ≠ 0)
    (ha : 0 < 1/4+c) {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n) :
    let s : ℂ := (σ:ℂ)+(t:ℂ)*I
    let K (v : ℝ) := weightKernel χ s 2 1 ((c:ℂ)+(v:ℂ)*I)/((c:ℂ)+(v:ℂ)*I)
    let P (v : ℝ) := ∑ n ∈ S, (((n.divisors.card : ℝ)*(n:ℝ)^(-(σ+c)) : ℝ):ℂ)*
      χ (n:ZMod q)*exp ((-(Real.log n) : ℝ)*I*((t+v:ℝ):ℂ))
    lineSquareBlock χ s c S =
      (2*(Real.pi:ℂ))⁻¹*∫ v,K v*P v := by
  dsimp only
  let s : ℂ := (σ:ℂ)+(t:ℂ)*I
  let w (v : ℝ) : ℂ := (c:ℂ)+(v:ℂ)*I
  let K (v : ℝ) := weightKernel χ s 2 1 (w v)/(w v)
  let P (v : ℝ) := ∑ n ∈ S, (((n.divisors.card : ℝ)*(n:ℝ)^(-(σ+c)) : ℝ):ℂ)*
      χ (n:ZMod q)*exp ((-(Real.log n) : ℝ)*I*((t+v:ℝ):ℂ))
  let p (n : ℕ) : ℂ := powerCoefficients χ 2 n*(n:ℂ)^(-s)
  let F (n : ℕ) (v : ℝ) := p n*(weightKernel χ s 2 n (w v)/(w v))
  change lineSquareBlock χ s c S =
      (2*(Real.pi:ℂ))⁻¹*∫ v,K v*P v
  obtain ⟨C,hC,hline⟩ := weightLine_bound (δ:=1/4) (by norm_num) (by norm_num) hc ha 2
  have hs : 1/4 ≤ s.re := by simpa [s] using hσ
  have hs' : s.re ≤ 1-1/4 := by
    have h : s.re≤3/4 := by simpa [s] using hσ'
    linarith
  have hFi (n : ℕ) (hn : n∈S) : Integrable (F n) :=
    ((hline χ s n hs hs' (by exact_mod_cast hS n hn)).1).const_mul (p n)
  have hsep (n : ℕ) (hn : n∈S) (v : ℝ) : F n v = K v *
      ((((n.divisors.card : ℝ)*(n:ℝ)^(-(σ+c)) : ℝ):ℂ)*
        χ (n:ZMod q)*exp ((-(Real.log n) : ℝ)*I*((t+v:ℝ):ℂ))) := by
    rw [← square_term_at χ (hS n hn) (σ+c) (t+v)]
    have hz : ((σ+c:ℝ):ℂ)+((t+v:ℝ):ℂ)*I = s+w v := by unfold s w; push_cast; ring
    rw [hz, show -(s+w v) = -s + -(w v) by ring,
      cpow_add _ _ (by exact_mod_cast (hS n hn).ne')]
    unfold F p K
    rw [weightKernel_factor χ s 2 n]
    simp only [div_eq_mul_inv,ofReal_natCast]
    ring
  have heq : (fun v => K v*P v) = fun v => ∑ n ∈ S,F n v := by
    funext v
    unfold P
    rw [mul_sum]
    exact sum_congr rfl fun n hn => (hsep n hn v).symm
  unfold lineSquareBlock verticalIntegral
  calc
    _ = (2*(Real.pi:ℂ))⁻¹ * ∑ n ∈ S, ∫ v,F n v := by
      rw [mul_sum]
      refine sum_congr rfl fun n _ => ?_
      unfold F p w
      rw [integral_const_mul]
      ring
    _ = _ := by rw [← integral_finsetSum S hFi,heq]

open Classical in
/-- Every finite native block of the smoothed coefficient series on a fixed
admissible line has an integrable majorant of the square modulus, with
energy cost proportional to W² when the conductor length raised to the
abscissa is bounded by W. All constants are independent of conductor,
spectral height, and block endpoints. -/
theorem exists_line_square_block_majorant {c : ℝ} (hc : c ≠ 0) (ha : 0 < 1/4+c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] {M : ℕ} (hM : 0 < M)
      (S : Finset ℕ) (hS : S ⊆ Icc 1 M) (σ : ℝ) (hσ : 1/4 ≤ σ) (hσ' : σ ≤ 3/4)
      {U : ℝ} (hU : 0 ≤ U) (W : ℝ),
      ∃ G : DirichletCharacter ℂ q → ℝ → ℝ,
        (∀ χ t, 0 ≤ G χ t) ∧
        (∀ χ, IntegrableOn (G χ) (Set.Icc (-U) U)) ∧
        (∀ χ (t : ℝ), (analyticLength q ((σ:ℂ)+(t:ℂ)*I) 2)^c ≤ W →
          ‖lineSquareBlock χ ((σ:ℂ)+(t:ℂ)*I) c S‖^2 ≤ G χ t) ∧
        (∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ∫ t in Set.Icc (-U) U, G χ t) ≤
          C*W^2*((q.totient : ℝ)*(2*U+2*Real.pi*M/q)*squareBlockEnergy (σ+c) S) := by
  obtain ⟨D,hD,hK⟩ := weightLine_majorant (δ:=1/4) (by norm_num) (by norm_num) hc ha 2
  refine ⟨D^2/4,by positivity,?_⟩
  intro q _ M hM S hS σ hσ hσ' U hU W
  let a (n : ℕ) : ℂ := (((n.divisors.card : ℝ)*(n:ℝ)^(-(σ+c)) : ℝ):ℂ)
  have ha' (n : ℕ) : ‖a n‖ = (n.divisors.card : ℝ)*(n:ℝ)^(-(σ+c)) := by
    unfold a
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  obtain ⟨G,hG0,hGi,hGp,hGm⟩ := exists_mellin_polynomial_majorant (q:=q) (D:=D*W) hM S hS a hU
  refine ⟨G,hG0,hGi,?_,?_⟩
  · intro χ t hW
    let s : ℂ := (σ:ℂ)+(t:ℂ)*I
    let K (v : ℝ) : ℂ := weightKernel χ s 2 1 ((c:ℂ)+(v:ℂ)*I)/((c:ℂ)+(v:ℂ)*I)
    have he := lineBlock_integral χ hσ hσ' t hc ha (S:=S) (fun n hn => (mem_Icc.mp (hS hn)).1)
    rw [he]
    refine hGp χ t K fun v => ?_
    have hs : (1/4:ℝ)≤s.re := by simpa [s] using hσ
    have hs' : s.re≤1-1/4 := by
      have h : s.re≤3/4 := by simpa [s] using hσ'
      linarith
    have hh := hK χ s 1 v hs hs' one_pos
    simp only [div_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hD.le) (by positivity))
  · simp_rw [ha'] at hGm
    unfold squareBlockEnergy
    refine hGm.trans_eq ?_
    ring

/-- The negative-line block is precisely the difference of the actual
smooth block and its unsmoothed main term. -/
theorem smoothBlock_eq_add_negative {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1/4≤s.re) (hs' : s.re≤3/4)
    (S : Finset ℕ) (hS : ∀ n∈S,0<n) :
    ∑ n∈S, smoothTerm χ s 2 n = squareBlock χ s S + lineSquareBlock χ s (-1/8) S := by
  unfold squareBlock lineSquareBlock
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [smoothTerm_eq, ← weight_shift_negative (δ:=1/4) (by norm_num) (by norm_num)
    (show (-1/8:ℝ)<0 by norm_num) (by norm_num) χ hs (by linarith) 2 (by exact_mod_cast hS n hn)]
  ring

/-- The positive-line block equals the actual finite smoothed series. -/
theorem smoothBlock_eq_positive {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1/4≤s.re) (hs' : s.re≤3/4)
    (S : Finset ℕ) (hS : ∀ n∈S,0<n) {c : ℝ} (hc : 0<c) :
    ∑ n∈S, smoothTerm χ s 2 n = lineSquareBlock χ s c S := by
  refine sum_congr rfl fun n hn => ?_
  rw [smoothTerm_eq, weight_shift_positive (δ:=1/4) (by norm_num) (by norm_num)
    hc χ hs (by linarith) 2 (by exact_mod_cast hS n hn)]

end TruthMines.Core.NumberTheory.Analytic.DirichletMoments
