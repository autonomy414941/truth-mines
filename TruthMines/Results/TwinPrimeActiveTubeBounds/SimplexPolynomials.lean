module

public import TruthMines.Results.TwinPrimeActiveTubeBounds.ActiveTubeReduction
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Pure-Kernel Simplex Monomial Integration and Exact Integer Polynomial Algebra

This module builds the pure-kernel exact polynomial and integration engine on the standard simplices
`R_2` and `R_3` used to certify all rational active-tube and standard-simplex variational bounds:

1. **Exact FTC Beta and Simplex Monomial Integrals**:
   Proves `∫_0^R u^a (R - u)^b du = (a! b! / (a + b + 1)!) R^{a + b + 1}` by induction via the
   Fundamental Theorem of Calculus, and slices `R • R_1`, `R • R_2`, `R • R_3` via
   `setIntegral_dilatedSimplex_eq_iterated` to obtain exact factorial formulas on `R_2` and `R_3`.
2. **Exact Integer Horner Polynomial Algebra (`PolyOne`, `PolyTwo`, `PolyThree`)**:
   Soundness of addition, scalar multiplication, Cauchy convolution multiplication, powers,
   coordinate-transposition symmetry checkers on `Fin 2` and `Fin 3`, exact integer-scaled
   `boundaryDefectOp` (`A_3`, `A_4`) and `maynardSimplexOp` (`L_2`, `L_3`), and exact integer-scaled
   simplex integration on `R_2` and `R_3`.
3. **Homogeneous Barycentric Bernstein Evaluation and Degree Elevation**:
   Soundness of barycentric evaluation, `stdToBaryTwo` / `stdToBaryThree` homogenization,
   iterative degree elevation `elevateThreeIter`, and pure-kernel `Bool` positivity certification.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory

open TruthMines.Core.NumberTheory.Sieve

@[expose] public section

namespace TruthMines.Results.TwinPrimeActiveTubeBounds

/-! ## Section 1: Pure-kernel FTC Beta integral and simplex monomial formulas -/

lemma intervalIntegral_pow_zero_left (n : ℕ) (b : ℝ) :
    (∫ u in (0 : ℝ)..b, u ^ n) = b ^ (n + 1) / ((n : ℝ) + 1) := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hderiv : ∀ u : ℝ, HasDerivAt (fun x : ℝ => x ^ (n + 1) / ((n : ℝ) + 1)) (u ^ n) u := by
    intro u
    convert (hasDerivAt_pow (n + 1) u).div_const ((n : ℝ) + 1) using 1
    push_cast
    rw [mul_div_cancel_left₀ _ hn1]
  have hint : IntervalIntegrable (fun u : ℝ => u ^ n) volume 0 b :=
    (continuous_pow n).intervalIntegrable (μ := volume) 0 b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u) hint]
  rw [zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero]

/-- Exact 1D Beta integral `∫_0^R u^a (R - u)^b du = (a! b! / (a + b + 1)!) R^{a + b + 1}`
proved by pure-kernel induction on `b` via the Fundamental Theorem of Calculus. -/
theorem intervalIntegral_pow_mul_sub_pow (a b : ℕ) (R : ℝ) :
    (∫ u in (0 : ℝ)..R, u ^ a * (R - u) ^ b) =
      (((a.factorial * b.factorial : ℕ) : ℝ) / ((a + b + 1).factorial : ℝ)) *
        R ^ (a + b + 1) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, mul_one, add_zero]
    rw [intervalIntegral_pow_zero_left]
    rw [Nat.factorial_succ]
    push_cast
    have hfac : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hfac, ha1]
  | succ b ih =>
    let H : ℝ → ℝ := fun u => - ((u ^ (a + 1) / ((a : ℝ) + 1)) * (R - u) ^ (b + 1))
    let H' : ℝ → ℝ := fun u =>
      (((b : ℝ) + 1) / ((a : ℝ) + 1)) * (u ^ (a + 1) * (R - u) ^ b) -
        u ^ a * (R - u) ^ (b + 1)
    have ha1_ne : ((a : ℝ) + 1) ≠ 0 := by positivity
    have hderiv : ∀ u : ℝ, HasDerivAt H (H' u) u := by
      intro u
      have hd1 : HasDerivAt (fun x : ℝ => x ^ (a + 1) / ((a : ℝ) + 1)) (u ^ a) u := by
        have h := (hasDerivAt_pow (a + 1) u).div_const ((a : ℝ) + 1)
        convert h using 1
        push_cast
        rw [mul_div_cancel_left₀ _ ha1_ne]
      have hd2 : HasDerivAt (fun x : ℝ => (R - x) ^ (b + 1))
          (- (((b : ℝ) + 1) * (R - u) ^ b)) u := by
        have hsub : HasDerivAt (fun x : ℝ => R - x) (-1) u := by
          simpa using (hasDerivAt_id' u).const_sub R
        convert hsub.pow (b + 1) using 1
        push_cast; ring
      convert (hd1.mul hd2).neg using 1
      dsimp [H']
      field_simp [ha1_ne]; ring
    have hf1_cont : Continuous (fun u : ℝ => u ^ (a + 1) * (R - u) ^ b) :=
      (continuous_pow (a + 1)).mul ((continuous_const.sub continuous_id').pow b)
    have hf2_cont : Continuous (fun u : ℝ => u ^ a * (R - u) ^ (b + 1)) :=
      (continuous_pow a).mul ((continuous_const.sub continuous_id').pow (b + 1))
    have hH'_int : IntervalIntegrable H' volume 0 R :=
      ((hf1_cont.const_mul (((b : ℝ) + 1) / ((a : ℝ) + 1))).sub hf2_cont).intervalIntegrable
        (μ := volume) 0 R
    have hftc : (∫ u in (0 : ℝ)..R, H' u) = H R - H 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u) hH'_int
    have hHR : H R = 0 := by
      dsimp [H]; rw [sub_self, zero_pow (Nat.succ_ne_zero b), mul_zero, neg_zero]
    have hH0 : H 0 = 0 := by
      dsimp [H]; rw [zero_pow (Nat.succ_ne_zero a), zero_div, zero_mul, neg_zero]
    rw [hHR, hH0, sub_self] at hftc
    have hlin : (∫ u in (0 : ℝ)..R, H' u) =
        (((b : ℝ) + 1) / ((a : ℝ) + 1)) * (∫ u in (0 : ℝ)..R, u ^ (a + 1) * (R - u) ^ b) -
          (∫ u in (0 : ℝ)..R, u ^ a * (R - u) ^ (b + 1)) := by
      dsimp [H'] at hftc ⊢
      rw [intervalIntegral.integral_sub
        ((hf1_cont.const_mul _).intervalIntegrable (μ := volume) 0 R)
        (hf2_cont.intervalIntegrable (μ := volume) 0 R),
        intervalIntegral.integral_const_mul]
    have hrel : (∫ u in (0 : ℝ)..R, u ^ a * (R - u) ^ (b + 1)) =
        (((b : ℝ) + 1) / ((a : ℝ) + 1)) * (∫ u in (0 : ℝ)..R, u ^ (a + 1) * (R - u) ^ b) := by
      linarith
    rw [hrel, ih (a + 1)]
    have hexp : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hexp, ← mul_assoc]
    congr 1
    rw [Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    have hdenom : (((a + (b + 1) + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [ha1_ne, hdenom]

lemma setIntegral_dilatedSimplex_zero {R : ℝ} (hR : 0 ≤ R) (g : (Fin 0 → ℝ) → ℝ) :
    (∫ s in dilatedSimplex 0 R, g s) = g Fin.elim0 := by
  have hset : dilatedSimplex 0 R = Set.univ := by
    ext s
    simp only [dilatedSimplex, Set.mem_univ, iff_true]
    exact ⟨fun i => i.elim0, by simp [hR]⟩
  have hcongr : ∀ s : Fin 0 → ℝ, g s = g Fin.elim0 := fun s =>
    congrArg g (Subsingleton.elim s Fin.elim0)
  rw [hset]
  simp_rw [hcongr, MeasureTheory.setIntegral_const]
  have hvol : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
    have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ (fun _ : Fin 0 => Set.univ) := by
      ext s; simp
    rw [huniv, MeasureTheory.volume_pi_pi]
    simp
  simp [Measure.real, hvol]

lemma setIntegral_dilatedSimplex_one_eq_interval {R : ℝ} (hR : 0 ≤ R)
    (g : (Fin 1 → ℝ) → ℝ) (hg : IntegrableOn g (dilatedSimplex 1 R) volume) :
    (∫ t in dilatedSimplex 1 R, g t) = ∫ u in (0 : ℝ)..R, g (fun _ => u) := by
  rw [setIntegral_dilatedSimplex_eq_iterated R (0 : Fin 1) g hg]
  rw [setIntegral_dilatedSimplex_zero hR]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  refine intervalIntegral.integral_congr (fun u _ => ?_)
  congr 1; ext i
  fin_cases i
  simp

lemma setIntegral_dilatedSimplex_one_beta {R : ℝ} (hR : 0 ≤ R) (a b : ℕ) :
    (∫ t in dilatedSimplex 1 R, (t 0) ^ a * (R - t 0) ^ b) =
      (((a.factorial * b.factorial : ℕ) : ℝ) / ((a + b + 1).factorial : ℝ)) *
        R ^ (a + b + 1) := by
  have hcont : Continuous (fun t : Fin 1 → ℝ => (t 0) ^ a * (R - t 0) ^ b) :=
    ((continuous_apply 0).pow a).mul ((continuous_const.sub (continuous_apply 0)).pow b)
  rw [setIntegral_dilatedSimplex_one_eq_interval hR _
    (hcont.continuousOn.integrableOn_compact (isCompact_dilatedSimplex 1 hR))]
  exact intervalIntegral_pow_mul_sub_pow a b R

lemma setIntegral_dilatedSimplex_two_beta {R : ℝ} (hR : 0 ≤ R) (a b c : ℕ) :
    (∫ t in dilatedSimplex 2 R, (t 0) ^ a * (t 1) ^ b * (R - t 0 - t 1) ^ c) =
      (((a.factorial * b.factorial * c.factorial : ℕ) : ℝ) / ((a + b + c + 2).factorial : ℝ)) *
        R ^ (a + b + c + 2) := by
  let g : (Fin 2 → ℝ) → ℝ := fun t => (t 0) ^ a * (t 1) ^ b * (R - t 0 - t 1) ^ c
  have hg_cont : Continuous g :=
    (((continuous_apply 0).pow a).mul ((continuous_apply 1).pow b)).mul
      (((continuous_const.sub (continuous_apply 0)).sub (continuous_apply 1)).pow c)
  rw [setIntegral_dilatedSimplex_eq_iterated R (0 : Fin 2) g
    (hg_cont.continuousOn.integrableOn_compact (isCompact_dilatedSimplex 2 hR))]
  have hcongr : (∫ s in dilatedSimplex 1 R,
      ∫ u in (0 : ℝ)..(R - ∑ j : Fin 1, s j), g ((0 : Fin 2).insertNth u s)) =
      (((a.factorial * c.factorial : ℕ) : ℝ) / ((a + c + 1).factorial : ℝ)) *
        ∫ s in dilatedSimplex 1 R, (s 0) ^ b * (R - s 0) ^ (a + c + 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_dilatedSimplex 1 R) (fun s _ => ?_)
    have hsum1 : ∑ j : Fin 1, s j = s 0 := Fin.sum_univ_one s
    rw [hsum1]
    have hinner : (∫ u in (0 : ℝ)..(R - s 0), g ((0 : Fin 2).insertNth u s)) =
        (s 0) ^ b * ∫ u in (0 : ℝ)..(R - s 0), u ^ a * ((R - s 0) - u) ^ c := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun u _ => ?_)
      dsimp [g]
      have h0 : (0 : Fin 2).insertNth (α := fun _ => ℝ) u s 0 = u := by simp
      have h1 : (0 : Fin 2).insertNth (α := fun _ => ℝ) u s 1 = s 0 := by
        change (0 : Fin 2).insertNth (α := fun _ => ℝ) u s ((0 : Fin 2).succAbove 0) = s 0
        simp
      rw [h0, h1]; ring
    rw [hinner, intervalIntegral_pow_mul_sub_pow a c (R - s 0)]
    ring
  rw [hcongr, setIntegral_dilatedSimplex_one_beta hR b (a + c + 1)]
  have hexp : b + (a + c + 1) + 1 = a + b + c + 2 := by omega
  rw [hexp]
  have hf1 : (((a + c + 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (((a + b + c + 2).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  field_simp [hf1, hf2]

lemma setIntegral_dilatedSimplex_three_beta {R : ℝ} (hR : 0 ≤ R) (a b c d : ℕ) :
    (∫ t in dilatedSimplex 3 R,
      (t 0) ^ a * (t 1) ^ b * (t 2) ^ c * (R - t 0 - t 1 - t 2) ^ d) =
      (((a.factorial * b.factorial * c.factorial * d.factorial : ℕ) : ℝ) /
        ((a + b + c + d + 3).factorial : ℝ)) * R ^ (a + b + c + d + 3) := by
  let g : (Fin 3 → ℝ) → ℝ :=
    fun t => (t 0) ^ a * (t 1) ^ b * (t 2) ^ c * (R - t 0 - t 1 - t 2) ^ d
  have hg_cont : Continuous g :=
    ((((continuous_apply 0).pow a).mul ((continuous_apply 1).pow b)).mul
      ((continuous_apply 2).pow c)).mul
      ((((continuous_const.sub (continuous_apply 0)).sub (continuous_apply 1)).sub
        (continuous_apply 2)).pow d)
  rw [setIntegral_dilatedSimplex_eq_iterated R (0 : Fin 3) g
    (hg_cont.continuousOn.integrableOn_compact (isCompact_dilatedSimplex 3 hR))]
  have hcongr : (∫ s in dilatedSimplex 2 R,
      ∫ u in (0 : ℝ)..(R - ∑ j : Fin 2, s j), g ((0 : Fin 3).insertNth u s)) =
      (((a.factorial * d.factorial : ℕ) : ℝ) / ((a + d + 1).factorial : ℝ)) *
        ∫ s in dilatedSimplex 2 R,
          (s 0) ^ b * (s 1) ^ c * (R - s 0 - s 1) ^ (a + d + 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_dilatedSimplex 2 R) (fun s _ => ?_)
    have hsum2 : ∑ j : Fin 2, s j = s 0 + s 1 := Fin.sum_univ_two s
    rw [hsum2]
    have hinner : (∫ u in (0 : ℝ)..(R - (s 0 + s 1)), g ((0 : Fin 3).insertNth u s)) =
        ((s 0) ^ b * (s 1) ^ c) *
          ∫ u in (0 : ℝ)..(R - s 0 - s 1), u ^ a * ((R - s 0 - s 1) - u) ^ d := by
      have hlim : R - (s 0 + s 1) = R - s 0 - s 1 := by ring
      rw [hlim, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun u _ => ?_)
      dsimp [g]
      have h0 : (0 : Fin 3).insertNth (α := fun _ => ℝ) u s 0 = u := rfl
      have h1 : (0 : Fin 3).insertNth (α := fun _ => ℝ) u s 1 = s 0 := rfl
      have h2 : (0 : Fin 3).insertNth (α := fun _ => ℝ) u s 2 = s 1 := rfl
      rw [h0, h1, h2]; ring
    rw [hinner, intervalIntegral_pow_mul_sub_pow a d (R - s 0 - s 1)]
    ring
  rw [hcongr, setIntegral_dilatedSimplex_two_beta hR b c (a + d + 1)]
  have hexp : b + c + (a + d + 1) + 2 = a + b + c + d + 3 := by omega
  rw [hexp]
  have hf1 : (((a + d + 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (((a + b + c + d + 3).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  field_simp [hf1, hf2]

/-- Exact monomial integral on `R_2`: `∫_{R_2} t_0^a t_1^b dt = a! b! / (a + b + 2)!`. -/
theorem setIntegral_standardSimplex_two_monomial (a b : ℕ) :
    (∫ t in standardSimplex 2, (t 0) ^ a * (t 1) ^ b) =
      ((a.factorial * b.factorial : ℕ) : ℝ) / ((a + b + 2).factorial : ℝ) := by
  have h := setIntegral_dilatedSimplex_two_beta (R := 1) zero_le_one a b 0
  unfold standardSimplex
  simpa only [pow_zero, mul_one, Nat.factorial_zero, add_zero, one_pow] using h

/-- Exact monomial integral on `R_3`: `∫_{R_3} t_0^a t_1^b t_2^c dt = a! b! c! / (a + b + c + 3)!`. -/
theorem setIntegral_standardSimplex_three_monomial (a b c : ℕ) :
    (∫ t in standardSimplex 3, (t 0) ^ a * (t 1) ^ b * (t 2) ^ c) =
      ((a.factorial * b.factorial * c.factorial : ℕ) : ℝ) /
        ((a + b + c + 3).factorial : ℝ) := by
  have h := setIntegral_dilatedSimplex_three_beta (R := 1) zero_le_one a b c 0
  unfold standardSimplex
  simpa only [pow_zero, mul_one, Nat.factorial_zero, add_zero, one_pow] using h

/-! ## Section 2: Exact integer Horner polynomial algebra (`PolyOne`, `PolyTwo`, `PolyThree`) -/

abbrev PolyOne := List Int
abbrev PolyTwo := List PolyOne
abbrev PolyThree := List PolyTwo

/-- 1D Horner evaluation `c_0 + x (c_1 + x (c_2 + …))`. -/
def evalStdOne (x : ℝ) : PolyOne → ℝ
  | [] => 0
  | c :: cs => (c : ℝ) + x * evalStdOne x cs

/-- 2D Horner evaluation `r_0(y) + x (r_1(y) + x (r_2(y) + …))`. -/
def evalStdTwo (x y : ℝ) : PolyTwo → ℝ
  | [] => 0
  | r :: rs => evalStdOne y r + x * evalStdTwo x y rs

/-- 3D Horner evaluation `p_0(y, z) + x (p_1(y, z) + …)`. -/
def evalStdThree (x y z : ℝ) : PolyThree → ℝ
  | [] => 0
  | p :: ps => evalStdTwo y z p + x * evalStdThree x y z ps

lemma continuous_evalStdOne (r : PolyOne) : Continuous (fun x : ℝ => evalStdOne x r) := by
  induction r with
  | nil => exact continuous_const
  | cons c cs ih => exact continuous_const.add (continuous_id'.mul ih)

lemma continuous_evalStdTwo (P : PolyTwo) :
    Continuous (fun u : Fin 2 → ℝ => evalStdTwo (u 0) (u 1) P) := by
  induction P with
  | nil => exact continuous_const
  | cons r rs ih =>
    exact ((continuous_evalStdOne r).comp (continuous_apply 1)).add
      ((continuous_apply 0).mul ih)

lemma continuous_evalStdThree (P : PolyThree) :
    Continuous (fun u : Fin 3 → ℝ => evalStdThree (u 0) (u 1) (u 2) P) := by
  induction P with
  | nil => exact continuous_const
  | cons p ps ih =>
    have hp : Continuous (fun u : Fin 3 → ℝ => evalStdTwo (u 1) (u 2) p) := by
      let proj : (Fin 3 → ℝ) → (Fin 2 → ℝ) := fun u => ![u 1, u 2]
      have hproj : Continuous proj := continuous_pi (fun j => by
        fin_cases j
        · exact continuous_apply 1
        · exact continuous_apply 2)
      exact (continuous_evalStdTwo p).comp hproj
    exact hp.add ((continuous_apply 0).mul ih)

def addOne : PolyOne → PolyOne → PolyOne
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addOne xs ys

def addTwo : PolyTwo → PolyTwo → PolyTwo
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => addOne x y :: addTwo xs ys

def addThree : PolyThree → PolyThree → PolyThree
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => addTwo x y :: addThree xs ys

lemma evalStdOne_addOne (x : ℝ) (a b : PolyOne) :
    evalStdOne x (addOne a b) = evalStdOne x a + evalStdOne x b := by
  induction a generalizing b with
  | nil => simp [addOne, evalStdOne]
  | cons c cs ih =>
    cases b with
    | nil => simp [addOne, evalStdOne]
    | cons d ds =>
      simp only [addOne, evalStdOne, ih, Int.cast_add]
      ring

lemma evalStdTwo_addTwo (x y : ℝ) (a b : PolyTwo) :
    evalStdTwo x y (addTwo a b) = evalStdTwo x y a + evalStdTwo x y b := by
  induction a generalizing b with
  | nil => simp [addTwo, evalStdTwo]
  | cons r rs ih =>
    cases b with
    | nil => simp [addTwo, evalStdTwo]
    | cons s ss =>
      simp only [addTwo, evalStdTwo, evalStdOne_addOne, ih]
      ring

lemma evalStdThree_addThree (x y z : ℝ) (a b : PolyThree) :
    evalStdThree x y z (addThree a b) = evalStdThree x y z a + evalStdThree x y z b := by
  induction a generalizing b with
  | nil => simp [addThree, evalStdThree]
  | cons p ps ih =>
    cases b with
    | nil => simp [addThree, evalStdThree]
    | cons q qs =>
      simp only [addThree, evalStdThree, evalStdTwo_addTwo, ih]
      ring

def scaleOne (c : Int) (xs : PolyOne) : PolyOne := xs.map (c * ·)
def scaleTwo (c : Int) (xs : PolyTwo) : PolyTwo := xs.map (scaleOne c)
def scaleThree (c : Int) (xs : PolyThree) : PolyThree := xs.map (scaleTwo c)

lemma evalStdOne_scaleOne (x : ℝ) (c : Int) (xs : PolyOne) :
    evalStdOne x (scaleOne c xs) = (c : ℝ) * evalStdOne x xs := by
  induction xs with
  | nil => simp [scaleOne, evalStdOne]
  | cons d ds ih =>
    change evalStdOne x ((c * d) :: scaleOne c ds) = (c : ℝ) * evalStdOne x (d :: ds)
    simp only [evalStdOne, ih, Int.cast_mul]; ring

lemma evalStdTwo_scaleTwo (x y : ℝ) (c : Int) (xs : PolyTwo) :
    evalStdTwo x y (scaleTwo c xs) = (c : ℝ) * evalStdTwo x y xs := by
  induction xs with
  | nil => simp [scaleTwo, evalStdTwo]
  | cons r rs ih =>
    change evalStdTwo x y (scaleOne c r :: scaleTwo c rs) = (c : ℝ) * evalStdTwo x y (r :: rs)
    simp only [evalStdTwo, evalStdOne_scaleOne, ih]; ring

lemma evalStdThree_scaleThree (x y z : ℝ) (c : Int) (xs : PolyThree) :
    evalStdThree x y z (scaleThree c xs) = (c : ℝ) * evalStdThree x y z xs := by
  induction xs with
  | nil => simp [scaleThree, evalStdThree]
  | cons p ps ih =>
    change evalStdThree x y z (scaleTwo c p :: scaleThree c ps) = (c : ℝ) * evalStdThree x y z (p :: ps)
    simp only [evalStdThree, evalStdTwo_scaleTwo, ih]; ring

def mulOne : PolyOne → PolyOne → PolyOne
  | [], _ => []
  | c :: cs, ys => addOne (scaleOne c ys) (0 :: mulOne cs ys)

def mulTwo : PolyTwo → PolyTwo → PolyTwo
  | [], _ => []
  | r :: rs, ys => addTwo (ys.map (mulOne r)) ([] :: mulTwo rs ys)

def mulThree : PolyThree → PolyThree → PolyThree
  | [], _ => []
  | p :: ps, ys => addThree (ys.map (mulTwo p)) ([] :: mulThree ps ys)

lemma evalStdOne_mulOne (x : ℝ) (a b : PolyOne) :
    evalStdOne x (mulOne a b) = evalStdOne x a * evalStdOne x b := by
  induction a with
  | nil => simp [mulOne, evalStdOne]
  | cons c cs ih =>
    simp only [mulOne, evalStdOne_addOne, evalStdOne_scaleOne, evalStdOne, Int.cast_zero,
      zero_add, ih]
    ring

lemma evalStdTwo_map_mulOne (x y : ℝ) (r : PolyOne) (ys : PolyTwo) :
    evalStdTwo x y (ys.map (mulOne r)) = evalStdOne y r * evalStdTwo x y ys := by
  induction ys with
  | nil => simp [evalStdTwo]
  | cons s ss ih =>
    simp only [List.map_cons, evalStdTwo, evalStdOne_mulOne, ih]
    ring

lemma evalStdTwo_mulTwo (x y : ℝ) (a b : PolyTwo) :
    evalStdTwo x y (mulTwo a b) = evalStdTwo x y a * evalStdTwo x y b := by
  induction a with
  | nil => simp [mulTwo, evalStdTwo]
  | cons r rs ih =>
    simp only [mulTwo, evalStdTwo_addTwo, evalStdTwo_map_mulOne, evalStdTwo, evalStdOne, zero_add, ih]
    ring

lemma evalStdThree_map_mulTwo (x y z : ℝ) (p : PolyTwo) (ys : PolyThree) :
    evalStdThree x y z (ys.map (mulTwo p)) = evalStdTwo y z p * evalStdThree x y z ys := by
  induction ys with
  | nil => simp [evalStdThree]
  | cons q qs ih =>
    simp only [List.map_cons, evalStdThree, evalStdTwo_mulTwo, ih]
    ring

lemma evalStdThree_mulThree (x y z : ℝ) (a b : PolyThree) :
    evalStdThree x y z (mulThree a b) = evalStdThree x y z a * evalStdThree x y z b := by
  induction a with
  | nil => simp [mulThree, evalStdThree]
  | cons p ps ih =>
    simp only [mulThree, evalStdThree_addThree, evalStdThree_map_mulTwo, evalStdThree, evalStdTwo,
      zero_add, ih]
    ring

def powOne (p : PolyOne) : Nat → PolyOne
  | 0 => [1]
  | n + 1 => mulOne p (powOne p n)

def powTwo (p : PolyTwo) : Nat → PolyTwo
  | 0 => [[1]]
  | n + 1 => mulTwo p (powTwo p n)

lemma evalStdOne_powOne (x : ℝ) (p : PolyOne) (n : Nat) :
    evalStdOne x (powOne p n) = (evalStdOne x p) ^ n := by
  induction n with
  | zero => simp [powOne, evalStdOne]
  | succ n ih =>
    rw [powOne, evalStdOne_mulOne, ih, pow_succ']

lemma evalStdTwo_powTwo (x y : ℝ) (p : PolyTwo) (n : Nat) :
    evalStdTwo x y (powTwo p n) = (evalStdTwo x y p) ^ n := by
  induction n with
  | zero => simp [powTwo, evalStdTwo, evalStdOne]
  | succ n ih =>
    rw [powTwo, evalStdTwo_mulTwo, ih, pow_succ']

/-! ## Section 3: Pure-kernel coordinate-symmetry checkers on `Fin 2` and `Fin 3` -/

def colToTwo (r : PolyOne) : PolyTwo := r.map (fun c => [c])
def mulYTwo (Q : PolyTwo) : PolyTwo := Q.map (fun row => 0 :: row)

def swapXYTwo : PolyTwo → PolyTwo
  | [] => []
  | r :: rs => addTwo (colToTwo r) (mulYTwo (swapXYTwo rs))

lemma evalStdTwo_colToTwo (x y : ℝ) (r : PolyOne) :
    evalStdTwo x y (colToTwo r) = evalStdOne x r := by
  induction r with
  | nil => simp [colToTwo, evalStdTwo, evalStdOne]
  | cons c cs ih =>
    change evalStdTwo x y ([c] :: colToTwo cs) = evalStdOne x (c :: cs)
    simp only [evalStdTwo, evalStdOne, mul_zero, add_zero, ih]

lemma evalStdTwo_mulYTwo (x y : ℝ) (Q : PolyTwo) :
    evalStdTwo x y (mulYTwo Q) = y * evalStdTwo x y Q := by
  induction Q with
  | nil => simp [mulYTwo, evalStdTwo]
  | cons r rs ih =>
    change evalStdTwo x y ((0 :: r) :: mulYTwo rs) = y * evalStdTwo x y (r :: rs)
    simp only [evalStdTwo, evalStdOne, Int.cast_zero, zero_add, ih]; ring

lemma evalStdTwo_swapXYTwo (x y : ℝ) (P : PolyTwo) :
    evalStdTwo x y (swapXYTwo P) = evalStdTwo y x P := by
  induction P with
  | nil => simp [swapXYTwo, evalStdTwo]
  | cons r rs ih =>
    simp [swapXYTwo, evalStdTwo_addTwo, evalStdTwo_colToTwo, evalStdTwo_mulYTwo, ih, evalStdTwo]

lemma isCoordSymmetric_of_swapXYTwo {P : PolyTwo} (hswap : swapXYTwo P = P) :
    IsCoordSymmetric (fun u : Fin 2 → ℝ => evalStdTwo (u 0) (u 1) P) := by
  intro σ u
  dsimp only [Function.comp]
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  generalize h0 : σ 0 = i0 at hne ⊢
  generalize h1 : σ 1 = i1 at hne ⊢
  fin_cases i0 <;> fin_cases i1 <;> dsimp only at *
  · exact absurd rfl hne
  · rfl
  · change evalStdTwo (u 1) (u 0) P = evalStdTwo (u 0) (u 1) P
    rw [← evalStdTwo_swapXYTwo (u 0) (u 1) P, hswap]
  · exact absurd rfl hne

def planeToThree (p : PolyTwo) : PolyThree := p.map (fun row => [row])
def mulYThree (Q : PolyThree) : PolyThree := Q.map (fun plane => [] :: plane)

def swapXYThree : PolyThree → PolyThree
  | [] => []
  | p :: ps => addThree (planeToThree p) (mulYThree (swapXYThree ps))

def swapYZThree (P : PolyThree) : PolyThree := P.map swapXYTwo

lemma evalStdThree_planeToThree (x y z : ℝ) (p : PolyTwo) :
    evalStdThree x y z (planeToThree p) = evalStdTwo x z p := by
  induction p with
  | nil => simp [planeToThree, evalStdThree, evalStdTwo]
  | cons r rs ih =>
    change evalStdThree x y z ([r] :: planeToThree rs) = evalStdTwo x z (r :: rs)
    simp only [evalStdThree, evalStdTwo, mul_zero, add_zero, ih]

lemma evalStdThree_mulYThree (x y z : ℝ) (Q : PolyThree) :
    evalStdThree x y z (mulYThree Q) = y * evalStdThree x y z Q := by
  induction Q with
  | nil => simp [mulYThree, evalStdThree]
  | cons p ps ih =>
    change evalStdThree x y z (([] :: p) :: mulYThree ps) = y * evalStdThree x y z (p :: ps)
    simp only [evalStdThree, evalStdTwo, evalStdOne, zero_add, ih]; ring

lemma evalStdThree_swapXYThree (x y z : ℝ) (P : PolyThree) :
    evalStdThree x y z (swapXYThree P) = evalStdThree y x z P := by
  induction P with
  | nil => simp [swapXYThree, evalStdThree]
  | cons p ps ih =>
    simp [swapXYThree, evalStdThree_addThree, evalStdThree_planeToThree,
      evalStdThree_mulYThree, ih, evalStdThree]

lemma evalStdThree_swapYZThree (x y z : ℝ) (P : PolyThree) :
    evalStdThree x y z (swapYZThree P) = evalStdThree x z y P := by
  induction P with
  | nil => simp [swapYZThree, evalStdThree]
  | cons p ps ih =>
    change evalStdThree x y z (swapXYTwo p :: swapYZThree ps) = evalStdThree x z y (p :: ps)
    simp only [evalStdThree, evalStdTwo_swapXYTwo, ih]

lemma isCoordSymmetric_of_swapsThree {P : PolyThree}
    (hxy : swapXYThree P = P) (hyz : swapYZThree P = P) :
    IsCoordSymmetric (fun u : Fin 3 → ℝ => evalStdThree (u 0) (u 1) (u 2) P) := by
  have f_xy : ∀ a b c : ℝ, evalStdThree b a c P = evalStdThree a b c P := by
    intro a b c; rw [← evalStdThree_swapXYThree, hxy]
  have f_yz : ∀ a b c : ℝ, evalStdThree a c b P = evalStdThree a b c P := by
    intro a b c; rw [← evalStdThree_swapYZThree, hyz]
  intro σ u
  dsimp only [Function.comp]
  have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have hne02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have hne12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  generalize h0 : σ 0 = i0 at hne01 hne02 ⊢
  generalize h1 : σ 1 = i1 at hne01 hne12 ⊢
  generalize h2 : σ 2 = i2 at hne02 hne12 ⊢
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;> dsimp only at *
  all_goals try exact absurd rfl hne01
  all_goals try exact absurd rfl hne02
  all_goals try exact absurd rfl hne12
  · rfl
  · exact f_yz (u 0) (u 1) (u 2)
  · exact f_xy (u 0) (u 1) (u 2)
  · change evalStdThree (u 1) (u 2) (u 0) P = _
    rw [f_yz (u 1) (u 0) (u 2), f_xy (u 0) (u 1) (u 2)]
  · change evalStdThree (u 2) (u 0) (u 1) P = _
    rw [f_xy (u 0) (u 2) (u 1), f_yz (u 0) (u 1) (u 2)]
  · change evalStdThree (u 2) (u 1) (u 0) P = _
    rw [f_xy (u 1) (u 2) (u 0), f_yz (u 1) (u 0) (u 2), f_xy (u 0) (u 1) (u 2)]

/-! ## Section 4: Indexed monomial bridge and exact integer-scaled `boundaryDefectOp` & `L_k` -/

def evalIdxOne (x : ℝ) : Nat → PolyOne → ℝ
  | _, [] => 0
  | k, c :: cs => (c : ℝ) * x ^ k + evalIdxOne x (k + 1) cs

def evalIdxTwo (x y : ℝ) : Nat → PolyTwo → ℝ
  | _, [] => 0
  | i, r :: rs => x ^ i * evalStdOne y r + evalIdxTwo x y (i + 1) rs

def evalIdxThree (x y z : ℝ) : Nat → PolyThree → ℝ
  | _, [] => 0
  | i, p :: ps => x ^ i * evalStdTwo y z p + evalIdxThree x y z (i + 1) ps

lemma evalIdxOne_shift (x : ℝ) (k : Nat) (r : PolyOne) :
    evalIdxOne x (k + 1) r = x * evalIdxOne x k r := by
  induction r generalizing k with
  | nil => simp [evalIdxOne]
  | cons c cs ih =>
    simp only [evalIdxOne, ih, pow_succ']
    ring

lemma evalStdOne_eq_evalIdxOne (x : ℝ) (r : PolyOne) :
    evalStdOne x r = evalIdxOne x 0 r := by
  induction r with
  | nil => rfl
  | cons c cs ih =>
    rw [evalStdOne, ih, evalIdxOne, pow_zero, mul_one, evalIdxOne_shift]

lemma evalIdxTwo_shift (x y : ℝ) (i : Nat) (P : PolyTwo) :
    evalIdxTwo x y (i + 1) P = x * evalIdxTwo x y i P := by
  induction P generalizing i with
  | nil => simp [evalIdxTwo]
  | cons r rs ih =>
    simp only [evalIdxTwo, ih, pow_succ']
    ring

lemma evalStdTwo_eq_evalIdxTwo (x y : ℝ) (P : PolyTwo) :
    evalStdTwo x y P = evalIdxTwo x y 0 P := by
  induction P with
  | nil => rfl
  | cons r rs ih =>
    rw [evalStdTwo, ih, evalIdxTwo, pow_zero, one_mul, evalIdxTwo_shift]

lemma evalIdxThree_shift (x y z : ℝ) (i : Nat) (P : PolyThree) :
    evalIdxThree x y z (i + 1) P = x * evalIdxThree x y z i P := by
  induction P generalizing i with
  | nil => simp [evalIdxThree]
  | cons p ps ih =>
    simp only [evalIdxThree, ih, pow_succ']
    ring

lemma evalStdThree_eq_evalIdxThree (x y z : ℝ) (P : PolyThree) :
    evalStdThree x y z P = evalIdxThree x y z 0 P := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    rw [evalStdThree, ih, evalIdxThree, pow_zero, one_mul, evalIdxThree_shift]

/-- Check `(i + 1) ∣ L` for every exponent `i` in `P`. -/
def dividesIndices (L : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | i, n + 1 => (L % (i + 1) == 0) && dividesIndices L (i + 1) n


def oneSubOne : PolyOne := [1, -1]
def oneSubTwo : PolyTwo := [[1, -1], [-1]]

lemma evalStdOne_oneSubOne (y : ℝ) : evalStdOne y oneSubOne = 1 - y := by
  simp [oneSubOne, evalStdOne]; ring

lemma evalStdTwo_oneSubTwo (y z : ℝ) : evalStdTwo y z oneSubTwo = 1 - y - z := by
  simp [oneSubTwo, evalStdTwo, evalStdOne]; ring

/-- Scaled coordinate-0 fiber integral `L * ∫_0^{1 - y} P(u, y) du` as a 1D `PolyOne` in `y`. -/
def fiberZeroTwoRow (L : Nat) : Nat → PolyTwo → PolyOne
  | _, [] => []
  | i, r :: rs =>
    addOne (mulOne (scaleOne ((L / (i + 1) : Nat) : Int) (powOne oneSubOne (i + 1))) r)
      (fiberZeroTwoRow L (i + 1) rs)

def fiberZeroTwo (L : Nat) (P : PolyTwo) : PolyTwo :=
  [fiberZeroTwoRow L 0 P]

lemma evalStdOne_fiberZeroTwoRow (L i : Nat) (P : PolyTwo) (y : ℝ)
    (hdiv : dividesIndices L i P.length = true) :
    evalStdOne y (fiberZeroTwoRow L i P) =
      (L : ℝ) * ∫ u in (0 : ℝ)..(1 - y), evalIdxTwo u y i P := by
  induction P generalizing i with
  | nil => simp [fiberZeroTwoRow, evalStdOne, evalIdxTwo]
  | cons r rs ih =>
    simp only [List.length_cons, dividesIndices, Bool.and_eq_true, beq_iff_eq] at hdiv
    have hdvd : (i + 1) ∣ L := Nat.dvd_of_mod_eq_zero hdiv.1
    rw [fiberZeroTwoRow, evalStdOne_addOne, evalStdOne_mulOne, evalStdOne_scaleOne,
      evalStdOne_powOne, evalStdOne_oneSubOne, ih (i + 1) hdiv.2]
    have hcont1 : Continuous (fun u : ℝ => u ^ i * evalStdOne y r) :=
      (continuous_pow i).mul continuous_const
    have hcont2 : Continuous (fun u : ℝ => evalIdxTwo u y (i + 1) rs) := by
      have haux : ∀ (j : Nat) (Q : PolyTwo), Continuous (fun u : ℝ => evalIdxTwo u y j Q) := by
        intro j Q
        induction Q generalizing j with
        | nil => exact continuous_const
        | cons s ss ihs =>
          simp only [evalIdxTwo]
          exact ((continuous_pow j).mul continuous_const).add (ihs (j + 1))
      exact haux (i + 1) rs
    simp only [evalIdxTwo]
    have hint_split : (∫ u in (0 : ℝ)..(1 - y), (u ^ i * evalStdOne y r + evalIdxTwo u y (i + 1) rs)) =
        (∫ u in (0 : ℝ)..(1 - y), u ^ i * evalStdOne y r) +
          (∫ u in (0 : ℝ)..(1 - y), evalIdxTwo u y (i + 1) rs) :=
      intervalIntegral.integral_add
        (hcont1.intervalIntegrable (μ := volume) 0 (1 - y))
        (hcont2.intervalIntegrable (μ := volume) 0 (1 - y))
    rw [hint_split, mul_add]
    congr 1
    have hpow_int : (∫ u in (0 : ℝ)..(1 - y), u ^ i * evalStdOne y r) =
        ((1 - y) ^ (i + 1) / ((i : ℝ) + 1)) * evalStdOne y r := by
      simp_rw [mul_comm ( _ ^ i) (evalStdOne y r)]
      rw [intervalIntegral.integral_const_mul, intervalIntegral_pow_zero_left]
      ring
    rw [hpow_int]
    have hquot : (((L / (i + 1) : Nat) : Int) : ℝ) = (L : ℝ) / ((i : ℝ) + 1) := by
      rcases hdvd with ⟨q, rfl⟩
      rw [Nat.mul_div_cancel_left q (Nat.succ_pos i)]
      push_cast
      have hi1 : ((i : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hi1]
    rw [hquot]; ring

/-- Scaled `A_3` polynomial `(1 + x + y) * L * P - L * L_2(P)` for symmetric `P : PolyTwo`. -/
def boundaryDefectPolyTwo (L : Nat) (P : PolyTwo) : PolyTwo :=
  let multPoly : PolyTwo := [[1, 1], [1]] -- `1 + y + x`
  let fZero : PolyTwo := fiberZeroTwo L P
  let fOne : PolyTwo := swapXYTwo fZero
  addTwo (scaleTwo (L : Int) (mulTwo multPoly P))
    (scaleTwo (-1) (addTwo fZero fOne))

lemma evalStdTwo_boundaryDefectPolyTwo (L : Nat) (P : PolyTwo)
    (hsym : swapXYTwo P = P) (hdiv : dividesIndices L 0 P.length = true)
    (u : Fin 2 → ℝ) :
    evalStdTwo (u 0) (u 1) (boundaryDefectPolyTwo L P) =
      (L : ℝ) * boundaryDefectOp (fun v : Fin 2 → ℝ => evalStdTwo (v 0) (v 1) P) u := by
  unfold boundaryDefectPolyTwo boundaryDefectOp maynardSimplexOp
  rw [evalStdTwo_addTwo, evalStdTwo_scaleTwo, evalStdTwo_mulTwo, evalStdTwo_scaleTwo,
    evalStdTwo_addTwo, evalStdTwo_swapXYTwo]
  have hmult : evalStdTwo (u 0) (u 1) [[1, 1], [1]] = 1 + ∑ j : Fin 2, u j := by
    rw [Fin.sum_univ_two]
    simp [evalStdTwo, evalStdOne]; ring
  have hf0 : evalStdTwo (u 0) (u 1) (fiberZeroTwo L P) =
      (L : ℝ) * marginalFiberIntegral 1 (0 : Fin 2)
        (fun v : Fin 2 → ℝ => evalStdTwo (v 0) (v 1) P) (deletedCoord (0 : Fin 2) u) := by
    unfold fiberZeroTwo
    simp only [evalStdTwo, mul_zero, add_zero]
    rw [evalStdOne_fiberZeroTwoRow L 0 P (u 1) hdiv]
    unfold marginalFiberIntegral
    congr 1
    have hsum : ∑ j : Fin 1, deletedCoord (0 : Fin 2) u j = u 1 := by
      rw [Fin.sum_univ_one]; rfl
    rw [hsum]
    refine intervalIntegral.integral_congr (fun w _ => ?_)
    rw [← evalStdTwo_eq_evalIdxTwo]
    dsimp only
    have h0 : (0 : Fin 2).insertNth (α := fun _ => ℝ) w (deletedCoord (0 : Fin 2) u) 0 = w := rfl
    have h1 : (0 : Fin 2).insertNth (α := fun _ => ℝ) w (deletedCoord (0 : Fin 2) u) 1 = u 1 := rfl
    rw [h0, h1]
  have hf1 : evalStdTwo (u 1) (u 0) (fiberZeroTwo L P) =
      (L : ℝ) * marginalFiberIntegral 1 (1 : Fin 2)
        (fun v : Fin 2 → ℝ => evalStdTwo (v 0) (v 1) P) (deletedCoord (1 : Fin 2) u) := by
    unfold fiberZeroTwo
    simp only [evalStdTwo, mul_zero, add_zero]
    rw [evalStdOne_fiberZeroTwoRow L 0 P (u 0) hdiv]
    unfold marginalFiberIntegral
    congr 1
    have hsum : ∑ j : Fin 1, deletedCoord (1 : Fin 2) u j = u 0 := by
      rw [Fin.sum_univ_one]; rfl
    rw [hsum]
    refine intervalIntegral.integral_congr (fun w _ => ?_)
    rw [← evalStdTwo_eq_evalIdxTwo]
    dsimp only
    have h0 : (1 : Fin 2).insertNth (α := fun _ => ℝ) w (deletedCoord (1 : Fin 2) u) 0 = u 0 := rfl
    have h1 : (1 : Fin 2).insertNth (α := fun _ => ℝ) w (deletedCoord (1 : Fin 2) u) 1 = w := rfl
    rw [h0, h1, ← evalStdTwo_swapXYTwo, hsym]
  rw [hmult, Fin.sum_univ_two, Fin.sum_univ_two, hf0, hf1]
  push_cast; ring

/-- Scaled coordinate-0 fiber integral `L * ∫_0^{1 - y - z} P(u, y, z) du` as a 2D `PolyTwo` in `(y, z)`. -/
def fiberZeroThreePlane (L : Nat) : Nat → PolyThree → PolyTwo
  | _, [] => []
  | i, p :: ps =>
    addTwo (mulTwo (scaleTwo ((L / (i + 1) : Nat) : Int) (powTwo oneSubTwo (i + 1))) p)
      (fiberZeroThreePlane L (i + 1) ps)

def fiberZeroThree (L : Nat) (P : PolyThree) : PolyThree :=
  [fiberZeroThreePlane L 0 P]

lemma evalStdTwo_fiberZeroThreePlane (L i : Nat) (P : PolyThree) (y z : ℝ)
    (hdiv : dividesIndices L i P.length = true) :
    evalStdTwo y z (fiberZeroThreePlane L i P) =
      (L : ℝ) * ∫ u in (0 : ℝ)..(1 - y - z), evalIdxThree u y z i P := by
  induction P generalizing i with
  | nil => simp [fiberZeroThreePlane, evalStdTwo, evalIdxThree]
  | cons p ps ih =>
    simp only [List.length_cons, dividesIndices, Bool.and_eq_true, beq_iff_eq] at hdiv
    have hdvd : (i + 1) ∣ L := Nat.dvd_of_mod_eq_zero hdiv.1
    rw [fiberZeroThreePlane, evalStdTwo_addTwo, evalStdTwo_mulTwo, evalStdTwo_scaleTwo,
      evalStdTwo_powTwo, evalStdTwo_oneSubTwo, ih (i + 1) hdiv.2]
    have hcont1 : Continuous (fun u : ℝ => u ^ i * evalStdTwo y z p) :=
      (continuous_pow i).mul continuous_const
    have hcont2 : Continuous (fun u : ℝ => evalIdxThree u y z (i + 1) ps) := by
      have haux : ∀ (j : Nat) (Q : PolyThree), Continuous (fun u : ℝ => evalIdxThree u y z j Q) := by
        intro j Q
        induction Q generalizing j with
        | nil => exact continuous_const
        | cons q qs ihs =>
          simp only [evalIdxThree]
          exact ((continuous_pow j).mul continuous_const).add (ihs (j + 1))
      exact haux (i + 1) ps
    simp only [evalIdxThree]
    have hint_split :
        (∫ u in (0 : ℝ)..(1 - y - z), (u ^ i * evalStdTwo y z p + evalIdxThree u y z (i + 1) ps)) =
          (∫ u in (0 : ℝ)..(1 - y - z), u ^ i * evalStdTwo y z p) +
            (∫ u in (0 : ℝ)..(1 - y - z), evalIdxThree u y z (i + 1) ps) :=
      intervalIntegral.integral_add
        (hcont1.intervalIntegrable (μ := volume) 0 (1 - y - z))
        (hcont2.intervalIntegrable (μ := volume) 0 (1 - y - z))
    rw [hint_split, mul_add]
    congr 1
    have hpow_int : (∫ u in (0 : ℝ)..(1 - y - z), u ^ i * evalStdTwo y z p) =
        ((1 - y - z) ^ (i + 1) / ((i : ℝ) + 1)) * evalStdTwo y z p := by
      simp_rw [mul_comm (_ ^ i) (evalStdTwo y z p)]
      rw [intervalIntegral.integral_const_mul, intervalIntegral_pow_zero_left]
      ring
    rw [hpow_int]
    have hquot : (((L / (i + 1) : Nat) : Int) : ℝ) = (L : ℝ) / ((i : ℝ) + 1) := by
      rcases hdvd with ⟨q, rfl⟩
      rw [Nat.mul_div_cancel_left q (Nat.succ_pos i)]
      push_cast
      have hi1 : ((i : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hi1]
    rw [hquot]; ring

/-- Scaled `L_3(P)` polynomial `L * ∑_{j=0}^2 ∫_0^{1 - S_{-j}(t)} P(insertNth j w t_{-j}) dw`
for symmetric `P : PolyThree`. -/
def maynardOpPolyThree (L : Nat) (P : PolyThree) : PolyThree :=
  let fZero : PolyThree := fiberZeroThree L P
  let fOne : PolyThree := swapXYThree fZero
  let fTwo : PolyThree := swapYZThree fOne
  addThree (addThree fZero fOne) fTwo

/-- Scaled `A_4(P)` polynomial `(1 + x + y + z) * L * P - L * L_3(P)` for symmetric `P : PolyThree`. -/
def boundaryDefectPolyThree (L : Nat) (P : PolyThree) : PolyThree :=
  let multPoly : PolyThree := [[[1, 1], [1]], [[1]]] -- `1 + z + y + x`
  addThree (scaleThree (L : Int) (mulThree multPoly P))
    (scaleThree (-1) (maynardOpPolyThree L P))

lemma evalStdThree_maynardOpPolyThree (L : Nat) (P : PolyThree)
    (hxy : swapXYThree P = P) (hyz : swapYZThree P = P)
    (hdiv : dividesIndices L 0 P.length = true) (u : Fin 3 → ℝ) :
    evalStdThree (u 0) (u 1) (u 2) (maynardOpPolyThree L P) =
      (L : ℝ) * maynardSimplexOp (fun v : Fin 3 → ℝ => evalStdThree (v 0) (v 1) (v 2) P) u := by
  have hsym := isCoordSymmetric_of_swapsThree hxy hyz
  unfold maynardOpPolyThree maynardSimplexOp
  rw [evalStdThree_addThree, evalStdThree_addThree, evalStdThree_swapYZThree,
    evalStdThree_swapXYThree, evalStdThree_swapXYThree]
  have _ := hsym
  have hf0 : evalStdThree (u 0) (u 1) (u 2) (fiberZeroThree L P) =
      (L : ℝ) * marginalFiberIntegral 1 (0 : Fin 3)
        (fun v : Fin 3 → ℝ => evalStdThree (v 0) (v 1) (v 2) P) (deletedCoord (0 : Fin 3) u) := by
    unfold fiberZeroThree
    simp only [evalStdThree, mul_zero, add_zero]
    rw [evalStdTwo_fiberZeroThreePlane L 0 P (u 1) (u 2) hdiv]
    unfold marginalFiberIntegral
    have hsum : 1 - ∑ j : Fin 2, deletedCoord (0 : Fin 3) u j = 1 - u 1 - u 2 := by
      rw [Fin.sum_univ_two]
      have a0 : deletedCoord (0 : Fin 3) u 0 = u 1 := rfl
      have a1 : deletedCoord (0 : Fin 3) u 1 = u 2 := rfl
      rw [a0, a1]; ring
    rw [hsum]
    congr 1
    refine intervalIntegral.integral_congr (fun w _ => ?_)
    rw [← evalStdThree_eq_evalIdxThree]
    dsimp only
    have h0 : (0 : Fin 3).insertNth (α := fun _ => ℝ) w (deletedCoord (0 : Fin 3) u) 0 = w := rfl
    have h1 : (0 : Fin 3).insertNth (α := fun _ => ℝ) w (deletedCoord (0 : Fin 3) u) 1 = u 1 := rfl
    have h2 : (0 : Fin 3).insertNth (α := fun _ => ℝ) w (deletedCoord (0 : Fin 3) u) 2 = u 2 := rfl
    rw [h0, h1, h2]
  have hf1 : evalStdThree (u 1) (u 0) (u 2) (fiberZeroThree L P) =
      (L : ℝ) * marginalFiberIntegral 1 (1 : Fin 3)
        (fun v : Fin 3 → ℝ => evalStdThree (v 0) (v 1) (v 2) P) (deletedCoord (1 : Fin 3) u) := by
    unfold fiberZeroThree
    simp only [evalStdThree, mul_zero, add_zero]
    rw [evalStdTwo_fiberZeroThreePlane L 0 P (u 0) (u 2) hdiv]
    unfold marginalFiberIntegral
    have hsum : 1 - ∑ j : Fin 2, deletedCoord (1 : Fin 3) u j = 1 - u 0 - u 2 := by
      rw [Fin.sum_univ_two]
      have a0 : deletedCoord (1 : Fin 3) u 0 = u 0 := rfl
      have a1 : deletedCoord (1 : Fin 3) u 1 = u 2 := rfl
      rw [a0, a1]; ring
    rw [hsum]
    congr 1
    refine intervalIntegral.integral_congr (fun w _ => ?_)
    rw [← evalStdThree_eq_evalIdxThree]
    dsimp only
    have h0 : (1 : Fin 3).insertNth (α := fun _ => ℝ) w (deletedCoord (1 : Fin 3) u) 0 = u 0 := rfl
    have h1 : (1 : Fin 3).insertNth (α := fun _ => ℝ) w (deletedCoord (1 : Fin 3) u) 1 = w := rfl
    have h2 : (1 : Fin 3).insertNth (α := fun _ => ℝ) w (deletedCoord (1 : Fin 3) u) 2 = u 2 := rfl
    rw [h0, h1, h2, ← evalStdThree_swapXYThree, hxy]
  have hf2 : evalStdThree (u 2) (u 0) (u 1) (fiberZeroThree L P) =
      (L : ℝ) * marginalFiberIntegral 1 (2 : Fin 3)
        (fun v : Fin 3 → ℝ => evalStdThree (v 0) (v 1) (v 2) P) (deletedCoord (2 : Fin 3) u) := by
    unfold fiberZeroThree
    simp only [evalStdThree, mul_zero, add_zero]
    rw [evalStdTwo_fiberZeroThreePlane L 0 P (u 0) (u 1) hdiv]
    unfold marginalFiberIntegral
    have hsum : 1 - ∑ j : Fin 2, deletedCoord (2 : Fin 3) u j = 1 - u 0 - u 1 := by
      rw [Fin.sum_univ_two]
      have a0 : deletedCoord (2 : Fin 3) u 0 = u 0 := rfl
      have a1 : deletedCoord (2 : Fin 3) u 1 = u 1 := rfl
      rw [a0, a1]; ring
    rw [hsum]
    congr 1
    refine intervalIntegral.integral_congr (fun w _ => ?_)
    rw [← evalStdThree_eq_evalIdxThree]
    dsimp only
    have h0 : (2 : Fin 3).insertNth (α := fun _ => ℝ) w (deletedCoord (2 : Fin 3) u) 0 = u 0 := rfl
    have h1 : (2 : Fin 3).insertNth (α := fun _ => ℝ) w (deletedCoord (2 : Fin 3) u) 1 = u 1 := rfl
    have h2 : (2 : Fin 3).insertNth (α := fun _ => ℝ) w (deletedCoord (2 : Fin 3) u) 2 = w := rfl
    rw [h0, h1, h2]
    rw [← evalStdThree_swapXYThree, hxy, ← evalStdThree_swapYZThree, hyz]
  rw [Fin.sum_univ_three, hf0, hf1, hf2]
  ring

lemma evalStdThree_boundaryDefectPolyThree (L : Nat) (P : PolyThree)
    (hxy : swapXYThree P = P) (hyz : swapYZThree P = P)
    (hdiv : dividesIndices L 0 P.length = true) (u : Fin 3 → ℝ) :
    evalStdThree (u 0) (u 1) (u 2) (boundaryDefectPolyThree L P) =
      (L : ℝ) * boundaryDefectOp (fun v : Fin 3 → ℝ => evalStdThree (v 0) (v 1) (v 2) P) u := by
  unfold boundaryDefectPolyThree boundaryDefectOp
  rw [evalStdThree_addThree, evalStdThree_scaleThree, evalStdThree_mulThree,
    evalStdThree_scaleThree, evalStdThree_maynardOpPolyThree L P hxy hyz hdiv u]
  have hmult : evalStdThree (u 0) (u 1) (u 2) [[[1, 1], [1]], [[1]]] =
      1 + ∑ j : Fin 3, u j := by
    rw [Fin.sum_univ_three]
    simp [evalStdThree, evalStdTwo, evalStdOne]; ring
  rw [hmult]
  push_cast; ring

/-! ## Section 5: Exact integer-scaled simplex integrators on `R_2` and `R_3` -/

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

lemma factNat_eq_factorial (n : Nat) : factNat n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [factNat, Nat.factorial_succ, ih]

def validScaleRowTwo (M i : Nat) : Nat → PolyOne → Bool
  | _, [] => true
  | j, _ :: cs =>
    let num := factNat i * factNat j
    let den := factNat (i + j + 2)
    (den % num == 0) && (M % (den / num) == 0) && validScaleRowTwo M i (j + 1) cs

def validScalePlaneTwo (M : Nat) : Nat → PolyTwo → Bool
  | _, [] => true
  | i, r :: rs => validScaleRowTwo M i 0 r && validScalePlaneTwo M (i + 1) rs

def intRowTwo (M i : Nat) : Nat → PolyOne → Int
  | _, [] => 0
  | j, c :: cs =>
    let ratio := factNat (i + j + 2) / (factNat i * factNat j)
    c * ((M / ratio : Nat) : Int) + intRowTwo M i (j + 1) cs

def intPlaneTwo (M : Nat) : Nat → PolyTwo → Int
  | _, [] => 0
  | i, r :: rs => intRowTwo M i 0 r + intPlaneTwo M (i + 1) rs

lemma continuous_evalIdxOne (r : PolyOne) (j : Nat) :
    Continuous (fun y : ℝ => evalIdxOne y j r) := by
  induction r generalizing j with
  | nil => exact continuous_const
  | cons c cs ih =>
    simp only [evalIdxOne]
    exact (continuous_const.mul (continuous_pow j)).add (ih (j + 1))

lemma continuous_evalIdxTwo (P : PolyTwo) (i : Nat) :
    Continuous (fun u : Fin 2 → ℝ => evalIdxTwo (u 0) (u 1) i P) := by
  induction P generalizing i with
  | nil => exact continuous_const
  | cons r rs ih =>
    simp only [evalIdxTwo]
    exact (((continuous_apply 0).pow i).mul
      ((continuous_evalStdOne r).comp (continuous_apply 1))).add (ih (i + 1))

lemma intRowTwo_eq_setIntegral (M i j : Nat) (r : PolyOne)
    (hv : validScaleRowTwo M i j r = true) :
    (intRowTwo M i j r : ℝ) =
      (M : ℝ) * ∫ u in standardSimplex 2, (u 0) ^ i * evalIdxOne (u 1) j r := by
  have hK := isCompact_standardSimplex 2
  induction r generalizing j with
  | nil => simp [intRowTwo, evalIdxOne]
  | cons c cs ih =>
    simp only [validScaleRowTwo, Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨⟨hdiv1, hdiv2⟩, hv_rest⟩
    rw [intRowTwo, Int.cast_add, ih (j + 1) hv_rest]
    have hcongr : (∫ u in standardSimplex 2, (u 0) ^ i * evalIdxOne (u 1) j (c :: cs)) =
        (c : ℝ) * (∫ u in standardSimplex 2, (u 0) ^ i * (u 1) ^ j) +
          (∫ u in standardSimplex 2, (u 0) ^ i * evalIdxOne (u 1) (j + 1) cs) := by
      have hc1 : IntegrableOn (fun u : Fin 2 → ℝ => (c : ℝ) * ((u 0) ^ i * (u 1) ^ j))
          (standardSimplex 2) volume :=
        (continuous_const.mul (((continuous_apply 0).pow i).mul
          ((continuous_apply 1).pow j))).continuousOn.integrableOn_compact hK
      have hc2 : IntegrableOn (fun u : Fin 2 → ℝ => (u 0) ^ i * evalIdxOne (u 1) (j + 1) cs)
          (standardSimplex 2) volume :=
        (((continuous_apply 0).pow i).mul
          ((continuous_evalIdxOne cs (j + 1)).comp
            (continuous_apply 1))).continuousOn.integrableOn_compact hK
      have hfn : (fun u : Fin 2 → ℝ => (u 0) ^ i * evalIdxOne (u 1) j (c :: cs)) =
          fun u : Fin 2 → ℝ =>
            (c : ℝ) * ((u 0) ^ i * (u 1) ^ j) + (u 0) ^ i * evalIdxOne (u 1) (j + 1) cs := by
        ext u; simp [evalIdxOne]; ring
      rw [hfn, integral_add hc1 hc2, integral_const_mul]
    rw [hcongr, mul_add, setIntegral_standardSimplex_two_monomial]
    congr 1
    let num := i.factorial * j.factorial
    let den := (i + j + 2).factorial
    simp only [factNat_eq_factorial] at hdiv1 hdiv2 ⊢
    have hdvd1 : num ∣ den := Nat.dvd_of_mod_eq_zero hdiv1
    have hdvd2 : (den / num) ∣ M := Nat.dvd_of_mod_eq_zero hdiv2
    have hnum_pos : 0 < num := Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos j)
    rcases hdvd1 with ⟨ratio, hden_eq⟩
    have hratio_eq : (num * ratio) / num = ratio := Nat.mul_div_cancel_left ratio hnum_pos
    dsimp [num, den] at hden_eq hdvd2 hratio_eq
    rw [hden_eq, hratio_eq] at hdvd2 ⊢
    have hratio_pos : 0 < ratio := by
      by_contra h0
      have hr0 : ratio = 0 := by omega
      rw [hr0, mul_zero] at hden_eq
      exact (Nat.factorial_ne_zero _) hden_eq
    rcases hdvd2 with ⟨q, hM_eq⟩
    rw [hM_eq, Nat.mul_div_cancel_left q hratio_pos]
    push_cast
    have hnum_ne : (num : ℝ) ≠ 0 := by positivity
    have hratio_ne : (ratio : ℝ) ≠ 0 := by positivity
    field_simp [hnum_ne, hratio_ne]

theorem intPlaneTwo_eq_setIntegral (M : Nat) (P : PolyTwo)
    (hv : validScalePlaneTwo M 0 P = true) :
    (intPlaneTwo M 0 P : ℝ) =
      (M : ℝ) * ∫ u in standardSimplex 2, evalStdTwo (u 0) (u 1) P := by
  have hK := isCompact_standardSimplex 2
  have haux : ∀ (i : Nat) (Q : PolyTwo), validScalePlaneTwo M i Q = true →
      (intPlaneTwo M i Q : ℝ) =
        (M : ℝ) * ∫ u in standardSimplex 2, evalIdxTwo (u 0) (u 1) i Q := by
    intro i Q
    induction Q generalizing i with
    | nil => intro _; simp [intPlaneTwo, evalIdxTwo]
    | cons r rs ih =>
      intro hvQ
      simp only [validScalePlaneTwo, Bool.and_eq_true] at hvQ
      rw [intPlaneTwo, Int.cast_add, intRowTwo_eq_setIntegral M i 0 r hvQ.1, ih (i + 1) hvQ.2]
      have hc1 : IntegrableOn (fun u : Fin 2 → ℝ => (u 0) ^ i * evalStdOne (u 1) r)
          (standardSimplex 2) volume :=
        (((continuous_apply 0).pow i).mul
          ((continuous_evalStdOne r).comp (continuous_apply 1))).continuousOn.integrableOn_compact hK
      have hc2 : IntegrableOn (fun u : Fin 2 → ℝ => evalIdxTwo (u 0) (u 1) (i + 1) rs)
          (standardSimplex 2) volume :=
        (continuous_evalIdxTwo rs (i + 1)).continuousOn.integrableOn_compact hK
      have hfn : (fun u : Fin 2 → ℝ => evalIdxTwo (u 0) (u 1) i (r :: rs)) =
          fun u : Fin 2 → ℝ => (u 0) ^ i * evalStdOne (u 1) r + evalIdxTwo (u 0) (u 1) (i + 1) rs :=
        rfl
      rw [hfn, integral_add hc1 hc2, mul_add]
      simp_rw [← evalStdOne_eq_evalIdxOne]
  rw [haux 0 P hv]
  congr 1
  refine setIntegral_congr_fun (measurableSet_standardSimplex 2) (fun u _ => ?_)
  exact (evalStdTwo_eq_evalIdxTwo (u 0) (u 1) P).symm

def validScaleRowThree (M i j : Nat) : Nat → PolyOne → Bool
  | _, [] => true
  | k, _ :: cs =>
    let num := factNat i * factNat j * factNat k
    let den := factNat (i + j + k + 3)
    (den % num == 0) && (M % (den / num) == 0) && validScaleRowThree M i j (k + 1) cs

def validScalePlaneThree (M i : Nat) : Nat → PolyTwo → Bool
  | _, [] => true
  | j, r :: rs => validScaleRowThree M i j 0 r && validScalePlaneThree M i (j + 1) rs

def validScaleCubeThree (M : Nat) : Nat → PolyThree → Bool
  | _, [] => true
  | i, p :: ps => validScalePlaneThree M i 0 p && validScaleCubeThree M (i + 1) ps

def intRowThree (M i j : Nat) : Nat → PolyOne → Int
  | _, [] => 0
  | k, c :: cs =>
    let ratio := factNat (i + j + k + 3) / (factNat i * factNat j * factNat k)
    c * ((M / ratio : Nat) : Int) + intRowThree M i j (k + 1) cs

def intPlaneThree (M i : Nat) : Nat → PolyTwo → Int
  | _, [] => 0
  | j, r :: rs => intRowThree M i j 0 r + intPlaneThree M i (j + 1) rs

def intCubeThree (M : Nat) : Nat → PolyThree → Int
  | _, [] => 0
  | i, p :: ps => intPlaneThree M i 0 p + intCubeThree M (i + 1) ps

lemma continuous_evalIdxThree (P : PolyThree) (i : Nat) :
    Continuous (fun u : Fin 3 → ℝ => evalIdxThree (u 0) (u 1) (u 2) i P) := by
  induction P generalizing i with
  | nil => exact continuous_const
  | cons p ps ih =>
    simp only [evalIdxThree]
    let proj : (Fin 3 → ℝ) → (Fin 2 → ℝ) := fun u => ![u 1, u 2]
    have hproj : Continuous proj := continuous_pi (fun j => by
      fin_cases j
      · exact continuous_apply 1
      · exact continuous_apply 2)
    exact (((continuous_apply 0).pow i).mul ((continuous_evalStdTwo p).comp hproj)).add (ih (i + 1))

lemma intRowThree_eq_setIntegral (M i j k : Nat) (r : PolyOne)
    (hv : validScaleRowThree M i j k r = true) :
    (intRowThree M i j k r : ℝ) =
      (M : ℝ) * ∫ u in standardSimplex 3,
        (u 0) ^ i * (u 1) ^ j * evalIdxOne (u 2) k r := by
  have hK := isCompact_standardSimplex 3
  induction r generalizing k with
  | nil => simp [intRowThree, evalIdxOne]
  | cons c cs ih =>
    simp only [validScaleRowThree, Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨⟨hdiv1, hdiv2⟩, hv_rest⟩
    rw [intRowThree, Int.cast_add, ih (k + 1) hv_rest]
    have hc1 : IntegrableOn (fun u : Fin 3 → ℝ => (c : ℝ) * ((u 0) ^ i * (u 1) ^ j * (u 2) ^ k))
        (standardSimplex 3) volume :=
      (continuous_const.mul ((((continuous_apply 0).pow i).mul
        ((continuous_apply 1).pow j)).mul
          ((continuous_apply 2).pow k))).continuousOn.integrableOn_compact hK
    have hc2 : IntegrableOn
        (fun u : Fin 3 → ℝ => (u 0) ^ i * (u 1) ^ j * evalIdxOne (u 2) (k + 1) cs)
        (standardSimplex 3) volume :=
      ((((continuous_apply 0).pow i).mul ((continuous_apply 1).pow j)).mul
        ((continuous_evalIdxOne cs (k + 1)).comp
          (continuous_apply 2))).continuousOn.integrableOn_compact hK
    have hfn : (fun u : Fin 3 → ℝ => (u 0) ^ i * (u 1) ^ j * evalIdxOne (u 2) k (c :: cs)) =
        fun u : Fin 3 → ℝ =>
          (c : ℝ) * ((u 0) ^ i * (u 1) ^ j * (u 2) ^ k) +
            (u 0) ^ i * (u 1) ^ j * evalIdxOne (u 2) (k + 1) cs := by
      ext u; simp [evalIdxOne]; ring
    rw [hfn, integral_add hc1 hc2, integral_const_mul, mul_add,
      setIntegral_standardSimplex_three_monomial]
    congr 1
    let num := i.factorial * j.factorial * k.factorial
    let den := (i + j + k + 3).factorial
    simp only [factNat_eq_factorial] at hdiv1 hdiv2 ⊢
    have hdvd1 : num ∣ den := Nat.dvd_of_mod_eq_zero hdiv1
    have hdvd2 : (den / num) ∣ M := Nat.dvd_of_mod_eq_zero hdiv2
    have hnum_pos : 0 < num :=
      Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos j)) (Nat.factorial_pos k)
    rcases hdvd1 with ⟨ratio, hden_eq⟩
    have hratio_eq : (num * ratio) / num = ratio := Nat.mul_div_cancel_left ratio hnum_pos
    dsimp [num, den] at hden_eq hdvd2 hratio_eq
    rw [hden_eq, hratio_eq] at hdvd2 ⊢
    have hratio_pos : 0 < ratio := by
      by_contra h0
      have hr0 : ratio = 0 := by omega
      rw [hr0, mul_zero] at hden_eq
      exact (Nat.factorial_ne_zero _) hden_eq
    rcases hdvd2 with ⟨q, hM_eq⟩
    rw [hM_eq, Nat.mul_div_cancel_left q hratio_pos]
    push_cast
    have hnum_ne : (num : ℝ) ≠ 0 := by positivity
    have hratio_ne : (ratio : ℝ) ≠ 0 := by positivity
    field_simp [hnum_ne, hratio_ne]

lemma intPlaneThree_eq_setIntegral (M i j : Nat) (p : PolyTwo)
    (hv : validScalePlaneThree M i j p = true) :
    (intPlaneThree M i j p : ℝ) =
      (M : ℝ) * ∫ u in standardSimplex 3,
        (u 0) ^ i * evalIdxTwo (u 1) (u 2) j p := by
  have hK := isCompact_standardSimplex 3
  induction p generalizing j with
  | nil => simp [intPlaneThree, evalIdxTwo]
  | cons r rs ih =>
    simp only [validScalePlaneThree, Bool.and_eq_true] at hv
    rw [intPlaneThree, Int.cast_add, intRowThree_eq_setIntegral M i j 0 r hv.1, ih (j + 1) hv.2]
    have hc1 : IntegrableOn (fun u : Fin 3 → ℝ => (u 0) ^ i * ((u 1) ^ j * evalStdOne (u 2) r))
        (standardSimplex 3) volume :=
      (((continuous_apply 0).pow i).mul (((continuous_apply 1).pow j).mul
        ((continuous_evalStdOne r).comp
          (continuous_apply 2)))).continuousOn.integrableOn_compact hK
    have hc2 : IntegrableOn (fun u : Fin 3 → ℝ => (u 0) ^ i * evalIdxTwo (u 1) (u 2) (j + 1) rs)
        (standardSimplex 3) volume := by
      let proj : (Fin 3 → ℝ) → (Fin 2 → ℝ) := fun u => ![u 1, u 2]
      have hproj : Continuous proj := continuous_pi (fun l => by
        fin_cases l
        · exact continuous_apply 1
        · exact continuous_apply 2)
      exact (((continuous_apply 0).pow i).mul
        ((continuous_evalIdxTwo rs (j + 1)).comp hproj)).continuousOn.integrableOn_compact hK
    have hfn : (fun u : Fin 3 → ℝ => (u 0) ^ i * evalIdxTwo (u 1) (u 2) j (r :: rs)) =
        fun u : Fin 3 → ℝ =>
          (u 0) ^ i * ((u 1) ^ j * evalStdOne (u 2) r) +
            (u 0) ^ i * evalIdxTwo (u 1) (u 2) (j + 1) rs := by
      ext u; simp [evalIdxTwo]; ring
    rw [hfn, integral_add hc1 hc2, mul_add]
    congr 1
    congr 1
    refine setIntegral_congr_fun (measurableSet_standardSimplex 3) (fun u _ => ?_)
    rw [← evalStdOne_eq_evalIdxOne]; ring

theorem intCubeThree_eq_setIntegral (M : Nat) (P : PolyThree)
    (hv : validScaleCubeThree M 0 P = true) :
    (intCubeThree M 0 P : ℝ) =
      (M : ℝ) * ∫ u in standardSimplex 3, evalStdThree (u 0) (u 1) (u 2) P := by
  have hK := isCompact_standardSimplex 3
  have haux : ∀ (i : Nat) (Q : PolyThree), validScaleCubeThree M i Q = true →
      (intCubeThree M i Q : ℝ) =
        (M : ℝ) * ∫ u in standardSimplex 3, evalIdxThree (u 0) (u 1) (u 2) i Q := by
    intro i Q
    induction Q generalizing i with
    | nil => intro _; simp [intCubeThree, evalIdxThree]
    | cons p ps ih =>
      intro hvQ
      simp only [validScaleCubeThree, Bool.and_eq_true] at hvQ
      rw [intCubeThree, Int.cast_add, intPlaneThree_eq_setIntegral M i 0 p hvQ.1, ih (i + 1) hvQ.2]
      let proj : (Fin 3 → ℝ) → (Fin 2 → ℝ) := fun u => ![u 1, u 2]
      have hproj : Continuous proj := continuous_pi (fun l => by
        fin_cases l
        · exact continuous_apply 1
        · exact continuous_apply 2)
      have hc1 : IntegrableOn (fun u : Fin 3 → ℝ => (u 0) ^ i * evalStdTwo (u 1) (u 2) p)
          (standardSimplex 3) volume :=
        (((continuous_apply 0).pow i).mul
          ((continuous_evalStdTwo p).comp hproj)).continuousOn.integrableOn_compact hK
      have hc2 : IntegrableOn (fun u : Fin 3 → ℝ => evalIdxThree (u 0) (u 1) (u 2) (i + 1) ps)
          (standardSimplex 3) volume :=
        (continuous_evalIdxThree ps (i + 1)).continuousOn.integrableOn_compact hK
      have hfn : (fun u : Fin 3 → ℝ => evalIdxThree (u 0) (u 1) (u 2) i (p :: ps)) =
          fun u : Fin 3 → ℝ =>
            (u 0) ^ i * evalStdTwo (u 1) (u 2) p +
              evalIdxThree (u 0) (u 1) (u 2) (i + 1) ps := rfl
      rw [hfn, integral_add hc1 hc2, mul_add]
      congr 1
      congr 1
      refine setIntegral_congr_fun (measurableSet_standardSimplex 3) (fun u _ => ?_)
      rw [← evalStdTwo_eq_evalIdxTwo]
  rw [haux 0 P hv]
  congr 1
  refine setIntegral_congr_fun (measurableSet_standardSimplex 3) (fun u _ => ?_)
  exact (evalStdThree_eq_evalIdxThree (u 0) (u 1) (u 2) P).symm

/-! ## Section 6: Homogeneous barycentric Bernstein polynomials, homogenization, and elevation -/

/-- Homogeneous 1D barycentric evaluation `∑_k c_k y^k w^{rem - k}`. -/
def evalBaryRow (y w : ℝ) (rem : Nat) : Nat → PolyOne → ℝ
  | _, [] => 0
  | k, c :: cs => (c : ℝ) * y ^ k * w ^ (rem - k) + evalBaryRow y w rem (k + 1) cs

/-- Homogeneous 2D barycentric evaluation `∑_{i, j} c_{i, j} x^i y^j w^{D - i - j}`. -/
def evalBaryPlane (x y w : ℝ) (D : Nat) : Nat → PolyTwo → ℝ
  | _, [] => 0
  | i, r :: rs => x ^ i * evalBaryRow y w (D - i) 0 r + evalBaryPlane x y w D (i + 1) rs

/-- Homogeneous 3D barycentric evaluation `∑_{i, j, k} c_{i, j, k} x^i y^j z^k w^{D - i - j - k}`. -/
def evalBaryCube (x y z w : ℝ) (D : Nat) : Nat → PolyThree → ℝ
  | _, [] => 0
  | i, p :: ps => x ^ i * evalBaryPlane y z w (D - i) 0 p + evalBaryCube x y z w D (i + 1) ps

def validBaryRow (rem : Nat) : Nat → PolyOne → Bool
  | _, [] => true
  | k, _ :: cs => decide (k ≤ rem) && validBaryRow rem (k + 1) cs

def validBaryPlane (D : Nat) : Nat → PolyTwo → Bool
  | _, [] => true
  | i, r :: rs => decide (i ≤ D) && validBaryRow (D - i) 0 r && validBaryPlane D (i + 1) rs

def validBaryCube (D : Nat) : Nat → PolyThree → Bool
  | _, [] => true
  | i, p :: ps => decide (i ≤ D) && validBaryPlane (D - i) 0 p && validBaryCube D (i + 1) ps

lemma evalBaryRow_addOne (y w : ℝ) (rem k : Nat) (a b : PolyOne) :
    evalBaryRow y w rem k (addOne a b) = evalBaryRow y w rem k a + evalBaryRow y w rem k b := by
  induction a generalizing b k with
  | nil => simp [addOne, evalBaryRow]
  | cons c cs ih =>
    cases b with
    | nil => simp [addOne, evalBaryRow]
    | cons d ds =>
      simp only [addOne, evalBaryRow, ih, Int.cast_add]
      ring

lemma evalBaryPlane_addTwo (x y w : ℝ) (D i : Nat) (a b : PolyTwo) :
    evalBaryPlane x y w D i (addTwo a b) =
      evalBaryPlane x y w D i a + evalBaryPlane x y w D i b := by
  induction a generalizing b i with
  | nil => simp [addTwo, evalBaryPlane]
  | cons r rs ih =>
    cases b with
    | nil => simp [addTwo, evalBaryPlane]
    | cons s ss =>
      simp only [addTwo, evalBaryPlane, evalBaryRow_addOne, ih]
      ring

lemma evalBaryCube_addThree (x y z w : ℝ) (D i : Nat) (a b : PolyThree) :
    evalBaryCube x y z w D i (addThree a b) =
      evalBaryCube x y z w D i a + evalBaryCube x y z w D i b := by
  induction a generalizing b i with
  | nil => simp [addThree, evalBaryCube]
  | cons p ps ih =>
    cases b with
    | nil => simp [addThree, evalBaryCube]
    | cons q qs =>
      simp only [addThree, evalBaryCube, evalBaryPlane_addTwo, ih]
      ring

lemma validBaryRow_addOne {rem k : Nat} {a b : PolyOne}
    (ha : validBaryRow rem k a = true) (hb : validBaryRow rem k b = true) :
    validBaryRow rem k (addOne a b) = true := by
  induction a generalizing b k with
  | nil => simpa [addOne] using hb
  | cons c cs ih =>
    cases b with
    | nil => simpa [addOne] using ha
    | cons d ds =>
      simp only [addOne, validBaryRow, Bool.and_eq_true] at ha hb ⊢
      exact ⟨ha.1, ih ha.2 hb.2⟩

lemma validBaryPlane_addTwo {D i : Nat} {a b : PolyTwo}
    (ha : validBaryPlane D i a = true) (hb : validBaryPlane D i b = true) :
    validBaryPlane D i (addTwo a b) = true := by
  induction a generalizing b i with
  | nil => simpa [addTwo] using hb
  | cons r rs ih =>
    cases b with
    | nil => simpa [addTwo] using ha
    | cons s ss =>
      simp only [addTwo, validBaryPlane, Bool.and_eq_true] at ha hb ⊢
      exact ⟨⟨ha.1.1, validBaryRow_addOne ha.1.2 hb.1.2⟩, ih ha.2 hb.2⟩

lemma validBaryCube_addThree {D i : Nat} {a b : PolyThree}
    (ha : validBaryCube D i a = true) (hb : validBaryCube D i b = true) :
    validBaryCube D i (addThree a b) = true := by
  induction a generalizing b i with
  | nil => simpa [addThree] using hb
  | cons p ps ih =>
    cases b with
    | nil => simpa [addThree] using ha
    | cons q qs =>
      simp only [addThree, validBaryCube, Bool.and_eq_true] at ha hb ⊢
      exact ⟨⟨ha.1.1, validBaryPlane_addTwo ha.1.2 hb.1.2⟩, ih ha.2 hb.2⟩

/-- 2D degree elevation: multiply homogeneous degree-`D` barycentric `P(x, y, w)` by `x + y + w`. -/
def elevateTwo (P : PolyTwo) : PolyTwo :=
  let wy := P.map (fun row => addOne row (0 :: row))
  let xP := [] :: P
  addTwo wy xP

/-- 3D degree elevation: multiply homogeneous degree-`D` barycentric `P(x, y, z, w)` by `x + y + z + w`. -/
def elevateThree (P : PolyThree) : PolyThree :=
  let wz := P.map (fun plane => plane.map (fun row => addOne row (0 :: row)))
  let yP := P.map (fun plane => [] :: plane)
  let xP := [] :: P
  addThree (addThree wz yP) xP

def elevateThreeIter : Nat → PolyThree → PolyThree
  | 0, P => P
  | n + 1, P => elevateThreeIter n (elevateThree P)

lemma evalBaryRow_inc_rem (y w : ℝ) (rem k : Nat) (r : PolyOne)
    (hv : validBaryRow rem k r = true) :
    evalBaryRow y w (rem + 1) k r = w * evalBaryRow y w rem k r ∧
      validBaryRow (rem + 1) k r = true := by
  induction r generalizing k with
  | nil => simp [evalBaryRow, validBaryRow]
  | cons c cs ih =>
    simp only [validBaryRow, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases ih (k + 1) hv.2 with ⟨ih_ev, ih_v⟩
    have hsub : rem + 1 - k = (rem - k) + 1 := by omega
    refine ⟨?_, ?_⟩
    · simp only [evalBaryRow, hsub, pow_succ', ih_ev]; ring
    · simp only [validBaryRow, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, ih_v⟩

lemma evalBaryRow_shift_k (y w : ℝ) (rem k : Nat) (r : PolyOne)
    (hv : validBaryRow rem k r = true) :
    evalBaryRow y w (rem + 1) (k + 1) r = y * evalBaryRow y w rem k r ∧
      validBaryRow (rem + 1) (k + 1) r = true := by
  induction r generalizing k with
  | nil => simp [evalBaryRow, validBaryRow]
  | cons c cs ih =>
    simp only [validBaryRow, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases ih (k + 1) hv.2 with ⟨ih_ev, ih_v⟩
    have hsub : rem + 1 - (k + 1) = rem - k := by omega
    refine ⟨?_, ?_⟩
    · simp only [evalBaryRow, hsub, pow_succ', ih_ev]; ring
    · simp only [validBaryRow, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, ih_v⟩

lemma evalBaryPlane_elevateTwo (x y w : ℝ) (D : Nat) (P : PolyTwo)
    (hv : validBaryPlane D 0 P = true) :
    evalBaryPlane x y w (D + 1) 0 (elevateTwo P) =
      (w + y + x) * evalBaryPlane x y w D 0 P ∧
      validBaryPlane (D + 1) 0 (elevateTwo P) = true := by
  have hwy : ∀ (i : Nat) (Q : PolyTwo), validBaryPlane D i Q = true →
      evalBaryPlane x y w (D + 1) i (Q.map (fun row => addOne row (0 :: row))) =
        (w + y) * evalBaryPlane x y w D i Q ∧
        validBaryPlane (D + 1) i (Q.map (fun row => addOne row (0 :: row))) = true := by
    intro i Q
    induction Q generalizing i with
    | nil => intro _; simp [evalBaryPlane, validBaryPlane]
    | cons r rs ih =>
      intro hvQ
      simp only [validBaryPlane, Bool.and_eq_true, decide_eq_true_eq] at hvQ
      rcases ih (i + 1) hvQ.2 with ⟨ih_ev, ih_v⟩
      have hsub : D + 1 - i = (D - i) + 1 := by omega
      rcases evalBaryRow_inc_rem y w (D - i) 0 r hvQ.1.2 with ⟨h1_ev, h1_v⟩
      rcases evalBaryRow_shift_k y w (D - i) 0 r hvQ.1.2 with ⟨h2_ev, h2_v⟩
      have h0r_ev : evalBaryRow y w ((D - i) + 1) 0 (0 :: r) = y * evalBaryRow y w (D - i) 0 r := by
        simp [evalBaryRow, h2_ev]
      have h0r_v : validBaryRow ((D - i) + 1) 0 (0 :: r) = true := by
        simp [validBaryRow, h2_v]
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, evalBaryPlane, hsub, evalBaryRow_addOne, h1_ev, h0r_ev, ih_ev]
        ring
      · simp only [List.map_cons, validBaryPlane, hsub, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by omega, validBaryRow_addOne h1_v h0r_v⟩, ih_v⟩
  have hxP : ∀ (i : Nat) (Q : PolyTwo), validBaryPlane D i Q = true →
      evalBaryPlane x y w (D + 1) (i + 1) Q = x * evalBaryPlane x y w D i Q ∧
        validBaryPlane (D + 1) (i + 1) Q = true := by
    intro i Q
    induction Q generalizing i with
    | nil => intro _; simp [evalBaryPlane, validBaryPlane]
    | cons r rs ih =>
      intro hvQ
      simp only [validBaryPlane, Bool.and_eq_true, decide_eq_true_eq] at hvQ
      rcases ih (i + 1) hvQ.2 with ⟨ih_ev, ih_v⟩
      have hsub : D + 1 - (i + 1) = D - i := by omega
      refine ⟨?_, ?_⟩
      · simp only [evalBaryPlane, hsub, pow_succ', ih_ev]; ring
      · simp only [validBaryPlane, hsub, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by omega, hvQ.1.2⟩, ih_v⟩
  rcases hwy 0 P hv with ⟨hwy_ev, hwy_v⟩
  rcases hxP 0 P hv with ⟨hx_ev, hx_v⟩
  unfold elevateTwo
  refine ⟨?_, validBaryPlane_addTwo hwy_v (by simp [validBaryPlane, validBaryRow, hx_v])⟩
  rw [evalBaryPlane_addTwo, hwy_ev]
  simp only [evalBaryPlane, evalBaryRow, mul_zero, zero_add, hx_ev]
  ring

lemma evalBaryCube_elevateThree (x y z w : ℝ) (D : Nat) (P : PolyThree)
    (hv : validBaryCube D 0 P = true) :
    evalBaryCube x y z w (D + 1) 0 (elevateThree P) =
      (w + z + y + x) * evalBaryCube x y z w D 0 P ∧
      validBaryCube (D + 1) 0 (elevateThree P) = true := by
  -- Note: `addTwo (plane.map (fun row => addOne row (0 :: row))) ([] :: plane)` IS `elevateTwo plane`!
  have hwzy : ∀ (i : Nat) (Q : PolyThree), validBaryCube D i Q = true →
      let wz := Q.map (fun plane => plane.map (fun row => addOne row (0 :: row)))
      let yQ := Q.map (fun plane => [] :: plane)
      evalBaryCube x y z w (D + 1) i (addThree wz yQ) =
        (w + z + y) * evalBaryCube x y z w D i Q ∧
        validBaryCube (D + 1) i (addThree wz yQ) = true := by
    intro i Q
    induction Q generalizing i with
    | nil => intro _; simp [addThree, evalBaryCube, validBaryCube]
    | cons p ps ih =>
      intro hvQ
      simp only [validBaryCube, Bool.and_eq_true, decide_eq_true_eq] at hvQ
      rcases ih (i + 1) hvQ.2 with ⟨ih_ev, ih_v⟩
      have hsub : D + 1 - i = (D - i) + 1 := by omega
      rcases evalBaryPlane_elevateTwo y z w (D - i) p hvQ.1.2 with ⟨hp_ev, hp_v⟩
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, addThree, evalBaryCube, hsub]
        change x ^ i * evalBaryPlane y z w ((D - i) + 1) 0 (elevateTwo p) +
          evalBaryCube x y z w (D + 1) (i + 1) _ = _
        rw [hp_ev, ih_ev]; ring
      · simp only [List.map_cons, addThree, validBaryCube, hsub, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨⟨by omega, hp_v⟩, ih_v⟩
  have hxP : ∀ (i : Nat) (Q : PolyThree), validBaryCube D i Q = true →
      evalBaryCube x y z w (D + 1) (i + 1) Q = x * evalBaryCube x y z w D i Q ∧
        validBaryCube (D + 1) (i + 1) Q = true := by
    intro i Q
    induction Q generalizing i with
    | nil => intro _; simp [evalBaryCube, validBaryCube]
    | cons p ps ih =>
      intro hvQ
      simp only [validBaryCube, Bool.and_eq_true, decide_eq_true_eq] at hvQ
      rcases ih (i + 1) hvQ.2 with ⟨ih_ev, ih_v⟩
      have hsub : D + 1 - (i + 1) = D - i := by omega
      refine ⟨?_, ?_⟩
      · simp only [evalBaryCube, hsub, pow_succ', ih_ev]; ring
      · simp only [validBaryCube, hsub, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by omega, hvQ.1.2⟩, ih_v⟩
  rcases hwzy 0 P hv with ⟨hwzy_ev, hwzy_v⟩
  rcases hxP 0 P hv with ⟨hx_ev, hx_v⟩
  unfold elevateThree
  refine ⟨?_, validBaryCube_addThree hwzy_v
    (by simp [validBaryCube, validBaryPlane, hx_v])⟩
  rw [evalBaryCube_addThree, hwzy_ev]
  simp only [evalBaryCube, evalBaryPlane, mul_zero, zero_add, hx_ev]
  ring

lemma evalBaryCube_elevateThreeIter_on_simplex (n D : Nat) (P : PolyThree)
    (hv : validBaryCube D 0 P = true) (x y z : ℝ) :
    evalBaryCube x y z (1 - x - y - z) (D + n) 0 (elevateThreeIter n P) =
      evalBaryCube x y z (1 - x - y - z) D 0 P := by
  induction n generalizing D P with
  | zero => simp [elevateThreeIter]
  | succ n ih =>
    rcases evalBaryCube_elevateThree x y z (1 - x - y - z) D P hv with ⟨hev, hv'⟩
    have hsum1 : (1 - x - y - z) + z + y + x = 1 := by ring
    rw [hsum1, one_mul] at hev
    rw [elevateThreeIter, Nat.add_succ, ← Nat.succ_add, ih (D + 1) (elevateThree P) hv', hev]

/-! ### Standard-to-barycentric homogenization (`stdToBaryTwo`, `stdToBaryThree`) and positivity -/

def sliceRow (target : Nat) : Nat → PolyOne → PolyOne
  | _, [] => []
  | k, c :: cs =>
    if target < k then []
    else (if k == target then c else 0) :: sliceRow target (k + 1) cs

def slicePlane (target : Nat) : Nat → PolyTwo → PolyTwo
  | _, [] => []
  | j, r :: rs =>
    if target < j then []
    else sliceRow (target - j) 0 r :: slicePlane target (j + 1) rs

def sliceCube (target : Nat) : Nat → PolyThree → PolyThree
  | _, [] => []
  | i, p :: ps =>
    if target < i then []
    else slicePlane (target - i) 0 p :: sliceCube target (i + 1) ps

def degBoundRow (D base : Nat) : Nat → PolyOne → Bool
  | _, [] => true
  | k, c :: cs => (decide (c = 0) || decide (base + k ≤ D)) && degBoundRow D base (k + 1) cs

def degBoundPlane (D base : Nat) : Nat → PolyTwo → Bool
  | _, [] => true
  | j, r :: rs => degBoundRow D (base + j) 0 r && degBoundPlane D base (j + 1) rs

def degBoundCube (D : Nat) : Nat → PolyThree → Bool
  | _, [] => true
  | i, p :: ps => degBoundPlane D i 0 p && degBoundCube D (i + 1) ps

lemma sliceRow_cons (target k : Nat) (c : Int) (cs : PolyOne) :
    sliceRow target k (c :: cs) =
      if target < k then []
      else (if k == target then c else 0) :: sliceRow target (k + 1) cs := rfl

lemma slicePlane_cons (target j : Nat) (r : PolyOne) (rs : PolyTwo) :
    slicePlane target j (r :: rs) =
      if target < j then []
      else sliceRow (target - j) 0 r :: slicePlane target (j + 1) rs := rfl

lemma sliceCube_cons (target i : Nat) (p : PolyTwo) (ps : PolyThree) :
    sliceCube target i (p :: ps) =
      if target < i then []
      else slicePlane (target - i) 0 p :: sliceCube target (i + 1) ps := rfl

lemma validBaryRow_sliceRow (target k : Nat) (r : PolyOne) :
    validBaryRow target k (sliceRow target k r) = true := by
  induction r generalizing k with
  | nil => simp [sliceRow, validBaryRow]
  | cons c cs ih =>
    rw [sliceRow_cons]
    by_cases hlt : target < k
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
      simp only [validBaryRow, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, ih (k + 1)⟩

lemma validBaryPlane_slicePlane (target j : Nat) (P : PolyTwo) :
    validBaryPlane target j (slicePlane target j P) = true := by
  induction P generalizing j with
  | nil => simp [slicePlane, validBaryPlane]
  | cons r rs ih =>
    rw [slicePlane_cons]
    by_cases hlt : target < j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
      simp only [validBaryPlane, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, validBaryRow_sliceRow (target - j) 0 r⟩, ih (j + 1)⟩

lemma validBaryCube_sliceCube (target i : Nat) (P : PolyThree) :
    validBaryCube target i (sliceCube target i P) = true := by
  induction P generalizing i with
  | nil => simp [sliceCube, validBaryCube]
  | cons p ps ih =>
    rw [sliceCube_cons]
    by_cases hlt : target < i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
      simp only [validBaryCube, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, validBaryPlane_slicePlane (target - i) 0 p⟩, ih (i + 1)⟩

lemma sum_evalBaryRow_sliceRow (D base k : Nat) (r : PolyOne) (y w : ℝ)
    (hdeg : degBoundRow D base k r = true) :
    (∑ d ∈ Finset.range (D + 1),
      if base ≤ d then evalBaryRow y w (d - base) k (sliceRow (d - base) k r) else 0) =
      evalIdxOne y k r := by
  induction r generalizing k with
  | nil => simp [sliceRow, evalBaryRow, evalIdxOne]
  | cons c cs ih =>
    simp only [degBoundRow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hdeg
    have hstep : ∀ d : Nat,
        (if base ≤ d then evalBaryRow y w (d - base) k (sliceRow (d - base) k (c :: cs)) else 0) =
          (if d = base + k then (c : ℝ) * y ^ k else 0) +
            (if base ≤ d then
              evalBaryRow y w (d - base) (k + 1) (sliceRow (d - base) (k + 1) cs) else 0) := by
      intro d
      by_cases hbd : base ≤ d
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hbd), ite_eq_left_of_eq_true _ _ (eq_true hbd)]
        rw [sliceRow_cons]
        by_cases hlt : d - base < k
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
          have hlt' : d - base < k + 1 := by omega
          have hne : d ≠ base + k := by omega
          have hEmpty : sliceRow (d - base) (k + 1) cs = [] := by
            cases cs with
            | nil => rfl
            | cons _ _ => rw [sliceRow_cons, ite_eq_left_of_eq_true _ _ (eq_true hlt')]
          rw [hEmpty, ite_eq_right_of_eq_false _ _ (eq_false hne)]
          simp [evalBaryRow]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), evalBaryRow]
          by_cases heq : k = d - base
          · have hd_eq : d = base + k := by omega
            have hsub0 : d - base - k = 0 := by omega
            have hbeq : (k == d - base) = true := beq_iff_eq.mpr heq
            rw [hbeq, ite_eq_left_of_eq_true _ _ (eq_true hd_eq), hsub0]
            simp
          · have hd_ne : d ≠ base + k := by omega
            have hbeq : (k == d - base) = false := beq_false_of_ne heq
            rw [hbeq, ite_eq_right_of_eq_false _ _ (eq_false hd_ne)]
            simp
      · have hd_ne : d ≠ base + k := by omega
        simp [hbd, hd_ne]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ih (k + 1) hdeg.2, evalIdxOne]
    congr 1
    rcases hdeg.1 with hc0 | hle
    · subst hc0; simp
    · rw [← Finset.sum_filter]
      have hfilt : (Finset.range (D + 1)).filter (fun d => d = base + k) = {base + k} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      rw [hfilt, Finset.sum_singleton]

lemma sum_evalBaryPlane_slicePlane (D base j : Nat) (P : PolyTwo) (x y w : ℝ)
    (hdeg : degBoundPlane D base j P = true) :
    (∑ d ∈ Finset.range (D + 1),
      if base ≤ d then evalBaryPlane x y w (d - base) j (slicePlane (d - base) j P) else 0) =
      evalIdxTwo x y j P := by
  induction P generalizing j with
  | nil => simp [slicePlane, evalBaryPlane, evalIdxTwo]
  | cons r rs ih =>
    simp only [degBoundPlane, Bool.and_eq_true] at hdeg
    have hstep : ∀ d : Nat,
        (if base ≤ d then evalBaryPlane x y w (d - base) j (slicePlane (d - base) j (r :: rs)) else 0) =
          x ^ j * (if base + j ≤ d then
              evalBaryRow y w (d - (base + j)) 0 (sliceRow (d - (base + j)) 0 r) else 0) +
            (if base ≤ d then
              evalBaryPlane x y w (d - base) (j + 1) (slicePlane (d - base) (j + 1) rs) else 0) := by
      intro d
      by_cases hbd : base ≤ d
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hbd), ite_eq_left_of_eq_true _ _ (eq_true hbd)]
        rw [slicePlane_cons]
        by_cases hlt : d - base < j
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
          have hlt' : d - base < j + 1 := by omega
          have hnot : ¬ (base + j ≤ d) := by omega
          have hEmpty : slicePlane (d - base) (j + 1) rs = [] := by
            cases rs with
            | nil => rfl
            | cons _ _ => rw [slicePlane_cons, ite_eq_left_of_eq_true _ _ (eq_true hlt')]
          rw [hEmpty, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
          simp [evalBaryPlane]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), evalBaryPlane]
          have hbj : base + j ≤ d := by omega
          have hsub : d - base - j = d - (base + j) := by omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true hbj), hsub]
      · have hnot : ¬ (base + j ≤ d) := by omega
        simp [hbd, hnot]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_evalBaryRow_sliceRow D (base + j) 0 r y w hdeg.1,
      ← evalStdOne_eq_evalIdxOne, ih (j + 1) hdeg.2, evalIdxTwo]

lemma sum_evalBaryCube_sliceCube (D i : Nat) (P : PolyThree) (x y z w : ℝ)
    (hdeg : degBoundCube D i P = true) :
    (∑ d ∈ Finset.range (D + 1), evalBaryCube x y z w d i (sliceCube d i P)) =
      evalIdxThree x y z i P := by
  induction P generalizing i with
  | nil => simp [sliceCube, evalBaryCube, evalIdxThree]
  | cons p ps ih =>
    simp only [degBoundCube, Bool.and_eq_true] at hdeg
    have hstep : ∀ d : Nat,
        evalBaryCube x y z w d i (sliceCube d i (p :: ps)) =
          x ^ i * (if i ≤ d then evalBaryPlane y z w (d - i) 0 (slicePlane (d - i) 0 p) else 0) +
            evalBaryCube x y z w d (i + 1) (sliceCube d (i + 1) ps) := by
      intro d
      rw [sliceCube_cons]
      by_cases hlt : d < i
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        have hlt' : d < i + 1 := by omega
        have hnot : ¬ (i ≤ d) := by omega
        have hEmpty : sliceCube d (i + 1) ps = [] := by
          cases ps with
          | nil => rfl
          | cons _ _ => rw [sliceCube_cons, ite_eq_left_of_eq_true _ _ (eq_true hlt')]
        rw [hEmpty, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
        simp [evalBaryCube]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), evalBaryCube]
        have hid : i ≤ d := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true hid)]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_evalBaryPlane_slicePlane D i 0 p y z w hdeg.1,
      ← evalStdTwo_eq_evalIdxTwo, ih (i + 1) hdeg.2, evalIdxThree]

def stdToBaryTwoAux (P : PolyTwo) : Nat → PolyTwo
  | 0 => slicePlane 0 0 P
  | d + 1 => addTwo (elevateTwo (stdToBaryTwoAux P d)) (slicePlane (d + 1) 0 P)

def stdToBaryTwo (D : Nat) (P : PolyTwo) : PolyTwo :=
  stdToBaryTwoAux P D

def stdToBaryThreeAux (P : PolyThree) : Nat → PolyThree
  | 0 => sliceCube 0 0 P
  | d + 1 => addThree (elevateThree (stdToBaryThreeAux P d)) (sliceCube (d + 1) 0 P)

def stdToBaryThree (D : Nat) (P : PolyThree) : PolyThree :=
  stdToBaryThreeAux P D

theorem evalBaryPlane_stdToBaryTwo (D : Nat) (P : PolyTwo)
    (hdeg : degBoundPlane D 0 0 P = true) (x y : ℝ) :
    evalBaryPlane x y (1 - x - y) D 0 (stdToBaryTwo D P) = evalStdTwo x y P ∧
      validBaryPlane D 0 (stdToBaryTwo D P) = true := by
  let w : ℝ := 1 - x - y
  have hw_sum : w + y + x = 1 := by dsimp [w]; ring
  have hloop : ∀ d : Nat,
      evalBaryPlane x y w d 0 (stdToBaryTwoAux P d) =
        (∑ m ∈ Finset.range (d + 1), evalBaryPlane x y w m 0 (slicePlane m 0 P)) ∧
        validBaryPlane d 0 (stdToBaryTwoAux P d) = true := by
    intro d
    induction d with
    | zero =>
      simp [stdToBaryTwoAux, validBaryPlane_slicePlane]
    | succ d ih =>
      rcases evalBaryPlane_elevateTwo x y w d (stdToBaryTwoAux P d) ih.2 with ⟨hev, hv'⟩
      rw [hw_sum, one_mul] at hev
      refine ⟨?_, validBaryPlane_addTwo hv' (validBaryPlane_slicePlane (d + 1) 0 P)⟩
      rw [stdToBaryTwoAux, evalBaryPlane_addTwo, hev, ih.1, ← Finset.sum_range_succ]
  rcases hloop D with ⟨hevD, hvD⟩
  refine ⟨?_, hvD⟩
  unfold stdToBaryTwo
  rw [hevD]
  have hsum := sum_evalBaryPlane_slicePlane D 0 0 P x y w hdeg
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hsum
  rw [hsum, ← evalStdTwo_eq_evalIdxTwo]

theorem evalBaryCube_stdToBaryThree (D : Nat) (P : PolyThree)
    (hdeg : degBoundCube D 0 P = true) (x y z : ℝ) :
    evalBaryCube x y z (1 - x - y - z) D 0 (stdToBaryThree D P) = evalStdThree x y z P ∧
      validBaryCube D 0 (stdToBaryThree D P) = true := by
  let w : ℝ := 1 - x - y - z
  have hw_sum : w + z + y + x = 1 := by dsimp [w]; ring
  have hloop : ∀ d : Nat,
      evalBaryCube x y z w d 0 (stdToBaryThreeAux P d) =
        (∑ m ∈ Finset.range (d + 1), evalBaryCube x y z w m 0 (sliceCube m 0 P)) ∧
        validBaryCube d 0 (stdToBaryThreeAux P d) = true := by
    intro d
    induction d with
    | zero =>
      simp [stdToBaryThreeAux, validBaryCube_sliceCube]
    | succ d ih =>
      rcases evalBaryCube_elevateThree x y z w d (stdToBaryThreeAux P d) ih.2 with ⟨hev, hv'⟩
      rw [hw_sum, one_mul] at hev
      refine ⟨?_, validBaryCube_addThree hv' (validBaryCube_sliceCube (d + 1) 0 P)⟩
      rw [stdToBaryThreeAux, evalBaryCube_addThree, hev, ih.1, ← Finset.sum_range_succ]
  rcases hloop D with ⟨hevD, hvD⟩
  refine ⟨?_, hvD⟩
  unfold stdToBaryThree
  rw [hevD, sum_evalBaryCube_sliceCube D 0 P x y z w hdeg, ← evalStdThree_eq_evalIdxThree]

def allNonnegOne (r : PolyOne) : Bool :=
  r.all (fun c => decide (0 ≤ c))

def allNonnegTwo (P : PolyTwo) : Bool :=
  P.all allNonnegOne

def allNonnegThree (P : PolyThree) : Bool :=
  P.all allNonnegTwo

lemma evalBaryRow_nonneg {y w : ℝ} (hy : 0 ≤ y) (hw : 0 ≤ w) (rem k : Nat)
    {r : PolyOne} (hpos : allNonnegOne r = true) :
    0 ≤ evalBaryRow y w rem k r := by
  induction r generalizing k with
  | nil => simp [evalBaryRow]
  | cons c cs ih =>
    simp only [allNonnegOne, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpos
    rw [evalBaryRow]
    have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hpos.1
    exact add_nonneg
      (mul_nonneg (mul_nonneg hc (pow_nonneg hy k)) (pow_nonneg hw (rem - k)))
      (ih (k + 1) hpos.2)

lemma evalBaryPlane_nonneg {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) (D i : Nat)
    {P : PolyTwo} (hpos : allNonnegTwo P = true) :
    0 ≤ evalBaryPlane x y w D i P := by
  induction P generalizing i with
  | nil => simp [evalBaryPlane]
  | cons r rs ih =>
    simp only [allNonnegTwo, List.all_cons, Bool.and_eq_true] at hpos
    rw [evalBaryPlane]
    exact add_nonneg
      (mul_nonneg (pow_nonneg hx i) (evalBaryRow_nonneg hy hw (D - i) 0 hpos.1))
      (ih (i + 1) hpos.2)

theorem evalBaryPlane_nonneg_on_standardSimplex (D : Nat) {P : PolyTwo}
    (hpos : allNonnegTwo P = true) {u : Fin 2 → ℝ} (hu : u ∈ standardSimplex 2) :
    0 ≤ evalBaryPlane (u 0) (u 1) (1 - u 0 - u 1) D 0 P := by
  have hsum := hu.2
  rw [Fin.sum_univ_two] at hsum
  exact evalBaryPlane_nonneg (hu.1 0) (hu.1 1) (by linarith) D 0 hpos

theorem evalBaryCube_nonneg_on_standardSimplex (D : Nat) {P : PolyThree}
    (hpos : allNonnegThree P = true) {u : Fin 3 → ℝ} (hu : u ∈ standardSimplex 3) :
    0 ≤ evalBaryCube (u 0) (u 1) (u 2) (1 - u 0 - u 1 - u 2) D 0 P := by
  have hsum := hu.2
  rw [Fin.sum_univ_three] at hsum
  have hw : 0 ≤ 1 - u 0 - u 1 - u 2 := by linarith
  have haux : ∀ (i : Nat) (Q : PolyThree), allNonnegThree Q = true →
      0 ≤ evalBaryCube (u 0) (u 1) (u 2) (1 - u 0 - u 1 - u 2) D i Q := by
    intro i Q
    induction Q generalizing i with
    | nil => intro _; simp [evalBaryCube]
    | cons p ps ih =>
      intro hQ
      simp only [allNonnegThree, List.all_cons, Bool.and_eq_true] at hQ
      rw [evalBaryCube]
      exact add_nonneg
        (mul_nonneg (pow_nonneg (hu.1 0) i)
          (evalBaryPlane_nonneg (hu.1 1) (hu.1 2) hw (D - i) 0 hQ.1))
        (ih (i + 1) hQ.2)
  exact haux 0 P hpos

end TruthMines.Results.TwinPrimeActiveTubeBounds
