import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import TruthMines.GlobalAlignmentKernel.Defs

/-!
# Explicit Four-Word Gaussian Counterexample for All Positive Bandwidths

This module proves that for every bandwidth `γ > 0`, the global alignment kernel induced by the
Gaussian local kernel `gaussianKernel γ x y = exp (-(x - y)^2 / (2 * γ))` is NOT positive
semidefinite on length-2 words in `ℝ`.

Specifically, setting `s = Real.sqrt (2 * γ * Real.log (16 / 15))`, the four length-2 words
`w_i = (s * i, s * (i + 5))` (`i = 0, 1, 2, 3`) and weights `v = (1, -3, 3, -1)` satisfy:
* exact stationary Gram entries `K(w_i, w_j) = g(|i - j|)` with `q = 15 / 16` and
  `g(t) = q^(2 t^2) * (1 + q^((t - 5)^2) + q^((t + 5)^2))`;
* exact quadratic-form bounds `-21 / 1000 < v^T G v < -1 / 50`;
* hence `¬ IsKernelPSD (globalAlignmentKernel (gaussianKernel γ))` for every `γ > 0`;
* all six two-word principal determinants `K(w_i, w_i) K(w_j, w_j) - K(w_i, w_j)^2` are strictly
  positive (`i ≠ j`).

**Priority and scope note**: As recorded in `experiments/global-alignment-kernel/README.md`, we
make no priority claim for Gaussian indefiniteness itself (the description of a public repository
created on July 31, 2026 announced a negative squared-Euclidean soft-DTW divergence — its public
Git tree was empty and it had no releases when checked on December 5, 2026 — and
Blondel–Mensch–Vert Appendix B.5 already established failure of geometric divisibility for the
Gaussian). The contributions formalized here are the general converse criterion and this explicit
four-word rational certificate. All six two-word principal determinants in this certificate are
positive, so it leaves the sign of the soft-DTW divergence for general pairs unresolved.
-/

open scoped BigOperators

namespace TruthMines.GlobalAlignmentKernel

/-- Squared-Euclidean Gaussian local kernel `k_γ(x, y) = exp(-(x - y)^2 / (2 * γ))`. -/
noncomputable def gaussianKernel (γ : ℝ) (x y : ℝ) : ℝ :=
  Real.exp (-((x - y) ^ 2) / (2 * γ))

lemma isLocalKernel_gaussianKernel (γ : ℝ) : IsLocalKernel (gaussianKernel γ) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ le_of_lt (Real.exp_pos _)⟩
  unfold gaussianKernel
  have hsq : (x - y) ^ 2 = (y - x) ^ 2 := by ring
  rw [hsq]

/-- Exact bandwidth scaling factor `s(γ) = sqrt(2 * γ * log(16 / 15))` that maps `k_γ` on scaled
integer coordinates to `(15 / 16)^((a - b)^2)`. -/
noncomputable def witnessScale (γ : ℝ) : ℝ :=
  Real.sqrt (2 * γ * Real.log (16 / 15))

lemma witnessScale_sq {γ : ℝ} (hγ : 0 < γ) :
    (witnessScale γ) ^ 2 = 2 * γ * Real.log (16 / 15) := by
  unfold witnessScale
  have hlog : 0 ≤ Real.log (16 / 15 : ℝ) := Real.log_nonneg (by norm_num)
  exact Real.sq_sqrt (mul_nonneg (by linarith) hlog)

lemma gaussianKernel_scaled_of_sq_eq {γ : ℝ} (hγ : 0 < γ) {a b : ℝ} {n : ℕ}
    (hsq : (a - b) ^ 2 = (n : ℝ)) :
    gaussianKernel γ (witnessScale γ * a) (witnessScale γ * b) = (15 / 16 : ℝ) ^ n := by
  unfold gaussianKernel
  have hfac : (witnessScale γ * a - witnessScale γ * b) ^ 2 =
      (witnessScale γ) ^ 2 * (a - b) ^ 2 := by ring
  rw [hfac, witnessScale_sq hγ, hsq]
  have h2γ : (2 * γ : ℝ) ≠ 0 := by linarith
  have hlog : -Real.log (16 / 15 : ℝ) = Real.log (15 / 16 : ℝ) := by
    rw [← Real.log_inv]
    norm_num
  have hexp : -(2 * γ * Real.log (16 / 15) * (n : ℝ)) / (2 * γ) =
      (n : ℝ) * Real.log (15 / 16) := by
    calc -(2 * γ * Real.log (16 / 15) * (n : ℝ)) / (2 * γ)
        = (2 * γ) * (-(Real.log (16 / 15)) * (n : ℝ)) / (2 * γ) := by ring
      _ = -(Real.log (16 / 15)) * (n : ℝ) := mul_div_cancel_left₀ _ h2γ
      _ = (n : ℝ) * (-Real.log (16 / 15)) := by ring
      _ = (n : ℝ) * Real.log (15 / 16) := by rw [hlog]
  rw [hexp, Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- The four length-2 witness words `w_i = (s(γ) * i, s(γ) * (i + 5))` for `i = 0, 1, 2, 3`. -/
noncomputable def gaussianWitnessWord (γ : ℝ) (i : Fin 4) : NonemptyWord ℝ :=
  pairWord (witnessScale γ * (i.val : ℝ)) (witnessScale γ * ((i.val : ℝ) + 5))

/-- Third-difference weight vector `v = (1, -3, 3, -1)`. -/
def gaussianWitnessWeight : Fin 4 → ℝ
  | 0 => 1
  | 1 => -3
  | 2 => 3
  | 3 => -1

/-- Stationary kernel profile `g(t) = q^(2 t^2) (1 + q^((t - 5)^2) + q^((t + 5)^2))`. -/
def gaussianProfile (q : ℝ) (t : ℕ) : ℝ :=
  q ^ (2 * t ^ 2) * (1 + q ^ (Int.natAbs ((t : ℤ) - 5) ^ 2) + q ^ ((t + 5) ^ 2))

lemma gaussianWitness_entry {γ : ℝ} (hγ : 0 < γ) (i j : Fin 4) :
    globalAlignmentKernel (gaussianKernel γ) (gaussianWitnessWord γ i) (gaussianWitnessWord γ j) =
      gaussianProfile (15 / 16) (Int.natAbs ((i.val : ℤ) - (j.val : ℤ))) := by
  unfold gaussianWitnessWord
  rw [globalAlignmentKernel_pairWord]
  set t : ℕ := Int.natAbs ((i.val : ℤ) - (j.val : ℤ))
  have h11 : ((i.val : ℝ) - (j.val : ℝ)) ^ 2 = ((t ^ 2 : ℕ) : ℝ) := by
    have hZ : ((i.val : ℤ) - (j.val : ℤ)) ^ 2 = (t : ℤ) ^ 2 := by
      simp [t]
    have hR : (((i.val : ℤ) - (j.val : ℤ)) ^ 2 : ℤ) = ((t ^ 2 : ℕ) : ℤ) := by
      simpa using hZ
    exact_mod_cast hR
  have h22 : (((i.val : ℝ) + 5) - ((j.val : ℝ) + 5)) ^ 2 = ((t ^ 2 : ℕ) : ℝ) := by
    have : ((i.val : ℝ) + 5) - ((j.val : ℝ) + 5) = (i.val : ℝ) - (j.val : ℝ) := by ring
    rw [this, h11]
  rw [gaussianKernel_scaled_of_sq_eq hγ h11, gaussianKernel_scaled_of_sq_eq hγ h22]
  have hprod : (15 / 16 : ℝ) ^ (t ^ 2) * (15 / 16 : ℝ) ^ (t ^ 2) =
      (15 / 16 : ℝ) ^ (2 * t ^ 2) := by
    rw [← pow_add]
    congr 1
    ring
  rw [hprod]
  unfold gaussianProfile
  congr 1
  rcases le_or_gt j.val i.val with hji | hij
  · have ht : (t : ℤ) = (i.val : ℤ) - (j.val : ℤ) := by
      simp only [t]
      omega
    have h12 : ((i.val : ℝ) - ((j.val : ℝ) + 5)) ^ 2 =
        ((Int.natAbs ((t : ℤ) - 5) ^ 2 : ℕ) : ℝ) := by
      have hZ : ((i.val : ℤ) - ((j.val : ℤ) + 5)) ^ 2 =
          ((Int.natAbs ((t : ℤ) - 5) ^ 2 : ℕ) : ℤ) := by
        have : (i.val : ℤ) - ((j.val : ℤ) + 5) = (t : ℤ) - 5 := by omega
        rw [this, Nat.cast_pow]
        exact (Int.natAbs_sq _).symm
      have hR := congrArg (Int.cast (R := ℝ)) hZ
      simpa using hR
    have h21 : (((i.val : ℝ) + 5) - (j.val : ℝ)) ^ 2 = (((t + 5) ^ 2 : ℕ) : ℝ) := by
      have hZ : (((i.val : ℤ) + 5) - (j.val : ℤ)) ^ 2 = (((t + 5) ^ 2 : ℕ) : ℤ) := by
        have : (i.val : ℤ) + 5 - (j.val : ℤ) = (t : ℤ) + 5 := by omega
        rw [this, Nat.cast_pow, Nat.cast_add]
        rfl
      have hR := congrArg (Int.cast (R := ℝ)) hZ
      simpa using hR
    rw [gaussianKernel_scaled_of_sq_eq hγ h12, gaussianKernel_scaled_of_sq_eq hγ h21]
  · have ht : (t : ℤ) = (j.val : ℤ) - (i.val : ℤ) := by
      simp only [t]
      omega
    have h12 : ((i.val : ℝ) - ((j.val : ℝ) + 5)) ^ 2 = (((t + 5) ^ 2 : ℕ) : ℝ) := by
      have hZ : ((i.val : ℤ) - ((j.val : ℤ) + 5)) ^ 2 = (((t + 5) ^ 2 : ℕ) : ℤ) := by
        have : (i.val : ℤ) - ((j.val : ℤ) + 5) = -((t : ℤ) + 5) := by omega
        rw [this, neg_sq, Nat.cast_pow, Nat.cast_add]
        rfl
      have hR := congrArg (Int.cast (R := ℝ)) hZ
      simpa using hR
    have h21 : (((i.val : ℝ) + 5) - (j.val : ℝ)) ^ 2 =
        ((Int.natAbs ((t : ℤ) - 5) ^ 2 : ℕ) : ℝ) := by
      have hZ : (((i.val : ℤ) + 5) - (j.val : ℤ)) ^ 2 =
          ((Int.natAbs ((t : ℤ) - 5) ^ 2 : ℕ) : ℤ) := by
        have : (i.val : ℤ) + 5 - (j.val : ℤ) = -((t : ℤ) - 5) := by omega
        rw [this, neg_sq, Nat.cast_pow]
        exact (Int.natAbs_sq _).symm
      have hR := congrArg (Int.cast (R := ℝ)) hZ
      simpa using hR
    rw [gaussianKernel_scaled_of_sq_eq hγ h12, gaussianKernel_scaled_of_sq_eq hγ h21]
    ring

/-- Exact reduction of the 4-word Gram quadratic form to `20 g(0) - 30 g(1) + 12 g(2) - 2 g(3)`. -/
lemma gaussianWitness_quadraticForm_eq {γ : ℝ} (hγ : 0 < γ) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      gaussianWitnessWeight i * gaussianWitnessWeight j *
        globalAlignmentKernel (gaussianKernel γ)
          (gaussianWitnessWord γ i) (gaussianWitnessWord γ j)) =
      20 * gaussianProfile (15 / 16) 0 -
      30 * gaussianProfile (15 / 16) 1 +
      12 * gaussianProfile (15 / 16) 2 -
       2 * gaussianProfile (15 / 16) 3 := by
  simp_rw [gaussianWitness_entry hγ]
  simp only [Fin.sum_univ_four, gaussianWitnessWeight, Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3 : ((3 : Fin 4).val : ℤ) = 3 := rfl
  simp only [h3]
  norm_num
  ring

/-- Closed-form polynomial in `q = 15 / 16` for `20 g(0) - 30 g(1) + 12 g(2) - 2 g(3)`. -/
private lemma gaussianProfile_comb_poly (q : ℝ) :
    20 * gaussianProfile q 0 - 30 * gaussianProfile q 1 +
      12 * gaussianProfile q 2 - 2 * gaussianProfile q 3 =
      20 - 30 * q ^ 2 + 12 * q ^ 8 + 12 * q ^ 17 - 32 * q ^ 18 -
        2 * q ^ 22 + 40 * q ^ 25 - 30 * q ^ 38 + 12 * q ^ 57 - 2 * q ^ 82 := by
  unfold gaussianProfile
  have ha0 : Int.natAbs ((0 : ℤ) - 5) ^ 2 = 25 := by decide
  have ha1 : Int.natAbs ((1 : ℤ) - 5) ^ 2 = 16 := by decide
  have ha2 : Int.natAbs ((2 : ℤ) - 5) ^ 2 = 9 := by decide
  have ha3 : Int.natAbs ((3 : ℤ) - 5) ^ 2 = 4 := by decide
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, ha0, ha1, ha2, ha3]
  ring

/-- Exact rational certificate bounds `-21 / 1000 < v^T G v < -1 / 50` for every `γ > 0`. -/
theorem gaussianWitness_quadraticForm_bounds {γ : ℝ} (hγ : 0 < γ) :
    (-21 / 1000 : ℝ) <
      (∑ i : Fin 4, ∑ j : Fin 4,
        gaussianWitnessWeight i * gaussianWitnessWeight j *
          globalAlignmentKernel (gaussianKernel γ)
            (gaussianWitnessWord γ i) (gaussianWitnessWord γ j)) ∧
    (∑ i : Fin 4, ∑ j : Fin 4,
      gaussianWitnessWeight i * gaussianWitnessWeight j *
        globalAlignmentKernel (gaussianKernel γ)
          (gaussianWitnessWord γ i) (gaussianWitnessWord γ j)) < (-1 / 50 : ℝ) := by
  rw [gaussianWitness_quadraticForm_eq hγ, gaussianProfile_comb_poly]
  constructor <;> norm_num

/-- For every positive bandwidth `γ > 0`, the global alignment kernel of the Gaussian local kernel
is not positive semidefinite on `NonemptyWord ℝ`. -/
theorem not_isKernelPSD_globalAlignmentKernel_gaussian {γ : ℝ} (hγ : 0 < γ) :
    ¬ IsKernelPSD (globalAlignmentKernel (gaussianKernel γ)) := by
  intro hpsd
  have hge := hpsd.2 4 (gaussianWitnessWord γ) gaussianWitnessWeight
  have hlt := (gaussianWitness_quadraticForm_bounds hγ).2
  linarith

/-- All six two-word principal determinants in the 4-word Gaussian witness are strictly positive. -/
theorem gaussianWitness_two_word_det_pos {γ : ℝ} (hγ : 0 < γ) {i j : Fin 4} (hij : i ≠ j) :
    (globalAlignmentKernel (gaussianKernel γ)
        (gaussianWitnessWord γ i) (gaussianWitnessWord γ j)) ^ 2 <
      globalAlignmentKernel (gaussianKernel γ)
        (gaussianWitnessWord γ i) (gaussianWitnessWord γ i) *
      globalAlignmentKernel (gaussianKernel γ)
        (gaussianWitnessWord γ j) (gaussianWitnessWord γ j) := by
  rw [gaussianWitness_entry hγ i j, gaussianWitness_entry hγ i i, gaussianWitness_entry hγ j j]
  simp only [sub_self, Int.natAbs_zero]
  set t : ℕ := Int.natAbs ((i.val : ℤ) - (j.val : ℤ))
  have ht_pos : 1 ≤ t := by
    have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    simp only [t]; omega
  have ht_le : t ≤ 3 := by
    have hi := i.isLt; have hj := j.isLt
    simp only [t]; omega
  have hlt_g0 : ∀ s : ℕ, 1 ≤ s → s ≤ 3 →
      0 < gaussianProfile (15 / 16) s ∧
      gaussianProfile (15 / 16) s < gaussianProfile (15 / 16) 0 := by
    intro s hs1 hs3
    have ha0 : Int.natAbs ((0 : ℤ) - 5) ^ 2 = 25 := by decide
    have ha1 : Int.natAbs ((1 : ℤ) - 5) ^ 2 = 16 := by decide
    have ha2 : Int.natAbs ((2 : ℤ) - 5) ^ 2 = 9 := by decide
    have ha3 : Int.natAbs ((3 : ℤ) - 5) ^ 2 = 4 := by decide
    have hs : s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases hs with rfl | rfl | rfl <;>
      · unfold gaussianProfile
        simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, ha0, ha1, ha2, ha3]
        constructor <;> norm_num
  have ⟨hpos, hlt⟩ := hlt_g0 t ht_pos ht_le
  nlinarith

end TruthMines.GlobalAlignmentKernel
