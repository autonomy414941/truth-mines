module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.LinearCombination
public import TruthMines.BlackHoleUniqueness.Calculus4
public import TruthMines.BlackHoleUniqueness.LegendrePoly

/-!
# Multipole Weyl–Ernst potentials, first-order PDE system, and Ernst polynomial identities

Proves the analytic, algebraic, and first/second-order partial differential identities for the
arbitrary-multipole extremal Weyl–Ernst potentials `(U, Φ, Σ, V)` (`n ∈ [2, N]`, including mixed
even and odd multipoles simultaneously):

1. Entire smoothness (`ContDiff ℝ ⊤`) of `expSlope z = (e^z - 1) / z` and `C^∞` smoothness,
   radial factorization (`O(r²)` and `O(r⁴)`), and North/South-Pole (`y = ±1`) boundary values of
   `(U, Φ, Σ, V)`.
2. The 6 exact first-order Weyl–Ernst potential PDEs + axisymmetric Laplace PDE for `U`, derived
   directly from `LegendrePoly.lean`.
3. The algebraic Cauchy–Riemann twist, complex Ernst, and Weyl quadrature polynomial identities.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Polynomial Set
open scoped ContDiff Topology

namespace TruthMines.BlackHoleUniqueness

/-! ### 1. Entire slope `expSlope` and multipole Weyl–Ernst potentials -/

/-- Smooth entire slope function `expSlope z = (e^z - 1) / z` (equal to `1` at `z = 0`). -/
def expSlope (z : ℝ) : ℝ :=
  dslope Real.exp 0 z

lemma mul_expSlope (z : ℝ) : z * expSlope z = Real.exp z - 1 := by
  have h := sub_smul_dslope Real.exp 0 z
  simpa [expSlope, smul_eq_mul] using h

lemma contDiff_expSlope : ContDiff ℝ (⊤ : ℕ∞) expSlope := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have ha : AnalyticAt ℝ Real.exp 0 := by fun_prop
    exact (HasFPowerSeriesAt.has_fpower_series_dslope_fslope
      ha.hasFPowerSeriesAt).analyticAt.contDiffAt
  · have hev : expSlope =ᶠ[𝓝 z] fun w => (Real.exp w - 1) / w := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [expSlope, dslope_of_ne _ hw, slope_def_field]
    exact ((Real.contDiff_exp.contDiffAt.sub contDiffAt_const).div
      contDiffAt_id hz).congr_of_eventuallyEq hev

/-- Weyl logarithmic potential `U(r, y) = ∑_{n=2}^N q_n r^n P_n(y)`. -/
def weylPotentialU (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, q n * r ^ n * legendreP n y

/-- Ernst auxiliary potential `Φ(r, y) = ∑_{n=2}^N q_n r^n P_{n-1}(y)`. -/
def weylPotentialPhi (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, q n * r ^ n * legendreP (n - 1) y

/-- Ernst dipole-free shift potential `Σ(r, y) = ∑_{n=2}^N q_n r^n (y P_{n-1}(y) - P_{n-2}(y))`. -/
def weylPotentialSigma (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, q n * r ^ n * (y * legendreP (n - 1) y - legendreP (n - 2) y)

/-- Exact Weyl quadrature potential
`V(r, y) = ∑_{n=2}^N ∑_{k=2}^N (n k / (n + k)) q_n q_k r^{n+k} (P_n(y) P_k(y) - P_{n-1}(y) P_{k-1}(y))`. -/
def weylPotentialV (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 2 N,
    ((n : ℝ) * (k : ℝ) / ((n : ℝ) + (k : ℝ))) * q n * q k * r ^ (n + k) *
      (legendreP n y * legendreP k y - legendreP (n - 1) y * legendreP (k - 1) y)

/-- Reduced polynomial `U / r² = ∑_{n=2}^N q_n r^{n-2} P_n(y)`. -/
def weylReducedU (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, q n * r ^ (n - 2) * legendreP n y

/-- Reduced polynomial `Φ / r² = ∑_{n=2}^N q_n r^{n-2} P_{n-1}(y)`. -/
def weylReducedPhi (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, q n * r ^ (n - 2) * legendreP (n - 1) y

/-- Reduced polynomial `Σ / r² = ∑_{n=2}^N q_n r^{n-2} (y P_{n-1}(y) - P_{n-2}(y))`. -/
def weylReducedSigma (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, q n * r ^ (n - 2) * (y * legendreP (n - 1) y - legendreP (n - 2) y)

/-- Reduced polynomial `V / r⁴`. -/
def weylReducedV (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 2 N,
    ((n : ℝ) * (k : ℝ) / ((n : ℝ) + (k : ℝ))) * q n * q k * r ^ (n + k - 4) *
      (legendreP n y * legendreP k y - legendreP (n - 1) y * legendreP (k - 1) y)

/-- Strictly positive Weyl–Ernst horizon denominator
`B̂(r, y) = (1/4) a₀² ((1 + y) e^{2Φ} - (1 - y) e^{-2Φ})² + (a₀ + r + 2 a₀ Σ)²`. -/
def distortedExtremalKerrB (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  let Phi := weylPotentialPhi N q r y
  let Sig := weylPotentialSigma N q r y
  (1 / 4 : ℝ) * a₀ ^ 2 * ((1 + y) * Real.exp (2 * Phi) - (1 - y) * Real.exp (-2 * Phi)) ^ 2 +
    (a₀ + r + 2 * a₀ * Sig) ^ 2

lemma weylPotentialU_eq_r_sq_mul (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    weylPotentialU N q r y = r ^ 2 * weylReducedU N q r y := by
  unfold weylPotentialU weylReducedU
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hpow : r ^ n = r ^ 2 * r ^ (n - 2) := by rw [← pow_add]; congr 1; omega
  rw [hpow]; ring

lemma weylPotentialPhi_eq_r_sq_mul (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    weylPotentialPhi N q r y = r ^ 2 * weylReducedPhi N q r y := by
  unfold weylPotentialPhi weylReducedPhi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hpow : r ^ n = r ^ 2 * r ^ (n - 2) := by rw [← pow_add]; congr 1; omega
  rw [hpow]; ring

lemma weylPotentialSigma_eq_r_sq_mul (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    weylPotentialSigma N q r y = r ^ 2 * weylReducedSigma N q r y := by
  unfold weylPotentialSigma weylReducedSigma
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hpow : r ^ n = r ^ 2 * r ^ (n - 2) := by rw [← pow_add]; congr 1; omega
  rw [hpow]; ring

lemma weylPotentialV_eq_r_pow4_mul (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    weylPotentialV N q r y = r ^ 4 * weylReducedV N q r y := by
  unfold weylPotentialV weylReducedV
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  have hpow : r ^ (n + k) = r ^ 4 * r ^ (n + k - 4) := by rw [← pow_add]; congr 1; omega
  rw [hpow]; ring

/-! ### 2. Joint `C^∞` smoothness and North/South-Pole (`y = ±1`) boundary values -/

lemma contDiff_weylReducedU (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => weylReducedU N q p.1 p.2) := by
  unfold weylReducedU
  refine ContDiff.sum fun n _ => ?_
  exact (contDiff_const.mul (contDiff_fst.pow _)).mul
    ((contDiff_legendreP (k := (⊤ : ℕ∞)) n).comp contDiff_snd)

lemma contDiff_weylReducedPhi (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => weylReducedPhi N q p.1 p.2) := by
  unfold weylReducedPhi
  refine ContDiff.sum fun n _ => ?_
  exact (contDiff_const.mul (contDiff_fst.pow _)).mul
    ((contDiff_legendreP (k := (⊤ : ℕ∞)) (n - 1)).comp contDiff_snd)

lemma contDiff_weylReducedSigma (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => weylReducedSigma N q p.1 p.2) := by
  unfold weylReducedSigma
  refine ContDiff.sum fun n _ => ?_
  exact (contDiff_const.mul (contDiff_fst.pow _)).mul
    ((contDiff_snd.mul ((contDiff_legendreP (k := (⊤ : ℕ∞)) (n - 1)).comp contDiff_snd)).sub
      ((contDiff_legendreP (k := (⊤ : ℕ∞)) (n - 2)).comp contDiff_snd))

lemma contDiff_weylReducedV (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => weylReducedV N q p.1 p.2) := by
  unfold weylReducedV
  refine ContDiff.sum fun n _ => ContDiff.sum fun k _ => ?_
  exact (contDiff_const.mul (contDiff_fst.pow _)).mul
    ((((contDiff_legendreP (k := (⊤ : ℕ∞)) n).comp contDiff_snd).mul
      ((contDiff_legendreP (k := (⊤ : ℕ∞)) k).comp contDiff_snd)).sub
      (((contDiff_legendreP (k := (⊤ : ℕ∞)) (n - 1)).comp contDiff_snd).mul
        ((contDiff_legendreP (k := (⊤ : ℕ∞)) (k - 1)).comp contDiff_snd)))

lemma weylReducedPhi_pole_one (N : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    weylReducedPhi N q r 1 = weylReducedU N q r 1 := by
  unfold weylReducedPhi weylReducedU
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [legendreP_eval_one, legendreP_eval_one]

lemma weylReducedPhi_pole_neg_one (N : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    weylReducedPhi N q r (-1) = -weylReducedU N q r (-1) := by
  unfold weylReducedPhi weylReducedU
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [legendreP_eval_neg_one, legendreP_eval_neg_one]
  have hpow : (-1 : ℝ) ^ n = (-1 : ℝ) * (-1 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = 1 + (n - 1) by omega]
    rw [pow_add, pow_one]
  rw [hpow]; ring

lemma weylReducedSigma_pole_one (N : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    weylReducedSigma N q r 1 = 0 := by
  unfold weylReducedSigma
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [legendreP_eval_one, legendreP_eval_one]; ring

lemma weylReducedSigma_pole_neg_one (N : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    weylReducedSigma N q r (-1) = 0 := by
  unfold weylReducedSigma
  refine Finset.sum_eq_zero fun n hn => ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [legendreP_eval_neg_one, legendreP_eval_neg_one]
  have hpow : (-1 : ℝ) ^ (n - 1) = (-1 : ℝ) * (-1 : ℝ) ^ (n - 2) := by
    conv_lhs => rw [show n - 1 = 1 + (n - 2) by omega]
    rw [pow_add, pow_one]
  rw [hpow]; ring

lemma weylReducedV_pole_one (N : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    weylReducedV N q r 1 = 0 := by
  unfold weylReducedV
  refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun k _ => ?_
  rw [legendreP_eval_one, legendreP_eval_one, legendreP_eval_one, legendreP_eval_one]; ring

lemma weylReducedV_pole_neg_one (N : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    weylReducedV N q r (-1) = 0 := by
  unfold weylReducedV
  refine Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun k hk => ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [legendreP_eval_neg_one, legendreP_eval_neg_one, legendreP_eval_neg_one, legendreP_eval_neg_one]
  have hn_p : (-1 : ℝ) ^ n = (-1 : ℝ) * (-1 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = 1 + (n - 1) by omega]; rw [pow_add, pow_one]
  have hk_p : (-1 : ℝ) ^ k = (-1 : ℝ) * (-1 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = 1 + (k - 1) by omega]; rw [pow_add, pow_one]
  rw [hn_p, hk_p]; ring

/-! ### 3. The 6 first-order Weyl–Ernst potential PDEs and axisymmetric Laplace equation -/

lemma deriv_r_weylPotentialU (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    deriv (fun s => weylPotentialU N q s y) r =
      ∑ n ∈ Finset.Icc 2 N, q n * ((n : ℝ) * r ^ (n - 1)) * legendreP n y := by
  unfold weylPotentialU
  have hd : HasDerivAt (fun s => ∑ n ∈ Finset.Icc 2 N, q n * s ^ n * legendreP n y)
      (∑ n ∈ Finset.Icc 2 N, q n * ((n : ℝ) * r ^ (n - 1)) * legendreP n y) r := by
    refine HasDerivAt.fun_sum fun n _ => ?_
    simpa [mul_assoc] using (((hasDerivAt_pow n r).const_mul (q n)).mul_const (legendreP n y))
  exact hd.deriv

lemma deriv2_r_weylPotentialU (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    deriv (fun s => deriv (fun s' => weylPotentialU N q s' y) s) r =
      ∑ n ∈ Finset.Icc 2 N,
        q n * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * r ^ (n - 2)) * legendreP n y := by
  have hfn : (fun s => deriv (fun s' => weylPotentialU N q s' y) s) =
      fun s => ∑ n ∈ Finset.Icc 2 N, (q n * (n : ℝ)) * s ^ (n - 1) * legendreP n y := by
    ext s; rw [deriv_r_weylPotentialU]; refine Finset.sum_congr rfl fun n _ => by ring
  rw [hfn]
  have hd : HasDerivAt
      (fun s => ∑ n ∈ Finset.Icc 2 N, (q n * (n : ℝ)) * s ^ (n - 1) * legendreP n y)
      (∑ n ∈ Finset.Icc 2 N,
        q n * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * r ^ (n - 2)) * legendreP n y) r := by
    refine HasDerivAt.fun_sum fun n hn => ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hsub : n - 1 - 1 = n - 2 := by omega
    have hp := (((hasDerivAt_pow (n - 1) r).const_mul (q n * (n : ℝ))).mul_const (legendreP n y))
    rw [hsub] at hp
    convert hp using 1; ring
  exact hd.deriv

lemma deriv_y_weylPotentialU (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    deriv (fun t => weylPotentialU N q r t) y =
      ∑ n ∈ Finset.Icc 2 N, q n * r ^ n * deriv (legendreP n) y := by
  unfold weylPotentialU
  have hd : HasDerivAt (fun t => ∑ n ∈ Finset.Icc 2 N, (q n * r ^ n) * legendreP n t)
      (∑ n ∈ Finset.Icc 2 N, (q n * r ^ n) * deriv (legendreP n) y) y := by
    refine HasDerivAt.fun_sum fun n _ => ?_
    rw [deriv_legendreP]
    exact (hasDerivAt_legendreP n y).const_mul (q n * r ^ n)
  exact hd.deriv

lemma deriv2_y_weylPotentialU (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    deriv (fun t => deriv (fun t' => weylPotentialU N q r t') t) y =
      ∑ n ∈ Finset.Icc 2 N, q n * r ^ n * deriv (deriv (legendreP n)) y := by
  have hfn : (fun t => deriv (fun t' => weylPotentialU N q r t') t) =
      fun t => ∑ n ∈ Finset.Icc 2 N, (q n * r ^ n) * (legendrePoly n).derivative.eval t := by
    ext t; rw [deriv_y_weylPotentialU]
    refine Finset.sum_congr rfl fun n _ => by rw [deriv_legendreP]
  rw [hfn]
  have hd : HasDerivAt
      (fun t => ∑ n ∈ Finset.Icc 2 N, (q n * r ^ n) * (legendrePoly n).derivative.eval t)
      (∑ n ∈ Finset.Icc 2 N, (q n * r ^ n) * deriv (deriv (legendreP n)) y) y := by
    refine HasDerivAt.fun_sum fun n _ => ?_
    rw [deriv2_legendreP]
    exact ((legendrePoly n).derivative.hasDerivAt y).const_mul (q n * r ^ n)
  exact hd.deriv

lemma deriv_r_weylPotentialPhi (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    deriv (fun s => weylPotentialPhi N q s y) r =
      ∑ n ∈ Finset.Icc 2 N, q n * ((n : ℝ) * r ^ (n - 1)) * legendreP (n - 1) y := by
  unfold weylPotentialPhi
  have hd : HasDerivAt (fun s => ∑ n ∈ Finset.Icc 2 N, q n * s ^ n * legendreP (n - 1) y)
      (∑ n ∈ Finset.Icc 2 N, q n * ((n : ℝ) * r ^ (n - 1)) * legendreP (n - 1) y) r := by
    refine HasDerivAt.fun_sum fun n _ => ?_
    simpa [mul_assoc] using (((hasDerivAt_pow n r).const_mul (q n)).mul_const (legendreP (n - 1) y))
  exact hd.deriv

lemma deriv_y_weylPotentialPhi (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    deriv (fun t => weylPotentialPhi N q r t) y =
      ∑ n ∈ Finset.Icc 2 N, q n * r ^ n * deriv (legendreP (n - 1)) y := by
  unfold weylPotentialPhi
  have hd : HasDerivAt (fun t => ∑ n ∈ Finset.Icc 2 N, (q n * r ^ n) * legendreP (n - 1) t)
      (∑ n ∈ Finset.Icc 2 N, (q n * r ^ n) * deriv (legendreP (n - 1)) y) y := by
    refine HasDerivAt.fun_sum fun n _ => ?_
    rw [deriv_legendreP]
    exact (hasDerivAt_legendreP (n - 1) y).const_mul (q n * r ^ n)
  exact hd.deriv

lemma deriv_r_weylPotentialSigma (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    deriv (fun s => weylPotentialSigma N q s y) r =
      ∑ n ∈ Finset.Icc 2 N,
        q n * ((n : ℝ) * r ^ (n - 1)) * (y * legendreP (n - 1) y - legendreP (n - 2) y) := by
  unfold weylPotentialSigma
  have hd : HasDerivAt
      (fun s => ∑ n ∈ Finset.Icc 2 N,
        q n * s ^ n * (y * legendreP (n - 1) y - legendreP (n - 2) y))
      (∑ n ∈ Finset.Icc 2 N,
        q n * ((n : ℝ) * r ^ (n - 1)) * (y * legendreP (n - 1) y - legendreP (n - 2) y)) r := by
    refine HasDerivAt.fun_sum fun n _ => ?_
    simpa [mul_assoc] using
      (((hasDerivAt_pow n r).const_mul (q n)).mul_const
        (y * legendreP (n - 1) y - legendreP (n - 2) y))
  exact hd.deriv

lemma deriv_y_weylPotentialSigma (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    deriv (fun t => weylPotentialSigma N q r t) y =
      ∑ n ∈ Finset.Icc 2 N,
        q n * r ^ n *
          (legendreP (n - 1) y + y * deriv (legendreP (n - 1)) y - deriv (legendreP (n - 2)) y) := by
  unfold weylPotentialSigma
  have hd : HasDerivAt
      (fun t => ∑ n ∈ Finset.Icc 2 N,
        (q n * r ^ n) * (t * legendreP (n - 1) t - legendreP (n - 2) t))
      (∑ n ∈ Finset.Icc 2 N,
        (q n * r ^ n) *
          (legendreP (n - 1) y + y * deriv (legendreP (n - 1)) y -
            deriv (legendreP (n - 2)) y)) y := by
    refine HasDerivAt.fun_sum fun n _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => t * legendreP (n - 1) t)
        (1 * legendreP (n - 1) y + y * deriv (legendreP (n - 1)) y) y := by
      rw [deriv_legendreP]
      exact (hasDerivAt_id y).mul (hasDerivAt_legendreP (n - 1) y)
    have h2 : HasDerivAt (legendreP (n - 2)) (deriv (legendreP (n - 2)) y) y := by
      rw [deriv_legendreP]; exact hasDerivAt_legendreP (n - 2) y
    simpa [one_mul] using (h1.sub h2).const_mul (q n * r ^ n)
  exact hd.deriv

lemma deriv_r_weylPotentialV (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    deriv (fun s => weylPotentialV N q s y) r =
      ∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 2 N,
        ((n : ℝ) * (k : ℝ) / ((n : ℝ) + (k : ℝ))) * q n * q k *
          (((n + k : ℕ) : ℝ) * r ^ (n + k - 1)) *
          (legendreP n y * legendreP k y - legendreP (n - 1) y * legendreP (k - 1) y) := by
  unfold weylPotentialV
  have hd : HasDerivAt
      (fun s => ∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 2 N,
        (((n : ℝ) * (k : ℝ) / ((n : ℝ) + (k : ℝ))) * q n * q k) * s ^ (n + k) *
          (legendreP n y * legendreP k y - legendreP (n - 1) y * legendreP (k - 1) y))
      (∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 2 N,
        ((n : ℝ) * (k : ℝ) / ((n : ℝ) + (k : ℝ))) * q n * q k *
          (((n + k : ℕ) : ℝ) * r ^ (n + k - 1)) *
          (legendreP n y * legendreP k y - legendreP (n - 1) y * legendreP (k - 1) y)) r := by
    refine HasDerivAt.fun_sum fun n _ => HasDerivAt.fun_sum fun k _ => ?_
    simpa [mul_assoc] using
      (((hasDerivAt_pow (n + k) r).const_mul
        (((n : ℝ) * (k : ℝ) / ((n : ℝ) + (k : ℝ))) * q n * q k)).mul_const
        (legendreP n y * legendreP k y - legendreP (n - 1) y * legendreP (k - 1) y))
  exact hd.deriv

lemma deriv_y_weylPotentialV (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    deriv (fun t => weylPotentialV N q r t) y =
      ∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 2 N,
        ((n : ℝ) * (k : ℝ) / ((n : ℝ) + (k : ℝ))) * q n * q k * r ^ (n + k) *
          (deriv (legendreP n) y * legendreP k y + legendreP n y * deriv (legendreP k) y -
           deriv (legendreP (n - 1)) y * legendreP (k - 1) y -
           legendreP (n - 1) y * deriv (legendreP (k - 1)) y) := by
  unfold weylPotentialV
  have hd : HasDerivAt
      (fun t => ∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 2 N,
        (((n : ℝ) * (k : ℝ) / ((n : ℝ) + (k : ℝ))) * q n * q k * r ^ (n + k)) *
          (legendreP n t * legendreP k t - legendreP (n - 1) t * legendreP (k - 1) t))
      (∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 2 N,
        ((n : ℝ) * (k : ℝ) / ((n : ℝ) + (k : ℝ))) * q n * q k * r ^ (n + k) *
          (deriv (legendreP n) y * legendreP k y + legendreP n y * deriv (legendreP k) y -
           deriv (legendreP (n - 1)) y * legendreP (k - 1) y -
           legendreP (n - 1) y * deriv (legendreP (k - 1)) y)) y := by
    refine HasDerivAt.fun_sum fun n _ => HasDerivAt.fun_sum fun k _ => ?_
    have h1 : HasDerivAt (fun t => legendreP n t * legendreP k t)
        (deriv (legendreP n) y * legendreP k y + legendreP n y * deriv (legendreP k) y) y := by
      rw [deriv_legendreP, deriv_legendreP]
      exact (hasDerivAt_legendreP n y).mul (hasDerivAt_legendreP k y)
    have h2 : HasDerivAt (fun t => legendreP (n - 1) t * legendreP (k - 1) t)
        (deriv (legendreP (n - 1)) y * legendreP (k - 1) y +
         legendreP (n - 1) y * deriv (legendreP (k - 1)) y) y := by
      rw [deriv_legendreP, deriv_legendreP]
      exact (hasDerivAt_legendreP (n - 1) y).mul (hasDerivAt_legendreP (k - 1) y)
    convert (h1.sub h2).const_mul
      (((n : ℝ) * (k : ℝ) / ((n : ℝ) + (k : ℝ))) * q n * q k * r ^ (n + k)) using 1
    ring
  exact hd.deriv

/-- PDE 1: `r ∂_r Φ = y (r ∂_r U) + (1 - y²) ∂_y U`. -/
theorem weylPotential_pde_phi_r (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    r * deriv (fun s => weylPotentialPhi N q s y) r =
      y * (r * deriv (fun s => weylPotentialU N q s y) r) +
      (1 - y ^ 2) * deriv (fun t => weylPotentialU N q r t) y := by
  rw [deriv_r_weylPotentialPhi, deriv_r_weylPotentialU, deriv_y_weylPotentialU]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hrp : r * r ^ (n - 1) = r ^ n := by
    conv_rhs => rw [show n = 1 + (n - 1) by omega]; rw [pow_add, pow_one]
  have hleg := one_sub_sq_mul_deriv_legendreP_succ (n - 1) y
  have hns : n - 1 + 1 = n := by omega
  have hnc : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  rw [hns, hnc] at hleg
  calc
    r * (q n * ((n : ℝ) * r ^ (n - 1)) * legendreP (n - 1) y)
      = q n * r ^ n * ((n : ℝ) * legendreP (n - 1) y) := by
          rw [← hrp]; ring
    _ = q n * r ^ n * (y * ((n : ℝ) * legendreP n y) + (1 - y ^ 2) * deriv (legendreP n) y) := by
          rw [hleg]; ring
    _ = y * (r * (q n * ((n : ℝ) * r ^ (n - 1)) * legendreP n y)) +
        (1 - y ^ 2) * (q n * r ^ n * deriv (legendreP n) y) := by
          rw [← hrp]; ring

/-- PDE 2: `∂_y Φ = -(r ∂_r U) + y ∂_y U`. -/
theorem weylPotential_pde_phi_y (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    deriv (fun t => weylPotentialPhi N q r t) y =
      -(r * deriv (fun s => weylPotentialU N q s y) r) +
      y * deriv (fun t => weylPotentialU N q r t) y := by
  rw [deriv_y_weylPotentialPhi, deriv_r_weylPotentialU, deriv_y_weylPotentialU]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hrp : r * r ^ (n - 1) = r ^ n := by
    conv_rhs => rw [show n = 1 + (n - 1) by omega]; rw [pow_add, pow_one]
  have hleg := deriv_legendreP_eq_y_mul_succ (n - 1) y
  have hns : n - 1 + 1 = n := by omega
  have hnc : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  rw [hns, hnc] at hleg
  rw [hleg]
  calc
    q n * r ^ n * (y * deriv (legendreP n) y - (n : ℝ) * legendreP n y)
      = -(r * (q n * ((n : ℝ) * r ^ (n - 1)) * legendreP n y)) +
        y * (q n * r ^ n * deriv (legendreP n) y) := by
          rw [← hrp]; ring

/-- PDE 3: `∂_y Σ = r ∂_r Φ`. -/
theorem weylPotential_pde_sigma_y (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    deriv (fun t => weylPotentialSigma N q r t) y =
      r * deriv (fun s => weylPotentialPhi N q s y) r := by
  rw [deriv_y_weylPotentialSigma, deriv_r_weylPotentialPhi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hrp : r * r ^ (n - 1) = r ^ n := by
    conv_rhs => rw [show n = 1 + (n - 1) by omega]; rw [pow_add, pow_one]
  have hleg := deriv_legendreP_eq_y_mul_succ (n - 2) y
  have hns : n - 2 + 1 = n - 1 := by omega
  have hnc : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn2]; push_cast; ring
  rw [hns, hnc] at hleg
  rw [hleg]
  calc
    q n * r ^ n *
        (legendreP (n - 1) y + y * deriv (legendreP (n - 1)) y -
          (y * deriv (legendreP (n - 1)) y - ((n : ℝ) - 1) * legendreP (n - 1) y))
      = r * (q n * ((n : ℝ) * r ^ (n - 1)) * legendreP (n - 1) y) := by
          rw [← hrp]; ring

/-- PDE 4: `r ∂_r Σ - Σ = -(1 - y²) ∂_y Φ`. -/
theorem weylPotential_pde_sigma_r (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    r * deriv (fun s => weylPotentialSigma N q s y) r - weylPotentialSigma N q r y =
      -(1 - y ^ 2) * deriv (fun t => weylPotentialPhi N q r t) y := by
  rw [deriv_r_weylPotentialSigma, weylPotentialSigma, deriv_y_weylPotentialPhi]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hrp : r * r ^ (n - 1) = r ^ n := by
    conv_rhs => rw [show n = 1 + (n - 1) by omega]; rw [pow_add, pow_one]
  have hleg := one_sub_sq_mul_deriv_legendreP_succ (n - 2) y
  have hns : n - 2 + 1 = n - 1 := by omega
  have hnc : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn2]; push_cast; ring
  rw [hns, hnc] at hleg
  calc
    r * (q n * ((n : ℝ) * r ^ (n - 1)) * (y * legendreP (n - 1) y - legendreP (n - 2) y)) -
        q n * r ^ n * (y * legendreP (n - 1) y - legendreP (n - 2) y)
      = -(q n * r ^ n * (((n : ℝ) - 1) * (legendreP (n - 2) y - y * legendreP (n - 1) y))) := by
          rw [← hrp]; ring
    _ = -(1 - y ^ 2) * (q n * r ^ n * deriv (legendreP (n - 1)) y) := by
          rw [← hleg]; ring

/-- PDE 5: `r ∂_r V = (r ∂_r U)² - (r ∂_r Φ)²`. -/
theorem weylPotential_pde_V_r (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    r * deriv (fun s => weylPotentialV N q s y) r =
      (r * deriv (fun s => weylPotentialU N q s y) r) ^ 2 -
      (r * deriv (fun s => weylPotentialPhi N q s y) r) ^ 2 := by
  rw [deriv_r_weylPotentialV, deriv_r_weylPotentialU, deriv_r_weylPotentialPhi]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  have hnk_pos : (0 : ℝ) < (n : ℝ) + (k : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hr_nk : r * r ^ (n + k - 1) = r ^ (n + k) := by
    conv_rhs => rw [show n + k = 1 + (n + k - 1) by omega]; rw [pow_add, pow_one]
  have hr_n : r * r ^ (n - 1) = r ^ n := by
    conv_rhs => rw [show n = 1 + (n - 1) by omega]; rw [pow_add, pow_one]
  have hr_k : r * r ^ (k - 1) = r ^ k := by
    conv_rhs => rw [show k = 1 + (k - 1) by omega]; rw [pow_add, pow_one]
  have hcast : ((n + k : ℕ) : ℝ) = (n : ℝ) + (k : ℝ) := Nat.cast_add n k
  calc
    r * (((n : ℝ) * (k : ℝ) / ((n : ℝ) + (k : ℝ))) * q n * q k *
        (((n + k : ℕ) : ℝ) * r ^ (n + k - 1)) *
        (legendreP n y * legendreP k y - legendreP (n - 1) y * legendreP (k - 1) y))
      = (((n : ℝ) * (k : ℝ) / ((n : ℝ) + (k : ℝ))) * ((n : ℝ) + (k : ℝ))) *
        q n * q k * (r * r ^ (n + k - 1)) *
        (legendreP n y * legendreP k y - legendreP (n - 1) y * legendreP (k - 1) y) := by
          rw [hcast]; ring
    _ = (n : ℝ) * (k : ℝ) * q n * q k * (r ^ n * r ^ k) *
        (legendreP n y * legendreP k y - legendreP (n - 1) y * legendreP (k - 1) y) := by
          rw [div_mul_cancel₀ _ (ne_of_gt hnk_pos), hr_nk, pow_add]
    _ = r * (q n * ((n : ℝ) * r ^ (n - 1)) * legendreP n y) *
          (r * (q k * ((k : ℝ) * r ^ (k - 1)) * legendreP k y)) -
        r * (q n * ((n : ℝ) * r ^ (n - 1)) * legendreP (n - 1) y) *
          (r * (q k * ((k : ℝ) * r ^ (k - 1)) * legendreP (k - 1) y)) := by
          rw [← hr_n, ← hr_k]; ring

/-- PDE 6: `∂_y V = y (r ∂_r U)² + 2(1 - y²)(r ∂_r U)(∂_y U) - y(1 - y²)(∂_y U)²`. -/
theorem weylPotential_pde_V_y (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    deriv (fun t => weylPotentialV N q r t) y =
      y * (r * deriv (fun s => weylPotentialU N q s y) r) ^ 2 +
      2 * (1 - y ^ 2) * (r * deriv (fun s => weylPotentialU N q s y) r) *
        deriv (fun t => weylPotentialU N q r t) y -
      y * (1 - y ^ 2) * (deriv (fun t => weylPotentialU N q r t) y) ^ 2 := by
  rw [deriv_y_weylPotentialV, deriv_r_weylPotentialU, deriv_y_weylPotentialU]
  rw [Finset.mul_sum]
  have hrhs :
      y * (∑ n ∈ Finset.Icc 2 N, r * (q n * ((n : ℝ) * r ^ (n - 1)) * legendreP n y)) ^ 2 +
      2 * (1 - y ^ 2) *
        (∑ n ∈ Finset.Icc 2 N, r * (q n * ((n : ℝ) * r ^ (n - 1)) * legendreP n y)) *
        (∑ k ∈ Finset.Icc 2 N, q k * r ^ k * deriv (legendreP k) y) -
      y * (1 - y ^ 2) * (∑ n ∈ Finset.Icc 2 N, q n * r ^ n * deriv (legendreP n) y) ^ 2 =
      ∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 2 N,
        q n * q k * (r ^ n * r ^ k) *
          (y * ((n : ℝ) * legendreP n y) * ((k : ℝ) * legendreP k y) +
           (1 - y ^ 2) *
             ((n : ℝ) * legendreP n y * deriv (legendreP k) y +
              (k : ℝ) * legendreP k y * deriv (legendreP n) y) -
           y * (1 - y ^ 2) * deriv (legendreP n) y * deriv (legendreP k) y) := by
    have hrew : (∑ n ∈ Finset.Icc 2 N, r * (q n * ((n : ℝ) * r ^ (n - 1)) * legendreP n y)) =
        ∑ n ∈ Finset.Icc 2 N, q n * r ^ n * ((n : ℝ) * legendreP n y) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hr_n : r * r ^ (n - 1) = r ^ n := by
        conv_rhs => rw [show n = 1 + (n - 1) by omega]; rw [pow_add, pow_one]
      rw [← hr_n]; ring
    rw [hrew]
    let S_r := ∑ n ∈ Finset.Icc 2 N, q n * r ^ n * ((n : ℝ) * legendreP n y)
    let S_y := ∑ n ∈ Finset.Icc 2 N, q n * r ^ n * deriv (legendreP n) y
    have h1 : y * S_r ^ 2 = ∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 2 N,
        y * (q n * r ^ n * ((n : ℝ) * legendreP n y)) *
          (q k * r ^ k * ((k : ℝ) * legendreP k y)) := by
      dsimp [S_r]; rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have h2 : 2 * (1 - y ^ 2) * S_r * S_y =
        (∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 2 N,
          (1 - y ^ 2) * (q n * r ^ n * ((n : ℝ) * legendreP n y)) *
            (q k * r ^ k * deriv (legendreP k) y)) +
        (∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 2 N,
          (1 - y ^ 2) * (q k * r ^ k * ((k : ℝ) * legendreP k y)) *
            (q n * r ^ n * deriv (legendreP n) y)) := by
      have hswap : (∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 2 N,
            (1 - y ^ 2) * (q k * r ^ k * ((k : ℝ) * legendreP k y)) *
              (q n * r ^ n * deriv (legendreP n) y)) =
          ∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 2 N,
            (1 - y ^ 2) * (q n * r ^ n * ((n : ℝ) * legendreP n y)) *
              (q k * r ^ k * deriv (legendreP k) y) := by
        rw [Finset.sum_comm]
      rw [hswap]
      dsimp [S_r, S_y]
      have hprod := Finset.sum_mul_sum (Finset.Icc 2 N) (Finset.Icc 2 N)
        (fun n => q n * r ^ n * ((n : ℝ) * legendreP n y))
        (fun k => q k * r ^ k * deriv (legendreP k) y)
      calc
        2 * (1 - y ^ 2) * (∑ n ∈ Finset.Icc 2 N, q n * r ^ n * ((n : ℝ) * legendreP n y)) *
            (∑ k ∈ Finset.Icc 2 N, q k * r ^ k * deriv (legendreP k) y)
          = 2 * ((1 - y ^ 2) * ((∑ n ∈ Finset.Icc 2 N, q n * r ^ n * ((n : ℝ) * legendreP n y)) *
              (∑ k ∈ Finset.Icc 2 N, q k * r ^ k * deriv (legendreP k) y))) := by ring
        _ = 2 * ∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 2 N,
              (1 - y ^ 2) * (q n * r ^ n * ((n : ℝ) * legendreP n y)) *
                (q k * r ^ k * deriv (legendreP k) y) := by
              rw [hprod, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun n _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = _ := two_mul _
    have h3 : y * (1 - y ^ 2) * S_y ^ 2 = ∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 2 N,
        y * (1 - y ^ 2) * (q n * r ^ n * deriv (legendreP n) y) *
          (q k * r ^ k * deriv (legendreP k) y) := by
      rw [pow_two S_y]; dsimp [S_y]; rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    change y * S_r ^ 2 + 2 * (1 - y ^ 2) * S_r * S_y - y * (1 - y ^ 2) * S_y ^ 2 = _
    rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hrhs]
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k hk => ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  have hq_id := legendreP_weyl_quadrature_y (n - 1) (k - 1) y
  have hns : n - 1 + 1 = n := by omega
  have hks : k - 1 + 1 = k := by omega
  have hnc : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hkc : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
  dsimp only at hq_id
  rw [hns, hks, hnc, hkc] at hq_id
  rw [pow_add]
  linear_combination (q n * q k * (r ^ n * r ^ k)) * hq_id

/-- PDE 7 (Axisymmetric Laplace equation): `(1 - y²) ∂_y² U = -(r² ∂_r² U + 2 r ∂_r U) + 2 y ∂_y U`. -/
theorem weylPotential_pde_U_laplace (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    (1 - y ^ 2) * deriv (fun t => deriv (fun t' => weylPotentialU N q r t') t) y =
      -(r ^ 2 * deriv (fun s => deriv (fun s' => weylPotentialU N q s' y) s) r +
        2 * r * deriv (fun s => weylPotentialU N q s y) r) +
      2 * y * deriv (fun t => weylPotentialU N q r t) y := by
  rw [deriv2_y_weylPotentialU, deriv2_r_weylPotentialU, deriv_r_weylPotentialU, deriv_y_weylPotentialU]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hr2 : r ^ 2 * r ^ (n - 2) = r ^ n := by
    conv_rhs => rw [show n = 2 + (n - 2) by omega]; rw [pow_add]
  have hr1 : r * r ^ (n - 1) = r ^ n := by
    conv_rhs => rw [show n = 1 + (n - 1) by omega]; rw [pow_add, pow_one]
  have hnc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hode := legendreP_ode_eval n y
  rw [hnc]
  have hstep :
      q n * r ^ n * (2 * y * deriv (legendreP n) y - (n : ℝ) * ((n : ℝ) + 1) * legendreP n y) =
        -(r ^ 2 * (q n * ((n : ℝ) * ((n : ℝ) - 1) * r ^ (n - 2)) * legendreP n y) +
          2 * (r * (q n * ((n : ℝ) * r ^ (n - 1)) * legendreP n y))) +
        2 * (y * (q n * r ^ n * deriv (legendreP n) y)) := by
    have hA : r ^ 2 * (q n * ((n : ℝ) * ((n : ℝ) - 1) * r ^ (n - 2)) * legendreP n y) =
        q n * r ^ n * ((n : ℝ) * ((n : ℝ) - 1) * legendreP n y) := by
      rw [← hr2]; ring
    have hB : r * (q n * ((n : ℝ) * r ^ (n - 1)) * legendreP n y) =
        q n * r ^ n * ((n : ℝ) * legendreP n y) := by
      rw [← hr1]; ring
    rw [hA, hB]; ring
  calc
    (1 - y ^ 2) * (q n * r ^ n * deriv (deriv (legendreP n)) y)
      = q n * r ^ n * ((1 - y ^ 2) * deriv (deriv (legendreP n)) y) := by ring
    _ = q n * r ^ n * (2 * y * deriv (legendreP n) y - (n : ℝ) * ((n : ℝ) + 1) * legendreP n y) := by
          congr 1; linarith
    _ = -(r ^ 2 * (q n * ((n : ℝ) * ((n : ℝ) - 1) * r ^ (n - 2)) * legendreP n y) +
          2 * r * (q n * ((n : ℝ) * r ^ (n - 1)) * legendreP n y)) +
        2 * y * (q n * r ^ n * deriv (legendreP n) y) := by rw [hstep]; ring

/-! ### 4. Algebraic Cauchy–Riemann twist, complex Ernst, and Weyl quadrature identities -/

/-- Algebraic simplification of the complex Ernst derivative numerators `(Wr, Wy)` under
`C² - S² - a₀² = 0`. -/
lemma ernst_W_numerators_eq (a₀ r y X C S Ur Uy : ℝ)
    (hCS : C ^ 2 - S ^ 2 - a₀ ^ 2 = 0) :
    let rPhir := y * r * Ur + (1 - y ^ 2) * Uy
    let Phiy := -r * Ur + y * Uy
    let rXr := X - 2 * a₀ * (1 - y ^ 2) * Phiy
    let Xy := 2 * a₀ * rPhir
    let rCr := 2 * S * rPhir
    let Cy := 2 * S * Phiy
    let rSr := 2 * C * rPhir
    let Sy := 2 * C * Phiy
    let Ap := X ^ 2 + (1 - y ^ 2) * C ^ 2
    let a1 := X - a₀
    let a2 := S - y * C
    let b1 := X + a₀
    let b2 := -(y * C + S)
    let rDra1 := rXr + 2 * (r * Ur) * a1
    let rDra2 := rSr - y * rCr + 2 * (r * Ur) * a2
    let Dya1 := Xy + 2 * Uy * a1
    let Dya2 := Sy - C - y * Cy + 2 * Uy * a2
    let rDrb1 := rXr
    let rDrb2 := -(y * rCr + rSr)
    let Dyb1 := Xy
    let Dyb2 := -(C + y * Cy + Sy)
    ((rDra1 * b1 - rDra2 * b2) - (a1 * rDrb1 - a2 * rDrb2) = 2 * (r * Ur * Ap + a₀ * X)) ∧
    ((rDra1 * b2 + rDra2 * b1) - (a1 * rDrb2 + a2 * rDrb1) =
      2 * X * (2 * C * (1 - y ^ 2) * Uy - S)) ∧
    ((Dya1 * b1 - Dya2 * b2) - (a1 * Dyb1 - a2 * Dyb2) = 2 * (Uy * Ap - C * S)) ∧
    ((Dya1 * b2 + Dya2 * b1) - (a1 * Dyb2 + a2 * Dyb1) = -2 * C * (2 * r * Ur * X + a₀)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination
      ((Ur * ((-2 * r) + (4 * r * (y ^ 2)))) + (Uy * ((-4 * (y ^ 3)) + (4 * y)))) * hCS
  · ring
  · linear_combination ((Uy * (-2 + (4 * (y ^ 2)))) + (-4 * Ur * r * y)) * hCS
  · ring

/-- Algebraic Cauchy–Riemann twist identities `f² ∂_r ω = (1 - y²) ∂_y ψ` and
`f² ∂_y ω = -r² ∂_r ψ` (cleared of `B̂² / e^{2U}`). -/
lemma ernst_twist_poly_identities (a₀ r y X C S Ur Uy : ℝ)
    (hCS : C ^ 2 - S ^ 2 - a₀ ^ 2 = 0) :
    let rPhir := y * r * Ur + (1 - y ^ 2) * Uy
    let Phiy := -r * Ur + y * Uy
    let rXr := X - 2 * a₀ * (1 - y ^ 2) * Phiy
    let Xy := 2 * a₀ * rPhir
    let rCr := 2 * S * rPhir
    let Cy := 2 * S * Phiy
    let rSr := 2 * C * rPhir
    let Sy := 2 * C * Phiy
    let Ah := X ^ 2 - (1 - y ^ 2) * C ^ 2
    let Bh := (X + a₀) ^ 2 + (y * C + S) ^ 2
    let Ct := a₀ * (1 - y ^ 2) * C + X * (C + y * S)
    let Jh := 2 * X * S - 2 * a₀ * y * C
    let rDrAh := 2 * X * rXr - 2 * (1 - y ^ 2) * C * rCr
    let DyAh := 2 * X * Xy + 2 * y * C ^ 2 - 2 * (1 - y ^ 2) * C * Cy
    let rDrBh := 2 * (X + a₀) * rXr + 2 * (y * C + S) * (y * rCr + rSr)
    let DyBh := 2 * (X + a₀) * Xy + 2 * (y * C + S) * (C + y * Cy + Sy)
    let rDr_rCt := r * Ct + r * (a₀ * (1 - y ^ 2) * rCr + rXr * (C + y * S) + X * (rCr + y * rSr))
    let Dy_rCt := r * (-2 * a₀ * y * C + a₀ * (1 - y ^ 2) * Cy + Xy * (C + y * S) +
      X * (Cy + S + y * Sy))
    let rDrJh := 2 * rXr * S + 2 * X * rSr - 2 * a₀ * y * rCr
    let DyJh := 2 * Xy * S + 2 * X * Sy - 2 * a₀ * C - 2 * a₀ * y * Cy
    ((2 * Ah * rDr_rCt - 2 * r * Ct * rDrAh - 4 * r * Ct * Ah * (r * Ur)) -
      r * (1 - y ^ 2) * (2 * Uy * Jh * Bh + DyJh * Bh - Jh * DyBh) = 0) ∧
    ((2 * Ah * Dy_rCt - 2 * r * Ct * DyAh - 4 * r * Ct * Ah * Uy) +
      r * (2 * (r * Ur) * Jh * Bh + rDrJh * Bh - Jh * rDrBh) = 0) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · linear_combination
      (((C * ((Ur * ((-8 * a₀ * (r ^ 2) * (y ^ 4)) + (8 * a₀ * (r ^ 2) * (y ^ 2)))) +
        (Uy * ((-12 * a₀ * r * (y ^ 3)) + (4 * a₀ * r * y) + (8 * a₀ * r * (y ^ 5)))) +
        (-2 * a₀ * r) + (2 * a₀ * r * (y ^ 2)))) +
        (S * ((Ur * ((-8 * a₀ * (r ^ 2) * (y ^ 3)) + (8 * a₀ * y * (r ^ 2)))) +
        (Uy * ((4 * a₀ * r) + (-12 * a₀ * r * (y ^ 2)) + (8 * a₀ * r * (y ^ 4)))))) +
        (X * ((C * ((-4 * r) + (Ur * ((4 * (r ^ 2)) + (-4 * (r ^ 2) * (y ^ 2)))) +
        (Uy * ((-4 * r * y) + (4 * r * (y ^ 3)))) + (4 * r * (y ^ 2)))) +
        (S * ((Ur * ((-8 * (r ^ 2) * (y ^ 3)) + (8 * y * (r ^ 2)))) +
        (Uy * ((4 * r) + (-12 * r * (y ^ 2)) + (8 * r * (y ^ 4)))))))))) * hCS
  · linear_combination
      (((C * ((Ur * ((-4 * a₀ * y * (r ^ 2)) + (8 * a₀ * (r ^ 2) * (y ^ 3)))) +
        (Uy * ((-8 * a₀ * r * (y ^ 4)) + (8 * a₀ * r * (y ^ 2)))))) +
        (S * ((Ur * ((-4 * a₀ * (r ^ 2)) + (8 * a₀ * (r ^ 2) * (y ^ 2)))) +
        (Uy * ((-8 * a₀ * r * (y ^ 3)) + (8 * a₀ * r * y))))) +
        (X * ((C * ((Uy * ((4 * r) + (-4 * r * (y ^ 2)))) + (-4 * r * y) +
        (4 * Ur * y * (r ^ 2)))) + (S * ((-2 * r) +
        (Ur * ((-4 * (r ^ 2)) + (8 * (r ^ 2) * (y ^ 2)))) +
        (Uy * ((-8 * r * (y ^ 3)) + (8 * r * y))))))))) * hCS

/-- Algebraic Weyl quadrature & complex Ernst PDE identities (cleared of `B̂`):
1. Off-diagonal `(1, 2)` quadrature identity (`Q = 0`, pure ring identity);
2. Diagonal-difference `(1, 1) - (2, 2)` quadrature identity;
3. Real part of the complex Ernst equation `f Δℰ = (∇ℰ)²`;
4. Second-order diagonal-sum `(1, 1) + (2, 2)` quadrature identity. -/
theorem ernst_and_quadrature_poly_identities (a₀ r y X C S Ur Uy Urr Ury : ℝ)
    (hCS : C ^ 2 - S ^ 2 - a₀ ^ 2 = 0) :
    let rPhir := y * r * Ur + (1 - y ^ 2) * Uy
    let Phiy := -r * Ur + y * Uy
    let rXr := X - 2 * a₀ * (1 - y ^ 2) * Phiy
    let Xy := 2 * a₀ * rPhir
    let rCr := 2 * S * rPhir
    let Cy := 2 * S * Phiy
    let rSr := 2 * C * rPhir
    let Sy := 2 * C * Phiy
    let Ah := X ^ 2 - (1 - y ^ 2) * C ^ 2
    let Ap := X ^ 2 + (1 - y ^ 2) * C ^ 2
    let rDrAh := 2 * X * rXr - 2 * (1 - y ^ 2) * C * rCr
    let DyAh := 2 * X * Xy + 2 * y * C ^ 2 - 2 * (1 - y ^ 2) * C * Cy
    let mDyAh := (1 - y ^ 2) * DyAh
    let Wr0 := 2 * (r * Ur * Ap + a₀ * X)
    let Wr1 := 2 * X * (2 * C * (1 - y ^ 2) * Uy - S)
    let Wy0 := 2 * (Uy * Ap - C * S)
    let Wy1 := -2 * C * (2 * r * Ur * X + a₀)
    let mUyy := -(r ^ 2 * Urr + 2 * r * Ur) + 2 * y * Uy
    let rDrAp := 2 * X * rXr + 2 * (1 - y ^ 2) * C * rCr
    let mDyAp := (1 - y ^ 2) * (2 * X * Xy - 2 * y * C ^ 2 + 2 * (1 - y ^ 2) * C * Cy)
    let rDrWr0 := 2 * ((Ur + r * Urr) * r * Ap + r * Ur * rDrAp + a₀ * rXr)
    let rDrWr1 := 2 * rXr * (2 * C * (1 - y ^ 2) * Uy - S) +
      2 * X * (2 * rCr * (1 - y ^ 2) * Uy + 2 * C * (1 - y ^ 2) * (r * Ury) - rSr)
    let mDyWy0 := 2 * (mUyy * Ap + Uy * mDyAp - (1 - y ^ 2) * (Cy * S + C * Sy))
    let mDyWy1 := -2 * (1 - y ^ 2) * Cy * (2 * r * Ur * X + a₀) -
      2 * C * (2 * r * (1 - y ^ 2) * Ury * X + 2 * r * Ur * (1 - y ^ 2) * Xy)
    let b1 := X + a₀
    let b2 := -(y * C + S)
    let rDrb1 := rXr
    let rDrb2 := -(y * rCr + rSr)
    let mDyb1 := (1 - y ^ 2) * Xy
    let mDyb2 := -(1 - y ^ 2) * (C + y * Cy + Sy)
    let tr0 := ((1 + 2 * r * Ur) * Wr0 + rDrWr0) * b1 -
      ((1 + 2 * r * Ur) * Wr1 + rDrWr1) * b2 - 2 * (Wr0 * rDrb1 - Wr1 * rDrb2)
    let ty0 := ((2 * (1 - y ^ 2) * Uy - 2 * y) * Wy0 + mDyWy0) * b1 -
      ((2 * (1 - y ^ 2) * Uy - 2 * y) * Wy1 + mDyWy1) * b2 -
      2 * (Wy0 * mDyb1 - Wy1 * mDyb2)
    let sq0 := (Wr0 ^ 2 - Wr1 ^ 2) + (1 - y ^ 2) * (Wy0 ^ 2 - Wy1 ^ 2)
    let sq1 := 2 * Wr0 * Wr1 + (1 - y ^ 2) * (2 * Wy0 * Wy1)
    let rVr := (r * Ur) ^ 2 - rPhir ^ 2
    let Vy := y * (r * Ur) ^ 2 + 2 * (1 - y ^ 2) * r * Ur * Uy - y * (1 - y ^ 2) * Uy ^ 2
    let Mr := 2 * rVr * Ah + rDrAh
    let My := 2 * Vy * Ah + DyAh
    let rDr_rVr := 2 * (r * Ur) * (r * Ur + r ^ 2 * Urr) -
      2 * rPhir * (y * (r * Ur + r ^ 2 * Urr) + (1 - y ^ 2) * (r * Ury))
    let rDr_rDrAh_true := 2 * rXr ^ 2 +
      2 * X * (rXr - 2 * a₀ * (1 - y ^ 2) * (-(r * Ur + r ^ 2 * Urr) + y * (r * Ury))) -
      2 * (1 - y ^ 2) * (rCr ^ 2 +
        C * (2 * rSr * rPhir + 2 * S * (y * (r * Ur + r ^ 2 * Urr) + (1 - y ^ 2) * (r * Ury))))
    let rDrMr := 2 * rDr_rVr * Ah + 2 * rVr * rDrAh + rDr_rDrAh_true
    let mDy_Vy := (1 - y ^ 2) * (r * Ur) ^ 2 + 2 * y * (r * Ur) * (r * (1 - y ^ 2) * Ury) -
      4 * y * (1 - y ^ 2) * r * Ur * Uy + 2 * (1 - y ^ 2) ^ 2 * (r * Ury * Uy) +
      2 * (1 - y ^ 2) * r * Ur * mUyy - (1 - 3 * y ^ 2) * (1 - y ^ 2) * Uy ^ 2 -
      2 * y * (1 - y ^ 2) * Uy * mUyy
    let mDy_DyAh := (1 - y ^ 2) * (2 * Xy ^ 2 +
      2 * X * (2 * a₀ * (r * Ur + y * r * Ury - 2 * y * Uy)) +
      2 * C ^ 2 + 4 * y * C * Cy -
      2 * (-2 * y * C * Cy + (1 - y ^ 2) * (Cy ^ 2 +
        C * (2 * Sy * Phiy + 2 * S * (-r * Ury + Uy))))) +
      2 * X * (2 * a₀ * (1 - y ^ 2) * mUyy) - 2 * (1 - y ^ 2) * C * (2 * S * y * mUyy)
    (-(1 - y ^ 2) * (Wr0 * Wy0 + Wr1 * Wy1) - y * Ah * Mr +
      (1 - y ^ 2) * Ah * My + 2 * y * Ah ^ 2 = 0) ∧
    ((Wr0 ^ 2 + Wr1 ^ 2) - (1 - y ^ 2) * (Wy0 ^ 2 + Wy1 ^ 2) -
      2 * Ah * (Mr + y * My - 2 * Ah) = 0) ∧
    (Ah * (tr0 + ty0) - (b1 * sq0 + b2 * sq1) = 0) ∧
    (2 * (rDrMr * Ah - Mr * rDrAh) + 2 * (((2 * mDy_Vy * Ah + 2 * Vy * mDyAh + mDy_DyAh) -
      y * My) * Ah - My * mDyAh) + (Wr0 ^ 2 + Wr1 ^ 2) + (1 - y ^ 2) * (Wy0 ^ 2 + Wy1 ^ 2) = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · ring
  · linear_combination ((-4 * (X ^ 2)) + ((C ^ 2) * (4 + (-4 * (y ^ 2))))) * hCS
  · linear_combination
      (((X * ((C ^ 2) * ((Ur * ((-8 * r) + (-4 * r * (y ^ 4)) + (12 * r * (y ^ 2)))) +
        (Uy * ((-8 * (y ^ 3)) + (4 * y) + (4 * (y ^ 5)))) +
        ((Ur ^ 2) * ((8 * (r ^ 2)) + (-16 * (r ^ 2) * (y ^ 2)) + (8 * (r ^ 2) * (y ^ 4)))) +
        ((Uy ^ 2) * (8 + (-24 * (y ^ 2)) + (-8 * (y ^ 6)) + (24 * (y ^ 4))))))) +
        ((C ^ 2) * ((-4 * a₀) + (Ur * ((4 * a₀ * r) + (-8 * a₀ * r * (y ^ 2)) +
        (4 * a₀ * r * (y ^ 4)))) + (Uy * ((-4 * a₀ * y) + (-4 * a₀ * (y ^ 5)) +
        (8 * a₀ * (y ^ 3)))) + (4 * a₀ * (y ^ 2)))) +
        ((X ^ 2) * ((4 * a₀) + (Ur * ((-4 * a₀ * r) + (4 * a₀ * r * (y ^ 2)))) +
        (Uy * ((-4 * a₀ * (y ^ 3)) + (4 * a₀ * y))))) +
        ((X ^ 3) * ((Ur * ((8 * r) + (-4 * r * (y ^ 2)))) +
        (Uy * ((-4 * y) + (4 * (y ^ 3)))) +
        ((Ur ^ 2) * ((-8 * (r ^ 2)) + (8 * (r ^ 2) * (y ^ 2)))) +
        ((Uy ^ 2) * (-8 + (-8 * (y ^ 4)) + (16 * (y ^ 2)))))))) * hCS
  · linear_combination
      ((((C ^ 2) * (-4 + (4 * (y ^ 2)) +
        ((Ur ^ 2) * ((16 * (r ^ 2)) + (-32 * (r ^ 2) * (y ^ 2)) + (16 * (r ^ 2) * (y ^ 4)))) +
        ((Uy ^ 2) * (16 + (-48 * (y ^ 2)) + (-16 * (y ^ 6)) + (48 * (y ^ 4)))))) +
        ((X ^ 2) * (-4 + ((Ur ^ 2) * ((16 * (r ^ 2)) + (-16 * (r ^ 2) * (y ^ 2)))) +
        ((Uy ^ 2) * (16 + (-32 * (y ^ 2)) + (16 * (y ^ 4)))))))) * hCS

end TruthMines.BlackHoleUniqueness
