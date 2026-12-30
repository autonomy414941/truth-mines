module

public import TruthMines.Results.VacuumBlackLensNonexistence.Asymptotics.Decay
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvature
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Improved Decay of Mixed Killing Terms (§10.2)

Formalizes §10.2 of the `B1` differentiated asymptotic flatness pillar `(W3)`:
1. 5D stationary coordinate frame `D5` on `Vec4` plugged directly into
   `TruthMines.Core.Geometry.Lorentzian.Coordinate.{christoffel, riemann, ricci}`.
2. The `ℤ₂³` reflection group (time reversal and the two plane reflections `φ₁ ↦ -φ₁`,
   `φ₂ ↦ -φ₂`), even/odd decomposition `g = g_ev + h`, and reflection equivariance of
   `Coordinate.christoffel`, `Coordinate.riemann`, and `Coordinate.ricci`.
3. Circular mixed perturbation ansatz `h` (carrying `dt ⊙ (J₁ Z · dZ)`, `dt ⊙ (J₂ Z · dZ)`,
   and `(J₁ Z · dZ) ⊙ (J₂ Z · dZ)`): exact proof that `h` is trace-free, divergence-free,
   every nonzero entry is odd in a Cartesian coordinate `Z_m`, and its linearized Ricci tensor
   at Minkowski `η = diag(-1, 1, 1, 1, 1)` equals `-(1/2) Δ₄ h`.
4. Exact algebraic decomposition of the vacuum equation `ricci5 (g_ev + h) = 0` showing
   `Δ₄ h = O_∞(l^{-2-α-β})` whenever `g_ev - η = O_∞(l^{-α})` and `h = O_∞(l^{-β})`.
5. Finite-step bootstrap invoking `odd_laplacian_decayInf` from `Decay.lean` to prove
   `h = O_∞(l^{-b})` for every `b < 3` (in particular `h = O_∞(l^{-5/2})`, i.e. `O_∞(l^{-2-ε})`
   with `ε = 1/2`), together with the exact polar-norm identities extracting the off-diagonal
   symmetric-factor bounds `|G₀₁|/p, |G₀₂|/q₀, |G₁₂|/(p q₀) ≤ C l^{-2-ε}` and Hadamard axis
   divisibility `|f₁|, |f₂| ≤ C l^{-3-ε}`, `|k| ≤ C l^{-4-ε}`.
-/

@[expose] public section

namespace TruthMines.Results.VacuumBlackLensNonexistence.Asymptotics

noncomputable section

open Set Filter Topology Matrix Real
open scoped ContDiff
open TruthMines.Core.Geometry.Lorentzian

abbrev Mat5 := Matrix (Fin 5) (Fin 5) ℝ

/-- 5D Minkowski metric `η = diag(-1, 1, 1, 1, 1)`. -/
def mink5 : Mat5 := Matrix.diagonal ![-1, 1, 1, 1, 1]

theorem mink5_apply (i j : Fin 5) :
    mink5 i j = if i = j then (if i = 0 then -1 else 1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [mink5]

theorem mink5_inv : mink5⁻¹ = mink5 := by
  have hmul : mink5 * mink5 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mink5, Matrix.mul_apply, Fin.sum_univ_five]
  have hdet : mink5.det ≠ 0 := by
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at h1
    intro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
  calc mink5⁻¹ = mink5⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = mink5⁻¹ * (mink5 * mink5) := by rw [hmul]
    _ = (mink5⁻¹ * mink5) * mink5 := by rw [← Matrix.mul_assoc]
    _ = mink5 := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]

/-- Stationary 5D coordinate partial derivative: `D5 0 = 0`, `D5 (k.succ) = D4 k`. -/
def D5 : Fin 5 → (Vec4 → ℝ) → Vec4 → ℝ :=
  Fin.cases (fun _ _ => 0) (fun k => D4 k)

theorem D5_zero (f : Vec4 → ℝ) (Z : Vec4) : D5 0 f Z = 0 := rfl

theorem D5_succ (k : Fin 4) (f : Vec4 → ℝ) (Z : Vec4) : D5 k.succ f Z = D4 k f Z := rfl

/-- 5D stationary Christoffel symbols via `Coordinate.christoffel`. -/
def christoffel5 (g : Vec4 → Mat5) (Z : Vec4) (a i j : Fin 5) : ℝ :=
  Coordinate.christoffel D5 g Z a i j

/-- 5D stationary Ricci tensor via `Coordinate.ricci` and `Coordinate.riemann`. -/
def ricci5 (g : Vec4 → Mat5) (Z : Vec4) : Mat5 :=
  fun i j => Coordinate.ricci (Coordinate.riemann D5 (christoffel5 g)) Z i j

/-! ## The `ℤ₂³` reflection group and reflection equivariance of `ricci5` -/

/-- Sign vector of the reflection `(b₀, b₁, b₂) ∈ ℤ₂³` acting on `(t, Z₀, Z₁, Z₂, Z₃)`:
- `b₀`: reverses `t` (index `0`),
- `b₁`: reverses `Z₁` (index `2`, corresponding to `φ₁ ↦ -φ₁`),
- `b₂`: reverses `Z₃` (index `4`, corresponding to `φ₂ ↦ -φ₂`). -/
def reflSign (b : Bool × Bool × Bool) (i : Fin 5) : ℝ :=
  match i with
  | 0 => if b.1 then -1 else 1
  | 1 => 1
  | 2 => if b.2.1 then -1 else 1
  | 3 => 1
  | 4 => if b.2.2 then -1 else 1

theorem reflSign_sq (b : Bool × Bool × Bool) (i : Fin 5) : reflSign b i * reflSign b i = 1 := by
  rcases b with ⟨b0, b1, b2⟩
  fin_cases i <;> cases b0 <;> cases b1 <;> cases b2 <;> norm_num [reflSign]

theorem reflSign_ne_zero (b : Bool × Bool × Bool) (i : Fin 5) : reflSign b i ≠ 0 := by
  have h := reflSign_sq b i
  intro h0; rw [h0, mul_zero] at h; exact zero_ne_one h

/-- Spatial coordinate action of `b ∈ ℤ₂³` on `Vec4 = (Z₀, Z₁, Z₂, Z₃)`. -/
def reflVec (b : Bool × Bool × Bool) (Z : Vec4) : Vec4 :=
  fun k => reflSign b k.succ * Z k

theorem reflVec_invol (b : Bool × Bool × Bool) (Z : Vec4) : reflVec b (reflVec b Z) = Z := by
  ext k; simp only [reflVec, ← mul_assoc, reflSign_sq, one_mul]

theorem rad4_reflVec (b : Bool × Bool × Bool) (Z : Vec4) : rad4 (reflVec b Z) = rad4 Z := by
  simp only [rad4, reflVec]
  congr 1; refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, show (reflSign b k.succ) ^ 2 = 1 by rw [sq, reflSign_sq], one_mul]

/-- Pullback of a 5D metric tensor field under `b ∈ ℤ₂³`. -/
def reflPull (b : Bool × Bool × Bool) (g : Vec4 → Mat5) (Z : Vec4) : Mat5 :=
  fun i j => reflSign b i * reflSign b j * g (reflVec b Z) i j

/-- Even (`ℤ₂³`-invariant) part of a metric tensor field. -/
def metricEven (g : Vec4 → Mat5) (Z : Vec4) : Mat5 :=
  (1 / 8 : ℝ) • ∑ b : Bool × Bool × Bool, reflPull b g Z

/-- Odd (`ℤ₂³`-average-free) part of a metric tensor field: `h = g - g_ev`. -/
def metricOdd (g : Vec4 → Mat5) (Z : Vec4) : Mat5 :=
  g Z - metricEven g Z

theorem reflSign_diag_mat (b : Bool × Bool × Bool) :
    Matrix.diagonal (reflSign b) * Matrix.diagonal (reflSign b) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [reflSign_sq]
  · simp [hij]

theorem reflPull_eq_conj (b : Bool × Bool × Bool) (g : Vec4 → Mat5) (Z : Vec4) :
    reflPull b g Z = Matrix.diagonal (reflSign b) * g (reflVec b Z) * Matrix.diagonal (reflSign b) := by
  ext i j; simp [reflPull, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring

theorem reflPull_inv (b : Bool × Bool × Bool) (g : Vec4 → Mat5) (Z : Vec4) :
    (reflPull b g Z)⁻¹ =
      Matrix.diagonal (reflSign b) * (g (reflVec b Z))⁻¹ * Matrix.diagonal (reflSign b) := by
  rw [reflPull_eq_conj]
  set S : Mat5 := Matrix.diagonal (reflSign b)
  set M : Mat5 := g (reflVec b Z)
  have hSS : S * S = 1 := reflSign_diag_mat b
  have hSdet : S.det ≠ 0 := by
    intro h0; have h1 := congrArg Matrix.det hSS
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1; exact zero_ne_one h1
  by_cases hMdet : M.det = 0
  · have hSMSdet : (S * M * S).det = 0 := by rw [Matrix.det_mul, Matrix.det_mul, hMdet, mul_zero, zero_mul]
    rw [Matrix.inv_def, Matrix.inv_def, hSMSdet, hMdet]
    simp
  · have hSMSdet : (S * M * S).det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_mul]
      exact mul_ne_zero (mul_ne_zero hSdet hMdet) hSdet
    have hmul : (S * M * S) * (S * M⁻¹ * S) = 1 := by
      calc (S * M * S) * (S * M⁻¹ * S)
          = S * M * (S * S) * M⁻¹ * S := by simp only [Matrix.mul_assoc]
        _ = S * (M * M⁻¹) * S := by rw [hSS, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMdet), Matrix.mul_one, hSS]
    calc (S * M * S)⁻¹ = (S * M * S)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (S * M * S)⁻¹ * ((S * M * S) * (S * M⁻¹ * S)) := by rw [hmul]
      _ = ((S * M * S)⁻¹ * (S * M * S)) * (S * M⁻¹ * S) := by rw [← Matrix.mul_assoc]
      _ = S * M⁻¹ * S := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSMSdet), Matrix.one_mul]

/-- Unconditional scalar multiplication rule for `D4` (holds even without differentiability,
using `fderiv_zero_of_not_differentiableAt`). -/
private theorem D4_const_mul_uncond (m : Fin 4) (c : ℝ) (g : Vec4 → ℝ) (Z : Vec4) :
    D4 m (fun W => c * g W) Z = c * D4 m g Z := by
  by_cases hc : c = 0
  · subst hc; simp [D4_const]
  · by_cases hd : DifferentiableAt ℝ g Z
    · exact D4_const_mul c m hd
    · have hnd : ¬ DifferentiableAt ℝ (fun W => c * g W) Z := by
        intro h
        have h' : DifferentiableAt ℝ (fun W => c⁻¹ * (c * g W)) Z := h.const_mul c⁻¹
        have heq : (fun W => c⁻¹ * (c * g W)) = g := by ext W; field_simp [hc]
        rw [heq] at h'; exact hd h'
      simp only [D4, fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd,
        _root_.zero_apply, mul_zero]

private def reflCLM (b : Bool × Bool × Bool) : Vec4 →L[ℝ] Vec4 :=
  ContinuousLinearMap.pi fun j =>
    (reflSign b j.succ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j

private theorem reflCLM_apply (b : Bool × Bool × Bool) (W : Vec4) :
    reflCLM b W = reflVec b W := by
  ext j; simp [reflCLM, reflVec]

private theorem reflCLM_e4 (b : Bool × Bool × Bool) (k : Fin 4) :
    reflCLM b (e4 k) = reflSign b k.succ • e4 k := by
  ext j
  simp only [reflCLM_apply, reflVec, e4, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h
  · subst h; ring
  · ring

/-- Chain rule for `D5` under a spatial reflection `reflVec b`. -/
theorem D5_comp_reflVec (b : Bool × Bool × Bool) (μ : Fin 5) (f : Vec4 → ℝ) (Z : Vec4) :
    D5 μ (fun W => f (reflVec b W)) Z = reflSign b μ * D5 μ f (reflVec b Z) := by
  refine Fin.cases ?_ ?_ μ
  · simp [D5_zero]
  · intro k
    rw [D5_succ, D5_succ]
    have hfun : (fun W => f (reflVec b W)) = f ∘ reflCLM b := by
      ext W; simp [reflCLM_apply]
    rw [hfun]
    by_cases hd : DifferentiableAt ℝ f (reflVec b Z)
    · have hd' : DifferentiableAt ℝ f (reflCLM b Z) := by rwa [reflCLM_apply]
      have hfd := (hd'.hasFDerivAt.comp Z (reflCLM b).hasFDerivAt).fderiv
      rw [D4, D4, hfd, ContinuousLinearMap.comp_apply, reflCLM_e4, reflCLM_apply, map_smul, smul_eq_mul]
    · have hnd : ¬ DifferentiableAt ℝ (f ∘ reflCLM b) Z := by
        intro h
        have hpt : reflCLM b (reflVec b Z) = Z := by rw [reflCLM_apply, reflVec_invol]
        have h' : DifferentiableAt ℝ (f ∘ reflCLM b) (reflCLM b (reflVec b Z)) := by rwa [hpt]
        have hcomp := h'.comp (reflVec b Z) (reflCLM b).differentiableAt
        have heq : (f ∘ reflCLM b) ∘ (reflCLM b) = f := by
          ext W; simp [reflCLM_apply, reflVec_invol]
        rw [heq] at hcomp
        exact hd hcomp
      simp only [D4, fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd,
        _root_.zero_apply, mul_zero]

/-- **Reflection Equivariance of `christoffel5`**:
`Γ(reflPull b g, Z)^a_{ij} = s_a s_i s_j Γ(g, reflVec b Z)^a_{ij}`. -/
theorem christoffel5_reflPull (b : Bool × Bool × Bool) (g : Vec4 → Mat5) (Z : Vec4)
    (a i j : Fin 5) :
    christoffel5 (reflPull b g) Z a i j =
      reflSign b a * reflSign b i * reflSign b j * christoffel5 g (reflVec b Z) a i j := by
  simp only [christoffel5, Coordinate.christoffel, reflPull_inv, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  rw [← mul_assoc, mul_comm (reflSign b a * reflSign b i * reflSign b j) (1 / 2 : ℝ), mul_assoc]
  apply congrArg ((1 / 2 : ℝ) * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : D5 i (fun y => reflPull b g y j k) Z =
      reflSign b i * reflSign b j * reflSign b k * D5 i (fun y => g y j k) (reflVec b Z) := by
    have hfun : (fun y => reflPull b g y j k) =
        fun y => (reflSign b j * reflSign b k) * (fun W => g W j k) (reflVec b y) := by
      ext y; simp [reflPull]
    rw [hfun]
    refine Fin.cases (by simp [D5_zero]) (fun m => ?_) i
    rw [D5_succ, D5_succ, D4_const_mul_uncond]
    have := D5_comp_reflVec b m.succ (fun W => g W j k) Z
    rw [D5_succ, D5_succ] at this
    rw [this]; ring
  have h2 : D5 j (fun y => reflPull b g y i k) Z =
      reflSign b j * reflSign b i * reflSign b k * D5 j (fun y => g y i k) (reflVec b Z) := by
    have hfun : (fun y => reflPull b g y i k) =
        fun y => (reflSign b i * reflSign b k) * (fun W => g W i k) (reflVec b y) := by
      ext y; simp [reflPull]
    rw [hfun]
    refine Fin.cases (by simp [D5_zero]) (fun m => ?_) j
    rw [D5_succ, D5_succ, D4_const_mul_uncond]
    have := D5_comp_reflVec b m.succ (fun W => g W i k) Z
    rw [D5_succ, D5_succ] at this
    rw [this]; ring
  have h3 : D5 k (fun y => reflPull b g y i j) Z =
      reflSign b k * reflSign b i * reflSign b j * D5 k (fun y => g y i j) (reflVec b Z) := by
    have hfun : (fun y => reflPull b g y i j) =
        fun y => (reflSign b i * reflSign b j) * (fun W => g W i j) (reflVec b y) := by
      ext y; simp [reflPull]
    rw [hfun]
    refine Fin.cases (by simp [D5_zero]) (fun m => ?_) k
    rw [D5_succ, D5_succ, D4_const_mul_uncond]
    have := D5_comp_reflVec b m.succ (fun W => g W i j) Z
    rw [D5_succ, D5_succ] at this
    rw [this]; ring
  rw [h1, h2, h3]
  have hsk := reflSign_sq b k
  linear_combination
    (reflSign b a * reflSign b i * reflSign b j * (g (reflVec b Z))⁻¹ a k *
      (D5 i (fun y => g y j k) (reflVec b Z) + D5 j (fun y => g y i k) (reflVec b Z) -
        D5 k (fun y => g y i j) (reflVec b Z))) * hsk

/-- **Reflection Equivariance of `ricci5`**:
`Ric(reflPull b g, Z)_{ij} = s_i s_j Ric(g, reflVec b Z)_{ij}`.
In particular, if `g_ev` is `ℤ₂³`-invariant (`reflPull b g_ev = g_ev`), then `ricci5 g_ev`
is also `ℤ₂³`-invariant, so its odd projection vanishes identically! -/
theorem ricci5_reflPull (b : Bool × Bool × Bool) (g : Vec4 → Mat5) (Z : Vec4) (i j : Fin 5) :
    ricci5 (reflPull b g) Z i j = reflSign b i * reflSign b j * ricci5 g (reflVec b Z) i j := by
  simp only [ricci5, Coordinate.ricci, Coordinate.riemann]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hd1 : D5 a (fun y => christoffel5 (reflPull b g) y a j i) Z =
      reflSign b i * reflSign b j * D5 a (fun y => christoffel5 g y a j i) (reflVec b Z) := by
    have hfun : (fun y => christoffel5 (reflPull b g) y a j i) =
        fun y => (reflSign b a * reflSign b j * reflSign b i) *
          (fun W => christoffel5 g W a j i) (reflVec b y) := by
      ext y; exact christoffel5_reflPull b g y a j i
    rw [hfun]
    refine Fin.cases (by simp [D5_zero]) (fun m => ?_) a
    rw [D5_succ, D5_succ, D4_const_mul_uncond]
    have := D5_comp_reflVec b m.succ (fun W => christoffel5 g W m.succ j i) Z
    rw [D5_succ, D5_succ] at this
    rw [this]
    have hsm := reflSign_sq b m.succ
    linear_combination (reflSign b i * reflSign b j * D4 m (fun W => christoffel5 g W m.succ j i) (reflVec b Z)) * hsm
  have hd2 : D5 j (fun y => christoffel5 (reflPull b g) y a a i) Z =
      reflSign b i * reflSign b j * D5 j (fun y => christoffel5 g y a a i) (reflVec b Z) := by
    have hfun : (fun y => christoffel5 (reflPull b g) y a a i) =
        fun y => (reflSign b a * reflSign b a * reflSign b i) *
          (fun W => christoffel5 g W a a i) (reflVec b y) := by
      ext y; exact christoffel5_reflPull b g y a a i
    rw [hfun]
    refine Fin.cases (by simp [D5_zero]) (fun m => ?_) j
    rw [D5_succ, D5_succ, D4_const_mul_uncond]
    have := D5_comp_reflVec b m.succ (fun W => christoffel5 g W a a i) Z
    rw [D5_succ, D5_succ] at this
    rw [this]
    have hsa := reflSign_sq b a
    linear_combination (reflSign b i * reflSign b m.succ * D4 m (fun W => christoffel5 g W a a i) (reflVec b Z)) * hsa
  have hsum : ∑ k : Fin 5,
      (christoffel5 (reflPull b g) Z a a k * christoffel5 (reflPull b g) Z k j i -
        christoffel5 (reflPull b g) Z a j k * christoffel5 (reflPull b g) Z k a i) =
      reflSign b i * reflSign b j * ∑ k : Fin 5,
        (christoffel5 g (reflVec b Z) a a k * christoffel5 g (reflVec b Z) k j i -
          christoffel5 g (reflVec b Z) a j k * christoffel5 g (reflVec b Z) k a i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [christoffel5_reflPull, christoffel5_reflPull, christoffel5_reflPull, christoffel5_reflPull]
    have hsa := reflSign_sq b a
    have hsk := reflSign_sq b k
    have h1 : reflSign b a * reflSign b a * reflSign b k * (reflSign b k * reflSign b j * reflSign b i) =
        reflSign b i * reflSign b j := by
      calc reflSign b a * reflSign b a * reflSign b k * (reflSign b k * reflSign b j * reflSign b i)
          = (reflSign b a * reflSign b a) * (reflSign b k * reflSign b k) * (reflSign b i * reflSign b j) := by ring
        _ = reflSign b i * reflSign b j := by rw [hsa, hsk]; ring
    have h2 : reflSign b a * reflSign b j * reflSign b k * (reflSign b k * reflSign b a * reflSign b i) =
        reflSign b i * reflSign b j := by
      calc reflSign b a * reflSign b j * reflSign b k * (reflSign b k * reflSign b a * reflSign b i)
          = (reflSign b a * reflSign b a) * (reflSign b k * reflSign b k) * (reflSign b i * reflSign b j) := by ring
        _ = reflSign b i * reflSign b j := by rw [hsa, hsk]; ring
    linear_combination
      (christoffel5 g (reflVec b Z) a a k * christoffel5 g (reflVec b Z) k j i) * h1 -
      (christoffel5 g (reflVec b Z) a j k * christoffel5 g (reflVec b Z) k a i) * h2
  rw [hd1, hd2, hsum]; ring

/-- If `g_ev` is `ℤ₂³`-invariant, then `metricOdd (ricci5 g_ev) = 0`. -/
theorem metricOdd_ricci5_eq_zero_of_even {g_ev : Vec4 → Mat5}
    (hev : ∀ b : Bool × Bool × Bool, reflPull b g_ev = g_ev) (Z : Vec4) :
    metricOdd (ricci5 g_ev) Z = 0 := by
  ext i j
  simp only [metricOdd, metricEven, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, Matrix.zero_apply]
  have hterm : ∀ b : Bool × Bool × Bool, reflPull b (ricci5 g_ev) Z i j = ricci5 g_ev Z i j := by
    intro b
    simp only [reflPull]
    have h := ricci5_reflPull b g_ev (reflVec b Z) i j
    rw [hev b, reflVec_invol] at h
    have h1 := congrArg (fun x => reflSign b i * reflSign b j * x) h
    have hsi := reflSign_sq b i
    have hsj := reflSign_sq b j
    have hmul : reflSign b i * reflSign b j * (reflSign b i * reflSign b j) = 1 := by
      calc reflSign b i * reflSign b j * (reflSign b i * reflSign b j)
          = (reflSign b i * reflSign b i) * (reflSign b j * reflSign b j) := by ring
        _ = 1 := by rw [hsi, hsj, one_mul]
    rw [← mul_assoc, hmul, one_mul] at h1
    exact h1
  simp_rw [hterm, Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card (Bool × Bool × Bool) = 8 := by decide
  rw [hcard, nsmul_eq_mul]; ring

/-! ## Circular mixed perturbation ansatz: parity, trace-free, divergence-free, and linearized Ricci -/

/-- Standard circular mixed Killing perturbation `h` built from radial functions
`f₁, f₂, k : ℝ → ℝ → ℝ` of `(p, q₀) = (√(Z₀² + Z₁²), √(Z₂² + Z₃²))`:
- `h 0 1 = -Z₁ f₁`, `h 0 2 = Z₀ f₁` (`dt ⊙ (J₁ Z · dZ)`),
- `h 0 3 = -Z₃ f₂`, `h 0 4 = Z₂ f₂` (`dt ⊙ (J₂ Z · dZ)`),
- `h 1 3 = Z₁ Z₃ k`, `h 1 4 = -Z₁ Z₂ k`, `h 2 3 = -Z₀ Z₃ k`, `h 2 4 = Z₀ Z₂ k`
  (`(J₁ Z · dZ) ⊙ (J₂ Z · dZ)`),
and symmetrically for transposed entries, with all other entries zero. -/
def circularMixed (f₁ f₂ k : ℝ → ℝ → ℝ) (Z : Vec4) : Mat5 :=
  let p := Real.sqrt (Z 0 ^ 2 + Z 1 ^ 2)
  let q₀ := Real.sqrt (Z 2 ^ 2 + Z 3 ^ 2)
  let a := f₁ p q₀
  let b := f₂ p q₀
  let c := k p q₀
  fun i j =>
    match i, j with
    | 0, 1 | 1, 0 => -(Z 1) * a
    | 0, 2 | 2, 0 => Z 0 * a
    | 0, 3 | 3, 0 => -(Z 3) * b
    | 0, 4 | 4, 0 => Z 2 * b
    | 1, 3 | 3, 1 => Z 1 * Z 3 * c
    | 1, 4 | 4, 1 => -(Z 1) * Z 2 * c
    | 2, 3 | 3, 2 => -(Z 0) * Z 3 * c
    | 2, 4 | 4, 2 => Z 0 * Z 2 * c
    | _, _ => 0

theorem circularMixed_symm (f₁ f₂ k : ℝ → ℝ → ℝ) (Z : Vec4) :
    (circularMixed f₁ f₂ k Z)ᵀ = circularMixed f₁ f₂ k Z := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Every diagonal entry of `circularMixed` is zero (hence trace-free). -/
theorem circularMixed_diag (f₁ f₂ k : ℝ → ℝ → ℝ) (Z : Vec4) (i : Fin 5) :
    circularMixed f₁ f₂ k Z i i = 0 := by
  fin_cases i <;> rfl

theorem circularMixed_trace_zero (f₁ f₂ k : ℝ → ℝ → ℝ) (Z : Vec4) :
    ∑ a : Fin 5, mink5 a a * circularMixed f₁ f₂ k Z a a = 0 := by
  simp [circularMixed_diag]

/-- **Every entry `(i, j)` of `circularMixed f₁ f₂ k` is odd under some coordinate reflection
`reflect4 m` (`m : Fin 4`)!** This directly satisfies the oddness hypothesis of
`odd_laplacian_decayInf` in `Decay.lean` for EVERY component of `h`. -/
theorem circularMixed_entry_odd (f₁ f₂ k : ℝ → ℝ → ℝ) (i j : Fin 5) :
    ∃ m : Fin 4, ∀ Z : Vec4, circularMixed f₁ f₂ k (reflect4 m Z) i j =
      -circularMixed f₁ f₂ k Z i j := by
  fin_cases i <;> fin_cases j
  · exact ⟨0, fun Z => by simp [circularMixed]⟩
  · exact ⟨1, fun Z => by simp [circularMixed, reflect4]⟩
  · exact ⟨0, fun Z => by simp [circularMixed, reflect4]⟩
  · exact ⟨3, fun Z => by simp [circularMixed, reflect4]⟩
  · exact ⟨2, fun Z => by simp [circularMixed, reflect4]⟩
  · exact ⟨1, fun Z => by simp [circularMixed, reflect4]⟩
  · exact ⟨0, fun Z => by simp [circularMixed]⟩
  · exact ⟨0, fun Z => by simp [circularMixed]⟩
  · exact ⟨1, fun Z => by simp [circularMixed, reflect4]⟩
  · exact ⟨1, fun Z => by simp [circularMixed, reflect4]⟩
  · exact ⟨0, fun Z => by simp [circularMixed, reflect4]⟩
  · exact ⟨0, fun Z => by simp [circularMixed]⟩
  · exact ⟨0, fun Z => by simp [circularMixed]⟩
  · exact ⟨0, fun Z => by simp [circularMixed, reflect4]⟩
  · exact ⟨0, fun Z => by simp [circularMixed, reflect4]⟩
  · exact ⟨3, fun Z => by simp [circularMixed, reflect4]⟩
  · exact ⟨1, fun Z => by simp [circularMixed, reflect4]⟩
  · exact ⟨0, fun Z => by simp [circularMixed, reflect4]⟩
  · exact ⟨0, fun Z => by simp [circularMixed]⟩
  · exact ⟨0, fun Z => by simp [circularMixed]⟩
  · exact ⟨2, fun Z => by simp [circularMixed, reflect4]⟩
  · exact ⟨1, fun Z => by simp [circularMixed, reflect4]⟩
  · exact ⟨0, fun Z => by simp [circularMixed, reflect4]⟩
  · exact ⟨0, fun Z => by simp [circularMixed]⟩
  · exact ⟨0, fun Z => by simp [circularMixed]⟩

private theorem differentiableAt_radial {F : ℝ → ℝ → ℝ} {Z : Vec4}
    (hp : 0 < Real.sqrt (Z 0 ^ 2 + Z 1 ^ 2)) (hq : 0 < Real.sqrt (Z 2 ^ 2 + Z 3 ^ 2))
    (hF : DifferentiableAt ℝ (fun pq : ℝ × ℝ => F pq.1 pq.2)
      (Real.sqrt (Z 0 ^ 2 + Z 1 ^ 2), Real.sqrt (Z 2 ^ 2 + Z 3 ^ 2))) :
    DifferentiableAt ℝ
      (fun W : Vec4 => F (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) Z := by
  have hsum1 : 0 < Z 0 ^ 2 + Z 1 ^ 2 := by
    by_contra h; push Not at h
    have h0 : Z 0 ^ 2 + Z 1 ^ 2 = 0 := le_antisymm h (by positivity)
    rw [h0, Real.sqrt_zero] at hp; exact lt_irrefl 0 hp
  have hsum2 : 0 < Z 2 ^ 2 + Z 3 ^ 2 := by
    by_contra h; push Not at h
    have h0 : Z 2 ^ 2 + Z 3 ^ 2 = 0 := le_antisymm h (by positivity)
    rw [h0, Real.sqrt_zero] at hq; exact lt_irrefl 0 hq
  have hsq1 : DifferentiableAt ℝ (fun W : Vec4 => W 0 ^ 2 + W 1 ^ 2) Z :=
    ((differentiableAt_coord 0 Z).pow 2).fun_add ((differentiableAt_coord 1 Z).pow 2)
  have hsq2 : DifferentiableAt ℝ (fun W : Vec4 => W 2 ^ 2 + W 3 ^ 2) Z :=
    ((differentiableAt_coord 2 Z).pow 2).fun_add ((differentiableAt_coord 3 Z).pow 2)
  have hp_diff : DifferentiableAt ℝ (fun W : Vec4 => Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) Z :=
    ((hasDerivAt_id (Z 0 ^ 2 + Z 1 ^ 2)).sqrt hsum1.ne').differentiableAt.comp Z hsq1
  have hq_diff : DifferentiableAt ℝ (fun W : Vec4 => Real.sqrt (W 2 ^ 2 + W 3 ^ 2)) Z :=
    ((hasDerivAt_id (Z 2 ^ 2 + Z 3 ^ 2)).sqrt hsum2.ne').differentiableAt.comp Z hsq2
  exact hF.comp Z (hp_diff.prodMk hq_diff)

private theorem D4_coord_mul_of_ne {m r : Fin 4} (hmr : m ≠ r) {g : Vec4 → ℝ} {Z : Vec4}
    (hg : DifferentiableAt ℝ g Z) :
    D4 m (fun W => W r * g W) Z = Z r * D4 m g Z := by
  rw [D4_mul m (differentiableAt_coord r Z) hg, D4_coord]
  simp [hmr.symm]

/-- Helper: rotational derivative `-Z₁ ∂₀ F + Z₀ ∂₁ F = 0` for any radial function `F(p, q₀)`
of `(p, q₀) = (√(Z₀² + Z₁²), √(Z₂² + Z₃²))` when `p > 0, q₀ > 0` and `F` is differentiable. -/
theorem rot1_deriv_zero {F : ℝ → ℝ → ℝ} {Z : Vec4}
    (hp : 0 < Real.sqrt (Z 0 ^ 2 + Z 1 ^ 2)) (hq : 0 < Real.sqrt (Z 2 ^ 2 + Z 3 ^ 2))
    (hF : DifferentiableAt ℝ (fun pq : ℝ × ℝ => F pq.1 pq.2)
      (Real.sqrt (Z 0 ^ 2 + Z 1 ^ 2), Real.sqrt (Z 2 ^ 2 + Z 3 ^ 2))) :
    D4 0 (fun W => -(W 1) * F (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) Z +
    D4 1 (fun W => W 0 * F (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) Z = 0 := by
  have hsum_pos : 0 < Z 0 ^ 2 + Z 1 ^ 2 := by
    by_contra h; push Not at h
    have h0 : Z 0 ^ 2 + Z 1 ^ 2 = 0 := le_antisymm h (by positivity)
    rw [h0, Real.sqrt_zero] at hp; exact lt_irrefl 0 hp
  have hG_diff := differentiableAt_radial hp hq hF
  set p := Real.sqrt (Z 0 ^ 2 + Z 1 ^ 2)
  set q₀ := Real.sqrt (Z 2 ^ 2 + Z 3 ^ 2)
  have hFp_fd := hF.hasFDerivAt.comp p ((hasDerivAt_id p).hasFDerivAt.prodMk (hasDerivAt_const p q₀).hasFDerivAt)
  set dFp := (fderiv ℝ (fun pq : ℝ × ℝ => F pq.1 pq.2) (p, q₀)) (1, 0)
  have hFp : HasDerivAt (fun r => F r q₀) dFp p := by
    simpa [dFp, Function.comp_def] using hFp_fd.hasDerivAt
  have hp0 : HasDerivAt (fun t => Real.sqrt ((Z 0 + t) ^ 2 + Z 1 ^ 2)) (Z 0 / p) 0 := by
    have hsq : HasDerivAt (fun t => (Z 0 + t) ^ 2 + Z 1 ^ 2) (2 * Z 0) 0 := by
      have h1 : HasDerivAt (fun t => Z 0 + t) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (Z 0)
      have h2 := (h1.pow 2).add_const (Z 1 ^ 2)
      convert h2 using 1; ring
    have hrt := hsq.sqrt (by simpa using hsum_pos.ne')
    convert hrt using 1
    simp only [add_zero]; field_simp [hp.ne']; rfl
  have hp1 : HasDerivAt (fun t => Real.sqrt (Z 0 ^ 2 + (Z 1 + t) ^ 2)) (Z 1 / p) 0 := by
    have hsq : HasDerivAt (fun t => Z 0 ^ 2 + (Z 1 + t) ^ 2) (2 * Z 1) 0 := by
      have h1 : HasDerivAt (fun t => Z 1 + t) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (Z 1)
      have h2 := (h1.pow 2).const_add (Z 0 ^ 2)
      convert h2 using 1; ring
    have hrt := hsq.sqrt (by simpa using hsum_pos.ne')
    convert hrt using 1
    simp only [add_zero]; field_simp [hp.ne']; rfl
  have hcomp0 : HasDerivAt (fun t => -(Z 1) * F (Real.sqrt ((Z 0 + t) ^ 2 + Z 1 ^ 2)) q₀)
      (-(Z 1) * (dFp * (Z 0 / p))) 0 := by
    have h1 := HasDerivAt.comp (h₂ := fun r => F r q₀)
      (h := fun t => Real.sqrt ((Z 0 + t) ^ 2 + Z 1 ^ 2)) (0 : ℝ) (by simpa [p] using hFp) hp0
    simpa [Function.comp_def] using h1.const_mul (-(Z 1))
  have hcomp1 : HasDerivAt (fun t => Z 0 * F (Real.sqrt (Z 0 ^ 2 + (Z 1 + t) ^ 2)) q₀)
      (Z 0 * (dFp * (Z 1 / p))) 0 := by
    have h1 := HasDerivAt.comp (h₂ := fun r => F r q₀)
      (h := fun t => Real.sqrt (Z 0 ^ 2 + (Z 1 + t) ^ 2)) (0 : ℝ) (by simpa [p] using hFp) hp1
    simpa [Function.comp_def] using h1.const_mul (Z 0)
  have hd0 : D4 0 (fun W => -(W 1) * F (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) Z =
      -(Z 1) * (dFp * (Z 0 / p)) := by
    rw [D4_eq_deriv_line 0 ((differentiableAt_coord 1 Z).fun_neg.fun_mul hG_diff)]
    have hfun : (fun t => -((Z + t • e4 0) 1) *
        F (Real.sqrt ((Z + t • e4 0) 0 ^ 2 + (Z + t • e4 0) 1 ^ 2))
          (Real.sqrt ((Z + t • e4 0) 2 ^ 2 + (Z + t • e4 0) 3 ^ 2))) =
        fun t => -(Z 1) * F (Real.sqrt ((Z 0 + t) ^ 2 + Z 1 ^ 2)) q₀ := by
      ext t; simp [e4, q₀]
    rw [hfun]; exact hcomp0.deriv
  have hd1 : D4 1 (fun W => W 0 * F (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) Z =
      Z 0 * (dFp * (Z 1 / p)) := by
    rw [D4_eq_deriv_line 1 ((differentiableAt_coord 0 Z).fun_mul hG_diff)]
    have hfun : (fun t => (Z + t • e4 1) 0 *
        F (Real.sqrt ((Z + t • e4 1) 0 ^ 2 + (Z + t • e4 1) 1 ^ 2))
          (Real.sqrt ((Z + t • e4 1) 2 ^ 2 + (Z + t • e4 1) 3 ^ 2))) =
        fun t => Z 0 * F (Real.sqrt (Z 0 ^ 2 + (Z 1 + t) ^ 2)) q₀ := by
      ext t; simp [e4, q₀]
    rw [hfun]; exact hcomp1.deriv
  rw [hd0, hd1]; ring

/-- Analogous rotational derivative in the `(Z₂, Z₃)` plane: `-Z₃ ∂₂ F + Z₂ ∂₃ F = 0`. -/
theorem rot2_deriv_zero {F : ℝ → ℝ → ℝ} {Z : Vec4}
    (hp : 0 < Real.sqrt (Z 0 ^ 2 + Z 1 ^ 2)) (hq : 0 < Real.sqrt (Z 2 ^ 2 + Z 3 ^ 2))
    (hF : DifferentiableAt ℝ (fun pq : ℝ × ℝ => F pq.1 pq.2)
      (Real.sqrt (Z 0 ^ 2 + Z 1 ^ 2), Real.sqrt (Z 2 ^ 2 + Z 3 ^ 2))) :
    D4 2 (fun W => -(W 3) * F (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) Z +
    D4 3 (fun W => W 2 * F (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) Z = 0 := by
  have hsum_pos : 0 < Z 2 ^ 2 + Z 3 ^ 2 := by
    by_contra h; push Not at h
    have h0 : Z 2 ^ 2 + Z 3 ^ 2 = 0 := le_antisymm h (by positivity)
    rw [h0, Real.sqrt_zero] at hq; exact lt_irrefl 0 hq
  have hG_diff := differentiableAt_radial hp hq hF
  set p := Real.sqrt (Z 0 ^ 2 + Z 1 ^ 2)
  set q₀ := Real.sqrt (Z 2 ^ 2 + Z 3 ^ 2)
  have hFq_fd := hF.hasFDerivAt.comp q₀ ((hasDerivAt_const q₀ p).hasFDerivAt.prodMk (hasDerivAt_id q₀).hasFDerivAt)
  set dFq := (fderiv ℝ (fun pq : ℝ × ℝ => F pq.1 pq.2) (p, q₀)) (0, 1)
  have hFq : HasDerivAt (fun r => F p r) dFq q₀ := by
    simpa [dFq, Function.comp_def] using hFq_fd.hasDerivAt
  have hq2 : HasDerivAt (fun t => Real.sqrt ((Z 2 + t) ^ 2 + Z 3 ^ 2)) (Z 2 / q₀) 0 := by
    have hsq : HasDerivAt (fun t => (Z 2 + t) ^ 2 + Z 3 ^ 2) (2 * Z 2) 0 := by
      have h1 : HasDerivAt (fun t => Z 2 + t) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (Z 2)
      have h2 := (h1.pow 2).add_const (Z 3 ^ 2)
      convert h2 using 1; ring
    have hrt := hsq.sqrt (by simpa using hsum_pos.ne')
    convert hrt using 1
    simp only [add_zero]; field_simp [hq.ne']; rfl
  have hq3 : HasDerivAt (fun t => Real.sqrt (Z 2 ^ 2 + (Z 3 + t) ^ 2)) (Z 3 / q₀) 0 := by
    have hsq : HasDerivAt (fun t => Z 2 ^ 2 + (Z 3 + t) ^ 2) (2 * Z 3) 0 := by
      have h1 : HasDerivAt (fun t => Z 3 + t) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (Z 3)
      have h2 := (h1.pow 2).const_add (Z 2 ^ 2)
      convert h2 using 1; ring
    have hrt := hsq.sqrt (by simpa using hsum_pos.ne')
    convert hrt using 1
    simp only [add_zero]; field_simp [hq.ne']; rfl
  have hcomp2 : HasDerivAt (fun t => -(Z 3) * F p (Real.sqrt ((Z 2 + t) ^ 2 + Z 3 ^ 2)))
      (-(Z 3) * (dFq * (Z 2 / q₀))) 0 := by
    have h1 := HasDerivAt.comp (h₂ := fun r => F p r)
      (h := fun t => Real.sqrt ((Z 2 + t) ^ 2 + Z 3 ^ 2)) (0 : ℝ) (by simpa [q₀] using hFq) hq2
    simpa [Function.comp_def] using h1.const_mul (-(Z 3))
  have hcomp3 : HasDerivAt (fun t => Z 2 * F p (Real.sqrt (Z 2 ^ 2 + (Z 3 + t) ^ 2)))
      (Z 2 * (dFq * (Z 3 / q₀))) 0 := by
    have h1 := HasDerivAt.comp (h₂ := fun r => F p r)
      (h := fun t => Real.sqrt (Z 2 ^ 2 + (Z 3 + t) ^ 2)) (0 : ℝ) (by simpa [q₀] using hFq) hq3
    simpa [Function.comp_def] using h1.const_mul (Z 2)
  have hd2 : D4 2 (fun W => -(W 3) * F (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) Z =
      -(Z 3) * (dFq * (Z 2 / q₀)) := by
    rw [D4_eq_deriv_line 2 ((differentiableAt_coord 3 Z).fun_neg.fun_mul hG_diff)]
    have hfun : (fun t => -((Z + t • e4 2) 3) *
        F (Real.sqrt ((Z + t • e4 2) 0 ^ 2 + (Z + t • e4 2) 1 ^ 2))
          (Real.sqrt ((Z + t • e4 2) 2 ^ 2 + (Z + t • e4 2) 3 ^ 2))) =
        fun t => -(Z 3) * F p (Real.sqrt ((Z 2 + t) ^ 2 + Z 3 ^ 2)) := by
      ext t; simp [e4, p]
    rw [hfun]; exact hcomp2.deriv
  have hd3 : D4 3 (fun W => W 2 * F (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) Z =
      Z 2 * (dFq * (Z 3 / q₀)) := by
    rw [D4_eq_deriv_line 3 ((differentiableAt_coord 2 Z).fun_mul hG_diff)]
    have hfun : (fun t => (Z + t • e4 3) 2 *
        F (Real.sqrt ((Z + t • e4 3) 0 ^ 2 + (Z + t • e4 3) 1 ^ 2))
          (Real.sqrt ((Z + t • e4 3) 2 ^ 2 + (Z + t • e4 3) 3 ^ 2))) =
        fun t => Z 2 * F p (Real.sqrt (Z 2 ^ 2 + (Z 3 + t) ^ 2)) := by
      ext t; simp [e4, p]
    rw [hfun]; exact hcomp3.deriv
  rw [hd2, hd3]; ring

/-- **Divergence-Free Identity for `circularMixed`**:
At every off-axis point (`p > 0, q₀ > 0`) where `f₁, f₂, k` are differentiable in `(p, q₀)`,
`∑ μ, mink5 μ μ * D5 μ (h · μ ν) Z = 0` for all `ν : Fin 5`. -/
theorem circularMixed_div_zero {f₁ f₂ k : ℝ → ℝ → ℝ} {Z : Vec4}
    (hp : 0 < Real.sqrt (Z 0 ^ 2 + Z 1 ^ 2)) (hq : 0 < Real.sqrt (Z 2 ^ 2 + Z 3 ^ 2))
    (hf₁ : DifferentiableAt ℝ (fun pq : ℝ × ℝ => f₁ pq.1 pq.2)
      (Real.sqrt (Z 0 ^ 2 + Z 1 ^ 2), Real.sqrt (Z 2 ^ 2 + Z 3 ^ 2)))
    (hf₂ : DifferentiableAt ℝ (fun pq : ℝ × ℝ => f₂ pq.1 pq.2)
      (Real.sqrt (Z 0 ^ 2 + Z 1 ^ 2), Real.sqrt (Z 2 ^ 2 + Z 3 ^ 2)))
    (hk : DifferentiableAt ℝ (fun pq : ℝ × ℝ => k pq.1 pq.2)
      (Real.sqrt (Z 0 ^ 2 + Z 1 ^ 2), Real.sqrt (Z 2 ^ 2 + Z 3 ^ 2)))
    (ν : Fin 5) :
    ∑ μ : Fin 5, mink5 μ μ * D5 μ (fun W => circularMixed f₁ f₂ k W μ ν) Z = 0 := by
  have hk_diff := differentiableAt_radial hp hq hk
  have hconst_D4 : ∀ m : Fin 4, D4 m (fun _ => (0 : ℝ)) Z = 0 := fun m => D4_const (0 : ℝ) m Z
  rw [Fin.sum_univ_five]
  simp only [mink5_apply, ite_true, show (1 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 0 by decide,
    show (3 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 0 by decide, ite_false, one_mul,
    D5_zero, mul_zero, zero_add]
  have hD1 : ∀ g, D5 1 g Z = D4 0 g Z := fun _ => rfl
  have hD2 : ∀ g, D5 2 g Z = D4 1 g Z := fun _ => rfl
  have hD3 : ∀ g, D5 3 g Z = D4 2 g Z := fun _ => rfl
  have hD4 : ∀ g, D5 4 g Z = D4 3 g Z := fun _ => rfl
  rw [hD1, hD2, hD3, hD4]
  fin_cases ν <;> dsimp only
  · have h1 := rot1_deriv_zero hp hq hf₁
    have h2 := rot2_deriv_zero hp hq hf₂
    change (D4 0 (fun W => -(W 1) * f₁ (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) Z +
      D4 1 (fun W => W 0 * f₁ (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) Z) +
      D4 2 (fun W => -(W 3) * f₂ (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) Z +
      D4 3 (fun W => W 2 * f₂ (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) Z = 0
    linarith
  · change D4 0 (fun W => circularMixed f₁ f₂ k W 1 1) Z + D4 1 (fun W => circularMixed f₁ f₂ k W 2 1) Z +
      D4 2 (fun W => circularMixed f₁ f₂ k W 3 1) Z + D4 3 (fun W => circularMixed f₁ f₂ k W 4 1) Z = 0
    have h2 := rot2_deriv_zero hp hq hk
    have h01 : D4 0 (fun W => circularMixed f₁ f₂ k W 1 1) Z = 0 := hconst_D4 0
    have h02 : D4 1 (fun W => circularMixed f₁ f₂ k W 2 1) Z = 0 := hconst_D4 1
    have h3 : D4 2 (fun W => circularMixed f₁ f₂ k W 3 1) Z =
        -(Z 1) * D4 2 (fun W => -(W 3) * k (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) Z := by
      have heq : (fun W => circularMixed f₁ f₂ k W 3 1) =
          fun W => -(W 1 * (-(W 3) * k (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2)))) := by
        ext W; simp only [circularMixed]; ring
      rw [heq, D4_neg 2,
        D4_coord_mul_of_ne (by decide : (2 : Fin 4) ≠ 1) ((differentiableAt_coord 3 Z).fun_neg.fun_mul hk_diff)]
      ring
    have h4 : D4 3 (fun W => circularMixed f₁ f₂ k W 4 1) Z =
        -(Z 1) * D4 3 (fun W => W 2 * k (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) Z := by
      have heq : (fun W => circularMixed f₁ f₂ k W 4 1) =
          fun W => -(W 1 * (W 2 * k (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2)))) := by
        ext W; simp only [circularMixed]; ring
      rw [heq, D4_neg 3,
        D4_coord_mul_of_ne (by decide : (3 : Fin 4) ≠ 1) ((differentiableAt_coord 2 Z).fun_mul hk_diff)]
      ring
    rw [h01, h02, h3, h4]; linear_combination -(Z 1) * h2
  · change D4 0 (fun W => circularMixed f₁ f₂ k W 1 2) Z + D4 1 (fun W => circularMixed f₁ f₂ k W 2 2) Z +
      D4 2 (fun W => circularMixed f₁ f₂ k W 3 2) Z + D4 3 (fun W => circularMixed f₁ f₂ k W 4 2) Z = 0
    have h2 := rot2_deriv_zero hp hq hk
    have h01 : D4 0 (fun W => circularMixed f₁ f₂ k W 1 2) Z = 0 := hconst_D4 0
    have h02 : D4 1 (fun W => circularMixed f₁ f₂ k W 2 2) Z = 0 := hconst_D4 1
    have h3 : D4 2 (fun W => circularMixed f₁ f₂ k W 3 2) Z =
        Z 0 * D4 2 (fun W => -(W 3) * k (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) Z := by
      have heq : (fun W => circularMixed f₁ f₂ k W 3 2) =
          fun W => W 0 * (-(W 3) * k (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) := by
        ext W; simp only [circularMixed]; ring
      rw [heq, D4_coord_mul_of_ne (by decide : (2 : Fin 4) ≠ 0) ((differentiableAt_coord 3 Z).fun_neg.fun_mul hk_diff)]
    have h4 : D4 3 (fun W => circularMixed f₁ f₂ k W 4 2) Z =
        Z 0 * D4 3 (fun W => W 2 * k (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) Z := by
      have heq : (fun W => circularMixed f₁ f₂ k W 4 2) =
          fun W => W 0 * (W 2 * k (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) := by
        ext W; simp only [circularMixed]; ring
      rw [heq, D4_coord_mul_of_ne (by decide : (3 : Fin 4) ≠ 0) ((differentiableAt_coord 2 Z).fun_mul hk_diff)]
    rw [h01, h02, h3, h4]; linear_combination Z 0 * h2
  · change D4 0 (fun W => circularMixed f₁ f₂ k W 1 3) Z + D4 1 (fun W => circularMixed f₁ f₂ k W 2 3) Z +
      D4 2 (fun W => circularMixed f₁ f₂ k W 3 3) Z + D4 3 (fun W => circularMixed f₁ f₂ k W 4 3) Z = 0
    have h1 := rot1_deriv_zero hp hq hk
    have h03 : D4 2 (fun W => circularMixed f₁ f₂ k W 3 3) Z = 0 := hconst_D4 2
    have h04 : D4 3 (fun W => circularMixed f₁ f₂ k W 4 3) Z = 0 := hconst_D4 3
    have h1' : D4 0 (fun W => circularMixed f₁ f₂ k W 1 3) Z =
        -(Z 3) * D4 0 (fun W => -(W 1) * k (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) Z := by
      have heq : (fun W => circularMixed f₁ f₂ k W 1 3) =
          fun W => -(W 3 * (-(W 1) * k (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2)))) := by
        ext W; simp only [circularMixed]; ring
      rw [heq, D4_neg 0,
        D4_coord_mul_of_ne (by decide : (0 : Fin 4) ≠ 3) ((differentiableAt_coord 1 Z).fun_neg.fun_mul hk_diff)]
      ring
    have h2' : D4 1 (fun W => circularMixed f₁ f₂ k W 2 3) Z =
        -(Z 3) * D4 1 (fun W => W 0 * k (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) Z := by
      have heq : (fun W => circularMixed f₁ f₂ k W 2 3) =
          fun W => -(W 3 * (W 0 * k (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2)))) := by
        ext W; simp only [circularMixed]; ring
      rw [heq, D4_neg 1,
        D4_coord_mul_of_ne (by decide : (1 : Fin 4) ≠ 3) ((differentiableAt_coord 0 Z).fun_mul hk_diff)]
      ring
    rw [h03, h04, h1', h2']; linear_combination -(Z 3) * h1
  · change D4 0 (fun W => circularMixed f₁ f₂ k W 1 4) Z + D4 1 (fun W => circularMixed f₁ f₂ k W 2 4) Z +
      D4 2 (fun W => circularMixed f₁ f₂ k W 3 4) Z + D4 3 (fun W => circularMixed f₁ f₂ k W 4 4) Z = 0
    have h1 := rot1_deriv_zero hp hq hk
    have h03 : D4 2 (fun W => circularMixed f₁ f₂ k W 3 4) Z = 0 := hconst_D4 2
    have h04 : D4 3 (fun W => circularMixed f₁ f₂ k W 4 4) Z = 0 := hconst_D4 3
    have h1' : D4 0 (fun W => circularMixed f₁ f₂ k W 1 4) Z =
        Z 2 * D4 0 (fun W => -(W 1) * k (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) Z := by
      have heq : (fun W => circularMixed f₁ f₂ k W 1 4) =
          fun W => W 2 * (-(W 1) * k (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) := by
        ext W; simp only [circularMixed]; ring
      rw [heq, D4_coord_mul_of_ne (by decide : (0 : Fin 4) ≠ 2) ((differentiableAt_coord 1 Z).fun_neg.fun_mul hk_diff)]
    have h2' : D4 1 (fun W => circularMixed f₁ f₂ k W 2 4) Z =
        Z 2 * D4 1 (fun W => W 0 * k (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) Z := by
      have heq : (fun W => circularMixed f₁ f₂ k W 2 4) =
          fun W => W 2 * (W 0 * k (Real.sqrt (W 0 ^ 2 + W 1 ^ 2)) (Real.sqrt (W 2 ^ 2 + W 3 ^ 2))) := by
        ext W; simp only [circularMixed]; ring
      rw [heq, D4_coord_mul_of_ne (by decide : (1 : Fin 4) ≠ 2) ((differentiableAt_coord 0 Z).fun_mul hk_diff)]
    rw [h03, h04, h1', h2']; linear_combination Z 2 * h1

/-- Linearized 5D stationary Ricci operator at Minkowski `mink5`:
`D Ric_η(h)_{ij} = (1/2) ∑_a η^{aa} (∂_a ∂_i h_{ja} + ∂_a ∂_j h_{ia} - ∂_a² h_{ij} - ∂_i ∂_j h_{aa})`. -/
def linRicci5 (h : Vec4 → Mat5) (Z : Vec4) (i j : Fin 5) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Fin 5, mink5 a a *
    (D5 a (fun W => D5 i (fun X => h X j a) W) Z +
     D5 a (fun W => D5 j (fun X => h X i a) W) Z -
     D5 a (fun W => D5 a (fun X => h X i j) W) Z -
     D5 i (fun W => D5 j (fun X => h X a a) W) Z)

private theorem D5_const_mul_uncond (μ : Fin 5) (c : ℝ) (f : Vec4 → ℝ) (Z : Vec4) :
    D5 μ (fun W => c * f W) Z = c * D5 μ f Z := by
  refine Fin.cases (by simp [D5_zero]) (fun m => ?_) μ
  rw [D5_succ, D5_succ, D4_const_mul_uncond]

private theorem D5_finset_sum {ι : Type*} (s : Finset ι) (μ : Fin 5) (F : ι → Vec4 → ℝ) {Z : Vec4}
    (hF : ∀ a ∈ s, DifferentiableAt ℝ (F a) Z) :
    D5 μ (fun W => ∑ a ∈ s, F a W) Z = ∑ a ∈ s, D5 μ (F a) Z := by
  refine Fin.cases (by simp [D5_zero]) (fun m => ?_) μ
  rw [D5_succ]
  simp_rw [D5_succ]
  exact D4_finset_sum s F m hF

/-- **Linearized Ricci Identity (`D Ric_η(h) = -(1/2) Δ₄ h`)**:
For any stationary symmetric perturbation `h` that is trace-free, divergence-free,
has commuting mixed second partial derivatives at `Z`, and is differentiable at all relevant orders,
`linRicci5 h Z i j = -(1/2) * lap4 (h · i j) Z`. -/
theorem linRicci5_eq_neg_half_lap4 {h : Vec4 → Mat5} {Z : Vec4}
    (hsymm : ∀ W a b, h W a b = h W b a)
    (htr : ∀ W, ∑ a : Fin 5, mink5 a a * h W a a = 0)
    (hdiv : ∀ W ν, ∑ a : Fin 5, mink5 a a * D5 a (fun X => h X a ν) W = 0)
    (hcomm : ∀ a b i j : Fin 5,
      D5 a (fun W => D5 b (fun X => h X i j) W) Z = D5 b (fun W => D5 a (fun X => h X i j) W) Z)
    (hdiff_h : ∀ W a, DifferentiableAt ℝ (fun X => h X a a) W)
    (hdiff_div : ∀ ν a, DifferentiableAt ℝ (fun W => D5 a (fun X => h X a ν) W) Z)
    (hdiff_tr2 : ∀ j a, DifferentiableAt ℝ (fun W => D5 j (fun X => h X a a) W) Z)
    (i j : Fin 5) :
    linRicci5 h Z i j = -(1 / 2 : ℝ) * lap4 (fun W => h W i j) Z := by
  have hD5_zero_fn : ∀ (μ : Fin 5) (W : Vec4), D5 μ (fun _ => (0 : ℝ)) W = 0 := fun μ W => by
    refine Fin.cases (by simp [D5_zero]) (fun m => ?_) μ
    rw [D5_succ]; exact D4_const (0 : ℝ) m W
  have h1 : ∑ a : Fin 5, mink5 a a * D5 a (fun W => D5 i (fun X => h X j a) W) Z = 0 := by
    have hswap : ∑ a : Fin 5, mink5 a a * D5 a (fun W => D5 i (fun X => h X j a) W) Z =
        ∑ a : Fin 5, D5 i (fun W => mink5 a a * D5 a (fun X => h X a j) W) Z := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hja : (fun X => h X j a) = fun X => h X a j := funext fun X => hsymm X j a
      rw [hja, hcomm a i a j, D5_const_mul_uncond]
    rw [hswap, ← D5_finset_sum Finset.univ i (fun a W => mink5 a a * D5 a (fun X => h X a j) W)
      (fun a _ => (hdiff_div j a).const_mul (mink5 a a))]
    have hfun : (fun W => ∑ a : Fin 5, mink5 a a * D5 a (fun X => h X a j) W) = fun _ => 0 :=
      funext fun W => hdiv W j
    rw [hfun, hD5_zero_fn]
  have h2 : ∑ a : Fin 5, mink5 a a * D5 a (fun W => D5 j (fun X => h X i a) W) Z = 0 := by
    have hswap : ∑ a : Fin 5, mink5 a a * D5 a (fun W => D5 j (fun X => h X i a) W) Z =
        ∑ a : Fin 5, D5 j (fun W => mink5 a a * D5 a (fun X => h X a i) W) Z := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hia : (fun X => h X i a) = fun X => h X a i := funext fun X => hsymm X i a
      rw [hia, hcomm a j a i, D5_const_mul_uncond]
    rw [hswap, ← D5_finset_sum Finset.univ j (fun a W => mink5 a a * D5 a (fun X => h X a i) W)
      (fun a _ => (hdiff_div i a).const_mul (mink5 a a))]
    have hfun : (fun W => ∑ a : Fin 5, mink5 a a * D5 a (fun X => h X a i) W) = fun _ => 0 :=
      funext fun W => hdiv W i
    rw [hfun, hD5_zero_fn]
  have h4 : ∑ a : Fin 5, mink5 a a * D5 i (fun W => D5 j (fun X => h X a a) W) Z = 0 := by
    have hswap : ∑ a : Fin 5, mink5 a a * D5 i (fun W => D5 j (fun X => h X a a) W) Z =
        ∑ a : Fin 5, D5 i (fun W => mink5 a a * D5 j (fun X => h X a a) W) Z := by
      refine Finset.sum_congr rfl fun a _ => by rw [D5_const_mul_uncond]
    rw [hswap, ← D5_finset_sum Finset.univ i (fun a W => mink5 a a * D5 j (fun X => h X a a) W)
      (fun a _ => (hdiff_tr2 j a).const_mul (mink5 a a))]
    have hinner : (fun W => ∑ a : Fin 5, mink5 a a * D5 j (fun X => h X a a) W) = fun _ => 0 := by
      ext W
      have hc : ∑ a : Fin 5, mink5 a a * D5 j (fun X => h X a a) W =
          ∑ a : Fin 5, D5 j (fun X => mink5 a a * h X a a) W :=
        Finset.sum_congr rfl fun a _ => (D5_const_mul_uncond j (mink5 a a) (fun X => h X a a) W).symm
      rw [hc, ← D5_finset_sum Finset.univ j (fun a X => mink5 a a * h X a a)
        (fun a _ => (hdiff_h W a).const_mul (mink5 a a))]
      have htr' : (fun X => ∑ a : Fin 5, mink5 a a * h X a a) = fun _ => 0 := funext htr
      rw [htr', hD5_zero_fn]
    rw [hinner, hD5_zero_fn]
  have h3 : ∑ a : Fin 5, mink5 a a * D5 a (fun W => D5 a (fun X => h X i j) W) Z =
      lap4 (fun W => h W i j) Z := by
    rw [Fin.sum_univ_five, lap4, Fin.sum_univ_four]
    simp only [mink5_apply, ite_true, show (1 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 0 by decide,
      show (3 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 0 by decide, ite_false, one_mul,
      D5_zero, mul_zero, zero_add]
    rfl
  unfold linRicci5
  have hsplit : ∑ a : Fin 5, mink5 a a *
      (D5 a (fun W => D5 i (fun X => h X j a) W) Z +
       D5 a (fun W => D5 j (fun X => h X i a) W) Z -
       D5 a (fun W => D5 a (fun X => h X i j) W) Z -
       D5 i (fun W => D5 j (fun X => h X a a) W) Z) =
      (∑ a : Fin 5, mink5 a a * D5 a (fun W => D5 i (fun X => h X j a) W) Z) +
      (∑ a : Fin 5, mink5 a a * D5 a (fun W => D5 j (fun X => h X i a) W) Z) -
      (∑ a : Fin 5, mink5 a a * D5 a (fun W => D5 a (fun X => h X i j) W) Z) -
      (∑ a : Fin 5, mink5 a a * D5 i (fun W => D5 j (fun X => h X a a) W) Z) := by
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsplit, h1, h2, h3, h4]; ring

/-! ## Finite-step 4D Vacuum Bootstrap (§10.2) via `odd_laplacian_decayInf` -/

/-- One-step elliptic bootstrap for a single odd component `u`: if `u` is odd in `m`,
has initial decay `DecayInf u R₀ α` (`α > 0`), and `lap4 u` has `DecayInf R₀ (2 + γ)` (`γ > 0`),
then `u` has `DecayInf u (R₀ + 1) b` for every `0 < b < min γ 3`. -/
theorem odd_bootstrap_step {u : Vec4 → ℝ} {m : Fin 4} {R₀ α γ b : ℝ}
    (hR₀ : 1 ≤ R₀) (hα : 0 < α) (hb0 : 0 < b) (hbγ : b < γ) (hb3 : b < 3)
    (hu : DecayInf u R₀ α)
    (hodd : ∀ Z : Vec4, R₀ < rad4 Z → u (reflect4 m Z) = -u Z)
    (hlap : DecayInf (lap4 u) R₀ (2 + γ)) :
    DecayInf u (R₀ + 1) b :=
  odd_laplacian_decayInf (by linarith) (by linarith) hα hb0 hbγ hb3 hu hodd hlap

/-- **Finite-Step Vacuum Improvement Bootstrap (§10.2, Eq. 10.3)**:
Suppose a `5×5` symmetric perturbation `h : Vec4 → Mat5` has initial decay
`DecayInf (h · i j) R₀ α` (`R₀ ≥ 1, α > 0`), every entry `h · i j` is odd in some coordinate
`m_{ij} : Fin 4`, and `h` obeys the nonlinear vacuum improvement step: whenever all entries of `h`
have `DecayInf R β` (`β > 0`), there exists `R' ≥ R` such that all entries of `lap4 (h · i j)`
have `DecayInf R' (2 + α + β)`.
Then for **every** target exponent `b < 3` (in particular `b = 5/2 = 2 + 1/2`), there exists
`R_fin ≥ R₀` such that **every entry `h · i j` has `DecayInf (h · i j) R_fin b`!** -/
theorem vacuum_mixed_bootstrap {h : Vec4 → Mat5} {R₀ α b : ℝ}
    (hR₀ : 1 ≤ R₀) (hα : 0 < α) (hb0 : 0 < b) (hb3 : b < 3)
    (hodd : ∀ i j : Fin 5, ∃ m : Fin 4, ∀ Z : Vec4, h (reflect4 m Z) i j = -h Z i j)
    (hinit : ∀ i j : Fin 5, DecayInf (fun Z => h Z i j) R₀ α)
    (hstep : ∀ (R β : ℝ), R₀ ≤ R → 0 < β →
      (∀ i j : Fin 5, DecayInf (fun Z => h Z i j) R β) →
      ∃ R' ≥ R, ∀ i j : Fin 5, DecayInf (lap4 (fun Z => h Z i j)) R' (2 + α + β)) :
    ∃ R_fin ≥ R₀, ∀ i j : Fin 5, DecayInf (fun Z => h Z i j) R_fin b := by
  let δ : ℝ := α / 2
  have hδ : 0 < δ := half_pos hα
  have hiter : ∀ n : ℕ, ∃ R_n ≥ R₀, ∀ i j : Fin 5,
      DecayInf (fun Z => h Z i j) R_n (min (α + (n : ℝ) * δ) b) := by
    intro n
    induction n with
    | zero =>
      refine ⟨R₀, le_rfl, fun i j => ?_⟩
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact (hinit i j).mono_exp hR₀ (min_le_left α b)
    | succ k ih =>
      obtain ⟨R_k, hRk_ge, hdk⟩ := ih
      let β_k : ℝ := min (α + (k : ℝ) * δ) b
      have hβk_pos : 0 < β_k := lt_min (by positivity) hb0
      have hRk_ge1 : 1 ≤ R_k := hR₀.trans hRk_ge
      obtain ⟨R', hR'_ge, hlap⟩ := hstep R_k β_k hRk_ge hβk_pos hdk
      have hR'_ge1 : 1 ≤ R' := hRk_ge1.trans hR'_ge
      let β_next : ℝ := min (α + ((k + 1 : ℕ) : ℝ) * δ) b
      have hβnext_pos : 0 < β_next := lt_min (by positivity) hb0
      have hβnext_lt3 : β_next < 3 := lt_of_le_of_lt (min_le_right _ _) hb3
      have hβnext_lt_step : β_next < α + β_k := by
        rcases le_total (α + (k : ℝ) * δ) b with hle | hge
        · have hβk_eq : β_k = α + (k : ℝ) * δ := min_eq_left hle
          have h1 : β_next ≤ α + ((k + 1 : ℕ) : ℝ) * δ := min_le_left _ _
          rw [hβk_eq]; push_cast at h1; dsimp only [δ] at *; linarith
        · have hβk_eq : β_k = b := min_eq_right hge
          have h1 : β_next ≤ b := min_le_right _ _
          rw [hβk_eq]; linarith
      refine ⟨R' + 1, by linarith, fun i j => ?_⟩
      obtain ⟨m, hm⟩ := hodd i j
      have hlap' : DecayInf (lap4 (fun Z => h Z i j)) R' (2 + (α + β_k)) := by
        simpa [add_assoc] using hlap i j
      exact odd_bootstrap_step hR'_ge1 hβk_pos hβnext_pos hβnext_lt_step hβnext_lt3
        ((hdk i j).mono_R hR'_ge) (fun Z _ => hm Z) hlap'
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - α) / δ)
  obtain ⟨R_N, hRN_ge, hdN⟩ := hiter N
  have hmin : min (α + (N : ℝ) * δ) b = b := by
    apply min_eq_right
    have := (div_lt_iff₀ hδ).mp hN
    linarith
  rw [hmin] at hdN
  exact ⟨R_N, hRN_ge, hdN⟩

/-- Concrete corollary at `b = 5 / 2` (`ε = 1 / 2 > 0`, matching `(10.3)` `h = O_∞(l^{-2-ε})`). -/
theorem vacuum_mixed_decay_five_halves {h : Vec4 → Mat5} {R₀ α : ℝ}
    (hR₀ : 1 ≤ R₀) (hα : 0 < α)
    (hodd : ∀ i j : Fin 5, ∃ m : Fin 4, ∀ Z : Vec4, h (reflect4 m Z) i j = -h Z i j)
    (hinit : ∀ i j : Fin 5, DecayInf (fun Z => h Z i j) R₀ α)
    (hstep : ∀ (R β : ℝ), R₀ ≤ R → 0 < β →
      (∀ i j : Fin 5, DecayInf (fun Z => h Z i j) R β) →
      ∃ R' ≥ R, ∀ i j : Fin 5, DecayInf (lap4 (fun Z => h Z i j)) R' (2 + α + β)) :
    ∃ R_fin ≥ R₀, ∀ i j : Fin 5, DecayInf (fun Z => h Z i j) R_fin (5 / 2) :=
  vacuum_mixed_bootstrap hR₀ hα (by norm_num) (by norm_num) hodd hinit hstep

/-! ## Polar Extraction Identities (`S_01, S_02, S_12` and Hadamard Axis Divisibility) -/

/-- **Exact Polar Norm Identities for `circularMixed`**:
The off-diagonal Gram entries in the Killing basis `(∂_t, ∂_{φ₁}, ∂_{φ₂})` are
`G₀₁ = p² f₁(p, q₀)`, `G₀₂ = q₀² f₂(p, q₀)`, and `G₁₂ = p² q₀² k(p, q₀)`.
Their normalized symmetric-factor ratios `G₀₁ / p = p f₁`, `G₀₂ / q₀ = q₀ f₂`,
and `G₁₂ / (p q₀) = p q₀ k` satisfy exact Pythagorean identities in terms of the Cartesian
components of `h = circularMixed f₁ f₂ k`, hence immediately inherit `O(l^{-2-ε})` decay
with NO division by `p` or `q₀`! -/
theorem circularMixed_polar_bounds {f₁ f₂ k : ℝ → ℝ → ℝ} {Z : Vec4} {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ i j : Fin 5, |circularMixed f₁ f₂ k Z i j| ≤ B) :
    let p := Real.sqrt (Z 0 ^ 2 + Z 1 ^ 2)
    let q₀ := Real.sqrt (Z 2 ^ 2 + Z 3 ^ 2)
    |p * f₁ p q₀| ≤ 2 * B ∧
    |q₀ * f₂ p q₀| ≤ 2 * B ∧
    |p * q₀ * k p q₀| ≤ 2 * B := by
  dsimp only
  set p := Real.sqrt (Z 0 ^ 2 + Z 1 ^ 2)
  set q₀ := Real.sqrt (Z 2 ^ 2 + Z 3 ^ 2)
  have hp_sq : p ^ 2 = Z 0 ^ 2 + Z 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hq_sq : q₀ ^ 2 = Z 2 ^ 2 + Z 3 ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · have hsq : (p * f₁ p q₀) ^ 2 =
        (circularMixed f₁ f₂ k Z 0 1) ^ 2 + (circularMixed f₁ f₂ k Z 0 2) ^ 2 := by
      simp only [circularMixed, p, q₀]
      linear_combination (f₁ p q₀) ^ 2 * hp_sq
    have hle : (p * f₁ p q₀) ^ 2 ≤ (2 * B) ^ 2 := by
      rw [hsq]
      have h1 : (circularMixed f₁ f₂ k Z 0 1) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd 0 1) 2
      have h2 : (circularMixed f₁ f₂ k Z 0 2) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd 0 2) 2
      nlinarith
    exact abs_le_of_sq_le_sq hle (by linarith)
  · have hsq : (q₀ * f₂ p q₀) ^ 2 =
        (circularMixed f₁ f₂ k Z 0 3) ^ 2 + (circularMixed f₁ f₂ k Z 0 4) ^ 2 := by
      simp only [circularMixed, p, q₀]
      linear_combination (f₂ p q₀) ^ 2 * hq_sq
    have hle : (q₀ * f₂ p q₀) ^ 2 ≤ (2 * B) ^ 2 := by
      rw [hsq]
      have h1 : (circularMixed f₁ f₂ k Z 0 3) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd 0 3) 2
      have h2 : (circularMixed f₁ f₂ k Z 0 4) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd 0 4) 2
      nlinarith
    exact abs_le_of_sq_le_sq hle (by linarith)
  · have hsq : (p * q₀ * k p q₀) ^ 2 =
        (circularMixed f₁ f₂ k Z 1 3) ^ 2 + (circularMixed f₁ f₂ k Z 1 4) ^ 2 +
        (circularMixed f₁ f₂ k Z 2 3) ^ 2 + (circularMixed f₁ f₂ k Z 2 4) ^ 2 := by
      simp only [circularMixed, p, q₀]
      have hpq : p ^ 2 * q₀ ^ 2 = (Z 0 ^ 2 + Z 1 ^ 2) * (Z 2 ^ 2 + Z 3 ^ 2) := by rw [hp_sq, hq_sq]
      linear_combination (k p q₀) ^ 2 * hpq
    have hle : (p * q₀ * k p q₀) ^ 2 ≤ (2 * B) ^ 2 := by
      rw [hsq]
      have h1 : (circularMixed f₁ f₂ k Z 1 3) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd 1 3) 2
      have h2 : (circularMixed f₁ f₂ k Z 1 4) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd 1 4) 2
      have h3 : (circularMixed f₁ f₂ k Z 2 3) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd 2 3) 2
      have h4 : (circularMixed f₁ f₂ k Z 2 4) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd 2 4) 2
      nlinarith
    exact abs_le_of_sq_le_sq hle (by linarith)

/-- **Hadamard Axis Divisibility for `f₁`, `f₂`, `k`**:
Using `odd_coord_bound` from `Decay.lean` on the odd Cartesian components `h 0 2 = Z₀ f₁`,
`h 0 4 = Z₂ f₂`, and `h 2 4 = Z₀ Z₂ k`, smooth decay `h = O_∞(l^{-β})` yields
`|f₁(p, q₀)| ≤ C₁ l^{-β-1}`, `|f₂(p, q₀)| ≤ C₁ l^{-β-1}`, and `|k(p, q₀)| ≤ C₂ l^{-β-2}`
uniformly up to both axes `p = 0` and `q₀ = 0`! -/
private theorem hasDerivAt_id_mul_zero {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun t : ℝ => t * g t) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h1 : Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 (g 0)) := hg.tendsto.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
  simp only [smul_eq_mul, zero_mul, sub_zero, zero_add]
  field_simp [ht]

theorem circularMixed_axis_divisibility {f₁ f₂ k : ℝ → ℝ → ℝ} {R₀ β C₁ C₂ : ℝ}
    (hsm02 : ContDiffOn ℝ 1 (fun W => circularMixed f₁ f₂ k W 0 2) (ext4 R₀))
    (hsm04 : ContDiffOn ℝ 1 (fun W => circularMixed f₁ f₂ k W 0 4) (ext4 R₀))
    (hsm24 : ContDiffOn ℝ 2 (fun W => circularMixed f₁ f₂ k W 2 4) (ext4 R₀))
    (hd1_02 : ∀ Z ∈ ext4 R₀, |D4 0 (fun W => circularMixed f₁ f₂ k W 0 2) Z| ≤ C₁ * (rad4 Z) ^ (-β - 1))
    (hd1_04 : ∀ Z ∈ ext4 R₀, |D4 2 (fun W => circularMixed f₁ f₂ k W 0 4) Z| ≤ C₁ * (rad4 Z) ^ (-β - 1))
    (hd2_24 : ∀ Z ∈ ext4 R₀,
      |D4 2 (fun W => D4 0 (fun X => circularMixed f₁ f₂ k X 2 4) W) Z| ≤ C₂ * (rad4 Z) ^ (-β - 2))
    {p q₀ : ℝ} (hp : 0 < p) (hq : 0 < q₀) (hl : R₀ < Real.sqrt (p ^ 2 + q₀ ^ 2))
    (hf₁_cont : ContinuousAt (fun r => f₁ r q₀) p)
    (hf₂_cont : ContinuousAt (fun s => f₂ p s) q₀)
    (hk_cont₁ : ∀ s > 0, ContinuousAt (fun r => k r s) p)
    (hk_cont₂ : ContinuousAt (fun s => k p s) q₀) :
    |f₁ p q₀| ≤ C₁ * (Real.sqrt (p ^ 2 + q₀ ^ 2)) ^ (-β - 1) ∧
    |f₂ p q₀| ≤ C₁ * (Real.sqrt (p ^ 2 + q₀ ^ 2)) ^ (-β - 1) ∧
    |k p q₀| ≤ C₂ * (Real.sqrt (p ^ 2 + q₀ ^ 2)) ^ (-β - 2) := by
  let Z'' : Vec4 := ![0, p, 0, q₀]
  have hradZ'' : rad4 Z'' = Real.sqrt (p ^ 2 + q₀ ^ 2) := by
    simp only [rad4, Z'', Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring_nf
  have hZ''_mem : Z'' ∈ ext4 R₀ := by show R₀ < rad4 Z''; rw [hradZ'']; exact hl
  have hsqrt_p_cont : ContinuousAt (fun t : ℝ => Real.sqrt (t ^ 2 + p ^ 2)) 0 :=
    ((continuous_pow 2).add continuous_const).sqrt.continuousAt
  have hsqrt_q_cont : ContinuousAt (fun s : ℝ => Real.sqrt (s ^ 2 + q₀ ^ 2)) 0 :=
    ((continuous_pow 2).add continuous_const).sqrt.continuousAt
  have hsqrt_p0 : Real.sqrt ((0 : ℝ) ^ 2 + p ^ 2) = p := by simp [Real.sqrt_sq hp.le]
  have hsqrt_q0 : Real.sqrt ((0 : ℝ) ^ 2 + q₀ ^ 2) = q₀ := by simp [Real.sqrt_sq hq.le]
  have hD0_02 : D4 0 (fun W => circularMixed f₁ f₂ k W 0 2) Z'' = f₁ p q₀ := by
    have hdiff : DifferentiableAt ℝ (fun W => circularMixed f₁ f₂ k W 0 2) Z'' :=
      (hsm02.differentiableOn (by norm_num)).differentiableAt ((isOpen_ext4 R₀).mem_nhds hZ''_mem)
    have hfun : (fun t : ℝ => circularMixed f₁ f₂ k (Z'' + t • e4 0) 0 2) =
        fun t => t * f₁ (Real.sqrt (t ^ 2 + p ^ 2)) q₀ := by
      ext t
      simp only [circularMixed, Z'', e4, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      simp [Real.sqrt_sq hq.le]
    have hgc : ContinuousAt (fun t : ℝ => f₁ (Real.sqrt (t ^ 2 + p ^ 2)) q₀) 0 := by
      have h1 : ContinuousAt (fun r => f₁ r q₀) (Real.sqrt ((0 : ℝ) ^ 2 + p ^ 2)) := by
        rw [hsqrt_p0]; exact hf₁_cont
      exact ContinuousAt.comp (f := fun t : ℝ => Real.sqrt (t ^ 2 + p ^ 2))
        (g := fun r => f₁ r q₀) h1 hsqrt_p_cont
    have hd := hasDerivAt_id_mul_zero hgc
    rw [hsqrt_p0] at hd
    rw [D4_eq_deriv_line 0 hdiff, hfun]
    exact hd.deriv
  have hD2_04 : D4 2 (fun W => circularMixed f₁ f₂ k W 0 4) Z'' = f₂ p q₀ := by
    have hdiff : DifferentiableAt ℝ (fun W => circularMixed f₁ f₂ k W 0 4) Z'' :=
      (hsm04.differentiableOn (by norm_num)).differentiableAt ((isOpen_ext4 R₀).mem_nhds hZ''_mem)
    have hfun : (fun s : ℝ => circularMixed f₁ f₂ k (Z'' + s • e4 2) 0 4) =
        fun s => s * f₂ p (Real.sqrt (s ^ 2 + q₀ ^ 2)) := by
      ext s
      simp only [circularMixed, Z'', e4, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      simp [Real.sqrt_sq hp.le]
    have hgc : ContinuousAt (fun s : ℝ => f₂ p (Real.sqrt (s ^ 2 + q₀ ^ 2))) 0 := by
      have h1 : ContinuousAt (fun r => f₂ p r) (Real.sqrt ((0 : ℝ) ^ 2 + q₀ ^ 2)) := by
        rw [hsqrt_q0]; exact hf₂_cont
      exact ContinuousAt.comp (f := fun s : ℝ => Real.sqrt (s ^ 2 + q₀ ^ 2))
        (g := fun r => f₂ p r) h1 hsqrt_q_cont
    have hd := hasDerivAt_id_mul_zero hgc
    rw [hsqrt_q0] at hd
    rw [D4_eq_deriv_line 2 hdiff, hfun]
    exact hd.deriv
  have hD20_24 : D4 2 (fun W => D4 0 (fun X => circularMixed f₁ f₂ k X 2 4) W) Z'' = k p q₀ := by
    have hsm_d0 : ContDiffOn ℝ 1 (D4 0 (fun X => circularMixed f₁ f₂ k X 2 4)) (ext4 R₀) :=
      contDiffOn_D4_one (isOpen_ext4 R₀) hsm24 0
    have hdiff2 : DifferentiableAt ℝ (D4 0 (fun X => circularMixed f₁ f₂ k X 2 4)) Z'' :=
      (hsm_d0.differentiableOn (by norm_num)).differentiableAt ((isOpen_ext4 R₀).mem_nhds hZ''_mem)
    have hinner : ∀ s : ℝ,
        D4 0 (fun X => circularMixed f₁ f₂ k X 2 4) (Z'' + s • e4 2) =
          s * k p (Real.sqrt (s ^ 2 + q₀ ^ 2)) := by
      intro s
      have hmem_s : Z'' + s • e4 2 ∈ ext4 R₀ := by
        show R₀ < rad4 (Z'' + s • e4 2)
        have hrad_s : rad4 (Z'' + s • e4 2) = Real.sqrt (p ^ 2 + s ^ 2 + q₀ ^ 2) := by
          simp only [rad4, Z'', e4, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          congr 1; simp
        rw [hrad_s]
        exact lt_of_lt_of_le hl (Real.sqrt_le_sqrt (by nlinarith))
      have hdiff_s : DifferentiableAt ℝ (fun X => circularMixed f₁ f₂ k X 2 4) (Z'' + s • e4 2) :=
        (hsm24.differentiableOn (by norm_num)).differentiableAt ((isOpen_ext4 R₀).mem_nhds hmem_s)
      have hsq_pos : 0 < Real.sqrt (s ^ 2 + q₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hfun : (fun t : ℝ => circularMixed f₁ f₂ k ((Z'' + s • e4 2) + t • e4 0) 2 4) =
          fun t => t * (s * k (Real.sqrt (t ^ 2 + p ^ 2)) (Real.sqrt (s ^ 2 + q₀ ^ 2))) := by
        ext t
        simp only [circularMixed, Z'', e4, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        simp only [zero_add, mul_zero, add_zero, mul_one,
          show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 0 by decide,
          show (1 : Fin 4) ≠ 2 by decide, show (2 : Fin 4) ≠ 0 by decide,
          show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 2 by decide, ite_false, ite_true]
        ring
      have hgc : ContinuousAt (fun t : ℝ => s * k (Real.sqrt (t ^ 2 + p ^ 2)) (Real.sqrt (s ^ 2 + q₀ ^ 2))) 0 := by
        have h1 : ContinuousAt (fun r => k r (Real.sqrt (s ^ 2 + q₀ ^ 2))) (Real.sqrt ((0 : ℝ) ^ 2 + p ^ 2)) := by
          rw [hsqrt_p0]; exact hk_cont₁ _ hsq_pos
        exact continuousAt_const.mul (ContinuousAt.comp
          (f := fun t : ℝ => Real.sqrt (t ^ 2 + p ^ 2))
          (g := fun r => k r (Real.sqrt (s ^ 2 + q₀ ^ 2))) h1 hsqrt_p_cont)
      have hd := hasDerivAt_id_mul_zero hgc
      rw [hsqrt_p0] at hd
      rw [D4_eq_deriv_line 0 hdiff_s, hfun]
      exact hd.deriv
    have hfun2 : (fun s : ℝ => D4 0 (fun X => circularMixed f₁ f₂ k X 2 4) (Z'' + s • e4 2)) =
        fun s => s * k p (Real.sqrt (s ^ 2 + q₀ ^ 2)) := funext hinner
    have hgc2 : ContinuousAt (fun s : ℝ => k p (Real.sqrt (s ^ 2 + q₀ ^ 2))) 0 := by
      have h1 : ContinuousAt (fun r => k p r) (Real.sqrt ((0 : ℝ) ^ 2 + q₀ ^ 2)) := by
        rw [hsqrt_q0]; exact hk_cont₂
      exact ContinuousAt.comp (f := fun s : ℝ => Real.sqrt (s ^ 2 + q₀ ^ 2))
        (g := fun r => k p r) h1 hsqrt_q_cont
    have hd2 := hasDerivAt_id_mul_zero hgc2
    rw [hsqrt_q0] at hd2
    rw [D4_eq_deriv_line 2 hdiff2, hfun2]
    exact hd2.deriv
  refine ⟨?_, ?_, ?_⟩
  · have h := hd1_02 Z'' hZ''_mem; rwa [hD0_02, hradZ''] at h
  · have h := hd1_04 Z'' hZ''_mem; rwa [hD2_04, hradZ''] at h
  · have h := hd2_24 Z'' hZ''_mem; rwa [hD20_24, hradZ''] at h


/-! ## Unconditional Nonlinear Vacuum Ricci Bootstrap (`ricci5 g = 0` ⇒ `h = O_∞(l^{-b})`, `∀ b < 3`) -/

namespace DecayInf

theorem congr_open {f g : Vec4 → ℝ} {R₀ α : ℝ} (hfg : ∀ Z ∈ ext4 R₀, f Z = g Z)
    (hf : DecayInf f R₀ α) : DecayInf g R₀ α := by
  have hopen := isOpen_ext4 R₀
  refine ⟨hf.1.congr (fun Z hZ => (hfg Z hZ).symm), fun L => ?_⟩
  obtain ⟨C, hC, hL⟩ := hf.2 L
  refine ⟨C, hC, fun Z hZ => ?_⟩
  rw [← partialIter_congr_open hopen hfg L Z hZ]
  exact hL Z hZ

theorem D5_decay {f : Vec4 → ℝ} {R₀ α : ℝ} (μ : Fin 5) (hf : DecayInf f R₀ α) :
    DecayInf (D5 μ f) R₀ (α + 1) := by
  refine Fin.cases ?_ (fun k => ?_) μ
  · have h0 : D5 0 f = fun _ => 0 := funext fun Z => D5_zero f Z
    rw [h0]; exact DecayInf.zero R₀ (α + 1)
  · have hk : D5 k.succ f = D4 k f := funext fun Z => D5_succ k f Z
    rw [hk]; exact hf.partialDeriv k

end DecayInf

private def listReflSign (b : Bool × Bool × Bool) : List (Fin 4) → ℝ
  | [] => 1
  | m :: ms => reflSign b m.succ * listReflSign b ms

private theorem abs_listReflSign (b : Bool × Bool × Bool) (L : List (Fin 4)) :
    |listReflSign b L| = 1 := by
  induction L with
  | nil => simp [listReflSign]
  | cons m ms ih =>
    simp only [listReflSign, abs_mul, ih, mul_one]
    have hsq := reflSign_sq b m.succ
    have : |reflSign b m.succ| ^ 2 = 1 := by rw [sq_abs, sq, hsq]
    nlinarith [abs_nonneg (reflSign b m.succ)]

private theorem partialIter_comp_reflVec (b : Bool × Bool × Bool) (L : List (Fin 4))
    (f : Vec4 → ℝ) (Z : Vec4) :
    partialIter L (fun W => f (reflVec b W)) Z =
      listReflSign b L * partialIter L f (reflVec b Z) := by
  induction L generalizing Z with
  | nil => simp [partialIter, listReflSign]
  | cons m ms ih =>
    simp only [partialIter, listReflSign]
    have hfun : partialIter ms (fun W => f (reflVec b W)) =
        fun W => listReflSign b ms * partialIter ms f (reflVec b W) := funext fun W => ih W
    rw [hfun, D4_const_mul_uncond]
    have hstep : D4 m (fun W => partialIter ms f (reflVec b W)) Z =
        reflSign b m.succ * D4 m (partialIter ms f) (reflVec b Z) := by
      simpa [D5_succ] using D5_comp_reflVec b m.succ (partialIter ms f) Z
    rw [hstep]; ring

theorem DecayInf.comp_reflVec {f : Vec4 → ℝ} {R₀ α : ℝ} (b : Bool × Bool × Bool)
    (hf : DecayInf f R₀ α) : DecayInf (fun Z => f (reflVec b Z)) R₀ α := by
  have hmaps : MapsTo (reflCLM b) (ext4 R₀) (ext4 R₀) := fun Z hZ => by
    show R₀ < rad4 (reflCLM b Z)
    rw [reflCLM_apply, rad4_reflVec]; exact hZ
  have hcd : ContDiffOn ℝ ∞ (fun Z => f (reflVec b Z)) (ext4 R₀) := by
    have heq : (fun Z => f (reflVec b Z)) = f ∘ reflCLM b := funext fun Z => by
      simp [Function.comp_apply, reflCLM_apply]
    rw [heq]
    exact hf.1.comp (reflCLM b).contDiff.contDiffOn hmaps
  refine ⟨hcd, fun L => ?_⟩
  obtain ⟨C, hC, hL⟩ := hf.2 L
  refine ⟨C, hC, fun Z hZ => ?_⟩
  rw [partialIter_comp_reflVec, abs_mul, abs_listReflSign, one_mul]
  have hZ' : R₀ < rad4 (reflVec b Z) := by rwa [rad4_reflVec]
  simpa [rad4_reflVec] using hL (reflVec b Z) hZ'

theorem DecayInf.reflPull_decay {F : Vec4 → Mat5} {R₀ α : ℝ} (b : Bool × Bool × Bool)
    (i j : Fin 5) (hF : DecayInf (fun Z => F Z i j) R₀ α) :
    DecayInf (fun Z => reflPull b F Z i j) R₀ α := by
  have heq : (fun Z => reflPull b F Z i j) =
      fun Z => (reflSign b i * reflSign b j) * F (reflVec b Z) i j := by
    ext Z; simp [reflPull, mul_assoc]
  rw [heq]
  exact (hF.comp_reflVec b).const_mul _

theorem DecayInf.metricEven_decay {F : Vec4 → Mat5} {R₀ α : ℝ}
    (i j : Fin 5) (hF : DecayInf (fun Z => F Z i j) R₀ α) :
    DecayInf (fun Z => metricEven F Z i j) R₀ α := by
  have heq : (fun Z => metricEven F Z i j) =
      fun Z => (1 / 8 : ℝ) * ∑ b : Bool × Bool × Bool, reflPull b F Z i j := by
    ext Z; simp [metricEven, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [heq]
  exact (DecayInf.finset_sum Finset.univ fun b _ => hF.reflPull_decay b i j).const_mul _

theorem DecayInf.metricOdd_decay {F : Vec4 → Mat5} {R₀ α : ℝ}
    (i j : Fin 5) (hF : DecayInf (fun Z => F Z i j) R₀ α) :
    DecayInf (fun Z => metricOdd F Z i j) R₀ α :=
  hF.sub (hF.metricEven_decay i j)

private def reflXor (b c : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (xor b.1 c.1, xor b.2.1 c.2.1, xor b.2.2 c.2.2)

private theorem reflSign_xor (b c : Bool × Bool × Bool) (i : Fin 5) :
    reflSign (reflXor b c) i = reflSign b i * reflSign c i := by
  rcases b with ⟨b0, b1, b2⟩
  rcases c with ⟨c0, c1, c2⟩
  fin_cases i <;> cases b0 <;> cases b1 <;> cases b2 <;> cases c0 <;> cases c1 <;> cases c2 <;>
    norm_num [reflXor, reflSign]

private theorem reflVec_comp (b c : Bool × Bool × Bool) (Z : Vec4) :
    reflVec c (reflVec b Z) = reflVec (reflXor b c) Z := by
  ext k
  simp only [reflVec, reflSign_xor]
  ring

private theorem reflPull_reflPull (b c : Bool × Bool × Bool) (g : Vec4 → Mat5) (Z : Vec4) :
    reflPull b (reflPull c g) Z = reflPull (reflXor b c) g Z := by
  ext i j
  simp only [reflPull, reflVec_comp, reflSign_xor]
  ring

theorem reflPull_metricEven (b : Bool × Bool × Bool) (g : Vec4 → Mat5) :
    reflPull b (metricEven g) = metricEven g := by
  ext Z i j
  simp only [reflPull, metricEven, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [← mul_assoc, mul_comm (reflSign b i * reflSign b j) (1 / 8 : ℝ), mul_assoc, Finset.mul_sum]
  congr 1
  have hterm : ∀ c : Bool × Bool × Bool,
      reflSign b i * reflSign b j * reflPull c g (reflVec b Z) i j =
        reflPull (reflXor b c) g Z i j := fun c => by
    have := congrFun (congrFun (reflPull_reflPull b c g Z) i) j
    simpa [reflPull] using this
  have hbij : Function.Bijective (reflXor b) := by
    refine ⟨fun c₁ c₂ h => ?_, fun d => ⟨reflXor b d, ?_⟩⟩
    · rcases b with ⟨b0, b1, b2⟩; rcases c₁ with ⟨x0, x1, x2⟩; rcases c₂ with ⟨y0, y1, y2⟩
      cases b0 <;> cases b1 <;> cases b2 <;> cases x0 <;> cases x1 <;> cases x2 <;>
        cases y0 <;> cases y1 <;> cases y2 <;> simp [reflXor] at h ⊢
    · rcases b with ⟨b0, b1, b2⟩; rcases d with ⟨x0, x1, x2⟩
      cases b0 <;> cases b1 <;> cases b2 <;> cases x0 <;> cases x1 <;> cases x2 <;> simp [reflXor]
  trans ∑ c : Bool × Bool × Bool, reflPull (reflXor b c) g Z i j
  · exact Finset.sum_congr rfl fun c _ => hterm c
  · exact Fintype.sum_equiv (Equiv.ofBijective (reflXor b) hbij) _ _ (fun _ => rfl)

theorem metricEven_mink5 (Z : Vec4) : metricEven (fun _ => mink5) Z = mink5 := by
  ext i j
  simp only [metricEven, reflPull, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hterm : ∀ b : Bool × Bool × Bool, reflSign b i * reflSign b j * mink5 i j = mink5 i j := by
    intro b
    by_cases hij : i = j
    · subst hij; rw [reflSign_sq, one_mul]
    · simp [mink5_apply, hij]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card (Bool × Bool × Bool) = 8 := by decide
  rw [hcard, nsmul_eq_mul]; ring

theorem metricOdd_mink5 (Z : Vec4) : metricOdd (fun _ => mink5) Z = 0 := by
  simp [metricOdd, metricEven_mink5]

theorem metricEven_circularMixed (f₁ f₂ k : ℝ → ℝ → ℝ) (Z : Vec4) :
    metricEven (circularMixed f₁ f₂ k) Z = 0 := by
  ext i j
  have hneg : ∃ b' : Bool × Bool × Bool, ∀ W : Vec4,
      reflPull b' (circularMixed f₁ f₂ k) W i j = -(circularMixed f₁ f₂ k W i j) := by
    fin_cases i <;> fin_cases j
    · exact ⟨(false, false, false), fun W => by simp [reflPull, reflSign, circularMixed]⟩
    · exact ⟨(true, false, false), fun W => by simp [reflPull, reflSign, reflVec, circularMixed]⟩
    · exact ⟨(true, false, false), fun W => by simp [reflPull, reflSign, reflVec, circularMixed]⟩
    · exact ⟨(true, false, false), fun W => by simp [reflPull, reflSign, reflVec, circularMixed]⟩
    · exact ⟨(true, false, false), fun W => by simp [reflPull, reflSign, reflVec, circularMixed]⟩
    · exact ⟨(true, false, false), fun W => by simp [reflPull, reflSign, reflVec, circularMixed]⟩
    · exact ⟨(false, false, false), fun W => by simp [reflPull, reflSign, circularMixed]⟩
    · exact ⟨(false, false, false), fun W => by simp [reflPull, reflSign, circularMixed]⟩
    · exact ⟨(false, true, false), fun W => by simp [reflPull, reflSign, reflVec, circularMixed]⟩
    · exact ⟨(false, true, false), fun W => by simp [reflPull, reflSign, reflVec, circularMixed]⟩
    · exact ⟨(true, false, false), fun W => by simp [reflPull, reflSign, reflVec, circularMixed]⟩
    · exact ⟨(false, false, false), fun W => by simp [reflPull, reflSign, circularMixed]⟩
    · exact ⟨(false, false, false), fun W => by simp [reflPull, reflSign, circularMixed]⟩
    · exact ⟨(false, true, false), fun W => by simp [reflPull, reflSign, reflVec, circularMixed]⟩
    · exact ⟨(false, true, false), fun W => by simp [reflPull, reflSign, reflVec, circularMixed]⟩
    · exact ⟨(true, false, false), fun W => by simp [reflPull, reflSign, reflVec, circularMixed]⟩
    · exact ⟨(false, true, false), fun W => by simp [reflPull, reflSign, reflVec, circularMixed]⟩
    · exact ⟨(false, true, false), fun W => by simp [reflPull, reflSign, reflVec, circularMixed]⟩
    · exact ⟨(false, false, false), fun W => by simp [reflPull, reflSign, circularMixed]⟩
    · exact ⟨(false, false, false), fun W => by simp [reflPull, reflSign, circularMixed]⟩
    · exact ⟨(true, false, false), fun W => by simp [reflPull, reflSign, reflVec, circularMixed]⟩
    · exact ⟨(false, true, false), fun W => by simp [reflPull, reflSign, reflVec, circularMixed]⟩
    · exact ⟨(false, true, false), fun W => by simp [reflPull, reflSign, reflVec, circularMixed]⟩
    · exact ⟨(false, false, false), fun W => by simp [reflPull, reflSign, circularMixed]⟩
    · exact ⟨(false, false, false), fun W => by simp [reflPull, reflSign, circularMixed]⟩
  obtain ⟨b', hb'⟩ := hneg
  have hbij : Function.Bijective (fun b => reflXor b b') := by
    refine ⟨fun c₁ c₂ h => ?_, fun d => ⟨reflXor d b', ?_⟩⟩
    · rcases b' with ⟨b0, b1, b2⟩; rcases c₁ with ⟨x0, x1, x2⟩; rcases c₂ with ⟨y0, y1, y2⟩
      cases b0 <;> cases b1 <;> cases b2 <;> cases x0 <;> cases x1 <;> cases x2 <;>
        cases y0 <;> cases y1 <;> cases y2 <;> simp [reflXor] at h ⊢
    · rcases b' with ⟨b0, b1, b2⟩; rcases d with ⟨x0, x1, x2⟩
      cases b0 <;> cases b1 <;> cases b2 <;> cases x0 <;> cases x1 <;> cases x2 <;> simp [reflXor]
  let S : ℝ := ∑ b : Bool × Bool × Bool, reflPull b (circularMixed f₁ f₂ k) Z i j
  have hS : S = -S := by
    calc S = ∑ b : Bool × Bool × Bool, reflPull (reflXor b b') (circularMixed f₁ f₂ k) Z i j :=
          (Fintype.sum_equiv (Equiv.ofBijective _ hbij) _ _ (fun _ => rfl)).symm
      _ = ∑ b : Bool × Bool × Bool,
            reflSign b i * reflSign b j * reflPull b' (circularMixed f₁ f₂ k) (reflVec b Z) i j := by
          refine Finset.sum_congr rfl fun b _ => ?_
          have h := congrFun (congrFun (reflPull_reflPull b b' (circularMixed f₁ f₂ k) Z) i) j
          simpa [reflPull] using h.symm
      _ = ∑ b : Bool × Bool × Bool, -(reflPull b (circularMixed f₁ f₂ k) Z i j) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hb' (reflVec b Z)]; simp [reflPull, mul_neg]
      _ = -S := by rw [Finset.sum_neg_distrib]
  have hS0 : S = 0 := by linarith only [hS]
  change (1 / 8 : ℝ) * S = 0
  rw [hS0, mul_zero]

theorem metricOdd_circularMixed (f₁ f₂ k : ℝ → ℝ → ℝ) (Z : Vec4) :
    metricOdd (circularMixed f₁ f₂ k) Z = circularMixed f₁ f₂ k Z := by
  simp [metricOdd, metricEven_circularMixed]

theorem lap4_comp_reflVec (b : Bool × Bool × Bool) (f : Vec4 → ℝ) (Z : Vec4) :
    lap4 (fun W => f (reflVec b W)) Z = lap4 f (reflVec b Z) := by
  unfold lap4
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 : D4 m (fun W => f (reflVec b W)) =
      fun W => reflSign b m.succ * D4 m f (reflVec b W) := funext fun W => by
    simpa [D5_succ] using D5_comp_reflVec b m.succ f W
  rw [h1, D4_const_mul_uncond]
  have h2 : D4 m (fun W => D4 m f (reflVec b W)) Z =
      reflSign b m.succ * D4 m (D4 m f) (reflVec b Z) := by
    simpa [D5_succ] using D5_comp_reflVec b m.succ (D4 m f) Z
  rw [h2, ← mul_assoc, reflSign_sq, one_mul]

theorem metricOdd_lap4_eq_lap4 {h : Vec4 → Mat5} {R₀ : ℝ}
    (hsm : ∀ i j : Fin 5, ContDiffOn ℝ ∞ (fun Z => h Z i j) (ext4 R₀))
    (heven0 : ∀ Z ∈ ext4 R₀, metricEven h Z = 0)
    {Z : Vec4} (hZ : Z ∈ ext4 R₀) (i j : Fin 5) :
    metricOdd (fun W a b => lap4 (fun X => h X a b) W) Z i j = lap4 (fun X => h X i j) Z := by
  have hopen := isOpen_ext4 R₀
  have hme : metricEven (fun W a b => lap4 (fun X => h X a b) W) Z i j = 0 := by
    simp only [metricEven, reflPull, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have hterm : ∀ b : Bool × Bool × Bool,
        reflSign b i * reflSign b j * lap4 (fun X => h X i j) (reflVec b Z) =
          lap4 (fun X => reflPull b h X i j) Z := fun b => by
      have heq : (fun X => reflPull b h X i j) =
          fun X => (reflSign b i * reflSign b j) * h (reflVec b X) i j := by
        ext X; simp [reflPull, mul_assoc]
      have hcd_b : ContDiffOn ℝ ∞ (fun X => h (reflVec b X) i j) (ext4 R₀) := by
        have hmaps : MapsTo (reflCLM b) (ext4 R₀) (ext4 R₀) := fun W hW => by
          show R₀ < rad4 (reflCLM b W); rw [reflCLM_apply, rad4_reflVec]; exact hW
        have hcomp : (fun X => h (reflVec b X) i j) = (fun X => h X i j) ∘ reflCLM b :=
          funext fun X => by simp [Function.comp_apply, reflCLM_apply]
        rw [hcomp]
        exact (hsm i j).comp (reflCLM b).contDiff.contDiffOn hmaps
      rw [heq, lap4_const_mul _ ((hcd_b.contDiffAt (hopen.mem_nhds hZ)).of_le (by simp))]
      congr 1
      exact (lap4_comp_reflVec b (fun X => h X i j) Z).symm
    simp_rw [hterm]
    have hsum_lap : ∑ b : Bool × Bool × Bool, lap4 (fun X => reflPull b h X i j) Z =
        lap4 (fun X => ∑ b : Bool × Bool × Bool, reflPull b h X i j) Z := by
      unfold lap4
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hcd_pull : ∀ b : Bool × Bool × Bool, ContDiffOn ℝ ∞ (fun X => reflPull b h X i j) (ext4 R₀) := by
        intro b
        have hmaps : MapsTo (reflCLM b) (ext4 R₀) (ext4 R₀) := fun W hW => by
          show R₀ < rad4 (reflCLM b W); rw [reflCLM_apply, rad4_reflVec]; exact hW
        have hcomp : (fun X => reflPull b h X i j) =
            fun X => (reflSign b i * reflSign b j) * ((fun Y => h Y i j) ∘ reflCLM b) X := by
          ext X; simp [reflPull, reflCLM_apply, mul_assoc]
        rw [hcomp]
        exact contDiffOn_const.mul ((hsm i j).comp (reflCLM b).contDiff.contDiffOn hmaps)
      have hinner : ∀ W ∈ ext4 R₀,
          D4 m (fun X => ∑ b : Bool × Bool × Bool, reflPull b h X i j) W =
            ∑ b : Bool × Bool × Bool, D4 m (fun X => reflPull b h X i j) W := fun W hW =>
        D4_finset_sum Finset.univ (fun b X => reflPull b h X i j) m fun b _ =>
          ((hcd_pull b).differentiableOn (by simp) W hW).differentiableAt (hopen.mem_nhds hW)
      rw [D4_congr_open m hopen hZ hinner, D4_finset_sum Finset.univ
        (fun b W => D4 m (fun X => reflPull b h X i j) W) m fun b _ =>
        ((contDiffOn_D4_top hopen (hcd_pull b) m).differentiableOn (by simp) Z hZ).differentiableAt
          (hopen.mem_nhds hZ)]
    rw [hsum_lap]
    have hzero_on : ∀ W ∈ ext4 R₀, (∑ b : Bool × Bool × Bool, reflPull b h W i j) = 0 := fun W hW => by
      have h0 := congrFun (congrFun (heven0 W hW) i) j
      simp only [metricEven, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
        Matrix.zero_apply] at h0
      linarith
    have hlap0 : lap4 (fun X => ∑ b : Bool × Bool × Bool, reflPull b h X i j) Z = 0 := by
      unfold lap4
      refine Finset.sum_eq_zero fun m _ => ?_
      have hd1 : ∀ W ∈ ext4 R₀, D4 m (fun X => ∑ b : Bool × Bool × Bool, reflPull b h X i j) W = 0 :=
        fun W hW => by rw [D4_congr_open m hopen hW hzero_on, D4_const]
      rw [D4_congr_open m hopen hZ hd1, D4_const]
    rw [hlap0, mul_zero]
  change lap4 (fun X => h X i j) Z - metricEven (fun W a b => lap4 (fun X => h X a b) W) Z i j =
    lap4 (fun X => h X i j) Z
  rw [hme, sub_zero]

/-! ### 5×5 Matrix Determinant and Inverse Closure under `DecayInf` -/

theorem DecayInf.finset_prod_zero {ι : Type*} (s : Finset ι) {f : ι → Vec4 → ℝ} {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hf : ∀ a ∈ s, DecayInf (f a) R₀ 0) :
    DecayInf (fun Z => ∏ a ∈ s, f a Z) R₀ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DecayInf.const 1 R₀
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    simpa [Finset.prod_insert ha] using h1.mul hR₀ h2

theorem DecayInf.finset_prod_one_decay {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → Vec4 → ℝ} {R₀ γ : ℝ} (hR₀ : 0 < R₀) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hdec : DecayInf (f i₀) R₀ γ) (hrest : ∀ a ∈ s, a ≠ i₀ → DecayInf (f a) R₀ 0) :
    DecayInf (fun Z => ∏ a ∈ s, f a Z) R₀ γ := by
  have heq : (fun Z => ∏ a ∈ s, f a Z) = fun Z => f i₀ Z * ∏ a ∈ s.erase i₀, f a Z := by
    ext Z; exact (Finset.mul_prod_erase s (fun a => f a Z) hi₀).symm
  rw [heq]
  have h1 := DecayInf.finset_prod_zero (s.erase i₀) hR₀ fun a ha =>
    hrest a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)
  simpa [add_zero] using hdec.mul hR₀ h1

theorem DecayInf.mat5_det_zero {A : Vec4 → Mat5} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hA : ∀ i j : Fin 5, DecayInf (fun Z => A Z i j) R₀ 0) :
    DecayInf (fun Z => (A Z).det) R₀ 0 := by
  have heq : (fun Z => (A Z).det) =
      fun Z => ∑ σ : Equiv.Perm (Fin 5), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 5, A Z (σ i) i := by
    ext Z; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine DecayInf.finset_sum Finset.univ fun σ _ => ?_
  exact (DecayInf.finset_prod_zero Finset.univ hR₀ fun i _ => hA (σ i) i).const_mul _

theorem DecayInf.mat5_det_sub_neg_one {A : Vec4 → Mat5} {R₀ γ : ℝ} (hR₀ : 1 ≤ R₀) (hγ : 0 < γ)
    (hA : ∀ i j : Fin 5, DecayInf (fun Z => A Z i j - mink5 i j) R₀ γ) :
    DecayInf (fun Z => (A Z).det + 1) R₀ γ := by
  have hR₀_pos : 0 < R₀ := by linarith
  have hA0 : ∀ i j : Fin 5, DecayInf (fun Z => A Z i j) R₀ 0 := fun i j => by
    have h1 := ((hA i j).mono_exp hR₀ hγ.le).add (DecayInf.const (mink5 i j) R₀)
    simpa [sub_add_cancel] using h1
  have hsplit : (fun Z => (A Z).det + 1) =
      fun Z => ((∏ i : Fin 5, A Z i i) + 1) +
        ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin 5)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 5, A Z (σ i) i := by
    ext Z
    rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin 5)))]
    simp only [map_one, Units.smul_def, zsmul_eq_mul, Units.val_one, Int.cast_one, one_mul,
      Equiv.Perm.coe_one, id_eq]
    ring
  rw [hsplit]
  refine DecayInf.add ?_ ?_
  · have htel : (fun Z => (∏ i : Fin 5, A Z i i) + 1) =
        fun Z =>
          (A Z 0 0 - (-1)) * A Z 1 1 * A Z 2 2 * A Z 3 3 * A Z 4 4 +
          (-1) * (A Z 1 1 - 1) * A Z 2 2 * A Z 3 3 * A Z 4 4 +
          (-1) * 1 * (A Z 2 2 - 1) * A Z 3 3 * A Z 4 4 +
          (-1) * 1 * 1 * (A Z 3 3 - 1) * A Z 4 4 +
          (-1) * 1 * 1 * 1 * (A Z 4 4 - 1) := by
      ext Z; rw [Fin.prod_univ_five]; ring
    rw [htel]
    have hd0 : DecayInf (fun Z => A Z 0 0 - (-1)) R₀ γ := by simpa [mink5_apply] using hA 0 0
    have hd1 : DecayInf (fun Z => A Z 1 1 - 1) R₀ γ := by simpa [mink5_apply] using hA 1 1
    have hd2 : DecayInf (fun Z => A Z 2 2 - 1) R₀ γ := by simpa [mink5_apply] using hA 2 2
    have hd3 : DecayInf (fun Z => A Z 3 3 - 1) R₀ γ := by simpa [mink5_apply] using hA 3 3
    have hd4 : DecayInf (fun Z => A Z 4 4 - 1) R₀ γ := by simpa [mink5_apply] using hA 4 4
    have ht0 : DecayInf (fun Z => (A Z 0 0 - (-1)) * A Z 1 1 * A Z 2 2 * A Z 3 3 * A Z 4 4) R₀ γ := by
      simpa [add_zero] using (((hd0.mul hR₀_pos (hA0 1 1)).mul hR₀_pos (hA0 2 2)).mul hR₀_pos (hA0 3 3)).mul hR₀_pos (hA0 4 4)
    have ht1 : DecayInf (fun Z => (-1) * (A Z 1 1 - 1) * A Z 2 2 * A Z 3 3 * A Z 4 4) R₀ γ := by
      simpa [add_zero] using (((hd1.const_mul (-1)).mul hR₀_pos (hA0 2 2)).mul hR₀_pos (hA0 3 3)).mul hR₀_pos (hA0 4 4)
    have ht2 : DecayInf (fun Z => (-1) * 1 * (A Z 2 2 - 1) * A Z 3 3 * A Z 4 4) R₀ γ := by
      simpa [add_zero] using ((hd2.const_mul ((-1) * 1)).mul hR₀_pos (hA0 3 3)).mul hR₀_pos (hA0 4 4)
    have ht3 : DecayInf (fun Z => (-1) * 1 * 1 * (A Z 3 3 - 1) * A Z 4 4) R₀ γ := by
      simpa [add_zero] using (hd3.const_mul ((-1) * 1 * 1)).mul hR₀_pos (hA0 4 4)
    have ht4 : DecayInf (fun Z => (-1) * 1 * 1 * 1 * (A Z 4 4 - 1)) R₀ γ :=
      hd4.const_mul ((-1) * 1 * 1 * 1)
    exact (((ht0.add ht1).add ht2).add ht3).add ht4
  · refine DecayInf.finset_sum _ fun σ hσ => ?_
    have hne : σ ≠ 1 := Finset.ne_of_mem_erase hσ
    have hex : ∃ i₀ : Fin 5, σ i₀ ≠ i₀ := by
      by_contra hall; push Not at hall
      exact hne (Equiv.ext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hdec_i₀ : DecayInf (fun Z => A Z (σ i₀) i₀) R₀ γ := by
      have hmink : mink5 (σ i₀) i₀ = 0 := by simp [mink5_apply, hi₀]
      simpa [hmink] using hA (σ i₀) i₀
    have hprod := DecayInf.finset_prod_one_decay Finset.univ hR₀_pos (Finset.mem_univ i₀)
      hdec_i₀ (fun i _ _ => hA0 (σ i) i)
    exact hprod.const_mul _

theorem DecayInf.mat5_adjugate_zero {A : Vec4 → Mat5} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hA : ∀ i j : Fin 5, DecayInf (fun Z => A Z i j) R₀ 0) (i j : Fin 5) :
    DecayInf (fun Z => (A Z).adjugate i j) R₀ 0 := by
  have heq : (fun Z => (A Z).adjugate i j) =
      fun Z => ((A Z).updateRow j (Pi.single i 1)).det := by
    ext Z; exact Matrix.adjugate_apply (A Z) i j
  rw [heq]
  refine DecayInf.mat5_det_zero hR₀ fun r c => ?_
  by_cases hr : r = j
  · subst hr
    simpa [Matrix.updateRow_self] using DecayInf.const (Pi.single (M := fun _ => ℝ) i (1 : ℝ) c) R₀
  · simpa [Matrix.updateRow_ne hr] using hA r c

theorem DecayInf.mat5_inv {A : Vec4 → Mat5} {R₀ γ : ℝ} (hR₀ : 1 ≤ R₀) (hγ : 0 < γ)
    (hA : ∀ i j : Fin 5, DecayInf (fun Z => A Z i j - mink5 i j) R₀ γ) :
    ∃ R₁ ≥ R₀,
      (∀ Z ∈ ext4 R₁, (A Z).det ≠ 0) ∧
      (∀ i j : Fin 5, DecayInf (fun Z => (A Z)⁻¹ i j) R₁ 0) ∧
      (∀ i j : Fin 5, DecayInf (fun Z => (A Z)⁻¹ i j - mink5 i j) R₁ γ) := by
  have hdet_dec := DecayInf.mat5_det_sub_neg_one hR₀ hγ hA
  obtain ⟨Cd, hCd, hd0⟩ := hdet_dec.2 []
  let R₁ : ℝ := max R₀ ((2 * max Cd 1) ^ (1 / γ)) + 1
  have hR₁_ge : R₀ ≤ R₁ := le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one)
  have hR₁_ge1 : 1 ≤ R₁ := hR₀.trans hR₁_ge
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one hR₁_ge1
  have hdet_close : ∀ Z, R₁ < rad4 Z → |(A Z).det + 1| ≤ 1 / 2 := by
    intro Z hZ
    have hZR₀ : R₀ < rad4 Z := lt_of_le_of_lt hR₁_ge hZ
    have h1 := hd0 Z hZR₀
    simp only [partialIter, List.length_nil, Nat.cast_zero, sub_zero] at h1
    have hZpow : (2 * max Cd 1) ^ (1 / γ) < rad4 Z :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_add_of_nonneg_right zero_le_one)) hZ
    have hpow : 2 * max Cd 1 ≤ (rad4 Z) ^ γ := by
      have hp := Real.rpow_le_rpow (by positivity) hZpow.le hγ.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one] at hp
      exact hp
    have hZr_pos : 0 < rad4 Z := lt_trans hR₁_pos hZ
    have hinv : (rad4 Z) ^ (-γ) ≤ 1 / (2 * max Cd 1) := by
      rw [Real.rpow_neg hZr_pos.le, one_div]
      exact inv_anti₀ (by positivity) hpow
    calc |(A Z).det + 1| ≤ Cd * (rad4 Z) ^ (-γ) := h1
      _ ≤ max Cd 1 * (1 / (2 * max Cd 1)) :=
          mul_le_mul (le_max_left _ _) hinv (Real.rpow_nonneg hZr_pos.le _) (by positivity)
      _ = 1 / 2 := by field_simp [show max Cd 1 ≠ 0 by positivity]
  have hdet_lb : ∀ Z, R₁ < rad4 Z → (1 / 2 : ℝ) ≤ |(A Z).det| := fun Z hZ => by
    have hc := hdet_close Z hZ
    have h2 := abs_add_le ((A Z).det) (-((A Z).det + 1))
    rw [abs_neg, show (A Z).det + -((A Z).det + 1) = -1 by ring, abs_neg, abs_one] at h2
    linarith only [hc, h2]
  have hdet_ne : ∀ Z ∈ ext4 R₁, (A Z).det ≠ 0 := fun Z hZ h0 => by
    have := hdet_lb Z hZ; rw [h0, abs_zero] at this; linarith only [this]
  have hA0 : ∀ i j : Fin 5, DecayInf (fun Z => A Z i j) R₁ 0 := fun i j => by
    have h1 := (((hA i j).mono_R hR₁_ge).mono_exp hR₁_ge1 hγ.le).add (DecayInf.const (mink5 i j) R₁)
    simpa [sub_add_cancel] using h1
  have hdet0 : DecayInf (fun Z => (A Z).det) R₁ 0 := DecayInf.mat5_det_zero hR₁_pos hA0
  have hdet_inv : DecayInf (fun Z => ((A Z).det)⁻¹) R₁ 0 :=
    DecayInf.inv_of_bounded_below hR₁_pos (by norm_num) hdet0 hdet_lb
  have hinv0 : ∀ i j : Fin 5, DecayInf (fun Z => (A Z)⁻¹ i j) R₁ 0 := fun i j => by
    have heq : (fun Z => (A Z)⁻¹ i j) = fun Z => ((A Z).det)⁻¹ * (A Z).adjugate i j := by
      ext Z; rw [Matrix.inv_def]; simp [Matrix.smul_apply, smul_eq_mul]
    rw [heq]
    simpa [add_zero] using hdet_inv.mul hR₁_pos (DecayInf.mat5_adjugate_zero hR₁_pos hA0 i j)
  have hinv_sub : ∀ i j : Fin 5, DecayInf (fun Z => (A Z)⁻¹ i j - mink5 i j) R₁ γ := fun i j => by
    have heq : ∀ Z ∈ ext4 R₁, (A Z)⁻¹ i j - mink5 i j =
        -(∑ r : Fin 5, ∑ c : Fin 5, (A Z)⁻¹ i r * (A Z r c - mink5 r c) * mink5 c j) := fun Z hZ => by
      have hid : (A Z)⁻¹ - mink5 = -((A Z)⁻¹ * (A Z - mink5) * mink5) := by
        have hmul : (A Z)⁻¹ * A Z = 1 :=
          Matrix.nonsing_inv_mul (A Z) (isUnit_iff_ne_zero.mpr (hdet_ne Z hZ))
        have hmink2 : mink5 * mink5 = 1 := by
          ext r c; fin_cases r <;> fin_cases c <;> simp [mink5, Matrix.mul_apply, Fin.sum_univ_five]
        calc (A Z)⁻¹ - mink5 = (A Z)⁻¹ * (mink5 * mink5) - ((A Z)⁻¹ * A Z) * mink5 := by
              rw [hmink2, hmul, Matrix.mul_one, Matrix.one_mul]
          _ = -((A Z)⁻¹ * (A Z - mink5) * mink5) := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]; abel
      have hcomp := congrFun (congrFun hid i) j
      simpa [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
        mul_assoc] using hcomp
    refine DecayInf.congr_open (fun Z hZ => (heq Z hZ).symm) ?_
    refine DecayInf.neg (DecayInf.finset_sum Finset.univ fun r _ =>
      DecayInf.finset_sum Finset.univ fun c _ => ?_)
    have h1 : DecayInf (fun Z => (A Z)⁻¹ i r * (A Z r c - mink5 r c)) R₁ γ := by
      simpa [zero_add] using (hinv0 i r).mul hR₁_pos ((hA r c).mono_R hR₁_ge)
    simpa [mul_comm] using h1.const_mul (mink5 c j)
  exact ⟨R₁, hR₁_ge, hdet_ne, hinv0, hinv_sub⟩

theorem DecayInf.mat5_inv_sub {g_ev h : Vec4 → Mat5} {R₀ α β : ℝ}
    (hR₀ : 1 ≤ R₀) (hα : 0 < α) (hαβ : α ≤ β)
    (hev : ∀ i j : Fin 5, DecayInf (fun Z => g_ev Z i j - mink5 i j) R₀ α)
    (hh : ∀ i j : Fin 5, DecayInf (fun Z => h Z i j) R₀ β) :
    ∃ R₁ ≥ R₀,
      (∀ Z ∈ ext4 R₁, (g_ev Z).det ≠ 0 ∧ (g_ev Z + h Z).det ≠ 0) ∧
      (∀ i j : Fin 5, DecayInf (fun Z => (g_ev Z)⁻¹ i j) R₁ 0) ∧
      (∀ i j : Fin 5, DecayInf (fun Z => (g_ev Z + h Z)⁻¹ i j) R₁ 0) ∧
      (∀ i j : Fin 5, DecayInf (fun Z => (g_ev Z + h Z)⁻¹ i j - mink5 i j) R₁ α) ∧
      (∀ i j : Fin 5, DecayInf (fun Z => (g_ev Z + h Z)⁻¹ i j - (g_ev Z)⁻¹ i j) R₁ β) := by
  have hg_dec : ∀ i j : Fin 5, DecayInf (fun Z => (g_ev Z + h Z) i j - mink5 i j) R₀ α := fun i j => by
    have heq : (fun Z => (g_ev Z + h Z) i j - mink5 i j) =
        fun Z => (g_ev Z i j - mink5 i j) + h Z i j := by ext Z; simp; ring
    rw [heq]
    exact (hev i j).add ((hh i j).mono_exp hR₀ hαβ)
  obtain ⟨Ra, hRa_ge, hdet_ev, hev_inv0, _⟩ := DecayInf.mat5_inv hR₀ hα hev
  obtain ⟨Rb, hRb_ge, hdet_g, hg_inv0, hg_inv_sub⟩ := DecayInf.mat5_inv hR₀ hα hg_dec
  let R₁ := max Ra Rb
  have hR₁_ge : R₀ ≤ R₁ := le_trans hRa_ge (le_max_left _ _)
  have hR₁_a : Ra ≤ R₁ := le_max_left _ _
  have hR₁_b : Rb ≤ R₁ := le_max_right _ _
  have hR₁_pos : 0 < R₁ := by linarith
  have hdet_both : ∀ Z ∈ ext4 R₁, (g_ev Z).det ≠ 0 ∧ (g_ev Z + h Z).det ≠ 0 := fun Z hZ =>
    ⟨hdet_ev Z (lt_of_le_of_lt hR₁_a hZ), hdet_g Z (lt_of_le_of_lt hR₁_b hZ)⟩
  have hdiff : ∀ i j : Fin 5, DecayInf (fun Z => (g_ev Z + h Z)⁻¹ i j - (g_ev Z)⁻¹ i j) R₁ β := fun i j => by
    have heq : ∀ Z ∈ ext4 R₁, (g_ev Z + h Z)⁻¹ i j - (g_ev Z)⁻¹ i j =
        -(∑ r : Fin 5, ∑ c : Fin 5, (g_ev Z + h Z)⁻¹ i r * h Z r c * (g_ev Z)⁻¹ c j) := fun Z hZ => by
      have hid : (g_ev Z + h Z)⁻¹ - (g_ev Z)⁻¹ = -((g_ev Z + h Z)⁻¹ * h Z * (g_ev Z)⁻¹) := by
        have h1 : (g_ev Z + h Z)⁻¹ * (g_ev Z + h Z) = 1 :=
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet_both Z hZ).2)
        have h2 : g_ev Z * (g_ev Z)⁻¹ = 1 :=
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet_both Z hZ).1)
        calc (g_ev Z + h Z)⁻¹ - (g_ev Z)⁻¹
            = (g_ev Z + h Z)⁻¹ * (g_ev Z * (g_ev Z)⁻¹) - ((g_ev Z + h Z)⁻¹ * (g_ev Z + h Z)) * (g_ev Z)⁻¹ := by
              rw [h1, h2, Matrix.mul_one, Matrix.one_mul]
          _ = -((g_ev Z + h Z)⁻¹ * h Z * (g_ev Z)⁻¹) := by
              rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
      have hcomp := congrFun (congrFun hid i) j
      simpa [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
        mul_assoc] using hcomp
    refine DecayInf.congr_open (fun Z hZ => (heq Z hZ).symm) ?_
    refine DecayInf.neg (DecayInf.finset_sum Finset.univ fun r _ =>
      DecayInf.finset_sum Finset.univ fun c _ => ?_)
    have h1 : DecayInf (fun Z => (g_ev Z + h Z)⁻¹ i r * h Z r c) R₁ β := by
      simpa [zero_add] using ((hg_inv0 i r).mono_R hR₁_b).mul hR₁_pos ((hh r c).mono_R hR₁_ge)
    simpa [add_zero] using h1.mul hR₁_pos ((hev_inv0 c j).mono_R hR₁_a)
  exact ⟨R₁, hR₁_ge, hdet_both, fun i j => (hev_inv0 i j).mono_R hR₁_a,
    fun i j => (hg_inv0 i j).mono_R hR₁_b, fun i j => (hg_inv_sub i j).mono_R hR₁_b, hdiff⟩

/-! ### Symmetry of Second Partials, Local Linearized Ricci, and Divergence on `ext4 R₀` -/

theorem D4_comm_of_contDiffOn {f : Vec4 → ℝ} {R₀ : ℝ}
    (hf : ContDiffOn ℝ ∞ f (ext4 R₀)) {Z : Vec4} (hZ : Z ∈ ext4 R₀) (a b : Fin 4) :
    D4 a (D4 b f) Z = D4 b (D4 a f) Z := by
  have hopen := isOpen_ext4 R₀
  have hcd : ContDiffAt ℝ ∞ f Z := hf.contDiffAt (hopen.mem_nhds hZ)
  have hsymm := hcd.isSymmSndFDerivAt (by simp)
  have hstep : ∀ u v : Vec4,
      fderiv ℝ (fun W => fderiv ℝ f W v) Z u = fderiv ℝ (fderiv ℝ f) Z u v := fun u v => by
    have hfd_f' : DifferentiableAt ℝ (fderiv ℝ f) Z :=
      (hcd.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    let ev : (Vec4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hcomp := (ev.hasFDerivAt.comp Z hfd_f'.hasFDerivAt).fderiv
    have hcongr : (fun W => fderiv ℝ f W v) = ev ∘ fderiv ℝ f := rfl
    rw [hcongr, hcomp, ContinuousLinearMap.comp_apply]
    rfl
  change fderiv ℝ (fun W => fderiv ℝ f W (e4 b)) Z (e4 a) =
    fderiv ℝ (fun W => fderiv ℝ f W (e4 a)) Z (e4 b)
  rw [hstep (e4 a) (e4 b), hstep (e4 b) (e4 a)]
  exact hsymm.eq (e4 a) (e4 b)

theorem D5_comm_of_contDiffOn {f : Vec4 → ℝ} {R₀ : ℝ}
    (hf : ContDiffOn ℝ ∞ f (ext4 R₀)) {Z : Vec4} (hZ : Z ∈ ext4 R₀) (a b : Fin 5) :
    D5 a (D5 b f) Z = D5 b (D5 a f) Z := by
  refine Fin.cases ?_ (fun k => ?_) a
  · refine Fin.cases (by simp [D5_zero]) (fun l => ?_) b
    simp only [D5_zero, D5_succ]
    exact (D4_const (0 : ℝ) l Z).symm
  · refine Fin.cases ?_ (fun l => ?_) b
    · simp only [D5_zero, D5_succ]
      exact D4_const (0 : ℝ) k Z
    · simp only [D5_succ]
      exact D4_comm_of_contDiffOn hf hZ k l

private theorem D5_congr_open {f g : Vec4 → ℝ} {R₀ : ℝ} (μ : Fin 5)
    {Z : Vec4} (hZ : Z ∈ ext4 R₀) (hfg : ∀ W ∈ ext4 R₀, f W = g W) :
    D5 μ f Z = D5 μ g Z := by
  refine Fin.cases (by simp [D5_zero]) (fun k => ?_) μ
  rw [D5_succ, D5_succ]
  exact D4_congr_open k (isOpen_ext4 R₀) hZ hfg

theorem linRicci5_eq_neg_half_lap4_on {h : Vec4 → Mat5} {R₀ : ℝ}
    (hsm : ∀ a b : Fin 5, ContDiffOn ℝ ∞ (fun W => h W a b) (ext4 R₀))
    (hsymm : ∀ W ∈ ext4 R₀, ∀ a b : Fin 5, h W a b = h W b a)
    (htr : ∀ W ∈ ext4 R₀, ∑ a : Fin 5, mink5 a a * h W a a = 0)
    (hdiv : ∀ W ∈ ext4 R₀, ∀ ν : Fin 5, ∑ a : Fin 5, mink5 a a * D5 a (fun X => h X a ν) W = 0)
    {Z : Vec4} (hZ : Z ∈ ext4 R₀) (i j : Fin 5) :
    linRicci5 h Z i j = -(1 / 2 : ℝ) * lap4 (fun W => h W i j) Z := by
  have hopen := isOpen_ext4 R₀
  have hD5_zero_fn : ∀ (μ : Fin 5) (W : Vec4), D5 μ (fun _ => (0 : ℝ)) W = 0 := fun μ W => by
    refine Fin.cases (by simp [D5_zero]) (fun m => ?_) μ
    rw [D5_succ]; exact D4_const (0 : ℝ) m W
  have hcd_D5 : ∀ μ a b : Fin 5, ContDiffOn ℝ ∞ (D5 μ (fun X => h X a b)) (ext4 R₀) := fun μ a b => by
    refine Fin.cases ?_ (fun m => ?_) μ
    · have h0 : D5 0 (fun X => h X a b) = fun _ => 0 := funext fun W => D5_zero _ W
      rw [h0]; exact contDiffOn_const
    · exact contDiffOn_D4_top hopen (hsm a b) m
  have h1 : ∑ a : Fin 5, mink5 a a * D5 a (fun W => D5 i (fun X => h X j a) W) Z = 0 := by
    have hswap : ∑ a : Fin 5, mink5 a a * D5 a (fun W => D5 i (fun X => h X j a) W) Z =
        ∑ a : Fin 5, D5 i (fun W => mink5 a a * D5 a (fun X => h X a j) W) Z := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hja : ∀ W ∈ ext4 R₀, D5 i (fun X => h X j a) W = D5 i (fun X => h X a j) W :=
        fun W hW => D5_congr_open i hW fun X hX => hsymm X hX j a
      rw [D5_congr_open a hZ hja, D5_comm_of_contDiffOn (hsm a j) hZ a i, D5_const_mul_uncond]
    rw [hswap, ← D5_finset_sum Finset.univ i (fun a W => mink5 a a * D5 a (fun X => h X a j) W)
      (fun a _ => (((hcd_D5 a a j).differentiableOn (by simp) Z hZ).differentiableAt
        (hopen.mem_nhds hZ)).const_mul (mink5 a a))]
    rw [D5_congr_open i hZ (fun W hW => hdiv W hW j), hD5_zero_fn]
  have h2 : ∑ a : Fin 5, mink5 a a * D5 a (fun W => D5 j (fun X => h X i a) W) Z = 0 := by
    have hswap : ∑ a : Fin 5, mink5 a a * D5 a (fun W => D5 j (fun X => h X i a) W) Z =
        ∑ a : Fin 5, D5 j (fun W => mink5 a a * D5 a (fun X => h X a i) W) Z := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hia : ∀ W ∈ ext4 R₀, D5 j (fun X => h X i a) W = D5 j (fun X => h X a i) W :=
        fun W hW => D5_congr_open j hW fun X hX => hsymm X hX i a
      rw [D5_congr_open a hZ hia, D5_comm_of_contDiffOn (hsm a i) hZ a j, D5_const_mul_uncond]
    rw [hswap, ← D5_finset_sum Finset.univ j (fun a W => mink5 a a * D5 a (fun X => h X a i) W)
      (fun a _ => (((hcd_D5 a a i).differentiableOn (by simp) Z hZ).differentiableAt
        (hopen.mem_nhds hZ)).const_mul (mink5 a a))]
    rw [D5_congr_open j hZ (fun W hW => hdiv W hW i), hD5_zero_fn]
  have h4 : ∑ a : Fin 5, mink5 a a * D5 i (fun W => D5 j (fun X => h X a a) W) Z = 0 := by
    have hswap : ∑ a : Fin 5, mink5 a a * D5 i (fun W => D5 j (fun X => h X a a) W) Z =
        ∑ a : Fin 5, D5 i (fun W => mink5 a a * D5 j (fun X => h X a a) W) Z :=
      Finset.sum_congr rfl fun a _ => by rw [D5_const_mul_uncond]
    rw [hswap, ← D5_finset_sum Finset.univ i (fun a W => mink5 a a * D5 j (fun X => h X a a) W)
      (fun a _ => (((hcd_D5 j a a).differentiableOn (by simp) Z hZ).differentiableAt
        (hopen.mem_nhds hZ)).const_mul (mink5 a a))]
    have hinner : ∀ W ∈ ext4 R₀, ∑ a : Fin 5, mink5 a a * D5 j (fun X => h X a a) W = 0 := fun W hW => by
      have hc : ∑ a : Fin 5, mink5 a a * D5 j (fun X => h X a a) W =
          ∑ a : Fin 5, D5 j (fun X => mink5 a a * h X a a) W :=
        Finset.sum_congr rfl fun a _ => (D5_const_mul_uncond j (mink5 a a) (fun X => h X a a) W).symm
      rw [hc, ← D5_finset_sum Finset.univ j (fun a X => mink5 a a * h X a a)
        (fun a _ => (((hsm a a).differentiableOn (by simp) W hW).differentiableAt
          (hopen.mem_nhds hW)).const_mul (mink5 a a))]
      rw [D5_congr_open j hW (fun X hX => htr X hX), hD5_zero_fn]
    rw [D5_congr_open i hZ hinner, hD5_zero_fn]
  have h3 : ∑ a : Fin 5, mink5 a a * D5 a (fun W => D5 a (fun X => h X i j) W) Z =
      lap4 (fun W => h W i j) Z := by
    rw [Fin.sum_univ_five, lap4, Fin.sum_univ_four]
    simp only [mink5_apply, ite_true, show (1 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 0 by decide,
      show (3 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 0 by decide, ite_false, one_mul,
      D5_zero, mul_zero, zero_add]
    rfl
  unfold linRicci5
  have hsplit : ∑ a : Fin 5, mink5 a a *
      (D5 a (fun W => D5 i (fun X => h X j a) W) Z +
       D5 a (fun W => D5 j (fun X => h X i a) W) Z -
       D5 a (fun W => D5 a (fun X => h X i j) W) Z -
       D5 i (fun W => D5 j (fun X => h X a a) W) Z) =
      (∑ a : Fin 5, mink5 a a * D5 a (fun W => D5 i (fun X => h X j a) W) Z) +
      (∑ a : Fin 5, mink5 a a * D5 a (fun W => D5 j (fun X => h X i a) W) Z) -
      (∑ a : Fin 5, mink5 a a * D5 a (fun W => D5 a (fun X => h X i j) W) Z) -
      (∑ a : Fin 5, mink5 a a * D5 i (fun W => D5 j (fun X => h X a a) W) Z) := by
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsplit, h1, h2, h3, h4]; ring

private theorem contDiffOn_slice_map (R₀ : ℝ) :
    ContDiffOn ℝ ∞ (fun pq : ℝ × ℝ => (![pq.1, 0, pq.2, 0] : Vec4))
      {pq : ℝ × ℝ | 0 < pq.1 ∧ 0 < pq.2 ∧ R₀ < Real.sqrt (pq.1 ^ 2 + pq.2 ^ 2)} := by
  refine contDiffOn_pi.mpr fun i => ?_
  fin_cases i
  · simpa using contDiffOn_fst
  · simpa using contDiffOn_const
  · simpa using contDiffOn_snd
  · simpa using contDiffOn_const

private theorem circularMixed_radial_contDiffOn {f₁ f₂ k : ℝ → ℝ → ℝ} {R₀ : ℝ}
    (hsm : ∀ i j : Fin 5, ContDiffOn ℝ ∞ (fun Z => circularMixed f₁ f₂ k Z i j) (ext4 R₀)) :
    let Q := {pq : ℝ × ℝ | 0 < pq.1 ∧ 0 < pq.2 ∧ R₀ < Real.sqrt (pq.1 ^ 2 + pq.2 ^ 2)}
    ContDiffOn ℝ ∞ (fun pq : ℝ × ℝ => f₁ pq.1 pq.2) Q ∧
    ContDiffOn ℝ ∞ (fun pq : ℝ × ℝ => f₂ pq.1 pq.2) Q ∧
    ContDiffOn ℝ ∞ (fun pq : ℝ × ℝ => k pq.1 pq.2) Q := by
  intro Q
  have hmaps : MapsTo (fun pq : ℝ × ℝ => (![pq.1, 0, pq.2, 0] : Vec4)) Q (ext4 R₀) := by
    intro pq hpq
    show R₀ < rad4 ![pq.1, 0, pq.2, 0]
    have hrad : rad4 ![pq.1, 0, pq.2, 0] = Real.sqrt (pq.1 ^ 2 + pq.2 ^ 2) := by
      simp [rad4, Fin.sum_univ_four]
    rw [hrad]; exact hpq.2.2
  have hcd_s := contDiffOn_slice_map R₀
  have h02 : ContDiffOn ℝ ∞ (fun pq : ℝ × ℝ => pq.1 * f₁ pq.1 pq.2) Q := by
    refine ((hsm 0 2).comp hcd_s hmaps).congr fun pq hpq => ?_
    simp [circularMixed, Real.sqrt_sq hpq.1.le, Real.sqrt_sq hpq.2.1.le]
  have h04 : ContDiffOn ℝ ∞ (fun pq : ℝ × ℝ => pq.2 * f₂ pq.1 pq.2) Q := by
    refine ((hsm 0 4).comp hcd_s hmaps).congr fun pq hpq => ?_
    simp [circularMixed, Real.sqrt_sq hpq.1.le, Real.sqrt_sq hpq.2.1.le]
  have h24 : ContDiffOn ℝ ∞ (fun pq : ℝ × ℝ => pq.1 * pq.2 * k pq.1 pq.2) Q := by
    refine ((hsm 2 4).comp hcd_s hmaps).congr fun pq hpq => ?_
    simp [circularMixed, Real.sqrt_sq hpq.1.le, Real.sqrt_sq hpq.2.1.le]
  refine ⟨?_, ?_, ?_⟩
  · refine (h02.div contDiffOn_fst (fun pq hpq => hpq.1.ne')).congr fun pq hpq => ?_
    simp only [Pi.div_apply]; field_simp [hpq.1.ne']
  · refine (h04.div contDiffOn_snd (fun pq hpq => hpq.2.1.ne')).congr fun pq hpq => ?_
    simp only [Pi.div_apply]; field_simp [hpq.2.1.ne']
  · refine (h24.div (contDiffOn_fst.mul contDiffOn_snd)
      (fun pq hpq => mul_ne_zero hpq.1.ne' hpq.2.1.ne')).congr fun pq hpq => ?_
    simp only [Pi.div_apply]; field_simp [hpq.1.ne', hpq.2.1.ne']

theorem circularMixed_div_zero_on_ext4 {f₁ f₂ k : ℝ → ℝ → ℝ} {R₀ : ℝ}
    (hsm : ∀ i j : Fin 5, ContDiffOn ℝ ∞ (fun Z => circularMixed f₁ f₂ k Z i j) (ext4 R₀))
    {Z : Vec4} (hZ : Z ∈ ext4 R₀) (ν : Fin 5) :
    ∑ a : Fin 5, mink5 a a * D5 a (fun X => circularMixed f₁ f₂ k X a ν) Z = 0 := by
  have hopen := isOpen_ext4 R₀
  have ⟨hf₁_cd, hf₂_cd, hk_cd⟩ := circularMixed_radial_contDiffOn hsm
  have hQ_open : IsOpen {pq : ℝ × ℝ | 0 < pq.1 ∧ 0 < pq.2 ∧ R₀ < Real.sqrt (pq.1 ^ 2 + pq.2 ^ 2)} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_const (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt)))
  let F : Vec4 → ℝ := fun W =>
    ∑ a : Fin 5, mink5 a a * D5 a (fun X => circularMixed f₁ f₂ k X a ν) W
  have hF_cont : ContinuousAt F Z := by
    have ha : ∀ a : Fin 5,
        ContinuousAt (fun W => mink5 a a * D5 a (fun X => circularMixed f₁ f₂ k X a ν) W) Z := fun a => by
      refine continuousAt_const.mul ?_
      refine Fin.cases ?_ (fun m => ?_) a
      · have h0 : D5 0 (fun X => circularMixed f₁ f₂ k X 0 ν) = fun _ => 0 :=
          funext fun W => D5_zero _ W
        rw [h0]; exact continuousAt_const
      · exact (contDiffOn_D4_top hopen (hsm m.succ ν) m).continuousOn.continuousAt (hopen.mem_nhds hZ)
    have hF_eq : F = fun W =>
        mink5 0 0 * D5 0 (fun X => circularMixed f₁ f₂ k X 0 ν) W +
        mink5 1 1 * D5 1 (fun X => circularMixed f₁ f₂ k X 1 ν) W +
        mink5 2 2 * D5 2 (fun X => circularMixed f₁ f₂ k X 2 ν) W +
        mink5 3 3 * D5 3 (fun X => circularMixed f₁ f₂ k X 3 ν) W +
        mink5 4 4 * D5 4 (fun X => circularMixed f₁ f₂ k X 4 ν) W :=
      funext fun W => Fin.sum_univ_five _
    rw [hF_eq]
    exact ((((ha 0).add (ha 1)).add (ha 2)).add (ha 3)).add (ha 4)
  -- Approximate `Z` by off-axis points `seq n ∈ ext4 R₀` with `rad4 (seq n) ≥ rad4 Z`.
  let s0 : ℝ := if 0 ≤ Z 0 then 1 else -1
  let s2 : ℝ := if 0 ≤ Z 2 then 1 else -1
  let seq : ℕ → Vec4 := fun n =>
    Z + ((1 : ℝ) / ((n : ℝ) + 1)) • (s0 • e4 0 + s2 • e4 2)
  have hseq_tend : Tendsto seq atTop (𝓝 Z) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hsmul : Tendsto (fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 1)) • (s0 • e4 0 + s2 • e4 2))
        atTop (𝓝 ((0 : ℝ) • (s0 • e4 0 + s2 • e4 2))) := hinv.smul_const _
    simpa [seq] using tendsto_const_nhds.add hsmul
  have hF_zero : ∀ n : ℕ, F (seq n) = 0 := by
    intro n
    set ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have h0 : (seq n) 0 = Z 0 + ε * s0 := by
      simp [seq, ε, e4, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : (seq n) 1 = Z 1 := by
      simp [seq, e4, Pi.add_apply, Pi.smul_apply]
    have h2 : (seq n) 2 = Z 2 + ε * s2 := by
      simp [seq, ε, e4, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h3 : (seq n) 3 = Z 3 := by
      simp [seq, e4, Pi.add_apply, Pi.smul_apply]
    have hsq0 : Z 0 ^ 2 < (seq n 0) ^ 2 := by
      rw [h0]
      by_cases hz : 0 ≤ Z 0
      · have hs : s0 = 1 := by simp [s0, hz]
        rw [hs]; nlinarith
      · have hs : s0 = -1 := by simp [s0, hz]
        rw [hs]; nlinarith
    have hsq2 : Z 2 ^ 2 < (seq n 2) ^ 2 := by
      rw [h2]
      by_cases hz : 0 ≤ Z 2
      · have hs : s2 = 1 := by simp [s2, hz]
        rw [hs]; nlinarith
      · have hs : s2 = -1 := by simp [s2, hz]
        rw [hs]; nlinarith
    have hp_pos : 0 < Real.sqrt ((seq n 0) ^ 2 + (seq n 1) ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (Z 0), sq_nonneg (seq n 1)])
    have hq_pos : 0 < Real.sqrt ((seq n 2) ^ 2 + (seq n 3) ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (Z 2), sq_nonneg (seq n 3)])
    have hrad_ge : rad4 Z ≤ rad4 (seq n) := by
      unfold rad4
      refine Real.sqrt_le_sqrt ?_
      rw [Fin.sum_univ_four, Fin.sum_univ_four, h1, h3]
      linarith
    have hrad_pq : Real.sqrt (Real.sqrt ((seq n 0) ^ 2 + (seq n 1) ^ 2) ^ 2 +
        Real.sqrt ((seq n 2) ^ 2 + (seq n 3) ^ 2) ^ 2) = rad4 (seq n) := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      simp [rad4, Fin.sum_univ_four]; ring_nf
    have hmem : (Real.sqrt ((seq n 0) ^ 2 + (seq n 1) ^ 2),
        Real.sqrt ((seq n 2) ^ 2 + (seq n 3) ^ 2)) ∈
        {pq : ℝ × ℝ | 0 < pq.1 ∧ 0 < pq.2 ∧ R₀ < Real.sqrt (pq.1 ^ 2 + pq.2 ^ 2)} :=
      ⟨hp_pos, hq_pos, by rw [hrad_pq]; exact lt_of_lt_of_le hZ hrad_ge⟩
    exact circularMixed_div_zero hp_pos hq_pos
      ((hf₁_cd.differentiableOn (by simp) _ hmem).differentiableAt (hQ_open.mem_nhds hmem))
      ((hf₂_cd.differentiableOn (by simp) _ hmem).differentiableAt (hQ_open.mem_nhds hmem))
      ((hk_cd.differentiableOn (by simp) _ hmem).differentiableAt (hQ_open.mem_nhds hmem)) ν
  exact tendsto_nhds_unique (hF_cont.tendsto.comp hseq_tend)
    (tendsto_const_nhds.congr fun n => (hF_zero n).symm)

/-! ### Exact Nonlinear Ricci Expansion and Unconditional Vacuum Bootstrap -/

/-- Linearized Christoffel symbols at Minkowski `mink5`. -/
def linChristoffel5 (h : Vec4 → Mat5) (Z : Vec4) (a i j : Fin 5) : ℝ :=
  (1 / 2 : ℝ) * mink5 a a *
    (D5 i (fun W => h W j a) Z + D5 j (fun W => h W i a) Z - D5 a (fun W => h W i j) Z)

private theorem linRicci5_eq_linChristoffel {h : Vec4 → Mat5} {R₀ : ℝ}
    (hsm : ∀ a b : Fin 5, ContDiffOn ℝ ∞ (fun W => h W a b) (ext4 R₀))
    (hsymm : ∀ W ∈ ext4 R₀, ∀ a b : Fin 5, h W a b = h W b a)
    {Z : Vec4} (hZ : Z ∈ ext4 R₀) (i j : Fin 5) :
    linRicci5 h Z i j =
      ∑ a : Fin 5, (D5 a (fun W => linChristoffel5 h W a j i) Z -
        D5 j (fun W => linChristoffel5 h W a a i) Z) := by
  have hopen := isOpen_ext4 R₀
  have hcd_D5 : ∀ μ a b : Fin 5, ContDiffOn ℝ ∞ (D5 μ (fun X => h X a b)) (ext4 R₀) := fun μ a b => by
    refine Fin.cases ?_ (fun m => ?_) μ
    · have h0 : D5 0 (fun X => h X a b) = fun _ => 0 := funext fun W => D5_zero _ W
      rw [h0]; exact contDiffOn_const
    · exact contDiffOn_D4_top hopen (hsm a b) m
  have hdiff_D5 : ∀ μ a b : Fin 5, DifferentiableAt ℝ (D5 μ (fun X => h X a b)) Z := fun μ a b =>
    ((hcd_D5 μ a b).differentiableOn (by simp) Z hZ).differentiableAt (hopen.mem_nhds hZ)
  have hD5_add : ∀ (μ : Fin 5) (p q : Vec4 → ℝ),
      DifferentiableAt ℝ p Z → DifferentiableAt ℝ q Z →
      D5 μ (fun W => p W + q W) Z = D5 μ p Z + D5 μ q Z := fun μ p q hp hq => by
    refine Fin.cases (by simp [D5_zero]) (fun m => ?_) μ
    exact D4_add m hp hq
  have hD5_sub : ∀ (μ : Fin 5) (p q : Vec4 → ℝ),
      DifferentiableAt ℝ p Z → DifferentiableAt ℝ q Z →
      D5 μ (fun W => p W - q W) Z = D5 μ p Z - D5 μ q Z := fun μ p q hp hq => by
    refine Fin.cases (by simp [D5_zero]) (fun m => ?_) μ
    exact D4_sub m hp hq
  unfold linRicci5
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hterm1 : D5 a (fun W => linChristoffel5 h W a j i) Z =
      (1 / 2 : ℝ) * mink5 a a *
        (D5 a (fun W => D5 i (fun X => h X j a) W) Z +
         D5 a (fun W => D5 j (fun X => h X i a) W) Z -
         D5 a (fun W => D5 a (fun X => h X i j) W) Z) := by
    unfold linChristoffel5
    rw [D5_const_mul_uncond]
    congr 1
    have h1 := hD5_sub a (fun W => D5 j (fun X => h X i a) W + D5 i (fun X => h X j a) W)
      (fun W => D5 a (fun X => h X j i) W) ((hdiff_D5 j i a).add (hdiff_D5 i j a)) (hdiff_D5 a j i)
    have h2 := hD5_add a (fun W => D5 j (fun X => h X i a) W) (fun W => D5 i (fun X => h X j a) W)
      (hdiff_D5 j i a) (hdiff_D5 i j a)
    rw [h1, h2]
    have hji : D5 a (fun W => D5 a (fun X => h X j i) W) Z =
        D5 a (fun W => D5 a (fun X => h X i j) W) Z :=
      D5_congr_open a hZ fun W hW => D5_congr_open a hW fun X hX => hsymm X hX j i
    rw [hji]; ring
  have hterm2 : D5 j (fun W => linChristoffel5 h W a a i) Z =
      (1 / 2 : ℝ) * mink5 a a * D5 i (fun W => D5 j (fun X => h X a a) W) Z := by
    have heq : ∀ W ∈ ext4 R₀, linChristoffel5 h W a a i =
        (1 / 2 : ℝ) * mink5 a a * D5 i (fun X => h X a a) W := fun W hW => by
      unfold linChristoffel5
      have hai : D5 a (fun X => h X i a) W = D5 a (fun X => h X a i) W :=
        D5_congr_open a hW fun X hX => hsymm X hX i a
      rw [hai]; ring
    rw [D5_congr_open j hZ heq, D5_const_mul_uncond, D5_comm_of_contDiffOn (hsm a a) hZ j i]
  rw [hterm1, hterm2]; ring

/-- **Nonlinear Ricci Remainder Estimate**:
If `g_ev - η = O_∞(l^{-α})` and symmetric `h = O_∞(l^{-β})` (`1 ≤ R₀`, `0 < α ≤ β`),
then on a sufficiently far region `ext4 R₁`,
`ricci5 (g_ev + h) - ricci5 g_ev - linRicci5 h = O_∞(l^{-2 - α - β})`. -/
theorem ricci5_sub_linRicci5_decay {g_ev h : Vec4 → Mat5} {R₀ α β : ℝ}
    (hR₀ : 1 ≤ R₀) (hα : 0 < α) (hαβ : α ≤ β)
    (hev : ∀ i j : Fin 5, DecayInf (fun Z => g_ev Z i j - mink5 i j) R₀ α)
    (hh : ∀ i j : Fin 5, DecayInf (fun Z => h Z i j) R₀ β)
    (hsymm : ∀ W ∈ ext4 R₀, ∀ a b : Fin 5, h W a b = h W b a) :
    ∃ R₁ ≥ R₀, ∀ i j : Fin 5,
      DecayInf (fun Z => ricci5 (fun W => g_ev W + h W) Z i j -
        ricci5 g_ev Z i j - linRicci5 h Z i j) R₁ (2 + α + β) := by
  obtain ⟨R₁, hR₁_ge, _, hev_inv0, hg_inv0, hg_inv_mink, hinv_diff⟩ :=
    DecayInf.mat5_inv_sub hR₀ hα hαβ hev hh
  have hR₁_ge1 : 1 ≤ R₁ := hR₀.trans hR₁_ge
  have hR₁_pos : 0 < R₁ := by linarith
  have hev' : ∀ i j : Fin 5, DecayInf (fun Z => g_ev Z i j - mink5 i j) R₁ α :=
    fun i j => (hev i j).mono_R hR₁_ge
  have hh' : ∀ i j : Fin 5, DecayInf (fun Z => h Z i j) R₁ β :=
    fun i j => (hh i j).mono_R hR₁_ge
  have hD5_ev : ∀ μ i j : Fin 5, DecayInf (D5 μ (fun W => g_ev W i j)) R₁ (α + 1) := fun μ i j => by
    have heq : D5 μ (fun W => g_ev W i j) = D5 μ (fun W => g_ev W i j - mink5 i j) := by
      ext Z
      refine Fin.cases (by simp [D5_zero]) (fun m => ?_) μ
      rw [D5_succ, D5_succ]
      have h1 : (fun W => g_ev W i j - mink5 i j) = fun W => g_ev W i j + (-mink5 i j) := by
        ext W; ring
      rw [h1]
      by_cases hd : DifferentiableAt ℝ (fun W => g_ev W i j) Z
      · rw [D4_add m hd (differentiableAt_const _), D4_const, add_zero]
      · have hnd : ¬ DifferentiableAt ℝ (fun W => g_ev W i j + (-mink5 i j)) Z := by
          intro hadd
          have hsub := hadd.sub (differentiableAt_const (-mink5 i j))
          have heq2 : ((fun W => g_ev W i j + -mink5 i j) - fun _ => -mink5 i j) =
              fun W => g_ev W i j := by
            ext W; simp [Pi.sub_apply]
          rw [heq2] at hsub; exact hd hsub
        simp [D4, fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
    rw [heq]
    exact (hev' i j).D5_decay μ
  have hD5_h : ∀ μ i j : Fin 5, DecayInf (D5 μ (fun W => h W i j)) R₁ (β + 1) :=
    fun μ i j => (hh' i j).D5_decay μ
  -- Helper: bracket `B(F, Z, i, j, k) = D5 i F_{jk} + D5 j F_{ik} - D5 k F_{ij}`.
  let Bev : Fin 5 → Fin 5 → Fin 5 → Vec4 → ℝ := fun i j k Z =>
    D5 i (fun W => g_ev W j k) Z + D5 j (fun W => g_ev W i k) Z - D5 k (fun W => g_ev W i j) Z
  let Bh : Fin 5 → Fin 5 → Fin 5 → Vec4 → ℝ := fun i j k Z =>
    D5 i (fun W => h W j k) Z + D5 j (fun W => h W i k) Z - D5 k (fun W => h W i j) Z
  have hBev_dec : ∀ i j k, DecayInf (Bev i j k) R₁ (α + 1) := fun i j k =>
    ((hD5_ev i j k).add (hD5_ev j i k)).sub (hD5_ev k i j)
  have hBh_dec : ∀ i j k, DecayInf (Bh i j k) R₁ (β + 1) := fun i j k =>
    ((hD5_h i j k).add (hD5_h j i k)).sub (hD5_h k i j)
  have hD5_sum : ∀ μ i j : Fin 5, ∀ Z ∈ ext4 R₁,
      D5 μ (fun W => (g_ev W + h W) i j) Z =
        D5 μ (fun W => g_ev W i j) Z + D5 μ (fun W => h W i j) Z := fun μ i j Z hZ => by
    refine Fin.cases (by simp [D5_zero]) (fun m => ?_) μ
    rw [D5_succ, D5_succ, D5_succ]
    have hopen := isOpen_ext4 R₁
    have hcd_ev : ContDiffOn ℝ ∞ (fun W => g_ev W i j) (ext4 R₁) := by
      have : (fun W => g_ev W i j) = fun W => (g_ev W i j - mink5 i j) + mink5 i j := by ext W; ring
      rw [this]; exact (hev' i j).1.add contDiffOn_const
    exact D4_add m ((hcd_ev.differentiableOn (by simp) Z hZ).differentiableAt (hopen.mem_nhds hZ))
      (((hh' i j).1.differentiableOn (by simp) Z hZ).differentiableAt (hopen.mem_nhds hZ))
  -- Christoffel bounds: `Γ(g_ev) = O_∞(l^{-1-α})`, `Γ(g) - Γ(g_ev) = Γ_lin(h) + R_Γ`,
  -- with `Γ_lin(h) = O_∞(l^{-1-β})` and `R_Γ = O_∞(l^{-1-α-β})`.
  have hΓ_ev : ∀ a i j : Fin 5, DecayInf (fun Z => christoffel5 g_ev Z a i j) R₁ (α + 1) := fun a i j => by
    have heq : (fun Z => christoffel5 g_ev Z a i j) =
        fun Z => (1 / 2 : ℝ) * ∑ k : Fin 5, (g_ev Z)⁻¹ a k * Bev i j k Z := rfl
    rw [heq]
    refine (DecayInf.finset_sum Finset.univ fun k _ => ?_).const_mul _
    simpa [zero_add] using (hev_inv0 a k).mul hR₁_pos (hBev_dec i j k)
  have hΓ_lin : ∀ a i j : Fin 5, DecayInf (fun Z => linChristoffel5 h Z a i j) R₁ (β + 1) := fun a i j => by
    have heq : (fun Z => linChristoffel5 h Z a i j) =
        fun Z => ((1 / 2 : ℝ) * mink5 a a) * Bh i j a Z := rfl
    rw [heq]
    exact (hBh_dec i j a).const_mul _
  have hΓ_rem : ∀ a i j : Fin 5,
      DecayInf (fun Z => christoffel5 (fun W => g_ev W + h W) Z a i j -
        christoffel5 g_ev Z a i j - linChristoffel5 h Z a i j) R₁ (1 + α + β) := fun a i j => by
    have heq : ∀ Z ∈ ext4 R₁,
        christoffel5 (fun W => g_ev W + h W) Z a i j -
          christoffel5 g_ev Z a i j - linChristoffel5 h Z a i j =
        (1 / 2 : ℝ) * ∑ k : Fin 5,
          (((g_ev Z + h Z)⁻¹ a k - (g_ev Z)⁻¹ a k) * Bev i j k Z +
           ((g_ev Z + h Z)⁻¹ a k - mink5 a k) * Bh i j k Z) := fun Z hZ => by
      simp only [christoffel5, Coordinate.christoffel, linChristoffel5]
      have hB : ∀ k, D5 i (fun W => (g_ev W + h W) j k) Z + D5 j (fun W => (g_ev W + h W) i k) Z -
          D5 k (fun W => (g_ev W + h W) i j) Z = Bev i j k Z + Bh i j k Z := fun k => by
        simp only [Bev, Bh, hD5_sum _ _ _ Z hZ]; ring
      simp_rw [hB]
      have hlin_sum : mink5 a a * Bh i j a Z = ∑ k : Fin 5, mink5 a k * Bh i j k Z := by
        rw [Finset.sum_eq_single a]
        · intro k _ hka; simp [mink5_apply, hka.symm]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      have hlin_eq : (1 / 2 : ℝ) * mink5 a a *
          (D5 i (fun W => h W j a) Z + D5 j (fun W => h W i a) Z - D5 a (fun W => h W i j) Z) =
          (1 / 2 : ℝ) * ∑ k : Fin 5, mink5 a k * Bh i j k Z := by
        rw [← hlin_sum]; exact mul_assoc _ _ _
      rw [hlin_eq]
      rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    refine DecayInf.congr_open (fun Z hZ => (heq Z hZ).symm) ?_
    refine (DecayInf.finset_sum Finset.univ fun k _ => DecayInf.add ?_ ?_).const_mul _
    · have h1 := (hinv_diff a k).mul hR₁_pos (hBev_dec i j k)
      rwa [show β + (α + 1) = 1 + α + β by ring] at h1
    · have h2 := (hg_inv_mink a k).mul hR₁_pos (hBh_dec i j k)
      rwa [show α + (β + 1) = 1 + α + β by ring] at h2
  have hΔΓ : ∀ a i j : Fin 5,
      DecayInf (fun Z => christoffel5 (fun W => g_ev W + h W) Z a i j -
        christoffel5 g_ev Z a i j) R₁ (β + 1) := fun a i j => by
    have heq : (fun Z => christoffel5 (fun W => g_ev W + h W) Z a i j - christoffel5 g_ev Z a i j) =
        fun Z => (christoffel5 (fun W => g_ev W + h W) Z a i j - christoffel5 g_ev Z a i j -
          linChristoffel5 h Z a i j) + linChristoffel5 h Z a i j := by ext Z; ring
    rw [heq]
    exact ((hΓ_rem a i j).mono_exp hR₁_ge1 (by linarith)).add (hΓ_lin a i j)
  have hΓ_g : ∀ a i j : Fin 5,
      DecayInf (fun Z => christoffel5 (fun W => g_ev W + h W) Z a i j) R₁ (α + 1) := fun a i j => by
    have heq : (fun Z => christoffel5 (fun W => g_ev W + h W) Z a i j) =
        fun Z => christoffel5 g_ev Z a i j +
          (christoffel5 (fun W => g_ev W + h W) Z a i j - christoffel5 g_ev Z a i j) := by
      ext Z; ring
    rw [heq]
    exact (hΓ_ev a i j).add ((hΔΓ a i j).mono_exp hR₁_ge1 (by linarith))
  refine ⟨R₁, hR₁_ge, fun i j => ?_⟩
  have hopen := isOpen_ext4 R₁
  have hD5_sub_Γ : ∀ (μ : Fin 5) (p q r : Vec4 → ℝ),
      ContDiffOn ℝ ∞ p (ext4 R₁) → ContDiffOn ℝ ∞ q (ext4 R₁) → ContDiffOn ℝ ∞ r (ext4 R₁) →
      ∀ Z ∈ ext4 R₁, D5 μ p Z - D5 μ q Z - D5 μ r Z = D5 μ (fun W => p W - q W - r W) Z := by
    intro μ p q r hp hq hr Z hZ
    refine Fin.cases (by simp [D5_zero]) (fun m => ?_) μ
    rw [D5_succ, D5_succ, D5_succ, D5_succ]
    have hdp := (hp.differentiableOn (by simp) Z hZ).differentiableAt (hopen.mem_nhds hZ)
    have hdq := (hq.differentiableOn (by simp) Z hZ).differentiableAt (hopen.mem_nhds hZ)
    have hdr := (hr.differentiableOn (by simp) Z hZ).differentiableAt (hopen.mem_nhds hZ)
    have h1 := D4_sub m (f := fun W => p W - q W) (g := r) (hdp.sub hdq) hdr
    have h2 := D4_sub m hdp hdq
    rw [h1, h2]
  have hric_eq : ∀ Z ∈ ext4 R₁,
      ricci5 (fun W => g_ev W + h W) Z i j - ricci5 g_ev Z i j - linRicci5 h Z i j =
      ∑ a : Fin 5,
        (D5 a (fun W => christoffel5 (fun X => g_ev X + h X) W a j i -
            christoffel5 g_ev W a j i - linChristoffel5 h W a j i) Z -
         D5 j (fun W => christoffel5 (fun X => g_ev X + h X) W a a i -
            christoffel5 g_ev W a a i - linChristoffel5 h W a a i) Z +
         ∑ k : Fin 5,
           (((christoffel5 (fun X => g_ev X + h X) Z a a k - christoffel5 g_ev Z a a k) *
              christoffel5 (fun X => g_ev X + h X) Z k j i +
             christoffel5 g_ev Z a a k *
              (christoffel5 (fun X => g_ev X + h X) Z k j i - christoffel5 g_ev Z k j i)) -
            ((christoffel5 (fun X => g_ev X + h X) Z a j k - christoffel5 g_ev Z a j k) *
              christoffel5 (fun X => g_ev X + h X) Z k a i +
             christoffel5 g_ev Z a j k *
              (christoffel5 (fun X => g_ev X + h X) Z k a i - christoffel5 g_ev Z k a i)))) := by
    intro Z hZ
    rw [linRicci5_eq_linChristoffel (fun a b => (hh' a b).1)
      (fun W hW => hsymm W (lt_of_le_of_lt hR₁_ge hW)) hZ i j]
    simp only [ricci5, Coordinate.ricci, Coordinate.riemann]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hd1 := hD5_sub_Γ a _ _ _ (hΓ_g a j i).1 (hΓ_ev a j i).1 (hΓ_lin a j i).1 Z hZ
    have hd2 := hD5_sub_Γ j _ _ _ (hΓ_g a a i).1 (hΓ_ev a a i).1 (hΓ_lin a a i).1 Z hZ
    rw [← hd1, ← hd2]
    have hq : ∑ k : Fin 5, (christoffel5 (fun W => g_ev W + h W) Z a a k *
          christoffel5 (fun W => g_ev W + h W) Z k j i -
          christoffel5 (fun W => g_ev W + h W) Z a j k *
          christoffel5 (fun W => g_ev W + h W) Z k a i) -
        ∑ k : Fin 5, (christoffel5 g_ev Z a a k * christoffel5 g_ev Z k j i -
          christoffel5 g_ev Z a j k * christoffel5 g_ev Z k a i) =
        ∑ k : Fin 5,
          (((christoffel5 (fun X => g_ev X + h X) Z a a k - christoffel5 g_ev Z a a k) *
             christoffel5 (fun X => g_ev X + h X) Z k j i +
            christoffel5 g_ev Z a a k *
             (christoffel5 (fun X => g_ev X + h X) Z k j i - christoffel5 g_ev Z k j i)) -
           ((christoffel5 (fun X => g_ev X + h X) Z a j k - christoffel5 g_ev Z a j k) *
             christoffel5 (fun X => g_ev X + h X) Z k a i +
            christoffel5 g_ev Z a j k *
             (christoffel5 (fun X => g_ev X + h X) Z k a i - christoffel5 g_ev Z k a i))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    linarith
  refine DecayInf.congr_open (fun Z hZ => (hric_eq Z hZ).symm) ?_
  refine DecayInf.finset_sum Finset.univ fun a _ => DecayInf.add (DecayInf.sub ?_ ?_) ?_
  · have h1 := (hΓ_rem a j i).D5_decay a
    rwa [show 1 + α + β + 1 = 2 + α + β by ring] at h1
  · have h2 := (hΓ_rem a a i).D5_decay j
    rwa [show 1 + α + β + 1 = 2 + α + β by ring] at h2
  · refine DecayInf.finset_sum Finset.univ fun k _ => DecayInf.sub (DecayInf.add ?_ ?_) (DecayInf.add ?_ ?_)
    · have h1 := (hΔΓ a a k).mul hR₁_pos (hΓ_g k j i)
      rwa [show β + 1 + (α + 1) = 2 + α + β by ring] at h1
    · have h2 := (hΓ_ev a a k).mul hR₁_pos (hΔΓ k j i)
      rwa [show α + 1 + (β + 1) = 2 + α + β by ring] at h2
    · have h3 := (hΔΓ a j k).mul hR₁_pos (hΓ_g k a i)
      rwa [show β + 1 + (α + 1) = 2 + α + β by ring] at h3
    · have h4 := (hΓ_ev a j k).mul hR₁_pos (hΔΓ k a i)
      rwa [show α + 1 + (β + 1) = 2 + α + β by ring] at h4

/-- **Unconditional Elliptic Vacuum Bootstrap (`§10.2`, Eq. 10.3) for ANY `α > 0`**:
From a smooth stationary 5D vacuum metric `g : Vec4 → Mat5` on `ext4 R₀` (`R₀ ≥ 1`) with
differentiated asymptotic flatness `g - η = O_∞(l^{-α})` (`α > 0` arbitrary!),
circular mixed odd part `metricOdd g = circularMixed f₁ f₂ k`, and `ricci5 g = 0` on `ext4 R₀`,
unconditionally proves `metricOdd g = O_∞(l^{-b})` for **every** `0 < b < 3`! -/
theorem vacuum_circular_mixed_decay
    {g : Vec4 → Mat5} {f₁ f₂ k : ℝ → ℝ → ℝ} {R₀ α b : ℝ}
    (hR₀ : 1 ≤ R₀) (hα : 0 < α) (hb0 : 0 < b) (hb3 : b < 3)
    (hdec : ∀ i j : Fin 5, DecayInf (fun Z => g Z i j - mink5 i j) R₀ α)
    (hodd_eq : ∀ Z ∈ ext4 R₀, metricOdd g Z = circularMixed f₁ f₂ k Z)
    (hvac : ∀ Z ∈ ext4 R₀, ricci5 g Z = 0) :
    ∃ R_fin ≥ R₀, ∀ i j : Fin 5, DecayInf (fun Z => metricOdd g Z i j) R_fin b := by
  let g_ev : Vec4 → Mat5 := metricEven g
  let h : Vec4 → Mat5 := circularMixed f₁ f₂ k
  have hev_dec : ∀ i j : Fin 5, DecayInf (fun Z => g_ev Z i j - mink5 i j) R₀ α := fun i j => by
    have heq : (fun Z => g_ev Z i j - mink5 i j) =
        fun Z => metricEven (fun W => g W - mink5) Z i j := by
      ext Z
      have hm := congrFun (congrFun (metricEven_mink5 Z) i) j
      simp only [g_ev, metricEven, reflPull, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul] at hm ⊢
      have hsub : ∑ b : Bool × Bool × Bool, reflSign b i * reflSign b j * (g (reflVec b Z) i j - mink5 i j) =
          (∑ b : Bool × Bool × Bool, reflSign b i * reflSign b j * g (reflVec b Z) i j) -
          (∑ b : Bool × Bool × Bool, reflSign b i * reflSign b j * mink5 i j) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b _ => by ring
      rw [hsub]; linarith
    rw [heq]
    exact (hdec i j).metricEven_decay i j
  have hodd_dec0 : ∀ i j : Fin 5, DecayInf (fun Z => metricOdd g Z i j) R₀ α := fun i j => by
    have heq : (fun Z => metricOdd g Z i j) = fun Z => metricOdd (fun W => g W - mink5) Z i j := by
      ext Z
      have hm := congrFun (congrFun (metricOdd_mink5 Z) i) j
      have hme := congrFun (congrFun (metricEven_mink5 Z) i) j
      simp only [metricOdd, metricEven, reflPull, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.sum_apply, smul_eq_mul, Matrix.zero_apply] at hm hme ⊢
      have hsub : ∑ b : Bool × Bool × Bool, reflSign b i * reflSign b j * (g (reflVec b Z) i j - mink5 i j) =
          (∑ b : Bool × Bool × Bool, reflSign b i * reflSign b j * g (reflVec b Z) i j) -
          (∑ b : Bool × Bool × Bool, reflSign b i * reflSign b j * mink5 i j) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b _ => by ring
      rw [hsub]; linarith
    rw [heq]
    exact (hdec i j).metricOdd_decay i j
  have hh_dec0 : ∀ i j : Fin 5, DecayInf (fun Z => h Z i j) R₀ α := fun i j =>
    (hodd_dec0 i j).congr_open fun Z hZ => congrFun (congrFun (hodd_eq Z hZ) i) j
  by_cases hba : b ≤ α
  · exact ⟨R₀, le_rfl, fun i j => (hodd_dec0 i j).mono_exp hR₀ hba⟩
  · push Not at hba
    -- Run finite-step bootstrap for `h`, keeping `α ≤ β` at every step.
    have hstep_ge : ∀ (R β : ℝ), R₀ ≤ R → α ≤ β →
        (∀ i j : Fin 5, DecayInf (fun Z => h Z i j) R β) →
        ∃ R' ≥ R, ∀ i j : Fin 5, DecayInf (lap4 (fun Z => h Z i j)) R' (2 + α + β) := by
      intro R β hR_ge hαβ hh_dec
      have hR_ge1 : 1 ≤ R := hR₀.trans hR_ge
      obtain ⟨R₁, hR₁_ge, hrem⟩ := ricci5_sub_linRicci5_decay hR_ge1 hα hαβ
        (fun i j => (hev_dec i j).mono_R hR_ge) hh_dec
        (fun W _ a b => (congrFun (congrFun (circularMixed_symm f₁ f₂ k W) a) b).symm)
      have hR₁_R₀ : R₀ ≤ R₁ := hR_ge.trans hR₁_ge
      refine ⟨R₁, hR₁_ge, fun i j => ?_⟩
      let E : Vec4 → Mat5 := fun Z r c =>
        ricci5 (fun W => g_ev W + h W) Z r c - ricci5 g_ev Z r c - linRicci5 h Z r c
      let Lmat : Vec4 → Mat5 := fun W r c => linRicci5 h W r c
      let Δmat : Vec4 → Mat5 := fun W r c => lap4 (fun X => h X r c) W
      have hlap_eq : ∀ Z ∈ ext4 R₁, lap4 (fun X => h X i j) Z = 2 * metricOdd E Z i j := by
        intro Z hZ
        have hric_g_eq : ∀ W ∈ ext4 R₁, ricci5 (fun X => g_ev X + h X) W = 0 := fun W hW => by
          have hg_agree : ∀ X ∈ ext4 R₀, g_ev X + h X = g X := fun X hX => by
            change metricEven g X + circularMixed f₁ f₂ k X = g X
            rw [← hodd_eq X hX]; simp [metricOdd]
          have hchr_agree : ∀ X ∈ ext4 R₀, ∀ a r c,
              christoffel5 (fun Y => g_ev Y + h Y) X a r c = christoffel5 g X a r c := fun X hX a r c => by
            simp only [christoffel5, Coordinate.christoffel, hg_agree X hX]
            congr 1; refine Finset.sum_congr rfl fun m _ => ?_
            rw [D5_congr_open r hX (fun Y hY => congrFun (congrFun (hg_agree Y hY) c) m),
              D5_congr_open c hX (fun Y hY => congrFun (congrFun (hg_agree Y hY) r) m),
              D5_congr_open m hX (fun Y hY => congrFun (congrFun (hg_agree Y hY) r) c)]
          ext r c
          have hW0 : W ∈ ext4 R₀ := lt_of_le_of_lt hR₁_R₀ hW
          have hric_W : ricci5 (fun X => g_ev X + h X) W r c = ricci5 g W r c := by
            simp only [ricci5, Coordinate.ricci, Coordinate.riemann]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [D5_congr_open a hW0 (fun Y hY => hchr_agree Y hY a c r),
              D5_congr_open c hW0 (fun Y hY => hchr_agree Y hY a a r)]
            congr 1; refine Finset.sum_congr rfl fun m _ => ?_
            rw [hchr_agree W hW0 a a m, hchr_agree W hW0 m c r,
              hchr_agree W hW0 a c m, hchr_agree W hW0 m a r]
          rw [hric_W, hvac W hW0]
        have h1 : ∀ W ∈ ext4 R₁, E W i j = -ricci5 g_ev W i j - Lmat W i j := fun W hW => by
          have hz : ricci5 (fun X => g_ev X + h X) W i j = 0 := by rw [hric_g_eq W hW]; rfl
          change ricci5 (fun X => g_ev X + h X) W i j - ricci5 g_ev W i j - linRicci5 h W i j =
            -ricci5 g_ev W i j - linRicci5 h W i j
          rw [hz]; ring
        have hZ_refl : ∀ b : Bool × Bool × Bool, reflVec b Z ∈ ext4 R₁ := fun b => by
          show R₁ < rad4 (reflVec b Z); rwa [rad4_reflVec]
        have hodd_eval : ∀ F : Vec4 → Mat5, metricOdd F Z i j =
            F Z i j - (1 / 8 : ℝ) * ∑ b : Bool × Bool × Bool,
              reflSign b i * reflSign b j * F (reflVec b Z) i j := fun F => by
          simp [metricOdd, metricEven, reflPull, Matrix.sum_apply]
        have hodd_E : metricOdd E Z i j = -metricOdd Lmat Z i j := by
          have h2 : metricOdd E Z i j =
              -metricOdd (ricci5 g_ev) Z i j - metricOdd Lmat Z i j := by
            rw [hodd_eval E, hodd_eval (ricci5 g_ev), hodd_eval Lmat, h1 Z hZ]
            have hsum : ∑ b : Bool × Bool × Bool, reflSign b i * reflSign b j * E (reflVec b Z) i j =
                -(∑ b : Bool × Bool × Bool, reflSign b i * reflSign b j * ricci5 g_ev (reflVec b Z) i j) -
                (∑ b : Bool × Bool × Bool, reflSign b i * reflSign b j * Lmat (reflVec b Z) i j) := by
              rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [h1 _ (hZ_refl b)]; ring
            rw [hsum]; ring
          have hev_ric : metricOdd (ricci5 g_ev) Z = 0 :=
            metricOdd_ricci5_eq_zero_of_even (fun b => reflPull_metricEven b g) Z
          rw [h2, hev_ric]; simp
        have hlin_eq : ∀ W ∈ ext4 R₁, Lmat W i j = -(1 / 2 : ℝ) * Δmat W i j :=
          fun W hW => linRicci5_eq_neg_half_lap4_on (fun a b => (hh_dec0 a b).1)
            (fun X _ a b => (congrFun (congrFun (circularMixed_symm f₁ f₂ k X) a) b).symm)
            (fun X _ => circularMixed_trace_zero f₁ f₂ k X)
            (fun X hX ν => circularMixed_div_zero_on_ext4 (fun a b => (hh_dec0 a b).1) hX ν)
            (lt_of_le_of_lt hR₁_R₀ hW) i j
        have hodd_lin : metricOdd Lmat Z i j = -(1 / 2 : ℝ) * Δmat Z i j := by
          have h1' : metricOdd Lmat Z i j = -(1 / 2 : ℝ) * metricOdd Δmat Z i j := by
            rw [hodd_eval Lmat, hodd_eval Δmat, hlin_eq Z hZ]
            have hsum : ∑ b : Bool × Bool × Bool, reflSign b i * reflSign b j * Lmat (reflVec b Z) i j =
                -(1 / 2 : ℝ) * ∑ b : Bool × Bool × Bool,
                  reflSign b i * reflSign b j * Δmat (reflVec b Z) i j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [hlin_eq _ (hZ_refl b)]; ring
            rw [hsum]; ring
          rw [h1', metricOdd_lap4_eq_lap4 (fun a b => (hh_dec0 a b).1)
            (fun W _ => metricEven_circularMixed f₁ f₂ k W) (lt_of_le_of_lt hR₁_R₀ hZ) i j]
        rw [hodd_E, hodd_lin]; ring
      exact (((hrem i j).metricOdd_decay i j).const_mul 2).congr_open
        (fun Z hZ => (hlap_eq Z hZ).symm)
    -- Iterate the bootstrap in steps of `δ = α / 2`, maintaining `α ≤ β_k`.
    let δ : ℝ := α / 2
    have hδ : 0 < δ := half_pos hα
    have hiter : ∀ n : ℕ, ∃ R_n ≥ R₀, ∀ i j : Fin 5,
        DecayInf (fun Z => h Z i j) R_n (min (α + (n : ℝ) * δ) b) := by
      intro n
      induction n with
      | zero =>
        refine ⟨R₀, le_rfl, fun i j => ?_⟩
        simp only [Nat.cast_zero, zero_mul, add_zero, min_eq_left hba.le]
        exact hh_dec0 i j
      | succ m ih =>
        obtain ⟨R_m, hRm_ge, hdm⟩ := ih
        let β_m : ℝ := min (α + (m : ℝ) * δ) b
        have hβm_ge_α : α ≤ β_m := le_min (by linarith [mul_nonneg (Nat.cast_nonneg m) hδ.le]) hba.le
        have hβm_pos : 0 < β_m := lt_of_lt_of_le hα hβm_ge_α
        obtain ⟨R', hR'_ge, hlap⟩ := hstep_ge R_m β_m hRm_ge hβm_ge_α hdm
        have hR'_ge1 : 1 ≤ R' := (hR₀.trans hRm_ge).trans hR'_ge
        let β_next : ℝ := min (α + ((m + 1 : ℕ) : ℝ) * δ) b
        have hβnext_pos : 0 < β_next := lt_min (by positivity) hb0
        have hβnext_lt3 : β_next < 3 := lt_of_le_of_lt (min_le_right _ _) hb3
        have hβnext_lt_step : β_next < α + β_m := by
          rcases le_total (α + (m : ℝ) * δ) b with hle | hge
          · have h1 : β_next ≤ α + ((m + 1 : ℕ) : ℝ) * δ := min_le_left _ _
            rw [show β_m = α + (m : ℝ) * δ from min_eq_left hle]
            push_cast at h1; dsimp only [δ] at *; linarith
          · have h1 : β_next ≤ b := min_le_right _ _
            rw [show β_m = b from min_eq_right hge]; linarith
        refine ⟨R' + 1, by linarith, fun i j => ?_⟩
        obtain ⟨coord, hcoord⟩ := circularMixed_entry_odd f₁ f₂ k i j
        have hlap' : DecayInf (lap4 (fun Z => h Z i j)) R' (2 + (α + β_m)) := by
          simpa [add_assoc] using hlap i j
        exact odd_bootstrap_step hR'_ge1 hβm_pos hβnext_pos hβnext_lt_step hβnext_lt3
          ((hdm i j).mono_R hR'_ge) (fun Z _ => hcoord Z) hlap'
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - α) / δ)
    obtain ⟨R_N, hRN_ge, hdN⟩ := hiter N
    have hmin : min (α + (N : ℝ) * δ) b = b :=
      min_eq_right (by have := (div_lt_iff₀ hδ).mp hN; linarith)
    rw [hmin] at hdN
    exact ⟨R_N, hRN_ge, fun i j => (hdN i j).congr_open fun Z hZ =>
      congrFun (congrFun (hodd_eq Z (lt_of_le_of_lt hRN_ge hZ)).symm i) j⟩

/-- Concrete unconditional corollary at `b = 5 / 2` (`ε = 1 / 2 > 0`) for ANY `α > 0`. -/
theorem vacuum_circular_mixed_decay_five_halves
    {g : Vec4 → Mat5} {f₁ f₂ k : ℝ → ℝ → ℝ} {R₀ α : ℝ}
    (hR₀ : 1 ≤ R₀) (hα : 0 < α)
    (hdec : ∀ i j : Fin 5, DecayInf (fun Z => g Z i j - mink5 i j) R₀ α)
    (hodd_eq : ∀ Z ∈ ext4 R₀, metricOdd g Z = circularMixed f₁ f₂ k Z)
    (hvac : ∀ Z ∈ ext4 R₀, ricci5 g Z = 0) :
    ∃ R_fin ≥ R₀, ∀ i j : Fin 5, DecayInf (fun Z => metricOdd g Z i j) R_fin (5 / 2) :=
  vacuum_circular_mixed_decay hR₀ hα (by norm_num) (by norm_num) hdec hodd_eq hvac

/-! ### Derivative-Level Polar Axis Divisibility for `circularMixed` -/

/-- **Uniform Value and First-Derivative Bounds for `f₁, f₂, k` up to Both Axes**:
From `DecayInf (circularMixed f₁ f₂ k · i j) R₀ β` alone (`0 < R₀`), extracts exact
partial-derivative formulas and uniform bounds on `f₁, ∂_p f₁, ∂_q f₁`, `f₂, ∂_p f₂, ∂_q f₂`,
and `k, ∂_p k, ∂_q k` throughout `{0 < p, 0 < q₀, R₀ < √(p² + q₀²)}` without dividing by `p`
or `q₀`. -/
theorem circularMixed_polar_deriv_bounds {f₁ f₂ k : ℝ → ℝ → ℝ} {R₀ β : ℝ}
    (hdec : ∀ i j : Fin 5, DecayInf (fun Z => circularMixed f₁ f₂ k Z i j) R₀ β) :
    ∃ C ≥ 0, ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R₀ < Real.sqrt (p ^ 2 + q₀ ^ 2) →
      let l := Real.sqrt (p ^ 2 + q₀ ^ 2)
      let Z'' : Vec4 := ![0, p, 0, q₀]
      let df₁_p := D4 1 (D4 0 (fun W => circularMixed f₁ f₂ k W 0 2)) Z''
      let df₁_q := D4 3 (D4 0 (fun W => circularMixed f₁ f₂ k W 0 2)) Z''
      let df₂_p := D4 1 (D4 2 (fun W => circularMixed f₁ f₂ k W 0 4)) Z''
      let df₂_q := D4 3 (D4 2 (fun W => circularMixed f₁ f₂ k W 0 4)) Z''
      let dk_p := D4 1 (D4 2 (D4 0 (fun W => circularMixed f₁ f₂ k W 2 4))) Z''
      let dk_q := D4 3 (D4 2 (D4 0 (fun W => circularMixed f₁ f₂ k W 2 4))) Z''
      HasDerivAt (fun r => f₁ r q₀) df₁_p p ∧
      HasDerivAt (fun s => f₁ p s) df₁_q q₀ ∧
      HasDerivAt (fun r => f₂ r q₀) df₂_p p ∧
      HasDerivAt (fun s => f₂ p s) df₂_q q₀ ∧
      HasDerivAt (fun r => k r q₀) dk_p p ∧
      HasDerivAt (fun s => k p s) dk_q q₀ ∧
      |f₁ p q₀| ≤ C * l ^ (-β - 1) ∧
      |df₁_p| ≤ C * l ^ (-β - 2) ∧ |df₁_q| ≤ C * l ^ (-β - 2) ∧
      |f₂ p q₀| ≤ C * l ^ (-β - 1) ∧
      |df₂_p| ≤ C * l ^ (-β - 2) ∧ |df₂_q| ≤ C * l ^ (-β - 2) ∧
      |k p q₀| ≤ C * l ^ (-β - 2) ∧
      |dk_p| ≤ C * l ^ (-β - 3) ∧ |dk_q| ≤ C * l ^ (-β - 3) := by
  have hopen := isOpen_ext4 R₀
  have hsm : ∀ i j, ContDiffOn ℝ ∞ (fun Z => circularMixed f₁ f₂ k Z i j) (ext4 R₀) :=
    fun i j => (hdec i j).1
  have ⟨hf₁_cd, hf₂_cd, hk_cd⟩ := circularMixed_radial_contDiffOn hsm
  have hQ_open : IsOpen {pq : ℝ × ℝ | 0 < pq.1 ∧ 0 < pq.2 ∧ R₀ < Real.sqrt (pq.1 ^ 2 + pq.2 ^ 2)} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_const (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt)))
  -- Pointwise identities `f₁ r s = D4 0 (h · 0 2) ![0, r, 0, s]`, etc., on the open quadrant Q.
  have hval : ∀ r s : ℝ, 0 < r → 0 < s → R₀ < Real.sqrt (r ^ 2 + s ^ 2) →
      D4 0 (fun W => circularMixed f₁ f₂ k W 0 2) ![0, r, 0, s] = f₁ r s ∧
      D4 2 (fun W => circularMixed f₁ f₂ k W 0 4) ![0, r, 0, s] = f₂ r s ∧
      D4 2 (D4 0 (fun W => circularMixed f₁ f₂ k W 2 4)) ![0, r, 0, s] = k r s := by
    intro r s hr hs hl
    let Z'' : Vec4 := ![0, r, 0, s]
    have hradZ'' : rad4 Z'' = Real.sqrt (r ^ 2 + s ^ 2) := by
      simp [rad4, Z'', Fin.sum_univ_four]
    have hZ''_mem : Z'' ∈ ext4 R₀ := by show R₀ < rad4 Z''; rw [hradZ'']; exact hl
    have hmem_rs : (r, s) ∈ {pq : ℝ × ℝ | 0 < pq.1 ∧ 0 < pq.2 ∧ R₀ < Real.sqrt (pq.1 ^ 2 + pq.2 ^ 2)} :=
      ⟨hr, hs, hl⟩
    have hsqrt_r_cont : ContinuousAt (fun t : ℝ => Real.sqrt (t ^ 2 + r ^ 2)) 0 :=
      ((continuous_pow 2).add continuous_const).sqrt.continuousAt
    have hsqrt_s_cont : ContinuousAt (fun u : ℝ => Real.sqrt (u ^ 2 + s ^ 2)) 0 :=
      ((continuous_pow 2).add continuous_const).sqrt.continuousAt
    have hsqrt_r0 : Real.sqrt ((0 : ℝ) ^ 2 + r ^ 2) = r := by simp [Real.sqrt_sq hr.le]
    have hsqrt_s0 : Real.sqrt ((0 : ℝ) ^ 2 + s ^ 2) = s := by simp [Real.sqrt_sq hs.le]
    have hf₁_c : ContinuousAt (fun x => f₁ x s) r := by
      have hc := (hf₁_cd.continuousOn.continuousAt (hQ_open.mem_nhds hmem_rs))
      exact ContinuousAt.comp (g := fun pq : ℝ × ℝ => f₁ pq.1 pq.2) (f := fun x : ℝ => (x, s))
        hc (continuousAt_id.prodMk continuousAt_const)
    have hf₂_c : ContinuousAt (fun y => f₂ r y) s := by
      have hc := (hf₂_cd.continuousOn.continuousAt (hQ_open.mem_nhds hmem_rs))
      exact ContinuousAt.comp (g := fun pq : ℝ × ℝ => f₂ pq.1 pq.2) (f := fun y : ℝ => (r, y))
        hc (continuousAt_const.prodMk continuousAt_id)
    have hk_c2 : ContinuousAt (fun y => k r y) s := by
      have hc := (hk_cd.continuousOn.continuousAt (hQ_open.mem_nhds hmem_rs))
      exact ContinuousAt.comp (g := fun pq : ℝ × ℝ => k pq.1 pq.2) (f := fun y : ℝ => (r, y))
        hc (continuousAt_const.prodMk continuousAt_id)
    refine ⟨?_, ?_, ?_⟩
    · have hdiff := ((hsm 0 2).differentiableOn (by simp) Z'' hZ''_mem).differentiableAt (hopen.mem_nhds hZ''_mem)
      have hfun : (fun t : ℝ => circularMixed f₁ f₂ k (Z'' + t • e4 0) 0 2) =
          fun t => t * f₁ (Real.sqrt (t ^ 2 + r ^ 2)) s := by
        ext t
        simp [circularMixed, Z'', e4, Pi.add_apply, Pi.smul_apply, Real.sqrt_sq hs.le]
      have hgc : ContinuousAt (fun t : ℝ => f₁ (Real.sqrt (t ^ 2 + r ^ 2)) s) 0 :=
        ContinuousAt.comp (g := fun x => f₁ x s) (f := fun t => Real.sqrt (t ^ 2 + r ^ 2))
          (by rwa [hsqrt_r0]) hsqrt_r_cont
      have hd := hasDerivAt_id_mul_zero hgc
      rw [hsqrt_r0] at hd
      rw [D4_eq_deriv_line 0 hdiff, hfun]; exact hd.deriv
    · have hdiff := ((hsm 0 4).differentiableOn (by simp) Z'' hZ''_mem).differentiableAt (hopen.mem_nhds hZ''_mem)
      have hfun : (fun u : ℝ => circularMixed f₁ f₂ k (Z'' + u • e4 2) 0 4) =
          fun u => u * f₂ r (Real.sqrt (u ^ 2 + s ^ 2)) := by
        ext u
        simp [circularMixed, Z'', e4, Pi.add_apply, Pi.smul_apply, Real.sqrt_sq hr.le]
      have hgc : ContinuousAt (fun u : ℝ => f₂ r (Real.sqrt (u ^ 2 + s ^ 2))) 0 :=
        ContinuousAt.comp (g := fun y => f₂ r y) (f := fun u => Real.sqrt (u ^ 2 + s ^ 2))
          (by rwa [hsqrt_s0]) hsqrt_s_cont
      have hd := hasDerivAt_id_mul_zero hgc
      rw [hsqrt_s0] at hd
      rw [D4_eq_deriv_line 2 hdiff, hfun]; exact hd.deriv
    · have hsm_d0 := contDiffOn_D4_top hopen (hsm 2 4) 0
      have hdiff2 := (hsm_d0.differentiableOn (by simp) Z'' hZ''_mem).differentiableAt (hopen.mem_nhds hZ''_mem)
      have hinner : ∀ u : ℝ,
          D4 0 (fun X => circularMixed f₁ f₂ k X 2 4) (Z'' + u • e4 2) =
            u * k r (Real.sqrt (u ^ 2 + s ^ 2)) := by
        intro u
        have hsq_pos : 0 < Real.sqrt (u ^ 2 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hrad_u : rad4 (Z'' + u • e4 2) = Real.sqrt (r ^ 2 + u ^ 2 + s ^ 2) := by
          simp only [rad4, Z'', e4, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          congr 1; simp
        have hmem_u : Z'' + u • e4 2 ∈ ext4 R₀ := by
          show R₀ < rad4 (Z'' + u • e4 2); rw [hrad_u]
          exact lt_of_lt_of_le hl (Real.sqrt_le_sqrt (by nlinarith))
        have hdiff_u := ((hsm 2 4).differentiableOn (by simp) _ hmem_u).differentiableAt (hopen.mem_nhds hmem_u)
        have hfun : (fun t : ℝ => circularMixed f₁ f₂ k ((Z'' + u • e4 2) + t • e4 0) 2 4) =
            fun t => t * (u * k (Real.sqrt (t ^ 2 + r ^ 2)) (Real.sqrt (u ^ 2 + s ^ 2))) := by
          ext t
          simp only [circularMixed, Z'', e4, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          simp only [zero_add, mul_zero, add_zero, mul_one,
            show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 0 by decide,
            show (1 : Fin 4) ≠ 2 by decide, show (2 : Fin 4) ≠ 0 by decide,
            show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 2 by decide, ite_false, ite_true]
          ring
        have hmem_ru : (r, Real.sqrt (u ^ 2 + s ^ 2)) ∈
            {pq : ℝ × ℝ | 0 < pq.1 ∧ 0 < pq.2 ∧ R₀ < Real.sqrt (pq.1 ^ 2 + pq.2 ^ 2)} := by
          refine ⟨hr, hsq_pos, ?_⟩
          rw [Real.sq_sqrt (by positivity)]
          exact lt_of_lt_of_le hl (Real.sqrt_le_sqrt (by nlinarith))
        have hk_c1 : ContinuousAt (fun x => k x (Real.sqrt (u ^ 2 + s ^ 2))) r :=
          ContinuousAt.comp (g := fun pq : ℝ × ℝ => k pq.1 pq.2)
            (f := fun x : ℝ => (x, Real.sqrt (u ^ 2 + s ^ 2)))
            (hk_cd.continuousOn.continuousAt (hQ_open.mem_nhds hmem_ru))
            (continuousAt_id.prodMk continuousAt_const)
        have hgc : ContinuousAt
            (fun t : ℝ => u * k (Real.sqrt (t ^ 2 + r ^ 2)) (Real.sqrt (u ^ 2 + s ^ 2))) 0 :=
          continuousAt_const.mul
            (ContinuousAt.comp (g := fun x => k x (Real.sqrt (u ^ 2 + s ^ 2)))
              (f := fun t => Real.sqrt (t ^ 2 + r ^ 2))
              (by rwa [hsqrt_r0]) hsqrt_r_cont)
        have hd := hasDerivAt_id_mul_zero hgc
        rw [hsqrt_r0] at hd
        rw [D4_eq_deriv_line 0 hdiff_u, hfun]; exact hd.deriv
      have hfun2 : (fun u : ℝ => D4 0 (fun X => circularMixed f₁ f₂ k X 2 4) (Z'' + u • e4 2)) =
          fun u => u * k r (Real.sqrt (u ^ 2 + s ^ 2)) := funext hinner
      have hgc2 : ContinuousAt (fun u : ℝ => k r (Real.sqrt (u ^ 2 + s ^ 2))) 0 :=
        ContinuousAt.comp (g := fun y => k r y) (f := fun u => Real.sqrt (u ^ 2 + s ^ 2))
          (by rwa [hsqrt_s0]) hsqrt_s_cont
      have hd2 := hasDerivAt_id_mul_zero hgc2
      rw [hsqrt_s0] at hd2
      rw [D4_eq_deriv_line 2 hdiff2, hfun2]; exact hd2.deriv
  obtain ⟨C1, hC1, hb1⟩ := (hdec 0 2).2 [0]
  obtain ⟨C2, hC2, hb2⟩ := (hdec 0 2).2 [1, 0]
  obtain ⟨C3, hC3, hb3⟩ := (hdec 0 2).2 [3, 0]
  obtain ⟨C4, hC4, hb4⟩ := (hdec 0 4).2 [2]
  obtain ⟨C5, hC5, hb5⟩ := (hdec 0 4).2 [1, 2]
  obtain ⟨C6, hC6, hb6⟩ := (hdec 0 4).2 [3, 2]
  obtain ⟨C7, hC7, hb7⟩ := (hdec 2 4).2 [2, 0]
  obtain ⟨C8, hC8, hb8⟩ := (hdec 2 4).2 [1, 2, 0]
  obtain ⟨C9, hC9, hb9⟩ := (hdec 2 4).2 [3, 2, 0]
  let C : ℝ := max (max (max C1 C2) (max C3 C4)) (max (max C5 C6) (max C7 (max C8 C9)))
  have hC_nn : 0 ≤ C := le_trans hC1 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
  refine ⟨C, hC_nn, fun p q₀ hp hq hl => ?_⟩
  set Z'' : Vec4 := ![0, p, 0, q₀]
  have hradZ'' : rad4 Z'' = Real.sqrt (p ^ 2 + q₀ ^ 2) := by
    simp [rad4, Z'', Fin.sum_univ_four]
  have hZ''_mem : Z'' ∈ ext4 R₀ := by show R₀ < rad4 Z''; rw [hradZ'']; exact hl
  have hmem_pq : (p, q₀) ∈ {pq : ℝ × ℝ | 0 < pq.1 ∧ 0 < pq.2 ∧ R₀ < Real.sqrt (pq.1 ^ 2 + pq.2 ^ 2)} :=
    ⟨hp, hq, hl⟩
  -- Helper: differentiating `F ![0, r, 0, q₀]` in `r` at `p` gives `D4 1 F Z''`,
  -- and `F ![0, p, 0, s]` in `s` at `q₀` gives `D4 3 F Z''`.
  have hderiv_1 : ∀ (F : Vec4 → ℝ) (g1 : ℝ → ℝ), DifferentiableAt ℝ F Z'' →
      (∀ᶠ r in 𝓝 p, g1 r = F ![0, r, 0, q₀]) →
      HasDerivAt g1 (D4 1 F Z'') p := fun F g1 hF hev => by
    have hline : HasDerivAt (fun r : ℝ => (![0, r, 0, q₀] : Vec4)) (e4 1) p := by
      have h1 : (fun r : ℝ => (![0, r, 0, q₀] : Vec4)) = fun r => Z'' + (r - p) • e4 1 := by
        ext r i; fin_cases i <;> simp [Z'', e4]
      rw [h1]
      simpa using ((hasDerivAt_id p).sub_const p).smul_const (e4 1) |>.const_add Z''
    have hcomp : HasDerivAt (fun r => F ![0, r, 0, q₀]) (D4 1 F Z'') p :=
      hF.hasFDerivAt.comp_hasDerivAt p hline
    exact hcomp.congr_of_eventuallyEq hev
  have hderiv_3 : ∀ (F : Vec4 → ℝ) (g2 : ℝ → ℝ), DifferentiableAt ℝ F Z'' →
      (∀ᶠ s in 𝓝 q₀, g2 s = F ![0, p, 0, s]) →
      HasDerivAt g2 (D4 3 F Z'') q₀ := fun F g2 hF hev => by
    have hline : HasDerivAt (fun s : ℝ => (![0, p, 0, s] : Vec4)) (e4 3) q₀ := by
      have h1 : (fun s : ℝ => (![0, p, 0, s] : Vec4)) = fun s => Z'' + (s - q₀) • e4 3 := by
        ext s i; fin_cases i <;> simp [Z'', e4]
      rw [h1]
      simpa using ((hasDerivAt_id q₀).sub_const q₀).smul_const (e4 3) |>.const_add Z''
    have hcomp : HasDerivAt (fun s => F ![0, p, 0, s]) (D4 3 F Z'') q₀ :=
      hF.hasFDerivAt.comp_hasDerivAt q₀ hline
    exact hcomp.congr_of_eventuallyEq hev
  have hev_p : ∀ᶠ r in 𝓝 p, 0 < r ∧ 0 < q₀ ∧ R₀ < Real.sqrt (r ^ 2 + q₀ ^ 2) := by
    have hc : ContinuousAt (fun r : ℝ => (r, q₀)) p := continuousAt_id.prodMk continuousAt_const
    exact hc.preimage_mem_nhds (hQ_open.mem_nhds hmem_pq)
  have hev_q : ∀ᶠ s in 𝓝 q₀, 0 < p ∧ 0 < s ∧ R₀ < Real.sqrt (p ^ 2 + s ^ 2) := by
    have hc : ContinuousAt (fun s : ℝ => (p, s)) q₀ := continuousAt_const.prodMk continuousAt_id
    exact hc.preimage_mem_nhds (hQ_open.mem_nhds hmem_pq)
  have hdiff_02 : DifferentiableAt ℝ (D4 0 (fun W => circularMixed f₁ f₂ k W 0 2)) Z'' :=
    ((contDiffOn_D4_top hopen (hsm 0 2) 0).differentiableOn (by simp) Z'' hZ''_mem).differentiableAt
      (hopen.mem_nhds hZ''_mem)
  have hdiff_04 : DifferentiableAt ℝ (D4 2 (fun W => circularMixed f₁ f₂ k W 0 4)) Z'' :=
    ((contDiffOn_D4_top hopen (hsm 0 4) 2).differentiableOn (by simp) Z'' hZ''_mem).differentiableAt
      (hopen.mem_nhds hZ''_mem)
  have hdiff_24 : DifferentiableAt ℝ (D4 2 (D4 0 (fun W => circularMixed f₁ f₂ k W 2 4))) Z'' :=
    ((contDiffOn_D4_top hopen (contDiffOn_D4_top hopen (hsm 2 4) 0) 2).differentiableOn
      (by simp) Z'' hZ''_mem).differentiableAt (hopen.mem_nhds hZ''_mem)
  have ⟨hv1, hv2, hv3⟩ := hval p q₀ hp hq hl
  have hC1_le : C1 ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hC2_le : C2 ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hC3_le : C3 ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hC4_le : C4 ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hC5_le : C5 ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hC6_le : C6 ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hC7_le : C7 ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hC8_le : C8 ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC9_le : C9 ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨hderiv_1 _ _ hdiff_02 (hev_p.mono fun r hr => (hval r q₀ hr.1 hr.2.1 hr.2.2).1.symm),
    hderiv_3 _ _ hdiff_02 (hev_q.mono fun s hs => (hval p s hs.1 hs.2.1 hs.2.2).1.symm),
    hderiv_1 _ _ hdiff_04 (hev_p.mono fun r hr => (hval r q₀ hr.1 hr.2.1 hr.2.2).2.1.symm),
    hderiv_3 _ _ hdiff_04 (hev_q.mono fun s hs => (hval p s hs.1 hs.2.1 hs.2.2).2.1.symm),
    hderiv_1 _ _ hdiff_24 (hev_p.mono fun r hr => (hval r q₀ hr.1 hr.2.1 hr.2.2).2.2.symm),
    hderiv_3 _ _ hdiff_24 (hev_q.mono fun s hs => (hval p s hs.1 hs.2.1 hs.2.2).2.2.symm),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hv1]
    have h := hb1 Z'' hZ''_mem
    simp only [partialIter, List.length_singleton, Nat.cast_one, hradZ''] at h
    exact h.trans (mul_le_mul_of_nonneg_right hC1_le (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
  · have h := hb2 Z'' hZ''_mem
    simp only [partialIter, List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one,
      zero_add, hradZ''] at h
    have he : -β - (1 + 1 : ℝ) = -β - 2 := by ring
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_right hC2_le (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
  · have h := hb3 Z'' hZ''_mem
    simp only [partialIter, List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one,
      zero_add, hradZ''] at h
    have he : -β - (1 + 1 : ℝ) = -β - 2 := by ring
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_right hC3_le (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
  · rw [← hv2]
    have h := hb4 Z'' hZ''_mem
    simp only [partialIter, List.length_singleton, Nat.cast_one, hradZ''] at h
    exact h.trans (mul_le_mul_of_nonneg_right hC4_le (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
  · have h := hb5 Z'' hZ''_mem
    simp only [partialIter, List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one,
      zero_add, hradZ''] at h
    have he : -β - (1 + 1 : ℝ) = -β - 2 := by ring
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_right hC5_le (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
  · have h := hb6 Z'' hZ''_mem
    simp only [partialIter, List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one,
      zero_add, hradZ''] at h
    have he : -β - (1 + 1 : ℝ) = -β - 2 := by ring
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_right hC6_le (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
  · rw [← hv3]
    have h := hb7 Z'' hZ''_mem
    simp only [partialIter, List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one,
      zero_add, hradZ''] at h
    have he : -β - (1 + 1 : ℝ) = -β - 2 := by ring
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_right hC7_le (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
  · have h := hb8 Z'' hZ''_mem
    simp only [partialIter, List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one,
      zero_add, hradZ''] at h
    have he : -β - (1 + 1 + 1 : ℝ) = -β - 3 := by ring
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_right hC8_le (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
  · have h := hb9 Z'' hZ''_mem
    simp only [partialIter, List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one,
      zero_add, hradZ''] at h
    have he : -β - (1 + 1 + 1 : ℝ) = -β - 3 := by ring
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_right hC9_le (Real.rpow_nonneg (Real.sqrt_nonneg _) _))

end

end TruthMines.Results.VacuumBlackLensNonexistence.Asymptotics
