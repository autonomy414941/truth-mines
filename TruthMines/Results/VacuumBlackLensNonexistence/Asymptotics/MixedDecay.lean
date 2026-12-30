module

public import TruthMines.Results.VacuumBlackLensNonexistence.Asymptotics.Decay
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvature
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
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

end

end TruthMines.Results.VacuumBlackLensNonexistence.Asymptotics
