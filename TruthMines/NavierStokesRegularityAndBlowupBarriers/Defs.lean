import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Foundational Structures for Navier–Stokes Regularity Criteria and Blow-Up Barriers

Pure-kernel Lean 4 definitions and core algebraic/differential identities unifying three coupled
fronts in the three-dimensional incompressible Navier–Stokes regularity and singularity problem
(disjoint from `TruthMines.NavierStokes3DOrbitAndAPosteriori`, which treats octahedral Fourier
orbits, Condition (42) restarting, and discretely self-similar `L²` profiles):

1. **Lacunary Obukhov Dyadic Shell-Model Dynamics** (Stan Palasek, *Finite-time blow-up in an
   elementary model of the 3D Navier–Stokes equations*, `arXiv:2605.13827v1`, May 2026):
   general strictly increasing frequency scales `ScaleSequence`, double-exponential frequency
   scales `N_k = N₀^(b^k)`, Besov-type shell spaces `𝒞^s`, physical `L²`-shell and rescaled
   `L^∞`-vorticity Galerkin ODE systems, exact rescaling equivalence `X_k = N_k^(-α) x_k`, and
   exact telescoping cancellation of the nonlinear energy flux for all cutoffs `K ∈ ℕ`.
2. **Axisymmetric Swirl Circulation, Truncated Near-Axis Hardy–Trace Parameters, and `(J, Ω)`
   Coupled Energy Absorption** (Stan Palasek, *A logarithmic regularity criterion for the
   axisymmetric Navier–Stokes equations*, `arXiv:2610.29012v1`, October 2026):
   scale-invariance of circulation `Γ = r u^θ`, near-axis Hardy and cylindrical-trace scale
   parameters `L(ε, S) = ε (1 + S)²` and `Σ(ε, S) = ε (1 + S)^(1/2)`, and the maximal admissible
   logarithmic scale window `S_*(ε) = c₀^(1/5) ε^(-4/5) - 1` yielding the `k = 5 / 4` threshold.
3. **Cartesian Incompressibility, Parabolic Navier–Stokes Scaling, Prodi–Serrin–Ladyzhenskaya
   (`2 / p + 3 / q = 1`) Exponents, and Anisotropic Concentrating Core Kinematics**
   (Leray 1934; Prodi 1959; Serrin 1962; Ladyzhenskaya 1967; Beale–Kato–Majda 1984;
   Newton–Gibbon–Sreenivasan `arXiv:2612.09131v1`, December 2026).
-/

set_option autoImplicit false

namespace TruthMines.NavierStokesRegularityAndBlowupBarriers

open scoped BigOperators

/-! ## Section 1: Three-dimensional vector fields, parabolic scaling, and circulation -/

/-- Three-dimensional Cartesian velocity or vorticity vector `(v₀, v₁, v₂) ∈ ℝ³`. -/
abbrev VecThree := Fin 3 → ℝ

/-- Euclidean squared magnitude `v₀² + v₁² + v₂²` of a vector in `ℝ³`. -/
def vecNormSq (v : VecThree) : ℝ :=
  (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2

theorem vecNormSq_nonneg (v : VecThree) : 0 ≤ vecNormSq v := by
  unfold vecNormSq
  positivity

theorem vecNormSq_eq_zero_iff (v : VecThree) :
    vecNormSq v = 0 ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
  unfold vecNormSq
  constructor
  · intro h
    have h0 : (v 0) ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h1 : (v 1) ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : (v 2) ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    exact ⟨sq_eq_zero_iff.mp h0, sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2⟩
  · rintro ⟨h0, h1, h2⟩
    simp [h0, h1, h2]

/-- Pointwise Cartesian divergence-free predicate `∂_x u₀ + ∂_y u₁ + ∂_z u₂ = 0` at `(x, y, z)`,
expressed directly via genuine `HasDerivAt` partial derivatives along the three coordinate axes. -/
def IsCartesianDivergenceFreeAt (u : ℝ → ℝ → ℝ → VecThree) (x y z : ℝ) : Prop :=
  ∃ dx dy dz : ℝ,
    HasDerivAt (fun x' => u x' y z 0) dx x ∧
    HasDerivAt (fun y' => u x y' z 1) dy y ∧
    HasDerivAt (fun z' => u x y z' 2) dz z ∧
    dx + dy + dz = 0

/-- Global pointwise incompressibility `∇ · u = 0` across all `(x, y, z) ∈ ℝ³`. -/
def IsCartesianDivergenceFree (u : ℝ → ℝ → ℝ → VecThree) : Prop :=
  ∀ x y z : ℝ, IsCartesianDivergenceFreeAt u x y z

/-- Parabolic Navier–Stokes velocity rescaling `u_λ(t, x, y, z) = λ u(λ² t, λ x, λ y, λ z)`. -/
def navierStokesVelocityScale (lam : ℝ) (u : ℝ → ℝ → ℝ → ℝ → VecThree)
    (t x y z : ℝ) : VecThree :=
  fun i => lam * u (lam ^ 2 * t) (lam * x) (lam * y) (lam * z) i

/-- Parabolic Navier–Stokes pressure rescaling `p_λ(t, x, y, z) = λ² p(λ² t, λ x, λ y, λ z)`. -/
def navierStokesPressureScale (lam : ℝ) (p : ℝ → ℝ → ℝ → ℝ → ℝ)
    (t x y z : ℝ) : ℝ :=
  lam ^ 2 * p (lam ^ 2 * t) (lam * x) (lam * y) (lam * z)

/-- Parabolic rescaling preserves exact pointwise Cartesian incompressibility `∇ · u_λ = 0`
at every spacetime point `(t, x, y, z)`. -/
theorem navierStokesVelocityScale_divergenceFree (lam : ℝ)
    (u : ℝ → ℝ → ℝ → ℝ → VecThree) (t : ℝ)
    (hdiv : IsCartesianDivergenceFree (u (lam ^ 2 * t))) :
    IsCartesianDivergenceFree (navierStokesVelocityScale lam u t) := by
  intro x y z
  rcases hdiv (lam * x) (lam * y) (lam * z) with ⟨dx, dy, dz, hdx, hdy, hdz, hsum⟩
  refine ⟨lam ^ 2 * dx, lam ^ 2 * dy, lam ^ 2 * dz, ?_, ?_, ?_, ?_⟩
  · have hc : HasDerivAt (fun x' : ℝ => lam * x') lam x := by
      simpa using (hasDerivAt_id x).const_mul lam
    have hcomp := hdx.comp x hc
    have hmul := hcomp.const_mul lam
    convert hmul using 1
    · rfl
    · ring
  · have hc : HasDerivAt (fun y' : ℝ => lam * y') lam y := by
      simpa using (hasDerivAt_id y).const_mul lam
    have hcomp := hdy.comp y hc
    have hmul := hcomp.const_mul lam
    convert hmul using 1
    · rfl
    · ring
  · have hc : HasDerivAt (fun z' : ℝ => lam * z') lam z := by
      simpa using (hasDerivAt_id z).const_mul lam
    have hcomp := hdz.comp z hc
    have hmul := hcomp.const_mul lam
    convert hmul using 1
    · rfl
    · ring
  · calc lam ^ 2 * dx + lam ^ 2 * dy + lam ^ 2 * dz
        = lam ^ 2 * (dx + dy + dz) := by ring
      _ = 0 := by rw [hsum, mul_zero]

/-- Axisymmetric swirl circulation `Γ(t, r, z) = r · u^θ(t, r, z)` around the symmetry axis. -/
def axisymmetricCirculation (uTheta : ℝ → ℝ → ℝ → ℝ) (t r z : ℝ) : ℝ :=
  r * uTheta t r z

/-- Parabolic Navier–Stokes rescaling of the azimuthal swirl velocity
`u^θ_λ(t, r, z) = λ u^θ(λ² t, λ r, λ z)`. -/
def axisymmetricSwirlScale (lam : ℝ) (uTheta : ℝ → ℝ → ℝ → ℝ) (t r z : ℝ) : ℝ :=
  lam * uTheta (lam ^ 2 * t) (lam * r) (lam * z)

/-- **Critical Scale Invariance of Axisymmetric Circulation** (`arXiv:2610.29012v1` §1):
Under parabolic Navier–Stokes scaling `u^θ_λ(t, r, z) = λ u^θ(λ² t, λ r, λ z)`, the circulation
`Γ_λ(t, r, z) = r u^θ_λ(t, r, z)` equals `Γ(λ² t, λ r, λ z)` with exponent zero in `λ`, so
`‖Γ‖_{L^∞}` is strictly scaling-critical. -/
theorem axisymmetricCirculation_scale_invariant (lam : ℝ) (uTheta : ℝ → ℝ → ℝ → ℝ)
    (t r z : ℝ) :
    axisymmetricCirculation (axisymmetricSwirlScale lam uTheta) t r z =
      axisymmetricCirculation uTheta (lam ^ 2 * t) (lam * r) (lam * z) := by
  unfold axisymmetricCirculation axisymmetricSwirlScale
  ring

/-! ## Section 2: Prodi–Serrin–Ladyzhenskaya scaling-critical pairs (`2 / p + 3 / q = 1`) -/

/-- Interior Prodi–Serrin–Ladyzhenskaya scaling-critical exponent pair `(p, q)` on `(0, T) × ℝ³`
satisfying `2 < p`, `3 < q`, and `2 / p + 3 / q = 1`. -/
def IsProdiSerrinPair (p q : ℝ) : Prop :=
  2 < p ∧ 3 < q ∧ 2 / p + 3 / q = 1

theorem IsProdiSerrinPair.time_exponent_eq {p q : ℝ} (hpq : IsProdiSerrinPair p q) :
    p = 2 * q / (q - 3) := by
  rcases hpq with ⟨hp, hq, hrel⟩
  have hp0 : p ≠ 0 := by linarith
  have hq0 : q ≠ 0 := by linarith
  have hq3 : q - 3 ≠ 0 := by linarith
  have h1 : 2 * q + 3 * p = p * q := by
    field_simp [hp0, hq0] at hrel
    linarith
  have h2 : p * (q - 3) = 2 * q := by linarith
  exact (eq_div_iff hq3).mpr h2

theorem IsProdiSerrinPair.space_exponent_eq {p q : ℝ} (hpq : IsProdiSerrinPair p q) :
    q = 3 * p / (p - 2) := by
  rcases hpq with ⟨hp, hq, hrel⟩
  have hp0 : p ≠ 0 := by linarith
  have hq0 : q ≠ 0 := by linarith
  have hp2 : p - 2 ≠ 0 := by linarith
  have h1 : 2 * q + 3 * p = p * q := by
    field_simp [hp0, hq0] at hrel
    linarith
  have h2 : q * (p - 2) = 3 * p := by linarith
  exact (eq_div_iff hp2).mpr h2

theorem isProdiSerrinPair_of_space_gt_three {q : ℝ} (hq : 3 < q) :
    IsProdiSerrinPair (2 * q / (q - 3)) q := by
  have hq3 : 0 < q - 3 := by linarith
  have hq0 : 0 < q := by linarith
  refine ⟨?_, hq, ?_⟩
  · rw [lt_div_iff₀ hq3]
    linarith
  · field_simp [hq3.ne', hq0.ne']
    ring

/-! ## Section 3: Lacunary Obukhov dyadic shell system (`arXiv:2605.13827v1`) -/

/-- Strictly increasing frequency scale sequence `1 < N₀ < N₁ < N₂ < ⋯` for general lacunary
Obukhov shell models (`arXiv:2605.13827v1` §1.2, Eq. (2)). -/
structure ScaleSequence where
  N : ℕ → ℝ
  one_lt_zero : 1 < N 0
  strictMono : StrictMono N

theorem ScaleSequence.one_lt (S : ScaleSequence) (k : ℕ) : 1 < S.N k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact S.one_lt_zero
  · exact lt_trans S.one_lt_zero (S.strictMono hk)

theorem ScaleSequence.pos (S : ScaleSequence) (k : ℕ) : 0 < S.N k :=
  lt_trans zero_lt_one (S.one_lt k)

theorem ScaleSequence.le_succ (S : ScaleSequence) (k : ℕ) : S.N k ≤ S.N (k + 1) :=
  le_of_lt (S.strictMono (Nat.lt_succ_self k))

/-- Double-exponential frequency sequence `N_k = N₀^(b^k)` (`N₀ > 1`, `b > 1`) introduced by
Palasek (`arXiv:2605.13827v1` Eq. (3)) to separate triad scales and suppress high-high-low backflow. -/
noncomputable def doubleExpScaleFn (N₀ b : ℝ) (k : ℕ) : ℝ :=
  N₀ ^ (b ^ k)

theorem doubleExpScaleFn_one_lt {N₀ b : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (k : ℕ) :
    1 < doubleExpScaleFn N₀ b k := by
  unfold doubleExpScaleFn
  exact Real.one_lt_rpow hN₀ (pow_pos (lt_trans zero_lt_one hb) k)

theorem doubleExpScaleFn_strictMono {N₀ b : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) :
    StrictMono (doubleExpScaleFn N₀ b) := by
  intro j k hjk
  unfold doubleExpScaleFn
  exact Real.rpow_lt_rpow_of_exponent_lt hN₀ (pow_lt_pow_right₀ hb hjk)

/-- Double-exponential `ScaleSequence` constructor for `N₀ > 1` and `b > 1`. -/
noncomputable def doubleExpScale (N₀ b : ℝ) (hN₀ : 1 < N₀) (hb : 1 < b) : ScaleSequence where
  N := doubleExpScaleFn N₀ b
  one_lt_zero := doubleExpScaleFn_one_lt hN₀ hb 0
  strictMono := doubleExpScaleFn_strictMono hN₀ hb

/-- Exact super-exponential ratio identity `N_{k+1} / N_k = N_k^(b - 1)` for `N_k = N₀^(b^k)`. -/
theorem doubleExpScale_ratio_eq {N₀ b : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (k : ℕ) :
    (doubleExpScale N₀ b hN₀ hb).N (k + 1) / (doubleExpScale N₀ b hN₀ hb).N k =
      ((doubleExpScale N₀ b hN₀ hb).N k) ^ (b - 1) := by
  have hNpos : 0 < N₀ := lt_trans zero_lt_one hN₀
  change N₀ ^ (b ^ (k + 1)) / N₀ ^ (b ^ k) = (N₀ ^ (b ^ k)) ^ (b - 1)
  rw [← Real.rpow_sub hNpos, ← Real.rpow_mul hNpos.le]
  congr 1
  rw [pow_succ]
  ring

/-- `k`-th shell Besov weight `N_k^s |X_k|` (`arXiv:2605.13827v1` Definition 1.1). -/
noncomputable def shellBesovTerm (S : ScaleSequence) (s : ℝ) (X : ℕ → ℝ) (k : ℕ) : ℝ :=
  (S.N k) ^ s * |X k|

/-- Membership in the Besov-type shell space `𝒞^s = {X : sup_{k ≥ 0} N_k^s |X_k| < ∞}`. -/
def InShellBesov (S : ScaleSequence) (s : ℝ) (X : ℕ → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, shellBesovTerm S s X k ≤ M

/-- Membership in the smooth Fréchet shell space `𝒞^∞ = ⋂_{s > 0} 𝒞^s`. -/
def InShellSmooth (S : ScaleSequence) (X : ℕ → ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → InShellBesov S s X

/-- Truncated kinetic energy `e_K(X) = (1 / 2) ∑_{k=0}^K X_k²` of the `L²`-scaled shell modes. -/
noncomputable def shellEnergy (K : ℕ) (X : ℕ → ℝ) : ℝ :=
  ((1 : ℝ) / 2) * ∑ k ∈ Finset.range (K + 1), (X k) ^ 2

/-- Truncated enstrophy dissipation rate `∑_{k=0}^K N_k² X_k²`. -/
noncomputable def shellEnstrophy (S : ScaleSequence) (K : ℕ) (X : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), (S.N k) ^ 2 * (X k) ^ 2

/-- Dimensionless high-high-low suppression parameter `δ_k = (N_k / N_{k+1})^(2 α)`
in the vorticity-rescaled Obukhov system (`arXiv:2605.13827v1` Eq. (8)). -/
noncomputable def obukhovDelta (S : ScaleSequence) (α : ℝ) (k : ℕ) : ℝ :=
  (S.N k / S.N (k + 1)) ^ (2 * α)

theorem obukhovDelta_pos (S : ScaleSequence) (α : ℝ) (k : ℕ) :
    0 < obukhovDelta S α k := by
  unfold obukhovDelta
  exact Real.rpow_pos_of_pos (div_pos (S.pos k) (S.pos (k + 1))) (2 * α)

/-- Exact energy-conservation recurrence `δ_k N_k^(-2 α) = N_{k+1}^(-2 α)`
used in `arXiv:2605.13827v1` Proposition 3.3. -/
theorem obukhovDelta_mul_inv_scale (S : ScaleSequence) (α : ℝ) (k : ℕ) :
    obukhovDelta S α k * (S.N k) ^ (-(2 * α)) = (S.N (k + 1)) ^ (-(2 * α)) := by
  have hk : 0 < S.N k := S.pos k
  have hk1 : 0 < S.N (k + 1) := S.pos (k + 1)
  unfold obukhovDelta
  rw [Real.div_rpow hk.le hk1.le (2 * α), Real.rpow_neg hk.le, Real.rpow_neg hk1.le]
  have hpow_ne : (S.N k) ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hk (2 * α)).ne'
  field_simp [hpow_ne]

/-- Truncated rescaled kinetic energy `e_K(x) = (1 / 2) ∑_{k=0}^K N_k^(-2 α) x_k²`
in vorticity-rescaled variables `X_k = N_k^(-α) x_k` (`arXiv:2605.13827v1` Eq. (20)). -/
noncomputable def rescaledShellEnergy (S : ScaleSequence) (α : ℝ) (K : ℕ) (x : ℕ → ℝ) : ℝ :=
  ((1 : ℝ) / 2) * ∑ k ∈ Finset.range (K + 1), (S.N k) ^ (-(2 * α)) * (x k) ^ 2

theorem rescaledShellEnergy_eq_shellEnergy (S : ScaleSequence) (α : ℝ) (K : ℕ) (x : ℕ → ℝ) :
    rescaledShellEnergy S α K x = shellEnergy K (fun k => (S.N k) ^ (-α) * x k) := by
  unfold rescaledShellEnergy shellEnergy
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : 0 < S.N k := S.pos k
  rw [mul_pow, ← Real.rpow_natCast ((S.N k) ^ (-α)) 2, ← Real.rpow_mul hk.le]
  ring_nf

/-- Galerkin-truncated physical `L²`-shell Obukhov vector field (`arXiv:2605.13827v1` Eq. (2)):
`X_k' = -ν N_k² X_k + N_{k-1}^α X_{k-1} X_k - N_k^α X_{k+1}² 1_{k < K} + f_k` (`X_{-1} ≡ 0`). -/
noncomputable def obukhovPhysicalRHS (S : ScaleSequence) (ν α : ℝ) (K : ℕ)
    (X f : ℕ → ℝ) (k : ℕ) : ℝ :=
  -ν * (S.N k) ^ 2 * X k +
    (if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
    (if k < K then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0) +
    f k

/-- Galerkin-truncated vorticity-rescaled Obukhov vector field (`arXiv:2605.13827v1` Eqs. (7), (23)):
`x_k' = -ν ρ_k N_k² x_k + x_{k-1} x_k - δ_k x_{k+1}² 1_{k < K} + g_k` (`x_{-1} ≡ 0`). -/
noncomputable def obukhovRescaledRHS (S : ScaleSequence) (ν α : ℝ) (K : ℕ)
    (ρ x g : ℕ → ℝ) (k : ℕ) : ℝ :=
  -ν * ρ k * (S.N k) ^ 2 * x k +
    (if k = 0 then 0 else x (k - 1) * x k) -
    (if k < K then obukhovDelta S α k * (x (k + 1)) ^ 2 else 0) +
    g k

/-- **Exact Rescaling Equivalence** between physical `L²` shell modes `X_k = N_k^(-α) x_k`
and vorticity-scale modes `x_k` (`arXiv:2605.13827v1` §3, Eq. (7)). -/
theorem obukhovPhysicalRHS_eq_rescaled (S : ScaleSequence) (ν α : ℝ) (K : ℕ)
    (x g : ℕ → ℝ) (k : ℕ) :
    obukhovPhysicalRHS S ν α K
      (fun j => (S.N j) ^ (-α) * x j)
      (fun j => (S.N j) ^ (-α) * g j) k =
      (S.N k) ^ (-α) * obukhovRescaledRHS S ν α K (fun _ => 1) x g k := by
  unfold obukhovPhysicalRHS obukhovRescaledRHS obukhovDelta
  have hk_pos : 0 < S.N k := S.pos k
  have hk1_pos : 0 < S.N (k + 1) := S.pos (k + 1)
  have hcancel_prev : k ≠ 0 →
      (S.N (k - 1)) ^ α * ((S.N (k - 1)) ^ (-α) * x (k - 1)) * ((S.N k) ^ (-α) * x k) =
        (S.N k) ^ (-α) * (x (k - 1) * x k) := by
    intro hk0
    have hkm_pos : 0 < S.N (k - 1) := S.pos (k - 1)
    have hprod : (S.N (k - 1)) ^ α * (S.N (k - 1)) ^ (-α) = 1 := by
      rw [← Real.rpow_add hkm_pos, add_neg_cancel, Real.rpow_zero]
    calc (S.N (k - 1)) ^ α * ((S.N (k - 1)) ^ (-α) * x (k - 1)) * ((S.N k) ^ (-α) * x k)
        = ((S.N (k - 1)) ^ α * (S.N (k - 1)) ^ (-α)) * ((S.N k) ^ (-α) * (x (k - 1) * x k)) := by ring
      _ = (S.N k) ^ (-α) * (x (k - 1) * x k) := by rw [hprod, one_mul]
  have hcancel_next :
      (S.N k) ^ α * ((S.N (k + 1)) ^ (-α) * x (k + 1)) ^ 2 =
        (S.N k) ^ (-α) * ((S.N k / S.N (k + 1)) ^ (2 * α) * (x (k + 1)) ^ 2) := by
    rw [mul_pow, ← Real.rpow_natCast ((S.N (k + 1)) ^ (-α)) 2, ← Real.rpow_mul hk1_pos.le,
      Real.div_rpow hk_pos.le hk1_pos.le (2 * α)]
    have h1 : (S.N k) ^ (-α) * (S.N k) ^ (2 * α) = (S.N k) ^ α := by
      rw [← Real.rpow_add hk_pos]
      congr 1; ring
    have h2 : (S.N (k + 1)) ^ (-α * (2 : ℕ)) = ((S.N (k + 1)) ^ (2 * α))⁻¹ := by
      have hexp : -α * (2 : ℕ) = -(2 * α) := by push_cast; ring
      rw [hexp, Real.rpow_neg hk1_pos.le]
    rw [h2]
    calc (S.N k) ^ α * (((S.N (k + 1)) ^ (2 * α))⁻¹ * (x (k + 1)) ^ 2)
        = ((S.N k) ^ (-α) * (S.N k) ^ (2 * α)) *
            (((S.N (k + 1)) ^ (2 * α))⁻¹ * (x (k + 1)) ^ 2) := by rw [h1]
      _ = (S.N k) ^ (-α) *
            (((S.N k) ^ (2 * α) / (S.N (k + 1)) ^ (2 * α)) * (x (k + 1)) ^ 2) := by
          rw [div_eq_mul_inv]; ring
  by_cases hkK : k < K <;> by_cases hk0 : k = 0
  · simp only [hkK, ↓reduceIte, hcancel_next]
    simp only [hk0, ↓reduceIte]; ring
  · simp only [hkK, hk0, ↓reduceIte, hcancel_prev hk0, hcancel_next]; ring
  · simp only [hkK, ↓reduceIte]
    simp only [hk0, ↓reduceIte]; ring
  · simp only [hkK, hk0, ↓reduceIte, hcancel_prev hk0]; ring

/-- **Exact Nonlinear Energy-Flux Cancellation** for the Galerkin Obukhov shell model across
arbitrary scale sequences `S` and arbitrary cutoff `K ∈ ℕ`:
`∑_{k=0}^K N_k^(-2 α) (x_{k-1} x_k² 1_{k ≥ 1} - δ_k x_k x_{k+1}² 1_{k < K}) = 0`. -/
theorem obukhov_rescaled_nonlinear_flux_eq_zero (S : ScaleSequence) (α : ℝ)
    (x : ℕ → ℝ) :
    ∀ K : ℕ,
      (∑ k ∈ Finset.range (K + 1),
        (S.N k) ^ (-(2 * α)) *
          ((if k = 0 then 0 else x (k - 1) * (x k) ^ 2) -
           (if k < K then obukhovDelta S α k * x k * (x (k + 1)) ^ 2 else 0))) = 0 := by
  intro K
  induction K with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsplit :
        (∑ k ∈ Finset.range (m + 1),
          (S.N k) ^ (-(2 * α)) *
            ((if k = 0 then 0 else x (k - 1) * (x k) ^ 2) -
             (if k < m + 1 then obukhovDelta S α k * x k * (x (k + 1)) ^ 2 else 0))) =
        (∑ k ∈ Finset.range (m + 1),
          (S.N k) ^ (-(2 * α)) *
            ((if k = 0 then 0 else x (k - 1) * (x k) ^ 2) -
             (if k < m then obukhovDelta S α k * x k * (x (k + 1)) ^ 2 else 0))) -
          (S.N m) ^ (-(2 * α)) * (obukhovDelta S α m * x m * (x (m + 1)) ^ 2) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hsame :
          (∑ k ∈ Finset.range m,
            (S.N k) ^ (-(2 * α)) *
              ((if k = 0 then 0 else x (k - 1) * (x k) ^ 2) -
               (if k < m + 1 then obukhovDelta S α k * x k * (x (k + 1)) ^ 2 else 0))) =
          (∑ k ∈ Finset.range m,
            (S.N k) ^ (-(2 * α)) *
              ((if k = 0 then 0 else x (k - 1) * (x k) ^ 2) -
               (if k < m then obukhovDelta S α k * x k * (x (k + 1)) ^ 2 else 0))) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k < m := Finset.mem_range.mp hk
        have hkm1 : k < m + 1 := Nat.lt_succ_of_lt hkm
        simp [hkm, hkm1]
      rw [hsame]
      have hlt : m < m + 1 := Nat.lt_succ_self m
      have hnlt : ¬ m < m := Nat.lt_irrefl m
      simp only [hlt, hnlt, ↓reduceIte]
      ring
    rw [hsplit, ih]
    have hrec := obukhovDelta_mul_inv_scale S α m
    have hnlt1 : ¬ m + 1 < m + 1 := Nat.lt_irrefl (m + 1)
    have hne0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [hnlt1, hne0, ↓reduceIte, zero_sub, sub_zero]
    calc -((S.N m) ^ (-(2 * α)) * (obukhovDelta S α m * x m * (x (m + 1)) ^ 2)) +
          (S.N (m + 1)) ^ (-(2 * α)) * (x m * (x (m + 1)) ^ 2)
        = (-(obukhovDelta S α m * (S.N m) ^ (-(2 * α))) + (S.N (m + 1)) ^ (-(2 * α))) *
            (x m * (x (m + 1)) ^ 2) := by ring
      _ = 0 := by rw [hrec]; ring

/-! ## Section 4: Axisymmetric near-axis Hardy and trace scale parameters (`arXiv:2610.29012v1`) -/

/-- Near-axis truncated Hardy weight constant `L(ε, S) = ε (1 + S)²` across `S = log K` logarithmic
scales (`arXiv:2610.29012v1` Lemma 3.1 & §5.2). -/
def palasekHardyConst (ε S : ℝ) : ℝ :=
  ε * (1 + S) ^ 2

/-- Near-axis cylindrical-trace stretching coefficient `Σ(ε, S) = ε √(1 + S)` across `S = log K`
logarithmic scales (`arXiv:2610.29012v1` Lemma 4.1 & §5.2), improving Wei's `ε (1 + S)` by `√(1 + S)`. -/
noncomputable def palasekTraceConst (ε S : ℝ) : ℝ :=
  ε * Real.sqrt (1 + S)

/-- Maximal admissible logarithmic scale window `S_*(c₀, ε) = c₀^(1 / 5) ε^(-4 / 5) - 1`
under Palasek's absorption threshold `ε⁴ (1 + S)⁵ ≤ c₀` (`arXiv:2610.29012v1` Eq. (1.4)). -/
noncomputable def palasekMaxLogWindow (c₀ ε : ℝ) : ℝ :=
  c₀ ^ ((1 : ℝ) / 5) * ε ^ (-(4 : ℝ) / 5) - 1

/-- Key algebraic absorption inequality (`arXiv:2610.29012v1` §5.2):
for `S ≥ 0`, `(Σ(ε, S)² + ε²) · L(ε, S)² ≤ 2 ε⁴ (1 + S)⁵`. -/
theorem palasek_coupled_absorption_product_le {ε S : ℝ} (hS : 0 ≤ S) :
    (palasekTraceConst ε S ^ 2 + ε ^ 2) * palasekHardyConst ε S ^ 2 ≤
      2 * ε ^ 4 * (1 + S) ^ 5 := by
  unfold palasekTraceConst palasekHardyConst
  have h1S : 0 ≤ 1 + S := by linarith
  rw [mul_pow, Real.sq_sqrt h1S]
  have hdiff :
      2 * ε ^ 4 * (1 + S) ^ 5 -
        (ε ^ 2 * (1 + S) + ε ^ 2) * (ε * (1 + S) ^ 2) ^ 2 =
      S * ε ^ 4 * (1 + S) ^ 4 := by ring
  have hnonneg : 0 ≤ S * ε ^ 4 * (1 + S) ^ 4 := by positivity
  linarith

end TruthMines.NavierStokesRegularityAndBlowupBarriers
