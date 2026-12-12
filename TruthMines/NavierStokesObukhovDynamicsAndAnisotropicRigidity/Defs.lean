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
# Foundational Structures for Infinite-Shell Obukhov Dynamics and Anisotropic Lebesgue Rigidity

Pure-kernel Lean 4 definitions and core algebraic/differential identities unifying solution-level
phase transitions in lacunary Obukhov shell dynamics and three-dimensional spatial Lebesgue
integrals of anisotropic concentrating Navier–Stokes swirl profiles (strictly disjoint from
`TruthMines.NavierStokes3DOrbitAndAPosteriori`, which treats octahedral Fourier orbits, restarting,
and isotropic/discretely self-similar parabolic `U_λ(x) = λ U(λ x)` scaling):

1. **Infinite-Shell and Galerkin Lacunary Obukhov Systems** (Stan Palasek, *Finite-time blow-up in
   an elementary model of the 3D Navier–Stokes equations*, `arXiv:2605.13827v1`, May 2026):
   strictly increasing frequency scales `ScaleSequence`, double-exponential scales
   `N_k = N₀^(b^k)`, Besov shell spaces `𝒞^s`, Sobolev shell energies `ℰ_{s,K}(X)`, infinite-shell
   kinetic energy bounds, finite-cutoff Galerkin and full infinite-shell (`K = ∞`) physical/rescaled
   Obukhov vector fields, exact rescaling `X_k = N_k^(-α) x_k`, and exact nonlinear energy-flux
   telescoping cancellation.
2. **Three-Dimensional Cartesian Incompressibility, Parabolic Rescaling, and Axisymmetric
   Circulation** (Leray 1934; Palasek `arXiv:2610.29012v1`, October 2026;
   Newton–Gibbon–Sreenivasan `arXiv:2612.09131v1`, December 2026).
-/

set_option autoImplicit false

namespace TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity

open scoped BigOperators

/-! ## Section 1: Three-dimensional vector fields, parabolic scaling, and circulation -/

/-- Three-dimensional Cartesian velocity or frequency vector `(v₀, v₁, v₂) ∈ ℝ³`. -/
abbrev Vec3 := Fin 3 → ℝ

/-- Euclidean squared magnitude `v₀² + v₁² + v₂²` of a vector in `ℝ³`. -/
def vecNormSq (v : Vec3) : ℝ :=
  (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2

theorem vecNormSq_nonneg (v : Vec3) : 0 ≤ vecNormSq v := by
  unfold vecNormSq
  positivity

theorem vecNormSq_eq_zero_iff (v : Vec3) :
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
def IsCartesianDivergenceFreeAt (u : ℝ → ℝ → ℝ → Vec3) (x y z : ℝ) : Prop :=
  ∃ dx dy dz : ℝ,
    HasDerivAt (fun x' => u x' y z 0) dx x ∧
    HasDerivAt (fun y' => u x y' z 1) dy y ∧
    HasDerivAt (fun z' => u x y z' 2) dz z ∧
    dx + dy + dz = 0

/-- Global pointwise incompressibility `∇ · u = 0` across all `(x, y, z) ∈ ℝ³`. -/
def IsCartesianDivergenceFree (u : ℝ → ℝ → ℝ → Vec3) : Prop :=
  ∀ x y z : ℝ, IsCartesianDivergenceFreeAt u x y z

/-- Parabolic Navier–Stokes velocity rescaling `u_λ(t, x, y, z) = λ u(λ² t, λ x, λ y, λ z)`. -/
def navierStokesVelocityScale (lam : ℝ) (u : ℝ → ℝ → ℝ → ℝ → Vec3)
    (t x y z : ℝ) : Vec3 :=
  fun i => lam * u (lam ^ 2 * t) (lam * x) (lam * y) (lam * z) i

/-- Parabolic rescaling preserves exact pointwise Cartesian incompressibility `∇ · u_λ = 0`. -/
theorem navierStokesVelocityScale_divergenceFree (lam : ℝ)
    (u : ℝ → ℝ → ℝ → ℝ → Vec3) (t : ℝ)
    (hdiv : IsCartesianDivergenceFree (u (lam ^ 2 * t))) :
    IsCartesianDivergenceFree (navierStokesVelocityScale lam u t) := by
  intro x y z
  rcases hdiv (lam * x) (lam * y) (lam * z) with ⟨dx, dy, dz, hdx, hdy, hdz, hsum⟩
  refine ⟨lam ^ 2 * dx, lam ^ 2 * dy, lam ^ 2 * dz, ?_, ?_, ?_, ?_⟩
  · have hc : HasDerivAt (fun x' : ℝ => lam * x') lam x := by
      simpa using (hasDerivAt_id x).const_mul lam
    convert (hdx.comp x hc).const_mul lam using 1 <;> [rfl; ring]
  · have hc : HasDerivAt (fun y' : ℝ => lam * y') lam y := by
      simpa using (hasDerivAt_id y).const_mul lam
    convert (hdy.comp y hc).const_mul lam using 1 <;> [rfl; ring]
  · have hc : HasDerivAt (fun z' : ℝ => lam * z') lam z := by
      simpa using (hasDerivAt_id z).const_mul lam
    convert (hdz.comp z hc).const_mul lam using 1 <;> [rfl; ring]
  · calc lam ^ 2 * dx + lam ^ 2 * dy + lam ^ 2 * dz
        = lam ^ 2 * (dx + dy + dz) := by ring
      _ = 0 := by rw [hsum, mul_zero]

/-- Axisymmetric swirl circulation `Γ(t, r, z) = r · u^θ(t, r, z)`. -/
def axisymmetricCirculation (uTheta : ℝ → ℝ → ℝ → ℝ) (t r z : ℝ) : ℝ :=
  r * uTheta t r z

/-- Parabolic rescaling of azimuthal swirl `u^θ_λ(t, r, z) = λ u^θ(λ² t, λ r, λ z)`. -/
def axisymmetricSwirlScale (lam : ℝ) (uTheta : ℝ → ℝ → ℝ → ℝ) (t r z : ℝ) : ℝ :=
  lam * uTheta (lam ^ 2 * t) (lam * r) (lam * z)

theorem axisymmetricCirculation_scale_invariant (lam : ℝ) (uTheta : ℝ → ℝ → ℝ → ℝ)
    (t r z : ℝ) :
    axisymmetricCirculation (axisymmetricSwirlScale lam uTheta) t r z =
      axisymmetricCirculation uTheta (lam ^ 2 * t) (lam * r) (lam * z) := by
  unfold axisymmetricCirculation axisymmetricSwirlScale
  ring

/-! ## Section 2: Lacunary Obukhov frequency scales, Besov/Sobolev norms, and ODE vector fields -/

/-- Strictly increasing frequency scale sequence `1 < N₀ < N₁ < N₂ < ⋯` (`arXiv:2605.13827v1`). -/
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

/-- Double-exponential frequency sequence `N_k = N₀^(b^k)` (`N₀ > 1`, `b > 1`,
`arXiv:2605.13827v1` Eq. (3)). -/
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

noncomputable def doubleExpScale (N₀ b : ℝ) (hN₀ : 1 < N₀) (hb : 1 < b) : ScaleSequence where
  N := doubleExpScaleFn N₀ b
  one_lt_zero := doubleExpScaleFn_one_lt hN₀ hb 0
  strictMono := doubleExpScaleFn_strictMono hN₀ hb

theorem doubleExpScale_ratio_eq {N₀ b : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (k : ℕ) :
    (doubleExpScale N₀ b hN₀ hb).N (k + 1) / (doubleExpScale N₀ b hN₀ hb).N k =
      ((doubleExpScale N₀ b hN₀ hb).N k) ^ (b - 1) := by
  have hNpos : 0 < N₀ := lt_trans zero_lt_one hN₀
  change N₀ ^ (b ^ (k + 1)) / N₀ ^ (b ^ k) = (N₀ ^ (b ^ k)) ^ (b - 1)
  rw [← Real.rpow_sub hNpos, ← Real.rpow_mul hNpos.le]
  congr 1
  rw [pow_succ]
  ring

theorem doubleExpScale_prev_rpow_eq {N₀ b : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (α : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    ((doubleExpScale N₀ b hN₀ hb).N (k - 1)) ^ α =
      ((doubleExpScale N₀ b hN₀ hb).N k) ^ (α / b) := by
  have hNpos : 0 < N₀ := lt_trans zero_lt_one hN₀
  have hb0 : b ≠ 0 := (lt_trans zero_lt_one hb).ne'
  change (N₀ ^ (b ^ (k - 1))) ^ α = (N₀ ^ (b ^ k)) ^ (α / b)
  rw [← Real.rpow_mul hNpos.le, ← Real.rpow_mul hNpos.le]
  congr 1
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  conv_rhs => rw [hk_eq, pow_succ]
  field_simp [hb0]

theorem doubleExpScale_succ_rpow_eq {N₀ b : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (α : ℝ) (k : ℕ) :
    ((doubleExpScale N₀ b hN₀ hb).N (k + 1)) ^ α =
      ((doubleExpScale N₀ b hN₀ hb).N k) ^ (b * α) := by
  have hNpos : 0 < N₀ := lt_trans zero_lt_one hN₀
  change (N₀ ^ (b ^ (k + 1))) ^ α = (N₀ ^ (b ^ k)) ^ (b * α)
  rw [← Real.rpow_mul hNpos.le, ← Real.rpow_mul hNpos.le]
  congr 1
  rw [pow_succ]
  ring

/-- `k`-th shell Besov weight `N_k^s |X_k|` (`arXiv:2605.13827v1` Definition 1.1). -/
noncomputable def shellBesovTerm (S : ScaleSequence) (s : ℝ) (X : ℕ → ℝ) (k : ℕ) : ℝ :=
  (S.N k) ^ s * |X k|

/-- Membership in the Besov shell space `𝒞^s = {X : sup_{k ≥ 0} N_k^s |X_k| < ∞}`. -/
def InShellBesov (S : ScaleSequence) (s : ℝ) (X : ℕ → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, shellBesovTerm S s X k ≤ M

/-- Membership in the smooth Fréchet shell space `𝒞^∞ = ⋂_{s > 0} 𝒞^s`. -/
def InShellSmooth (S : ScaleSequence) (X : ℕ → ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → InShellBesov S s X

/-- Truncated kinetic energy `e_K(X) = (1 / 2) ∑_{k=0}^K X_k²`. -/
noncomputable def shellEnergy (K : ℕ) (X : ℕ → ℝ) : ℝ :=
  ((1 : ℝ) / 2) * ∑ k ∈ Finset.range (K + 1), (X k) ^ 2

theorem shellEnergy_nonneg (K : ℕ) (X : ℕ → ℝ) : 0 ≤ shellEnergy K X := by
  unfold shellEnergy
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Uniform infinite-shell kinetic energy bound `(1 / 2) ∑_{k=0}^K X_k² ≤ E` across all `K ∈ ℕ`. -/
def HasInfiniteShellEnergyBound (E : ℝ) (X : ℕ → ℝ) : Prop :=
  ∀ K : ℕ, shellEnergy K X ≤ E

/-- Truncated enstrophy dissipation rate `∑_{k=0}^K N_k² X_k²`. -/
noncomputable def shellEnstrophy (S : ScaleSequence) (K : ℕ) (X : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), (S.N k) ^ 2 * (X k) ^ 2

/-- Truncated Sobolev `H^s` shell energy `ℰ_{s,K}(X) = (1 / 2) ∑_{k=0}^K N_k^(2 s) X_k²`. -/
noncomputable def shellSobolevEnergy (S : ScaleSequence) (s : ℝ) (K : ℕ) (X : ℕ → ℝ) : ℝ :=
  ((1 : ℝ) / 2) * ∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X k) ^ 2

theorem shellSobolevEnergy_nonneg (S : ScaleSequence) (s : ℝ) (K : ℕ) (X : ℕ → ℝ) :
    0 ≤ shellSobolevEnergy S s K X := by
  unfold shellSobolevEnergy
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
  exact mul_nonneg (Real.rpow_pos_of_pos (S.pos k) (2 * s)).le (sq_nonneg _)

theorem shellBesovTerm_le_sqrt_two_mul_shellSobolevEnergy (S : ScaleSequence) (s : ℝ)
    {K k : ℕ} (hk : k ≤ K) (X : ℕ → ℝ) :
    shellBesovTerm S s X k ≤ Real.sqrt (2 * shellSobolevEnergy S s K X) := by
  have hk_mem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hsingle : (S.N k) ^ (2 * s) * (X k) ^ 2 ≤ 2 * shellSobolevEnergy S s K X := by
    unfold shellSobolevEnergy
    have hsum :
        (S.N k) ^ (2 * s) * (X k) ^ 2 ≤
          ∑ j ∈ Finset.range (K + 1), (S.N j) ^ (2 * s) * (X j) ^ 2 :=
      Finset.single_le_sum
        (fun j _ => mul_nonneg (Real.rpow_pos_of_pos (S.pos j) (2 * s)).le (sq_nonneg _))
        hk_mem
    linarith
  have hsq_eq : (shellBesovTerm S s X k) ^ 2 = (S.N k) ^ (2 * s) * (X k) ^ 2 := by
    unfold shellBesovTerm
    rw [mul_pow, sq_abs, ← Real.rpow_natCast ((S.N k) ^ s) 2, ← Real.rpow_mul (S.pos k).le]
    ring_nf
  have hnn : 0 ≤ shellBesovTerm S s X k := by
    unfold shellBesovTerm
    exact mul_nonneg (Real.rpow_pos_of_pos (S.pos k) s).le (abs_nonneg _)
  rw [← Real.sqrt_sq hnn, hsq_eq]
  exact Real.sqrt_le_sqrt hsingle

/-- High-high-low suppression factor `δ_k = (N_k / N_{k+1})^(2 α)` (`arXiv:2605.13827v1` Eq. (8)). -/
noncomputable def obukhovDelta (S : ScaleSequence) (α : ℝ) (k : ℕ) : ℝ :=
  (S.N k / S.N (k + 1)) ^ (2 * α)

theorem obukhovDelta_pos (S : ScaleSequence) (α : ℝ) (k : ℕ) :
    0 < obukhovDelta S α k := by
  unfold obukhovDelta
  exact Real.rpow_pos_of_pos (div_pos (S.pos k) (S.pos (k + 1))) (2 * α)

theorem obukhovDelta_mul_inv_scale (S : ScaleSequence) (α : ℝ) (k : ℕ) :
    obukhovDelta S α k * (S.N k) ^ (-(2 * α)) = (S.N (k + 1)) ^ (-(2 * α)) := by
  have hk : 0 < S.N k := S.pos k
  have hk1 : 0 < S.N (k + 1) := S.pos (k + 1)
  unfold obukhovDelta
  rw [Real.div_rpow hk.le hk1.le (2 * α), Real.rpow_neg hk.le, Real.rpow_neg hk1.le]
  have hpow_ne : (S.N k) ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hk (2 * α)).ne'
  field_simp [hpow_ne]

/-- Galerkin-truncated physical `L²`-shell Obukhov vector field (`arXiv:2605.13827v1` Eq. (2)). -/
noncomputable def obukhovPhysicalRHS (S : ScaleSequence) (ν α : ℝ) (K : ℕ)
    (X f : ℕ → ℝ) (k : ℕ) : ℝ :=
  -ν * (S.N k) ^ 2 * X k +
    (if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
    (if k < K then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0) +
    f k

/-- Full infinite-shell (`K = ∞`) physical `L²`-shell Obukhov vector field
`X_k' = -ν N_k² X_k + N_{k-1}^α X_{k-1} X_k 1_{k ≥ 1} - N_k^α X_{k+1}² + f_k`
(`arXiv:2605.13827v1` Eq. (2)). -/
noncomputable def obukhovInfinitePhysicalRHS (S : ScaleSequence) (ν α : ℝ)
    (X f : ℕ → ℝ) (k : ℕ) : ℝ :=
  -ν * (S.N k) ^ 2 * X k +
    (if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
    (S.N k) ^ α * (X (k + 1)) ^ 2 +
    f k

theorem obukhovPhysicalRHS_eq_infinite_of_lt (S : ScaleSequence) (ν α : ℝ) {K k : ℕ}
    (hk : k < K) (X f : ℕ → ℝ) :
    obukhovPhysicalRHS S ν α K X f k = obukhovInfinitePhysicalRHS S ν α X f k := by
  unfold obukhovPhysicalRHS obukhovInfinitePhysicalRHS
  simp [hk]

/-- Galerkin-truncated vorticity-rescaled Obukhov vector field (`arXiv:2605.13827v1` Eqs. (7), (23)). -/
noncomputable def obukhovRescaledRHS (S : ScaleSequence) (ν α : ℝ) (K : ℕ)
    (ρ x g : ℕ → ℝ) (k : ℕ) : ℝ :=
  -ν * ρ k * (S.N k) ^ 2 * x k +
    (if k = 0 then 0 else x (k - 1) * x k) -
    (if k < K then obukhovDelta S α k * (x (k + 1)) ^ 2 else 0) +
    g k

/-- Full infinite-shell (`K = ∞`) vorticity-rescaled Obukhov vector field
`x_k' = -ν ρ_k N_k² x_k + x_{k-1} x_k 1_{k ≥ 1} - δ_k x_{k+1}² + g_k`. -/
noncomputable def obukhovInfiniteRescaledRHS (S : ScaleSequence) (ν α : ℝ)
    (ρ x g : ℕ → ℝ) (k : ℕ) : ℝ :=
  -ν * ρ k * (S.N k) ^ 2 * x k +
    (if k = 0 then 0 else x (k - 1) * x k) -
    obukhovDelta S α k * (x (k + 1)) ^ 2 +
    g k

theorem obukhovRescaledRHS_eq_infinite_of_lt (S : ScaleSequence) (ν α : ℝ) {K k : ℕ}
    (hk : k < K) (ρ x g : ℕ → ℝ) :
    obukhovRescaledRHS S ν α K ρ x g k = obukhovInfiniteRescaledRHS S ν α ρ x g k := by
  unfold obukhovRescaledRHS obukhovInfiniteRescaledRHS
  simp [hk]

/-- **Exact Galerkin Rescaling With Viscous Deactivation Forcing**:
setting `X_j = N_j^(-α) x_j` and `f_j = (1 - ρ_j) ν N_j² X_j`, the Galerkin physical Obukhov RHS
equals `N_k^(-α)` times the unforced deactivated rescaled RHS (`g ≡ 0`). -/
theorem obukhovPhysicalRHS_eq_deactivated_rescaled (S : ScaleSequence) (ν α : ℝ) (K : ℕ)
    (ρ x : ℕ → ℝ) (k : ℕ) :
    obukhovPhysicalRHS S ν α K
      (fun j => (S.N j) ^ (-α) * x j)
      (fun j => (1 - ρ j) * ν * (S.N j) ^ 2 * ((S.N j) ^ (-α) * x j)) k =
      (S.N k) ^ (-α) * obukhovRescaledRHS S ν α K ρ x (fun _ => 0) k := by
  unfold obukhovPhysicalRHS obukhovRescaledRHS obukhovDelta
  have hk_pos : 0 < S.N k := S.pos k
  have hk1_pos : 0 < S.N (k + 1) := S.pos (k + 1)
  have hcancel_prev : k ≠ 0 →
      (S.N (k - 1)) ^ α * ((S.N (k - 1)) ^ (-α) * x (k - 1)) * ((S.N k) ^ (-α) * x k) =
        (S.N k) ^ (-α) * (x (k - 1) * x k) := by
    intro _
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
      rw [← Real.rpow_add hk_pos]; congr 1; ring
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
  · simp only [hkK, ↓reduceIte, hcancel_next]; simp only [hk0, ↓reduceIte]; ring
  · simp only [hkK, hk0, ↓reduceIte, hcancel_prev hk0, hcancel_next]; ring
  · simp only [hkK, ↓reduceIte]; simp only [hk0, ↓reduceIte]; ring
  · simp only [hkK, hk0, ↓reduceIte, hcancel_prev hk0]; ring

/-- **Exact Infinite-Shell Rescaling With Viscous Deactivation Forcing**:
setting `X_j = N_j^(-α) x_j` and `f_j = (1 - ρ_j) ν N_j² X_j`, the full infinite-shell physical
Obukhov RHS equals `N_k^(-α)` times the unforced deactivated rescaled RHS (`g ≡ 0`). -/
theorem obukhovInfinitePhysicalRHS_eq_deactivated_rescaled (S : ScaleSequence) (ν α : ℝ)
    (ρ x : ℕ → ℝ) (k : ℕ) :
    obukhovInfinitePhysicalRHS S ν α
      (fun j => (S.N j) ^ (-α) * x j)
      (fun j => (1 - ρ j) * ν * (S.N j) ^ 2 * ((S.N j) ^ (-α) * x j)) k =
      (S.N k) ^ (-α) * obukhovInfiniteRescaledRHS S ν α ρ x (fun _ => 0) k := by
  unfold obukhovInfinitePhysicalRHS obukhovInfiniteRescaledRHS obukhovDelta
  have hk_pos : 0 < S.N k := S.pos k
  have hk1_pos : 0 < S.N (k + 1) := S.pos (k + 1)
  have hcancel_prev : k ≠ 0 →
      (S.N (k - 1)) ^ α * ((S.N (k - 1)) ^ (-α) * x (k - 1)) * ((S.N k) ^ (-α) * x k) =
        (S.N k) ^ (-α) * (x (k - 1) * x k) := by
    intro _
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
      rw [← Real.rpow_add hk_pos]; congr 1; ring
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
  by_cases hk0 : k = 0
  · rw [hcancel_next]; simp only [hk0, ↓reduceIte]; ring
  · simp only [hk0, ↓reduceIte, hcancel_prev hk0, hcancel_next]; ring

end TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity
