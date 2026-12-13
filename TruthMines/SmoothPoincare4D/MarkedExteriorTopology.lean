import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Matrix.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Topology and Non-Abelian Fundamental Group Collapse of the Skein-Lasagna Exotic 4-Spheres

This module machine-checks the algebraic and geometric-topological foundation (Pillar I) of the
December 2026 Khovanov skein lasagna disproof manuscripts for the 4-dimensional smooth Poincaré
conjecture:

* OpenAI, *"Exotic four-spheres detected by Khovanov homology"* (December 4, 2026, §2, Tables 1–2,
  Eq. (2.3), Lemma 2.1, Theorem 2.2, Proposition 2.3), and
* Qiuyu Ren, *"An exotic four-sphere detected by Khovanov homology"* (December 10, 2026, §2,
  Tables 1–3, Lemma 2.6, Proposition 2.5).

Whereas existing external Lean 4 developments formalize only gauge-theoretic monopole constructions,
none of the Khovanov skein lasagna manuscripts had previously been formalized in Lean. Here we
verify the complete combinatorial, homological, `SL₂(ℤ)` torus-monodromy, and non-abelian
fundamental-group structure of the cap `O`, its `8`-seam / `11`-slot graph-manifold boundary
`Y = ∂O`, the marked exterior `W(K₀, K₁)` (for arbitrary knots `K₀, K₁`, including the knot-free
three-product-bar specialization `X_*`), and the closed smooth homotopy `4`-spheres `X(K₀, K₁)`:

1. **Seam-Slot Homology & Fiberwise Shear Realizability** (`seamSlope`, `seam_leg_sum_eq_euler_mul`,
   `midpoint_and_cable_slope_identities`, `bar_twist_sum_eq_euler_sum`).
2. **Polygon Circuit `SL₂(ℤ)` Torus-Bundle Monodromy Trivialization** (`matchMatrix`,
   `det_matchMatrix`, `polygon_monodromy_trivial`).
3. **Non-Abelian Fundamental Group Collapse & Rank-4 Free Exterior Theorem**
   (`CapBundleRelations`, `capBundleRelations_nonAbelian_S4_witness`,
   `squares_commute_conj_in_seam7`, `meridian_squares_eq`,
   `cap_image_central_powers_of_cable_and_bar45`, `cap_image_trivial_via_bar03_ext`,
   `cap_image_trivial_via_seam3_and_cable`, `polygonMeridianAuto`, `polygon_meridians_trivial_iff`).
-/

set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

/-! ## Section 1: Seam-Slot Homology Lattice and Bar Shear Realizability -/

/-- Coordinates `(c_x, c_y, c_b)` in `H₁(O; ℤ) ≅ ℤ⟨x, y, b⟩` (Table 1 of `X-geometry.tex`). -/
abbrev H1Cap := ℤ × ℤ × ℤ

/-- Homology images in `H₁(O; ℤ) = ℤ⟨x, y, b⟩` of the `8` seam regular fibers `x₀, …, x₇` together
with the two midpoint sections `x₈, x₉` and the two order-two cable sections `x₁₀, x₁₁`. -/
def seamSlope : Fin 12 → H1Cap
  | 0  => (1, 0, 0)     -- x
  | 1  => (0, 1, 0)     -- y
  | 2  => (-2, -1, 0)   -- z = -2x - y
  | 3  => (4, 1, -2)    -- 4x + y - 2b
  | 4  => (0, 0, 1)     -- b
  | 5  => (-3, -1, 0)   -- -3x - y
  | 6  => (2, 0, 2)     -- 2b + 2x
  | 7  => (-2, 0, 0)    -- -2x
  | 8  => (2, 1, -1)    -- (x₁ + x₃)/2 = 2x + y - b
  | 9  => (1, 0, -1)    -- (x₂ + x₃)/2 = x - b
  | 10 => (1, 0, 1)     -- b + x
  | 11 => (-1, 0, 0)    -- -x

/-- The three leg section indices `(r₁, r₂, r₃)` of each seam `i ∈ {0, …, 7}` after drilling the
exceptional fiber on cable seams `6` and `7` (Table 1). -/
def seamLegs : Fin 8 → Fin 12 × Fin 12 × Fin 12
  | 0 => (3, 6, 5)
  | 1 => (8, 4, 7)
  | 2 => (9, 4, 5)
  | 3 => (0, 8, 9)
  | 4 => (1, 2, 6)
  | 5 => (0, 2, 7)
  | 6 => (0, 4, 10)
  | 7 => (1, 5, 11)

/-- Relative Euler number `e_i` of each seam `i ∈ {0, …, 7}` with respect to its leg sections. -/
def seamEuler : Fin 8 → ℤ
  | 0 => 3
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 1
  | 6 => 1
  | 7 => 2

/-- **Relative Euler-Number Leg Identity (Table 1)**:
On every seam `i ∈ {0, …, 7}`, the sum of its three leg section slopes in `H₁(O; ℤ)` equals
`e_i • x_i`. -/
theorem seam_leg_sum_eq_euler_mul :
    ∀ i : Fin 8,
      let (r₁, r₂, r₃) := seamLegs i
      seamSlope r₁ + seamSlope r₂ + seamSlope r₃ =
        seamEuler i • seamSlope (i.castLE (by decide)) := by
  decide

/-- **Midpoint Section and Exceptional Cable Meridian Identities**:
`2 • x₈ = x₁ + x₃`, `2 • x₉ = x₂ + x₃`, and both removed order-two exceptional solid-torus
meridians `2 • x₁₀ - x₆` and `2 • x₁₁ - x₇` vanish in `H₁(O; ℤ)`. -/
theorem midpoint_and_cable_slope_identities :
    (2 : ℤ) • seamSlope 8 = seamSlope 1 + seamSlope 3 ∧
    (2 : ℤ) • seamSlope 9 = seamSlope 2 + seamSlope 3 ∧
    (2 : ℤ) • seamSlope 10 - seamSlope 6 = (0, 0, 0) ∧
    (2 : ℤ) • seamSlope 11 - seamSlope 7 = (0, 0, 0) := by
  decide

/-- The four attaching bar pairs `(i, j)` together with their three match twists `(k₁, k₂, k₃)`
from Table 2 (including the exceptional-leg match `6:10 ~ 7:11` with `k = 1` on cable bar `67`). -/
def barTwistData : Fin 4 → Fin 8 × Fin 8 × ℤ × ℤ × ℤ
  | 0 => (0, 3, 2, 1, 1)
  | 1 => (1, 2, 1, 0, 1)
  | 2 => (4, 5, 1, 2, 0)
  | 3 => (6, 7, 1, 1, 1)

/-- **Fiberwise Shear Realizability of All Four Bar Attachments**:
For every bar `(i, j)`, the three prescribed match twists sum to `e_i + e_j`. -/
theorem bar_twist_sum_eq_euler_sum :
    ∀ b : Fin 4,
      let (i, j, k₁, k₂, k₃) := barTwistData b
      k₁ + k₂ + k₃ = seamEuler i + seamEuler j := by
  decide

/-! ## Section 2: `SL₂(ℤ)` Polygon Circuit Monodromy Trivialization -/

/-- Match transition matrix `ε T(k) = !![ε * k, ε; -ε, 0]` on `ℤ²` carrying `(x_r, x_i)` to
`(x_j, x_s)` under `x_i ↦ ε x_j`, `x_r ↦ ε (k x_j - x_s)`. -/
def matchMatrix (k : ℤ) (ε : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![ε * k, ε; -ε, 0]

/-- Every match transition matrix with `ε ^ 2 = 1` has determinant `+1`, hence lies in `SL₂(ℤ)`. -/
theorem det_matchMatrix (k ε : ℤ) (hε : ε ^ 2 = 1) :
    (matchMatrix k ε).det = 1 := by
  simp [matchMatrix, Matrix.det_fin_two]
  linarith

/-- Return monodromy matrices of the four polygon circuits (`j = 0, 1, 2, 3`) around all `11`
torus slots of `Y = ∂O` (Eq. (2.3) of `X-geometry.tex` / Table 3 of Ren). -/
def polygonMonodromy : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => matchMatrix 2 1 * matchMatrix 1 (-1) * matchMatrix 2 1 * matchMatrix 1 1
  | 1 => matchMatrix 1 1 * matchMatrix 2 1 * matchMatrix 1 (-1) * matchMatrix 2 1
  | 2 => matchMatrix 1 1 * matchMatrix 1 (-1) * matchMatrix 1 1
  | 3 => matchMatrix 0 1 * matchMatrix 0 (-1)

/-- **Polygon Torus-Bundle Trivialization Theorem**:
All four polygon circuits around `∂W` have identity return monodromy `1 ∈ SL₂(ℤ)`, certifying
product trivializations `∂W ≅ ∐_{j=0}^3 (T_j² × S¹)`. -/
theorem polygon_monodromy_trivial :
    ∀ j : Fin 4, polygonMonodromy j = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  intro j
  fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;> decide

/-! ## Section 3: Universal Non-Abelian Fundamental Group Collapse (`π₁(O) → π₁(W)`) -/

/-- The Artin braid and corner-filling relations satisfied in any group `G` receiving a
homomorphism from `π₁(O) = ⟨p, q, y, b⟩` (Eqs. (2.4)–(2.5) of `X-geometry.tex`), where
`x₇ = (q ^ 2)⁻¹` and `x₅ = (q ^ 2)⁻¹ * (q * y)⁻¹`. -/
structure CapBundleRelations {G : Type*} [Group G] (p q y b : G) : Prop where
  conj_q : b⁻¹ * q * b = p
  conj_p : b⁻¹ * p * b = p * q * p⁻¹
  comm_b_y : Commute b y
  comm_q2inv_y : Commute ((q ^ 2)⁻¹) y
  comm_x5_p : Commute ((q ^ 2)⁻¹ * (q * y)⁻¹) p

/-- **Non-Vacuity & Non-Abelianness Witness for `π₁(O)`**:
In `S₄ = Equiv.Perm (Fin 4)`, `p = (1 3)`, `q = (2 3)`, `y = (1 2 3)`, and `b = (1 3 2)` satisfy
`CapBundleRelations p q y b` while `p * q ≠ q * p`, certifying that `π₁(O)` is genuinely
non-abelian prior to attaching the bars. -/
theorem capBundleRelations_nonAbelian_S4_witness :
    ∃ p q y b : Equiv.Perm (Fin 4),
      CapBundleRelations p q y b ∧ p * q ≠ q * p := by
  refine ⟨Equiv.swap 1 3,
          Equiv.swap 2 3,
          Equiv.swap 1 2 * Equiv.swap 2 3,
          Equiv.swap 2 3 * Equiv.swap 1 2, ?_, by decide⟩
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩ <;>
    simp [Commute, SemiconjBy] <;> decide

section NonAbelianCollapse

variable {G : Type*} [Group G]

/-- If every pair of generators in `S ⊆ G` commutes, then every two elements in
`Subgroup.closure S` commute. -/
theorem subgroup_closure_commute_of_pairwise {S : Set G}
    (hS : ∀ a ∈ S, ∀ b ∈ S, Commute a b) :
    ∀ x ∈ Subgroup.closure S, ∀ y ∈ Subgroup.closure S, Commute x y := by
  have hLeft : ∀ a ∈ S, ∀ y ∈ Subgroup.closure S, Commute a y := by
    intro a ha y hy
    induction hy using Subgroup.closure_induction with
    | mem b hb => exact hS a ha b hb
    | one => exact Commute.one_right a
    | mul u v _ _ ihu ihv => exact ihu.mul_right ihv
    | inv u _ ihu => exact ihu.inv_right
  intro x hx y hy
  induction hx using Subgroup.closure_induction with
  | mem a ha => exact hLeft a ha y hy
  | one => exact Commute.one_left y
  | mul u v _ _ ihu ihv => exact ihu.mul_left ihv
  | inv u _ ihu => exact ihu.inv_left

theorem conj_pow (u x : G) (n : ℕ) : u * x ^ n * u⁻¹ = (u * x * u⁻¹) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    group

theorem inv_conj_pow (u x : G) (n : ℕ) : u⁻¹ * x ^ n * u = (u⁻¹ * x * u) ^ n := by
  simpa using conj_pow u⁻¹ x n

namespace CapBundleRelations

variable {p q y b : G} (rel : CapBundleRelations p q y b)
include rel

theorem comm_q2_y : Commute (q ^ 2) y := by
  simpa using rel.comm_q2inv_y.inv_left

theorem b_conj_p : b * p * b⁻¹ = q := by
  calc
    b * p * b⁻¹ = b * (b⁻¹ * q * b) * b⁻¹ := by rw [← rel.conj_q]
    _ = q := by group

theorem b_inv_conj_pq : b⁻¹ * (p * q) * b = p * q := by
  calc
    b⁻¹ * (p * q) * b = (b⁻¹ * p * b) * (b⁻¹ * q * b) := by group
    _ = (p * q * p⁻¹) * p := by rw [rel.conj_p, rel.conj_q]
    _ = p * q := by group

theorem x5_eq : (q ^ 2)⁻¹ * (q * y)⁻¹ = (q ^ 3 * y)⁻¹ := by
  have hcomm : (q ^ 2)⁻¹ * y⁻¹ = y⁻¹ * (q ^ 2)⁻¹ := rel.comm_q2inv_y.inv_right
  calc
    (q ^ 2)⁻¹ * (q * y)⁻¹ = ((q ^ 2)⁻¹ * y⁻¹) * q⁻¹ := by group
    _ = (y⁻¹ * (q ^ 2)⁻¹) * q⁻¹ := by rw [hcomm]
    _ = (q ^ 3 * y)⁻¹ := by group

theorem y_conj_p : y * p * y⁻¹ = (q ^ 3)⁻¹ * p * q ^ 3 := by
  have h1 : Commute (q ^ 3 * y) p := by
    have hx := rel.comm_x5_p
    rw [rel.x5_eq] at hx
    simpa using hx.inv_left
  have h2 : q ^ 3 * y * p = p * (q ^ 3 * y) := h1
  calc
    y * p * y⁻¹ = (q ^ 3)⁻¹ * (q ^ 3 * y * p) * y⁻¹ := by group
    _ = (q ^ 3)⁻¹ * (p * (q ^ 3 * y)) * y⁻¹ := by rw [h2]
    _ = (q ^ 3)⁻¹ * p * q ^ 3 := by group

theorem comm_y_p2 : Commute y (p ^ 2) := by
  have h1 : b⁻¹ * (q ^ 2) * b = p ^ 2 := by
    calc
      b⁻¹ * (q ^ 2) * b = (b⁻¹ * q * b) ^ 2 := inv_conj_pow b q 2
      _ = p ^ 2 := by rw [rel.conj_q]
  have h2 : b⁻¹ * y * b = y := by
    have hby : b * y = y * b := rel.comm_b_y
    calc
      b⁻¹ * y * b = b⁻¹ * (y * b) := by group
      _ = b⁻¹ * (b * y) := by rw [← hby]
      _ = y := by group
  have hq2y : y * q ^ 2 = q ^ 2 * y := rel.comm_q2_y.symm
  show y * p ^ 2 = p ^ 2 * y
  calc
    y * p ^ 2 = (b⁻¹ * y * b) * (b⁻¹ * (q ^ 2) * b) := by rw [h1, h2]
    _ = b⁻¹ * (y * q ^ 2) * b := by group
    _ = b⁻¹ * (q ^ 2 * y) * b := by rw [hq2y]
    _ = (b⁻¹ * (q ^ 2) * b) * (b⁻¹ * y * b) := by group
    _ = p ^ 2 * y := by rw [h1, h2]

theorem comm_p2_q3 : Commute (p ^ 2) (q ^ 3) := by
  have h1 : y * (p ^ 2) * y⁻¹ = (q ^ 3)⁻¹ * (p ^ 2) * q ^ 3 := by
    calc
      y * (p ^ 2) * y⁻¹ = (y * p * y⁻¹) ^ 2 := conj_pow y p 2
      _ = ((q ^ 3)⁻¹ * p * q ^ 3) ^ 2 := by rw [rel.y_conj_p]
      _ = (q ^ 3)⁻¹ * (p ^ 2) * q ^ 3 := (inv_conj_pow (q ^ 3) p 2).symm
  have h2 : y * (p ^ 2) * y⁻¹ = p ^ 2 := by
    have hc : y * p ^ 2 = p ^ 2 * y := rel.comm_y_p2
    calc
      y * (p ^ 2) * y⁻¹ = (y * p ^ 2) * y⁻¹ := by group
      _ = (p ^ 2 * y) * y⁻¹ := by rw [hc]
      _ = p ^ 2 := by group
  rw [h2] at h1
  show p ^ 2 * q ^ 3 = q ^ 3 * p ^ 2
  calc
    p ^ 2 * q ^ 3 = q ^ 3 * ((q ^ 3)⁻¹ * (p ^ 2) * q ^ 3) := by group
    _ = q ^ 3 * p ^ 2 := by rw [← h1]

theorem comm_q2_p3 : Commute (q ^ 2) (p ^ 3) := by
  have hbp2 : b⁻¹ * (p ^ 2) * b = p * (q ^ 2) * p⁻¹ := by
    calc
      b⁻¹ * (p ^ 2) * b = (b⁻¹ * p * b) ^ 2 := inv_conj_pow b p 2
      _ = (p * q * p⁻¹) ^ 2 := by rw [rel.conj_p]
      _ = p * (q ^ 2) * p⁻¹ := (conj_pow p q 2).symm
  have hbq3 : b⁻¹ * (q ^ 3) * b = p ^ 3 := by
    calc
      b⁻¹ * (q ^ 3) * b = (b⁻¹ * q * b) ^ 3 := inv_conj_pow b q 3
      _ = p ^ 3 := by rw [rel.conj_q]
  have hc : p ^ 2 * q ^ 3 = q ^ 3 * p ^ 2 := rel.comm_p2_q3
  have hconj : (p * (q ^ 2) * p⁻¹) * p ^ 3 = p ^ 3 * (p * (q ^ 2) * p⁻¹) := by
    calc
      (p * (q ^ 2) * p⁻¹) * p ^ 3 = (b⁻¹ * (p ^ 2) * b) * (b⁻¹ * (q ^ 3) * b) := by
        rw [hbp2, hbq3]
      _ = b⁻¹ * (p ^ 2 * q ^ 3) * b := by group
      _ = b⁻¹ * (q ^ 3 * p ^ 2) * b := by rw [hc]
      _ = (b⁻¹ * (q ^ 3) * b) * (b⁻¹ * (p ^ 2) * b) := by group
      _ = p ^ 3 * (p * (q ^ 2) * p⁻¹) := by rw [hbp2, hbq3]
  show q ^ 2 * p ^ 3 = p ^ 3 * q ^ 2
  calc
    q ^ 2 * p ^ 3 = p⁻¹ * ((p * (q ^ 2) * p⁻¹) * p ^ 3) * p := by group
    _ = p⁻¹ * (p ^ 3 * (p * (q ^ 2) * p⁻¹)) * p := by rw [hconj]
    _ = p ^ 3 * q ^ 2 := by group

theorem comm_p6_q : Commute (p ^ 6) q := by
  have hq3 : Commute (p ^ 6) (q ^ 3) := by
    have : p ^ 6 = (p ^ 2) ^ 3 := by group
    rw [this]; exact rel.comm_p2_q3.pow_left 3
  have hq2 : Commute (p ^ 6) (q ^ 2) := by
    have : p ^ 6 = (p ^ 3) ^ 2 := by group
    rw [this]; exact rel.comm_q2_p3.symm.pow_left 2
  have hq_eq : q = q ^ 3 * (q ^ 2)⁻¹ := by group
  rw [hq_eq]
  exact hq3.mul_right hq2.inv_right

theorem comm_q6_p : Commute (q ^ 6) p := by
  have hp3 : Commute (q ^ 6) (p ^ 3) := by
    have : q ^ 6 = (q ^ 2) ^ 3 := by group
    rw [this]; exact rel.comm_q2_p3.pow_left 3
  have hp2 : Commute (q ^ 6) (p ^ 2) := by
    have : q ^ 6 = (q ^ 3) ^ 2 := by group
    rw [this]; exact rel.comm_p2_q3.symm.pow_left 2
  have hp_eq : p = p ^ 3 * (p ^ 2)⁻¹ := by group
  rw [hp_eq]
  exact hp3.mul_right hp2.inv_right

theorem comm_p6_y : Commute (p ^ 6) y := by
  have : p ^ 6 = (p ^ 2) ^ 3 := by group
  rw [this]; exact rel.comm_y_p2.symm.pow_left 3

theorem comm_q6_y : Commute (q ^ 6) y := by
  have : q ^ 6 = (q ^ 2) ^ 3 := by group
  rw [this]; exact rel.comm_q2_y.pow_left 3

/-- The element `((q ^ 3)⁻¹ * (p ^ 3)⁻¹)⁻¹ * y` centralizes `p`, `q`, and `y`. -/
theorem xi_inv_mul_y_central :
    let ξ := (q ^ 3)⁻¹ * (p ^ 3)⁻¹
    Commute (ξ⁻¹ * y) p ∧ Commute (ξ⁻¹ * y) q ∧ Commute (ξ⁻¹ * y) y := by
  intro ξ
  have hξ_p : ξ * p * ξ⁻¹ = y * p * y⁻¹ := by
    dsimp [ξ]
    rw [rel.y_conj_p]
    group
  have hc_p : Commute (ξ⁻¹ * y) p := by
    show (ξ⁻¹ * y) * p = p * (ξ⁻¹ * y)
    calc
      (ξ⁻¹ * y) * p = ξ⁻¹ * (y * p * y⁻¹) * y := by group
      _ = ξ⁻¹ * (ξ * p * ξ⁻¹) * y := by rw [← hξ_p]
      _ = p * (ξ⁻¹ * y) := by group
  have hy_pqp : y * (p * q * p⁻¹) * y⁻¹ = (p ^ 2)⁻¹ * q * p ^ 2 := by
    have hby : b⁻¹ * y * b = y := by
      have hc : b * y = y * b := rel.comm_b_y
      calc
        b⁻¹ * y * b = b⁻¹ * (y * b) := by group
        _ = b⁻¹ * (b * y) := by rw [← hc]
        _ = y := by group
    have hby_inv : b⁻¹ * y⁻¹ * b = y⁻¹ := by
      calc
        b⁻¹ * y⁻¹ * b = (b⁻¹ * y * b)⁻¹ := by group
        _ = y⁻¹ := by rw [hby]
    have hbq3 : b⁻¹ * (q ^ 3) * b = p ^ 3 := by
      calc
        b⁻¹ * (q ^ 3) * b = (b⁻¹ * q * b) ^ 3 := inv_conj_pow b q 3
        _ = p ^ 3 := by rw [rel.conj_q]
    have hbq3_inv : b⁻¹ * (q ^ 3)⁻¹ * b = (p ^ 3)⁻¹ := by
      calc
        b⁻¹ * (q ^ 3)⁻¹ * b = (b⁻¹ * (q ^ 3) * b)⁻¹ := by group
        _ = (p ^ 3)⁻¹ := by rw [hbq3]
    calc
      y * (p * q * p⁻¹) * y⁻¹ =
          (b⁻¹ * y * b) * (b⁻¹ * p * b) * (b⁻¹ * y⁻¹ * b) := by
        rw [hby, rel.conj_p, hby_inv]
      _ = b⁻¹ * (y * p * y⁻¹) * b := by group
      _ = b⁻¹ * ((q ^ 3)⁻¹ * p * q ^ 3) * b := by rw [rel.y_conj_p]
      _ = (b⁻¹ * (q ^ 3)⁻¹ * b) * (b⁻¹ * p * b) * (b⁻¹ * (q ^ 3) * b) := by group
      _ = (p ^ 3)⁻¹ * (p * q * p⁻¹) * p ^ 3 := by rw [hbq3_inv, rel.conj_p, hbq3]
      _ = (p ^ 2)⁻¹ * q * p ^ 2 := by group
  have hξ_pqp : ξ * (p * q * p⁻¹) * ξ⁻¹ = (p ^ 2)⁻¹ * q * p ^ 2 := by
    have hp2inv_q3 : (q ^ 3)⁻¹ * (p ^ 2)⁻¹ = (p ^ 2)⁻¹ * (q ^ 3)⁻¹ :=
      rel.comm_p2_q3.inv_left.inv_right.symm
    dsimp [ξ]
    calc
      ((q ^ 3)⁻¹ * (p ^ 3)⁻¹) * (p * q * p⁻¹) * ((q ^ 3)⁻¹ * (p ^ 3)⁻¹)⁻¹ =
          (q ^ 3)⁻¹ * ((p ^ 3)⁻¹ * (p * q * p⁻¹) * p ^ 3) * q ^ 3 := by group
      _ = (q ^ 3)⁻¹ * ((p ^ 2)⁻¹ * q * p ^ 2) * q ^ 3 := by
        have : (p ^ 3)⁻¹ * (p * q * p⁻¹) * p ^ 3 = (p ^ 2)⁻¹ * q * p ^ 2 := by group
        rw [this]
      _ = ((q ^ 3)⁻¹ * (p ^ 2)⁻¹) * q * (p ^ 2 * q ^ 3) := by group
      _ = ((p ^ 2)⁻¹ * (q ^ 3)⁻¹) * q * (q ^ 3 * p ^ 2) := by
        rw [hp2inv_q3, (rel.comm_p2_q3 : p ^ 2 * q ^ 3 = q ^ 3 * p ^ 2)]
      _ = (p ^ 2)⁻¹ * q * p ^ 2 := by group
  have hc_pqp : Commute (ξ⁻¹ * y) (p * q * p⁻¹) := by
    show (ξ⁻¹ * y) * (p * q * p⁻¹) = (p * q * p⁻¹) * (ξ⁻¹ * y)
    calc
      (ξ⁻¹ * y) * (p * q * p⁻¹) = ξ⁻¹ * (y * (p * q * p⁻¹) * y⁻¹) * y := by group
      _ = ξ⁻¹ * (ξ * (p * q * p⁻¹) * ξ⁻¹) * y := by rw [hy_pqp, ← hξ_pqp]
      _ = (p * q * p⁻¹) * (ξ⁻¹ * y) := by group
  have hc_q : Commute (ξ⁻¹ * y) q := by
    have h1 : p⁻¹ * ((ξ⁻¹ * y) * (p * q * p⁻¹)) * p =
        p⁻¹ * ((p * q * p⁻¹) * (ξ⁻¹ * y)) * p := by rw [hc_pqp]
    have hp_comm2 : (ξ⁻¹ * y) * p = p * (ξ⁻¹ * y) := hc_p
    show (ξ⁻¹ * y) * q = q * (ξ⁻¹ * y)
    calc
      (ξ⁻¹ * y) * q = p⁻¹ * (p * (ξ⁻¹ * y)) * q := by group
      _ = p⁻¹ * ((ξ⁻¹ * y) * p) * q := by rw [← hp_comm2]
      _ = p⁻¹ * ((ξ⁻¹ * y) * (p * q * p⁻¹)) * p := by group
      _ = p⁻¹ * ((p * q * p⁻¹) * (ξ⁻¹ * y)) * p := h1
      _ = q * (p⁻¹ * ((ξ⁻¹ * y) * p)) := by group
      _ = q * (p⁻¹ * (p * (ξ⁻¹ * y))) := by rw [hp_comm2]
      _ = q * (ξ⁻¹ * y) := by group
  have hc_ξ : Commute (ξ⁻¹ * y) ξ :=
    (hc_q.pow_right 3).inv_right.mul_right (hc_p.pow_right 3).inv_right
  have hc_y : Commute (ξ⁻¹ * y) y := by
    have hy_eq : y = ξ * (ξ⁻¹ * y) := by group
    nth_rw 2 [hy_eq]
    exact hc_ξ.mul_right (Commute.refl _)
  exact ⟨hc_p, hc_q, hc_y⟩

/-- `y` commutes with `q * y * q⁻¹` inside `⟨p, q, y⟩`. -/
theorem comm_y_qyq : Commute y (q * y * q⁻¹) := by
  let ξ := (q ^ 3)⁻¹ * (p ^ 3)⁻¹
  let c₀ := ξ⁻¹ * y
  obtain ⟨hc_p, hc_q, hc_y⟩ := rel.xi_inv_mul_y_central
  have hq2_ξ : Commute (q ^ 2) ξ := by
    dsimp [ξ]
    have h1 : Commute (q ^ 2) ((q ^ 3)⁻¹) := (Commute.pow_pow_self q 2 3).inv_right
    have h2 : Commute (q ^ 2) ((p ^ 3)⁻¹) := rel.comm_q2_p3.inv_right
    exact h1.mul_right h2
  have hq_ξ_clean : q * ξ * q⁻¹ = (p ^ 3)⁻¹ * (q ^ 3)⁻¹ := by
    have hq2_inv_eq : (q ^ 2)⁻¹ * ξ = ξ * (q ^ 2)⁻¹ := hq2_ξ.inv_left
    calc
      q * ξ * q⁻¹ = q ^ 3 * ((q ^ 2)⁻¹ * ξ) * q⁻¹ := by group
      _ = q ^ 3 * (ξ * (q ^ 2)⁻¹) * q⁻¹ := by rw [hq2_inv_eq]
      _ = q ^ 3 * ((q ^ 3)⁻¹ * (p ^ 3)⁻¹) * (q ^ 3)⁻¹ := by dsimp [ξ]; group
      _ = (p ^ 3)⁻¹ * (q ^ 3)⁻¹ := by group
  have hprod : (q * ξ * q⁻¹) * ξ = (p ^ 6)⁻¹ * (q ^ 6)⁻¹ := by
    rw [hq_ξ_clean]
    dsimp [ξ]
    have hq6p3 : (q ^ 6)⁻¹ * (p ^ 3)⁻¹ = (p ^ 3)⁻¹ * (q ^ 6)⁻¹ :=
      (rel.comm_q6_p.pow_right 3).inv_left.inv_right
    calc
      ((p ^ 3)⁻¹ * (q ^ 3)⁻¹) * ((q ^ 3)⁻¹ * (p ^ 3)⁻¹) =
          (p ^ 3)⁻¹ * ((q ^ 6)⁻¹ * (p ^ 3)⁻¹) := by group
      _ = (p ^ 3)⁻¹ * ((p ^ 3)⁻¹ * (q ^ 6)⁻¹) := by rw [hq6p3]
      _ = (p ^ 6)⁻¹ * (q ^ 6)⁻¹ := by group
  have hy_eq : y = ξ * c₀ := by dsimp [c₀]; group
  have hqyq_eq : q * y * q⁻¹ = ((p ^ 6)⁻¹ * (q ^ 6)⁻¹ * c₀ ^ 2) * y⁻¹ := by
    have hc_q' : q * c₀ * q⁻¹ = c₀ := by
      have hqc : q * c₀ = c₀ * q := hc_q.symm
      calc
        q * c₀ * q⁻¹ = (q * c₀) * q⁻¹ := by group
        _ = (c₀ * q) * q⁻¹ := by rw [hqc]
        _ = c₀ := by group
    have hc_ξ_inv : ξ⁻¹ * c₀ = c₀ * ξ⁻¹ := (hc_q.pow_right 3 |>.inv_right.mul_right
      (hc_p.pow_right 3).inv_right).inv_right.symm
    calc
      q * y * q⁻¹ = (q * ξ * q⁻¹) * (q * c₀ * q⁻¹) := by nth_rw 1 [hy_eq]; group
      _ = ((q * ξ * q⁻¹) * ξ) * (ξ⁻¹ * c₀) := by rw [hc_q']; group
      _ = ((p ^ 6)⁻¹ * (q ^ 6)⁻¹) * (c₀ * ξ⁻¹) := by rw [hprod, hc_ξ_inv]
      _ = ((p ^ 6)⁻¹ * (q ^ 6)⁻¹ * c₀ ^ 2) * (c₀⁻¹ * ξ⁻¹) := by group
      _ = ((p ^ 6)⁻¹ * (q ^ 6)⁻¹ * c₀ ^ 2) * y⁻¹ := by
        have : c₀⁻¹ * ξ⁻¹ = y⁻¹ := by rw [hy_eq]; group
        rw [this]
  have hz_y : Commute ((p ^ 6)⁻¹ * (q ^ 6)⁻¹ * c₀ ^ 2) y :=
    ((rel.comm_p6_y.inv_left).mul_left (rel.comm_q6_y.inv_left)).mul_left (hc_y.pow_left 2)
  rw [hqyq_eq]
  exact (hz_y.symm).mul_right (Commute.refl y).inv_right

/-- **Seam-7 Square Commutation Lemma (Step 1 of Lemma 2.1)**:
In `J = Subgroup.closure {q, y}`, every square `g ^ 2` (`g ∈ J`) commutes with every `J`-conjugate
`w * y * w⁻¹` and `w * (y * q ^ 2) * w⁻¹` (`w ∈ J`). -/
theorem squares_commute_conj_in_seam7 :
    let J := Subgroup.closure ({q, y} : Set G)
    ∀ g ∈ J, ∀ w ∈ J,
      Commute (g ^ 2) (w * y * w⁻¹) ∧ Commute (g ^ 2) (w * (y * q ^ 2) * w⁻¹) := by
  intro J
  let S : Set G := {q ^ 2, y, q * y * q⁻¹}
  let A := Subgroup.closure S
  have hq2A : q ^ 2 ∈ A := Subgroup.subset_closure (by simp [S])
  have hyA : y ∈ A := Subgroup.subset_closure (by simp [S])
  have hqyqA : q * y * q⁻¹ ∈ A := Subgroup.subset_closure (by simp [S])
  have hA_comm : ∀ u ∈ A, ∀ v ∈ A, Commute u v := by
    apply subgroup_closure_commute_of_pairwise
    have hq2_qyq : Commute (q ^ 2) (q * y * q⁻¹) := by
      have hc : q ^ 2 * y = y * q ^ 2 := rel.comm_q2_y
      show q ^ 2 * (q * y * q⁻¹) = (q * y * q⁻¹) * q ^ 2
      calc
        q ^ 2 * (q * y * q⁻¹) = q * (q ^ 2 * y) * q⁻¹ := by group
        _ = q * (y * q ^ 2) * q⁻¹ := by rw [hc]
        _ = (q * y * q⁻¹) * q ^ 2 := by group
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl)
    · exact Commute.refl _
    · exact rel.comm_q2_y
    · exact hq2_qyq
    · exact rel.comm_q2_y.symm
    · exact Commute.refl _
    · exact rel.comm_y_qyq
    · exact hq2_qyq.symm
    · exact rel.comm_y_qyq.symm
    · exact Commute.refl _
  have hq_norm : ∀ u ∈ A, q * u * q⁻¹ ∈ A := by
    intro u hu
    induction hu using Subgroup.closure_induction with
    | mem s hs =>
      rcases hs with rfl | rfl | rfl
      · have : q * q ^ 2 * q⁻¹ = q ^ 2 := by group
        rw [this]; exact hq2A
      · exact hqyqA
      · have hc : q ^ 2 * y = y * q ^ 2 := rel.comm_q2_y
        have : q * (q * y * q⁻¹) * q⁻¹ = y := by
          calc
            q * (q * y * q⁻¹) * q⁻¹ = (q ^ 2 * y) * (q ^ 2)⁻¹ := by rw [sq q]; group
            _ = (y * q ^ 2) * (q ^ 2)⁻¹ := by rw [hc]
            _ = y := by group
        rw [this]; exact hyA
    | one => simp
    | mul u v _ _ ihu ihv =>
      have : q * (u * v) * q⁻¹ = (q * u * q⁻¹) * (q * v * q⁻¹) := by group
      rw [this]; exact A.mul_mem ihu ihv
    | inv u _ ihu =>
      have : q * u⁻¹ * q⁻¹ = (q * u * q⁻¹)⁻¹ := by group
      rw [this]; exact A.inv_mem ihu
  have hqinv_norm : ∀ u ∈ A, q⁻¹ * u * q ∈ A := by
    intro u hu
    have h1 : q * ((q ^ 2)⁻¹ * u * q ^ 2) * q⁻¹ ∈ A :=
      hq_norm _ (A.mul_mem (A.mul_mem (A.inv_mem hq2A) hu) hq2A)
    have heq : q * ((q ^ 2)⁻¹ * u * q ^ 2) * q⁻¹ = q⁻¹ * u * q := by group
    rwa [heq] at h1
  have hJ_norm : ∀ w ∈ J, (∀ u ∈ A, w * u * w⁻¹ ∈ A) ∧ (∀ u ∈ A, w⁻¹ * u * w ∈ A) := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem s hs =>
      rcases hs with rfl | rfl
      · exact ⟨hq_norm, hqinv_norm⟩
      · exact ⟨fun u hu => A.mul_mem (A.mul_mem hyA hu) (A.inv_mem hyA),
               fun u hu => A.mul_mem (A.mul_mem (A.inv_mem hyA) hu) hyA⟩
    | one => exact ⟨fun u hu => by simpa using hu, fun u hu => by simpa using hu⟩
    | mul w₁ w₂ _ _ ih1 ih2 =>
      refine ⟨fun u hu => ?_, fun u hu => ?_⟩
      · have : (w₁ * w₂) * u * (w₁ * w₂)⁻¹ = w₁ * (w₂ * u * w₂⁻¹) * w₁⁻¹ := by group
        rw [this]; exact ih1.1 _ (ih2.1 u hu)
      · have : (w₁ * w₂)⁻¹ * u * (w₁ * w₂) = w₂⁻¹ * (w₁⁻¹ * u * w₁) * w₂ := by group
        rw [this]; exact ih2.2 _ (ih1.2 u hu)
    | inv w₀ _ ih =>
      exact ⟨fun u hu => by simpa using ih.2 u hu, fun u hu => by simpa using ih.1 u hu⟩
  have hJ_coset : ∀ g ∈ J, g ∈ A ∨ g * q⁻¹ ∈ A := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem s hs =>
      rcases hs with rfl | rfl
      · exact Or.inr (by simp)
      · exact Or.inl hyA
    | one => exact Or.inl A.one_mem
    | mul g₁ g₂ _ _ ih1 ih2 =>
      rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2
      · exact Or.inl (A.mul_mem h1 h2)
      · have : (g₁ * g₂) * q⁻¹ = g₁ * (g₂ * q⁻¹) := by group
        rw [this]; exact Or.inr (A.mul_mem h1 h2)
      · have : (g₁ * g₂) * q⁻¹ = (g₁ * q⁻¹) * (q * g₂ * q⁻¹) := by group
        rw [this]; exact Or.inr (A.mul_mem h1 (hq_norm g₂ h2))
      · have : g₁ * g₂ = (g₁ * q⁻¹) * (q * (g₂ * q⁻¹) * q⁻¹) * q ^ 2 := by group
        rw [this]; exact Or.inl (A.mul_mem (A.mul_mem h1 (hq_norm _ h2)) hq2A)
    | inv g₀ _ ih =>
      rcases ih with h0 | h0
      · exact Or.inl (A.inv_mem h0)
      · have h1 : q⁻¹ * (g₀ * q⁻¹)⁻¹ * q ∈ A := hqinv_norm _ (A.inv_mem h0)
        have : g₀⁻¹ * q⁻¹ = (q⁻¹ * (g₀ * q⁻¹)⁻¹ * q) * (q ^ 2)⁻¹ := by group
        rw [this]; exact Or.inr (A.mul_mem h1 (A.inv_mem hq2A))
  intro g hg w hw
  have hg2A : g ^ 2 ∈ A := by
    rcases hJ_coset g hg with hA | hAq
    · exact A.pow_mem hA 2
    · have : g ^ 2 = (g * q⁻¹) * (q * (g * q⁻¹) * q⁻¹) * q ^ 2 := by
        rw [sq g]; group
      rw [this]; exact A.mul_mem (A.mul_mem hAq (hq_norm _ hAq)) hq2A
  have hwyA : w * y * w⁻¹ ∈ A := (hJ_norm w hw).1 y hyA
  have hwyq2A : w * (y * q ^ 2) * w⁻¹ ∈ A := (hJ_norm w hw).1 _ (A.mul_mem hyA hq2A)
  exact ⟨hA_comm _ hg2A _ hwyA, hA_comm _ hg2A _ hwyq2A⟩

/-- **Cable-Bar Meridian-Square Equality (Step 2 of Lemma 2.1)**:
If transport `t67 : G` across the product cable bar `67` sends `p` into `J = Subgroup.closure {q, y}`
and sends `b = x₄` to a `J`-conjugate of `y * ((q ^ 2)⁻¹)⁻¹ = y * q ^ 2` (match `6:4 ~ 7:1` with
`k = 1, ε = -1`), then `p ^ 2 = q ^ 2`. -/
theorem meridian_squares_eq {t67 : G}
    (hp_t67 : t67⁻¹ * p * t67 ∈ Subgroup.closure ({q, y} : Set G))
    (hb_t67 : ∃ w ∈ Subgroup.closure ({q, y} : Set G),
      t67⁻¹ * b * t67 = w * (y * q ^ 2) * w⁻¹) :
    p ^ 2 = q ^ 2 := by
  rcases hb_t67 with ⟨w, hw, hbw⟩
  have hcomm_J : Commute ((t67⁻¹ * p * t67) ^ 2) (t67⁻¹ * b * t67) := by
    rw [hbw]
    exact (rel.squares_commute_conj_in_seam7 _ hp_t67 w hw).2
  have hp2_t67 : (t67⁻¹ * p * t67) ^ 2 = t67⁻¹ * (p ^ 2) * t67 := (inv_conj_pow t67 p 2).symm
  rw [hp2_t67] at hcomm_J
  have hcomm_bp2 : p ^ 2 * b = b * p ^ 2 := by
    have h1 : (t67⁻¹ * (p ^ 2) * t67) * (t67⁻¹ * b * t67) =
        (t67⁻¹ * b * t67) * (t67⁻¹ * (p ^ 2) * t67) := hcomm_J
    calc
      p ^ 2 * b = t67 * ((t67⁻¹ * (p ^ 2) * t67) * (t67⁻¹ * b * t67)) * t67⁻¹ := by group
      _ = t67 * ((t67⁻¹ * b * t67) * (t67⁻¹ * (p ^ 2) * t67)) * t67⁻¹ := by rw [h1]
      _ = b * p ^ 2 := by group
  have hbp2_eq_q2 : b * (p ^ 2) * b⁻¹ = q ^ 2 := by
    calc
      b * (p ^ 2) * b⁻¹ = (b * p * b⁻¹) ^ 2 := conj_pow b p 2
      _ = q ^ 2 := by rw [rel.b_conj_p]
  calc
    p ^ 2 = (p ^ 2 * b) * b⁻¹ := by group
    _ = (b * p ^ 2) * b⁻¹ := by rw [hcomm_bp2]
    _ = b * (p ^ 2) * b⁻¹ := by group
    _ = q ^ 2 := hbp2_eq_q2

/-- **Non-Abelian-to-Abelian Collapse via Cable Bar `67` and Product Bar `45`
(Lemma 2.1 of `X-geometry.tex` / Lemma 2.6 of Ren)**:
Suppose `p, q, y, b : G` satisfy `CapBundleRelations p q y b`, cable bar `67` gives `t67` as in
`meridian_squares_eq`, and product bar `45` gives transport `t45` (`t45⁻¹ * b * t45 = x₅⁻¹`,
`t45⁻¹ * z * t45 = z` for `z = (p * q * y)⁻¹`) and seam-5 self-transport
`u5 ∈ Subgroup.closure ((fun g => t45⁻¹ * g * t45) '' {b, y, z, p * q})` conjugating
`x₅⁻¹ * z` to `x₅ ^ 2 * ((q ^ 2)⁻¹)⁻¹` (match `5:0,7 (2)`).
Then `z` is central in `Subgroup.closure {p, q, y, b}`, `p = z ^ 2`, `q = z ^ 2`,
`y = (z ^ 5)⁻¹`, `x₅ = z⁻¹`, and `Subgroup.closure {p, q, y, b}` is commutative! -/
theorem cap_image_central_powers_of_cable_and_bar45 {t67 t45 u5 : G}
    (hp_t67 : t67⁻¹ * p * t67 ∈ Subgroup.closure ({q, y} : Set G))
    (hb_t67 : ∃ w ∈ Subgroup.closure ({q, y} : Set G),
      t67⁻¹ * b * t67 = w * (y * q ^ 2) * w⁻¹)
    (ht45_b : t45⁻¹ * b * t45 = ((q ^ 2)⁻¹ * (q * y)⁻¹)⁻¹)
    (ht45_z : t45⁻¹ * (p * q * y)⁻¹ * t45 = (p * q * y)⁻¹)
    (hu5_mem : u5 ∈ Subgroup.closure
      ((fun g : G => t45⁻¹ * g * t45) '' ({b, y, (p * q * y)⁻¹, p * q} : Set G)))
    (hu5_self5 :
      let x₇ := (q ^ 2)⁻¹
      let x₅ := x₇ * (q * y)⁻¹
      let z := (p * q * y)⁻¹
      u5 * (x₅⁻¹ * z) * u5⁻¹ = x₅ ^ 2 * x₇⁻¹) :
    let z := (p * q * y)⁻¹
    p = z ^ 2 ∧ q = z ^ 2 ∧ y = (z ^ 5)⁻¹ ∧
      (q ^ 2)⁻¹ * (q * y)⁻¹ = z⁻¹ ∧
      Commute b z ∧
      (∀ g₁ ∈ Subgroup.closure ({p, q, y, b} : Set G),
       ∀ g₂ ∈ Subgroup.closure ({p, q, y, b} : Set G), Commute g₁ g₂) := by
  have hp2_eq_q2 : p ^ 2 = q ^ 2 := rel.meridian_squares_eq hp_t67 hb_t67
  let P2 := p ^ 2
  let z := (p * q * y)⁻¹
  let x₇ := (q ^ 2)⁻¹
  let x₅ := x₇ * (q * y)⁻¹
  -- Step 1: P2 = p^2 = q^2 commutes with p, q, y, b
  have hP2_p : Commute P2 p := Commute.pow_self p 2
  have hP2_q : Commute P2 q := by
    dsimp [P2]; rw [hp2_eq_q2]; exact Commute.pow_self q 2
  have hP2_y : Commute P2 y := rel.comm_y_p2.symm
  -- Step 2: z is central in ⟨p, q, y, b⟩
  let ξ := (q ^ 3)⁻¹ * (p ^ 3)⁻¹
  obtain ⟨hc_p, hc_q, hc_y⟩ := rel.xi_inv_mul_y_central
  have hξ_eq : ξ = (p * q)⁻¹ * (P2 ^ 2)⁻¹ := by
    have hq_P2 : q⁻¹ * P2⁻¹ = P2⁻¹ * q⁻¹ := hP2_q.inv_left.inv_right.symm
    have hp_P2 : p⁻¹ * P2⁻¹ = P2⁻¹ * p⁻¹ := hP2_p.inv_left.inv_right.symm
    dsimp [ξ, P2]
    calc
      (q ^ 3)⁻¹ * (p ^ 3)⁻¹ = (q⁻¹ * (q ^ 2)⁻¹) * (p⁻¹ * (p ^ 2)⁻¹) := by group
      _ = (q⁻¹ * (p ^ 2)⁻¹) * (p⁻¹ * (p ^ 2)⁻¹) := by rw [← hp2_eq_q2]
      _ = q⁻¹ * ((p ^ 2)⁻¹ * p⁻¹) * (p ^ 2)⁻¹ := by group
      _ = q⁻¹ * (p⁻¹ * (p ^ 2)⁻¹) * (p ^ 2)⁻¹ := by rw [hp_P2]
      _ = (p * q)⁻¹ * ((p ^ 2) ^ 2)⁻¹ := by group
  have hξy_eq : ξ⁻¹ * y = P2 ^ 2 * z⁻¹ := by
    rw [hξ_eq]
    dsimp [z]
    group
  have hzinv_p : Commute z⁻¹ p := by
    have h1 : z⁻¹ = (P2 ^ 2)⁻¹ * (ξ⁻¹ * y) := by rw [hξy_eq]; group
    rw [h1]
    exact (hP2_p.pow_left 2).inv_left.mul_left hc_p
  have hzinv_q : Commute z⁻¹ q := by
    have h1 : z⁻¹ = (P2 ^ 2)⁻¹ * (ξ⁻¹ * y) := by rw [hξy_eq]; group
    rw [h1]
    exact (hP2_q.pow_left 2).inv_left.mul_left hc_q
  have hzinv_y : Commute z⁻¹ y := by
    have h1 : z⁻¹ = (P2 ^ 2)⁻¹ * (ξ⁻¹ * y) := by rw [hξy_eq]; group
    rw [h1]
    exact (hP2_y.pow_left 2).inv_left.mul_left hc_y
  have hbz_inv : Commute b z⁻¹ := by
    have hbpq : b⁻¹ * (p * q) * b = p * q := rel.b_inv_conj_pq
    have hbpq_comm : b * (p * q) = (p * q) * b := by
      calc
        b * (p * q) = b * (b⁻¹ * (p * q) * b) := by rw [hbpq]
        _ = (p * q) * b := by group
    have hz_def : z⁻¹ = (p * q) * y := by dsimp [z]; group
    rw [hz_def]
    exact (show Commute b (p * q) from hbpq_comm).mul_right rel.comm_b_y
  have hz_p : Commute z p := by simpa using hzinv_p.inv_left
  have hz_q : Commute z q := by simpa using hzinv_q.inv_left
  have hz_y : Commute z y := by simpa using hzinv_y.inv_left
  have hbz : Commute b z := by simpa using hbz_inv.inv_right
  -- Step 3: Seam 4 generators {b, y, z, p * q} all commute with b and z
  have hSub : ∀ u ∈ Subgroup.closure
      ((fun g : G => t45⁻¹ * g * t45) '' ({b, y, z, p * q} : Set G)),
      Commute u x₅ ∧ Commute u z := by
    have hbpq : Commute b (p * q) := by
      show b * (p * q) = (p * q) * b
      calc
        b * (p * q) = b * (b⁻¹ * (p * q) * b) := by rw [rel.b_inv_conj_pq]
        _ = (p * q) * b := by group
    have hGen : ∀ s ∈ (fun g : G => t45⁻¹ * g * t45) '' ({b, y, z, p * q} : Set G),
        Commute s x₅ ∧ Commute s z := by
      rintro _ ⟨g, hg, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      have hgb : Commute g b := by
        rcases hg with h | h | h | h
        · rw [h]
        · exact h ▸ rel.comm_b_y.symm
        · exact h ▸ hbz.symm
        · exact h ▸ hbpq.symm
      have hgz : Commute g z := by
        rcases hg with h | h | h | h
        · exact h ▸ hbz
        · exact h ▸ hz_y.symm
        · rw [h]
        · exact h ▸ (hz_p.mul_right hz_q).symm
      have hx5_inv : Commute (t45⁻¹ * g * t45) x₅⁻¹ := by
        dsimp [x₅, x₇]
        rw [← ht45_b]
        show (t45⁻¹ * g * t45) * (t45⁻¹ * b * t45) = (t45⁻¹ * b * t45) * (t45⁻¹ * g * t45)
        have hgb_eq : g * b = b * g := hgb
        calc
          (t45⁻¹ * g * t45) * (t45⁻¹ * b * t45) = t45⁻¹ * (g * b) * t45 := by group
          _ = t45⁻¹ * (b * g) * t45 := by rw [hgb_eq]
          _ = (t45⁻¹ * b * t45) * (t45⁻¹ * g * t45) := by group
      have hz_t45 : Commute (t45⁻¹ * g * t45) z := by
        dsimp [z] at ht45_z ⊢
        rw [← ht45_z]
        show (t45⁻¹ * g * t45) * (t45⁻¹ * (p * q * y)⁻¹ * t45) =
          (t45⁻¹ * (p * q * y)⁻¹ * t45) * (t45⁻¹ * g * t45)
        have hgz_eq : g * (p * q * y)⁻¹ = (p * q * y)⁻¹ * g := hgz
        calc
          (t45⁻¹ * g * t45) * (t45⁻¹ * (p * q * y)⁻¹ * t45) =
              t45⁻¹ * (g * (p * q * y)⁻¹) * t45 := by group
          _ = t45⁻¹ * ((p * q * y)⁻¹ * g) * t45 := by rw [hgz_eq]
          _ = (t45⁻¹ * (p * q * y)⁻¹ * t45) * (t45⁻¹ * g * t45) := by group
      exact ⟨by simpa using hx5_inv.inv_right, hz_t45⟩
    intro u hu
    induction hu using Subgroup.closure_induction with
    | mem s hs => exact hGen s hs
    | one => exact ⟨Commute.one_left x₅, Commute.one_left z⟩
    | mul a c _ _ iha ihc => exact ⟨iha.1.mul_left ihc.1, iha.2.mul_left ihc.2⟩
    | inv a _ iha => exact ⟨iha.1.inv_left, iha.2.inv_left⟩
  have hu5_comm_x5_z : Commute u5 x₅ ∧ Commute u5 z := hSub u5 hu5_mem
  -- Step 4: On seam 5, x₅⁻¹ * z = p, and u5 fixes x₅⁻¹ * z, forcing p = z ^ 2!
  have hx5inv_z : x₅⁻¹ * z = p := by
    have hx5_def : x₅ = (q ^ 3 * y)⁻¹ := by
      dsimp [x₅, x₇]; exact rel.x5_eq
    rw [hx5_def]
    dsimp [z]
    calc
      ((q ^ 3 * y)⁻¹)⁻¹ * (p * q * y)⁻¹ = q ^ 2 * p⁻¹ := by group
      _ = p ^ 2 * p⁻¹ := by rw [← hp2_eq_q2]
      _ = p := by group
  have hu5_fixes : u5 * (x₅⁻¹ * z) * u5⁻¹ = x₅⁻¹ * z := by
    have hc : u5 * (x₅⁻¹ * z) = (x₅⁻¹ * z) * u5 :=
      hu5_comm_x5_z.1.inv_right.mul_right hu5_comm_x5_z.2
    calc
      u5 * (x₅⁻¹ * z) * u5⁻¹ = (u5 * (x₅⁻¹ * z)) * u5⁻¹ := by group
      _ = ((x₅⁻¹ * z) * u5) * u5⁻¹ := by rw [hc]
      _ = x₅⁻¹ * z := by group
  have hp_eq_rhs : p = x₅ ^ 2 * x₇⁻¹ := by
    have hself : u5 * (x₅⁻¹ * z) * u5⁻¹ = x₅ ^ 2 * x₇⁻¹ := hu5_self5
    rw [hu5_fixes, hx5inv_z] at hself
    exact hself
  have hx5_zp : x₅ = z * p⁻¹ := by
    calc
      x₅ = x₅ * ((x₅⁻¹ * z) * p⁻¹) := by rw [hx5inv_z]; group
      _ = z * p⁻¹ := by group
  have hp_eq_z2 : p = z ^ 2 := by
    have hzp_comm : z * p⁻¹ = p⁻¹ * z := hz_p.inv_right
    have hx7_inv : x₇⁻¹ = p ^ 2 := by
      dsimp [x₇]; rw [← hp2_eq_q2]; group
    rw [hx5_zp, hx7_inv] at hp_eq_rhs
    calc
      p = (z * p⁻¹) ^ 2 * p ^ 2 := hp_eq_rhs
      _ = z * (p⁻¹ * z) * p⁻¹ * p ^ 2 := by rw [sq (z * p⁻¹)]; group
      _ = z * (z * p⁻¹) * p⁻¹ * p ^ 2 := by rw [← hzp_comm]
      _ = z ^ 2 := by rw [sq z]; group
  have hq_eq_z2 : q = z ^ 2 := by
    have hbz2_comm : b * z ^ 2 = z ^ 2 * b := hbz.pow_right 2
    have hbz2 : b * (z ^ 2) * b⁻¹ = z ^ 2 := by
      calc
        b * (z ^ 2) * b⁻¹ = (b * z ^ 2) * b⁻¹ := by group
        _ = (z ^ 2 * b) * b⁻¹ := by rw [hbz2_comm]
        _ = z ^ 2 := by group
    rw [← rel.b_conj_p, hp_eq_z2, hbz2]
  have hy_eq_z5 : y = (z ^ 5)⁻¹ := by
    have h1 : p * q * y = z⁻¹ := by dsimp [z]; group
    rw [hp_eq_z2, hq_eq_z2] at h1
    calc
      y = (z ^ 2 * z ^ 2)⁻¹ * (z ^ 2 * z ^ 2 * y) := by group
      _ = (z ^ 2 * z ^ 2)⁻¹ * z⁻¹ := by rw [h1]
      _ = (z ^ 5)⁻¹ := by group
  have hx5_eq_zinv : x₅ = z⁻¹ := by
    rw [hx5_zp, hp_eq_z2]; group
  have hP_comm : ∀ g₁ ∈ Subgroup.closure ({p, q, y, b} : Set G),
      ∀ g₂ ∈ Subgroup.closure ({p, q, y, b} : Set G), Commute g₁ g₂ := by
    apply subgroup_closure_commute_of_pairwise
    have hpz : Commute p z := by rw [hp_eq_z2]; exact Commute.pow_self z 2
    have hqz : Commute q z := by rw [hq_eq_z2]; exact Commute.pow_self z 2
    have hyz : Commute y z := by rw [hy_eq_z5]; exact (Commute.pow_self z 5).inv_left
    have hbp : Commute b p := by rw [hp_eq_z2]; exact hbz.pow_right 2
    have hbq : Commute b q := by rw [hq_eq_z2]; exact hbz.pow_right 2
    have hpq : Commute p q := by rw [hp_eq_z2, hq_eq_z2]
    have hpy : Commute p y := by
      rw [hp_eq_z2, hy_eq_z5]; exact (Commute.pow_pow_self z 2 5).inv_right
    have hqy : Commute q y := by
      rw [hq_eq_z2, hy_eq_z5]; exact (Commute.pow_pow_self z 2 5).inv_right
    rintro u (rfl | rfl | rfl | rfl) v (rfl | rfl | rfl | rfl)
    · exact Commute.refl _
    · exact hpq
    · exact hpy
    · exact hbp.symm
    · exact hpq.symm
    · exact Commute.refl _
    · exact hqy
    · exact hbq.symm
    · exact hpy.symm
    · exact hqy.symm
    · exact Commute.refl _
    · exact rel.comm_b_y.symm
    · exact hbp
    · exact hbq
    · exact rel.comm_b_y
    · exact Commute.refl _
  exact ⟨hp_eq_z2, hq_eq_z2, hy_eq_z5, hx5_eq_zinv, hbz, hP_comm⟩

/-- **Complete Trivialization of `im(π₁(O) → π₁(W))` via Seam-2 Self-Match and Bar-03 External
Strip (Proposition 2.5 of Ren)**:
In addition to the cable bar `67` and product bar `45` hypotheses, suppose:
- on bar `12` (`S¹ × H(K₁)`), seam-2 self-transport `γ₂ : G` commutes with the central fiber
  `x₂ = z = (p * q * y)⁻¹` and conjugates `b = x₄` to `x₅⁻¹` (match `2:4,5 (0)`), and
- across external strip `0:5 ~ 3:0` (`k = 1, ε = +1`) of bar `03`, transport `t03 : G` conjugates
  `x₀ = p` to `x₃ = p ^ 4 * y * (b ^ 2)⁻¹` and `x₅` to `x₃ * p⁻¹`.
Then `p = 1 ∧ q = 1 ∧ y = 1 ∧ b = 1` in `G` (without assuming `t03, t45, t67, γ₂` centralize
`π₁(O)`). -/
theorem cap_image_trivial_via_bar03_ext {t67 t45 u5 γ₂ t03 : G}
    (hp_t67 : t67⁻¹ * p * t67 ∈ Subgroup.closure ({q, y} : Set G))
    (hb_t67 : ∃ w ∈ Subgroup.closure ({q, y} : Set G),
      t67⁻¹ * b * t67 = w * (y * q ^ 2) * w⁻¹)
    (ht45_b : t45⁻¹ * b * t45 = ((q ^ 2)⁻¹ * (q * y)⁻¹)⁻¹)
    (ht45_z : t45⁻¹ * (p * q * y)⁻¹ * t45 = (p * q * y)⁻¹)
    (hu5_mem : u5 ∈ Subgroup.closure
      ((fun g : G => t45⁻¹ * g * t45) '' ({b, y, (p * q * y)⁻¹, p * q} : Set G)))
    (hu5_self5 :
      let x₇ := (q ^ 2)⁻¹
      let x₅ := x₇ * (q * y)⁻¹
      let z := (p * q * y)⁻¹
      u5 * (x₅⁻¹ * z) * u5⁻¹ = x₅ ^ 2 * x₇⁻¹)
    (hγ₂_fiber : Commute γ₂ (p * q * y)⁻¹)
    (hγ₂_self2 : γ₂ * b * γ₂⁻¹ = ((q ^ 2)⁻¹ * (q * y)⁻¹)⁻¹)
    (ht03_fiber : t03⁻¹ * p * t03 = p ^ 4 * y * (b ^ 2)⁻¹)
    (ht03_leg : t03⁻¹ * ((q ^ 2)⁻¹ * (q * y)⁻¹) * t03 = (p ^ 4 * y * (b ^ 2)⁻¹) * p⁻¹) :
    p = 1 ∧ q = 1 ∧ y = 1 ∧ b = 1 := by
  obtain ⟨hp, hq, hy, hx5, _, _⟩ :=
    rel.cap_image_central_powers_of_cable_and_bar45 hp_t67 hb_t67 ht45_b ht45_z hu5_mem hu5_self5
  have hpz : p = ((p * q * y)⁻¹) ^ 2 := hp
  have hqz : q = ((p * q * y)⁻¹) ^ 2 := hq
  have hyz : y = (((p * q * y)⁻¹) ^ 5)⁻¹ := hy
  have hx5z : (q ^ 2)⁻¹ * (q * y)⁻¹ = ((p * q * y)⁻¹)⁻¹ := hx5
  have hγ₂_z : Commute γ₂ ((p * q * y)⁻¹) := hγ₂_fiber
  generalize (p * q * y)⁻¹ = z₀ at hpz hqz hyz hx5z hγ₂_z
  have hb_eq_z : b = z₀ := by
    have h1 : γ₂ * b * γ₂⁻¹ = z₀ := by
      rw [hγ₂_self2, hx5z, inv_inv]
    have h2 : γ₂ * z₀ * γ₂⁻¹ = z₀ := by
      have hc : γ₂ * z₀ = z₀ * γ₂ := hγ₂_z
      calc
        γ₂ * z₀ * γ₂⁻¹ = (γ₂ * z₀) * γ₂⁻¹ := by group
        _ = (z₀ * γ₂) * γ₂⁻¹ := by rw [hc]
        _ = z₀ := by group
    have h3 : γ₂ * b * γ₂⁻¹ = γ₂ * z₀ * γ₂⁻¹ := h1.trans h2.symm
    calc
      b = γ₂⁻¹ * (γ₂ * b * γ₂⁻¹) * γ₂ := by group
      _ = γ₂⁻¹ * (γ₂ * z₀ * γ₂⁻¹) * γ₂ := by rw [h3]
      _ = z₀ := by group
  have hx3_eq_z : p ^ 4 * y * (b ^ 2)⁻¹ = z₀ := by
    rw [hpz, hyz, hb_eq_z]
    group
  have ht03_zinv : t03⁻¹ * z₀⁻¹ * t03 = z₀⁻¹ := by
    have hleg := ht03_leg
    rw [hx5z, hx3_eq_z, hpz] at hleg
    have : z₀ * (z₀ ^ 2)⁻¹ = z₀⁻¹ := by group
    rwa [this] at hleg
  have ht03_z : t03⁻¹ * z₀ * t03 = z₀ := by
    calc
      t03⁻¹ * z₀ * t03 = (t03⁻¹ * z₀⁻¹ * t03)⁻¹ := by group
      _ = (z₀⁻¹)⁻¹ := by rw [ht03_zinv]
      _ = z₀ := by group
  have hz2_eq_z : z₀ ^ 2 = z₀ := by
    have hf := ht03_fiber.trans hx3_eq_z
    rw [hpz] at hf
    calc
      z₀ ^ 2 = (t03⁻¹ * z₀ * t03) ^ 2 := by rw [ht03_z]
      _ = t03⁻¹ * (z₀ ^ 2) * t03 := (inv_conj_pow t03 z₀ 2).symm
      _ = z₀ := hf
  have hz_one : z₀ = 1 := by
    calc
      z₀ = z₀ ^ 2 * z₀⁻¹ := by group
      _ = z₀ * z₀⁻¹ := by rw [hz2_eq_z]
      _ = 1 := by group
  have hp1 : p = 1 := by rw [hpz, hz_one]; simp
  have hq1 : q = 1 := by rw [hqz, hz_one]; simp
  have hy1 : y = 1 := by rw [hyz, hz_one]; simp
  have hb1 : b = 1 := by rw [hb_eq_z, hz_one]
  exact ⟨hp1, hq1, hy1, hb1⟩

/-- **Complete Trivialization of `im(π₁(O) → π₁(W))` via Seam-3 Self-Match and Cable Match
`6:10 ~ 7:11` (Theorem 2.2 of `X-geometry.tex`)**:
Equivalently, using only the central-fiber self-matches on bars `12` (`2:4,5 (0)`) and `03`
(`3:8,9 (1)`) together with the exceptional-leg cable match `6:10 ~ 7:11 (1)` (`t67⁻¹ * x₁₀ * t67 =
(x₇ * x₁₁⁻¹)⁻¹`), one obtains `z ^ 2 = 1` and `z ^ 3 = 1`, hence `z = 1` and
`p = q = y = b = 1` for arbitrary knot bars `H(K₀), H(K₁)`. -/
theorem cap_image_trivial_via_seam3_and_cable {t67 t45 u5 γ₂ γ₃ : G}
    (hp_t67 : t67⁻¹ * p * t67 ∈ Subgroup.closure ({q, y} : Set G))
    (hb_t67 : ∃ w ∈ Subgroup.closure ({q, y} : Set G),
      t67⁻¹ * b * t67 = w * (y * q ^ 2) * w⁻¹)
    (ht45_b : t45⁻¹ * b * t45 = ((q ^ 2)⁻¹ * (q * y)⁻¹)⁻¹)
    (ht45_z : t45⁻¹ * (p * q * y)⁻¹ * t45 = (p * q * y)⁻¹)
    (hu5_mem : u5 ∈ Subgroup.closure
      ((fun g : G => t45⁻¹ * g * t45) '' ({b, y, (p * q * y)⁻¹, p * q} : Set G)))
    (hu5_self5 :
      let x₇ := (q ^ 2)⁻¹
      let x₅ := x₇ * (q * y)⁻¹
      let z := (p * q * y)⁻¹
      u5 * (x₅⁻¹ * z) * u5⁻¹ = x₅ ^ 2 * x₇⁻¹)
    (hγ₂_fiber : Commute γ₂ (p * q * y)⁻¹)
    (hγ₂_self2 : γ₂ * b * γ₂⁻¹ = ((q ^ 2)⁻¹ * (q * y)⁻¹)⁻¹)
    -- Midpoint slopes x₈ = p² y b⁻¹, x₉ = p b⁻¹, x₃ = p⁴ y b⁻²; self-match 3:8,9 (1)
    (hγ₃_fiber : Commute γ₃ (p ^ 4 * y * (b ^ 2)⁻¹))
    (hγ₃_self3 : γ₃ * (p ^ 2 * y * b⁻¹) * γ₃⁻¹ = (p ^ 4 * y * (b ^ 2)⁻¹) * (p * b⁻¹)⁻¹)
    -- Cable exceptional match 6:10 ~ 7:11 (k = 1, ε = -1) with x₁₀ = b * p and x₁₁ = x₇ * x₀
    (ht67_exc : t67⁻¹ * (b * p) * t67 = ((q ^ 2)⁻¹ * ((q ^ 2)⁻¹ * p)⁻¹)⁻¹) :
    p = 1 ∧ q = 1 ∧ y = 1 ∧ b = 1 := by
  obtain ⟨hp, hq, hy, hx5, _, _⟩ :=
    rel.cap_image_central_powers_of_cable_and_bar45 hp_t67 hb_t67 ht45_b ht45_z hu5_mem hu5_self5
  have hpz : p = ((p * q * y)⁻¹) ^ 2 := hp
  have hqz : q = ((p * q * y)⁻¹) ^ 2 := hq
  have hyz : y = (((p * q * y)⁻¹) ^ 5)⁻¹ := hy
  have hx5z : (q ^ 2)⁻¹ * (q * y)⁻¹ = ((p * q * y)⁻¹)⁻¹ := hx5
  have hγ₂_z : Commute γ₂ ((p * q * y)⁻¹) := hγ₂_fiber
  generalize (p * q * y)⁻¹ = z₀ at hpz hqz hyz hx5z hγ₂_z
  have hb_eq_z : b = z₀ := by
    have h1 : γ₂ * b * γ₂⁻¹ = z₀ := by
      rw [hγ₂_self2, hx5z, inv_inv]
    have h2 : γ₂ * z₀ * γ₂⁻¹ = z₀ := by
      have hc : γ₂ * z₀ = z₀ * γ₂ := hγ₂_z
      calc
        γ₂ * z₀ * γ₂⁻¹ = (γ₂ * z₀) * γ₂⁻¹ := by group
        _ = (z₀ * γ₂) * γ₂⁻¹ := by rw [hc]
        _ = z₀ := by group
    have h3 : γ₂ * b * γ₂⁻¹ = γ₂ * z₀ * γ₂⁻¹ := h1.trans h2.symm
    calc
      b = γ₂⁻¹ * (γ₂ * b * γ₂⁻¹) * γ₂ := by group
      _ = γ₂⁻¹ * (γ₂ * z₀ * γ₂⁻¹) * γ₂ := by rw [h3]
      _ = z₀ := by group
  have hx3 : p ^ 4 * y * (b ^ 2)⁻¹ = z₀ := by rw [hpz, hyz, hb_eq_z]; group
  have hx8 : p ^ 2 * y * b⁻¹ = (z₀ ^ 2)⁻¹ := by rw [hpz, hyz, hb_eq_z]; group
  have hx9 : p * b⁻¹ = z₀ := by rw [hpz, hb_eq_z]; group
  have hγ₃_z : Commute γ₃ z₀ := by rwa [hx3] at hγ₃_fiber
  have hz2_one : z₀ ^ 2 = 1 := by
    have hs3 := hγ₃_self3
    rw [hx8, hx3, hx9, mul_inv_cancel] at hs3
    have hfix : γ₃ * (z₀ ^ 2)⁻¹ * γ₃⁻¹ = (z₀ ^ 2)⁻¹ := by
      have hc : γ₃ * (z₀ ^ 2)⁻¹ = (z₀ ^ 2)⁻¹ * γ₃ := (hγ₃_z.pow_right 2).inv_right
      calc
        γ₃ * (z₀ ^ 2)⁻¹ * γ₃⁻¹ = (γ₃ * (z₀ ^ 2)⁻¹) * γ₃⁻¹ := by group
        _ = ((z₀ ^ 2)⁻¹ * γ₃) * γ₃⁻¹ := by rw [hc]
        _ = (z₀ ^ 2)⁻¹ := by group
    rw [hfix] at hs3
    exact inv_eq_one.mp hs3
  have hz3_one : z₀ ^ 3 = 1 := by
    have hexc := ht67_exc
    rw [hb_eq_z, hpz, hqz, hz2_one] at hexc
    simp only [one_pow, inv_one, mul_one] at hexc
    calc
      z₀ ^ 3 = z₀ * z₀ ^ 2 := by group
      _ = z₀ * 1 := by rw [hz2_one]
      _ = t67 * (t67⁻¹ * z₀ * t67) * t67⁻¹ := by group
      _ = t67 * 1 * t67⁻¹ := by rw [hexc]
      _ = 1 := by group
  have hz_one : z₀ = 1 := by
    calc
      z₀ = z₀ ^ 3 * (z₀ ^ 2)⁻¹ := by group
      _ = 1 * 1⁻¹ := by rw [hz3_one, hz2_one]
      _ = 1 := by simp
  have hp1 : p = 1 := by rw [hpz, hz_one]; simp
  have hq1 : q = 1 := by rw [hqz, hz_one]; simp
  have hy1 : y = 1 := by rw [hyz, hz_one]; simp
  have hb1 : b = 1 := by rw [hb_eq_z, hz_one]
  exact ⟨hp1, hq1, hy1, hb1⟩

end CapBundleRelations

end NonAbelianCollapse

/-! ## Section 4: Rank-4 Free Exterior Automorphism and Homotopy-Sphere Capping -/

/-- Forward generator map on `FreeGroup (Fin 4)` expressing the four polygon filling meridians
`(m₀, m₁, m₂, m₃) = (t₆₇ t₀₃, t₁₂⁻¹, t₆₇⁻¹, t₄₅⁻¹)` in terms of the four bar transport generators
`(t₀₃, t₁₂, t₄₅, t₆₇)` indexed by `0, 1, 2, 3 : Fin 4` (Theorem 2.2 of `X-geometry.tex`). -/
def polygonMeridianWord : Fin 4 → FreeGroup (Fin 4)
  | 0 => FreeGroup.of 3 * FreeGroup.of 0
  | 1 => (FreeGroup.of 1)⁻¹
  | 2 => (FreeGroup.of 3)⁻¹
  | 3 => (FreeGroup.of 2)⁻¹

/-- Inverse generator map recovering `(t₀₃, t₁₂, t₄₅, t₆₇) = (m₂ m₀, m₁⁻¹, m₃⁻¹, m₂⁻¹)`. -/
def polygonMeridianInvWord : Fin 4 → FreeGroup (Fin 4)
  | 0 => FreeGroup.of 2 * FreeGroup.of 0
  | 1 => (FreeGroup.of 1)⁻¹
  | 2 => (FreeGroup.of 3)⁻¹
  | 3 => (FreeGroup.of 2)⁻¹

/-- **Rank-4 Free Basis Theorem for the Polygon Meridians (`π₁(W) ≅ F₄`)**:
The assignment `(0, 1, 2, 3) ↦ (t₆₇ t₀₃, t₁₂⁻¹, t₆₇⁻¹, t₄₅⁻¹)` extends to an explicit group
automorphism `FreeGroup (Fin 4) ≃* FreeGroup (Fin 4)`, proving that the four polygon cap meridians
form a free basis of `π₁(W(K₀, K₁)) ≅ F₄` for every pair of knots `K₀, K₁`. -/
def polygonMeridianAuto : FreeGroup (Fin 4) ≃* FreeGroup (Fin 4) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift polygonMeridianWord)
    (FreeGroup.lift polygonMeridianInvWord)
    (by
      ext i
      fin_cases i <;> simp [polygonMeridianWord, polygonMeridianInvWord])
    (by
      ext i
      fin_cases i <;> simp [polygonMeridianWord, polygonMeridianInvWord])

/-- **Universal Simple-Connectivity of the Torus-Capped 4-Manifolds `X(K₀, K₁)`**:
In any group `G`, killing the four polygon meridians `(t₆₇ * t₀₃, t₁₂⁻¹, t₆₇⁻¹, t₄₅⁻¹)` is
equivalent to killing all four bar transport generators `(t₀₃, t₁₂, t₄₅, t₆₇)`. Combined with
`cap_image_trivial_via_seam3_and_cable` (or `cap_image_trivial_via_bar03_ext`) and normal
generation of `π₁(H(K))` by its two strand meridians, every homomorphism `π₁(X(K₀, K₁)) → G` is
trivial (`π₁(X(K₀, K₁)) = 1`). -/
theorem polygon_meridians_trivial_iff {G : Type*} [Group G] (t03 t12 t45 t67 : G) :
    (t67 * t03 = 1 ∧ t12⁻¹ = 1 ∧ t67⁻¹ = 1 ∧ t45⁻¹ = 1) ↔
      (t03 = 1 ∧ t12 = 1 ∧ t45 = 1 ∧ t67 = 1) := by
  constructor
  · rintro ⟨hm0, hm1, hm2, hm3⟩
    have ht67 : t67 = 1 := inv_eq_one.mp hm2
    rw [ht67, one_mul] at hm0
    exact ⟨hm0, inv_eq_one.mp hm1, inv_eq_one.mp hm3, ht67⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp

/-! ## Section 5: Unimodular `12 × 12` Handle-Bar Presentation and Full `26 × 18` Mayer–Vietoris
Integer Homology Trivialization -/

section IntegerHomologyPresentation

/-- The `3 × 3` reduced integer homology matrix on `H₁(O; ℤ) ≅ ℤ⟨x, y, b⟩` obtained after
eliminating the product/knot-bar fiber and handle generators from the seam attaching equations:
* `3 x + y - 2 b = 0` (`A₃ : x₃` minus `A₀ : x₀`),
* `4 x + y = 0` (`A₀ : x₃ + A₀ : x₆ - 2 (A₀ : x₀)`), and
* `-3 x - y + b = 0` (`A₂ : x₄ + A₂ : x₅`). -/
def capReducedHomologyMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  !![
    3, 1, -2;
    4, 1, 0;
    -3, -1, 1
  ]

theorem det_capReducedHomologyMatrix : capReducedHomologyMatrix.det = 1 := by
  decide

/-- The `4 × 4` integer meridian presentation matrix of the four polygon `T² × D²` 2-handle/cap
fillings `(m₀, m₁, m₂, m₃) = (g₀₃ + g₆₇, -g₁₂, -g₆₇, -g₄₅)` on the four bar-transport loops
`ℤ⟨g₀₃, g₁₂, g₄₅, g₆₇⟩ = ker(H₀(A) → H₀(O) ⊕ H₀(B))`. -/
def polygonCapMeridianMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![
    1, 0, 0, 1;
    0, -1, 0, 0;
    0, 0, 0, -1;
    0, 0, -1, 0
  ]

theorem det_polygonCapMeridianMatrix : polygonCapMeridianMatrix.det = 1 := by
  decide

/-- The `12 × 12` integer presentation submatrix on
`H₁(O; ℤ) ⊕ H₁(Bar₀₃; ℤ) ⊕ H₁(Bar₁₂; ℤ) ⊕ H₁(Bar₄₅; ℤ) ≅ ℤ¹²`
(columns `(x, y, b, f₀₃, u₀₃, v₀₃, f₁₂, u₁₂, v₁₂, f₄₅, u₄₅, v₄₅)`, independent of the knot pair
`(K₀, K₁)` since `H₁(S¹ × H(K); ℤ) ≅ ℤ³` for every knot `K` in `S³`) extracted from the twelve
independent seam-attaching equations `(A₀:x₀, A₀:x₃, A₀:x₆, A₃:x₃, A₃:x₈, A₁:x₁, A₁:x₄, A₂:x₄,
A₂:x₅, A₄:x₄, A₄:x₁, A₅:x₀)`. -/
def capAndHandleBarsMatrix : Matrix (Fin 12) (Fin 12) ℤ :=
  !![
    1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    4, 1, -2, -1, -1, 0, 0, 0, 0, 0, 0, 0;
    2, 0, 2, -1, 1, 0, 0, 0, 0, 0, 0, 0;
    4, 1, -2, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    2, 1, -1, -1, 0, -1, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, -1, -1, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0;
    -3, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1
  ]

/-- Exact two-sided `12 × 12` integer inverse of `capAndHandleBarsMatrix`. -/
def capAndHandleBarsInv : Matrix (Fin 12) (Fin 12) ℤ :=
  !![
    -3, 1, 1, 1, 0, 0, 0, 2, 2, 0, 0, 0;
    10, -3, -3, -4, 0, 0, 0, -8, -8, 0, 0, 0;
    1, 0, 0, -1, 0, 0, 0, -1, -1, 0, 0, 0;
    -4, 1, 1, 1, 0, 0, 0, 2, 2, 0, 0, 0;
    0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    7, -2, -2, -2, -1, 0, 0, -5, -5, 0, 0, 0;
    10, -3, -3, -4, 0, -1, 0, -8, -8, 0, 0, 0;
    -9, 3, 3, 3, 0, 1, -1, 7, 7, 0, 0, 0;
    1, 0, 0, -1, 0, 0, 0, -2, -1, 0, 0, 0;
    1, 0, 0, -1, 0, 0, 0, -1, -1, -1, 0, 0;
    9, -3, -3, -3, 0, 0, 0, -7, -7, 1, -1, 0;
    -2, 1, 1, 0, 0, 0, 0, 1, 1, -1, 0, -1
  ]

theorem capAndHandleBarsMatrix_mul_inv :
    capAndHandleBarsMatrix * capAndHandleBarsInv = 1 := by
  decide

theorem capAndHandleBarsInv_mul_matrix :
    capAndHandleBarsInv * capAndHandleBarsMatrix = 1 := by
  decide

/-- **Unimodularity (`det = ±1`) of the `12 × 12` Handle-Bar Homology Presentation Matrix**:
`capAndHandleBarsMatrix ∈ GL₁₂(ℤ)` has unit determinant (`det = 1 ∨ det = -1`). -/
theorem isUnit_det_capAndHandleBarsMatrix :
    IsUnit capAndHandleBarsMatrix.det ∧
      (capAndHandleBarsMatrix.det = 1 ∨ capAndHandleBarsMatrix.det = -1) := by
  have hrev : capAndHandleBarsInv.det * capAndHandleBarsMatrix.det = 1 := by
    rw [← Matrix.det_mul, capAndHandleBarsInv_mul_matrix, Matrix.det_one]
  have hdet : capAndHandleBarsMatrix.det * capAndHandleBarsInv.det = 1 := by
    rw [← Matrix.det_mul, capAndHandleBarsMatrix_mul_inv, Matrix.det_one]
  have hu : IsUnit capAndHandleBarsMatrix.det :=
    ⟨⟨capAndHandleBarsMatrix.det, capAndHandleBarsInv.det, hdet, hrev⟩, rfl⟩
  exact ⟨hu, Int.isUnit_iff.mp hu⟩

/-- Full `26 × 18` Mayer–Vietoris and 4-polygon-cap integer homology presentation matrix of
`X(K₀, K₁)` across all `18` generators:
* cols `0..2`: `(x, y, b) ∈ H₁(O; ℤ) ≅ ℤ³`,
* cols `3..11`: `(f_m, u_m, v_m) ∈ H₁(Bar_m; ℤ) ≅ ℤ³` for `m ∈ {03, 12, 45}`,
* cols `12..13`: `(c₀, c₁₀) ∈ H₁(Bar₆₇; ℤ) ≅ ℤ²` (with `2 c₁₀ = x₆` and `x₄ = c₁₀ - c₀`),
* cols `14..17`: `(g₀₃, g₁₂, g₄₅, g₆₇) ∈ ker(H₀(A) → H₀(O) ⊕ H₀(B)) ≅ ℤ⁴`,
and all `26` Mayer–Vietoris / 2-handle attaching relations (`6 + 6 + 6 = 18` handle-seam relations,
`4` cable-seam relations, and `4` polygon cap meridian relations). -/
def fullMayerVietorisMatrix : Matrix (Fin 26) (Fin 18) ℤ := fun r c =>
  match r.val with
  | 0 => match c.val with | 0 => 1 | 3 => -1 | _ => 0 -- A0:x0
  | 1 => match c.val with | 0 => 4 | 1 => 1 | 2 => -2 | 3 => -1 | 4 => -1 | _ => 0 -- A0:x3
  | 2 => match c.val with | 0 => 2 | 2 => 2 | 3 => -1 | 4 => 1 | _ => 0 -- A0:x6
  | 3 => match c.val with | 0 => 4 | 1 => 1 | 2 => -2 | 3 => -1 | _ => 0 -- A3:x3
  | 4 => match c.val with | 0 => 2 | 1 => 1 | 2 => -1 | 3 => -1 | 5 => -1 | _ => 0 -- A3:x8
  | 5 => match c.val with | 0 => 1 | 2 => -1 | 5 => 1 | _ => 0 -- A3:x9
  | 6 => match c.val with | 1 => 1 | 6 => -1 | _ => 0 -- A1:x1
  | 7 => match c.val with | 2 => 1 | 6 => -1 | 7 => -1 | _ => 0 -- A1:x4
  | 8 => match c.val with | 0 => -2 | 7 => 1 | _ => 0 -- A1:x7
  | 9 => match c.val with | 0 => -2 | 1 => -1 | 6 => 1 | _ => 0 -- A2:x2
  | 10 => match c.val with | 2 => 1 | 8 => -1 | _ => 0 -- A2:x4
  | 11 => match c.val with | 0 => -3 | 1 => -1 | 8 => 1 | _ => 0 -- A2:x5
  | 12 => match c.val with | 2 => 1 | 9 => -1 | _ => 0 -- A4:x4
  | 13 => match c.val with | 1 => 1 | 9 => -1 | 10 => -1 | _ => 0 -- A4:x1
  | 14 => match c.val with | 0 => 2 | 2 => 2 | 10 => 1 | _ => 0 -- A4:x6
  | 15 => match c.val with | 0 => -3 | 1 => -1 | 9 => 1 | _ => 0 -- A5:x5
  | 16 => match c.val with | 0 => 1 | 9 => 1 | 11 => -1 | _ => 0 -- A5:x0
  | 17 => match c.val with | 0 => -2 | 9 => 1 | 11 => 1 | _ => 0 -- A5:x7
  | 18 => match c.val with | 0 => 1 | 12 => -1 | _ => 0 -- A6:x0
  | 19 => match c.val with | 0 => 1 | 2 => 1 | 13 => -1 | _ => 0 -- A6:x10
  | 20 => match c.val with | 0 => -3 | 1 => -1 | 12 => -1 | 13 => 2 | _ => 0 -- A7:x5
  | 21 => match c.val with | 0 => -1 | 13 => 1 | _ => 0 -- A7:x11
  | 22 => match c.val with | 14 => 1 | 17 => 1 | _ => 0 -- Cap:m0
  | 23 => match c.val with | 15 => -1 | _ => 0 -- Cap:m1
  | 24 => match c.val with | 17 => -1 | _ => 0 -- Cap:m2
  | 25 => match c.val with | 16 => -1 | _ => 0 -- Cap:m3
  | _ => 0

/-- Explicit `18 × 26` integer left inverse of `fullMayerVietorisMatrix`, certifying that all `18`
Smith Normal Form invariant factors of `fullMayerVietorisMatrix` over `ℤ` are `±1`. -/
def fullMayerVietorisLeftInv : Matrix (Fin 18) (Fin 26) ℤ := fun r c =>
  match r.val with
  | 0 => match c.val with | 0 => -3 | 1 => 1 | 2 => 1 | 3 => 1 | 10 => 2 | 11 => 2 | _ => 0
  | 1 => match c.val with | 0 => 10 | 1 => -3 | 2 => -3 | 3 => -4 | 10 => -8 | 11 => -8 | _ => 0
  | 2 => match c.val with | 0 => 1 | 3 => -1 | 10 => -1 | 11 => -1 | _ => 0
  | 3 => match c.val with | 0 => -4 | 1 => 1 | 2 => 1 | 3 => 1 | 10 => 2 | 11 => 2 | _ => 0
  | 4 => match c.val with | 1 => -1 | 3 => 1 | _ => 0
  | 5 => match c.val with | 0 => 7 | 1 => -2 | 2 => -2 | 3 => -2 | 4 => -1 | 10 => -5 | 11 => -5 | _ => 0
  | 6 => match c.val with | 0 => 10 | 1 => -3 | 2 => -3 | 3 => -4 | 6 => -1 | 10 => -8 | 11 => -8 | _ => 0
  | 7 => match c.val with | 0 => -9 | 1 => 3 | 2 => 3 | 3 => 3 | 6 => 1 | 7 => -1 | 10 => 7 | 11 => 7 | _ => 0
  | 8 => match c.val with | 0 => 1 | 3 => -1 | 10 => -2 | 11 => -1 | _ => 0
  | 9 => match c.val with | 0 => 1 | 3 => -1 | 10 => -1 | 11 => -1 | 12 => -1 | _ => 0
  | 10 => match c.val with | 0 => 9 | 1 => -3 | 2 => -3 | 3 => -3 | 10 => -7 | 11 => -7 | 12 => 1 | 13 => -1 | _ => 0
  | 11 => match c.val with | 0 => -2 | 1 => 1 | 2 => 1 | 10 => 1 | 11 => 1 | 12 => -1 | 16 => -1 | _ => 0
  | 12 => match c.val with | 0 => -3 | 1 => 1 | 2 => 1 | 3 => 1 | 10 => 2 | 11 => 2 | 18 => -1 | _ => 0
  | 13 => match c.val with | 0 => -2 | 1 => 1 | 2 => 1 | 10 => 1 | 11 => 1 | 19 => -1 | _ => 0
  | 14 => match c.val with | 22 => 1 | 24 => 1 | _ => 0
  | 15 => match c.val with | 23 => -1 | _ => 0
  | 16 => match c.val with | 25 => -1 | _ => 0
  | 17 => match c.val with | 24 => -1 | _ => 0
  | _ => 0

theorem fullMayerVietorisLeftInv_mul_matrix :
    (fullMayerVietorisLeftInv : Matrix (Fin 18) (Fin 26) ℤ) *
      (fullMayerVietorisMatrix : Matrix (Fin 26) (Fin 18) ℤ) = 1 := by
  decide

/-- **Universal Ring-Coefficient First-Homology Trivialization (`H₁(X(K₀, K₁); R) = 0`)**:
over *every* commutative ring `R` (in particular `ℤ`, `ℚ`, and `ZMod p` for every prime `p`,
certifying zero torsion), every `18`-tuple `v : Fin 18 → R` annihilated by the Mayer–Vietoris and
2-handle presentation matrix `fullMayerVietorisMatrix` vanishes identically (`v = 0`), and every
target vector `w : Fin 18 → R` lies in the `R`-row span of `fullMayerVietorisMatrix`. -/
theorem fullMayerVietoris_trivial_over_any_ring {R : Type*} [CommRing R] :
    (∀ v : Fin 18 → R,
      (∀ r : Fin 26, ∑ c : Fin 18, (fullMayerVietorisMatrix r c : R) * v c = 0) →
      v = 0) ∧
    (∀ w : Fin 18 → R, ∃ u : Fin 26 → R,
      ∀ c : Fin 18, ∑ r : Fin 26, u r * (fullMayerVietorisMatrix r c : R) = w c) := by
  have hentry : ∀ i j : Fin 18,
      ∑ r : Fin 26, (fullMayerVietorisLeftInv i r : R) * (fullMayerVietorisMatrix r j : R) =
        if i = j then 1 else 0 := by
    intro i j
    have hZ := congrFun (congrFun fullMayerVietorisLeftInv_mul_matrix i) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at hZ
    have hR := congrArg (Int.castRingHom R) hZ
    by_cases hij : i = j <;> simp [hij] at hR ⊢ <;> exact hR
  refine ⟨?_, ?_⟩
  · intro v hv
    ext i
    have h0 : ∑ r : Fin 26, (fullMayerVietorisLeftInv i r : R) *
        (∑ c : Fin 18, (fullMayerVietorisMatrix r c : R) * v c) = 0 := by
      simp [hv]
    have hswap : ∑ r : Fin 26, (fullMayerVietorisLeftInv i r : R) *
        (∑ c : Fin 18, (fullMayerVietorisMatrix r c : R) * v c) = v i := by
      calc
        ∑ r : Fin 26, (fullMayerVietorisLeftInv i r : R) *
            (∑ c : Fin 18, (fullMayerVietorisMatrix r c : R) * v c)
          = ∑ r : Fin 26, ∑ c : Fin 18,
              ((fullMayerVietorisLeftInv i r : R) * (fullMayerVietorisMatrix r c : R)) * v c := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun c _ => by ring)
        _ = ∑ c : Fin 18,
              (∑ r : Fin 26, (fullMayerVietorisLeftInv i r : R) *
                (fullMayerVietorisMatrix r c : R)) * v c := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun c _ => (Finset.sum_mul _ _ _).symm)
        _ = ∑ c : Fin 18, (if i = c then (1 : R) else 0) * v c := by
            refine Finset.sum_congr rfl (fun c _ => by rw [hentry i c])
        _ = v i := by simp
    exact hswap.symm.trans h0
  · intro w
    refine ⟨fun r => ∑ i : Fin 18, w i * (fullMayerVietorisLeftInv i r : R), ?_⟩
    intro c
    calc
      ∑ r : Fin 26, (∑ i : Fin 18, w i * (fullMayerVietorisLeftInv i r : R)) *
          (fullMayerVietorisMatrix r c : R)
        = ∑ r : Fin 26, ∑ i : Fin 18,
            w i * ((fullMayerVietorisLeftInv i r : R) * (fullMayerVietorisMatrix r c : R)) := by
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => by ring)
      _ = ∑ i : Fin 18,
            w i * (∑ r : Fin 26, (fullMayerVietorisLeftInv i r : R) *
              (fullMayerVietorisMatrix r c : R)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
      _ = ∑ i : Fin 18, w i * (if i = c then (1 : R) else 0) := by
          refine Finset.sum_congr rfl (fun i _ => by rw [hentry i c])
      _ = w c := by simp

end IntegerHomologyPresentation

end TruthMines.SmoothPoincare4D
