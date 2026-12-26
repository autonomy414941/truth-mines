module

public import TruthMines.Results.StationaryDivergence.Statement.Symbol
import Mathlib.Tactic.Linarith

/-! # The radiation pairing

An invariant phase in 4+1 dimensions has three screen directions.
One is the Killing direction and the orthogonal two-plane has O(2)
symmetry. Write a trace-free symmetric screen amplitude as a scalar,
the two mixed components, and a trace-free symmetric matrix on that
two-plane (diagonal difference and off-diagonal). -/
@[expose] public noncomputable section
namespace TruthMines.Results.StationaryDivergence

namespace Radiation

abbrev Screen := ℝ × (ℝ × ℝ) × (ℝ × ℝ)
abbrev Form := Screen →ₗ[ℝ] Screen →ₗ[ℝ] ℝ

def reflect (z : Screen) : Screen := (z.1, (z.2.1.1, -z.2.1.2), (z.2.2.1, -z.2.2.2))

def half (z : Screen) : Screen := (z.1, -z.2.1, z.2.2)

def quarter (z : Screen) : Screen := (z.1, (-z.2.1.2, z.2.1.1), -z.2.2)

def invariant (B : Form) (A : Screen → Screen) := ∀ z w, B (A z) (A w) = B z w

private theorem separate {B : Form} {A : Screen → Screen}
    (hi : invariant B A) {x y : Screen} (hx : A x = x) (hy : A y = -y) :
    B x y = 0 := by
  have h := hi x y
  rw [hx, hy, map_neg] at h
  linarith

private def scalar (s : ℝ) : Screen := (s,0,0)
private def mix (p : ℝ × ℝ) : Screen := (0,p,0)
private def shear (q : ℝ × ℝ) : Screen := (0,0,q)

private theorem split (s : ℝ) (p q : ℝ × ℝ) :
    (s,p,q) = scalar s + mix p + shear q := by
  simp [scalar, mix, shear, Prod.mk_add_mk]

private theorem on_scalar (B : Form) (alt : ∀ z, B z z = 0) (s t : ℝ) :
    B (scalar s) (scalar t) = 0 := by
  have h (a : ℝ) : scalar a = a • scalar 1 := by
    simp [scalar]
  rw [h s, h t]
  simp only [map_smul, LinearMap.smul_apply, alt, smul_zero]

private theorem on_plane (B : Form) (alt : ∀ z, B z z = 0) (inv : invariant B reflect)
    (embed : ℝ × ℝ → Screen)
    (split₁ : ∀ a b : ℝ, embed (a,b) = a • embed (1,0) + b • embed (0,1))
    (r₁ : reflect (embed (1,0)) = embed (1,0))
    (r₂ : reflect (embed (0,1)) = -embed (0,1)) (p q : ℝ × ℝ) :
    B (embed p) (embed q) = 0 := by
  have h := separate inv r₁ r₂
  have j := alt (embed (1,0) + embed (0,1))
  simp only [map_add, LinearMap.add_apply, alt, h, zero_add, add_zero] at j
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rw [split₁ a b, split₁ c d]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    alt, h, j, smul_zero, add_zero]

/-- An odd total derivative count yields an alternating pairing at
opposite frequencies. No scalar pairing survives the screen symmetry. -/
theorem no_odd_flux (B : Form) (alt : ∀ z, B z z = 0)
    (r : invariant B reflect) (h : invariant B half) (q : invariant B quarter) :
    B = 0 := by
  have skew (z w : Screen) : B w z = - B z w := by
    have hh := alt (z+w)
    simp only [map_add, LinearMap.add_apply, alt] at hh
    linarith
  have mm := on_plane B alt r mix
    (by intro a b; simp [mix, Prod.mk_add_mk]) (by simp [reflect,mix]) (by simp [reflect,mix])
  have ss := on_plane B alt r shear
    (by intro a b; simp [shear, Prod.mk_add_mk]) (by simp [reflect,shear]) (by simp [reflect,shear])
  have sm (a : ℝ) (v : ℝ × ℝ) : B (scalar a) (mix v) = 0 :=
    separate h (by simp [half, scalar]) (by simp [half, mix])
  have tm (a v : ℝ × ℝ) : B (shear a) (mix v) = 0 :=
    separate h (by simp [half, shear]) (by simp [half, mix])
  have st (a : ℝ) (v : ℝ × ℝ) : B (scalar a) (shear v) = 0 :=
    separate q (by simp [quarter,scalar]) (by simp [quarter,shear])
  refine LinearMap.ext (fun ⟨a,p,d⟩ => LinearMap.ext (fun ⟨b,u,v⟩ => ?_))
  change B (a,p,d) (b,u,v) = 0
  rw [split a p d, split b u v]
  simp only [map_add, LinearMap.add_apply, on_scalar B alt, sm, tm, st, mm, ss]
  rw [skew (scalar b) (mix p), skew (scalar b) (shear d), skew (shear v) (mix p),
    sm, st, tm]
  simp

end Radiation

end TruthMines.Results.StationaryDivergence
