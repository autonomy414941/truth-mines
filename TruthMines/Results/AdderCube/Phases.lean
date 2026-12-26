module

public import TruthMines.Results.AdderCube.Operator
public import TruthMines.Results.AdderCube.ThreeSigns
public import TruthMines.Results.AdderCube.FourCycle

/-!
# Choice of phase distribution and the sharp one-coordinate bound
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderCube

open Finset Function Real
open scoped Classical

namespace Index

variable (v : Index)

def pair : Sample := ⟨v.radius, 1, zero_le_one, le_rfl⟩

def cyclic : Sample := ⟨1, 1-v.alpha, sub_nonneg.mpr v.alpha_le, by linarith [v.alpha_pos]⟩

private theorem abs_scale (x : ℝ) : |v.m*x|^v.q = v.m^v.q*|x|^v.q := by
  rw [abs_mul, abs_of_pos v.m_pos, mul_rpow v.m_pos.le (abs_nonneg _)]

private theorem inner_scale (x : ℝ) :
    |v.m*v.tau*x|^v.q = v.m^v.q*(3*v.tau*|x|^v.q) := by
  rw [mul_assoc, v.abs_scale, abs_mul, abs_of_pos v.tau_pos,
    mul_rpow v.tau_pos.le (abs_nonneg _), v.tau_power]

private theorem pair_dual (hq : 3 ≤ v.q) (x y : ℝ) :
    |v.m*(x-v.extreme*y)|^v.q + |v.m*v.tau*(x-v.radius*y)|^v.q +
    |v.m*v.tau*(x+v.radius*y)|^v.q + |v.m*(x+v.extreme*y)|^v.q ≤
      v.m^v.q*v.Z*(x^2+y^2)^(v.q/2) := by
  simp only [abs_scale, inner_scale]
  have hw : v.Z*v.outer = 2 := by
    have := v.tau_pos
    unfold Z outer
    field_simp
    ring
  have hw' : v.Z*(1-v.outer) = 6*v.tau := by linarith [show v.Z = 2+6*v.tau from rfl]
  have hh := mul_le_mul_of_nonneg_left (v.four_point hq x y) v.Z_pos.le
  rw [weighted, mul_add, ← mul_assoc, hw, ← mul_assoc, hw', AdderSquare.sym,
    AdderSquare.sym] at hh
  linarith only [mul_le_mul_of_nonneg_left hh (rpow_nonneg v.m_pos.le v.q)]

theorem pair_bound (hq : 3 ≤ v.q) : v.pair.Bounded v := by
  intro f
  let x := v.pair.re f
  let y := v.pair.im f
  let g : Row := ![v.m*(x-v.extreme*y), v.m*v.tau*(x-v.radius*y),
    v.m*v.tau*(x+v.radius*y), v.m*(x+v.extreme*y)]
  have he : v.pair.energy f = x^2+y^2 := by simp [Sample.energy, x, y, pair]
  rw [he]
  refine v.by_duality (by positivity) f g ?_ (v.pair_dual hq x y)
  have := v.tau_pos
  have h1 : 1-3*v.radius^2 = v.m := by
    rw [v.radius_sq, m, Z]; field_simp; ring
  have h2 : 1+v.radius^2 = v.m*v.tau := by
    rw [v.radius_sq, m, Z]; field_simp; ring
  have h3 : (3-v.radius^2)*v.radius = v.m*v.extreme := by
    rw [v.radius_sq, m, Z, extreme]; field_simp; ring
  have hx : x = v.m*(f 0+f 3)+v.m*v.tau*(f 1+f 2) := by
    unfold x Sample.re
    simp only [pair, h1, h2]
  have hy : y = v.m*v.extreme*(f 3-f 0)+v.m*v.tau*v.radius*(f 2-f 1) := by
    unfold y Sample.im
    simp only [pair, h2, h3]
  norm_num [Fin.sum_univ_succ, g]
  linear_combination x*hx + y*hy

private theorem cyclic_quad (f : Row) :
    let x := v.alpha*total f
    let y := 2*(1-v.alpha)*v.cyclic.re f
    let z := 2*(1-v.alpha)*v.cyclic.im f
    v.quad x (y+z) (y-z) = v.alpha*v.cyclic.energy f := by
  have := v.delta_pos
  dsimp only
  rw [quad, Sample.energy, show v.cyclic.beta = 1-v.alpha from rfl]
  field_simp
  linear_combination -(1-v.alpha)*(v.cyclic.re f^2+v.cyclic.im f^2)*v.balance

theorem cyclic_bound (hq : v.q ≤ 3) : v.cyclic.Bounded v := by
  intro f
  let x := v.alpha*total f
  let y := 2*(1-v.alpha)*v.cyclic.re f
  let z := 2*(1-v.alpha)*v.cyclic.im f
  let g : Row := ![x-y-z, x+y-z, x+y+z, x-y+z]
  refine v.by_duality (v.cyclic.energy_nonneg f) f g ?_
    (v.four_cycle hq x y z _ (v.cyclic.energy_nonneg f) (v.cyclic_quad f))
  norm_num [Fin.sum_univ_succ, g, x, y, z, Sample.energy, Sample.re, Sample.im,
    total, cyclic]
  ring

theorem exists_sample : ∃ s : Sample, s.Bounded v := by
  rcases le_total 3 v.q with h|h
  · exact ⟨v.pair, v.pair_bound h⟩
  exact ⟨v.cyclic, v.cyclic_bound h⟩

end Index

end TruthMines.Results.AdderCube
