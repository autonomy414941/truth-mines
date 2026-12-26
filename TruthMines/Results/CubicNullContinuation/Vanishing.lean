/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.CubicNullContinuation.System
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section
noncomputable section
open Set Filter Topology
namespace TruthMines.Results.CubicNullContinuation

/-! The flux has a coercive highest coefficient. No estimate at an outer
cutoff is needed to recover this coefficient. -/

def linearFlux (d u : Profile) : Profile :=
  cst (-4) * radial * dr u * u - cst 2 * radial * d * u * u

theorem flux_poly (t : ℝ) (g : Matrix2) (d u : Profile) :
    fr t g d u =
      cst (4*t^2) * (u*u) + cst t * linearFlux d u + fr 0 g d u := by
  apply Subtype.ext
  funext p
  simp only [fr, linearFlux, val_ev, map_add, map_mul, map_sub, ev_cst]
  ring

theorem large_parameter {A B C D : ℝ}
    (h : ∀ n : ℕ, D ≤ n → 0 < (n:ℝ) → 4*(n:ℝ)^2*A+n*B+C ≤ 0) : A ≤ 0 := by
  by_contra! ha
  obtain ⟨n, hn⟩ := exists_nat_gt (max D (max 1 ((|B| + |C|)/A)))
  obtain ⟨hd,hn1,hbc⟩ := max_lt_iff.mp hn |>.imp_right max_lt_iff.mp
  have hn0 : 0 < (n:ℝ) := by linarith
  have hnA := (div_lt_iff₀ ha).mp hbc
  have hp := mul_lt_mul_of_pos_left hnA hn0
  have hb := mul_le_mul_of_nonneg_left (neg_le_abs B) hn0.le
  have hc : -C ≤ n*|C| :=
    (neg_le_abs C).trans (le_mul_of_one_le_left (abs_nonneg C) hn1.le)
  have hs := h n hd.le hn0
  linarith [show 0 < (n:ℝ)^2*A by positivity]

variable {n l : ℕ} {g : Matrix2} {d : Profile}
  {u : Fin n → Profile} {z : Fin l → Profile} {B r : ℝ}

theorem trFlux_nonneg (r : ℝ) (z : Profile) : 0 ≤ avg r (trFlux z) := by
  apply avg_nonneg
  intro x y
  simp only [trFlux, map_mul, ev_radial]
  rw [show r*r*r*r*ev (r,x,y) z*ev (r,x,y) z = r^4 * (ev (r,x,y) z)^2 by ring]
  positivity

theorem wave_zero (h : ∀ k : ℕ, B ≤ k → avg r (radialFlux k g d u z) ≤ 0) :
    ∀ i, ∀ x y : ℝ, ev (r,x,y) (u i) = 0 := by
  have hA : (∑ i, avg r (u i * u i)) ≤ 0 := by
    apply large_parameter (B := ∑ i, avg r (linearFlux d (u i)))
      (C := ∑ i, avg r (fr 0 g d (u i))) (D := B)
    intro k hk hk0
    have hf := h k hk
    simp only [radialFlux, map_add, avg_cst, map_sum] at hf
    have ht := Finset.sum_nonneg (s := Finset.univ)
      (fun j _ => trFlux_nonneg r (z j))
    have hm : ∑ i, avg r (fr k g d (u i)) ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ hk0
      exact le_trans (le_add_of_nonneg_right ht) hf
    have he (i : Fin n) :
        avg r (fr k g d (u i)) = 4*(k:ℝ)^2 * avg r (u i*u i) +
        k * avg r (linearFlux d (u i)) + avg r (fr 0 g d (u i)) := by
      rw [flux_poly (k:ℝ), map_add, map_add, avg_cst, avg_cst]
    simpa only [he, Finset.sum_add_distrib, ← Finset.mul_sum] using hm
  intro i x y
  by_contra hn
  have hh := Finset.single_le_sum (f := fun j => avg r (u j*u j))
    (fun j _ => avg_nonneg fun a b => by rw [map_mul]; exact mul_self_nonneg _)
    (Finset.mem_univ i)
  exact (avg_sq_pos hn).not_ge (hh.trans hA)

theorem profile_diff_zero (u : Profile) (p : Point) (hp : u.val =ᶠ[𝓝 p] (fun _ => (0:ℝ)))
    (v : Point) : ev p (diff v u) = 0 := by
  change fderiv ℝ u.val p v = 0
  rw [hp.fderiv_eq, fderiv_const_apply]
  rfl

theorem transport_zero (hr : 0 < r)
    (h : ∀ k : ℕ, B ≤ k → avg r (radialFlux k g d u z) ≤ 0)
    (hu : ∀ i, ∀ x y : ℝ, (u i).val =ᶠ[𝓝 (r,x,y)] (fun _ => (0:ℝ))) :
    ∀ j, ∀ x y : ℝ, ev (r,x,y) (z j) = 0 := by
  obtain ⟨k,hk⟩ := exists_nat_gt B
  have hf := h k hk.le
  have hm (i : Fin n) : avg r (fr k g d (u i)) = 0 := by
    have he (x y : ℝ) : ev (r,x,y) (fr k g d (u i)) = 0 := by
      have h0 := profile_diff_zero (u i) _ (hu i x y)
      simp only [fr, map_mul, map_add, map_sub, dr, dx, dy, h0]
      have hz : ev (r,x,y) (u i) = 0 := (hu i x y).eq_of_nhds
      rw [hz]
      ring
    exact le_antisymm (avg_nonpos fun x y => (he x y).le)
      (avg_nonneg fun x y => (he x y).ge)
  simp only [radialFlux, map_add, avg_cst, map_sum, hm, Finset.sum_const_zero,
    mul_zero, zero_add] at hf
  intro j x y
  by_contra hn
  have hh := Finset.single_le_sum (f := fun i => avg r (trFlux (z i)))
    (fun i _ => trFlux_nonneg r (z i)) (Finset.mem_univ j)
  have he : trFlux (z j) = (radial*radial*z j) * (radial*radial*z j) := by
    unfold trFlux
    ring
  have hpos : 0 < avg r (trFlux (z j)) := by
    rw [he]
    apply avg_sq_pos (x := x) (y := y)
    simp only [map_mul, ev_radial]
    exact mul_ne_zero (mul_ne_zero hr.ne' hr.ne') hn
  exact hpos.not_ge (hh.trans hf)

end TruthMines.Results.CubicNullContinuation
