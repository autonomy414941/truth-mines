/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.LogarithmicWaveContinuation.Statement
public import TruthMines.Results.CubicNullContinuation.Flat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace TruthMines.Results.LogarithmicWaveContinuation
open CubicNullContinuation

variable {n l : ℕ}

def squares (u : Fin n → Profile) : Profile := ∑ i, u i * u i

def total (u : Fin n → Profile) (z : Fin l → Profile) : Profile :=
  squares u + squares (dr ∘ u) + squares (dx ∘ u) + squares (dy ∘ u) + squares z

def form (g : Matrix2) (f : Profile) : Profile := gx g f * dx f + gy g f * dy f

def difference (g : Matrix2) (u : Fin n → Profile) : Profile :=
  squares (dr ∘ u) - ∑ i, form g (u i)

def work (g : Matrix2) (u : Fin n → Profile) : Profile :=
  ∑ i, cst 2 * (u i * wave g (u i))

def exchange (g : Matrix2) (f : Profile) : Profile :=
  cst 2 * (dr f * wave g f) -
    form ⟨dr g.a, dr g.b, dr g.c⟩ f

def source (g : Matrix2) (u : Fin n → Profile) : Profile := ∑ i, exchange g (u i)

def carried (v w : Profile) (z : Fin l → Profile) : Profile :=
  ∑ j, (cst 2 * (z j * transport v w (z j)) + (dx v + dy w) * (z j*z j))

theorem eval_squares (u : Fin n → Profile) (p : Point) :
    ev p (squares u) = ∑ i, (ev p (u i))^2 := by simp [squares, sq]

theorem avg_mass (u : Fin n → Profile) (r : ℝ) : avg r (squares u) = mass u r := by
  change (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, ev (r,x,y) (squares u)) = _
  simp only [eval_squares, mass, val_ev]

theorem squares_nonneg (u : Fin n → Profile) (p : Point) : 0 ≤ ev p (squares u) := by
  rw [eval_squares]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem mean_nonneg (u : Fin n → Profile) (r : ℝ) : 0 ≤ avg r (squares u) :=
  avg_nonneg fun _ _ => squares_nonneg _ _

theorem total_nonneg (u : Fin n → Profile) (z : Fin l → Profile) (p : Point) :
    0 ≤ ev p (total u z) := by
  simp only [total, map_add]
  repeat' first | apply add_nonneg | exact squares_nonneg _ _

theorem mean_zero {u : Fin n → Profile} {r : ℝ} (h : avg r (squares u) ≤ 0)
    (x y : ℝ) (i : Fin n) : (u i).val (r,x,y) = 0 := by
  by_contra hn
  have hp : 0 < avg r (u i*u i) := avg_sq_pos (x := x) (y := y) hn
  apply hp.not_ge
  refine le_trans (avg_mono ?_) h
  intro a b
  rw [eval_squares, map_mul, ← sq]
  exact Finset.single_le_sum (f := fun j => (ev (r,a,b) (u j))^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem squares_flat {u : Fin n → Profile} (h : ∀ i, Flat (u i)) : Flat (squares u) := by
  intro p hp
  simp [eval_squares, fun i => h i p hp]

theorem difference_flat {u : Fin n → Profile} (g : Matrix2) (h : ∀ i, Flat (u i)) :
    Flat (difference g u) := by
  intro p hp
  simp [difference, form, eval_squares, dr, dx, dy, fun i v => (h i).diff v p hp]

/-- The first-derivative Cauchy inequality from nonnegativity of the slice
average of every square |t u + ∂ᵣ u|². -/
theorem velocity (u : Fin n → Profile) (r : ℝ) :
    (avg r (dr (squares u)))^2 ≤ 4 * avg r (squares u) * avg r (squares (dr ∘ u)) := by
  let H := avg r (squares u)
  let D := avg r (dr (squares u))
  let K := avg r (squares (dr ∘ u))
  have hq (t : ℝ) : 0 ≤ t^2*H + t*D + K := by
    unfold H D K
    rw [← avg_cst, ← avg_cst, ← map_add, ← map_add]
    apply avg_nonneg
    intro x y
    simp only [squares, dr, diff_sum, diff_mul, Function.comp_apply, map_sum, map_add, map_mul,
      ev_cst, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i _
    linear_combination sq_nonneg
      (t * ev (r,x,y) (u i) + ev (r,x,y) (diff er (u i)))
  rcases (mean_nonneg u r).eq_or_lt with he | hp
  · have hm : IsLocalMin (fun t => avg t (squares u)) r :=
      (show IsMinOn (fun t => avg t (squares u)) univ r from fun x _ => he.ge.trans (mean_nonneg u x)).isLocalMin
        univ_mem
    rw [hm.hasDerivAt_eq_zero (avg_dr _ _), ← he]
    simp
  · change D^2 ≤ 4*H*K
    have hh : 0 < H := hp
    have hx := hq (-D / (2*H))
    field_simp at hx
    linarith

/-- Fluxes through the transverse faces cancel on the torus. -/
private theorem acceleration_one (g : Matrix2) (f : Profile) (r : ℝ) :
    avg r (dr (dr (f*f))) =
    2*avg r (dr f*dr f) + 2*avg r (form g f) + 2*avg r (f * wave g f) := by
  have he : dr (dr (f*f)) =
      cst 2 * (dr f*dr f) + cst 2 * form g f + cst 2 * (f * wave g f) -
      cst 2 * dx (f*gx g f) - cst 2 * dy (f*gy g f) := by
    apply Subtype.ext
    funext p
    simp only [wave, form, gx, gy, dr, dx, dy, diff_mul, diff_add, val_ev, map_add, map_sub,
      map_mul, ev_cst]
    ring
  rw [he]
  simp [avg_dx, avg_dy]

theorem acceleration (g : Matrix2) (u : Fin n → Profile) (r : ℝ) :
    avg r (dr (dr (squares u))) = 4 * avg r (squares (dr ∘ u)) -
      2 * avg r (difference g u) + avg r (work g u) := by
  simp only [difference, work, squares, dr, diff_sum, map_sum, map_sub, Function.comp_apply,
    avg_cst]
  simp_rw [show ∀ f : Profile, avg r (diff er (diff er (f*f))) =
    2*avg r (diff er f*diff er f) + 2*avg r (form g f) + 2*avg r (f * wave g f) from
    fun f => acceleration_one g f r, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem change_difference (g : Matrix2) (u : Fin n → Profile) (r : ℝ) :
    avg r (dr (difference g u)) = avg r (source g u) := by
  have he (f : Profile) :
      dr (dr f*dr f) - dr (form g f) =
      exchange g f - cst 2 * dx (dr f * gx g f) - cst 2 * dy (dr f * gy g f) := by
    apply Subtype.ext
    funext p
    simp only [exchange, wave, form, gx, gy, dr, dx, dy, diff_mul, diff_add, diff_comm er ex,
      diff_comm er ey, val_ev, map_add, map_sub, map_mul, ev_cst]
    ring
  simp only [difference, squares, dr, diff_sub, diff_sum, Function.comp_apply,
    ← Finset.sum_sub_distrib, source, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [he (u i)]
  simp [avg_dx, avg_dy]

theorem change_transport (v w : Profile) (z : Fin l → Profile) (r : ℝ) :
    avg r (dr (squares z)) = avg r (carried v w z) := by
  have he (f : Profile) : dr (f*f) =
      cst 2 * (f * transport v w f) + (dx v + dy w) * (f*f) -
        dx (v*(f*f)) - dy (w*(f*f)) := by
    apply Subtype.ext
    funext p
    simp only [transport, dr, dx, dy, diff_mul, val_ev, map_add, map_sub, map_mul, ev_cst]
    ring
  simp only [squares, dr, diff_sum, carried, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change avg r (dr (z j*z j)) = _
  rw [he (z j)]
  simp [avg_dx, avg_dy]

end TruthMines.Results.LogarithmicWaveContinuation
