/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.CubicNullContinuation.Bounds
public import TruthMines.Results.CubicNullContinuation.Flat
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set
namespace TruthMines.Results.CubicNullContinuation

/-! Summation of the component estimates on a common collar. -/

theorem small_strip (u : Profile) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : Point, 0 < p.1 → p.1 ≤ ε → |p.1 * ev p u| ≤ 1/2 := by
  obtain ⟨C,hC⟩ := profile_bound u
  refine ⟨min 1 ((1/2) / (|C| + 1)), by positivity, ?_⟩
  intro p hp he
  obtain ⟨h1,h2⟩ := le_min_iff.mp he
  rw [abs_mul, abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left
    ((hC p ⟨hp.le,h1⟩).trans (by linarith [le_abs_self C] : C ≤ |C| + 1)) hp.le).trans
    ((le_div_iff₀ (by positivity)).mp h2)

variable {n l : ℕ} {g : Matrix2} {d v w : Profile} {R δ C : ℝ}
  {u : Fin n → Profile} {z : Fin l → Profile}

theorem common_strip (g : Matrix2) (d v w : Profile)
    (hR : 0 < R) (hδ : 0 < δ) (C : ℝ)
    (hq : ∀ p : Point, 0 < p.1 → p.1 ≤ R → ∀ x y : ℝ,
      δ*p.1^3*(x^2+y^2) ≤ bend g d p x y) :
    ∃ ε B : ℝ, 0 < ε ∧ ε ≤ R ∧ C ≤ B ∧
      ∀ t : ℝ, B ≤ t → ∀ p : Point, 0 < p.1 → p.1 ≤ ε → Control g d v w p δ t := by
  obtain ⟨a,ha,ha'⟩ := small_strip d
  obtain ⟨b,hb,hb'⟩ := small_strip (dr (radial*d))
  obtain ⟨c,hc,hc'⟩ := small_strip (dx v + dy w)
  obtain ⟨K,hK⟩ := profile_bound
    (driftX g d * driftX g d + driftY g d * driftY g d)
  refine ⟨min R (min 1 (min a (min b c))), max C (max 16 (K/δ)),
    by positivity, min_le_left _ _, le_max_left _ _, ?_⟩
  intro t ht p hp he
  simp only [le_min_iff] at he
  simp only [max_le_iff] at ht
  obtain ⟨hR',h1,h2,h3,h4⟩ := he
  refine ⟨hp, hδ, ht.2.1, ha' p hp h2, hb' p hp h3, ?_, ?_, hq p hp hR'⟩
  · have hh := hK p ⟨hp.le, h1⟩
    simp only [map_add, ← sq] at hh
    exact (le_abs_self _).trans (hh.trans ((div_le_iff₀' hδ).mp ht.2.2))
  · simpa only [map_add] using hc' p hp h4

def radialFlux (t : ℝ) (g : Matrix2) (d : Profile) (u : Fin n → Profile)
    (z : Fin l → Profile) : Profile :=
  cst t * (∑ i, fr t g d (u i)) + ∑ j, trFlux (z j)

def sideFlux (t : ℝ) (d v : Profile) (u G : Fin n → Profile)
    (z : Fin l → Profile) : Profile :=
  cst t * (∑ i, ft t d (u i) (G i)) + ∑ j, radial * trFlux (z j) * v

theorem div_sum (t : ℝ) (p : Point) :
    divAt t p (radialFlux t g d u z)
      (sideFlux t d v u (gx g ∘ u) z) (sideFlux t d w u (gy g ∘ u) z) =
    (∑ i, t * divAt t p (fr t g d (u i))
      (ft t d (u i) (gx g (u i))) (ft t d (u i) (gy g (u i)))) +
    ∑ j, divAt t p (trFlux (z j)) (radial * trFlux (z j) * v)
      (radial * trFlux (z j) * w) := by
  simp only [divAt, radialFlux, sideFlux, dr, dx, dy, diff_add, diff_mul,
    diff_cst, diff_sum, Function.comp_apply, map_add, map_mul, ev_cst,
    map_sum, mul_zero, add_zero, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_add, mul_sub, ← Finset.mul_sum]
  ring

def Errors (g : Matrix2) (d v w : Profile) (u : Fin n → Profile)
    (z : Fin l → Profile) (C : ℝ) (p : Point) : Prop :=
  (∑ i, p.1^4 * (ev p (wave g (u i)))^2) + (∑ j, p.1^6 * (ev p (transport v w (z j)))^2) ≤
    C * ((∑ i, energy g d (u i) p) + ∑ j, p.1^4 * (ev p (z j))^2)

theorem system_pointwise {p : Point} {t : ℝ}
    (h : Control g d v w p δ t) (he : Errors g d v w u z C p) (ht : C ≤ t) :
    divAt t p (radialFlux t g d u z)
      (sideFlux t d v u (gx g ∘ u) z) (sideFlux t d w u (gy g ∘ u) z) ≤ 0 := by
  rw [div_sum]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.wave_lower (u i))
  have hz := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h.transport_lower (z j))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs hz
  have hnn : 0 ≤ (∑ i, energy g d (u i) p) + ∑ j, p.1^4 * (ev p (z j))^2 :=
    add_nonneg (Finset.sum_nonneg fun i _ => h.energy_nonneg _)
      (Finset.sum_nonneg fun j _ => by positivity)
  have hb := he.trans (mul_le_mul_of_nonneg_right ht hnn)
  simp only [← Finset.mul_sum] at hb ⊢
  linarith only [hs,hz,hb]

theorem total_flat (t : ℝ) (g : Matrix2) (d : Profile)
    (hu : ∀ i, Flat (u i)) (hz : ∀ j, Flat (z j)) : Flat (radialFlux t g d u z) := by
  intro p hp
  have hf (i : Fin n) : ev p (fr t g d (u i)) = 0 := by
    simp only [fr, map_mul, map_add, map_sub, hu i p hp, (hu i).diff er p hp,
      (hu i).diff ex p hp, (hu i).diff ey p hp, dr, dx, dy]
    ring
  have hj (j : Fin l) : ev p (trFlux (z j)) = 0 := by
    simp [trFlux, hz j p hp]
  simp [radialFlux, hf, hj]

end TruthMines.Results.CubicNullContinuation
