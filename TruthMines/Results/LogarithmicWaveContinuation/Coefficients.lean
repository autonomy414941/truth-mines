/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.LogarithmicWaveContinuation.Slices
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace TruthMines.Results.LogarithmicWaveContinuation
open CubicNullContinuation

variable {n l : ℕ} {m R C : ℝ} {g : Matrix2} {v w : Profile}
  {u : Fin n → Profile} {z : Fin l → Profile} {p : Point}

/-- Controls only the positive direction, the sizes of the other entries,
the first normal derivatives, and the divergence of the transport velocity. -/
structure Regular (g : Matrix2) (v w : Profile) (p : Point) (m : ℝ) : Prop where
  large : 1 ≤ m
  good : 2 ≤ m * ev p g.a
  mixed : (ev p g.b)^2 ≤ m
  angle : |ev p g.c| ≤ m
  da : |ev p (dr g.a)| ≤ m
  db : |ev p (dr g.b)| ≤ m
  dc : |ev p (dr g.c)| ≤ m
  div : |ev p (dx v + dy w)| ≤ m

theorem regular_strip (g : Matrix2) (v w : Profile) (C : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (ha : ∀ p : Point, 0 < p.1 → p.1 ≤ R → δ ≤ g.a.val p) :
    ∃ m : ℝ, 1 ≤ m ∧ C ≤ m ∧
      ∀ p : Point, 0 < p.1 → p.1 ≤ R → p.1 ≤ 1 → Regular g v w p m := by
  obtain ⟨b,hb⟩ := profile_bound (g.b*g.b)
  obtain ⟨c,hc⟩ := profile_bound g.c
  obtain ⟨d,hd⟩ := profile_bound (dr g.a)
  obtain ⟨e,he⟩ := profile_bound (dr g.b)
  obtain ⟨f,hf⟩ := profile_bound (dr g.c)
  obtain ⟨k,hk⟩ := profile_bound (dx v + dy w)
  let m := max 1 (max C (max (2/δ) (max b (max c (max d (max e (max f k)))))))
  have hm : max 1 (max C (max (2/δ) (max b (max c (max d (max e (max f k))))))) ≤ m := le_rfl
  simp only [max_le_iff] at hm
  obtain ⟨hm,hC,hδm,hb',hc',hd',he',hf',hk'⟩ := hm
  refine ⟨m,hm,hC,fun p hp hr h1 => ?_⟩
  have hi : p.1 ∈ Icc 0 1 := ⟨hp.le,h1⟩
  refine ⟨hm, ((div_le_iff₀ hδ).mp hδm).trans
    (mul_le_mul_of_nonneg_left (ha p hp hr) (by linarith)), ?_, (hc p hi).trans hc',
    (hd p hi).trans hd', (he p hi).trans he', (hf p hi).trans hf', (hk p hi).trans hk'⟩
  simpa [← sq] using (hb p hi).trans hb'

private theorem matrix_control {a b c x y : ℝ}
    (ha : |a| ≤ m) (hb : |b| ≤ m) (hc : |c| ≤ m) :
    |(a*x+b*y)*x + (b*x+c*y)*y| ≤ 2*m*(x^2+y^2) := by
  rw [show (a*x+b*y)*x + (b*x+c*y)*y = a*x^2 + b*(2*x*y) + c*y^2 by ring]
  refine (abs_add_le _ _).trans ?_
  apply le_trans (add_le_add_left (abs_add_le _ _) _)
  rw [abs_mul, abs_mul, abs_mul c, abs_sq, abs_sq]
  have h1 : |2*x*y| ≤ x^2+y^2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (x+y)], by nlinarith [sq_nonneg (x-y)]⟩
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg x),
    mul_le_mul_of_nonneg_right hc (sq_nonneg y),
    mul_le_mul hb h1 (abs_nonneg _) ((abs_nonneg _).trans hb)]

private theorem exchange_control (h : Regular g v w p m) (f : Profile) :
    |ev p (exchange g f)| ≤ (ev p (wave g f))^2 + 2*m*density f p := by
  have hm := h.large
  have hn : 0 ≤ m := by linarith
  have he : |2*(ev p (dr f) * ev p (wave g f))| ≤
      (ev p (dr f))^2 + (ev p (wave g f))^2 := by
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (ev p (dr f) + ev p (wave g f))]
    · nlinarith [sq_nonneg (ev p (dr f) - ev p (wave g f))]
  simp only [exchange, form, gx, gy, density, map_sub, map_mul, map_add, ev_cst, val_ev]
  apply (abs_sub _ _).trans
  linarith only [he, matrix_control (x := ev p (dx f)) (y := ev p (dy f)) h.da h.db h.dc,
    mul_nonneg hn (sq_nonneg (ev p f)), mul_nonneg (show 0 ≤ 2*m-1 by linarith)
      (sq_nonneg (ev p (dr f)))]

theorem eval_total (p : Point) (u : Fin n → Profile) (z : Fin l → Profile) :
    ev p (total u z) = (∑ i, density (u i) p) + ∑ j, ((z j).val p)^2 := by
  simp only [total, density, val_ev, map_add, eval_squares, Function.comp_apply,
    Finset.sum_add_distrib]

theorem controls (h : Regular g v w p m) (hC : C ≤ m)
    (he : (∑ i, ((wave g (u i)).val p)^2) + (∑ j, ((transport v w (z j)).val p)^2) ≤
        C * ((∑ i, density (u i) p) + ∑ j, ((z j).val p)^2)) :
    |ev p (source g u)| ≤ 3*m * ev p (total u z) ∧
    ev p (carried v w z) ≤ 3*m * ev p (total u z) ∧
    ev p (squares (wave g ∘ u)) ≤ 3*m * ev p (total u z) := by
  have hm := h.large
  have hn : 0 ≤ m := by linarith
  let P := ∑ i, ((wave g (u i)).val p)^2
  let L := ∑ j, ((transport v w (z j)).val p)^2
  have hp : 0 ≤ P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl : 0 ≤ L := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd : 0 ≤ ∑ i, density (u i) p := Finset.sum_nonneg fun i _ => by
    unfold density; positivity
  have hz : 0 ≤ ∑ j, ((z j).val p)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht := total_nonneg u z p
  rw [← eval_total] at he
  have hle : P+L ≤ m * ev p (total u z) :=
    he.trans (mul_le_mul_of_nonneg_right hC ht)
  have h1 := mul_nonneg hn hd
  have h2 := mul_nonneg hn hz
  rw [eval_total] at hle ⊢
  refine ⟨?_,?_,?_⟩
  · rw [source, map_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans (Finset.sum_le_sum fun i _ => exchange_control h (u i))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    change P + _ ≤ _
    linarith only [hle, hl, h2]
  · have htr (j : Fin l) : ev p (cst 2 * (z j * transport v w (z j)) +
        (dx v+dy w)*(z j*z j)) ≤ ((transport v w (z j)).val p)^2 + 2*m*((z j).val p)^2 := by
      simp only [map_add (ev p) (cst 2 * _), map_mul, ev_cst, val_ev]
      linarith only [sq_nonneg (ev p (z j)-ev p (transport v w (z j))),
        mul_le_mul_of_nonneg_right (abs_le.mp h.div).2 (sq_nonneg (ev p (z j))),
        mul_le_mul_of_nonneg_right hm (sq_nonneg (ev p (z j)))]
    rw [carried, map_sum]
    apply le_trans (Finset.sum_le_sum fun j _ => htr j)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    change L + _ ≤ _
    linarith only [hle, hp, h1]
  · rw [eval_squares]
    change P ≤ _
    linarith only [hle, hl, h1, h2]

/-- A bad tangential direction can be paid for entirely with y derivatives. -/
theorem good_direction (h : Regular g v w p m) (u : Fin n → Profile) :
    ev p (squares (dx ∘ u)) ≤ m * ev p (∑ i, form g (u i)) +
      2*m^3 * ev p (squares (dy ∘ u)) := by
  have hm := h.large
  have hn : 0 ≤ m := by linarith
  rw [eval_squares, eval_squares, map_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let x := ev p (dx (u i))
  let y := ev p (dy (u i))
  have h1 : m^2 ≤ m^3 := by nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg m)]
  simp only [Function.comp_apply, form, gx, gy, map_add, map_mul]
  linarith only [mul_le_mul_of_nonneg_right h.good (sq_nonneg x),
    mul_le_mul_of_nonneg_right h.mixed (mul_nonneg (sq_nonneg m) (sq_nonneg y)),
    mul_le_mul_of_nonneg_right (abs_le.mp h.angle).1 (mul_nonneg hn (sq_nonneg y)),
    mul_le_mul_of_nonneg_right h1 (sq_nonneg y), sq_nonneg (x + m*ev p g.b*y)]

end TruthMines.Results.LogarithmicWaveContinuation
