module

public import TruthMines.Results.SphericalPoints.Line

/-!
# Comparing planar lattice counts

Change the abscissae first and the ordinates second. Each step costs the
one-dimensional discrepancy times the total width in the other coordinate.
-/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace SphericalPoints

structure Grid (R : ℝ) where
  x : Mesh R
  y : Mesh R
  step : y.h = x.h

namespace Grid

variable {R : ℝ}

abbrev h (G : Grid R) : ℝ := G.x.h

lemma pos (G : Grid R) : 0 < G.h := G.x.pos

def shifted (R a b : ℝ) {h : ℝ} (hh : 0 < h) : Grid R where
  x := Mesh.shifted R a hh
  y := Mesh.shifted R b hh
  step := rfl

end Grid

structure Region where
  R : ℝ
  ge : 1 ≤ R
  d : ℕ
  test : ℝ × ℝ → Prop
  zero_out : ¬test 0
  inside : ∀ u, test u → |u.1| ≤ R ∧ |u.2| ≤ R
  horizontal : ∀ y, Cuts d fun x => test (x,y)
  vertical : ∀ x, Cuts d fun y => test (x,y)

namespace Region

variable (S : Region)

lemma pos : 0 < S.R := zero_lt_one.trans_le S.ge

def grid (G H : Mesh S.R) := (G.nodes ×ˢ H.nodes).filter S.test

lemma mem_grid {G H : Mesh S.R} {u : ℝ × ℝ} :
    u ∈ S.grid G H ↔ (u.1 ∈ G.nodes ∧ u.2 ∈ H.nodes) ∧ S.test u := by
  rw [grid,mem_filter,mem_product]

lemma rows (G H : Mesh S.R) :
    (#(S.grid G H):ℝ) = ∑ y ∈ H.nodes, G.count fun x => S.test (x,y) := by
  unfold grid Mesh.count
  rw [card_filter,sum_product_right,Nat.cast_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [card_filter]

lemma columns (G H : Mesh S.R) :
    (#(S.grid G H):ℝ) = ∑ x ∈ G.nodes, H.count fun y => S.test (x,y) := by
  unfold grid Mesh.count
  rw [card_filter,sum_product,Nat.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [card_filter]

def cost : ℝ := 2*(S.d:ℝ)+1

lemma one_le_cost : 1 ≤ S.cost := by unfold cost; simp

lemma cost_pos : 0 < S.cost := zero_lt_one.trans_le S.one_le_cost

lemma change_x (G H K : Mesh S.R) :
    G.h * #(S.grid G K) ≤ H.h * #(S.grid H K) +
      #K.nodes * (S.cost * (G.h+H.h)) := by
  rw [S.rows,S.rows,mul_sum,mul_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  exact sum_le_sum fun y _ => G.compare H (S.horizontal y)

lemma change_y (G H K : Mesh S.R) :
    G.h * #(S.grid K G) ≤ H.h * #(S.grid K H) +
      #K.nodes * (S.cost * (G.h+H.h)) := by
  rw [S.columns,S.columns,mul_sum,mul_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  exact sum_le_sum fun x _ => G.compare H (S.vertical x)

def mass (G : Grid S.R) : ℝ := G.h^2 * #(S.grid G.x G.y)

def err (h : ℝ) : ℝ := S.cost * (4*S.R+2*h)*h

lemma err_pos {h : ℝ} (hh : 0 < h) : 0 < S.err h := by
  have := S.cost_pos
  have := S.pos
  unfold err
  positivity

lemma compare (G H : Grid S.R) :
    S.mass G - S.err G.h ≤ S.mass H + S.err H.h := by
  have hx := mul_le_mul_of_nonneg_left (S.change_x G.x H.x G.y) G.pos.le
  have hy := mul_le_mul_of_nonneg_left (S.change_y G.y H.y H.x) H.pos.le
  have hb := add_le_add (G.y.width S.pos.le) (H.x.width S.pos.le)
  rw [G.step,H.step] at hy
  rw [G.step] at hb
  have ht := mul_le_mul_of_nonneg_right hb
    (mul_nonneg S.cost_pos.le (add_pos G.pos H.pos).le)
  have he := mul_nonneg S.cost_pos.le (sq_nonneg (G.h-H.h))
  unfold mass err Grid.h at *
  linarith only [hx,hy,ht,he]

end Region

end SphericalPoints
