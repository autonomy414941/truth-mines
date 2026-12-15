module

public import TruthMines.CircleFillingArea.FiniteSquare

/-!
# Refining unit quadrangles into bipartite grids

On a side of length `t` each coordinate either increases at every step,
decreases at every step, or oscillates by one unit. Interpolating a second
time between opposite sides fills the square. For even `t`, every coordinate
changes by exactly one on every edge, including the edges of collapsed sides.
-/

@[expose] public noncomputable section

namespace TruthMines.CircleFillingArea.Rectangles.Lattice

abbrev Point (n : ℕ) := Fin n → ℕ

variable {n t i j : ℕ}

def Next (x y : Point n) : Prop :=
  ∀ k, Nat.dist (x k) (y k) = 1

/-- Interpolation between scalars with the same parity. -/
def blend (t a b i : ℕ) : ℕ :=
  min (min (a + i) (b + (t - i))) (max a b + i % 2)

private lemma blend_left {a b : ℕ} (h : Nat.dist a b ≤ t) : blend t a b 0 = a := by
  unfold blend Nat.dist at *
  omega

private lemma blend_right {a b : ℕ} (h : Nat.dist a b ≤ t) : blend t a b t = b := by
  unfold blend Nat.dist at *
  omega

private lemma blend_parity {a b : ℕ} (ht : t % 2 = 0) (hi : i ≤ t)
    (h : a % 2 = b % 2) : blend t a b i % 2 = (a + i) % 2 := by
  unfold blend
  omega

private lemma near_min {a b c d r : ℕ} (h : Nat.dist a c ≤ r) (g : Nat.dist b d ≤ r) :
    Nat.dist (min a b) (min c d) ≤ r := by
  unfold Nat.dist at *
  omega

private lemma near_max {a b c d r : ℕ} (h : Nat.dist a c ≤ r) (g : Nat.dist b d ≤ r) :
    Nat.dist (max a b) (max c d) ≤ r := by
  unfold Nat.dist at *
  omega

private lemma blend_dist {a b c d r : ℕ} (h : Nat.dist a c ≤ r) (g : Nat.dist b d ≤ r) :
    Nat.dist (blend t a b i) (blend t c d i) ≤ r := by
  apply near_min
  · apply near_min
    · rwa [Nat.dist_add_add_right]
    · rwa [Nat.dist_add_add_right]
  · rw [Nat.dist_add_add_right]
    exact near_max h g

private lemma blend_step {a b : ℕ} (ht : t % 2 = 0) (hi : i < t)
    (h : a % 2 = b % 2) : Nat.dist (blend t a b i) (blend t a b (i+1)) = 1 := by
  have ha := blend_parity ht hi.le h
  have hb := blend_parity (i := i+1) ht hi h
  have he : blend t a b i ≠ blend t a b (i+1) := by
    intro he
    rw [← he] at hb
    omega
  have hu : Nat.dist (blend t a b i) (blend t a b (i+1)) ≤ 1 := by
    apply near_min
    · apply near_min
      · rw [Nat.dist_add_add_left]
        unfold Nat.dist
        omega
      · rw [Nat.dist_add_add_left]
        unfold Nat.dist
        omega
    · rw [Nat.dist_add_add_left]
      unfold Nat.dist
      omega
  unfold Nat.dist at *
  omega

def side (t : ℕ) (x y : Word n) (i : ℕ) : Point n :=
  fun k ↦ blend t (t * (x k).val) (t * (y k).val) i

private lemma scaled_dist {x y : Word n} (h : Step x y) (k : Fin n) :
    Nat.dist (t * (x k).val) (t * (y k).val) ≤ t := by
  rw [Nat.dist_mul_left]
  have hk := h k
  have hh : Nat.dist (x k).val (y k).val ≤ 1 := by unfold Nat.dist; omega
  simpa using Nat.mul_le_mul_left t hh

private lemma scaled_even (ht : t % 2 = 0) (x : ℕ) : (t * x) % 2 = 0 := by
  rw [Nat.mul_mod, ht]
  simp

lemma side_parity (ht : t % 2 = 0) (hi : i ≤ t) (x y : Word n) (k : Fin n) :
    side t x y i k % 2 = i % 2 := by
  rw [side, blend_parity ht hi (by simp only [scaled_even ht]), Nat.add_mod, scaled_even ht]
  simp

lemma next_side (ht : t % 2 = 0) (hi : i < t) (x y : Word n) :
    Next (side t x y i) (side t x y (i+1)) := by
  intro k
  exact blend_step ht hi (by simp only [scaled_even ht])

lemma side_reverse (ht : t % 2 = 0) (hi : i ≤ t) (x y : Word n) :
    side t x y (t - i) = side t y x i := by
  funext k
  have h : (t - i) % 2 = i % 2 := by omega
  unfold side blend
  rw [h, show t - (t - i) = i by omega, min_comm (_ + (t - i)), max_comm]

def grid (t : ℕ) (q : Quad (Word n)) (i j : ℕ) : Point n :=
  fun k ↦ blend t (side t q.a q.b i k) (side t q.d q.c i k) j

lemma grid_x (ht : t % 2 = 0) (hi : i < t) (hj : j ≤ t) (q : Quad (Word n)) :
    Next (grid t q i j) (grid t q (i+1) j) := by
  intro k
  have hu : Nat.dist (grid t q i j k) (grid t q (i+1) j k) ≤ 1 :=
    blend_dist (next_side ht hi q.a q.b k).le (next_side ht hi q.d q.c k).le
  have hp (r : ℕ) (hr : r ≤ t) : grid t q r j k % 2 = (r+j) % 2 := by
    rw [grid, blend_parity ht hj (by simp only [side_parity ht hr]),
      Nat.add_mod, side_parity ht hr, ← Nat.add_mod]
  have ha := hp i hi.le
  have hb := hp (i+1) hi
  unfold Nat.dist at *
  omega

lemma grid_y (ht : t % 2 = 0) (hi : i ≤ t) (hj : j < t) (q : Quad (Word n)) :
    Next (grid t q i j) (grid t q i (j+1)) := by
  intro k
  exact blend_step ht hj (by simp only [side_parity ht hi])

variable {q : Quad (Word n)}

lemma grid_bottom (hq : q.unit) : grid t q i 0 = side t q.a q.b i := by
  funext k
  exact blend_left (blend_dist (scaled_dist hq.2.2.2 k) (scaled_dist hq.2.1 k))

lemma grid_top (hq : q.unit) : grid t q i t = side t q.d q.c i := by
  funext k
  exact blend_right (blend_dist (scaled_dist hq.2.2.2 k) (scaled_dist hq.2.1 k))

lemma grid_left (hq : q.unit) : grid t q 0 j = side t q.a q.d j := by
  funext k
  simp only [grid, side, blend_left (scaled_dist hq.1 k), blend_left (scaled_dist hq.2.2.1 k)]

lemma grid_right (hq : q.unit) : grid t q t j = side t q.b q.c j := by
  funext k
  simp only [grid, side, blend_right (scaled_dist hq.1 k), blend_right (scaled_dist hq.2.2.1 k)]

end TruthMines.CircleFillingArea.Rectangles.Lattice
