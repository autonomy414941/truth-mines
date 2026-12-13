module

public import TruthMines.HeckeBoundary.Gaussian
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod

/-!
# Quantitative cost of approximating a Gaussian angular factor

Distinct rational prime norms at most `X` give points with pairwise chord
separation at least `2/X`. A table with `g` labels and uniform error at
most `R` therefore covers at most `4 g (1 + floor (2 X R))` of them.
The proof uses four Lipschitz coordinate charts of the circle.
-/

@[expose] public noncomputable section

namespace TruthMines.HeckeBoundary

namespace Circle

def coord : Bool → ℂ → ℝ
  | true, z => z.re
  | false, z => z.im

theorem dist_coord (b : Bool) (z w : ℂ) : |coord b z - coord b w| ≤ ‖z-w‖ := by
  cases b
  · exact Complex.abs_im_le_norm (z-w)
  · exact Complex.abs_re_le_norm (z-w)

theorem norm_sq (b : Bool) (z : ℂ) : coord b z ^ 2 + coord (!b) z ^ 2 = ‖z‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  cases b <;> simp [coord,sq,add_comm]

theorem sub (b : Bool) (z w : ℂ) : coord b (z-w) = coord b z - coord b w := by
  cases b <;> rfl

def low (z : ℂ) : Bool := decide (|z.re| ≤ |z.im|)

def side (b : Bool) (z : ℂ) : Bool := decide (0 ≤ coord (!b) z)

theorem low_spec (z : ℂ) : |coord (low z) z| ≤ |coord (!(low z)) z| := by
  by_cases h : |z.re| ≤ |z.im|
  · simp [low,h,coord]
  · simpa [low,h,coord] using (not_le.mp h).le

private theorem circle_chart {x y u v : ℝ} (hx : |x| ≤ |u|) (hy : |y| ≤ |v|)
    (h : x^2 + u^2 = y^2 + v^2) (hs : 0 ≤ u ↔ 0 ≤ v) :
    |u-v| ≤ |x-y| := by
  have he : |u+v| = |u| + |v| := by
    rcases le_or_gt 0 u with hu|hu
    · rw [abs_of_nonneg hu, abs_of_nonneg (hs.mp hu), abs_of_nonneg (add_nonneg hu (hs.mp hu))]
    · have hv : v < 0 := not_le.mp (mt hs.mpr hu.not_ge)
      rw [abs_of_neg hu,abs_of_neg hv,abs_of_neg (add_neg hu hv),neg_add]
  have hsum : |x+y| ≤ |u+v| := (abs_add_le ..).trans ((add_le_add hx hy).trans_eq he.symm)
  rcases (abs_nonneg (u+v)).eq_or_lt with hz|hz
  · rw [he] at hz
    have hu : u = 0 := abs_eq_zero.mp (by linarith [abs_nonneg u, abs_nonneg v])
    have hv : v = 0 := abs_eq_zero.mp (by linarith [abs_nonneg u, abs_nonneg v])
    rw [hu,hv,sub_zero,abs_zero]
    exact abs_nonneg _
  apply (mul_le_mul_iff_left₀ hz).mp
  calc
    _ = |x-y| * |x+y| := by
      rw [← abs_mul, ← abs_mul, show (u-v)*(u+v) = -((x-y)*(x+y)) by linarith, abs_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)

theorem chart {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    {b : Bool} (ez : low z = b) (ew : low w = b) (hs : side b z = side b w) :
    ‖z-w‖ ≤ 2 * |coord b z - coord b w| := by
  have h := circle_chart (x := coord b z) (u := coord (!b) z)
    (y := coord b w) (v := coord (!b) w) (ez ▸ low_spec z) (ew ▸ low_spec w)
    (by rw [norm_sq, norm_sq, hz, hw]) (by simpa [side] using hs)
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, sq_abs] at he
  apply le_of_sq_le_sq _ (by positivity)
  rw [← norm_sq b, sub, sub, mul_pow, sq_abs]
  nlinarith [sq_nonneg (coord b z - coord b w)]

theorem floor_close {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (e : ⌊u⌋₊ = ⌊v⌋₊) :
    |u - v| < 1 := by
  have hl := Nat.floor_le hu
  have hr := Nat.lt_floor_add_one u
  rw [e] at hl hr
  exact abs_lt.mpr ⟨by linarith [Nat.lt_floor_add_one v], by linarith [Nat.floor_le hv]⟩

end Circle

open Circle

/-- A cardinal bound for an arbitrary finite table, with no restriction
on its entries, and any assignment of the inputs to the entries. -/
theorem packing {I G : Type} [Fintype I] [Fintype G]
    (x : I → Point) (inj : Function.Injective fun i => (x i).p)
    (g : I → G) (f : G → ℂ) {X R : ℝ} (hX : 0 ≤ X)
    (small : ∀ i, ((x i).p : ℝ) ≤ X)
    (approx : ∀ i, ‖(x i).ratio - f (g i)‖ ≤ R) :
    Fintype.card I ≤ 4 * Fintype.card G * (⌊2 * X * R⌋₊ + 1) := by
  let z (i : I) := (x i).ratio
  let b (i : I) := low (z i)
  let t (i : I) := X * (coord (b i) (z i) - coord (b i) (f (g i)) + R)
  have ht (i : I) : 0 ≤ t i ∧ t i ≤ 2 * X * R := by
    have h := abs_le.mp ((dist_coord (b i) (z i) (f (g i))).trans (approx i))
    unfold t
    constructor
    · exact mul_nonneg hX (by linarith)
    · rw [mul_comm 2 X, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hX
  let code (i : I) : (Bool × Bool) × G × Fin (⌊2 * X * R⌋₊ + 1) :=
    ((b i, side (b i) (z i)), g i, ⟨⌊t i⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (ht i).2)⟩)
  have hc : Function.Injective code := by
    intro i j e
    have h₁ : b i = b j := congrArg (fun c => c.1.1) e
    have h₂ : side (b i) (z i) = side (b j) (z j) := congrArg (fun c => c.1.2) e
    have h₃ : g i = g j := congrArg (fun c => c.2.1) e
    have h₄ : ⌊t i⌋₊ = ⌊t j⌋₊ := congrArg (fun c => c.2.2.val) e
    rw [h₁] at h₂
    have h := chart (z := z i) (w := z j) (x i).norm_ratio (x j).norm_ratio h₁ rfl h₂
    have h' := floor_close (ht i).1 (ht j).1 h₄
    have eq : t i - t j = X * (coord (b j) (z i) - coord (b j) (z j)) := by
      unfold t
      rw [h₁,h₃]
      ring
    rw [eq,abs_mul,abs_of_nonneg hX] at h'
    by_contra hn
    have l : 2 ≤ X * ‖z i - z j‖ :=
      Point.separated (fun he => hn (inj he)) (small i) (small j)
    linarith only [l, h', mul_le_mul_of_nonneg_left h hX]
  simpa [Fintype.card_prod, mul_assoc] using Fintype.card_le_of_injective code hc

end TruthMines.HeckeBoundary
