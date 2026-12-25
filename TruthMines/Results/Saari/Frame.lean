module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# A two-dimensional Hermitian frame

A planar position is a complex number. In two complex modes each pair
difference is a linear form on the coordinate vector. The tensor of a
form against its conjugate gives the squared length. Its diagonal and
off-diagonal entries in the moving orthogonal frame will be compared
at a place that need not respect conjugation.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Finset

namespace TruthMines.Results.Saari

abbrev Plane := ℂ × ℂ

def ev (e x : Plane) : ℂ := e.1 * x.1 + e.2 * x.2

def ip (x y : Plane) : ℂ := conj x.1 * y.1 + conj x.2 * y.2

def det (x y : Plane) : ℂ := x.1 * y.2 - x.2 * y.1

def orth (x : Plane) : Plane := (-conj x.2, conj x.1)

def sq (p : ℂ) : ℂ := p * conj p

def ir (p : ℂ) : ℂ := (↑‖p‖ : ℂ)⁻¹

def flow (p u : ℂ) : ℂ := u * conj p + p * conj u

lemma ip_conj (x y : Plane) : conj (ip x y) = ip y x := by
  simp [ip, mul_comm]

lemma ip_orth (x y : Plane) : ip (orth x) y = det x y := by
  simp [ip, orth, det]
  ring

lemma sq_real (p : ℂ) : sq p = (↑‖p‖ : ℂ)^2 := by
  rw [sq, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

lemma ip_zero {x : Plane} (h : ip x x = 0) : x.1 = 0 ∧ x.2 = 0 := by
  have he : sq x.1 + sq x.2 = 0 := by simpa only [sq, ip, mul_comm] using h
  rw [sq_real, sq_real] at he
  have hr : ‖x.1‖^2 + ‖x.2‖^2 = 0 := by exact_mod_cast he
  exact ⟨norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x.2‖]),
    norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x.1‖])⟩

lemma sq_conj (p : ℂ) : conj (sq p) = sq p := by simp [sq, mul_comm]

lemma ir_conj (p : ℂ) : conj (ir p) = ir p := by simp [ir]

lemma ir_ne {p : ℂ} (h : p ≠ 0) : ir p ≠ 0 := by simp [ir,h]

lemma ir_sq {p : ℂ} (h : p ≠ 0) : ir p ^ 2 * sq p = 1 := by
  rw [sq_real, ir, inv_pow, inv_mul_cancel₀]
  exact pow_ne_zero _ (by simpa using h)

lemma ev_decomp (e x u : Plane) :
    ip x x * ev e u = ip x u * ev e x + det x u * ev e (orth x) := by
  dsimp [ip,ev,det,orth]
  ring

lemma gram (x u : Plane) : ip x x * ip u u = sq (ip x u) + sq (det x u) := by
  simp only [ip, det, sq, map_add, map_sub, map_mul, starRingEnd_apply,
    star_star]
  ring

lemma parseval (e x : Plane) :
    sq (ev e x) + sq (ev e (orth x)) = ip x x * ip e e := by
  simp only [sq, ev, orth, ip, map_add, map_mul, map_neg, starRingEnd_apply, star_star]
  ring

lemma frame_one (e f x : Plane) :
    det e f * x.1 = f.2 * ev e x - e.2 * ev f x := by
  dsimp [ev,det]
  ring

lemma frame_two (e f x : Plane) :
    det e f * x.2 = e.1 * ev f x - f.1 * ev e x := by
  dsimp [ev,det]
  ring

lemma frame_sq (e f x : Plane) :
    sq (det e f) * ip x x =
      ip f f * sq (ev e x) + ip e e * sq (ev f x) -
      (ip e f * ev e x * conj (ev f x) + ip f e * ev f x * conj (ev e x)) := by
  simp only [ip, det, sq, ev, map_add, map_sub, map_mul]
  ring

/-- A finite collection of distinct projective directions with positive weights. -/
structure Frame (E : Type*) where
  l : E → Plane
  m : E → ℝ
  pos : ∀ i, 0 < m i
  sep : ∀ {i j}, i ≠ j → det (l i) (l j) ≠ 0

namespace Frame

variable {E : Type*} [Fintype E] (D : Frame E)

def free (x : Plane) : Prop := ∀ i, ev (D.l i) x ≠ 0

def potential (x : Plane) : ℂ := ∑ i, D.m i * ir (ev (D.l i) x)

def pull (x w : Plane) : ℂ := ∑ i,
    D.m i * ir (ev (D.l i) x)^3 * ev (D.l i) x * conj (ev (D.l i) w)

def shear (x : Plane) : ℂ := D.pull x (orth x)

def flux (x u : Plane) : ℂ := ∑ i,
    D.m i * ir (ev (D.l i) x)^3 * flow (ev (D.l i) x) (ev (D.l i) u)

def bend (x u : Plane) : ℂ := ∑ i,
    D.m i * ((3/4 : ℂ) * ir (ev (D.l i) x)^5 *
      flow (ev (D.l i) x) (ev (D.l i) u)^2 -
        ir (ev (D.l i) x)^3 * sq (ev (D.l i) u))

/-- The attractive Newtonian equation tested against any vector w. -/
def law (x a : Plane) : Prop := ∀ w, ip w a = -D.pull x w

lemma potential_conj (x : Plane) : conj (D.potential x) = D.potential x := by
  simp [potential, ir_conj]

lemma pull_self {x : Plane} (hx : D.free x) : D.pull x x = D.potential x := by
  apply sum_congr rfl
  intro i _
  calc
    _ = D.m i * ir (ev (D.l i) x) * (ir (ev (D.l i) x)^2 * sq (ev (D.l i) x)) := by
      unfold sq
      ring
    _ = _ := by rw [ir_sq (hx i), mul_one]

lemma pull_conj (x u : Plane) :
    conj (D.pull x u) = ∑ i, D.m i * ir (ev (D.l i) x)^3 * conj (ev (D.l i) x) *
      ev (D.l i) u := by
  simp [pull, ir_conj]

lemma flux_eq (x u : Plane) : D.flux x u = D.pull x u + conj (D.pull x u) := by
  rw [pull_conj]
  unfold flux pull
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold flow
  ring

end Frame
end TruthMines.Results.Saari
