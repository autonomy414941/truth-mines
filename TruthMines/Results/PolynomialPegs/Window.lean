module

public import TruthMines.Results.PolynomialPegs.Pattern

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Set Filter Topology
open Real (exp)
variable {p q ρ R T k U μ : ℝ} {f : ℝ → ℝ}

/-- On late enough intervals, a shift by twice the angular error budget
costs a factor of at most 1/μ in the squared radius. -/
structure Quiet (f : ℝ → ℝ) (p q ρ R T k μ U : ℝ) : Prop where
  slow : Slow f
  p_pos : 0 < p
  q_pos : 0 < q
  sum : p+q=1
  room : T+k ≤ U
  width : 0 < k
  pos : 0 < μ
  small : μ < 1
  fit : ρ^2 ≤ μ^3 * R^2
  shift : ∀ t ≥ U, μ * f (t-k) ≤ f (t+k)

namespace Quiet
variable (h : Quiet f p q ρ R T k μ U)
include h

theorem ahead (t : ℝ) (ht : U ≤ t) : μ*f t ≤ f (t+k) :=
  (mul_le_mul_of_nonneg_left (h.slow.anti (sub_le_self t h.width.le)) h.pos.le).trans (h.shift t ht)

theorem behind (t : ℝ) (ht : U ≤ t) : μ*f (t-k) ≤ f t :=
  (h.shift t ht).trans (h.slow.anti (le_add_of_nonneg_right h.width.le))

theorem apart {x y : ℝ} (hx : U ≤ x) (hxy : f y < μ*f x) : 2*k < y-x := by
  have hh := h.shift (x+k) (by linarith [h.width])
  rw [add_sub_cancel_right] at hh
  by_contra! hle
  exact hxy.not_ge (hh.trans (h.slow.anti (by linarith)))

theorem buffered {x y z : ℝ} (hx : U ≤ x) (hy : U ≤ y) (hz : U ≤ z)
    (e : f y < μ^3*(p*f x+q*f z)) : f (y-k) < μ*(p*f (x+k)+q*f (z+k)) := by
  apply lt_of_mul_lt_mul_left _ h.pos.le
  refine (h.behind y hy).trans_lt (e.trans_le ?_)
  have hh := add_le_add (mul_le_mul_of_nonneg_left (h.ahead x hx) h.p_pos.le)
    (mul_le_mul_of_nonneg_left (h.ahead z hz) h.q_pos.le)
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg μ)]

theorem buffered' {x y z : ℝ} (hx : U ≤ x) (hy : U ≤ y) (hz : U ≤ z)
    (e : p*f x+q*f z < μ^3*f y) : p*f (x-k)+q*f (z-k) < μ*f (y+k) := by
  apply lt_of_mul_lt_mul_left _ h.pos.le
  have hh := add_le_add (mul_le_mul_of_nonneg_left (h.behind x hx) h.p_pos.le)
    (mul_le_mul_of_nonneg_left (h.behind z hz) h.q_pos.le)
  linarith only [hh,e,mul_le_mul_of_nonneg_left (h.ahead y hy) (sq_nonneg μ)]

theorem test {x y a b : ℝ} (ha : 2*k < a) (hb : 2*k < b)
    (h1 : f x < μ^3 * (p*f (x-a)+q*f (x+b)))
    (h2 : p*f (y-a)+q*f (y+b) < μ^3 * f y)
    (hs : ∀ t ∈ uIcc x y, U ≤ t-a ∧ R^2 * f (t-a) ≤ f t) :
    Nonempty (Pattern f p q ρ T k μ) := by
  have hx := (hs x left_mem_uIcc).1
  have hy := (hs y right_mem_uIcc).1
  have hk := h.width
  refine ⟨⟨a,b,x,y,ha,hb,h.buffered hx (by linarith) (by linarith) h1,
    h.buffered' hy (by linarith) (by linarith) h2,?_⟩⟩
  intro t ht
  obtain ⟨hl,hu⟩ := hs t ht
  refine ⟨by linarith [h.room],Or.inl ?_⟩
  have hμ := h.pos
  have h3 := mul_le_mul_of_nonneg_right h.fit (h.slow.pos (t-a-k)).le
  have h4 := mul_le_mul_of_nonneg_left (h.behind (t-a) hl) (show 0 ≤ μ^2*R^2 by positivity)
  have h5 := mul_le_mul_of_nonneg_left (h.ahead t (by linarith)) hμ.le
  linarith only [h3,h4,h5,mul_le_mul_of_nonneg_left hu (sq_nonneg μ)]

end Quiet

end TruthMines.PolynomialPegs
