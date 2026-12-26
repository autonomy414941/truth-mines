module

public import TruthMines.Results.PositiveTwists.Modes
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Normally convergent nonlinear Euler remainders with a free parameter -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate

theorem bound_series {P : Type} {d : P → ℝ} {w : P → ℂ} (hd : Summable d)
    (h : ∀ p, ‖w p‖ ≤ d p) : ‖∑' p, w p‖ ≤ ∑' p, d p := by
  have he := Summable.of_nonneg_of_le (fun p => norm_nonneg _) h hd
  exact (norm_tsum_le_tsum_norm he).trans (he.tsum_le_tsum h hd)

theorem series_diff {P : Type} {d : P → ℝ} {w : P → ℂ → ℂ} {x : ℝ} {z : ℂ}
    (hd : Summable d) (hw : ∀ p (y : ℂ), x < y.re → DifferentiableAt ℂ (w p) y)
    (hm : ∀ p (y : ℂ), x < y.re → ‖w p y‖ ≤ d p) (hz : x < z.re) :
    DifferentiableAt ℂ (fun y => ∑' p, w p y) z := by
  have ho : IsOpen {y : ℂ | x < y.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (Complex.differentiableOn_tsum_of_summable_norm (F := w) hd
    (fun p y hy => (hw p y hy).differentiableWithinAt) ho hm).differentiableAt (ho.mem_nhds hz)

namespace Rows

variable {ι : Type} {D : Rows ι} {L A : ℝ}

variable {C M : ℝ} {H : ι → ι → ℂ → ℂ} {f g : ι → ℝ → ℂ} {ε : ℝ}

variable {τ : Type} [PseudoMetricSpace τ] {t u : τ} {R : ℝ}
variable {B : ℝ} {α v : ι → Nat.Primes → ℂ × ℂ}
variable {d : Nat.Primes → ℝ} {r : τ → ι → Nat.Primes → ℂ × ℂ → ℂ → ℂ}

/-- Only the lower bound on the archimedean height will use the sum of the
majorant, which is independent of the boundary input and the free parameter. -/
structure Errors (D : Rows ι) (R : ℝ) (d : Nat.Primes → ℝ)
    (r : τ → ι → Nat.Primes → ℂ × ℂ → ℂ → ℂ) : Prop where
  pos : ∀ p, 0 ≤ d p
  sum : Summable d
  holo : ∀ t i p x, bothReal x → ‖x‖ ≤ R →
    ∀ z : ℂ, -(3/20 : ℝ) < z.re → DifferentiableAt ℂ (r t i p x) z
  sym : ∀ t i p x, bothReal x → ‖x‖ ≤ R → ∀ z : ℂ, -(3/20 : ℝ) < z.re →
    r t (D.dual i) p x (conj z) = conj (r t i p x z)
  size : ∀ t i p x, bothReal x → ‖x‖ ≤ R → ∀ z : ℂ, -(3/20 : ℝ) < z.re →
    ‖r t i p x z‖ ≤ d p
  lip : ∀ t u i p x y, bothReal x → ‖x‖ ≤ R → bothReal y → ‖y‖ ≤ R →
    ∀ z : ℂ, -(3/20 : ℝ) < z.re →
      ‖r t i p x z - r u i p y z‖ ≤ d p * (dist t u + ‖x-y‖)

variable [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

def errorSum (D : Rows ι) (r : τ → ι → Nat.Primes → ℂ × ℂ → ℂ → ℂ)
    (v : ι → Nat.Primes → ℂ × ℂ) (t : τ) (f : ι → ℝ → ℂ) (i : ι) (z : ℂ) :=
  ∑' p, r t i p (D.drive v f p) z

theorem Errors.bound (h : D.Errors (D.radius B) d r) (hv : D.Columns B v)
    (hf : D.Boundary f) (t : τ) (i : ι) (p : Nat.Primes) (z : ℂ) (hz : -(3/20 : ℝ) < z.re) :
    ‖r t i p (D.drive v f p) z‖ ≤ d p :=
  h.size _ _ _ _ (hv.real hf p) (hv.size hf p) z hz

theorem Errors.converges (h : D.Errors (D.radius B) d r) (hv : D.Columns B v)
    (hf : D.Boundary f) (t : τ) (i : ι) (z : ℂ) (hz : -(3/20 : ℝ) < z.re) :
    Summable (fun p => r t i p (D.drive v f p) z) :=
  .of_norm_bounded h.sum (fun p => h.bound hv hf t i p z hz)

theorem Errors.diff (h : D.Errors (D.radius B) d r) (hv : D.Columns B v)
    (hf : D.Boundary f) (t : τ) (i : ι) (z : ℂ) (hz : -(3/20 : ℝ) < z.re) :
    DifferentiableAt ℂ (D.errorSum r v t f i) z :=
  series_diff (w := fun p => r t i p (D.drive v f p)) h.sum
    (fun p => h.holo _ _ _ _ (hv.real hf p) (hv.size hf p)) (h.bound hv hf t i) hz

theorem Errors.conjugate (h : D.Errors (D.radius B) d r) (hv : D.Columns B v)
    (hf : D.Boundary f) (t : τ) (i : ι) (z : ℂ) (hz : -(3/20 : ℝ) < z.re) :
    D.errorSum r v t f (D.dual i) (conj z) = conj (D.errorSum r v t f i z) := by
  rw [errorSum, errorSum, Complex.conj_tsum]
  exact tsum_congr fun p => h.sym t i p _ (hv.real hf p) (hv.size hf p) z hz

theorem Errors.near (h : D.Errors (D.radius B) d r) (hv : D.Columns B v)
    (hf : D.Boundary f) (hg : D.Boundary g) (hu : dist t u ≤ ε)
    (hc : D.Close ε f g) (i : ι) (z : ℂ) (hz : -(3/20 : ℝ) < z.re) :
    ‖D.errorSum r v t f i z - D.errorSum r v u g i z‖ ≤
      (∑' p, d p) * (1 + D.radius B) * ε := by
  rw [errorSum, errorSum, ← (h.converges hv hf t i z hz).tsum_sub (h.converges hv hg u i z hz),
    ← tsum_mul_right, ← tsum_mul_right]
  refine bound_series ((h.sum.mul_right _).mul_right _) fun p => ?_
  apply (h.lip t u i p _ _ (hv.real hf p) (hv.size hf p)
    (hv.real hg p) (hv.size hg p) z hz).trans
  rw [mul_assoc, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hu
    (hv.move hf hg (dist_nonneg.trans hu) hc p)) (h.pos p)

end Rows

end TruthMines.Results.PositiveTwists
