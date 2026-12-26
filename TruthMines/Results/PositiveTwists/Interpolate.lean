module

public import TruthMines.Results.PositiveTwists.Stability
public import TruthMines.Results.PositiveTwists.StripEstimate

/-! # Reflection with a prescribed divisor and the original absolutely convergent prime expansion -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex
open scoped ComplexConjugate

/-- The coordinates are shared by all rows. Variation in each coordinate
is controlled by the same constant, independently of the height. -/
structure Controls {τ : Type} [PseudoMetricSpace τ] (R : ℝ)
    (x : τ → Nat.Primes → ℂ × ℂ) : Prop where
  real : ∀ t p, bothReal (x t p)
  size : ∀ t p, ‖x t p‖ ≤ R
  lip : ∀ t u p, ‖x t p - x u p‖ ≤ R * dist t u

namespace Rows

variable {ι : Type} {D : Rows ι} {L A : ℝ}

variable {C M : ℝ} {H : ι → ι → ℂ → ℂ} {f g : ι → ℝ → ℂ} {ε : ℝ}

variable {τ : Type} [PseudoMetricSpace τ] {t u : τ} {R : ℝ}
variable {B : ℝ} {α v : ι → Nat.Primes → ℂ × ℂ}
variable {d : Nat.Primes → ℝ} {r : τ → ι → Nat.Primes → ℂ × ℂ → ℂ → ℂ}

/-- Bounds relative to the exponential of G on vertical strips. -/
def Relative (g y : ℂ → ℂ) : Prop :=
  ∃ K W : ℝ, 0 ≤ K ∧ 0 ≤ W ∧ ∀ z : ℂ, 0 ≤ z.re → 1 ≤ |z.im| →
    ‖y z‖ ≤ K * ‖exp (g z)‖ * (1+|z.im|)^W

structure Realization (D : Rows ι) (G : ι → ℂ → ℂ) (α : ι → Nat.Primes → ℂ × ℂ)
    (r : ι → Nat.Primes → ℂ × ℂ → ℂ → ℂ) (move : Bool) (a : ℝ)
    (x : Nat.Primes → ℂ × ℂ) (Y : ι → ℂ → ℂ) : Prop where
  divisor : D.Reflected move a Y
  growth : ∀ i, Relative (G i) (Y i)
  initial : ∀ i (z : ℂ), 1/8 < z.re →
    Y i z = exp (G i z) *
      exp (∑' p, (pairing (α i p) (x p) * rate p z + r i p (x p) z))

theorem Regular.relative {G F : ι → ℂ → ℂ} (h : D.Regular L A F)
    (hb : D.Driven L A (G+F)) (move : Bool) {a : ℝ} (ha : 0 < a) (hu : a ≤ 1/10)
    (i : ι) : Relative (G i) (D.glued move a (G+F) i) := by
  refine ⟨4 * Real.exp (A * (L + D.q i)) * Real.exp (2 * reserve), A,
    by positivity, zero_le_one.trans hb.hA, ?_⟩
  intro z hp ht
  apply (hb.glued_size move ha hu i hp ht).trans
  rw [Pi.add_apply, Pi.add_apply, exp_add, norm_mul, norm_exp (F i z)]
  have he := Real.exp_le_exp.mpr ((re_le_norm _).trans (h.size i z (by linarith)))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (norm_nonneg _)) (by norm_num : (0:ℝ) ≤ 4))
      (Real.exp_pos _).le).trans ?_
  rw [height, mul_add A (L + _), Real.exp_add, Real.rpow_def_of_pos (by positivity),
    mul_comm (Real.log _)]
  exact le_of_eq (by ring)

variable {G : ι → ℂ → ℂ} {a : ℝ} {move : Bool}
variable [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

theorem Data.realize (h : D.Data L C B α v H r M d) (hG : D.Arch L (D.budget C) G)
    (ha : 0 < a) (hu : a ≤ 1/10) (hf : D.SolutionAt G H v r move a t f) :
    D.Realization G α (r t) move a (D.drive v f)
      (D.glued move a (G + D.feedback H v r t f)) := by
  have hb := h.driven hG t hf.1
  refine ⟨hb.reflected move ha hu, (h.regular t hf.1).relative hb move ha hu, ?_⟩
  intro i z hz
  have hs := h.modes.integrate h.kernels h.level h.small hf.1
    (hb.window move ha hu) hf.2 i hz
  have ht := h.err.converges h.modes.col hf.1 t i z (by linarith)
  rw [hb.glue_initial move ha hu i hz, (hs.add ht.hasSum).tsum_eq,
    Pi.add_apply, Pi.add_apply, feedback, errorSum, ← exp_add, ← exp_add]
  congr 1
  ring

theorem Data.interpolate (h : D.Data L C B α v H r M d) (hG : D.Arch L (D.budget C) G)
    (move : Bool) (ha : 0 < a) (hu : a ≤ 1/10) :
    ∃ (x : τ → Nat.Primes → ℂ × ℂ) (Y : τ → ι → ℂ → ℂ),
      Controls (D.radius B) x ∧ ∀ t, D.Realization G α (r t) move a (x t) (Y t) := by
  obtain ⟨f,hf⟩ := h.solutions hG move ha hu
  refine ⟨fun t => D.drive v (f t), fun t => D.glued move a (G + D.feedback H v r t (f t)),
    ?_, fun t => h.realize hG ha hu (hf t)⟩
  exact ⟨fun t => h.modes.col.real (hf t).1, fun t => h.modes.col.size (hf t).1,
    fun t u => h.lipschitz hG (hf t) (hf u)⟩

end Rows

end TruthMines.Results.PositiveTwists
