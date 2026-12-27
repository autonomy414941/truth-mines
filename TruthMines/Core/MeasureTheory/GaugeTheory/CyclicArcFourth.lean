module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TruthMines.Core.MeasureTheory.GaugeTheory.OppositePairs
import Mathlib.Tactic

/-!
# Four marks on a circle of four intervals

The orbit weights distinguish adjacent and opposite pairs in each
multiplicity pattern. The same bound may be used on one mark to the
fourth power and on squares on two adjacent intervals.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CyclicArc

open _root_.MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b c d : Ω → ℝ} {x y : ℝ}

structure Estimate (μ : Measure Ω) (f : Ω → ℝ) (x : ℝ) : Prop where
  int : Integrable f μ
  bound : (∫ t, f t ∂μ) ≤ x

theorem Estimate.add (h : Estimate μ a x) (k : Estimate μ b y) :
    Estimate μ (fun t => a t + b t) (x+y) := by
  refine ⟨h.int.add k.int, ?_⟩
  rw [integral_add h.int k.int]
  exact add_le_add h.bound k.bound

theorem Estimate.scale (h : Estimate μ a x) (w : ℝ) (hw : 0 ≤ w) :
    Estimate μ (fun t => w * a t) (w*x) := by
  refine ⟨h.int.const_mul w, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.bound hw

structure Prices where
  one : ℝ
  near : ℝ
  far : ℝ
  opposite : ℝ
  consecutive : ℝ
  separated : ℝ
  all : ℝ

def Prices.total (p : Prices) :=
  28*p.one + 32*p.near + 16*p.far + 12*p.opposite +
  96*p.consecutive + 48*p.separated + 24*p.all

/-- One rotation. Opposite doubles and four singles are counted more
than once by rotation. Their coefficients in this polynomial account
for those stabilizers. -/
def term (i j k l : ℝ) : ℝ :=
  i^4 + 4*(i^3*j) + 4*(i^3*l) + 4*(i^3*k) +
  6*(i^2*j^2) + 3*(i^2*k^2) +
  12*(i^2*j*k) + 12*(i^2*k*l) + 12*(i^2*j*l) + 6*(i*j*k*l)

theorem expand (i j k l : ℝ) :
    (i+j+k+l)^4 = term i j k l + term j k l i + term k l i j + term l i j k := by
  unfold term
  ring

structure Row (p : Prices) (μ : Measure Ω) (a b c d : Ω → ℝ) : Prop where
  alone : Estimate μ (fun t => (a t)^4) p.one
  right : Estimate μ (fun t => (a t)^3 * b t) p.near
  left : Estimate μ (fun t => (a t)^3 * d t) p.near
  across : Estimate μ (fun t => (a t)^3 * c t) p.far
  pair : Estimate μ (fun t => (a t)^2 * (b t)^2) p.one
  double : Estimate μ (fun t => (a t)^2 * (c t)^2) p.opposite
  next : Estimate μ (fun t => (a t)^2 * b t * c t) p.consecutive
  prev : Estimate μ (fun t => (a t)^2 * c t * d t) p.consecutive
  both : Estimate μ (fun t => (a t)^2 * b t * d t) p.separated
  full : Estimate μ (fun t => a t * b t * c t * d t) p.all

variable {p : Prices}

theorem Row.control (h : Row p μ a b c d) :
    Estimate μ (fun t => term (a t) (b t) (c t) (d t)) (p.total/4) := by
  have h₁ := (h.alone.add (h.right.scale 4 (by norm_num))).add (h.left.scale 4 (by norm_num))
  have h₂ := (h₁.add (h.across.scale 4 (by norm_num))).add (h.pair.scale 6 (by norm_num))
  have h₃ := (h₂.add (h.double.scale 3 (by norm_num))).add (h.next.scale 12 (by norm_num))
  have h₄ := (h₃.add (h.prev.scale 12 (by norm_num))).add (h.both.scale 12 (by norm_num))
  have h₅ := h₄.add (h.full.scale 6 (by norm_num))
  exact ⟨h₅.int, h₅.bound.trans (by unfold Prices.total; linarith)⟩

theorem fourth (h : Row p μ a b c d) (i : Row p μ b c d a)
    (j : Row p μ c d a b) (k : Row p μ d a b c) :
    (∫ t, (a t + b t + c t + d t)^4 ∂μ) ≤ p.total := by
  have H := ((h.control.add i.control).add j.control).add k.control
  simp_rw [expand]
  exact H.bound.trans (by linarith)

def p110 : Prices := ⟨189739, 56999, 41908, 36495, 17117, 9249, 18998⟩
def p111 : Prices := ⟨210181, 67316, 49953, 42100, 21907, 12013, 29113⟩

theorem fourth110 (h : Row p110 μ a b c d) (i : Row p110 μ b c d a)
    (j : Row p110 μ c d a b) (k : Row p110 μ d a b c) :
    (∫ t, (a t + b t + c t + d t)^4 ∂μ) ≤ 57.312^4 :=
  (fourth h i j k).trans (by norm_num [Prices.total, p110])

theorem fourth111 (h : Row p111 μ a b c d) (i : Row p111 μ b c d a)
    (j : Row p111 μ c d a b) (k : Row p111 μ d a b c) :
    (∫ t, (a t + b t + c t + d t)^4 ∂μ) ≤ 59.724^4 :=
  (fourth h i j k).trans (by norm_num [Prices.total, p111])

end TruthMines.Core.MeasureTheory.GaugeTheory.CyclicArc
