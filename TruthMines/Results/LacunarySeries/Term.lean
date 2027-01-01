module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Spec
public import Mathlib.Order.Filter.Ultrafilter.Basic
import TruthMines.Core.NumberTheory.ABC.HeightBounds

/-!
# Products in a moving window of exponents

At scale `s.t n`, a term is a fixed period times an algebraic factor
times a product of powers of the bases. Its vector records the limiting
logarithmic sizes of that product, divided by the scale. The algebraic
factor can vanish and is charged separately.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods
open Filter Real
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d : Type} [Fintype d]

structure Scale where
  sample : Ultrafilter ℕ
  t : ℕ → ℝ
  grows : Tendsto t sample.toFilter atTop

abbrev Scale.along (s : Scale) : Filter ℕ := s.sample.toFilter

theorem Scale.positive (s : Scale) : ∀ᶠ n in s.along, 0 < s.t n :=
  s.grows.eventually (eventually_gt_atTop 0)

variable {s : Scale}

@[ext] structure Term (S : Marks K) (s : Scale) where
  b : ℂ
  mem : b ∈ PeriodComplex
  c : ℕ → K
  u : ℕ → K
  supp : ∀ n, Supported S (u n)
  w : S → ℝ
  slope : ∀ v, Tendsto (fun n => vector S (u n) v / s.t n) s.along (𝓝 (w v))

namespace Term

def x (z : Term S s) (n : ℕ) := z.c n * z.u n
def value (σ : K →+* ℂ) (z : Term S s) (n : ℕ) := z.b * σ (z.x n)

def Cost (h : ℝ) (z : Term S s) : Prop := ∀ᶠ n in s.along, height (z.c n) ≤ h * s.t n

theorem Cost.mono {z : Term S s} {h H : ℝ} (hc : Cost h z) (hle : h ≤ H) : Cost H z := by
  filter_upwards [hc, s.positive] with n hn ht
  exact hn.trans (mul_le_mul_of_nonneg_right hle ht.le)

instance : One (Term S s) where
  one := {
    b := 1
    mem := one_mem _
    c := 1
    u := 1
    supp := fun _ => Supported.one _
    w := 0
    slope := fun _ => by simp
  }

instance : Mul (Term S s) where
  mul z y := {
    b := z.b * y.b
    mem := mul_mem z.mem y.mem
    c := z.c * y.c
    u := z.u * y.u
    supp := fun n => (z.supp n).mul (y.supp n)
    w := z.w + y.w
    slope := fun v => by
      simp only [Pi.mul_apply, vector_mul S (z.supp _).ne (y.supp _).ne, Pi.add_apply, add_div]
      exact (z.slope v).add (y.slope v)
  }

@[simp] theorem one_b : (1 : Term S s).b = 1 := rfl
@[simp] theorem one_c : (1 : Term S s).c = 1 := rfl
@[simp] theorem one_u : (1 : Term S s).u = 1 := rfl
@[simp] theorem one_w : (1 : Term S s).w = 0 := rfl
@[simp] theorem mul_b (z y : Term S s) : (z * y).b = z.b * y.b := rfl
@[simp] theorem mul_c (z y : Term S s) : (z * y).c = z.c * y.c := rfl
@[simp] theorem mul_u (z y : Term S s) : (z * y).u = z.u * y.u := rfl
@[simp] theorem mul_w (z y : Term S s) : (z * y).w = z.w + y.w := rfl

instance : CommMonoid (Term S s) where
  one_mul z := by ext <;> simp
  mul_one z := by ext <;> simp
  mul_assoc z y r := by ext <;> simp [mul_assoc, add_assoc]
  mul_comm z y := by ext <;> simp [mul_comm, add_comm]

@[simp] theorem value_one (σ : K →+* ℂ) (n : ℕ) : value σ (1 : Term S s) n = 1 := by
  simp [value, x]

@[simp] theorem value_mul (σ : K →+* ℂ) (z y : Term S s) (n : ℕ) :
    value σ (z * y) n = value σ z n * value σ y n := by
  simp [value, x]
  ring

theorem cost_one : Cost 0 (1 : Term S s) := by simp [Cost]

theorem Cost.mul {z y : Term S s} {h H : ℝ} (hz : Cost h z) (hy : Cost H y) :
    Cost (h + H) (z * y) := by
  filter_upwards [hz, hy] with n hn hn'
  rw [mul_c, Pi.mul_apply, add_mul]
  exact (height_mul_le _ _).trans (add_le_add hn hn')

theorem balanced (z : Term S s) : ∑ v, z.w v = 0 := by
  have hh := tendsto_finsetSum (Finset.univ : Finset S) fun v _ => z.slope v
  simp only [← Finset.sum_div, fun n => (z.supp n).sum, zero_div] at hh
  exact tendsto_nhds_unique hh tendsto_const_nhds

private theorem unit_height {u : K} (hu : Supported S u) : height u ≤ ∑ v, |vector S u v| := by
  have hm := ABC.hasMean_height_div u 1
  simp only [map_one, div_one] at hm
  rw [← hm.eq, S.mean_eq_sum]
  · refine Finset.sum_le_sum fun v _ => ?_
    rcases le_total (v.val.abv u) 1 with h | h
    · rw [max_eq_right h, log_one, mul_zero]
      exact abs_nonneg _
    · rw [max_eq_left h]
      exact le_abs_self _
  · intro v hv
    simp [hu.out v hv]

theorem Cost.growth {z : Term S s} {h : ℝ} (hc : Cost h z) :
    ∃ B : ℝ, ∀ᶠ n in s.along, height (z.x n) ≤ B * s.t n := by
  refine ⟨h + (∑ v, |z.w v|) + 1, ?_⟩
  have hm := tendsto_finsetSum (Finset.univ : Finset S) fun v _ => (z.slope v).abs
  filter_upwards [s.positive, hc, hm.eventually (gt_mem_nhds (lt_add_one _))] with n ht hn hu
  simp only [abs_div, abs_of_pos ht, ← Finset.sum_div] at hu
  have hv := (unit_height (z.supp n)).trans ((div_lt_iff₀ ht).mp hu).le
  exact (height_mul_le (z.c n) _).trans ((add_le_add hn hv).trans_eq (by ring))

end Term

end TruthMines.LacunarySeries
