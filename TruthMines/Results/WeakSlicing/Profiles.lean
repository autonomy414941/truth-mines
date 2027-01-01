module

public import TruthMines.Results.WeakSlicing.RadialLaw

/-!
# Transport costs localized to a range of distances
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_pos)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar

open TruthMines.Core.Analysis.TransportDual Finset

/-- An admissible charge. The normalized costs must be bounded by the budget.
In odd codimension the sum over the geometric scales must also fit. -/
structure Profile (m : ℕ) where
  cost : ℝ → ℝ
  continuous : Continuous cost
  zero : cost 0 = 0
  budget : ℝ
  nonneg : 0 ≤ budget
  cost_nn : ∀ {r}, 0 ≤ r → 0 ≤ cost r
  positive : 0 < budget → ∀ {r}, 0 < r → 0 < cost r
  lower : ∀ {r s}, 0 ≤ r → r ≤ s → cost r * s ≤ cost s * r
  upper : ∀ {r s}, 0 ≤ r → r ≤ s → cost s * r^(m+2) ≤ cost r * s^(m+2)
  ceiling : ∀ {r}, 0 ≤ r → cost r ≤ budget * r^(m+1)
  total : Odd m → ∀ N : ℕ, (∑ i ∈ range (N+1), cost (scale i) / scale i^(m+1)) ≤ budget

namespace Profile

variable {m : ℕ} (B D : Profile m)

def free (m : ℕ) : Profile m where
  cost _ := 0
  continuous := by fun_prop
  zero := rfl
  budget := 0
  nonneg := le_rfl
  cost_nn _ := le_rfl
  positive h := False.elim (lt_irrefl _ h)
  lower := by simp
  upper := by simp
  ceiling := by simp
  total := by simp

def critical (h : Even m) : Profile m where
  cost r := r^(m+1)
  continuous := by fun_prop
  zero := zero_pow (Nat.succ_ne_zero _)
  budget := 1
  nonneg := zero_le_one
  cost_nn hr := pow_nonneg hr _
  positive := by intro _ _ hr; exact pow_pos hr _
  lower := (monomial m).lower
  upper := by
    intro r s hr hs
    rw [pow_succ r (m+1),pow_succ s (m+1)]
    have he := mul_le_mul_of_nonneg_left hs
      (mul_nonneg (pow_nonneg hr (m+1)) (pow_nonneg (hr.trans hs) (m+1)))
    linarith
  ceiling := by simp
  total ho := False.elim ((Nat.not_even_iff_odd.mpr ho) h)

def combine : Profile m where
  cost r := B.cost r + D.cost r
  continuous := B.continuous.add D.continuous
  zero := by rw [B.zero,D.zero,add_zero]
  budget := B.budget + D.budget
  nonneg := add_nonneg B.nonneg D.nonneg
  cost_nn hr := add_nonneg (B.cost_nn hr) (D.cost_nn hr)
  positive := by
    intro h r hr
    rcases B.nonneg.eq_or_lt with hb|hb
    · exact add_pos_of_nonneg_of_pos (B.cost_nn hr.le) (D.positive (by linarith) hr)
    · exact add_pos_of_pos_of_nonneg (B.positive hb hr) (D.cost_nn hr.le)
  lower := by
    intro r s hr hs
    rw [add_mul,add_mul]
    exact add_le_add (B.lower hr hs) (D.lower hr hs)
  upper := by
    intro r s hr hs
    rw [add_mul,add_mul]
    exact add_le_add (B.upper hr hs) (D.upper hr hs)
  ceiling := by
    intro r hr
    rw [add_mul]
    exact add_le_add (B.ceiling hr) (D.ceiling hr)
  total := by
    intro ho N
    simp only [add_div, sum_add_distrib]
    exact add_le_add (B.total ho N) (D.total ho N)

def times (c : ℝ) (hc : 0 ≤ c) : Profile m where
  cost r := c * B.cost r
  continuous := continuous_const.mul B.continuous
  zero := by rw [B.zero,mul_zero]
  budget := c * B.budget
  nonneg := mul_nonneg hc B.nonneg
  cost_nn hr := mul_nonneg hc (B.cost_nn hr)
  positive := by
    intro h r hr
    exact mul_pos (pos_of_mul_pos_left h B.nonneg) (B.positive (pos_of_mul_pos_right h hc) hr)
  lower := by
    intro r s hr hs
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (B.lower hr hs) hc
  upper := by
    intro r s hr hs
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (B.upper hr hs) hc
  ceiling := by
    intro r hr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (B.ceiling hr) hc
  total := by
    intro ho N
    simp only [mul_div_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (B.total ho N) hc

def gauge (h : 0 < B.budget) : Gauge where
  cost := B.cost
  continuous := B.continuous
  zero := B.zero
  pos := B.positive h
  p := m+2
  hp := by omega
  lower := B.lower
  upper := B.upper
  slope r := 272^(m+2) * B.cost r / r
  normalize hr := div_mul_cancel₀ _ hr.ne'

lemma tail_sum (ho : Odd m) (N : ℕ) :
    (∑ i ∈ range (N+1), B.cost (scale (i+1)) / scale (i+1)^(m+1)) ≤ B.budget := by
  have he := B.total ho (N+1)
  rw [sum_range_succ'] at he
  exact (le_add_of_nonneg_right
    (div_nonneg (B.cost_nn (scale_pos 0).le) (pow_nonneg (scale_pos _).le _))).trans he

def distanceCost (X : Type*) [MetricSpace X] : C(X × X, ℝ) :=
  ⟨fun z => B.cost (dist z.1 z.2), B.continuous.comp (by fun_prop)⟩

def moments (X : Type*) [MetricSpace X] (m : ℕ) (K : ℝ) : MomentCone X where
  admits F a := ∃ B : Profile m, F = B.distanceCost X ∧ a = B.budget * K
  zero := ⟨free m,rfl,(zero_mul K).symm⟩
  add := by
    rintro _ _ _ _ ⟨B,rfl,rfl⟩ ⟨D,rfl,rfl⟩
    exact ⟨B.combine D,rfl,(add_mul ..).symm⟩
  smul := by
    rintro _ _ c hc ⟨B,rfl,rfl⟩
    exact ⟨B.times c hc,rfl,(mul_assoc ..).symm⟩

def test (d : ℕ) : C(Disk d × Disk d, ℝ) := B.distanceCost (Disk d)

def constraints (d m : ℕ) (K : ℝ) : MomentCone (Disk d) := moments (Disk d) m K

end Profile

end TruthMines.WeakSlicing
