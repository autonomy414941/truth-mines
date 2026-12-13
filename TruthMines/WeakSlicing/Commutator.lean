module

public import TruthMines.WeakSlicing.Oscillation

/-!
# Centering the potential before averaging

Each weight is the difference of two smoothed low-gap cutoffs. The terms
lost by moving the potential inside the smoothings telescope, leaving
only one test at the coarsest scale.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar

open TruthMines.Core.TransportDual Finset

namespace Slab

variable {d n m : ℕ} [NeZero d] {P : Gauge} (A : Slab d n) (E : Envelope d m P)

def exchange (w : Test d) (s : ℝ) : Test d :=
  E.mid * A.smooth s w - A.smooth s (E.mid * w)

lemma exchange_vanishes (w : Test d) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    vanishes (A.exchange E w s) 4 := by
  have he : vanishes (E.mid * w) 3 := by
    intro x hx
    rw [ContinuousMap.mul_apply,E.mid_vanishes x hx,zero_mul]
  intro x hx
  rw [exchange, ContinuousMap.sub_apply, ContinuousMap.mul_apply, E.mid_vanishes x (by linarith),
    zero_mul, A.smooth_vanishes hs he x (by linarith), sub_zero]

def commutator (N i : ℕ) (s : ℝ) : Test d := A.exchange E (mask E N i) s

lemma commutator_vanishes (N i : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    vanishes (A.commutator E N i s) 4 :=
  A.exchange_vanishes E _ hs hs'

lemma exchange_apply (N i : ℕ) (w : Test d) (s : ℝ) (x : Space d) :
    A.exchange E (mask E N i * w) s x =
      ∫ a, increment E N i x (jump a) * w (x + jump a) ∂A.samples s := by
  rw [exchange, ContinuousMap.sub_apply, ContinuousMap.mul_apply, smooth_apply, smooth_apply,
    ← integral_const_mul, ← integral_sub (compact_int (by fun_prop)) (compact_int (by fun_prop))]
  simp only [increment, sub_mul, ContinuousMap.mul_apply, mul_assoc]

lemma commutator_apply (N i : ℕ) (s : ℝ) (x : Space d) :
    A.commutator E N i s x = ∫ a, increment E N i x (jump a) ∂A.samples s := by
  simpa only [commutator,mul_one,ContinuousMap.one_apply] using A.exchange_apply E N i 1 s x

omit [NeZero d] in
lemma average_lip {s : ℝ} {f g : Draw d s → ℝ} {K : ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ a, |f a - g a| ≤ K) :
    |(∫ a, f a ∂A.samples s) - ∫ a, g a ∂A.samples s| ≤ K := by
  rw [← integral_sub (compact_int hf) (compact_int hg)]
  refine (abs_integral_le_integral_abs ..).trans ?_
  simpa only [integral_const,probReal_univ,one_smul] using!
    (integral_mono (compact_int ((hf.sub hg).abs) (μ := A.samples s)) (integrable_const K) h)

lemma commutator_lip (N i : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ width i)
    (x y : Space d) :
    |A.commutator E N i s x - A.commutator E N i s y| ≤ rate P i * dist x y := by
  rw [commutator_apply,commutator_apply]
  apply A.average_lip (by unfold increment; fun_prop) (by unfold increment; fun_prop)
  exact fun a => increment_lip E N x y ((jump_le hs a).trans hs')

lemma blocks (N i : ℕ) :
    A.averages.weight E N i = A.smooth (scale i) (mask E N i) -
      A.smooth (scale (i+2)) (mask E N (i+1)) := by
  simp only [mask, map_sub, smooth_one, sub_sub_sub_cancel_left, Averages.weight, averages]

def centered (N i : ℕ) : Test d :=
  A.commutator E N i (scale i) - A.commutator E N (i+1) (scale (i+2))

def boundary (N i : ℕ) : Test d :=
  A.smooth (scale (i+1)) (A.smooth (scale i) (E.mid * mask E N i))

lemma split_exchange (i : ℕ) (u v : Test d) :
    A.smooth (scale (i+1))
        (E.mid * (A.smooth (scale i) u - A.smooth (scale (i+2)) v)) =
      A.smooth (scale (i+1))
        (A.exchange E u (scale i) - A.exchange E v (scale (i+2))) +
      (A.smooth (scale (i+1)) (A.smooth (scale i) (E.mid * u)) -
        A.smooth (scale (i+2)) (A.smooth (scale (i+1)) (E.mid * v))) := by
  rw [mul_sub, exchange, exchange, A.smooth_comm (scale (i+2)) (scale (i+1))]
  simp only [map_sub]
  abel

lemma split_piece (N i : ℕ) :
    A.smooth (scale (i+1)) (A.averages.piece E N i) =
      A.smooth (scale (i+1)) (A.centered E N i) +
        (A.boundary E N i - A.boundary E N (i+1)) := by
  rw [Averages.piece, A.blocks]
  exact A.split_exchange E i _ _

theorem decompose (N : ℕ) :
    A.averages.interpolant E N =
      (∑ i ∈ range (N+1), A.smooth (scale (i+1)) (A.centered E N i)) +
        A.smooth (scale 1) (A.smooth (scale 0) E.mid) := by
  change (∑ i ∈ range (N+1), A.smooth (scale (i+1)) (A.averages.piece E N i)) = _
  simp_rw [A.split_piece]
  rw [sum_add_distrib, Finset.sum_range_sub' (A.boundary E N)]
  simp [boundary, mask_start,mask_stop]

end Slab

end TruthMines.WeakSlicing
