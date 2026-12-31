module

public import TruthMines.Results.WeakSlicing.Oscillation
public import TruthMines.Results.WeakSlicing.Convolver

/-!
# Centering the potential before averaging

Each weight is the difference of two smoothed low-gap cutoffs. The terms
lost by moving the potential inside the smoothings telescope, leaving
only one test at the coarsest scale.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_pos)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar

open TruthMines.Core.Analysis.TransportDual Finset

namespace Convolver

variable {d m : ℕ} {P : Gauge} (A : Convolver d) (E : Envelope d m P)

def exchange (w : Test d) (s : ℝ) : Test d :=
  E.mid * A.smooth s w - A.smooth s (E.mid * w)

def commutator (N i : ℕ) (s : ℝ) : Test d := A.exchange E (mask E N i) s

def changeAt (N i : ℕ) (x : Space d) : Test d :=
  ⟨increment E N i x,by unfold increment; fun_prop⟩

lemma commutator_apply (N i : ℕ) {s : ℝ} (hs : 0 < s) (x : Space d) :
    A.commutator E N i s x = A.smooth s (changeAt E N i x) 0 := by
  have he : changeAt E N i x =
      E.mid x • offset x (mask E N i) - offset x (E.mid * mask E N i) := by
    ext z
    simp [changeAt,increment,sub_mul]
  rw [commutator,exchange,ContinuousMap.sub_apply,ContinuousMap.mul_apply,
    A.translate hs _ x,A.translate hs _ x,he,map_sub,map_smul,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,smul_eq_mul]

lemma commutator_lip (N i : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ width i)
    (x y : Space d) :
    |A.commutator E N i s x - A.commutator E N i s y| ≤ rate P i * dist x y := by
  rw [A.commutator_apply E N i hs,A.commutator_apply E N i hs]
  apply A.difference hs
  exact fun z hz => increment_lip E N x y (hz.trans hs')

lemma blocks (N i : ℕ) :
    A.toAverages.weight E N i = A.smooth (scale i) (mask E N i) -
      A.smooth (scale (i+2)) (mask E N (i+1)) := by
  simp only [mask, map_sub, A.smooth_one (scale_pos _), sub_sub_sub_cancel_left, Averages.weight]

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
  rw [mul_sub, exchange, exchange, A.smooth_comm (scale_pos (i+2)) (scale_pos (i+1))
    (show vanishes (E.mid * v) 3 from fun x hx => by
      rw [ContinuousMap.mul_apply,E.mid_vanishes _ hx,zero_mul])]
  simp only [map_sub]
  abel

lemma split_piece (N i : ℕ) :
    A.smooth (scale (i+1)) (A.toAverages.piece E N i) =
      A.smooth (scale (i+1)) (A.centered E N i) +
        (A.boundary E N i - A.boundary E N (i+1)) := by
  rw [Averages.piece, A.blocks]
  exact A.split_exchange E i _ _

theorem decompose (N : ℕ) :
    A.toAverages.interpolant E N =
      (∑ i ∈ range (N+1), A.smooth (scale (i+1)) (A.centered E N i)) +
        A.smooth (scale 1) (A.smooth (scale 0) E.mid) := by
  change (∑ i ∈ range (N+1), A.smooth (scale (i+1)) (A.toAverages.piece E N i)) = _
  simp_rw [A.split_piece]
  rw [sum_add_distrib, Finset.sum_range_sub' (A.boundary E N)]
  simp [boundary, mask_start,mask_stop]

end Convolver

namespace Slab

variable {d n m : ℕ} [NeZero d] {P : Gauge} (A : Slab d n) (E : Envelope d m P)

abbrev exchange := A.convolver.exchange E
abbrev commutator := A.convolver.commutator E
abbrev centered := A.convolver.centered E

lemma exchange_vanishes (w : Test d) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    vanishes (A.exchange E w s) 4 := by
  have he : vanishes (E.mid * w) 3 := by
    intro x hx
    rw [ContinuousMap.mul_apply,E.mid_vanishes x hx,zero_mul]
  intro x hx
  simp only [exchange, Convolver.exchange, convolver, averages, ContinuousMap.sub_apply,
    ContinuousMap.mul_apply]
  rw [E.mid_vanishes x (by linarith),
    zero_mul, A.smooth_vanishes hs he x (by linarith), sub_zero]

lemma commutator_vanishes (N i : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    vanishes (A.commutator E N i s) 4 :=
  A.exchange_vanishes E _ hs hs'

lemma exchange_apply (N i : ℕ) (w : Test d) (s : ℝ) (x : Space d) :
    A.exchange E (mask E N i * w) s x =
      ∫ a, increment E N i x (jump a) * w (x + jump a) ∂A.samples s := by
  simp only [exchange, Convolver.exchange, convolver, averages, ContinuousMap.sub_apply,
    ContinuousMap.mul_apply]
  rw [smooth_apply, smooth_apply,
    ← integral_const_mul, ← integral_sub (compact_int (by fun_prop)) (compact_int (by fun_prop))]
  simp only [increment, sub_mul, ContinuousMap.mul_apply, mul_assoc]

omit [NeZero d] in
lemma average_lip {s : ℝ} {f g : Draw d s → ℝ} {K : ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ a, |f a - g a| ≤ K) :
    |(∫ a, f a ∂A.samples s) - ∫ a, g a ∂A.samples s| ≤ K := by
  rw [← integral_sub (compact_int hf) (compact_int hg)]
  refine (abs_integral_le_integral_abs ..).trans ?_
  simpa only [integral_const,probReal_univ,one_smul] using!
    (integral_mono (compact_int ((hf.sub hg).abs) (μ := A.samples s)) (integrable_const K) h)

lemma split_exchange (i : ℕ) (u v : Test d) :
    A.smooth (scale (i+1))
        (E.mid * (A.smooth (scale i) u - A.smooth (scale (i+2)) v)) =
      A.smooth (scale (i+1))
        (A.exchange E u (scale i) - A.exchange E v (scale (i+2))) +
      (A.smooth (scale (i+1)) (A.smooth (scale i) (E.mid * u)) -
        A.smooth (scale (i+2)) (A.smooth (scale (i+1)) (E.mid * v))) :=
  A.convolver.split_exchange E i u v

theorem decompose (N : ℕ) :
    A.averages.interpolant E N =
      (∑ i ∈ range (N+1), A.smooth (scale (i+1)) (A.centered E N i)) +
        A.smooth (scale 1) (A.smooth (scale 0) E.mid) :=
  A.convolver.decompose E N

end Slab

end TruthMines.WeakSlicing
