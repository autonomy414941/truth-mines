module

public import TruthMines.Results.SphericalCoupling.Recovery
public import TruthMines.Results.WeakSlicing.Commutator
public import TruthMines.Results.WeakSlicing.Rate

/-!
# Localization on the low-gap side
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_pos scale_unit)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalCoupling

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual

open TruthMines.EvenSlicing.Slice TruthMines.WeakSlicing

namespace OddCase

variable {d n m : ℕ} [NeZero d] {P : Gauge} (A : Slab d n) (E : Envelope d m P)

lemma stable : Stable A.averages := by
  intro i f L hf x y
  change |A.smooth _ _ x - A.smooth _ _ y| ≤ _
  rw [Slab.smooth_apply, Slab.smooth_apply]
  apply A.average_lip (by fun_prop) (by fun_prop)
  intro a
  simpa only [dist_add_right] using hf (x+Slab.jump a) (y+Slab.jump a)

def inside (N i : ℕ) := if i = 0 then (0 : Test d) else veil A.averages N i

def low (N i : ℕ) := mask E N i * inside A N i

def first (N : ℕ) := E.mid * A.smooth (scale 2) (veil A.averages N 1)

def pair (N i : ℕ) :=
  A.exchange E (low A E N i) (scale i) -
    A.exchange E (low A E N (i+1)) (scale (i+2))

def boundary (N i : ℕ) :=
  A.smooth (scale (i+1)) (A.smooth (scale i) (E.mid * low A E N i))

private lemma low_eq (N i : ℕ) :
    low A E N i = inside A N i - restrictedGate A.averages E N i := by
  cases i with
  | zero => simp [low,inside,restrictedGate,gate_start]
  | succ i =>
    simp only [low,inside,Nat.succ_ne_zero,ite_false,mask,restrictedGate,sub_mul,one_mul,
      mul_comm (gate E N _)]

private lemma block_split {N i : ℕ} (hi : i ≤ N) :
    E.mid * block A.averages E N i =
      E.mid * (A.smooth (scale i) (low A E N i) -
        A.smooth (scale (i+2)) (low A E N (i+1))) +
      if i = 0 then first A E N else 0 := by
  rw [low_eq, low_eq, map_sub, map_sub,block]
  change E.mid * (A.smooth _ _ - A.smooth _ _) = _
  cases i with
  | zero =>
    simp only [inside,ite_true,zero_add,one_ne_zero,ite_false,map_zero,first]
    ring
  | succ i =>
    have he : A.smooth (scale (i+1)) (veil A.averages N (i+1)) =
        A.smooth (scale (i+1+2)) (veil A.averages N (i+1+1)) :=
      veil_step A.averages (by omega) hi
    simp only [inside,Nat.succ_ne_zero,ite_false,he]
    ring

private lemma split {N i : ℕ} (hi : i ≤ N) :
    A.smooth (scale (i+1)) (E.mid * block A.averages E N i) =
      A.smooth (scale (i+1)) (pair A E N i) +
        (boundary A E N i - boundary A E N (i+1)) +
        if i = 0 then A.smooth (scale 1) (first A E N) else 0 := by
  rw [block_split A E hi, map_add,A.split_exchange]
  congr 1
  cases i <;> simp

theorem decompose (N : ℕ) :
    recovery A.averages E N =
      (∑ i ∈ Finset.range (N+1), A.smooth (scale (i+1)) (pair A E N i)) +
        A.smooth (scale 1) (first A E N) := by
  unfold recovery
  refine Eq.trans (Finset.sum_congr rfl fun i hi => split A E
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_sub' (boundary A E N)]
  simp [boundary, low, inside, mask_stop]

lemma inside_lip (N i : ℕ) (x y : Space d) :
    |inside A N i x - inside A N i y| ≤ dist x y := by
  unfold inside
  split
  · simp [dist_nonneg]
  · exact veil_lip _ (stable A) ..

lemma inside_bound (N i : ℕ) (x : Space d) : |inside A N i x| ≤ 1 := by
  unfold inside
  split
  · simp
  · have h := veil_bounds A.averages N i x
    exact (abs_of_nonneg h.1).trans_le h.2

private lemma product {a b u v L t : ℝ} (ha : |a| ≤ L) (hv : |v| ≤ 1)
    (h : |a-b| ≤ L*t) (hu : |u-v| ≤ t) : |a*u-b*v| ≤ 2*L*t := by
  rw [show a*u-b*v = a*(u-v)+(a-b)*v by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  have e := mul_le_mul ha hu (abs_nonneg _) ((abs_nonneg _).trans ha)
  linarith [(mul_le_of_le_one_right (abs_nonneg _) hv).trans h]

lemma commutator_lip (N i : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ width i)
    (x y : Space d) :
    |A.exchange E (low A E N i) s x - A.exchange E (low A E N i) s y| ≤
      2 * rate P i * dist x y := by
  rw [low,A.exchange_apply,A.exchange_apply]
  apply A.average_lip (by unfold increment; fun_prop) (by unfold increment; fun_prop)
  intro a
  have ha := (Slab.jump_le hs a).trans hs'
  apply product _ (inside_bound ..) (increment_lip E N x y ha)
  · simpa only [dist_add_right] using inside_lip A N i (x+Slab.jump a) (y+Slab.jump a)
  · refine (increment_size E N x ha).trans ?_
    rw [rate,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (slope_pos ..).le
    unfold width
    linarith [scale_unit i, grow_factor (by norm_num : (1:ℝ) ≤ 272) P]

lemma first_lip (N : ℕ) (x y : Space d) :
    |first A E N x - first A E N y| ≤ 2 * P.slope 12 * dist x y := by
  have ha : P.cost 12 ≤ P.slope 12 := by
    have hc := (show (12:ℝ) ≤ 272 by norm_num).trans (grow_factor (by norm_num) P)
    linarith [P.normalize (by norm_num : (0:ℝ) < 12),
      mul_le_mul_of_nonneg_right hc (P.nonneg (by norm_num : (0:ℝ) ≤ 12))]
  rw [first,ContinuousMap.mul_apply,ContinuousMap.mul_apply]
  have hv : A.smooth (scale 2) (veil A.averages N 1) y ∈ Icc (0:ℝ) 1 :=
    A.smooth_mem (scale_pos _) fun _ _ => veil_bounds ..
  apply product ((mid_abs E x).trans ha) ((abs_of_nonneg hv.1).trans_le hv.2) (mid_global ..)
  have he : ∀ u v, |veil A.averages N 1 u - veil A.averages N 1 v| ≤ 1 * dist u v := by
    simpa only [one_mul] using veil_lip _ (stable A) N 1
  simpa only [one_mul] using! stable A (i := 2) he x y


end OddCase

end TruthMines.SphericalCoupling
