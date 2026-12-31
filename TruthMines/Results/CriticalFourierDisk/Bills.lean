module

public import TruthMines.Results.CriticalFourierDisk.Commutator
public import TruthMines.Results.CriticalFourierDisk.Spectral

/-!
# Cost of a spectral observation at each distance scale
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.CramerWold
open TruthMines.FourierTransport
open TruthMines.MomentSlicing
open TruthMines.Core.Analysis.GeometricBand (scale scale_anti scale_pos scale_unit size)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing
open Finset

variable {d m i j N : ℕ} {p K s : ℝ} {μ ν : Measure (Disk d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {P : Gauge}

def surcharge (p : ℝ) := (272 * (32*256*256:ℝ))^order p

lemma surcharge_pos (p : ℝ) : 0 < surcharge p := by unfold surcharge; positivity

def ratio (f : ℝ → ℝ) (p : ℝ) (i : ℕ) := f (scale (i+1)) / scale (i+1)^p

lemma ratio_pos (P : Gauge) (p : ℝ) (i : ℕ) : 0 < ratio P.cost p i :=
  div_pos (P.pos (scale_pos _)) (Real.rpow_pos_of_pos (scale_pos _) _)

lemma coeff_le (G : Growth P p) (h : i ≤ j) :
    coefficient P j ≤ surcharge p * P.cost (scale (i+1)) := by
  have he : reach j ≤ (32*256*256) * scale (i+1) := by
    rw [reach_eq,size]
    exact mul_le_mul_of_nonneg_left (scale_anti (by omega)) (by norm_num)
  rw [coefficient,surcharge,mul_pow,← G.order_eq,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((P.mono (reach_pos j).le he).trans (P.growth (scale_pos _) (by norm_num))) (by positivity)

variable (Q : Estimate μ ν p K) (G : Growth P p) (E : Envelope d m P)
include Q G

lemma bill (h : i ≤ j) {f : Test d} {b : ℝ} (hb : 0 ≤ b)
    (hf : vanishes f 4) (he : (∫ x, f x ^ 2) ≤ coefficient P j ^ 2 * b) :
    |delta μ ν ((averaging d).smooth (scale (i+1)) f)| ≤
      K * surcharge p * (ratio P.cost p i * √b) := by
  have hn := coeff_pos P j
  refine (Q.bound (scale_pos _) (scale_unit _) hf
    (by positivity : 0 ≤ coefficient P j * √b)
    (by rw [mul_pow,Real.sq_sqrt hb]; exact he)).trans ?_
  have hi := scale_pos (i+1)
  have := Q.nn
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (coeff_le G h) (Real.sqrt_nonneg b))
    (by positivity : 0 ≤ scale (i+1)^p)) this).trans_eq ?_
  unfold ratio
  ring

lemma comm_bill (hi : i ≤ j) (hn : j ≤ N+1) (hs : 0 < s) (hu : s ≤ 1) (hw : s ≤ width j) :
    |delta μ ν ((averaging d).smooth (scale (i+1)) ((averaging d).commutator E N j s))| ≤
      K * surcharge p * (ratio P.cost p i * √(amount E p N j)) :=
  bill Q G hi (amount_nn ..) (comm_support E _ _ hs hu) (comm_norm E G hn hs hu hw)

lemma centered_bill (hi : i ≤ N) :
    delta μ ν ((averaging d).smooth (scale (i+1)) ((averaging d).centered E N i)) ≤
      K * surcharge p * (ratio P.cost p i * √(amount E p N i)) +
      K * surcharge p * (ratio P.cost p i * √(amount E p N (i+1))) := by
  have ha := comm_bill Q G E (le_refl i) (hi.trans (Nat.le_succ N)) (scale_pos i)
    (scale_unit i) (by unfold width; linarith [scale_pos i])
  have hb := comm_bill Q G E (Nat.le_succ i) (Nat.succ_le_succ hi) (scale_pos (i+2))
    (scale_unit _) (by rw [width_succ]; exact scale_anti (by omega))
  rw [Convolver.centered,map_sub,map_sub,sub_eq_add_neg]
  exact add_le_add (le_abs_self _ |>.trans ha) ((neg_le_abs _).trans hb)

omit G Q in
private lemma compact_square {f : Test d} {C : ℝ} (hs : vanishes f 4) (ha : ∀ x, |f x| ≤ C) :
    (∫ x, f x ^ 2) ≤ C ^ 2 * volume.real (region d) := by
  have hm : MeasurableSet (region d) := measurableSet_closedBall
  have hv : volume (region d) < ∞ := measure_closedBall_lt_top
  rw [mul_comm (C ^ 2),← smul_eq_mul,← integral_indicator_const _ hm]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg (f x))
    ((integrable_indicator_iff hm).mpr (integrableOn_const (C := C ^ 2) hv.ne)) ?_
  filter_upwards with x
  by_cases hx : x ∈ region d
  · rw [indicator_of_mem hx]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ha x) 2
  have he : 5 < ‖x‖ := lt_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h))
  simp [indicator_of_notMem hx,hs x (by linarith)]

omit G Q in
lemma coarse_test :
    let f := (averaging d).smooth (scale 0) E.mid
    vanishes f 4 ∧ (∀ x, |f x| ≤ coefficient P 0) ∧
      (∫ x, f x ^ 2) ≤ coefficient P 0 ^ 2 * volume.real (region d) := by
  let f := (averaging d).smooth (scale 0) E.mid
  have hs : vanishes f 4 := by
    intro x hx
    have hu := (averaging d).smooth_mem (scale_pos 0) (f := E.mid) (x := x)
      (a := 0) (b := 0) fun z hz => by
      have he := norm_sub_le (x+z) z
      rw [add_sub_cancel_right] at he
      rw [E.mid_vanishes _ (by linarith [scale_unit 0]),Set.Icc_self,Set.mem_singleton_iff]
    exact hu.2.antisymm hu.1
  have ha (x : Space d) : |f x| ≤ coefficient P 0 :=
    (average_size (averaging d).toAverages (scale_pos 0) (mid_abs E) x).trans
      ((P.mono (by norm_num) (by norm_num [reach,width,scale] : 12 ≤ reach 0)).trans
        (le_mul_of_one_le_left (P.pos (reach_pos _)).le (one_le_pow₀ (by norm_num))))
  exact ⟨hs,ha,compact_square hs ha⟩

lemma coarse_bill :
    delta μ ν ((averaging d).smooth (scale 1) ((averaging d).smooth (scale 0) E.mid)) ≤
      K * surcharge p * (ratio P.cost p 0 * √(volume.real (region d))) := by
  obtain ⟨hs,_,he⟩ := coarse_test E
  exact (le_abs_self _).trans (bill Q G (i := 0) (j := 0) le_rfl measureReal_nonneg hs he)

end TruthMines.CriticalFourierDisk
