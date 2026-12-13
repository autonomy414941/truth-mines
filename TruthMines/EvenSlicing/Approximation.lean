module

public import TruthMines.EvenSlicing.Synthesis

/-!
# A single recovered test between the two Kantorovich potentials
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

open Finset

def residual (m N : ℕ) := (4 * scale (N+1))^(m+1)

lemma residual_nonneg (m N : ℕ) : 0 ≤ residual m N :=
  pow_nonneg (mul_nonneg (by norm_num) (scale_pos _).le) _

lemma residual_limit (m : ℕ) : Tendsto (residual m) atTop (𝓝 0) := by
  have e := scale_limit.comp (tendsto_add_atTop_nat 1)
  unfold residual
  simpa only [mul_zero, Function.comp_def, zero_pow (Nat.succ_ne_zero m)] using
    ((e.const_mul 4).pow (m+1))

open TruthMines.Core.OrthogonalHaar

open TruthMines.Core.TransportDual

namespace Averages

open Slice

variable {d m : ℕ} {P : Gauge} (A : Averages d) (E : Envelope d m P)

def piece (N i : ℕ) : Test d := E.mid * A.weight E N i

def errorTerm (P : Gauge) (N : ℕ) := P.cost (4 * scale (N+1))

lemma error_nn (P : Gauge) (N : ℕ) : 0 ≤ errorTerm P N :=
  P.nonneg (mul_nonneg (by norm_num) (scale_pos _).le)

lemma error_limit (P : Gauge) : Tendsto (errorTerm P) atTop (𝓝 0) := by
  have e := scale_limit.comp (tendsto_add_atTop_nat 1)
  simpa only [errorTerm,mul_zero, P.zero, Function.comp_def] using!
    (P.continuous.tendsto _).comp (e.const_mul 4)

private lemma mid_sandwich {N i : ℕ} (hi : i ≤ N) (b : Disk d) {x : Space d}
    (hx : dist x b.val ≤ scale (i+1)) (hw : A.weight E N i x ≠ 0) :
    E.u b - errorTerm P N ≤ E.mid x ∧ E.mid x ≤ E.v b + errorTerm P N := by
  have e : E.u b - P.cost (4*scale (i+1)) + E.gap x / 2 ≤ E.mid x ∧
      E.mid x ≤ E.v b + P.cost (4*scale (i+1)) - E.gap x / 2 := E.sandwich b hx
  rcases hi.eq_or_lt with rfl|h
  · unfold errorTerm
    constructor <;> linarith [E.gap_nn x, e.1,e.2]
  have hl := A.large_gap E h hw
  have he := P.double (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (scale_pos (i+1)).le)
  rw [show 2*(4*scale (i+1)) = 8*scale (i+1) by ring] at he
  constructor <;> linarith [e.1,e.2,error_nn P N]

private lemma weighted_sandwich {N i : ℕ} (hi : i ≤ N) (b : Disk d) :
    (E.u b - errorTerm P N) * A.smooth (scale (i+1)) (A.weight E N i) b.val ≤
      A.smooth (scale (i+1)) (A.piece E N i) b.val ∧
    A.smooth (scale (i+1)) (A.piece E N i) b.val ≤
      (E.v b + errorTerm P N) * A.smooth (scale (i+1)) (A.weight E N i) b.val := by
  have e (z : Space d) (hz : ‖z‖ ≤ scale (i+1)) :
      ((E.u b - errorTerm P N) • A.weight E N i) (b.val+z) ≤ A.piece E N i (b.val+z) ∧
      A.piece E N i (b.val+z) ≤ ((E.v b + errorTerm P N) • A.weight E N i) (b.val+z) := by
    simp only [piece, ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
    by_cases hw : A.weight E N i (b.val+z) = 0
    · simp [hw]
    have h := A.mid_sandwich E hi b (by rw [dist_comm,add_dist]; exact hz) hw
    have h0 := (A.weight_bounds E hi (b.val+z)).1
    exact ⟨mul_le_mul_of_nonneg_right h.1 h0,mul_le_mul_of_nonneg_right h.2 h0⟩
  have a := A.smooth_mono (scale_pos (i+1)) (x := b.val)
    (f := (E.u b - errorTerm P N) • A.weight E N i) (k := A.piece E N i)
    fun z hz => (e z hz).1
  have c := A.smooth_mono (scale_pos (i+1)) (x := b.val) (f := A.piece E N i)
    (k := (E.v b + errorTerm P N) • A.weight E N i) fun z hz => (e z hz).2
  simpa only [map_smul, ContinuousMap.smul_apply, smul_eq_mul] using And.intro a c

def interpolant (N : ℕ) :=
  ∑ i ∈ range (N+1), A.smooth (scale (i+1)) (A.piece E N i)

theorem sandwich (N : ℕ) (b : Disk d) :
    E.u b - errorTerm P N ≤ A.interpolant E N b.val ∧
    A.interpolant E N b.val ≤ E.v b + errorTerm P N := by
  have hs : ∑ i ∈ range (N+1), A.smooth (scale (i+1)) (A.weight E N i) b.val = 1 := by
    rw [← ContinuousMap.sum_apply, A.partition]
    rfl
  simp only [interpolant, ContinuousMap.sum_apply]
  have he := fun i (hi : i ∈ range (N+1)) =>
    A.weighted_sandwich E (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) b
  have a := Finset.sum_le_sum fun i hi => (he i hi).1
  have c := Finset.sum_le_sum fun i hi => (he i hi).2
  rw [← Finset.mul_sum,hs,mul_one] at a c
  exact ⟨a,c⟩

end Averages

namespace Slice

variable {d j : ℕ} [NeZero d] (A : Slice d j) (E : Envelope d (2*j))

theorem fiber_sandwich (N : ℕ) (b : Disk d) :
    E.u b - residual (2*j) N ≤ fiber A.V (A.synthesis E N) b.val ∧
    fiber A.V (A.synthesis E N) b.val ≤ E.v b + residual (2*j) N := by
  rw [synthesis, fiber_sum _ _ _ (fun i _ => A.inverse_piece_vanishes E N i)]
  simp only [← A.smooth_eq (scale_pos _) (A.piece_vanishes E _ _)]
  simpa only [Averages.interpolant,ContinuousMap.sum_apply] using! A.averages.sandwich E N b

end Slice

end TruthMines.EvenSlicing
