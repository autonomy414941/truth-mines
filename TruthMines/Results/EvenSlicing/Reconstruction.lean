module

public import TruthMines.Results.EvenSlicing.Disintegration

/-!
# A positive, local reconstruction formula for every even codimension
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

open TruthMines.Core.Analysis.SlicedTransport

open TruthMines.Core.MeasureTheory.OrthogonalHaar
open scoped InnerProductSpace

variable {d : ℕ}

open Finset

structure Slice (d j : ℕ) where
  V : Submodule ℝ (Space d)
  hj : 0 < j
  hv : Module.finrank ℝ V = 2*j
  hd : 2*j < d

namespace Slice

variable [NeZero d] {j : ℕ} (A : Slice d j)

def factor (r : ℝ) :=
  unitVolume A.V * (j.factorial : ℝ) * step j r ^ j * moment A.V (2*j)

private def weight (r : ℝ) (k : Orth d) :=
  unitVolume A.V * (j.factorial : ℝ) * step j r ^ j * retained A.V k ^ j

lemma factor_pos {r : ℝ} (hr : 0 < r) : 0 < A.factor r := by
  have hj := A.hj
  have hm := moment_lower A.V (by omega : 0 < 2*j) A.hv A.hd
  have h : 0 < moment A.V (2*j) := lt_of_lt_of_le (by positivity) hm
  have := unitVolume_pos A.V
  unfold factor step
  positivity

private lemma weight_int (r : ℝ) : Integrable (A.weight r) (orthHaar d) :=
  compact_int (by unfold weight retained; fun_prop)

private lemma weight_total (r : ℝ) :
    (∫ k, A.weight r k ∂orthHaar d) = A.factor r := by
  simp only [factor, weight, moment, retained, pow_mul, integral_const_mul]

private def row (r : ℝ) (f : Test d) (x : Space d) (k : Orth d) :=
  ∑ i ∈ range (j+1), signBin j i * traceTerm A.V f x (i * step j r) k

private lemma row_int {r : ℝ} (hr : 0 ≤ r) {f : Test d} {B : ℝ} (hf : vanishes f B)
    (x : Space d) :
    fiber A.V (stencil d j r f) x = (∫ k, A.row r f x k ∂orthHaar d) ∧
    Integrable (A.row r f x) (orthHaar d) := by
  have term (i : ℕ) := pulse_formula A.V hf x (mul_nonneg (Nat.cast_nonneg i) (step_nn j r))
  have hi : ∀ i ∈ range (j+1),
      Integrable (fun k => signBin j i * traceTerm A.V f x (i * step j r) k) (orthHaar d) :=
    fun i _ => (term i).2.const_mul _
  refine ⟨?_,integrable_finsetSum _ hi⟩
  have bound : ∀ i ∈ range (j+1),
      vanishes (signBin j i • pulse d (i * step j r) f) (B+r) := by
    intro i hi y hy
    have e := ray_bound A.hj hi hr (1:Orth d)
    rw [ray_norm] at e
    rw [ContinuousMap.smul_apply, pulse_vanishes hf e _ hy, smul_zero]
  simp only [stencil, LinearMap.sum_apply, LinearMap.smul_apply, row]
  rw [fiber_sum A.V _ _ bound, integral_finsetSum _ hi]
  exact sum_congr rfl fun i _ => by rw [fiber_smul, (term i).1, integral_const_mul]

private lemma row_mean {r : ℝ} {f : Test d} {B : ℝ} (hB : 0 ≤ B)
    (hf : vanishes f B) (x : Space d) (k : Orth d) :
    ∃ c ∈ Icc 0 (r^2), A.row r f x k = A.weight r k * orbit (offset x f) c := by
  let L := (B+‖x‖)^2+r^2
  have hc : ∀ s, L < s → orbit (offset x f) s = 0 := by
    intro s hs
    have hray : B + ‖x‖ < √s := by
      exact (lt_sqrt (by positivity)).mpr (by unfold L at hs; nlinarith)
    unfold orbit
    apply integral_eq_zero_of_ae
    refine ae_of_all _ fun g => hf _ ?_
    have h := norm_sub_le (x+ray s g) x
    rw [add_sub_cancel_left, ray_norm] at h
    change B < ‖x+ray s g‖
    linarith
  have ht := retained_mem A.V k
  have e : j * (step j r * retained A.V k) ≤ r^2 := by
    rw [← mul_assoc, step_eq A.hj]
    exact mul_le_of_le_one_right (sq_nonneg r) ht.2
  obtain ⟨c, h, h'⟩ := radial_mean A.V A.hj A.hv (orbit_cont (offset x f).continuous)
    (mul_nonneg (step_nn j r) ht.1) (e.trans (by unfold L; nlinarith)) hc
  refine ⟨c, ⟨h.1,h.2.trans e⟩, ?_⟩
  unfold row traceTerm weight
  simp_rw [mul_assoc (↑_ : ℝ) (step j r) (retained A.V k)]
  rw [h', mul_pow]
  ring

private lemma orbit_mem {r : ℝ} (hr : 0 ≤ r) {f : Test d} {x : Space d} {a b : ℝ}
    (h : ∀ z : Space d, ‖z‖ ≤ r → f (x+z) ∈ Icc a b)
    {c : ℝ} (hc : c ∈ Icc 0 (r^2)) : orbit (offset x f) c ∈ Icc a b := by
  have h' (g : Orth d) := h (ray c g) (by rw [ray_norm]; exact sqrt_le_iff.mpr ⟨hr,hc.2⟩)
  have hi : Integrable (fun g : Orth d => f (x + ray c g)) (orthHaar d) :=
    compact_int (by fun_prop)
  have lo := integral_mono (integrable_const a) hi (fun g => (h' g).1)
  have up := integral_mono hi (integrable_const b) (fun g => (h' g).2)
  simp only [integral_const,probReal_univ,one_smul] at lo up
  exact ⟨lo,up⟩

theorem fiber_bounds {r : ℝ} (hr : 0 ≤ r) {f : Test d} {B : ℝ} (hB : 0 ≤ B)
    (hf : vanishes f B) {x : Space d} {a b : ℝ}
    (h : ∀ z : Space d, ‖z‖ ≤ r → f (x+z) ∈ Icc a b) :
    fiber A.V (stencil d j r f) x ∈ Icc (A.factor r * a) (A.factor r * b) := by
  have e (k : Orth d) : A.row r f x k ∈ Icc (A.weight r k * a) (A.weight r k * b) := by
    obtain ⟨c,hc,hc'⟩ := A.row_mean (r := r) hB hf x k
    have ht := orbit_mem hr h hc
    have h0 : 0 ≤ A.weight r k := by
      have := unitVolume_pos A.V
      have hh := (retained_mem A.V k).1
      have := step_nn j r
      unfold weight
      positivity
    rw [hc']
    exact ⟨mul_le_mul_of_nonneg_left ht.1 h0, mul_le_mul_of_nonneg_left ht.2 h0⟩
  obtain ⟨eq,hi⟩ := A.row_int hr hf x
  rw [eq, ← A.weight_total, ← integral_mul_const, ← integral_mul_const]
  exact ⟨integral_mono ((A.weight_int r).mul_const a) hi (fun k => (e k).1),
    integral_mono hi ((A.weight_int r).mul_const b) (fun k => (e k).2)⟩

end Slice

end TruthMines.EvenSlicing
