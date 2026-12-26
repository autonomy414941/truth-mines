module

public import TruthMines.Results.TwistDivisors.Boundary.Height
public import TruthMines.Results.TwistDivisors.Boundary.Prime

/-! # The two reflected regular kernel evaluations -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Boundary

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch Cross LocalTheory Polar

variable [DecidableEq Twist] {h C : ℝ} {L : ℕ} (K : Kernel C)

def probe (h : ℝ) (i : Twist) (z : ℂ) (x : Index) :=
  K.H i x.1 (1+z-point h x) - K.H i (dual x.1) (1+z+point h x)

omit [DecidableEq Twist] in
lemma shifts (hh : 0 < h) (ht : h ≤ 1/6) {z : ℂ} (hz : lo ≤ z.re) (x : Index) :
    7/12 ≤ (1+z-point h x).re ∧ 7/12 ≤ (1+z+point h x).re := by
  unfold lo at hz
  simp only [sub_re, add_re, one_re, point, pt_re]
  constructor <;> linarith

lemma kernel_at (i j : Twist) {z : ℂ} (hz : 7/12 ≤ z.re) :
    DifferentiableAt ℂ (K.H i j) z :=
  (K.holo i j).differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds
    (show z ∈ {w : ℂ | 1/2 < w.re} from show 1/2 < z.re by linarith))

variable (b : Base L) (hh : 0 < h) (ht : h ≤ 1/6) (hc : 0 ≤ C)
include hh ht

lemma probe_diff (i : Twist) {z : ℂ} (hz : lo ≤ z.re) (x : Index) :
    DifferentiableAt ℂ (fun w => probe K h i w x) z := by
  obtain ⟨h₁,h₂⟩ := shifts hh ht hz x
  exact ((kernel_at K i x.1 h₁).comp z
    ((differentiableAt_id.const_add _).sub_const _)).sub
      ((kernel_at K i (dual x.1) h₂).comp z ((differentiableAt_id.const_add _).add_const _))

lemma probe_cont (i : Twist) {z : ℂ} (hz : lo ≤ z.re) : Continuous (probe K h i z) := by
  rw [continuous_prod_of_discrete_left]
  intro j
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨h₁,h₂⟩ := shifts hh ht hz (j,t)
  have hp : ContinuousAt (fun v : ℝ => point h (j,v)) t := (pt_cont h).continuousAt
  exact ((kernel_at K i j h₁).continuousAt.comp (f := fun v : ℝ => 1+z-point h (j,v)) (continuousAt_const.sub hp)).sub
    ((kernel_at K i (dual j) h₂).continuousAt.comp (f := fun v : ℝ => 1+z+point h (j,v)) (continuousAt_const.add hp))

lemma probe_symm (i : Twist) {z : ℂ} (hz : lo ≤ z.re) (x : Index) :
    probe K h (dual i) (conj z) (flip x) = conj (probe K h i z x) := by
  obtain ⟨h₁,h₂⟩ := shifts hh ht hz x
  have h₃ := K.conjugate i x.1 (1+z-point h x) (by linarith)
  have h₄ := K.conjugate i (dual x.1) (1+z+point h x) (by linarith)
  simp only [map_add,map_sub,map_one] at h₃ h₄
  rw [probe, probe, point_flip, map_sub]
  exact congrArg₂ (· - ·) h₃ h₄

include b hc

lemma probe_test (i : Twist) {z : ℂ} (hz : lo ≤ z.re) :
    Test L (probe K h i z) (6 * C * ℓ L i z.im) := by
  refine ⟨probe_cont K hh ht i hz, fun x => ?_⟩
  obtain ⟨h₁,h₂⟩ := shifts hh ht hz x
  have m₁ := (K.bound i x.1 _ h₁).trans (mul_le_mul_of_nonneg_left
    (height_le b i x.1 z.im x.2 (u := 1+z-point h x) (by
      simp only [sub_im, add_im, one_im, zero_add, point, pt_im]
      exact abs_sub _ _)) hc)
  have m₂ := (K.bound i (dual x.1) _ h₂).trans (mul_le_mul_of_nonneg_left
    (height_le b i (dual x.1) z.im x.2 (u := 1+z+point h x) (by
      simp only [add_im, one_im, zero_add, point, pt_im]
      exact abs_add_le _ _)) hc)
  refine (norm_sub_le _ _).trans ((add_le_add m₁ m₂).trans_eq ?_)
  rw [show ℓ L (dual x.1) x.2 = heightWeight L x from rfl, heightWeight]
  ring

lemma regular_diff (V : Profile) (i : Twist) {z : ℂ} (hz : lo < z.re) :
    DifferentiableAt ℂ (fun w => pair L V (probe K h i w)) z := by
  let U := {w : ℂ | lo < w.re} ∩ Metric.closedBall z 1
  have hn : U ∈ 𝓝 z := inter_mem ((isOpen_lt continuous_const continuous_re).mem_nhds hz)
    (Metric.closedBall_mem_nhds _ zero_lt_one)
  refine pair_diff (F := probe K h i) b hn (B := 6 * C * (2 * ℓ L i z.im)) ?_
    (fun x _ hw => probe_diff K hh ht i (le_of_lt hw.1) x) V
  intro w hw
  obtain ⟨h₁,h₂⟩ := probe_test K b hh ht hc i (le_of_lt hw.1)
  refine ⟨h₁, fun x => (h₂ x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (log_close b i hw.2) (by positivity)) (zero_le_one.trans (b.one' x))

lemma regular_conj (V : Profile) (i : Twist) {z : ℂ} (hz : lo ≤ z.re) :
    pair L V (probe K h (dual i) (conj z)) = conj (pair L V (probe K h i z)) :=
  (probe_test K b hh ht hc i hz).conjugate b
    (probe_test K b hh ht hc (dual i) (by rwa [conj_re] : lo ≤ (conj z).re))
      (probe_symm K hh ht i hz) V

end TruthMines.Results.TwistDivisors.Boundary
