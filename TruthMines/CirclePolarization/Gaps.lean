module

public import TruthMines.CirclePolarization.Quadrature
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Inverting the cotangent sum on each gap

Instead of taking limits of the singular summands we multiply the level
equation by the sine vanishing at a given endpoint. It extends there with
value minus the mass of the pole.
-/

@[expose] public section

open Filter Set Real Finset Topology

noncomputable section

namespace TruthMines.CirclePolarization

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private lemma cot_sum_deriv (w a : ι → ℝ) (s : Finset ι) {x : ℝ}
    (hx : ∀ i ∈ s, sin (x - a i) ≠ 0) :
    HasDerivAt (fun y => ∑ i ∈ s, w i * cot (y - a i)) (∑ i ∈ s, -(w i / sin (x - a i) ^ 2)) x := by
  refine HasDerivAt.fun_sum fun i hi => ?_
  have h := (hasDerivAt_id' x).sub_const (a i)
  have hc := (h.cos.div h.sin (hx i hi)).const_mul (w i)
  simp only [Pi.div_apply, ← cot_eq_cos_div_sin, mul_one] at hc
  convert hc using 1
  field_simp [hx i hi]
  linear_combination w i * sin_sq_add_cos_sq (x - a i)

theorem phase_deriv (w : ι → ℝ) {a : ι → ℝ} {x : ℝ} (hx : Regular a x) :
    HasDerivAt (phase w a) (slope w a x) x := by
  have H := (cot_sum_deriv w a univ (fun i _ => hx i)).neg
  rw [sum_neg_distrib, neg_neg] at H
  exact H

variable {n : ℕ} [NeZero n] {a w : Fin n → ℝ}

/-- The indicated labels give the cyclic order, with an arbitrary choice of origin. -/
structure Cyclic (a : Fin n → ℝ) : Prop where
  strict : StrictMono a
  span : ∀ i, a i < a 0 + π

def node (a : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.lastCases (motive := fun _ => ℝ) (a 0 + π) a

@[simp] lemma node_cast (a : Fin n → ℝ) (i : Fin n) : node a i.castSucc = a i :=
  Fin.lastCases_castSucc i

@[simp] lemma node_last (a : Fin n → ℝ) : node a (Fin.last n) = a 0 + π :=
  Fin.lastCases_last

@[simp] lemma node_zero (a : Fin n → ℝ) : node a 0 = a 0 := by
  simpa using node_cast a 0

def gap (a : Fin n → ℝ) (i : Fin n) : Set ℝ := Ioo (node a i.castSucc) (node a i.succ)

theorem Cyclic.node_strict (ha : Cyclic a) : StrictMono (node a) := by
  intro i j
  induction i using Fin.lastCases with
  | last => exact fun h => ((Fin.le_last j).not_gt h).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact fun _ => by simpa using ha.span i
    | cast j => exact fun h => by simpa using ha.strict (Fin.castSucc_lt_castSucc_iff.mp h)

theorem Cyclic.gap_lt (ha : Cyclic a) (i : Fin n) : node a i.castSucc < node a i.succ :=
  ha.node_strict Fin.castSucc_lt_succ

theorem Cyclic.lower (ha : Cyclic a) (i : Fin n) : a 0 ≤ a i :=
  ha.strict.monotone (Fin.zero_le i)

lemma sin_sub_ne {x y u : ℝ} (hx : x ∈ Ico u (u + π)) (hy : y ∈ Ico u (u + π))
    (hne : x ≠ y) : sin (x - y) ≠ 0 := by
  rcases hne.lt_or_gt with h|h
  · exact (sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr h) (by linarith [hx.1, hy.2])).ne
  · exact (sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (by linarith [hy.1, hx.2])).ne'

theorem Cyclic.separated (ha : Cyclic a) : Separated a := fun i j h =>
  sin_sub_ne ⟨ha.lower i, ha.span i⟩ ⟨ha.lower j, ha.span j⟩ (ha.strict.injective.ne h)

theorem Cyclic.bounds (ha : Cyclic a) {i : Fin n} {x : ℝ} (hx : x ∈ gap a i) :
    x ∈ Ico (a 0) (a 0 + π) := by
  have hu := ha.node_strict.monotone (Fin.le_last i.succ)
  rw [node_last] at hu
  exact ⟨(ha.lower i).trans (node_cast a i ▸ hx.1.le), hx.2.trans_le hu⟩

theorem Cyclic.regular (ha : Cyclic a) {i : Fin n} {x : ℝ} (hx : x ∈ gap a i) :
    Regular a x := by
  intro j
  apply sin_sub_ne (ha.bounds hx) ⟨ha.lower j, ha.span j⟩
  rw [← node_cast a j]
  rcases le_or_gt j i with h|h
  · exact (lt_of_le_of_lt (ha.node_strict.monotone (Fin.castSucc_le_castSucc_iff.mpr h)) hx.1).ne'
  · exact (hx.2.trans_le (ha.node_strict.monotone (Fin.succ_le_castSucc_iff.mpr h))).ne

theorem Cyclic.gap_continuous (ha : Cyclic a) (w : Fin n → ℝ) (i : Fin n) :
    ContinuousOn (phase w a) (gap a i) :=
  fun _ hx => (phase_deriv w (ha.regular hx)).continuousAt.continuousWithinAt

theorem Cyclic.gap_strict (ha : Cyclic a) (hw : ∀ i, 0 < w i) (i : Fin n) :
    StrictMonoOn (phase w a) (gap a i) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (ha.gap_continuous w i)
  intro x hx
  have hr := ha.regular (interior_subset hx)
  rw [(phase_deriv w hr).deriv]
  exact slope_pos hw hr

private lemma Cyclic.pole (ha : Cyclic a) (j : Fin (n + 1)) :
    ∃ k, (∀ y, cot (y - a k) = cot (y - node a j)) ∧
      ∀ i ∈ univ.erase k, sin (node a j - a i) ≠ 0 := by
  induction j using Fin.lastCases with
  | last =>
    refine ⟨0, ?_, ?_⟩
    · intro y
      rw [node_last, ← sub_sub, cot_eq_cos_div_sin, cot_eq_cos_div_sin, sin_sub_pi, cos_sub_pi,
        neg_div_neg_eq]
    · intro i hi
      rw [node_last, add_sub_right_comm, sin_add_pi, neg_ne_zero]
      exact ha.separated 0 i (mem_erase.mp hi).1.symm
  | cast j =>
    rw [node_cast]
    exact ⟨j, fun _ => rfl, fun i hi => ha.separated j i (mem_erase.mp hi).1.symm⟩

private lemma Cyclic.endpoint (ha : Cyclic a) (hw : ∀ i, 0 < w i) (t : ℝ) (j : Fin (n + 1)) :
    ∀ᶠ y in 𝓝 (node a j), sin (y - node a j) ≠ 0 →
      (phase w a y - t) * sin (y - node a j) < 0 := by
  obtain ⟨k, hk, hs⟩ := ha.pole j
  let R (y : ℝ) := ∑ i ∈ univ.erase k, w i * cot (y - a i)
  have hc : ContinuousAt R (node a j) := (cot_sum_deriv w a _ hs).continuousAt
  let f (y : ℝ) := -(w k * cos (y - node a j)) - (R y + t) * sin (y - node a j)
  have hf : ContinuousAt f (node a j) := by unfold f; fun_prop
  have hn : f (node a j) < 0 := by simp [f, hw k]
  filter_upwards [hf.eventually_lt continuousAt_const hn] with y hy hsy
  unfold phase
  rw [← add_sum_erase _ _ (mem_univ k), hk, cot_eq_cos_div_sin]
  convert hy using 1
  unfold f R
  field_simp
  ring

theorem Cyclic.surj (ha : Cyclic a) (hw : ∀ i, 0 < w i) (i : Fin n) (t : ℝ) :
    ∃ x ∈ gap a i, phase w a x = t := by
  have hl : gap a i ∈ 𝓝[>] (node a i.castSucc) := Ioo_mem_nhdsGT (ha.gap_lt i)
  have hr : gap a i ∈ 𝓝[<] (node a i.succ) := Ioo_mem_nhdsLT (ha.gap_lt i)
  refine isPreconnected_Ioo.intermediate_value₂_eventually₂
    (le_principal_iff.mpr hl) (le_principal_iff.mpr hr) (ha.gap_continuous w i)
    (continuousOn_const (c := t)) ?_ ?_
  · filter_upwards [hl, eventually_nhdsWithin_of_eventually_nhds (ha.endpoint hw t i.castSucc),
      Ioo_mem_nhdsGT (lt_add_of_pos_right (node a i.castSucc) pi_pos)] with x hx he hb
    have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hx.1) (by linarith [hb.2])
    exact (sub_neg.mp ((mul_neg_iff.mp (he hs.ne')).resolve_left
      (fun h => h.2.not_ge hs.le)).1).le
  · filter_upwards [hr, eventually_nhdsWithin_of_eventually_nhds (ha.endpoint hw t i.succ),
      Ioo_mem_nhdsLT (sub_lt_self (node a i.succ) pi_pos)] with x hx he hb
    have hs := sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hx.2) (by linarith [hb.1])
    exact (sub_pos.mp ((mul_neg_iff.mp (he hs.ne)).resolve_right
      (fun h => h.2.not_ge hs.le)).1).le

/-- The gapwise inverse, used only under the positivity and cyclic-order hypotheses. -/
def root (w a : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  Function.invFunOn (phase w a) (gap a i) t

theorem Cyclic.root_spec (ha : Cyclic a) (hw : ∀ i, 0 < w i) (i : Fin n) (t : ℝ) :
    root w a i t ∈ gap a i ∧ phase w a (root w a i t) = t :=
  Function.invFunOn_pos (ha.surj hw i t)

theorem Cyclic.root_phase (ha : Cyclic a) (hw : ∀ i, 0 < w i) {i : Fin n} {y : ℝ}
    (hy : y ∈ gap a i) : root w a i (phase w a y) = y :=
  (ha.gap_strict hw i).injOn (ha.root_spec hw i _).1 hy (ha.root_spec hw i _).2

theorem Cyclic.fiber (ha : Cyclic a) (hw : ∀ i, 0 < w i) (t : ℝ) :
    Fiber w a t (fun i => root w a i t) := by
  have hm (i : Fin n) := (ha.root_spec hw i t).1
  have hmono : StrictMono (fun i => root w a i t) := by
    intro i j hij
    exact (hm i).2.trans_le ((ha.node_strict.monotone
      (Fin.succ_le_castSucc_iff.mpr hij)).trans (hm j).1.le)
  exact ⟨fun i => ha.regular (hm i), fun i j h =>
    sin_sub_ne (ha.bounds (hm i)) (ha.bounds (hm j)) (hmono.injective.ne h),
    fun i => (ha.root_spec hw i t).2⟩

end TruthMines.CirclePolarization
