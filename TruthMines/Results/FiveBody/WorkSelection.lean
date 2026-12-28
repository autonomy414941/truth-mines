module

public import TruthMines.Results.FiveBody.BinaryStop
public import TruthMines.Results.FiveBody.Traversal

/-!
# Selection of one third body carrying a definite fraction of the work
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

lemma select_work {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {a b v c : ℝ} (hab : a ≤ b) (hv : 0 < v) (hc : 0 ≤ c)
    {f : ι → ℝ → ℝ} (hf : ∀ i, ContinuousOn (f i) (Icc a b))
    (hp : ∀ i t, 0 ≤ f i t)
    (h : v^6 ≤ c * ∫ t in a..b, ∑ i, w i * f i t) :
    ∃ i, 1 ≤ ENNReal.ofReal (c * ∑ j, w j) *
      ∫⁻ t in Icc a b, ENNReal.ofReal (f i t/v^6) := by
  rw [intervalIntegral.integral_finsetSum (f := fun i t => w i * f i t) (fun i _ =>
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hab]; exact continuousOn_const.mul (hf i)))] at h
  simp only [intervalIntegral.integral_const_mul] at h
  cases isEmpty_or_nonempty ι with
  | inl he =>
    simp only [Finset.univ_eq_empty,Finset.sum_empty,mul_zero] at h
    exact (h.not_gt (by positivity)).elim
  | inr he =>
    let F (i : ι) := ∫ t in a..b, f i t
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
    have hu : v^6 ≤ c * (∑ j, w j) * F i := by
      rw [mul_assoc,Finset.sum_mul]
      exact h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hi j hj) (hw j)) hc)
    have hw' : 0 ≤ ∑ j, w j := Finset.sum_nonneg fun j _ => hw j
    refine ⟨i,?_⟩
    rw [← ofReal_interval hab ((hf i).div_const _) (fun t _ => div_nonneg (hp i t) (by positivity)),
      intervalIntegral.integral_div,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one,
      ← mul_div_assoc]
    exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ (by positivity),one_mul]; exact hu)

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config ι} {T A v d B : ℝ}

variable [DecidableEq ι] {i j : ι}

def workFactor (hm : ∀ i, 0 < m i) (i j : ι) :=
  let p := massesAt hm i j
  (152 * p.total * p.hardRadius^2) * ∑ k : Others i j, m k

def workTerm (hm : ∀ i, 0 < m i) (i j k : ι) (v : ℝ) (x y : Config ι) :=
  let p := massesAt hm i j
  ‖y k - p.center (y i) (y j)‖ / ‖x k - p.center (x i) (x j)‖^4 / v^6

theorem Regular.binary_charge (h : Regular m q u (Icc 0 T)) (hT : 0 ≤ T) (hv : 0 < v)
    (hij : i ≠ j) (ha : LargeTriple hm A i j)
    (hs : ∀ t ∈ Icc 0 T, Safe hm A v (q t) (u t))
    (h₀ : -(v^2/2) ≤ binding hm (q 0) (u 0) i j)
    (he : binding hm (q T) (u T) i j = -(v^2)) :
    ∃ a ∈ Icc 0 T, (∀ t ∈ Icc a T, binding hm (q t) (u t) i j ≤ -(v^2/2)) ∧
      ∃ k, i ≠ k ∧ j ≠ k ∧ 1 ≤ ENNReal.ofReal (workFactor hm i j) *
        ∫⁻ t in Icc a T, ENNReal.ofReal (workTerm hm i j k v (q t) (u t)) := by
  obtain ⟨a,hat,hb,hw⟩ := h.binary_stop hT hv hij ha hs h₀ he
  let f (k : Others i j) (t : ℝ) :=
    ‖relativeToPair hm i j (u t) k‖ / ‖relativeToPair hm i j (q t) k‖^4
  have hc : ∀ k, ContinuousOn (f k) (Icc a T) := by
    intro k
    have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left hat.1
    have hu := h.mono hsub
    have hy (t) (ht : t ∈ Icc a T) : 0 < ‖relativeToPair hm i j (q t) k‖ :=
      (div_pos ha.1 (pow_pos hv 2)).trans_le
        ((hs t (hsub ht)).exterior hv hij ha.2.1 (hb t ht) k)
    unfold f
    apply ContinuousOn.div _ _ (fun t ht => pow_ne_zero 4 (hy t ht).ne')
    · exact ((hu.velocity_cont k).sub ((hu.velocity_cont i).add
        (((hu.velocity_cont j).sub (hu.velocity_cont i)).const_smul (massesAt hm i j).l))).norm
    · exact ((hu.position_cont k).sub ((hu.position_cont i).add
        (((hu.position_cont j).sub (hu.position_cont i)).const_smul (massesAt hm i j).l))).norm.pow 4
  have hp := (massesAt hm i j).total_pos
  obtain ⟨k,hk⟩ := select_work (w := fun k : Others i j => m k) (fun k => (hm k).le)
    hat.2 hv (c := 152 * (massesAt hm i j).total * (massesAt hm i j).hardRadius^2)
      (by positivity) hc (fun k t => by unfold f; positivity) hw
  exact ⟨a,hat,hb,k,k.2.1,k.2.2,hk⟩

end TruthMines.FiveBody
