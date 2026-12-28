module

public import TruthMines.Results.FiveBody.WorkSelection
public import TruthMines.Results.FiveBody.TripleStop

/-!
# Fixed constants for all stopping scales

The grouping length is v⁻² and the minimum triple diameter is 2A/v².
The short interval has length v⁻²/(C v), with C independent of v.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config ι} {T A v d B : ℝ}

variable [DecidableEq ι] {C : ℝ}

structure Parameters (hm : ∀ i, 0 < m i) (A B C : ℝ) : Prop where
  large : ∀ i j, LargeTriple hm A i j
  size : 50 ≤ A
  energy : 1 ≤ B
  mass : ∀ i j, m i*m j ≤ B
  speed : 0 < C
  bound : ∀ i, 2 * allowance ι B ≤ m i * C^2

theorem parameters_exist (hm : ∀ i, 0 < m i) : ∃ A B C, Parameters hm A B C := by
  obtain ⟨A,hA,hA'⟩ := ((eventually_large_triple hm).and (eventually_ge_atTop 50)).exists
  have hb : ∀ᶠ B : ℝ in atTop, ∀ i j, m i*m j ≤ B := eventually_all.mpr fun i =>
    eventually_all.mpr fun j => eventually_ge_atTop _
  obtain ⟨B,hB,hB'⟩ := (hb.and (eventually_ge_atTop 1)).exists
  have hc : ∀ᶠ C : ℝ in atTop, ∀ i, 2*allowance ι B / m i ≤ C :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨C,hC,hC'⟩ := (hc.and (eventually_ge_atTop 1)).exists
  refine ⟨A,B,C,hA,hA',hB',hB,by linarith,fun i => ?_⟩
  rw [← div_le_iff₀' (hm i)]
  exact (hC i).trans (by nlinarith)

def duration (C v : ℝ) := (1/v^2)/(C*v)
def enlarged (A v : ℝ) := 2*A/v^2 + 6*(1/v^2)

namespace Parameters
variable (h : Parameters hm A B C)
include h

lemma speed_cap (hv : 0 < v) : SpeedCap m (B*v^2) (C*v) := by
  refine ⟨(mul_pos h.speed hv).le,fun i => ?_⟩
  have he := mul_le_mul_of_nonneg_right (h.bound i) (sq_nonneg v)
  unfold allowance at he ⊢
  linarith only [he]

lemma duration_pos (hv : 0 < v) : 0 < duration C v := by
  have hc := h.speed
  unfold duration
  positivity

lemma times_speed (hv : 0 < v) : duration C v * (C*v) = 1/v^2 :=
  div_mul_cancel₀ _ (mul_pos h.speed hv).ne'

lemma guard (hv : 0 < v) {x y : Config ι} (hs : Safe hm A v x y)
    (hf : Function.Injective x) (he : totalEnergy m x y ≤ B*v^2) :
    Guard hm (1/v^2) (B*v^2) x y := by
  apply hs.guard (by positivity) _ (le_mul_of_one_le_left (sq_nonneg _) h.energy) _ he hf
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [h.size]) (sq_nonneg _)
  · intro i j
    rw [show B*v^2*(1/v^2) = B by field_simp]
    exact h.mass i j

end Parameters

def Prepared (hm : ∀ i, 0 < m i) (A B v : ℝ) (x y : Config ι) : Prop :=
  totalEnergy m x y ≤ B*v^2 ∧
  (∀ i j, i ≠ j → -(v^2/2) ≤ binding hm x y i j) ∧
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → enlarged A v < diameter x i j k

omit [DecidableEq ι] in
lemma Prepared.start {x y : Config ι} (h : Prepared hm A B v x y) (hv : 0 < v) :
    ∀ p, 0 < gap hm A v x y p := by
  intro p
  cases p with
  | inl p =>
    change 0 < binding hm x y p.val.1 p.val.2 + v^2
    linarith only [h.2.1 _ _ p.property,sq_pos_of_pos hv]
  | inr p =>
    apply sub_pos.mpr
    exact (le_add_of_nonneg_right (by positivity)).trans_lt (h.2.2 _ _ _ p.2.1 p.2.2.1 p.2.2.2)

omit [DecidableEq ι] in
lemma eventually_prepared (hm : ∀ i, 0 < m i) (hB : 1 ≤ B)
    {x : Config ι} (hx : Function.Injective x) (y : Config ι) (A : ℝ) :
    ∀ᶠ v : ℝ in atTop, Prepared hm A B v x y := by
  refine Eventually.and ?_ (Eventually.and ?_ ?_)
  · filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (totalEnergy m x y)]
      with v hv he
    exact he.trans ((show v ≤ v^2 by nlinarith).trans (le_mul_of_one_le_left (sq_nonneg _) hB))
  · refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (-2*binding hm x y i j)]
      with v hv he
    intro _
    nlinarith
  · refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hd : 0 < diameter x i j k :=
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne (Ne.symm hij)))).trans_le
        ((le_max_left _ _).trans (le_max_left _ _))
    filter_upwards [eventually_ge_atTop (1:ℝ),
      eventually_gt_atTop ((2*A+6)/diameter x i j k)] with v hv he
    intro _ _ _
    have hv' : 0 < v := by linarith
    rw [enlarged,← mul_div_assoc,← add_div,div_lt_iff₀ (by positivity),mul_one]
    exact (div_lt_iff₀' hd).mp (he.trans_le (by nlinarith))

end TruthMines.FiveBody
