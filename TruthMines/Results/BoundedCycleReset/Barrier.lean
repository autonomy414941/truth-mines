module

public import TruthMines.Results.BoundedCycleReset.Kernel

/-!
# A second weight vector for rarely visited cycles

Starting at zero, add one unit to a rare coordinate whose outgoing
mass minus incoming mass is less than one. The stationary measure
gives a coordinatewise upper bound throughout. At termination the
difference on each rare coordinate lies between one and two.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.BoundedCycleReset

variable {ι : Type*} [Fintype ι] {P : ι → ι → ℚ} {p w : ι → ℚ} {A B : ℕ}

structure Barrier (P : ι → ι → ℚ) (p w : ι → ℚ) (A B : ℕ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  bound : ∀ i, w i ≤ (2:ℚ) * A * B * p i
  vanish : ∀ i, 1 ≤ (A:ℚ) * p i → w i = 0
  upper : ∀ i, w i - walk P w i ≤ 2

namespace Barrier

variable (H : Chain P p B) (ha : ∃ i, 1 ≤ (A:ℚ) * p i)
include H ha

lemma slack (W : Barrier P p w A B) (j : ι) :
    walk P w j + 2 ≤ (2:ℚ) * A * B * p j := by
  obtain ⟨i,hi⟩ := ha
  let f := fun k => (2:ℚ) * A * B * p k - w k
  have hf : ∀ k, 0 ≤ f k := fun k => sub_nonneg.mpr (W.bound k)
  have he : walk P f j = (2:ℚ)*A*B*p j - walk P w j := by
    have h := congrFun H.fixed j
    simp only [walk,f,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
    rw [show ∑ k, p k * P k j = p j from h]
  have hi' : (2:ℚ) * B ≤ mass f := by
    have h : (2:ℚ) * B ≤ f i := by
      unfold f
      rw [W.vanish i hi,sub_zero]
      linarith only [mul_le_mul_of_nonneg_left hi (show (0:ℚ) ≤ B by positivity)]
    exact h.trans (single_le_sum (f := f) (fun k _ => hf k) (mem_univ i))
  have hl := hi'.trans (H.lower hf j)
  rw [he,mul_comm (2:ℚ) (B:ℚ)] at hl
  have hb : (0:ℚ) < B := by exact_mod_cast H.pos
  linarith only [le_of_mul_le_mul_left hl hb]

omit ha in
private lemma step (W : Barrier P p w A B) {j}
    (hj : (A:ℚ) * p j < 1) (hd : w j - walk P w j < 1)
    (hs : walk P w j + 2 ≤ (2:ℚ) * A * B * p j) :
    ∃ v, Barrier P p v A B ∧ mass v = mass w + 1 := by
  classical
  let v := fun i => w i + if i = j then 1 else 0
  have hle (i) : w i ≤ v i := le_add_of_nonneg_right (by split <;> norm_num)
  have hm (i) : walk P w i ≤ walk P v i :=
    sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hle k) (H.nonneg k i))
  refine ⟨v,⟨fun i => (W.nonneg i).trans (hle i),?_,?_,?_⟩,?_⟩
  · intro i
    by_cases e : i = j
    · subst i
      simp only [v,ite_true]
      linarith
    simpa [v,e] using W.bound i
  · intro i hi
    have e : i ≠ j := by rintro rfl; exact hj.not_ge hi
    simp [v,e,W.vanish i hi]
  · intro i
    by_cases e : i = j
    · subst i
      simp only [v,ite_true]
      linarith only [hd,hm j]
    simp only [v,ite_eq_right e,add_zero]
    exact (sub_le_sub_left (hm i) _).trans (W.upper i)
  simp [mass,v,sum_add_distrib]

theorem exists_complete :
    ∃ w, Barrier P p w A B ∧ ∀ j, (A:ℚ) * p j < 1 → 1 ≤ w j - walk P w j := by
  by_contra! h
  have grow (k : ℕ) : ∃ w, Barrier P p w A B ∧ mass w = k := by
    induction k with
    | zero =>
      refine ⟨fun _ => 0,⟨fun _ => le_rfl,fun i => ?_,fun _ _ => rfl,?_⟩,by simp [mass]⟩
      · have := H.prob i
        positivity
      simp [walk]
    | succ k ih =>
      obtain ⟨w,W,hw⟩ := ih
      obtain ⟨j,hj,hd⟩ := h w W
      obtain ⟨v,V,hv⟩ := step H W hj hd (slack H ha W j)
      exact ⟨v,V,by rw [hv,hw,Nat.cast_succ]⟩
  obtain ⟨w,W,hw⟩ := grow (2*A*B+1)
  have hl : mass w ≤ (2:ℚ) * A * B * mass p := by
    rw [mass,mass,mul_sum]
    exact sum_le_sum fun i _ => W.bound i
  rw [H.unit,hw] at hl
  push_cast at hl
  linarith


omit ha in
/-- If every frequent coordinate is small, a large coordinate forces
contraction in mean of the second weighted sum. -/
theorem contract (W : Barrier P p w A B)
    (hc : ∀ i, (A:ℚ) * p i < 1 → 1 ≤ w i - walk P w i)
    {E : ℕ} (he : 0 < E) (hw : ∀ i, w i ≤ (E:ℚ))
    {d : ι → ℚ} (hd : ∀ i, 0 ≤ d i)
    {K : ℚ} (hk : 0 ≤ K) (hsmall : ∀ i, 1 ≤ (A:ℚ) * p i → d i ≤ K)
    (hbig : ∃ j, 4 * (Fintype.card ι:ℚ) * K < d j) :
    (1 + 1 / (2 * (E:ℚ))) * test w (mean P d) ≤ test w d := by
  let v := fun i => (w i - walk P w i) * (d i - K) + 2*K
  have v1 (i) (hi : (A:ℚ) * p i < 1) : d i ≤ v i := by
    unfold v
    linarith only [mul_le_mul_of_nonneg_right (hc i hi) (hd i),
      mul_le_mul_of_nonneg_right (W.upper i) hk]
  have v0 (i) : 0 ≤ v i := by
    rcases lt_or_ge ((A:ℚ)*p i) 1 with hi|hi
    · exact (hd i).trans (v1 i hi)
    have h : 0 ≤ walk P w i :=
      sum_nonneg (fun j _ => mul_nonneg (W.nonneg j) (H.nonneg _ _))
    unfold v
    rw [W.vanish i hi]
    linarith only [hk,mul_le_mul_of_nonneg_left (hsmall i hi) h]
  have v2 : test w d ≤ (E:ℚ) * mass v := by
    rw [mass,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rcases lt_or_ge ((A:ℚ)*p i) 1 with hi|hi
    · exact mul_le_mul (hw i) (v1 i hi) (hd i) (by positivity)
    rw [W.vanish i hi,zero_mul]
    exact mul_nonneg (by positivity) (v0 i)
  have vs : mass v = test w d - test w (mean P d) + (Fintype.card ι:ℚ) * (2*K) := by
    rw [test_mean]
    have h := H.preserve w
    unfold mass at *
    simp only [v,test,sub_mul,mul_sub,sum_add_distrib,sum_sub_distrib,
      sum_const,card_univ,nsmul_eq_mul,← sum_mul,h]
    ring
  obtain ⟨j,hj⟩ := hbig
  have hcard : (1:ℚ) ≤ Fintype.card ι := by
    let : Nonempty ι := ⟨j⟩
    exact_mod_cast Fintype.card_pos
  have hj' : (A:ℚ) * p j < 1 := by
    by_contra! h
    linarith only [hsmall j h,hj,mul_le_mul_of_nonneg_right hcard hk,hk]
  have hlarge : 4 * (Fintype.card ι:ℚ) * K ≤ mass v :=
    (hj.le.trans (v1 j hj')).trans (single_le_sum (f := v) (fun i _ => v0 i) (mem_univ j))
  have hl : mass v ≤ 2 * (test w d - test w (mean P d)) := by linarith only [vs,hlarge]
  have hm := v2.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [add_mul,one_mul,one_div,inv_mul_eq_div,← le_sub_iff_add_le',
    div_le_iff₀ (by positivity)]
  have hu : test w (mean P d) ≤ test w d := by
    linarith only [hl,show 0 ≤ mass v from sum_nonneg (fun i _ => v0 i)]
  linarith only [hm,hu]

end Barrier
end TruthMines.Results.BoundedCycleReset
