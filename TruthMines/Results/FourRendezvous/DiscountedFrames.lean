module

public import TruthMines.Results.FourRendezvous.TestVolume

/-!
# A frame good at two consecutive scales

A letter acts on a binary test by precomposition with a map. The tests
in the first dimension-many steps already span the orbit. Hence in a
maximum-score frame the discounted volume is at least one, since one
could replace all long columns by short independent ones.

As the bonus per test increases, each strict increase in the number of
tests spends a factor of the volume. This gives a common maximizer for
two successive bonuses well before the number of states.
-/

@[expose] public section

open Matrix Finset Module
namespace TruthMines.Results.FourRendezvous.Volume

variable {I α : Type*} [Fintype I] [DecidableEq I]

/-- The extra constant coordinate can be included as a fixed point of every map. -/
structure Orbit (I α : Type*) where
  step : α → I → I
  col : List α → I → ℝ
  bit : ∀ w i, col w i = 0 ∨ col w i = 1
  cons : ∀ a w, col (a :: w) = col w ∘ step a

namespace Orbit
variable (o : Orbit I α) {M : ℕ}

private noncomputable def space (k : ℕ) : Submodule ℝ (I → ℝ) :=
  Submodule.span ℝ {z | ∃ w, w.length ≤ k ∧ z = o.col w}

omit [Fintype I] [DecidableEq I] in
private lemma space_mem (k : ℕ) (w : List α) (h : w.length ≤ k) : o.col w ∈ o.space k :=
  Submodule.subset_span ⟨w, h, rfl⟩

omit [DecidableEq I] in
private lemma grows (k : ℕ) (u : List α) (hu : o.col u ∉ o.space k) :
    k ≤ finrank ℝ (o.space k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hm : o.space k ≤ o.space (k+1) := by
      apply Submodule.span_mono
      rintro z ⟨w, hw, rfl⟩
      exact ⟨w, by omega, rfl⟩
    have hne : o.space k ≠ o.space (k+1) := by
      intro he
      apply hu
      rw [← he]
      have hstep (a : α) (z : I → ℝ) (hz : z ∈ o.space k) : z ∘ o.step a ∈ o.space (k+1) := by
        induction hz using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨w, hw, rfl⟩ := hz
          rw [← o.cons]
          exact o.space_mem _ _ (by simpa)
        | zero => exact (o.space _).zero_mem
        | add _ _ _ _ hx hy => exact add_mem hx hy
        | smul a _ _ hx => exact Submodule.smul_mem _ a hx
      clear hu ih
      induction u with
      | nil => exact o.space_mem _ _ (by simp)
      | cons a w hw => rw [he, o.cons]; exact hstep _ _ hw
    exact (ih (fun h => hu (hm h))).trans_lt
      (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hm hne))

omit [DecidableEq I] in
private lemma short_span (u : List α) : o.col u ∈ o.space (Fintype.card I) := by
  by_contra hu
  have he : o.space (Fintype.card I) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    refine (Submodule.finrank_le _).antisymm ?_
    rw [finrank_pi]
    exact o.grows _ u hu
  rw [he] at hu
  exact hu trivial

noncomputable def entry (w : List α) : Column I :=
  test (o.col w) (w.length - Fintype.card I)

def columns (M : ℕ) : Set (Column I) :=
  {v | (∃ i, v = axis i) ∨ ∃ w, w.length ≤ M ∧ v = o.entry w}

lemma axis_mem (M : ℕ) (i : I) : axis i ∈ o.columns M := Or.inl ⟨i,rfl⟩

lemma entry_mem {w : List α} (hw : w.length ≤ M) : o.entry w ∈ o.columns M :=
  Or.inr ⟨w, hw, rfl⟩

lemma columns_finite (M : ℕ) : (o.columns M).Finite := by
  classical
  let f (z : (I → Bool) × Fin (M+1)) :=
    test (fun i => if z.1 i then 1 else 0) z.2.val
  refine ((Set.finite_range (axis : I → Column I)).union (Set.finite_range f)).subset ?_
  rintro v (⟨i,rfl⟩ | ⟨w,hw,rfl⟩)
  · exact Or.inl ⟨i,rfl⟩
  · right
    refine ⟨(fun i => decide (o.col w i = 1), ⟨w.length - Fintype.card I, by omega⟩), ?_⟩
    unfold f entry
    congr 1
    funext i
    rcases o.bit w i with h | h <;> simp [h]

lemma entries {X : Frame I} (hx : ∀ i, X i ∈ o.columns M) (i j : I) :
    (X j).vec i = 0 ∨ (X j).vec i = 1 := by
  rcases hx j with ⟨k, hk⟩ | ⟨w, _, hw⟩
  · rw [hk]
    simp [axis, Pi.single_apply]
    by_cases h : i = k <;> simp [h]
  · rw [hw]
    exact o.bit _ _

private lemma replace (X : Frame I) (i : I) (w : List α)
    (hi : X i = o.entry w) (hn : (mat X).det ≠ 0) :
    ∃ v, v.length ≤ Fintype.card I ∧ (mat (Function.update X i (o.entry v))).det ≠ 0 := by
  by_contra! h
  have kill (z : I → ℝ) (hz : z ∈ o.space (Fintype.card I)) : (mat X).cramer z i = 0 := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v,hv,rfl⟩ := hz
      have hh := h v hv
      rw [mat_update] at hh
      exact hh
    | zero => simp
    | add z z' _ _ hz hz' => simp [hz,hz']
    | smul a z _ hz => simp [hz]
  have hzero := kill _ (o.short_span w)
  rw [cramer_row_self _ _ i (by intro j; change o.col w j = (X i).vec j; rw [hi]; rfl),
    Pi.single_eq_same] at hzero
  exact hn hzero

private lemma shorten (hM : Fintype.card I ≤ M) (S : Finset I)
    (X : Frame I) (hx : ∀ i, X i ∈ o.columns M) (hne : (mat X).det ≠ 0)
    (hd : ∀ i ∉ S, (X i).delay = 0) :
    ∃ Y : Frame I, (∀ i, Y i ∈ o.columns M) ∧ (mat Y).det ≠ 0 ∧
      count Y = count X ∧ delay Y = 0 := by
  induction S using Finset.induction_on generalizing X with
  | empty => exact ⟨X,hx,hne,rfl,sum_eq_zero (fun i _ => hd i (notMem_empty _))⟩
  | @insert i S hi ih =>
    by_cases hz : (X i).delay = 0
    · exact ih X hx hne fun j hj => by
        by_cases h : j = i
        · rwa [h]
        exact hd j (by simp [h,hj])
    rcases hx i with ⟨k, hk⟩ | ⟨w, _, hw⟩
    · exact (hz (by rw [hk]; rfl)).elim
    obtain ⟨v,hv,hdet⟩ := o.replace X i w hw hne
    let Y := Function.update X i (o.entry v)
    have hnew (j : I) : Y j ∈ o.columns M := by
      by_cases hj : j = i
      · subst j; simpa [Y] using o.entry_mem (hv.trans hM)
      simpa [Y,hj] using hx j
    have hcount : count Y = count X := by
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst j; rw [hw]; simp [Y,entry,test]
      · simp [Y,hj]
    rw [← hcount]
    apply ih Y hnew hdet
    intro j hj
    by_cases he : j = i
    · subst j; simp [Y,entry,test,Nat.sub_eq_zero_of_le hv]
    simp [Y,he,hd j (by simp [he,hj])]

lemma volume_one {s : ℝ} (hs : 0 < s) (hM : Fintype.card I ≤ M)
    {X : Frame I} (h : Best (o.columns M) s X) : 1 ≤ volume X := by
  obtain ⟨Y,hy,hne,hc,hd⟩ := o.shorten hM univ X h.1 (h.det_ne (o.axis_mem _))
    (fun i hi => (hi (mem_univ i)).elim)
  have hlo : 1 ≤ volume Y := by
    simpa [volume,hd] using (binary_det (o.entries hy)).resolve_left hne
  have hb := h.2 Y hy
  rw [score, score, hc] at hb
  exact hlo.trans (le_of_mul_le_mul_right hb (by positivity))

end Orbit

private lemma change_scale {D : ℝ} (hd : 1 ≤ D) {j J : ℕ} (hj : J ≤ j)
    {C : Set (Column I)} {X Y : Frame I}
    (hX : Best C (D^j) X) (hY : Best C (D^(j+1)) Y)
    (hno : ¬ Best C (D^(j+1)) X) : volume Y * D^J ≤ volume X := by
  have hd0 : 0 < D := by linarith
  have hi : score (D^(j+1)) X < score (D^(j+1)) Y := by
    by_contra! h
    exact hno ⟨hX.1, fun Z hz => (hY.2 _ hz).trans h⟩
  have hlo := hX.2 _ hY.1
  have hc : count X < count Y := by
    by_contra! h
    apply hi.not_ge
    have grow (Z : Frame I) : score (D^(j+1)) Z = score (D^j) Z * D^count Z := by
      rw [score, score, pow_succ, mul_pow, mul_assoc]
    rw [grow, grow]
    exact mul_le_mul hlo (pow_le_pow_right₀ hd h) (by positivity)
      (by unfold score volume; positivity)
  have hy : D^J * (D^j)^count X ≤ (D^j)^count Y := by
    calc
      _ ≤ D^j * (D^j)^count X :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd hj) (by positivity)
      _ = (D^j)^(count X + 1) := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (one_le_pow₀ hd) hc
  apply le_of_mul_le_mul_right _ (show 0 < (D^j)^count X by positivity)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hy (show 0 ≤ volume Y by unfold volume; positivity)).trans hlo

/-- Two consecutive scales with a common optimum. -/
lemma common_frame [Nonempty I] (o : Orbit I α) {M J : ℕ} {D : ℝ}
    (hM : Fintype.card I ≤ M) (hd : 1 ≤ D)
    (hbig : (Fintype.card I : ℝ) ^ Fintype.card I < D^(J*J)) :
    ∃ (j : ℕ) (X : Frame I), J ≤ j ∧ j < 2*J ∧
      Best (o.columns M) (D^j) X ∧ Best (o.columns M) (D^(j+1)) X := by
  have hd0 : 0 < D := by linarith
  choose X hx using fun j : ℕ => exists_best (o.columns_finite M)
    ⟨_, o.axis_mem M (Classical.arbitrary I)⟩ (D^j)
  by_contra! h
  have walk (i : ℕ) (hi : i ≤ J) :
      volume (X (J+i)) * (D^J)^i ≤ volume (X J) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hno := h (J+i) (X (J+i)) (by omega) (by omega) (hx _)
      have hs := change_scale hd (show J ≤ J+i by omega) (hx _) (hx _) hno
      rw [← Nat.add_assoc, pow_succ', ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans (ih (by omega))
  apply hbig.not_ge
  rw [pow_mul]
  exact (le_mul_of_one_le_left (by positivity)
    (o.volume_one (by positivity) hM (hx (J+J)))).trans
      ((walk J le_rfl).trans (volume_le (o.entries (hx J).1)))

end TruthMines.Results.FourRendezvous.Volume
