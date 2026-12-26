module

public import TruthMines.Results.AbelianSidorenko.Labels

@[expose] public section

/-!
For independent vertex labels in a finite abelian group, the differences
on any two distinct edges coincide with probability exactly the reciprocal
of the group order. We only need a union bound over ordered pairs.
-/

open OAI.SidorenkoCounterexample Finset
noncomputable section
namespace AbelianSidorenko

variable {T : Type} [AddCommGroup T]

private lemma shift {k l : ActCorner} (hne : k ≠ l) (t : T) :
    ∃ w : Draw T, obs w k - obs w l = t := by
  by_cases hp : cornerPoint k = cornerPoint l
  · have hf : k.1 ≠ l.1 := by
      intro h
      exact hne (distinct_tags (by simp only [obs, hp, h]))
    refine ⟨(0, fun j => if j = k.1 then -t else 0), ?_⟩
    simp [obs, hf.symm]
  · refine ⟨(fun i => if i = cornerPoint k then t else 0, 0), ?_⟩
    simp [obs, Ne.symm hp]

variable [Fintype T] [DecidableEq T]

private lemma pair_mean {k l : ActCorner} (hne : k ≠ l) :
    uniformMean (fun x : Draw T => if obs x k = obs x l then (1:ℝ) else 0) =
      1 / Fintype.card T := by
  let f (t : T) (x : Draw T) : ℝ := if obs x k - obs x l = t then 1 else 0
  have he (t : T) : uniformMean (f t) = uniformMean (f 0) := by
    obtain ⟨w, hw⟩ := shift hne t
    rw [← uniformMean_equiv (Equiv.addRight w) (f t)]
    apply uniformMean_congr
    intro x
    have ha (j : ActCorner) : obs (x + w) j = obs x j + obs w j := by
      simp only [obs, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_sub_add_comm]
    simp only [Function.comp_apply, Equiv.coe_addRight, f, ha, add_sub_add_comm, hw,
      add_eq_right]
  have hs : (Fintype.card T : ℝ) * uniformMean (f 0) = 1 := by
    have hsum (x : Draw T) : (∑ t, f t x) = 1 := by simp [f]
    have h := uniformMean_sum f
    simp only [hsum, uniformMean_const, he, sum_const, card_univ, nsmul_eq_mul] at h
    exact h.symm
  simpa only [f, sub_eq_zero] using (eq_div_iff (by positivity)).mpr
    ((mul_comm _ _).trans hs)

omit [Fintype T] in
def collisionCount (x : Draw T) : ℝ :=
  ∑ k : ActCorner, ∑ l : ActCorner,
    if k = l then 0 else if obs x k = obs x l then (1:ℝ) else 0

omit [Fintype T] in
lemma collision_nonneg (x : Draw T) : 0 ≤ collisionCount x := by
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num

omit [Fintype T] in
lemma collision_one (x : Draw T) (h : ¬ Function.Injective (obs x)) :
    1 ≤ collisionCount x := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨k,l,he,hne⟩ := h
  unfold collisionCount
  refine le_trans ?_ (single_le_sum (f := fun i : ActCorner =>
    ∑ j : ActCorner, if i = j then 0 else if obs x i = obs x j then (1:ℝ) else 0)
    (fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num) (mem_univ k))
  refine le_trans ?_ (single_le_sum (f := fun j : ActCorner =>
    if k = j then 0 else if obs x k = obs x j then (1:ℝ) else 0)
    (fun _ _ => by split_ifs <;> norm_num) (mem_univ l))
  simp [he, hne]

lemma mean_collision_le : uniformMean (collisionCount (T := T)) ≤
    66^2 / (Fintype.card T : ℝ) := by
  let c (k l : ActCorner) (x : Draw T) :=
    if k = l then 0 else if obs x k = obs x l then (1:ℝ) else 0
  have hc (k l : ActCorner) : uniformMean (c k l) ≤ 1 / (Fintype.card T : ℝ) := by
    by_cases h : k = l
    · simp [c, h, uniformMean_const]
    · simp only [c, ite_eq_right h, pair_mean (T := T) h, le_refl]
  change uniformMean (fun x => ∑ k, ∑ l, c k l x) ≤ _
  rw [uniformMean_sum (fun k x => ∑ l, c k l x)]
  simp_rw [uniformMean_sum (c _)]
  refine le_trans (sum_le_sum fun k _ => sum_le_sum fun l _ => hc k l) ?_
  simp only [sum_const, card_univ, nsmul_eq_mul, show Fintype.card ActCorner = 66 by decide]
  push_cast
  exact le_of_eq (by ring)

end AbelianSidorenko
