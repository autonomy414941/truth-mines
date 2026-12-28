module

public import TruthMines.Results.MetricVoting.Four.Rows
import TruthMines.Results.MetricVoting.Four.Alternatives
import Mathlib.Tactic.Linarith

/-!
# From a failure to one row with each possible unique zero

Delete a candidate whenever the separating rows retain zeros after deletion.
At minimal candidate count the sparse alternative then gives a bijection from
the candidates to the surviving rows. A lottery against those rows suffices
for a contradiction, even if it depends on their weights.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Four

open Finset

variable {V : Type} [Fintype V] {P : V → Rank} {L : ℝ} {T : Finset C}

private theorem subelection (hf : ¬ Feasible L P T) :
    ∃ (s : Finset Row) (w : Row → ℝ), (∀ k ∈ s, Allowed T k) ∧ s.card ≤ T.card ∧
      (∀ k ∈ s, 0 < w k) ∧ ∀ j ∈ T, 0 < ∑ k ∈ s, w k * score L P T k j := by
  classical
  let A (k : Row) (j : ↥T) := score L P T k j
  let u := univ.filter (Allowed T)
  have h : ¬ ∃ p : Lottery ↥T, ∀ k ∈ u, ∑ j, p.prob j * A k j ≤ 0 := by
    rintro ⟨p,hp⟩
    let x (j : C) := if hj : j ∈ T then p.prob ⟨j,hj⟩ else 0
    have reduce (f : C → ℝ) : ∑ j, x j * f j = ∑ j : ↥T, p.prob j * f j := by
      rw [← sum_subset (subset_univ T) (f := fun j => x j * f j)
        (fun j _ hj => by simp [x,hj]), sum_subtype (p := fun j => j ∈ T) (F := inferInstance) T (fun _ => Iff.rfl)]
      simp [x]
    have hn (j) : 0 ≤ x j := by unfold x; split; exact p.nonneg _; exact le_rfl
    have ht : ∑ j, x j = 1 := by simpa only [mul_one,p.total] using reduce (fun _ => 1)
    apply hf
    refine ⟨⟨x,hn,ht⟩,fun j hj => by simp [x,hj],fun k hk => ?_⟩
    change ∑ j, x j * score L P T k j ≤ 0
    rw [reduce]
    exact hp k (mem_filter.mpr ⟨mem_univ _,hk⟩)
  obtain ⟨s,w,hs,hcard,hw,hcol⟩ := sparse_alternative A u h
  exact ⟨s,w,fun _ hk => (mem_filter.mp (hs hk)).2, by simpa using hcard,
    hw,fun j hj => hcol ⟨j,hj⟩⟩

private theorem contradicted {s : Finset Row} {w : Row → ℝ}
    (hc : ∀ j ∈ T, 0 < ∑ k ∈ s, w k * score L P T k j)
    (p : Lottery C) (hp : Supported T p) :
    0 < ∑ k ∈ s, w k * ∑ j, p.prob j * score L P T k j := by
  have hn : ∃ j, 0 < p.prob j := by
    by_contra! h
    have hh := sum_nonpos (s := univ) (fun j _ => h j)
    linarith [p.total]
  obtain ⟨i,hi⟩ := hn
  have hit : i ∈ T := by by_contra h; exact hi.ne (hp i h).symm
  simp only [mul_sum, mul_left_comm (w _) (p.prob _)]
  rw [sum_comm]
  simp only [← mul_sum]
  refine sum_pos' (fun j _ => ?_) ⟨i,mem_univ i,mul_pos hi (hc i hit)⟩
  by_cases hj : j ∈ T
  · exact mul_nonneg (p.nonneg j) (hc j hj).le
  · simp [hp j hj]

private theorem retain (hP : Valid P) (hL : 0 ≤ L)
    {k : Row} (hk : Allowed T k) {i : C} (hne : zeros k ≠ {i}) :
    ((zeros k).erase i).Nonempty ∧ (zeros k).erase i ⊆ T.erase i ∧
    ∀ p : Lottery C, (∀ l, Allowed (T.erase i) l →
      ∑ j, p.prob j * score L P (T.erase i) l j ≤ 0) →
      ∑ j, p.prob j * score L P T k j ≤ 0 := by
  rcases k with S | ⟨a,b⟩
  · change S.Nonempty ∧ S ⊆ T at hk
    have hne' : (S.erase i).Nonempty := by
      by_contra! h
      apply hne
      change S = {i}
      have he : ∀ j ∈ S, j = i := fun j hj => by
        by_contra hn
        have hh : j ∈ S.erase i := mem_erase.mpr ⟨hn,hj⟩
        simp [h] at hh
      obtain ⟨j,hj⟩ := hk.1
      ext l
      simp only [mem_singleton]
      exact ⟨he l,fun hl => hl.symm ▸ ((he j hj) ▸ hj : i ∈ S)⟩
    have hs := erase_subset_erase i hk.2
    refine ⟨hne',hs,fun p hp => le_trans ?_ (hp (.inl (S.erase i)) ⟨hne',hs⟩)⟩
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun v _ => binary_mono L hL (P v) T S i j) (p.nonneg j)
  · change T = univ ∧ a ≠ b at hk
    obtain ⟨rfl,hab⟩ := hk
    have hai : a ≠ i := fun he => hne (by simp [zeros,he])
    have ha : a ∈ univ.erase i := mem_erase.mpr ⟨hai,mem_univ _⟩
    let S := (univ.erase i).erase b
    have has : a ∈ S := mem_erase.mpr ⟨hab,ha⟩
    refine ⟨⟨a,mem_erase.mpr ⟨hai,mem_singleton_self _⟩⟩,
      erase_subset_erase i (subset_univ _),fun p hp => ?_⟩
    have h₁ := hp (.inl {a}) ⟨singleton_nonempty _,singleton_subset_iff.mpr ha⟩
    have h₂ := hp (.inl S) ⟨⟨a,has⟩,erase_subset _ _⟩
    apply le_trans _ (add_nonpos h₁ h₂)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (p.nonneg j)
    unfold score
    rw [← sum_add_distrib]
    exact sum_le_sum fun v _ => entry_erase L hL (hP v) hab hai j

private theorem unique_rows (hP : Valid P) (hL : 0 ≤ L)
    (hsmall : ∀ i ∈ T, (T.erase i).Nonempty → Feasible L P (T.erase i))
    {s : Finset Row} {w : Row → ℝ}
    (hs : ∀ k ∈ s, Allowed T k) (hw : ∀ k ∈ s, 0 < w k)
    (hc : ∀ j ∈ T, 0 < ∑ k ∈ s, w k * score L P T k j) :
    ∀ i ∈ T, ∃ k ∈ s, zeros k = {i} := by
  intro i hi
  by_contra! h
  have hns : s.Nonempty := by
    by_contra! he
    simpa [he] using hc i hi
  obtain ⟨k,hk⟩ := hns
  have hx := retain (L := L) (i := i) hP hL (hs k hk) (h k hk)
  obtain ⟨p,hp,ht⟩ := hsmall i hi (hx.1.mono hx.2.1)
  have hz : Supported T p := fun j hj => hp _ fun hh => hj (mem_of_mem_erase hh)
  apply (contradicted hc p hz).not_ge
  exact sum_nonpos fun l hl => mul_nonpos_of_nonneg_of_nonpos (hw l hl).le
    ((retain hP hL (hs l hl) (h l hl)).2.2 p ht)

private def code (i : C) : Row → C
  | .inl _ => i
  | .inr (_,b) => b

private theorem respond (star : StarBound L) (mixed : MixedBound L)
    (ht : T.Nonempty) (φ : C → Row) (w : C → ℝ)
    (hw : ∀ i ∈ T, 0 < w i) (hφ : ∀ i ∈ T, Allowed T (φ i))
    (hz : ∀ i ∈ T, zeros (φ i) = {i}) :
    ∃ p : Lottery C, Supported T p ∧ ∀ r : Rank, Ordered r →
      ∑ i ∈ T, w i * ∑ j, p.prob j * test L r T (φ i) j ≤ 0 := by
  by_cases h : ∀ i ∈ T, φ i = .inl {i}
  · obtain ⟨p,hp,H⟩ := star T w ht hw
    refine ⟨p,hp,fun r hr => ?_⟩
    apply le_trans _ (H r hr)
    exact le_of_eq (sum_congr rfl fun i hi => by rw [h i hi]; rfl)
  push Not at h
  obtain ⟨i,hi,hne⟩ := h
  have he : T = univ ∧ code i (φ i) ≠ i := by
    have hu := hz i hi
    have hv := hφ i hi
    cases hg : φ i with
    | inl S =>
      rw [hg] at hu hne
      exact (hne (congrArg Sum.inl hu)).elim
    | inr ab =>
      rcases ab with ⟨a,b⟩
      rw [hg] at hv hu
      simp only [zeros,singleton_inj] at hu
      subst a
      exact ⟨hv.1,Ne.symm hv.2⟩
  obtain ⟨rfl,hcode⟩ := he
  obtain ⟨p,hp⟩ := mixed (fun k => code k (φ k)) ⟨i,hcode⟩ w fun j => hw _ (mem_univ j)
  refine ⟨p,fun _ hj => (hj (mem_univ _)).elim,fun r hr => ?_⟩
  apply le_trans _ (hp r hr)
  refine le_of_eq (sum_congr rfl fun j hj => ?_)
  have hu := hz j hj
  cases h : φ j with
  | inl S =>
    rw [h] at hu
    change S = {j} at hu
    subst S
    simp only [code, test, entry_diag L hr]
  | inr ab =>
    obtain ⟨a,b⟩ := ab
    rw [h] at hu
    simp only [zeros, singleton_inj] at hu
    subst a
    rfl

theorem feasible (hP : Valid P) (hL : 0 ≤ L)
    (star : StarBound L) (mixed : MixedBound L) (T : Finset C) (ht : T.Nonempty) :
    Feasible L P T := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_contra hf
    obtain ⟨s,w,hs,hcard,hw,hcol⟩ := subelection hf
    have hsmall (i) (hi : i ∈ T) := ih (T.erase i) (erase_ssubset hi)
    have hrow := unique_rows hP hL hsmall hs hw hcol
    choose! φ hφ hz using hrow
    have hinj : Set.InjOn φ (T : Set C) := by
      intro i hi j hj he
      exact singleton_inj.mp ((hz i hi).symm.trans ((congrArg zeros he).trans (hz j hj)))
    have hsub : T.image φ ⊆ s := by
      intro k hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      exact hφ i hi
    have he : T.image φ = s := eq_of_subset_of_card_le hsub ((card_image_of_injOn hinj).symm ▸ hcard)
    obtain ⟨p,hp,hr⟩ := respond star mixed ht φ (fun i => w (φ i))
      (fun i hi => hw _ (hφ i hi)) (fun i hi => hs _ (hφ i hi)) hz
    have hpos := contradicted hcol p hp
    rw [← he, sum_image hinj] at hpos
    apply hpos.not_ge
    simp only [score, mul_sum]
    apply le_trans _ (sum_nonpos (s := univ) (fun v _ => hr (P v) (hP v)))
    apply le_of_eq
    simp only [mul_sum]
    conv_lhs =>
      arg 2
      ext i
      rw [sum_comm]
    rw [sum_comm]

end TruthMines.MetricVoting.Four
