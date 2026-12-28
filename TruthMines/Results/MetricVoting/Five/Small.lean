module

public import TruthMines.Results.MetricVoting.Five.Deletion
public import TruthMines.Results.MetricVoting.Five.Thin
import TruthMines.Results.MetricVoting.TwoLevel.Sharp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small profiles and the omitted singleton

A counterexample can be supported on five rankings. Sparsify in the other
direction on that support. Each candidate must now be the unique zero of
a selected row. If each singleton occurs, use the sharp two-level theorem.
Otherwise it suffices to check a system with one singleton omitted.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Five

open Finset

variable {V : Type} [Fintype V] {P : V → C → ℕ} {L D : ℝ}

private theorem exhaust {s : Finset (C → ℝ)} (hs : s.card ≤ 5)
    (R : C → (C → ℝ) → Prop) (h : ∀ i, ∃ x ∈ s, R i x)
    (hu : ∀ i j x, R i x → R j x → i = j) :
    ∀ x ∈ s, ∃ i, R i x := by
  classical
  choose f hf hr using h
  have hi : Function.Injective f := fun i j he => hu i j (f j) (he ▸ hr i) (hr j)
  have hc : univ.image f = s := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => hf i) ?_
    simpa [card_image_of_injective _ hi,C,TwoLevel.Names] using hs
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp (hc.symm ▸ hx)
  exact ⟨i,hr i⟩

private theorem unique_tests (hP : Valid P) (hL : (2.049574-1)/2 ≤ L)
    {s : Finset (C → ℝ)} {w : (C → ℝ) → ℝ} (hc : s.card ≤ 5)
    (hs : ∀ x ∈ s, Normalized x ∧ Rigid P x) (hw : ∀ x ∈ s, 0 < w x)
    (hj : ∀ j, 0 < ∑ x ∈ s, w x * score L P x j) :
    ∀ x ∈ s, ∃! i, x i = 0 := by
  refine exhaust hc (fun i x => x i = 0 ∧ ∀ j, x j = 0 → j = i) ?_
    (fun i j x h k => k.2 _ h.1)
  intro i
  by_contra! h
  obtain ⟨p,hp⟩ := deletion hP hL i
  apply conflict hw hj p
  intro x hx
  refine hp _ (hs x hx).1.1 ?_
  obtain ⟨j,hj⟩ := (hs x hx).1.2.1
  by_cases he : j = i
  · subst j
    obtain ⟨k,hk,hki⟩ := h x hx hj
    exact ⟨k,hki,hk⟩
  exact ⟨j,he,hj⟩

private theorem single_entry {a : C} {x : C → ℝ} (h : Single a x)
    (hl : 0 ≤ L) (r : C → ℕ) (j : C) :
    entry L r x j ≤ (1/4) * ((if ∀ i ∈ ({a} : Finset C), r i < r j then 1 else 0) -
      L * if ∃ k, k ∉ ({a} : Finset C) ∧ ∃ i ∈ ({a} : Finset C), r k < r i then 1 else 0) := by
  have hs : suffix r x j ≤ (1/4) * (if r a < r j then 1 else 0) := by
    split
    · rename_i hlt
      have hh := h.2 j (fun he => (lt_irrefl _) (he ▸ hlt))
      simpa only [hh,mul_one] using suffix_le (r := r) x (le_refl (r j))
    · rename_i hlt
      simpa only [h.1,mul_zero] using suffix_le x (not_lt.mp hlt)
  have hd : (1/4) * (if ∃ k, k ≠ a ∧ r k < r a then 1 else 0) ≤ drop r x := by
    split
    · rename_i hh
      obtain ⟨k,hk,hka⟩ := hh
      simpa only [h.2 k hk,h.1,sub_zero,mul_one] using diff_le_drop x hka.le
    simpa using drop_nonneg r x
  simp only [entry,mem_singleton,forall_eq,exists_eq_left]
  linarith only [hs,mul_le_mul_of_nonneg_left hd hl]

private theorem singletons [Nonempty V] (hP : Valid P) (hD : TwoLevel.Family (1/2) D) :
    ∃ p : Lottery C, ∀ x, (∃ i, Single i x) → Pass ((D-1)/2) P p x := by
  have h := (TwoLevel.sharp_generalized (k := 2) (by decide) D).mpr (by simpa using hD)
  obtain ⟨p,hp⟩ := h.2 V P hP
  refine ⟨p,fun x ⟨i,hi⟩ => ?_⟩
  have hn : 0 ≤ (D-1)/2 := by linarith [h.1]
  refine (sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun v _ => single_entry hi hn (P v) j) (p.nonneg j))).trans ?_
  simp only [← mul_sum,sum_sub_distrib,mul_left_comm (p.prob _) ((1:ℝ)/4),
    mul_sub,← sum_mul,p.total,one_mul]
  linarith only [hp {i} (singleton_nonempty i)]

private theorem small_profiles [Nonempty V] (cert : MixedCheck)
    (hD : TwoLevel.Family (1/2) D) (hL : 0.5316 ≤ (D-1)/2)
    (hP : Valid P) (hc : (univ.image P).card ≤ 5) : Feasible ((D-1)/2) P := by
  classical
  by_contra hf
  have hl : (2.049574-1)/2 ≤ (D-1)/2 := by linarith
  obtain ⟨s,w,hs,hr,hw,hcol⟩ := separate hf
  by_cases h : ∀ a, ∃ x ∈ s, Single a x
  · have hu : ∀ i j x, Single i x → Single j x → i = j := by
      intro i j x hi hj
      by_contra he
      linarith [hi.1,hj.2 i he]
    obtain ⟨p,hp⟩ := singletons hP hD
    exact conflict hw hcol p fun x hx => hp x (exhaust hs Single h hu x hx)
  push Not at h
  obtain ⟨a,ha⟩ := h
  obtain ⟨p,hp⟩ := cert V P hP hc (comparisons hP hl hf) a
  refine conflict hw hcol p fun x hx => Pass.mono ?_ hL
  exact hp x (hr x hx).1 (hr x hx).2 (unique_tests hP hl hs hr hw hcol x hx) (ha x hx)

theorem feasible (cert : MixedCheck) (hD : TwoLevel.Family (1/2) D)
    (hL : 0.5316 ≤ (D-1)/2) (hP : Valid P) : Feasible ((D-1)/2) P :=
  of_small_profiles (fun _ _ _ _ h hc => small_profiles cert hD hL h hc) hP

end TruthMines.MetricVoting.Five
