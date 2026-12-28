module

public import TruthMines.Results.MetricVoting.Five.Cone

/-!
# From five distinct rankings to arbitrary small supports

Pad with unused rankings of frequency zero. The active equations for the
original rankings are still active in the enlarged list.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Five

open Finset

private theorem pad {V : Type} [Fintype V] [Nonempty V] {P : V → C → ℕ}
    (hP : Valid P) (hc : (univ.image P).card ≤ 5) :
    ∃ (Q : Slot → C → ℕ) (f : V → Slot),
      Valid Q ∧ Function.Injective Q ∧ ∀ v, P v = Q (f v) := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  let c : C := .inl 0
  let extra (i j : C) := P v (Equiv.swap c i j)
  have he : Function.Injective extra := by
    intro i j h
    apply (hP v).1
    simpa [extra] using congrFun h c
  let s := univ.image P ∪ univ.image extra
  have hs : 5 ≤ s.card := by
    have hh : (univ.image extra).card = 5 := by
      simp [card_image_of_injective _ he,C,TwoLevel.Names]
    exact hh.symm.trans_le (card_le_card subset_union_right)
  obtain ⟨t,hsub,hmem,ht⟩ := exists_subsuperset_card_eq
    (show univ.image P ⊆ s from subset_union_left) hc hs
  let r : Slot ≃ ↥t := Fintype.equivOfCardEq (by simp [Slot,ht])
  let Q (i : Slot) := (r i).val
  let f (u : V) := r.symm ⟨P u,hsub (mem_image_of_mem P (mem_univ u))⟩
  refine ⟨Q,f,?_,fun i j h => r.injective (Subtype.ext h),fun u => by simp [Q,f]⟩
  intro i
  have hm : Q i ∈ s := hmem (r i).property
  rcases mem_union.mp hm with h | h
  · obtain ⟨u,_,hu⟩ := mem_image.mp h
    rw [← hu]
    exact hP u
  obtain ⟨j,_,hj⟩ := mem_image.mp h
  rw [← hj]
  exact ⟨(hP v).1.comp (Equiv.swap c j).injective,fun k => (hP v).2 _⟩

private theorem extend {V : Type} {P : V → C → ℕ} {Q : Slot → C → ℕ}
    {f : V → Slot} (he : ∀ v, P v = Q (f v))
    {a : C} {x : C → ℝ} (h : Required P a x) : Required Q a x := by
  have hm (e) (ha : Active P x e) : Active Q x e := by
    rcases ha with h | ⟨v,hv⟩
    · exact .inl h
    exact .inr ⟨f v,by rw [← he]; exact hv⟩
  obtain ⟨hx,hu,ha,r,e,g,k,hz,he,hg,hk,hd,hr⟩ := h
  exact ⟨hx,hu,ha,r,e,g,k,hz,hm _ he,hm _ hg,hm _ hk,hd,hr⟩

theorem mixed_of_certificate (cert : Certificate) : MixedCheck := by
  classical
  intro V _ _ P hP hc hcmp a
  obtain ⟨Q,f,hQ,hi,he⟩ := pad hP hc
  have hcmp' (i j) (h : i ≠ j) : ∃ t, Q t i < Q t j := by
    obtain ⟨v,hv⟩ := hcmp i j h
    exact ⟨f v,by rw [← he]; exact hv⟩
  let w (t : Slot) : ℝ := (univ.filter fun v => f v = t).card
  have hn : ∃ t, 0 < w t := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨f v,Nat.cast_pos.mpr (card_pos.mpr ⟨v,by simp⟩)⟩
  obtain ⟨p,hp⟩ := lottery_of_cover (w := w) (cert Q hQ hi hcmp' a)
    (fun _ => Nat.cast_nonneg _) hn
  refine ⟨p,fun x hx hr hu ha => ?_⟩
  have hh (c) : ∑ v, entry 0.5316 (P v) x c =
      ∑ t, w t * entry 0.5316 (Q t) x c := by
    rw [← sum_fiberwise univ f]
    refine sum_congr rfl fun t _ => ?_
    have ht (v) (hv : v ∈ univ.filter fun u => f u = t) :
        entry 0.5316 (P v) x c = entry 0.5316 (Q t) x c := by
      rw [he,(mem_filter.mp hv).2]
    rw [sum_congr rfl ht,sum_const,nsmul_eq_mul]
  change ∑ c, p.prob c * (∑ v, entry 0.5316 (P v) x c) ≤ 0
  simp_rw [hh]
  exact hp x (extend he (required_of_rigid hx hr hu ha))

end TruthMines.MetricVoting.Five
