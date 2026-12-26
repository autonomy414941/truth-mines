module

public import TruthMines.Results.FiniteSums.Cross

/-!
# Comparison with two coupled copies of a fair sum
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FiniteSums

open Finset Function Real
open scoped Classical

namespace Law

variable {A B C G : Type} [AddCommGroup G]

/-- The dual transport inequality used here. Both one-variable tests
are integrated against the same law, but no independence is asserted. -/
def Cover (p q : Law G) : Prop :=
  ∀ (h u v : G → ℝ), (∀ x ∈ q.s, ∀ y ∈ q.s, h (x-y) ≤ u x + v y) →
    p.D (fun b c ↦ h (b-c)) ≤ q.E u + q.E v

private theorem swap_pair {s : Finset G} (a : G) (h u v : G → ℝ)
    (hu : ∀ x ∈ (block s a).s, ∀ y ∈ (block s a).s, h (x-y) ≤ u x + v y)
    (d : Finset G → ℝ) (hd : ∀ t, d t = u (value a t) + v (value a t) - h 0)
    {b c : G} (hb : b ∈ s) (hc : c ∈ s) :
    h (b-c) + h (c-b) - 2*h 0 ≤
      (subsets s).E (cross b c d) + (subsets s).E (cross c b d) := by
  by_cases hbc : b = c
  · subst c
    have hz : cross b b d = fun _ ↦ 0 := by funext t; simp [cross]
    simp only [hz,const,sub_self]; linarith
  let r := (s.erase b).erase c
  have hbr : b ∉ r := by simp [r]
  have hcr : c ∉ r := by simp [r]
  have he : insert b (insert c r) = s := by
    rw [show insert c r = s.erase b from insert_erase (mem_erase.mpr ⟨(Ne.symm hbc),hc⟩),
      insert_erase hb]
  have h₀ := cross_mean hbc hbr hcr d
  have h₁ := cross_mean (Ne.symm hbc) hcr hbr d
  rw [he] at h₀
  rw [insert_comm,he] at h₁
  rw [h₀,h₁,← add,← (subsets r).const (h (b-c) + h (c-b) - 2*h 0)]
  apply (subsets r).mono
  intro t ht
  have htr := mem_powerset.mp ht
  have hts : t ⊆ s := htr.trans ((erase_subset c _).trans (erase_subset b _))
  have hbt : b ∉ t := fun m ↦ hbr (htr m)
  have hct : c ∉ t := fun m ↦ hcr (htr m)
  have hm := mem_block a (insert_subset hb hts)
  have hn := mem_block a (insert_subset hc hts)
  have hdiff : value a (insert b t) - value a (insert c t) = b-c := by
    simp only [value, sum_insert hbt, sum_insert hct]
    abel
  have hdiff' : value a (insert c t) - value a (insert b t) = c-b := by
    rw [← neg_sub, hdiff,neg_sub]
  have hi := hu _ hm _ hn
  have hj := hu _ hn _ hm
  rw [hdiff] at hi
  rw [hdiff'] at hj
  rw [hd,hd]
  linarith

theorem cover_block (p : Law G) (a : G) : p.Cover (block p.s a) := by
  intro h u v hu
  let d := fun t ↦ u (value a t) + v (value a t) - h 0
  let r := subsets p.s
  have hw : r.E d = (block p.s a).E u + (block p.s a).E v - h 0 := by
    rw [E_block,E_block]
    unfold r d
    rw [sub, add, const]
  have hi : p.D (fun b c ↦ r.E (cross b c d)) ≤ r.E d := by
    unfold D
    simp_rw [commute p r]
    apply r.mono
    intro t ht
    apply cross_bound
    have hmem := mem_block a (mem_powerset.mp ht)
    simpa [d,sub_nonneg] using hu _ hmem _ hmem
  have hb := p.mono (g := fun b ↦ p.E (fun c ↦ h (b-c)+h (c-b)-2*h 0))
    (h := fun b ↦ p.E (fun c ↦ r.E (cross b c d)+r.E (cross c b d)))
    (fun b hi ↦ p.mono fun c hj ↦ swap_pair a h u v hu d (fun _ ↦ rfl) hi hj)
  simp only [D,sub,add,const] at hi hb ⊢
  rw [commute p p (fun b c ↦ h (c-b)),commute p p (fun b c ↦ r.E (cross c b d))] at hb
  linarith

end Law

end TruthMines.Results.FiniteSums
