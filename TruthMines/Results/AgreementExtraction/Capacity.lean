module

public import TruthMines.Results.AgreementExtraction.Pair

/-!
# How a prefix leaves too few fresh answers
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AgreementExtraction

open scoped Classical
open Finset Function

variable {P V I : Type} {f : Table P V} {t : Test P V I} {k : ℕ}

/-- A clean execution can consume a port only by spending a fresh value. -/
theorem Clean.budget
    (solo : ∀ i ∈ t.active, f t.init (t.call i) = (t.call i).2)
    (fresh : ∀ i ∈ t.active, (t.call i).2 ∉ answers f t.init)
    (inj : Set.InjOn (fun i => (t.call i).2) ↑t.active)
    {h : History P V} {s : Finset I} (c : Clean f t h s) :
    s ⊆ t.active ∧ (∀ i ∈ s, (t.call i).2 ∉ answers f h) ∧
    (answers f h).card + s.card = (answers f t.init).card + t.active.card := by
  induction c with
  | init => exact ⟨Subset.rfl,fresh,rfl⟩
  | @issue h s i _ hi e ih =>
    obtain ⟨le,hf,hs⟩ := ih
    rw [answers,e,solo i (le hi)]
    refine ⟨(erase_subset i s).trans le,?_,?_⟩
    · intro j hj
      obtain ⟨d,hj⟩ := mem_erase.mp hj
      exact fun he => (mem_insert.mp he).elim (fun b => d (inj (le hj) (le hi) b)) (hf j hj)
    · rw [card_insert_of_notMem (hf i hi),card_erase_of_mem hi]
      have := card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
      omega

/-- Pick exactly as many distinct fresh proposals as there are actors. -/
theorem blocked_of_capacity {h : History P V} {s : Finset P} {v : P ↪ V}
    [Fintype I] (hf : DLSA f k) (hc : k < (answers f h).card + Fintype.card I)
    (hn : Fintype.card I ≤ s.card)
    (solo : ∀ p ∈ s, f h (p,v p) = v p)
    (fresh : ∀ p ∈ s, v p ∉ answers f h) :
    ∃ t : Test P V I, t.init = h ∧ Blocked f t := by
  obtain ⟨u,hu,he⟩ := exists_subset_card_eq hn
  let e : I ≃ ↥u := Fintype.equivOfCardEq (by rw [Fintype.card_coe,he])
  let a := fun i => (e i).val
  have ha (i : I) : a i ∈ s := hu (e i).property
  have inj : Injective a := fun _ _ heq => e.injective (Subtype.ext heq)
  let t : Test P V I := ⟨h,univ,fun i => (a i,v (a i)),inj.injOn⟩
  refine ⟨t,rfl,fun z hit => ?_⟩
  have hb := hit.budget (fun i _ => solo _ (ha i)) (fun i _ => fresh _ (ha i))
    (v.injective.comp inj).injOn
  have hp := hb.2.2
  simp only [t,card_empty,Nat.add_zero,card_univ] at hp
  exact hc.not_ge (hp ▸ hf.bound z)

end TruthMines.Results.AgreementExtraction
