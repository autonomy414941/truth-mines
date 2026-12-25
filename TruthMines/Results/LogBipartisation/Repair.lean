module

public import TruthMines.Results.LogBipartisation.Layers

/-!
# Repairing a cut with a third color

In the collar the inner and outer assignments are both binary. To
swap their roles use the sequence (0,1), (2,1), (2,0), (1,0) on
successive levels wherever they disagree.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LogBipartisation

variable {V : Type*}

def Proper (A : Arcs V) (c : V → Fin 3) : Prop :=
  ∀ ⦃u v⦄, (u,v) ∈ A → c u ≠ c v

private def bin (a : Bool) : Fin 3 := if a then 1 else 0

private def patch (i : ℕ) (a b : Fin 3) : Fin 3 :=
  if i ≤ 1 then a else if 4 ≤ i then b else
    if a = b then a else if a = 0 then 2 else if i = 2 then 1 else 0

private lemma patch_step (i j : ℕ) (a b c d : Fin 3)
    (h : i ≤ j+1) (h' : j ≤ i+1) (hb : b ≠ 2) (hd : d ≠ 2)
    (hin : i ≤ 4 → j ≤ 4 → a ≠ c)
    (ha : 1 ≤ i → i ≤ 4 → a ≠ 2)
    (hc : 1 ≤ j → j ≤ 4 → c ≠ 2)
    (hout : 1 ≤ i → 1 ≤ j → b ≠ d) :
    patch i a b ≠ patch j c d := by
  by_cases hh : 4 ≤ i ∧ 4 ≤ j
  · rw [show patch i a b = b by simp [patch, hh.1, show ¬ i ≤ 1 by omega],
        show patch j c d = d by simp [patch, hh.2, show ¬ j ≤ 1 by omega]]
    exact hout (by omega) (by omega)
  specialize hin (by omega) (by omega)
  by_cases hpos : 1 ≤ i ∧ 1 ≤ j
  · specialize ha hpos.1 (by omega)
    specialize hc hpos.2 (by omega)
    specialize hout hpos.1 hpos.2
    unfold patch
    split_ifs <;> omega
  · simp [patch, show i ≤ 1 by omega, show j ≤ 1 by omega, hin]

variable {A : Arcs V} {c : V → Fin 3} {b : V → Bool}
    {s t : ℕ} [Fintype V]

private lemma combine (hs : SymmetricArcs A) (ht : 0 < t)
    (he : (wrong A b).card = t) (hst : 64*s ≤ t)
    (hc : Sparse (inside A (zone A b (6*t))) c s)
    (hproper : Proper (inside A (zone A b (6*t))) c) :
    ∃ d : V → Fin 3, Proper A d ∧ Sparse A d t := by
  obtain ⟨U, hU, hsub, hzone⟩ := collar hs ht hst hc
  let h := level (relation A) (· ∈ U) 5
  let d := fun v => patch (h v) (c v) (bin (b v))
  have hl : Height A h := height_level ..
  have h₄ : ∀ v, h v ≤ 4 → v ∈ zone A b (6*t) ∧ (v ∈ third c → v ∈ U) :=
    fun v hv => hzone v ((level_le_iff (by decide : 4 < 5)).mp hv)
  have out : ∀ v, 1 ≤ h v → v ∉ U := by
    intro v hv hu
    have ho : h v ≤ 0 := (level_le_iff (by decide : 0 < 5)).mpr hu
    omega
  have two : ∀ v, 1 ≤ h v → h v ≤ 4 → c v ≠ 2 :=
    fun v hv h' he' => out v hv ((h₄ v h').2 (mem_third.mpr he'))
  have b2 : ∀ x, bin x ≠ 2 := by decide
  refine ⟨d, ?_, ?_⟩
  · intro u v e
    refine patch_step _ _ _ _ _ _ (hl (hs e)) (hl e) (b2 _) (b2 _)
      (fun hu hv => hproper (mem_inside.mpr ⟨e, (h₄ u hu).1, (h₄ v hv).1⟩))
      (two u) (two v) ?_
    intro hu _ heq
    have eq : b u = b v := by
      have inj : ∀ x y, bin x = bin y → x = y := by decide
      exact inj _ _ heq
    exact out u hu (hU (in_endpoints (mem_wrong.mpr ⟨e, eq⟩)).1)
  · intro f hf
    have sub : ∀ v ∈ third d, Near (relation A) (· ∈ U) 4 v := by
      intro v hv
      apply (level_le_iff (by decide : 4 < 5)).mp
      change h v ≤ 4
      by_contra hn
      have hd : d v = bin (b v) := by
        simp [d, patch, show ¬ h v ≤ 1 by omega, show 4 ≤ h v by omega]
      exact b2 _ (hd.symm.trans (mem_third.mp hv))
    have small := hc f fun _ _ e => hf (mem_inside.mp e).1
    have hcard : (U.image f).card ≤ 2*t+32*s := by
      refine (card_le_card (image_mono (f := f) hsub)).trans ?_
      rw [image_union]
      refine (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans ?_) small)
      unfold seeds
      rw [← he]
      exact endpoints_card _
    exact (hf.count hs sub).trans (by omega)

theorem repair (hs : SymmetricArcs A) (hb : Budget A) (b : V → Bool) :
    ∃ d : V → Fin 3, Proper A d ∧ Sparse A d (wrong A b).card := by
  suffices ∀ t, ∀ A : Arcs V, SymmetricArcs A → Budget A →
      ∀ b : V → Bool, (wrong A b).card = t →
        ∃ d : V → Fin 3, Proper A d ∧ Sparse A d t from this _ A hs hb b rfl
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro A hA hB b he
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · refine ⟨fun v => bin (b v), ?_, fun h _ => ?_⟩
      · intro u v e h
        have inj : ∀ x y, bin x = bin y → x = y := by decide
        have hh : (u,v) ∈ wrong A b := mem_wrong.mpr ⟨e, inj _ _ h⟩
        rw [card_eq_zero.mp he] at hh
        contradiction
      · have : third (fun v => bin (b v)) = ∅ := by
          ext v
          have h₂ : bin (b v) ≠ 2 := by cases b v <;> decide
          simp [h₂]
        simp [this]
    · obtain ⟨b', hs'⟩ := reduce_errors hA hB ht he
      obtain ⟨c, hp, hc⟩ := ih _ (by omega : (wrong (inside A (zone A b (6*t))) b').card < t)
        _ (hA.inside _) (hB.inside _) b' rfl
      exact combine hA ht he hs' hc hp

end TruthMines.Results.LogBipartisation
