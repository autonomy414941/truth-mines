module

public import TruthMines.Results.CyclicTripleBasis.Images

/-! # Finite counting for random translations -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.CyclicTripleBasis

variable {X Y G : Type} [Fintype X] [Fintype Y]

noncomputable def hits (P : X → Prop) : ℝ := ∑ x, if P x then 1 else 0

def Rare (ε : ℝ) (P : X → Prop) : Prop := hits P ≤ ε * Fintype.card X

lemma hits_filter (P : X → Prop) [DecidablePred P] :
    hits P = ((univ.filter P).card : ℝ) := by
  unfold hits
  rw [← sum_boole]
  exact sum_congr rfl fun x _ => by by_cases h : P x <;> simp [h]

lemma hits_mem (s : Finset X) : hits (fun x => x ∈ s) = (s.card : ℝ) := by
  rw [hits_filter]
  congr 2
  ext
  simp

lemma hits_mono {P Q : X → Prop} (h : ∀ x, P x → Q x) : hits P ≤ hits Q := by
  rw [hits_filter, hits_filter]
  apply Nat.cast_le.mpr
  exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, h x (mem_filter.mp hx).2⟩

lemma hits_exists_le (P : Y → X → Prop) :
    hits (fun x => ∃ y, P y x) ≤ ∑ y, hits (P y) := by
  unfold hits
  rw [sum_comm (s := (univ : Finset Y))]
  refine sum_le_sum fun x _ => ?_
  split
  · next h =>
      obtain ⟨y, hy⟩ := h
      have hh := single_le_sum (s := univ) (f := fun y => if P y x then (1 : ℝ) else 0)
        (fun _ _ => by split <;> simp) (mem_univ y)
      rwa [ite_eq_left hy] at hh
  · exact sum_nonneg fun _ _ => by split <;> simp

lemma hits_or_le (P Q : X → Prop) :
    hits (fun x => P x ∨ Q x) ≤ hits P + hits Q := by
  unfold hits
  rw [← sum_add_distrib]
  exact sum_le_sum fun x _ => by split_ifs <;> norm_num; tauto

lemma hits_compl (P : X → Prop) : hits (fun x => ¬P x) = Fintype.card X - hits P := by
  rw [eq_sub_iff_add_eq]
  unfold hits
  rw [← sum_add_distrib]
  apply Eq.trans (b := ∑ _x : X, (1 : ℝ))
  · exact sum_congr rfl fun x _ => by by_cases h : P x <;> simp [h]
  · simp

lemma hits_image (P : X → Prop) (f : X → Y) :
    hits (fun y => ∃ x, P x ∧ f x = y) ≤ hits P := by
  rw [hits_filter, hits_filter]
  apply Nat.cast_le.mpr
  apply le_trans _ (card_image_le (s := univ.filter P) (f := f))
  exact card_le_card (by intro y; simp)

lemma Rare.of_imp {ε : ℝ} {P Q : X → Prop} (h : Rare ε Q) (g : ∀ x, P x → Q x) :
    Rare ε P := (hits_mono g).trans h

lemma Rare.empty {ε : ℝ} (hε : 0 ≤ ε) {P : X → Prop} (h : ∀ x, ¬ P x) : Rare ε P := by
  have he : hits P = 0 := by simp [hits, h]
  rw [Rare, he]
  positivity

lemma Rare.union {ε : ℝ} {P : Y → X → Prop} (h : ∀ y, Rare ε (P y)) :
    Rare (Fintype.card Y * ε) (fun x => ∃ y, P y x) := by
  apply (hits_exists_le P).trans
  apply le_trans (sum_le_sum (fun y _ => h y))
  simp [mul_assoc]

lemma Rare.choose [Nonempty X] {ε : ℝ} (P : X → Y → Prop)
    (h : ∀ y, Rare ε (fun x => P x y)) : ∃ x, Rare ε (P x) := by
  have hs : ∑ x, hits (P x) ≤ ∑ _x : X, ε * Fintype.card Y := by
    unfold hits
    rw [sum_comm]
    apply le_trans (sum_le_sum (fun y _ => h y))
    simp only [sum_const, card_univ, nsmul_eq_mul]
    exact le_of_eq (by ring)
  obtain ⟨x, _, hx⟩ := exists_le_of_sum_le univ_nonempty hs
  exact ⟨x, hx⟩

/-- Surjective additive observations of uniform input are uniform, even
after adding a constant. -/
theorem rare_translate [AddCommGroup X] [AddCommGroup G] [Fintype G]
    (f : X →+ G) (hf : Function.Surjective f) (z : G) (S : Finset G)
    {ε : ℝ} (hS : (S.card : ℝ) ≤ ε * Fintype.card G) :
    Rare ε (fun x => f x + z ∈ S) := by
  let I (g : G) : ℝ := if g ∈ S then 1 else 0
  have h (g : G) : (∑ x, I (f x + z + g)) = hits (fun x => f x + z ∈ S) := by
    obtain ⟨t, rfl⟩ := hf g
    have H := Equiv.sum_comp (Equiv.addRight t) (fun x => I (f x + z))
    simp only [Equiv.coe_addRight, map_add, add_right_comm _ (f t) z] at H
    rw [H, hits_filter]
    exact sum_boole _ _
  have hh (x : X) : (∑ g, I (f x + z + g)) = (S.card : ℝ) := by
    apply (Equiv.sum_comp (Equiv.addLeft (f x + z)) I).trans
    unfold I
    rw [sum_boole]
    congr 2
    ext
    simp
  have he : (Fintype.card G : ℝ) * hits (fun x => f x + z ∈ S) =
      Fintype.card X * (S.card : ℝ) := by
    calc
      _ = ∑ g, ∑ x, I (f x + z + g) := by simp_rw [h]; simp
      _ = _ := by rw [sum_comm]; simp_rw [hh]; simp
  unfold Rare
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Fintype.card G by exact_mod_cast (Fintype.card_pos (α := G)))
  rw [he]
  exact (mul_le_mul_of_nonneg_left hS (by positivity)).trans (by ring_nf; exact le_rfl)

end TruthMines.Results.CyclicTripleBasis
