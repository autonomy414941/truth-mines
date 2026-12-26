module

public import TruthMines.Results.FixedOrderBases.Nonlinear
public import TruthMines.Results.FixedOrderBases.Join

/-! # One cyclic layer for all critical tests -/

@[expose] public section

open Finset TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

variable {T I J : Type} [Fintype T] {h : ℕ}

abbrev Tests (T : Type) (h : ℕ) :=
  Σ m : Fin (h+1), (Fin m.val → Finset T) × Finset (Fin m.val)

def Meets (B : Layer T h) (ε : ℝ) (t : Tests T h) : Prop :=
  Critical h t.2.1 → t.2.2.Nonempty → (∃ i, i ∉ t.2.2) → Sparse B.A t.2.1 t.2.2 ε

def Complete (B : Layer T h) (ε : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (P : I → Finset T) (b : Finset I),
    Critical h P → b.Nonempty → (∃ i, i ∉ b) → Sparse B.A P b ε

lemma critical_equiv [Fintype I] [Fintype J] (e : J ≃ I)
    {P : I → Finset T} (hp : Critical h P) : Critical h (P ∘ e) := by
  have he (s : Finset J) :
      (core (P ∘ e) s).card + ∑ j ∈ s, wt h (P ∘ e) j =
      (core P (s.image e)).card + ∑ i ∈ s.image e, wt h P i := by
    have H : core (P ∘ e) s = core P (s.image e) := by
      ext; simp [mem_core]
    rw [H, sum_image e.injective.injOn]; rfl
  refine ⟨by rw [Fintype.card_congr e]; exact hp.many,
    by rw [Fintype.card_congr e]; exact hp.bound, fun i => hp.small _, ?_, ?_⟩
  · rw [he, image_univ_of_surjective e.surjective]
    exact hp.full
  · intro s hs ht
    rw [he]
    apply hp.proper
    · rwa [card_image_of_injective _ e.injective]
    · rwa [card_image_of_injective _ e.injective, ← Fintype.card_congr e]

theorem complete_of_tests {B : Layer T h} {ε : ℝ} (hb : ∀ t, Meets B ε t) : Complete B ε := by
  intro I _ P b hp hne he
  let m : Fin (h+1) := ⟨Fintype.card I, Nat.lt_succ_of_le hp.bound⟩
  let e : Fin m.val ≃ I := (Fintype.equivFin I).symm
  let c := univ.filter fun i => e i ∈ b
  have hc (i) : i ∈ c ↔ e i ∈ b := by simp [c]
  have hs : c.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    obtain ⟨j, rfl⟩ := e.surjective i
    exact ⟨j, (hc j).mpr hi⟩
  have ht : ∃ i, i ∉ c := by
    obtain ⟨i, hi⟩ := he
    obtain ⟨j, rfl⟩ := e.surjective i
    exact ⟨j, fun h => hi ((hc j).mp h)⟩
  intro v
  apply (hb ⟨m, P ∘ e, c⟩ (critical_equiv e hp) hs ht (v ∘ e)).of_imp
  rintro x ⟨y, hy⟩
  exact ⟨y, fun i => by simpa [hc] using hy (e i)⟩

private theorem seed_layer (T : Type) [Fintype T] (hh : 2 ≤ h) {ε : ℝ} (hε : 0 < ε) (L : ℕ) :
    ∃ B : Layer T h, L ≤ Fintype.card B.U ∧ B.Rich ε := by
  let P : Bool → Finset T := fun _ => ∅
  have hp : Critical h P := by
    refine ⟨by simp, by simpa using hh, fun _ => by simp [P]; omega, ?_, ?_⟩
    · simp [P, wt]; omega
    · intro s hs ht; rw [Fintype.card_bool] at ht; omega
  obtain ⟨B, hL, hB, _⟩ := private_layer hp (singleton_nonempty true)
    ⟨false, by simp⟩ ε hε L
  exact ⟨B, hL, hB⟩

private noncomputable def cost [Fintype I] (P : I → Finset T) : ℝ :=
  Fintype.card (Layer.Carries P)

omit [Fintype T] in
private lemma cost_nonneg [Fintype I] (P : I → Finset T) : 0 ≤ cost P := by
  unfold cost; positivity

theorem simultaneous (T : Type) [Fintype T] (hh : 2 ≤ h)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (L : ℕ) :
    ∃ B : Layer T h, L ≤ Fintype.card B.U ∧ B.Rich ε ∧ Complete B ε := by
  suffices ∀ s : Finset (Tests T h), ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ B : Layer T h, L ≤ Fintype.card B.U ∧ B.Rich δ ∧ ∀ t ∈ s, Meets B δ t by
    obtain ⟨B, hL, hB, hs⟩ := this univ ε hε hε'
    exact ⟨B, hL, hB, complete_of_tests (fun t => hs t (mem_univ _))⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro δ hδ _
    obtain ⟨B, hL, hB⟩ := seed_layer T hh hδ L
    exact ⟨B, hL, hB, by simp⟩
  | @insert t s _ ih =>
    intro δ hδ hd
    by_cases ok : Critical h t.2.1 ∧ t.2.2.Nonempty ∧ (∃ i, i ∉ t.2.2)
    · let c := cost t.2.1
      let η := δ / (c + 2)
      have hc : 0 ≤ c := cost_nonneg _
      have hη : 0 < η := by unfold η; positivity
      have he : (c + 2) * η = δ := mul_div_cancel₀ _ (by positivity)
      have hη' : 2 * η ≤ δ := by nlinarith
      have hc' : c * η ≤ δ := by nlinarith
      have ha' : η ≤ δ := by linarith
      obtain ⟨B, hL, hB, hs⟩ := ih η hη (by linarith)
      obtain ⟨D, _, hD, ht⟩ := private_layer ok.1 ok.2.1 ok.2.2 η hη L
      refine ⟨B.join D, ?_, Layer.join_rich hB hD (by linarith) hη', ?_⟩
      · change L ≤ Fintype.card (B.U × D.U)
        rw [Fintype.card_prod]
        exact hL.trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)
      · intro u hu hp hn ho
        rcases mem_insert.mp hu with rfl | h
        · exact Layer.join_high (D := D) B ht hc'
        · exact Layer.join_low (B := B) D (hs u h hp hn ho) ha'
    · obtain ⟨B, hL, hB, hs⟩ := ih δ hδ hd
      refine ⟨B, hL, hB, ?_⟩
      intro u hu hp hn ho
      rcases mem_insert.mp hu with rfl | h
      · exact (ok ⟨hp, hn, ho⟩).elim
      · exact hs u h hp hn ho

end TruthMines.Results.FixedOrderBases
