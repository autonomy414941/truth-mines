module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# A parity obstruction on a simplex

Work with augmented chains over the field of two elements. Given a chain
map $u$ on a simplex, evaluate a bilinear form on the images of both parts
of every ordered partition. A coboundary identity makes the sum zero for
large simplices. Under a disjointness hypothesis the same sum is one.
-/

@[expose] public section

namespace TruthMines.Results.MaximumDualVC.Parity

open Finset

abbrev F := ZMod 2

variable {M : Type} [AddCommGroup M] [Module F M]

theorem twice (a : M) : a + a = 0 := by
  have q : (1 : F) + 1 = 0 := by decide
  simpa [add_smul] using congrArg (fun x : F => x • a) q

/-- A bilinear form on the target chain space. -/
abbrev Form (M : Type) [AddCommGroup M] [Module F M] := M →ₗ[F] M →ₗ[F] F

variable {α : Type} [DecidableEq α]

/-- Images of boundaries of simplex faces, including the empty face. -/
def faces (u : Finset α → M) (S : Finset α) : M :=
  ∑ i ∈ S, u (S.erase i)

/-- The boundary squares to zero on the simplex. -/
theorem faces_faces (u : Finset α → M) (S : Finset α) : faces (faces u) S = 0 := by
  unfold faces
  rw [sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i, j⟩ _
    dsimp
    rw [erase_right_comm, twice]
  · rintro ⟨i, j⟩ h _ he
    exact (mem_erase.mp (mem_sigma.mp h).2).1 (congrArg Sigma.fst he)
  · rintro ⟨i, j⟩ h
    obtain ⟨hi, hj⟩ := mem_sigma.mp h
    obtain ⟨hne, hj⟩ := mem_erase.mp hj
    exact mem_sigma.mpr ⟨hj, mem_erase.mpr ⟨hne.symm, hi⟩⟩

private def pairs (T : Finset α) (b : Form M) (u w : Finset α → M) : F :=
  ∑ P ∈ T.powerset, b (u P) (w (T \ P))

/-- The two sums index the same pairs of disjoint faces missing one vertex. -/
private theorem move_vertex (T : Finset α) (b : Form M) (u w : Finset α → M) :
    pairs T b (faces u) w = pairs T b u (faces w) := by
  simp only [pairs, faces, map_sum, LinearMap.sum_apply]
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨P, i⟩ h
    obtain ⟨hP, hi⟩ := mem_sigma.mp h
    have hs := mem_powerset.mp hP
    exact mem_sigma.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans hs),
      mem_sdiff.mpr ⟨hs hi, notMem_erase _ _⟩⟩
  · rintro ⟨P, i⟩ hp ⟨Q, j⟩ hq he
    have h := congrArg (fun p : Σ _ : Finset α, α => (insert p.2 p.1, p.2)) he
    have hi : i ∈ P := (mem_sigma.mp hp).2
    have hj : j ∈ Q := (mem_sigma.mp hq).2
    simpa [insert_erase hi, insert_erase hj] using h
  · rintro ⟨P, i⟩ hp
    obtain ⟨hP, h⟩ := mem_sigma.mp hp
    obtain ⟨hi, hn⟩ := mem_sdiff.mp h
    refine ⟨⟨insert i P, i⟩, mem_sigma.mpr ⟨mem_powerset.mpr
      (insert_subset hi (mem_powerset.mp hP)), mem_insert_self ..⟩, ?_⟩
    simp [erase_insert hn]
  · rintro ⟨P, i⟩ hp
    have hi : i ∈ P := (mem_sigma.mp hp).2
    have ht := mem_powerset.mp (mem_sigma.mp hp).1 hi
    have hn : i ∉ T \ P := fun h => (mem_sdiff.mp h).2 hi
    dsimp
    rw [sdiff_erase ht, erase_insert hn]

private def adjoin (t : α) (u : Finset α → M) (P : Finset α) := u (insert t P)

private theorem pairs_insert {T : Finset α} {t : α} (ht : t ∉ T)
    (b : Form M) (u : Finset α → M) :
    pairs (insert t T) b u u =
      pairs T b (adjoin t u) u + pairs T b u (adjoin t u) := by
  have hn : ∀ P ∈ T.powerset, t ∉ P := fun _ h h' => ht (mem_powerset.mp h h')
  have hi : Set.InjOn (insert t : Finset α → Finset α) ↑T.powerset := by
    intro P hp Q hq he
    simpa [erase_insert (hn P hp), erase_insert (hn Q hq)] using
      congrArg (fun S : Finset α => S.erase t) he
  have hd : Disjoint T.powerset (T.powerset.image (insert t)) := by
    apply disjoint_left.mpr
    intro P hp h
    obtain ⟨Q, _, rfl⟩ := mem_image.mp h
    exact hn _ hp (mem_insert_self ..)
  unfold pairs
  rw [powerset_insert, sum_union hd, sum_image hi, add_comm]
  apply congrArg₂ (· + ·)
  · simp only [adjoin, insert_sdiff_insert, sdiff_insert_of_notMem ht]
  · exact sum_congr rfl fun P hp => by rw [insert_sdiff_of_notMem T (hn P hp)]; rfl

private theorem swap_pairs (T : Finset α) (b : Form M) (u w : Finset α → M) :
    pairs T b u w = ∑ P ∈ T.powerset, b (u (T \ P)) (w P) := by
  have h (P : Finset α) : T \ P ∈ T.powerset := mem_powerset.mpr sdiff_subset
  have he (P : Finset α) (hp : P ∈ T.powerset) : T \ (T \ P) = P :=
    Finset.sdiff_sdiff_eq_self (mem_powerset.mp hp)
  refine sum_bij (fun P _ => T \ P) (fun P _ => h P) ?_
    (fun P hp => ⟨T \ P, h P, he P hp⟩) ?_
  · intro P hp Q hq h'
    rw [← he P hp, ← he Q hq, h']
  · intro P hp
    rw [he P hp]

variable (B : M →ₗ[F] M) (u : Finset α → M) {S T : Finset α} {t : α}

/-- Compatibility with the augmented simplex boundary on every face of $S$. -/
def ChainMap (S : Finset α) : Prop := ∀ A ⊆ S, B (u A) = faces u A

private theorem adjoin_boundary (hu : ChainMap B u S) (ht : t ∉ T) (hs : insert t T ⊆ S)
    {P : Finset α} (hp : P ⊆ T) :
    B (adjoin t u P) = u P + faces (adjoin t u) P := by
  have hn : t ∉ P := fun h => ht (hp h)
  rw [adjoin, hu _ ((insert_subset_insert t hp).trans hs), faces, sum_insert hn,
    erase_insert hn, faces]
  exact congrArg (u P + ·) (sum_congr rfl fun i hi => by
    rw [erase_insert_of_ne (show t ≠ i by rintro rfl; exact hn hi)]; rfl)

private theorem boundary_sum (hu : ChainMap B u S) (ht : t ∉ T) (hs : insert t T ⊆ S)
    (b : Form M) (w : Finset α → M) :
    (∑ P ∈ T.powerset, (b (B (adjoin t u P)) (w (T \ P)) +
      b (adjoin t u P) (B (w (T \ P))))) =
      pairs T b u w + ∑ P ∈ T.powerset, b (adjoin t u P)
        (faces w (T \ P) + B (w (T \ P))) := by
  rw [sum_add_distrib]
  have h :
      (∑ P ∈ T.powerset, b (B (adjoin t u P)) (w (T \ P))) =
        pairs T b u w + pairs T b (faces (adjoin t u)) w := by
    unfold pairs
    rw [← sum_add_distrib]
    refine sum_congr rfl fun P hp => ?_
    rw [adjoin_boundary B u hu ht hs (mem_powerset.mp hp), map_add, LinearMap.add_apply]
  rw [h, move_vertex, add_assoc]
  simp only [pairs, map_add, sum_add_distrib]

/-- A recursion for forms on images of disjoint faces contradicts a dimension
bound once the number of vertices exceeds $2d+1$. -/
theorem obstruction (hu : ChainMap B u S) (b : ℕ → Form M) (h0 : b 0 (u ∅) (u ∅) = 1)
    (hb : ∀ k P Q, P ⊆ S → Q ⊆ S → Disjoint P Q →
      b (k + 1) (u P) (u Q) + b (k + 1) (u Q) (u P) =
        b k (B (u P)) (u Q) + b k (u P) (B (u Q)))
    {d : ℕ} (hd : ∀ A ⊆ S, d + 1 < A.card → u A = 0) : S.card ≤ 2 * d + 1 := by
  have hone (W : Finset α) (hw : W ⊆ S) : pairs W (b W.card) u u = 1 := by
    induction W using Finset.induction_on with
    | empty => simpa [pairs] using h0
    | @insert t T ht ih =>
      have hts := (subset_insert t T).trans hw
      rw [card_insert_of_notMem ht, pairs_insert ht, swap_pairs T _ u (adjoin t u)]
      change (∑ P ∈ T.powerset, _) + _ = _
      rw [← sum_add_distrib]
      trans ∑ P ∈ T.powerset, (b T.card (B (adjoin t u P)) (u (T \ P)) +
        b T.card (adjoin t u P) (B (u (T \ P))))
      · apply sum_congr rfl
        intro P hp
        have hP := mem_powerset.mp hp
        exact hb T.card (insert t P) (T \ P) ((insert_subset_insert t hP).trans hw)
          (sdiff_subset.trans hts) (disjoint_left.mpr fun i hi hi' =>
            (mem_insert.mp hi).elim (fun h => ht (h ▸ (mem_sdiff.mp hi').1))
              (mem_sdiff.mp hi').2)
      · rw [boundary_sum B u hu ht hw, ih hts]
        have hz : ∀ P ∈ T.powerset, faces u (T \ P) + B (u (T \ P)) = 0 :=
          fun _ _ => by rw [hu _ (sdiff_subset.trans hts), twice]
        rw [sum_eq_zero (fun P hp => by rw [hz P hp, map_zero]), add_zero]
  by_contra! hbig
  obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < S.card)
  let T := S.erase t
  have hn : t ∉ T := notMem_erase _ _
  have hs : insert t T ⊆ S := (insert_erase ht).subset
  have hcard : T.card = S.card - 1 := card_erase_of_mem ht
  let c := b S.card
  have hz : pairs (insert t T) c u u = 0 := by
    rw [pairs_insert hn]
    have he := boundary_sum B u hu hn hs c (adjoin t u)
    have hsum : (∑ P ∈ T.powerset, (c (B (adjoin t u P)) (adjoin t u (T \ P)) +
        c (adjoin t u P) (B (adjoin t u (T \ P))))) = 0 := by
      apply sum_eq_zero
      intro P hp
      have hP := mem_powerset.mp hp
      have hn₁ : t ∉ P := fun h => hn (hP h)
      have hn₂ : t ∉ T \ P := fun h => hn (mem_sdiff.mp h).1
      have hc := card_sdiff_add_card_eq_card hP
      have hz (Q : Finset α) (hq : Q ⊆ T) (hnq : t ∉ Q) (hl : d < Q.card) :
          adjoin t u Q = 0 := hd _ ((insert_subset_insert t hq).trans hs)
            (by rw [card_insert_of_notMem hnq]; omega)
      by_cases hl : d < P.card
      · simp [hz P hP hn₁ hl]
      · simp [hz _ sdiff_subset hn₂ (by omega)]
    rw [he] at hsum
    rw [add_comm]
    refine Eq.trans (congrArg (pairs T c u (adjoin t u) + ·) ?_) hsum
    apply sum_congr rfl
    intro P _
    rw [adjoin_boundary B u hu hn hs sdiff_subset, add_left_comm, twice, add_zero]
  have h1 : pairs (insert t T) c u u = 1 := by
    unfold T c
    rw [insert_erase ht]
    exact hone S Subset.rfl
  exact (by decide : (0 : F) ≠ 1) (hz.symm.trans h1)

end TruthMines.Results.MaximumDualVC.Parity
