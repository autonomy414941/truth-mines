module

public import TruthMines.Results.CyclicTripleBasis.StackDifferences
public import TruthMines.Results.CyclicTripleBasis.Nonlinear

/-! # A single cyclic quotient meeting every constraint -/

@[expose] public section

namespace TruthMines.Results.CyclicTripleBasis

variable {T : Type}

namespace Block

variable {B D : Block T} {δ ε : ℝ}

lemma join_rich (hB : B.Rich δ) (hD : D.Rich δ) (hd : δ ≤ 1) (he : 2 * δ ≤ ε) :
    (B.join D).Rich ε := by
  intro i j k hij hik hjk
  have H := hB i j k hij hik hjk
  have F := hD i j k hij hik hjk
  have h : 0 ≤ 1 - δ := sub_nonneg.mpr hd
  change (1 - ε) * ((B.q * D.q : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul]
  calc
    _ ≤ (1 - δ) ^ 2 * (B.q * D.q : ℝ) := by
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg δ]) (by positivity)
    _ = (1 - δ) * B.q * ((1 - δ) * D.q) := by ring
    _ ≤ (sumCount B.A i j k : ℝ) * sumCount D.A i j k := by
      exact mul_le_mul H F (by positivity) (by positivity)
    _ ≤ _ := by exact_mod_cast B.join_sums D i j k

lemma join_left (D : Block T) {t : Test T} (h : B.Small δ t) (he : δ ≤ ε) :
    (B.join D).Small ε t := by
  cases t with
  | inl p =>
    unfold Small at h ⊢
    apply (Nat.cast_le.mpr (B.low_overlap D _ _ _)).trans
    change _ ≤ ε * ((B.q * D.q : ℕ) : ℝ)
    rw [Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.trans (by gcongr)) (by positivity)
  | inr p =>
    unfold Small at h ⊢
    apply (Nat.cast_le.mpr (B.low_concurrence D _)).trans
    change _ ≤ ε * ((B.q * D.q : ℕ) : ℝ) ^ 2
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.trans (by gcongr)) (by positivity)

lemma join_right (B : Block T) {t : Test T} (h : D.Small δ t)
    (hd : 0 < δ) (he : 16 * δ ≤ ε) : (B.join D).Small ε t := by
  cases t with
  | inl p =>
    unfold Small at h ⊢
    apply (Nat.cast_le.mpr (B.high_overlap D _ _ _)).trans
    change _ ≤ ε * ((B.q * D.q : ℕ) : ℝ)
    push_cast
    calc
      _ ≤ δ * D.q * (4 * B.q : ℝ) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = 4 * δ * (B.q * D.q : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  | inr p =>
    unfold Small at h ⊢
    apply (Nat.cast_le.mpr (B.high_concurrence D _)).trans
    change _ ≤ ε * ((B.q * D.q : ℕ) : ℝ) ^ 2
    push_cast
    calc
      _ ≤ δ * (D.q : ℝ) ^ 2 * (4 * B.q : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = 16 * δ * (B.q * D.q : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)

end Block

variable [Fintype T]

theorem simultaneous [Nontrivial T] {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (L : ℕ) :
    ∃ B : Block T, L ≤ Fintype.card B.U ∧ B.Rich ε ∧ ∀ t, B.Small ε t := by
  classical
  suffices ∀ s : Finset (Test T), ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ B : Block T, L ≤ Fintype.card B.U ∧ B.Rich δ ∧ ∀ t ∈ s, B.Small δ t by
    obtain ⟨B, hL, hB, hs⟩ := this Finset.univ ε hε hε'
    exact ⟨B, hL, hB, fun t => hs t (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro δ hδ _
    obtain ⟨i, w, hi⟩ := exists_pair_ne T
    obtain ⟨B, hL, hB, _⟩ := feasible_flat i w hi δ hδ L
    exact ⟨B, hL, hB, by simp⟩
  | @insert t s _ ih =>
    intro δ hδ hd
    have hu : 0 < δ / 16 := by positivity
    obtain ⟨B, hL, hB, hs⟩ := ih (δ / 16) hu (by linarith)
    obtain ⟨D, _, hD, ht⟩ := feasible t (δ / 16) hu L
    refine ⟨B.join D, ?_, Block.join_rich hB hD (by linarith) (by linarith), ?_⟩
    · change L ≤ Fintype.card (B.U × D.U)
      rw [Fintype.card_prod]
      exact hL.trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)
    · intro u h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact Block.join_right B ht hu (by linarith)
      · exact Block.join_left D (hs u h) (by linarith)

end TruthMines.Results.CyclicTripleBasis
