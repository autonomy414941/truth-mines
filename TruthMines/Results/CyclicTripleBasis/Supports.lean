module

public import TruthMines.Results.CyclicTripleBasis.Simultaneous

/-! # Supports of the lower-dimensional collision events -/

@[expose] public section

namespace TruthMines.Results.CyclicTripleBasis

variable {T : Type}

private lemma common_partner {U G : Type} [AddCommGroup G] (A : T → U → G)
    {p : T × T} {w : T} (hw : Has p w) (hp : p.1 ≠ p.2) :
    ∃ i, i ≠ w ∧ ∀ x, ∃ a b, pairSum A p x = A i a + A w b := by
  rcases hw with rfl | rfl
  · exact ⟨p.2, hp.symm, fun x => ⟨x.2, x.1, add_comm _ _⟩⟩
  · exact ⟨p.1, hp, fun x => ⟨x.1, x.2, rfl⟩⟩

namespace Block

variable {B : Block T} {ε : ℝ}

/-- The shared label gives two terms with opposite signs in the difference. -/
theorem common_small (hB : ∀ t, B.Small ε t) {p q : T × T}
    (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) (h : ¬ Apart p q) :
    ∃ S : Finset (ZMod B.q), (S.card : ℝ) ≤ ε * B.q ∧
      ∀ x y, pairSum B.A p x - pairSum B.A q y ∈ S := by
  unfold Apart at h
  push Not at h
  obtain ⟨w, hw, hw', _⟩ := h
  obtain ⟨i, hi, fi⟩ := common_partner B.A hw hp
  obtain ⟨j, hj, fj⟩ := common_partner B.A hw' hq
  refine ⟨outputs (overlap B.A i j w), hB (.inl ⟨(i, j, w), hi, hj⟩), ?_⟩
  intro x y
  obtain ⟨a, b, hab⟩ := fi x
  obtain ⟨c, d, hcd⟩ := fj y
  rw [hab, hcd, add_sub_add_comm]
  exact mem_outputs.mpr ⟨(a, c, b, d), rfl⟩

/-- A signed sum of three sets lies in a translate of one of the tested
four-term supports. The negative label can coincide with a positive one. -/
theorem signed_small (hB : ∀ t, B.Small ε t) {p : T × T} (hp : p.1 ≠ p.2) (i : T) :
    ∃ S : Finset (ZMod B.q), (S.card : ℝ) ≤ ε * B.q ∧
      ∀ x y, pairSum B.A p x - B.A i y ∈ S := by
  classical
  obtain ⟨u⟩ := B.nonempty
  have H (a b w : T) (ha : a ≠ w) (hb : b ≠ w) (z : ZMod B.q) :
      (((outputs (overlap B.A a b w)).image (· + z)).card : ℝ) ≤ ε * B.q :=
    (Nat.cast_le.mpr Finset.card_image_le).trans (hB (.inl ⟨(a, b, w), ha, hb⟩))
  by_cases hi : i = p.2
  · subst i
    refine ⟨_, H _ _ _ hp hp (B.A p.1 u), ?_⟩
    intro x y
    refine Finset.mem_image.mpr ⟨_, mem_outputs.mpr ⟨(x.1, u, x.2, y), rfl⟩, ?_⟩
    unfold overlap pairSum
    dsimp
    abel
  · refine ⟨_, H _ _ _ hp hi (B.A p.2 u), ?_⟩
    intro x y
    refine Finset.mem_image.mpr ⟨_, mem_outputs.mpr ⟨(x.1, y, x.2, u), rfl⟩, ?_⟩
    unfold overlap pairSum
    dsimp
    abel

theorem pair_small (B : Block T) (hsize : 1 ≤ ε * Fintype.card B.U) (p : T × T) :
    ((outputs (pairSum B.A p)).card : ℝ) ≤ ε * B.q := by
  have h : (0 : ℝ) < Fintype.card B.U := by exact_mod_cast (Fintype.card_pos (α := B.U))
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_left (zero_le_one.trans hsize) h
  apply (Nat.cast_le.mpr (card_outputs_le _)).trans
  rw [Fintype.card_prod, Nat.cast_mul]
  calc
    _ ≤ ε * Fintype.card B.U * (Fintype.card B.U * Fintype.card B.U : ℝ) :=
      le_mul_of_one_le_left (by positivity) hsize
    _ = ε * (Fintype.card B.U : ℝ) ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast B.size) hε

end Block

end TruthMines.Results.CyclicTripleBasis
