import TruthMines.SubcubicSynchronization.Balanced

/-!
# Short tests for exact preservation

For a nonconstant real function on the states, differences of short
pullbacks span the differences of arbitrary pullbacks. In particular
a mass of nonzero total cannot give exactly the same expectation to all
short pullbacks in a strongly connected synchronizing automaton. This
is the column version of the short-word span argument, with no
injectivity assumption on the words or rationality assumption on the
masses.
-/

open Matrix Finset TruthMines.CernyCubicResetBound

namespace TruthMines.SubcubicSynchronization

variable {Q α : Type*} [Fintype Q] {A : Automaton Q α}

/-- Pull a real test function back through the action of a word. -/
noncomputable def testMap (A : Automaton Q α) (w : List α) : (Q → ℝ) →ₗ[ℝ] (Q → ℝ) where
  toFun f x := f (A.eval x w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype Q] in
@[simp] lemma testMap_apply (A : Automaton Q α) (w : List α) (f : Q → ℝ) (x : Q) :
    testMap A w f x = f (A.eval x w) := rfl

private lemma tests_span (A : Automaton Q α) (f : Q → ℝ) (w : List α) :
    testMap A w f - f ∈ Submodule.span ℝ
      {z | ∃ v : List α, v.length ≤ Fintype.card Q ∧ z = testMap A v f - f} := by
  let V (t : ℕ) := Submodule.span ℝ
    {z | ∃ v : List α, v.length ≤ t ∧ z = testMap A v f - f}
  have mono : Monotone V := by
    intro i j h
    apply Submodule.span_mono
    rintro z ⟨v, hv, he⟩
    exact ⟨v, hv.trans h, he⟩
  have hex : ∃ t ≤ Fintype.card Q, V (t+1) = V t := by
    by_contra! h
    have grow (t) (ht : t ≤ Fintype.card Q + 1) : t ≤ Module.finrank ℝ (V t) := by
      induction t with
      | zero => omega
      | succ t ih =>
        have hlt : V t < V (t+1) :=
          lt_of_le_of_ne (mono (Nat.le_succ t)) (h t (by omega)).symm
        exact (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt hlt)
    have h₁ := grow _ le_rfl
    have h₂ := (V (Fintype.card Q + 1)).finrank_le
    rw [Module.finrank_pi] at h₂
    omega
  obtain ⟨t, ht, he⟩ := hex
  have append (a : α) (u : List α) :
      testMap A [a] (testMap A u f - f) =
        (testMap A (a::u) f - f) - (testMap A [a] f - f) := by
    ext x
    simp
  have inv (a : α) (z : Q → ℝ) (hz : z ∈ V t) : testMap A [a] z ∈ V t := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨u, hu, rfl⟩
      rw [append, ← he]
      exact sub_mem (Submodule.subset_span ⟨a::u, by simpa, rfl⟩)
        (Submodule.subset_span ⟨[a], by simp, rfl⟩)
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact add_mem hx hy
    · intro c x _ hx
      rw [map_smul]
      exact Submodule.smul_mem _ c hx
  apply mono ht
  induction w with
  | nil =>
    have hz : testMap A [] f = f := rfl
    simp [hz]
  | cons a u ih =>
    have hi := inv a _ ih
    rw [append] at hi
    have hm : testMap A [a] f - f ∈ V t := by
      rw [← he]
      exact Submodule.subset_span ⟨[a], by simp, rfl⟩
    simpa using add_mem hi hm

/-- A nonzero total mass detects a change in any nonconstant observable
within at most `n` steps. Compare Gu's short-word lemma for counting
the states of a subset that hit another subset. -/
theorem short_test (hc : A.IsStronglyConnected) (hs : A.IsSynchronizing)
    (p f : Q → ℝ) (hp : total p ≠ 0) {x y : Q} (hf : f x ≠ f y) :
    ∃ u : List α, u.length ≤ Fintype.card Q ∧ p ⬝ᵥ testMap A u f ≠ p ⬝ᵥ f := by
  by_contra! h
  have ht (w) : p ⬝ᵥ testMap A w f = p ⬝ᵥ f := by
    suffices he : p ⬝ᵥ (testMap A w f - f) = 0 by
      rwa [dotProduct_sub, sub_eq_zero] at he
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (tests_span A f w)
    · rintro _ ⟨v, hv, rfl⟩
      rw [dotProduct_sub, h v hv, sub_self]
    · simp
    · intro a b _ _ ha hb
      rw [dotProduct_add, ha, hb, add_zero]
    · intro c a _ ha
      rw [dotProduct_smul, ha, smul_zero]
  obtain ⟨w, q, hw⟩ := hs
  have he (z : Q) : total p * f z = p ⬝ᵥ f := by
    obtain ⟨v, hv⟩ := hc q z
    simpa [dotProduct, total, hw, hv, ← Finset.sum_mul] using ht (w ++ v)
  exact hf (mul_left_cancel₀ hp ((he x).trans (he y).symm))


variable [DecidableEq Q]

/-- For each fixed nonempty proper subset, a short word changes its
preimage cardinality. -/
theorem short_preimage (hc : A.IsStronglyConnected) (hs : A.IsSynchronizing)
    (B : Finset Q) {x y : Q} (hx : x ∈ B) (hy : y ∉ B) :
    ∃ u : List α, u.length ≤ Fintype.card Q ∧ #(A.preimage B u) ≠ #B := by
  let f (z : Q) : ℝ := if z ∈ B then 1 else 0
  have hn : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨x⟩
  have hp : total (fun _ : Q => 1) ≠ 0 := by simp [total, hn.ne']
  have hf : f x ≠ f y := by simp [f, hx, hy]
  obtain ⟨v, hv, he⟩ := short_test hc hs _ _ hp hf
  refine ⟨v, hv, ?_⟩
  intro h
  apply he
  simpa [dotProduct, f, sum_boole, Automaton.preimage] using
    (congrArg Nat.cast h : (↑(#(A.preimage B v)) : ℝ) = #B)

/-- A state can be missed, or can receive at least two inputs, within
`n` letters. -/
theorem miss_or_double (hc : A.IsStronglyConnected) (hs : A.IsSynchronizing)
    (hn : 1 < Fintype.card Q) (x : Q) :
    ∃ u : List α, u.length ≤ Fintype.card Q ∧
      (A.preimage {x} u = ∅ ∨ ∃ a b, a ≠ b ∧ A.eval a u = x ∧ A.eval b u = x) := by
  have : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨u, hu, he⟩ := short_preimage hc hs {x} (mem_singleton_self x)
    (show y ∉ ({x} : Finset Q) by simpa)
  refine ⟨u, hu, ?_⟩
  rw [card_singleton] at he
  by_cases h : A.preimage {x} u = ∅
  · exact Or.inl h
  · have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp
      (show 1 < #(A.preimage {x} u) by omega)
    exact Or.inr ⟨a, b, hab, mem_singleton.mp (A.mem_preimage.mp ha),
      mem_singleton.mp (A.mem_preimage.mp hb)⟩

end TruthMines.SubcubicSynchronization
