module

public import TruthMines.Results.CycleBlowup.Compress

/-! Extend a coloring using the slots represented by an injective row. -/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Results.CycleBlowup


variable {V : Type} {E : V → V → Prop} {P Q : V → Prop} {a b r : ℕ}

def Paint (E : V → V → Prop) (P : V → Prop) (r : ℕ) :=
  ∃ c : V → ℕ, (∀ x, P x → c x < r) ∧
    ∀ x y, P x → P y → E x y → c x ≠ c y

theorem extend (hs : ∀ x y, E x y → E y x)
    (f : V → ℕ → ℕ) (hb : ∀ x, P x → ∀ i, i < a → f x i < b)
    (ha : ∀ x y, P x → P y → E x y → Agree a (f x) (f y))
    (stop : ∀ x, P x → ¬Q x → ∃ i, i < a ∧
      ∀ y, P y → E x y → Avoid a (f y) (f x i))
    (hr : b ≤ r) (sub : Paint E Q (a + (r-b))) : Paint E P r := by
  obtain ⟨c, hc, he⟩ := sub
  have pick : ∀ x, ∃ i, P x → ¬Q x → i < a ∧
      ∀ y, P y → E x y → Avoid a (f y) (f x i) := by
    intro x
    by_cases h : P x ∧ ¬Q x
    · obtain ⟨i, hi⟩ := stop x h.1 h.2
      exact ⟨i, fun _ _ => hi⟩
    · exact ⟨0, fun hp hq => (h ⟨hp,hq⟩).elim⟩
  choose i hi using pick
  let z x := if Q x then c x else i x
  let g x := if z x < a then f x (z x) else b + (z x - a)
  have hz : ∀ x, P x → a ≤ z x → Q x ∧ z x = c x := by
    intro x hp h
    unfold z at *
    split at h
    · rename_i hq
      exact ⟨hq, by simp [hq]⟩
    · rename_i hq
      exact (not_lt.mpr h (hi x hp hq).1).elim
  refine ⟨g, ?_, ?_⟩
  · intro x hp
    unfold g
    split
    · exact (hb x hp _ (by assumption)).trans_le hr
    · obtain ⟨hq, e⟩ := hz x hp (by omega)
      have := hc x hq
      omega
  · intro x y hp hpy hxy eq
    unfold g at eq
    split at eq <;> split at eq
    · rename_i hx hy
      by_cases qx : Q x
      · by_cases qy : Q y
        · have e := ha x y hp hpy hxy _ _ hx hy eq
          exact he x y qx qy hxy (by simpa [z, qx, qy] using e)
        · apply (hi y hpy qy).2 x hp (hs x y hxy) _ hx
          simpa [z, qy] using eq.symm
      · apply (hi x hp qx).2 y hpy hxy _ hy
        simpa [z, qx] using eq
    · have := hb x hp (z x) (by assumption)
      omega
    · have := hb y hpy (z y) (by assumption)
      omega
    · obtain ⟨qx, ex⟩ := hz x hp (by omega)
      obtain ⟨qy, ey⟩ := hz y hpy (by omega)
      exact he x y qx qy hxy (by omega)

end TruthMines.Results.CycleBlowup
