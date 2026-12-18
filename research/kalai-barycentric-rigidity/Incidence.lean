/-- Two surjective coordinate labellings on the same facet set, with
the same coordinate fibres, give a unique coordinate bijection. -/
theorem incidence_bijection {F A B : Type}
    (a : F → A) (b : F → B)
    (sa : ∀ x, ∃ f, a f = x) (sb : ∀ y, ∃ f, b f = y)
    (same : ∀ f g, a f = a g ↔ b f = b g) :
    ∃ e : A → B, (∀ f, e (a f) = b f) ∧
      (∀ x y, e x = e y → x = y) ∧
      (∀ y, ∃ x, e x = y) ∧
      (∀ e' : A → B, (∀ f, e' (a f) = b f) → ∀ x, e' x = e x) := by
  classical
  let lift (x : A) : F := Classical.choose (sa x)
  have hl (x : A) : a (lift x) = x := Classical.choose_spec (sa x)
  let e (x : A) : B := b (lift x)
  have h (f : F) : e (a f) = b f :=
    (same (lift (a f)) f).mp (hl (a f))
  refine ⟨e, h, ?_, ?_, ?_⟩
  · intro x y eq
    exact (hl x).symm.trans (((same (lift x) (lift y)).mpr eq).trans (hl y))
  · intro y
    obtain ⟨f, hf⟩ := sb y
    exact ⟨a f, (h f).trans hf⟩
  · intro e' he x
    exact (congrArg e' (hl x).symm).trans (he (lift x))
