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

/-- Walks in the facet graph after deleting a fixed edge colour. -/
inductive FibreWalk {F : Type} (adj : F → F → Prop) : F → F → Prop
  | refl (f : F) : FibreWalk adj f f
  | cons {f g h : F} : adj f g → FibreWalk adj g h → FibreWalk adj f h

theorem FibreWalk.invariant {F A : Type} {adj : F → F → Prop}
    (a : F → A) (edge : ∀ f g, adj f g → a f = a g)
    {f g : F} (w : FibreWalk adj f g) : a f = a g := by
  induction w with
  | refl => rfl
  | cons e _ ih => exact (edge _ _ e).trans ih

/-- If precisely the coordinate-preserving steps are retained and each
coordinate fibre is connected, graph reachability recovers the fibre.
Applying this twice eliminates all coordinate choices in the vertex map. -/
theorem incidence_from_deleted_colour {F A B : Type}
    (adj : F → F → Prop) (a : F → A) (b : F → B)
    (sa : ∀ x, ∃ f, a f = x) (sb : ∀ y, ∃ f, b f = y)
    (ea : ∀ f g, adj f g → a f = a g)
    (eb : ∀ f g, adj f g → b f = b g)
    (ca : ∀ f g, a f = a g → FibreWalk adj f g)
    (cb : ∀ f g, b f = b g → FibreWalk adj f g) :
    ∃ e : A → B, (∀ f, e (a f) = b f) ∧
      (∀ x y, e x = e y → x = y) ∧
      (∀ y, ∃ x, e x = y) ∧
      (∀ e' : A → B, (∀ f, e' (a f) = b f) → ∀ x, e' x = e x) :=
  incidence_bijection a b sa sb (fun f g => ⟨
    fun h => FibreWalk.invariant b eb (ca f g h),
    fun h => FibreWalk.invariant a ea (cb f g h)⟩)
