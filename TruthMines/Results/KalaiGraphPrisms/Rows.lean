module

public import TruthMines.Results.KalaiGraphPrisms.Patterns

/-!
# Labels for the two height layers

A missing row signals a cap. Each row specifies its own tight equations and
some extra zeros. The active coordinates of the other layer are automatically
zero on this one.
-/

@[expose] public section

namespace TruthMines.Results.KalaiGraphPrisms

variable {V : Type*}

@[ext] structure Row (V : Type*) where
  shape : Shape V
  extra : Set V

namespace Row

variable (G : SimpleGraph V)

def support : Option (Row V) → Set V
  | none => ∅
  | some a => a.shape.active

/-- An extra zero must be detectable on its own layer. On a two-layer face
we can force it using a tight edge on the opposite layer. -/
structure Valid (a : Row V) (b : Option (Row V)) : Prop where
  valid : a.shape.Valid G
  disjoint : Disjoint a.shape.active (support b ∪ a.extra)
  separate : Disjoint a.extra (support b)
  ordinary : a.extra.Nonempty → a.shape = standard G a.shape.active
  free : ∀ i ∈ a.extra, ¬ Blocked G a.shape.active i
  force : ∀ r, b = some r → ∀ i ∈ a.extra, Blocked G r.shape.active i

def trace (a b : Option (Row V)) : Set (V → ℝ) :=
  match a with
  | none => ∅
  | some r => r.shape.layer G (support b ∪ r.extra)

def Admissible (a b : Option (Row V)) : Prop := ∀ r, a = some r → r.Valid G b

variable {G} {a a' b b' : Option (Row V)}

theorem trace_nonempty {r : Row V} (hr : r.Valid G b) :
    (trace G (some r) b).Nonempty := by
  obtain ⟨x, hx, -⟩ := hr.valid.realize hr.disjoint
  exact ⟨x, hx⟩

theorem trace_feasible (a b : Option (Row V)) : trace G a b ⊆ fractionalStable G := by
  cases a with
  | none => exact Set.empty_subset _
  | some r => exact fun _ hx => hx.1

theorem support_eq (h : Admissible G a b) (h' : Admissible G a' b')
    (he : trace G a b = trace G a' b') : support a = support a' := by
  cases a with
  | none =>
    cases a' with
    | none => rfl
    | some r' => exact ((trace_nonempty (h' r' rfl)).ne_empty he.symm).elim
  | some r =>
    cases a' with
    | none => exact ((trace_nonempty (h r rfl)).ne_empty he).elim
    | some r' =>
      have hr := h r rfl
      have hr' := h' r' rfl
      exact congrArg Shape.active (Shape.eq_of_layer_eq
        hr.valid hr'.valid hr.disjoint hr'.disjoint he)

private theorem extra_subset {r r' : Row V} (hr : r.Valid G b) (hr' : r'.Valid G b')
    (hs : r.shape = r'.shape) (hb : support b = support b')
    (he : trace G (some r) b = trace G (some r') b') : r.extra ⊆ r'.extra := by
  intro i hi
  by_contra hn
  have hstd : r'.shape = standard G r.shape.active := hs.symm.trans (hr.ordinary ⟨i, hi⟩)
  have hz : i ∉ support b' ∪ r'.extra := by
    rw [← hb]
    exact fun h => h.elim (Set.disjoint_left.mp hr.separate hi) hn
  have hd : Disjoint r.shape.active (support b' ∪ r'.extra) := hs.symm ▸ hr'.disjoint
  obtain ⟨x, hx, hpos⟩ := standard_positive hd hz (hr.free i hi)
  have hx' : x ∈ trace G (some r') b' := by
    change x ∈ r'.shape.layer G _
    rwa [hstd]
  rw [← he] at hx'
  exact hpos.ne' (hx'.2.2 i (Or.inr hi))

theorem eq_of_trace_eq (h : Admissible G a b) (h' : Admissible G a' b')
    (he : trace G a b = trace G a' b') (hb : support b = support b') : a = a' := by
  cases a with
  | none =>
    cases a' with
    | none => rfl
    | some r' => exact ((trace_nonempty (h' r' rfl)).ne_empty he.symm).elim
  | some r =>
    cases a' with
    | none => exact ((trace_nonempty (h r rfl)).ne_empty he).elim
    | some r' =>
      have hr := h r rfl
      have hr' := h' r' rfl
      have hs := Shape.eq_of_layer_eq hr.valid hr'.valid hr.disjoint hr'.disjoint he
      have hx := Set.Subset.antisymm (extra_subset hr hr' hs hb he)
        (extra_subset hr' hr hs.symm hb.symm he.symm)
      exact congrArg some (Row.ext hs hx)

end Row

/-- The order distinguishes the top and bottom copies of the base. -/
structure Label (V : Type*) where
  top : Option (Row V)
  bot : Option (Row V)

namespace Label

variable (G : SimpleGraph V) (l : Label V)

structure Valid : Prop where
  top : Row.Admissible G l.top l.bot
  bot : Row.Admissible G l.bot l.top
  present : l.top ≠ none ∨ l.bot ≠ none

def swap : Label V := ⟨l.bot, l.top⟩

theorem Valid.swap {G : SimpleGraph V} {l : Label V} (h : l.Valid G) : l.swap.Valid G :=
  ⟨h.bot, h.top, h.present.symm⟩

/-- We compare faces only on the two copies of the base. -/
def RealizedBy (F : Set (ℝ × (V → ℝ))) : Prop :=
  (∀ x ∈ fractionalStable G, (1,x) ∈ F ↔ x ∈ Row.trace G l.top l.bot) ∧
  (∀ x ∈ fractionalStable G, (-1,-x) ∈ F ↔ x ∈ Row.trace G l.bot l.top)

theorem eq_of_realizedBy {G : SimpleGraph V} {l l' : Label V}
    {F : Set (ℝ × (V → ℝ))} (h : l.Valid G) (h' : l'.Valid G)
    (hr : l.RealizedBy G F) (hr' : l'.RealizedBy G F) : l = l' := by
  have ht : Row.trace G l.top l.bot = Row.trace G l'.top l'.bot := by
    ext x
    by_cases hx : x ∈ fractionalStable G
    · exact (hr.1 x hx).symm.trans (hr'.1 x hx)
    exact iff_of_false (fun he => hx (Row.trace_feasible _ _ he))
      (fun he => hx (Row.trace_feasible _ _ he))
  have hb : Row.trace G l.bot l.top = Row.trace G l'.bot l'.top := by
    ext x
    by_cases hx : x ∈ fractionalStable G
    · exact (hr.2 x hx).symm.trans (hr'.2 x hx)
    exact iff_of_false (fun he => hx (Row.trace_feasible _ _ he))
      (fun he => hx (Row.trace_feasible _ _ he))
  have he₁ := Row.eq_of_trace_eq h.top h'.top ht (Row.support_eq h.bot h'.bot hb)
  have he₂ := Row.eq_of_trace_eq h.bot h'.bot hb (Row.support_eq h.top h'.top ht)
  cases l
  cases l'
  exact congrArg₂ Label.mk he₁ he₂

end Label

end TruthMines.Results.KalaiGraphPrisms
