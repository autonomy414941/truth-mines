module

public import TruthMines.EvenSums.Separate

/-!
# A weighted multiplicity bound for tuples of distinct messages
-/

@[expose] public section

noncomputable section

namespace TruthMines.EvenSums

open Finset Function Real
open scoped Classical

variable {A : Type} {s a b : ℕ}

def paint (u : Tuple s A) (c : A → Slots s) (x : A) :=
  if h : ∃ i, u i = x then h.choose else c x

theorem painted {u : Tuple s A} (hu : Injective u) (c : A → Slots s) :
    LeftInverse (paint u c) u := by
  intro i
  rw [paint, dite_eq_left (show ∃ j, u j = u i from ⟨i,rfl⟩)]
  exact hu (Exists.choose_spec (show ∃ j, u j = u i from ⟨i,rfl⟩))

theorem restore {u : Tuple s A} {c d : A → Slots s} (h : paint u c = paint u d)
    (e : c ∘ u = d ∘ u) : c = d := by
  funext x
  by_cases hx : ∃ i, u i = x
  · obtain ⟨i,rfl⟩ := hx
    exact congrFun e i
  simpa [paint, hx] using congrFun h x

variable [Fintype A]

def simple (s : ℕ) (f : A → Word a) := (hits s f).filter Injective

def labels (s : ℕ) : ℝ := Fintype.card (Slots s → Slots s)

def encode (g : A → Word b) (p : Tuple s A × (A → Slots s)) :=
  (delta g p.1, paint p.1 p.2, p.2 ∘ p.1)

theorem coloring {f : A → Word a} {g : A → Word b} (hc : Blocks s f g) :
    Set.InjOn (encode (s := s) g) ↑(simple s f ×ˢ univ : Finset (Tuple s A × (A → Slots s))) := by
  rintro ⟨u,c⟩ hp ⟨v,d⟩ hq he
  simp only [mem_coe, mem_product, simple, mem_filter, mem_hits, mem_univ, and_true] at hp hq
  simp only [encode, Prod.mk.injEq] at he
  obtain ⟨h1,h2,h3⟩ := he
  have h : u = v := hc.separate (painted hp.2 c)
    (by rw [h2]; exact painted hq.2 d) hp.1 hq.1 h1
  subst v
  rw [restore h2 h3]

theorem multiplicity (hs : 1 ≤ s) {f : A → Word a} {g : A → Word b} (hc : Blocks s f g)
    (w : (Fin b → Grid s) → ℝ) (hw : ∀ z, 0 ≤ w z) :
    ∑ u ∈ simple s f, w (delta g u) ≤ labels s * ∑ z, w z := by
  let _ : Nonempty (Slots s) := ⟨(true,⟨0,hs⟩)⟩
  let S := simple s f ×ˢ (univ : Finset (A → Slots s))
  let Y := (Fin b → Grid s) × (A → Slots s) × (Slots s → Slots s)
  have he := sum_le_sum_of_subset_of_nonneg
    (subset_univ (S.image (encode g)))
    (f := fun z : Y ↦ w z.1) (fun z _ _ ↦ hw z.1)
  rw [sum_image (coloring hc), sum_product, Fintype.sum_prod_type] at he
  simp only [encode, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod,
    Nat.cast_mul, ← mul_sum] at he
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr
    (Fintype.card_pos (α := A → Slots s)) : (0:ℝ) < _)
  unfold labels
  rwa [← mul_assoc]

end TruthMines.EvenSums
