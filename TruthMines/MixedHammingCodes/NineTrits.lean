module

public import TruthMines.MixedHammingCodes.TernarySections

/-!
# Optimal codes with two bits and nine trits at distance seven

The catalogue in `experiments/mixed-code-ternary-sections` checks the
finite profile of every nineteen-word code. Fixing an optimal section,
each other single section of a new coordinate has maximum size eight.
This improves the bounds after adding a bit or a trit.
-/

@[expose] public section

namespace TruthMines.MixedHammingCodes.BinarySections

def twoBitsNineTrits : Fin 19 → Word 2 9 := ![
  (![0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (![0, 1], ![0, 0, 0, 1, 1, 1, 1, 1, 1]),
  (![0, 1], ![1, 1, 1, 0, 0, 0, 1, 1, 2]),
  (![0, 0], ![1, 1, 2, 1, 1, 2, 0, 1, 0]),
  (![0, 1], ![2, 2, 1, 0, 1, 1, 0, 2, 0]),
  (![0, 0], ![1, 2, 2, 0, 2, 1, 1, 0, 1]),
  (![0, 0], ![2, 1, 0, 2, 1, 1, 2, 0, 2]),
  (![0, 1], ![0, 2, 2, 1, 0, 2, 2, 0, 2]),
  (![0, 0], ![2, 0, 1, 1, 2, 2, 1, 2, 2]),
  (![0, 1], ![1, 0, 2, 2, 2, 0, 2, 2, 0]),
  (![1, 1], ![2, 0, 0, 0, 0, 2, 2, 2, 1]),
  (![1, 1], ![0, 0, 1, 2, 2, 1, 0, 0, 2]),
  (![1, 0], ![1, 2, 0, 1, 0, 1, 0, 2, 2]),
  (![1, 0], ![0, 1, 0, 2, 2, 0, 1, 2, 1]),
  (![1, 0], ![1, 0, 1, 1, 1, 0, 2, 0, 1]),
  (![1, 1], ![2, 2, 2, 1, 2, 0, 0, 1, 1]),
  (![1, 1], ![1, 2, 0, 2, 1, 2, 1, 0, 0]),
  (![1, 0], ![2, 0, 2, 2, 0, 1, 1, 1, 0]),
  (![1, 0], ![0, 2, 1, 0, 2, 2, 2, 1, 0])]

def oppositeEight : Fin 8 → Word 2 9 := ![
  (![1, 1], ![0, 0, 1, 1, 0, 0, 1, 2, 0]),
  (![1, 1], ![1, 1, 2, 0, 0, 1, 0, 0, 0]),
  (![0, 1], ![0, 1, 0, 0, 2, 2, 0, 2, 2]),
  (![1, 1], ![2, 1, 1, 1, 1, 2, 2, 1, 2]),
  (![0, 0], ![0, 2, 1, 2, 1, 0, 0, 1, 2]),
  (![1, 0], ![0, 0, 2, 0, 1, 2, 1, 0, 2]),
  (![1, 1], ![0, 2, 2, 2, 1, 1, 2, 2, 1]),
  (![0, 0], ![2, 1, 2, 1, 0, 0, 2, 2, 1])]

theorem twoBitsNineTrits_exists :
    Separated 7 twoBitsNineTrits ∧ Separated 7 oppositeEight ∧
    Across 7 twoBitsNineTrits oppositeEight := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Separated
    decide +kernel
  · unfold Separated
    decide +kernel
  · unfold Across
    decide +kernel

/-- Each nineteen-word code is maximal and has maximum opposite section eight. -/
def NineTritProfile : Prop :=
  ∀ x : Fin 19 → Word 2 9, Separated 7 x →
    (∀ a, ¬ ∀ i, 7 ≤ distance (x i) a) ∧
    (∃ y : Fin 8 → Word 2 9, Separated 7 y ∧ Across 7 x y) ∧
    ¬ ∃ y : Fin 9 → Word 2 9, Separated 7 y ∧ Across 7 x y

theorem twoBitsNineTrits_optimal (profile : NineTritProfile) :
    Optimal 2 9 7 19 := by
  refine ⟨⟨twoBitsNineTrits, twoBitsNineTrits_exists.1⟩, ?_⟩
  rintro m ⟨w, hw⟩
  by_contra! h
  let f (i : Fin 19) : Fin m := ⟨i.val, by omega⟩
  have sep : Separated 7 (w ∘ f) := fun i j ne =>
    hw _ _ (fun e => ne (Fin.ext (congrArg (fun a : Fin m => a.val) e)))
  apply (profile _ sep).1 (w ⟨19, h⟩)
  intro i
  exact hw (f i) _ (fun e => i.isLt.ne (congrArg (fun a : Fin m => a.val) e))

theorem threeBitsNineTrits_upper (profile : NineTritProfile) :
    ∀ m, HasCode 3 9 7 m → m ≤ 36 := by
  rintro m ⟨w, hw⟩
  have noTwenty : NoExtension 2 9 7 20 0 := by
    rintro ⟨x, _, hx, _⟩
    exact (by decide : ¬20 ≤ 19) ((twoBitsNineTrits_optimal profile).2 _ ⟨x, hx⟩)
  have noNine : NoExtension 2 9 7 19 9 := by
    rintro ⟨x, y, hx, hy, hxy, _⟩
    exact (profile x hx).2.2 ⟨y, hy, hxy⟩
  have cap (a : Fin 2) : size w 0 a ≤ 19 := by
    by_contra! h
    obtain ⟨a', ne⟩ : ∃ a' : Fin 2, a ≠ a' := by
      by_cases ha : a = 0
      · exact ⟨1, by omega⟩
      · exact ⟨0, ha⟩
    exact cut hw noTwenty 0 ne h (Nat.zero_le _)
  by_contra! h
  have bound := limit hw noNine 0 cap (by omega)
  have h₀ := bound 0
  have h₁ := bound 1
  have hs := split_size w 0
  omega

theorem twoBitsTenTrits_upper (profile : NineTritProfile) :
    ∀ m, HasCode 2 10 7 m → m ≤ 54 := by
  intro m hc
  refine Nat.le_of_lt_succ (upper_of_triples ?_ hc)
  rintro n u v hs hv hu ⟨x, y, _, hx, hy, _, hxy, _⟩
  have hn := (twoBitsNineTrits_optimal profile).2 n ⟨x, hx⟩
  have he : n = 19 := by omega
  subst n
  let f (i : Fin 9) : Fin u := ⟨i.val, by omega⟩
  apply (profile x hx).2.2
  exact ⟨y ∘ f, fun _ _ ne => hy _ _
    (fun e => ne (Fin.ext (congrArg (fun a : Fin u => a.val) e))), fun i j => hxy i (f j)⟩

theorem nineTrits_shortening (profile : NineTritProfile) :
    (∀ m, HasCode 4 9 7 m → m ≤ 72) ∧ (∀ m, HasCode 5 9 7 m → m ≤ 144) ∧
    (∀ m, HasCode 3 10 7 m → m ≤ 108) ∧ (∀ m, HasCode 4 10 7 m → m ≤ 216) := by
  have h := shorten (threeBitsNineTrits_upper profile)
  have k := shorten (twoBitsTenTrits_upper profile)
  exact ⟨h, shorten h, k, shorten k⟩

end TruthMines.MixedHammingCodes.BinarySections
