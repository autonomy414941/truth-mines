module

public import TruthMines.Results.ZarankiewiczExtremalBounds.IncidenceCuts

/-!
# Upper bounds for square orders 33 through 39

Each list certifies the impossibility of weight at least `6n + E`. Entries
give `(A, B, C, F, L, U, R, w)` in the order used by `IncidenceCut`. The initial
cuts with `B = L = U = R = w = 0` are ordered-pair tangents.
-/

@[expose] public section

namespace TruthMines.Results.ZarankiewiczExtremalBounds

/-- Every rectangle-free `33 × 33` matrix has at most `198` ones. -/
theorem zarankiewicz_33_incidence : ZarankiewiczRectangleFreeUpper 33 198 :=
  IncidenceCut.upper (n := 33) (k := 6) (E := 1) (by decide) (by decide)
    [⟨2, 0, 1, 2, 0, 0, 0, 0⟩,
     ⟨4, 0, 1, 6, 0, 0, 0, 0⟩,
     ⟨8, 0, 1, 20, 0, 0, 0, 0⟩,
     ⟨0, 1, 2, 0, 1, 0, 0, 27⟩,
     ⟨6, 6, 3, 6, 16, 6, 0, 178⟩,
     ⟨6, 6, 3, 6, 16, 6, 0, 110⟩,
     ⟨0, 3, 1, 0, 7, 0, 0, 42⟩,
     ⟨2, 3, 1, 2, 9, 2, 0, 42⟩,
     ⟨2, 3, 1, 2, 9, 2, 0, 35⟩,
     ⟨0, 3, 1, 0, 7, 0, 0, 28⟩,
     ⟨0, 2, 1, 0, 4, 0, 0, 12⟩,
     ⟨0, 1, 0, 0, 5, 0, 0, 5⟩] rfl

/-- Every rectangle-free `34 × 34` matrix has at most `206` ones. -/
theorem zarankiewicz_34_incidence : ZarankiewiczRectangleFreeUpper 34 206 :=
  IncidenceCut.upper (n := 34) (k := 6) (E := 3) (by decide) (by decide)
    [⟨2, 0, 1, 2, 0, 0, 0, 0⟩,
     ⟨4, 0, 1, 6, 0, 0, 0, 0⟩,
     ⟨6, 0, 1, 12, 0, 0, 0, 0⟩,
     ⟨8, 0, 1, 20, 0, 0, 0, 0⟩,
     ⟨0, 1, 2, 0, 1, 0, 0, 28⟩,
     ⟨6, 6, 3, 6, 16, 6, 0, 194⟩,
     ⟨6, 6, 3, 6, 16, 6, 0, 132⟩,
     ⟨0, 1, 2, 0, 1, 0, 0, 12⟩,
     ⟨18, 9, 6, 24, 25, 15, 0, 120⟩,
     ⟨6, 6, 3, 6, 16, 6, 0, 88⟩,
     ⟨2, 3, 1, 2, 9, 2, 0, 42⟩,
     ⟨0, 5, 1, 0, 14, 0, 0, 70⟩,
     ⟨0, 1, 0, 0, 5, 0, 0, 20⟩] rfl

/-- Every rectangle-free `35 × 35` matrix has at most `214` ones. -/
theorem zarankiewicz_35_incidence : ZarankiewiczRectangleFreeUpper 35 214 :=
  IncidenceCut.upper (n := 35) (k := 6) (E := 5) (by decide) (by decide)
    [⟨2, 0, 1, 2, 0, 0, 0, 0⟩,
     ⟨4, 0, 1, 6, 0, 0, 0, 0⟩,
     ⟨8, 0, 1, 20, 0, 0, 0, 0⟩,
     ⟨0, 1, 2, 0, 1, 0, 0, 29⟩,
     ⟨6, 6, 3, 6, 16, 6, 0, 210⟩,
     ⟨4, 1, 1, 6, 3, 2, 0, 20⟩,
     ⟨6, 6, 3, 6, 16, 6, 0, 128⟩,
     ⟨0, 2, 1, 0, 4, 0, 0, 44⟩,
     ⟨6, 6, 3, 6, 16, 6, 0, 116⟩,
     ⟨4, 1, 1, 6, 3, 2, 0, 13⟩,
     ⟨4, 2, 1, 6, 7, 4, 0, 30⟩,
     ⟨2, 2, 1, 2, 7, 2, 1, 45⟩,
     ⟨2, 2, 1, 2, 7, 2, 1, 40⟩,
     ⟨2, 6, 1, 2, 21, 2, 0, 114⟩] rfl

/-- Every rectangle-free `36 × 36` matrix has at most `224` ones. -/
theorem zarankiewicz_36_incidence : ZarankiewiczRectangleFreeUpper 36 224 :=
  IncidenceCut.upper (n := 36) (k := 6) (E := 9) (by decide) (by decide)
    [⟨2, 0, 1, 2, 0, 0, 0, 0⟩,
     ⟨4, 0, 1, 6, 0, 0, 0, 0⟩,
     ⟨6, 0, 1, 12, 0, 0, 0, 0⟩,
     ⟨8, 0, 1, 20, 0, 0, 0, 0⟩,
     ⟨0, 2, 2, 0, 3, 0, 0, 90⟩,
     ⟨6, 6, 3, 6, 16, 6, 0, 234⟩,
     ⟨4, 2, 1, 6, 7, 4, 0, 61⟩,
     ⟨4, 2, 1, 6, 7, 4, 0, 48⟩,
     ⟨2, 3, 1, 2, 9, 2, 0, 78⟩,
     ⟨4, 2, 1, 6, 7, 4, 0, 33⟩,
     ⟨3, 3, 1, 4, 10, 4, 0, 54⟩] rfl

/-- Every rectangle-free `37 × 37` matrix has at most `233` ones. -/
theorem zarankiewicz_37_incidence : ZarankiewiczRectangleFreeUpper 37 233 :=
  IncidenceCut.upper (n := 37) (k := 6) (E := 12) (by decide) (by decide)
    [⟨2, 0, 1, 2, 0, 0, 0, 0⟩,
     ⟨4, 0, 1, 6, 0, 0, 0, 0⟩,
     ⟨6, 0, 1, 12, 0, 0, 0, 0⟩,
     ⟨10, 0, 1, 30, 0, 0, 0, 0⟩,
     ⟨0, 2, 2, 0, 3, 0, 0, 93⟩,
     ⟨5, 5, 2, 6, 15, 6, 0, 231⟩,
     ⟨4, 2, 1, 6, 7, 4, 0, 68⟩,
     ⟨6, 2, 1, 12, 8, 6, 0, 48⟩,
     ⟨4, 2, 1, 6, 7, 4, 0, 49⟩,
     ⟨6, 3, 1, 12, 13, 8, 0, 75⟩,
     ⟨4, 2, 1, 6, 7, 4, 0, 39⟩] rfl

/-- Every rectangle-free `38 × 38` matrix has at most `243` ones. -/
theorem zarankiewicz_38_incidence : ZarankiewiczRectangleFreeUpper 38 243 :=
  IncidenceCut.upper (n := 38) (k := 6) (E := 16) (by decide) (by decide)
    [⟨2, 0, 1, 2, 0, 0, 0, 0⟩,
     ⟨4, 0, 1, 6, 0, 0, 0, 0⟩,
     ⟨6, 0, 1, 12, 0, 0, 0, 0⟩,
     ⟨8, 0, 1, 20, 0, 0, 0, 0⟩,
     ⟨10, 0, 1, 30, 0, 0, 0, 0⟩,
     ⟨6, 2, 3, 6, 4, 2, 0, 126⟩,
     ⟨4, 3, 1, 6, 11, 5, 0, 171⟩,
     ⟨6, 2, 1, 12, 8, 6, 0, 64⟩,
     ⟨6, 3, 1, 12, 13, 8, 0, 112⟩,
     ⟨6, 2, 1, 12, 8, 6, 0, 40⟩,
     ⟨6, 2, 1, 12, 8, 6, 0, 32⟩] rfl

/-- Every rectangle-free `39 × 39` matrix has at most `254` ones. -/
theorem zarankiewicz_39_incidence : ZarankiewiczRectangleFreeUpper 39 254 :=
  IncidenceCut.upper (n := 39) (k := 6) (E := 21) (by decide) (by decide)
    [⟨2, 0, 1, 2, 0, 0, 0, 0⟩,
     ⟨4, 0, 1, 6, 0, 0, 0, 0⟩,
     ⟨6, 0, 1, 12, 0, 0, 0, 0⟩,
     ⟨10, 0, 1, 30, 0, 0, 0, 0⟩,
     ⟨4, 1, 2, 4, 2, 1, 0, 65⟩,
     ⟨6, 2, 1, 12, 8, 6, 0, 108⟩,
     ⟨7, 1, 1, 16, 4, 4, 0, 16⟩,
     ⟨8, 2, 1, 20, 10, 8, 0, 58⟩] rfl

end TruthMines.Results.ZarankiewiczExtremalBounds
