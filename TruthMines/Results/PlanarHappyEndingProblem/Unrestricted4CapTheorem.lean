module

public import TruthMines.Results.PlanarHappyEndingProblem.OrderedHypergraphDownSets

/-!
# Baek's Unrestricted 4-Cap Upper Bound

This supporting module proves Jineon Baek's unrestricted `4`-cap upper bound
(`unrestricted_4cap_upper_bound`: for every `n ≥ 4` and every `cfg : OrderedPlanarConfig N`,
`AvoidsCapCupGon n 4 n cfg → N ≤ (n - 1).choose 2 + 1`) in pure Lean 4 kernel (`0 sorry`,
`0` extra `axiom`, `0 native_decide`), used as the horizontal `4`-cap block-compression engine for
both the `n = 9` weighted overlapping block certificate (`ES(9) ≤ 1443`) and the general `2`D
antitone block-profile upper bound (`n ≥ 7`):

1. **Slope Labeling and the `(α, β)`-Plane (`OrderedTripleColoring`)**:
   - Formalizes `isLabel1` / `isLabel2` edge labels, left/right cup extensions, and injective
     `(alphaStat, betaStat)` row-column monotonicity on `4`-cap-free, `n`-cup-free ordered
     `3`-uniform hypergraph `2`-colorings.
2. **Interweaved Laced `(n - 1)`-Cups and Induction by Row-Minimum Deletion**:
   - Proves Baek's Lemmas 5.1, 5.2, 5.3, 5.6, 5.7, 5.9, and Theorem 5.10: every `4`-cap-free,
     `n`-cup-free ordered `3`-uniform `2`-coloring on `≥ C(n - 1, 2) + 2` vertices (`n ≥ 3`)
     contains a pair of interweaved laced `(n - 1)`-cups and hence a weak `(3, n - 1)`-gon.
3. **Unrestricted Planar 4-Cap Upper Bound (`unrestricted_4cap_upper_bound`)**:
   - Deduces that for every `n ≥ 4` and every `cfg : OrderedPlanarConfig N` (with no
     decomposability assumption), `AvoidsCapCupGon n 4 n cfg → N ≤ (n - 1).choose 2 + 1`.
-/

@[expose] public section

namespace TruthMines.Results.PlanarHappyEndingProblem

open scoped Classical

namespace OrderedTripleColoring

/-! ## Section A: List-Chain Gluing, Mirror Reflection, and Induced Restriction -/

lemma isBlueCup_pairwise_lt {N : ℕ} {χ : OrderedTripleColoring N} {l : List (Fin N)}
    (h : χ.IsBlueCup l) : l.Pairwise (· < ·) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | single _ => exact List.pairwise_singleton _ _
  | pair a b hab => exact List.pairwise_cons.mpr ⟨fun _ hx => by simp at hx; rwa [hx], List.pairwise_singleton _ _⟩
  | cons a b c rest hab _ _ _ ih =>
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨fun z hz => ?_, List.pairwise_cons.mpr ih⟩
    rcases List.mem_cons.mp hz with rfl | hzr
    · exact hab
    · exact lt_trans hab (ih.1 z hzr)

lemma isRedCap_pairwise_lt {N : ℕ} {χ : OrderedTripleColoring N} {l : List (Fin N)}
    (h : χ.IsRedCap l) : l.Pairwise (· < ·) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | single _ => exact List.pairwise_singleton _ _
  | pair a b hab => exact List.pairwise_cons.mpr ⟨fun _ hx => by simp at hx; rwa [hx], List.pairwise_singleton _ _⟩
  | cons a b c rest hab _ _ _ ih =>
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨fun z hz => ?_, List.pairwise_cons.mpr ih⟩
    rcases List.mem_cons.mp hz with rfl | hzr
    · exact hab
    · exact lt_trans hab (ih.1 z hzr)

lemma isBlueCup_tail {N : ℕ} {χ : OrderedTripleColoring N} {l : List (Fin N)}
    (h : χ.IsBlueCup l) : χ.IsBlueCup l.tail := by
  cases h with
  | nil => exact IsBlueCup.nil
  | single _ => exact IsBlueCup.nil
  | pair _ b _ => exact IsBlueCup.single b
  | cons _ _ _ _ _ _ _ hTail => exact hTail

lemma isBlueCup_drop {N : ℕ} {χ : OrderedTripleColoring N} :
    ∀ (d : ℕ) {l : List (Fin N)}, χ.IsBlueCup l → χ.IsBlueCup (l.drop d)
  | 0, _, h => h
  | _ + 1, [], _ => IsBlueCup.nil
  | d + 1, _ :: _, h => isBlueCup_drop d (isBlueCup_tail h)

lemma isBlueCup_dropLast {N : ℕ} {χ : OrderedTripleColoring N} {l : List (Fin N)}
    (h : χ.IsBlueCup l) : χ.IsBlueCup l.dropLast := by
  simpa [List.dropLast_eq_take] using isBlueCup_take (l.length - 1) h

private lemma getLast?_cons_ne_nil {α : Type*} (a : α) {L : List α} (h : L ≠ []) :
    (a :: L).getLast? = L.getLast? := by
  cases L with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

lemma isBlueCup_cons_of_head {N : ℕ} {χ : OrderedTripleColoring N}
    {x y : Fin N} {rest : List (Fin N)}
    (hxy : x < y) (hTail : χ.IsBlueCup (y :: rest))
    (hTurn : ∀ z, rest.head? = some z → χ.isCup x y z = true) :
    χ.IsBlueCup (x :: y :: rest) := by
  cases rest with
  | nil => exact IsBlueCup.pair x y hxy
  | cons z rest' =>
    have hyz : y < z := (List.pairwise_cons.mp (isBlueCup_pairwise_lt hTail)).1 z (by simp)
    exact IsBlueCup.cons x y z rest' hxy hyz (hTurn z rfl) hTail

lemma isBlueCup_snoc_of_last {N : ℕ} {χ : OrderedTripleColoring N} :
    ∀ {L : List (Fin N)} {x y : Fin N},
      χ.IsBlueCup L → L.getLast? = some x → x < y →
      (∀ w, L.dropLast.getLast? = some w → χ.isCup w x y = true) →
      χ.IsBlueCup (L ++ [y]) := by
  intro L x y hL hLast hxy hTurn
  induction hL with
  | nil => simp at hLast
  | single a =>
    simp at hLast; subst hLast
    exact IsBlueCup.pair a y hxy
  | pair a b hab =>
    simp at hLast; subst hLast
    exact IsBlueCup.cons a b y [] hab hxy (hTurn a rfl) (IsBlueCup.pair b y hxy)
  | cons a b c rest hab hbc hBlue hTail ih =>
    have hLast' : (b :: c :: rest).getLast? = some x := by simpa using hLast
    have hTurn' : ∀ w, (b :: c :: rest).dropLast.getLast? = some w → χ.isCup w x y = true := by
      intro w hw
      apply hTurn w
      cases rest with
      | nil =>
        simp at hw ⊢
        exact hw
      | cons d rest' =>
        simpa using hw
    exact IsBlueCup.cons a b c (rest ++ [y]) hab hbc hBlue (ih hLast' hTurn')

lemma getLast?_dropLast_append_singleton {α : Type*} :
    ∀ (L : List α) {x y : α}, L.getLast? = some x → (L ++ [y]).dropLast.getLast? = some x := by
  intro L x y hLast
  rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil y [])]
  simpa using hLast

lemma isBlueCup_glue {N : ℕ} {χ : OrderedTripleColoring N} :
    ∀ {L₁ L₂ : List (Fin N)} {v : Fin N},
      χ.IsBlueCup L₁ → χ.IsBlueCup L₂ →
      L₁.getLast? = some v → L₂.head? = some v →
      (∀ u w, L₁.dropLast.getLast? = some u → L₂.tail.head? = some w → χ.isCup u v w = true) →
      χ.IsBlueCup (L₁ ++ L₂.tail) := by
  intro L₁ L₂ v h1 h2 hLast1 hHead2 hMid
  cases L₂ with
  | nil => simp at hHead2
  | cons v₀ tail₂ =>
    simp only [List.head?_cons, Option.some.injEq] at hHead2
    subst v₀
    dsimp
    induction tail₂ generalizing L₁ v with
    | nil => simpa using h1
    | cons w rest ih =>
      cases rest with
      | nil =>
        cases h2 with
        | pair _ _ hvw =>
          simpa using isBlueCup_snoc_of_last h1 hLast1 hvw (fun u hu => hMid u w hu rfl)
      | cons c rest' =>
        cases h2 with
        | cons _ _ _ _ hvw _ hBlueVW hTail2 =>
          have hStep : χ.IsBlueCup (L₁ ++ [w]) :=
            isBlueCup_snoc_of_last h1 hLast1 hvw (fun u hu => hMid u w hu rfl)
          have hLastStep : (L₁ ++ [w]).getLast? = some w := by simp
          have hDropLastStep : (L₁ ++ [w]).dropLast.getLast? = some v :=
            getLast?_dropLast_append_singleton L₁ hLast1
          have hGlue := ih hStep hLastStep hTail2 (fun u z hu hz => by
            rw [hDropLastStep, Option.some.injEq] at hu
            dsimp at hz
            simp only [Option.some.injEq] at hz
            subst u; subst z
            exact hBlueVW)
          simpa [List.append_assoc] using hGlue

/-- Induced subcoloring on `F : Finset (Fin N)`. -/
def restrict {N : ℕ} (χ : OrderedTripleColoring N) (F : Finset (Fin N)) :
    OrderedTripleColoring F.card where
  isCup := fun i j k =>
    χ.isCup (F.orderEmbOfFin rfl i) (F.orderEmbOfFin rfl j) (F.orderEmbOfFin rfl k)

lemma isBlueCup_map_restrict {N : ℕ} (χ : OrderedTripleColoring N) (F : Finset (Fin N))
    (L : List (Fin F.card)) :
    (χ.restrict F).IsBlueCup L ↔ χ.IsBlueCup (L.map (F.orderEmbOfFin rfl)) := by
  constructor
  · intro h
    induction h with
    | nil => exact IsBlueCup.nil
    | single a => exact IsBlueCup.single _
    | pair a b hab => exact IsBlueCup.pair _ _ ((F.orderEmbOfFin rfl).strictMono hab)
    | cons a b c rest hab hbc hBlue _ ih =>
      exact IsBlueCup.cons _ _ _ _ ((F.orderEmbOfFin rfl).strictMono hab)
        ((F.orderEmbOfFin rfl).strictMono hbc) hBlue ih
  · intro h
    induction L with
    | nil => exact IsBlueCup.nil
    | cons a tail ih =>
      cases tail with
      | nil => exact IsBlueCup.single a
      | cons b tail' =>
        cases tail' with
        | nil =>
          cases h with
          | pair _ _ hab =>
            exact IsBlueCup.pair a b ((F.orderEmbOfFin rfl).lt_iff_lt.mp hab)
        | cons c rest' =>
          cases h with
          | cons _ _ _ _ hab hbc hBlue hTail =>
            exact IsBlueCup.cons a b c rest'
              ((F.orderEmbOfFin rfl).lt_iff_lt.mp hab)
              ((F.orderEmbOfFin rfl).lt_iff_lt.mp hbc)
              hBlue (ih hTail)

lemma isRedCap_map_restrict {N : ℕ} (χ : OrderedTripleColoring N) (F : Finset (Fin N))
    (L : List (Fin F.card)) :
    (χ.restrict F).IsRedCap L ↔ χ.IsRedCap (L.map (F.orderEmbOfFin rfl)) := by
  constructor
  · intro h
    induction h with
    | nil => exact IsRedCap.nil
    | single a => exact IsRedCap.single _
    | pair a b hab => exact IsRedCap.pair _ _ ((F.orderEmbOfFin rfl).strictMono hab)
    | cons a b c rest hab hbc hRed _ ih =>
      exact IsRedCap.cons _ _ _ _ ((F.orderEmbOfFin rfl).strictMono hab)
        ((F.orderEmbOfFin rfl).strictMono hbc) hRed ih
  · intro h
    induction L with
    | nil => exact IsRedCap.nil
    | cons a tail ih =>
      cases tail with
      | nil => exact IsRedCap.single a
      | cons b tail' =>
        cases tail' with
        | nil =>
          cases h with
          | pair _ _ hab =>
            exact IsRedCap.pair a b ((F.orderEmbOfFin rfl).lt_iff_lt.mp hab)
        | cons c rest' =>
          cases h with
          | cons _ _ _ _ hab hbc hRed hTail =>
            exact IsRedCap.cons a b c rest'
              ((F.orderEmbOfFin rfl).lt_iff_lt.mp hab)
              ((F.orderEmbOfFin rfl).lt_iff_lt.mp hbc)
              hRed (ih hTail)

/-- Order-reversing mirror reflection `S^op` (Baek Definition 2.3). -/
def mirror {N : ℕ} (χ : OrderedTripleColoring N) : OrderedTripleColoring N where
  isCup := fun i j k => χ.isCup k.rev j.rev i.rev

lemma mirror_mirror {N : ℕ} (χ : OrderedTripleColoring N) : χ.mirror.mirror = χ := by
  cases χ
  simp [mirror, Fin.rev_rev]

lemma isBlueCup_mirror_revMap {N : ℕ} {χ : OrderedTripleColoring N} :
    ∀ {L : List (Fin N)}, χ.IsBlueCup L → χ.mirror.IsBlueCup (L.reverse.map Fin.rev) := by
  intro L h
  induction h with
  | nil => exact IsBlueCup.nil
  | single a => exact IsBlueCup.single a.rev
  | pair a b hab =>
    simpa using IsBlueCup.pair b.rev a.rev (Fin.rev_lt_rev.mpr hab)
  | cons a b c rest hab hbc hBlue hTail ih =>
    have hLast : (b :: c :: rest).reverse.map Fin.rev ++ [a.rev] =
        (a :: b :: c :: rest).reverse.map Fin.rev := by simp
    rw [← hLast]
    have hGetLast : ((b :: c :: rest).reverse.map Fin.rev).getLast? = some b.rev := by simp
    have hDropLast : ((b :: c :: rest).reverse.map Fin.rev).dropLast.getLast? = some c.rev := by
      have hRev : (b :: c :: rest).reverse = rest.reverse ++ [c, b] := by simp [List.reverse_cons, List.append_assoc]
      rw [hRev, List.map_append]
      simp [List.dropLast_append_of_ne_nil]
    refine isBlueCup_snoc_of_last ih hGetLast (Fin.rev_lt_rev.mpr hab) ?_
    intro w hw
    rw [hDropLast, Option.some.injEq] at hw
    subst hw
    simpa [mirror, Fin.rev_rev] using hBlue

lemma isRedCap_mirror_revMap {N : ℕ} {χ : OrderedTripleColoring N} :
    ∀ {L : List (Fin N)}, χ.IsRedCap L → χ.mirror.IsRedCap (L.reverse.map Fin.rev) := by
  intro L h
  induction h with
  | nil => exact IsRedCap.nil
  | single a => exact IsRedCap.single a.rev
  | pair a b hab =>
    simpa using IsRedCap.pair b.rev a.rev (Fin.rev_lt_rev.mpr hab)
  | cons a b c rest hab hbc hRed hTail ih =>
    have hLast : (b :: c :: rest).reverse.map Fin.rev ++ [a.rev] =
        (a :: b :: c :: rest).reverse.map Fin.rev := by simp
    rw [← hLast]
    have hDrop : ((b :: c :: rest).reverse.map Fin.rev).drop
        (((b :: c :: rest).reverse.map Fin.rev).length - 2) = [c.rev, b.rev] := by
      have hRev : (b :: c :: rest).reverse = rest.reverse ++ [c, b] := by simp [List.reverse_cons, List.append_assoc]
      rw [hRev, List.map_append]
      simp
    exact isRedCap_snoc ih hDrop (Fin.rev_lt_rev.mpr hab) (by simpa [mirror, Fin.rev_rev] using hRed)

/-- Weak `(3, n - 1)`-gon (Baek Definition 2.4): a red `3`-cap `(a, x, c)` and a blue `(n - 1)`-cup
sharing endpoints `a < c`. -/
def HasWeak3Gon {N : ℕ} (χ : OrderedTripleColoring N) (n : ℕ) : Prop :=
  ∃ (a x c : Fin N) (U : List (Fin N)),
    a < x ∧ x < c ∧ χ.isCup a x c = false ∧
    χ.IsBlueCup U ∧ U.length = n - 1 ∧ U.head? = some a ∧ U.getLast? = some c

lemma hasRedCap_mirror_iff {N : ℕ} (χ : OrderedTripleColoring N) (a : ℕ) :
    χ.mirror.HasRedCap a ↔ χ.HasRedCap a := by
  constructor
  · rintro ⟨L, hL, hLen⟩
    have hL' := isRedCap_mirror_revMap hL
    rw [mirror_mirror] at hL'
    exact ⟨_, hL', by simp [hLen]⟩
  · rintro ⟨L, hL, hLen⟩
    exact ⟨_, isRedCap_mirror_revMap hL, by simp [hLen]⟩

lemma hasBlueCup_mirror_iff {N : ℕ} (χ : OrderedTripleColoring N) (u : ℕ) :
    χ.mirror.HasBlueCup u ↔ χ.HasBlueCup u := by
  constructor
  · rintro ⟨L, hL, hLen⟩
    have hL' := isBlueCup_mirror_revMap hL
    rw [mirror_mirror] at hL'
    exact ⟨_, hL', by simp [hLen]⟩
  · rintro ⟨L, hL, hLen⟩
    exact ⟨_, isBlueCup_mirror_revMap hL, by simp [hLen]⟩

/-! ## Section B: Slope Labeling (`isLabel1` / `isLabel2`) and the `(α, β)`-Plane -/

/-- Edge `(x, y)` (`x < y`) has Baek slope label `1` when no red `3`-cap starts with `(x, y)`. -/
def isLabel1 {N : ℕ} (χ : OrderedTripleColoring N) (x y : Fin N) : Prop :=
  x < y ∧ ∀ z : Fin N, y < z → χ.isCup x y z = true

/-- Edge `(x, y)` (`x < y`) has Baek slope label `2` when some `z > y` forms a red `3`-cap `(x, y, z)`. -/
def isLabel2 {N : ℕ} (χ : OrderedTripleColoring N) (x y : Fin N) : Prop :=
  x < y ∧ ∃ z : Fin N, y < z ∧ χ.isCup x y z = false

lemma isLabel1_or_isLabel2 {N : ℕ} (χ : OrderedTripleColoring N) {x y : Fin N} (hxy : x < y) :
    χ.isLabel1 x y ∨ χ.isLabel2 x y := by
  by_cases h : ∀ z : Fin N, y < z → χ.isCup x y z = true
  · exact Or.inl ⟨hxy, h⟩
  · simp only [not_forall] at h
    rcases h with ⟨z, hyz, hNe⟩
    cases hEq : χ.isCup x y z
    · exact Or.inr ⟨hxy, z, hyz, hEq⟩
    · exact absurd hEq hNe

lemma not_isLabel1_and_isLabel2 {N : ℕ} (χ : OrderedTripleColoring N) (x y : Fin N) :
    ¬ (χ.isLabel1 x y ∧ χ.isLabel2 x y) := by
  rintro ⟨⟨_, h1⟩, ⟨_, z, hyz, h2⟩⟩
  rw [h1 z hyz] at h2
  simp at h2

/-- Corollary 4.1(a): an edge `(x, y)` of label `1` extends any cup starting at `y` to the left. -/
lemma label1_extend_left {N : ℕ} {χ : OrderedTripleColoring N} {x y : Fin N}
    (h1 : χ.isLabel1 x y) {C : List (Fin N)} (hC : χ.IsBlueCup C) (hHead : C.head? = some y) :
    χ.IsBlueCup (x :: C) := by
  cases C with
  | nil => simp at hHead
  | cons y₀ rest =>
    simp only [List.head?_cons, Option.some.injEq] at hHead
    subst y₀
    refine isBlueCup_cons_of_head h1.1 hC ?_
    intro z hz
    have hPw := List.pairwise_cons.mp (isBlueCup_pairwise_lt hC)
    cases rest with
    | nil => simp at hz
    | cons z₀ rest' =>
      simp only [List.head?_cons, Option.some.injEq] at hz
      subst z₀
      exact h1.2 z (hPw.1 z (by simp))

/-- Corollary 4.1(b): in a `4`-cap-free coloring, an edge `(x, y)` of label `2` extends any cup
ending at `x` to the right. -/
lemma label2_extend_right {N : ℕ} {χ : OrderedTripleColoring N}
    (hNoCap4 : ¬ χ.HasRedCap 4) {x y : Fin N} (h2 : χ.isLabel2 x y)
    {C : List (Fin N)} (hC : χ.IsBlueCup C) (hLast : C.getLast? = some x) :
    χ.IsBlueCup (C ++ [y]) := by
  rcases h2 with ⟨hxy, z, hyz, hxyzRed⟩
  refine isBlueCup_snoc_of_last hC hLast hxy ?_
  intro w hw
  have hwx : w < x := by
    have hPw := isBlueCup_pairwise_lt hC
    obtain ⟨init, u, hEq, _⟩ : ∃ init u, C = init ++ [u, x] ∧ True := by
      rcases hRev : C.reverse with _ | ⟨x', _ | ⟨u, restRev⟩⟩
      · have := congrArg List.reverse hRev; simp at this; subst this; simp at hLast
      · have := congrArg List.reverse hRev; simp at this; subst this; simp at hw
      · have hC_eq := congrArg List.reverse hRev
        simp only [List.reverse_reverse, List.reverse_cons, List.append_assoc,
          List.singleton_append] at hC_eq
        rw [hC_eq] at hLast
        simp at hLast
        subst x'
        exact ⟨restRev.reverse, u, hC_eq, trivial⟩
    rw [hEq] at hw hPw
    rw [List.dropLast_append_of_ne_nil (by simp)] at hw
    simp at hw
    subst u
    have hPw2 := (List.pairwise_append.mp hPw).2.1
    exact (List.pairwise_cons.mp hPw2).1 x (by simp)
  cases hCol : χ.isCup w x y
  · exfalso
    exact hNoCap4 ⟨[w, x, y, z],
      IsRedCap.cons w x y [z] hwx hxy hCol
        (IsRedCap.cons x y z [] hxy hyz hxyzRed (IsRedCap.pair y z hyz)),
      rfl⟩
  · rfl

/-- Endpoint-indexed cup predicates (`HasCupFromTo`, `HasCupEnding`, `HasCupStarting`). -/
def HasCupFromTo {N : ℕ} (χ : OrderedTripleColoring N) (k : ℕ) (p q : Fin N) : Prop :=
  ∃ C : List (Fin N), χ.IsBlueCup C ∧ C.length = k ∧ C.head? = some p ∧ C.getLast? = some q

def HasCupEnding {N : ℕ} (χ : OrderedTripleColoring N) (k : ℕ) (p : Fin N) : Prop :=
  ∃ C : List (Fin N), χ.IsBlueCup C ∧ C.length = k ∧ C.getLast? = some p

def HasCupStarting {N : ℕ} (χ : OrderedTripleColoring N) (k : ℕ) (q : Fin N) : Prop :=
  ∃ C : List (Fin N), χ.IsBlueCup C ∧ C.length = k ∧ C.head? = some q

/-- Cup ending at `p` whose final edge has label `1` (or the trivial `1`-cup `[p]`). -/
def HasLabel1CupEnding {N : ℕ} (χ : OrderedTripleColoring N) (k : ℕ) (p : Fin N) : Prop :=
  k = 1 ∨ ∃ (u : Fin N) (C : List (Fin N)),
    χ.IsBlueCup C ∧ C.length = k ∧ C.getLast? = some p ∧
    C.dropLast.getLast? = some u ∧ χ.isLabel1 u p

lemma hasCupEnding_of_hasLabel1CupEnding {N k : ℕ} {χ : OrderedTripleColoring N} {p : Fin N}
    (h : χ.HasLabel1CupEnding k p) : χ.HasCupEnding k p := by
  rcases h with rfl | ⟨_, C, hC, hLen, hLast, _, _⟩
  · exact ⟨[p], IsBlueCup.single p, rfl, rfl⟩
  · exact ⟨C, hC, hLen, hLast⟩

/-- `β(p)` (Baek Definition 4.2): maximum length of a cup ending at `p`. -/
noncomputable def betaStat {N : ℕ} (χ : OrderedTripleColoring N) (p : Fin N) : ℕ :=
  sSup {k : ℕ | χ.HasCupEnding k p}

/-- `α(p)` (Baek Definition 4.2): maximum length of a label-`1`-ending cup at `p` (`≥ 1`). -/
noncomputable def alphaStat {N : ℕ} (χ : OrderedTripleColoring N) (p : Fin N) : ℕ :=
  sSup {k : ℕ | χ.HasLabel1CupEnding k p}

lemma betaStat_spec {N n : ℕ} {χ : OrderedTripleColoring N} (hn : 2 ≤ n)
    (hNoCup : ¬ χ.HasBlueCup n) (p : Fin N) :
    1 ≤ χ.betaStat p ∧ χ.betaStat p ≤ n - 1 ∧ χ.HasCupEnding (χ.betaStat p) p := by
  let S := {k : ℕ | χ.HasCupEnding k p}
  have h1 : 1 ∈ S := ⟨[p], IsBlueCup.single p, rfl, rfl⟩
  have hBdd : BddAbove S := by
    refine ⟨n - 1, fun k hk => ?_⟩
    rcases hk with ⟨C, hC, rfl, _⟩
    by_contra hGt
    have hGe : n ≤ C.length := by omega
    exact hNoCup ⟨C.take n, isBlueCup_take n hC, by rw [List.length_take]; omega⟩
  have hMem : sSup S ∈ S := Nat.sSup_mem ⟨1, h1⟩ hBdd
  have hLe : χ.betaStat p ≤ n - 1 := by
    change sSup S ≤ n - 1
    rcases hMem with ⟨C, hC, hLen, _⟩
    rw [← hLen]
    by_contra hGt
    have hGe : n ≤ C.length := by omega
    exact hNoCup ⟨C.take n, isBlueCup_take n hC, by rw [List.length_take]; omega⟩
  exact ⟨le_csSup hBdd h1, hLe, hMem⟩

lemma alphaStat_spec {N n : ℕ} {χ : OrderedTripleColoring N} (hn : 2 ≤ n)
    (hNoCup : ¬ χ.HasBlueCup n) (p : Fin N) :
    1 ≤ χ.alphaStat p ∧ χ.alphaStat p ≤ χ.betaStat p ∧ χ.HasLabel1CupEnding (χ.alphaStat p) p := by
  let SA := {k : ℕ | χ.HasLabel1CupEnding k p}
  let SB := {k : ℕ | χ.HasCupEnding k p}
  have h1A : 1 ∈ SA := Or.inl rfl
  have hSub : SA ⊆ SB := fun _ hk => hasCupEnding_of_hasLabel1CupEnding hk
  have hBddB : BddAbove SB := by
    refine ⟨n - 1, fun k hk => ?_⟩
    rcases hk with ⟨C, hC, rfl, _⟩
    by_contra hGt
    have hGe : n ≤ C.length := by omega
    exact hNoCup ⟨C.take n, isBlueCup_take n hC, by rw [List.length_take]; omega⟩
  have hBddA : BddAbove SA := hBddB.mono hSub
  have hMem : sSup SA ∈ SA := Nat.sSup_mem ⟨1, h1A⟩ hBddA
  exact ⟨le_csSup hBddA h1A, csSup_le_csSup hBddB ⟨1, h1A⟩ hSub, hMem⟩

/-- Theorem 3.6(2) for `i = 1`: a label-`1` edge `(x, y)` strictly increases `alphaStat`. -/
lemma alphaStat_lt_of_isLabel1 {N n : ℕ} {χ : OrderedTripleColoring N} (hn : 2 ≤ n)
    (hNoCup : ¬ χ.HasBlueCup n) {x y : Fin N} (h1 : χ.isLabel1 x y) :
    χ.alphaStat x < χ.alphaStat y := by
  obtain ⟨_, _, hAtt⟩ := alphaStat_spec hn hNoCup x
  have hNext : χ.HasLabel1CupEnding (χ.alphaStat x + 1) y := by
    rcases hAtt with hEq1 | ⟨u, C, hC, hLen, hLast, hPen, hLabU⟩
    · rw [hEq1]
      exact Or.inr ⟨x, [x, y], IsBlueCup.pair x y h1.1, rfl, rfl, rfl, h1⟩
    · refine Or.inr ⟨x, C ++ [y], ?_, by simp [hLen], by simp,
        getLast?_dropLast_append_singleton C hLast, h1⟩
      refine isBlueCup_snoc_of_last hC hLast h1.1 ?_
      intro w hw
      rw [hPen, Option.some.injEq] at hw
      subst hw
      exact hLabU.2 y h1.1
  have hBddA : BddAbove {k : ℕ | χ.HasLabel1CupEnding k y} := by
    refine ⟨n - 1, fun k hk => ?_⟩
    rcases hasCupEnding_of_hasLabel1CupEnding hk with ⟨C, hC, rfl, _⟩
    by_contra hGt
    have hGe : n ≤ C.length := by omega
    exact hNoCup ⟨C.take n, isBlueCup_take n hC, by rw [List.length_take]; omega⟩
  have hLe : χ.alphaStat x + 1 ≤ χ.alphaStat y := le_csSup hBddA hNext
  omega

/-- Theorem 3.6(2) for `i = 2`: a label-`2` edge `(x, y)` strictly increases `betaStat`. -/
lemma betaStat_lt_of_isLabel2 {N n : ℕ} {χ : OrderedTripleColoring N} (hn : 2 ≤ n)
    (hNoCap4 : ¬ χ.HasRedCap 4) (hNoCup : ¬ χ.HasBlueCup n) {x y : Fin N} (h2 : χ.isLabel2 x y) :
    χ.betaStat x < χ.betaStat y := by
  obtain ⟨_, _, C, hC, hLen, hLast⟩ := betaStat_spec hn hNoCup x
  have hNext : χ.HasCupEnding (χ.betaStat x + 1) y :=
    ⟨C ++ [y], label2_extend_right hNoCap4 h2 hC hLast, by simp [hLen], by simp⟩
  have hBddB : BddAbove {k : ℕ | χ.HasCupEnding k y} := by
    refine ⟨n - 1, fun k hk => ?_⟩
    rcases hk with ⟨D, hD, rfl, _⟩
    by_contra hGt
    have hGe : n ≤ D.length := by omega
    exact hNoCup ⟨D.take n, isBlueCup_take n hD, by rw [List.length_take]; omega⟩
  have hLe : χ.betaStat x + 1 ≤ χ.betaStat y := le_csSup hBddB hNext
  omega

/-- Corollary 4.3(a): two points `p < q` in the same `β`-row are joined by a label-`1` edge and
satisfy `α(p) < α(q)`. -/
lemma row_isLabel1_and_alpha_lt {N n : ℕ} {χ : OrderedTripleColoring N} (hn : 2 ≤ n)
    (hNoCap4 : ¬ χ.HasRedCap 4) (hNoCup : ¬ χ.HasBlueCup n)
    {p q : Fin N} (hpq : p < q) (hRow : χ.betaStat p = χ.betaStat q) :
    χ.isLabel1 p q ∧ χ.alphaStat p < χ.alphaStat q := by
  rcases χ.isLabel1_or_isLabel2 hpq with h1 | h2
  · exact ⟨h1, alphaStat_lt_of_isLabel1 hn hNoCup h1⟩
  · exfalso
    have := betaStat_lt_of_isLabel2 hn hNoCap4 hNoCup h2
    omega

/-- Corollary 4.3(b): two points `p < q` in the same `α`-column are joined by a label-`2` edge and
satisfy `β(p) < β(q)`. -/
lemma col_isLabel2_and_beta_lt {N n : ℕ} {χ : OrderedTripleColoring N} (hn : 2 ≤ n)
    (hNoCap4 : ¬ χ.HasRedCap 4) (hNoCup : ¬ χ.HasBlueCup n)
    {p q : Fin N} (hpq : p < q) (hCol : χ.alphaStat p = χ.alphaStat q) :
    χ.isLabel2 p q ∧ χ.betaStat p < χ.betaStat q := by
  rcases χ.isLabel1_or_isLabel2 hpq with h1 | h2
  · exfalso
    have := alphaStat_lt_of_isLabel1 hn hNoCup h1
    omega
  · exact ⟨h2, betaStat_lt_of_isLabel2 hn hNoCap4 hNoCup h2⟩

/-! ## Section C: Interweaved Laced `(n - 1)`-Cups (Baek Lemmas 5.1, 5.2, 5.3) -/

/-- Baek Definition 4.5: an `(n - 1)`-cup from `p` to `q` is **laced** if there exist a cup of
length `a ≥ 1` ending at `p` and a cup of length `b ≥ 1` starting at `q` with `a + b = n - 1`. -/
def IsLacedCupAt {N : ℕ} (χ : OrderedTripleColoring N) (n : ℕ) (p q : Fin N) : Prop :=
  χ.HasCupFromTo (n - 1) p q ∧
  ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b = n - 1 ∧ χ.HasCupEnding a p ∧ χ.HasCupStarting b q

/-- Baek Definition 4.4: `χ` contains a pair of interweaved laced `(n - 1)`-cups. -/
def HasInterweavedLacedPair {N : ℕ} (χ : OrderedTripleColoring N) (n : ℕ) : Prop :=
  ∃ p₁ r₁ p₂ r₂ : Fin N,
    p₁ < p₂ ∧ p₂ ≤ r₁ ∧ r₁ < r₂ ∧
    χ.IsLacedCupAt n p₁ r₁ ∧ χ.IsLacedCupAt n p₂ r₂

lemma hasInterweavedLacedPair_mirror {N n : ℕ} {χ : OrderedTripleColoring N}
    (h : χ.mirror.HasInterweavedLacedPair n) : χ.HasInterweavedLacedPair n := by
  rcases h with ⟨p₁, r₁, p₂, r₂, hp12, h21, hr12, hL1, hL2⟩
  have hTrans : ∀ {u v : Fin N}, χ.mirror.IsLacedCupAt n u v → χ.IsLacedCupAt n v.rev u.rev := by
    rintro u v ⟨⟨C, hC, hLen, hHead, hLast⟩, a, b, ha, hb, hab,
      ⟨Cp, hCp, hCpLen, hCpLast⟩, ⟨Cq, hCq, hCqLen, hCqHead⟩⟩
    have hC' := isBlueCup_mirror_revMap hC
    have hCp' := isBlueCup_mirror_revMap hCp
    have hCq' := isBlueCup_mirror_revMap hCq
    rw [mirror_mirror] at hC' hCp' hCq'
    refine ⟨⟨C.reverse.map Fin.rev, hC', by simp [hLen],
      by rw [List.head?_map, List.head?_reverse, hLast]; rfl,
      by rw [List.getLast?_map, List.getLast?_reverse, hHead]; rfl⟩,
      b, a, hb, ha, by omega,
      ⟨Cq.reverse.map Fin.rev, hCq', by simp [hCqLen],
        by rw [List.getLast?_map, List.getLast?_reverse, hCqHead]; rfl⟩,
      ⟨Cp.reverse.map Fin.rev, hCp', by simp [hCpLen],
        by rw [List.head?_map, List.head?_reverse, hCpLast]; rfl⟩⟩
  exact ⟨r₂.rev, p₂.rev, r₁.rev, p₁.rev,
    Fin.rev_lt_rev.mpr hr12, Fin.rev_le_rev.mpr h21, Fin.rev_lt_rev.mpr hp12,
    hTrans hL2, hTrans hL1⟩

private lemma decompose_cup_ends {N : ℕ} {χ : OrderedTripleColoring N} {C : List (Fin N)}
    (hC : χ.IsBlueCup C) {p q : Fin N} (hLen : 2 ≤ C.length)
    (hHead : C.head? = some p) (hLast : C.getLast? = some q) :
    p < q ∧ ∃ a b : Fin N, C.dropLast.getLast? = some a ∧ a < q ∧ p ≤ a ∧
      C.tail.head? = some b ∧ p < b ∧ b ≤ q := by
  have hPw := isBlueCup_pairwise_lt hC
  have hBounds := list_head_last_bounds_of_pairwise_lt hPw hHead hLast
  cases C with
  | nil => simp at hLen
  | cons p₀ tail =>
    simp only [List.head?_cons, Option.some.injEq] at hHead
    subst p₀
    cases tail with
    | nil => simp at hLen
    | cons b rest =>
      have hpb : p < b := (List.pairwise_cons.mp hPw).1 b (by simp)
      have hbq : b ≤ q := hBounds.2.2.2 b (by simp)
      have hpq : p < q := lt_of_lt_of_le hpb hbq
      obtain ⟨init, a, hEq, _⟩ := list_eq_append_two_of_length_ge_two (p :: b :: rest) hLen hLast
      have haMem : a ∈ p :: b :: rest := by rw [hEq]; simp
      have hpa : p ≤ a := hBounds.2.2.1 a haMem
      have haq : a < q := by
        rw [hEq] at hPw
        exact (List.pairwise_cons.mp (List.pairwise_append.mp hPw).2.1).1 q (by simp)
      have hDropA : (p :: b :: rest).dropLast.getLast? = some a := by
        rw [hEq, List.dropLast_append_of_ne_nil (by simp)]
        simp
      exact ⟨hpq, a, b, hDropA, haq, hpa, rfl, hpb, hbq⟩

/-- **Baek Lemma 5.1**: If an `(n - 1)`-cup ends at `x` and another `(n - 1)`-cup starts at `x`
in a `4`-cap-free, `n`-cup-free coloring (`n ≥ 3`), then `χ.HasWeak3Gon n`. -/
lemma baek_lemma_5_1 {N n : ℕ} {χ : OrderedTripleColoring N} (hn : 3 ≤ n)
    (hNoCap4 : ¬ χ.HasRedCap 4) (hNoCupN : ¬ χ.HasBlueCup n)
    {p₀ x q₀ : Fin N} (hC1 : χ.HasCupFromTo (n - 1) p₀ x) (hC2 : χ.HasCupFromTo (n - 1) x q₀) :
    χ.HasWeak3Gon n := by
  rcases hC1 with ⟨C₁, hCup1, hLen1, hHead1, hLast1⟩
  rcases hC2 with ⟨C₂, hCup2, hLen2, hHead2, hLast2⟩
  obtain ⟨hp0x, a, _, hDrop1, hax, hp0a, _, _, _⟩ :=
    decompose_cup_ends hCup1 (by omega) hHead1 hLast1
  obtain ⟨hxq0, _, b, _, _, _, hTail2, hxb, hbq0⟩ :=
    decompose_cup_ends hCup2 (by omega) hHead2 hLast2
  by_cases hn3 : n = 3
  · subst hn3
    cases hCol : χ.isCup p₀ x q₀
    · exact ⟨p₀, x, q₀, [p₀, q₀], hp0x, hxq0, hCol,
        IsBlueCup.pair p₀ q₀ (lt_trans hp0x hxq0), rfl, rfl, rfl⟩
    · exfalso
      exact hNoCupN ⟨[p₀, x, q₀],
        IsBlueCup.cons p₀ x q₀ [] hp0x hxq0 hCol (IsBlueCup.pair x q₀ hxq0), rfl⟩
  · have hn4 : 4 ≤ n := by omega
    have hP_len : C₁.dropLast.length = n - 2 := by rw [List.length_dropLast, hLen1]; omega
    have hQ_len : C₂.tail.length = n - 2 := by rw [List.length_tail, hLen2]; omega
    have hQ_last : C₂.tail.getLast? = some q₀ := by
      cases C₂ with
      | nil => simp at hLen2; omega
      | cons x₀ tail =>
        cases tail with
        | nil => simp at hLen2; omega
        | cons b₀ rest => simpa using hLast2
    have hP_head : C₁.dropLast.head? = some p₀ := by
      cases C₁ with
      | nil => simp at hLen1; omega
      | cons p₁ tail =>
        cases tail with
        | nil => simp at hLen1; omega
        | cons y₁ rest => simp only [List.head?_cons, Option.some.injEq] at hHead1; simp [hHead1]
    have hab : a < b := lt_trans hax hxb
    rcases χ.isLabel1_or_isLabel2 hab with hLab1 | hLab2
    · have haQ : χ.IsBlueCup (a :: C₂.tail) :=
        label1_extend_left hLab1 (isBlueCup_tail hCup2) hTail2
      cases hCol : χ.isCup a x q₀
      · exact ⟨a, x, q₀, a :: C₂.tail, hax, hxq0, hCol, haQ,
          by simp [hQ_len]; omega, rfl,
          by rw [getLast?_cons_ne_nil _ (by intro h; rw [h] at hQ_len; simp at hQ_len; omega), hQ_last]⟩
      · exfalso
        have hExt : χ.IsBlueCup (C₁ ++ [q₀]) :=
          isBlueCup_snoc_of_last hCup1 hLast1 hxq0 (fun w hw => by rw [hDrop1, Option.some.injEq] at hw; subst hw; exact hCol)
        exact hNoCupN ⟨C₁ ++ [q₀], hExt, by simp [hLen1]; omega⟩
    · have hPb : χ.IsBlueCup (C₁.dropLast ++ [b]) :=
        label2_extend_right hNoCap4 hLab2 (isBlueCup_dropLast hCup1) hDrop1
      cases hCol : χ.isCup p₀ x b
      · refine ⟨p₀, x, b, C₁.dropLast ++ [b], hp0x, hxb, hCol, hPb,
          by simp [hP_len]; omega, ?_, by simp⟩
        rw [List.head?_append_of_ne_nil _ (by intro h; simp [h] at hP_len; omega)]
        exact hP_head
      · exfalso
        have hExt : χ.IsBlueCup (p₀ :: C₂) := by
          cases C₂ with
          | nil => simp at hLen2; omega
          | cons x₀ tail =>
            simp only [List.head?_cons, Option.some.injEq] at hHead2
            subst x₀
            refine isBlueCup_cons_of_head hp0x hCup2 ?_
            intro z hz
            dsimp at hTail2
            rw [hTail2, Option.some.injEq] at hz
            subst hz
            exact hCol
        exact hNoCupN ⟨p₀ :: C₂, hExt, by simp [hLen2]; omega⟩

/-- **Baek Lemma 5.2**: Any pair of interweaved laced `(n - 1)`-cups (`n ≥ 3`) in a `4`-cap-free,
`n`-cup-free coloring forces a weak `(3, n - 1)`-gon. -/
lemma baek_lemma_5_2 {N n : ℕ} {χ : OrderedTripleColoring N} (hn : 3 ≤ n)
    (hNoCap4 : ¬ χ.HasRedCap 4) (hNoCupN : ¬ χ.HasBlueCup n)
    (hPair : χ.HasInterweavedLacedPair n) :
    χ.HasWeak3Gon n := by
  rcases hPair with ⟨p, r, q, s, hpq, hqr, hrs, hL1, hL2⟩
  by_cases hEq : q = r
  · subst hEq
    exact baek_lemma_5_1 hn hNoCap4 hNoCupN hL1.1 hL2.1
  · have hqrLt : q < r := lt_of_le_of_ne hqr hEq
    rcases χ.isLabel1_or_isLabel2 hqrLt with hQR1 | hQR2
    · have hPQ2 : χ.isLabel2 p q := by
        rcases χ.isLabel1_or_isLabel2 hpq with hPQ1 | hPQ2
        · exfalso
          rcases hL2.1 with ⟨C₂, hC₂, hLen₂, hHead₂, _⟩
          exact hNoCupN ⟨p :: C₂, label1_extend_left hPQ1 hC₂ hHead₂, by simp [hLen₂]; omega⟩
        · exact hPQ2
      cases hCol : χ.isCup p q r
      · rcases hL1.1 with ⟨C₁, hC₁, hLen₁, hHead₁, hLast₁⟩
        exact ⟨p, q, r, C₁, hpq, hqrLt, hCol, hC₁, hLen₁, hHead₁, hLast₁⟩
      · exfalso
        rcases hL1.2 with ⟨a, b, ha, hb, hab, ⟨Cp, hCp, hCpLen, hCpLast⟩, ⟨Cr, hCr, hCrLen, hCrHead⟩⟩
        have hCpQ : χ.IsBlueCup (Cp ++ [q]) := label2_extend_right hNoCap4 hPQ2 hCp hCpLast
        have hQCr : χ.IsBlueCup (q :: Cr) := label1_extend_left hQR1 hCr hCrHead
        have hDropCpQ : (Cp ++ [q]).dropLast.getLast? = some p :=
          getLast?_dropLast_append_singleton Cp hCpLast
        have hTailQCr : (q :: Cr).tail.head? = some r := hCrHead
        have hGlued : χ.IsBlueCup ((Cp ++ [q]) ++ (q :: Cr).tail) :=
          isBlueCup_glue hCpQ hQCr (by simp) rfl (fun u w hu hw => by
            rw [hDropCpQ, Option.some.injEq] at hu
            rw [hTailQCr, Option.some.injEq] at hw
            subst hu; subst hw; exact hCol)
        exact hNoCupN ⟨(Cp ++ [q]) ++ Cr, hGlued, by simp [hCpLen, hCrLen]; omega⟩
    · have hRS1 : χ.isLabel1 r s := by
        rcases χ.isLabel1_or_isLabel2 hrs with hRS1 | hRS2
        · exact hRS1
        · exfalso
          rcases hL1.1 with ⟨C₁, hC₁, hLen₁, _, hLast₁⟩
          exact hNoCupN ⟨C₁ ++ [s], label2_extend_right hNoCap4 hRS2 hC₁ hLast₁, by simp [hLen₁]; omega⟩
      cases hCol : χ.isCup q r s
      · rcases hL2.1 with ⟨C₂, hC₂, hLen₂, hHead₂, hLast₂⟩
        exact ⟨q, r, s, C₂, hqrLt, hrs, hCol, hC₂, hLen₂, hHead₂, hLast₂⟩
      · exfalso
        rcases hL2.2 with ⟨a, b, ha, hb, hab, ⟨Cq, hCq, hCqLen, hCqLast⟩, ⟨Cs, hCs, hCsLen, hCsHead⟩⟩
        have hCqR : χ.IsBlueCup (Cq ++ [r]) := label2_extend_right hNoCap4 hQR2 hCq hCqLast
        have hRCs : χ.IsBlueCup (r :: Cs) := label1_extend_left hRS1 hCs hCsHead
        have hDropCqR : (Cq ++ [r]).dropLast.getLast? = some q :=
          getLast?_dropLast_append_singleton Cq hCqLast
        have hTailRCs : (r :: Cs).tail.head? = some s := hCsHead
        have hGlued : χ.IsBlueCup ((Cq ++ [r]) ++ (r :: Cs).tail) :=
          isBlueCup_glue hCqR hRCs (by simp) rfl (fun u w hu hw => by
            rw [hDropCqR, Option.some.injEq] at hu
            rw [hTailRCs, Option.some.injEq] at hw
            subst hu; subst hw; exact hCol)
        exact hNoCupN ⟨(Cq ++ [r]) ++ Cs, hGlued, by simp [hCqLen, hCsLen]; omega⟩

/-- **Baek Lemma 5.3**: For `n ≥ 4`, an `(n - 1)`-cup from `x` to `y` together with an `(n - 2)`-cup
ending at `x` and an `(n - 2)`-cup starting at `y` yields an interweaved laced pair. -/
lemma baek_lemma_5_3 {N n : ℕ} {χ : OrderedTripleColoring N} (hn : 4 ≤ n)
    (hNoCap4 : ¬ χ.HasRedCap 4) {x y : Fin N}
    (hC : χ.HasCupFromTo (n - 1) x y)
    (hCx : χ.HasCupEnding (n - 2) x) (hCy : χ.HasCupStarting (n - 2) y) :
    χ.HasInterweavedLacedPair n := by
  have hCore : ∀ {χ₀ : OrderedTripleColoring N}, ¬ χ₀.HasRedCap 4 →
      ∀ {x₀ y₀ : Fin N}, χ₀.isLabel1 x₀ y₀ →
        χ₀.HasCupFromTo (n - 1) x₀ y₀ →
        χ₀.HasCupEnding (n - 2) x₀ → χ₀.HasCupStarting (n - 2) y₀ →
        χ₀.HasInterweavedLacedPair n := by
    intro χ₀ hNo4 x₀ y₀ hXY1 ⟨C, hCupC, hLenC, hHeadC, hLastC⟩
      ⟨Cx, hCupCx, hLenCx, hLastCx⟩ ⟨Cy, hCupCy, hLenCy, hHeadCy⟩
    have hCxHead_exists : ∃ p₀, Cx.head? = some p₀ := by
      cases Cx with | nil => simp at hLenCx; omega | cons p₀ _ => exact ⟨p₀, rfl⟩
    rcases hCxHead_exists with ⟨p₀, hHeadCx⟩
    have hCyLast_exists : ∃ r₀, Cy.getLast? = some r₀ := by
      cases hEq : Cy.getLast? with
      | none => rw [List.getLast?_eq_none_iff] at hEq; subst hEq; simp at hLenCy; omega
      | some r₀ => exact ⟨r₀, rfl⟩
    rcases hCyLast_exists with ⟨r₀, hLastCy⟩
    obtain ⟨hp0x, a, _, hDropCx, hax, hp0a, _, _, _⟩ :=
      decompose_cup_ends hCupCx (by omega) hHeadCx hLastCx
    obtain ⟨hy0r, _, d, _, _, _, _, hyd, hdr0⟩ :=
      decompose_cup_ends hCupCy (by omega) hHeadCy hLastCy
    obtain ⟨_, _, b, _, _, _, hTailC, hxb, hby_le⟩ :=
      decompose_cup_ends hCupC (by omega) hHeadC hLastC
    have hby : b < y₀ := by
      by_contra hGe
      have hEqBY : b = y₀ := le_antisymm hby_le (le_of_not_gt hGe)
      subst y₀
      cases C with
      | nil => simp at hLenC; omega
      | cons x₁ t₁ =>
        simp only [List.head?_cons, Option.some.injEq] at hHeadC; subst x₁
        cases t₁ with
        | nil => simp at hLenC; omega
        | cons b₁ t₂ =>
          dsimp at hTailC; simp only [Option.some.injEq] at hTailC; subst b₁
          cases t₂ with
          | nil => simp at hLenC; omega
          | cons z₂ rest₂ =>
            have hPw := isBlueCup_pairwise_lt hCupC
            have hBds := list_head_last_bounds_of_pairwise_lt hPw rfl hLastC
            have hbz : b < z₂ := (List.pairwise_cons.mp (List.pairwise_cons.mp hPw).2).1 z₂ (by simp)
            have hzb : z₂ ≤ b := hBds.2.2.2 z₂ (by simp)
            exact lt_irrefl _ (lt_of_lt_of_le hbz hzb)
    -- `x₀ :: Cy` is a laced `(n - 1)`-cup from `x₀` to `r₀`.
    have hxCy_laced : χ₀.IsLacedCupAt n x₀ r₀ := by
      have hxCy : χ₀.IsBlueCup (x₀ :: Cy) := label1_extend_left hXY1 hCupCy hHeadCy
      refine ⟨⟨x₀ :: Cy, hxCy, by simp [hLenCy]; omega, rfl,
        by rw [getLast?_cons_ne_nil _ (by intro h; rw [h] at hLenCy; simp at hLenCy; omega), hLastCy]⟩,
        n - 2, 1, by omega, le_rfl, by omega,
        ⟨Cx, hCupCx, hLenCx, hLastCx⟩, ⟨[r₀], IsBlueCup.single r₀, rfl, rfl⟩⟩
    -- `C` is a laced `(n - 1)`-cup from `x₀` to `y₀`.
    have hC_laced : χ₀.IsLacedCupAt n x₀ y₀ :=
      ⟨⟨C, hCupC, hLenC, hHeadC, hLastC⟩, 1, n - 2, le_rfl, by omega, by omega,
        ⟨[x₀], IsBlueCup.single x₀, rfl, rfl⟩, ⟨Cy, hCupCy, hLenCy, hHeadCy⟩⟩
    have hQy_cup : χ₀.IsBlueCup C.tail := isBlueCup_tail hCupC
    have hQy_len : C.tail.length = n - 2 := by rw [List.length_tail, hLenC]; omega
    have hQy_last : C.tail.getLast? = some y₀ := by
      cases C with
      | nil => simp at hLenC; omega
      | cons _ t =>
        cases t with
        | nil => simp at hLenC; omega
        | cons _ _ => simpa using hLastC
    have hP_cup : χ₀.IsBlueCup Cx.dropLast := isBlueCup_dropLast hCupCx
    have hP_len : Cx.dropLast.length = n - 3 := by rw [List.length_dropLast, hLenCx]; omega
    have hP_head : Cx.dropLast.head? = some p₀ := by
      cases Cx with
      | nil => simp at hLenCx; omega
      | cons p₁ t =>
        cases t with
        | nil => simp at hLenCx; omega
        | cons _ _ => simp only [List.head?_cons, Option.some.injEq] at hHeadCx; simp [hHeadCx]
    have hab : a < b := lt_trans hax hxb
    rcases χ₀.isLabel1_or_isLabel2 hab with hAB1 | hAB2
    · -- Case `ab` labeled 1: `a :: C.tail` (from `a` to `y₀`) interweaves with `x₀ :: Cy` (from `x₀` to `r₀`).
      have haQy : χ₀.IsBlueCup (a :: C.tail) := label1_extend_left hAB1 hQy_cup hTailC
      have haQy_laced : χ₀.IsLacedCupAt n a y₀ :=
        ⟨⟨a :: C.tail, haQy, by simp [hQy_len]; omega, rfl,
          by rw [getLast?_cons_ne_nil _ (by intro h; rw [h] at hQy_len; simp at hQy_len; omega), hQy_last]⟩,
          1, n - 2, le_rfl, by omega, by omega,
          ⟨[a], IsBlueCup.single a, rfl, rfl⟩, ⟨Cy, hCupCy, hLenCy, hHeadCy⟩⟩
      exact ⟨a, y₀, x₀, r₀, hax, le_of_lt hXY1.1, hy0r, haQy_laced, hxCy_laced⟩
    · -- Case `ab` labeled 2: `P ++ [b]` is an `(n - 2)`-cup from `p₀` to `b`.
      have hPb : χ₀.IsBlueCup (Cx.dropLast ++ [b]) :=
        label2_extend_right hNo4 hAB2 hP_cup hDropCx
      have hPb_len : (Cx.dropLast ++ [b]).length = n - 2 := by simp [hP_len]; omega
      rcases χ₀.isLabel1_or_isLabel2 hby with hBY1 | hBY2
      · -- Subcase `by₀` labeled 1: `b :: Cy` (from `b` to `r₀`) interweaves with `C` (from `x₀` to `y₀`).
        have hbCy : χ₀.IsBlueCup (b :: Cy) := label1_extend_left hBY1 hCupCy hHeadCy
        have hbCy_laced : χ₀.IsLacedCupAt n b r₀ :=
          ⟨⟨b :: Cy, hbCy, by simp [hLenCy]; omega, rfl,
            by rw [getLast?_cons_ne_nil _ (by intro h; rw [h] at hLenCy; simp at hLenCy; omega), hLastCy]⟩,
            n - 2, 1, by omega, le_rfl, by omega,
            ⟨Cx.dropLast ++ [b], hPb, hPb_len, by simp⟩,
            ⟨[r₀], IsBlueCup.single r₀, rfl, rfl⟩⟩
        exact ⟨x₀, y₀, b, r₀, hxb, le_of_lt hby, hy0r, hC_laced, hbCy_laced⟩
      · -- Subcase `by₀` labeled 2: `(P ++ [b]) ++ [y₀]` (from `p₀` to `y₀`) interweaves with `x₀ :: Cy`.
        have hPby : χ₀.IsBlueCup ((Cx.dropLast ++ [b]) ++ [y₀]) :=
          label2_extend_right hNo4 hBY2 hPb (by simp)
        have hPby_head : ((Cx.dropLast ++ [b]) ++ [y₀]).head? = some p₀ := by
          rw [List.append_assoc, List.head?_append_of_ne_nil _ (by intro h; simp [h] at hP_len; omega)]
          exact hP_head
        have hPby_laced : χ₀.IsLacedCupAt n p₀ y₀ :=
          ⟨⟨(Cx.dropLast ++ [b]) ++ [y₀], hPby,
            by rw [List.length_append, hPb_len]; simp; omega, hPby_head, by simp⟩,
            1, n - 2, le_rfl, by omega, by omega,
            ⟨[p₀], IsBlueCup.single p₀, rfl, rfl⟩, ⟨Cy, hCupCy, hLenCy, hHeadCy⟩⟩
        exact ⟨p₀, y₀, x₀, r₀, hp0x, le_of_lt hXY1.1, hy0r, hPby_laced, hxCy_laced⟩
  -- Check `x < y` and split on `isLabel1 x y` vs `isLabel2 x y` (symmetric case!).
  rcases hC with ⟨C0, hCupC0, hLenC0, hHeadC0, hLastC0⟩
  have hxy : x < y := (decompose_cup_ends hCupC0 (by omega) hHeadC0 hLastC0).1
  rcases χ.isLabel1_or_isLabel2 hxy with hXY1 | hXY2
  · exact hCore hNoCap4 hXY1 ⟨C0, hCupC0, hLenC0, hHeadC0, hLastC0⟩ hCx hCy
  · -- Symmetric `isLabel2 x y` case:
    rcases hCx with ⟨Cx, hCupCx, hLenCx, hLastCx⟩
    rcases hCy with ⟨Cy, hCupCy, hLenCy, hHeadCy⟩
    have hCxHead_exists : ∃ p₀, Cx.head? = some p₀ := by
      cases Cx with | nil => simp at hLenCx; omega | cons p₀ _ => exact ⟨p₀, rfl⟩
    rcases hCxHead_exists with ⟨p₀, hHeadCx⟩
    have hCyLast_exists : ∃ r₀, Cy.getLast? = some r₀ := by
      cases hEq : Cy.getLast? with
      | none => rw [List.getLast?_eq_none_iff] at hEq; subst hEq; simp at hLenCy; omega
      | some r₀ => exact ⟨r₀, rfl⟩
    rcases hCyLast_exists with ⟨r₀, hLastCy⟩
    obtain ⟨hp0x, _, _, _, _, _, _, _, _⟩ := decompose_cup_ends hCupCx (by omega) hHeadCx hLastCx
    obtain ⟨hy0r, _, d, _, _, _, hTailCy, hyd, hdr0⟩ := decompose_cup_ends hCupCy (by omega) hHeadCy hLastCy
    obtain ⟨_, c, _, hDropC0, hcy, hxc_le, _, _, _⟩ := decompose_cup_ends hCupC0 (by omega) hHeadC0 hLastC0
    have hxc : x < c := by
      rcases C0 with _ | ⟨x₁, _ | ⟨b₁, _ | ⟨z₁, rest₀⟩⟩⟩
      · simp at hLenC0; omega
      · simp at hLenC0; omega
      · simp at hLenC0; omega
      · simp only [List.head?_cons, Option.some.injEq] at hHeadC0
        subst x₁
        have hxb1 : x < b₁ := (List.pairwise_cons.mp (isBlueCup_pairwise_lt hCupC0)).1 b₁ (by simp)
        have hSubCup : χ.IsBlueCup ((b₁ :: z₁ :: rest₀).dropLast) :=
          isBlueCup_dropLast (isBlueCup_tail hCupC0)
        have hSubHead : (b₁ :: z₁ :: rest₀).dropLast.head? = some b₁ := by simp
        have hSubLast : (b₁ :: z₁ :: rest₀).dropLast.getLast? = some c := by
          have hDL1 : (x :: b₁ :: z₁ :: rest₀).dropLast = x :: (b₁ :: z₁ :: rest₀).dropLast := by simp
          have hNe : (b₁ :: z₁ :: rest₀).dropLast ≠ [] := by simp
          rw [hDL1, getLast?_cons_ne_nil _ hNe] at hDropC0
          exact hDropC0
        have hBds := list_head_last_bounds_of_pairwise_lt (isBlueCup_pairwise_lt hSubCup) hSubHead hSubLast
        exact lt_of_lt_of_le hxb1 (hBds.2.2.1 c hBds.2.1)
    -- `Cx ++ [y]` is a laced `(n - 1)`-cup from `p₀` to `y`.
    have hCxy_laced : χ.IsLacedCupAt n p₀ y := by
      have hCxy : χ.IsBlueCup (Cx ++ [y]) := label2_extend_right hNoCap4 hXY2 hCupCx hLastCx
      have hCxy_head : (Cx ++ [y]).head? = some p₀ := by
        rw [List.head?_append_of_ne_nil _ (by intro h; simp [h] at hLenCx; omega)]
        exact hHeadCx
      refine ⟨⟨Cx ++ [y], hCxy, by simp [hLenCx]; omega, hCxy_head, by simp⟩,
        1, n - 2, le_rfl, by omega, by omega,
        ⟨[p₀], IsBlueCup.single p₀, rfl, rfl⟩, ⟨Cy, hCupCy, hLenCy, hHeadCy⟩⟩
    have hC0_laced : χ.IsLacedCupAt n x y :=
      ⟨⟨C0, hCupC0, hLenC0, hHeadC0, hLastC0⟩, n - 2, 1, by omega, le_rfl, by omega,
        ⟨Cx, hCupCx, hLenCx, hLastCx⟩, ⟨[y], IsBlueCup.single y, rfl, rfl⟩⟩
    have hxQ_cup : χ.IsBlueCup C0.dropLast := isBlueCup_dropLast hCupC0
    have hxQ_len : C0.dropLast.length = n - 2 := by rw [List.length_dropLast, hLenC0]; omega
    have hxQ_head : C0.dropLast.head? = some x := by
      cases C0 with
      | nil => simp at hLenC0; omega
      | cons x₁ t =>
        cases t with
        | nil => simp at hLenC0; omega
        | cons _ _ => simp only [List.head?_cons, Option.some.injEq] at hHeadC0; simp [hHeadC0]
    have hR_cup : χ.IsBlueCup Cy.tail := isBlueCup_tail hCupCy
    have hR_len : Cy.tail.length = n - 3 := by rw [List.length_tail, hLenCy]; omega
    have hR_last : Cy.tail.getLast? = some r₀ := by
      cases Cy with
      | nil => simp at hLenCy; omega
      | cons _ t =>
        cases t with
        | nil => simp at hLenCy; omega
        | cons _ _ => simpa using hLastCy
    have hcd : c < d := lt_trans hcy hyd
    rcases χ.isLabel1_or_isLabel2 hcd with hCD1 | hCD2
    · -- `cd` labeled 1: `c :: Cy.tail` is `(n - 2)`-cup starting at `c`.
      have hcR : χ.IsBlueCup (c :: Cy.tail) := label1_extend_left hCD1 hR_cup hTailCy
      have hcR_len : (c :: Cy.tail).length = n - 2 := by simp [hR_len]; omega
      rcases χ.isLabel1_or_isLabel2 hxc with hXC1 | hXC2
      · -- `xc` labeled 1: `x :: c :: Cy.tail` (from `x` to `r₀`) interweaves with `Cx ++ [y]` (`p₀` to `y`).
        have hxcR : χ.IsBlueCup (x :: c :: Cy.tail) := label1_extend_left hXC1 hcR rfl
        have hxcR_last : (x :: c :: Cy.tail).getLast? = some r₀ := by
          rw [getLast?_cons_ne_nil _ (by simp),
            getLast?_cons_ne_nil _ (by intro h; rw [h] at hR_len; simp at hR_len; omega), hR_last]
        have hxcR_laced : χ.IsLacedCupAt n x r₀ :=
          ⟨⟨x :: c :: Cy.tail, hxcR, by simp [hcR_len]; omega, rfl, hxcR_last⟩,
            n - 2, 1, by omega, le_rfl, by omega,
            ⟨Cx, hCupCx, hLenCx, hLastCx⟩, ⟨[r₀], IsBlueCup.single r₀, rfl, rfl⟩⟩
        exact ⟨p₀, y, x, r₀, hp0x, le_of_lt hxy, hy0r, hCxy_laced, hxcR_laced⟩
      · -- `xc` labeled 2: `Cx ++ [c]` (from `p₀` to `c`) interweaves with `C0` (`x` to `y`).
        have hCxc : χ.IsBlueCup (Cx ++ [c]) := label2_extend_right hNoCap4 hXC2 hCupCx hLastCx
        have hCxc_head : (Cx ++ [c]).head? = some p₀ := by
          rw [List.head?_append_of_ne_nil _ (by intro h; simp [h] at hLenCx; omega)]
          exact hHeadCx
        have hCxc_laced : χ.IsLacedCupAt n p₀ c :=
          ⟨⟨Cx ++ [c], hCxc, by simp [hLenCx]; omega, hCxc_head, by simp⟩,
            1, n - 2, le_rfl, by omega, by omega,
            ⟨[p₀], IsBlueCup.single p₀, rfl, rfl⟩, ⟨c :: Cy.tail, hcR, hcR_len, rfl⟩⟩
        exact ⟨p₀, c, x, y, hp0x, le_of_lt hxc, hcy, hCxc_laced, hC0_laced⟩
    · -- `cd` labeled 2: `C0.dropLast ++ [d]` (from `x` to `d`) interweaves with `Cx ++ [y]` (`p₀` to `y`).
      have hxQd : χ.IsBlueCup (C0.dropLast ++ [d]) :=
        label2_extend_right hNoCap4 hCD2 hxQ_cup hDropC0
      have hxQd_head : (C0.dropLast ++ [d]).head? = some x := by
        rw [List.head?_append_of_ne_nil _ (by intro h; simp [h] at hxQ_len; omega)]
        exact hxQ_head
      have hxQd_laced : χ.IsLacedCupAt n x d :=
        ⟨⟨C0.dropLast ++ [d], hxQd, by simp [hxQ_len]; omega, hxQd_head, by simp⟩,
          n - 2, 1, by omega, le_rfl, by omega,
          ⟨Cx, hCupCx, hLenCx, hLastCx⟩, ⟨[d], IsBlueCup.single d, rfl, rfl⟩⟩
      exact ⟨p₀, y, x, d, hp0x, le_of_lt hxy, hyd, hCxy_laced, hxQd_laced⟩

/-! ## Section D: Row Nonemptiness and Baek Theorem 5.10 -/

/-- Baek Lemma 5.6 & 5.7 combined: if `pMax = max L(S)` ends an `(n - 2)`-cup and `qMin = min R(S)`
starts an `(n - 2)`-cup (`n ≥ 4`), then `χ` contains a pair of interweaved laced `(n - 1)`-cups. -/
lemma baek_lemma_5_6_and_5_7 {N n : ℕ} {χ : OrderedTripleColoring N} (hn : 4 ≤ n)
    (hNoCap4 : ¬ χ.HasRedCap 4) (hNoCupN : ¬ χ.HasBlueCup n)
    (hHasN1 : χ.HasBlueCup (n - 1)) :
    (∃ qMin : Fin N,
      (∃ p, χ.HasCupFromTo (n - 1) p qMin) ∧
      (∀ p q, χ.HasCupFromTo (n - 1) p q → qMin ≤ q) ∧
      ¬ χ.HasCupStarting (n - 2) qMin) ∨
    (∃ pMax : Fin N,
      (∃ q, χ.HasCupFromTo (n - 1) pMax q) ∧
      (∀ p q, χ.HasCupFromTo (n - 1) p q → p ≤ pMax) ∧
      ¬ χ.HasCupEnding (n - 2) pMax) ∨
    χ.HasInterweavedLacedPair n := by
  rcases hHasN1 with ⟨C0, hC0, hLen0⟩
  have hEnds0 : ∃ p₀ q₀, C0.head? = some p₀ ∧ C0.getLast? = some q₀ := by
    cases C0 with
    | nil => simp at hLen0; omega
    | cons p₀ rest =>
      cases hEq : (p₀ :: rest).getLast? with
      | none => rw [List.getLast?_eq_none_iff] at hEq; simp at hEq
      | some q₀ => exact ⟨p₀, q₀, rfl, rfl⟩
  rcases hEnds0 with ⟨p₀, q₀, hH0, hL0⟩
  let Lset : Finset (Fin N) := Finset.univ.filter (fun p => ∃ q, χ.HasCupFromTo (n - 1) p q)
  let Rset : Finset (Fin N) := Finset.univ.filter (fun q => ∃ p, χ.HasCupFromTo (n - 1) p q)
  have hLNe : Lset.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q₀, C0, hC0, hLen0, hH0, hL0⟩⟩
  have hRNe : Rset.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p₀, C0, hC0, hLen0, hH0, hL0⟩⟩
  let pS : Fin N := Lset.max' hLNe
  let qS : Fin N := Rset.min' hRNe
  have hpSMem : ∃ q', χ.HasCupFromTo (n - 1) pS q' :=
    (Finset.mem_filter.mp (Finset.max'_mem Lset hLNe)).2
  have hqSMem : ∃ p', χ.HasCupFromTo (n - 1) p' qS :=
    (Finset.mem_filter.mp (Finset.min'_mem Rset hRNe)).2
  have hpS_max : ∀ p q, χ.HasCupFromTo (n - 1) p q → p ≤ pS := fun p q h =>
    Finset.le_max' Lset p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, h⟩)
  have hqS_min : ∀ p q, χ.HasCupFromTo (n - 1) p q → qS ≤ q := fun p q h =>
    Finset.min'_le Rset q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, h⟩)
  -- Lemma 5.6: `pS ≤ qS`.
  have hpSqS : pS ≤ qS := by
    by_contra hGt
    have hlt : qS < pS := lt_of_not_ge hGt
    rcases hpSMem with ⟨q', C_r, hCr, hCrLen, hCrHead, _⟩
    rcases hqSMem with ⟨p', C_l, hCl, hClLen, _, hClLast⟩
    rcases χ.isLabel1_or_isLabel2 hlt with h1 | h2
    · exact hNoCupN ⟨qS :: C_r, label1_extend_left h1 hCr hCrHead, by simp [hCrLen]; omega⟩
    · exact hNoCupN ⟨C_l ++ [pS], label2_extend_right hNoCap4 h2 hCl hClLast, by simp [hClLen]; omega⟩
  by_cases hStartQ : χ.HasCupStarting (n - 2) qS
  swap
  · exact Or.inl ⟨qS, hqSMem, hqS_min, hStartQ⟩
  by_cases hEndP : χ.HasCupEnding (n - 2) pS
  swap
  · exact Or.inr (Or.inl ⟨pS, hpSMem, hpS_max, hEndP⟩)
  right; right
  rcases hqSMem with ⟨p', hCl⟩
  rcases hpSMem with ⟨q', hCr⟩
  have hp'Le : p' ≤ pS := hpS_max p' qS hCl
  have hq'Ge : qS ≤ q' := hqS_min pS q' hCr
  by_cases hEqP : p' = pS
  · subst hEqP
    exact baek_lemma_5_3 hn hNoCap4 hCl hEndP hStartQ
  by_cases hEqQ : qS = q'
  · subst hEqQ
    exact baek_lemma_5_3 hn hNoCap4 hCr hEndP hStartQ
  have hCl_laced : χ.IsLacedCupAt n p' qS :=
    ⟨hCl, 1, n - 2, le_rfl, by omega, by omega,
      ⟨[p'], IsBlueCup.single p', rfl, rfl⟩, hStartQ⟩
  have hCr_laced : χ.IsLacedCupAt n pS q' :=
    ⟨hCr, n - 2, 1, by omega, le_rfl, by omega,
      hEndP, ⟨[q'], IsBlueCup.single q', rfl, rfl⟩⟩
  exact ⟨p', qS, pS, q', lt_of_le_of_ne hp'Le hEqP, hpSqS, lt_of_le_of_ne hq'Ge hEqQ,
    hCl_laced, hCr_laced⟩

/-- Baek Lemma 5.9: Every `β`-row `R_i(S) = {p | β(p) = i}` (`1 ≤ i ≤ n - 1`) is nonempty whenever
`χ` is `n`-cup-free and contains at least one `(n - 1)`-cup. -/
lemma baek_lemma_5_9 {N n : ℕ} {χ : OrderedTripleColoring N} (hn : 3 ≤ n)
    (hNoCupN : ¬ χ.HasBlueCup n) (hHasN1 : χ.HasBlueCup (n - 1)) :
    ∀ i : ℕ, 1 ≤ i → i ≤ n - 1 → (Finset.univ.filter (fun p : Fin N => χ.betaStat p = i)).Nonempty := by
  let Up : ℕ → Finset (Fin N) := fun i => Finset.univ.filter (fun p : Fin N => i ≤ χ.betaStat p)
  have hUpNe : ∀ i, 1 ≤ i → i ≤ n - 1 → (Up i).Nonempty := by
    intro i _ hi
    rcases hHasN1 with ⟨C, hC, hLen⟩
    cases hEq : C.getLast? with
    | none => rw [List.getLast?_eq_none_iff] at hEq; subst hEq; simp at hLen; omega
    | some q =>
      refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hBdd : BddAbove {k : ℕ | χ.HasCupEnding k q} := by
        refine ⟨n - 1, fun k hk => ?_⟩
        rcases hk with ⟨D, hD, rfl, _⟩
        by_contra hGt
        have hGe : n ≤ D.length := by omega
        exact hNoCupN ⟨D.take n, isBlueCup_take n hD, by rw [List.length_take]; omega⟩
      have hN1 : n - 1 ≤ χ.betaStat q := le_csSup hBdd ⟨C, hC, hLen, hEq⟩
      omega
  intro i hi1 hiN
  by_cases hiTop : i = n - 1
  · subst hiTop
    rcases hUpNe (n - 1) (by omega) le_rfl with ⟨q, hq⟩
    have hGe : n - 1 ≤ χ.betaStat q := (Finset.mem_filter.mp hq).2
    have hLe : χ.betaStat q ≤ n - 1 := (betaStat_spec (by omega) hNoCupN q).2.1
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  · have hiLt : i < n - 1 := by omega
    let x_i := (Up i).min' (hUpNe i hi1 hiN)
    let x_next := (Up (i + 1)).min' (hUpNe (i + 1) (by omega) (by omega))
    have hx_next_ge : i + 1 ≤ χ.betaStat x_next :=
      (Finset.mem_filter.mp (Finset.min'_mem (Up (i + 1)) _)).2
    obtain ⟨_, _, C_next, hCupNext, hLenNext, hLastNext⟩ := betaStat_spec (by omega) hNoCupN x_next
    have hLenGe2 : 2 ≤ C_next.length := by omega
    have hHeadNext_exists : ∃ a, C_next.head? = some a := by
      cases C_next with | nil => simp at hLenGe2 | cons a _ => exact ⟨a, rfl⟩
    rcases hHeadNext_exists with ⟨a_head, hHeadNext⟩
    obtain ⟨_, y, _, hDropY, hyLt, _, _, _, _⟩ :=
      decompose_cup_ends hCupNext hLenGe2 hHeadNext hLastNext
    -- `C_next.dropLast` has length `≥ i` and ends at `y`, so `i ≤ β(y)`!
    have hY_ge_i : i ≤ χ.betaStat y := by
      have hDL : χ.IsBlueCup C_next.dropLast := isBlueCup_dropLast hCupNext
      have hDLLen : i ≤ C_next.dropLast.length := by simp [hLenNext]; omega
      have hBdd : BddAbove {k : ℕ | χ.HasCupEnding k y} := by
        refine ⟨n - 1, fun k hk => ?_⟩
        rcases hk with ⟨D, hD, rfl, _⟩
        by_contra hGt
        have hGe : n ≤ D.length := by omega
        exact hNoCupN ⟨D.take n, isBlueCup_take n hD, by rw [List.length_take]; omega⟩
      have hLe : C_next.dropLast.length ≤ χ.betaStat y :=
        le_csSup hBdd ⟨C_next.dropLast, hDL, rfl, hDropY⟩
      omega
    have hxi_lt : x_i < x_next :=
      lt_of_le_of_lt (Finset.min'_le (Up i) y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY_ge_i⟩)) hyLt
    have hxi_ge : i ≤ χ.betaStat x_i := (Finset.mem_filter.mp (Finset.min'_mem (Up i) _)).2
    have hxi_not_next : ¬ (i + 1 ≤ χ.betaStat x_i) := by
      intro hGeNext
      have := Finset.min'_le (Up (i + 1)) x_i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGeNext⟩)
      exact lt_irrefl _ (lt_of_lt_of_le hxi_lt this)
    exact ⟨x_i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩

private lemma one_sided_row_deletion_step {N n : ℕ} {χ : OrderedTripleColoring N} (hn : 4 ≤ n)
    (hCard : (n - 1).choose 2 + 2 ≤ N)
    (hNoCap4 : ¬ χ.HasRedCap 4) (hNoCupN : ¬ χ.HasBlueCup n)
    (hHasN1 : χ.HasBlueCup (n - 1))
    (ih : ∀ {M : ℕ} (χ' : OrderedTripleColoring M),
      (n - 2).choose 2 + 2 ≤ M → ¬ χ'.HasRedCap 4 → ¬ χ'.HasBlueCup (n - 1) →
      χ'.HasInterweavedLacedPair (n - 1))
    {qS : Fin N}
    (hqSMem : ∃ p, χ.HasCupFromTo (n - 1) p qS)
    (hqS_min : ∀ p q, χ.HasCupFromTo (n - 1) p q → qS ≤ q)
    (hNoStartQ : ¬ χ.HasCupStarting (n - 2) qS) :
    χ.HasInterweavedLacedPair n := by
  have hRowNe : ∀ i : ℕ, 1 ≤ i → i ≤ n - 1 →
      (Finset.univ.filter (fun p : Fin N => χ.betaStat p = i)).Nonempty :=
    baek_lemma_5_9 (by omega) hNoCupN hHasN1
  let rowSet : ℕ → Finset (Fin N) := fun i => Finset.univ.filter (fun p : Fin N => χ.betaStat p = i)
  let xRow : ∀ i : Fin (n - 2), Fin N := fun i =>
    (rowSet (i.1 + 1)).min' (hRowNe (i.1 + 1) (by omega) (by omega))
  have hxRow_beta : ∀ i : Fin (n - 2), χ.betaStat (xRow i) = i.1 + 1 := fun i =>
    (Finset.mem_filter.mp (Finset.min'_mem (rowSet (i.1 + 1)) _)).2
  have hxRow_min : ∀ (i : Fin (n - 2)) (p : Fin N), χ.betaStat p = i.1 + 1 → xRow i ≤ p :=
    fun i p hp => Finset.min'_le (rowSet (i.1 + 1)) p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
  have hxRow_inj : Function.Injective xRow := by
    intro i j hEq
    have := (hxRow_beta i).symm.trans ((congrArg χ.betaStat hEq).trans (hxRow_beta j))
    exact Fin.ext (by omega)
  let Δ : Finset (Fin N) := Finset.image xRow Finset.univ
  have hCardΔ : Δ.card = n - 2 := by
    rw [Finset.card_image_of_injective _ hxRow_inj, Finset.card_fin]
  let F' : Finset (Fin N) := Finset.univ \ Δ
  have hCardF' : (n - 2).choose 2 + 2 ≤ F'.card := by
    have hSub : Δ ⊆ Finset.univ := Finset.subset_univ _
    have hEqC : F'.card = N - (n - 2) := by
      dsimp [F']
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSub, Finset.card_univ, Fintype.card_fin, hCardΔ]
    have hPas : (n - 1).choose 2 = (n - 2).choose 1 + (n - 2).choose 2 := by
      rw [show n - 1 = (n - 2) + 1 by omega, Nat.choose_succ_succ]
    rw [Nat.choose_one_right] at hPas
    omega
  let χ' := χ.restrict F'
  let emb := F'.orderEmbOfFin rfl
  have hEmbNotΔ : ∀ u' : Fin F'.card, emb u' ∉ Δ := by
    intro u'
    have hMem := Finset.orderEmbOfFin_mem F' rfl u'
    exact (Finset.mem_sdiff.mp hMem).2
  -- Also characterize `qS`: every vertex `z` with `β(z) = n - 1` satisfies `qS ≤ z`, and `β(qS) = n - 1`.
  have hqS_le_of_beta_top : ∀ z : Fin N, χ.betaStat z = n - 1 → qS ≤ z := by
    intro z hz
    obtain ⟨_, _, Cz, hCz, hCzLen, hCzLast⟩ := betaStat_spec (by omega) hNoCupN z
    rw [hz] at hCzLen
    cases Cz with
    | nil => simp at hCzLen; omega
    | cons p₁ rest =>
      exact hqS_min p₁ z ⟨p₁ :: rest, hCz, hCzLen, rfl, hCzLast⟩
  -- Consequence `(**)` of Baek p. 14 for any `(n - 2)`-cup `C'` in `χ'` starting at `u'`:
  have hStarStar : ∀ {u' : Fin F'.card} {C' : List (Fin F'.card)},
      χ'.IsBlueCup C' → C'.length = n - 2 → C'.head? = some u' →
      let x := emb u'
      x < qS ∧
      ∃ idx : Fin (n - 2),
        χ.betaStat x = idx.1 + 1 ∧
        xRow idx < x ∧
        χ.isLabel1 (xRow idx) x ∧
        χ.IsBlueCup (xRow idx :: C'.map emb) ∧
        χ.alphaStat (xRow idx) = 1 ∧
        χ.alphaStat x = 2 := by
    intro u' C' hC' hLen' hHead' x
    have hC : χ.IsBlueCup (C'.map emb) := (isBlueCup_map_restrict χ F' C').mp hC'
    have hLenC : (C'.map emb).length = n - 2 := by simp [hLen']
    have hHeadC : (C'.map emb).head? = some x := by rw [List.head?_map, hHead']; rfl
    -- (1) `x < qS`
    have hxqS : x < qS := by
      by_contra hGe
      have hLe : qS ≤ x := le_of_not_gt hGe
      by_cases hEq : qS = x
      · subst hEq
        exact hNoStartQ ⟨C'.map emb, hC, hLenC, hHeadC⟩
      · have hlt : qS < x := lt_of_le_of_ne hLe hEq
        rcases χ.isLabel1_or_isLabel2 hlt with h1 | h2
        · have hExt : χ.IsBlueCup (qS :: C'.map emb) := label1_extend_left h1 hC hHeadC
          have hTake : χ.IsBlueCup ((qS :: C'.map emb).take (n - 2)) := isBlueCup_take (n - 2) hExt
          have hTakeHead : ((qS :: C'.map emb).take (n - 2)).head? = some qS := by
            rw [show n - 2 = (n - 3) + 1 by omega, List.take_succ_cons]; rfl
          exact hNoStartQ ⟨_, hTake, by rw [List.length_take]; dsimp; rw [hLenC]; omega, hTakeHead⟩
        · rcases hqSMem with ⟨p', D, hD, hDLen, _, hDLast⟩
          exact hNoCupN ⟨D ++ [x], label2_extend_right hNoCap4 h2 hD hDLast, by simp [hDLen]; omega⟩
    -- (2) `1 ≤ β(x) ≤ n - 2`
    obtain ⟨hBeta1, hBetaMax, _⟩ := betaStat_spec (by omega) hNoCupN x
    have hBetaNeTop : χ.betaStat x ≠ n - 1 := by
      intro hTop
      exact lt_irrefl _ (lt_of_lt_of_le hxqS (hqS_le_of_beta_top x hTop))
    let idx : Fin (n - 2) := ⟨χ.betaStat x - 1, by omega⟩
    have hIdxEq : χ.betaStat x = idx.1 + 1 := by dsimp [idx]; omega
    -- (3) `xRow idx < x` and `isLabel1 (xRow idx) x`
    have hxLe : xRow idx ≤ x := hxRow_min idx x hIdxEq
    have hxNe : xRow idx ≠ x := by
      intro hEq
      have hIn : x ∈ Δ := by rw [← hEq]; exact Finset.mem_image_of_mem xRow (Finset.mem_univ idx)
      exact hEmbNotΔ u' hIn
    have hxLt : xRow idx < x := lt_of_le_of_ne hxLe hxNe
    have ⟨hLab1, hAlphaLt⟩ := row_isLabel1_and_alpha_lt (by omega) hNoCap4 hNoCupN hxLt
      ((hxRow_beta idx).trans hIdxEq.symm)
    have hExtCup : χ.IsBlueCup (xRow idx :: C'.map emb) := label1_extend_left hLab1 hC hHeadC
    -- (4a) `α(xRow idx) = 1`
    obtain ⟨hAx1, _, hAxAtt⟩ := alphaStat_spec (by omega) hNoCupN (xRow idx)
    have hAxEq1 : χ.alphaStat (xRow idx) = 1 := by
      rcases hAxAtt with h1 | ⟨w, Dw, hDw, _, hDwLast, hDwPen, hLabW⟩
      · exact h1
      · exfalso
        have hwExt : χ.IsBlueCup (w :: xRow idx :: C'.map emb) :=
          label1_extend_left hLabW hExtCup rfl
        exact hNoCupN ⟨w :: xRow idx :: C'.map emb, hwExt, by simp [hLenC]; omega⟩
    -- (4b) `α(x) = 2`
    obtain ⟨_, _, hXAtt⟩ := alphaStat_spec (by omega) hNoCupN x
    have hXGe2 : 2 ≤ χ.alphaStat x := by omega
    have hXEq2 : χ.alphaStat x = 2 := by
      by_contra hNe2
      have hXGe3 : 3 ≤ χ.alphaStat x := by omega
      rcases hXAtt with h1 | ⟨w, Dx, hDx, hDxLen, hDxLast, hDxPen, hLabWx⟩
      · omega
      · -- Glue `Dx` (ending at `x` with label-1 edge `(w, x)`, length `≥ 3`) with `C'.map emb` (length `n - 2 ≥ 2`)!
        have hTailHead : ∃ y, (C'.map emb).tail.head? = some y ∧ x < y := by
          cases hCM : C'.map emb with
          | nil => rw [hCM] at hLenC; simp at hLenC; omega
          | cons x₀ t =>
            rw [hCM] at hHeadC hC hLenC
            simp only [List.head?_cons, Option.some.injEq] at hHeadC; subst x₀
            cases t with
            | nil => simp at hLenC; omega
            | cons y rest =>
              exact ⟨y, rfl, (List.pairwise_cons.mp (isBlueCup_pairwise_lt hC)).1 y (by simp)⟩
        rcases hTailHead with ⟨y, hTH, hxy⟩
        have hGlued : χ.IsBlueCup (Dx ++ (C'.map emb).tail) :=
          isBlueCup_glue hDx hC hDxLast hHeadC (fun u z hu hz => by
            rw [hDxPen, Option.some.injEq] at hu
            rw [hTH, Option.some.injEq] at hz
            subst hu; subst hz
            exact hLabWx.2 y hxy)
        have hGluedLen : n ≤ (Dx ++ (C'.map emb).tail).length := by
          rw [List.length_append, List.length_tail, hDxLen, hLenC]; omega
        exact hNoCupN ⟨(Dx ++ (C'.map emb).tail).take n, isBlueCup_take n hGlued,
          by rw [List.length_take]; omega⟩
    exact ⟨hxqS, idx, hIdxEq, hxLt, hLab1, hExtCup, hAxEq1, hXEq2⟩
  -- `χ'` is `4`-cap-free and `(n - 1)`-cup-free!
  have hNoCap4' : ¬ χ'.HasRedCap 4 := by
    rintro ⟨A', hA', hALen⟩
    exact hNoCap4 ⟨A'.map emb, (isRedCap_map_restrict χ F' A').mp hA', by simp [hALen]⟩
  have hNoCupN1' : ¬ χ'.HasBlueCup (n - 1) := by
    rintro ⟨C₀', hC₀', hLen₀'⟩
    have hHead₀ : ∃ u', C₀'.head? = some u' := by
      cases C₀' with | nil => simp at hLen₀'; omega | cons u' _ => exact ⟨u', rfl⟩
    rcases hHead₀ with ⟨u', hH₀⟩
    have hTake' : χ'.IsBlueCup (C₀'.take (n - 2)) := isBlueCup_take (n - 2) hC₀'
    have hTakeLen' : (C₀'.take (n - 2)).length = n - 2 := by rw [List.length_take, hLen₀']; omega
    have hTakeHead' : (C₀'.take (n - 2)).head? = some u' := by
      cases C₀' with
      | nil => simp at hLen₀'; omega
      | cons u₀ _ =>
        simp only [List.head?_cons, Option.some.injEq] at hH₀; subst u₀
        rw [show n - 2 = (n - 3) + 1 by omega, List.take_succ_cons]; rfl
    obtain ⟨_, idx, _, _, hLab1, _, _, _⟩ := hStarStar hTake' hTakeLen' hTakeHead'
    have hC₀ : χ.IsBlueCup (C₀'.map emb) := (isBlueCup_map_restrict χ F' C₀').mp hC₀'
    have hHeadC₀ : (C₀'.map emb).head? = some (emb u') := by rw [List.head?_map, hH₀]; rfl
    exact hNoCupN ⟨xRow idx :: C₀'.map emb, label1_extend_left hLab1 hC₀ hHeadC₀,
      by simp [hLen₀']; omega⟩
  -- Apply IH to `χ'`!
  obtain ⟨p₁', r₁', p₂', r₂', hp12', h21', hr12', hL1', hL2'⟩ := ih χ' hCardF' hNoCap4' hNoCupN1'
  rcases hL1'.1 with ⟨C₁', hC₁', hLen₁', hHead₁', hLast₁'⟩
  rcases hL2'.1 with ⟨C₂', hC₂', hLen₂', hHead₂', hLast₂'⟩
  obtain ⟨hp1_lt_qS, idx₁, hBetaP1, hx1_lt_p1, hLab1_1, hExt1, hAx1, hAp1⟩ :=
    hStarStar hC₁' hLen₁' hHead₁'
  obtain ⟨hp2_lt_qS, idx₂, hBetaP2, hx2_lt_p2, hLab1_2, hExt2, hAx2, hAp2⟩ :=
    hStarStar hC₂' hLen₂' hHead₂'
  -- Show `xRow idx₁ < xRow idx₂` via vertical column monotonicity!
  have hp1_lt_p2 : emb p₁' < emb p₂' := emb.strictMono hp12'
  have hBeta1_lt_2 : χ.betaStat (emb p₁') < χ.betaStat (emb p₂') :=
    (col_isLabel2_and_beta_lt (by omega) hNoCap4 hNoCupN hp1_lt_p2 (hAp1.trans hAp2.symm)).2
  have hIdx1_lt_2 : idx₁.1 + 1 < idx₂.1 + 1 := by omega
  have hxRow1_lt_2 : xRow idx₁ < xRow idx₂ := by
    by_contra hGe
    have hLe : xRow idx₂ ≤ xRow idx₁ := le_of_not_gt hGe
    have hNe : xRow idx₂ ≠ xRow idx₁ := fun h => by have := hxRow_inj h; omega
    have hLtRev : xRow idx₂ < xRow idx₁ := lt_of_le_of_ne hLe hNe
    have hBRev := (col_isLabel2_and_beta_lt (by omega) hNoCap4 hNoCupN hLtRev (hAx2.trans hAx1.symm)).2
    rw [hxRow_beta idx₂, hxRow_beta idx₁] at hBRev
    omega
  -- Helper showing each extended `(n - 1)`-cup `xRow idx_ε :: C_ε'.map emb` is laced in `χ`!
  have hLiftLaced : ∀ {p' r' : Fin F'.card} {C' : List (Fin F'.card)} {idx : Fin (n - 2)},
      p' ≤ r' → emb p' < qS →
      χ'.IsLacedCupAt (n - 1) p' r' →
      χ'.IsBlueCup C' → C'.length = n - 2 → C'.head? = some p' → C'.getLast? = some r' →
      χ.betaStat (emb p') = idx.1 + 1 →
      χ.IsBlueCup (xRow idx :: C'.map emb) →
      χ.IsLacedCupAt n (xRow idx) (emb r') := by
    intro p' r' C' idx _ hpLtQ hL' _ hCLen' _ hCLast' hBetaP hExt
    have hExtLast : (xRow idx :: C'.map emb).getLast? = some (emb r') := by
      have hNeNil : C'.map emb ≠ [] := by intro h; have := congrArg List.length h; simp [hCLen'] at this; omega
      rw [getLast?_cons_ne_nil _ hNeNil, List.getLast?_map, hCLast']; rfl
    rcases hL'.2 with ⟨a, b, ha, hb, hab, ⟨Cp', hCp', hCpLen', hCpLast'⟩, ⟨Cr', hCr', hCrLen', hCrHead'⟩⟩
    have hCpHead : ∃ z', Cp'.head? = some z' := by
      cases Cp' with | nil => simp at hCpLen'; omega | cons z' _ => exact ⟨z', rfl⟩
    rcases hCpHead with ⟨z', hCpH'⟩
    have hz_le_p : emb z' ≤ emb p' := by
      have hBds := list_head_last_bounds_of_pairwise_lt (isBlueCup_pairwise_lt hCp') hCpH' hCpLast'
      exact emb.monotone (hBds.2.2.1 p' hBds.2.1)
    have hz_lt_qS : emb z' < qS := lt_of_le_of_lt hz_le_p hpLtQ
    obtain ⟨hBz1, hBzMax, _⟩ := betaStat_spec (by omega) hNoCupN (emb z')
    have hBzNeTop : χ.betaStat (emb z') ≠ n - 1 := fun hTop =>
      lt_irrefl _ (lt_of_lt_of_le hz_lt_qS (hqS_le_of_beta_top _ hTop))
    let idxZ : Fin (n - 2) := ⟨χ.betaStat (emb z') - 1, by omega⟩
    have hIdxZEq : χ.betaStat (emb z') = idxZ.1 + 1 := by dsimp [idxZ]; omega
    have hxz_le : xRow idxZ ≤ emb z' := hxRow_min idxZ (emb z') hIdxZEq
    have hxz_ne : xRow idxZ ≠ emb z' := fun hEq =>
      hEmbNotΔ z' (by rw [← hEq]; exact Finset.mem_image_of_mem xRow (Finset.mem_univ idxZ))
    have hLabZ : χ.isLabel1 (xRow idxZ) (emb z') :=
      (row_isLabel1_and_alpha_lt (by omega) hNoCap4 hNoCupN (lt_of_le_of_ne hxz_le hxz_ne)
        ((hxRow_beta idxZ).trans hIdxZEq.symm)).1
    have hCp : χ.IsBlueCup (Cp'.map emb) := (isBlueCup_map_restrict χ F' Cp').mp hCp'
    have hCpExt : χ.IsBlueCup (xRow idxZ :: Cp'.map emb) :=
      label1_extend_left hLabZ hCp (by rw [List.head?_map, hCpH']; rfl)
    have hCpExtLast : (xRow idxZ :: Cp'.map emb).getLast? = some (emb p') := by
      have hNeNil : Cp'.map emb ≠ [] := by intro h; have := congrArg List.length h; simp [hCpLen'] at this; omega
      rw [getLast?_cons_ne_nil _ hNeNil, List.getLast?_map, hCpLast']; rfl
    have hBddP : BddAbove {k : ℕ | χ.HasCupEnding k (emb p')} := by
      refine ⟨n - 1, fun k hk => ?_⟩
      rcases hk with ⟨D, hD, rfl, _⟩
      by_contra hGt
      have hGe : n ≤ D.length := by omega
      exact hNoCupN ⟨D.take n, isBlueCup_take n hD, by rw [List.length_take]; omega⟩
    have hA1_le_beta : a + 1 ≤ idx.1 + 1 := by
      rw [← hBetaP]
      exact le_csSup hBddP ⟨xRow idxZ :: Cp'.map emb, hCpExt, by simp [hCpLen'], hCpExtLast⟩
    -- Obtain a cup of exact length `a + 1` ending at `xRow idx` by dropping initial elements from an attaining cup of `β(xRow idx) = idx.1 + 1`!
    obtain ⟨_, _, Dx, hDx, hDxLen, hDxLast⟩ := betaStat_spec (by omega) hNoCupN (xRow idx)
    rw [hxRow_beta idx] at hDxLen
    let Dx' := Dx.drop ((idx.1 + 1) - (a + 1))
    have hDx'Cup : χ.IsBlueCup Dx' := isBlueCup_drop _ hDx
    have hDx'Len : Dx'.length = a + 1 := by simp [Dx', hDxLen]; omega
    have hDx'Last : Dx'.getLast? = some (xRow idx) := by
      have hSplit : Dx.take ((idx.1 + 1) - (a + 1)) ++ Dx' = Dx := List.take_append_drop _ Dx
      have hNeNil : Dx' ≠ [] := by intro h; simp [h] at hDx'Len
      rw [← hDxLast, ← hSplit, List.getLast?_append_of_ne_nil _ hNeNil]
    have hCr : χ.IsBlueCup (Cr'.map emb) := (isBlueCup_map_restrict χ F' Cr').mp hCr'
    exact ⟨⟨xRow idx :: C'.map emb, hExt, by simp [hCLen']; omega, rfl, hExtLast⟩,
      a + 1, b, by omega, hb, by omega,
      ⟨Dx', hDx'Cup, hDx'Len, hDx'Last⟩,
      ⟨Cr'.map emb, hCr, by simp [hCrLen'], by rw [List.head?_map, hCrHead']; rfl⟩⟩
  have hp1_le_r1 : p₁' ≤ r₁' := by
    have hBds := list_head_last_bounds_of_pairwise_lt (isBlueCup_pairwise_lt hC₁') hHead₁' hLast₁'
    exact hBds.2.2.1 r₁' hBds.2.1
  have hp2_le_r2 : p₂' ≤ r₂' := by
    have hBds := list_head_last_bounds_of_pairwise_lt (isBlueCup_pairwise_lt hC₂') hHead₂' hLast₂'
    exact hBds.2.2.1 r₂' hBds.2.1
  exact ⟨xRow idx₁, emb r₁', xRow idx₂, emb r₂',
    hxRow1_lt_2,
    le_trans (le_of_lt hx2_lt_p2) (emb.monotone h21'),
    emb.strictMono hr12',
    hLiftLaced hp1_le_r1 hp1_lt_qS hL1' hC₁' hLen₁' hHead₁' hLast₁' hBetaP1 hExt1,
    hLiftLaced hp2_le_r2 hp2_lt_qS hL2' hC₂' hLen₂' hHead₂' hLast₂' hBetaP2 hExt2⟩

/-- **Baek Theorem 5.10**: For every `n ≥ 3` and every `4`-cap-free, `n`-cup-free ordered `3`-uniform
`2`-coloring `χ : OrderedTripleColoring N` with `(n - 1).choose 2 + 2 ≤ N`, `χ` contains a pair of
interweaved laced `(n - 1)`-cups. -/
theorem baek_theorem_5_10 :
    ∀ {n : ℕ}, 3 ≤ n →
      ∀ {N : ℕ} (χ : OrderedTripleColoring N),
        (n - 1).choose 2 + 2 ≤ N → ¬ χ.HasRedCap 4 → ¬ χ.HasBlueCup n →
        χ.HasInterweavedLacedPair n := by
  intro n hn
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 3 := ⟨n - 3, by omega⟩
  induction d with
  | zero =>
    intro N χ hCard _ _
    have hN3 : 3 ≤ N := by simpa using hCard
    let v0 : Fin N := ⟨0, by omega⟩
    let v1 : Fin N := ⟨1, by omega⟩
    let v2 : Fin N := ⟨2, by omega⟩
    have h01 : v0 < v1 := by simp [v0, v1, Fin.lt_def]
    have h12 : v1 < v2 := by simp [v1, v2, Fin.lt_def]
    refine ⟨v0, v1, v1, v2, h01, le_rfl, h12, ?_, ?_⟩
    · exact ⟨⟨[v0, v1], IsBlueCup.pair v0 v1 h01, rfl, rfl, rfl⟩,
        1, 1, le_rfl, le_rfl, rfl,
        ⟨[v0], IsBlueCup.single v0, rfl, rfl⟩, ⟨[v1], IsBlueCup.single v1, rfl, rfl⟩⟩
    · exact ⟨⟨[v1, v2], IsBlueCup.pair v1 v2 h12, rfl, rfl, rfl⟩,
        1, 1, le_rfl, le_rfl, rfl,
        ⟨[v1], IsBlueCup.single v1, rfl, rfl⟩, ⟨[v2], IsBlueCup.single v2, rfl, rfl⟩⟩
  | succ d ih =>
    intro N χ hCard hNoCap4 hNoCupN
    let n' := d + 4
    have hn4 : 4 ≤ n' := by dsimp [n']; omega
    have hHasN1 : χ.HasBlueCup (n' - 1) := by
      by_contra hNoN1
      have hLe := es_cap_cup_bound χ (by omega) (by omega) hNoCap4 hNoN1
      have hEq : (4 + (n' - 1) - 4).choose (4 - 2) = (d + 1 + 3 - 1).choose 2 := by
        dsimp [n']; congr 1; omega
      rw [hEq] at hLe
      omega
    rcases baek_lemma_5_6_and_5_7 hn4 hNoCap4 hNoCupN hHasN1 with
      ⟨qS, hqSMem, hqS_min, hNoStartQ⟩ | ⟨pS, hpSMem, hpS_max, hNoEndP⟩ | hDone
    · exact one_sided_row_deletion_step hn4 hCard hNoCap4 hNoCupN hHasN1
        (fun χ' => ih (by omega) χ') hqSMem hqS_min hNoStartQ
    · -- Mirror `χ` to `χ.mirror` so `pS` becomes `qS' = pS.rev`!
      have hNoCap4M : ¬ χ.mirror.HasRedCap 4 := by rwa [hasRedCap_mirror_iff]
      have hNoCupNM : ¬ χ.mirror.HasBlueCup n' := by rwa [hasBlueCup_mirror_iff]
      have hHasN1M : χ.mirror.HasBlueCup (n' - 1) := (hasBlueCup_mirror_iff χ (n' - 1)).mpr hHasN1
      have hqSMemM : ∃ p', χ.mirror.HasCupFromTo (n' - 1) p' pS.rev := by
        rcases hpSMem with ⟨q', C, hC, hLen, hHead, hLast⟩
        exact ⟨q'.rev, C.reverse.map Fin.rev, isBlueCup_mirror_revMap hC, by simp [hLen],
          by rw [List.head?_map, List.head?_reverse, hLast]; rfl,
          by rw [List.getLast?_map, List.getLast?_reverse, hHead]; rfl⟩
      have hqS_minM : ∀ p' q', χ.mirror.HasCupFromTo (n' - 1) p' q' → pS.rev ≤ q' := by
        rintro p' q' ⟨C, hC, hLen, hHead, hLast⟩
        have hC' := isBlueCup_mirror_revMap hC
        rw [mirror_mirror] at hC'
        have hOrig : χ.HasCupFromTo (n' - 1) q'.rev p'.rev :=
          ⟨C.reverse.map Fin.rev, hC', by simp [hLen],
            by rw [List.head?_map, List.head?_reverse, hLast]; rfl,
            by rw [List.getLast?_map, List.getLast?_reverse, hHead]; rfl⟩
        simpa [Fin.rev_rev] using Fin.rev_le_rev.mpr (hpS_max q'.rev p'.rev hOrig)
      have hNoStartQM : ¬ χ.mirror.HasCupStarting (n' - 2) pS.rev := by
        rintro ⟨C, hC, hLen, hHead⟩
        have hC' := isBlueCup_mirror_revMap hC
        rw [mirror_mirror] at hC'
        exact hNoEndP ⟨C.reverse.map Fin.rev, hC', by simp [hLen],
          by rw [List.getLast?_map, List.getLast?_reverse, hHead, Option.map_some, Fin.rev_rev]⟩
      have hPairM := one_sided_row_deletion_step hn4 hCard hNoCap4M hNoCupNM hHasN1M
        (fun χ' => ih (by omega) χ') hqSMemM hqS_minM hNoStartQM
      exact hasInterweavedLacedPair_mirror hPairM
    · exact hDone

/-- **Baek Theorem 2.7 (Combinatorial 4-Cap Theorem)**:
For every `n ≥ 3`, any ordered `3`-uniform `2`-coloring on `N ≥ (n - 1).choose 2 + 2` vertices
contains a red `4`-cap, a blue `n`-cup, or a weak `(3, n - 1)`-gon. -/
theorem four_cap_weak3Gon_bound {N n : ℕ} (hn : 3 ≤ n) (χ : OrderedTripleColoring N)
    (hCard : (n - 1).choose 2 + 2 ≤ N)
    (hNoCap4 : ¬ χ.HasRedCap 4) (hNoCupN : ¬ χ.HasBlueCup n) :
    χ.HasWeak3Gon n :=
  baek_lemma_5_2 hn hNoCap4 hNoCupN (baek_theorem_5_10 hn χ hCard hNoCap4 hNoCupN)

end OrderedTripleColoring

/-! ## Section E: Unrestricted Planar 4-Cap Upper Bound -/

section PlanarUnrestricted4Cap

open OrderedPlanarConfig

/-- **Baek Theorem 1.6 (Unrestricted Planar 4-Cap Upper Bound)**:
For every `n ≥ 4` and every `cfg : OrderedPlanarConfig N` (without any decomposability hypothesis),
`AvoidsCapCupGon n 4 n cfg → N ≤ (n - 1).choose 2 + 1`. -/
theorem unrestricted_4cap_upper_bound {N n : ℕ} (hn : 4 ≤ n) {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsCapCupGon n 4 n cfg) :
    N ≤ (n - 1).choose 2 + 1 := by
  by_contra hGt
  have hCard : (n - 1).choose 2 + 2 ≤ N := by omega
  let χ := OrderedTripleColoring.ofPlanar cfg
  have hNoRed4 : ¬ χ.HasRedCap 4 := by
    rintro ⟨A, hA, hLen⟩
    exact hAvoid.1 ⟨A, (OrderedTripleColoring.ofPlanar_isRedCap_iff cfg A).mp hA, hLen⟩
  have hNoBlueN : ¬ χ.HasBlueCup n := by
    rintro ⟨U, hU, hLen⟩
    exact hAvoid.2.1 ⟨U, (OrderedTripleColoring.ofPlanar_isBlueCup_iff cfg U).mp hU, hLen⟩
  obtain ⟨a, x, c, U, hax, hxc, hRed, hUCup', hULen, hUHead, hULast⟩ :=
    OrderedTripleColoring.four_cap_weak3Gon_bound (by omega) χ hCard hNoRed4 hNoBlueN
  have hUCup : IsCupChain cfg U := (OrderedTripleColoring.ofPlanar_isBlueCup_iff cfg U).mp hUCup'
  have hACap : IsCapChain cfg [a, x, c] :=
    (OrderedTripleColoring.ofPlanar_isRedCap_iff cfg [a, x, c]).mp
      (OrderedTripleColoring.IsRedCap.cons a x c [] hax hxc hRed
        (OrderedTripleColoring.IsRedCap.pair x c hxc))
  have hUBds := list_head_last_bounds_of_pairwise_lt hUCup.pairwise_lt hUHead hULast
  have hABds := list_head_last_bounds_of_pairwise_lt hACap.pairwise_lt rfl rfl
  have hConv := common_endpoints_cup_cap_disjoint_and_convex (lt_trans hax hxc) hUCup hACap
    hUBds.1 hUBds.2.1 hABds.1 hABds.2.1
    hUBds.2.2.1 hUBds.2.2.2 hABds.2.2.1 hABds.2.2.2
  let T := (U.toFinset ∪ ([a, x, c] : List (Fin N)).toFinset).image cfg.pts
  have hTSub : T ⊆ cfg.pointFinset := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact Finset.mem_image_of_mem cfg.pts (Finset.mem_univ i)
  have hTCard : T.card = n := by
    have hc : T.card + 2 = U.length + ([a, x, c] : List (Fin N)).length := hConv.2.1
    simp [hULen] at hc
    omega
  exact hAvoid.2.2 ⟨T, hTSub, hTCard, hConv.2.2⟩

end PlanarUnrestricted4Cap

end TruthMines.Results.PlanarHappyEndingProblem
