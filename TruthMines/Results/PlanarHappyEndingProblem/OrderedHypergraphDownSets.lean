module

public import TruthMines.Results.PlanarHappyEndingProblem.ProjectiveRootAndResidualTransfer
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Ordered 3-Uniform Hypergraph Colorings and Moshkovitz–Shapira Down-Set Bounds

This supporting module formalizes ordered `3`-uniform hypergraph `2`-colorings
(`OrderedTripleColoring`) induced by abscissa-ordered planar configurations and proves the
Moshkovitz–Shapira bounding-box down-set upper bound (`split_threshold_upper_bound`) together with the classical Erdős–Szekeres cap-cup bound
(`es_cap_cup_bound`, `planar_cap_cup_bound`), used directly in the unrestricted `4`-cap proof
and the balanced `(n - 1)`-cap / `(n - 1)`-cup split of the general `ES(n)` upper bound.
-/

@[expose] public section

namespace TruthMines.Results.PlanarHappyEndingProblem

open scoped Classical

/-- An abstract 2-coloring of ordered triples on `Fin N` (`isCup i j k = true` for blue/cup,
`false` for red/cap), generalizing planar `OrderedPlanarConfig N` (Baek–Balko Section 2.2). -/
structure OrderedTripleColoring (N : ℕ) where
  isCup : Fin N → Fin N → Fin N → Bool

namespace OrderedTripleColoring

/-- Canonical ordered 3-uniform hypergraph coloring induced by a planar `OrderedPlanarConfig N`. -/
noncomputable def ofPlanar {N : ℕ} (cfg : OrderedPlanarConfig N) : OrderedTripleColoring N where
  isCup := fun i j k => decide (0 < orient (cfg.pts i) (cfg.pts j) (cfg.pts k))

inductive IsBlueCup {N : ℕ} (χ : OrderedTripleColoring N) : List (Fin N) → Prop
  | nil : IsBlueCup χ []
  | single (a : Fin N) : IsBlueCup χ [a]
  | pair (a b : Fin N) (hab : a < b) : IsBlueCup χ [a, b]
  | cons (a b c : Fin N) (rest : List (Fin N))
      (hab : a < b) (hbc : b < c) (hBlue : χ.isCup a b c = true)
      (hTail : IsBlueCup χ (b :: c :: rest)) :
      IsBlueCup χ (a :: b :: c :: rest)

inductive IsRedCap {N : ℕ} (χ : OrderedTripleColoring N) : List (Fin N) → Prop
  | nil : IsRedCap χ []
  | single (a : Fin N) : IsRedCap χ [a]
  | pair (a b : Fin N) (hab : a < b) : IsRedCap χ [a, b]
  | cons (a b c : Fin N) (rest : List (Fin N))
      (hab : a < b) (hbc : b < c) (hRed : χ.isCup a b c = false)
      (hTail : IsRedCap χ (b :: c :: rest)) :
      IsRedCap χ (a :: b :: c :: rest)

def HasRedCap {N : ℕ} (χ : OrderedTripleColoring N) (a : ℕ) : Prop :=
  ∃ l : List (Fin N), IsRedCap χ l ∧ l.length = a

def HasBlueCup {N : ℕ} (χ : OrderedTripleColoring N) (u : ℕ) : Prop :=
  ∃ l : List (Fin N), IsBlueCup χ l ∧ l.length = u

/-- An abstract split `k`-gon (Baek–Balko Section 2.2): a red cap `A` (`|A| ≥ 2`) and a blue cup
`U` (`|U| ≥ 2`) sharing their **rightmost** vertex `v` with `|A| + |U| = k + 2`. -/
def HasSplitKGon {N : ℕ} (χ : OrderedTripleColoring N) (k : ℕ) : Prop :=
  ∃ (v : Fin N) (A U : List (Fin N)),
    2 ≤ A.length ∧ 2 ≤ U.length ∧
    IsRedCap χ A ∧ IsBlueCup χ U ∧
    A.getLast? = some v ∧ U.getLast? = some v ∧
    A.length + U.length = k + 2

lemma ofPlanar_isBlueCup_iff {N : ℕ} (cfg : OrderedPlanarConfig N) (l : List (Fin N)) :
    IsBlueCup (ofPlanar cfg) l ↔ IsCupChain cfg l := by
  constructor
  · intro h
    induction h with
    | nil => exact IsCupChain.nil
    | single a => exact IsCupChain.single a
    | pair a b hab => exact IsCupChain.pair a b hab
    | cons a b c rest hab hbc hBlue _ ih =>
      simp only [ofPlanar, decide_eq_true_eq] at hBlue
      exact IsCupChain.cons a b c rest ⟨hab, hbc, hBlue⟩ ih
  · intro h
    induction h with
    | nil => exact IsBlueCup.nil
    | single a => exact IsBlueCup.single a
    | pair a b hab => exact IsBlueCup.pair a b hab
    | cons a b c rest hTurn _ ih =>
      refine IsBlueCup.cons a b c rest hTurn.1 hTurn.2.1 ?_ ih
      simp only [ofPlanar, decide_eq_true_eq]; exact hTurn.2.2

lemma ofPlanar_isRedCap_iff {N : ℕ} (cfg : OrderedPlanarConfig N) (l : List (Fin N)) :
    IsRedCap (ofPlanar cfg) l ↔ IsCapChain cfg l := by
  constructor
  · intro h
    induction h with
    | nil => exact IsCapChain.nil
    | single a => exact IsCapChain.single a
    | pair a b hab => exact IsCapChain.pair a b hab
    | cons a b c rest hab hbc hRed _ ih =>
      simp only [ofPlanar, decide_eq_false_iff_not, not_lt] at hRed
      have hNeg : orient (cfg.pts a) (cfg.pts b) (cfg.pts c) < 0 :=
        lt_of_le_of_ne hRed (cfg.genPos a b c hab hbc)
      exact IsCapChain.cons a b c rest ⟨hab, hbc, hNeg⟩ ih
  · intro h
    induction h with
    | nil => exact IsRedCap.nil
    | single a => exact IsRedCap.single a
    | pair a b hab => exact IsRedCap.pair a b hab
    | cons a b c rest hTurn _ ih =>
      refine IsRedCap.cons a b c rest hTurn.1 hTurn.2.1 ?_ ih
      simp only [ofPlanar, decide_eq_false_iff_not, not_lt]
      exact le_of_lt hTurn.2.2

end OrderedTripleColoring


/-- Exact binomial sum `S(a, u, k) = ∑_{i = k - a + 2}^u (k - 2).choose (i - 2)` written cleanly as
`∑_{t = 0}^{a + u - k - 2} (k - 2).choose ((k - a) + t)` for `(a, u, k)` with `max(a, u) ≤ k ≤ a + u - 2`. -/
def splitThresholdCount (a u k : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (a + u - k - 1), (k - 2).choose ((k - a) + t)

lemma splitThresholdCount_diag (k : ℕ) (hk : 2 ≤ k) :
    splitThresholdCount k k k = 2 ^ (k - 2) := by
  unfold splitThresholdCount
  have h1 : k + k - k - 1 = (k - 2) + 1 := by omega
  have h2 : k - k = 0 := Nat.sub_self k
  rw [h1, h2]
  simp only [zero_add]
  exact Nat.sum_range_choose (k - 2)

section SplitThresholdSection

namespace OrderedTripleColoring

lemma isRedCap_take {N : ℕ} {χ : OrderedTripleColoring N} :
    ∀ {l : List (Fin N)} (n : ℕ), IsRedCap χ l → IsRedCap χ (l.take n) := by
  intro l n h
  induction h generalizing n with
  | nil => simp [IsRedCap.nil]
  | single a =>
    cases n with
    | zero => simp [IsRedCap.nil]
    | succ m => simp [IsRedCap.single]
  | pair a b hab =>
    rcases n with _ | _ | m
    · simp [IsRedCap.nil]
    · simp [IsRedCap.single]
    · simp [IsRedCap.pair a b hab]
  | cons a b c rest hab hbc hRed _ ih =>
    rcases n with _ | _ | _ | m
    · simp [IsRedCap.nil]
    · simp [IsRedCap.single]
    · simp [IsRedCap.pair a b hab]
    · simpa [List.take_succ_cons] using IsRedCap.cons a b c (rest.take m) hab hbc hRed (ih (m + 2))

lemma isBlueCup_take {N : ℕ} {χ : OrderedTripleColoring N} :
    ∀ {l : List (Fin N)} (n : ℕ), IsBlueCup χ l → IsBlueCup χ (l.take n) := by
  intro l n h
  induction h generalizing n with
  | nil => simp [IsBlueCup.nil]
  | single a =>
    cases n with
    | zero => simp [IsBlueCup.nil]
    | succ m => simp [IsBlueCup.single]
  | pair a b hab =>
    rcases n with _ | _ | m
    · simp [IsBlueCup.nil]
    · simp [IsBlueCup.single]
    · simp [IsBlueCup.pair a b hab]
  | cons a b c rest hab hbc hBlue _ ih =>
    rcases n with _ | _ | _ | m
    · simp [IsBlueCup.nil]
    · simp [IsBlueCup.single]
    · simp [IsBlueCup.pair a b hab]
    · simpa [List.take_succ_cons] using IsBlueCup.cons a b c (rest.take m) hab hbc hBlue (ih (m + 2))

lemma isRedCap_snoc {N : ℕ} {χ : OrderedTripleColoring N} :
    ∀ {L : List (Fin N)} {x y z : Fin N},
      IsRedCap χ L → L.drop (L.length - 2) = [x, y] → y < z → χ.isCup x y z = false →
      IsRedCap χ (L ++ [z]) := by
  intro L x y z h hDrop hyz hRed
  induction h with
  | nil => simp at hDrop
  | single _ => simp at hDrop
  | pair a b hab =>
    simp only [List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero,
      List.cons.injEq, and_true] at hDrop
    rcases hDrop with ⟨rfl, rfl⟩
    exact IsRedCap.cons a b z [] hab hyz hRed (IsRedCap.pair b z hyz)
  | cons a b c rest hab hbc hRed0 _ ih =>
    cases rest with
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
        List.drop_succ_cons, List.drop_zero, List.cons.injEq, and_true] at hDrop
      rcases hDrop with ⟨rfl, rfl⟩
      exact IsRedCap.cons a b c [z] hab hbc hRed0
        (IsRedCap.cons b c z [] hbc hyz hRed (IsRedCap.pair c z hyz))
    | cons d rest' =>
      have hDrop' : (b :: c :: d :: rest').drop ((b :: c :: d :: rest').length - 2) = [x, y] := by
        simpa [List.length_cons, Nat.add_sub_cancel] using hDrop
      exact IsRedCap.cons a b c (d :: rest' ++ [z]) hab hbc hRed0 (ih hDrop')

lemma isBlueCup_snoc {N : ℕ} {χ : OrderedTripleColoring N} :
    ∀ {L : List (Fin N)} {x y z : Fin N},
      IsBlueCup χ L → L.drop (L.length - 2) = [x, y] → y < z → χ.isCup x y z = true →
      IsBlueCup χ (L ++ [z]) := by
  intro L x y z h hDrop hyz hBlue
  induction h with
  | nil => simp at hDrop
  | single _ => simp at hDrop
  | pair a b hab =>
    simp only [List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero,
      List.cons.injEq, and_true] at hDrop
    rcases hDrop with ⟨rfl, rfl⟩
    exact IsBlueCup.cons a b z [] hab hyz hBlue (IsBlueCup.pair b z hyz)
  | cons a b c rest hab hbc hBlue0 _ ih =>
    cases rest with
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
        List.drop_succ_cons, List.drop_zero, List.cons.injEq, and_true] at hDrop
      rcases hDrop with ⟨rfl, rfl⟩
      exact IsBlueCup.cons a b c [z] hab hbc hBlue0
        (IsBlueCup.cons b c z [] hbc hyz hBlue (IsBlueCup.pair c z hyz))
    | cons d rest' =>
      have hDrop' : (b :: c :: d :: rest').drop ((b :: c :: d :: rest').length - 2) = [x, y] := by
        simpa [List.length_cons, Nat.add_sub_cancel] using hDrop
      exact IsBlueCup.cons a b c (d :: rest' ++ [z]) hab hbc hBlue0 (ih hDrop')

lemma drop_length_sub_two_append {α : Type*} (L : List α) (x y : α) :
    (L ++ [x, y]).drop ((L ++ [x, y]).length - 2) = [x, y] := by
  simp [List.length_append]

lemma getLast_append_two {α : Type*} (L : List α) (x y : α) :
    (L ++ [x, y]).getLast? = some y := by
  simp

/-- Maximal length of a red cap in `χ` ending with `[..., x, y]`. -/
noncomputable def capEndAt {N : ℕ} (χ : OrderedTripleColoring N) (x y : Fin N) : ℕ :=
  sSup {l : ℕ | ∃ A : List (Fin N), IsRedCap χ A ∧ A.length = l ∧ ∃ A', A = A' ++ [x, y]}

/-- Maximal length of a blue cup in `χ` ending with `[..., x, y]`. -/
noncomputable def cupEndAt {N : ℕ} (χ : OrderedTripleColoring N) (x y : Fin N) : ℕ :=
  sSup {l : ℕ | ∃ U : List (Fin N), IsBlueCup χ U ∧ U.length = l ∧ ∃ U', U = U' ++ [x, y]}

lemma capEndAt_bddAbove {N a : ℕ} (χ : OrderedTripleColoring N) (hNoCap : ¬ HasRedCap χ a)
    (x y : Fin N) :
    BddAbove {l : ℕ | ∃ A : List (Fin N), IsRedCap χ A ∧ A.length = l ∧ ∃ A', A = A' ++ [x, y]} := by
  refine ⟨a, ?_⟩
  rintro l ⟨A, hA, rfl, _⟩
  by_contra hGt
  have hGe : a ≤ A.length := by omega
  exact hNoCap ⟨A.take a, isRedCap_take a hA, by simp [List.length_take, Nat.min_eq_left hGe]⟩

lemma cupEndAt_bddAbove {N u : ℕ} (χ : OrderedTripleColoring N) (hNoCup : ¬ HasBlueCup χ u)
    (x y : Fin N) :
    BddAbove {l : ℕ | ∃ U : List (Fin N), IsBlueCup χ U ∧ U.length = l ∧ ∃ U', U = U' ++ [x, y]} := by
  refine ⟨u, ?_⟩
  rintro l ⟨U, hU, rfl, _⟩
  by_contra hGt
  have hGe : u ≤ U.length := by omega
  exact hNoCup ⟨U.take u, isBlueCup_take u hU, by simp [List.length_take, Nat.min_eq_left hGe]⟩

lemma capEndAt_spec {N a : ℕ} (χ : OrderedTripleColoring N) (hNoCap : ¬ HasRedCap χ a)
    {x y : Fin N} (hxy : x < y) :
    2 ≤ capEndAt χ x y ∧ capEndAt χ x y ≤ a - 1 ∧
    ∃ A' : List (Fin N), IsRedCap χ (A' ++ [x, y]) ∧ (A' ++ [x, y]).length = capEndAt χ x y := by
  let S := {l : ℕ | ∃ A : List (Fin N), IsRedCap χ A ∧ A.length = l ∧ ∃ A', A = A' ++ [x, y]}
  have h2 : 2 ∈ S := ⟨[x, y], IsRedCap.pair x y hxy, rfl, [], rfl⟩
  have hBdd := capEndAt_bddAbove χ hNoCap x y
  have hMem : capEndAt χ x y ∈ S := Nat.sSup_mem ⟨2, h2⟩ hBdd
  have hGe2 : 2 ≤ capEndAt χ x y := le_csSup hBdd h2
  rcases hMem with ⟨A, hA, hLen, A', rfl⟩
  have hLt : (A' ++ [x, y]).length < a := by
    by_contra hGe
    have hGe' : a ≤ (A' ++ [x, y]).length := by omega
    have hLenTake : ((A' ++ [x, y]).take a).length = a := by
      rw [List.length_take, Nat.min_eq_left hGe']
    exact hNoCap ⟨(A' ++ [x, y]).take a, isRedCap_take a hA, hLenTake⟩
  exact ⟨hGe2, by omega, A', hA, hLen⟩

lemma cupEndAt_spec {N u : ℕ} (χ : OrderedTripleColoring N) (hNoCup : ¬ HasBlueCup χ u)
    {x y : Fin N} (hxy : x < y) :
    2 ≤ cupEndAt χ x y ∧ cupEndAt χ x y ≤ u - 1 ∧
    ∃ U' : List (Fin N), IsBlueCup χ (U' ++ [x, y]) ∧ (U' ++ [x, y]).length = cupEndAt χ x y := by
  let S := {l : ℕ | ∃ U : List (Fin N), IsBlueCup χ U ∧ U.length = l ∧ ∃ U', U = U' ++ [x, y]}
  have h2 : 2 ∈ S := ⟨[x, y], IsBlueCup.pair x y hxy, rfl, [], rfl⟩
  have hBdd := cupEndAt_bddAbove χ hNoCup x y
  have hMem : cupEndAt χ x y ∈ S := Nat.sSup_mem ⟨2, h2⟩ hBdd
  have hGe2 : 2 ≤ cupEndAt χ x y := le_csSup hBdd h2
  rcases hMem with ⟨U, hU, hLen, U', rfl⟩
  have hLt : (U' ++ [x, y]).length < u := by
    by_contra hGe
    have hGe' : u ≤ (U' ++ [x, y]).length := by omega
    have hLenTake : ((U' ++ [x, y]).take u).length = u := by
      rw [List.length_take, Nat.min_eq_left hGe']
    exact hNoCup ⟨(U' ++ [x, y]).take u, isBlueCup_take u hU, hLenTake⟩
  exact ⟨hGe2, by omega, U', hU, hLen⟩

end OrderedTripleColoring

/-- Bounded Ferrers down-set predicate in `{0, ..., A} × {0, ..., U}` with sum bound `p₁ + q₂ ≤ M`. -/
def IsBoundedDownSet (A U M : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  (∀ p q, (p, q) ∈ D → p ≤ A ∧ q ≤ U) ∧
  (∀ p q p' q', (p, q) ∈ D → p' ≤ p → q' ≤ q → (p', q') ∈ D) ∧
  (∀ p₁ q₁ p₂ q₂, (p₁, q₁) ∈ D → (p₂, q₂) ∈ D → p₁ + q₂ ≤ M)

/-- Finset of all bounded Ferrers down-sets in `{0, ..., A} × {0, ..., U}` with sum bound `M`. -/
noncomputable def boundedDownSets (A U M : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  letI := Classical.propDecidable
  (Finset.range (A + 1) ×ˢ Finset.range (U + 1)).powerset.filter
    (fun D => (∀ pq ∈ D, ∀ p' ≤ pq.1, ∀ q' ≤ pq.2, (p', q') ∈ D) ∧
      (∀ pq₁ ∈ D, ∀ pq₂ ∈ D, pq₁.1 + pq₂.2 ≤ M))

lemma mem_boundedDownSets {A U M : ℕ} {D : Finset (ℕ × ℕ)} :
    D ∈ boundedDownSets A U M ↔ IsBoundedDownSet A U M D := by
  unfold boundedDownSets IsBoundedDownSet
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Prod.forall]
  constructor
  · rintro ⟨hSub, hDown, hSum⟩
    refine ⟨fun p q h => ?_,
      fun p q p' q' h hp hq => hDown p q h p' hp q' hq,
      fun p₁ q₁ p₂ q₂ h₁ h₂ => hSum p₁ q₁ h₁ p₂ q₂ h₂⟩
    have h1 := hSub p q h
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at h1
    omega
  · rintro ⟨hBnd, hDown, hSum⟩
    refine ⟨fun p q h => ?_,
      fun p q h p' hp q' hq => hDown p q p' q' h hp hq,
      fun p₁ q₁ h₁ p₂ q₂ h₂ => hSum p₁ q₁ p₂ q₂ h₁ h₂⟩
    have h1 := hBnd p q h
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    omega

/-- Reconstruct a down-set from a lattice-path boundary word `w : List Bool` starting at `(x, y)`. -/
def downSetOfWordAux (x y : ℕ) : List Bool → Finset (ℕ × ℕ)
  | [] => (Finset.range (x + 1) ×ˢ Finset.range (y + 1))
  | true :: rest =>
      (Finset.range (x + 1) ×ˢ Finset.range (y + 1)) ∪
        downSetOfWordAux (x + 1) y rest
  | false :: rest =>
      (Finset.range (x + 1) ×ˢ Finset.range (y + 1)) ∪
        downSetOfWordAux x (y - 1) rest

/-- Boundary walk of a nonempty down-set `D` from `(x, y)` down-right to `(P, 0)` with fuel `f`. -/
def walkDownSet (D : Finset (ℕ × ℕ)) (P : ℕ) : ℕ → ℕ → ℕ → List Bool
  | 0, _, _ => []
  | f + 1, x, y =>
      if x < P ∧ (x + 1, y) ∈ D then true :: walkDownSet D P f (x + 1) y
      else if 0 < y then false :: walkDownSet D P f x (y - 1)
      else []

lemma walkDownSet_length_count {D : Finset (ℕ × ℕ)} {P : ℕ}
    (hDown : ∀ p q p' q', (p, q) ∈ D → p' ≤ p → q' ≤ q → (p', q') ∈ D)
    (hP0 : (P, 0) ∈ D) :
    ∀ f x y, x ≤ P → (P - x) + y ≤ f →
      (walkDownSet D P f x y).length = (P - x) + y ∧
      (walkDownSet D P f x y).count true = P - x := by
  intro f
  induction f with
  | zero =>
    intro x y hx hf
    have hxEq : x = P := by omega
    have hyEq : y = 0 := by omega
    subst hxEq; subst hyEq
    simp [walkDownSet]
  | succ f ih =>
    intro x y hx hf
    unfold walkDownSet
    split_ifs with hEast hy
    · obtain ⟨hL, hC⟩ := ih (x + 1) y (by omega) (by omega)
      rw [List.length_cons, List.count_cons_self, hL, hC]
      omega
    · obtain ⟨hL, hC⟩ := ih x (y - 1) hx (by omega)
      rw [List.length_cons, List.count_cons_of_ne (by decide), hL, hC]
      omega
    · have hy0 : y = 0 := by omega
      subst hy0
      have hxEq : x = P := by
        by_contra hNe
        exact hEast ⟨by omega, hDown P 0 (x + 1) 0 hP0 (by omega) (le_refl 0)⟩
      subst hxEq
      simp

lemma downSetOfWordAux_subset {D : Finset (ℕ × ℕ)} {P : ℕ}
    (hDown : ∀ p q p' q', (p, q) ∈ D → p' ≤ p → q' ≤ q → (p', q') ∈ D) :
    ∀ f x y, (x, y) ∈ D → downSetOfWordAux x y (walkDownSet D P f x y) ⊆ D := by
  intro f
  induction f with
  | zero =>
    intro x y hxy ⟨p, q⟩ hpq
    simp only [walkDownSet, downSetOfWordAux] at hpq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpq
    exact hDown x y p q hxy (by omega) (by omega)
  | succ f ih =>
    intro x y hxy
    unfold walkDownSet
    split_ifs with hEast hy
    · simp only [downSetOfWordAux]
      refine Finset.union_subset ?_ (ih (x + 1) y hEast.2)
      intro ⟨p, q⟩ hpq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpq
      exact hDown x y p q hxy (by omega) (by omega)
    · simp only [downSetOfWordAux]
      refine Finset.union_subset ?_ (ih x (y - 1) (hDown x y x (y - 1) hxy (le_refl x) (by omega)))
      intro ⟨p, q⟩ hpq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpq
      exact hDown x y p q hxy (by omega) (by omega)
    · simp only [downSetOfWordAux]
      intro ⟨p, q⟩ hpq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpq
      exact hDown x y p q hxy (by omega) (by omega)

lemma mem_downSetOfWordAux_walk {D : Finset (ℕ × ℕ)} {P : ℕ}
    (hDown : ∀ p q p' q', (p, q) ∈ D → p' ≤ p → q' ≤ q → (p', q') ∈ D)
    (hPMax : ∀ p q, (p, q) ∈ D → p ≤ P)
    (hP0 : (P, 0) ∈ D) :
    ∀ f x y p q, (p, q) ∈ D → x ≤ p → q ≤ y → (P - x) + y ≤ f →
      (p, q) ∈ downSetOfWordAux x y (walkDownSet D P f x y) := by
  intro f
  induction f with
  | zero =>
    intro x y p q hpq hxp hqy hf
    have hpB : p ≤ P := hPMax p q hpq
    have hxP : x = P := by omega
    have hy0 : y = 0 := by omega
    have hp : p = P := by omega
    have hq : q = 0 := by omega
    subst hxP; subst hy0; subst hp; subst hq
    simp [walkDownSet, downSetOfWordAux]
  | succ f ih =>
    intro x y p q hpq hxp hqy hf
    unfold walkDownSet
    split_ifs with hEast hy
    · simp only [downSetOfWordAux, Finset.mem_union]
      by_cases hxp' : x + 1 ≤ p
      · exact Or.inr (ih (x + 1) y p q hpq hxp' hqy (by omega))
      · left
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        omega
    · simp only [downSetOfWordAux, Finset.mem_union]
      by_cases hqy' : q ≤ y - 1
      · exact Or.inr (ih x (y - 1) p q hpq hxp hqy' (by omega))
      · left
        have hqEq : q = y := by omega
        have hpEq : p = x := by
          by_contra hNe
          have hpP : p ≤ P := hPMax p q hpq
          have hMem : (x + 1, y) ∈ D := hDown p q (x + 1) y hpq (by omega) (by omega)
          exact hEast ⟨by omega, hMem⟩
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        omega
    · simp only [downSetOfWordAux]
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      have hy0 : y = 0 := by omega
      subst hy0
      have hpP : p ≤ P := hPMax p q hpq
      have hxP : x = P := by
        by_contra hNe
        exact hEast ⟨by omega, hDown P 0 (x + 1) 0 hP0 (by omega) (le_refl 0)⟩
      omega

lemma card_boolFuns (L P : ℕ) :
    (Finset.univ.filter (fun f : Fin L → Bool =>
      (Finset.univ.filter (fun i : Fin L => f i = true)).card = P)).card =
      L.choose P := by
  let e : (Fin L → Bool) ≃ Finset (Fin L) :=
    { toFun := fun f => Finset.univ.filter (fun i : Fin L => f i = true)
      invFun := fun s i => decide (i ∈ s)
      left_inv := fun f => by
        ext i
        cases h : f i <;> simp [h]
      right_inv := fun s => by
        ext i
        simp }
  have hEq :
      (Finset.univ.filter (fun f : Fin L → Bool =>
        (Finset.univ.filter (fun i : Fin L => f i = true)).card = P)).card =
        (Finset.univ.powersetCard P : Finset (Finset (Fin L))).card := by
    refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp [e, Finset.mem_powersetCard, hf]
    · intro f₁ _ f₂ _ h
      exact e.injective h
    · intro s hs
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
      refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : (e (e.symm s)).card = P := by rw [e.apply_symm_apply]; exact hs
      simpa [e] using this
  rw [hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma card_boundedDownSets_le (A U M : ℕ) :
    (boundedDownSets A U M).card ≤
      1 + ∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range (U + 1),
        if P + Q ≤ M then (P + Q).choose P else 0 := by
  let T : Finset (ℕ × ℕ × List Bool) :=
    (Finset.range (A + 1)).biUnion (fun P =>
      (Finset.range (U + 1)).biUnion (fun Q =>
        if P + Q ≤ M then
          (Finset.univ.filter (fun f : Fin (P + Q) → Bool =>
            (Finset.univ.filter (fun i : Fin (P + Q) => f i = true)).card = P)).image
            (fun f => (P, Q, List.ofFn f))
        else ∅))
  have hListInj : ∀ P Q : ℕ, Function.Injective (fun f : Fin (P + Q) → Bool => (P, Q, List.ofFn f)) := by
    intro P Q f₁ f₂ h
    have hL : List.ofFn f₁ = List.ofFn f₂ := congr_arg (fun t => t.2.2) h
    exact List.ofFn_inj.mp hL
  have hDisjP : ∀ P₁ ∈ Finset.range (A + 1), ∀ P₂ ∈ Finset.range (A + 1), P₁ ≠ P₂ →
      Disjoint
        ((Finset.range (U + 1)).biUnion fun Q =>
          if P₁ + Q ≤ M then
            (Finset.univ.filter (fun f : Fin (P₁ + Q) → Bool =>
              (Finset.univ.filter (fun i => f i = true)).card = P₁)).image
              (fun f => (P₁, Q, List.ofFn f))
          else ∅)
        ((Finset.range (U + 1)).biUnion fun Q =>
          if P₂ + Q ≤ M then
            (Finset.univ.filter (fun f : Fin (P₂ + Q) → Bool =>
              (Finset.univ.filter (fun i => f i = true)).card = P₂)).image
              (fun f => (P₂, Q, List.ofFn f))
          else ∅) := by
    intro P₁ _ P₂ _ hNe
    rw [Finset.disjoint_left]
    intro ⟨p, q, w⟩ h1 h2
    simp only [Finset.mem_biUnion, Finset.mem_range] at h1 h2
    rcases h1 with ⟨Q₁, _, hQ₁⟩
    rcases h2 with ⟨Q₂, _, hQ₂⟩
    split_ifs at hQ₁ hQ₂
    · simp only [Finset.mem_image] at hQ₁ hQ₂
      rcases hQ₁ with ⟨_, _, hEq₁⟩
      rcases hQ₂ with ⟨_, _, hEq₂⟩
      have h1' : P₁ = p := congr_arg Prod.fst hEq₁
      have h2' : P₂ = p := congr_arg Prod.fst hEq₂
      exact hNe (h1'.trans h2'.symm)
    all_goals simp at hQ₁ hQ₂
  have hDisjQ : ∀ P : ℕ, ∀ Q₁ ∈ Finset.range (U + 1), ∀ Q₂ ∈ Finset.range (U + 1), Q₁ ≠ Q₂ →
      Disjoint
        (if P + Q₁ ≤ M then
          (Finset.univ.filter (fun f : Fin (P + Q₁) → Bool =>
            (Finset.univ.filter (fun i => f i = true)).card = P)).image
            (fun f => (P, Q₁, List.ofFn f))
        else ∅)
        (if P + Q₂ ≤ M then
          (Finset.univ.filter (fun f : Fin (P + Q₂) → Bool =>
            (Finset.univ.filter (fun i => f i = true)).card = P)).image
            (fun f => (P, Q₂, List.ofFn f))
        else ∅) := by
    intro P Q₁ _ Q₂ _ hNe
    rw [Finset.disjoint_left]
    intro ⟨p, q, w⟩ h1 h2
    split_ifs at h1 h2
    · simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, hEq₁⟩
      rcases h2 with ⟨_, _, hEq₂⟩
      have h1' : Q₁ = q := congr_arg (fun t => t.2.1) hEq₁
      have h2' : Q₂ = q := congr_arg (fun t => t.2.1) hEq₂
      exact hNe (h1'.trans h2'.symm)
    all_goals simp at h1 h2
  have hTCard : T.card =
      ∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range (U + 1),
        if P + Q ≤ M then (P + Q).choose P else 0 := by
    dsimp [T]
    rw [Finset.card_biUnion (fun P₁ h1 P₂ h2 hNe => hDisjP P₁ h1 P₂ h2 hNe)]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.card_biUnion (fun Q₁ h1 Q₂ h2 hNe => hDisjQ P Q₁ h1 Q₂ h2 hNe)]
    refine Finset.sum_congr rfl fun Q _ => ?_
    split_ifs with hM
    · rw [Finset.card_image_of_injective _ (hListInj P Q), card_boolFuns (P + Q) P]
    · simp
  let TOpt : Finset (Option (ℕ × ℕ × List Bool)) := insert none (T.image some)
  have hTOptCard : TOpt.card ≤ 1 + T.card := by
    dsimp [TOpt]
    refine (Finset.card_insert_le _ _).trans ?_
    rw [Finset.card_image_of_injective _ (@Option.some_injective (ℕ × ℕ × List Bool))]
    omega
  let f : Finset (ℕ × ℕ) → Option (ℕ × ℕ × List Bool) := fun D =>
    if hNe : D.Nonempty then
      let P := (D.image Prod.fst).max' (hNe.image _)
      let Q := (D.image Prod.snd).max' (hNe.image _)
      some (P, Q, walkDownSet D P (P + Q) 0 Q)
    else none
  have hRecon : ∀ (D : Finset (ℕ × ℕ)) (w : ℕ × ℕ × List Bool),
      IsBoundedDownSet A U M D → f D = some w → D = downSetOfWordAux 0 w.2.1 w.2.2 := by
    intro D w ⟨_, hDown, _⟩ hf
    dsimp [f] at hf
    split_ifs at hf with hNe
    have hw := Option.some.inj hf
    subst hw
    dsimp
    let P := (D.image Prod.fst).max' (hNe.image _)
    let Q := (D.image Prod.snd).max' (hNe.image _)
    have hPMax : ∀ p q, (p, q) ∈ D → p ≤ P := fun p q h =>
      Finset.le_max' _ p (Finset.mem_image.mpr ⟨(p, q), h, rfl⟩)
    have hQMax : ∀ p q, (p, q) ∈ D → q ≤ Q := fun p q h =>
      Finset.le_max' _ q (Finset.mem_image.mpr ⟨(p, q), h, rfl⟩)
    obtain ⟨⟨p₁, q₁⟩, hp₁, hP_eq⟩ := Finset.mem_image.mp (Finset.max'_mem (D.image Prod.fst) (hNe.image _))
    obtain ⟨⟨p₂, q₂⟩, hp₂, hQ_eq⟩ := Finset.mem_image.mp (Finset.max'_mem (D.image Prod.snd) (hNe.image _))
    have hP0 : (P, 0) ∈ D := hDown p₁ q₁ P 0 hp₁ (by dsimp [P]; exact le_of_eq hP_eq.symm) (Nat.zero_le _)
    have h0Q : (0, Q) ∈ D := hDown p₂ q₂ 0 Q hp₂ (Nat.zero_le _) (by dsimp [Q]; exact le_of_eq hQ_eq.symm)
    symm
    ext ⟨p, q⟩
    constructor
    · intro hMem
      exact downSetOfWordAux_subset hDown (P + Q) 0 Q h0Q hMem
    · intro hMem
      exact mem_downSetOfWordAux_walk hDown hPMax hP0 (P + Q) 0 Q p q hMem
        (Nat.zero_le _) (hQMax p q hMem) (by omega)
  have hfInj : ∀ D₁ ∈ boundedDownSets A U M, ∀ D₂ ∈ boundedDownSets A U M,
      f D₁ = f D₂ → D₁ = D₂ := by
    intro D₁ hD₁ D₂ hD₂ hEq
    rw [mem_boundedDownSets] at hD₁ hD₂
    cases h1 : f D₁ with
    | none =>
      have h2 : f D₂ = none := hEq.symm.trans h1
      by_cases hn1 : D₁.Nonempty <;> by_cases hn2 : D₂.Nonempty
      · simp [f, hn1] at h1
      · simp [f, hn1] at h1
      · simp [f, hn2] at h2
      · rw [Finset.not_nonempty_iff_eq_empty] at hn1 hn2
        rw [hn1, hn2]
    | some w =>
      have h2 : f D₂ = some w := hEq.symm.trans h1
      rw [hRecon D₁ w hD₁ h1, hRecon D₂ w hD₂ h2]
  have hMemTOpt : ∀ D ∈ boundedDownSets A U M, f D ∈ TOpt := by
    intro D hD
    rw [mem_boundedDownSets] at hD
    dsimp [f, TOpt]
    split_ifs with hNe
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, ?_, rfl⟩)
      obtain ⟨hBnd, hDown, hSum⟩ := hD
      let P := (D.image Prod.fst).max' (hNe.image _)
      let Q := (D.image Prod.snd).max' (hNe.image _)
      obtain ⟨⟨p₁, q₁⟩, hp₁, hP_eq⟩ := Finset.mem_image.mp (Finset.max'_mem (D.image Prod.fst) (hNe.image _))
      obtain ⟨⟨p₂, q₂⟩, hp₂, hQ_eq⟩ := Finset.mem_image.mp (Finset.max'_mem (D.image Prod.snd) (hNe.image _))
      have hPA : P ≤ A := by have := hBnd p₁ q₁ hp₁; dsimp [P]; rw [← hP_eq]; exact this.1
      have hQU : Q ≤ U := by have := hBnd p₂ q₂ hp₂; dsimp [Q]; rw [← hQ_eq]; exact this.2
      have hPQM : P + Q ≤ M := by
        have := hSum p₁ q₁ p₂ q₂ hp₁ hp₂
        dsimp [P, Q]; rw [← hP_eq, ← hQ_eq]; exact this
      have hP0 : (P, 0) ∈ D := hDown p₁ q₁ P 0 hp₁ (by dsimp [P]; exact le_of_eq hP_eq.symm) (Nat.zero_le _)
      obtain ⟨hWLen, hWCount⟩ := walkDownSet_length_count hDown hP0 (P + Q) 0 Q (Nat.zero_le _) (by omega)
      simp only [Nat.sub_zero] at hWLen hWCount
      dsimp [T]
      refine Finset.mem_biUnion.mpr ⟨P, Finset.mem_range.mpr (by omega),
        Finset.mem_biUnion.mpr ⟨Q, Finset.mem_range.mpr (by omega), ?_⟩⟩
      simp only [hPQM, ↓reduceIte]
      let g : Fin (P + Q) → Bool := fun i => (walkDownSet D P (P + Q) 0 Q)[i.1]'(by omega)
      have hgList : List.ofFn g = walkDownSet D P (P + Q) 0 Q := by
        refine List.ext_get (by simp [hWLen]) ?_
        intro n hn₁ hn₂
        simp [g]
      have hgCard : (Finset.univ.filter (fun i : Fin (P + Q) => g i = true)).card = P := by
        have hCardOfFn : ∀ (m : ℕ) (h : Fin m → Bool),
            (Finset.univ.filter (fun i : Fin m => h i = true)).card = (List.ofFn h).count true := by
          intro m h
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [List.ofFn_succ, List.count_cons, Fin.univ_succ, Finset.filter_cons]
            cases h0 : h 0 <;> simp [Finset.filter_map, ihm (fun i => h i.succ), Nat.add_comm]
        rw [hCardOfFn (P + Q) g, hgList]
        exact hWCount
      exact Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgCard⟩,
        by rw [hgList]⟩
    · exact Finset.mem_insert_self _ _
  have hLe := Finset.card_le_card_of_injOn f (fun D hD => hMemTOpt D hD) hfInj
  omega

lemma splitThresholdCount_two_left (u k : ℕ) (_hk : 2 ≤ k) (hku : k ≤ u) :
    splitThresholdCount 2 u k = 1 := by
  unfold splitThresholdCount
  have hLen : 2 + u - k - 1 = 1 + (u - k) := by omega
  rw [hLen, Finset.sum_range_add]
  have hZero : (∑ x ∈ Finset.range (u - k), (k - 2).choose (k - 2 + (1 + x))) = 0 := by
    refine Finset.sum_eq_zero fun x _ => Nat.choose_eq_zero_of_lt (by omega)
  rw [hZero, add_zero]
  simp

lemma splitThresholdCount_two_right (a k : ℕ) (_hk : 2 ≤ k) (hka : a ≤ k) (hka2 : k ≤ a) :
    splitThresholdCount a 2 k = 1 := by
  have : k = a := by omega
  subst this
  unfold splitThresholdCount
  have hLen : k + 2 - k - 1 = 1 := by omega
  rw [hLen]
  simp

lemma splitThresholdCount_pascal {a u k : ℕ} (ha : 3 ≤ a) (hu : 3 ≤ u)
    (hka : a < k) (hku : u < k) (_hkau : k ≤ a + u - 2) :
    splitThresholdCount a u k =
      splitThresholdCount (a - 1) u (k - 1) + splitThresholdCount a (u - 1) (k - 1) := by
  unfold splitThresholdCount
  have h1 : a + u - k - 1 = (a - 1) + u - (k - 1) - 1 := by omega
  have h2 : a + (u - 1) - (k - 1) - 1 = a + u - k - 1 := by omega
  have hSub1 : (k - 1) - (a - 1) = k - a := by omega
  have hSub2 : (k - 1) - a = k - a - 1 := by omega
  rw [← h1, ← h2, hSub1, hSub2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hK3 : k - 2 = (k - 3) + 1 := by omega
  have hK12 : k - 1 - 2 = k - 3 := by omega
  have hPos : k - a + t = (k - a - 1 + t) + 1 := by omega
  rw [hK3, hK12, hPos, Nat.choose_succ_succ]
  have hSucc : (k - a - 1 + t).succ = k - a + t := by omega
  rw [hSucc, ← hPos, Nat.add_comm]

lemma hockey_stick_choose (Q K : ℕ) :
    ∑ P ∈ Finset.range (K + 1), (P + Q).choose P = (K + Q + 1).choose (Q + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : K + 1 + Q = K + Q + 1 := by omega
    rw [h1, Nat.choose_succ_succ (K + Q + 1) Q]
    have h3 : (K + Q + 1).choose (K + 1) = (K + Q + 1).choose Q := by
      rw [← Nat.choose_symm (by omega : Q ≤ K + Q + 1)]
      congr 1; omega
    rw [h3, Nat.add_comm]

lemma boundedDownSets_sum_eq_splitThresholdCount :
    ∀ (M A U : ℕ), A ≤ M → U ≤ M → M ≤ A + U + 1 →
      1 + ∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range (U + 1),
        (if P + Q ≤ M then (P + Q).choose P else 0) =
      splitThresholdCount (A + 3) (U + 3) (M + 3) := by
  intro M
  induction M with
  | zero =>
    intro A U hAM hUM _
    have hA0 : A = 0 := by omega
    have hU0 : U = 0 := by omega
    subst hA0; subst hU0
    simp [splitThresholdCount, Finset.sum_range_succ]
  | succ M ih =>
    intro A U hAM hUM hM
    by_cases hAM_eq : A = M + 1
    · subst hAM_eq
      have hSum :
          (∑ P ∈ Finset.range (M + 2), ∑ Q ∈ Finset.range (U + 1),
            if P + Q ≤ M + 1 then (P + Q).choose P else 0) =
          ∑ Q ∈ Finset.range (U + 1), (M + 2).choose (Q + 1) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Q hQ => ?_
        rw [Finset.mem_range] at hQ
        have hSplitP : M + 2 = (M + 1 - Q + 1) + Q := by omega
        rw [hSplitP, Finset.sum_range_add]
        have hZero : (∑ x ∈ Finset.range Q,
            if (M + 1 - Q + 1 + x) + Q ≤ M + 1 then ((M + 1 - Q + 1 + x) + Q).choose (M + 1 - Q + 1 + x) else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          have : ¬ ((M + 1 - Q + 1 + x) + Q ≤ M + 1) := by omega
          simp [this]
        rw [hZero, add_zero]
        have hKeep : (∑ P ∈ Finset.range (M + 1 - Q + 1),
            if P + Q ≤ M + 1 then (P + Q).choose P else 0) =
            ∑ P ∈ Finset.range (M + 1 - Q + 1), (P + Q).choose P := by
          refine Finset.sum_congr rfl fun P hP => ?_
          rw [Finset.mem_range] at hP
          simp [show P + Q ≤ M + 1 by omega]
        rw [hKeep, hockey_stick_choose Q (M + 1 - Q)]
        congr 1; omega
      rw [hSum]
      unfold splitThresholdCount
      have hLen : (M + 1 + 3) + (U + 3) - (M + 1 + 3) - 1 = (U + 1) + 1 := by omega
      have hSub : (M + 1 + 3) - (M + 1 + 3) = 0 := by omega
      have hM2 : M + 1 + 3 - 2 = M + 2 := by omega
      rw [hLen, hSub, hM2]
      simp only [zero_add]
      conv_rhs => rw [Finset.sum_range_succ', Nat.choose_zero_right]
      ring
    · by_cases hUM_eq : U = M + 1
      · subst hUM_eq
        have hSum :
            (∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range (M + 2),
              if P + Q ≤ M + 1 then (P + Q).choose P else 0) =
            ∑ P ∈ Finset.range (A + 1), (M + 2).choose (P + 1) := by
          refine Finset.sum_congr rfl fun P hP => ?_
          rw [Finset.mem_range] at hP
          have hSplitQ : M + 2 = (M + 1 - P + 1) + P := by omega
          rw [hSplitQ, Finset.sum_range_add]
          have hZero : (∑ x ∈ Finset.range P,
              if P + (M + 1 - P + 1 + x) ≤ M + 1 then (P + (M + 1 - P + 1 + x)).choose P else 0) = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            have : ¬ (P + (M + 1 - P + 1 + x) ≤ M + 1) := by omega
            simp [this]
          rw [hZero, add_zero]
          have hKeep : (∑ Q ∈ Finset.range (M + 1 - P + 1),
              if P + Q ≤ M + 1 then (P + Q).choose P else 0) =
              ∑ Q ∈ Finset.range (M + 1 - P + 1), (Q + P).choose Q := by
            refine Finset.sum_congr rfl fun Q hQ => ?_
            rw [Finset.mem_range] at hQ
            have hLe : P + Q ≤ M + 1 := by omega
            simp only [hLe, ↓reduceIte]
            rw [Nat.add_comm P Q, ← Nat.choose_symm (by omega : Q ≤ Q + P)]
            congr 1; omega
          rw [hKeep, hockey_stick_choose P (M + 1 - P)]
          congr 1; omega
        rw [hSum]
        unfold splitThresholdCount
        have hLen : (A + 3) + (M + 1 + 3) - (M + 1 + 3) - 1 = A + 2 := by omega
        have hSub : (M + 1 + 3) - (A + 3) = M + 1 - A := by omega
        have hM2 : M + 1 + 3 - 2 = M + 2 := by omega
        rw [hLen, hSub, hM2]
        conv_rhs => rw [← Finset.sum_range_reflect]
        have hSym : (∑ t ∈ Finset.range (A + 2), (M + 2).choose (M + 1 - A + (A + 2 - 1 - t))) =
            ∑ t ∈ Finset.range (A + 2), (M + 2).choose t := by
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [Finset.mem_range] at ht
          have hEq : M + 1 - A + (A + 2 - 1 - t) = (M + 2) - t := by omega
          rw [hEq, Nat.choose_symm (by omega : t ≤ M + 2)]
        rw [hSym]
        conv_rhs => rw [Finset.sum_range_succ', Nat.choose_zero_right]
        omega
      · have hAM' : A ≤ M := by omega
        have hUM' : U ≤ M := by omega
        by_cases hA0 : A = 0
        · subst hA0
          have hUM_eq2 : U = M := by omega
          subst hUM_eq2
          have hSum : (∑ P ∈ Finset.range 1, ∑ Q ∈ Finset.range (U + 1),
              if P + Q ≤ U + 1 then (P + Q).choose P else 0) = U + 1 := by
            simp only [Finset.range_one, Finset.sum_singleton, zero_add, Nat.choose_zero_right]
            have : ∀ Q ∈ Finset.range (U + 1), (if Q ≤ U + 1 then (1 : ℕ) else 0) = 1 := by
              intro Q hQ; rw [Finset.mem_range] at hQ; have hQ' : Q ≤ U + 1 := by omega
              simp [hQ']
            rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
          rw [hSum]
          unfold splitThresholdCount
          have hLen : 0 + 3 + (U + 3) - (U + 1 + 3) - 1 = 1 := by omega
          have hSub : U + 1 + 3 - (0 + 3) = U + 1 := by omega
          have hM2 : U + 1 + 3 - 2 = U + 2 := by omega
          rw [hLen, hSub, hM2, Finset.sum_range_one, add_zero]
          have hSym : (U + 2).choose (U + 1) = (U + 2).choose 1 := by
            rw [← Nat.choose_symm (by omega : 1 ≤ U + 2)]
            rw [show U + 2 - 1 = U + 1 by omega]
          rw [hSym]; simp; omega
        · by_cases hU0 : U = 0
          · subst hU0
            have hSum : (∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range 1,
                if P + Q ≤ M + 1 then (P + Q).choose P else 0) = A + 1 := by
              simp only [Finset.range_one, Finset.sum_singleton, add_zero, Nat.choose_self]
              have : ∀ P ∈ Finset.range (A + 1), (if P ≤ M + 1 then (1 : ℕ) else 0) = 1 := by
                intro P hP; rw [Finset.mem_range] at hP; split_ifs; rfl; omega
              rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
            rw [hSum]
            unfold splitThresholdCount
            have hAM_eq' : A = M := by omega
            subst hAM_eq'
            have hLen : (A + 3) + 3 - (A + 1 + 3) - 1 = 1 := by omega
            have hSub : A + 1 + 3 - (A + 3) = 1 := by omega
            have hM2 : A + 1 + 3 - 2 = A + 2 := by omega
            rw [hLen, hSub, hM2]
            simp; omega
          · have hSplit :
                (∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range (U + 1),
                  if P + Q ≤ M + 1 then (P + Q).choose P else 0) =
                1 +
                (∑ P ∈ Finset.range A, ∑ Q ∈ Finset.range (U + 1),
                  if P + Q ≤ M then (P + Q).choose P else 0) +
                (∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range U,
                  if P + Q ≤ M then (P + Q).choose P else 0) := by
              let f1 : ℕ → ℕ → ℕ := fun P Q =>
                if 1 ≤ P ∧ P + Q ≤ M + 1 then ((P - 1) + Q).choose (P - 1) else 0
              let f2 : ℕ → ℕ → ℕ := fun P Q =>
                if 1 ≤ Q ∧ P + Q ≤ M + 1 then (P + (Q - 1)).choose P else 0
              have hTerm : ∀ P Q : ℕ,
                  (if P + Q ≤ M + 1 then (P + Q).choose P else 0) =
                  (if P = 0 ∧ Q = 0 then 1 else 0) + f1 P Q + f2 P Q := by
                intro P Q
                dsimp [f1, f2]
                rcases P with _ | P <;> rcases Q with _ | Q
                · simp
                · simp
                · simp
                · have hPQ : (P + 1) + (Q + 1) = (P + Q + 1) + 1 := by omega
                  have hPQ1 : P + (Q + 1) = P + Q + 1 := by omega
                  have hPQ2 : (P + 1) + Q = P + Q + 1 := by omega
                  by_cases hLe : (P + 1) + (Q + 1) ≤ M + 1
                  · simp only [hLe, Nat.succ_ne_zero, and_self, ↓reduceIte, Nat.le_add_left,
                      Nat.add_sub_cancel, zero_add]
                    rw [hPQ, Nat.choose_succ_succ, hPQ1, hPQ2]
                  · simp [hLe]
              simp_rw [hTerm, Finset.sum_add_distrib]
              have h00 : (∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range (U + 1),
                  if P = 0 ∧ Q = 0 then (1 : ℕ) else 0) = 1 := by
                rw [Finset.sum_eq_single 0]
                · rw [Finset.sum_eq_single 0]
                  · simp
                  · intro Q _ hQ; simp [hQ]
                  · intro h0; simp at h0
                · intro P _ hP
                  refine Finset.sum_eq_zero fun Q _ => by simp [hP]
                · intro h0; simp at h0
              have hF1 : (∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range (U + 1), f1 P Q) =
                  ∑ P ∈ Finset.range A, ∑ Q ∈ Finset.range (U + 1),
                    if P + Q ≤ M then (P + Q).choose P else 0 := by
                rw [Finset.sum_range_succ']
                have hZ : (∑ Q ∈ Finset.range (U + 1), f1 0 Q) = 0 :=
                  Finset.sum_eq_zero fun Q _ => by simp [f1]
                rw [hZ, add_zero]
                refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
                dsimp [f1]
                have hIff : (1 ≤ P + 1 ∧ (P + 1) + Q ≤ M + 1) ↔ P + Q ≤ M := by omega
                simp only [hIff]
              have hF2 : (∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range (U + 1), f2 P Q) =
                  ∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range U,
                    if P + Q ≤ M then (P + Q).choose P else 0 := by
                refine Finset.sum_congr rfl fun P _ => ?_
                rw [Finset.sum_range_succ']
                have hZ : f2 P 0 = 0 := by simp [f2]
                rw [hZ, add_zero]
                refine Finset.sum_congr rfl fun Q _ => ?_
                dsimp [f2]
                have hIff : (1 ≤ Q + 1 ∧ P + (Q + 1) ≤ M + 1) ↔ P + Q ≤ M := by omega
                simp only [hIff]
              rw [h00, hF1, hF2]
            have hIA := ih (A - 1) U (by omega) (by omega) (by omega)
            have hIU := ih A (U - 1) (by omega) (by omega) (by omega)
            have hAA : A - 1 + 1 = A := by omega
            have hUU : U - 1 + 1 = U := by omega
            have hA3 : A - 1 + 3 = A + 2 := by omega
            have hU3 : U - 1 + 3 = U + 2 := by omega
            have hM4 : M + 1 + 3 = M + 4 := by omega
            rw [hSplit]
            have hEq1 :
                1 + (1 + ∑ P ∈ Finset.range A, ∑ Q ∈ Finset.range (U + 1),
                    (if P + Q ≤ M then (P + Q).choose P else 0) +
                  ∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range U,
                    (if P + Q ≤ M then (P + Q).choose P else 0)) =
                (1 + ∑ P ∈ Finset.range (A - 1 + 1), ∑ Q ∈ Finset.range (U + 1),
                    if P + Q ≤ M then (P + Q).choose P else 0) +
                (1 + ∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range (U - 1 + 1),
                    if P + Q ≤ M then (P + Q).choose P else 0) := by
              rw [hAA, hUU]; ring
            rw [hEq1, hIA, hIU, hA3, hU3, hM4]
            have hPas := @splitThresholdCount_pascal (A + 3) (U + 3) (M + 4) (by omega) (by omega) (by omega) (by omega) (by omega)
            simpa [show A + 3 - 1 = A + 2 by omega, show U + 3 - 1 = U + 2 by omega, show M + 4 - 1 = M + 3 by omega] using hPas.symm

/-- **Baek–Balko / Moshkovitz–Shapira Abstract Split-Polygon Upper Bound**:
Every ordered 3-uniform 2-coloring `χ` on `Fin N` avoiding red `a`-caps, blue `u`-cups, and
split `k`-gons (`2 ≤ a, u`, `max a u ≤ k ≤ a + u - 2`) has `N ≤ splitThresholdCount a u k`. -/
theorem OrderedTripleColoring.split_threshold_upper_bound {N a u k : ℕ}
    (χ : OrderedTripleColoring N)
    (ha : 2 ≤ a) (hu : 2 ≤ u) (hka : a ≤ k) (hku : u ≤ k) (hkau : k ≤ a + u - 2)
    (hNoCap : ¬ χ.HasRedCap a) (hNoCup : ¬ χ.HasBlueCup u) (hNoSplit : ¬ χ.HasSplitKGon k) :
    N ≤ splitThresholdCount a u k := by
  by_cases ha2 : a = 2
  · subst ha2
    have hk2 : k ≤ u := by omega
    rw [splitThresholdCount_two_left u k (by omega) hk2]
    by_contra hGt
    exact hNoCap ⟨[⟨0, by omega⟩, ⟨1, by omega⟩],
      OrderedTripleColoring.IsRedCap.pair _ _ (by simp [Fin.lt_def]), rfl⟩
  by_cases hu2 : u = 2
  · subst hu2
    have hka' : k ≤ a := by omega
    rw [splitThresholdCount_two_right a k (by omega) hka hka']
    by_contra hGt
    exact hNoCup ⟨[⟨0, by omega⟩, ⟨1, by omega⟩],
      OrderedTripleColoring.IsBlueCup.pair _ _ (by simp [Fin.lt_def]), rfl⟩
  let A : ℕ := a - 3
  let U : ℕ := u - 3
  let M : ℕ := k - 3
  have hAM : A ≤ M := by dsimp [A, M]; omega
  have hUM : U ≤ M := by dsimp [U, M]; omega
  have hBound : M ≤ A + U + 1 := by dsimp [A, U, M]; omega
  let D : Fin N → Finset (ℕ × ℕ) := fun y =>
    (Finset.range (A + 1) ×ˢ Finset.range (U + 1)).filter
      (fun pq => ∃ x : Fin N, x < y ∧ pq.1 + 2 ≤ χ.capEndAt x y ∧ pq.2 + 2 ≤ χ.cupEndAt x y)
  have hDMem : ∀ y : Fin N, D y ∈ boundedDownSets A U M := by
    intro y
    rw [mem_boundedDownSets]
    refine ⟨?_, ?_, ?_⟩
    · intro p q hpq
      dsimp [D] at hpq
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpq
      omega
    · intro p q p' q' hpq hp hq
      dsimp [D] at hpq ⊢
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpq ⊢
      rcases hpq with ⟨⟨hpB, hqB⟩, x, hxy, hCap, hCup⟩
      exact ⟨⟨by omega, by omega⟩, x, hxy, by omega, by omega⟩
    · intro p₁ q₁ p₂ q₂ h₁ h₂
      dsimp [D] at h₁ h₂
      rw [Finset.mem_filter] at h₁ h₂
      rcases h₁ with ⟨_, x₁, hx₁y, hCap₁, _⟩
      rcases h₂ with ⟨_, x₂, hx₂y, _, hCup₂⟩
      obtain ⟨_, _, A', hA', hALen⟩ := χ.capEndAt_spec hNoCap hx₁y
      obtain ⟨_, _, U', hU', hULen⟩ := χ.cupEndAt_spec hNoCup hx₂y
      have hLtSum : (A' ++ [x₁, y]).length + (U' ++ [x₂, y]).length < k + 2 := by
        by_contra hGe
        have hDropRed : ∀ {L : List (Fin N)} (d : ℕ), χ.IsRedCap L → d + 2 ≤ L.length →
            ∃ L' : List (Fin N), χ.IsRedCap L' ∧ L'.length = L.length - d ∧ L'.getLast? = L.getLast? := by
          intro L d hL hd
          induction d generalizing L with
          | zero => exact ⟨L, hL, by simp, rfl⟩
          | succ d ih =>
            cases hL with
            | nil => simp at hd
            | single _ => simp at hd
            | pair _ _ _ => simp at hd
            | cons a b c rest hab hbc hRed hTail =>
              have hd' : d + 2 ≤ (b :: c :: rest).length := by simp at hd ⊢; omega
              obtain ⟨L', hL', hLen', hLast'⟩ := ih hTail hd'
              refine ⟨L', hL', by simp at hLen' ⊢; omega, ?_⟩
              rw [hLast']; simp [List.getLast?_cons_cons]
        have hDropBlue : ∀ {L : List (Fin N)} (d : ℕ), χ.IsBlueCup L → d + 2 ≤ L.length →
            ∃ L' : List (Fin N), χ.IsBlueCup L' ∧ L'.length = L.length - d ∧ L'.getLast? = L.getLast? := by
          intro L d hL hd
          induction d generalizing L with
          | zero => exact ⟨L, hL, by simp, rfl⟩
          | succ d ih =>
            cases hL with
            | nil => simp at hd
            | single _ => simp at hd
            | pair _ _ _ => simp at hd
            | cons a b c rest hab hbc hBlue hTail =>
              have hd' : d + 2 ≤ (b :: c :: rest).length := by simp at hd ⊢; omega
              obtain ⟨L', hL', hLen', hLast'⟩ := ih hTail hd'
              refine ⟨L', hL', by simp at hLen' ⊢; omega, ?_⟩
              rw [hLast']; simp [List.getLast?_cons_cons]
        let excess := (A' ++ [x₁, y]).length + (U' ++ [x₂, y]).length - (k + 2)
        let d₁ := min excess ((A' ++ [x₁, y]).length - 2)
        let d₂ := excess - d₁
        obtain ⟨A'', hA'', hLenA'', hLastA''⟩ := hDropRed d₁ hA' (by dsimp [d₁]; omega)
        obtain ⟨U'', hU'', hLenU'', hLastU''⟩ := hDropBlue d₂ hU' (by dsimp [d₁, d₂, excess]; omega)
        exact hNoSplit ⟨y, A'', U'', by omega, by omega, hA'', hU'',
          by rw [hLastA'', OrderedTripleColoring.getLast_append_two],
          by rw [hLastU'', OrderedTripleColoring.getLast_append_two],
          by dsimp [d₁, d₂, excess] at hLenA'' hLenU'' ⊢; omega⟩
      omega
  have hDInj : Function.Injective D := by
    intro y z hEq
    by_contra hNe
    have hOrder : ∀ {y z : Fin N}, D y = D z → y < z → False := by
      intro y z hEq hyz
      obtain ⟨hCap2, hCapA, _, _, _⟩ := χ.capEndAt_spec hNoCap hyz
      obtain ⟨hCup2, hCupU, _, _, _⟩ := χ.cupEndAt_spec hNoCup hyz
      let p₀ := χ.capEndAt y z - 2
      let q₀ := χ.cupEndAt y z - 2
      have hInZ : (p₀, q₀) ∈ D z := by
        dsimp [D]
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨⟨by dsimp [p₀, A]; omega, by dsimp [q₀, U]; omega⟩, y, hyz,
          by dsimp [p₀]; omega, by dsimp [q₀]; omega⟩
      rw [← hEq] at hInZ
      dsimp [D] at hInZ
      rw [Finset.mem_filter] at hInZ
      rcases hInZ with ⟨_, x, hxy, hCapX, hCupX⟩
      obtain ⟨_, _, Ax, hAx, hAxLen⟩ := χ.capEndAt_spec hNoCap hxy
      obtain ⟨_, _, Ux, hUx, hUxLen⟩ := χ.cupEndAt_spec hNoCup hxy
      cases hCol : χ.isCup x y z
      · have hExt := OrderedTripleColoring.isRedCap_snoc hAx
          (OrderedTripleColoring.drop_length_sub_two_append Ax x y) hyz hCol
        have hLe : ((Ax ++ [x, y]) ++ [z]).length ≤ χ.capEndAt y z := by
          refine le_csSup (χ.capEndAt_bddAbove hNoCap y z) ?_
          exact ⟨(Ax ++ [x, y]) ++ [z], hExt, rfl, Ax ++ [x], by simp⟩
        simp only [List.length_append, List.length_cons, List.length_nil] at hLe hAxLen
        dsimp [p₀] at hCapX
        omega
      · have hExt := OrderedTripleColoring.isBlueCup_snoc hUx
          (OrderedTripleColoring.drop_length_sub_two_append Ux x y) hyz hCol
        have hLe : ((Ux ++ [x, y]) ++ [z]).length ≤ χ.cupEndAt y z := by
          refine le_csSup (χ.cupEndAt_bddAbove hNoCup y z) ?_
          exact ⟨(Ux ++ [x, y]) ++ [z], hExt, rfl, Ux ++ [x], by simp⟩
        simp only [List.length_append, List.length_cons, List.length_nil] at hLe hUxLen
        dsimp [q₀] at hCupX
        omega
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact hOrder hEq hyz
    · exact hNe rfl
    · exact hOrder hEq.symm hzy
  have hCardLe : N ≤ (boundedDownSets A U M).card := by
    calc N = (Finset.univ : Finset (Fin N)).card := (Fintype.card_fin N).symm
      _ ≤ (boundedDownSets A U M).card :=
          Finset.card_le_card_of_injOn D (fun y _ => hDMem y) (fun y₁ _ y₂ _ h => hDInj h)
  have hDownLe := (card_boundedDownSets_le A U M).trans_eq
    (boundedDownSets_sum_eq_splitThresholdCount M A U hAM hUM hBound)
  have hEqA : A + 3 = a := by dsimp [A]; omega
  have hEqU : U + 3 = u := by dsimp [U]; omega
  have hEqM : M + 3 = k := by dsimp [M]; omega
  rw [hEqA, hEqU, hEqM] at hDownLe
  exact hCardLe.trans hDownLe


end SplitThresholdSection

/-! ## Erdős–Szekeres Cap-Cup Upper Bound -/

section CapCupBoundSection

open OrderedPlanarConfig

/-- **Erdős–Szekeres Cap-Cup Bound** (`ES_cap_cup(a, b) ≤ C(a + b - 4, a - 2)`):
every ordered triple coloring avoiding red `a`-caps and blue `b`-cups (`2 ≤ a, b`) has at most
`(a + b - 4).choose (a - 2)` points. -/
theorem es_cap_cup_bound {N a b : ℕ} (χ : OrderedTripleColoring N)
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hNoCap : ¬ χ.HasRedCap a) (hNoCup : ¬ χ.HasBlueCup b) :
    N ≤ (a + b - 4).choose (a - 2) := by
  have hNoSplit : ¬ χ.HasSplitKGon (a + b - 2) := by
    rintro ⟨v, A, U, hA2, hU2, hA, hU, _, _, hSum⟩
    by_cases hALen : a ≤ A.length
    · exact hNoCap ⟨A.take a, OrderedTripleColoring.isRedCap_take a hA,
        by simp [List.length_take, Nat.min_eq_left hALen]⟩
    · have hULen : b ≤ U.length := by omega
      exact hNoCup ⟨U.take b, OrderedTripleColoring.isBlueCup_take b hU,
        by simp [List.length_take, Nat.min_eq_left hULen]⟩
  have hLe := χ.split_threshold_upper_bound ha hb (by omega) (by omega) le_rfl hNoCap hNoCup hNoSplit
  have hVal : splitThresholdCount a b (a + b - 2) = (a + b - 4).choose (a - 2) := by
    unfold splitThresholdCount
    have h1 : a + b - (a + b - 2) - 1 = 1 := by omega
    have h2 : a + b - 2 - 2 = a + b - 4 := by omega
    have h3 : a + b - 2 - a = b - 2 := by omega
    rw [h1, h2, h3, Finset.sum_range_one, add_zero, ← Nat.choose_symm (by omega : a - 2 ≤ a + b - 4)]
    congr 1; omega
  omega

/-- Planar cap-cup upper bound for `OrderedPlanarConfig`. -/
theorem planar_cap_cup_bound {N a b : ℕ} (cfg : OrderedPlanarConfig N)
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hNoCap : ¬ HasNCap cfg a) (hNoCup : ¬ HasNCup cfg b) :
    N ≤ (a + b - 4).choose (a - 2) := by
  refine es_cap_cup_bound (OrderedTripleColoring.ofPlanar cfg) ha hb ?_ ?_
  · rintro ⟨A, hA, hLen⟩
    exact hNoCap ⟨A, (OrderedTripleColoring.ofPlanar_isRedCap_iff cfg A).mp hA, hLen⟩
  · rintro ⟨U, hU, hLen⟩
    exact hNoCup ⟨U, (OrderedTripleColoring.ofPlanar_isBlueCup_iff cfg U).mp hU, hLen⟩

end CapCupBoundSection

end TruthMines.Results.PlanarHappyEndingProblem
