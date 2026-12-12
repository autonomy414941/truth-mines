import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Basic
import TruthMines.ZeemanCollapsibilityConjecture.StarTreeMultiAttachmentTransfer

/-!
# Generalized `(p + 1, p)`-Dunce Complexes: Subdivision Barriers, Prism Traps, and 2D Helical Spine Lifts

This module constructs the infinite family of simplicial `(p + 1, p)`-folded Dunce complexes
`dunceComplex p` (`p ≥ 1`, generalizing E. C. Zeeman's 1964 Dunce Hat at `p = 1`) and proves
three complementary theorems for `TruthMines.ZeemanCollapsibilityConjecture`:

1. **Universal Subdivision-Invariant Non-Collapsibility**
   (`isRidgeClosedFamily_dunceTriangles`, `not_isCollapsible_dunceComplex`,
    `not_isCollapsible_of_iteratedEdgeSubdivision_dunce`):
   for every `p ≥ 1`, the `9(2p + 1)`-triangle simplicial `(p + 1, p)`-Dunce complex
   `dunceComplex p` is ridge-closed at dimension `2` (every 1-simplex lies in at least
   `2` triangles, and every base-circle edge lies in `2p + 1` triangles). Consequently,
   neither `dunceComplex p` nor any finite sequence of fresh-vertex stellar edge
   subdivisions of `dunceComplex p` is simplicially collapsible.
2. **Greedy Top-Down Prism Trap on `K × [0, 1]`**
   (`duncePrism_collapsesTo_nonCollapsibleBase`):
   for every `p ≥ 1`, the 3-dimensional Eilenberg–Zilber prism `starPrism (dunceComplex p) 1`
   collapses simplicially onto its bottom slice `dunceBaseSubcomplex p`, which is
   strictly non-collapsible (`¬ IsCollapsible`) — demonstrating that unguided top-down
   collapsing on `K × [0, 1]` stalls in a ridge-closed 2-dimensional dead-end core.
3. **Constructive `2`-Dimensional `p`-Turn Helical Cylinder Spine Collapse for All `p ≥ 1`**
   (`attachLeaf_isCollapsible`, `attachTriangleEar_isCollapsible`,
    `projectHelicalToDunce_image_eq`, `isCollapsible_helicalDunceLift`):
   lifting the `(p + 1)` positive and `p` negative boundary windings onto the triangulated
   cylinder `S¹ × [0, 3p]` splits the `(2p + 1)`-fold base identification into `1` unpaired
   bottom winding at `t = 0` plus `p` cancelled forward-backward helical turns, yielding
   a `2`-dimensional simplicial spine `helicalDunceLift p` that projects simplicially onto
   `dunceComplex p` and collapses constructively to a single vertex for **every `p ≥ 1`**
   (note that `2`-dimensional collapsibility plus simplicial surjectivity models the interior
   helical spine rather than the `3`-dimensional product collapse by itself).
-/

set_option autoImplicit false

namespace TruthMines.ZeemanCollapsibilityConjecture

open FiniteSimplicialComplex

section GeneralizedDunceFamily

/-- Number of boundary steps `3 * (2 * p + 1)` of the simplicial `(p + 1, p)`-Dunce polygon. -/
abbrev duncePerimeter (p : ℕ) : ℕ := 3 * (2 * p + 1)

lemma nine_le_duncePerimeter {p : ℕ} (hp : 1 ≤ p) : 9 ≤ duncePerimeter p := by
  dsimp [duncePerimeter]; omega

/-- Vertex type `Fin (4 + 3 * (2 * p + 1))` of `dunceComplex p`:
`0, 1, 2` are the three base-circle vertices of `S¹`, `3` is the central cone apex,
and `4 + i` (`i < 3(2p + 1)`) are the inner collar rim vertices. -/
abbrev DunceVertex (p : ℕ) := Fin (4 + duncePerimeter p)

def dunceBase (p : ℕ) (r : Fin 3) : DunceVertex p :=
  ⟨r.1, by dsimp [duncePerimeter]; omega⟩

def dunceApex (p : ℕ) : DunceVertex p :=
  ⟨3, by dsimp [duncePerimeter]; omega⟩

def dunceRim {p : ℕ} (i : Fin (duncePerimeter p)) : DunceVertex p :=
  ⟨4 + i.1, by omega⟩

/-- Cyclic successor `(i + 1) mod 3(2p + 1)` on the Dunce inner rim. -/
def dunceNext {p : ℕ} (i : Fin (duncePerimeter p)) : Fin (duncePerimeter p) :=
  ⟨(i.1 + 1) % duncePerimeter p, Nat.mod_lt _ (by dsimp [duncePerimeter]; omega)⟩

/-- Cyclic predecessor `(i + N - 1) mod N` on the Dunce inner rim. -/
def duncePrev {p : ℕ} (i : Fin (duncePerimeter p)) : Fin (duncePerimeter p) :=
  ⟨(i.1 + duncePerimeter p - 1) % duncePerimeter p,
    Nat.mod_lt _ (by dsimp [duncePerimeter]; omega)⟩

lemma dunceNext_duncePrev {p : ℕ} (i : Fin (duncePerimeter p)) :
    dunceNext (duncePrev i) = i := by
  ext
  dsimp [dunceNext, duncePrev]
  have hN : 3 ≤ duncePerimeter p := by dsimp [duncePerimeter]; omega
  have hi : i.1 < duncePerimeter p := i.2
  by_cases h0 : i.1 = 0
  · rw [h0, Nat.zero_add]
    have hmod : (duncePerimeter p - 1) % duncePerimeter p = duncePerimeter p - 1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod, Nat.sub_add_cancel (by omega), Nat.mod_self]
  · have hsub : i.1 + duncePerimeter p - 1 = (i.1 - 1) + duncePerimeter p := by omega
    have hlt_sub : i.1 - 1 < duncePerimeter p := by omega
    have h1 : 1 ≤ i.1 := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_sub,
        Nat.sub_add_cancel h1, Nat.mod_eq_of_lt hi]

lemma duncePrev_dunceNext {p : ℕ} (i : Fin (duncePerimeter p)) :
    duncePrev (dunceNext i) = i := by
  ext
  dsimp [dunceNext, duncePrev]
  have hN : 3 ≤ duncePerimeter p := by dsimp [duncePerimeter]; omega
  have hi : i.1 < duncePerimeter p := i.2
  by_cases hlast : i.1 + 1 = duncePerimeter p
  · rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hlt : i.1 + 1 < duncePerimeter p := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsub : i.1 + 1 + duncePerimeter p - 1 = i.1 + duncePerimeter p := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

lemma dunceNext_ne_self {p : ℕ} (i : Fin (duncePerimeter p)) :
    dunceNext i ≠ i := by
  intro hEq
  have hval := congrArg Fin.val hEq
  dsimp [dunceNext] at hval
  have hN : 3 ≤ duncePerimeter p := by dsimp [duncePerimeter]; omega
  have hi : i.1 < duncePerimeter p := i.2
  by_cases hlast : i.1 + 1 = duncePerimeter p
  · rw [hlast, Nat.mod_self] at hval; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega

lemma duncePrev_ne_self {p : ℕ} (i : Fin (duncePerimeter p)) :
    duncePrev i ≠ i := by
  intro hEq
  have := congrArg dunceNext hEq
  rw [dunceNext_duncePrev] at this
  exact dunceNext_ne_self i this.symm

lemma dunceNext_ne_duncePrev {p : ℕ} (i : Fin (duncePerimeter p)) :
    dunceNext i ≠ duncePrev i := by
  intro hEq
  have hval := congrArg Fin.val hEq
  dsimp [dunceNext, duncePrev] at hval
  have hN : 3 ≤ duncePerimeter p := by dsimp [duncePerimeter]; omega
  have hi : i.1 < duncePerimeter p := i.2
  by_cases h0 : i.1 = 0
  · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · by_cases hlast : i.1 + 1 = duncePerimeter p
    · rw [hlast, Nat.mod_self] at hval
      have hsub : i.1 + duncePerimeter p - 1 = (i.1 - 1) + duncePerimeter p := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hval
      have hsub : i.1 + duncePerimeter p - 1 = (i.1 - 1) + duncePerimeter p := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
      omega

/-- Boundary winding map on `Fin (3(2p + 1))` into `Fin 3`: `p + 1` positive turns
(`0 → 1 → 2 → 0`) followed by `p` negative turns (`0 → 2 → 1 → 0`). -/
def dunceBoundaryRaw (p idx : ℕ) : ℕ :=
  if idx ≤ 3 * (p + 1) then
    idx % 3
  else
    (3 - ((idx - 3 * (p + 1)) % 3)) % 3

lemma dunceBoundaryRaw_lt_three (p idx : ℕ) : dunceBoundaryRaw p idx < 3 := by
  unfold dunceBoundaryRaw
  split_ifs <;> exact Nat.mod_lt _ (by decide)

def dunceBoundaryPos (p : ℕ) (i : Fin (duncePerimeter p)) : Fin 3 :=
  ⟨dunceBoundaryRaw p i.1, dunceBoundaryRaw_lt_three p i.1⟩

lemma dunceBoundaryPos_ne_next {p : ℕ} (hp : 1 ≤ p) (i : Fin (duncePerimeter p)) :
    dunceBoundaryPos p i ≠ dunceBoundaryPos p (dunceNext i) := by
  intro hEq
  have hval : dunceBoundaryRaw p i.1 = dunceBoundaryRaw p ((i.1 + 1) % (3 * (2 * p + 1))) :=
    congrArg Fin.val hEq
  have hi : i.1 < 3 * (2 * p + 1) := i.2
  by_cases hlast : i.1 + 1 = 3 * (2 * p + 1)
  · rw [hlast, Nat.mod_self] at hval
    unfold dunceBoundaryRaw at hval
    have hcond1 : ¬ (i.1 ≤ 3 * (p + 1)) := by omega
    simp only [hcond1, ↓reduceIte, Nat.zero_le, Nat.zero_mod] at hval
    omega
  · have hmod : (i.1 + 1) % (3 * (2 * p + 1)) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hval
    unfold dunceBoundaryRaw at hval
    by_cases h1 : i.1 < 3 * (p + 1)
    · have h1a : i.1 ≤ 3 * (p + 1) := le_of_lt h1
      have h1b : i.1 + 1 ≤ 3 * (p + 1) := h1
      simp only [h1a, h1b, ↓reduceIte] at hval
      omega
    · by_cases h2 : i.1 = 3 * (p + 1)
      · have h2a : i.1 ≤ 3 * (p + 1) := le_of_eq h2
        have h2b : ¬ (i.1 + 1 ≤ 3 * (p + 1)) := by omega
        simp only [h2a, h2b, ↓reduceIte] at hval
        omega
      · have h3a : ¬ (i.1 ≤ 3 * (p + 1)) := by omega
        have h3b : ¬ (i.1 + 1 ≤ 3 * (p + 1)) := by omega
        simp only [h3a, h3b, ↓reduceIte] at hval
        omega

/-- Central cone triangle `{apex, rim i, rim (next i)}` of sector `i`. -/
def dunceConeTri {p : ℕ} (i : Fin (duncePerimeter p)) : Finset (DunceVertex p) :=
  {dunceApex p, dunceRim i, dunceRim (dunceNext i)}

/-- Inner collar triangle `{base(pos i), rim i, rim (next i)}` of sector `i`. -/
def dunceInnerTri {p : ℕ} (i : Fin (duncePerimeter p)) : Finset (DunceVertex p) :=
  {dunceBase p (dunceBoundaryPos p i), dunceRim i, dunceRim (dunceNext i)}

/-- Outer collar triangle `{base(pos i), base(pos (next i)), rim (next i)}` of sector `i`. -/
def dunceOuterTri {p : ℕ} (i : Fin (duncePerimeter p)) : Finset (DunceVertex p) :=
  {dunceBase p (dunceBoundaryPos p i), dunceBase p (dunceBoundaryPos p (dunceNext i)),
   dunceRim (dunceNext i)}

/-- The `9(2p + 1)` facet triangles of the simplicial `(p + 1, p)`-Dunce complex. -/
def dunceTriangles (p : ℕ) : Finset (Finset (DunceVertex p)) :=
  (Finset.univ : Finset (Fin (duncePerimeter p))).biUnion fun i =>
    {dunceConeTri i, dunceInnerTri i, dunceOuterTri i}

/-- The simplicial `(p + 1, p)`-Dunce complex `dunceComplex p`. -/
def dunceComplex (p : ℕ) : FiniteSimplicialComplex (DunceVertex p) :=
  ofFacets (dunceTriangles p)

lemma dunceTriangles_nonempty (p : ℕ) : (dunceTriangles p).Nonempty := by
  let i0 : Fin (duncePerimeter p) := ⟨0, by dsimp [duncePerimeter]; omega⟩
  exact ⟨dunceConeTri i0, Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ i0, by simp⟩⟩

private lemma card_triple {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).card = 3 := by
  have ha_not : a ∉ ({b, c} : Finset α) := by simp [hab, hac]
  rw [Finset.card_insert_of_notMem ha_not, Finset.card_pair hbc]

private lemma subset_triple_card_two {α : Type*} [DecidableEq α] {a b c : α} {ρ : Finset α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsub : ρ ⊆ ({a, b, c} : Finset α)) (hcard : ρ.card = 2) :
    ρ = {a, b} ∨ ρ = {a, c} ∨ ρ = {b, c} := by
  have htriple_card : ({a, b, c} : Finset α).card = 3 := card_triple hab hac hbc
  have hdiff : (({a, b, c} : Finset α) \ ρ).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
  have hx_mem : x ∈ ({a, b, c} : Finset α) \ ρ := by rw [hx]; simp
  have hx_in : x ∈ ({a, b, c} : Finset α) := (Finset.mem_sdiff.mp hx_mem).1
  have hx_not : x ∉ ρ := (Finset.mem_sdiff.mp hx_mem).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
  rcases hx_in with rfl | rfl | rfl
  · right; right
    have hρ_sub : ρ ⊆ {b, c} := by
      intro y hy
      rcases Finset.mem_insert.mp (hsub hy) with rfl | hy'
      · exact (hx_not hy).elim
      · exact hy'
    exact Finset.eq_of_subset_of_card_le hρ_sub (by rw [Finset.card_pair hbc]; omega)
  · right; left
    have hρ_sub : ρ ⊆ {a, c} := by
      intro y hy
      have hy_in := hsub hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in ⊢
      rcases hy_in with rfl | rfl | rfl
      · left; rfl
      · exact (hx_not hy).elim
      · right; rfl
    exact Finset.eq_of_subset_of_card_le hρ_sub (by rw [Finset.card_pair hac]; omega)
  · left
    have hρ_sub : ρ ⊆ {a, b} := by
      intro y hy
      have hy_in := hsub hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in ⊢
      rcases hy_in with rfl | rfl | rfl
      · left; rfl
      · right; rfl
      · exact (hx_not hy).elim
    exact Finset.eq_of_subset_of_card_le hρ_sub (by rw [Finset.card_pair hab]; omega)

private lemma dunceBase_ne_apex {p : ℕ} (r : Fin 3) : dunceBase p r ≠ dunceApex p := by
  intro h; have := congrArg Fin.val h; dsimp [dunceBase, dunceApex] at this; omega

private lemma dunceBase_ne_rim {p : ℕ} (r : Fin 3) (i : Fin (duncePerimeter p)) :
    dunceBase p r ≠ dunceRim i := by
  intro h; have := congrArg Fin.val h; dsimp [dunceBase, dunceRim] at this; omega

private lemma dunceApex_ne_rim {p : ℕ} (i : Fin (duncePerimeter p)) :
    dunceApex p ≠ dunceRim i := by
  intro h; have := congrArg Fin.val h; dsimp [dunceApex, dunceRim] at this; omega

private lemma dunceRim_inj {p : ℕ} {i j : Fin (duncePerimeter p)}
    (h : dunceRim i = dunceRim j) : i = j := by
  ext; have := congrArg Fin.val h; dsimp [dunceRim] at this; omega

private lemma dunceBase_inj {p : ℕ} {r s : Fin 3}
    (h : dunceBase p r = dunceBase p s) : r = s := by
  ext; have := congrArg Fin.val h; dsimp [dunceBase] at this; exact this

private lemma exists_positive_winding_witness {p : ℕ} (hp : 1 ≤ p)
    {r s : Fin 3} (hrs : r ≠ s) (avoidRim : Fin (duncePerimeter p)) :
    ∃ k : Fin (duncePerimeter p),
      dunceNext k ≠ avoidRim ∧
      ({dunceBase p r, dunceBase p s} : Finset (DunceVertex p)) ⊆ dunceOuterTri k := by
  have hN : 9 ≤ duncePerimeter p := nine_le_duncePerimeter hp
  have h_pair :
      ({r, s} : Finset (Fin 3)) = {0, 1} ∨
      ({r, s} : Finset (Fin 3)) = {1, 2} ∨
      ({r, s} : Finset (Fin 3)) = {2, 0} := by
    have hsub : ({r, s} : Finset (Fin 3)) ⊆ {0, 1, 2} := by
      intro x _; match x with | ⟨0, _⟩ => simp | ⟨1, _⟩ => simp | ⟨2, _⟩ => simp
    rcases subset_triple_card_two (by decide) (by decide) (by decide) hsub
      (Finset.card_pair hrs) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (by simpa [Finset.pair_comm] using h))
    · exact Or.inr (Or.inl h)
  have h_sector : ∀ (idx : ℕ) (hidx : idx < 6),
      let k : Fin (duncePerimeter p) := ⟨idx, by omega⟩
      dunceBoundaryPos p k = ⟨idx % 3, Nat.mod_lt _ (by decide)⟩ ∧
      dunceBoundaryPos p (dunceNext k) = ⟨(idx + 1) % 3, Nat.mod_lt _ (by decide)⟩ ∧
      (dunceNext k).1 = idx + 1 := by
    intro idx hidx
    dsimp [dunceBoundaryPos, dunceBoundaryRaw, dunceNext]
    have hle1 : idx ≤ 3 * (p + 1) := by omega
    have hmod : (idx + 1) % duncePerimeter p = idx + 1 := Nat.mod_eq_of_lt (by omega)
    have hle2 : idx + 1 ≤ 3 * (p + 1) := by omega
    refine ⟨?_, ?_, hmod⟩
    · simp only [hle1, ↓reduceIte]
    · simp only [hmod, hle2, ↓reduceIte]
  have pick_of_base : ∀ (b : ℕ) (hb : b < 3),
      ({r, s} : Finset (Fin 3)) =
        {⟨b % 3, Nat.mod_lt _ (by decide)⟩, ⟨(b + 1) % 3, Nat.mod_lt _ (by decide)⟩} →
      ∃ k : Fin (duncePerimeter p),
        dunceNext k ≠ avoidRim ∧
        ({dunceBase p r, dunceBase p s} : Finset (DunceVertex p)) ⊆ dunceOuterTri k := by
    intro b hb hEq_pair
    let k1 : Fin (duncePerimeter p) := ⟨b, by omega⟩
    let k2 : Fin (duncePerimeter p) := ⟨b + 3, by omega⟩
    obtain ⟨hp1, hq1, hn1⟩ := h_sector b (by omega)
    obtain ⟨hp2, hq2, hn2⟩ := h_sector (b + 3) (by omega)
    have hsub_k : ∀ k : Fin (duncePerimeter p),
        dunceBoundaryPos p k = ⟨b % 3, Nat.mod_lt _ (by decide)⟩ →
        dunceBoundaryPos p (dunceNext k) = ⟨(b + 1) % 3, Nat.mod_lt _ (by decide)⟩ →
        ({dunceBase p r, dunceBase p s} : Finset (DunceVertex p)) ⊆ dunceOuterTri k := by
      intro k hk1 hk2 x hx
      have himg : ({dunceBase p r, dunceBase p s} : Finset (DunceVertex p)) =
          ({r, s} : Finset (Fin 3)).image (dunceBase p) := by simp
      rw [himg, hEq_pair] at hx
      simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton] at hx
      dsimp [dunceOuterTri]
      rw [hk1, hk2]
      rcases hx with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    by_cases hne1 : dunceNext k1 ≠ avoidRim
    · exact ⟨k1, hne1, hsub_k k1 hp1 hq1⟩
    · push Not at hne1
      have hne2 : dunceNext k2 ≠ avoidRim := by
        intro hEq2
        have hv1 : (dunceNext k1).1 = b + 1 := hn1
        have hv2 : (dunceNext k2).1 = b + 4 := hn2
        rw [hne1] at hv1; rw [hEq2] at hv2; omega
      have hmod1 : (b + 3) % 3 = b % 3 := Nat.add_mod_right b 3
      have hmod2 : (b + 3 + 1) % 3 = (b + 1) % 3 := by
        rw [show b + 3 + 1 = (b + 1) + 3 by omega, Nat.add_mod_right]
      refine ⟨k2, hne2, hsub_k k2 ?_ ?_⟩
      · ext; rw [hp2]; exact hmod1
      · ext; rw [hq2]; exact hmod2
  rcases h_pair with h01 | h12 | h20
  · exact pick_of_base 0 (by decide) h01
  · exact pick_of_base 1 (by decide) h12
  · exact pick_of_base 2 (by decide) h20

/-- **Every Generalized `(p + 1, p)`-Dunce Triangle Family (`p ≥ 1`) Is Ridge-Closed**:
every triangle has `3` distinct vertices and every `2`-element edge lies in at least
two distinct triangles of `dunceTriangles p`. -/
theorem isRidgeClosedFamily_dunceTriangles {p : ℕ} (hp : 1 ≤ p) :
    IsRidgeClosedFamily (dunceTriangles p) 2 := by
  refine ⟨?_, ?_⟩
  · intro σ hσ
    obtain ⟨i, _, hσi⟩ := Finset.mem_biUnion.mp hσ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσi
    rcases hσi with rfl | rfl | rfl
    · exact card_triple (dunceApex_ne_rim i) (dunceApex_ne_rim _)
        (fun h => dunceNext_ne_self i (dunceRim_inj h).symm)
    · exact card_triple (dunceBase_ne_rim _ i) (dunceBase_ne_rim _ _)
        (fun h => dunceNext_ne_self i (dunceRim_inj h).symm)
    · exact card_triple
        (fun h => dunceBoundaryPos_ne_next hp i (dunceBase_inj h))
        (dunceBase_ne_rim _ _) (dunceBase_ne_rim _ _)
  · intro σ hσ ρ hρ_sub hρ_card
    obtain ⟨i, _, hσi⟩ := Finset.mem_biUnion.mp hσ
    have hmem_cone : ∀ k, dunceConeTri k ∈ dunceTriangles p := fun k =>
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, by simp⟩
    have hmem_inner : ∀ k, dunceInnerTri k ∈ dunceTriangles p := fun k =>
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, by simp⟩
    have hmem_outer : ∀ k, dunceOuterTri k ∈ dunceTriangles p := fun k =>
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, by simp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσi
    rcases hσi with rfl | rfl | rfl
    · rcases subset_triple_card_two (dunceApex_ne_rim i) (dunceApex_ne_rim _)
        (fun h => dunceNext_ne_self i (dunceRim_inj h).symm) hρ_sub hρ_card with
        rfl | rfl | rfl
      · refine ⟨dunceConeTri (duncePrev i), hmem_cone _, ?_, ?_⟩
        · intro hEq
          have hmem : dunceRim (duncePrev i) ∈ dunceConeTri i := by
            rw [← hEq]; dsimp [dunceConeTri]; simp
          simp only [dunceConeTri, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2 | h3
          · exact dunceApex_ne_rim _ h1.symm
          · exact duncePrev_ne_self i (dunceRim_inj h2)
          · exact dunceNext_ne_duncePrev i (dunceRim_inj h3).symm
        · intro x hx
          dsimp [dunceConeTri] at hx ⊢
          rw [dunceNext_duncePrev]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · left; rfl
          · right; right; rfl
      · refine ⟨dunceConeTri (dunceNext i), hmem_cone _, ?_, ?_⟩
        · intro hEq
          have hmem : dunceRim i ∈ dunceConeTri (dunceNext i) := by
            rw [hEq]; dsimp [dunceConeTri]; simp
          simp only [dunceConeTri, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2 | h3
          · exact dunceApex_ne_rim _ h1.symm
          · exact dunceNext_ne_self i (dunceRim_inj h2).symm
          · have := congrArg duncePrev (dunceRim_inj h3)
            rw [duncePrev_dunceNext] at this
            exact dunceNext_ne_duncePrev i this.symm
        · intro x hx
          simp only [dunceConeTri, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · left; rfl
          · right; left; rfl
      · refine ⟨dunceInnerTri i, hmem_inner i, ?_, ?_⟩
        · intro hEq
          have hmem : dunceApex p ∈ dunceInnerTri i := by
            rw [hEq]; dsimp [dunceConeTri]; simp
          simp only [dunceInnerTri, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2 | h3
          · exact dunceBase_ne_apex _ h1.symm
          · exact dunceApex_ne_rim _ h2
          · exact dunceApex_ne_rim _ h3
        · intro x hx
          simp only [dunceInnerTri, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · right; left; rfl
          · right; right; rfl
    · rcases subset_triple_card_two (dunceBase_ne_rim _ i) (dunceBase_ne_rim _ _)
        (fun h => dunceNext_ne_self i (dunceRim_inj h).symm) hρ_sub hρ_card with
        rfl | rfl | rfl
      · refine ⟨dunceOuterTri (duncePrev i), hmem_outer _, ?_, ?_⟩
        · intro hEq
          have hmem : dunceRim (dunceNext i) ∈ dunceOuterTri (duncePrev i) := by
            rw [hEq]; dsimp [dunceInnerTri]; simp
          simp only [dunceOuterTri, dunceNext_duncePrev, Finset.mem_insert,
            Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2 | h3
          · exact dunceBase_ne_rim _ _ h1.symm
          · exact dunceBase_ne_rim _ _ h2.symm
          · exact dunceNext_ne_self i (dunceRim_inj h3)
        · intro x hx
          simp only [dunceOuterTri, dunceNext_duncePrev, Finset.mem_insert,
            Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · right; left; rfl
          · right; right; rfl
      · refine ⟨dunceOuterTri i, hmem_outer i, ?_, ?_⟩
        · intro hEq
          have hmem : dunceRim i ∈ dunceOuterTri i := by
            rw [hEq]; dsimp [dunceInnerTri]; simp
          simp only [dunceOuterTri, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2 | h3
          · exact dunceBase_ne_rim _ _ h1.symm
          · exact dunceBase_ne_rim _ _ h2.symm
          · exact dunceNext_ne_self i (dunceRim_inj h3).symm
        · intro x hx
          simp only [dunceOuterTri, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · left; rfl
          · right; right; rfl
      · refine ⟨dunceConeTri i, hmem_cone i, ?_, ?_⟩
        · intro hEq
          have hmem : dunceApex p ∈ dunceInnerTri i := by
            rw [← hEq]; dsimp [dunceConeTri]; simp
          simp only [dunceInnerTri, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2 | h3
          · exact dunceBase_ne_apex _ h1.symm
          · exact dunceApex_ne_rim _ h2
          · exact dunceApex_ne_rim _ h3
        · intro x hx
          simp only [dunceConeTri, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · right; left; rfl
          · right; right; rfl
    · rcases subset_triple_card_two
        (fun h => dunceBoundaryPos_ne_next hp i (dunceBase_inj h))
        (dunceBase_ne_rim _ _) (dunceBase_ne_rim _ _) hρ_sub hρ_card with
        rfl | rfl | rfl
      · obtain ⟨k, hk_ne, hk_sub⟩ := exists_positive_winding_witness hp
          (dunceBoundaryPos_ne_next hp i) (dunceNext i)
        refine ⟨dunceOuterTri k, hmem_outer k, ?_, hk_sub⟩
        intro hEq
        have hmem : dunceRim (dunceNext k) ∈ dunceOuterTri i := by
          rw [← hEq]; dsimp [dunceOuterTri]; simp
        simp only [dunceOuterTri, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2 | h3
        · exact dunceBase_ne_rim _ _ h1.symm
        · exact dunceBase_ne_rim _ _ h2.symm
        · exact hk_ne (dunceRim_inj h3)
      · refine ⟨dunceInnerTri i, hmem_inner i, ?_, ?_⟩
        · intro hEq
          have hmem : dunceRim i ∈ dunceOuterTri i := by
            rw [← hEq]; dsimp [dunceInnerTri]; simp
          simp only [dunceOuterTri, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2 | h3
          · exact dunceBase_ne_rim _ _ h1.symm
          · exact dunceBase_ne_rim _ _ h2.symm
          · exact dunceNext_ne_self i (dunceRim_inj h3).symm
        · intro x hx
          simp only [dunceInnerTri, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · left; rfl
          · right; right; rfl
      · refine ⟨dunceInnerTri (dunceNext i), hmem_inner _, ?_, ?_⟩
        · intro hEq
          have hmem : dunceRim (dunceNext (dunceNext i)) ∈ dunceOuterTri i := by
            rw [← hEq]; dsimp [dunceInnerTri]; simp
          simp only [dunceOuterTri, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2 | h3
          · exact dunceBase_ne_rim _ _ h1.symm
          · exact dunceBase_ne_rim _ _ h2.symm
          · exact dunceNext_ne_self (dunceNext i) (dunceRim_inj h3)
        · intro x hx
          simp only [dunceInnerTri, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · left; rfl
          · right; left; rfl

lemma dunceComplex_card_le_three (p : ℕ) {μ : Finset (DunceVertex p)}
    (hμ : μ ∈ (dunceComplex p).simplices) : μ.card ≤ 3 := by
  obtain ⟨γ, hγ, hμγ⟩ := Finset.mem_biUnion.mp hμ
  have hsub : μ ⊆ γ := Finset.mem_powerset.mp (Finset.mem_erase.mp hμγ).2
  have hγ_le : γ.card ≤ 3 := by
    obtain ⟨i, _, hγi⟩ := Finset.mem_biUnion.mp hγ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hγi
    rcases hγi with rfl | rfl | rfl <;>
      exact le_trans (Finset.card_insert_le _ _)
        (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
  exact le_trans (Finset.card_le_card hsub) hγ_le

lemma dunceTriangles_subset_dunceComplex {p : ℕ} (hp : 1 ≤ p) :
    dunceTriangles p ⊆ (dunceComplex p).simplices := by
  intro σ hσ
  have hcard : σ.card = 3 := (isRidgeClosedFamily_dunceTriangles hp).1 σ hσ
  have hne : σ ≠ ∅ := (Finset.card_pos.mp (by omega)).ne_empty
  exact Finset.mem_biUnion.mpr ⟨σ, hσ,
    Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset.mpr (Finset.Subset.refl σ)⟩⟩

/-- **Non-Collapsibility of All Generalized `(p + 1, p)`-Dunce Complexes (`p ≥ 1`)**. -/
theorem not_isCollapsible_dunceComplex {p : ℕ} (hp : 1 ≤ p) :
    ¬ (dunceComplex p).IsCollapsible :=
  not_isCollapsible_of_ridgeClosedFamily (by decide)
    (dunceTriangles_nonempty p)
    (fun _ hμ => dunceComplex_card_le_three p hμ)
    (dunceTriangles_subset_dunceComplex hp)
    (isRidgeClosedFamily_dunceTriangles hp)

/-- **Subdivision-Invariant Non-Collapsibility of `dunceTriangles p` (`p ≥ 1`)**:
no 2-dimensional simplicial complex containing an iterated fresh-vertex stellar edge
subdivision of `dunceTriangles p` is simplicially collapsible. -/
theorem not_isCollapsible_of_iteratedEdgeSubdivision_dunce
    {p : ℕ} (hp : 1 ≤ p) {V : Type*} [DecidableEq V]
    (emb : DunceVertex p ↪ V)
    {K : FiniteSimplicialComplex V} {S' : Finset (Finset V)}
    (hsub : IteratedEdgeSubdivision ((dunceTriangles p).image (fun σ => σ.image emb)) S')
    (hdim : ∀ μ ∈ K.simplices, μ.card ≤ 3)
    (hS'_sub : S' ⊆ K.simplices) :
    ¬ K.IsCollapsible := by
  have himg_inj : Function.Injective (fun σ : Finset (DunceVertex p) => σ.image emb) := by
    intro σ₁ σ₂ hEq
    ext x
    have : emb x ∈ σ₁.image emb ↔ emb x ∈ σ₂.image emb := by dsimp at hEq; rw [hEq]
    simpa [emb.injective.eq_iff] using this
  have hS_closed : IsRidgeClosedFamily ((dunceTriangles p).image (fun σ => σ.image emb)) 2 := by
    have hD := isRidgeClosedFamily_dunceTriangles hp
    refine ⟨?_, ?_⟩
    · intro τ hτ
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ
      rw [Finset.card_image_of_injective _ emb.injective, hD.1 σ hσ]
    · intro τ hτ ρ hρ_sub hρ_card
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ
      let ρ₀ : Finset (DunceVertex p) := σ.filter (fun x => emb x ∈ ρ)
      have hρ₀_img : ρ₀.image emb = ρ := by
        ext y
        simp only [ρ₀, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨_, hxρ⟩, rfl⟩; exact hxρ
        · intro hy
          obtain ⟨x, hxσ, rfl⟩ := Finset.mem_image.mp (hρ_sub hy)
          exact ⟨x, ⟨hxσ, hy⟩, rfl⟩
      have hρ₀_card : ρ₀.card = 2 := by
        rw [← Finset.card_image_of_injective ρ₀ emb.injective, hρ₀_img, hρ_card]
      obtain ⟨σ', hσ', hne, hsub'⟩ := hD.2 σ hσ ρ₀ (Finset.filter_subset _ _) hρ₀_card
      refine ⟨σ'.image emb, Finset.mem_image_of_mem _ hσ',
        fun h => hne (himg_inj h), ?_⟩
      rw [← hρ₀_img]
      exact Finset.image_subset_image hsub'
  exact not_isCollapsible_of_iteratedEdgeSubdivision
    ((dunceTriangles_nonempty p).image _) hS_closed hsub hdim hS'_sub

/-- Bottom-face subcomplex `dunceComplex p × {none}` inside `starPrism (dunceComplex p) 1`. -/
def dunceBaseSubcomplex (p : ℕ) :
    FiniteSimplicialComplex (DunceVertex p × Option (Fin 1)) :=
  multiAttachmentPrism (dunceComplex p) 1 (fun _ => ∅) (by intro _ _ _ h; simp at h)

/-- **Greedy Top-Down Prism Trap Theorem (`p ≥ 1`)**: for every `p ≥ 1`, the 3D simplicial
prism `starPrism (dunceComplex p) 1` collapses simplicially onto `dunceBaseSubcomplex p`,
which is strictly non-collapsible (`¬ (dunceBaseSubcomplex p).IsCollapsible`). -/
theorem duncePrism_collapsesTo_nonCollapsibleBase {p : ℕ} (hp : 1 ≤ p) :
    (starPrism (dunceComplex p) 1).CollapsesTo (dunceBaseSubcomplex p) ∧
    ¬ (dunceBaseSubcomplex p).IsCollapsible := by
  refine ⟨singlePrism_collapsesTo_base (dunceComplex p), ?_⟩
  let emb : DunceVertex p ↪ (DunceVertex p × Option (Fin 1)) :=
    ⟨fun v => (v, none), fun _ _ h => (Prod.mk.inj h).1⟩
  apply not_isCollapsible_of_iteratedEdgeSubdivision_dunce hp emb
    (IteratedEdgeSubdivision.refl _)
  · intro μ hμ
    have hatt := (mem_multiAttachmentPrism_iff (dunceComplex p) 1 (fun _ => ∅)
      (by intro _ _ _ h; simp at h) μ).mp hμ
    have hinj_on : ∀ x ∈ μ, ∀ y ∈ μ, Prod.fst x = Prod.fst y → x = y := by
      intro ⟨vx, ox⟩ hx ⟨vy, oy⟩ hy hEq
      dsimp at hEq; subst hEq
      cases ox with
      | none =>
        cases oy with
        | none => rfl
        | some j => exact False.elim (Finset.notMem_empty _ (hatt.2 (vx, some j) hy j rfl))
      | some j => exact False.elim (Finset.notMem_empty _ (hatt.2 (vx, some j) hx j rfl))
    have hcard_eq : (projFirst μ).card = μ.card := Finset.card_image_of_injOn hinj_on
    rw [← hcard_eq]
    exact dunceComplex_card_le_three p hatt.1.2.1
  · intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ
    rw [dunceBaseSubcomplex, mem_multiAttachmentPrism_iff]
    have hσK : σ ∈ (dunceComplex p).simplices := dunceTriangles_subset_dunceComplex hp hσ
    have hσ_ne : σ.Nonempty := (dunceComplex p).nonempty_of_mem hσK
    have hproj : projFirst (σ.image emb) = σ := by
      ext v
      simp only [projFirst, Finset.mem_image]
      constructor
      · rintro ⟨q, ⟨u, hu, rfl⟩, rfl⟩
        exact hu
      · intro hv
        exact ⟨emb v, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨⟨hσ_ne.image emb, by rw [hproj]; exact hσK, ?_, ?_⟩, ?_⟩
    · intro q hq _ _ i _ hi _
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq
      cases hi
    · intro _ _ q hq _ hq2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq
      cases hq2
    · intro q hq j hj
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq
      cases hj

end GeneralizedDunceFamily

/-! ### Simplicial Ear-Expansion Engine (`ofFacets` Leaf & Triangle-Ear Lemmas) -/

section EarExpansionEngine

variable {U : Type*} [DecidableEq U]

lemma ext_simplices {A B : FiniteSimplicialComplex U} (h : A.simplices = B.simplices) :
    A = B := by
  cases A; cases B; congr

lemma ofFacets_eq_of_mutual_cover {F G : Finset (Finset U)}
    (hFG : ∀ α ∈ F, ∃ β ∈ G, α ⊆ β)
    (hGF : ∀ β ∈ G, ∃ α ∈ F, β ⊆ α) :
    ofFacets F = ofFacets G := by
  apply ext_simplices
  ext η
  simp only [ofFacets, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_powerset]
  constructor
  · rintro ⟨α, hα, hne, hsub⟩
    obtain ⟨β, hβ, hαβ⟩ := hFG α hα
    exact ⟨β, hβ, hne, hsub.trans hαβ⟩
  · rintro ⟨β, hβ, hne, hsub⟩
    obtain ⟨α, hα, hβα⟩ := hGF β hβ
    exact ⟨α, hα, hne, hsub.trans hβα⟩

lemma mem_ofFacets_iff {F : Finset (Finset U)} {η : Finset U} :
    η ∈ (ofFacets F).simplices ↔ η.Nonempty ∧ ∃ γ ∈ F, η ⊆ γ := by
  simp only [ofFacets, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_powerset,
    Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨γ, hγ, hne, hsub⟩; exact ⟨hne, γ, hγ, hsub⟩
  · rintro ⟨hne, γ, hγ, hsub⟩; exact ⟨γ, hγ, hne, hsub⟩

lemma isCollapsible_ofFacets_singleton (v : U) :
    (ofFacets ({({v} : Finset U)} : Finset (Finset U))).IsCollapsible := by
  refine ⟨v, ofFacets {({v} : Finset U)}, ?_, CollapsesTo.refl _⟩
  ext η
  rw [mem_ofFacets_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨x, hx⟩, γ, hγ, hsub⟩
    rw [Finset.mem_singleton] at hγ; subst hγ
    apply Finset.Subset.antisymm hsub
    intro y hy; rw [Finset.mem_singleton.mp hy]
    have hx_v : x = v := Finset.mem_singleton.mp (hsub hx)
    rwa [← hx_v]
  · rintro rfl
    exact ⟨Finset.singleton_nonempty v, {v}, Finset.mem_singleton_self _, Finset.Subset.refl _⟩

/-- **Pendant Leaf Expansion Lemma**: inserting a 1-simplex `{v, w}` where `{v} ∈ ofFacets F`
and `w` appears in no facet of `F` preserves `IsCollapsible`. -/
theorem isCollapsible_ofFacets_insert_leafEdge {F : Finset (Finset U)} {v w : U}
    (hcol : (ofFacets F).IsCollapsible)
    (hv : ({v} : Finset U) ∈ (ofFacets F).simplices)
    (hw_fresh : ∀ γ ∈ F, w ∉ γ) :
    (ofFacets (insert ({v, w} : Finset U) F)).IsCollapsible := by
  have hvw_ne : v ≠ w := by
    intro hEq; subst hEq
    rw [mem_ofFacets_iff] at hv
    rcases hv with ⟨_, γ, hγ, hsub⟩
    exact hw_fresh γ hγ (hsub (Finset.mem_singleton_self v))
  have hw_not : ({w} : Finset U) ∉ (ofFacets F).simplices := by
    rw [mem_ofFacets_iff]
    rintro ⟨_, γ, hγ, hsub⟩
    exact hw_fresh γ hγ (hsub (Finset.mem_singleton_self w))
  have hvw_not : ({v, w} : Finset U) ∉ (ofFacets F).simplices := by
    rw [mem_ofFacets_iff]
    rintro ⟨_, γ, hγ, hsub⟩
    exact hw_fresh γ hγ (hsub (by simp))
  have hsimp_eq : (ofFacets (insert ({v, w} : Finset U) F)).simplices =
      insert ({v, w} : Finset U) (insert ({w} : Finset U) (ofFacets F).simplices) := by
    ext η
    rw [mem_ofFacets_iff, Finset.mem_insert, Finset.mem_insert, mem_ofFacets_iff]
    constructor
    · rintro ⟨hne, γ, hγ_ins, hsub⟩
      rcases Finset.mem_insert.mp hγ_ins with rfl | hγF
      · by_cases hwm : w ∈ η
        · by_cases hvm : v ∈ η
          · left
            apply Finset.Subset.antisymm hsub
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          · right; left
            apply Finset.Subset.antisymm
            · intro x hx
              rcases Finset.mem_insert.mp (hsub hx) with rfl | hxw
              · exact (hvm hx).elim
              · exact hxw
            · exact Finset.singleton_subset_iff.mpr hwm
        · right; right
          have hη_eq : η = {v} := by
            rcases hne with ⟨x, hx⟩
            have hxv : x = v := by
              rcases Finset.mem_insert.mp (hsub hx) with rfl | hxw
              · rfl
              · rw [Finset.mem_singleton] at hxw; exact (hwm (hxw ▸ hx)).elim
            apply Finset.Subset.antisymm
            · intro y hy
              rcases Finset.mem_insert.mp (hsub hy) with rfl | hyw
              · exact Finset.mem_singleton_self _
              · rw [Finset.mem_singleton] at hyw; exact (hwm (hyw ▸ hy)).elim
            · rw [← hxv]; exact Finset.singleton_subset_iff.mpr hx
          rw [hη_eq]; exact (mem_ofFacets_iff.mp hv)
      · exact Or.inr (Or.inr ⟨hne, γ, hγF, hsub⟩)
    · rintro (rfl | rfl | ⟨hne, γ, hγF, hsub⟩)
      · exact ⟨Finset.insert_nonempty _ _, {v, w}, Finset.mem_insert_self _ _, Finset.Subset.refl _⟩
      · exact ⟨Finset.singleton_nonempty w, {v, w}, Finset.mem_insert_self _ _, by simp⟩
      · exact ⟨hne, γ, Finset.mem_insert_of_mem hγF, hsub⟩
  have hstep : (ofFacets (insert ({v, w} : Finset U) F)).ElementaryCollapse
      (ofFacets F) {w} {v, w} := by
    refine ⟨⟨?_, ?_, by simp, ?_, ?_⟩, ?_⟩
    · rw [hsimp_eq]; simp
    · rw [hsimp_eq]; simp
    · rw [Finset.card_pair hvw_ne, Finset.card_singleton]
    · intro η hη hsub
      rw [hsimp_eq, Finset.mem_insert, Finset.mem_insert] at hη
      rcases hη with rfl | rfl | hηF
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exfalso
        exact hw_not ((ofFacets F).down_closed hηF (Finset.singleton_nonempty w) hsub)
    · rw [hsimp_eq]
      have hne_pair : ({w} : Finset U) ≠ {v, w} := by
        intro hEq
        have : v ∈ ({w} : Finset U) := by rw [hEq]; simp
        exact hvw_ne (Finset.mem_singleton.mp this)
      rw [Finset.erase_insert (by simp [hne_pair.symm, hvw_not]),
          Finset.erase_insert hw_not]
  rcases hcol with ⟨pt, Kpt, hKpt, hsteps⟩
  exact ⟨pt, Kpt, hKpt, CollapsesTo.step hstep hsteps⟩

/-- **Triangle Ear Expansion Lemma**: inserting a triangle `{a, b, c}` across existing edges
`{a, b}, {b, c} ∈ ofFacets F` when `{a, c}` is contained in no facet of `F` preserves
`IsCollapsible`. -/
theorem isCollapsible_ofFacets_insert_triangleEar {F : Finset (Finset U)} {a b c : U}
    (hcol : (ofFacets F).IsCollapsible)
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (hbc_ne : b ≠ c)
    (hab_mem : ({a, b} : Finset U) ∈ (ofFacets F).simplices)
    (hbc_mem : ({b, c} : Finset U) ∈ (ofFacets F).simplices)
    (hac_fresh : ∀ γ ∈ F, ¬ (({a, c} : Finset U) ⊆ γ)) :
    (ofFacets (insert ({a, b, c} : Finset U) F)).IsCollapsible := by
  have hac_not : ({a, c} : Finset U) ∉ (ofFacets F).simplices := by
    rw [mem_ofFacets_iff]
    rintro ⟨_, γ, hγ, hsub⟩
    exact hac_fresh γ hγ hsub
  have habc_not : ({a, b, c} : Finset U) ∉ (ofFacets F).simplices := by
    intro hmem
    exact hac_not ((ofFacets F).down_closed hmem (Finset.insert_nonempty _ _)
      (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · left; rfl
        · right; right; rfl))
  have ha_mem : ({a} : Finset U) ∈ (ofFacets F).simplices :=
    (ofFacets F).down_closed hab_mem (Finset.singleton_nonempty a) (by simp)
  have hb_mem : ({b} : Finset U) ∈ (ofFacets F).simplices :=
    (ofFacets F).down_closed hab_mem (Finset.singleton_nonempty b) (by simp)
  have hc_mem : ({c} : Finset U) ∈ (ofFacets F).simplices :=
    (ofFacets F).down_closed hbc_mem (Finset.singleton_nonempty c) (by simp)
  have hsimp_eq : (ofFacets (insert ({a, b, c} : Finset U) F)).simplices =
      insert ({a, b, c} : Finset U) (insert ({a, c} : Finset U) (ofFacets F).simplices) := by
    ext η
    rw [mem_ofFacets_iff, Finset.mem_insert, Finset.mem_insert, mem_ofFacets_iff]
    constructor
    · rintro ⟨hne, γ, hγ_ins, hsub⟩
      rcases Finset.mem_insert.mp hγ_ins with rfl | hγF
      · by_cases hac_sub : ({a, c} : Finset U) ⊆ η
        · by_cases hbm : b ∈ η
          · left
            apply Finset.Subset.antisymm hsub
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact hac_sub (by simp)
            · exact hbm
            · exact hac_sub (by simp)
          · right; left
            apply Finset.Subset.antisymm
            · intro x hx
              have hxin := hsub hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxin ⊢
              rcases hxin with rfl | rfl | rfl
              · left; rfl
              · exact (hbm hx).elim
              · right; rfl
            · exact hac_sub
        · right; right
          by_cases ham : a ∈ η
          · have hcm : c ∉ η := fun hc => hac_sub (by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption)
            have hη_sub : η ⊆ {a, b} := by
              intro x hx
              have hxin := hsub hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxin ⊢
              rcases hxin with rfl | rfl | rfl
              · left; rfl
              · right; rfl
              · exact (hcm hx).elim
            exact mem_ofFacets_iff.mp ((ofFacets F).down_closed hab_mem hne hη_sub)
          · have hη_sub : η ⊆ {b, c} := by
              intro x hx
              have hxin := hsub hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxin ⊢
              rcases hxin with rfl | rfl | rfl
              · exact (ham hx).elim
              · left; rfl
              · right; rfl
            exact mem_ofFacets_iff.mp ((ofFacets F).down_closed hbc_mem hne hη_sub)
      · exact Or.inr (Or.inr ⟨hne, γ, hγF, hsub⟩)
    · rintro (rfl | rfl | ⟨hne, γ, hγF, hsub⟩)
      · exact ⟨Finset.insert_nonempty _ _, {a, b, c}, Finset.mem_insert_self _ _,
          Finset.Subset.refl _⟩
      · refine ⟨Finset.insert_nonempty _ _, {a, b, c}, Finset.mem_insert_self _ _, ?_⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · left; rfl
        · right; right; rfl
      · exact ⟨hne, γ, Finset.mem_insert_of_mem hγF, hsub⟩
  have hstep : (ofFacets (insert ({a, b, c} : Finset U) F)).ElementaryCollapse
      (ofFacets F) {a, c} {a, b, c} := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hsimp_eq]; simp
    · rw [hsimp_eq]; simp
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · left; rfl
      · right; right; rfl
    · rw [card_triple hab_ne hac_ne hbc_ne, Finset.card_pair hac_ne]
    · intro η hη hsub
      rw [hsimp_eq, Finset.mem_insert, Finset.mem_insert] at hη
      rcases hη with rfl | rfl | hηF
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exfalso
        exact hac_not ((ofFacets F).down_closed hηF (Finset.insert_nonempty _ _) hsub)
    · rw [hsimp_eq]
      have hne_tri : ({a, c} : Finset U) ≠ {a, b, c} := by
        intro hEq
        have : b ∈ ({a, c} : Finset U) := by rw [hEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact hab_ne rfl
        · exact hbc_ne rfl
      rw [Finset.erase_insert (by simp [hne_tri.symm, habc_not]),
          Finset.erase_insert hac_not]
  rcases hcol with ⟨pt, Kpt, hKpt, hsteps⟩
  exact ⟨pt, Kpt, hKpt, CollapsesTo.step hstep hsteps⟩

end EarExpansionEngine

/-! ### Constructive `p`-Turn Helical Cylinder Lift (`helicalDunceLift p`, All `p ≥ 1`) -/

section HelicalDunceLift

/-- Vertex type of the `p`-turn helical cylinder lift `helicalDunceLift p`:
`center` lifts `dunceApex p`, `rim i` lifts `dunceRim i`, and `cyl r t` (`t ≤ 3p`)
triangulates the vertical cylinder `S¹ × [0, 3p]` over the 3-vertex base circle `S¹`. -/
inductive HelicalVertex (p : ℕ) where
  | center : HelicalVertex p
  | rim : Fin (duncePerimeter p) → HelicalVertex p
  | cyl : Fin 3 → Fin (3 * p + 1) → HelicalVertex p
  deriving DecidableEq

/-- Vertical height-collapse projection `helicalDunceLift p → dunceComplex p`. -/
def projectHelicalToDunce {p : ℕ} : HelicalVertex p → DunceVertex p
  | .center => dunceApex p
  | .rim i => dunceRim i
  | .cyl r _ => dunceBase p r

/-- Height coordinate `t ∈ {0, ..., 3p}` of boundary station `i < 3(2p + 1)` along the
`(1 + p)`-up, `p`-down helical boundary loop on `S¹ × [0, 3p]`. -/
def helicalHeight (p : ℕ) (i : Fin (duncePerimeter p)) : Fin (3 * p + 1) :=
  ⟨if i.1 ≤ 3 then 0
   else if i.1 ≤ 3 * (p + 1) then i.1 - 3
   else 3 * (2 * p + 1) - i.1,
   by have := i.2; dsimp [duncePerimeter] at this; split_ifs <;> omega⟩

/-- Boundary station `i` on the cylinder `S¹ × [0, 3p]`. -/
def helicalStation (p : ℕ) (i : Fin (duncePerimeter p)) : HelicalVertex p :=
  .cyl (dunceBoundaryPos p i) (helicalHeight p i)

@[simp]
lemma projectHelicalToDunce_station (p : ℕ) (i : Fin (duncePerimeter p)) :
    projectHelicalToDunce (helicalStation p i) = dunceBase p (dunceBoundaryPos p i) := rfl

lemma helicalStation_ne_next {p : ℕ} (hp : 1 ≤ p) (i : Fin (duncePerimeter p)) :
    helicalStation p i ≠ helicalStation p (dunceNext i) := by
  intro hEq
  injection hEq with hr _
  exact dunceBoundaryPos_ne_next hp i hr

/-- Cyclic successor `(r + 1) mod 3` on the 3-vertex base circle `S¹`. -/
def baseNext (r : Fin 3) : Fin 3 :=
  ⟨(r.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩

lemma baseNext_ne_self (r : Fin 3) : baseNext r ≠ r := by
  intro h
  have := congrArg Fin.val h
  dsimp [baseNext] at this
  omega

lemma baseNext_baseNext_ne_self (r : Fin 3) : baseNext (baseNext r) ≠ r := by
  intro h
  have := congrArg Fin.val h
  dsimp [baseNext] at this
  omega

lemma baseNext_three (r : Fin 3) : baseNext (baseNext (baseNext r)) = r := by
  ext
  dsimp [baseNext]
  have : r.1 < 3 := r.2
  omega

lemma fin3_cover (r0 r : Fin 3) :
    r = r0 ∨ r = baseNext r0 ∨ r = baseNext (baseNext r0) := by
  have hr : r.1 < 3 := r.2
  have hr0 : r0.1 < 3 := r0.2
  by_cases h0 : r.1 = r0.1
  · left; exact Fin.ext h0
  · by_cases h1 : r.1 = (r0.1 + 1) % 3
    · right; left; exact Fin.ext h1
    · right; right; apply Fin.ext; dsimp [baseNext]; omega

/-- Lower triangle `{cyl r t, cyl (r+1) t, cyl (r+1) (t+1)}` of cylinder square `(r, t)`. -/
def cylLowerTri {p : ℕ} (r : Fin 3) (t : ℕ) (ht : t < 3 * p) : Finset (HelicalVertex p) :=
  {.cyl r ⟨t, by omega⟩, .cyl (baseNext r) ⟨t, by omega⟩, .cyl (baseNext r) ⟨t + 1, by omega⟩}

/-- Upper triangle `{cyl r t, cyl r (t+1), cyl (r+1) (t+1)}` of cylinder square `(r, t)`. -/
def cylUpperTri {p : ℕ} (r : Fin 3) (t : ℕ) (ht : t < 3 * p) : Finset (HelicalVertex p) :=
  {.cyl r ⟨t, by omega⟩, .cyl r ⟨t + 1, by omega⟩, .cyl (baseNext r) ⟨t + 1, by omega⟩}

/-- Lifted central cone triangle `{center, rim i, rim (next i)}`. -/
def helicalConeTri {p : ℕ} (i : Fin (duncePerimeter p)) : Finset (HelicalVertex p) :=
  {.center, .rim i, .rim (dunceNext i)}

/-- Lifted inner collar triangle `{station i, rim i, rim (next i)}`. -/
def helicalInnerTri {p : ℕ} (i : Fin (duncePerimeter p)) : Finset (HelicalVertex p) :=
  {helicalStation p i, .rim i, .rim (dunceNext i)}

/-- Lifted outer collar triangle `{station i, station (next i), rim (next i)}`. -/
def helicalOuterTri {p : ℕ} (i : Fin (duncePerimeter p)) : Finset (HelicalVertex p) :=
  {helicalStation p i, helicalStation p (dunceNext i), .rim (dunceNext i)}

/-- All facet triangles of `helicalDunceLift p`. -/
def helicalTriangles (p : ℕ) : Finset (Finset (HelicalVertex p)) :=
  ((Finset.univ : Finset (Fin (3 * p))).biUnion fun t =>
    (Finset.univ : Finset (Fin 3)).biUnion fun r =>
      {cylLowerTri r t.1 t.2, cylUpperTri r t.1 t.2}) ∪
  ((Finset.univ : Finset (Fin (duncePerimeter p))).biUnion fun i =>
    {helicalConeTri i, helicalInnerTri i, helicalOuterTri i})

/-- The `p`-turn helical cylinder lift of `dunceComplex p` inside `dunceComplex p × [0, 3p]`. -/
def helicalDunceLift (p : ℕ) : FiniteSimplicialComplex (HelicalVertex p) :=
  ofFacets (helicalTriangles p)

private lemma image_helicalConeTri {p : ℕ} (i : Fin (duncePerimeter p)) :
    (helicalConeTri i).image projectHelicalToDunce = dunceConeTri i := by
  simp [helicalConeTri, dunceConeTri, projectHelicalToDunce]

private lemma image_helicalInnerTri {p : ℕ} (i : Fin (duncePerimeter p)) :
    (helicalInnerTri i).image projectHelicalToDunce = dunceInnerTri i := by
  unfold helicalInnerTri dunceInnerTri
  simp only [Finset.image_insert, Finset.image_singleton, projectHelicalToDunce_station]
  rfl

private lemma image_helicalOuterTri {p : ℕ} (i : Fin (duncePerimeter p)) :
    (helicalOuterTri i).image projectHelicalToDunce = dunceOuterTri i := by
  unfold helicalOuterTri dunceOuterTri
  simp only [Finset.image_insert, Finset.image_singleton, projectHelicalToDunce_station]
  rfl

/-- **Simplicial Surjection Theorem**: vertical height collapse `projectHelicalToDunce`
maps every simplex of `helicalDunceLift p` into `dunceComplex p` and surjects onto the
entire simplex set of `dunceComplex p`. -/
theorem projectHelicalToDunce_image_eq {p : ℕ} (hp : 1 ≤ p) :
    (helicalDunceLift p).simplices.image (fun η => η.image projectHelicalToDunce) =
      (dunceComplex p).simplices := by
  ext σ
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨η, hη, rfl⟩
    rw [helicalDunceLift, mem_ofFacets_iff] at hη
    rcases hη with ⟨hne, γ, hγ, hsub⟩
    rw [dunceComplex, mem_ofFacets_iff]
    refine ⟨hne.image projectHelicalToDunce, ?_⟩
    rcases Finset.mem_union.mp hγ with hcyl | hdisk
    · obtain ⟨t, _, htr⟩ := Finset.mem_biUnion.mp hcyl
      obtain ⟨r, _, hγr⟩ := Finset.mem_biUnion.mp htr
      obtain ⟨k, _, hk_sub⟩ := exists_positive_winding_witness hp
        (baseNext_ne_self r).symm ⟨0, by dsimp [duncePerimeter]; omega⟩
      refine ⟨dunceOuterTri k,
        Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, by simp⟩,
        (Finset.image_subset_image hsub).trans ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hγr
      rcases hγr with rfl | rfl <;>
      · intro x hx
        simp only [cylLowerTri, cylUpperTri, Finset.image_insert, Finset.image_singleton,
          projectHelicalToDunce, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact hk_sub (by simp)
    · obtain ⟨i, _, hγi⟩ := Finset.mem_biUnion.mp hdisk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hγi
      rcases hγi with rfl | rfl | rfl
      · exact ⟨dunceConeTri i, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp⟩,
          image_helicalConeTri i ▸ Finset.image_subset_image hsub⟩
      · exact ⟨dunceInnerTri i, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp⟩,
          image_helicalInnerTri i ▸ Finset.image_subset_image hsub⟩
      · exact ⟨dunceOuterTri i, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp⟩,
          image_helicalOuterTri i ▸ Finset.image_subset_image hsub⟩
  · intro hσ
    rw [dunceComplex, mem_ofFacets_iff] at hσ
    rcases hσ with ⟨hne, δ, hδ, hsub⟩
    obtain ⟨i, _, hδi⟩ := Finset.mem_biUnion.mp hδ
    have lift_of : ∀ (γ : Finset (HelicalVertex p)),
        γ ∈ helicalTriangles p →
        γ.image projectHelicalToDunce = δ →
        ∃ a ∈ (helicalDunceLift p).simplices, a.image projectHelicalToDunce = σ := by
      intro γ hγT hγ_img
      let η : Finset (HelicalVertex p) := γ.filter (fun v => projectHelicalToDunce v ∈ σ)
      have hη_img : η.image projectHelicalToDunce = σ := by
        ext x
        simp only [η, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨v, ⟨_, hvσ⟩, rfl⟩; exact hvσ
        · intro hx
          have hxδ : x ∈ γ.image projectHelicalToDunce := by rw [hγ_img]; exact hsub hx
          obtain ⟨v, hvγ, rfl⟩ := Finset.mem_image.mp hxδ
          exact ⟨v, ⟨hvγ, hx⟩, rfl⟩
      have hη_ne : η.Nonempty := by
        rcases hne with ⟨x, hx⟩
        rw [← hη_img] at hx
        obtain ⟨v, hv, _⟩ := Finset.mem_image.mp hx
        exact ⟨v, hv⟩
      exact ⟨η, mem_ofFacets_iff.mpr ⟨hη_ne, γ, hγT, Finset.filter_subset _ _⟩, hη_img⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hδi
    rcases hδi with rfl | rfl | rfl
    · exact lift_of (helicalConeTri i)
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp⟩))
        (image_helicalConeTri i)
    · exact lift_of (helicalInnerTri i)
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp⟩))
        (image_helicalInnerTri i)
    · exact lift_of (helicalOuterTri i)
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp⟩))
        (image_helicalOuterTri i)

/-! #### Constructive 4-Stage Ear Expansion of `helicalDunceLift p` (`p ≥ 1`) -/

def helicalSpineVert (p m : ℕ) (hm : m ≤ 3 * p) : HelicalVertex p :=
  .cyl ⟨m % 3, Nat.mod_lt _ (by decide)⟩ ⟨m, by omega⟩

def helicalSpineEdge (p m : ℕ) (hm : m < 3 * p) : Finset (HelicalVertex p) :=
  {helicalSpineVert p m (le_of_lt hm), helicalSpineVert p (m + 1) hm}

def spineStageFacets (p : ℕ) : ℕ → Finset (Finset (HelicalVertex p))
  | 0 => {{HelicalVertex.cyl 0 ⟨0, by omega⟩}}
  | m + 1 =>
    if hm : m < 3 * p then
      insert (helicalSpineEdge p m hm) (spineStageFacets p m)
    else
      spineStageFacets p m

private lemma spineStage_cyl_only {p : ℕ} (k : ℕ) :
    ∀ {γ : Finset (HelicalVertex p)}, γ ∈ spineStageFacets p k →
      ∀ v ∈ γ, ∃ (r : Fin 3) (t : Fin (3 * p + 1)),
        v = .cyl r t ∧ t.1 ≤ k ∧ r.1 = t.1 % 3 := by
  induction k with
  | zero =>
    intro γ hγ v hv
    simp only [spineStageFacets, Finset.mem_singleton] at hγ
    subst hγ
    rw [Finset.mem_singleton] at hv
    exact ⟨0, ⟨0, by omega⟩, hv, le_refl 0, rfl⟩
  | succ m ih =>
    intro γ hγ v hv
    simp only [spineStageFacets] at hγ
    by_cases hm : m < 3 * p
    · simp only [hm, ↓reduceDIte] at hγ
      rcases Finset.mem_insert.mp hγ with rfl | hprev
      · simp only [helicalSpineEdge, helicalSpineVert, Finset.mem_insert,
          Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact ⟨⟨m % 3, _⟩, ⟨m, by omega⟩, rfl, Nat.le_succ m, rfl⟩
        · exact ⟨⟨(m + 1) % 3, _⟩, ⟨m + 1, by omega⟩, rfl, le_refl _, rfl⟩
      · obtain ⟨r, t, h1, h2, h3⟩ := ih hprev v hv
        exact ⟨r, t, h1, le_trans h2 (Nat.le_succ m), h3⟩
    · simp only [hm, ↓reduceDIte] at hγ
      obtain ⟨r, t, h1, h2, h3⟩ := ih hγ v hv
      exact ⟨r, t, h1, le_trans h2 (Nat.le_succ m), h3⟩

private lemma spineVert_mem_spineStage {p : ℕ} (k : ℕ) (hk : k ≤ 3 * p) :
    ({helicalSpineVert p k hk} : Finset (HelicalVertex p)) ∈
      (ofFacets (spineStageFacets p k)).simplices := by
  cases k with
  | zero =>
    rw [mem_ofFacets_iff]
    exact ⟨Finset.singleton_nonempty _, {HelicalVertex.cyl 0 ⟨0, by omega⟩},
      by simp [spineStageFacets], Finset.Subset.refl _⟩
  | succ m =>
    have hm : m < 3 * p := by omega
    rw [mem_ofFacets_iff]
    refine ⟨Finset.singleton_nonempty _, helicalSpineEdge p m hm, ?_, ?_⟩
    · simp [spineStageFacets, hm]
    · exact Finset.singleton_subset_iff.mpr (by simp [helicalSpineEdge])

private lemma isCollapsible_spineStage (p : ℕ) (k : ℕ) :
    (ofFacets (spineStageFacets p k)).IsCollapsible := by
  induction k with
  | zero => exact isCollapsible_ofFacets_singleton (HelicalVertex.cyl 0 ⟨0, by omega⟩)
  | succ m ih =>
    simp only [spineStageFacets]
    by_cases hm : m < 3 * p
    · simp only [hm, ↓reduceDIte]
      apply isCollapsible_ofFacets_insert_leafEdge ih
        (spineVert_mem_spineStage m (le_of_lt hm))
      intro γ hγ hmem
      obtain ⟨_, t, heq, hle, _⟩ := spineStage_cyl_only m hγ _ hmem
      dsimp [helicalSpineVert] at heq
      injection heq with _ ht
      have ht_val : m + 1 = t.1 := congrArg Fin.val ht
      omega
    · simp only [hm, ↓reduceDIte]; exact ih

def treeStageFacets (p : ℕ) : Finset (Finset (HelicalVertex p)) :=
  let z : Fin (3 * p + 1) := ⟨0, by omega⟩
  let r0 : Fin (duncePerimeter p) := ⟨0, by dsimp [duncePerimeter]; omega⟩
  insert ({HelicalVertex.rim r0, .center} : Finset (HelicalVertex p))
    (insert ({HelicalVertex.cyl 0 z, .rim r0} : Finset (HelicalVertex p))
      (insert ({HelicalVertex.cyl 2 z, .cyl 1 z} : Finset (HelicalVertex p))
        (insert ({HelicalVertex.cyl 0 z, .cyl 2 z} : Finset (HelicalVertex p))
          (spineStageFacets p (3 * p)))))

private lemma isCollapsible_treeStage (p : ℕ) :
    (ofFacets (treeStageFacets p)).IsCollapsible := by
  let z : Fin (3 * p + 1) := ⟨0, by omega⟩
  let r0 : Fin (duncePerimeter p) := ⟨0, by dsimp [duncePerimeter]; omega⟩
  have h0_in_spine : ∀ k : ℕ, ({HelicalVertex.cyl 0 z} : Finset _) ∈ spineStageFacets p k := by
    intro k; induction k with
    | zero => simp [spineStageFacets, z]
    | succ m ih =>
      simp only [spineStageFacets]; split_ifs
      · exact Finset.mem_insert_of_mem ih
      · exact ih
  let S0 := spineStageFacets p (3 * p)
  have h0_mem : ({HelicalVertex.cyl 0 z} : Finset _) ∈ (ofFacets S0).simplices :=
    mem_ofFacets_iff.mpr ⟨Finset.singleton_nonempty _, _, h0_in_spine (3 * p), Finset.Subset.refl _⟩
  have hc1 : (ofFacets (insert ({HelicalVertex.cyl 0 z, .cyl 2 z} : Finset _) S0)).IsCollapsible := by
    apply isCollapsible_ofFacets_insert_leafEdge (isCollapsible_spineStage p (3 * p)) h0_mem
    intro γ hγ hmem
    obtain ⟨r, t, heq, _, hmod⟩ := spineStage_cyl_only (3 * p) hγ _ hmem
    injection heq with hr ht
    have hr' : r.1 = 2 := by rw [← hr]; rfl
    have ht' : t.1 = 0 := by rw [← ht]
    omega
  let S1 := insert ({HelicalVertex.cyl 0 z, .cyl 2 z} : Finset _) S0
  have h2_mem : ({HelicalVertex.cyl 2 z} : Finset _) ∈ (ofFacets S1).simplices :=
    mem_ofFacets_iff.mpr ⟨Finset.singleton_nonempty _, _, Finset.mem_insert_self _ _, by simp⟩
  have hc2 : (ofFacets (insert ({HelicalVertex.cyl 2 z, .cyl 1 z} : Finset _) S1)).IsCollapsible := by
    apply isCollapsible_ofFacets_insert_leafEdge hc1 h2_mem
    intro γ hγ hmem
    rcases Finset.mem_insert.mp hγ with rfl | hγ0
    · simp only [Finset.mem_insert, Finset.mem_singleton, HelicalVertex.cyl.injEq,
        and_true] at hmem
      rcases hmem with h | h <;> exact absurd (congrArg Fin.val h) (by decide)
    · obtain ⟨r, t, heq, _, hmod⟩ := spineStage_cyl_only (3 * p) hγ0 _ hmem
      injection heq with hr ht
      have hr' : r.1 = 1 := by rw [← hr]; rfl
      have ht' : t.1 = 0 := by rw [← ht]
      omega
  let S2 := insert ({HelicalVertex.cyl 2 z, .cyl 1 z} : Finset _) S1
  have h0_mem2 : ({HelicalVertex.cyl 0 z} : Finset _) ∈ (ofFacets S2).simplices :=
    mem_ofFacets_iff.mpr ⟨Finset.singleton_nonempty _, _,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by simp⟩
  have hc3 : (ofFacets (insert ({HelicalVertex.cyl 0 z, .rim r0} : Finset _) S2)).IsCollapsible := by
    apply isCollapsible_ofFacets_insert_leafEdge hc2 h0_mem2
    intro γ hγ hmem
    rcases Finset.mem_insert.mp hγ with rfl | hγ1; · simp at hmem
    rcases Finset.mem_insert.mp hγ1 with rfl | hγ0; · simp at hmem
    obtain ⟨_, _, heq, _, _⟩ := spineStage_cyl_only (3 * p) hγ0 _ hmem; cases heq
  let S3 := insert ({HelicalVertex.cyl 0 z, .rim r0} : Finset _) S2
  have hr0_mem : ({HelicalVertex.rim r0} : Finset _) ∈ (ofFacets S3).simplices :=
    mem_ofFacets_iff.mpr ⟨Finset.singleton_nonempty _, _, Finset.mem_insert_self _ _, by simp⟩
  apply isCollapsible_ofFacets_insert_leafEdge hc3 hr0_mem
  intro γ hγ hmem
  rcases Finset.mem_insert.mp hγ with rfl | hγ2; · simp at hmem
  rcases Finset.mem_insert.mp hγ2 with rfl | hγ1; · simp at hmem
  rcases Finset.mem_insert.mp hγ1 with rfl | hγ0; · simp at hmem
  obtain ⟨_, _, heq, _, _⟩ := spineStage_cyl_only (3 * p) hγ0 _ hmem; cases heq

private lemma helicalSpineEdge_mem_spineStage {p m : ℕ} (hm : m < 3 * p) :
    helicalSpineEdge p m hm ∈ spineStageFacets p (3 * p) := by
  suffices ∀ k : ℕ, m < k → k ≤ 3 * p → helicalSpineEdge p m hm ∈ spineStageFacets p k from
    this (3 * p) hm (le_refl _)
  intro k hmk hkle
  induction k with
  | zero => omega
  | succ k' ih =>
    have hk'_lt : k' < 3 * p := by omega
    simp only [spineStageFacets, hk'_lt, ↓reduceDIte]
    by_cases hEq : m = k'
    · subst hEq; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (ih (by omega) (by omega))

private lemma stationPair_mem_treeStage {p : ℕ} (hp : 1 ≤ p)
    {i : Fin (duncePerimeter p)} (hi : 1 ≤ i.1) :
    ({helicalStation p i, helicalStation p (dunceNext i)} : Finset (HelicalVertex p)) ∈
      (ofFacets (treeStageFacets p)).simplices := by
  let z : Fin (3 * p + 1) := ⟨0, by omega⟩
  have hsub_spine : spineStageFacets p (3 * p) ⊆ treeStageFacets p := fun _ h =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
  have hi_bound : i.1 < 3 * (2 * p + 1) := i.2
  by_cases h1 : i.1 = 1
  · have hsi : helicalStation p i = .cyl 1 z := by
      unfold helicalStation dunceBoundaryPos dunceBoundaryRaw helicalHeight
      have hc1 : i.1 ≤ 3 * (p + 1) := by omega
      have hc2 : i.1 ≤ 3 := by omega
      simp only [hc1, hc2, ↓reduceIte]; congr 1; ext; simp [h1]
    have hsj : helicalStation p (dunceNext i) = .cyl 2 z := by
      unfold helicalStation dunceBoundaryPos dunceBoundaryRaw helicalHeight
      have hnv : (dunceNext i).1 = 2 := by
        dsimp [dunceNext, duncePerimeter]; rw [h1]; exact Nat.mod_eq_of_lt (by omega)
      have hc1 : (dunceNext i).1 ≤ 3 * (p + 1) := by omega
      have hc2 : (dunceNext i).1 ≤ 3 := by omega
      simp only [hc1, hc2, ↓reduceIte]; congr 1; ext; simp [hnv]
    rw [hsi, hsj, Finset.pair_comm, mem_ofFacets_iff]
    exact ⟨Finset.insert_nonempty _ _, {HelicalVertex.cyl 2 z, .cyl 1 z},
      by simp [treeStageFacets, z], Finset.Subset.refl _⟩
  · by_cases h2 : i.1 = 2
    · have hsi : helicalStation p i = .cyl 2 z := by
        unfold helicalStation dunceBoundaryPos dunceBoundaryRaw helicalHeight
        have hc1 : i.1 ≤ 3 * (p + 1) := by omega
        have hc2 : i.1 ≤ 3 := by omega
        simp only [hc1, hc2, ↓reduceIte]; congr 1; ext; simp [h2]
      have hsj : helicalStation p (dunceNext i) = .cyl 0 z := by
        unfold helicalStation dunceBoundaryPos dunceBoundaryRaw helicalHeight
        have hnv : (dunceNext i).1 = 3 := by
          dsimp [dunceNext, duncePerimeter]; rw [h2]; exact Nat.mod_eq_of_lt (by omega)
        have hc1 : (dunceNext i).1 ≤ 3 * (p + 1) := by omega
        have hc2 : (dunceNext i).1 ≤ 3 := by omega
        simp only [hc1, hc2, ↓reduceIte]; congr 1; ext; simp [hnv]
      rw [hsi, hsj, Finset.pair_comm, mem_ofFacets_iff]
      exact ⟨Finset.insert_nonempty _ _, {HelicalVertex.cyl 0 z, .cyl 2 z},
        by simp [treeStageFacets, z], Finset.Subset.refl _⟩
    · by_cases hup : i.1 < 3 * (p + 1)
      · let m := i.1 - 3
        have hm : m < 3 * p := by omega
        have hsi : helicalStation p i = helicalSpineVert p m (le_of_lt hm) := by
          unfold helicalStation helicalSpineVert dunceBoundaryPos dunceBoundaryRaw helicalHeight
          by_cases h3 : i.1 = 3
          · have hc1 : i.1 ≤ 3 * (p + 1) := by omega
            have hc2 : i.1 ≤ 3 := by omega
            simp only [hc1, hc2, ↓reduceIte]; congr 1 <;> ext <;> simp [h3, m]
          · have hc1 : i.1 ≤ 3 * (p + 1) := by omega
            have hc2 : ¬ (i.1 ≤ 3) := by omega
            simp only [hc1, hc2, ↓reduceIte]
            congr 1; ext; dsimp [m]; omega
        have hsj : helicalStation p (dunceNext i) = helicalSpineVert p (m + 1) hm := by
          unfold helicalStation helicalSpineVert dunceBoundaryPos dunceBoundaryRaw helicalHeight
          have hnv : (dunceNext i).1 = i.1 + 1 := by
            dsimp [dunceNext, duncePerimeter]; exact Nat.mod_eq_of_lt (by omega)
          have hc1 : (dunceNext i).1 ≤ 3 * (p + 1) := by omega
          have hc2 : ¬ ((dunceNext i).1 ≤ 3) := by omega
          simp only [hc1, hc2, ↓reduceIte]
          congr 1 <;> ext <;> dsimp [m] <;> omega
        rw [hsi, hsj, mem_ofFacets_iff]
        exact ⟨Finset.insert_nonempty _ _, helicalSpineEdge p m hm,
          hsub_spine (helicalSpineEdge_mem_spineStage hm), Finset.Subset.refl _⟩
      · let m := 3 * (2 * p + 1) - 1 - i.1
        have hm : m < 3 * p := by omega
        have hsi : helicalStation p i = helicalSpineVert p (m + 1) hm := by
          unfold helicalStation helicalSpineVert dunceBoundaryPos dunceBoundaryRaw helicalHeight
          by_cases htop : i.1 = 3 * (p + 1)
          · have hc1 : i.1 ≤ 3 * (p + 1) := by omega
            have hc2 : ¬ (i.1 ≤ 3) := by omega
            simp only [hc1, hc2, ↓reduceIte]
            congr 1 <;> ext <;> dsimp [m] <;> omega
          · have hc1 : ¬ (i.1 ≤ 3 * (p + 1)) := by omega
            have hc2 : ¬ (i.1 ≤ 3) := by omega
            simp only [hc1, hc2, ↓reduceIte]
            congr 1 <;> ext <;> dsimp [m] <;> omega
        have hsj : helicalStation p (dunceNext i) = helicalSpineVert p m (le_of_lt hm) := by
          unfold helicalStation helicalSpineVert dunceBoundaryPos dunceBoundaryRaw helicalHeight
          by_cases hlast : i.1 + 1 = 3 * (2 * p + 1)
          · have hnv : (dunceNext i).1 = 0 := by
              dsimp [dunceNext, duncePerimeter]; rw [hlast, Nat.mod_self]
            have hm0 : m = 0 := by dsimp [m]; omega
            have hc1 : (dunceNext i).1 ≤ 3 * (p + 1) := by omega
            have hc2 : (dunceNext i).1 ≤ 3 := by omega
            simp only [hc1, hc2, ↓reduceIte]
            congr 1 <;> ext <;> simp [hnv, hm0]
          · have hnv : (dunceNext i).1 = i.1 + 1 := by
              dsimp [dunceNext, duncePerimeter]; exact Nat.mod_eq_of_lt (by omega)
            have hc1 : ¬ ((dunceNext i).1 ≤ 3 * (p + 1)) := by omega
            have hc2 : ¬ ((dunceNext i).1 ≤ 3) := by omega
            simp only [hc1, hc2, ↓reduceIte]
            congr 1 <;> ext <;> dsimp [m] <;> omega
        rw [hsi, hsj, Finset.pair_comm, mem_ofFacets_iff]
        exact ⟨Finset.insert_nonempty _ _, helicalSpineEdge p m hm,
          hsub_spine (helicalSpineEdge_mem_spineStage hm), Finset.Subset.refl _⟩

def diskStageFacets (p : ℕ) : ℕ → Finset (Finset (HelicalVertex p))
  | 0 => treeStageFacets p
  | d + 1 =>
    if hd : d + 1 < duncePerimeter p then
      let i : Fin (duncePerimeter p) := ⟨duncePerimeter p - 1 - d, by omega⟩
      insert (helicalInnerTri i)
        (insert (helicalOuterTri i)
          (insert (helicalConeTri i)
            (insert ({HelicalVertex.center, .rim i} : Finset (HelicalVertex p))
              (diskStageFacets p d))))
    else
      diskStageFacets p d

private lemma mem_insert4 {α : Type*} [DecidableEq α] {x a1 a2 a3 a4 : α} {s : Finset α}
    (hx : x ∈ s) : x ∈ insert a1 (insert a2 (insert a3 (insert a4 s))) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))

private lemma mem_insert8 {α : Type*} [DecidableEq α]
    {x a1 a2 a3 a4 a5 a6 a7 a8 : α} {s : Finset α} (hx : x ∈ s) :
    x ∈ insert a1 (insert a2 (insert a3 (insert a4
      (insert a5 (insert a6 (insert a7 (insert a8 s))))))) :=
  mem_insert4 (mem_insert4 hx)

private lemma diskStage_tree_subset (p : ℕ) (d : ℕ) :
    treeStageFacets p ⊆ diskStageFacets p d := by
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ d' ih =>
    simp only [diskStageFacets]; split_ifs
    · exact fun _ h => mem_insert4 (ih h)
    · exact ih

private lemma diskStage_rim_bounds {p : ℕ} (d : ℕ) :
    ∀ {γ : Finset (HelicalVertex p)}, γ ∈ diskStageFacets p d →
      ∀ q : Fin (duncePerimeter p), .rim q ∈ γ →
        q.1 = 0 ∨ duncePerimeter p - d ≤ q.1 := by
  induction d with
  | zero =>
    intro γ hγ q hq
    simp only [diskStageFacets, treeStageFacets] at hγ
    rcases Finset.mem_insert.mp hγ with rfl | h1
    · simp only [Finset.mem_insert, Finset.mem_singleton, HelicalVertex.rim.injEq,
        reduceCtorEq, or_false] at hq
      left; rw [hq]
    rcases Finset.mem_insert.mp h1 with rfl | h2
    · simp only [Finset.mem_insert, Finset.mem_singleton, HelicalVertex.rim.injEq,
        reduceCtorEq, false_or] at hq
      left; rw [hq]
    rcases Finset.mem_insert.mp h2 with rfl | h3; · simp at hq
    rcases Finset.mem_insert.mp h3 with rfl | hsp; · simp at hq
    obtain ⟨_, _, heq, _, _⟩ := spineStage_cyl_only (3 * p) hsp _ hq; cases heq
  | succ d' ih =>
    intro γ hγ q hq
    simp only [diskStageFacets] at hγ
    by_cases hd : d' + 1 < duncePerimeter p
    · simp only [hd, ↓reduceDIte] at hγ
      have h_next :
          (dunceNext (⟨duncePerimeter p - 1 - d', by omega⟩ : Fin (duncePerimeter p))).1 = 0 ∨
          (dunceNext (⟨duncePerimeter p - 1 - d', by omega⟩ : Fin (duncePerimeter p))).1 =
            duncePerimeter p - d' := by
        dsimp [dunceNext]
        by_cases hd0 : d' = 0
        · left; subst hd0
          rw [Nat.sub_zero, Nat.sub_add_cancel (by dsimp [duncePerimeter]; omega), Nat.mod_self]
        · right
          rw [show duncePerimeter p - 1 - d' + 1 = duncePerimeter p - d' by omega,
              Nat.mod_eq_of_lt (by omega)]
      rcases Finset.mem_insert.mp hγ with rfl | h1
      · simp only [helicalInnerTri, Finset.mem_insert, Finset.mem_singleton,
          helicalStation, reduceCtorEq, HelicalVertex.rim.injEq, false_or] at hq
        rcases hq with rfl | rfl
        · right; dsimp; omega
        · rcases h_next with h0 | hgt
          · left; exact h0
          · right; omega
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · simp only [helicalOuterTri, Finset.mem_insert, Finset.mem_singleton,
          helicalStation, reduceCtorEq, HelicalVertex.rim.injEq, false_or] at hq
        rw [hq]
        rcases h_next with h0 | hgt
        · left; exact h0
        · right; omega
      rcases Finset.mem_insert.mp h2 with rfl | h3
      · simp only [helicalConeTri, Finset.mem_insert, Finset.mem_singleton,
          reduceCtorEq, HelicalVertex.rim.injEq, false_or] at hq
        rcases hq with rfl | rfl
        · right; dsimp; omega
        · rcases h_next with h0 | hgt
          · left; exact h0
          · right; omega
      rcases Finset.mem_insert.mp h3 with rfl | hprev
      · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
          HelicalVertex.rim.injEq, false_or] at hq
        right; rw [hq]; dsimp; omega
      · rcases ih hprev q hq with h0 | hgt
        · left; exact h0
        · right; omega
    · simp only [hd, ↓reduceDIte] at hγ
      rcases ih hγ q hq with h0 | hgt
      · left; exact h0
      · right; omega

private lemma diskStage_next_cyl_unique {p : ℕ} {d : ℕ} (hd : d + 1 < duncePerimeter p)
    {γ : Finset (HelicalVertex p)} (hγ : γ ∈ diskStageFacets p d)
    (hrim : HelicalVertex.rim (dunceNext ⟨duncePerimeter p - 1 - d, by omega⟩) ∈ γ)
    (r : Fin 3) (t : Fin (3 * p + 1)) (hcyl : HelicalVertex.cyl r t ∈ γ) :
    HelicalVertex.cyl r t = helicalStation p (dunceNext ⟨duncePerimeter p - 1 - d, by omega⟩) := by
  cases d with
  | zero =>
    have hj0 : dunceNext (⟨duncePerimeter p - 1 - 0, by omega⟩ : Fin (duncePerimeter p)) =
        ⟨0, by dsimp [duncePerimeter]; omega⟩ := by
      ext; dsimp [dunceNext]
      rw [Nat.sub_add_cancel (by dsimp [duncePerimeter]; omega), Nat.mod_self]
    rw [hj0] at hrim ⊢
    simp only [diskStageFacets, treeStageFacets] at hγ
    rcases Finset.mem_insert.mp hγ with rfl | h1; · simp at hcyl
    rcases Finset.mem_insert.mp h1 with rfl | h2
    · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false] at hcyl
      rw [hcyl]; unfold helicalStation dunceBoundaryPos dunceBoundaryRaw helicalHeight; simp
    rcases Finset.mem_insert.mp h2 with rfl | h3; · simp at hrim
    rcases Finset.mem_insert.mp h3 with rfl | hsp; · simp at hrim
    obtain ⟨_, _, heq, _, _⟩ := spineStage_cyl_only (3 * p) hsp _ hrim; cases heq
  | succ d' =>
    have hd' : d' + 1 < duncePerimeter p := by omega
    let j : Fin (duncePerimeter p) := ⟨duncePerimeter p - 1 - d', by omega⟩
    have hj_eq : dunceNext (⟨duncePerimeter p - 1 - (d' + 1), by omega⟩ :
        Fin (duncePerimeter p)) = j := by
      ext; dsimp [dunceNext, j]
      rw [show duncePerimeter p - 1 - (d' + 1) + 1 = duncePerimeter p - 1 - d' by omega,
          Nat.mod_eq_of_lt (by omega)]
    rw [hj_eq] at hrim ⊢
    simp only [diskStageFacets, hd', ↓reduceDIte] at hγ
    rcases Finset.mem_insert.mp hγ with rfl | h1
    · simp only [helicalInnerTri, Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, or_false] at hcyl
      exact hcyl
    rcases Finset.mem_insert.mp h1 with rfl | h2
    · simp only [helicalOuterTri, Finset.mem_insert, Finset.mem_singleton,
        helicalStation, reduceCtorEq, HelicalVertex.rim.injEq, false_or] at hrim
      exact (dunceNext_ne_self j hrim.symm).elim
    rcases Finset.mem_insert.mp h2 with rfl | h3; · simp [helicalConeTri] at hcyl
    rcases Finset.mem_insert.mp h3 with rfl | hprev; · simp at hcyl
    rcases diskStage_rim_bounds d' hprev j hrim with hj0 | hj_ge
    · dsimp [j] at hj0; omega
    · dsimp [j] at hj_ge; omega

private lemma diskStage_next_spoke_mem {p : ℕ} (d : ℕ) (hd : d + 1 < duncePerimeter p) :
    ({HelicalVertex.center,
      .rim (dunceNext ⟨duncePerimeter p - 1 - d, by omega⟩)} : Finset (HelicalVertex p)) ∈
      (ofFacets (diskStageFacets p d)).simplices ∧
    ({helicalStation p (dunceNext ⟨duncePerimeter p - 1 - d, by omega⟩),
      .rim (dunceNext ⟨duncePerimeter p - 1 - d, by omega⟩)} : Finset (HelicalVertex p)) ∈
      (ofFacets (diskStageFacets p d)).simplices := by
  cases d with
  | zero =>
    have hj0 : dunceNext (⟨duncePerimeter p - 1 - 0, by omega⟩ : Fin (duncePerimeter p)) =
        ⟨0, by dsimp [duncePerimeter]; omega⟩ := by
      ext; dsimp [dunceNext]
      rw [Nat.sub_add_cancel (by dsimp [duncePerimeter]; omega), Nat.mod_self]
    rw [hj0]
    have hs0 : helicalStation p ⟨0, by dsimp [duncePerimeter]; omega⟩ =
        .cyl 0 ⟨0, by omega⟩ := by
      unfold helicalStation dunceBoundaryPos dunceBoundaryRaw helicalHeight; simp
    rw [hs0]
    refine ⟨?_, ?_⟩
    · rw [mem_ofFacets_iff]
      exact ⟨Finset.insert_nonempty _ _,
        {HelicalVertex.rim ⟨0, by dsimp [duncePerimeter]; omega⟩, .center},
        Finset.mem_insert_self _ _, by simp [Finset.pair_comm]⟩
    · rw [mem_ofFacets_iff]
      exact ⟨Finset.insert_nonempty _ _,
        {HelicalVertex.cyl 0 ⟨0, by omega⟩, .rim ⟨0, by dsimp [duncePerimeter]; omega⟩},
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Finset.Subset.refl _⟩
  | succ d' =>
    have hd' : d' + 1 < duncePerimeter p := by omega
    let j : Fin (duncePerimeter p) := ⟨duncePerimeter p - 1 - d', by omega⟩
    have hj_eq : dunceNext (⟨duncePerimeter p - 1 - (d' + 1), by omega⟩ :
        Fin (duncePerimeter p)) = j := by
      ext; dsimp [dunceNext, j]
      rw [show duncePerimeter p - 1 - (d' + 1) + 1 = duncePerimeter p - 1 - d' by omega,
          Nat.mod_eq_of_lt (by omega)]
    rw [hj_eq]
    refine ⟨?_, ?_⟩
    · rw [mem_ofFacets_iff]
      refine ⟨Finset.insert_nonempty _ _, {HelicalVertex.center, .rim j}, ?_, Finset.Subset.refl _⟩
      simp only [diskStageFacets, hd', ↓reduceDIte]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    · rw [mem_ofFacets_iff]
      refine ⟨Finset.insert_nonempty _ _, helicalInnerTri j, ?_, ?_⟩
      · simp only [diskStageFacets, hd', ↓reduceDIte]; exact Finset.mem_insert_self _ _
      · intro x hx
        simp only [helicalInnerTri, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · left; rfl
        · right; left; rfl

private lemma isCollapsible_diskStage {p : ℕ} (hp : 1 ≤ p) (d : ℕ) :
    (ofFacets (diskStageFacets p d)).IsCollapsible := by
  induction d with
  | zero => exact isCollapsible_treeStage p
  | succ d ih =>
    simp only [diskStageFacets]
    by_cases hd : d + 1 < duncePerimeter p
    · simp only [hd, ↓reduceDIte]
      let i : Fin (duncePerimeter p) := ⟨duncePerimeter p - 1 - d, by omega⟩
      have hi_pos : 1 ≤ i.1 := by dsimp [i]; omega
      let F0 := diskStageFacets p d
      have h_rim_i_fresh : ∀ γ ∈ F0, HelicalVertex.rim i ∉ γ := by
        intro γ hγ hmem
        rcases diskStage_rim_bounds d hγ i hmem with hi0 | hi_ge
        · omega
        · dsimp [i] at hi_ge; omega
      obtain ⟨h_ctr_j, h_st_j⟩ := diskStage_next_spoke_mem d hd
      change ({HelicalVertex.center, .rim (dunceNext i)} : Finset _) ∈ (ofFacets F0).simplices at h_ctr_j
      change ({helicalStation p (dunceNext i), .rim (dunceNext i)} : Finset _) ∈
        (ofFacets F0).simplices at h_st_j
      have h_ctr_mem : ({HelicalVertex.center} : Finset (HelicalVertex p)) ∈
          (ofFacets F0).simplices :=
        (ofFacets F0).down_closed h_ctr_j (Finset.singleton_nonempty _) (by simp)
      have hc1 : (ofFacets (insert ({HelicalVertex.center, .rim i} : Finset _) F0)).IsCollapsible :=
        isCollapsible_ofFacets_insert_leafEdge ih h_ctr_mem h_rim_i_fresh
      let F1 := insert ({HelicalVertex.center, .rim i} : Finset _) F0
      have hsub01 : (ofFacets F0).simplices ⊆ (ofFacets F1).simplices := fun η hη => by
        rw [mem_ofFacets_iff] at hη ⊢
        rcases hη with ⟨hne, γ, hγ, hsub⟩
        exact ⟨hne, γ, Finset.mem_insert_of_mem hγ, hsub⟩
      have h_ri_ne_rj : HelicalVertex.rim i ≠ .rim (dunceNext i) :=
        fun h => dunceNext_ne_self i (HelicalVertex.rim.inj h).symm
      have hc2 : (ofFacets (insert (helicalConeTri i) F1)).IsCollapsible := by
        have htri_eq : helicalConeTri i = {.rim i, .center, .rim (dunceNext i)} := by
          ext x; simp [helicalConeTri]; tauto
        rw [htri_eq]
        apply isCollapsible_ofFacets_insert_triangleEar hc1
          (by simp) h_ri_ne_rj (by simp)
        · rw [mem_ofFacets_iff]
          exact ⟨Finset.insert_nonempty _ _, {HelicalVertex.center, .rim i},
            Finset.mem_insert_self _ _, by simp [Finset.pair_comm]⟩
        · exact hsub01 h_ctr_j
        · intro γ hγ hsub
          rcases Finset.mem_insert.mp hγ with rfl | hγ0
          · have hmem : HelicalVertex.rim (dunceNext i) ∈ ({HelicalVertex.center, .rim i} : Finset _) :=
              hsub (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or] at hmem
            exact h_ri_ne_rj hmem.symm
          · exact h_rim_i_fresh γ hγ0 (hsub (by simp))
      let F2 := insert (helicalConeTri i) F1
      have hsub02 : (ofFacets F0).simplices ⊆ (ofFacets F2).simplices := fun η hη => by
        have h1 := hsub01 hη
        rw [mem_ofFacets_iff] at h1 ⊢
        rcases h1 with ⟨hne, γ, hγ, hsub⟩
        exact ⟨hne, γ, Finset.mem_insert_of_mem hγ, hsub⟩
      have h_st_pair : ({helicalStation p i, helicalStation p (dunceNext i)} : Finset _) ∈
          (ofFacets F0).simplices := by
        have htr := stationPair_mem_treeStage hp hi_pos
        rw [mem_ofFacets_iff] at htr ⊢
        rcases htr with ⟨hne, γ, hγ, hsub⟩
        exact ⟨hne, γ, diskStage_tree_subset p d hγ, hsub⟩
      have hc3 : (ofFacets (insert (helicalOuterTri i) F2)).IsCollapsible := by
        apply isCollapsible_ofFacets_insert_triangleEar hc2
          (helicalStation_ne_next hp i)
          (by simp [helicalStation])
          (by simp [helicalStation])
          (hsub02 h_st_pair)
          (hsub02 h_st_j)
        intro γ hγ hsub
        have hst_in : helicalStation p i ∈ γ := hsub (by simp)
        have hrim_in : HelicalVertex.rim (dunceNext i) ∈ γ := hsub (by simp)
        rcases Finset.mem_insert.mp hγ with rfl | hγ1
        · simp [helicalConeTri, helicalStation] at hst_in
        · rcases Finset.mem_insert.mp hγ1 with rfl | hγ0
          · simp [helicalStation] at hst_in
          · exact helicalStation_ne_next hp i
              (diskStage_next_cyl_unique hd hγ0 hrim_in _ _ hst_in)
      let F3 := insert (helicalOuterTri i) F2
      have htri_eq : helicalInnerTri i = {helicalStation p i, .rim (dunceNext i), .rim i} := by
        ext x; simp [helicalInnerTri]; tauto
      rw [htri_eq]
      apply isCollapsible_ofFacets_insert_triangleEar hc3
        (by simp [helicalStation])
        (by simp [helicalStation])
        h_ri_ne_rj.symm
      · rw [mem_ofFacets_iff]
        refine ⟨Finset.insert_nonempty _ _, helicalOuterTri i, Finset.mem_insert_self _ _, ?_⟩
        intro x hx
        simp only [helicalOuterTri, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · left; rfl
        · right; right; rfl
      · rw [mem_ofFacets_iff]
        refine ⟨Finset.insert_nonempty _ _, helicalConeTri i,
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
        intro x hx
        simp only [helicalConeTri, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · right; right; rfl
        · right; left; rfl
      · intro γ hγ hsub
        have hst_in : helicalStation p i ∈ γ := hsub (by simp)
        have hri_in : HelicalVertex.rim i ∈ γ := hsub (by simp)
        rcases Finset.mem_insert.mp hγ with rfl | hγ2
        · simp only [helicalOuterTri, Finset.mem_insert, Finset.mem_singleton,
            helicalStation, reduceCtorEq, false_or] at hri_in
          exact h_ri_ne_rj hri_in
        rcases Finset.mem_insert.mp hγ2 with rfl | hγ1
        · simp [helicalConeTri, helicalStation] at hst_in
        rcases Finset.mem_insert.mp hγ1 with rfl | hγ0
        · simp [helicalStation] at hst_in
        · exact h_rim_i_fresh γ hγ0 hri_in
    · simp only [hd, ↓reduceDIte]; exact ih

def closedDiskFacets (p : ℕ) : Finset (Finset (HelicalVertex p)) :=
  let i0 : Fin (duncePerimeter p) := ⟨0, by dsimp [duncePerimeter]; omega⟩
  insert (helicalOuterTri i0)
    (insert (helicalInnerTri i0)
      (insert (helicalConeTri i0)
        (diskStageFacets p (duncePerimeter p - 1))))

private lemma diskStage_rim0_rim1_disjoint {p : ℕ} (hp : 1 ≤ p) (d : ℕ) :
    ∀ {γ : Finset (HelicalVertex p)}, γ ∈ diskStageFacets p d →
      ¬ (({HelicalVertex.rim ⟨0, by dsimp [duncePerimeter]; omega⟩,
           .rim ⟨1, by dsimp [duncePerimeter]; omega⟩} : Finset _) ⊆ γ) := by
  have hN : 9 ≤ duncePerimeter p := nine_le_duncePerimeter hp
  induction d with
  | zero =>
    intro γ hγ hsub
    have hr1 : HelicalVertex.rim (⟨1, by omega⟩ : Fin (duncePerimeter p)) ∈ γ := hsub (by simp)
    rcases diskStage_rim_bounds 0 hγ (⟨1, by omega⟩ : Fin (duncePerimeter p)) hr1 with h0 | hge
    · change 1 = 0 at h0; omega
    · change duncePerimeter p - 0 ≤ 1 at hge; omega
  | succ d ih =>
    intro γ hγ hsub
    simp only [diskStageFacets] at hγ
    by_cases hd : d + 1 < duncePerimeter p
    · simp only [hd, ↓reduceDIte] at hγ
      have hr0 : HelicalVertex.rim ⟨0, by omega⟩ ∈ γ := hsub (by simp)
      have hr1 : HelicalVertex.rim ⟨1, by omega⟩ ∈ γ := hsub (by simp)
      have h_no_both : ∀ (h0 : duncePerimeter p - 1 - d = 0 ∨
            (duncePerimeter p - 1 - d + 1) % duncePerimeter p = 0)
          (h1 : duncePerimeter p - 1 - d = 1 ∨
            (duncePerimeter p - 1 - d + 1) % duncePerimeter p = 1), False := by
        intro h0 h1
        have hd0 : d = 0 := by
          rcases h0 with h | h
          · omega
          · by_contra hne0
            rw [show duncePerimeter p - 1 - d + 1 = duncePerimeter p - d by omega,
                Nat.mod_eq_of_lt (by omega)] at h
            omega
        subst hd0
        rcases h1 with h | h
        · omega
        · have hmod0 : (duncePerimeter p - 1 - 0 + 1) % duncePerimeter p = 0 := by
            rw [Nat.sub_zero, Nat.sub_add_cancel (by omega), Nat.mod_self]
          omega
      rcases Finset.mem_insert.mp hγ with rfl | h1
      · simp only [helicalInnerTri, dunceNext, Finset.mem_insert, Finset.mem_singleton,
          helicalStation, reduceCtorEq, HelicalVertex.rim.injEq, Fin.ext_iff, false_or] at hr0 hr1
        exact h_no_both (hr0.imp Eq.symm Eq.symm) (hr1.imp Eq.symm Eq.symm)
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · simp only [helicalOuterTri, dunceNext, Finset.mem_insert, Finset.mem_singleton,
          helicalStation, reduceCtorEq, HelicalVertex.rim.injEq, Fin.ext_iff, false_or] at hr0 hr1
        omega
      rcases Finset.mem_insert.mp h2 with rfl | h3
      · simp only [helicalConeTri, dunceNext, Finset.mem_insert, Finset.mem_singleton,
          reduceCtorEq, HelicalVertex.rim.injEq, Fin.ext_iff, false_or] at hr0 hr1
        exact h_no_both (hr0.imp Eq.symm Eq.symm) (hr1.imp Eq.symm Eq.symm)
      rcases Finset.mem_insert.mp h3 with rfl | hprev
      · simp only [Finset.mem_insert, Finset.mem_singleton,
          reduceCtorEq, HelicalVertex.rim.injEq, Fin.ext_iff, false_or] at hr0 hr1
        omega
      · exact ih hprev hsub
    · simp only [hd, ↓reduceDIte] at hγ
      exact ih hγ hsub

private lemma treeStage_cyl_pair_char {p : ℕ} :
    ∀ {γ : Finset (HelicalVertex p)}, γ ∈ treeStageFacets p →
      ∀ (r1 r2 : Fin 3) (t1 t2 : Fin (3 * p + 1)),
        .cyl r1 t1 ∈ γ → .cyl r2 t2 ∈ γ → (r1, t1) ≠ (r2, t2) →
        (t1.1 = 0 ∧ t2.1 = 0 ∧ ({r1, r2} : Finset (Fin 3)) ≠ {0, 1}) ∨
        (t1.1 + 1 = t2.1 ∧ r1.1 = t1.1 % 3 ∧ r2.1 = t2.1 % 3) ∨
        (t2.1 + 1 = t1.1 ∧ r1.1 = t1.1 % 3 ∧ r2.1 = t2.1 % 3) := by
  intro γ hγ r1 r2 t1 t2 hc1 hc2 hne
  simp only [treeStageFacets] at hγ
  rcases Finset.mem_insert.mp hγ with rfl | h1; · simp at hc1
  rcases Finset.mem_insert.mp h1 with rfl | h2
  · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false,
      HelicalVertex.cyl.injEq] at hc1 hc2
    exact (hne (Prod.ext (hc1.1.trans hc2.1.symm) (hc1.2.trans hc2.2.symm))).elim
  rcases Finset.mem_insert.mp h2 with rfl | h3
  · left
    simp only [Finset.mem_insert, Finset.mem_singleton, HelicalVertex.cyl.injEq] at hc1 hc2
    rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hne rfl).elim
    · exact ⟨rfl, rfl, by decide⟩
    · exact ⟨rfl, rfl, by decide⟩
    · exact (hne rfl).elim
  rcases Finset.mem_insert.mp h3 with rfl | hsp
  · left
    simp only [Finset.mem_insert, Finset.mem_singleton, HelicalVertex.cyl.injEq] at hc1 hc2
    rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hne rfl).elim
    · exact ⟨rfl, rfl, by decide⟩
    · exact ⟨rfl, rfl, by decide⟩
    · exact (hne rfl).elim
  · right
    suffices ∀ (k : ℕ), γ ∈ spineStageFacets p k →
        (t1.1 + 1 = t2.1 ∧ r1.1 = t1.1 % 3 ∧ r2.1 = t2.1 % 3) ∨
        (t2.1 + 1 = t1.1 ∧ r1.1 = t1.1 % 3 ∧ r2.1 = t2.1 % 3) from
      this (3 * p) hsp
    intro k hk
    induction k with
    | zero =>
      simp only [spineStageFacets, Finset.mem_singleton] at hk; subst hk
      rw [Finset.mem_singleton] at hc1 hc2
      injection (hc1.trans hc2.symm) with hr ht
      exact (hne (Prod.ext hr ht)).elim
    | succ m ihm =>
      simp only [spineStageFacets] at hk
      by_cases hm : m < 3 * p
      · simp only [hm, ↓reduceDIte] at hk
        rcases Finset.mem_insert.mp hk with rfl | hprev
        · simp only [helicalSpineEdge, helicalSpineVert, Finset.mem_insert,
            Finset.mem_singleton, HelicalVertex.cyl.injEq, Fin.ext_iff] at hc1 hc2
          rcases hc1 with ⟨hr1, ht1⟩ | ⟨hr1, ht1⟩ <;>
          rcases hc2 with ⟨hr2, ht2⟩ | ⟨hr2, ht2⟩
          · exact (hne (Prod.ext (Fin.ext (hr1.trans hr2.symm))
              (Fin.ext (ht1.trans ht2.symm)))).elim
          · left; omega
          · right; omega
          · exact (hne (Prod.ext (Fin.ext (hr1.trans hr2.symm))
              (Fin.ext (ht1.trans ht2.symm)))).elim
        · exact ihm hprev
      · simp only [hm, ↓reduceDIte] at hk; exact ihm hk

private lemma diskStage_cyl_pair_char {p : ℕ} (hp : 1 ≤ p) (d : ℕ) :
    ∀ {γ : Finset (HelicalVertex p)}, γ ∈ diskStageFacets p d →
      ∀ (r1 r2 : Fin 3) (t1 t2 : Fin (3 * p + 1)),
        .cyl r1 t1 ∈ γ → .cyl r2 t2 ∈ γ → (r1, t1) ≠ (r2, t2) →
        (t1.1 = 0 ∧ t2.1 = 0 ∧ ({r1, r2} : Finset (Fin 3)) ≠ {0, 1}) ∨
        (t1.1 + 1 = t2.1 ∧ r1.1 = t1.1 % 3 ∧ r2.1 = t2.1 % 3) ∨
        (t2.1 + 1 = t1.1 ∧ r1.1 = t1.1 % 3 ∧ r2.1 = t2.1 % 3) := by
  induction d with
  | zero =>
    intro γ hγ r1 r2 t1 t2 hc1 hc2 hne
    simp only [diskStageFacets] at hγ
    exact treeStage_cyl_pair_char hγ r1 r2 t1 t2 hc1 hc2 hne
  | succ d ih =>
    intro γ hγ r1 r2 t1 t2 hc1 hc2 hne
    simp only [diskStageFacets] at hγ
    by_cases hd : d + 1 < duncePerimeter p
    · simp only [hd, ↓reduceDIte] at hγ
      let i : Fin (duncePerimeter p) := ⟨duncePerimeter p - 1 - d, by omega⟩
      have hi_pos : 1 ≤ i.1 := by dsimp [i]; omega
      rcases Finset.mem_insert.mp hγ with rfl | h1
      · simp only [helicalInnerTri, Finset.mem_insert, Finset.mem_singleton,
          reduceCtorEq, or_false] at hc1 hc2
        injection (hc1.trans hc2.symm) with hr ht
        exact (hne (Prod.ext hr ht)).elim
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · have htr := stationPair_mem_treeStage hp hi_pos
        rw [mem_ofFacets_iff] at htr
        rcases htr with ⟨_, δ, hδ, hsub_δ⟩
        change HelicalVertex.cyl r1 t1 ∈ helicalOuterTri i at hc1
        change HelicalVertex.cyl r2 t2 ∈ helicalOuterTri i at hc2
        simp only [helicalOuterTri, Finset.mem_insert, Finset.mem_singleton,
          reduceCtorEq, or_false] at hc1 hc2
        have hc1' : HelicalVertex.cyl r1 t1 ∈ δ := by
          rcases hc1 with h | h <;> (rw [h]; exact hsub_δ (by simp))
        have hc2' : HelicalVertex.cyl r2 t2 ∈ δ := by
          rcases hc2 with h | h <;> (rw [h]; exact hsub_δ (by simp))
        exact treeStage_cyl_pair_char hδ r1 r2 t1 t2 hc1' hc2' hne
      rcases Finset.mem_insert.mp h2 with rfl | h3; · simp [helicalConeTri] at hc1
      rcases Finset.mem_insert.mp h3 with rfl | hprev; · simp at hc1
      exact ih hprev r1 r2 t1 t2 hc1 hc2 hne
    · simp only [hd, ↓reduceDIte] at hγ
      exact ih hγ r1 r2 t1 t2 hc1 hc2 hne

private lemma isCollapsible_closedDisk {p : ℕ} (hp : 1 ≤ p) :
    (ofFacets (closedDiskFacets p)).IsCollapsible := by
  have hN : 9 ≤ duncePerimeter p := nine_le_duncePerimeter hp
  let i0 : Fin (duncePerimeter p) := ⟨0, by omega⟩
  let i1 : Fin (duncePerimeter p) := ⟨1, by omega⟩
  have hnext0 : dunceNext i0 = i1 := by
    apply Fin.ext; change (0 + 1) % duncePerimeter p = 1; exact Nat.mod_eq_of_lt (by omega)
  let G0 := diskStageFacets p (duncePerimeter p - 1)
  have hd_last : (duncePerimeter p - 2) + 1 < duncePerimeter p := by omega
  have h_eq_last : duncePerimeter p - 1 = (duncePerimeter p - 2) + 1 := by omega
  have h_i1_eq : (⟨duncePerimeter p - 1 - (duncePerimeter p - 2), by omega⟩ :
      Fin (duncePerimeter p)) = i1 := by
    apply Fin.ext; change duncePerimeter p - 1 - (duncePerimeter p - 2) = 1; omega
  have hs0 : helicalStation p i0 = .cyl 0 ⟨0, by omega⟩ := by
    unfold helicalStation dunceBoundaryPos dunceBoundaryRaw helicalHeight; simp [i0]
  have hs1 : helicalStation p i1 = .cyl 1 ⟨0, by omega⟩ := by
    unfold helicalStation dunceBoundaryPos dunceBoundaryRaw helicalHeight
    have hc1 : i1.1 ≤ 3 * (p + 1) := by change 1 ≤ 3 * (p + 1); omega
    have hc2 : i1.1 ≤ 3 := by change 1 ≤ 3; decide
    simp only [hc1, hc2, ↓reduceIte]; rfl
  have h_ctr_r0 : ({HelicalVertex.rim i0, .center} : Finset _) ∈ (ofFacets G0).simplices := by
    rw [mem_ofFacets_iff]
    exact ⟨Finset.insert_nonempty _ _, {HelicalVertex.rim i0, .center},
      diskStage_tree_subset p _ (Finset.mem_insert_self _ _),
      Finset.Subset.refl _⟩
  have h_ctr_r1 : ({HelicalVertex.center, .rim i1} : Finset _) ∈ (ofFacets G0).simplices := by
    rw [mem_ofFacets_iff]
    refine ⟨Finset.insert_nonempty _ _, {HelicalVertex.center, .rim i1}, ?_, Finset.Subset.refl _⟩
    dsimp [G0]; rw [h_eq_last]
    simp only [diskStageFacets, hd_last, ↓reduceDIte, h_i1_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hc1 : (ofFacets (insert (helicalConeTri i0) G0)).IsCollapsible := by
    have htri_eq : helicalConeTri i0 = {.rim i0, .center, .rim i1} := by
      ext x; simp [helicalConeTri, hnext0]; tauto
    rw [htri_eq]
    apply isCollapsible_ofFacets_insert_triangleEar (isCollapsible_diskStage hp _)
      (by simp) (fun h => absurd (congrArg Fin.val (HelicalVertex.rim.inj h)) (by change (0 : ℕ) ≠ 1; decide))
      (by simp) h_ctr_r0 h_ctr_r1
    intro γ hγ hsub
    exact diskStage_rim0_rim1_disjoint hp _ hγ hsub
  let G1 := insert (helicalConeTri i0) G0
  have h_s0_r0 : ({helicalStation p i0, .rim i0} : Finset _) ∈ (ofFacets G1).simplices := by
    rw [hs0, mem_ofFacets_iff]
    exact ⟨Finset.insert_nonempty _ _, {HelicalVertex.cyl 0 ⟨0, by omega⟩, .rim i0},
      Finset.mem_insert_of_mem (diskStage_tree_subset p _
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))),
      Finset.Subset.refl _⟩
  have h_r0_r1 : ({HelicalVertex.rim i0, .rim i1} : Finset _) ∈ (ofFacets G1).simplices := by
    rw [mem_ofFacets_iff]
    refine ⟨Finset.insert_nonempty _ _, helicalConeTri i0, Finset.mem_insert_self _ _, ?_⟩
    intro x hx
    simp only [helicalConeTri, hnext0, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · right; left; rfl
    · right; right; rfl
  have h_s0_r1_fresh : ∀ γ ∈ G1, ¬ (({helicalStation p i0, .rim i1} : Finset _) ⊆ γ) := by
    intro γ hγ hsub
    have hs0_in : helicalStation p i0 ∈ γ := hsub (by simp)
    have hr1_in : HelicalVertex.rim i1 ∈ γ := hsub (by simp)
    rcases Finset.mem_insert.mp hγ with rfl | hγ0
    · simp [helicalConeTri, hs0] at hs0_in
    · dsimp [G0] at hγ0
      rw [h_eq_last] at hγ0
      simp only [diskStageFacets, hd_last, ↓reduceDIte, h_i1_eq] at hγ0
      rcases Finset.mem_insert.mp hγ0 with rfl | h1
      · simp only [helicalInnerTri, hs0, hs1, Finset.mem_insert, Finset.mem_singleton,
          reduceCtorEq, or_false] at hs0_in
        exact absurd (congrArg Fin.val (HelicalVertex.cyl.inj hs0_in).1) (by decide)
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · simp only [helicalOuterTri, Finset.mem_insert, Finset.mem_singleton,
          helicalStation, reduceCtorEq, HelicalVertex.rim.injEq, false_or] at hr1_in
        exact dunceNext_ne_self i1 hr1_in.symm
      rcases Finset.mem_insert.mp h2 with rfl | h3; · simp [helicalConeTri, hs0] at hs0_in
      rcases Finset.mem_insert.mp h3 with rfl | hprev; · simp [hs0] at hs0_in
      rcases diskStage_rim_bounds (duncePerimeter p - 2) hprev i1 hr1_in with h0 | hge
      · change 1 = 0 at h0; omega
      · change duncePerimeter p - (duncePerimeter p - 2) ≤ 1 at hge; omega
  have hc2 : (ofFacets (insert (helicalInnerTri i0) G1)).IsCollapsible := by
    rw [show helicalInnerTri i0 = {helicalStation p i0, .rim i0, .rim i1} by
      simp [helicalInnerTri, hnext0]]
    exact isCollapsible_ofFacets_insert_triangleEar hc1
      (by simp [hs0]) (by simp [hs0])
      (fun h => absurd (congrArg Fin.val (HelicalVertex.rim.inj h)) (by change (0 : ℕ) ≠ 1; decide))
      h_s0_r0 h_r0_r1 h_s0_r1_fresh
  let G2 := insert (helicalInnerTri i0) G1
  have h_s0_r1 : ({helicalStation p i0, .rim i1} : Finset _) ∈ (ofFacets G2).simplices := by
    rw [mem_ofFacets_iff]
    refine ⟨Finset.insert_nonempty _ _, helicalInnerTri i0, Finset.mem_insert_self _ _, ?_⟩
    intro x hx
    simp only [helicalInnerTri, hnext0, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · left; rfl
    · right; right; rfl
  have h_r1_s1 : ({HelicalVertex.rim i1, helicalStation p i1} : Finset _) ∈ (ofFacets G2).simplices := by
    rw [Finset.pair_comm, mem_ofFacets_iff]
    refine ⟨Finset.insert_nonempty _ _, helicalInnerTri i1, ?_, ?_⟩
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      dsimp [G0]; rw [h_eq_last]
      simp only [diskStageFacets, hd_last, ↓reduceDIte, h_i1_eq]
      exact Finset.mem_insert_self _ _
    · intro x hx
      simp only [helicalInnerTri, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · left; rfl
      · right; left; rfl
  have htri_eq : helicalOuterTri i0 =
      {helicalStation p i0, .rim i1, helicalStation p i1} := by
    ext x; simp [helicalOuterTri, hnext0]; tauto
  change (ofFacets (insert (helicalOuterTri i0) G2)).IsCollapsible
  rw [htri_eq]
  apply isCollapsible_ofFacets_insert_triangleEar hc2
    (by simp [hs0])
    (by rw [hs0, hs1]; intro h; exact absurd (congrArg Fin.val (HelicalVertex.cyl.inj h).1) (by decide))
    (by simp [hs1])
    h_s0_r1 h_r1_s1
  intro γ hγ hsub
  have hc0_in : HelicalVertex.cyl 0 ⟨0, by omega⟩ ∈ γ := by rw [← hs0]; exact hsub (by simp)
  have hc1_in : HelicalVertex.cyl 1 ⟨0, by omega⟩ ∈ γ := by rw [← hs1]; exact hsub (by simp)
  rcases Finset.mem_insert.mp hγ with rfl | hγ1
  · simp only [helicalInnerTri, hs0, Finset.mem_insert, Finset.mem_singleton,
      reduceCtorEq, or_false] at hc1_in
    exact absurd (congrArg Fin.val (HelicalVertex.cyl.inj hc1_in).1) (by decide)
  rcases Finset.mem_insert.mp hγ1 with rfl | hγ0
  · simp [helicalConeTri] at hc0_in
  · rcases diskStage_cyl_pair_char hp _ hγ0 0 1 ⟨0, by omega⟩ ⟨0, by omega⟩
      hc0_in hc1_in (fun h => absurd (congrArg Fin.val (Prod.mk.inj h).1) (by decide)) with
      ⟨_, _, hne_pair⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact hne_pair rfl
    · dsimp at h; omega
    · dsimp at h; omega

def cylStageFacets (p : ℕ) : ℕ → Finset (Finset (HelicalVertex p))
  | 0 => closedDiskFacets p
  | t + 1 =>
    if ht : t < 3 * p then
      let r0 : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩
      let r1 : Fin 3 := baseNext r0
      let r2 : Fin 3 := baseNext r1
      let d1 : Finset (HelicalVertex p) := {HelicalVertex.cyl r1 ⟨t, by omega⟩, .cyl r2 ⟨t + 1, by omega⟩}
      let d2 : Finset (HelicalVertex p) := {HelicalVertex.cyl r2 ⟨t, by omega⟩, .cyl r0 ⟨t + 1, by omega⟩}
      insert (cylUpperTri r2 t ht)
        (insert (cylUpperTri r1 t ht)
          (insert (cylUpperTri r0 t ht)
            (insert (cylLowerTri r2 t ht)
              (insert (cylLowerTri r1 t ht)
                (insert (cylLowerTri r0 t ht)
                  (insert d2 (insert d1 (cylStageFacets p t))))))))
    else
      cylStageFacets p t

private lemma closedDisk_subset_cylStage (p : ℕ) (k : ℕ) :
    closedDiskFacets p ⊆ cylStageFacets p k := by
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k' ih =>
    simp only [cylStageFacets]; split_ifs
    · exact fun _ h => mem_insert8 (ih h)
    · exact ih

private lemma closedDisk_height_zero_i0 {p : ℕ} (hp : 1 ≤ p) :
    let i0 : Fin (duncePerimeter p) := ⟨0, by dsimp [duncePerimeter]; omega⟩
    (helicalHeight p i0).1 = 0 ∧ (helicalHeight p (dunceNext i0)).1 = 0 := by
  have hN : 9 ≤ duncePerimeter p := nine_le_duncePerimeter hp
  intro i0
  refine ⟨?_, ?_⟩
  · unfold helicalHeight; simp [i0]
  · unfold helicalHeight dunceNext
    have hmod : (i0.1 + 1) % duncePerimeter p = 1 := by
      dsimp [i0]; exact Nat.mod_eq_of_lt (by omega)
    simp [hmod]

private lemma cylStage_above_invariant {p : ℕ} (hp : 1 ≤ p) (t : ℕ) :
    ∀ {γ : Finset (HelicalVertex p)}, γ ∈ cylStageFacets p t →
      (∀ (r : Fin 3) (s : Fin (3 * p + 1)), .cyl r s ∈ γ → t + 1 ≤ s.1 → r.1 = s.1 % 3) ∧
      (∀ (r1 r2 : Fin 3) (s1 s2 : Fin (3 * p + 1)),
        .cyl r1 s1 ∈ γ → .cyl r2 s2 ∈ γ → (r1, s1) ≠ (r2, s2) →
        s1.1 = t + 1 → s2.1 ≤ t + 1 →
        s1.1 = t + 1 ∧ s2.1 = t ∧ r1.1 = (t + 1) % 3 ∧ r2.1 = t % 3) := by
  have h_upper_le : ∀ (k : ℕ) (hk : k < 3 * p) (r : Fin 3) (rx : Fin 3) (sx : Fin (3 * p + 1)),
      HelicalVertex.cyl rx sx ∈ cylUpperTri r k hk → sx.1 ≤ k + 1 := by
    intro k hk r rx sx hm
    simp only [cylUpperTri, Finset.mem_insert, Finset.mem_singleton,
      HelicalVertex.cyl.injEq] at hm
    rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (dsimp; omega)
  have h_lower_le : ∀ (k : ℕ) (hk : k < 3 * p) (r : Fin 3) (rx : Fin 3) (sx : Fin (3 * p + 1)),
      HelicalVertex.cyl rx sx ∈ cylLowerTri r k hk → sx.1 ≤ k + 1 := by
    intro k hk r rx sx hm
    simp only [cylLowerTri, Finset.mem_insert, Finset.mem_singleton,
      HelicalVertex.cyl.injEq] at hm
    rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (dsimp; omega)
  have h_pair_le : ∀ (k : ℕ) (hk : k < 3 * p) (a b : Fin 3) (rx : Fin 3) (sx : Fin (3 * p + 1)),
      HelicalVertex.cyl rx sx ∈ ({HelicalVertex.cyl a ⟨k, by omega⟩, .cyl b ⟨k + 1, by omega⟩} : Finset _) →
      sx.1 ≤ k + 1 := by
    intro k hk a b rx sx hm
    simp only [Finset.mem_insert, Finset.mem_singleton, HelicalVertex.cyl.injEq] at hm
    rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (dsimp; omega)
  have h_high_in_closed : ∀ (k : ℕ) {γ : Finset (HelicalVertex p)},
      γ ∈ cylStageFacets p k →
      ∀ (rx : Fin 3) (sx : Fin (3 * p + 1)), .cyl rx sx ∈ γ → k + 1 ≤ sx.1 →
      γ ∈ closedDiskFacets p := by
    intro k; induction k with
    | zero => intro γ hγ _ _ _ _; exact hγ
    | succ k' ihk =>
      intro γ hγ rx sx hm hs
      simp only [cylStageFacets] at hγ
      by_cases hk' : k' < 3 * p
      · simp only [hk', ↓reduceDIte] at hγ
        rcases Finset.mem_insert.mp hγ with rfl | h1
        · exact absurd (h_upper_le k' hk' _ rx sx hm) (by omega)
        rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact absurd (h_upper_le k' hk' _ rx sx hm) (by omega)
        rcases Finset.mem_insert.mp h2 with rfl | h3
        · exact absurd (h_upper_le k' hk' _ rx sx hm) (by omega)
        rcases Finset.mem_insert.mp h3 with rfl | h4
        · exact absurd (h_lower_le k' hk' _ rx sx hm) (by omega)
        rcases Finset.mem_insert.mp h4 with rfl | h5
        · exact absurd (h_lower_le k' hk' _ rx sx hm) (by omega)
        rcases Finset.mem_insert.mp h5 with rfl | h6
        · exact absurd (h_lower_le k' hk' _ rx sx hm) (by omega)
        rcases Finset.mem_insert.mp h6 with rfl | h7
        · exact absurd (h_pair_le k' hk' _ _ rx sx hm) (by omega)
        rcases Finset.mem_insert.mp h7 with rfl | hprev
        · exact absurd (h_pair_le k' hk' _ _ rx sx hm) (by omega)
        · exact ihk hprev rx sx hm (by omega)
      · simp only [hk', ↓reduceDIte] at hγ
        exact ihk hγ rx sx hm (by omega)
  have h_station_mod : ∀ k : Fin (duncePerimeter p),
      1 ≤ (helicalHeight p k).1 →
      (dunceBoundaryPos p k).1 = (helicalHeight p k).1 % 3 := by
    intro k hk_pos
    unfold helicalHeight at hk_pos
    unfold dunceBoundaryPos dunceBoundaryRaw helicalHeight
    by_cases hc1 : k.1 ≤ 3
    · simp [hc1] at hk_pos
    · by_cases hc2 : k.1 ≤ 3 * (p + 1)
      · simp only [hc1, hc2, ↓reduceIte]; omega
      · simp only [hc1, hc2, ↓reduceIte]
        have hk_bound : k.1 < 3 * (2 * p + 1) := k.2
        omega
  have h_closed_mod : ∀ {δ : Finset (HelicalVertex p)}, δ ∈ closedDiskFacets p →
      ∀ (r : Fin 3) (s : Fin (3 * p + 1)), .cyl r s ∈ δ → 1 ≤ s.1 → r.1 = s.1 % 3 := by
    have h_disk_mod : ∀ (d : ℕ) {η : Finset (HelicalVertex p)}, η ∈ diskStageFacets p d →
        ∀ (r : Fin 3) (s : Fin (3 * p + 1)), .cyl r s ∈ η → 1 ≤ s.1 → r.1 = s.1 % 3 := by
      intro d; induction d with
      | zero =>
        intro η hη r s hm hs'
        simp only [diskStageFacets, treeStageFacets] at hη
        rcases Finset.mem_insert.mp hη with rfl | h1; · simp at hm
        rcases Finset.mem_insert.mp h1 with rfl | h2
        · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false,
            HelicalVertex.cyl.injEq] at hm
          rw [hm.2] at hs'; simp at hs'
        rcases Finset.mem_insert.mp h2 with rfl | h3
        · simp only [Finset.mem_insert, Finset.mem_singleton, HelicalVertex.cyl.injEq] at hm
          rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hs'
        rcases Finset.mem_insert.mp h3 with rfl | hsp
        · simp only [Finset.mem_insert, Finset.mem_singleton, HelicalVertex.cyl.injEq] at hm
          rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hs'
        · obtain ⟨_, _, heq, _, hmod⟩ := spineStage_cyl_only (3 * p) hsp _ hm
          injection heq with hr ht; subst hr; subst ht; exact hmod
      | succ d' ih =>
        intro η hη r s hm hs'
        simp only [diskStageFacets] at hη
        by_cases hd' : d' + 1 < duncePerimeter p
        · simp only [hd', ↓reduceDIte] at hη
          rcases Finset.mem_insert.mp hη with rfl | h1
          · simp only [helicalInnerTri, Finset.mem_insert, Finset.mem_singleton,
              reduceCtorEq, or_false] at hm
            unfold helicalStation at hm; injection hm with hr ht; subst hr; subst ht
            exact h_station_mod _ hs'
          rcases Finset.mem_insert.mp h1 with rfl | h2
          · simp only [helicalOuterTri, Finset.mem_insert, Finset.mem_singleton,
              reduceCtorEq, or_false] at hm
            rcases hm with h | h <;>
              (unfold helicalStation at h; injection h with hr ht; subst hr; subst ht;
               exact h_station_mod _ hs')
          rcases Finset.mem_insert.mp h2 with rfl | h3; · simp [helicalConeTri] at hm
          rcases Finset.mem_insert.mp h3 with rfl | hprev; · simp at hm
          exact ih hprev r s hm hs'
        · simp only [hd', ↓reduceDIte] at hη; exact ih hη r s hm hs'
    intro δ hδ r s hm hs
    obtain ⟨hz0, hz1⟩ := closedDisk_height_zero_i0 hp
    rcases Finset.mem_insert.mp hδ with rfl | h1
    · simp only [helicalOuterTri, Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, or_false] at hm
      rcases hm with h | h
      · unfold helicalStation at h; injection h with _ ht; rw [ht, hz0] at hs; omega
      · unfold helicalStation at h; injection h with _ ht; rw [ht, hz1] at hs; omega
    rcases Finset.mem_insert.mp h1 with rfl | h2
    · simp only [helicalInnerTri, Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, or_false] at hm
      unfold helicalStation at hm; injection hm with _ ht; rw [ht, hz0] at hs; omega
    rcases Finset.mem_insert.mp h2 with rfl | hprev; · simp [helicalConeTri] at hm
    exact h_disk_mod _ hprev r s hm hs
  intro γ hγ
  refine ⟨fun r s hm hs => h_closed_mod (h_high_in_closed t hγ r s hm hs) r s hm (by omega), ?_⟩
  intro r1 r2 s1 s2 hc1 hc2 hne hs1 hs2
  have hclosed := h_high_in_closed t hγ r1 s1 hc1 (by omega)
  obtain ⟨hz0, hz1⟩ := closedDisk_height_zero_i0 hp
  rcases Finset.mem_insert.mp hclosed with rfl | h1
  · simp only [helicalOuterTri, Finset.mem_insert, Finset.mem_singleton,
      reduceCtorEq, or_false] at hc1
    rcases hc1 with h | h
    · unfold helicalStation at h; injection h with _ ht; rw [ht, hz0] at hs1; omega
    · unfold helicalStation at h; injection h with _ ht; rw [ht, hz1] at hs1; omega
  rcases Finset.mem_insert.mp h1 with rfl | h2
  · simp only [helicalInnerTri, Finset.mem_insert, Finset.mem_singleton,
      reduceCtorEq, or_false] at hc1
    unfold helicalStation at hc1; injection hc1 with _ ht; rw [ht, hz0] at hs1; omega
  rcases Finset.mem_insert.mp h2 with rfl | hdisk; · simp [helicalConeTri] at hc1
  rcases diskStage_cyl_pair_char hp _ hdisk r1 r2 s1 s2 hc1 hc2 hne with
    ⟨ht1, _, _⟩ | ⟨hstep, _, _⟩ | ⟨hstep, hr1, hr2⟩
  · omega
  · omega
  · refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [hr1, show s1.1 = t + 1 by omega]
    · rw [hr2, show s2.1 = t by omega]

private lemma cylStage_horiz_mem {p : ℕ} (hp : 1 ≤ p) (t : ℕ) (ht : t ≤ 3 * p) (r : Fin 3) :
    ({HelicalVertex.cyl r ⟨t, by omega⟩, .cyl (baseNext r) ⟨t, by omega⟩} : Finset _) ∈
      (ofFacets (cylStageFacets p t)).simplices := by
  cases t with
  | zero =>
    have hN : 9 ≤ duncePerimeter p := nine_le_duncePerimeter hp
    let i0 : Fin (duncePerimeter p) := ⟨0, by omega⟩
    have hs0 : helicalStation p i0 = .cyl 0 ⟨0, by omega⟩ := by
      unfold helicalStation dunceBoundaryPos dunceBoundaryRaw helicalHeight; simp [i0]
    have hs1 : helicalStation p (dunceNext i0) = .cyl 1 ⟨0, by omega⟩ := by
      unfold helicalStation dunceBoundaryPos dunceBoundaryRaw helicalHeight dunceNext
      have hmod : (i0.1 + 1) % duncePerimeter p = 1 := by
        dsimp [i0]; exact Nat.mod_eq_of_lt (by omega)
      have hc1 : 1 ≤ 3 * (p + 1) := by omega
      have hc2 : (1 : ℕ) ≤ 3 := by decide
      dsimp; simp only [hmod, hc1, hc2, ↓reduceIte]; rfl
    have h_tree_sub : treeStageFacets p ⊆ cylStageFacets p 0 := fun _ h =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (diskStage_tree_subset p _ h)))
    rcases fin3_cover 0 r with rfl | rfl | rfl
    · change ({HelicalVertex.cyl 0 ⟨0, by omega⟩, HelicalVertex.cyl 1 ⟨0, by omega⟩} : Finset _) ∈ _
      rw [mem_ofFacets_iff]
      refine ⟨Finset.insert_nonempty _ _, helicalOuterTri i0, Finset.mem_insert_self _ _, ?_⟩
      intro x hx
      simp only [helicalOuterTri, hs0, hs1, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · left; rfl
      · right; left; rfl
    · change ({HelicalVertex.cyl 1 ⟨0, by omega⟩, HelicalVertex.cyl 2 ⟨0, by omega⟩} : Finset _) ∈ _
      rw [Finset.pair_comm, mem_ofFacets_iff]
      exact ⟨Finset.insert_nonempty _ _, {HelicalVertex.cyl 2 ⟨0, by omega⟩, .cyl 1 ⟨0, by omega⟩},
        h_tree_sub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))),
        Finset.Subset.refl _⟩
    · change ({HelicalVertex.cyl 2 ⟨0, by omega⟩, HelicalVertex.cyl 0 ⟨0, by omega⟩} : Finset _) ∈ _
      rw [Finset.pair_comm, mem_ofFacets_iff]
      exact ⟨Finset.insert_nonempty _ _, {HelicalVertex.cyl 0 ⟨0, by omega⟩, .cyl 2 ⟨0, by omega⟩},
        h_tree_sub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))),
        Finset.Subset.refl _⟩
  | succ t =>
    have ht_lt : t < 3 * p := by omega
    let r0 : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩
    have h_in_up : cylUpperTri r t ht_lt ∈ cylStageFacets p (t + 1) := by
      simp only [cylStageFacets, ht_lt, ↓reduceDIte]
      rcases fin3_cover r0 r with rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_self _ _
    rw [mem_ofFacets_iff]
    refine ⟨Finset.insert_nonempty _ _, cylUpperTri r t ht_lt, h_in_up, ?_⟩
    intro x hx
    simp only [cylUpperTri, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · right; left; rfl
    · right; right; rfl

private lemma isCollapsible_cylStage {p : ℕ} (hp : 1 ≤ p) (t : ℕ) :
    (ofFacets (cylStageFacets p t)).IsCollapsible := by
  induction t with
  | zero => exact isCollapsible_closedDisk hp
  | succ t ih =>
    simp only [cylStageFacets]
    by_cases ht : t < 3 * p
    · simp only [ht, ↓reduceDIte]
      let r0 : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩
      let r1 : Fin 3 := baseNext r0
      let r2 : Fin 3 := baseNext r1
      have hr1_val : r1.1 = (t + 1) % 3 := by
        dsimp [r1, r0, baseNext]; rw [Nat.mod_add_mod]
      have hr2_val : r2.1 = (t + 2) % 3 := by
        dsimp [r2, baseNext]; rw [hr1_val, Nat.mod_add_mod]
      have h_bn_r2 : baseNext r2 = r0 := baseNext_three r0
      have h01 : r0 ≠ r1 := (baseNext_ne_self r0).symm
      have h12 : r1 ≠ r2 := (baseNext_ne_self r1).symm
      have h20 : r2 ≠ r0 := by rw [← h_bn_r2]; exact (baseNext_ne_self r2).symm
      let t0 : Fin (3 * p + 1) := ⟨t, by omega⟩
      let t1 : Fin (3 * p + 1) := ⟨t + 1, by omega⟩
      let H0 := cylStageFacets p t
      have hsub_of : ∀ {A B : Finset (Finset (HelicalVertex p))},
          A ⊆ B → (ofFacets A).simplices ⊆ (ofFacets B).simplices := by
        intro A B hAB η hη
        rw [mem_ofFacets_iff] at hη ⊢
        rcases hη with ⟨hne, γ, hγ, hsub⟩
        exact ⟨hne, γ, hAB hγ, hsub⟩
      have h_d0_mem : ({HelicalVertex.cyl r0 t0, .cyl r1 t1} : Finset _) ∈
          (ofFacets H0).simplices := by
        have h_sp_sub : spineStageFacets p (3 * p) ⊆ H0 := fun _ h =>
          closedDisk_subset_cylStage p t
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (diskStage_tree_subset p _ (mem_insert4 h)))))
        rw [mem_ofFacets_iff]
        refine ⟨Finset.insert_nonempty _ _, helicalSpineEdge p t ht,
          h_sp_sub (helicalSpineEdge_mem_spineStage ht), ?_⟩
        have hv0 : HelicalVertex.cyl r0 t0 = helicalSpineVert p t (le_of_lt ht) := rfl
        have hv1 : HelicalVertex.cyl r1 t1 = helicalSpineVert p (t + 1) ht := by
          unfold helicalSpineVert; congr 1; ext; exact hr1_val
        rw [hv0, hv1]; exact Finset.Subset.refl _
      let d1 : Finset (HelicalVertex p) := {HelicalVertex.cyl r1 t0, .cyl r2 t1}
      let d2 : Finset (HelicalVertex p) := {HelicalVertex.cyl r2 t0, .cyl r0 t1}
      have h_r1t0 : ({HelicalVertex.cyl r1 t0} : Finset _) ∈ (ofFacets H0).simplices :=
        (ofFacets H0).down_closed (cylStage_horiz_mem hp t (le_of_lt ht) r1)
          (Finset.singleton_nonempty _)
          (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
      have hc1 : (ofFacets (insert d1 H0)).IsCollapsible := by
        apply isCollapsible_ofFacets_insert_leafEdge ih h_r1t0
        intro γ hγ hmem
        have hmod := (cylStage_above_invariant hp t hγ).1 r2 t1 hmem (le_refl _)
        dsimp [t1] at hmod
        exact h12 (Fin.ext (hr1_val.trans hmod.symm))
      let H1 := insert d1 H0
      have h_r2t0 : ({HelicalVertex.cyl r2 t0} : Finset _) ∈ (ofFacets H1).simplices :=
        hsub_of (Finset.subset_insert _ _)
          ((ofFacets H0).down_closed (cylStage_horiz_mem hp t (le_of_lt ht) r2)
            (Finset.singleton_nonempty _)
            (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
      have hc2 : (ofFacets (insert d2 H1)).IsCollapsible := by
        apply isCollapsible_ofFacets_insert_leafEdge hc1 h_r2t0
        intro γ hγ hmem
        rcases Finset.mem_insert.mp hγ with rfl | hγ0
        · simp only [d1, Finset.mem_insert, Finset.mem_singleton, HelicalVertex.cyl.injEq,
            Fin.ext_iff] at hmem
          rcases hmem with ⟨_, h⟩ | ⟨hr, _⟩
          · dsimp [t1, t0] at h; omega
          · exact h20.symm (Fin.ext hr)
        · have hmod := (cylStage_above_invariant hp t hγ0).1 r0 t1 hmem (le_refl _)
          dsimp [t1] at hmod
          exact h01 (Fin.ext (hmod.trans hr1_val.symm))
      let H2 := insert d2 H1
      have h02 : H0 ⊆ H2 := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
      have h_no_vert_H2 : ∀ (r : Fin 3), ∀ γ ∈ H2,
          ¬ (({HelicalVertex.cyl r t0, .cyl r t1} : Finset _) ⊆ γ) := by
        intro r γ hγ hsub
        have hm0 : HelicalVertex.cyl r t0 ∈ γ := hsub (by simp)
        have hm1 : HelicalVertex.cyl r t1 ∈ γ := hsub (by simp)
        rcases Finset.mem_insert.mp hγ with rfl | hγ1
        · simp only [d2, Finset.mem_insert, Finset.mem_singleton, HelicalVertex.cyl.injEq] at hm0 hm1
          rcases hm0 with ⟨rfl, _⟩ | ⟨_, h⟩
          · rcases hm1 with ⟨_, h'⟩ | ⟨hr, _⟩
            · exact absurd (congrArg Fin.val h') (by dsimp [t0, t1]; omega)
            · exact h20 hr
          · exact absurd (congrArg Fin.val h) (by dsimp [t0, t1]; omega)
        rcases Finset.mem_insert.mp hγ1 with rfl | hγ0
        · simp only [d1, Finset.mem_insert, Finset.mem_singleton, HelicalVertex.cyl.injEq] at hm0 hm1
          rcases hm0 with ⟨rfl, _⟩ | ⟨_, h⟩
          · rcases hm1 with ⟨_, h'⟩ | ⟨hr, _⟩
            · exact absurd (congrArg Fin.val h') (by dsimp [t0, t1]; omega)
            · exact h12 hr
          · exact absurd (congrArg Fin.val h) (by dsimp [t0, t1]; omega)
        · have hpair := (cylStage_above_invariant hp t hγ0).2 r r t1 t0 hm1 hm0
            (fun h => absurd (congrArg Fin.val (Prod.mk.inj h).2) (by dsimp [t0, t1]; omega))
            rfl (by dsimp [t0]; omega)
          omega
      have add_lower : ∀ (F : Finset (Finset (HelicalVertex p))) (r : Fin 3),
          (ofFacets F).IsCollapsible →
          H2 ⊆ F →
          ({HelicalVertex.cyl r t0, .cyl (baseNext r) t1} : Finset _) ∈ (ofFacets F).simplices →
          (∀ γ ∈ F, ¬ (({HelicalVertex.cyl (baseNext r) t0, .cyl (baseNext r) t1} : Finset _) ⊆ γ)) →
          (ofFacets (insert (cylLowerTri r t ht) F)).IsCollapsible := by
        intro F r hcol hH2F hdiag hfresh
        have htri : cylLowerTri r t ht =
            {.cyl (baseNext r) t0, .cyl r t0, .cyl (baseNext r) t1} := by
          ext x; simp [cylLowerTri, t0, t1]; tauto
        rw [htri]
        apply isCollapsible_ofFacets_insert_triangleEar hcol
          (fun h => baseNext_ne_self r (HelicalVertex.cyl.inj h).1)
          (fun h => absurd (congrArg Fin.val (HelicalVertex.cyl.inj h).2) (by dsimp [t0, t1]; omega))
          (fun h => absurd (congrArg Fin.val (HelicalVertex.cyl.inj h).2) (by dsimp [t0, t1]; omega))
        · rw [Finset.pair_comm]
          exact hsub_of (h02.trans hH2F) (cylStage_horiz_mem hp t (le_of_lt ht) r)
        · exact hdiag
        · exact hfresh
      have h_lower_no_other_vert : ∀ (r q : Fin 3), q ≠ baseNext r →
          ¬ (({HelicalVertex.cyl q t0, .cyl q t1} : Finset _) ⊆ cylLowerTri r t ht) := by
        intro r q hne hsub
        have hm1 : HelicalVertex.cyl q t1 ∈ cylLowerTri r t ht := hsub (by simp)
        simp only [cylLowerTri, Finset.mem_insert, Finset.mem_singleton,
          HelicalVertex.cyl.injEq] at hm1
        rcases hm1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨hq, _⟩
        · exact absurd (congrArg Fin.val h) (by dsimp [t1]; omega)
        · exact absurd (congrArg Fin.val h) (by dsimp [t1]; omega)
        · exact hne hq
      have hc3 : (ofFacets (insert (cylLowerTri r0 t ht) H2)).IsCollapsible :=
        add_lower H2 r0 hc2 (Finset.Subset.refl _) (hsub_of h02 h_d0_mem) (h_no_vert_H2 r1)
      let H3 := insert (cylLowerTri r0 t ht) H2
      have h_d1_mem : ({HelicalVertex.cyl r1 t0, .cyl r2 t1} : Finset _) ∈
          (ofFacets H3).simplices :=
        mem_ofFacets_iff.mpr ⟨Finset.insert_nonempty _ _, d1,
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
          Finset.Subset.refl _⟩
      have hc4 : (ofFacets (insert (cylLowerTri r1 t ht) H3)).IsCollapsible := by
        apply add_lower H3 r1 hc3 (Finset.subset_insert _ _) h_d1_mem
        intro γ hγ hsub
        rcases Finset.mem_insert.mp hγ with rfl | hγ2
        · exact h_lower_no_other_vert r0 r2 h12.symm hsub
        · exact h_no_vert_H2 r2 γ hγ2 hsub
      let H4 := insert (cylLowerTri r1 t ht) H3
      have h_d2_mem : ({HelicalVertex.cyl r2 t0, .cyl r0 t1} : Finset _) ∈
          (ofFacets H4).simplices :=
        mem_ofFacets_iff.mpr ⟨Finset.insert_nonempty _ _, d2,
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
          Finset.Subset.refl _⟩
      have hc5 : (ofFacets (insert (cylLowerTri r2 t ht) H4)).IsCollapsible := by
        apply add_lower H4 r2 hc4
          ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
          (by rwa [h_bn_r2])
        intro γ hγ hsub
        rw [h_bn_r2] at hsub
        rcases Finset.mem_insert.mp hγ with rfl | hγ3
        · exact h_lower_no_other_vert r1 r0 h20.symm hsub
        rcases Finset.mem_insert.mp hγ3 with rfl | hγ2
        · exact h_lower_no_other_vert r0 r0 h01 hsub
        · exact h_no_vert_H2 r0 γ hγ2 hsub
      let H5 := insert (cylLowerTri r2 t ht) H4
      have h_no_top_horiz_H5 : ∀ (a b : Fin 3), a ≠ b → ∀ γ ∈ H5,
          ¬ (({HelicalVertex.cyl a t1, .cyl b t1} : Finset _) ⊆ γ) := by
        intro a b hab γ hγ hsub
        have ha : HelicalVertex.cyl a t1 ∈ γ := hsub (by simp)
        have hb : HelicalVertex.cyl b t1 ∈ γ := hsub (by simp)
        have h_one_t1_lower : ∀ (r : Fin 3),
            HelicalVertex.cyl a t1 ∈ cylLowerTri r t ht →
            HelicalVertex.cyl b t1 ∈ cylLowerTri r t ht → False := by
          intro r ha' hb'
          simp only [cylLowerTri, Finset.mem_insert, Finset.mem_singleton,
            HelicalVertex.cyl.injEq] at ha' hb'
          rcases ha' with ⟨_, h⟩ | ⟨_, h⟩ | ⟨ha_eq, _⟩
          · exact absurd (congrArg Fin.val h) (by dsimp [t1]; omega)
          · exact absurd (congrArg Fin.val h) (by dsimp [t1]; omega)
          · rcases hb' with ⟨_, h⟩ | ⟨_, h⟩ | ⟨hb_eq, _⟩
            · exact absurd (congrArg Fin.val h) (by dsimp [t1]; omega)
            · exact absurd (congrArg Fin.val h) (by dsimp [t1]; omega)
            · exact hab (ha_eq.trans hb_eq.symm)
        rcases Finset.mem_insert.mp hγ with rfl | h4
        · exact h_one_t1_lower r2 ha hb
        rcases Finset.mem_insert.mp h4 with rfl | h3
        · exact h_one_t1_lower r1 ha hb
        rcases Finset.mem_insert.mp h3 with rfl | h2
        · exact h_one_t1_lower r0 ha hb
        rcases Finset.mem_insert.mp h2 with rfl | h1
        · simp only [d2, Finset.mem_insert, Finset.mem_singleton, HelicalVertex.cyl.injEq] at ha hb
          rcases ha with ⟨_, h⟩ | ⟨rfl, _⟩
          · exact absurd (congrArg Fin.val h) (by dsimp [t1, t0]; omega)
          · rcases hb with ⟨_, h⟩ | ⟨hb_eq, _⟩
            · exact absurd (congrArg Fin.val h) (by dsimp [t1, t0]; omega)
            · exact hab hb_eq.symm
        rcases Finset.mem_insert.mp h1 with rfl | h0
        · simp only [d1, Finset.mem_insert, Finset.mem_singleton, HelicalVertex.cyl.injEq] at ha hb
          rcases ha with ⟨_, h⟩ | ⟨rfl, _⟩
          · exact absurd (congrArg Fin.val h) (by dsimp [t1, t0]; omega)
          · rcases hb with ⟨_, h⟩ | ⟨hb_eq, _⟩
            · exact absurd (congrArg Fin.val h) (by dsimp [t1, t0]; omega)
            · exact hab hb_eq.symm
        · have hpair := (cylStage_above_invariant hp t h0).2 a b t1 t1 ha hb
            (fun h => hab (Prod.mk.inj h).1) rfl (le_refl _)
          dsimp [t1] at hpair; omega
      have h_vert_in_H5 : ∀ r : Fin 3,
          ({HelicalVertex.cyl r t0, .cyl r t1} : Finset _) ∈ (ofFacets H5).simplices := by
        intro r
        rw [mem_ofFacets_iff]
        rcases fin3_cover r0 r with rfl | rfl | rfl
        · refine ⟨Finset.insert_nonempty _ _, cylLowerTri r2 t ht,
            Finset.mem_insert_self _ _, ?_⟩
          intro x hx
          simp only [cylLowerTri, h_bn_r2, t0, t1, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · right; left; rfl
          · right; right; rfl
        · refine ⟨Finset.insert_nonempty _ _, cylLowerTri r0 t ht,
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), ?_⟩
          intro x hx
          simp only [cylLowerTri, t0, t1, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · right; left; rfl
          · right; right; rfl
        · refine ⟨Finset.insert_nonempty _ _, cylLowerTri r1 t ht,
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
          intro x hx
          simp only [cylLowerTri, t0, t1, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · right; left; rfl
          · right; right; rfl
      have h_diag_in_H5 : ∀ r : Fin 3,
          ({HelicalVertex.cyl r t0, .cyl (baseNext r) t1} : Finset _) ∈ (ofFacets H5).simplices := by
        intro r
        rw [mem_ofFacets_iff]
        rcases fin3_cover r0 r with rfl | rfl | rfl
        · refine ⟨Finset.insert_nonempty _ _, cylLowerTri r0 t ht,
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), ?_⟩
          intro x hx
          simp only [cylLowerTri, t0, t1, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · left; rfl
          · right; right; rfl
        · refine ⟨Finset.insert_nonempty _ _, cylLowerTri r1 t ht,
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
          intro x hx
          simp only [cylLowerTri, t0, t1, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · left; rfl
          · right; right; rfl
        · refine ⟨Finset.insert_nonempty _ _, cylLowerTri r2 t ht,
            Finset.mem_insert_self _ _, ?_⟩
          intro x hx
          simp only [cylLowerTri, t0, t1, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · left; rfl
          · right; right; rfl
      have add_upper : ∀ (F : Finset (Finset (HelicalVertex p))) (r : Fin 3),
          (ofFacets F).IsCollapsible →
          H5 ⊆ F →
          (∀ γ ∈ F, ¬ (({HelicalVertex.cyl r t1, .cyl (baseNext r) t1} : Finset _) ⊆ γ)) →
          (ofFacets (insert (cylUpperTri r t ht) F)).IsCollapsible := by
        intro F r hcol hH5F hfresh
        have htri : cylUpperTri r t ht =
            {.cyl r t1, .cyl r t0, .cyl (baseNext r) t1} := by
          ext x; simp [cylUpperTri, t0, t1]; tauto
        rw [htri]
        apply isCollapsible_ofFacets_insert_triangleEar hcol
          (fun h => absurd (congrArg Fin.val (HelicalVertex.cyl.inj h).2) (by dsimp [t0, t1]; omega))
          (fun h => baseNext_ne_self r (HelicalVertex.cyl.inj h).1.symm)
          (fun h => absurd (congrArg Fin.val (HelicalVertex.cyl.inj h).2) (by dsimp [t0, t1]; omega))
        · rw [Finset.pair_comm]; exact hsub_of hH5F (h_vert_in_H5 r)
        · exact hsub_of hH5F (h_diag_in_H5 r)
        · exact hfresh
      have h_upper_pair_diff : ∀ (r q : Fin 3), q ≠ r →
          ¬ (({HelicalVertex.cyl q t1, .cyl (baseNext q) t1} : Finset _) ⊆ cylUpperTri r t ht) := by
        intro r q hne hsub
        have hq1 : HelicalVertex.cyl q t1 ∈ cylUpperTri r t ht := hsub (by simp)
        have hq2 : HelicalVertex.cyl (baseNext q) t1 ∈ cylUpperTri r t ht := hsub (by simp)
        simp only [cylUpperTri, Finset.mem_insert, Finset.mem_singleton,
          HelicalVertex.cyl.injEq] at hq1 hq2
        rcases hq1 with ⟨_, h⟩ | ⟨hq_eq, _⟩ | ⟨hq_eq, _⟩
        · exact absurd (congrArg Fin.val h) (by dsimp [t1]; omega)
        · exact hne hq_eq
        · rcases hq2 with ⟨_, h⟩ | ⟨hbn_eq, _⟩ | ⟨hbn_eq, _⟩
          · exact absurd (congrArg Fin.val h) (by dsimp [t1]; omega)
          · rw [hq_eq] at hbn_eq
            exact baseNext_baseNext_ne_self r hbn_eq
          · exact baseNext_ne_self q (hbn_eq.trans hq_eq.symm)
      have hc6 : (ofFacets (insert (cylUpperTri r0 t ht) H5)).IsCollapsible :=
        add_upper H5 r0 hc5 (Finset.Subset.refl _) (h_no_top_horiz_H5 r0 r1 h01)
      let H6 := insert (cylUpperTri r0 t ht) H5
      have hc7 : (ofFacets (insert (cylUpperTri r1 t ht) H6)).IsCollapsible := by
        apply add_upper H6 r1 hc6 (Finset.subset_insert _ _)
        intro γ hγ hsub
        rcases Finset.mem_insert.mp hγ with rfl | hγ5
        · exact h_upper_pair_diff r0 r1 h01.symm hsub
        · exact h_no_top_horiz_H5 r1 r2 h12 γ hγ5 hsub
      let H7 := insert (cylUpperTri r1 t ht) H6
      apply add_upper H7 r2 hc7
        ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
      intro γ hγ hsub
      rcases Finset.mem_insert.mp hγ with rfl | hγ6
      · exact h_upper_pair_diff r1 r2 h12.symm hsub
      rcases Finset.mem_insert.mp hγ6 with rfl | hγ5
      · exact h_upper_pair_diff r0 r2 h20 hsub
      · rw [h_bn_r2] at hsub
        exact h_no_top_horiz_H5 r2 r0 h20 γ hγ5 hsub
    · simp only [ht, ↓reduceDIte]; exact ih

private lemma ofFacets_cylStage_eq_helicalDunceLift {p : ℕ} (hp : 1 ≤ p) :
    ofFacets (cylStageFacets p (3 * p)) = helicalDunceLift p := by
  have hN : 9 ≤ duncePerimeter p := nine_le_duncePerimeter hp
  have h_cyl_tri_in : ∀ (t : Fin (3 * p)) (r : Fin 3),
      cylLowerTri r t.1 t.2 ∈ cylStageFacets p (3 * p) ∧
      cylUpperTri r t.1 t.2 ∈ cylStageFacets p (3 * p) := by
    intro ⟨t, ht⟩ r
    suffices ∀ k : ℕ, t < k → k ≤ 3 * p →
        cylLowerTri r t ht ∈ cylStageFacets p k ∧
        cylUpperTri r t ht ∈ cylStageFacets p k from
      this (3 * p) ht (le_refl _)
    intro k htk hkle
    induction k with
    | zero => omega
    | succ k' ih =>
      have hk'_lt : k' < 3 * p := by omega
      simp only [cylStageFacets, hk'_lt, ↓reduceDIte]
      by_cases hEq : t = k'
      · subst hEq
        let r0 : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩
        rcases fin3_cover r0 r with rfl | rfl | rfl
        · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                   (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                     (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))),
                 Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
        · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                   (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))),
                 Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
        · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                   (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))),
                 Finset.mem_insert_self _ _⟩
      · obtain ⟨hl, hu⟩ := ih (by omega) (by omega)
        exact ⟨mem_insert8 hl, mem_insert8 hu⟩
  have h_disk_tri_in : ∀ i : Fin (duncePerimeter p),
      helicalConeTri i ∈ closedDiskFacets p ∧
      helicalInnerTri i ∈ closedDiskFacets p ∧
      helicalOuterTri i ∈ closedDiskFacets p := by
    intro i
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq]
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
             Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
             Finset.mem_insert_self _ _⟩
    · let d := duncePerimeter p - 1 - i.1
      have hi_recover : (⟨duncePerimeter p - 1 - d, by omega⟩ : Fin (duncePerimeter p)) = i := by
        ext; dsimp [d]; have := i.2; omega
      suffices ∀ k : ℕ, d < k → k ≤ duncePerimeter p - 1 →
          helicalConeTri i ∈ diskStageFacets p k ∧
          helicalInnerTri i ∈ diskStageFacets p k ∧
          helicalOuterTri i ∈ diskStageFacets p k by
        obtain ⟨h1, h2, h3⟩ := this (duncePerimeter p - 1) (by dsimp [d]; omega) (le_refl _)
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h1)),
               Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h2)),
               Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h3))⟩
      intro k hdk hkle
      induction k with
      | zero => omega
      | succ k' ih =>
        have hk'_lt : k' + 1 < duncePerimeter p := by omega
        simp only [diskStageFacets, hk'_lt, ↓reduceDIte]
        by_cases hEq : d = k'
        · subst hEq
          rw [hi_recover]
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
                 Finset.mem_insert_self _ _,
                 Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
        · obtain ⟨h1, h2, h3⟩ := ih (by omega) (by omega)
          exact ⟨mem_insert4 h1, mem_insert4 h2, mem_insert4 h3⟩
  apply ofFacets_eq_of_mutual_cover
  · have h_spine_cover : ∀ k : ℕ, ∀ α ∈ spineStageFacets p k,
        ∃ β ∈ helicalTriangles p, α ⊆ β := by
      intro k; induction k with
      | zero =>
        intro α hα; simp only [spineStageFacets, Finset.mem_singleton] at hα; subst hα
        have ht0 : 0 < 3 * p := by omega
        refine ⟨cylLowerTri 0 0 ht0,
          Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨0, ht0⟩, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, by simp⟩⟩), ?_⟩
        simp [cylLowerTri]
      | succ m ih =>
        intro α hα; simp only [spineStageFacets] at hα
        by_cases hm : m < 3 * p
        · simp only [hm, ↓reduceDIte] at hα
          rcases Finset.mem_insert.mp hα with rfl | hprev
          · let rm : Fin 3 := ⟨m % 3, Nat.mod_lt _ (by decide)⟩
            refine ⟨cylLowerTri rm m hm,
              Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨m, hm⟩, Finset.mem_univ _,
                Finset.mem_biUnion.mpr ⟨rm, Finset.mem_univ _, by simp⟩⟩), ?_⟩
            intro x hx
            simp only [helicalSpineEdge, helicalSpineVert, Finset.mem_insert,
              Finset.mem_singleton] at hx
            simp only [cylLowerTri, Finset.mem_insert, Finset.mem_singleton]
            rcases hx with rfl | rfl
            · left; rfl
            · right; right; congr 1; ext; dsimp [baseNext, rm]; rw [Nat.mod_add_mod]
          · exact ih α hprev
        · simp only [hm, ↓reduceDIte] at hα; exact ih α hα
    have h_tree_cover : ∀ α ∈ treeStageFacets p, ∃ β ∈ helicalTriangles p, α ⊆ β := by
      intro α hα
      let i0 : Fin (duncePerimeter p) := ⟨0, by omega⟩
      have ht0 : 0 < 3 * p := by omega
      rcases Finset.mem_insert.mp hα with rfl | h1
      · refine ⟨helicalConeTri i0,
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _, by simp⟩), ?_⟩
        intro x hx; simp only [helicalConeTri, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · right; left; rfl
        · left; rfl
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · refine ⟨helicalInnerTri i0,
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _, by simp⟩), ?_⟩
        have hs0 : helicalStation p i0 = .cyl 0 ⟨0, by omega⟩ := by
          unfold helicalStation dunceBoundaryPos dunceBoundaryRaw helicalHeight; simp [i0]
        intro x hx; simp only [helicalInnerTri, hs0, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · left; rfl
        · right; left; rfl
      rcases Finset.mem_insert.mp h2 with rfl | h3
      · refine ⟨cylLowerTri 1 0 ht0,
          Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨0, ht0⟩, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, by simp⟩⟩), ?_⟩
        intro x hx; simp only [cylLowerTri, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · right; left; rfl
        · left; rfl
      rcases Finset.mem_insert.mp h3 with rfl | hsp
      · refine ⟨cylLowerTri 2 0 ht0,
          Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨0, ht0⟩, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨2, Finset.mem_univ _, by simp⟩⟩), ?_⟩
        intro x hx; simp only [cylLowerTri, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · right; left; rfl
        · left; rfl
      · exact h_spine_cover (3 * p) α hsp
    have h_disk_cover : ∀ d : ℕ, ∀ α ∈ diskStageFacets p d,
        ∃ β ∈ helicalTriangles p, α ⊆ β := by
      intro d; induction d with
      | zero => exact h_tree_cover
      | succ d' ih =>
        intro α hα; simp only [diskStageFacets] at hα
        by_cases hd' : d' + 1 < duncePerimeter p
        · simp only [hd', ↓reduceDIte] at hα
          let i : Fin (duncePerimeter p) := ⟨duncePerimeter p - 1 - d', by omega⟩
          rcases Finset.mem_insert.mp hα with rfl | h1
          · exact ⟨helicalInnerTri i, Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩), Finset.Subset.refl _⟩
          rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact ⟨helicalOuterTri i, Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩), Finset.Subset.refl _⟩
          rcases Finset.mem_insert.mp h2 with rfl | h3
          · exact ⟨helicalConeTri i, Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩), Finset.Subset.refl _⟩
          rcases Finset.mem_insert.mp h3 with rfl | hprev
          · refine ⟨helicalConeTri i, Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩), ?_⟩
            intro x hx; simp only [helicalConeTri, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · left; rfl
            · right; left; rfl
          · exact ih α hprev
        · simp only [hd', ↓reduceDIte] at hα; exact ih α hα
    have h_closed_cover : ∀ α ∈ closedDiskFacets p, ∃ β ∈ helicalTriangles p, α ⊆ β := by
      intro α hα
      let i0 : Fin (duncePerimeter p) := ⟨0, by omega⟩
      rcases Finset.mem_insert.mp hα with rfl | h1
      · exact ⟨helicalOuterTri i0, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _, by simp⟩), Finset.Subset.refl _⟩
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact ⟨helicalInnerTri i0, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _, by simp⟩), Finset.Subset.refl _⟩
      rcases Finset.mem_insert.mp h2 with rfl | hprev
      · exact ⟨helicalConeTri i0, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _, by simp⟩), Finset.Subset.refl _⟩
      · exact h_disk_cover _ α hprev
    suffices ∀ k : ℕ, ∀ α ∈ cylStageFacets p k, ∃ β ∈ helicalTriangles p, α ⊆ β from
      this (3 * p)
    intro k; induction k with
    | zero => exact h_closed_cover
    | succ t ih =>
      intro α hα; simp only [cylStageFacets] at hα
      by_cases ht : t < 3 * p
      · simp only [ht, ↓reduceDIte] at hα
        let r0 : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩
        let r1 : Fin 3 := baseNext r0
        let r2 : Fin 3 := baseNext r1
        have h_bn_r2 : baseNext r2 = r0 := baseNext_three r0
        have h_mem_low : ∀ r : Fin 3, cylLowerTri r t ht ∈ helicalTriangles p := fun r =>
          Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, by simp⟩⟩)
        have h_mem_up : ∀ r : Fin 3, cylUpperTri r t ht ∈ helicalTriangles p := fun r =>
          Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, by simp⟩⟩)
        rcases Finset.mem_insert.mp hα with rfl | h1
        · exact ⟨_, h_mem_up r2, Finset.Subset.refl _⟩
        rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact ⟨_, h_mem_up r1, Finset.Subset.refl _⟩
        rcases Finset.mem_insert.mp h2 with rfl | h3
        · exact ⟨_, h_mem_up r0, Finset.Subset.refl _⟩
        rcases Finset.mem_insert.mp h3 with rfl | h4
        · exact ⟨_, h_mem_low r2, Finset.Subset.refl _⟩
        rcases Finset.mem_insert.mp h4 with rfl | h5
        · exact ⟨_, h_mem_low r1, Finset.Subset.refl _⟩
        rcases Finset.mem_insert.mp h5 with rfl | h6
        · exact ⟨_, h_mem_low r0, Finset.Subset.refl _⟩
        rcases Finset.mem_insert.mp h6 with rfl | h7
        · refine ⟨cylLowerTri r2 t ht, h_mem_low r2, ?_⟩
          intro x hx; simp only [cylLowerTri, h_bn_r2, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · left; rfl
          · right; right; rfl
        rcases Finset.mem_insert.mp h7 with rfl | hprev
        · refine ⟨cylLowerTri r1 t ht, h_mem_low r1, ?_⟩
          intro x hx; simp only [cylLowerTri, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · left; rfl
          · right; right; rfl
        · exact ih α hprev
      · simp only [ht, ↓reduceDIte] at hα; exact ih α hα
  · intro β hβ
    rcases Finset.mem_union.mp hβ with hcyl | hdisk
    · obtain ⟨t, _, htr⟩ := Finset.mem_biUnion.mp hcyl
      obtain ⟨r, _, hβr⟩ := Finset.mem_biUnion.mp htr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hβr
      rcases hβr with rfl | rfl
      · exact ⟨_, (h_cyl_tri_in t r).1, Finset.Subset.refl _⟩
      · exact ⟨_, (h_cyl_tri_in t r).2, Finset.Subset.refl _⟩
    · obtain ⟨i, _, hβi⟩ := Finset.mem_biUnion.mp hdisk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hβi
      rcases hβi with rfl | rfl | rfl
      · exact ⟨_, closedDisk_subset_cylStage p (3 * p) (h_disk_tri_in i).1, Finset.Subset.refl _⟩
      · exact ⟨_, closedDisk_subset_cylStage p (3 * p) (h_disk_tri_in i).2.1, Finset.Subset.refl _⟩
      · exact ⟨_, closedDisk_subset_cylStage p (3 * p) (h_disk_tri_in i).2.2, Finset.Subset.refl _⟩

/-- **Constructive `p`-Turn Helical Collapse Theorem (`p ≥ 1`)**:
for every `p ≥ 1`, the `p`-turn helical cylinder lift `helicalDunceLift p`
(which projects simplicially onto the non-collapsible `(p + 1, p)`-Dunce complex
`dunceComplex p`) is simplicially collapsible to a single vertex. -/
theorem isCollapsible_helicalDunceLift {p : ℕ} (hp : 1 ≤ p) :
    (helicalDunceLift p).IsCollapsible := by
  rw [← ofFacets_cylStage_eq_helicalDunceLift hp]
  exact isCollapsible_cylStage hp (3 * p)

end HelicalDunceLift

end TruthMines.ZeemanCollapsibilityConjecture
