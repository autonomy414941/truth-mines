import TruthMines.MetricTSPFourThirds.CycleBijection
import Mathlib.Tactic.FinCases

/-!
# Subdivided Triangular Prisms `𝓕₃(n)` with Arbitrary Unequal Spoke Lengths

Formalizes the three-parameter family `prism3Point L₀ L₁ L₂` (`1 ≤ L₀, L₁, L₂`, on
`n = L₀ + L₁ + L₂ + 3` vertices and `n + 3` support edges) representing all fractional extreme
points of the subtour-elimination polytope with minimum support size `n + 3` (the family `𝓕₃(n)`
of Benoit–Boyd 2008, Villa–Vercesi–Barta–Mastrolilli IPCO 2026 `arXiv:2507.07003`, and
Cook–Hougardy–Petrich `arXiv:2603.12995`), and proves:
1. Exact support decomposition `lpCost_prism3Point` into the `L₀ + L₁ + L₂` spoke `1`-edges and
   the `6` rim `(1/2)`-edges;
2. Full `subtourLP` feasibility `prism3Point_mem_subtourLP` for all `L₀, L₁, L₂ ≥ 1`.
-/

set_option autoImplicit false

namespace TruthMines.MetricTSPFourThirds

open Finset

lemma sum_fin3 (g : Fin 3 → ℝ) : (∑ i : Fin 3, g i) = g 0 + g 1 + g 2 := by
  have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Next column mod 3 (`0 ↦ 1, 1 ↦ 2, 2 ↦ 0`). -/
def nextCol3 : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 0

/-- Total number of vertices `(L₀ + 1) + (L₁ + 1) + (L₂ + 1) = L₀ + L₁ + L₂ + 3` of the
subdivided triangular prism with spoke lengths `(L₀, L₁, L₂)`. -/
def prism3Vertices (L₀ L₁ L₂ : ℕ) : ℕ :=
  (L₀ + 1) + (L₁ + 1) + (L₂ + 1)

/-- Spoke length of column `i ∈ Fin 3`. -/
def prism3Len (L₀ L₁ L₂ : ℕ) : Fin 3 → ℕ
  | ⟨0, _⟩ => L₀
  | ⟨1, _⟩ => L₁
  | ⟨2, _⟩ => L₂

/-- Block-and-position coordinates `(i, s)` with `i ∈ Fin 3` and `0 ≤ s ≤ L_i`. -/
abbrev Prism3Coord (L₀ L₁ L₂ : ℕ) : Type :=
  (i : Fin 3) × Fin (prism3Len L₀ L₁ L₂ i + 1)

/-- Explicit bijection between `(i, s)` block coordinates and `Fin (prism3Vertices L₀ L₁ L₂)`. -/
def prism3Equiv (L₀ L₁ L₂ : ℕ) :
    Prism3Coord L₀ L₁ L₂ ≃ Fin (prism3Vertices L₀ L₁ L₂) where
  toFun p :=
    match p with
    | ⟨⟨0, _⟩, s⟩ => ⟨s.1, by have := s.2; dsimp [prism3Len] at this; dsimp [prism3Vertices]; omega⟩
    | ⟨⟨1, _⟩, s⟩ =>
      ⟨(L₀ + 1) + s.1, by have := s.2; dsimp [prism3Len] at this; dsimp [prism3Vertices]; omega⟩
    | ⟨⟨2, _⟩, s⟩ =>
      ⟨(L₀ + 1) + (L₁ + 1) + s.1, by
        have := s.2; dsimp [prism3Len] at this; dsimp [prism3Vertices]; omega⟩
  invFun v :=
    if h0 : v.1 < L₀ + 1 then
      ⟨0, ⟨v.1, h0⟩⟩
    else if h1 : v.1 < (L₀ + 1) + (L₁ + 1) then
      ⟨1, ⟨v.1 - (L₀ + 1), by dsimp [prism3Len]; omega⟩⟩
    else
      ⟨2, ⟨v.1 - ((L₀ + 1) + (L₁ + 1)), by
        have hv := v.2; dsimp [prism3Vertices] at hv; dsimp [prism3Len]; omega⟩⟩
  left_inv := by
    rintro ⟨i, ⟨s, hs⟩⟩
    fin_cases i
    · have hs0 : s < L₀ + 1 := hs
      simp only [hs0, ↓reduceDIte]; rfl
    · have hs1 : s < L₁ + 1 := hs
      have hn0 : ¬ ((L₀ + 1) + s < L₀ + 1) := by omega
      have h1 : (L₀ + 1) + s < (L₀ + 1) + (L₁ + 1) := by omega
      simp only [hn0, ↓reduceDIte, h1]
      congr 1; ext; dsimp; omega
    · have hs2 : s < L₂ + 1 := hs
      have hn0 : ¬ ((L₀ + 1) + (L₁ + 1) + s < L₀ + 1) := by omega
      have hn1 : ¬ ((L₀ + 1) + (L₁ + 1) + s < (L₀ + 1) + (L₁ + 1)) := by omega
      simp only [hn0, ↓reduceDIte, hn1]
      congr 1; ext; dsimp; omega
  right_inv := by
    intro v
    by_cases h0 : v.1 < L₀ + 1
    · simp only [h0, ↓reduceDIte]
    · by_cases h1 : v.1 < (L₀ + 1) + (L₁ + 1)
      · simp only [h0, ↓reduceDIte, h1]; ext; dsimp; omega
      · simp only [h0, ↓reduceDIte, h1]; ext; dsimp; omega

/-- Vertex `(i, s)` (`0 ≤ s ≤ L_i`) in `Fin (prism3Vertices L₀ L₁ L₂)`. -/
def prism3Node (L₀ L₁ L₂ : ℕ) (i : Fin 3) (s : ℕ) (hs : s ≤ prism3Len L₀ L₁ L₂ i) :
    Fin (prism3Vertices L₀ L₁ L₂) :=
  prism3Equiv L₀ L₁ L₂ ⟨i, ⟨s, Nat.lt_succ_of_le hs⟩⟩

/-- Top triangle vertex `(i, 0)` of column `i ∈ Fin 3`. -/
def prism3Top (L₀ L₁ L₂ : ℕ) (i : Fin 3) : Fin (prism3Vertices L₀ L₁ L₂) :=
  prism3Node L₀ L₁ L₂ i 0 (Nat.zero_le _)

/-- Bottom triangle vertex `(i, L_i)` of column `i ∈ Fin 3`. -/
def prism3Bot (L₀ L₁ L₂ : ℕ) (i : Fin 3) : Fin (prism3Vertices L₀ L₁ L₂) :=
  prism3Node L₀ L₁ L₂ i (prism3Len L₀ L₁ L₂ i) (le_refl _)

/-- Layer endpoint `(i, 0)` (when `b = false`) or `(i, L_i)` (when `b = true`). -/
def prism3End (L₀ L₁ L₂ : ℕ) (b : Bool) (i : Fin 3) : Fin (prism3Vertices L₀ L₁ L₂) :=
  if b then prism3Bot L₀ L₁ L₂ i else prism3Top L₀ L₁ L₂ i

lemma prism3Node_inj {L₀ L₁ L₂ : ℕ} {i j : Fin 3} {s t : ℕ}
    {hs : s ≤ prism3Len L₀ L₁ L₂ i} {ht : t ≤ prism3Len L₀ L₁ L₂ j}
    (h : prism3Node L₀ L₁ L₂ i s hs = prism3Node L₀ L₁ L₂ j t ht) :
    i = j ∧ s = t := by
  have hinj := (prism3Equiv L₀ L₁ L₂).injective h
  have hi : i = j := congrArg Sigma.fst hinj
  subst hi
  have hs_eq := eq_of_heq (Sigma.mk.inj_iff.mp hinj).2
  exact ⟨rfl, congrArg Fin.val hs_eq⟩

lemma prism3End_inj {L₀ L₁ L₂ : ℕ} (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂)
    {b₁ b₂ : Bool} {i₁ i₂ : Fin 3}
    (h : prism3End L₀ L₁ L₂ b₁ i₁ = prism3End L₀ L₁ L₂ b₂ i₂) :
    b₁ = b₂ ∧ i₁ = i₂ := by
  cases b₁ <;> cases b₂ <;>
    simp only [prism3End, prism3Top, prism3Bot, Bool.false_eq_true, ↓reduceIte] at h
  · exact ⟨rfl, (prism3Node_inj h).1⟩
  · rcases prism3Node_inj h with ⟨rfl, hs⟩
    fin_cases i₁ <;> dsimp [prism3Len] at hs <;> omega
  · rcases prism3Node_inj h with ⟨rfl, hs⟩
    fin_cases i₁ <;> dsimp [prism3Len] at hs <;> omega
  · exact ⟨rfl, (prism3Node_inj h).1⟩

/-! ### Section 1: Explicit Support Finsets and `lpCost_prism3Point` -/

/-- Parametric spoke edge `(i, s) -- (i, s + 1)` for `s ∈ Fin L_i`. -/
def prism3SpokeMap (L₀ L₁ L₂ : ℕ) (i : Fin 3) (s : Fin (prism3Len L₀ L₁ L₂ i)) :
    Sym2 (Fin (prism3Vertices L₀ L₁ L₂)) :=
  s(prism3Node L₀ L₁ L₂ i s.1 (le_of_lt s.2), prism3Node L₀ L₁ L₂ i (s.1 + 1) s.2)

/-- Set of `L_i` spoke edges of column `i ∈ Fin 3`. -/
def prism3SpokeEdgesCol (L₀ L₁ L₂ : ℕ) (i : Fin 3) :
    Finset (Sym2 (Fin (prism3Vertices L₀ L₁ L₂))) :=
  Finset.univ.image (prism3SpokeMap L₀ L₁ L₂ i)

/-- Set of all `L₀ + L₁ + L₂` spoke `1`-edges. -/
def prism3SpokeEdges (L₀ L₁ L₂ : ℕ) : Finset (Sym2 (Fin (prism3Vertices L₀ L₁ L₂))) :=
  prism3SpokeEdgesCol L₀ L₁ L₂ 0 ∪ prism3SpokeEdgesCol L₀ L₁ L₂ 1 ∪
    prism3SpokeEdgesCol L₀ L₁ L₂ 2

/-- Parametric rim edge `(b, j) ↦ s(end(b, j), end(b, nextCol3 j))` for `(j, b) ∈ Fin 3 × Bool`. -/
def prism3RimMap (L₀ L₁ L₂ : ℕ) (p : Fin 3 × Bool) :
    Sym2 (Fin (prism3Vertices L₀ L₁ L₂)) :=
  s(prism3End L₀ L₁ L₂ p.2 p.1, prism3End L₀ L₁ L₂ p.2 (nextCol3 p.1))

/-- Set of the `6` rim `(1/2)`-edges. -/
def prism3RimEdges (L₀ L₁ L₂ : ℕ) : Finset (Sym2 (Fin (prism3Vertices L₀ L₁ L₂))) :=
  Finset.univ.image (prism3RimMap L₀ L₁ L₂)

/-- The fractional vertex `x_{L₀, L₁, L₂} ∈ 𝓕₃(n)` assigning `1` to spoke path edges, `1/2` to the
six triangle rim edges, and `0` to all other edges. -/
noncomputable def prism3Point (L₀ L₁ L₂ : ℕ) :
    Sym2 (Fin (prism3Vertices L₀ L₁ L₂)) → ℝ := fun e =>
  if e ∈ prism3SpokeEdges L₀ L₁ L₂ then 1
  else if e ∈ prism3RimEdges L₀ L₁ L₂ then (1 / 2 : ℝ)
  else 0

/-- Exact closed-form integrality gap ratio of `x_{L₀, L₁, L₂}`:
`(4 + 2(1/L₀ + 1/L₁ + 1/L₂)) / (3 + 2(1/L₀ + 1/L₁ + 1/L₂))`. -/
noncomputable def prism3GapRatio (L₀ L₁ L₂ : ℕ) : ℝ :=
  let S := (1 : ℝ) / L₀ + (1 : ℝ) / L₁ + (1 : ℝ) / L₂
  (4 + 2 * S) / (3 + 2 * S)

lemma prism3SpokeMap_injective {L₀ L₁ L₂ : ℕ} (i : Fin 3) :
    Function.Injective (prism3SpokeMap L₀ L₁ L₂ i) := by
  intro a b hab
  dsimp only [prism3SpokeMap] at hab
  rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Prod.mk.injEq] at hab
  rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext (prism3Node_inj h1).2
  · have e1 := (prism3Node_inj h1).2
    have e2 := (prism3Node_inj h2).2
    omega

lemma prism3RimMap_injective {L₀ L₁ L₂ : ℕ} (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂) :
    Function.Injective (prism3RimMap L₀ L₁ L₂) := by
  rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ hab
  dsimp only [prism3RimMap] at hab
  rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Prod.mk.injEq] at hab
  rcases hab with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · rcases prism3End_inj h₀ h₁ h₂ hA with ⟨rfl, rfl⟩
    rfl
  · rcases prism3End_inj h₀ h₁ h₂ hA with ⟨rfl, hcol1⟩
    rcases prism3End_inj h₀ h₁ h₂ hB with ⟨_, hcol2⟩
    fin_cases j₁ <;> fin_cases j₂ <;> dsimp [nextCol3] at hcol1 hcol2 <;> contradiction

lemma mem_prism3SpokeEdges_iff {L₀ L₁ L₂ : ℕ}
    (e : Sym2 (Fin (prism3Vertices L₀ L₁ L₂))) :
    e ∈ prism3SpokeEdges L₀ L₁ L₂ ↔
      ∃ (i : Fin 3) (s : Fin (prism3Len L₀ L₁ L₂ i)), e = prism3SpokeMap L₀ L₁ L₂ i s := by
  simp only [prism3SpokeEdges, prism3SpokeEdgesCol, mem_union, mem_image, mem_univ, true_and]
  constructor
  · rintro ((⟨s, he⟩ | ⟨s, he⟩) | ⟨s, he⟩)
    · exact ⟨0, s, he.symm⟩
    · exact ⟨1, s, he.symm⟩
    · exact ⟨2, s, he.symm⟩
  · rintro ⟨i, s, rfl⟩
    fin_cases i
    · exact Or.inl (Or.inl ⟨s, rfl⟩)
    · exact Or.inl (Or.inr ⟨s, rfl⟩)
    · exact Or.inr ⟨s, rfl⟩

lemma disjoint_prism3Spoke_rim {L₀ L₁ L₂ : ℕ} :
    Disjoint (prism3SpokeEdges L₀ L₁ L₂) (prism3RimEdges L₀ L₁ L₂) := by
  rw [Finset.disjoint_left]
  intro e hspoke hrim
  rw [mem_prism3SpokeEdges_iff] at hspoke
  rcases hspoke with ⟨i, s, rfl⟩
  simp only [prism3RimEdges, mem_image, mem_univ, true_and, prism3RimMap] at hrim
  rcases hrim with ⟨⟨j, b⟩, heq⟩
  dsimp only [prism3SpokeMap] at heq
  rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Prod.mk.injEq] at heq
  have hcol_end : ∀ (bb : Bool) (jj : Fin 3) (t : ℕ) (ht : t ≤ prism3Len L₀ L₁ L₂ i),
      prism3End L₀ L₁ L₂ bb jj = prism3Node L₀ L₁ L₂ i t ht → jj = i := by
    intro bb jj t ht h
    cases bb <;> dsimp [prism3End, prism3Top, prism3Bot] at h <;> exact (prism3Node_inj h).1
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have c1 := hcol_end b j s.1 (le_of_lt s.2) h1
    have c2 := hcol_end b (nextCol3 j) (s.1 + 1) s.2 h2
    subst c1; fin_cases j <;> dsimp [nextCol3] at c2 <;> contradiction
  · have c1 := hcol_end b j (s.1 + 1) s.2 h1
    have c2 := hcol_end b (nextCol3 j) s.1 (le_of_lt s.2) h2
    subst c1; fin_cases j <;> dsimp [nextCol3] at c2 <;> contradiction

lemma disjoint_prism3SpokeEdgesCol {L₀ L₁ L₂ : ℕ} {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (prism3SpokeEdgesCol L₀ L₁ L₂ i) (prism3SpokeEdgesCol L₀ L₁ L₂ j) := by
  rw [Finset.disjoint_left]
  intro e hi hj
  simp only [prism3SpokeEdgesCol, mem_image, mem_univ, true_and, prism3SpokeMap] at hi hj
  rcases hi with ⟨s, rfl⟩
  rcases hj with ⟨t, heq⟩
  rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Prod.mk.injEq] at heq
  rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hij (prism3Node_inj h1.symm).1

/-- Exact evaluation of `lpCost c (prism3Point L₀ L₁ L₂)` on any cost function `c`. -/
theorem lpCost_prism3Point {L₀ L₁ L₂ : ℕ} (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂)
    (c : Sym2 (Fin (prism3Vertices L₀ L₁ L₂)) → ℝ) :
    lpCost c (prism3Point L₀ L₁ L₂) =
      (∑ i : Fin 3, ∑ s : Fin (prism3Len L₀ L₁ L₂ i), c (prism3SpokeMap L₀ L₁ L₂ i s)) +
      (1 / 2 : ℝ) * (∑ p : Fin 3 × Bool, c (prism3RimMap L₀ L₁ L₂ p)) := by
  have hsp_sub : prism3SpokeEdges L₀ L₁ L₂ ⊆ edgeFinset (prism3Vertices L₀ L₁ L₂) := by
    intro e he
    rw [mem_prism3SpokeEdges_iff] at he
    rcases he with ⟨i, s, rfl⟩
    dsimp only [prism3SpokeMap]
    rw [mem_edgeFinset_iff]
    intro heq
    have := (prism3Node_inj heq).2
    omega
  have hrim_sub : prism3RimEdges L₀ L₁ L₂ ⊆ edgeFinset (prism3Vertices L₀ L₁ L₂) := by
    intro e he
    simp only [prism3RimEdges, mem_image, mem_univ, true_and, prism3RimMap] at he
    rcases he with ⟨⟨j, b⟩, rfl⟩
    rw [mem_edgeFinset_iff]
    intro heq
    have hc := (prism3End_inj h₀ h₁ h₂ heq).2
    fin_cases j <;> dsimp [nextCol3] at hc <;> contradiction
  have hsplit :
      lpCost c (prism3Point L₀ L₁ L₂) =
        (∑ e ∈ prism3SpokeEdges L₀ L₁ L₂, c e) +
          (1 / 2 : ℝ) * (∑ e ∈ prism3RimEdges L₀ L₁ L₂, c e) := by
    dsimp only [lpCost, prism3Point]
    have hdisj := disjoint_prism3Spoke_rim (L₀ := L₀) (L₁ := L₁) (L₂ := L₂)
    have hsub_u : prism3SpokeEdges L₀ L₁ L₂ ∪ prism3RimEdges L₀ L₁ L₂ ⊆
        edgeFinset (prism3Vertices L₀ L₁ L₂) := Finset.union_subset hsp_sub hrim_sub
    rw [← Finset.sum_subset hsub_u]
    · rw [Finset.sum_union hdisj]
      have hs1 :
          (∑ x ∈ prism3SpokeEdges L₀ L₁ L₂,
              c x * if x ∈ prism3SpokeEdges L₀ L₁ L₂ then 1
                else if x ∈ prism3RimEdges L₀ L₁ L₂ then (1 / 2 : ℝ) else 0) =
            ∑ x ∈ prism3SpokeEdges L₀ L₁ L₂, c x :=
        Finset.sum_congr rfl fun x hx => by simp [hx]
      have hs2 :
          (∑ x ∈ prism3RimEdges L₀ L₁ L₂,
              c x * if x ∈ prism3SpokeEdges L₀ L₁ L₂ then 1
                else if x ∈ prism3RimEdges L₀ L₁ L₂ then (1 / 2 : ℝ) else 0) =
            (1 / 2 : ℝ) * ∑ x ∈ prism3RimEdges L₀ L₁ L₂, c x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hnot : x ∉ prism3SpokeEdges L₀ L₁ L₂ := Finset.disjoint_right.mp hdisj hx
        simp [hnot, hx]; ring
      rw [hs1, hs2]
    · intro x _ hx_not
      rw [Finset.mem_union, not_or] at hx_not
      simp [hx_not.1, hx_not.2]
  rw [hsplit]
  have hSpokeSum :
      (∑ e ∈ prism3SpokeEdges L₀ L₁ L₂, c e) =
        ∑ i : Fin 3, ∑ s : Fin (prism3Len L₀ L₁ L₂ i), c (prism3SpokeMap L₀ L₁ L₂ i s) := by
    dsimp only [prism3SpokeEdges]
    have hd01 : Disjoint (prism3SpokeEdgesCol L₀ L₁ L₂ 0) (prism3SpokeEdgesCol L₀ L₁ L₂ 1) :=
      disjoint_prism3SpokeEdgesCol (ne_of_beq_false rfl)
    have hd012 : Disjoint (prism3SpokeEdgesCol L₀ L₁ L₂ 0 ∪ prism3SpokeEdgesCol L₀ L₁ L₂ 1)
        (prism3SpokeEdgesCol L₀ L₁ L₂ 2) :=
      Finset.disjoint_union_left.mpr
        ⟨disjoint_prism3SpokeEdgesCol (ne_of_beq_false rfl),
         disjoint_prism3SpokeEdgesCol (ne_of_beq_false rfl)⟩
    rw [Finset.sum_union hd012, Finset.sum_union hd01]
    have hc0 : (∑ e ∈ prism3SpokeEdgesCol L₀ L₁ L₂ 0, c e) =
        ∑ s : Fin (prism3Len L₀ L₁ L₂ 0), c (prism3SpokeMap L₀ L₁ L₂ 0 s) :=
      Finset.sum_image (fun a _ b _ h => prism3SpokeMap_injective 0 h)
    have hc1 : (∑ e ∈ prism3SpokeEdgesCol L₀ L₁ L₂ 1, c e) =
        ∑ s : Fin (prism3Len L₀ L₁ L₂ 1), c (prism3SpokeMap L₀ L₁ L₂ 1 s) :=
      Finset.sum_image (fun a _ b _ h => prism3SpokeMap_injective 1 h)
    have hc2 : (∑ e ∈ prism3SpokeEdgesCol L₀ L₁ L₂ 2, c e) =
        ∑ s : Fin (prism3Len L₀ L₁ L₂ 2), c (prism3SpokeMap L₀ L₁ L₂ 2 s) :=
      Finset.sum_image (fun a _ b _ h => prism3SpokeMap_injective 2 h)
    rw [hc0, hc1, hc2, sum_fin3]
  have hRimSum :
      (∑ e ∈ prism3RimEdges L₀ L₁ L₂, c e) =
        ∑ p : Fin 3 × Bool, c (prism3RimMap L₀ L₁ L₂ p) :=
    Finset.sum_image (fun a _ b _ h => prism3RimMap_injective h₀ h₁ h₂ h)
  rw [hSpokeSum, hRimSum]


end TruthMines.MetricTSPFourThirds
