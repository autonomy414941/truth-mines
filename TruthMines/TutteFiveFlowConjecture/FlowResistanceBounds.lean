import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TruthMines.TutteFiveFlowConjecture.Defs
import TruthMines.TutteFiveFlowConjecture.KleinFourFlow

/-!
# Flow-Resistance Upper Bounds on Weak Oddness and Low-Flow-Resistance Oddness

Establishes the universal upper-bound half of the flow-resistance phase transition for loopless
cubic graphs (resolving Fiol–Mazzuoccolo–Steffen 2018 Problem 5.9 for `(r_f, ω')` and for
`r_f ≤ 2` vs. `ω`):

1. **Universal Linear Weak-Oddness Bound (`weakOddness_le_two_mul_flowResistance`)**:
   for every finite loopless cubic graph `G`, `ω'(G) ≤ 2 * r_f(G)`.
2. **Low-Flow-Resistance Oddness Collapse (`oddness_le_two_of_flowResistance_le_one`,
   `oddness_le_four_of_flowResistance_le_two`)**:
   for every finite loopless cubic graph `G`,
   - `r_f(G) ≤ 1 → ω(G) ≤ 2`, and
   - `r_f(G) ≤ 2 → ω(G) ≤ 4`.
   Combined with `FlowResistanceSnarkFamily.lean` (where `r_f(G_b) = 3` allows `ω(G_b) ≥ b → ∞`),
   `r_f = 2 → 3` is the exact threshold at which oddness `ω(G)` ceases to be bounded by flow
   resistance `r_f(G)`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Finite Klein-Four Group (`ZMod 2 × ZMod 2`) Identities -/

/-- Automorphism of `ZMod 2 × ZMod 2` transposing two distinct nonzero elements `a` and `b` while
fixing `0` and `a + b`. -/
def kleinSwap (a b x : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  if x = a then b else if x = b then a else x

private lemma klein_add_self : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide

private lemma klein_other_nonzero :
    ∀ c : ZMod 2 × ZMod 2, c ≠ 0 → ∃ c₁ : ZMod 2 × ZMod 2, c₁ ≠ 0 ∧ c₁ ≠ c := by decide

private lemma klein_third_nonzero :
    ∀ a b : ZMod 2 × ZMod 2, a ≠ 0 → b ≠ 0 → a ≠ b →
      (a + b) ≠ 0 ∧ (a + b) ≠ a ∧ (a + b) ≠ b := by decide

private lemma kleinSwap_add :
    ∀ a b : ZMod 2 × ZMod 2, a ≠ 0 → b ≠ 0 →
      ∀ x y : ZMod 2 × ZMod 2,
        kleinSwap a b (x + y) = kleinSwap a b x + kleinSwap a b y := by decide

private lemma kleinSwap_zero :
    ∀ a b : ZMod 2 × ZMod 2, a ≠ 0 → b ≠ 0 → kleinSwap a b 0 = 0 := by decide

private lemma kleinSwap_eq_zero_iff :
    ∀ a b : ZMod 2 × ZMod 2, a ≠ 0 → b ≠ 0 →
      ∀ x : ZMod 2 × ZMod 2, kleinSwap a b x = 0 ↔ x = 0 := by decide

private lemma kleinSwap_fix :
    ∀ a b x : ZMod 2 × ZMod 2, x ≠ a → x ≠ b → kleinSwap a b x = x := by decide

/-! ### Local Vertex Structure of Klein-Four Circulations on Loopless Cubic Graphs -/

/-- Vertex support `V(Z)` of an edge subset `Z ⊆ E`: all endpoints of edges in `Z`. -/
def edgeEndpoints {V E : Type} [DecidableEq V]
    (G : OrientedGraph V E) (Z : Finset E) : Finset V :=
  Z.biUnion (fun e => ({G.src e, G.dst e} : Finset V))

lemma card_edgeEndpoints_le_two_mul {V E : Type} [DecidableEq V]
    (G : OrientedGraph V E) (Z : Finset E) :
    (edgeEndpoints G Z).card ≤ 2 * Z.card := by
  calc
    (edgeEndpoints G Z).card ≤ ∑ e ∈ Z, ({G.src e, G.dst e} : Finset V).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ Z, 2 := by
      refine Finset.sum_le_sum fun e _ => ?_
      exact (Finset.card_insert_le _ _).trans (by simp)
    _ = 2 * Z.card := by simp [mul_comm]

lemma mem_edgeEndpoints_iff {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (Z : Finset E) (v : V) :
    v ∈ edgeEndpoints G Z ↔ (incidentEdges G v ∩ Z).Nonempty := by
  simp only [edgeEndpoints, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
    Finset.Nonempty, Finset.mem_inter, incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, he, rfl | rfl⟩
    · exact ⟨e, Or.inr rfl, he⟩
    · exact ⟨e, Or.inl rfl, he⟩
  · rintro ⟨e, rfl | rfl, he⟩
    · exact ⟨e, he, Or.inr rfl⟩
    · exact ⟨e, he, Or.inl rfl⟩

/-- On any loopless graph, a `(ZMod 2 × ZMod 2)`-circulation sums to `0` over `incidentEdges G v`
at every vertex `v`. -/
lemma sum_incidentEdges_klein_eq_zero {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ) (v : V) :
    ∑ e ∈ incidentEdges G v, φ e = 0 := by
  have hdisj :
      Disjoint (Finset.univ.filter (fun e => G.dst e = v))
        (Finset.univ.filter (fun e => G.src e = v)) := by
    rw [Finset.disjoint_filter]
    intro e _ hd hs
    exact hloop e (hs.trans hd.symm)
  have hunion :
      (Finset.univ.filter (fun e => G.dst e = v)) ∪
      (Finset.univ.filter (fun e => G.src e = v)) = incidentEdges G v := by
    ext e; simp [incidentEdges]
  rw [← hunion, Finset.sum_union hdisj, hφ v]
  exact klein_add_self _

/-- Color fiber `{e ∈ E : φ e = c}` of a Klein-four edge valuation. -/
def colorEdges {E : Type} [Fintype E] (φ : E → ZMod 2 × ZMod 2) (c : ZMod 2 × ZMod 2) :
    Finset E :=
  Finset.univ.filter (fun e => φ e = c)

/-- Pair-color Kempe subgraph `{e ∈ E : φ e = a ∨ φ e = b}`. -/
def kempeEdges {E : Type} [Fintype E] (φ : E → ZMod 2 × ZMod 2) (a b : ZMod 2 × ZMod 2) :
    Finset E :=
  Finset.univ.filter (fun e => φ e = a ∨ φ e = b)

/-- Count how many of `(x, y, z)` satisfy a Boolean predicate `P`. -/
def tripleCount (P : ZMod 2 × ZMod 2 → Bool) (x y z : ZMod 2 × ZMod 2) : ℕ :=
  (if P x then 1 else 0) + (if P y then 1 else 0) + (if P z then 1 else 0)

/-- Nonzero partner color at a vertex with `(x + y + z = 0)` and at least two nonzero values. -/
def vertexPartnerColor (x y _z : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  if x = 0 then y else x

private lemma tripleCount_kempe_even :
    ∀ a b x y z : ZMod 2 × ZMod 2,
      a ≠ 0 → b ≠ 0 → a ≠ b → x + y + z = 0 →
      tripleCount (fun w => decide (w = a ∨ w = b)) x y z = 0 ∨
      tripleCount (fun w => decide (w = a ∨ w = b)) x y z = 2 := by decide

private lemma tripleCount_zero_cases :
    ∀ x y z : ZMod 2 × ZMod 2,
      x + y + z = 0 →
      tripleCount (fun w => decide (w = 0)) x y z = 0 ∨
      tripleCount (fun w => decide (w = 0)) x y z = 1 ∨
      tripleCount (fun w => decide (w = 0)) x y z = 3 := by decide

private lemma tripleCount_color_of_no_zero :
    ∀ c x y z : ZMod 2 × ZMod 2,
      c ≠ 0 → x + y + z = 0 →
      tripleCount (fun w => decide (w = 0)) x y z = 0 →
      tripleCount (fun w => decide (w = c)) x y z = 1 := by decide

private lemma tripleCount_partner_of_one_zero :
    ∀ x y z : ZMod 2 × ZMod 2,
      x + y + z = 0 →
      tripleCount (fun w => decide (w = 0)) x y z = 1 →
      vertexPartnerColor x y z ≠ 0 ∧
      tripleCount (fun w => decide (w = vertexPartnerColor x y z)) x y z = 2 ∧
      ∀ c : ZMod 2 × ZMod 2, c ≠ 0 → c ≠ vertexPartnerColor x y z →
        tripleCount (fun w => decide (w = c)) x y z = 0 := by decide

private lemma tripleCount_color_or_zero_eq_one :
    ∀ c x y z : ZMod 2 × ZMod 2,
      c ≠ 0 → x + y + z = 0 →
      (tripleCount (fun w => decide (w = 0)) x y z = 0 ∨
       (tripleCount (fun w => decide (w = 0)) x y z = 1 ∧
        tripleCount (fun w => decide (w = c)) x y z = 0)) →
      tripleCount (fun w => decide (w = c ∨ w = 0)) x y z = 1 := by decide

/-- Unpack the 3 incident edges at vertex `v` of a loopless cubic graph along a Klein-four
circulation `φ`, yielding `(e₁, e₂, e₃)` with `φ e₁ + φ e₂ + φ e₃ = 0` and reducing every filtered
degree `(incidentEdges G v ∩ univ.filter (fun e => P (φ e))).card` to `tripleCount`. -/
lemma exists_cubic_klein_triple {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ) (v : V) :
    ∃ e₁ e₂ e₃ : E,
      e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
      incidentEdges G v = ({e₁, e₂, e₃} : Finset E) ∧
      φ e₁ + φ e₂ + φ e₃ = 0 ∧
      ∀ P : ZMod 2 × ZMod 2 → Bool,
        (incidentEdges G v ∩ Finset.univ.filter (fun e => P (φ e) = true)).card =
          tripleCount P (φ e₁) (φ e₂) (φ e₃) := by
  rcases hcubic.2 v with ⟨e₁, e₂, e₃, h12, h13, h23, hinc⟩
  have hinc' : incidentEdges G v = ({e₁, e₂, e₃} : Finset E) := hinc
  have h1 : e₁ ∉ ({e₂, e₃} : Finset E) := by simp [h12, h13]
  have h2 : e₂ ∉ ({e₃} : Finset E) := by simp [h23]
  have hsum : φ e₁ + φ e₂ + φ e₃ = 0 := by
    have hs := sum_incidentEdges_klein_eq_zero hcubic.1 hφ v
    rw [hinc', Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, ← add_assoc] at hs
    exact hs
  refine ⟨e₁, e₂, e₃, h12, h13, h23, hinc', hsum, fun P => ?_⟩
  have hfilt :
      incidentEdges G v ∩ Finset.univ.filter (fun e => P (φ e) = true) =
      ({e₁, e₂, e₃} : Finset E).filter (fun e => P (φ e) = true) := by
    rw [hinc']; ext e; simp
  rw [hfilt, Finset.card_filter, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  dsimp [tripleCount]
  omega

lemma isEvenFactor_kempeEdges {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {a b : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    IsEvenFactor G (kempeEdges φ a b) := by
  intro v
  rcases exists_cubic_klein_triple hcubic hφ v with ⟨e₁, e₂, e₃, _, _, _, _, hsum, hcnt⟩
  have hrew :
      kempeEdges φ a b = Finset.univ.filter (fun e => decide (φ e = a ∨ φ e = b) = true) := by
    ext e; simp [kempeEdges]
  rw [hrew, hcnt (fun w => decide (w = a ∨ w = b))]
  exact tripleCount_kempe_even a b (φ e₁) (φ e₂) (φ e₃) ha hb hab hsum

lemma card_incident_zeroEdges_cases {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ) (v : V) :
    (incidentEdges G v ∩ zeroEdges φ).card = 0 ∨
    (incidentEdges G v ∩ zeroEdges φ).card = 1 ∨
    (incidentEdges G v ∩ zeroEdges φ).card = 3 := by
  rcases exists_cubic_klein_triple hcubic hφ v with ⟨e₁, e₂, e₃, _, _, _, _, hsum, hcnt⟩
  have hrew : zeroEdges φ = Finset.univ.filter (fun e => decide (φ e = 0) = true) := by
    ext e; simp [zeroEdges]
  rw [hrew, hcnt (fun w => decide (w = 0))]
  exact tripleCount_zero_cases (φ e₁) (φ e₂) (φ e₃) hsum

lemma card_incident_colorEdges_of_notMem_zero {V E : Type}
    [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {c : ZMod 2 × ZMod 2} (hc : c ≠ 0) {v : V}
    (hv : v ∉ edgeEndpoints G (zeroEdges φ)) :
    (incidentEdges G v ∩ colorEdges φ c).card = 1 := by
  rcases exists_cubic_klein_triple hcubic hφ v with ⟨e₁, e₂, e₃, _, _, _, _, hsum, hcnt⟩
  have hz0 : (incidentEdges G v ∩ zeroEdges φ).card = 0 := by
    rw [Finset.card_eq_zero]
    by_contra hne
    exact hv ((mem_edgeEndpoints_iff G (zeroEdges φ) v).mpr (Finset.nonempty_iff_ne_empty.mpr hne))
  have hrew_z : zeroEdges φ = Finset.univ.filter (fun e => decide (φ e = 0) = true) := by
    ext e; simp [zeroEdges]
  have hrew_c : colorEdges φ c = Finset.univ.filter (fun e => decide (φ e = c) = true) := by
    ext e; simp [colorEdges]
  rw [hrew_z, hcnt (fun w => decide (w = 0))] at hz0
  rw [hrew_c, hcnt (fun w => decide (w = c))]
  exact tripleCount_color_of_no_zero c (φ e₁) (φ e₂) (φ e₃) hc hsum hz0

lemma exists_vertexColor_of_mem_zero_le_two {V E : Type}
    [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hle2 : (zeroEdges φ).card ≤ 2) {v : V}
    (hv : v ∈ edgeEndpoints G (zeroEdges φ)) :
    (incidentEdges G v ∩ zeroEdges φ).card = 1 ∧
    ∃ cv : ZMod 2 × ZMod 2, cv ≠ 0 ∧
      (incidentEdges G v ∩ colorEdges φ cv).card = 2 ∧
      ∀ c : ZMod 2 × ZMod 2, c ≠ 0 → c ≠ cv →
        (incidentEdges G v ∩ colorEdges φ c).card = 0 := by
  have hne0 : (incidentEdges G v ∩ zeroEdges φ).card ≠ 0 := by
    rw [Finset.card_ne_zero]
    exact (mem_edgeEndpoints_iff G (zeroEdges φ) v).mp hv
  have hle : (incidentEdges G v ∩ zeroEdges φ).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans hle2
  have hz1 : (incidentEdges G v ∩ zeroEdges φ).card = 1 := by
    rcases card_incident_zeroEdges_cases hcubic hφ v with h0 | h1 | h3 <;> omega
  refine ⟨hz1, ?_⟩
  rcases exists_cubic_klein_triple hcubic hφ v with ⟨e₁, e₂, e₃, _, _, _, _, hsum, hcnt⟩
  have hrew_z : zeroEdges φ = Finset.univ.filter (fun e => decide (φ e = 0) = true) := by
    ext e; simp [zeroEdges]
  rw [hrew_z, hcnt (fun w => decide (w = 0))] at hz1
  have hp := tripleCount_partner_of_one_zero (φ e₁) (φ e₂) (φ e₃) hsum hz1
  refine ⟨vertexPartnerColor (φ e₁) (φ e₂) (φ e₃), hp.1, ?_, ?_⟩
  · have hrew :
        colorEdges φ (vertexPartnerColor (φ e₁) (φ e₂) (φ e₃)) =
        Finset.univ.filter (fun e => decide (φ e = vertexPartnerColor (φ e₁) (φ e₂) (φ e₃)) = true) := by
      ext e; simp [colorEdges]
    rw [hrew, hcnt (fun w => decide (w = vertexPartnerColor (φ e₁) (φ e₂) (φ e₃)))]
    exact hp.2.1
  · intro c hc hne
    have hrew : colorEdges φ c = Finset.univ.filter (fun e => decide (φ e = c) = true) := by
      ext e; simp [colorEdges]
    rw [hrew, hcnt (fun w => decide (w = c))]
    exact hp.2.2 c hc hne

/-! ### Universal Weak-Oddness Linear Bound: `ω'(G) ≤ 2 * r_f(G)` -/

/-- If `G` is loopless cubic and `r_f(G) ≤ k`, then `ω'(G) ≤ 2 * k`. -/
theorem hasWeakOddnessLe_two_mul_of_hasFlowResistanceLe
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) {k : ℕ}
    (hrf : HasFlowResistanceLe G k) :
    HasWeakOddnessLe G (2 * k) := by
  rcases (hasFlowResistanceLe_iff_kleinFourZerosLe G k).mp hrf with ⟨φ, hφ, hcard⟩
  let a : ZMod 2 × ZMod 2 := (1, 0)
  let b : ZMod 2 × ZMod 2 := (0, 1)
  have ha : a ≠ 0 := by decide
  have hb : b ≠ 0 := by decide
  have hab : a ≠ b := by decide
  let F := kempeEdges φ a b
  let F₁ := colorEdges φ a
  let D := edgeEndpoints G (zeroEdges φ)
  have hEven : IsEvenFactor G F := isEvenFactor_kempeEdges hcubic hφ ha hb hab
  have hsub : F₁ ⊆ F := by
    intro e he
    simp only [F₁, F, colorEdges, kempeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact Or.inl he
  have hhit : ∀ C ∈ factorComponents G F, Odd C.card → (C ∩ D).Nonempty := by
    intro C hC hodd
    rw [factorComponents, Finset.mem_image] at hC
    rcases hC with ⟨v₀, _, rfl⟩
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdeg1 : ∀ w ∈ compOf G F v₀, (incidentEdges G w ∩ F₁).card = 1 := by
      intro w hw
      have hwD : w ∉ D := fun hd =>
        Finset.notMem_empty w (hempty ▸ Finset.mem_inter.mpr ⟨hw, hd⟩)
      exact card_incident_colorEdges_of_notMem_zero hcubic hφ ha hwD
    exact not_odd_card_compOf_of_unit_submatching G F F₁
      (fun e _ => hcubic.1 e) hsub hdeg1 hodd
  refine ⟨F, hEven, ?_⟩
  calc
    oddComponentCount G F ≤ D.card := oddComponentCount_le_card_of_hitting G F D hhit
    _ ≤ 2 * (zeroEdges φ).card := card_edgeEndpoints_le_two_mul G (zeroEdges φ)
    _ ≤ 2 * k := Nat.mul_le_mul_left 2 hcard

/-- **Universal Linear Weak-Oddness Bound (`ω'(G) ≤ 2 r_f(G)`)**:
for every finite loopless cubic graph `G`, weak oddness is bounded by twice flow resistance. -/
theorem weakOddness_le_two_mul_flowResistance
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) :
    weakOddness G ≤ 2 * flowResistance G :=
  weakOddness_le_of_hasWeakOddnessLe
    (hasWeakOddnessLe_two_mul_of_hasFlowResistanceLe hcubic (hasFlowResistanceLe_flowResistance G))

/-! ### Unused-Color 1-Factor Completion and `r_f(G) ≤ 1 → ω(G) ≤ 2` -/

/-- Whenever `(zeroEdges φ).card ≤ 2` and a nonzero Klein-four value `c₃` does not appear on any
vertex of `edgeEndpoints G (zeroEdges φ)`, `M := colorEdges φ c₃ ∪ zeroEdges φ` is a `1`-factor
whose complementary `2`-factor has at most `(edgeEndpoints G (zeroEdges φ)).card` odd components. -/
lemma hasOddnessLe_card_endpoints_of_avoiding_color
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hle2 : (zeroEdges φ).card ≤ 2)
    {c₃ : ZMod 2 × ZMod 2} (hc₃ : c₃ ≠ 0)
    (havoid : ∀ v ∈ edgeEndpoints G (zeroEdges φ), (incidentEdges G v ∩ colorEdges φ c₃).card = 0) :
    HasOddnessLe G (edgeEndpoints G (zeroEdges φ)).card := by
  let M : Finset E := Finset.univ.filter (fun e => φ e = c₃ ∨ φ e = 0)
  let D := edgeEndpoints G (zeroEdges φ)
  have hM : IsOneFactor G M := by
    intro v
    rcases exists_cubic_klein_triple hcubic hφ v with ⟨e₁, e₂, e₃, _, _, _, _, hsum, hcnt⟩
    have hrew_M : M = Finset.univ.filter (fun e => decide (φ e = c₃ ∨ φ e = 0) = true) := by
      ext e; simp [M]
    have hrew_z : zeroEdges φ = Finset.univ.filter (fun e => decide (φ e = 0) = true) := by
      ext e; simp [zeroEdges]
    have hrew_c : colorEdges φ c₃ = Finset.univ.filter (fun e => decide (φ e = c₃) = true) := by
      ext e; simp [colorEdges]
    rw [hrew_M, hcnt (fun w => decide (w = c₃ ∨ w = 0))]
    by_cases hv : v ∈ D
    · have hz1 : (incidentEdges G v ∩ zeroEdges φ).card = 1 :=
        (exists_vertexColor_of_mem_zero_le_two hcubic hφ hle2 hv).1
      have hc0 : (incidentEdges G v ∩ colorEdges φ c₃).card = 0 := havoid v hv
      rw [hrew_z, hcnt (fun w => decide (w = 0))] at hz1
      rw [hrew_c, hcnt (fun w => decide (w = c₃))] at hc0
      exact tripleCount_color_or_zero_eq_one c₃ (φ e₁) (φ e₂) (φ e₃) hc₃ hsum (Or.inr ⟨hz1, hc0⟩)
    · have hz0 : (incidentEdges G v ∩ zeroEdges φ).card = 0 := by
        rw [Finset.card_eq_zero]
        by_contra hne
        exact hv ((mem_edgeEndpoints_iff G (zeroEdges φ) v).mpr
          (Finset.nonempty_iff_ne_empty.mpr hne))
      rw [hrew_z, hcnt (fun w => decide (w = 0))] at hz0
      exact tripleCount_color_or_zero_eq_one c₃ (φ e₁) (φ e₂) (φ e₃) hc₃ hsum (Or.inl hz0)
  let F := Finset.univ \ M
  have hF : IsTwoFactor G F := isTwoFactor_compl_of_isOneFactor hcubic hM
  rcases klein_other_nonzero c₃ hc₃ with ⟨c₁, hc₁, hc₁_ne⟩
  let F₁ := colorEdges φ c₁
  have hsub : F₁ ⊆ F := by
    intro e he
    simp only [F₁, F, M, colorEdges, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and] at he ⊢
    rw [he]
    exact fun h => h.elim hc₁_ne hc₁
  have hhit : ∀ C ∈ factorComponents G F, Odd C.card → (C ∩ D).Nonempty := by
    intro C hC hodd
    rw [factorComponents, Finset.mem_image] at hC
    rcases hC with ⟨v₀, _, rfl⟩
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdeg1 : ∀ w ∈ compOf G F v₀, (incidentEdges G w ∩ F₁).card = 1 := by
      intro w hw
      have hwD : w ∉ D := fun hd =>
        Finset.notMem_empty w (hempty ▸ Finset.mem_inter.mpr ⟨hw, hd⟩)
      exact card_incident_colorEdges_of_notMem_zero hcubic hφ hc₁ hwD
    exact not_odd_card_compOf_of_unit_submatching G F F₁
      (fun e _ => hcubic.1 e) hsub hdeg1 hodd
  exact ⟨F, hF, oddComponentCount_le_card_of_hitting G F D hhit⟩

/-- Every pair `(a, b)` of elements in `ZMod 2 × ZMod 2` omits at least one nonzero element `c₃`. -/
private lemma exists_nonzero_ne_pair :
    ∀ a b : ZMod 2 × ZMod 2, ∃ c₃ : ZMod 2 × ZMod 2, c₃ ≠ 0 ∧ c₃ ≠ a ∧ c₃ ≠ b := by decide

/-- **`r_f(G) ≤ 1 → ω(G) ≤ 2`**: every finite loopless cubic graph with flow resistance at most `1`
has oddness at most `2`. -/
theorem oddness_le_two_of_flowResistance_le_one
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hrf : flowResistance G ≤ 1) :
    oddness G ≤ 2 := by
  have hle1 : HasFlowResistanceLe G 1 := (flowResistance_le_iff G 1).mp hrf
  rcases (hasFlowResistanceLe_iff_kleinFourZerosLe G 1).mp hle1 with ⟨φ, hφ, hcard⟩
  have hle2 : (zeroEdges φ).card ≤ 2 := hcard.trans (by norm_num)
  by_cases hempty : zeroEdges φ = ∅
  · have hD0 : edgeEndpoints G (zeroEdges φ) = ∅ := by simp [edgeEndpoints, hempty]
    have hc₃ : ((1, 0) : ZMod 2 × ZMod 2) ≠ 0 := by decide
    rcases hasOddnessLe_card_endpoints_of_avoiding_color hcubic hφ hle2 hc₃
      (fun v hv => by simp [hD0] at hv) with ⟨F, hF, hcnt⟩
    exact oddness_le_of_hasOddnessLe ⟨F, hF, hcnt.trans (by simp [hD0])⟩
  · have hcard1 : (zeroEdges φ).card = 1 := by
      have hpos : 0 < (zeroEdges φ).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
      omega
    rcases Finset.card_eq_one.mp hcard1 with ⟨e₀, he₀⟩
    have hD : edgeEndpoints G (zeroEdges φ) = {G.src e₀, G.dst e₀} := by
      simp [edgeEndpoints, he₀]
    have hs_mem : G.src e₀ ∈ edgeEndpoints G (zeroEdges φ) := by simp [hD]
    have hd_mem : G.dst e₀ ∈ edgeEndpoints G (zeroEdges φ) := by simp [hD]
    rcases (exists_vertexColor_of_mem_zero_le_two hcubic hφ hle2 hs_mem).2 with ⟨cs, _, _, hcs_zero⟩
    rcases (exists_vertexColor_of_mem_zero_le_two hcubic hφ hle2 hd_mem).2 with ⟨cd, _, _, hcd_zero⟩
    rcases exists_nonzero_ne_pair cs cd with ⟨c₃, hc₃, hne_s, hne_d⟩
    have havoid :
        ∀ v ∈ edgeEndpoints G (zeroEdges φ), (incidentEdges G v ∩ colorEdges φ c₃).card = 0 := by
      intro v hv
      rw [hD, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hcs_zero c₃ hc₃ hne_s
      · exact hcd_zero c₃ hc₃ hne_d
    rcases hasOddnessLe_card_endpoints_of_avoiding_color hcubic hφ hle2 hc₃ havoid with ⟨F, hF, hcnt⟩
    refine oddness_le_of_hasOddnessLe ⟨F, hF, hcnt.trans ?_⟩
    calc
      (edgeEndpoints G (zeroEdges φ)).card ≤ 2 * (zeroEdges φ).card :=
        card_edgeEndpoints_le_two_mul G (zeroEdges φ)
      _ = 2 := by rw [hcard1]

/-! ### Kempe Component Switching, Trail Degree Parity, and Even-Factor Cut Parity -/

/-- Apply `kleinSwap a b` on the connected component of `y` inside `kempeEdges φ a b`. -/
noncomputable def kempeSwapComponent {V E : Type} [Fintype V] [Fintype E]
    (G : OrientedGraph V E) (φ : E → ZMod 2 × ZMod 2)
    (a b : ZMod 2 × ZMod 2) (y : V) : E → ZMod 2 × ZMod 2 := by
  classical
  exact fun e =>
    if e ∈ kempeEdges φ a b ∧ G.src e ∈ compOf G (kempeEdges φ a b) y then
      kleinSwap a b (φ e)
    else
      φ e

private lemma kempeSwapComponent_on_incident_mem {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq E]
    (G : OrientedGraph V E) (φ : E → ZMod 2 × ZMod 2)
    (a b : ZMod 2 × ZMod 2) (y : V)
    {v : V} (hv : v ∈ compOf G (kempeEdges φ a b) y)
    {e : E} (he : G.dst e = v ∨ G.src e = v) :
    kempeSwapComponent G φ a b y e = kleinSwap a b (φ e) := by
  classical
  dsimp [kempeSwapComponent]
  by_cases hke : e ∈ kempeEdges φ a b
  · have hsrc : G.src e ∈ compOf G (kempeEdges φ a b) y := by
      rcases he with rfl | rfl
      · rw [mem_compOf_iff] at hv ⊢
        exact hv.tail ⟨e, hke, Or.inr ⟨rfl, rfl⟩⟩
      · exact hv
    simp [hke, hsrc]
  · have hnot : ¬(φ e = a ∨ φ e = b) := by
      simpa [kempeEdges] using hke
    push Not at hnot
    simp [hke, kleinSwap_fix a b (φ e) hnot.1 hnot.2]

private lemma kempeSwapComponent_on_incident_notMem {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq E]
    (G : OrientedGraph V E) (φ : E → ZMod 2 × ZMod 2)
    (a b : ZMod 2 × ZMod 2) (y : V)
    {v : V} (hv : v ∉ compOf G (kempeEdges φ a b) y)
    {e : E} (he : G.dst e = v ∨ G.src e = v) :
    kempeSwapComponent G φ a b y e = φ e := by
  classical
  dsimp [kempeSwapComponent]
  have hnot : ¬(e ∈ kempeEdges φ a b ∧ G.src e ∈ compOf G (kempeEdges φ a b) y) := by
    rintro ⟨hke, hsrc⟩
    rcases he with rfl | rfl
    · apply hv
      rw [mem_compOf_iff] at hsrc ⊢
      exact hsrc.tail ⟨e, hke, Or.inl ⟨rfl, rfl⟩⟩
    · exact hv hsrc
  simp [hnot]

private lemma sum_kleinSwap {E : Type} [DecidableEq E]
    {a b : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0)
    (S : Finset E) (f : E → ZMod 2 × ZMod 2) :
    ∑ e ∈ S, kleinSwap a b (f e) = kleinSwap a b (∑ e ∈ S, f e) := by
  induction S using Finset.induction_on with
  | empty => simp [kleinSwap_zero a b ha hb]
  | @insert e₀ S₀ hnot ih =>
    rw [Finset.sum_insert hnot, Finset.sum_insert hnot, kleinSwap_add a b ha hb, ih]

lemma isCirculation_kempeSwapComponent {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {a b : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) (y : V) :
    IsCirculation G (kempeSwapComponent G φ a b y) := by
  intro v
  by_cases hv : v ∈ compOf G (kempeEdges φ a b) y
  · have hdst :
        ∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), kempeSwapComponent G φ a b y e =
        ∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), kleinSwap a b (φ e) := by
      refine Finset.sum_congr rfl fun e he => ?_
      exact kempeSwapComponent_on_incident_mem G φ a b y hv (Or.inl (Finset.mem_filter.mp he).2)
    have hsrc :
        ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), kempeSwapComponent G φ a b y e =
        ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), kleinSwap a b (φ e) := by
      refine Finset.sum_congr rfl fun e he => ?_
      exact kempeSwapComponent_on_incident_mem G φ a b y hv (Or.inr (Finset.mem_filter.mp he).2)
    rw [hdst, hsrc, sum_kleinSwap ha hb, sum_kleinSwap ha hb, hφ v]
  · have hdst :
        ∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), kempeSwapComponent G φ a b y e =
        ∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), φ e := by
      refine Finset.sum_congr rfl fun e he => ?_
      exact kempeSwapComponent_on_incident_notMem G φ a b y hv (Or.inl (Finset.mem_filter.mp he).2)
    have hsrc :
        ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), kempeSwapComponent G φ a b y e =
        ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), φ e := by
      refine Finset.sum_congr rfl fun e he => ?_
      exact kempeSwapComponent_on_incident_notMem G φ a b y hv (Or.inr (Finset.mem_filter.mp he).2)
    rw [hdst, hsrc, hφ v]

lemma zeroEdges_kempeSwapComponent {V E : Type} [Fintype V] [Fintype E]
    (G : OrientedGraph V E) (φ : E → ZMod 2 × ZMod 2)
    {a b : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) (y : V) :
    zeroEdges (kempeSwapComponent G φ a b y) = zeroEdges φ := by
  ext e
  unfold zeroEdges
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold kempeSwapComponent
  split_ifs
  · exact kleinSwap_eq_zero_iff a b ha hb (φ e)
  · rfl

/-- Partner-color predicate at a zero-incident vertex `v ∈ V(zeroEdges φ)`: `c ≠ 0` appears on two
edges incident to `v`. -/
def HasPartnerColor {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (φ : E → ZMod 2 × ZMod 2) (v : V) (c : ZMod 2 × ZMod 2) : Prop :=
  c ≠ 0 ∧ (incidentEdges G v ∩ colorEdges φ c).card = 2

lemma card_colorEdges_zero_of_hasPartnerColor_ne {V E : Type}
    [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hle2 : (zeroEdges φ).card ≤ 2)
    {v : V} (hv : v ∈ edgeEndpoints G (zeroEdges φ))
    {cv c : ZMod 2 × ZMod 2} (hcv : HasPartnerColor G φ v cv)
    (hc : c ≠ 0) (hne : c ≠ cv) :
    (incidentEdges G v ∩ colorEdges φ c).card = 0 := by
  rcases (exists_vertexColor_of_mem_zero_le_two hcubic hφ hle2 hv).2 with ⟨cv', _, h2', h0'⟩
  have heq : cv = cv' := by
    by_contra hdiff
    have hz := h0' cv hcv.1 hdiff
    rw [hcv.2] at hz
    cases hz
  subst heq
  exact h0' c hc hne

lemma hasPartnerColor_kempeSwapComponent_mem {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {φ : E → ZMod 2 × ZMod 2}
    {a b : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) {y v : V}
    (hv : v ∈ compOf G (kempeEdges φ a b) y)
    {cv : ZMod 2 × ZMod 2} (hcv : HasPartnerColor G φ v cv) :
    HasPartnerColor G (kempeSwapComponent G φ a b y) v (kleinSwap a b cv) := by
  refine ⟨fun h0 => hcv.1 ((kleinSwap_eq_zero_iff a b ha hb cv).mp h0), ?_⟩
  have hbij : ∀ a' b' x c : ZMod 2 × ZMod 2,
      a' ≠ 0 → b' ≠ 0 → (kleinSwap a' b' x = kleinSwap a' b' c ↔ x = c) := by decide
  have hset :
      incidentEdges G v ∩ colorEdges (kempeSwapComponent G φ a b y) (kleinSwap a b cv) =
      incidentEdges G v ∩ colorEdges φ cv := by
    ext e
    simp only [Finset.mem_inter, incidentEdges, colorEdges, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hinc, hcol⟩
      rw [kempeSwapComponent_on_incident_mem G φ a b y hv hinc] at hcol
      exact ⟨hinc, (hbij a b (φ e) cv ha hb).mp hcol⟩
    · rintro ⟨hinc, hcol⟩
      rw [kempeSwapComponent_on_incident_mem G φ a b y hv hinc, hcol]
      exact ⟨hinc, rfl⟩
  rw [hset]
  exact hcv.2

lemma hasPartnerColor_kempeSwapComponent_notMem {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {φ : E → ZMod 2 × ZMod 2}
    (a b : ZMod 2 × ZMod 2) {y v : V}
    (hv : v ∉ compOf G (kempeEdges φ a b) y)
    {cv : ZMod 2 × ZMod 2} (hcv : HasPartnerColor G φ v cv) :
    HasPartnerColor G (kempeSwapComponent G φ a b y) v cv := by
  refine ⟨hcv.1, ?_⟩
  have hset :
      incidentEdges G v ∩ colorEdges (kempeSwapComponent G φ a b y) cv =
      incidentEdges G v ∩ colorEdges φ cv := by
    ext e
    simp only [Finset.mem_inter, incidentEdges, colorEdges, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hinc, hcol⟩
      rw [kempeSwapComponent_on_incident_notMem G φ a b y hv hinc] at hcol
      exact ⟨hinc, hcol⟩
    · rintro ⟨hinc, hcol⟩
      rw [kempeSwapComponent_on_incident_notMem G φ a b y hv hinc]
      exact ⟨hinc, hcol⟩
  rw [hset]
  exact hcv.2

/-- Degree parity in `ZMod 2` of an edge-simple `Trail` on a loopless edge subset `S`. -/
lemma card_incidentEdges_inter_trail_zmod2 {V E : Type}
    [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {S : Finset E} {u v : V} (T : Trail G S u v) (x : V) :
    (((incidentEdges G x ∩ T.edgeSet).card : ℕ) : ZMod 2) =
      (if u = x then 1 else 0) + (if v = x then 1 else 0) := by
  have hchar2 : ∀ a : ZMod 2, a + a = 0 := by decide
  induction T with
  | nil _ u =>
    simp only [Trail.edgeSet, Finset.inter_empty, Finset.card_empty, Nat.cast_zero]
    by_cases h : u = x
    · simp only [h, ↓reduceIte]; exact (hchar2 1).symm
    · simp [h]
  | @consFwd S₀ u w v e₀ _ hsrc hdst rest ih =>
    have hnot : e₀ ∉ rest.edgeSet :=
      fun hm => Finset.notMem_erase e₀ S₀ (rest.edgeSet_subset hm)
    have huw : u ≠ w := by rw [← hsrc, ← hdst]; exact hloop e₀
    simp only [Trail.edgeSet]
    by_cases hinc : e₀ ∈ incidentEdges G x
    · have hins :
          incidentEdges G x ∩ insert e₀ rest.edgeSet =
          insert e₀ (incidentEdges G x ∩ rest.edgeSet) := by
        ext e; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hi, rfl | hr⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hi, hr⟩
        · rintro (rfl | ⟨hi, hr⟩)
          · exact ⟨hinc, Or.inl rfl⟩
          · exact ⟨hi, Or.inr hr⟩
      have hnot_i : e₀ ∉ incidentEdges G x ∩ rest.edgeSet :=
        fun hm => hnot (Finset.mem_inter.mp hm).2
      rw [hins, Finset.card_insert_of_notMem hnot_i, Nat.cast_add, Nat.cast_one, ih]
      simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and, hsrc, hdst] at hinc
      rcases hinc with rfl | rfl
      · simp only [huw, ↓reduceIte, zero_add]
        have hring : ((1 : ZMod 2) + if v = w then 1 else 0) + 1 =
            ((1 : ZMod 2) + 1) + (if v = w then 1 else 0) := by ring
        rw [hring, hchar2, zero_add]
      · simp only [↓reduceIte, huw.symm, zero_add]; ring
    · have hins :
          incidentEdges G x ∩ insert e₀ rest.edgeSet =
          incidentEdges G x ∩ rest.edgeSet := by
        ext e; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hi, rfl | hr⟩
          · exact False.elim (hinc hi)
          · exact ⟨hi, hr⟩
        · rintro ⟨hi, hr⟩; exact ⟨hi, Or.inr hr⟩
      rw [hins, ih]
      simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and, hsrc, hdst] at hinc
      push Not at hinc
      simp [hinc.1, hinc.2]
  | @consBwd S₀ u w v e₀ _ hdst hsrc rest ih =>
    have hnot : e₀ ∉ rest.edgeSet :=
      fun hm => Finset.notMem_erase e₀ S₀ (rest.edgeSet_subset hm)
    have huw : u ≠ w := by rw [← hdst, ← hsrc]; exact (hloop e₀).symm
    simp only [Trail.edgeSet]
    by_cases hinc : e₀ ∈ incidentEdges G x
    · have hins :
          incidentEdges G x ∩ insert e₀ rest.edgeSet =
          insert e₀ (incidentEdges G x ∩ rest.edgeSet) := by
        ext e; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hi, rfl | hr⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hi, hr⟩
        · rintro (rfl | ⟨hi, hr⟩)
          · exact ⟨hinc, Or.inl rfl⟩
          · exact ⟨hi, Or.inr hr⟩
      have hnot_i : e₀ ∉ incidentEdges G x ∩ rest.edgeSet :=
        fun hm => hnot (Finset.mem_inter.mp hm).2
      rw [hins, Finset.card_insert_of_notMem hnot_i, Nat.cast_add, Nat.cast_one, ih]
      simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and, hsrc, hdst] at hinc
      rcases hinc with rfl | rfl
      · simp only [↓reduceIte, huw.symm, zero_add]; ring
      · simp only [huw, ↓reduceIte, zero_add]
        have hring : ((1 : ZMod 2) + if v = w then 1 else 0) + 1 =
            ((1 : ZMod 2) + 1) + (if v = w then 1 else 0) := by ring
        rw [hring, hchar2, zero_add]
    · have hins :
          incidentEdges G x ∩ insert e₀ rest.edgeSet =
          incidentEdges G x ∩ rest.edgeSet := by
        ext e; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hi, rfl | hr⟩
          · exact False.elim (hinc hi)
          · exact ⟨hi, hr⟩
        · rintro ⟨hi, hr⟩; exact ⟨hi, Or.inr hr⟩
      rw [hins, ih]
      simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and, hsrc, hdst] at hinc
      push Not at hinc
      simp [hinc.1, hinc.2]

/-- Even-factor cut parity: every nonempty edge cut of an even factor on a loopless graph has
cardinality at least `2`. -/
lemma two_le_card_cutEdges_inter_of_isEvenFactor {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {H : Finset E} (hEven : IsEvenFactor G H) {R : Finset V}
    (hne : (cutEdges G R ∩ H).Nonempty) :
    2 ≤ (cutEdges G R ∩ H).card := by
  have hsum_zero : ∑ w ∈ R, (((incidentEdges G w ∩ H).card : ℕ) : ZMod 2) = 0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    rcases hEven w with h0 | h2
    · rw [h0]; rfl
    · rw [h2]; decide
  have hrew :
      ∀ w ∈ R,
        (((incidentEdges G w ∩ H).card : ℕ) : ZMod 2) =
        ∑ e ∈ H, (if G.dst e = w ∨ G.src e = w then (1 : ZMod 2) else 0) := by
    intro w _
    have hc :
        (incidentEdges G w ∩ H).card =
        (H.filter (fun e => G.dst e = w ∨ G.src e = w)).card := by
      congr 1; ext e; simp [incidentEdges, and_comm]
    rw [hc, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : G.dst e = w ∨ G.src e = w <;> simp [h]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm] at hsum_zero
  have hedge :
      ∀ e ∈ H,
        (∑ w ∈ R, (if G.dst e = w ∨ G.src e = w then (1 : ZMod 2) else 0)) =
        (if e ∈ cutEdges G R then (1 : ZMod 2) else 0) := by
    intro e _
    have hne_ep : G.src e ≠ G.dst e := hloop e
    rw [← Finset.sum_filter]
    by_cases hs : G.src e ∈ R <;> by_cases hd : G.dst e ∈ R
    · have hf : R.filter (fun w => G.dst e = w ∨ G.src e = w) = {G.src e, G.dst e} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl | rfl⟩; exact Or.inr rfl; exact Or.inl rfl
        · rintro (rfl | rfl); exact ⟨hs, Or.inr rfl⟩; exact ⟨hd, Or.inl rfl⟩
      have hnc : e ∉ cutEdges G R := by simp [mem_cutEdges_iff, CrossesCut, hs, hd]
      rw [hf, Finset.sum_pair hne_ep]
      simp only [hnc, ↓reduceIte]
      decide
    · have hf : R.filter (fun w => G.dst e = w ∨ G.src e = w) = {G.src e} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hw, rfl | rfl⟩; exact False.elim (hd hw); rfl
        · rintro rfl; exact ⟨hs, Or.inr rfl⟩
      have hc : e ∈ cutEdges G R := by simp [mem_cutEdges_iff, CrossesCut, hs, hd]
      rw [hf, Finset.sum_singleton]; simp [hc]
    · have hf : R.filter (fun w => G.dst e = w ∨ G.src e = w) = {G.dst e} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hw, rfl | rfl⟩; rfl; exact False.elim (hs hw)
        · rintro rfl; exact ⟨hd, Or.inl rfl⟩
      have hc : e ∈ cutEdges G R := by simp [mem_cutEdges_iff, CrossesCut, hs, hd]
      rw [hf, Finset.sum_singleton]; simp [hc]
    · have hf : R.filter (fun w => G.dst e = w ∨ G.src e = w) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hw, rfl | rfl⟩; exact hd hw; exact hs hw
      have hnc : e ∉ cutEdges G R := by simp [mem_cutEdges_iff, CrossesCut, hs, hd]
      rw [hf, Finset.sum_empty]; simp [hnc]
  rw [Finset.sum_congr rfl hedge, ← Finset.sum_filter] at hsum_zero
  have hfilt_eq : H.filter (fun e => e ∈ cutEdges G R) = cutEdges G R ∩ H := by
    ext e; simp [and_comm]
  rw [hfilt_eq, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_zero
  have hpos : 0 < (cutEdges G R ∩ H).card := Finset.card_pos.mpr hne
  by_contra hlt2
  have h1 : (cutEdges G R ∩ H).card = 1 := by omega
  rw [h1] at hsum_zero
  exact one_ne_zero hsum_zero

/-! ### Unified Kempe-Trail 1-Factor Switching for `|zeroEdges φ| = 2` -/

private lemma zmod2_cast_le_two_eq_one {n : ℕ} (hle : n ≤ 2) (h1 : (n : ZMod 2) = 1) : n = 1 := by
  have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exfalso; exact zero_ne_one h1
  · rfl
  · exfalso; revert h1; decide

private lemma zmod2_cast_le_two_eq_zero {n : ℕ} (hle : n ≤ 2) (h0 : (n : ZMod 2) = 0) :
    n = 0 ∨ n = 2 := by
  have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact Or.inl rfl
  · exfalso; exact one_ne_zero h0
  · exact Or.inr rfl

private lemma card_symmDiff_of_subset_left {E : Type} [DecidableEq E] {X Y : Finset E}
    (h : Y ⊆ X) : ((X \ Y) ∪ (Y \ X)).card = X.card - Y.card := by
  have h0 : Y \ X = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr h
  rw [h0, Finset.union_empty]
  have hu : (X \ Y) ∪ Y = X := Finset.sdiff_union_of_subset h
  have hd : Disjoint (X \ Y) Y := Finset.sdiff_disjoint
  have hc := Finset.card_union_of_disjoint hd
  rw [hu] at hc
  omega

private lemma sdiff_union_eq {E : Type} [DecidableEq E] (A B C : Finset E) :
    A \ (B ∪ C) = (A \ B) \ C := by
  ext e; simp [and_assoc]

private lemma edgeEndpoints_pair_eq {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (e₁ e₂ : E) :
    edgeEndpoints G ({e₁, e₂} : Finset E) =
      ({G.src e₁, G.dst e₁} : Finset V) ∪ {G.src e₂, G.dst e₂} := by
  ext v
  simp [edgeEndpoints]

private lemma card_symmDiff_of_subset_right {E : Type} [DecidableEq E] {X Y : Finset E}
    (h : X ⊆ Y) : ((X \ Y) ∪ (Y \ X)).card = Y.card - X.card := by
  rw [Finset.union_comm]
  exact card_symmDiff_of_subset_left h

lemma disjoint_endpoints_of_zeroEdges_pair {V E : Type}
    [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {e₁ e₂ : E} (he₁₂ : e₁ ≠ e₂) (hZ : zeroEdges φ = ({e₁, e₂} : Finset E)) :
    Disjoint ({G.src e₁, G.dst e₁} : Finset V) ({G.src e₂, G.dst e₂} : Finset V) := by
  have hle2 : (zeroEdges φ).card ≤ 2 := by
    rw [hZ, Finset.card_pair he₁₂]
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  have he1_inc : e₁ ∈ incidentEdges G v ∩ zeroEdges φ := by
    rw [Finset.mem_inter, hZ]
    refine ⟨?_, by simp⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hv1
    simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hv1 with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have he2_inc : e₂ ∈ incidentEdges G v ∩ zeroEdges φ := by
    rw [Finset.mem_inter, hZ]
    refine ⟨?_, by simp⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hv2
    simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hv2 with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hvD : v ∈ edgeEndpoints G (zeroEdges φ) :=
    (mem_edgeEndpoints_iff G (zeroEdges φ) v).mpr ⟨e₁, he1_inc⟩
  have h1 := (exists_vertexColor_of_mem_zero_le_two hcubic hφ hle2 hvD).1
  have hsub : ({e₁, e₂} : Finset E) ⊆ incidentEdges G v ∩ zeroEdges φ := by
    intro e he
    rw [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact he1_inc
    · exact he2_inc
  have h2 : 2 ≤ (incidentEdges G v ∩ zeroEdges φ).card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair he₁₂] at this
  omega

/-- **Unified Kempe-Trail 1-Factor Switching Lemma**:
suppose `zeroEdges φ = {e₁, e₂}` (`e₁ ≠ e₂`), `{G.src e₁, G.dst e₁} = {r, s}`,
`{G.src e₂, G.dst e₂} = {p, q}`, `HasPartnerColor G φ p a`, `HasPartnerColor G φ q b` (`a ≠ b`),
`HasPartnerColor G φ r cr`, `HasPartnerColor G φ s cs` with `cr ≠ b` and `cs ≠ b`, and `T` is a
trail in `kempeEdges φ a b \ (incidentEdges G r ∪ incidentEdges G s)` from `p` to `q`. Then
`M := ((colorEdges φ b \ T.edgeSet) ∪ (T.edgeSet \ colorEdges φ b)) ∪ {e₁}` is a `1`-factor whose
complementary `2`-factor has at most `2` odd components (`HasOddnessLe G 2`). -/
lemma hasOddnessLe_two_of_trail_between_zero_endpoints
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {e₁ e₂ : E} (he₁₂ : e₁ ≠ e₂) (hZ : zeroEdges φ = ({e₁, e₂} : Finset E))
    {r s p q : V}
    (he₁_ep : ({G.src e₁, G.dst e₁} : Finset V) = {r, s})
    (he₂_ep : ({G.src e₂, G.dst e₂} : Finset V) = {p, q})
    {a b cr cs : ZMod 2 × ZMod 2}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hp : HasPartnerColor G φ p a) (hq : HasPartnerColor G φ q b)
    (hr : HasPartnerColor G φ r cr) (hs : HasPartnerColor G φ s cs)
    (hcr_ne : cr ≠ b) (hcs_ne : cs ≠ b)
    (T : Trail G (kempeEdges φ a b \ (incidentEdges G r ∪ incidentEdges G s)) p q) :
    HasOddnessLe G 2 := by
  have hle2 : (zeroEdges φ).card ≤ 2 := by rw [hZ, Finset.card_pair he₁₂]
  have hdisj_ep : Disjoint ({r, s} : Finset V) ({p, q} : Finset V) := by
    rw [← he₁_ep, ← he₂_ep]
    exact disjoint_endpoints_of_zeroEdges_pair hcubic hφ he₁₂ hZ
  have hpq_ne : p ≠ q := by
    have hcard2 : ({p, q} : Finset V).card = 2 := by
      rw [← he₂_ep, Finset.card_pair (hcubic.1 e₂)]
    intro heq; subst heq; simp at hcard2
  have hD_eq : edgeEndpoints G (zeroEdges φ) = ({r, s} : Finset V) ∪ {p, q} := by
    rw [hZ, edgeEndpoints_pair_eq, he₁_ep, he₂_ep]
  have hr_D : r ∈ edgeEndpoints G (zeroEdges φ) := by simp [hD_eq]
  have hs_D : s ∈ edgeEndpoints G (zeroEdges φ) := by simp [hD_eq]
  have hp_D : p ∈ edgeEndpoints G (zeroEdges φ) := by simp [hD_eq]
  have hq_D : q ∈ edgeEndpoints G (zeroEdges φ) := by simp [hD_eq]
  have he₁_zero : φ e₁ = 0 := by
    have hm : e₁ ∈ zeroEdges φ := by simp [hZ]
    exact (Finset.mem_filter.mp hm).2
  have he₂_zero : φ e₂ = 0 := by
    have hm : e₂ ∈ zeroEdges φ := by simp [hZ]
    exact (Finset.mem_filter.mp hm).2
  have hT_sub : T.edgeSet ⊆ kempeEdges φ a b \ (incidentEdges G r ∪ incidentEdges G s) :=
    T.edgeSet_subset
  have hT_kempe : T.edgeSet ⊆ kempeEdges φ a b :=
    hT_sub.trans Finset.sdiff_subset
  let B := colorEdges φ b
  let K := (B \ T.edgeSet) ∪ (T.edgeSet \ B)
  let M := insert e₁ K
  have he₁_not_K : e₁ ∉ K := by
    intro hm
    simp only [K, B, colorEdges, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and] at hm
    rcases hm with ⟨hcol, _⟩ | ⟨ht, _⟩
    · exact hb (hcol.symm.trans he₁_zero)
    · have hk := hT_kempe ht
      simp only [kempeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rcases hk with hcol | hcol
      · exact ha (hcol.symm.trans he₁_zero)
      · exact hb (hcol.symm.trans he₁_zero)
  have he₁_inc_iff : ∀ v : V, e₁ ∈ incidentEdges G v ↔ (v = r ∨ v = s) := by
    intro v
    have hmem : v ∈ ({G.src e₁, G.dst e₁} : Finset V) ↔ (v = r ∨ v = s) := by
      rw [he₁_ep]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl)
      · exact hmem.mp (Or.inr rfl)
      · exact hmem.mp (Or.inl rfl)
    · intro hvs
      rcases hmem.mpr hvs with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
  have he₂_inc_iff : ∀ v : V, e₂ ∈ incidentEdges G v ↔ (v = p ∨ v = q) := by
    intro v
    have hmem : v ∈ ({G.src e₂, G.dst e₂} : Finset V) ↔ (v = p ∨ v = q) := by
      rw [he₂_ep]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl)
      · exact hmem.mp (Or.inr rfl)
      · exact hmem.mp (Or.inl rfl)
    · intro hvp
      rcases hmem.mpr hvp with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
  have hK_inter :
      ∀ v : V,
        incidentEdges G v ∩ K =
        ((incidentEdges G v ∩ B) \ (incidentEdges G v ∩ T.edgeSet)) ∪
        ((incidentEdges G v ∩ T.edgeSet) \ (incidentEdges G v ∩ B)) := by
    intro v
    ext e
    simp only [K, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hEven_ab : IsEvenFactor G (kempeEdges φ a b) :=
    isEvenFactor_kempeEdges hcubic hφ ha hb hab
  have hle2_T : ∀ v : V, (incidentEdges G v ∩ T.edgeSet).card ≤ 2 := by
    intro v
    have hsub_v : incidentEdges G v ∩ T.edgeSet ⊆ incidentEdges G v ∩ kempeEdges φ a b :=
      Finset.inter_subset_inter_left hT_kempe
    have hle := Finset.card_le_card hsub_v
    rcases hEven_ab v with h0 | h2 <;> omega
  have hM : IsOneFactor G M := by
    intro v
    by_cases hvs : v = r ∨ v = s
    · have he₁_in : e₁ ∈ incidentEdges G v := (he₁_inc_iff v).mpr hvs
      have hins : incidentEdges G v ∩ M = insert e₁ (incidentEdges G v ∩ K) := by
        ext e; simp only [M, Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hi, rfl | hk⟩; exact Or.inl rfl; exact Or.inr ⟨hi, hk⟩
        · rintro (rfl | ⟨hi, hk⟩); exact ⟨he₁_in, Or.inl rfl⟩; exact ⟨hi, Or.inr hk⟩
      have hnot_i : e₁ ∉ incidentEdges G v ∩ K := fun hm => he₁_not_K (Finset.mem_inter.mp hm).2
      rw [hins, Finset.card_insert_of_notMem hnot_i, hK_inter v]
      have hX0 : incidentEdges G v ∩ B = ∅ := by
        rw [← Finset.card_eq_zero]
        rcases hvs with rfl | rfl
        · exact card_colorEdges_zero_of_hasPartnerColor_ne hcubic hφ hle2 hr_D hr hb hcr_ne.symm
        · exact card_colorEdges_zero_of_hasPartnerColor_ne hcubic hφ hle2 hs_D hs hb hcs_ne.symm
      have hY0 : incidentEdges G v ∩ T.edgeSet = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rw [Finset.mem_inter] at he
        have hsdiff := hT_sub he.2
        rw [Finset.mem_sdiff, Finset.mem_union] at hsdiff
        rcases hvs with rfl | rfl
        · exact hsdiff.2 (Or.inl he.1)
        · exact hsdiff.2 (Or.inr he.1)
      simp [hX0, hY0]
    · have he₁_nin : e₁ ∉ incidentEdges G v := fun h => hvs ((he₁_inc_iff v).mp h)
      have hins : incidentEdges G v ∩ M = incidentEdges G v ∩ K := by
        ext e; simp only [M, Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hi, rfl | hk⟩; exact False.elim (he₁_nin hi); exact ⟨hi, hk⟩
        · rintro ⟨hi, hk⟩; exact ⟨hi, Or.inr hk⟩
      rw [hins, hK_inter v]
      by_cases hvp : v = p
      · subst hvp
        have hX0 : incidentEdges G v ∩ B = ∅ := by
          rw [← Finset.card_eq_zero]
          exact card_colorEdges_zero_of_hasPartnerColor_ne hcubic hφ hle2 hp_D hp hb hab.symm
        have hpar := card_incidentEdges_inter_trail_zmod2 hcubic.1 T v
        simp only [↓reduceIte, hpq_ne.symm, add_zero] at hpar
        have hY1 : (incidentEdges G v ∩ T.edgeSet).card = 1 :=
          zmod2_cast_le_two_eq_one (hle2_T v) hpar
        simp [hX0, hY1]
      · by_cases hvq : v = q
        · subst hvq
          have hXa0 : incidentEdges G v ∩ colorEdges φ a = ∅ := by
            rw [← Finset.card_eq_zero]
            exact card_colorEdges_zero_of_hasPartnerColor_ne hcubic hφ hle2 hq_D hq ha hab
          have hY_sub_X : incidentEdges G v ∩ T.edgeSet ⊆ incidentEdges G v ∩ B := by
            intro e he
            rw [Finset.mem_inter] at he ⊢
            refine ⟨he.1, ?_⟩
            have hk := hT_kempe he.2
            simp only [kempeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            rcases hk with hca | hcb
            · exfalso
              have hm : e ∈ incidentEdges G v ∩ colorEdges φ a :=
                Finset.mem_inter.mpr ⟨he.1, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hca⟩⟩
              rw [hXa0] at hm; exact Finset.notMem_empty e hm
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, hcb⟩
          have hpar := card_incidentEdges_inter_trail_zmod2 hcubic.1 T v
          simp only [hpq_ne, ↓reduceIte, zero_add] at hpar
          have hY1 : (incidentEdges G v ∩ T.edgeSet).card = 1 :=
            zmod2_cast_le_two_eq_one (hle2_T v) hpar
          rw [card_symmDiff_of_subset_left hY_sub_X, hq.2, hY1]
        · have hv_not_D : v ∉ edgeEndpoints G (zeroEdges φ) := by
            rw [hD_eq, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_insert, Finset.mem_singleton]
            tauto
          have hX1 : (incidentEdges G v ∩ B).card = 1 :=
            card_incident_colorEdges_of_notMem_zero hcubic hφ hb hv_not_D
          have hXa1 : (incidentEdges G v ∩ colorEdges φ a).card = 1 :=
            card_incident_colorEdges_of_notMem_zero hcubic hφ ha hv_not_D
          have hkab_eq :
              incidentEdges G v ∩ kempeEdges φ a b =
              (incidentEdges G v ∩ colorEdges φ a) ∪ (incidentEdges G v ∩ B) := by
            ext e; simp [B, kempeEdges, colorEdges, and_or_left]
          have hkab_disj :
              Disjoint (incidentEdges G v ∩ colorEdges φ a) (incidentEdges G v ∩ B) := by
            rw [Finset.disjoint_left]
            intro e ha_e hb_e
            simp only [B, colorEdges, Finset.mem_inter, Finset.mem_filter] at ha_e hb_e
            exact hab (ha_e.2.2.symm.trans hb_e.2.2)
          have hkab2 : (incidentEdges G v ∩ kempeEdges φ a b).card = 2 := by
            rw [hkab_eq, Finset.card_union_of_disjoint hkab_disj, hXa1, hX1]
          have hpar := card_incidentEdges_inter_trail_zmod2 hcubic.1 T v
          have hne_pv : p ≠ v := fun h => hvp h.symm
          have hne_qv : q ≠ v := fun h => hvq h.symm
          simp only [hne_pv, hne_qv, ↓reduceIte, add_zero] at hpar
          rcases zmod2_cast_le_two_eq_zero (hle2_T v) hpar with hY0 | hY2
          · rw [Finset.card_eq_zero] at hY0
            simp [hY0, hX1]
          · have hY_eq_kab :
                incidentEdges G v ∩ T.edgeSet = incidentEdges G v ∩ kempeEdges φ a b :=
              Finset.eq_of_subset_of_card_le
                (Finset.inter_subset_inter_left hT_kempe) (by omega)
            have hX_sub_Y : incidentEdges G v ∩ B ⊆ incidentEdges G v ∩ T.edgeSet := by
              rw [hY_eq_kab, hkab_eq]
              exact Finset.subset_union_right
            rw [card_symmDiff_of_subset_right hX_sub_Y, hY2, hX1]
  let F := Finset.univ \ M
  have hF : IsTwoFactor G F := isTwoFactor_compl_of_isOneFactor hcubic hM
  have hc_prop := klein_third_nonzero a b ha hb hab
  let c := a + b
  have hc0 : c ≠ 0 := hc_prop.1
  have hca : c ≠ a := hc_prop.2.1
  have hcb : c ≠ b := hc_prop.2.2
  let Fc := insert e₂ (colorEdges φ c)
  have hFc_sub : Fc ⊆ F := by
    intro e he
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ e, ?_⟩
    intro hm
    simp only [Fc, colorEdges, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and] at he
    simp only [M, K, B, colorEdges, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rcases he with rfl | hec
    · rcases hm with heq | (⟨hcb', _⟩ | ⟨ht, _⟩)
      · exact he₁₂ heq.symm
      · exact hb (hcb'.symm.trans he₂_zero)
      · have hk := hT_kempe ht
        simp only [kempeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rcases hk with hca' | hcb'
        · exact ha (hca'.symm.trans he₂_zero)
        · exact hb (hcb'.symm.trans he₂_zero)
    · rcases hm with rfl | (⟨hcb', _⟩ | ⟨ht, _⟩)
      · exact hc0 (hec.symm.trans he₁_zero)
      · exact hcb (hec.symm.trans hcb')
      · have hk := hT_kempe ht
        simp only [kempeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rcases hk with hca' | hcb'
        · exact hca (hec.symm.trans hca')
        · exact hcb (hec.symm.trans hcb')
  have he₂_not_c : e₂ ∉ colorEdges φ c := by
    simp [colorEdges, he₂_zero, hc0.symm]
  have hhit : ∀ C ∈ factorComponents G F, Odd C.card → (C ∩ ({r, s} : Finset V)).Nonempty := by
    intro C hC hodd
    rw [factorComponents, Finset.mem_image] at hC
    rcases hC with ⟨v₀, _, rfl⟩
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdeg1 : ∀ w ∈ compOf G F v₀, (incidentEdges G w ∩ Fc).card = 1 := by
      intro w hw
      have hw_not_rs : ¬(w = r ∨ w = s) := by
        intro hrs
        have hmem : w ∈ compOf G F v₀ ∩ ({r, s} : Finset V) := by
          rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨hw, hrs⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty w hmem
      by_cases hwpq : w = p ∨ w = q
      · have he₂_in : e₂ ∈ incidentEdges G w := (he₂_inc_iff w).mpr hwpq
        have hins :
            incidentEdges G w ∩ Fc = insert e₂ (incidentEdges G w ∩ colorEdges φ c) := by
          ext e; simp only [Fc, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hi, rfl | hc'⟩; exact Or.inl rfl; exact Or.inr ⟨hi, hc'⟩
          · rintro (rfl | ⟨hi, hc'⟩); exact ⟨he₂_in, Or.inl rfl⟩; exact ⟨hi, Or.inr hc'⟩
        have hnot_i : e₂ ∉ incidentEdges G w ∩ colorEdges φ c :=
          fun hm => he₂_not_c (Finset.mem_inter.mp hm).2
        rw [hins, Finset.card_insert_of_notMem hnot_i]
        have hc0_w : (incidentEdges G w ∩ colorEdges φ c).card = 0 := by
          rcases hwpq with rfl | rfl
          · exact card_colorEdges_zero_of_hasPartnerColor_ne hcubic hφ hle2 hp_D hp hc0 hca
          · exact card_colorEdges_zero_of_hasPartnerColor_ne hcubic hφ hle2 hq_D hq hc0 hcb
        omega
      · have he₂_nin : e₂ ∉ incidentEdges G w := fun h => hwpq ((he₂_inc_iff w).mp h)
        have hins : incidentEdges G w ∩ Fc = incidentEdges G w ∩ colorEdges φ c := by
          ext e; simp only [Fc, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hi, rfl | hc'⟩; exact False.elim (he₂_nin hi); exact ⟨hi, hc'⟩
          · rintro ⟨hi, hc'⟩; exact ⟨hi, Or.inr hc'⟩
        have hw_not_D : w ∉ edgeEndpoints G (zeroEdges φ) := by
          rw [hD_eq, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_insert, Finset.mem_singleton]
          tauto
        rw [hins]
        exact card_incident_colorEdges_of_notMem_zero hcubic hφ hc0 hw_not_D
    exact not_odd_card_compOf_of_unit_submatching G F Fc
      (fun e _ => hcubic.1 e) hFc_sub hdeg1 hodd
  refine ⟨F, hF, ?_⟩
  exact (oddComponentCount_le_card_of_hitting G F ({r, s} : Finset V) hhit).trans
    ((Finset.card_insert_le r {s}).trans (by simp))

/-! ### Single-Vertex Kempe Bypass and `r_f(G) ≤ 2 → ω(G) ≤ 4` -/

private lemma mem_compOf_sdiff_single_evenFactor {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {H : Finset E} (hEven : IsEvenFactor G H)
    {u₁ u₂ y : V} (hu₁_y : u₁ ≠ y) (hu₁_u₂ : u₁ ≠ u₂)
    (hconn : u₂ ∈ compOf G H y) :
    u₂ ∈ compOf G (H \ incidentEdges G u₁) y := by
  let H' := H \ incidentEdges G u₁
  by_contra hnot
  let R₁ := compOf G H' y
  let R₂ := compOf G H' u₂
  have hne_R : R₁ ≠ R₂ := by
    intro heq
    apply hnot
    change u₂ ∈ R₁
    rw [heq]
    exact mem_compOf_self G H' u₂
  have hdisj_R : Disjoint R₁ R₂ := disjoint_compOf_of_ne G H' hne_R
  have hnot_u₁ : ∀ {z : V}, u₁ ≠ z → u₁ ∉ compOf G H' z := by
    intro z huz hu_in
    have hz_in : z ∈ compOf G H' u₁ := by
      rw [compOf_eq_of_mem G H' hu_in]; exact mem_compOf_self G H' z
    rw [mem_compOf_iff] at hz_in
    cases hz_in using Relation.ReflTransGen.head_induction_on with
    | refl => exact huz rfl
    | @head _ w hadj _ =>
      rcases hadj with ⟨e, he, hdir⟩
      rw [Finset.mem_sdiff] at he
      apply he.2
      simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hdir with ⟨hs, _⟩ | ⟨_, hd⟩
      · exact Or.inr hs
      · exact Or.inl hd
  have hu₁_R₁ : u₁ ∉ R₁ := hnot_u₁ hu₁_y
  have hu₁_R₂ : u₁ ∉ R₂ := hnot_u₁ hu₁_u₂
  have hcut_info :
      ∀ {z : V}, u₁ ∉ compOf G H' z →
        ∀ e ∈ cutEdges G (compOf G H' z) ∩ H,
          e ∈ incidentEdges G u₁ ∩ H ∧
          ((G.src e = u₁ ∧ G.dst e ∈ compOf G H' z) ∨
           (G.dst e = u₁ ∧ G.src e ∈ compOf G H' z)) := by
    intro z hu_z e he
    let R := compOf G H' z
    rw [Finset.mem_inter] at he
    have he_cross : CrossesCut G R e := (mem_cutEdges_iff G R e).mp he.1
    have he_not_H' : e ∉ H' := by
      intro he'
      have hadj : AdjIn G H' (G.src e) (G.dst e) := ⟨e, he', Or.inl ⟨rfl, rfl⟩⟩
      have hiff : G.src e ∈ R ↔ G.dst e ∈ R := by
        simp only [R, mem_compOf_iff]
        exact ⟨fun hs => hs.tail hadj, fun hd => hd.tail (adjIn_symm G H' hadj)⟩
      rcases he_cross with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · exact hd (hiff.mp hs)
      · exact hs (hiff.mpr hd)
    have he_inc : e ∈ incidentEdges G u₁ := by
      by_contra hni
      exact he_not_H' (Finset.mem_sdiff.mpr ⟨he.2, hni⟩)
    refine ⟨Finset.mem_inter.mpr ⟨he_inc, he.2⟩, ?_⟩
    simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he_inc
    rcases he_inc with hd_u | hs_u <;> rcases he_cross with ⟨hs_R, hd_R⟩ | ⟨hs_R, hd_R⟩
    · exact Or.inr ⟨hd_u, hs_R⟩
    · exact False.elim (hu_z (hd_u ▸ hd_R))
    · exact False.elim (hu_z (hs_u ▸ hs_R))
    · exact Or.inl ⟨hs_u, hd_R⟩
  have hsub₁ : cutEdges G R₁ ∩ H ⊆ incidentEdges G u₁ ∩ H :=
    fun e he => (hcut_info hu₁_R₁ e he).1
  have hsub₂ : cutEdges G R₂ ∩ H ⊆ incidentEdges G u₁ ∩ H :=
    fun e he => (hcut_info hu₁_R₂ e he).1
  have hdisj_cuts : Disjoint (cutEdges G R₁ ∩ H) (cutEdges G R₂ ∩ H) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases (hcut_info hu₁_R₁ e he1).2 with ⟨hs1, hd1⟩ | ⟨hd1, hs1⟩ <;>
    rcases (hcut_info hu₁_R₂ e he2).2 with ⟨hs2, hd2⟩ | ⟨hd2, hs2⟩
    · exact Finset.disjoint_left.mp hdisj_R hd1 hd2
    · exact hloop e (hs1.trans hd2.symm)
    · exact hloop e (hs2.trans hd1.symm)
    · exact Finset.disjoint_left.mp hdisj_R hs1 hs2
  have hcut_ne :
      ∀ {z w : V}, w ∈ compOf G H z → w ∉ compOf G H' z →
        (cutEdges G (compOf G H' z) ∩ H).Nonempty := by
    intro z w hw_H hw_not
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hclosed : ∀ x : V, Relation.ReflTransGen (AdjIn G H) z x → x ∈ compOf G H' z := by
      intro x hzx
      induction hzx with
      | refl => exact mem_compOf_self G H' z
      | @tail a b _ hadj ih =>
        by_contra hb_not
        rcases hadj with ⟨e, heH, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have hc : e ∈ cutEdges G (compOf G H' z) ∩ H :=
            Finset.mem_inter.mpr ⟨(mem_cutEdges_iff G _ e).mpr (Or.inl ⟨ih, hb_not⟩), heH⟩
          rw [hempty] at hc; exact Finset.notMem_empty e hc
        · have hc : e ∈ cutEdges G (compOf G H' z) ∩ H :=
            Finset.mem_inter.mpr ⟨(mem_cutEdges_iff G _ e).mpr (Or.inr ⟨hb_not, ih⟩), heH⟩
          rw [hempty] at hc; exact Finset.notMem_empty e hc
    exact hw_not (hclosed w ((mem_compOf_iff G H z w).mp hw_H))
  have hc1_ge2 : 2 ≤ (cutEdges G R₁ ∩ H).card :=
    two_le_card_cutEdges_inter_of_isEvenFactor hloop hEven (hcut_ne hconn hnot)
  have hy_H_u₂ : y ∈ compOf G H u₂ := by
    rw [compOf_eq_of_mem G H hconn]; exact mem_compOf_self G H y
  have hy_not_R₂ : y ∉ R₂ :=
    fun hy2 => Finset.disjoint_left.mp hdisj_R (mem_compOf_self G H' y) hy2
  have hc2_ge2 : 2 ≤ (cutEdges G R₂ ∩ H).card :=
    two_le_card_cutEdges_inter_of_isEvenFactor hloop hEven (hcut_ne hy_H_u₂ hy_not_R₂)
  have hunion_sub : (cutEdges G R₁ ∩ H) ∪ (cutEdges G R₂ ∩ H) ⊆ incidentEdges G u₁ ∩ H :=
    Finset.union_subset hsub₁ hsub₂
  have hcard4 : 4 ≤ (incidentEdges G u₁ ∩ H).card := by
    have hle := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj_cuts] at hle
    omega
  rcases hEven u₁ with h0 | h2 <;> omega

private lemma hasOddnessLe_four_of_avoiding_four_endpoints
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {e₁ e₂ : E} (he₁₂ : e₁ ≠ e₂) (hZ : zeroEdges φ = ({e₁, e₂} : Finset E))
    {r s p q : V}
    (he₁_ep : ({G.src e₁, G.dst e₁} : Finset V) = {r, s})
    (he₂_ep : ({G.src e₂, G.dst e₂} : Finset V) = {p, q})
    {cr cs cp cq c₃ : ZMod 2 × ZMod 2}
    (hr : HasPartnerColor G φ r cr) (hs : HasPartnerColor G φ s cs)
    (hp : HasPartnerColor G φ p cp) (hq : HasPartnerColor G φ q cq)
    (hc₃ : c₃ ≠ 0) (hne_r : c₃ ≠ cr) (hne_s : c₃ ≠ cs) (hne_p : c₃ ≠ cp) (hne_q : c₃ ≠ cq) :
    HasOddnessLe G 4 := by
  have hcard2 : (zeroEdges φ).card = 2 := by rw [hZ, Finset.card_pair he₁₂]
  have hle2 : (zeroEdges φ).card ≤ 2 := le_of_eq hcard2
  have hD_eq : edgeEndpoints G (zeroEdges φ) = ({r, s} : Finset V) ∪ {p, q} := by
    rw [hZ, edgeEndpoints_pair_eq, he₁_ep, he₂_ep]
  have havoid :
      ∀ v ∈ edgeEndpoints G (zeroEdges φ), (incidentEdges G v ∩ colorEdges φ c₃).card = 0 := by
    intro v hv
    have hv' := hv
    rw [hD_eq, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_insert, Finset.mem_singleton] at hv'
    rcases hv' with (rfl | rfl) | (rfl | rfl)
    · exact card_colorEdges_zero_of_hasPartnerColor_ne hcubic hφ hle2 hv hr hc₃ hne_r
    · exact card_colorEdges_zero_of_hasPartnerColor_ne hcubic hφ hle2 hv hs hc₃ hne_s
    · exact card_colorEdges_zero_of_hasPartnerColor_ne hcubic hφ hle2 hv hp hc₃ hne_p
    · exact card_colorEdges_zero_of_hasPartnerColor_ne hcubic hφ hle2 hv hq hc₃ hne_q
  rcases hasOddnessLe_card_endpoints_of_avoiding_color hcubic hφ hle2 hc₃ havoid with ⟨F, hF, hcnt⟩
  refine ⟨F, hF, hcnt.trans ?_⟩
  calc
    (edgeEndpoints G (zeroEdges φ)).card ≤ 2 * (zeroEdges φ).card :=
      card_edgeEndpoints_le_two_mul G (zeroEdges φ)
    _ = 4 := by rw [hcard2]

private lemma kempeEdges_sdiff_eq_of_partner_avoid
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hle2 : (zeroEdges φ).card ≤ 2)
    {v : V} (hv : v ∈ edgeEndpoints G (zeroEdges φ))
    {cv a b : ZMod 2 × ZMod 2} (hcv : HasPartnerColor G φ v cv)
    (ha : a ≠ 0) (hb : b ≠ 0) (hac : a ≠ cv) (hbc : b ≠ cv) (S : Finset E) :
    (kempeEdges φ a b \ S) \ incidentEdges G v = kempeEdges φ a b \ S := by
  have ha0 := card_colorEdges_zero_of_hasPartnerColor_ne hcubic hφ hle2 hv hcv ha hac
  have hb0 := card_colorEdges_zero_of_hasPartnerColor_ne hcubic hφ hle2 hv hcv hb hbc
  rw [Finset.card_eq_zero] at ha0 hb0
  ext e
  simp only [Finset.mem_sdiff]
  refine ⟨fun h => h.1, fun h => ⟨h, fun hinc => ?_⟩⟩
  have hk := h.1
  simp only [kempeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  rcases hk with hca | hcb
  · have hm : e ∈ incidentEdges G v ∩ colorEdges φ a :=
      Finset.mem_inter.mpr ⟨hinc, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hca⟩⟩
    rw [ha0] at hm; exact Finset.notMem_empty e hm
  · have hm : e ∈ incidentEdges G v ∩ colorEdges φ b :=
      Finset.mem_inter.mpr ⟨hinc, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hcb⟩⟩
    rw [hb0] at hm; exact Finset.notMem_empty e hm

/-- Case I (`r_f ≤ 2`): one zero-edge has matching endpoint colors `(c₁, c₁)` and the other has
distinct endpoint colors `(c₂, c₃)`. -/
private lemma hasOddnessLe_four_of_same_edge_dup
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {e₁ e₂ : E} (he₁₂ : e₁ ≠ e₂) (hZ : zeroEdges φ = ({e₁, e₂} : Finset E))
    {r s p q : V}
    (he₁_ep : ({G.src e₁, G.dst e₁} : Finset V) = {r, s})
    (he₂_ep : ({G.src e₂, G.dst e₂} : Finset V) = {p, q})
    {c₁ c₂ c₃ : ZMod 2 × ZMod 2}
    (hr : HasPartnerColor G φ r c₁) (hs : HasPartnerColor G φ s c₁)
    (hp : HasPartnerColor G φ p c₂) (hq : HasPartnerColor G φ q c₃)
    (h23 : c₂ ≠ c₃) (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) :
    HasOddnessLe G 4 := by
  have hle2 : (zeroEdges φ).card ≤ 2 := by rw [hZ, Finset.card_pair he₁₂]
  have hD_eq : edgeEndpoints G (zeroEdges φ) = ({r, s} : Finset V) ∪ {p, q} := by
    rw [hZ, edgeEndpoints_pair_eq, he₁_ep, he₂_ep]
  have hr_D : r ∈ edgeEndpoints G (zeroEdges φ) := by simp [hD_eq]
  have hs_D : s ∈ edgeEndpoints G (zeroEdges φ) := by simp [hD_eq]
  by_cases hconn : q ∈ compOf G (kempeEdges φ c₂ c₃) p
  · have hsdiff_eq :
        kempeEdges φ c₂ c₃ \ (incidentEdges G r ∪ incidentEdges G s) = kempeEdges φ c₂ c₃ := by
      have h1 : (kempeEdges φ c₂ c₃ \ ∅) \ incidentEdges G r = kempeEdges φ c₂ c₃ \ ∅ :=
        kempeEdges_sdiff_eq_of_partner_avoid hcubic hφ hle2 hr_D hr hp.1 hq.1 h12.symm h13.symm ∅
      have h2 :
          (kempeEdges φ c₂ c₃ \ incidentEdges G r) \ incidentEdges G s =
          kempeEdges φ c₂ c₃ \ incidentEdges G r :=
        kempeEdges_sdiff_eq_of_partner_avoid hcubic hφ hle2 hs_D hs hp.1 hq.1 h12.symm h13.symm
          (incidentEdges G r)
      simp only [Finset.sdiff_empty] at h1
      rw [sdiff_union_eq, h2, h1]
    rw [← hsdiff_eq, mem_compOf_iff] at hconn
    rcases nonempty_trail_of_reflTransGen G _ hconn with ⟨T⟩
    rcases hasOddnessLe_two_of_trail_between_zero_endpoints hcubic hφ he₁₂ hZ he₁_ep he₂_ep
      hp.1 hq.1 h23 hp hq hr hs h13 h13 T with ⟨F, hF, hcnt⟩
    exact ⟨F, hF, hcnt.trans (by norm_num)⟩
  · -- `q ∉ compOf ... p`, so `p ∉ compOf ... q`; swap `(c₂ ↔ c₃)` on `compOf ... q`
    have hp_not : p ∉ compOf G (kempeEdges φ c₂ c₃) q := by
      intro hp_in
      apply hconn
      rw [compOf_eq_of_mem G _ hp_in]
      exact mem_compOf_self G _ q
    let φ' := kempeSwapComponent G φ c₂ c₃ q
    have hφ' : IsCirculation G φ' := isCirculation_kempeSwapComponent hφ hp.1 hq.1 q
    have hZ' : zeroEdges φ' = ({e₁, e₂} : Finset E) := by
      rw [zeroEdges_kempeSwapComponent G φ hp.1 hq.1 q, hZ]
    have hswap_c₁ : kleinSwap c₂ c₃ c₁ = c₁ := kleinSwap_fix c₂ c₃ c₁ h12 h13
    have hswap_c₃ : kleinSwap c₂ c₃ c₃ = c₂ := by simp [kleinSwap, h23.symm]
    have hr' : HasPartnerColor G φ' r c₁ := by
      by_cases hr_in : r ∈ compOf G (kempeEdges φ c₂ c₃) q
      ·have h := hasPartnerColor_kempeSwapComponent_mem hp.1 hq.1 hr_in hr
       rwa [hswap_c₁] at h
      · exact hasPartnerColor_kempeSwapComponent_notMem c₂ c₃ hr_in hr
    have hs' : HasPartnerColor G φ' s c₁ := by
      by_cases hs_in : s ∈ compOf G (kempeEdges φ c₂ c₃) q
      · have h := hasPartnerColor_kempeSwapComponent_mem hp.1 hq.1 hs_in hs
        rwa [hswap_c₁] at h
      · exact hasPartnerColor_kempeSwapComponent_notMem c₂ c₃ hs_in hs
    have hp' : HasPartnerColor G φ' p c₂ :=
      hasPartnerColor_kempeSwapComponent_notMem c₂ c₃ hp_not hp
    have hq' : HasPartnerColor G φ' q c₂ := by
      have h := hasPartnerColor_kempeSwapComponent_mem hp.1 hq.1 (mem_compOf_self G _ q) hq
      rwa [hswap_c₃] at h
    exact hasOddnessLe_four_of_avoiding_four_endpoints hcubic hφ' he₁₂ hZ' he₁_ep he₂_ep
      hr' hs' hp' hq' hq.1 h13.symm h13.symm h23.symm h23.symm

/-- Case II (`r_f ≤ 2`): the duplicated partner color `c₁` appears once on `e₁` (`u₁`) and once on
`e₂` (`u₂`), while `x` on `e₁` has color `c₂` and `y` on `e₂` has color `c₃`. -/
private lemma hasOddnessLe_four_of_cross_edge_dup
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {e₁ e₂ : E} (he₁₂ : e₁ ≠ e₂) (hZ : zeroEdges φ = ({e₁, e₂} : Finset E))
    {u₁ x u₂ y : V}
    (he₁_ep : ({G.src e₁, G.dst e₁} : Finset V) = {u₁, x})
    (he₂_ep : ({G.src e₂, G.dst e₂} : Finset V) = {u₂, y})
    {c₁ c₂ c₃ : ZMod 2 × ZMod 2}
    (hu₁ : HasPartnerColor G φ u₁ c₁) (hx : HasPartnerColor G φ x c₂)
    (hu₂ : HasPartnerColor G φ u₂ c₁) (hy : HasPartnerColor G φ y c₃)
    (h23 : c₂ ≠ c₃) (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) :
    HasOddnessLe G 4 := by
  have hle2 : (zeroEdges φ).card ≤ 2 := by rw [hZ, Finset.card_pair he₁₂]
  have hdisj_ep : Disjoint ({u₁, x} : Finset V) ({u₂, y} : Finset V) := by
    rw [← he₁_ep, ← he₂_ep]
    exact disjoint_endpoints_of_zeroEdges_pair hcubic hφ he₁₂ hZ
  have hu₁_y : u₁ ≠ y := by
    rintro rfl
    exact Finset.disjoint_left.mp hdisj_ep (Finset.mem_insert_self u₁ {x})
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁))
  have hu₁_u₂ : u₁ ≠ u₂ := by
    rintro rfl
    exact Finset.disjoint_left.mp hdisj_ep (Finset.mem_insert_self u₁ {x})
      (Finset.mem_insert_self u₁ {y})
  have hD_eq : edgeEndpoints G (zeroEdges φ) = ({u₁, x} : Finset V) ∪ {u₂, y} := by
    rw [hZ, edgeEndpoints_pair_eq, he₁_ep, he₂_ep]
  have hx_D : x ∈ edgeEndpoints G (zeroEdges φ) := by simp [hD_eq]
  by_cases hconn : u₂ ∈ compOf G (kempeEdges φ c₁ c₃) y
  · have hconn' : u₂ ∈ compOf G (kempeEdges φ c₁ c₃ \ incidentEdges G u₁) y :=
      mem_compOf_sdiff_single_evenFactor hcubic.1
        (isEvenFactor_kempeEdges hcubic hφ hu₁.1 hy.1 h13) hu₁_y hu₁_u₂ hconn
    have hy_in : y ∈ compOf G (kempeEdges φ c₁ c₃ \ incidentEdges G u₁) u₂ := by
      rw [compOf_eq_of_mem G _ hconn']
      exact mem_compOf_self G _ y
    have hsdiff_eq :
        kempeEdges φ c₁ c₃ \ (incidentEdges G u₁ ∪ incidentEdges G x) =
        kempeEdges φ c₁ c₃ \ incidentEdges G u₁ := by
      rw [sdiff_union_eq]
      exact kempeEdges_sdiff_eq_of_partner_avoid hcubic hφ hle2 hx_D hx hu₁.1 hy.1 h12 h23.symm
        (incidentEdges G u₁)
    rw [← hsdiff_eq, mem_compOf_iff] at hy_in
    rcases nonempty_trail_of_reflTransGen G _ hy_in with ⟨T⟩
    rcases hasOddnessLe_two_of_trail_between_zero_endpoints hcubic hφ he₁₂ hZ he₁_ep he₂_ep
      hu₂.1 hy.1 h13 hu₂ hy hu₁ hx h13 h23 T with ⟨F, hF, hcnt⟩
    exact ⟨F, hF, hcnt.trans (by norm_num)⟩
  · let φ' := kempeSwapComponent G φ c₁ c₃ y
    have hφ' : IsCirculation G φ' := isCirculation_kempeSwapComponent hφ hu₁.1 hy.1 y
    have hZ' : zeroEdges φ' = ({e₁, e₂} : Finset E) := by
      rw [zeroEdges_kempeSwapComponent G φ hu₁.1 hy.1 y, hZ]
    have hswap_c₂ : kleinSwap c₁ c₃ c₂ = c₂ := kleinSwap_fix c₁ c₃ c₂ h12.symm h23
    have hswap_c₃ : kleinSwap c₁ c₃ c₃ = c₁ := by simp [kleinSwap, h13.symm]
    have hswap_c₁ : kleinSwap c₁ c₃ c₁ = c₃ := by simp [kleinSwap]
    have hx' : HasPartnerColor G φ' x c₂ := by
      by_cases hx_in : x ∈ compOf G (kempeEdges φ c₁ c₃) y
      · have h := hasPartnerColor_kempeSwapComponent_mem hu₁.1 hy.1 hx_in hx
        rwa [hswap_c₂] at h
      · exact hasPartnerColor_kempeSwapComponent_notMem c₁ c₃ hx_in hx
    have hu₂' : HasPartnerColor G φ' u₂ c₁ :=
      hasPartnerColor_kempeSwapComponent_notMem c₁ c₃ hconn hu₂
    have hy' : HasPartnerColor G φ' y c₁ := by
      have h := hasPartnerColor_kempeSwapComponent_mem hu₁.1 hy.1 (mem_compOf_self G _ y) hy
      rwa [hswap_c₃] at h
    by_cases hu₁_in : u₁ ∈ compOf G (kempeEdges φ c₁ c₃) y
    · have hu₁' : HasPartnerColor G φ' u₁ c₃ := by
        have h := hasPartnerColor_kempeSwapComponent_mem hu₁.1 hy.1 hu₁_in hu₁
        rwa [hswap_c₁] at h
      have hZ'_swap : zeroEdges φ' = ({e₂, e₁} : Finset E) := by
        rw [hZ', Finset.pair_comm]
      exact hasOddnessLe_four_of_same_edge_dup hcubic hφ' he₁₂.symm hZ'_swap he₂_ep he₁_ep
        hu₂' hy' hu₁' hx' h23.symm h13 h12
    · have hu₁' : HasPartnerColor G φ' u₁ c₁ :=
        hasPartnerColor_kempeSwapComponent_notMem c₁ c₃ hu₁_in hu₁
      exact hasOddnessLe_four_of_avoiding_four_endpoints hcubic hφ' he₁₂ hZ' he₁_ep he₂_ep
        hu₁' hx' hu₂' hy' hy.1 h13.symm h23.symm h13.symm h13.symm

private lemma four_nonzero_classify :
    ∀ cr cs cp cq : ZMod 2 × ZMod 2,
      cr ≠ 0 → cs ≠ 0 → cp ≠ 0 → cq ≠ 0 →
      (∃ c₃ : ZMod 2 × ZMod 2, c₃ ≠ 0 ∧ c₃ ≠ cr ∧ c₃ ≠ cs ∧ c₃ ≠ cp ∧ c₃ ≠ cq) ∨
      (cr = cs ∧ cp ≠ cq ∧ cr ≠ cp ∧ cr ≠ cq) ∨
      (cp = cq ∧ cr ≠ cs ∧ cp ≠ cr ∧ cp ≠ cs) ∨
      (cr = cp ∧ cs ≠ cq ∧ cr ≠ cs ∧ cr ≠ cq) ∨
      (cr = cq ∧ cs ≠ cp ∧ cr ≠ cs ∧ cr ≠ cp) ∨
      (cs = cp ∧ cr ≠ cq ∧ cs ≠ cr ∧ cs ≠ cq) ∨
      (cs = cq ∧ cr ≠ cp ∧ cs ≠ cr ∧ cs ≠ cp) := by
  intro cr cs cp cq hcr hcs hcp hcq
  by_cases hrs : cr = cs
  · by_cases hpq : cp = cq
    · rcases exists_nonzero_ne_pair cr cp with ⟨c₃, hc₃, h1, h2⟩
      exact Or.inl ⟨c₃, hc₃, h1, by rwa [← hrs], h2, by rwa [← hpq]⟩
    · by_cases hrp : cr = cp
      · rcases exists_nonzero_ne_pair cr cq with ⟨c₃, hc₃, h1, h2⟩
        exact Or.inl ⟨c₃, hc₃, h1, by rwa [← hrs], by rwa [← hrp], h2⟩
      · by_cases hrq : cr = cq
        · rcases exists_nonzero_ne_pair cr cp with ⟨c₃, hc₃, h1, h2⟩
          exact Or.inl ⟨c₃, hc₃, h1, by rwa [← hrs], h2, by rwa [← hrq]⟩
        · exact Or.inr (Or.inl ⟨hrs, hpq, hrp, hrq⟩)
  · by_cases hpq : cp = cq
    · by_cases hpr : cp = cr
      · rcases exists_nonzero_ne_pair cr cs with ⟨c₃, hc₃, h1, h2⟩
        exact Or.inl ⟨c₃, hc₃, h1, h2, by rwa [hpr], by rwa [← hpq, hpr]⟩
      · by_cases hps : cp = cs
        · rcases exists_nonzero_ne_pair cr cs with ⟨c₃, hc₃, h1, h2⟩
          exact Or.inl ⟨c₃, hc₃, h1, h2, by rwa [hps], by rwa [← hpq, hps]⟩
        · exact Or.inr (Or.inr (Or.inl ⟨hpq, hrs, hpr, hps⟩))
    · by_cases hrp : cr = cp
      · by_cases hsq : cs = cq
        · rcases exists_nonzero_ne_pair cr cs with ⟨c₃, hc₃, h1, h2⟩
          exact Or.inl ⟨c₃, hc₃, h1, h2, by rwa [← hrp], by rwa [← hsq]⟩
        · have hrq : cr ≠ cq := fun h => hpq (hrp.symm.trans h)
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hrp, hsq, hrs, hrq⟩)))
      · by_cases hrq : cr = cq
        · by_cases hsp : cs = cp
          · rcases exists_nonzero_ne_pair cr cs with ⟨c₃, hc₃, h1, h2⟩
            exact Or.inl ⟨c₃, hc₃, h1, h2, by rwa [← hsp], by rwa [← hrq]⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hrq, hsp, hrs, hrp⟩))))
        · by_cases hsp : cs = cp
          · have hscq : cs ≠ cq := fun h => hpq (hsp.symm.trans h)
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsp, hrq, Ne.symm hrs, hscq⟩)))))
          · have h4 : ∀ x : ZMod 2 × ZMod 2,
                x = 0 ∨ x = (1, 0) ∨ x = (0, 1) ∨ x = (1, 1) := by decide
            have hsq : cs = cq := by
              rcases h4 cr with rfl | rfl | rfl | rfl <;>
              rcases h4 cs with rfl | rfl | rfl | rfl <;>
              rcases h4 cp with rfl | rfl | rfl | rfl <;>
              rcases h4 cq with rfl | rfl | rfl | rfl <;>
              tauto
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsq, hrp, Ne.symm hrs, hsp⟩)))))

/-- **Main Low-Flow-Resistance Theorem (`r_f(G) ≤ 2 → ω(G) ≤ 4`)**:
every finite loopless cubic graph `G` with flow resistance `r_f(G) ≤ 2` has oddness `ω(G) ≤ 4`. -/
theorem oddness_le_four_of_flowResistance_le_two
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hrf : flowResistance G ≤ 2) :
    oddness G ≤ 4 := by
  by_cases hle1 : flowResistance G ≤ 1
  · exact (oddness_le_two_of_flowResistance_le_one hcubic hle1).trans (by norm_num)
  · have hrf_le2 : HasFlowResistanceLe G 2 := (flowResistance_le_iff G 2).mp hrf
    rcases (hasFlowResistanceLe_iff_kleinFourZerosLe G 2).mp hrf_le2 with ⟨φ, hφ, hcard⟩
    have hcard2 : (zeroEdges φ).card = 2 := by
      by_contra hne2
      have hcard_le1 : (zeroEdges φ).card ≤ 1 := by omega
      have h1 : flowResistance G ≤ 1 :=
        (flowResistance_le_iff G 1).mpr ((hasFlowResistanceLe_iff_kleinFourZerosLe G 1).mpr
          ⟨φ, hφ, hcard_le1⟩)
      exact hle1 h1
    have hle2 : (zeroEdges φ).card ≤ 2 := le_of_eq hcard2
    rcases Finset.card_eq_two.mp hcard2 with ⟨e₁, e₂, he₁₂, hZ⟩
    let r := G.src e₁
    let s := G.dst e₁
    let p := G.src e₂
    let q := G.dst e₂
    have he₁_ep : ({G.src e₁, G.dst e₁} : Finset V) = {r, s} := rfl
    have he₂_ep : ({G.src e₂, G.dst e₂} : Finset V) = {p, q} := rfl
    have hD_eq : edgeEndpoints G (zeroEdges φ) = ({r, s} : Finset V) ∪ {p, q} := by
      rw [hZ, edgeEndpoints_pair_eq]
    have hr_D : r ∈ edgeEndpoints G (zeroEdges φ) := by simp [hD_eq]
    have hs_D : s ∈ edgeEndpoints G (zeroEdges φ) := by simp [hD_eq]
    have hp_D : p ∈ edgeEndpoints G (zeroEdges φ) := by simp [hD_eq]
    have hq_D : q ∈ edgeEndpoints G (zeroEdges φ) := by simp [hD_eq]
    rcases (exists_vertexColor_of_mem_zero_le_two hcubic hφ hle2 hr_D).2 with ⟨cr, hcr0, hcr2, _⟩
    rcases (exists_vertexColor_of_mem_zero_le_two hcubic hφ hle2 hs_D).2 with ⟨cs, hcs0, hcs2, _⟩
    rcases (exists_vertexColor_of_mem_zero_le_two hcubic hφ hle2 hp_D).2 with ⟨cp, hcp0, hcp2, _⟩
    rcases (exists_vertexColor_of_mem_zero_le_two hcubic hφ hle2 hq_D).2 with ⟨cq, hcq0, hcq2, _⟩
    have hr : HasPartnerColor G φ r cr := ⟨hcr0, hcr2⟩
    have hs : HasPartnerColor G φ s cs := ⟨hcs0, hcs2⟩
    have hp : HasPartnerColor G φ p cp := ⟨hcp0, hcp2⟩
    have hq : HasPartnerColor G φ q cq := ⟨hcq0, hcq2⟩
    apply oddness_le_of_hasOddnessLe
    rcases four_nonzero_classify cr cs cp cq hcr0 hcs0 hcp0 hcq0 with
      ⟨c₃, hc₃, h1, h2, h3, h4⟩ |
      ⟨heq, hne, h1, h2⟩ | ⟨heq, hne, h1, h2⟩ |
      ⟨heq, hne, h1, h2⟩ | ⟨heq, hne, h1, h2⟩ |
      ⟨heq, hne, h1, h2⟩ | ⟨heq, hne, h1, h2⟩
    · exact hasOddnessLe_four_of_avoiding_four_endpoints hcubic hφ he₁₂ hZ he₁_ep he₂_ep
        hr hs hp hq hc₃ h1 h2 h3 h4
    · subst heq
      exact hasOddnessLe_four_of_same_edge_dup hcubic hφ he₁₂ hZ he₁_ep he₂_ep
        hr hs hp hq hne h1 h2
    · subst heq
      have hZ_swap : zeroEdges φ = ({e₂, e₁} : Finset E) := by rw [hZ, Finset.pair_comm]
      exact hasOddnessLe_four_of_same_edge_dup hcubic hφ he₁₂.symm hZ_swap he₂_ep he₁_ep
        hp hq hr hs hne h1 h2
    · subst heq
      exact hasOddnessLe_four_of_cross_edge_dup hcubic hφ he₁₂ hZ he₁_ep he₂_ep
        hr hs hp hq hne h1 h2
    · subst heq
      have he₂_swap : ({G.src e₂, G.dst e₂} : Finset V) = {q, p} := by
        rw [he₂_ep, Finset.pair_comm]
      exact hasOddnessLe_four_of_cross_edge_dup hcubic hφ he₁₂ hZ he₁_ep he₂_swap
        hr hs hq hp hne h1 h2
    · subst heq
      have he₁_swap : ({G.src e₁, G.dst e₁} : Finset V) = {s, r} := by
        rw [he₁_ep, Finset.pair_comm]
      exact hasOddnessLe_four_of_cross_edge_dup hcubic hφ he₁₂ hZ he₁_swap he₂_ep
        hs hr hp hq hne h1 h2
    · subst heq
      have he₁_swap : ({G.src e₁, G.dst e₁} : Finset V) = {s, r} := by
        rw [he₁_ep, Finset.pair_comm]
      have he₂_swap : ({G.src e₂, G.dst e₂} : Finset V) = {q, p} := by
        rw [he₂_ep, Finset.pair_comm]
      exact hasOddnessLe_four_of_cross_edge_dup hcubic hφ he₁₂ hZ he₁_swap he₂_swap
        hs hr hq hp hne h1 h2

end TruthMines.TutteFiveFlowConjecture
