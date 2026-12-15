import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TruthMines.TutteFiveFlowConjecture.Defs
import TruthMines.TutteFiveFlowConjecture.KleinFourFlow

/-!
# Local Klein-Four Cubic Structure, `ω'(G) ≤ 2 r_f(G)`, and `r_f(G) ≤ 1 → ω(G) ≤ 2`

Establishes local degree rules for `(ZMod 2 × ZMod 2)`-circulations on loopless cubic graphs,
the universal weak-oddness linear bound (`weakOddness_le_two_mul_flowResistance`), and the
low-flow-resistance `r_f(G) ≤ 1 → ω(G) ≤ 2` collapse (`oddness_le_two_of_flowResistance_le_one`).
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

lemma klein_third_nonzero :
    ∀ a b : ZMod 2 × ZMod 2, a ≠ 0 → b ≠ 0 → a ≠ b →
      (a + b) ≠ 0 ∧ (a + b) ≠ a ∧ (a + b) ≠ b := by decide

lemma kleinSwap_add :
    ∀ a b : ZMod 2 × ZMod 2, a ≠ 0 → b ≠ 0 →
      ∀ x y : ZMod 2 × ZMod 2,
        kleinSwap a b (x + y) = kleinSwap a b x + kleinSwap a b y := by decide

lemma kleinSwap_zero :
    ∀ a b : ZMod 2 × ZMod 2, a ≠ 0 → b ≠ 0 → kleinSwap a b 0 = 0 := by decide

lemma kleinSwap_eq_zero_iff :
    ∀ a b : ZMod 2 × ZMod 2, a ≠ 0 → b ≠ 0 →
      ∀ x : ZMod 2 × ZMod 2, kleinSwap a b x = 0 ↔ x = 0 := by decide

lemma kleinSwap_fix :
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
lemma exists_nonzero_ne_pair :
    ∀ a b : ZMod 2 × ZMod 2, ∃ c₃ : ZMod 2 × ZMod 2, c₃ ≠ 0 ∧ c₃ ≠ a ∧ c₃ ≠ b := by decide

/-- **`r_f(G) ≤ 1 → HasOddnessLe G 2`**: every finite loopless cubic multigraph with flow
resistance at most `1` admits an explicit `2`-factor with at most `2` odd connected components
(guaranteeing `2`-factor existence without assuming `IsBridgeless G`). -/
theorem hasOddnessLe_two_of_flowResistance_le_one
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hrf : flowResistance G ≤ 1) :
    HasOddnessLe G 2 := by
  have hle1 : HasFlowResistanceLe G 1 := (flowResistance_le_iff G 1).mp hrf
  rcases (hasFlowResistanceLe_iff_kleinFourZerosLe G 1).mp hle1 with ⟨φ, hφ, hcard⟩
  have hle2 : (zeroEdges φ).card ≤ 2 := hcard.trans (by norm_num)
  by_cases hempty : zeroEdges φ = ∅
  · have hD0 : edgeEndpoints G (zeroEdges φ) = ∅ := by simp [edgeEndpoints, hempty]
    have hc₃ : ((1, 0) : ZMod 2 × ZMod 2) ≠ 0 := by decide
    rcases hasOddnessLe_card_endpoints_of_avoiding_color hcubic hφ hle2 hc₃
      (fun v hv => by simp [hD0] at hv) with ⟨F, hF, hcnt⟩
    exact ⟨F, hF, hcnt.trans (by simp [hD0])⟩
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
    refine ⟨F, hF, hcnt.trans ?_⟩
    calc
      (edgeEndpoints G (zeroEdges φ)).card ≤ 2 * (zeroEdges φ).card :=
        card_edgeEndpoints_le_two_mul G (zeroEdges φ)
      _ = 2 := by rw [hcard1]

/-- **`r_f(G) ≤ 1 → ω(G) ≤ 2`**: every finite loopless cubic graph with flow resistance at most `1`
has oddness at most `2`. -/
theorem oddness_le_two_of_flowResistance_le_one
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hrf : flowResistance G ≤ 1) :
    oddness G ≤ 2 :=
  oddness_le_of_hasOddnessLe (hasOddnessLe_two_of_flowResistance_le_one hcubic hrf)

end TruthMines.TutteFiveFlowConjecture
