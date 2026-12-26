module

public import TruthMines.Results.TutteFiveFlowConjecture.KempeTwoZeros

/-!
# `K_{1,3}` Hub-Claw Klein-Four Zero Configuration and Partner-Color Structure

Defines `IsHubClawZero G φ h e₁ e₂ e₃ u₁ u₂ u₃` for `4`-endpoint `K_{1,3}` hub-claw Klein-four
circulations on loopless cubic multigraphs (`zeroEdges φ = incidentEdges G h`) and establishes
spoke permutations and unique
nonzero partner colors at each hub leaf.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.Results.TutteFiveFlowUnitVectors

/-- Explicit `K_{1,3}` hub-claw zero configuration of a Klein-four circulation `φ` centered at `h`
with distinct spokes `e₁, e₂, e₃` and pairwise distinct neighbor leaves `u₁, u₂, u₃`. -/
structure IsHubClawZero {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (φ : E → ZMod 2 × ZMod 2)
    (h : V) (e₁ e₂ e₃ : E) (u₁ u₂ u₃ : V) : Prop where
  zero_eq : zeroEdges φ = incidentEdges G h
  inc_h : incidentEdges G h = ({e₁, e₂, e₃} : Finset E)
  ne12_e : e₁ ≠ e₂
  ne13_e : e₁ ≠ e₃
  ne23_e : e₂ ≠ e₃
  ne12_u : u₁ ≠ u₂
  ne13_u : u₁ ≠ u₃
  ne23_u : u₂ ≠ u₃
  ep1 : ({G.src e₁, G.dst e₁} : Finset V) = {h, u₁}
  ep2 : ({G.src e₂, G.dst e₂} : Finset V) = {h, u₂}
  ep3 : ({G.src e₃, G.dst e₃} : Finset V) = {h, u₃}

lemma IsHubClawZero.swap23 {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {φ : E → ZMod 2 × ZMod 2}
    {h : V} {e₁ e₂ e₃ : E} {u₁ u₂ u₃ : V}
    (hc : IsHubClawZero G φ h e₁ e₂ e₃ u₁ u₂ u₃) :
    IsHubClawZero G φ h e₁ e₃ e₂ u₁ u₃ u₂ where
  zero_eq := hc.zero_eq
  inc_h := by rw [hc.inc_h]; ext e; simp; tauto
  ne12_e := hc.ne13_e
  ne13_e := hc.ne12_e
  ne23_e := hc.ne23_e.symm
  ne12_u := hc.ne13_u
  ne13_u := hc.ne12_u
  ne23_u := hc.ne23_u.symm
  ep1 := hc.ep1
  ep2 := hc.ep3
  ep3 := hc.ep2

lemma IsHubClawZero.swap12 {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {φ : E → ZMod 2 × ZMod 2}
    {h : V} {e₁ e₂ e₃ : E} {u₁ u₂ u₃ : V}
    (hc : IsHubClawZero G φ h e₁ e₂ e₃ u₁ u₂ u₃) :
    IsHubClawZero G φ h e₂ e₁ e₃ u₂ u₁ u₃ where
  zero_eq := hc.zero_eq
  inc_h := by rw [hc.inc_h]; ext e; simp; tauto
  ne12_e := hc.ne12_e.symm
  ne13_e := hc.ne23_e
  ne23_e := hc.ne13_e
  ne12_u := hc.ne12_u.symm
  ne13_u := hc.ne23_u
  ne23_u := hc.ne13_u
  ep1 := hc.ep2
  ep2 := hc.ep1
  ep3 := hc.ep3

lemma inc_iff_of_ep {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {e : E} {a b : V}
    (hep : ({G.src e, G.dst e} : Finset V) = {a, b}) (v : V) :
    e ∈ incidentEdges G v ↔ (v = a ∨ v = b) := by
  have hm : v ∈ ({G.src e, G.dst e} : Finset V) ↔ (v = a ∨ v = b) := by rw [hep]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | rfl)
    · exact hm.mp (Or.inr rfl)
    · exact hm.mp (Or.inl rfl)
  · intro hab
    rcases hm.mpr hab with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

lemma IsHubClawZero.hub_ne_leaves {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {φ : E → ZMod 2 × ZMod 2} {h : V} {e₁ e₂ e₃ : E} {u₁ u₂ u₃ : V}
    (hc : IsHubClawZero G φ h e₁ e₂ e₃ u₁ u₂ u₃) :
    h ≠ u₁ ∧ h ≠ u₂ ∧ h ≠ u₃ := by
  have hne_ep : ∀ (e : E) (u : V), ({G.src e, G.dst e} : Finset V) = {h, u} → h ≠ u := by
    intro e u hep heq
    subst heq
    have hc2 : ({G.src e, G.dst e} : Finset V).card = 2 := Finset.card_pair (hloop e)
    rw [hep, Finset.insert_eq_of_mem (Finset.mem_singleton_self h), Finset.card_singleton] at hc2
    omega
  exact ⟨hne_ep e₁ u₁ hc.ep1, hne_ep e₂ u₂ hc.ep2, hne_ep e₃ u₃ hc.ep3⟩

lemma IsHubClawZero.edgeEndpoints_eq {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {φ : E → ZMod 2 × ZMod 2}
    {h : V} {e₁ e₂ e₃ : E} {u₁ u₂ u₃ : V}
    (hc : IsHubClawZero G φ h e₁ e₂ e₃ u₁ u₂ u₃) :
    edgeEndpoints G (zeroEdges φ) = ({h, u₁, u₂, u₃} : Finset V) := by
  ext v
  rw [mem_edgeEndpoints_iff, hc.zero_eq, hc.inc_h]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have h1 := inc_iff_of_ep hc.ep1 v
  have h2 := inc_iff_of_ep hc.ep2 v
  have h3 := inc_iff_of_ep hc.ep3 v
  constructor
  · rintro ⟨e, he⟩
    rcases Finset.mem_inter.mp he with ⟨hinc, hmem⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · rcases h1.mp hinc with rfl | rfl <;> simp
    · rcases h2.mp hinc with rfl | rfl <;> simp
    · rcases h3.mp hinc with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨e₁, Finset.mem_inter.mpr ⟨h1.mpr (Or.inl rfl), by simp⟩⟩
    · exact ⟨e₁, Finset.mem_inter.mpr ⟨h1.mpr (Or.inr rfl), by simp⟩⟩
    · exact ⟨e₂, Finset.mem_inter.mpr ⟨h2.mpr (Or.inr rfl), by simp⟩⟩
    · exact ⟨e₃, Finset.mem_inter.mpr ⟨h3.mpr (Or.inr rfl), by simp⟩⟩

/-- Every cubic vertex incident to exactly `1` zero edge of `φ` has a unique nonzero partner color
appearing on its other `2` incident edges (and `0` edges of the remaining `2` nonzero colors). -/
lemma exists_hasPartnerColor_of_zeroDeg_eq_one
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ) {u : V}
    (h1 : (incidentEdges G u ∩ zeroEdges φ).card = 1) :
    ∃ cu : ZMod 2 × ZMod 2, HasPartnerColor G φ u cu ∧
      ∀ c : ZMod 2 × ZMod 2, c ≠ 0 → c ≠ cu → (incidentEdges G u ∩ colorEdges φ c).card = 0 := by
  rcases exists_cubic_klein_triple hcubic hφ u with ⟨g₁, g₂, g₃, _, _, _, _, hsum, hcnt⟩
  have hrewZ : zeroEdges φ = Finset.univ.filter (fun e => decide (φ e = 0) = true) := by
    ext e; simp [zeroEdges]
  have htc0 : tripleCount (fun w => decide (w = 0)) (φ g₁) (φ g₂) (φ g₃) = 1 := by
    rw [← hcnt (fun w => decide (w = 0)), ← hrewZ, h1]
  have hdec : ∀ x y z : ZMod 2 × ZMod 2,
      x + y + z = 0 → tripleCount (fun w => decide (w = 0)) x y z = 1 →
      vertexPartnerColor x y z ≠ 0 ∧
      tripleCount (fun w => decide (w = vertexPartnerColor x y z)) x y z = 2 ∧
      ∀ c : ZMod 2 × ZMod 2, c ≠ 0 → c ≠ vertexPartnerColor x y z →
        tripleCount (fun w => decide (w = c)) x y z = 0 := by decide
  rcases hdec (φ g₁) (φ g₂) (φ g₃) hsum htc0 with ⟨hnz, h2, h0⟩
  let cu := vertexPartnerColor (φ g₁) (φ g₂) (φ g₃)
  have hrewC : ∀ c : ZMod 2 × ZMod 2,
      colorEdges φ c = Finset.univ.filter (fun e => decide (φ e = c) = true) := by
    intro c; ext e; simp [colorEdges]
  refine ⟨cu, ⟨hnz, ?_⟩, fun c hc hne => ?_⟩
  · rw [hrewC cu]; exact (hcnt (fun w => decide (w = cu))).trans h2
  · rw [hrewC c]; exact (hcnt (fun w => decide (w = c))).trans (h0 c hc hne)

lemma card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ) {u : V}
    (h1 : (incidentEdges G u ∩ zeroEdges φ).card = 1)
    {cu c : ZMod 2 × ZMod 2} (hcu : HasPartnerColor G φ u cu) (hc : c ≠ 0) (hne : c ≠ cu) :
    (incidentEdges G u ∩ colorEdges φ c).card = 0 := by
  rcases exists_hasPartnerColor_of_zeroDeg_eq_one hcubic hφ h1 with ⟨cu', _, h0'⟩
  have heq : cu = cu' := by
    by_contra hdiff
    have hz := h0' cu hcu.1 hdiff
    rw [hcu.2] at hz; omega
  subst heq
  exact h0' c hc hne

lemma IsHubClawZero.inter_zeroEdges_leaves {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {φ : E → ZMod 2 × ZMod 2} {h : V} {e₁ e₂ e₃ : E} {u₁ u₂ u₃ : V}
    (hc : IsHubClawZero G φ h e₁ e₂ e₃ u₁ u₂ u₃) :
    incidentEdges G u₁ ∩ zeroEdges φ = {e₁} ∧
    incidentEdges G u₂ ∩ zeroEdges φ = {e₂} ∧
    incidentEdges G u₃ ∩ zeroEdges φ = {e₃} := by
  rcases hc.hub_ne_leaves hloop with ⟨hh1, hh2, hh3⟩
  have h1 := inc_iff_of_ep hc.ep1
  have h2 := inc_iff_of_ep hc.ep2
  have h3 := inc_iff_of_ep hc.ep3
  refine ⟨?_, ?_, ?_⟩
  · ext e
    rw [Finset.mem_inter, hc.zero_eq, hc.inc_h]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, rfl | rfl | rfl⟩
      · rfl
      · rcases (h2 u₁).mp hi with heq | heq
        · exact False.elim (hh1 heq.symm)
        · exact False.elim (hc.ne12_u heq)
      · rcases (h3 u₁).mp hi with heq | heq
        · exact False.elim (hh1 heq.symm)
        · exact False.elim (hc.ne13_u heq)
    · rintro rfl
      exact ⟨(h1 u₁).mpr (Or.inr rfl), Or.inl rfl⟩
  · ext e
    rw [Finset.mem_inter, hc.zero_eq, hc.inc_h]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, rfl | rfl | rfl⟩
      · rcases (h1 u₂).mp hi with heq | heq
        · exact False.elim (hh2 heq.symm)
        · exact False.elim (hc.ne12_u heq.symm)
      · rfl
      · rcases (h3 u₂).mp hi with heq | heq
        · exact False.elim (hh2 heq.symm)
        · exact False.elim (hc.ne23_u heq)
    · rintro rfl
      exact ⟨(h2 u₂).mpr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
  · ext e
    rw [Finset.mem_inter, hc.zero_eq, hc.inc_h]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, rfl | rfl | rfl⟩
      · rcases (h1 u₃).mp hi with heq | heq
        · exact False.elim (hh3 heq.symm)
        · exact False.elim (hc.ne13_u heq.symm)
      · rcases (h2 u₃).mp hi with heq | heq
        · exact False.elim (hh3 heq.symm)
        · exact False.elim (hc.ne23_u heq.symm)
      · rfl
    · rintro rfl
      exact ⟨(h3 u₃).mpr (Or.inr rfl), Or.inr (Or.inr rfl)⟩

end TruthMines.Results.TutteFiveFlowConjecture
