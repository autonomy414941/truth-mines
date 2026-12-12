import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Simplicial Collapse, Euler Invariance, and Subdivision-Invariant Ridge-Closed Barriers

Foundational pure-kernel combinatorial simple-homotopy module for
`TruthMines.ZeemanCollapsibilityConjecture` (E. C. Zeeman, *Topology* 1964;
I. Dynnikov, `arXiv:2608.23331`, Aug 2026).

Main results proved in this module:
1. **Euler Characteristic Invariance under Elementary Simplicial Collapse**
   (`eulerChar_eq_of_elementaryCollapse`, `eulerChar_eq_one_of_isCollapsible`):
   removing a free face `τ` together with its unique proper coface `σ` (`|σ| = |τ| + 1`)
   cancels `(-1)^(|τ| + 1) + (-1)^(|σ| + 1) = 0`, so every simplicially collapsible
   finite complex has Euler characteristic `1`.
2. **Ridge-Closed Core Persistence and Non-Collapsibility Barrier**
   (`subset_of_collapsesTo_of_ridgeClosedFamily`, `not_isCollapsible_of_ridgeClosedFamily`):
   in any finite simplicial complex `K` of vertex-cardinality bounded by `d + 1`,
   whenever a nonempty set `S ⊆ K` of `(d + 1)`-element simplices satisfies the
   ridge-closed condition that every `d`-element face of every `σ ∈ S` lies in at
   least two simplices of `S`, no sequence of elementary simplicial collapses from `K`
   can ever remove any simplex of `S`; in particular, for `d ≥ 1`, `K` is not collapsible.
3. **Stellar Edge Subdivision Invariance of Ridge-Closed Triangle Families**
   (`isRidgeClosedFamily_stellarSubdivideEdge`,
    `isRidgeClosedFamily_of_iteratedEdgeSubdivision`,
    `not_isCollapsible_of_iteratedEdgeSubdivision`):
   subdividing any edge `{u, v}` by a fresh vertex `w` preserves the ridge-closed
   triangle condition (`d = 2`) and nonemptiness, proving that no finite sequence of
   stellar edge subdivisions can ever render a ridge-closed 2-complex collapsible.
-/

set_option autoImplicit false

namespace TruthMines.ZeemanCollapsibilityConjecture

open scoped BigOperators

/-- A finite abstract simplicial complex on vertex type `V`: a finite family of
nonempty finite vertex sets closed under nonempty subsets. -/
structure FiniteSimplicialComplex (V : Type*) [DecidableEq V] where
  simplices : Finset (Finset V)
  nonempty_of_mem : ∀ {σ : Finset V}, σ ∈ simplices → σ.Nonempty
  down_closed : ∀ {σ τ : Finset V}, σ ∈ simplices → τ.Nonempty → τ ⊆ σ → τ ∈ simplices

namespace FiniteSimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- Combinatorial Euler characteristic `∑_{σ ∈ K} (-1)^(|σ| + 1)`. -/
def eulerChar (K : FiniteSimplicialComplex V) : ℤ :=
  ∑ σ ∈ K.simplices, (-1 : ℤ) ^ (σ.card + 1)

/-- `τ` is a free face of `σ` in `K` if `τ, σ ∈ K`, `τ ⊆ σ`, `|σ| = |τ| + 1`,
and every simplex of `K` containing `τ` is either `τ` or `σ`. -/
def IsFreeFacePair (K : FiniteSimplicialComplex V) (τ σ : Finset V) : Prop :=
  τ ∈ K.simplices ∧
  σ ∈ K.simplices ∧
  τ ⊆ σ ∧
  σ.card = τ.card + 1 ∧
  ∀ η ∈ K.simplices, τ ⊆ η → η = τ ∨ η = σ

lemma ne_of_isFreeFacePair {K : FiniteSimplicialComplex V} {τ σ : Finset V}
    (h : K.IsFreeFacePair τ σ) : τ ≠ σ := by
  intro hEq
  have hc := h.2.2.2.1
  rw [hEq] at hc
  omega

/-- `K'` is obtained from `K` by an elementary simplicial collapse across `(τ, σ)`. -/
def ElementaryCollapse (K K' : FiniteSimplicialComplex V) (τ σ : Finset V) : Prop :=
  K.IsFreeFacePair τ σ ∧ K'.simplices = (K.simplices.erase σ).erase τ

lemma simplices_subset_of_elementaryCollapse {K K' : FiniteSimplicialComplex V}
    {τ σ : Finset V} (h : ElementaryCollapse K K' τ σ) :
    K'.simplices ⊆ K.simplices := by
  intro μ hμ
  rw [h.2] at hμ
  exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hμ)

/-- Reflexive-transitive closure of elementary simplicial collapses. -/
inductive CollapsesTo : FiniteSimplicialComplex V → FiniteSimplicialComplex V → Prop
  | refl (K : FiniteSimplicialComplex V) : CollapsesTo K K
  | step {K K' K'' : FiniteSimplicialComplex V} {τ σ : Finset V} :
      ElementaryCollapse K K' τ σ → CollapsesTo K' K'' → CollapsesTo K K''

theorem CollapsesTo.trans {K K' K'' : FiniteSimplicialComplex V}
    (hAB : CollapsesTo K K') (hBC : CollapsesTo K' K'') :
    CollapsesTo K K'' := by
  induction hAB with
  | refl _ => exact hBC
  | step hstep _ ih => exact CollapsesTo.step hstep (ih hBC)

/-- A finite simplicial complex is collapsible if it collapses to a single-vertex complex. -/
def IsCollapsible (K : FiniteSimplicialComplex V) : Prop :=
  ∃ (v : V) (Kpt : FiniteSimplicialComplex V),
    Kpt.simplices = {({v} : Finset V)} ∧ CollapsesTo K Kpt

/-- Elementary simplicial collapse preserves the Euler characteristic. -/
theorem eulerChar_eq_of_elementaryCollapse {K K' : FiniteSimplicialComplex V}
    {τ σ : Finset V} (h : ElementaryCollapse K K' τ σ) :
    K'.eulerChar = K.eulerChar := by
  rcases h with ⟨hfree, hsimp⟩
  have hτ_mem : τ ∈ K.simplices := hfree.1
  have hσ_mem : σ ∈ K.simplices := hfree.2.1
  have hcard : σ.card = τ.card + 1 := hfree.2.2.2.1
  have hne : τ ≠ σ := ne_of_isFreeFacePair hfree
  have hτ_in_erase : τ ∈ K.simplices.erase σ := Finset.mem_erase.mpr ⟨hne, hτ_mem⟩
  unfold eulerChar
  rw [hsimp]
  have hsum_one :
      (∑ η ∈ (K.simplices.erase σ).erase τ, (-1 : ℤ) ^ (η.card + 1)) +
        (-1 : ℤ) ^ (τ.card + 1) =
      ∑ η ∈ K.simplices.erase σ, (-1 : ℤ) ^ (η.card + 1) :=
    Finset.sum_erase_add (K.simplices.erase σ) (fun η => (-1 : ℤ) ^ (η.card + 1)) hτ_in_erase
  have hsum_two :
      (∑ η ∈ K.simplices.erase σ, (-1 : ℤ) ^ (η.card + 1)) +
        (-1 : ℤ) ^ (σ.card + 1) =
      ∑ η ∈ K.simplices, (-1 : ℤ) ^ (η.card + 1) :=
    Finset.sum_erase_add K.simplices (fun η => (-1 : ℤ) ^ (η.card + 1)) hσ_mem
  have hcancel : (-1 : ℤ) ^ (τ.card + 1) + (-1 : ℤ) ^ (σ.card + 1) = 0 := by
    rw [hcard, pow_succ]
    ring
  linarith

/-- Multi-step simplicial collapse preserves the Euler characteristic. -/
theorem eulerChar_eq_of_collapsesTo {K K' : FiniteSimplicialComplex V}
    (h : CollapsesTo K K') : K'.eulerChar = K.eulerChar := by
  induction h with
  | refl _ => rfl
  | step hstep _ ih => exact ih.trans (eulerChar_eq_of_elementaryCollapse hstep)

/-- Every simplicially collapsible finite complex has Euler characteristic `1`. -/
theorem eulerChar_eq_one_of_isCollapsible {K : FiniteSimplicialComplex V}
    (h : K.IsCollapsible) : K.eulerChar = 1 := by
  rcases h with ⟨v, Kpt, hKpt, hcol⟩
  rw [← eulerChar_eq_of_collapsesTo hcol]
  unfold eulerChar
  rw [hKpt, Finset.sum_singleton, Finset.card_singleton]
  norm_num

/-- A family `S` of `(d + 1)`-element simplices is ridge-closed at dimension `d` if every
`σ ∈ S` has cardinality `d + 1` and every `d`-element subset `ρ ⊆ σ` is contained in
some second distinct simplex `σ' ∈ S`. -/
def IsRidgeClosedFamily (S : Finset (Finset V)) (d : ℕ) : Prop :=
  (∀ σ ∈ S, σ.card = d + 1) ∧
  ∀ σ ∈ S, ∀ ρ : Finset V, ρ ⊆ σ → ρ.card = d → ∃ σ' ∈ S, σ' ≠ σ ∧ ρ ⊆ σ'

/-- No elementary collapse of a complex `K` of simplex size `≤ d + 1` can delete any
member of a ridge-closed `(d + 1)`-family `S ⊆ K`. -/
theorem subset_of_elementaryCollapse_of_ridgeClosedFamily
    {K K' : FiniteSimplicialComplex V} {τ σ : Finset V} {S : Finset (Finset V)} {d : ℕ}
    (hdim : ∀ μ ∈ K.simplices, μ.card ≤ d + 1)
    (hS_sub : S ⊆ K.simplices) (hS_closed : IsRidgeClosedFamily S d)
    (hstep : ElementaryCollapse K K' τ σ) :
    S ⊆ K'.simplices := by
  rcases hstep with ⟨hfree, hsimp⟩
  intro η hηS
  have hηK : η ∈ K.simplices := hS_sub hηS
  have hη_card : η.card = d + 1 := hS_closed.1 η hηS
  rw [hsimp, Finset.mem_erase, Finset.mem_erase]
  refine ⟨?_, ?_, hηK⟩
  · intro hEq
    have hσ_le : σ.card ≤ d + 1 := hdim σ hfree.2.1
    have hcard : σ.card = τ.card + 1 := hfree.2.2.2.1
    rw [← hEq] at hcard
    omega
  · intro hEq
    have hτ_sub : τ ⊆ η := by
      simpa [hEq] using hfree.2.2.1
    have hτ_card : τ.card = d := by
      have hc : σ.card = τ.card + 1 := hfree.2.2.2.1
      rw [← hEq] at hc
      omega
    obtain ⟨σ', hσ'S, hσ'_ne, hτ_sub'⟩ := hS_closed.2 η hηS τ hτ_sub hτ_card
    have hσ'K : σ' ∈ K.simplices := hS_sub hσ'S
    rcases hfree.2.2.2.2 σ' hσ'K hτ_sub' with hEqτ | hEqσ
    · have hσ'_card : σ'.card = d + 1 := hS_closed.1 σ' hσ'S
      rw [hEqτ] at hσ'_card
      omega
    · apply hσ'_ne
      rw [hEqσ, hEq]

/-- Every ridge-closed `(d + 1)`-family `S ⊆ K` persists intact across arbitrary
multi-step simplicial collapse sequences. -/
theorem subset_of_collapsesTo_of_ridgeClosedFamily
    {K K' : FiniteSimplicialComplex V} {S : Finset (Finset V)} {d : ℕ}
    (hcol : CollapsesTo K K')
    (hdim : ∀ μ ∈ K.simplices, μ.card ≤ d + 1)
    (hS_sub : S ⊆ K.simplices) (hS_closed : IsRidgeClosedFamily S d) :
    S ⊆ K'.simplices := by
  induction hcol with
  | refl _ => exact hS_sub
  | @step Ka Kb Kc τ σ hstep _ ih =>
      have hsub' : S ⊆ Kb.simplices :=
        subset_of_elementaryCollapse_of_ridgeClosedFamily hdim hS_sub hS_closed hstep
      have hdim' : ∀ μ ∈ Kb.simplices, μ.card ≤ d + 1 := fun μ hμ =>
        hdim μ (simplices_subset_of_elementaryCollapse hstep hμ)
      exact ih hdim' hsub'

/-- **Ridge-Closed Non-Collapsibility Barrier**: any finite simplicial complex of dimension
at most `d` (`d ≥ 1`) containing a nonempty ridge-closed family of `d`-simplices
is not simplicially collapsible. -/
theorem not_isCollapsible_of_ridgeClosedFamily
    {K : FiniteSimplicialComplex V} {S : Finset (Finset V)} {d : ℕ}
    (hd : 1 ≤ d) (hS_nonempty : S.Nonempty)
    (hdim : ∀ μ ∈ K.simplices, μ.card ≤ d + 1)
    (hS_sub : S ⊆ K.simplices) (hS_closed : IsRidgeClosedFamily S d) :
    ¬ K.IsCollapsible := by
  rintro ⟨v, Kpt, hKpt, hcol⟩
  have hpers : S ⊆ Kpt.simplices :=
    subset_of_collapsesTo_of_ridgeClosedFamily hcol hdim hS_sub hS_closed
  rcases hS_nonempty with ⟨η, hηS⟩
  have hη_in : η ∈ Kpt.simplices := hpers hηS
  rw [hKpt, Finset.mem_singleton] at hη_in
  have hη_card : η.card = d + 1 := hS_closed.1 η hηS
  rw [hη_in, Finset.card_singleton] at hη_card
  omega

/-- Stellar edge subdivision of a triangle family `S` across edge `{u, v}` with new
midpoint vertex `w`: triangles containing `{u, v}` split into `(σ.erase v) ∪ {w}` and
`(σ.erase u) ∪ {w}`; all other triangles remain unchanged. -/
def stellarSubdivideEdge (S : Finset (Finset V)) (u v w : V) : Finset (Finset V) :=
  S.biUnion fun σ =>
    if {u, v} ⊆ σ then
      {insert w (σ.erase v), insert w (σ.erase u)}
    else
      {σ}

lemma nonempty_stellarSubdivideEdge {S : Finset (Finset V)} (hS : S.Nonempty) (u v w : V) :
    (stellarSubdivideEdge S u v w).Nonempty := by
  rcases hS with ⟨σ, hσ⟩
  by_cases huv : ({u, v} : Finset V) ⊆ σ
  · refine ⟨insert w (σ.erase v), Finset.mem_biUnion.mpr ⟨σ, hσ, ?_⟩⟩
    simp [huv]
  · refine ⟨σ, Finset.mem_biUnion.mpr ⟨σ, hσ, ?_⟩⟩
    simp [huv]

private lemma eq_of_insert_erase_eq {σ₁ σ₂ : Finset V} {v w : V}
    (hv₁ : v ∈ σ₁) (hv₂ : v ∈ σ₂) (hw₁ : w ∉ σ₁) (hw₂ : w ∉ σ₂)
    (hEq : insert w (σ₁.erase v) = insert w (σ₂.erase v)) :
    σ₁ = σ₂ := by
  have hnw₁ : w ∉ σ₁.erase v := fun h => hw₁ (Finset.mem_of_mem_erase h)
  have hnw₂ : w ∉ σ₂.erase v := fun h => hw₂ (Finset.mem_of_mem_erase h)
  have herase : σ₁.erase v = σ₂.erase v := by
    have h₁ : (insert w (σ₁.erase v)).erase w = σ₁.erase v := Finset.erase_insert hnw₁
    have h₂ : (insert w (σ₂.erase v)).erase w = σ₂.erase v := Finset.erase_insert hnw₂
    rw [← h₁, ← h₂, hEq]
  rw [← Finset.insert_erase hv₁, ← Finset.insert_erase hv₂, herase]

private lemma half_triangle_preserves_ridge
    {S : Finset (Finset V)} {u v w : V} {σ ρ : Finset V}
    (hS : IsRidgeClosedFamily S 2) (huv_ne : u ≠ v) (hw_fresh : ∀ η ∈ S, w ∉ η)
    (hσS : σ ∈ S) (huv_sub : ({u, v} : Finset V) ⊆ σ)
    (hρ_sub : ρ ⊆ insert w (σ.erase v)) (hρ_card : ρ.card = 2) :
    ∃ τ' ∈ stellarSubdivideEdge S u v w,
      τ' ≠ insert w (σ.erase v) ∧ ρ ⊆ τ' := by
  have huσ : u ∈ σ := huv_sub (by simp)
  have hvσ : v ∈ σ := huv_sub (by simp)
  have hwσ : w ∉ σ := hw_fresh σ hσS
  have hσ_card : σ.card = 3 := hS.1 σ hσS
  by_cases hwρ : w ∈ ρ
  · by_cases huρ : u ∈ ρ
    · have hρ_eq : ρ = {w, u} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · have hwu : w ≠ u := fun h => hwσ (h ▸ huσ)
          rw [hρ_card, Finset.card_pair hwu]
      have huv_card : ({u, v} : Finset V).card = 2 := Finset.card_pair huv_ne
      obtain ⟨σ₁, hσ₁S, hσ₁_ne, huv_sub₁⟩ := hS.2 σ hσS {u, v} huv_sub huv_card
      refine ⟨insert w (σ₁.erase v), ?_, ?_, ?_⟩
      · exact Finset.mem_biUnion.mpr ⟨σ₁, hσ₁S, by simp [huv_sub₁]⟩
      · intro hEq
        exact hσ₁_ne (eq_of_insert_erase_eq
          (huv_sub₁ (by simp)) hvσ (hw_fresh σ₁ hσ₁S) hwσ hEq)
      · rw [hρ_eq]
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨huv_ne, huv_sub₁ (by simp)⟩)
    · refine ⟨insert w (σ.erase u), ?_, ?_, ?_⟩
      · exact Finset.mem_biUnion.mpr ⟨σ, hσS, by simp [huv_sub]⟩
      · intro hEq
        have hu_in : u ∈ insert w (σ.erase v) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv_ne, huσ⟩)
        rw [← hEq] at hu_in
        simp only [Finset.mem_insert, Finset.mem_erase] at hu_in
        rcases hu_in with hEq_uw | ⟨hne_uu, _⟩
        · exact hwσ (hEq_uw ▸ huσ)
        · exact hne_uu rfl
      · intro x hx
        have hx' := hρ_sub hx
        simp only [Finset.mem_insert, Finset.mem_erase] at hx' ⊢
        rcases hx' with hxw | ⟨_, hxσ⟩
        · left; exact hxw
        · right; exact ⟨fun hxu => huρ (hxu ▸ hx), hxσ⟩
  · have hρ_sub_ev : ρ ⊆ σ.erase v := by
      intro x hx
      rcases Finset.mem_insert.mp (hρ_sub hx) with rfl | hx_ev
      · exact (hwρ hx).elim
      · exact hx_ev
    have hρ_sub_σ : ρ ⊆ σ := hρ_sub_ev.trans (Finset.erase_subset v σ)
    have hv_not_ρ : v ∉ ρ := fun hv => (Finset.mem_erase.mp (hρ_sub_ev hv)).1 rfl
    obtain ⟨σ₁, hσ₁S, hσ₁_ne, hρ_sub₁⟩ := hS.2 σ hσS ρ hρ_sub_σ hρ_card
    have h_not_uv₁ : ¬ (({u, v} : Finset V) ⊆ σ₁) := by
      intro huv₁
      have h_ev_card : (σ.erase v).card = 2 := by
        rw [Finset.card_erase_of_mem hvσ, hσ_card]
      have hρ_eq_ev : ρ = σ.erase v :=
        Finset.eq_of_subset_of_card_le hρ_sub_ev (by omega)
      have hσ_sub₁ : σ ⊆ σ₁ := by
        rw [← Finset.insert_erase hvσ, ← hρ_eq_ev]
        exact Finset.insert_subset (huv₁ (by simp)) hρ_sub₁
      have hσ₁_card : σ₁.card = 3 := hS.1 σ₁ hσ₁S
      exact hσ₁_ne (Finset.eq_of_subset_of_card_le hσ_sub₁ (by omega)).symm
    refine ⟨σ₁, Finset.mem_biUnion.mpr ⟨σ₁, hσ₁S, by simp [h_not_uv₁]⟩, ?_, hρ_sub₁⟩
    intro hEq
    have hw_in : w ∈ insert w (σ.erase v) := Finset.mem_insert_self w _
    rw [← hEq] at hw_in
    exact hw_fresh σ₁ hσ₁S hw_in

/-- **Stellar Edge Subdivision Preserves Ridge-Closed Triangle Families**:
subdividing any edge `{u, v}` (`u ≠ v`) by a fresh vertex `w` preserves `IsRidgeClosedFamily · 2`. -/
theorem isRidgeClosedFamily_stellarSubdivideEdge
    {S : Finset (Finset V)} {u v w : V}
    (hS : IsRidgeClosedFamily S 2) (huv_ne : u ≠ v) (hw_fresh : ∀ σ ∈ S, w ∉ σ) :
    IsRidgeClosedFamily (stellarSubdivideEdge S u v w) 2 := by
  refine ⟨?_, ?_⟩
  · intro τ hτ
    rcases Finset.mem_biUnion.mp hτ with ⟨σ, hσS, hτσ⟩
    have hσ_card : σ.card = 3 := hS.1 σ hσS
    have hwσ : w ∉ σ := hw_fresh σ hσS
    by_cases huv : ({u, v} : Finset V) ⊆ σ
    · simp only [huv, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hτσ
      rcases hτσ with rfl | rfl
      · have hnw : w ∉ σ.erase v := fun h => hwσ (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hnw,
            Finset.card_erase_of_mem (huv (by simp)), hσ_card]
      · have hnw : w ∉ σ.erase u := fun h => hwσ (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hnw,
            Finset.card_erase_of_mem (huv (by simp)), hσ_card]
    · simp only [huv, ↓reduceIte, Finset.mem_singleton] at hτσ
      rw [hτσ, hσ_card]
  · intro τ hτ ρ hρ_sub hρ_card
    rcases Finset.mem_biUnion.mp hτ with ⟨σ, hσS, hτσ⟩
    by_cases huv : ({u, v} : Finset V) ⊆ σ
    · simp only [huv, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hτσ
      rcases hτσ with rfl | rfl
      · exact half_triangle_preserves_ridge hS huv_ne hw_fresh hσS huv hρ_sub hρ_card
      · have hvu : ({v, u} : Finset V) ⊆ σ := by
          simpa [Finset.pair_comm] using huv
        have hsym : stellarSubdivideEdge S v u w = stellarSubdivideEdge S u v w := by
          unfold stellarSubdivideEdge
          refine Finset.biUnion_congr rfl ?_
          intro η _
          by_cases hη : ({u, v} : Finset V) ⊆ η
          · have hη' : ({v, u} : Finset V) ⊆ η := by simpa [Finset.pair_comm] using hη
            simp only [hη, ↓reduceIte]; simp only [hη', ↓reduceIte, Finset.pair_comm]
          · have hη' : ¬ (({v, u} : Finset V) ⊆ η) := by simpa [Finset.pair_comm] using hη
            simp only [hη, ↓reduceIte]; simp only [hη', ↓reduceIte]
        rw [← hsym]
        exact half_triangle_preserves_ridge hS huv_ne.symm hw_fresh hσS hvu hρ_sub hρ_card
    · simp only [huv, ↓reduceIte, Finset.mem_singleton] at hτσ
      subst hτσ
      obtain ⟨σ₁, hσ₁S, hσ₁_ne, hρ_sub₁⟩ := hS.2 τ hσS ρ hρ_sub hρ_card
      by_cases huv₁ : ({u, v} : Finset V) ⊆ σ₁
      · by_cases hvρ : v ∈ ρ
        · have hu_not_ρ : u ∉ ρ := by
            intro huρ
            apply huv
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hρ_sub huρ
            · exact hρ_sub hvρ
          refine ⟨insert w (σ₁.erase u),
            Finset.mem_biUnion.mpr ⟨σ₁, hσ₁S, by simp [huv₁]⟩, ?_, ?_⟩
          · intro hEq
            have hw_in : w ∈ insert w (σ₁.erase u) := Finset.mem_insert_self w _
            rw [hEq] at hw_in
            exact hw_fresh τ hσS hw_in
          · intro x hx
            exact Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨fun hxu => hu_not_ρ (hxu ▸ hx), hρ_sub₁ hx⟩)
        · refine ⟨insert w (σ₁.erase v),
            Finset.mem_biUnion.mpr ⟨σ₁, hσ₁S, by simp [huv₁]⟩, ?_, ?_⟩
          · intro hEq
            have hw_in : w ∈ insert w (σ₁.erase v) := Finset.mem_insert_self w _
            rw [hEq] at hw_in
            exact hw_fresh τ hσS hw_in
          · intro x hx
            exact Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨fun hxv => hvρ (hxv ▸ hx), hρ_sub₁ hx⟩)
      · exact ⟨σ₁, Finset.mem_biUnion.mpr ⟨σ₁, hσ₁S, by simp [huv₁]⟩, hσ₁_ne, hρ_sub₁⟩

/-- Inductive relation capturing arbitrary finite sequences of fresh-midpoint stellar
edge subdivisions of a triangle family. -/
inductive IteratedEdgeSubdivision : Finset (Finset V) → Finset (Finset V) → Prop
  | refl (S : Finset (Finset V)) : IteratedEdgeSubdivision S S
  | step {S S' S'' : Finset (Finset V)} {u v w : V} :
      u ≠ v → (∀ σ ∈ S, w ∉ σ) → S' = stellarSubdivideEdge S u v w →
      IteratedEdgeSubdivision S' S'' → IteratedEdgeSubdivision S S''

theorem isRidgeClosedFamily_of_iteratedEdgeSubdivision
    {S S' : Finset (Finset V)}
    (hsub : IteratedEdgeSubdivision S S') (hS : IsRidgeClosedFamily S 2) :
    IsRidgeClosedFamily S' 2 := by
  induction hsub with
  | refl _ => exact hS
  | step huv hw hEq _ ih =>
      subst hEq
      exact ih (isRidgeClosedFamily_stellarSubdivideEdge hS huv hw)

theorem nonempty_of_iteratedEdgeSubdivision
    {S S' : Finset (Finset V)}
    (hsub : IteratedEdgeSubdivision S S') (hS : S.Nonempty) :
    S'.Nonempty := by
  induction hsub with
  | refl _ => exact hS
  | step _ _ hEq _ ih =>
      subst hEq
      exact ih (nonempty_stellarSubdivideEdge hS _ _ _)

/-- **Subdivision-Invariant 2D Non-Collapsibility Theorem**: no 2-dimensional simplicial
complex whose triangles are obtained by any finite sequence of fresh-vertex stellar edge
subdivisions from a nonempty ridge-closed triangle family is simplicially collapsible. -/
theorem not_isCollapsible_of_iteratedEdgeSubdivision
    {K : FiniteSimplicialComplex V} {S S' : Finset (Finset V)}
    (hS_nonempty : S.Nonempty) (hS_closed : IsRidgeClosedFamily S 2)
    (hsub : IteratedEdgeSubdivision S S')
    (hdim : ∀ μ ∈ K.simplices, μ.card ≤ 3)
    (hS'_sub : S' ⊆ K.simplices) :
    ¬ K.IsCollapsible :=
  not_isCollapsible_of_ridgeClosedFamily (by decide)
    (nonempty_of_iteratedEdgeSubdivision hsub hS_nonempty)
    hdim hS'_sub
    (isRidgeClosedFamily_of_iteratedEdgeSubdivision hsub hS_closed)

end FiniteSimplicialComplex

end TruthMines.ZeemanCollapsibilityConjecture
