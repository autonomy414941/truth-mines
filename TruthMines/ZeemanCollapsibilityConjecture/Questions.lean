import TruthMines.Frontier
import TruthMines.ZeemanCollapsibilityConjecture.SimplicialCollapseAndRidgeDegreeBarrier
import TruthMines.ZeemanCollapsibilityConjecture.StarTreeMultiAttachmentTransfer
import TruthMines.ZeemanCollapsibilityConjecture.GeneralizedDunceHelicalCollapse
import TruthMines.ZeemanCollapsibilityConjecture.CubicLinkGraphDichotomy

/-!
# Named Questions and Frontier for Zeeman's Collapsibility Conjecture

This module registers our formally verified simplicial collapsibility theorems, obstructions,
star-tree product reductions, helical Dunce-family `K × I` collapses, and Dynnikov's cubic
vertex-link trichotomy (`arXiv:2608.23331`), alongside the open piecewise-linear `1`-collapsibility
and `2`-collapsibility frontier propositions of Zeeman (1964).

## Settled obstructions, reductions, and positive families

* `RidgeClosedSubdivisionBarrier` (`ridgeClosedSubdivisionBarrier_proved`):
  No finite `2`-dimensional simplicial complex containing an iterated stellar edge subdivision of a
  nonempty ridge-closed triangle family is simplicially collapsible.
* `FanDiskToStarTreeProductCollapse` (`fanDiskToStarTreeProductCollapse_proved`):
  For every finite simplicial complex `K` on `Fin N` and every branching arity `m : ℕ`, the
  Eilenberg–Zilber order-chain simplicial product `chainProduct K (fanDisk m)` (`K × I²`) collapses
  simplicially onto `chainProduct K (fanStarSubcomplex m)` (`K × S_m`), and `starPrism K m`
  collapses simultaneously onto `multiAttachmentPrism K m Λ hΛ_down` for arbitrary overlapping
  downward-closed attachment families `Λ`.
* `GeneralizedDuncePrismTrapVsHelicalCollapse` (`generalizedDuncePrismTrapVsHelicalCollapse_proved`):
  For every `p ≥ 1`, the `(p + 1, p)`-Dunce complex `dunceComplex p` is non-collapsible and greedy
  top-down collapse traps `starPrism (dunceComplex p) 1` on a non-collapsible base copy, whereas the
  helical cylindrical `I`-lift `helicalDunceLift p` surjects simplicially onto `dunceComplex p` and
  is unconditionally simplicially collapsible.
* `CubicVertexLinkTrichotomy` (`cubicVertexLinkTrichotomy_proved`):
  Every nonempty finite `3`-regular (`cubic`) simple graph `G` satisfies exclusively one of
  `Nonempty (G ≃g graphK4)`, `Nonempty (G ≃g graphK33)`, or `HasTwoDisjointCycles G`.

## Open frontier questions

* `Zeeman1CollapsibilityConjecture`:
  Does `chainProduct K intervalComplex` (`K × I`) admit a simplicially collapsible iterated stellar
  subdivision (`IsPLCollapsible`) for every finite `2`-dimensional Whitehead-contractible simplicial
  complex `K`?
* `Zeeman2CollapsibilityConjecture`:
  Does `chainProduct K (fanDisk 1)` (`K × I²`) admit a simplicially collapsible iterated stellar
  subdivision (`IsPLCollapsible`) for every finite `2`-dimensional Whitehead-contractible simplicial
  complex `K` (bridging Cohen's `K × I⁶` theorem and Edwards–Gillman's `3`-ball spine theorem to
  general non-embeddable standard `2`-polyhedra)?
-/

set_option autoImplicit false

namespace TruthMines.ZeemanCollapsibilityConjecture

open FiniteSimplicialComplex

/-! ## Settled Obstructions, Product Reductions, and Positive Families -/

/-- **Ridge-Closed Iterated Edge-Subdivision Non-Collapsibility Barrier**:
No finite simplicial complex `K` on `Fin N` of simplex cardinality `≤ 3` containing an iterated
stellar edge subdivision `S'` of a nonempty ridge-closed triangle family `S` is simplicially
collapsible. -/
@[open_question, search_keys "Zeeman collapsibility" "ridge-closed" "stellar edge subdivision" "non-collapsible 2-complex"]
def RidgeClosedSubdivisionBarrier : Prop :=
  ∀ (N : ℕ) (K : FiniteSimplicialComplex (Fin N)) (S S' : Finset (Finset (Fin N))),
    S.Nonempty →
    IsRidgeClosedFamily S 2 →
    IteratedEdgeSubdivision S S' →
    (∀ μ ∈ K.simplices, μ.card ≤ 3) →
    S' ⊆ K.simplices →
    ¬ K.IsCollapsible

theorem ridgeClosedSubdivisionBarrier_proved : RidgeClosedSubdivisionBarrier :=
  fun _ _ _ _ hS_ne hS_cl hsub hdim hS'_sub =>
    not_isCollapsible_of_iteratedEdgeSubdivision hS_ne hS_cl hsub hdim hS'_sub

/-- **Uniform `2`-Factor Fan-Disk to `m`-Branch Star-Tree Product Collapse and Multi-Attachment
Transfer**:
For every finite simplicial complex `K` on `Fin N` and every branching arity `m : ℕ`,
`chainProduct K (fanDisk m)` collapses simplicially onto `chainProduct K (fanStarSubcomplex m)`,
and `starPrism K m` collapses onto `multiAttachmentPrism K m Λ hΛ_down` for arbitrary overlapping
downward-closed attachment subcomplexes `Λ`. -/
@[open_question, search_keys "Zeeman collapsibility" "star tree" "Eilenberg-Zilber product collapse" "Dierker multi-attachment"]
def FanDiskToStarTreeProductCollapse : Prop :=
  ∀ (N m : ℕ) (K : FiniteSimplicialComplex (Fin N)),
    (chainProduct K (fanDisk m)).CollapsesTo (chainProduct K (fanStarSubcomplex m)) ∧
    ∀ (Λ : Fin m → Finset (Finset (Fin N)))
      (hΛ_down : ∀ j {σ τ : Finset (Fin N)}, σ ∈ Λ j → τ.Nonempty → τ ⊆ σ → τ ∈ Λ j),
      (starPrism K m).CollapsesTo (multiAttachmentPrism K m Λ hΛ_down)

theorem fanDiskToStarTreeProductCollapse_proved : FanDiskToStarTreeProductCollapse :=
  fun _ m K => ⟨chainProduct_fanDisk_collapsesTo_starTree K m,
    fun Λ hΛ => starPrism_collapsesTo_multiAttachment K m Λ hΛ⟩

/-- **Infinite `(p + 1, p)`-Dunce Family: Greedy Prism Trap vs. Helical Cylindrical `K × I`
Collapse**:
For every `p ≥ 1`, `dunceComplex p` is non-collapsible (`¬ (dunceComplex p).IsCollapsible`) and
greedy top-down collapse traps `starPrism (dunceComplex p) 1` on a non-collapsible base copy, while
the helical cylindrical lift `helicalDunceLift p` surjects simplicially onto `dunceComplex p` and
is simplicially collapsible. -/
@[open_question, search_keys "Zeeman dunce hat" "generalized dunce hat" "dunce hat times interval" "helical collapse"]
def GeneralizedDuncePrismTrapVsHelicalCollapse : Prop :=
  ∀ p : ℕ, 1 ≤ p →
    ¬ (dunceComplex p).IsCollapsible ∧
    ((starPrism (dunceComplex p) 1).CollapsesTo (dunceBaseSubcomplex p) ∧
      ¬ (dunceBaseSubcomplex p).IsCollapsible) ∧
    (helicalDunceLift p).simplices.image (fun η => η.image projectHelicalToDunce) =
      (dunceComplex p).simplices ∧
    (helicalDunceLift p).IsCollapsible

theorem generalizedDuncePrismTrapVsHelicalCollapse_proved :
    GeneralizedDuncePrismTrapVsHelicalCollapse :=
  fun _ hp =>
    ⟨not_isCollapsible_dunceComplex hp,
     duncePrism_collapsesTo_nonCollapsibleBase hp,
     projectHelicalToDunce_image_eq hp,
     isCollapsible_helicalDunceLift hp⟩

/-- **Dynnikov's Cubic Vertex-Link Trichotomy (`arXiv:2608.23331`, Conditions `(K1)`/`(K5)`/`(K6)`)**:
Every nonempty finite `3`-regular (`cubic`) simple graph `G` on `Fin (N + 1)` satisfies exclusively
one of `Nonempty (G ≃g graphK4)`, `Nonempty (G ≃g graphK33)`, or `HasTwoDisjointCycles G`. -/
@[open_question, search_keys "Dynnikov 2026" "Zeeman collapsibility" "standard 2-polyhedron" "cubic vertex link" "K4 K33"]
def CubicVertexLinkTrichotomy : Prop :=
  ∀ (N : ℕ) (G : SimpleGraph (Fin (N + 1))) [DecidableRel G.Adj],
    IsCubicGraph G →
    (Nonempty (G ≃g graphK4) ∨ Nonempty (G ≃g graphK33) ∨ HasTwoDisjointCycles G) ∧
    (¬ (Nonempty (G ≃g graphK4) ∧ Nonempty (G ≃g graphK33)) ∧
     ¬ (Nonempty (G ≃g graphK4) ∧ HasTwoDisjointCycles G) ∧
     ¬ (Nonempty (G ≃g graphK33) ∧ HasTwoDisjointCycles G))

theorem cubicVertexLinkTrichotomy_proved : CubicVertexLinkTrichotomy :=
  fun _ G _ hCubic => ⟨cubicLinkGraph_trichotomy G hCubic, cubicLinkGraph_exclusive G⟩

/-! ## Piecewise-Linear Subdivision, Whitehead Deformations, and Open Zeeman Frontier -/

/-- Image of a finite simplicial complex along an injective vertex map `emb : U ↪ W`. -/
def FiniteSimplicialComplex.mapEmbedding {U W : Type*} [DecidableEq U] [DecidableEq W]
    (K : FiniteSimplicialComplex U) (emb : U ↪ W) : FiniteSimplicialComplex W where
  simplices := K.simplices.image (fun σ => σ.image emb)
  nonempty_of_mem h := by
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp h
    exact (K.nonempty_of_mem hσ).image emb
  down_closed {σ' τ'} hσ' hτ'_ne hsub := by
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσ'
    let τ : Finset U := σ.filter (fun u => emb u ∈ τ')
    have hτ_im : τ.image emb = τ' := by
      ext w
      simp only [τ, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨u, ⟨_, hw⟩, rfl⟩; exact hw
      · intro hw
        rcases Finset.mem_image.mp (hsub hw) with ⟨u, hu, rfl⟩
        exact ⟨u, ⟨hu, hw⟩, rfl⟩
    have hτ_ne : τ.Nonempty := by
      rcases hτ'_ne with ⟨w, hw⟩
      rw [← hτ_im] at hw
      rcases Finset.mem_image.mp hw with ⟨u, hu, _⟩
      exact ⟨u, hu⟩
    rw [← hτ_im]
    exact Finset.mem_image_of_mem _ (K.down_closed hσ hτ_ne (Finset.filter_subset _ _))

/-- Elementary stellar subdivision of a finite simplicial complex `X` at a simplex `α ∈ X` by a
fresh cone vertex `w` (`∀ η ∈ X, w ∉ η`). -/
def stellarSubdivideComplex {U : Type*} [DecidableEq U]
    (X : FiniteSimplicialComplex U) (α : Finset U) (w : U)
    (_hα : α ∈ X.simplices) (_hw : ∀ η ∈ X.simplices, w ∉ η) :
    FiniteSimplicialComplex U where
  simplices :=
    (X.simplices.filter (fun τ => ¬ (α ⊆ τ))) ∪
    ((X.simplices.filter (fun η => α ⊆ η)).biUnion fun η =>
      (η.powerset.filter (fun ρ => ¬ (α ⊆ ρ))).image (fun ρ => insert w ρ))
  nonempty_of_mem h := by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact X.nonempty_of_mem (Finset.mem_filter.mp h1).1
    · rcases Finset.mem_biUnion.mp h2 with ⟨_, _, h2'⟩
      rcases Finset.mem_image.mp h2' with ⟨ρ, _, rfl⟩
      exact Finset.insert_nonempty w ρ
  down_closed {σ τ} hσ hτ_ne hτσ := by
    rcases Finset.mem_union.mp hσ with h1 | h2
    · rcases Finset.mem_filter.mp h1 with ⟨hσX, hnot⟩
      exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨X.down_closed hσX hτ_ne hτσ, fun hατ => hnot (hατ.trans hτσ)⟩)
    · rcases Finset.mem_biUnion.mp h2 with ⟨η, hηF, hσ_im⟩
      rcases Finset.mem_filter.mp hηF with ⟨hηX, hαη⟩
      rcases Finset.mem_image.mp hσ_im with ⟨ρ, hρF, rfl⟩
      rcases Finset.mem_filter.mp hρF with ⟨hρ_pow, hnot_αρ⟩
      have hρη : ρ ⊆ η := Finset.mem_powerset.mp hρ_pow
      by_cases hwm : w ∈ τ
      · apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨η, Finset.mem_filter.mpr ⟨hηX, hαη⟩, ?_⟩
        let ρ' : Finset U := τ.erase w
        have hρ'_sub_ρ : ρ' ⊆ ρ := by
          intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxw, hxτ⟩
          rcases Finset.mem_insert.mp (hτσ hxτ) with rfl | hxρ
          · exact (hxw rfl).elim
          · exact hxρ
        refine Finset.mem_image.mpr ⟨ρ', Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (hρ'_sub_ρ.trans hρη),
           fun hαρ' => hnot_αρ (hαρ'.trans hρ'_sub_ρ)⟩, ?_⟩
        exact Finset.insert_erase hwm
      · have hτ_sub_ρ : τ ⊆ ρ := by
          intro x hx
          rcases Finset.mem_insert.mp (hτσ hx) with rfl | hxρ
          · exact (hwm hx).elim
          · exact hxρ
        exact Finset.mem_union_left _
          (Finset.mem_filter.mpr
            ⟨X.down_closed hηX hτ_ne (hτ_sub_ρ.trans hρη),
             fun hατ => hnot_αρ (hατ.trans hτ_sub_ρ)⟩)

/-- Reflexive-transitive closure of elementary stellar subdivisions. -/
inductive IteratedStellarSubdivision {U : Type*} [DecidableEq U] :
    FiniteSimplicialComplex U → FiniteSimplicialComplex U → Prop
  | refl (X : FiniteSimplicialComplex U) : IteratedStellarSubdivision X X
  | step {X X'' : FiniteSimplicialComplex U} (α : Finset U) (w : U)
      (hα : α ∈ X.simplices) (hw : ∀ η ∈ X.simplices, w ∉ η) :
      IteratedStellarSubdivision (stellarSubdivideComplex X α w hα hw) X'' →
      IteratedStellarSubdivision X X''

/-- By the Alexander–Newman stellar subdivision theorem, a finite simplicial complex `X` has
piecewise-linearly collapsible geometric realization iff some iterated stellar subdivision of `X`
(embedded in a sufficiently large ambient vertex set `Fin M`) is simplicially collapsible. -/
def IsPLCollapsible {U : Type*} [DecidableEq U] (X : FiniteSimplicialComplex U) : Prop :=
  ∃ (M : ℕ) (emb : U ↪ Fin M) (X' : FiniteSimplicialComplex (Fin M)),
    IteratedStellarSubdivision (X.mapEmbedding emb) X' ∧ X'.IsCollapsible

/-- Formal Whitehead simple-homotopy deformation (symmetric-transitive closure of elementary
simplicial collapses and expansions). -/
inductive SimplicialDeforms {U : Type*} [DecidableEq U] :
    FiniteSimplicialComplex U → FiniteSimplicialComplex U → Prop
  | refl (X : FiniteSimplicialComplex U) : SimplicialDeforms X X
  | collapse {X Y Z : FiniteSimplicialComplex U} {τ σ : Finset U} :
      X.ElementaryCollapse Y τ σ → SimplicialDeforms Y Z → SimplicialDeforms X Z
  | expand {X Y Z : FiniteSimplicialComplex U} {τ σ : Finset U} :
      Y.ElementaryCollapse X τ σ → SimplicialDeforms Y Z → SimplicialDeforms X Z

/-- Single-vertex simplicial complex `{ {v} }`. -/
def pointComplex {U : Type*} [DecidableEq U] (v : U) : FiniteSimplicialComplex U :=
  ofFacets {{v}}

/-- By J. H. C. Whitehead's simple-homotopy theorem (`Wh(1) = 0`), a finite simplicial complex `K`
is topologically contractible iff `K` formally deforms to a single-vertex complex via finite
simplicial expansions and collapses in a sufficiently large ambient vertex set `Fin M`. -/
def IsWhiteheadContractible {U : Type*} [DecidableEq U] (K : FiniteSimplicialComplex U) : Prop :=
  ∃ (M : ℕ) (emb : U ↪ Fin M) (v₀ : Fin M),
    SimplicialDeforms (K.mapEmbedding emb) (pointComplex v₀)

/-- The `1`-simplex interval complex `I = Δ¹` on `Fin 2`. -/
def intervalComplex : FiniteSimplicialComplex (Fin 2) :=
  ofFacets {{0, 1}}

/-- **Zeeman's Collapsibility Conjecture (Zeeman 1964)**:
For every finite `2`-dimensional contractible simplicial complex `K`, the product `K × I`
(`chainProduct K intervalComplex`) is piecewise-linearly collapsible (`IsPLCollapsible`).
By Gillman–Rolfsen (1983) and Perelman (2003), this implies the `3`-dimensional Poincaré theorem;
by Dynnikov (`arXiv:2608.23331`, August 2026), it reduces from all compact contractible
`2`-polyhedra to standard `2`-polyhedra and holds unconditionally for all `3`-manifold-embeddable
contractible `2`-polyhedra. -/
@[open_question, search_keys "Zeeman collapsibility conjecture" "Zeeman conjecture" "contractible 2-polyhedron" "K times I collapsible" "Dynnikov 2026"]
def Zeeman1CollapsibilityConjecture : Prop :=
  ∀ (N : ℕ) (K : FiniteSimplicialComplex (Fin N)),
    (∀ σ ∈ K.simplices, σ.card ≤ 3) →
    IsWhiteheadContractible K →
    IsPLCollapsible (chainProduct K intervalComplex)

/-- **Zeeman `2`-Collapsibility Conjecture (`K × I²`, Cohen 1975 / Edwards–Gillman 1983)**:
For every finite `2`-dimensional contractible simplicial complex `K`, is `K × I²`
(`chainProduct K (fanDisk 1)`) piecewise-linearly collapsible?
Cohen (1975) proved `K × I⁶` is PL-collapsible for all contractible `2`-polyhedra, and
Edwards–Gillman (1983) proved `K × I²` is PL-collapsible for spines of the `3`-ball; via
`chainProduct_fanDisk_collapsesTo_starTree`, `K × I²` collapses simplicially onto `K × S_m` for
every `m : ℕ`. -/
@[open_question, search_keys "2-collapsible" "contractible 2-polyhedron" "Edwards Gillman" "Cohen K times I^6" "Zeeman r-collapsibility"]
def Zeeman2CollapsibilityConjecture : Prop :=
  ∀ (N : ℕ) (K : FiniteSimplicialComplex (Fin N)),
    (∀ σ ∈ K.simplices, σ.card ≤ 3) →
    IsWhiteheadContractible K →
    IsPLCollapsible (chainProduct K (fanDisk 1))

end TruthMines.ZeemanCollapsibilityConjecture
