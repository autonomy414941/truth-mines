import TruthMines.Frontier
import TruthMines.ZeemanCollapsibilityConjecture.SimplicialCollapseAndRidgeDegreeBarrier
import TruthMines.ZeemanCollapsibilityConjecture.StarTreeMultiAttachmentTransfer
import TruthMines.ZeemanCollapsibilityConjecture.GeneralizedDunceHelicalCollapse
import TruthMines.ZeemanCollapsibilityConjecture.CubicLinkGraphDichotomy
import TruthMines.ZeemanCollapsibilityConjecture.AkbulutKirbyFakeSurfaceBarrier

/-!
# Named Questions and Frontier for Zeeman's Collapsibility Conjecture

This module registers our formally verified simplicial collapsibility theorems, obstructions,
star-tree product reductions, `2`-dimensional helical Dunce-family spine collapses, cubic
vertex-link trichotomy (Lovász 1965; Dynnikov `arXiv:2608.23331`), and the infinite
Akbulut–Kirby fake-surface barrier against Fagan–Qiu–Wang's embedded-disk complexity reduction
(`arXiv:2412.12293v2`, `arXiv:2611.31420v1`), alongside the open piecewise-linear
`1`-collapsibility and `2`-collapsibility frontier propositions of Zeeman (1964).

## Settled obstructions, reductions, and positive families

* `RidgeClosedSubdivisionBarrier` (`ridgeClosedSubdivisionBarrier_proved`):
  No finite `2`-dimensional simplicial complex containing an iterated stellar edge subdivision of a
  nonempty ridge-closed triangle family is simplicially collapsible.
* `FanDiskToStarTreeProductCollapse` (`fanDiskToStarTreeProductCollapse_proved`):
  For every finite simplicial complex `K` on `Fin N` and every branching arity `m ≥ 1` (with
  `fanDisk 1` representing the `2`-triangle `[0, 1]²`), the Eilenberg–Zilber order-chain
  simplicial product `chainProduct K (fanDisk m)` collapses simplicially onto
  `chainProduct K (fanStarSubcomplex m)`, and `starPrism K m` collapses simultaneously onto
  `multiAttachmentPrism K m Λ hΛ_down` for arbitrary overlapping downward-closed attachment
  families `Λ`. (This factor collapse leaves open whether `multiAttachmentPrism K m Λ hΛ_down`
  itself is collapsible; in Dierker's 1968 setting, collapsibility of `K × I` reduces to
  collapsibility of `multiAttachmentPrism` without yielding an unconditional `r = 2` bound.)
* `GeneralizedDuncePrismTrapVsHelicalCollapse` (`generalizedDuncePrismTrapVsHelicalCollapse_proved`):
  For every `p ≥ 1`, the `(p + 1, p)`-Dunce complex `dunceComplex p` is non-collapsible and greedy
  top-down collapse traps `starPrism (dunceComplex p) 1` on a non-collapsible base copy, whereas the
  `2`-dimensional helical cylinder spine lift `helicalDunceLift p` surjects simplicially onto
  `dunceComplex p` and is unconditionally simplicially collapsible (distinct from a `3`-dimensional
  product collapse of `(dunceComplex p) × I`).
* `CubicVertexLinkTrichotomy` (`cubicVertexLinkTrichotomy_proved`):
  Every nonempty finite `3`-regular (`cubic`) simple graph `G` satisfies exclusively one of
  `Nonempty (G ≃g graphK4)` (`(K1)`), `Nonempty (G ≃g graphK33)` (`(K6)`), or
  `HasTwoDisjointCycles G` (`(K5)`), matching Lovász (1965) and Dynnikov (`arXiv:2608.23331`,
  Lemma 3.1).
* `AkbulutKirbyEmbeddedDiskBarrier` (`akbulutKirbyEmbeddedDiskBarrier_proved`):
  For every `n ≥ 3`, the `(2n + 1)`-vertex Akbulut–Kirby closed fake surface `Y_{2n+1}`
  (`arXiv:2611.31420v1`, §4) is a `ℤ`-acyclic special polyhedron (`χ = 1`, `H_2 = 0`, exact `K_4`
  vertex links, edge degree `3`, face length `≥ 4`) that universally fails all `8` criteria of
  Fagan–Qiu–Wang's Complexity Reduction Lemma (`arXiv:2412.12293v2`, Lemma 7) and enforces a
  strict `1`-step and `2`-step embedded-disk move complexity floor `≥ 2n + 1` across all four
  branches of Fagan–Qiu–Wang's Algorithms 1–3.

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
For every finite simplicial complex `K` on `Fin N` and every branching arity `m ≥ 1` (with
`fanDisk 1` giving the `2`-triangle `[0, 1]²` and `fanDisk m` a `2m`-triangle `2`-disk),
`chainProduct K (fanDisk m)` collapses simplicially onto `chainProduct K (fanStarSubcomplex m)`,
and `starPrism K m` collapses onto `multiAttachmentPrism K m Λ hΛ_down` for arbitrary overlapping
downward-closed attachment subcomplexes `Λ`. -/
def FanDiskToStarTreeProductCollapse : Prop :=
  ∀ (N m : ℕ) (_ : 1 ≤ m) (K : FiniteSimplicialComplex (Fin N)),
    (chainProduct K (fanDisk m)).CollapsesTo (chainProduct K (fanStarSubcomplex m)) ∧
    ∀ (Λ : Fin m → Finset (Finset (Fin N)))
      (hΛ_down : ∀ j {σ τ : Finset (Fin N)}, σ ∈ Λ j → τ.Nonempty → τ ⊆ σ → τ ∈ Λ j),
      (starPrism K m).CollapsesTo (multiAttachmentPrism K m Λ hΛ_down)

theorem fanDiskToStarTreeProductCollapse_proved : FanDiskToStarTreeProductCollapse :=
  fun _ m _ K => ⟨chainProduct_fanDisk_collapsesTo_starTree K m,
    fun Λ hΛ => starPrism_collapsesTo_multiAttachment K m Λ hΛ⟩

/-- **Infinite `(p + 1, p)`-Dunce Family: Greedy Prism Trap vs. `2`-Dimensional Helical Cylinder
Spine Collapse**:
For every `p ≥ 1`, `dunceComplex p` is non-collapsible (`¬ (dunceComplex p).IsCollapsible`) and
greedy top-down collapse traps `starPrism (dunceComplex p) 1` on a non-collapsible base copy, while
the `2`-dimensional helical cylinder spine lift `helicalDunceLift p` surjects simplicially onto
`dunceComplex p` and is simplicially collapsible. -/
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

/-- **Cubic Vertex-Link Trichotomy (Lovász 1965; Dynnikov `arXiv:2608.23331`, Lemma 3.1,
Conditions `(K1)`/`(K5)`/`(K6)`)**:
Every nonempty finite `3`-regular (`cubic`) simple graph `G` on `Fin (N + 1)` satisfies exclusively
one of `Nonempty (G ≃g graphK4)` (`(K1)`), `Nonempty (G ≃g graphK33)` (`(K6)`), or
`HasTwoDisjointCycles G` (`(K5)`). -/
def CubicVertexLinkTrichotomy : Prop :=
  ∀ (N : ℕ) (G : SimpleGraph (Fin (N + 1))) [DecidableRel G.Adj],
    IsCubicGraph G →
    (Nonempty (G ≃g graphK4) ∨ Nonempty (G ≃g graphK33) ∨ HasTwoDisjointCycles G) ∧
    (¬ (Nonempty (G ≃g graphK4) ∧ Nonempty (G ≃g graphK33)) ∧
     ¬ (Nonempty (G ≃g graphK4) ∧ HasTwoDisjointCycles G) ∧
     ¬ (Nonempty (G ≃g graphK33) ∧ HasTwoDisjointCycles G))

theorem cubicVertexLinkTrichotomy_proved : CubicVertexLinkTrichotomy :=
  fun _ G _ hCubic => ⟨cubicLinkGraph_trichotomy G hCubic, cubicLinkGraph_exclusive G⟩

/-- **Infinite Akbulut–Kirby Closed Fake-Surface Barrier (`∀ n ≥ 3`)**:
For every `n ≥ 3`, Fagan–McCammond's `(2n + 1)`-vertex Akbulut–Kirby closed fake surface
`Y_{2n+1}` (`arXiv:2611.31420v1`, §4) is a `ℤ`-acyclic special polyhedron (`χ = 1`, `H_2 = 0`,
edge degree `3`, exact `K_4` vertex links, closed embedded faces of length `≥ 4`), fails all `8`
criteria of Fagan–Qiu–Wang's Complexity Reduction Lemma (`arXiv:2412.12293v2`, Lemma 7) for every
`T`-bundle assignment `tb`, and enforces a strict `1`-step and `2`-step embedded-disk move
complexity floor `≥ 2n + 1` across all four branches of Fagan–Qiu–Wang's Algorithms 1–3. -/
def AkbulutKirbyEmbeddedDiskBarrier : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n),
    (∀ idx : AkFaceIndex n, IsClosedEmbeddedPolygon (akFaceWalk n idx)) ∧
    (∀ e : AkEdge n, akEdgeIncidenceCount n e = 3) ∧
    (∀ (v : AkVertex n) {h₁ h₂ : AkHalfEdge}, h₁ ≠ h₂ → akVertexCornerCount n v h₁ h₂ = 1) ∧
    akEulerChar n = 1 ∧
    Function.Injective (akBoundary2 (n := n)) ∧
    (∀ tb : AkFaceIndex n → Bool, ¬ FQWComplexityReductionCriteria n tb) ∧
    (∀ (tb : AkFaceIndex n → Bool) {S₁ S₂ : FakeSurfaceSearchState (AkEdge n)},
      FQWEmbeddedDiskMove (akInitialSearchState hn tb) S₁ →
      FQWEmbeddedDiskMove S₁ S₂ →
      2 * n + 1 ≤ S₁.vertexCount ∧ 2 * n + 1 ≤ S₂.vertexCount)

theorem akbulutKirbyEmbeddedDiskBarrier_proved : AkbulutKirbyEmbeddedDiskBarrier := by
  intro n hn
  refine ⟨fun idx => akFace_isClosedEmbeddedPolygon hn idx,
    fun e => akEdgeIncidenceCount_eq_three hn e,
    fun v _ _ hne => akVertexCornerCount_eq_one hn v hne,
    akEulerChar_eq_one n,
    akBoundary2_injective hn,
    fun tb => not_fqwComplexityReductionLemma_akFakeSurface hn tb,
    fun tb _ _ h1 h2 =>
      ⟨(akFakeSurface_oneStep_complexity_ge hn tb h1).1,
       akFakeSurface_twoStep_complexity_ge hn tb h1 h2⟩⟩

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

/-- Iterated stellar-subdivision collapsibility in a sufficiently large ambient vertex set
`Fin M`, motivated by the Alexander–Newman theorem (PL-collapsibility of the geometric
realization is characterized by simplicial collapsibility after iterated stellar subdivisions). -/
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

/-- Simplicial simple-homotopy contractibility in `Fin M`, motivated by J. H. C. Whitehead's
simple-homotopy theorem (`Wh(1) = 0`: contractibility of a finite CW/simplicial complex is
captured by finite expansions and collapses to a point). -/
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
every `m ≥ 1`. -/
@[open_question, search_keys "2-collapsible" "contractible 2-polyhedron" "Edwards Gillman" "Cohen K times I^6" "Zeeman r-collapsibility"]
def Zeeman2CollapsibilityConjecture : Prop :=
  ∀ (N : ℕ) (K : FiniteSimplicialComplex (Fin N)),
    (∀ σ ∈ K.simplices, σ.card ≤ 3) →
    IsWhiteheadContractible K →
    IsPLCollapsible (chainProduct K (fanDisk 1))

end TruthMines.ZeemanCollapsibilityConjecture
