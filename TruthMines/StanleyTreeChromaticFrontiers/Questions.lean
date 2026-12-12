import TruthMines.Frontier
import TruthMines.StanleyTreeChromaticFrontiers.ChromaticForestExpansion
import TruthMines.StanleyTreeChromaticFrontiers.RootedProductPlethysm
import TruthMines.StanleyTreeChromaticFrontiers.TruncatedForestLayers

/-!
# Named Questions and Frontier for Stanley's Tree Isomorphism Conjecture

This module registers for `#frontier` our new structural advances, dual non-weakening reductions,
and strict spanning-forest truncation threshold improvements on **Stanley's Tree Isomorphism
Conjecture** (Richard P. Stanley, *Adv. Math.* **111**(1), 1995, 166–194, p. 170), building on our
pure-kernel formalizations of Stanley's Power-Sum Expansion Theorem (1995, Theorem 2.5), global
tree rigidity and star/path reconstruction, and Awan's general half-order truncation bound
(`arXiv:2609.13464v2`, Oct 2026, Theorem 3):

* `UniversalRootedProductPlethysticCancellation` (**settled**): for arbitrary finite simple graphs
  `G₁, G₂` and any finite rooted tree `(R, r)`, `chromaticPowerSum (rootedProduct G G' r)` factors
  universally through `rootedPlethysmMap R r`, and
  `chromaticPowerSum (rootedProduct G₁ R r) = chromaticPowerSum (rootedProduct G₂ R r) ↔
   chromaticPowerSum G₁ = chromaticPowerSum G₂`
  (generalizing Awan `arXiv:2609.13464v2`, Oct 2026, Theorem 2 from uniform leaf-corona extensions
  `G ∘ (K_{1,q}, r)` via first-derivative polynomials `Φ` to arbitrary rooted-tree fibers `(R, r)`
  on the full chromatic symmetric function).
* `IteratedUniformLeafExtensionGlobalReconstruction` (**settled**): for every finite tree `H` and
  `q ≥ 1`, `uniformLeafExtension q H` is globally recognizable and liftable among all finite simple
  graphs from `chromaticPowerSum`, yielding unconditional global CSF-reconstruction of all iterated
  uniform leaf extensions `iteratedUniformLeafExtension (starGraph d) qs` and
  `iteratedUniformLeafExtension (pathGraph n) qs` (`∀ q ∈ qs, 1 ≤ q`), including infinite
  higher-depth families with constant core weights where Zeng (`arXiv:2608.18179v1`, Aug 2026),
  Awan (`arXiv:2609.13464v2`, Oct 2026, Theorem 1), and Atwell (`doi:10.5281/zenodo.24163712`,
  Nov 2026) do not apply.
* `StanleyConjectureImproperWhiskerDualEquivalence` (**settled**): for every fixed whisker length
  `m ≥ 2`, `whiskerExtension m T = T ∘ (P_{m+1}, 0)` (`|V(T)| ≥ 2`) is strictly improper
  (`¬ IsProperLeafAdjacent`), yet `StanleyTreeConjecture` is logically equivalent (`↔`) both to
  CSF-isomorphism restricted to this single fixed-parameter strictly improper class and to global
  CSF-reconstruction of finite trees among all finite simple graphs (dual to Feng
  `arXiv:2611.18940v1`, Nov 2026, Corollary 4.12).
* `SporadicTruncatedForestLayerJumpsAboveHalfOrder` (**settled**): at vertex orders `k = 10`,
  `k = 11`, and `k = 13`, there exist explicit non-isomorphic `k`-vertex tree pairs matching across
  all spanning-forest edge layers `0 ≤ |A| ≤ ⌊k / 2⌋` (`t = 5, 5, 6`) and separating first at
  `t = ⌊k / 2⌋ + 1` (`t = 6, 6, 7`), establishing `τ(10) ≥ 6 > 5`, `τ(11) ≥ 6 > 5`, and
  `τ(13) ≥ 7 > 6` and strictly improving Awan's general bound `τ(k) ≥ ⌊k / 2⌋`
  (`arXiv:2609.13464v2`, Oct 2026, Theorem 3) at `k ∈ {10, 11, 13}`.
* `StanleyTreeChromaticIsomorphismConjecture` (**open**): Stanley's full Tree Isomorphism Conjecture
  (Stanley 1995, p. 170).
* `InfinitelyManyTruncatedForestLayerJumpsAboveHalfOrder` (**open**): whether infinitely many
  vertex orders `k` satisfy `τ(k) > ⌊k / 2⌋` (i.e., admit non-isomorphic `k`-vertex trees matching
  on all spanning-forest layers `0 ≤ |A| ≤ ⌊k / 2⌋`).
-/

set_option autoImplicit false

namespace TruthMines.StanleyTreeChromaticFrontiers

open SimpleGraph

/-! ## Settled questions -/

/-- **Universal Rooted-Product Plethystic Functoriality and Bidirectional Cancellation**:
For any finite simple graphs `G₁, G₂` and any finite rooted tree `(R, r)`, the chromatic symmetric
function in the power-sum basis satisfies
`chromaticPowerSum (rootedProduct G₁ R r) = rootedPlethysmMap R r (chromaticPowerSum G₁)` and
`chromaticPowerSum (rootedProduct G₁ R r) = chromaticPowerSum (rootedProduct G₂ R r) ↔
 chromaticPowerSum G₁ = chromaticPowerSum G₂`, generalizing Awan (`arXiv:2609.13464v2`, Oct 2026,
Theorem 2) from uniform leaf coronas `G ∘ (K_{1,q}, r)` to arbitrary rooted-tree fibers. -/
@[open_question, search_keys "chromatic symmetric function rooted product"
  "Stanley tree isomorphism conjecture" "arXiv:2609.13464" "plethysm rooted tree cancellation"]
def UniversalRootedProductPlethysticCancellation : Prop :=
  ∀ (V₁ V₂ W : Type) [Fintype V₁] [Fintype V₂] [Fintype W]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (R : SimpleGraph W) (r : W),
    R.IsTree →
    chromaticPowerSum (rootedProduct G₁ R r) = rootedPlethysmMap R r (chromaticPowerSum G₁) ∧
    (chromaticPowerSum (rootedProduct G₁ R r) = chromaticPowerSum (rootedProduct G₂ R r) ↔
      chromaticPowerSum G₁ = chromaticPowerSum G₂)

/-- Proof of `UniversalRootedProductPlethysticCancellation`. -/
theorem universalRootedProductPlethysticCancellation_proved :
    UniversalRootedProductPlethysticCancellation :=
  fun _ _ _ _ _ _ G₁ _ R r hR =>
    ⟨chromaticPowerSum_rootedProduct_eq_plethysm G₁ R r,
     chromaticPowerSum_rootedProduct_eq_iff hR r⟩

/-- **Global CSF-Recognizability of Uniform Leaf Extensions and Iterated Star/Path Families**:
Every uniform leaf extension `uniformLeafExtension q H` (`q ≥ 1`) of a finite tree `H` is globally
recognizable and liftable among all finite simple graphs from its chromatic symmetric function, and
every iterated uniform leaf extension `iteratedUniformLeafExtension (starGraph d) qs` and
`iteratedUniformLeafExtension (pathGraph n) qs` (`∀ q ∈ qs, 1 ≤ q`) is globally determined up to
isomorphism among all finite simple graphs by its chromatic symmetric function. -/
@[open_question, search_keys "Stanley tree isomorphism conjecture"
  "iterated uniform leaf extension" "chromatic symmetric reconstruction of trees"
  "arXiv:2608.18179" "arXiv:2609.13464"]
def IteratedUniformLeafExtensionGlobalReconstruction : Prop :=
  (∀ (V W : Type) [Fintype V] [Fintype W]
      (G : SimpleGraph V) (H : SimpleGraph W) (q : ℕ),
      H.IsTree → 1 ≤ q →
      chromaticPowerSum G = chromaticPowerSum (uniformLeafExtension q H) →
      ∃ I : Finset V,
        (G.induce (↑I : Set V)).IsTree ∧
        Nonempty (G ≃g uniformLeafExtension q (G.induce (↑I : Set V))) ∧
        chromaticPowerSum (G.induce (↑I : Set V)) = chromaticPowerSum H) ∧
  (∀ (V : Type) [Fintype V] (d : ℕ) (qs : List ℕ),
      (∀ q ∈ qs, 1 ≤ q) → ∀ (G : SimpleGraph V),
      chromaticPowerSum G =
        chromaticPowerSum (iteratedUniformLeafExtension (starGraph d) qs) →
      Nonempty (G ≃g iteratedUniformLeafExtension (starGraph d) qs)) ∧
  (∀ (V : Type) [Fintype V] (n : ℕ) (qs : List ℕ),
      (∀ q ∈ qs, 1 ≤ q) → ∀ (G : SimpleGraph V),
      chromaticPowerSum G =
        chromaticPowerSum (iteratedUniformLeafExtension (pathGraph n) qs) →
      Nonempty (G ≃g iteratedUniformLeafExtension (pathGraph n) qs))

/-- Proof of `IteratedUniformLeafExtensionGlobalReconstruction`. -/
theorem iteratedUniformLeafExtensionGlobalReconstruction_proved :
    IteratedUniformLeafExtensionGlobalReconstruction :=
  ⟨fun _ _ _ _ G _ _ hH hq heq =>
     exists_tree_iso_uniformLeafExtension_of_chromaticPowerSum_eq G hH hq heq,
   fun _ _ d qs hqs G heq =>
     iteratedUniformLeafExtension_starGraph_reconstructible d qs hqs G heq,
   fun _ _ n qs hqs G heq =>
     iteratedUniformLeafExtension_pathGraph_reconstructible n qs hqs G heq⟩

/-- **Strictly Improper Fixed-Whisker Dual Equivalence and Global SimpleGraph Equivalence**:
For every fixed whisker length `m ≥ 2`, `whiskerExtension m T = T ∘ (P_{m+1}, 0)` is strictly
improper (`¬ IsProperLeafAdjacent (whiskerExtension m T)`) whenever `T` is a tree on at least two
vertices, yet `StanleyTreeConjecture` is logically equivalent (`↔`) both to CSF-isomorphism
restricted to `{whiskerExtension m T | T is a tree}` and to global CSF-reconstruction of every
finite tree among all finite simple graphs (dual to Feng `arXiv:2611.18940v1`, Nov 2026,
Corollary 4.12). -/
@[open_question, search_keys "Proper implies improper chromatic symmetric function"
  "arXiv:2611.18940" "Stanley tree isomorphism conjecture" "whiskered trees chromatic symmetric"]
def StanleyConjectureImproperWhiskerDualEquivalence : Prop :=
  (StanleyTreeConjecture ↔
    (∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (T : SimpleGraph (Fin k)),
      T.IsTree → chromaticPowerSum G = chromaticPowerSum T → Nonempty (G ≃g T))) ∧
  (∀ m : ℕ, 2 ≤ m →
    (∀ (V : Type) [Fintype V] (T : SimpleGraph V),
      T.IsTree → 2 ≤ Fintype.card V → ¬ IsProperLeafAdjacent (whiskerExtension m T)) ∧
    (StanleyTreeConjecture ↔
      (∀ (n : ℕ) (T₁ T₂ : SimpleGraph (Fin (n + 1))),
        T₁.IsTree → T₂.IsTree →
        chromaticPowerSum (whiskerExtension m T₁) =
          chromaticPowerSum (whiskerExtension m T₂) →
        Nonempty (whiskerExtension m T₁ ≃g whiskerExtension m T₂))))

/-- Proof of `StanleyConjectureImproperWhiskerDualEquivalence`. -/
theorem stanleyConjectureImproperWhiskerDualEquivalence_proved :
    StanleyConjectureImproperWhiskerDualEquivalence :=
  ⟨stanleyTreeConjecture_iff_global_simpleGraph_reconstruction,
   fun _ hm =>
     ⟨fun _ _ _ hT hn => not_isProperLeafAdjacent_whiskerExtension hT hn hm,
      stanleyTreeConjecture_iff_improperWhiskerClass hm⟩⟩

/-- **Strict Sporadic Jumps Above `⌊k / 2⌋` for Truncated Spanning-Forest Layers
(`τ(10) ≥ 6`, `τ(11) ≥ 6`, `τ(13) ≥ 7`)**:
At vertex orders `k = 10`, `k = 11`, and `k = 13`, there exist non-isomorphic `k`-vertex trees
whose `⌊k / 2⌋`-edge-truncated chromatic symmetric functions (`t = 5`, `t = 5`, and `t = 6`,
equivalently all spanning-forest component-size partition counts for `0 ≤ |A| ≤ ⌊k / 2⌋`) are
identical and separate first at `t = ⌊k / 2⌋ + 1`, strictly improving Awan's general bound
`τ(k) ≥ ⌊k / 2⌋` (`arXiv:2609.13464v2`, Oct 2026, Theorem 3) at `k = 10, 11, 13`. -/
@[open_question, search_keys "truncated chromatic symmetric function"
  "spanning forest layer threshold" "arXiv:2609.13464 Theorem 3"
  "Stanley tree isomorphism conjecture"]
def SporadicTruncatedForestLayerJumpsAboveHalfOrder : Prop :=
  (∃ T₁ T₂ : SimpleGraph (Fin 10),
    T₁.IsTree ∧ T₂.IsTree ∧ ¬ Nonempty (T₁ ≃g T₂) ∧
    truncatedChromaticPowerSum 5 T₁ = truncatedChromaticPowerSum 5 T₂ ∧
    truncatedChromaticPowerSum 6 T₁ ≠ truncatedChromaticPowerSum 6 T₂) ∧
  (∃ T₁ T₂ : SimpleGraph (Fin 11),
    T₁.IsTree ∧ T₂.IsTree ∧ ¬ Nonempty (T₁ ≃g T₂) ∧
    truncatedChromaticPowerSum 5 T₁ = truncatedChromaticPowerSum 5 T₂ ∧
    truncatedChromaticPowerSum 6 T₁ ≠ truncatedChromaticPowerSum 6 T₂) ∧
  (∃ T₁ T₂ : SimpleGraph (Fin 13),
    T₁.IsTree ∧ T₂.IsTree ∧ ¬ Nonempty (T₁ ≃g T₂) ∧
    truncatedChromaticPowerSum 6 T₁ = truncatedChromaticPowerSum 6 T₂ ∧
    truncatedChromaticPowerSum 7 T₁ ≠ truncatedChromaticPowerSum 7 T₂)

/-- Proof of `SporadicTruncatedForestLayerJumpsAboveHalfOrder`. -/
theorem sporadicTruncatedForestLayerJumpsAboveHalfOrder_proved :
    SporadicTruncatedForestLayerJumpsAboveHalfOrder :=
  ⟨exists_nonisomorphic_ten_trees_matching_half_order_layers,
   exists_nonisomorphic_eleven_trees_matching_half_order_layers,
   exists_nonisomorphic_thirteen_trees_matching_half_order_layers⟩

/-! ## Open questions -/

/-- **Stanley's Tree Isomorphism Conjecture (Stanley 1995)**:
Do every two finite trees with the same chromatic symmetric function have to be isomorphic?
By `stanleyConjectureImproperWhiskerDualEquivalence_proved`, this is equivalent both to global
CSF-reconstruction of trees among all finite simple graphs and, for every fixed `m ≥ 2`, to
CSF-isomorphism within the strictly improper `m`-whiskered tree class `{T ∘ (P_{m+1}, 0)}`. -/
@[open_question, search_keys "Stanley's tree isomorphism conjecture"
  "chromatic symmetric function distinguish trees" "Stanley 1995 chromatic symmetric function"]
def StanleyTreeChromaticIsomorphismConjecture : Prop :=
  StanleyTreeConjecture

/-- **Infinitely Many Orders Exceeding the `⌊k / 2⌋` Spanning-Forest Truncation Threshold**:
Do there exist infinitely many vertex orders `k` for which two non-isomorphic `k`-vertex trees
agree across all spanning-forest edge layers `0 ≤ |A| ≤ k / 2` (equivalently, `τ(k) ≥ k / 2 + 1`,
strictly exceeding Awan's general bound `τ(k) ≥ ⌊k / 2⌋`, as proved for `k ∈ {10, 11, 13}` in
`sporadicTruncatedForestLayerJumpsAboveHalfOrder_proved`)? -/
@[open_question, search_keys "truncated chromatic symmetric function trees"
  "spanning forest partition counts trees" "arXiv:2609.13464"]
def InfinitelyManyTruncatedForestLayerJumpsAboveHalfOrder : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
    ∃ T₁ T₂ : SimpleGraph (Fin k),
      T₁.IsTree ∧ T₂.IsTree ∧ ¬ Nonempty (T₁ ≃g T₂) ∧
      truncatedChromaticPowerSum (k / 2) T₁ = truncatedChromaticPowerSum (k / 2) T₂

end TruthMines.StanleyTreeChromaticFrontiers
