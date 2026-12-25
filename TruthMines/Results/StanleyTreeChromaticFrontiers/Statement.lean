module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Finsupp.Basic

/-!
# Statements for Stanley's Tree Isomorphism Conjecture Frontiers

Defines Stanley's chromatic symmetric function in the power-sum basis (`chromaticPowerSum`),
truncated spanning-forest layers (`truncatedChromaticPowerSum`), rooted products (`rootedProduct`),
the plethystic operator (`rootedPlethysmMap`), uniform leaf and whisker extensions
(`uniformLeafExtension`, `iteratedUniformLeafExtension`, `whiskerExtension`), properness
(`IsProperLeafAdjacent`), and `StanleyTreeConjecture`, together with the four closed `Claim.*`
propositions.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.StanleyTreeChromaticFrontiers

open SimpleGraph

/-- The spanning subgraph on `V` determined by a finite set of unordered edges `A`. -/
def spanningEdgeSubgraph {V : Type*} (A : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (↑A : Set (Sym2 V))

/-- The multiset of vertex cardinalities of the connected components of `spanningEdgeSubgraph A`. -/
noncomputable def componentSizePartition {V : Type*} [Fintype V]
    (A : Finset (Sym2 V)) : Multiset ℕ := by
  classical
  letI : Fintype (spanningEdgeSubgraph A).ConnectedComponent := Fintype.ofFinite _
  exact (Finset.univ : Finset (spanningEdgeSubgraph A).ConnectedComponent).val.map
    (fun C => Nat.card C.supp)

/-- Stanley's chromatic symmetric function expressed in the power-sum symmetric basis
`{p_μ}` (`Multiset ℕ →₀ ℤ`):
`X_G = ∑_{A ⊆ E(G)} (-1)^{|A|} p_{λ_G(A)}`. -/
noncomputable def chromaticPowerSum {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Multiset ℕ →₀ ℤ := by
  classical
  exact ∑ A ∈ G.edgeFinset.powerset,
    Finsupp.single (componentSizePartition A) ((-1 : ℤ) ^ A.card)

/-- The `(d + 1)`-vertex star graph `K_{1, d}` on `Fin (d + 1)` with center `0`. -/
def starGraph (d : ℕ) : SimpleGraph (Fin (d + 1)) where
  Adj u v := (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact h2 h1⟩

/-- The `(n + 1)`-vertex path graph `P_{n + 1}` on `Fin (n + 1)` with `n` edges connecting `i`
and `i + 1`. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin (n + 1)) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by omega⟩

/-- The rooted product `G ∘ (R, r)` on `V × W`: copies `{v} × W` of `R` indexed by `v : V`, joined
along their root vertices `(v, r)` according to adjacency in `G`. -/
def rootedProduct {V W : Type*} (G : SimpleGraph V) (R : SimpleGraph W) (r : W) :
    SimpleGraph (V × W) where
  Adj x y := (x.2 = r ∧ y.2 = r ∧ G.Adj x.1 y.1) ∨ (x.1 = y.1 ∧ R.Adj x.2 y.2)
  symm := ⟨fun _ _ h => by
    rcases h with (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with (⟨_, _, h3⟩ | ⟨_, h2⟩)
    · exact G.loopless.irrefl _ h3
    · exact R.loopless.irrefl _ h2⟩

/-- Product in the power-sum symmetric basis `Multiset ℕ →₀ ℤ`. -/
noncomputable def powerSumMul (X Y : Multiset ℕ →₀ ℤ) : Multiset ℕ →₀ ℤ :=
  X.sum fun μ₁ c₁ => Y.sum fun μ₂ c₂ => Finsupp.single (μ₁ + μ₂) (c₁ * c₂)

/-- Scalar multiplication in the power-sum symmetric basis `Multiset ℕ →₀ ℤ`. -/
noncomputable def powerSumScale (a : ℤ) (X : Multiset ℕ →₀ ℤ) : Multiset ℕ →₀ ℤ :=
  X.sum fun μ c => Finsupp.single μ (a * c)

instance instCommutativePowerSumMul : Std.Commutative powerSumMul := ⟨by
  have hzeroL : ∀ Y, powerSumMul 0 Y = 0 := fun _ => Finsupp.sum_zero_index
  have hzeroR : ∀ X, powerSumMul X 0 = 0 := fun X => by
    unfold powerSumMul
    simp [Finsupp.sum]
  have haddL : ∀ X₁ X₂ Y, powerSumMul (X₁ + X₂) Y = powerSumMul X₁ Y + powerSumMul X₂ Y := by
    intro X₁ X₂ Y
    unfold powerSumMul
    refine Finsupp.sum_add_index' ?_ ?_
    · intro μ₁
      simp [Finsupp.sum]
    · intro μ₁ a₁ a₂
      rw [← Finsupp.sum_add]
      refine Finsupp.sum_congr fun μ₂ b => ?_
      rw [add_mul, Finsupp.single_add]
  have haddR : ∀ X Y₁ Y₂, powerSumMul X (Y₁ + Y₂) = powerSumMul X Y₁ + powerSumMul X Y₂ := by
    intro X Y₁ Y₂
    unfold powerSumMul
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun μ₁ a => ?_
    exact Finsupp.sum_add_index' (fun _ => by simp)
      (fun _ b₁ b₂ => by rw [mul_add, Finsupp.single_add])
  have hsingle : ∀ μ₁ μ₂ c₁ c₂,
      powerSumMul (Finsupp.single μ₁ c₁) (Finsupp.single μ₂ c₂) =
        Finsupp.single (μ₁ + μ₂) (c₁ * c₂) := by
    intro μ₁ μ₂ c₁ c₂
    unfold powerSumMul
    rw [Finsupp.sum_single_index]
    · exact Finsupp.sum_single_index (by simp)
    · simp [Finsupp.sum]
  intro X Y
  induction X using Finsupp.induction_linear with
  | zero => rw [hzeroL, hzeroR]
  | add X₁ X₂ ih₁ ih₂ => rw [haddL, haddR, ih₁, ih₂]
  | single μ₁ c₁ =>
    induction Y using Finsupp.induction_linear with
    | zero => rw [hzeroR, hzeroL]
    | add Y₁ Y₂ ihY₁ ihY₂ => rw [haddR, haddL, ihY₁, ihY₂]
    | single μ₂ c₂ => rw [hsingle, hsingle, add_comm μ₁ μ₂, mul_comm c₁ c₂]⟩

instance instAssociativePowerSumMul : Std.Associative powerSumMul := ⟨by
  have hzeroL : ∀ Y, powerSumMul 0 Y = 0 := fun _ => Finsupp.sum_zero_index
  have hzeroR : ∀ X, powerSumMul X 0 = 0 := fun X => by
    unfold powerSumMul
    simp [Finsupp.sum]
  have haddL : ∀ X₁ X₂ Y, powerSumMul (X₁ + X₂) Y = powerSumMul X₁ Y + powerSumMul X₂ Y := by
    intro X₁ X₂ Y
    unfold powerSumMul
    refine Finsupp.sum_add_index' ?_ ?_
    · intro μ₁
      simp [Finsupp.sum]
    · intro μ₁ a₁ a₂
      rw [← Finsupp.sum_add]
      refine Finsupp.sum_congr fun μ₂ b => ?_
      rw [add_mul, Finsupp.single_add]
  have haddR : ∀ X Y₁ Y₂, powerSumMul X (Y₁ + Y₂) = powerSumMul X Y₁ + powerSumMul X Y₂ := by
    intro X Y₁ Y₂
    unfold powerSumMul
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun μ₁ a => ?_
    exact Finsupp.sum_add_index' (fun _ => by simp)
      (fun _ b₁ b₂ => by rw [mul_add, Finsupp.single_add])
  have hsingle : ∀ μ₁ μ₂ c₁ c₂,
      powerSumMul (Finsupp.single μ₁ c₁) (Finsupp.single μ₂ c₂) =
        Finsupp.single (μ₁ + μ₂) (c₁ * c₂) := by
    intro μ₁ μ₂ c₁ c₂
    unfold powerSumMul
    rw [Finsupp.sum_single_index]
    · exact Finsupp.sum_single_index (by simp)
    · simp [Finsupp.sum]
  intro X Y Z
  induction X using Finsupp.induction_linear with
  | zero => simp [hzeroL]
  | add X₁ X₂ ih₁ ih₂ => simp [haddL, ih₁, ih₂]
  | single μ₁ c₁ =>
    induction Y using Finsupp.induction_linear with
    | zero => simp [hzeroL, hzeroR]
    | add Y₁ Y₂ ihY₁ ihY₂ => simp [haddL, haddR, ihY₁, ihY₂]
    | single μ₂ c₂ =>
      induction Z using Finsupp.induction_linear with
      | zero => simp [hzeroR]
      | add Z₁ Z₂ ihZ₁ ihZ₂ => simp [haddR, ihZ₁, ihZ₂]
      | single μ₃ c₃ => simp [hsingle, add_assoc, mul_assoc]⟩

/-- Vertices reachable from `r` in `spanningEdgeSubgraph B`. -/
noncomputable def rootCompVerts {W : Type*} [Fintype W]
    (r : W) (B : Finset (Sym2 W)) : Finset W := by
  classical
  exact Finset.univ.filter (fun w : W => (spanningEdgeSubgraph B).Reachable r w)

/-- Size of the connected component of `r` in `spanningEdgeSubgraph B`. -/
noncomputable def rootCompSize {W : Type*} [Fintype W]
    (r : W) (B : Finset (Sym2 W)) : ℕ :=
  (rootCompVerts r B).card

/-- Multiset of sizes of connected components of `spanningEdgeSubgraph B` not containing `r`. -/
noncomputable def nonRootPartition {W : Type*} [Fintype W]
    (r : W) (B : Finset (Sym2 W)) : Multiset ℕ := by
  classical
  let HB := spanningEdgeSubgraph B
  let _ : Fintype HB.ConnectedComponent := Fintype.ofFinite _
  exact ((Finset.univ : Finset HB.ConnectedComponent).erase (HB.connectedComponentMk r)).val.map
    (fun C => Nat.card C.supp)

/-- Single-part plethystic generator associated to `(R, r)` on a base component of size `s`. -/
noncomputable def fiberPartPlethysm {W : Type*} [Fintype W]
    (R : SimpleGraph W) (r : W) (s : ℕ) : Multiset ℕ →₀ ℤ := by
  classical
  exact ∑ f ∈ Fintype.piFinset (fun _ : Fin s => R.edgeFinset.powerset),
    Finsupp.single
      (({∑ i : Fin s, rootCompSize r (f i)} : Multiset ℕ) +
        (Finset.univ : Finset (Fin s)).val.bind (fun i => nonRootPartition r (f i)))
      ((-1 : ℤ) ^ (∑ i : Fin s, (f i).card))

/-- Linear plethystic operator on `Multiset ℕ →₀ ℤ` induced by a finite rooted graph `(R, r)`. -/
noncomputable def rootedPlethysmMap {W : Type*} [Fintype W]
    (R : SimpleGraph W) (r : W) (X : Multiset ℕ →₀ ℤ) : Multiset ℕ →₀ ℤ :=
  X.sum fun μ c =>
    powerSumScale c ((μ.map (fiberPartPlethysm R r)).fold powerSumMul (Finsupp.single 0 1))

/-- Attaching `q` pendant leaves to every vertex of `H`. -/
abbrev uniformLeafExtension (q : ℕ) {W : Type*} (H : SimpleGraph W) :
    SimpleGraph (W × Fin (q + 1)) :=
  rootedProduct H (starGraph q) 0

/-- Iterated vertex type for repeated uniform leaf extensions along `qs : List ℕ`. -/
def IteratedLeafVerts (W : Type*) : List ℕ → Type _
  | [] => W
  | q :: qs => IteratedLeafVerts W qs × Fin (q + 1)

instance instFintypeIteratedLeafVerts (W : Type*) [inst : Fintype W] :
    (qs : List ℕ) → Fintype (IteratedLeafVerts W qs)
  | [] => inst
  | _ :: qs => @instFintypeProd _ _ (instFintypeIteratedLeafVerts W qs) inferInstance

/-- Iterated uniform leaf extension `C_{q₁ + 1}(⋯ C_{q_r + 1}(H) ⋯)`. -/
def iteratedUniformLeafExtension {W : Type*} (H : SimpleGraph W) :
    (qs : List ℕ) → SimpleGraph (IteratedLeafVerts W qs)
  | [] => H
  | q :: qs => uniformLeafExtension q (iteratedUniformLeafExtension H qs)

/-- Attaching a pendant path of length `m` (`m + 1` vertices, rooted at `0`) to every vertex of `G`. -/
abbrev whiskerExtension (m : ℕ) {V : Type*} (G : SimpleGraph V) :
    SimpleGraph (V × Fin (m + 1)) :=
  rootedProduct G (pathGraph m) 0

/-- A graph `G` is **proper** (leaf-adjacent internal) if every internal vertex (`2 ≤ G.degree u`)
is adjacent to at least one leaf (`G.degree v = 1`). -/
def IsProperLeafAdjacent {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := by
  classical
  exact ∀ u : V, 2 ≤ G.degree u → ∃ v : V, G.Adj u v ∧ G.degree v = 1

/-- **Stanley's Tree Isomorphism Conjecture** (Stanley 1995): any two finite trees on `Fin (n + 1)`
with equal chromatic symmetric functions are isomorphic. -/
def StanleyTreeConjecture : Prop :=
  ∀ (n : ℕ) (T₁ T₂ : SimpleGraph (Fin (n + 1))),
    T₁.IsTree → T₂.IsTree →
    chromaticPowerSum T₁ = chromaticPowerSum T₂ → Nonempty (T₁ ≃g T₂)

/-- The `t`-edge-truncated chromatic symmetric function in the power-sum basis, summing over
spanning edge subsets `A ⊆ G.edgeFinset` of cardinality `|A| ≤ t`. -/
noncomputable def truncatedChromaticPowerSum {V : Type*} [Fintype V]
    (t : ℕ) (G : SimpleGraph V) : Multiset ℕ →₀ ℤ := by
  classical
  exact ∑ A ∈ G.edgeFinset.powerset.filter (fun A => A.card ≤ t),
    Finsupp.single (componentSizePartition A) ((-1 : ℤ) ^ A.card)

/-! ## Claims -/

/-- **Universal Rooted-Product Plethystic Functoriality and Bidirectional Cancellation**. -/
def Claim.universalRootedProductPlethysticCancellation_proved : Prop :=
  ∀ (V₁ V₂ W : Type) [Fintype V₁] [Fintype V₂] [Fintype W]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (R : SimpleGraph W) (r : W),
    R.IsTree →
    chromaticPowerSum (rootedProduct G₁ R r) = rootedPlethysmMap R r (chromaticPowerSum G₁) ∧
    (chromaticPowerSum (rootedProduct G₁ R r) = chromaticPowerSum (rootedProduct G₂ R r) ↔
      chromaticPowerSum G₁ = chromaticPowerSum G₂)

/-- **Global CSF-Recognizability of Uniform Leaf Extensions and Iterated Star/Path Families**. -/
def Claim.iteratedUniformLeafExtensionGlobalReconstruction_proved : Prop :=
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

/-- **Strictly Improper Fixed-Whisker Dual Equivalence and Global SimpleGraph Equivalence**. -/
def Claim.stanleyConjectureImproperWhiskerDualEquivalence_proved : Prop :=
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

/-- **Strict Sporadic Jumps Above `⌊k / 2⌋` for Truncated Spanning-Forest Layers
(`τ(10) ≥ 6`, `τ(11) ≥ 6`, `τ(13) ≥ 7`)**. -/
def Claim.sporadicTruncatedForestLayerJumpsAboveHalfOrder_proved : Prop :=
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

end TruthMines.Results.StanleyTreeChromaticFrontiers
