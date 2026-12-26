module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Logic.Relation

/-!
# Shared Vocabulary for Edge-Colored Configurations, 1-WL Refinement, and Clique Geometries

Defines vertex colorings (`IsDiscrete`), canonical 1-WL refinement on graphs (`wlColor`) and
edge-colored configurations (`EdgeConfig`, `ConfigAut`, `cfgWlColor`), point-regular clique
geometries (`PointRegularCliqueGeometry`, `cliqueGeomPinBound`), homogeneous and primitive
coherent configurations (`HomogeneousCoherentConfig`, `PrimitiveCoherentConfig`, `nondominantGraph`),
and the triangular / square-lattice exception predicate (`IsTriangularOrSquareLattice`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.CliqueGeometrySplitting

/-! ## Vertex Colorings and Canonical Graph 1-WL Refinement -/

/-- A coloring `χ` is discrete if all vertices receive pairwise distinct colors. -/
def IsDiscrete {V α : Type*} (χ : V → α) : Prop :=
  Function.Injective χ

/-- Initial coloring after individualizing `pins : List V`: each vertex in `pins` receives `1 + i`
where `i` is its first occurrence index in `pins`, and all unpinned vertices receive `0`. -/
def initColor {V : Type*} [DecidableEq V] (pins : List V) (u : V) : ℕ :=
  match pins.idxOf? u with
  | some i => i + 1
  | none => 0

/-- 1-WL step signature of vertex `u` under coloring `c : V → ℕ`: current color followed by the
sorted multiset of neighbor colors. -/
def wlSig {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) (u : V) : List ℕ :=
  c u :: ((G.neighborFinset u).val.map c).sort (· ≤ ·)

/-- Lexicographically sorted palette of all 1-WL signatures occurring in `G` under `c`. -/
def wlPalette {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) : List (List ℕ) :=
  ((Finset.univ : Finset V).image (wlSig G c)).sort (· ≤ ·)

/-- One round of canonical 1-dimensional naive color refinement. -/
def wlStepColor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) (u : V) : ℕ :=
  (wlPalette G c).idxOf (wlSig G c u)

/-- `k`-round canonical 1-dimensional naive color refinement after individualizing `pins`. -/
def wlIterColor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pins : List V) (k : ℕ) : V → ℕ :=
  (wlStepColor G)^[k] (initColor pins)

/-- Stable canonical 1-dimensional naive color refinement after individualizing `pins`. -/
def wlColor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pins : List V) : V → ℕ :=
  wlIterColor G pins (Fintype.card V)

/-! ## Edge-Colored Configurations and Canonical Configuration 1-WL Refinement -/

/-- An edge-colored configuration of arbitrary rank on vertex set `V` with color alphabet `C`,
satisfying the diagonal distinction axiom `c(v, v) ≠ c(u, w)` for `u ≠ w` and transpose closure. -/
structure EdgeConfig (V C : Type*) where
  color : V → V → C
  diagColor : C
  color_diag_iff : ∀ u v : V, color u v = diagColor ↔ u = v
  transpose : C → C
  color_symm : ∀ u v : V, color v u = transpose (color u v)

/-- Automorphism of an edge-colored configuration `cfg`: a bijection preserving all pair colors. -/
structure ConfigAut {V C : Type*} (cfg : EdgeConfig V C) extends V ≃ V where
  map_color' : ∀ u v : V, cfg.color (toFun u) (toFun v) = cfg.color u v

/-- Simple graph formed by any transpose-symmetric set `J` of non-diagonal edge colors of `cfg`
(for example, the nondominant graph `G(𝔛)` of a primitive coherent configuration `𝔛`). -/
def EdgeConfig.colorUnionGraph {V C : Type*} [DecidableEq C]
    (cfg : EdgeConfig V C) (J : Finset C)
    (hNoDiag : cfg.diagColor ∉ J)
    (hSymm : ∀ e ∈ J, cfg.transpose e ∈ J) : SimpleGraph V where
  Adj u v := cfg.color u v ∈ J
  symm := ⟨fun u v h => by
    rw [cfg.color_symm u v]
    exact hSymm _ h⟩
  loopless := ⟨fun u h => by
    rw [(cfg.color_diag_iff u u).2 rfl] at h
    exact hNoDiag h⟩

/-- Out-neighborhood `{w : V | cfg.color u w = e}` of vertex `u` in constituent color `e`. -/
def cfgOutFinset {V C : Type*} [Fintype V] [DecidableEq C]
    (cfg : EdgeConfig V C) (e : C) (u : V) : Finset V :=
  Finset.univ.filter (fun w => cfg.color u w = e)

/-- Canonical 1-WL step signature of vertex `u` on `cfg : EdgeConfig V C`: current vertex color
`[c u]` followed by the sorted multiset of `e`-out-neighbor colors for each constituent color
`e ∈ C` in canonical order. -/
def cfgWlSig {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (c : V → ℕ) (u : V) : List (List ℕ) :=
  [c u] :: (((Finset.univ : Finset C).sort (· ≤ ·)).map fun e =>
    (((cfgOutFinset cfg e u).val.map c).sort (· ≤ ·)))

/-- Sorted palette of all configuration 1-WL signatures occurring in `cfg` under `c`. -/
def cfgWlPalette {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (c : V → ℕ) : List (List (List ℕ)) :=
  ((Finset.univ : Finset V).image (cfgWlSig cfg c)).sort (· ≤ ·)

/-- One round of canonical 1-dimensional naive vertex refinement on `cfg`. -/
def cfgWlStepColor {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (c : V → ℕ) (u : V) : ℕ :=
  (cfgWlPalette cfg c).idxOf (cfgWlSig cfg c u)

/-- `k`-round iterated configuration color refinement starting from `initColor pins`. -/
def cfgWlIterColor {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (pins : List V) (k : ℕ) : V → ℕ :=
  (cfgWlStepColor cfg)^[k] (initColor pins)

/-- Stable canonical 1-dimensional naive vertex refinement on `cfg` after individualizing `pins`
(Sun & Wilmes, *STOC 2015*, §1.3). -/
def cfgWlColor {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (pins : List V) : V → ℕ :=
  cfgWlIterColor cfg pins (Fintype.card V)

/-! ## Point-Regular Clique Geometries -/

/-- A point-regular partial linear space of cliques covering the edges of `G`: every vertex belongs
to exactly `m` lines, every line has at least `t_min` vertices, distinct lines intersect in at most
one vertex, and two distinct vertices are adjacent in `G` iff they share a line. -/
structure PointRegularCliqueGeometry {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m t_min : ℕ) where
  lines : Finset (Finset V)
  line_card_ge : ∀ ℓ ∈ lines, t_min ≤ ℓ.card
  pair_inter_le_one : ∀ ⦃ℓ₁ ℓ₂ : Finset V⦄, ℓ₁ ∈ lines → ℓ₂ ∈ lines → ℓ₁ ≠ ℓ₂ →
    (ℓ₁ ∩ ℓ₂).card ≤ 1
  adj_iff_mem_line : ∀ ⦃u v : V⦄, u ≠ v →
    (G.Adj u v ↔ ∃ ℓ ∈ lines, u ∈ ℓ ∧ v ∈ ℓ)
  point_deg : ∀ u : V, (lines.filter (fun ℓ => u ∈ ℓ)).card = m

/-- Explicit density parameter `B = max(3, 9 n / (2 t_min^2))` for `PointRegularCliqueGeometry`. -/
noncomputable def cliqueGeomParam (n t_min : ℕ) : ℝ :=
  max 3 (9 * (n : ℝ) / (2 * ((t_min : ℝ) ^ 2)))

/-- Explicit upper bound `3 * (⌊64 B^4 ln(2 B n^3)⌋ + 1)` on the number of individualized vertices
needed for naive 1-dimensional color refinement to completely split `V`. -/
noncomputable def cliqueGeomPinBound (n t_min : ℕ) : ℕ :=
  let B := cliqueGeomParam n t_min
  3 * (Nat.floor (64 * B ^ 4 * Real.log (2 * B * ((n : ℝ) ^ 3))) + 1)

/-! ## Homogeneous and Primitive Coherent Configurations -/

/-- A homogeneous coherent configuration on finite vertex set `V` with color set `C`:
every color occurs on some pair, and for every `i, j, k ∈ C`, the number of triangles `(u, w, v)`
with `color u w = j` and `color w v = k` depends only on `i = color u v`. -/
structure HomogeneousCoherentConfig (V C : Type*) [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] extends EdgeConfig V C where
  color_surj : ∀ e : C, ∃ u v : V, color u v = e
  p : C → C → C → ℕ
  coherent : ∀ {u v : V} {i : C} (j k : C), color u v = i →
    (Finset.univ.filter (fun w => color u w = j ∧ color w v = k)).card = p i j k

/-- A primitive coherent configuration of rank `≥ 3`: every non-diagonal constituent digraph is
strongly connected. -/
structure PrimitiveCoherentConfig (V C : Type*) [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] extends HomogeneousCoherentConfig V C where
  rank_ge_three : 3 ≤ Fintype.card C
  primitive : ∀ e : C, e ≠ diagColor → ∀ u v : V,
    Relation.ReflTransGen (fun x y => color x y = e) u v

namespace HomogeneousCoherentConfig

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- Valency `n_e = p^{diag}_{e, e*}` of constituent color `e`. -/
def valency (cfg : HomogeneousCoherentConfig V C) (e : C) : ℕ :=
  cfg.p cfg.diagColor e (cfg.transpose e)

/-- Out-neighborhood `𝔛_e(u) = {v : V | cfg.color u v = e}` of vertex `u` in color `e`. -/
def fiber (cfg : HomogeneousCoherentConfig V C) (u : V) (e : C) : Finset V :=
  Finset.univ.filter (fun v => cfg.color u v = e)

/-- Set `J` of nondominant colors relative to a chosen reference color `domColor`. -/
def nondomColors (cfg : HomogeneousCoherentConfig V C) (domColor : C) : Finset C :=
  (Finset.univ.erase cfg.diagColor).erase domColor

/-- Nondominant degree `ρ = ∑_{e ∈ J} n_e`. -/
def nondomDeg (cfg : HomogeneousCoherentConfig V C) (domColor : C) : ℕ :=
  ∑ e ∈ cfg.nondomColors domColor, cfg.valency e

/-- Parameter `μ = ∑_{j, k ∈ J} p^{domColor}_{j, k}`: common nondominant neighborhood size of any
dominant-colored vertex pair. -/
def domMu (cfg : HomogeneousCoherentConfig V C) (domColor : C) : ℕ :=
  ∑ j ∈ cfg.nondomColors domColor, ∑ k ∈ cfg.nondomColors domColor, cfg.p domColor j k

/-- Parameter `λ_i = ∑_{k ∈ J} p^i_{i, k}`: degree of the graph induced by `G(𝔛)` on `𝔛_i(u)`
(Sun & Wilmes, `arXiv:1510.02195`, §2). -/
def nondomLambda (cfg : HomogeneousCoherentConfig V C) (domColor i : C) : ℕ :=
  ∑ k ∈ cfg.nondomColors domColor, cfg.p i i k

lemma transpose_involutive (cfg : HomogeneousCoherentConfig V C) (e : C) :
    cfg.transpose (cfg.transpose e) = e := by
  rcases cfg.color_surj e with ⟨u, v, huv⟩
  have h1 := cfg.color_symm u v
  have h2 := cfg.color_symm v u
  rw [huv] at h1
  rw [h1] at h2
  exact h2.symm.trans huv

lemma transpose_diagColor (cfg : HomogeneousCoherentConfig V C) :
    cfg.transpose cfg.diagColor = cfg.diagColor := by
  rcases cfg.color_surj cfg.diagColor with ⟨u, v, huv⟩
  have hEq : u = v := (cfg.color_diag_iff u v).1 huv
  subst hEq
  have hd := cfg.color_symm u u
  rw [(cfg.color_diag_iff u u).2 rfl] at hd
  exact hd.symm

lemma diagColor_not_mem_nondomColors (cfg : HomogeneousCoherentConfig V C) (domColor : C) :
    cfg.diagColor ∉ cfg.nondomColors domColor := by
  simp [nondomColors]

lemma mem_nondomColors_iff (cfg : HomogeneousCoherentConfig V C) (domColor e : C) :
    e ∈ cfg.nondomColors domColor ↔ e ≠ domColor ∧ e ≠ cfg.diagColor := by
  simp [nondomColors]

lemma nondomColors_transpose_mem (cfg : HomogeneousCoherentConfig V C) {domColor : C}
    (hDomSymm : cfg.transpose domColor = domColor) {e : C}
    (he : e ∈ cfg.nondomColors domColor) :
    cfg.transpose e ∈ cfg.nondomColors domColor := by
  rw [cfg.mem_nondomColors_iff] at he ⊢
  refine ⟨?_, ?_⟩
  · intro hEq
    apply he.1
    rw [← cfg.transpose_involutive e, hEq, hDomSymm]
  · intro hEq
    apply he.2
    rw [← cfg.transpose_involutive e, hEq, cfg.transpose_diagColor]

/-- The undirected nondominant graph `G(𝔛)` of `cfg` relative to symmetric `domColor`. -/
def nondominantGraph (cfg : HomogeneousCoherentConfig V C) (domColor : C)
    (hDomSymm : cfg.transpose domColor = domColor) : SimpleGraph V :=
  cfg.toEdgeConfig.colorUnionGraph (cfg.nondomColors domColor)
    (cfg.diagColor_not_mem_nondomColors domColor)
    (fun _ he => cfg.nondomColors_transpose_mem hDomSymm he)

instance instDecidableAdjNondominantGraph (cfg : HomogeneousCoherentConfig V C) (domColor : C)
    (hDomSymm : cfg.transpose domColor = domColor) :
    DecidableRel (cfg.nondominantGraph domColor hDomSymm).Adj :=
  fun u v => inferInstanceAs (Decidable (cfg.color u v ∈ cfg.nondomColors domColor))

end HomogeneousCoherentConfig

/-! ## Rank-3 Line-Graph Exceptions and High-`λ` Pin Budget -/

/-- The triangular graph `T(s) = J(s, 2)`: vertices are 2-element subsets of `Fin s`, adjacent iff
they intersect in 1 element. -/
def triangularGraph (s : ℕ) : SimpleGraph { A : Finset (Fin s) // A.card = 2 } where
  Adj A B := (A.1 ∩ B.1).card = 1
  symm := ⟨fun _ _ h => by rwa [Finset.inter_comm]⟩
  loopless := ⟨fun A h => by
    rw [Finset.inter_self, A.2] at h
    cases h⟩

/-- The square lattice graph `L_2(s) = H(2, s)`: vertices are `Fin s × Fin s`, adjacent iff
distinct and agreeing in row or column. -/
def squareLatticeGraph (s : ℕ) : SimpleGraph (Fin s × Fin s) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr h2.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `G` belongs to the two rank-3 line-graph Cameron exception families `T(s)` or `L_2(s)`. -/
def IsTriangularOrSquareLattice {V : Type*} (G : SimpleGraph V) : Prop :=
  (∃ s : ℕ, 3 ≤ s ∧ Nonempty (G ≃g triangularGraph s)) ∨
    (∃ s : ℕ, 2 ≤ s ∧ Nonempty (G ≃g squareLatticeGraph s))

/-- Explicit parameter-dependent individualization budget
`max (cliqueGeomPinBound n (15 * lam_min / 16 + 2)) (24 * (⌊ln n⌋ + 1))`. -/
noncomputable def pccHighLambdaPinBound (n lam_min : ℕ) : ℕ :=
  max (cliqueGeomPinBound n (15 * lam_min / 16 + 2))
    (24 * (Nat.floor (Real.log (n : ℝ)) + 1))

end TruthMines.Results.CliqueGeometrySplitting
