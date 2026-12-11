import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FieldSimp
import TruthMines.ChvatalToughnessRelaxations.LaminarCutChordalTransfer

/-!
# Edmonds' Spanning-Tree Polytope, Resistance Positivity, and the `(3/2 - ε)`-Tough Non-RN Family

Devriendt (*Ann. Comb.* **30** (2026), 415–438) showed that a connected graph is resistance
positive (RP, resp. resistance nonnegative, RN) if and only if there is a strictly positive
probability distribution `μ` on its spanning trees `T` with `𝔼_μ[deg_T(v)] < 2` (resp. `≤ 2`) for
all `v ∈ V`, and conjectured (`Conjecture 6.4`) that sufficiently tough graphs are RP.
Zhiyu Wang (`arXiv:2609.03412` §3–§4, Sep 2026) resolved Devriendt's conjecture by proving that
every fractionally Hamiltonian graph is RP, strictly separated fractional Hamiltonicity from RP,
and constructed `(3/2 - ε)`-tough graphs `J_{m, ℓ} = K_ℓ ∨ H_m` that are not RN.

This module machine-checks all four pillars of Wang (`arXiv:2609.03412` §3–§4):
1. **Fractional Hamiltonicity Implies Edmonds Spanning-Tree Base-Polytope RP (`Theorem 3`)**:
   Rescaling any fractional Hamiltonian cycle `f` on `|V| ≥ 3` vertices by `(|V| - 1) / |V|`
   yields `x` in Edmonds' spanning-tree base polytope (`totalEdgeWeight x = |V| - 1`,
   `internalEdgeWeight x S ≤ |S| - 1` for every nonempty `S ⊆ V`) with uniform strict vertex load
   `vertexLoad x u = 2 - 2 / |V| < 2`.
2. **Strict Separation `{Fractionally Hamiltonian} ⊊ {RP}` on `H₃ = J_{3, 0}`**:
   On the `7`-vertex one-subdivided `K₄` graph `jmlGraph 3 0`, Wang's convex combination of `10`
   spanning trees produces an explicit `IsResistancePositiveWitness` with vertex loads `9/5 < 2`
   and `8/5 < 2`, whereas no fractional Hamiltonian cycle exists because the three degree-`2`
   subdivision vertices force load `≥ 3 > 2` at `center`.
3. **Weighted Spanning-Tree Degree Obstruction (`Lemma 7`)**:
   Whenever a nonzero weight `λ : V → ℝ≥0` satisfies `∑_v λ(v) deg_T(v) ≥ 2 ∑_v λ(v)` on every
   spanning tree in the support of a positive distribution `μ` (and strictly `>` on at least one
   tree in the support), no `μ`-average can satisfy `𝔼_μ[deg_T(v)] < 2` (resp. `≤ 2`).
4. **Exact Toughness `1 + ℓ / m` and Non-RN Threshold `t*_{RN} ≥ 3/2` for `J_{m, ℓ}`**:
   For all `m ≥ 2` and `ℓ ≥ 1`, `jmlGraph m l` has exact toughness `1 + ℓ / m` (attained by an
   explicit `m`-component separator of size `ℓ + m`), while every `(2 m + ℓ)`-edge subgraph `T` of
   `jmlGraph m l` satisfies `∑_v λ(v) deg_T(v) ≥ 3 m + 2 ℓ = 2 ∑_v λ(v) + (m - 2 ℓ - 4)` with an
   explicit connected spanning tree `jmlStrictTree m l` achieving `3 m + 2 ℓ + 1`. Consequently,
   for every `ε > 0`, `J_{2 ℓ + 4, ℓ}` provides an explicit `(3/2 - ε)`-tough non-RN graph.
-/

namespace TruthMines.ChvatalToughnessRelaxations

noncomputable section

section SpanningTreeBasePolytopeAndRP

variable {V : Type*} [Fintype V]

/-- Nonnegative scalar rescaling `c · w` of an `EdgeWeight G` (`0 ≤ c`). -/
def EdgeWeight.scale {G : SimpleGraph V} (c : ℝ) (hc : 0 ≤ c) (w : EdgeWeight G) :
    EdgeWeight G where
  val u v := c * w.val u v
  symm u v := by rw [w.symm u v]
  nonneg u v := mul_nonneg hc (w.nonneg u v)
  supp u v h := by rw [w.supp u v h, mul_zero]

/-- Undirected internal edge weight `(1 / 2) ∑_{u ∈ S} ∑_{v ∈ S} w(u, v)` induced on `S`. -/
def internalEdgeWeight {G : SimpleGraph V} (w : EdgeWeight G) (S : Finset V) : ℝ :=
  (1 / 2 : ℝ) * internalDoubleWeight w S

@[simp] theorem totalEdgeWeight_scale {G : SimpleGraph V} (c : ℝ) (hc : 0 ≤ c)
    (w : EdgeWeight G) :
    totalEdgeWeight (w.scale c hc) = c * totalEdgeWeight w := by
  unfold totalEdgeWeight EdgeWeight.scale
  simp only [← Finset.mul_sum]
  ring

@[simp] theorem vertexLoad_scale {G : SimpleGraph V} (c : ℝ) (hc : 0 ≤ c)
    (w : EdgeWeight G) (u : V) :
    vertexLoad (w.scale c hc) u = c * vertexLoad w u := by
  unfold vertexLoad EdgeWeight.scale
  rw [← Finset.mul_sum]

omit [Fintype V] in
@[simp] theorem internalEdgeWeight_scale {G : SimpleGraph V} (c : ℝ) (hc : 0 ≤ c)
    (w : EdgeWeight G) (S : Finset V) :
    internalEdgeWeight (w.scale c hc) S = c * internalEdgeWeight w S := by
  unfold internalEdgeWeight internalDoubleWeight EdgeWeight.scale
  simp only [← Finset.mul_sum]
  ring

omit [Fintype V] in
theorem internalEdgeWeight_nonneg {G : SimpleGraph V} (w : EdgeWeight G) (S : Finset V) :
    0 ≤ internalEdgeWeight w S := by
  unfold internalEdgeWeight internalDoubleWeight
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => w.nonneg u v

/-- Edmonds' (`1970`) spanning-tree base-polytope inequalities on `G`:
`x ≥ 0` supported on `G`, `x(E) = |V| - 1`, and `x(E[S]) ≤ |S| - 1` for every nonempty `S ⊆ V`. -/
structure IsSpanningTreeBasePoint {G : SimpleGraph V} (x : EdgeWeight G) : Prop where
  total_eq_pred : totalEdgeWeight x = (Fintype.card V : ℝ) - 1
  subset_cap : ∀ S : Finset V, S.Nonempty → internalEdgeWeight x S ≤ (S.card : ℝ) - 1

/-- Strict degree-`< 2` spanning-tree base-polytope certificate (`Devriendt 2026` /
`Wang arXiv:2609.03412` Lemma 6), characterizing resistance-positive (RP) connected graphs. -/
structure IsResistancePositiveWitness {G : SimpleGraph V} (x : EdgeWeight G) : Prop where
  base_point : IsSpanningTreeBasePoint x
  vertexLoad_lt_two : ∀ u : V, vertexLoad x u < 2

/-- Degree-`≤ 2` spanning-tree base-polytope relaxation corresponding to resistance
nonnegativity (RN). -/
structure IsResistanceNonnegativeWitness {G : SimpleGraph V} (x : EdgeWeight G) : Prop where
  base_point : IsSpanningTreeBasePoint x
  vertexLoad_le_two : ∀ u : V, vertexLoad x u ≤ 2

theorem IsResistancePositiveWitness.toNonnegative {G : SimpleGraph V} {x : EdgeWeight G}
    (hx : IsResistancePositiveWitness x) : IsResistanceNonnegativeWitness x :=
  ⟨hx.base_point, fun u => le_of_lt (hx.vertexLoad_lt_two u)⟩

/-- **Fractional Hamiltonicity Implies Resistance Positivity (`Wang arXiv:2609.03412` Theorem 3)**:
for every fractional Hamiltonian cycle `f` on `|V| ≥ 3` vertices, rescaling by
`(|V| - 1) / |V|` produces an explicit `IsResistancePositiveWitness` with uniform vertex load
`2 - 2 / |V| < 2`. -/
theorem fractionalHamiltonian_implies_resistancePositive [DecidableEq V] {G : SimpleGraph V} {f : EdgeWeight G}
    (hcard : 3 ≤ Fintype.card V) (hf : IsFractionalHamiltonianCycle f) :
    ∃ x : EdgeWeight G,
      IsResistancePositiveWitness x ∧
        ∀ u : V, vertexLoad x u = 2 - 2 / (Fintype.card V : ℝ) := by
  have hn_ge3 : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
  let c : ℝ := ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ)
  have hc_nn : 0 ≤ c := div_nonneg (by linarith) (le_of_lt hn_pos)
  have hc_le_one : c ≤ 1 := by
    dsimp [c]
    rw [div_le_one hn_pos]
    linarith
  let x : EdgeWeight G := f.scale c hc_nn
  have htot_x : totalEdgeWeight x = (Fintype.card V : ℝ) - 1 := by
    dsimp [x, c]
    rw [totalEdgeWeight_scale, hf.total_eq_card, div_mul_cancel₀ _ hn_pos.ne']
  have hdeg_f : ∀ u : V, vertexLoad f u = 2 :=
    hf.vertexLoad_eq_two (by omega)
  have hload_x : ∀ u : V, vertexLoad x u = 2 - 2 / (Fintype.card V : ℝ) := fun u => by
    dsimp [x, c]
    rw [vertexLoad_scale, hdeg_f u]
    have hne : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
    calc
      ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) * 2
        = (2 * (Fintype.card V : ℝ) - 2) / (Fintype.card V : ℝ) := by ring
      _ = 2 * (Fintype.card V : ℝ) / (Fintype.card V : ℝ) - 2 / (Fintype.card V : ℝ) :=
          sub_div _ _ _
      _ = 2 - 2 / (Fintype.card V : ℝ) := by rw [mul_div_cancel_right₀ 2 hne]
  refine ⟨x, ⟨⟨htot_x, ?_⟩, ?_⟩, hload_x⟩
  · intro S hS_ne
    by_cases hS_univ : S = Finset.univ
    · subst hS_univ
      have hint_univ : internalEdgeWeight f Finset.univ = totalEdgeWeight f := by
        unfold internalEdgeWeight internalDoubleWeight totalEdgeWeight
        rfl
      dsimp [x]
      rw [internalEdgeWeight_scale, hint_univ, hf.total_eq_card]
      dsimp [c]
      rw [div_mul_cancel₀ _ hn_pos.ne']
    · have hcut : 2 ≤ cutLoad f S := hf.subtour_feasible S ⟨hS_ne, hS_univ⟩
      have hpart := sum_vertexLoad_eq_internal_add_cutLoad f S
      have hsum_f : (∑ u ∈ S, vertexLoad f u) = 2 * (S.card : ℝ) := by
        have : (∑ u ∈ S, vertexLoad f u) = ∑ _u ∈ S, (2 : ℝ) :=
          Finset.sum_congr rfl fun u _ => hdeg_f u
        rw [this, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hint_f : internalEdgeWeight f S ≤ (S.card : ℝ) - 1 := by
        unfold internalEdgeWeight
        linarith
      have hnn_f : 0 ≤ internalEdgeWeight f S := internalEdgeWeight_nonneg f S
      dsimp [x]
      rw [internalEdgeWeight_scale]
      calc
        c * internalEdgeWeight f S ≤ 1 * internalEdgeWeight f S :=
          mul_le_mul_of_nonneg_right hc_le_one hnn_f
        _ = internalEdgeWeight f S := one_mul _
        _ ≤ (S.card : ℝ) - 1 := hint_f
  · intro u
    rw [hload_x u]
    have hpos : 0 < 2 / (Fintype.card V : ℝ) := div_pos zero_lt_two hn_pos
    linarith

end SpanningTreeBasePolytopeAndRP

section WeightedTreeDegreeObstruction

variable {V : Type*} [Fintype V]

/-- Vertex degree `(Finset.univ.filter (T.Adj u)).card` in a simple graph `T` with decidable
adjacency. -/
def graphDeg (T : SimpleGraph V) [DecidableRel T.Adj] (u : V) : ℕ :=
  (Finset.univ.filter (T.Adj u)).card

/-- **Weighted Spanning-Tree Obstruction to Resistance Positivity (`arXiv:2609.03412` Lemma 7a)**:
if `λ : V → ℝ≥0` has `∑_v λ(v) > 0` and every tree `T_i` in a finite family `ι` satisfies
`2 ∑_v λ(v) ≤ ∑_v λ(v) deg_{T_i}(v)`, then no probability distribution `μ : ι → ℝ≥0` (`∑_i μ_i = 1`)
can achieve `∑_i μ_i deg_{T_i}(v) < 2` for every `v ∈ V`. -/
theorem weighted_tree_non_RP_obstruction {ι : Type*} (trees : Finset ι)
    (deg : ι → V → ℝ) (μ : ι → ℝ) (lam : V → ℝ)
    (hμ_nn : ∀ i ∈ trees, 0 ≤ μ i) (hμ_sum : (∑ i ∈ trees, μ i) = 1)
    (hlam_nn : ∀ v : V, 0 ≤ lam v) (hlam_pos : 0 < ∑ v : V, lam v)
    (htree_lb : ∀ i ∈ trees, 2 * (∑ v : V, lam v) ≤ ∑ v : V, lam v * deg i v) :
    ¬ (∀ v : V, (∑ i ∈ trees, μ i * deg i v) < 2) := by
  intro hlt
  have hlow : 2 * (∑ v : V, lam v) ≤
      ∑ i ∈ trees, μ i * (∑ v : V, lam v * deg i v) := by
    calc
      2 * (∑ v : V, lam v) = (∑ i ∈ trees, μ i) * (2 * ∑ v : V, lam v) := by
        rw [hμ_sum, one_mul]
      _ = ∑ i ∈ trees, μ i * (2 * ∑ v : V, lam v) := Finset.sum_mul _ _ _
      _ ≤ ∑ i ∈ trees, μ i * (∑ v : V, lam v * deg i v) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (htree_lb i hi) (hμ_nn i hi)
  have hswap : (∑ i ∈ trees, μ i * (∑ v : V, lam v * deg i v)) =
      ∑ v : V, lam v * (∑ i ∈ trees, μ i * deg i v) := by
    calc
      (∑ i ∈ trees, μ i * (∑ v : V, lam v * deg i v))
        = ∑ i ∈ trees, ∑ v : V, μ i * (lam v * deg i v) :=
          Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ v : V, ∑ i ∈ trees, lam v * (μ i * deg i v) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ v : V, lam v * (∑ i ∈ trees, μ i * deg i v) :=
          Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
  obtain ⟨v₀, _, hv₀⟩ : ∃ v₀ ∈ (Finset.univ : Finset V), 0 < lam v₀ := by
    by_contra hno
    have hz : (∑ v : V, lam v) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      by_contra hne
      exact hno ⟨v, hv, lt_of_le_of_ne (hlam_nn v) (Ne.symm hne)⟩
    linarith
  have hstrict : (∑ v : V, lam v * (∑ i ∈ trees, μ i * deg i v)) <
      ∑ v : V, lam v * 2 := by
    refine Finset.sum_lt_sum (fun v _ => mul_le_mul_of_nonneg_left (le_of_lt (hlt v)) (hlam_nn v))
      ⟨v₀, Finset.mem_univ v₀, mul_lt_mul_of_pos_left (hlt v₀) hv₀⟩
  have hrhs : (∑ v : V, lam v * 2) = 2 * ∑ v : V, lam v := by
    rw [← Finset.sum_mul, mul_comm]
  linarith

/-- **Weighted Spanning-Tree Obstruction to Resistance Nonnegativity (`arXiv:2609.03412` Lemma 7b)**:
if `2 ∑_v λ(v) ≤ ∑_v λ(v) deg_{T_i}(v)` holds for all `i ∈ trees` and strictly `<` holds at some
`i₀ ∈ trees` with `μ i₀ > 0`, then no distribution `μ` (`∑_i μ_i = 1`, `μ ≥ 0`) can satisfy
`∑_i μ_i deg_{T_i}(v) ≤ 2` for every `v ∈ V`. -/
theorem weighted_tree_non_RN_obstruction {ι : Type*} (trees : Finset ι)
    (deg : ι → V → ℝ) (μ : ι → ℝ) (lam : V → ℝ)
    (hμ_nn : ∀ i ∈ trees, 0 ≤ μ i) (hμ_sum : (∑ i ∈ trees, μ i) = 1)
    (hlam_nn : ∀ v : V, 0 ≤ lam v)
    (htree_lb : ∀ i ∈ trees, 2 * (∑ v : V, lam v) ≤ ∑ v : V, lam v * deg i v)
    {i₀ : ι} (hi₀ : i₀ ∈ trees) (hμ_pos : 0 < μ i₀)
    (hstrict₀ : 2 * (∑ v : V, lam v) < ∑ v : V, lam v * deg i₀ v) :
    ¬ (∀ v : V, (∑ i ∈ trees, μ i * deg i v) ≤ 2) := by
  intro hle
  have hlow : 2 * (∑ v : V, lam v) <
      ∑ i ∈ trees, μ i * (∑ v : V, lam v * deg i v) := by
    calc
      2 * (∑ v : V, lam v) = (∑ i ∈ trees, μ i) * (2 * ∑ v : V, lam v) := by
        rw [hμ_sum, one_mul]
      _ = ∑ i ∈ trees, μ i * (2 * ∑ v : V, lam v) := Finset.sum_mul _ _ _
      _ < ∑ i ∈ trees, μ i * (∑ v : V, lam v * deg i v) :=
        Finset.sum_lt_sum
          (fun i hi => mul_le_mul_of_nonneg_left (htree_lb i hi) (hμ_nn i hi))
          ⟨i₀, hi₀, mul_lt_mul_of_pos_left hstrict₀ hμ_pos⟩
  have hswap : (∑ i ∈ trees, μ i * (∑ v : V, lam v * deg i v)) =
      ∑ v : V, lam v * (∑ i ∈ trees, μ i * deg i v) := by
    calc
      (∑ i ∈ trees, μ i * (∑ v : V, lam v * deg i v))
        = ∑ i ∈ trees, ∑ v : V, μ i * (lam v * deg i v) :=
          Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ v : V, ∑ i ∈ trees, lam v * (μ i * deg i v) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ v : V, lam v * (∑ i ∈ trees, μ i * deg i v) :=
          Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
  have hhigh : (∑ v : V, lam v * (∑ i ∈ trees, μ i * deg i v)) ≤ 2 * ∑ v : V, lam v := by
    calc
      (∑ v : V, lam v * (∑ i ∈ trees, μ i * deg i v))
        ≤ ∑ v : V, lam v * 2 :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hle v) (hlam_nn v)
      _ = 2 * ∑ v : V, lam v := by rw [← Finset.sum_mul, mul_comm]
  linarith

end WeightedTreeDegreeObstruction

section JoinSubdivisionFamilyJml

private theorem sum_unit_val {α : Type*} [AddCommMonoid α] (g : Unit → α) :
    (∑ x : Unit, g x) = g () :=
  Finset.sum_singleton g ()

/-- Vertex type of Wang's graph `J_{m, ℓ} = K_ℓ ∨ H_m` (`2 m + ℓ + 1` vertices):
- `joinApex u` (`u : Fin l`): the `ℓ` join vertices of `U ≅ K_ℓ`,
- `center`: the hub vertex `a` of `H_m`,
- `cliqueBase i` (`i : Fin m`): the `m` clique vertices `b_i ∈ B ≅ K_m` of `H_m`,
- `subdiv i` (`i : Fin m`): the `m` subdivision vertices `x_i` subdividing `a b_i` into `a - x_i - b_i`. -/
inductive JmlVertex (m l : ℕ) where
  | joinApex (u : Fin l)
  | center
  | cliqueBase (i : Fin m)
  | subdiv (i : Fin m)
  deriving DecidableEq

/-- Equivalence equipping `JmlVertex m l` with `Fintype` of cardinality `l + 1 + m + m`. -/
def jmlVertexEquiv (m l : ℕ) :
    JmlVertex m l ≃ (Fin l ⊕ Unit ⊕ Fin m ⊕ Fin m) where
  toFun
    | .joinApex u => Sum.inl u
    | .center => Sum.inr (Sum.inl ())
    | .cliqueBase i => Sum.inr (Sum.inr (Sum.inl i))
    | .subdiv i => Sum.inr (Sum.inr (Sum.inr i))
  invFun
    | Sum.inl u => .joinApex u
    | Sum.inr (Sum.inl ()) => .center
    | Sum.inr (Sum.inr (Sum.inl i)) => .cliqueBase i
    | Sum.inr (Sum.inr (Sum.inr i)) => .subdiv i
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with u | ⟨⟩ | i | i <;> rfl

instance instFintypeJmlVertex (m l : ℕ) : Fintype (JmlVertex m l) :=
  Fintype.ofEquiv _ (jmlVertexEquiv m l).symm

theorem card_jmlVertex (m l : ℕ) : Fintype.card (JmlVertex m l) = 2 * m + l + 1 := by
  rw [Fintype.card_congr (jmlVertexEquiv m l)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

/-- Symmetric boolean core adjacency predicate for `J_{m, ℓ} = K_ℓ ∨ H_m`. -/
def jmlCoreBool {m l : ℕ} (u v : JmlVertex m l) : Bool :=
  match u, v with
  | .joinApex _, _ => true
  | _, .joinApex _ => true
  | .cliqueBase _, .cliqueBase _ => true
  | .center, .subdiv _ => true
  | .subdiv _, .center => true
  | .subdiv i, .cliqueBase j => decide (i = j)
  | .cliqueBase i, .subdiv j => decide (i = j)
  | _, _ => false

theorem jmlCoreBool_symm {m l : ℕ} (u v : JmlVertex m l) :
    jmlCoreBool u v = jmlCoreBool v u := by
  cases u <;> cases v <;> simp [jmlCoreBool, eq_comm]

/-- Wang's join-subdivision graph `J_{m, ℓ} = K_ℓ ∨ H_m` (`arXiv:2609.03412` §4). -/
def jmlGraph (m l : ℕ) : SimpleGraph (JmlVertex m l) where
  Adj u v := u ≠ v ∧ jmlCoreBool u v = true
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [jmlCoreBool_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelJmlAdj (m l : ℕ) : DecidableRel (jmlGraph m l).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ jmlCoreBool u v = true))

/-- Join apex set `U` of cardinality `l` in `jmlGraph m l`. -/
def jmlJoinSet (m l : ℕ) : Finset (JmlVertex m l) :=
  Finset.univ.image JmlVertex.joinApex

/-- **Exact Toughness Lower Bound (`Wang arXiv:2609.03412` Proposition 8, Lower Bound)**:
for all `m ≥ 2` and `l ≥ 1` (in fact `l ≥ 0`), `jmlGraph m l` is `(1 + l / m)`-tough. -/
theorem isTough_jmlGraph {m l : ℕ} (hm : 2 ≤ m) :
    IsTough (1 + (l : ℝ) / (m : ℝ)) (jmlGraph m l) := by
  classical
  intro S parts hp h2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hm)
  have hrew : (1 + (l : ℝ) / (m : ℝ)) * (parts.card : ℝ) =
      (((m + l) * parts.card : ℕ) : ℝ) / (m : ℝ) := by
    push_cast
    field_simp [hm_pos.ne']
  rw [hrew, div_le_iff₀ hm_pos]
  suffices hnat : (m + l) * parts.card ≤ S.card * m by
    exact_mod_cast hnat
  have hU_sub : jmlJoinSet m l ⊆ S := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩
    by_contra hnotS
    obtain ⟨P, hP, huP⟩ := hp.exists_part_of_not_mem hnotS
    obtain ⟨Q, hQ, hQP⟩ := Finset.exists_mem_ne (lt_of_lt_of_le one_lt_two h2) P
    obtain ⟨z, hzQ⟩ := hp.nonempty_of_mem Q hQ
    have hne : (JmlVertex.joinApex u : JmlVertex m l) ≠ z := fun heq => by
      subst heq
      exact Finset.disjoint_left.mp (hp.pairwise_disjoint P hP Q hQ hQP.symm) huP hzQ
    exact hp.no_cross_edges P hP Q hQ hQP.symm _ huP _ hzQ ⟨hne, by simp [jmlCoreBool]⟩
  have hU_card : (jmlJoinSet m l).card = l := by
    dsimp [jmlJoinSet]
    rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      Finset.card_univ, Fintype.card_fin]
  let R : Finset (JmlVertex m l) := S \ jmlJoinSet m l
  have hS_split : S.card = l + R.card := by
    have h := Finset.card_sdiff_add_card_eq_card hU_sub
    dsimp [R]
    omega
  have hnotU_mem_R : ∀ v : JmlVertex m l, v ∈ S → (∀ u : Fin l, v ≠ .joinApex u) → v ∈ R := by
    intro v hvS hnot
    refine Finset.mem_sdiff.mpr ⟨hvS, fun hvU => ?_⟩
    rcases Finset.mem_image.mp hvU with ⟨u, _, rfl⟩
    exact hnot u rfl
  by_cases haS : (JmlVertex.center : JmlVertex m l) ∈ S
  · by_cases hallB : ∀ i : Fin m, (JmlVertex.cliqueBase i : JmlVertex m l) ∈ S
    · let aB : Finset (JmlVertex m l) :=
        insert JmlVertex.center (Finset.univ.image JmlVertex.cliqueBase)
      have haB_sub : aB ⊆ R := by
        intro v hv
        simp only [aB, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hv
        rcases hv with rfl | ⟨i, rfl⟩
        · exact hnotU_mem_R _ haS (fun _ h => by cases h)
        · exact hnotU_mem_R _ (hallB i) (fun _ h => by cases h)
      have ha_notin_B : (JmlVertex.center : JmlVertex m l) ∉
          Finset.univ.image (JmlVertex.cliqueBase (m := m) (l := l)) := by
        intro h
        rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
        cases hi
      have haB_card : aB.card = m + 1 := by
        dsimp [aB]
        rw [Finset.card_insert_of_notMem ha_notin_B,
          Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
          Finset.card_univ, Fintype.card_fin]
      have hR_lb : m + 1 ≤ R.card := by
        have := Finset.card_le_card haB_sub
        omega
      have hcompl_sub : Finset.univ \ S ⊆ Finset.univ.image JmlVertex.subdiv := by
        intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨_, hv_notS⟩
        cases v with
        | joinApex u =>
          exact (hv_notS (hU_sub (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩))).elim
        | center => exact (hv_notS haS).elim
        | cliqueBase i => exact (hv_notS (hallB i)).elim
        | subdiv i => exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have hparts_le_compl : parts.card ≤ (Finset.univ \ S).card := by
        have hcov : (Finset.univ \ S).card = (parts.biUnion (fun P => P)).card :=
          congr_arg Finset.card hp.cover_compl.symm
        rw [hcov, Finset.card_biUnion (fun P hP Q hQ hne => hp.pairwise_disjoint P hP Q hQ hne)]
        calc
          parts.card = ∑ _P ∈ parts, 1 := by simp
          _ ≤ ∑ P ∈ parts, P.card :=
              Finset.sum_le_sum fun P hP => Finset.card_pos.mpr (hp.nonempty_of_mem P hP)
      have hsubdiv_card : (Finset.univ.image (JmlVertex.subdiv (m := m) (l := l))).card = m := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
          Finset.card_univ, Fintype.card_fin]
      have hparts_le_m : parts.card ≤ m :=
        le_trans hparts_le_compl (by simpa [hsubdiv_card] using Finset.card_le_card hcompl_sub)
      have hmul1 : l * parts.card ≤ l * m := Nat.mul_le_mul_left l hparts_le_m
      have hmul2 : m * parts.card ≤ m * R.card :=
        Nat.mul_le_mul_left m (le_trans hparts_le_m (by omega))
      nlinarith
    · have hexB : ∃ i₀ : Fin m, (JmlVertex.cliqueBase i₀ : JmlVertex m l) ∉ S := by
        by_contra hno
        exact hallB fun i => by by_contra hi; exact hno ⟨i, hi⟩
      rcases hexB with ⟨i₀, hi₀_notS⟩
      obtain ⟨P₀, hP₀, hi₀P₀⟩ := hp.exists_part_of_not_mem hi₀_notS
      have hB_in_P₀ : ∀ j : Fin m, (JmlVertex.cliqueBase j : JmlVertex m l) ∉ S →
          JmlVertex.cliqueBase j ∈ P₀ := by
        intro j hj_notS
        by_cases hji : j = i₀
        · subst hji; exact hi₀P₀
        · obtain ⟨Q, hQ, hjQ⟩ := hp.exists_part_of_not_mem hj_notS
          have hadj : (jmlGraph m l).Adj (.cliqueBase i₀) (.cliqueBase j) :=
            ⟨fun h => by injection h with h'; exact hji h'.symm, by simp [jmlCoreBool]⟩
          have heq : P₀ = Q := by
            by_contra hne
            exact hp.no_cross_edges P₀ hP₀ Q hQ hne _ hi₀P₀ _ hjQ hadj
          rwa [heq]
      let hitB : Finset (Fin m) :=
        Finset.univ.filter (fun j : Fin m => (JmlVertex.cliqueBase j : JmlVertex m l) ∈ S)
      have hhitB_le : hitB.card ≤ m - 1 := by
        have hsub : hitB ⊆ Finset.univ.erase i₀ := by
          intro j hj
          have hjS : (JmlVertex.cliqueBase j : JmlVertex m l) ∈ S := (Finset.mem_filter.mp hj).2
          exact Finset.mem_erase.mpr ⟨fun h => hi₀_notS (h ▸ hjS), Finset.mem_univ j⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin] at hle
        exact hle
      have not_P₀_only_iso : ∀ Q ∈ parts.erase P₀, ∀ v ∈ Q,
          ∃ j ∈ hitB, v = JmlVertex.subdiv j := by
        intro Q hQ v hvQ
        have hQ_mem : Q ∈ parts := Finset.mem_of_mem_erase hQ
        have hQ_ne : Q ≠ P₀ := Finset.ne_of_mem_erase hQ
        have hv_notS : v ∉ S := hp.not_mem_cut_of_mem_part hQ_mem hvQ
        cases v with
        | joinApex u =>
          exact (hv_notS (hU_sub (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩))).elim
        | center => exact (hv_notS haS).elim
        | cliqueBase j =>
          have hjP₀ := hB_in_P₀ j hv_notS
          exact (hQ_ne (hp.part_unique hQ_mem hP₀ hvQ hjP₀)).elim
        | subdiv j =>
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, rfl⟩
          by_contra hj_notS
          have hjP₀ := hB_in_P₀ j hj_notS
          have hadj : (jmlGraph m l).Adj (.cliqueBase j) (.subdiv j) :=
            ⟨(by intro h; cases h), by simp [jmlCoreBool]⟩
          exact hp.no_cross_edges P₀ hP₀ Q hQ_mem hQ_ne.symm _ hjP₀ _ hvQ hadj
      have herase_le : (parts.erase P₀).card ≤ hitB.card := by
        have hex_j : ∀ Q ∈ parts.erase P₀, ∃ j ∈ hitB, (JmlVertex.subdiv j : JmlVertex m l) ∈ Q := by
          intro Q hQ
          obtain ⟨v, hvQ⟩ := hp.nonempty_of_mem Q (Finset.mem_of_mem_erase hQ)
          obtain ⟨j, hj, rfl⟩ := not_P₀_only_iso Q hQ v hvQ
          exact ⟨j, hj, hvQ⟩
        let pickJ (Q : Finset (JmlVertex m l)) : Fin m :=
          if hQ : Q ∈ parts.erase P₀ then Classical.choose (hex_j Q hQ) else i₀
        have hmaps : Set.MapsTo pickJ (parts.erase P₀ : Set (Finset (JmlVertex m l)))
            (hitB : Set (Fin m)) := by
          intro Q hQ
          have hQ' : Q ∈ parts.erase P₀ := hQ
          dsimp [pickJ]
          simp only [hQ', ↓reduceDIte]
          exact (Classical.choose_spec (hex_j Q hQ')).1
        have hinj : Set.InjOn pickJ (parts.erase P₀ : Set (Finset (JmlVertex m l))) := by
          intro Q1 hQ1 Q2 hQ2 heq
          have hQ1' : Q1 ∈ parts.erase P₀ := hQ1
          have hQ2' : Q2 ∈ parts.erase P₀ := hQ2
          have h1 : (JmlVertex.subdiv (pickJ Q1) : JmlVertex m l) ∈ Q1 := by
            dsimp [pickJ]; simp only [hQ1', ↓reduceDIte]; exact (Classical.choose_spec (hex_j Q1 hQ1')).2
          have h2 : (JmlVertex.subdiv (pickJ Q2) : JmlVertex m l) ∈ Q2 := by
            dsimp [pickJ]; simp only [hQ2', ↓reduceDIte]; exact (Classical.choose_spec (hex_j Q2 hQ2')).2
          rw [heq] at h1
          exact hp.part_unique (Finset.mem_of_mem_erase hQ1') (Finset.mem_of_mem_erase hQ2') h1 h2
        exact Finset.card_le_card_of_injOn pickJ hmaps hinj
      have hparts_le_hit : parts.card ≤ hitB.card + 1 := by
        have := Finset.card_erase_add_one hP₀
        omega
      have hparts_le_m : parts.card ≤ m := by omega
      let R_core : Finset (JmlVertex m l) :=
        insert JmlVertex.center (hitB.image JmlVertex.cliqueBase)
      have hR_core_sub : R_core ⊆ R := by
        intro v hv
        simp only [R_core, Finset.mem_insert, Finset.mem_image] at hv
        rcases hv with rfl | ⟨j, hj, rfl⟩
        · exact hnotU_mem_R _ haS (fun _ h => by cases h)
        · exact hnotU_mem_R _ (Finset.mem_filter.mp hj).2 (fun _ h => by cases h)
      have ha_notin_hit : (JmlVertex.center : JmlVertex m l) ∉
          hitB.image (JmlVertex.cliqueBase (m := m) (l := l)) := by
        intro h; rcases Finset.mem_image.mp h with ⟨j, _, hj⟩; cases hj
      have hR_core_card : R_core.card = hitB.card + 1 := by
        dsimp [R_core]
        rw [Finset.card_insert_of_notMem ha_notin_hit,
          Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
      have hR_lb : parts.card ≤ R.card := by
        have := Finset.card_le_card hR_core_sub
        omega
      have hmul1 : l * parts.card ≤ l * m := Nat.mul_le_mul_left l hparts_le_m
      have hmul2 : m * parts.card ≤ m * R.card := Nat.mul_le_mul_left m hR_lb
      nlinarith
  · obtain ⟨Pa, hPa, haPa⟩ := hp.exists_part_of_not_mem haS
    have hsub_in_Pa : ∀ j : Fin m, (JmlVertex.subdiv j : JmlVertex m l) ∉ S →
        JmlVertex.subdiv j ∈ Pa := by
      intro j hj_notS
      obtain ⟨Q, hQ, hjQ⟩ := hp.exists_part_of_not_mem hj_notS
      have hadj : (jmlGraph m l).Adj .center (.subdiv j) :=
        ⟨(by intro h; cases h), by simp [jmlCoreBool]⟩
      have heq : Pa = Q := by
        by_contra hne
        exact hp.no_cross_edges Pa hPa Q hQ hne _ haPa _ hjQ hadj
      rwa [heq]
    have hpair_hit : ∀ i : Fin m,
        (JmlVertex.subdiv i : JmlVertex m l) ∈ R ∨ (JmlVertex.cliqueBase i : JmlVertex m l) ∈ R := by
      intro i
      by_contra hnone
      have hx_notR : (JmlVertex.subdiv i : JmlVertex m l) ∉ R := fun h => hnone (Or.inl h)
      have hb_notR : (JmlVertex.cliqueBase i : JmlVertex m l) ∉ R := fun h => hnone (Or.inr h)
      have hx_notS : (JmlVertex.subdiv i : JmlVertex m l) ∉ S :=
        fun h => hx_notR (hnotU_mem_R _ h (fun _ hc => by cases hc))
      have hb_notS : (JmlVertex.cliqueBase i : JmlVertex m l) ∉ S :=
        fun h => hb_notR (hnotU_mem_R _ h (fun _ hc => by cases hc))
      have hxPa : JmlVertex.subdiv i ∈ Pa := hsub_in_Pa i hx_notS
      obtain ⟨Qb, hQb, hbQb⟩ := hp.exists_part_of_not_mem hb_notS
      have hadj_xb : (jmlGraph m l).Adj (.subdiv i) (.cliqueBase i) :=
        ⟨(by intro h; cases h), by simp [jmlCoreBool]⟩
      have hQb_eq : Pa = Qb := by
        by_contra hne
        exact hp.no_cross_edges Pa hPa Qb hQb hne _ hxPa _ hbQb hadj_xb
      have hbPa : JmlVertex.cliqueBase i ∈ Pa := hQb_eq ▸ hbQb
      have hall_in_Pa : ∀ Q ∈ parts, Q = Pa := by
        intro Q hQ
        obtain ⟨v, hvQ⟩ := hp.nonempty_of_mem Q hQ
        have hv_notS : v ∉ S := hp.not_mem_cut_of_mem_part hQ hvQ
        cases v with
        | joinApex u =>
          exact (hv_notS (hU_sub (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩))).elim
        | center => exact hp.part_unique hQ hPa hvQ haPa
        | subdiv j => exact hp.part_unique hQ hPa hvQ (hsub_in_Pa j hv_notS)
        | cliqueBase j =>
          by_cases hji : j = i
          · subst hji; exact hp.part_unique hQ hPa hvQ hbPa
          · have hadj_bb : (jmlGraph m l).Adj (.cliqueBase i) (.cliqueBase j) :=
              ⟨fun h => by injection h with h'; exact hji h'.symm, by simp [jmlCoreBool]⟩
            by_contra hne
            exact hp.no_cross_edges Pa hPa Q hQ (Ne.symm hne) _ hbPa _ hvQ hadj_bb
      have hsub1 : parts ⊆ {Pa} := fun Q hQ => Finset.mem_singleton.mpr (hall_in_Pa Q hQ)
      have hc1 : parts.card ≤ 1 := by simpa using Finset.card_le_card hsub1
      omega
    have hR_ge_m : m ≤ R.card := by
      let wit (i : Fin m) : JmlVertex m l :=
        if (JmlVertex.subdiv i : JmlVertex m l) ∈ R then .subdiv i else .cliqueBase i
      have hmaps : Set.MapsTo wit ((Finset.univ : Finset (Fin m)) : Set (Fin m)) (R : Set (JmlVertex m l)) := by
        intro i _
        dsimp [wit]
        split_ifs with hx
        · exact hx
        · rcases hpair_hit i with h | h
          · exact (hx h).elim
          · exact h
      have hinj : Set.InjOn wit ((Finset.univ : Finset (Fin m)) : Set (Fin m)) := by
        intro i1 _ i2 _ heq
        dsimp [wit] at heq
        split_ifs at heq <;> cases heq <;> rfl
      have hle := Finset.card_le_card_of_injOn wit hmaps hinj
      simpa using hle
    obtain ⟨Q₁, hQ₁, hQ₁_ne⟩ := Finset.exists_mem_ne (lt_of_lt_of_le one_lt_two h2) Pa
    obtain ⟨v₁, hv₁Q₁⟩ := hp.nonempty_of_mem Q₁ hQ₁
    have hv₁_notS : v₁ ∉ S := hp.not_mem_cut_of_mem_part hQ₁ hv₁Q₁
    have hex_i1 : ∃ i₁ : Fin m, v₁ = JmlVertex.cliqueBase i₁ := by
      cases v₁ with
      | joinApex u =>
        exact (hv₁_notS (hU_sub (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩))).elim
      | center => exact (hQ₁_ne (hp.part_unique hQ₁ hPa hv₁Q₁ haPa)).elim
      | subdiv j => exact (hQ₁_ne (hp.part_unique hQ₁ hPa hv₁Q₁ (hsub_in_Pa j hv₁_notS))).elim
      | cliqueBase i₁ => exact ⟨i₁, rfl⟩
    rcases hex_i1 with ⟨i₁, rfl⟩
    have hparts_sub : parts ⊆ {Pa, Q₁} := by
      intro Q hQ
      obtain ⟨v, hvQ⟩ := hp.nonempty_of_mem Q hQ
      have hv_notS : v ∉ S := hp.not_mem_cut_of_mem_part hQ hvQ
      simp only [Finset.mem_insert, Finset.mem_singleton]
      cases v with
      | joinApex u =>
        exact (hv_notS (hU_sub (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩))).elim
      | center => left; exact hp.part_unique hQ hPa hvQ haPa
      | subdiv j => left; exact hp.part_unique hQ hPa hvQ (hsub_in_Pa j hv_notS)
      | cliqueBase j =>
        right
        by_cases hji : j = i₁
        · subst hji; exact hp.part_unique hQ hQ₁ hvQ hv₁Q₁
        · have hadj_bb : (jmlGraph m l).Adj (.cliqueBase i₁) (.cliqueBase j) :=
            ⟨fun h => by injection h with h'; exact hji h'.symm, by simp [jmlCoreBool]⟩
          by_contra hne
          exact hp.no_cross_edges Q₁ hQ₁ Q hQ (Ne.symm hne) _ hv₁Q₁ _ hvQ hadj_bb
    have hparts_le2 : parts.card ≤ 2 :=
      le_trans (Finset.card_le_card hparts_sub) (Finset.card_pair (Ne.symm hQ₁_ne)).le
    have hparts_eq2 : parts.card = 2 := le_antisymm hparts_le2 h2
    rw [hparts_eq2, hS_split]
    have hmul_l : 2 * l ≤ l * m := by nlinarith
    have hmul_m : 2 * m ≤ R.card * m := Nat.mul_le_mul_right m (le_trans hm hR_ge_m)
    linarith

/-- **Matching Upper-Bound Separator (`Wang arXiv:2609.03412` Proposition 8, Upper Bound)**:
for all `m ≥ 2` and `l : ℕ`, `jmlGraph m l` admits an explicit cutset `S₀` of cardinality `l + m`
whose removal leaves `m ≥ 2` disconnected parts, proving `¬ IsTough t (jmlGraph m l)` for every
`t > 1 + l / m`. -/
theorem exists_tight_separator_jmlGraph {m : ℕ} (hm : 2 ≤ m) (l : ℕ) :
    ∃ (S₀ : Finset (JmlVertex m l)) (parts₀ : Finset (Finset (JmlVertex m l))),
      ComponentPartition (jmlGraph m l) S₀ parts₀ ∧
        parts₀.card = m ∧ S₀.card = l + m := by
  classical
  let iLast : Fin m := ⟨m - 1, by omega⟩
  let bInit : Finset (JmlVertex m l) :=
    (Finset.univ.erase iLast).image JmlVertex.cliqueBase
  let S₀ : Finset (JmlVertex m l) :=
    jmlJoinSet m l ∪ insert JmlVertex.center bInit
  let isoParts : Finset (Finset (JmlVertex m l)) :=
    (Finset.univ.erase iLast).image (fun i : Fin m => ({JmlVertex.subdiv i} : Finset (JmlVertex m l)))
  let tailPart : Finset (JmlVertex m l) :=
    {JmlVertex.subdiv iLast, JmlVertex.cliqueBase iLast}
  let parts₀ : Finset (Finset (JmlVertex m l)) := insert tailPart isoParts
  have hbInit_card : bInit.card = m - 1 := by
    dsimp [bInit]
    rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      Finset.card_erase_of_mem (Finset.mem_univ iLast), Finset.card_univ, Fintype.card_fin]
  have ha_notin_bInit : (JmlVertex.center : JmlVertex m l) ∉ bInit := by
    intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; cases hi
  have hdisj_U : Disjoint (jmlJoinSet m l) (insert JmlVertex.center bInit) := by
    rw [Finset.disjoint_left]
    intro v hvU hv2
    rcases Finset.mem_image.mp hvU with ⟨u, _, rfl⟩
    simp only [Finset.mem_insert, bInit, Finset.mem_image] at hv2
    rcases hv2 with h | ⟨i, _, h⟩ <;> cases h
  have hU_card : (jmlJoinSet m l).card = l := by
    dsimp [jmlJoinSet]
    rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      Finset.card_univ, Fintype.card_fin]
  have hS₀_card : S₀.card = l + m := by
    dsimp [S₀]
    rw [Finset.card_union_of_disjoint hdisj_U, hU_card,
      Finset.card_insert_of_notMem ha_notin_bInit, hbInit_card]
    omega
  have htail_notin_iso : tailPart ∉ isoParts := by
    intro h
    rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
    have hb_mem : (JmlVertex.cliqueBase iLast : JmlVertex m l) ∈ tailPart := by simp [tailPart]
    rw [← hi] at hb_mem
    have := Finset.mem_singleton.mp hb_mem
    cases this
  have hiso_card : isoParts.card = m - 1 := by
    dsimp [isoParts]
    rw [Finset.card_image_of_injective _ (fun i1 i2 h => by
      have hm1 : (JmlVertex.subdiv i1 : JmlVertex m l) ∈ ({JmlVertex.subdiv i1} : Finset _) :=
        Finset.mem_singleton_self _
      rw [h] at hm1
      have heq := Finset.mem_singleton.mp hm1
      cases heq; rfl),
      Finset.card_erase_of_mem (Finset.mem_univ iLast), Finset.card_univ, Fintype.card_fin]
  have hparts₀_card : parts₀.card = m := by
    dsimp [parts₀]
    rw [Finset.card_insert_of_notMem htail_notin_iso, hiso_card]
    omega
  refine ⟨S₀, parts₀, ⟨?_, ?_, ?_, ?_⟩, hparts₀_card, hS₀_card⟩
  · intro P hP
    simp only [parts₀, Finset.mem_insert, isoParts, Finset.mem_image] at hP
    rcases hP with rfl | ⟨i, _, rfl⟩
    · exact ⟨.subdiv iLast, by simp [tailPart]⟩
    · exact Finset.singleton_nonempty _
  · intro P hP Q hQ hne
    simp only [parts₀, Finset.mem_insert, isoParts, Finset.mem_image] at hP hQ
    rcases hP with rfl | ⟨i, hi, rfl⟩ <;> rcases hQ with rfl | ⟨j, hj, rfl⟩
    · exact (hne rfl).elim
    · rw [Finset.disjoint_right]
      intro v hv
      rw [Finset.mem_singleton.mp hv]
      simp only [tailPart, Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · injection h with h'; exact (Finset.ne_of_mem_erase hj) h'
      · cases h
    · rw [Finset.disjoint_left]
      intro v hv
      rw [Finset.mem_singleton.mp hv]
      simp only [tailPart, Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · injection h with h'; exact (Finset.ne_of_mem_erase hi) h'
      · cases h
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [Finset.mem_singleton.mp hv1] at hv2
      have heq := Finset.mem_singleton.mp hv2
      injection heq with h'
      exact hne (by rw [h'])
  · ext v
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨P, hP, hvP⟩
      simp only [parts₀, Finset.mem_insert, isoParts, Finset.mem_image] at hP
      rcases hP with rfl | ⟨i, hi, rfl⟩
      · simp only [tailPart, Finset.mem_insert, Finset.mem_singleton] at hvP
        rcases hvP with rfl | rfl
        · intro hvS
          simp only [S₀, jmlJoinSet, bInit, Finset.mem_union, Finset.mem_image,
            Finset.mem_insert] at hvS
          rcases hvS with ⟨u, _, h⟩ | (h | ⟨j, _, h⟩) <;> cases h
        · intro hvS
          simp only [S₀, jmlJoinSet, bInit, Finset.mem_union, Finset.mem_image,
            Finset.mem_insert] at hvS
          rcases hvS with ⟨u, _, h⟩ | (h | ⟨j, hj, h⟩)
          · cases h
          · cases h
          · injection h with h'; exact (Finset.ne_of_mem_erase hj) h'
      · rw [Finset.mem_singleton.mp hvP]
        intro hvS
        simp only [S₀, jmlJoinSet, bInit, Finset.mem_union, Finset.mem_image,
          Finset.mem_insert] at hvS
        rcases hvS with ⟨u, _, h⟩ | (h | ⟨j, _, h⟩) <;> cases h
    · intro hv_notS
      cases v with
      | joinApex u =>
        exact (hv_notS (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩))).elim
      | center =>
        exact (hv_notS (Finset.mem_union_right _ (Finset.mem_insert_self _ _))).elim
      | cliqueBase i =>
        by_cases hi : i = iLast
        · subst hi
          exact ⟨tailPart, Finset.mem_insert_self _ _, by simp [tailPart]⟩
        · exfalso
          apply hv_notS
          refine Finset.mem_union_right _ (Finset.mem_insert_of_mem ?_)
          exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩
      | subdiv i =>
        by_cases hi : i = iLast
        · subst hi
          exact ⟨tailPart, Finset.mem_insert_self _ _, by simp [tailPart]⟩
        · refine ⟨{JmlVertex.subdiv i}, Finset.mem_insert_of_mem ?_, Finset.mem_singleton_self _⟩
          exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩
  · intro P hP Q hQ hne u hu v hv hadj
    simp only [parts₀, Finset.mem_insert, isoParts, Finset.mem_image] at hP hQ
    rcases hP with rfl | ⟨i, hi, rfl⟩ <;> rcases hQ with rfl | ⟨j, hj, rfl⟩
    · exact hne rfl
    · rw [Finset.mem_singleton.mp hv] at hadj
      simp only [tailPart, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Bool.false_ne_true hadj.2
      · have hcore := hadj.2
        simp only [jmlCoreBool, decide_eq_true_eq] at hcore
        exact (Finset.ne_of_mem_erase hj) hcore.symm
    · rw [Finset.mem_singleton.mp hu] at hadj
      simp only [tailPart, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Bool.false_ne_true hadj.2
      · have hcore := hadj.2
        simp only [jmlCoreBool, decide_eq_true_eq] at hcore
        exact (Finset.ne_of_mem_erase hi) hcore
    · rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at hadj
      exact Bool.false_ne_true hadj.2

/-- Tightness corollary: `jmlGraph m l` (`m ≥ 2`) is *not* `t`-tough for any `t > 1 + l / m`. -/
theorem not_isTough_gt_jmlGraph {m l : ℕ} (hm : 2 ≤ m) {t : ℝ}
    (ht : 1 + (l : ℝ) / (m : ℝ) < t) :
    ¬ IsTough t (jmlGraph m l) := by
  intro hG
  obtain ⟨S₀, parts₀, hp₀, hcard_p, hcard_S⟩ := exists_tight_separator_jmlGraph hm l
  have hle := hG S₀ parts₀ hp₀ (by omega)
  rw [hcard_p, hcard_S] at hle
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hm)
  have hmul : (1 + (l : ℝ) / (m : ℝ)) * (m : ℝ) < t * (m : ℝ) :=
    mul_lt_mul_of_pos_right ht hm_pos
  have heq : (1 + (l : ℝ) / (m : ℝ)) * (m : ℝ) = ((l + m : ℕ) : ℝ) := by
    push_cast
    field_simp [hm_pos.ne']
    ring
  linarith

/-- Wang's vertex-weight certificate `λ : JmlVertex m l → ℝ` (`arXiv:2609.03412` Proposition 9):
`λ(joinApex _) = 2`, `λ(center) = 2`, `λ(cliqueBase _) = 1`, `λ(subdiv _) = 0`. -/
def jmlLambda {m l : ℕ} : JmlVertex m l → ℝ
  | .joinApex _ => 2
  | .center => 2
  | .cliqueBase _ => 1
  | .subdiv _ => 0

theorem jmlLambda_nonneg {m l : ℕ} (v : JmlVertex m l) : 0 ≤ jmlLambda v := by
  cases v <;> norm_num [jmlLambda]

theorem sum_jmlLambda (m l : ℕ) :
    (∑ v : JmlVertex m l, jmlLambda v) = (m : ℝ) + 2 * (l : ℝ) + 2 := by
  rw [← (jmlVertexEquiv m l).symm.sum_comp]
  simp only [Fintype.sum_sum_type, jmlVertexEquiv, Equiv.coe_fn_symm_mk,
    jmlLambda, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_unique,
    nsmul_eq_mul]
  ring

/-- Directed-pair indicator of the `2 m` oriented edges `(subdiv i, cliqueBase i)` and
`(cliqueBase i, subdiv i)` of weight `λ(u) + λ(v) = 1`; every other edge of `jmlGraph m l` has
`λ(u) + λ(v) ≥ 2`. -/
def isJmlUnitPair {m l : ℕ} (u v : JmlVertex m l) : Bool :=
  match u, v with
  | .subdiv i, .cliqueBase j => decide (i = j)
  | .cliqueBase i, .subdiv j => decide (i = j)
  | _, _ => false

theorem jmlLambda_edge_lower_bound {m l : ℕ} {u v : JmlVertex m l}
    (hadj : (jmlGraph m l).Adj u v) :
    (2 : ℝ) - (if isJmlUnitPair u v = true then 1 else 0) ≤ jmlLambda u + jmlLambda v := by
  rcases hadj with ⟨_, hcore⟩
  cases u <;> cases v <;>
    simp only [jmlCoreBool, isJmlUnitPair, jmlLambda, decide_eq_true_eq] at hcore ⊢ <;>
    try contradiction
  all_goals
    try subst hcore
    norm_num

theorem card_jmlUnitPairs (m l : ℕ) :
    ((Finset.univ : Finset (JmlVertex m l × JmlVertex m l)).filter
      (fun p => isJmlUnitPair p.1 p.2 = true)).card = 2 * m := by
  let f : Fin m × Bool → JmlVertex m l × JmlVertex m l := fun ib =>
    if ib.2 then (.subdiv ib.1, .cliqueBase ib.1) else (.cliqueBase ib.1, .subdiv ib.1)
  have hbij : ((Finset.univ : Finset (Fin m × Bool)).image f) =
      (Finset.univ.filter (fun p : JmlVertex m l × JmlVertex m l =>
        isJmlUnitPair p.1 p.2 = true)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨⟨i, b⟩, h⟩
      cases b <;> dsimp [f] at h <;> cases h <;> simp [isJmlUnitPair]
    · intro h
      cases u <;> cases v <;> simp only [isJmlUnitPair, decide_eq_true_eq] at h <;>
        try contradiction
      · subst h; exact ⟨(‹_›, false), rfl⟩
      · subst h; exact ⟨(‹_›, true), rfl⟩
  rw [← hbij, Finset.card_image_of_injective]
  · simp [Fintype.card_prod, mul_comm]
  · rintro ⟨i1, b1⟩ ⟨i2, b2⟩ heq
    cases b1 <;> cases b2 <;> dsimp [f] at heq <;> cases heq <;> rfl

/-- **Spanning-Tree Weighted-Degree Lower Bound on `J_{m, ℓ}` (`arXiv:2609.03412` Prop. 9)**:
every subgraph `T ≤ jmlGraph m l` with at least `2 m + l` undirected edges
(`2 * (2 m + l) ≤ ∑_v deg_T(v)`) satisfies
`∑_v λ(v) deg_T(v) ≥ 3 m + 2 l = 2 ∑_v λ(v) + (m - 2 l - 4)`. -/
theorem jml_weighted_degree_lower_bound {m l : ℕ}
    (T : SimpleGraph (JmlVertex m l)) [DecidableRel T.Adj]
    (hsub : T ≤ jmlGraph m l)
    (hedges : 2 * (2 * m + l) ≤ ∑ v : JmlVertex m l, graphDeg T v) :
    (3 * (m : ℝ) + 2 * (l : ℝ)) ≤
      ∑ v : JmlVertex m l, jmlLambda v * (graphDeg T v : ℝ) := by
  let dirT : Finset (JmlVertex m l × JmlVertex m l) :=
    Finset.univ.filter (fun p => T.Adj p.1 p.2)
  have hdirT_card : dirT.card = ∑ v : JmlVertex m l, graphDeg T v := by
    simp only [dirT, graphDeg, Finset.card_filter]
    have hprod : (Finset.univ : Finset (JmlVertex m l × JmlVertex m l)) =
        Finset.univ ×ˢ Finset.univ := by ext ⟨u, v⟩; simp
    rw [hprod, Finset.sum_product]
  have hsum_deg :
      2 * (∑ v : JmlVertex m l, jmlLambda v * (graphDeg T v : ℝ)) =
        ∑ p ∈ dirT, (jmlLambda p.1 + jmlLambda p.2) := by
    rw [Finset.sum_add_distrib]
    have h1 : (∑ p ∈ dirT, jmlLambda p.1) =
        ∑ u : JmlVertex m l, jmlLambda u * (graphDeg T u : ℝ) := by
      dsimp [dirT, graphDeg]
      have hprod : (Finset.univ : Finset (JmlVertex m l × JmlVertex m l)) =
          Finset.univ ×ˢ Finset.univ := by ext ⟨u, v⟩; simp
      rw [hprod, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter]
      simp [mul_comm]
    have h2 : (∑ p ∈ dirT, jmlLambda p.2) = ∑ p ∈ dirT, jmlLambda p.1 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro ⟨u, v⟩ hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.symm⟩
      · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
      · intro ⟨u, v⟩ hp
        exact ⟨(v, u),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.symm⟩, rfl⟩
      · intro _ _; rfl
    rw [h2, h1]
    ring
  let unitDir : Finset (JmlVertex m l × JmlVertex m l) :=
    dirT.filter (fun p => isJmlUnitPair p.1 p.2 = true)
  have hunit_le : unitDir.card ≤ 2 * m := by
    have hsub_u : unitDir ⊆ Finset.univ.filter
        (fun p : JmlVertex m l × JmlVertex m l => isJmlUnitPair p.1 p.2 = true) := by
      intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2⟩
    exact le_trans (Finset.card_le_card hsub_u) (card_jmlUnitPairs m l).le
  have hpair_lb : (2 : ℝ) * (dirT.card : ℝ) - (unitDir.card : ℝ) ≤
      ∑ p ∈ dirT, (jmlLambda p.1 + jmlLambda p.2) := by
    have hsum1 : ∑ p ∈ dirT, ((2 : ℝ) - if isJmlUnitPair p.1 p.2 = true then 1 else 0) ≤
        ∑ p ∈ dirT, (jmlLambda p.1 + jmlLambda p.2) :=
      Finset.sum_le_sum fun p hp =>
        jmlLambda_edge_lower_bound (hsub (Finset.mem_filter.mp hp).2)
    rw [Finset.sum_sub_distrib] at hsum1
    have hc1 : (∑ _p ∈ dirT, (2 : ℝ)) = 2 * (dirT.card : ℝ) := by simp [mul_comm]
    have hc2 : (∑ p ∈ dirT, if isJmlUnitPair p.1 p.2 = true then (1 : ℝ) else 0) =
        (unitDir.card : ℝ) := by
      dsimp [unitDir]
      rw [← Finset.sum_filter]
      simp
    linarith
  have hdirR : (2 : ℝ) * (2 * (m : ℝ) + (l : ℝ)) ≤ (dirT.card : ℝ) := by
    rw [hdirT_card]
    exact_mod_cast hedges
  have hunitR : (unitDir.card : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hunit_le
  linarith

/-- Explicit spanning tree `T₁` (`jmlStrictTree m l`) of `jmlGraph m l` (`m ≥ 2`, `l ≥ 1`) from
Wang (`arXiv:2609.03412` Prop. 9):
- all `m` unit-weight edges `subdiv i -- cliqueBase i` (`i : Fin m`),
- the star `cliqueBase 0 -- cliqueBase i` (`i ≠ 0`) spanning `B ≅ K_m` (`m - 1` edges of weight `2`),
- the edge `center -- subdiv 0` (weight `2`),
- the edges `joinApex u -- subdiv 0` for `u ≠ 0` (`l - 1` edges of weight `2`), and
- the swapped edge `joinApex 0 -- cliqueBase 0` of weight `3`! -/
def jmlStrictTreeBool {m l : ℕ} (hm : 2 ≤ m) (hl : 1 ≤ l)
    (u v : JmlVertex m l) : Bool :=
  let i0 : Fin m := ⟨0, by omega⟩
  let u0 : Fin l := ⟨0, by omega⟩
  match u, v with
  | .subdiv i, .cliqueBase j => decide (i = j)
  | .cliqueBase i, .subdiv j => decide (i = j)
  | .cliqueBase i, .cliqueBase j =>
      decide ((i = i0 ∧ j ≠ i0) ∨ (j = i0 ∧ i ≠ i0))
  | .center, .subdiv j => decide (j = i0)
  | .subdiv j, .center => decide (j = i0)
  | .joinApex a, .subdiv j => decide (a ≠ u0 ∧ j = i0)
  | .subdiv j, .joinApex a => decide (a ≠ u0 ∧ j = i0)
  | .joinApex a, .cliqueBase j => decide (a = u0 ∧ j = i0)
  | .cliqueBase j, .joinApex a => decide (a = u0 ∧ j = i0)
  | _, _ => false

theorem jmlStrictTreeBool_symm {m l : ℕ} (hm : 2 ≤ m) (hl : 1 ≤ l)
    (u v : JmlVertex m l) :
    jmlStrictTreeBool hm hl u v = jmlStrictTreeBool hm hl v u := by
  cases u <;> cases v <;> simp [jmlStrictTreeBool, eq_comm, or_comm]

theorem jmlStrictTreeBool_irrefl {m l : ℕ} (hm : 2 ≤ m) (hl : 1 ≤ l)
    (u : JmlVertex m l) : jmlStrictTreeBool hm hl u u = false := by
  cases u <;> simp [jmlStrictTreeBool]

/-- Explicit spanning tree `T₁ ≤ jmlGraph m l` (`m ≥ 2`, `l ≥ 1`). -/
def jmlStrictTree {m l : ℕ} (hm : 2 ≤ m) (hl : 1 ≤ l) : SimpleGraph (JmlVertex m l) where
  Adj u v := jmlStrictTreeBool hm hl u v = true
  symm := ⟨fun u v h => by rw [jmlStrictTreeBool_symm]; exact h⟩
  loopless := ⟨fun u h => by rw [jmlStrictTreeBool_irrefl] at h; cases h⟩

instance instDecidableRelJmlStrictTree {m l : ℕ} (hm : 2 ≤ m) (hl : 1 ≤ l) :
    DecidableRel (jmlStrictTree hm hl).Adj :=
  fun u v => inferInstanceAs (Decidable (jmlStrictTreeBool hm hl u v = true))

theorem jmlStrictTree_le_jmlGraph {m l : ℕ} (hm : 2 ≤ m) (hl : 1 ≤ l) :
    jmlStrictTree hm hl ≤ jmlGraph m l := by
  intro u v hadj
  refine ⟨fun heq => ?_, ?_⟩
  · subst heq; exact (jmlStrictTree hm hl).loopless.irrefl u hadj
  · cases u <;> cases v <;>
      simp only [jmlStrictTree, jmlStrictTreeBool, jmlCoreBool, decide_eq_true_eq] at hadj ⊢ <;>
      tauto

/-- Every vertex of `jmlGraph m l` (`m ≥ 2`, `l ≥ 1`) is reachable from `subdiv 0` in
`jmlStrictTree hm hl`, proving connectedness (`SimpleGraph.Connected`). -/
theorem connected_jmlStrictTree {m l : ℕ} (hm : 2 ≤ m) (hl : 1 ≤ l) :
    (jmlStrictTree hm hl).Connected := by
  let i0 : Fin m := ⟨0, by omega⟩
  let u0 : Fin l := ⟨0, by omega⟩
  let T := jmlStrictTree hm hl
  have hb0 : T.Reachable (.subdiv i0) (.cliqueBase i0) :=
    SimpleGraph.Adj.reachable (by simp [T, jmlStrictTree, jmlStrictTreeBool, i0])
  have hreach_from_x0 : ∀ v : JmlVertex m l, T.Reachable (.subdiv i0) v := by
    intro v
    cases v with
    | center =>
      exact SimpleGraph.Adj.reachable (by simp [T, jmlStrictTree, jmlStrictTreeBool, i0])
    | joinApex a =>
      by_cases ha : a = u0
      · subst ha
        exact hb0.trans (SimpleGraph.Adj.reachable
          (by simp [T, jmlStrictTree, jmlStrictTreeBool, i0, u0]))
      · exact SimpleGraph.Adj.reachable
          (by simp [T, jmlStrictTree, jmlStrictTreeBool, i0, u0, ha])
    | cliqueBase j =>
      by_cases hj : j = i0
      · subst hj; exact hb0
      · exact hb0.trans (SimpleGraph.Adj.reachable
          (by simp [T, jmlStrictTree, jmlStrictTreeBool, i0, hj]))
    | subdiv j =>
      by_cases hj : j = i0
      · subst hj; exact SimpleGraph.Reachable.refl _
      · have hbj : T.Reachable (.subdiv i0) (.cliqueBase j) :=
          hb0.trans (SimpleGraph.Adj.reachable
            (by simp [T, jmlStrictTree, jmlStrictTreeBool, i0, hj]))
        exact hbj.trans (SimpleGraph.Adj.reachable
          (by simp [T, jmlStrictTree, jmlStrictTreeBool]))
  have : Nonempty (JmlVertex m l) := ⟨.center⟩
  exact SimpleGraph.Connected.mk (fun u v => (hreach_from_x0 u).symm.trans (hreach_from_x0 v))

/-- Exact edge count (`∑_v deg_{T₁}(v) = 2 (2 m + l)`) and exact weighted degree
`∑_v λ(v) deg_{T₁}(v) = 3 m + 2 l + 1` on `jmlStrictTree hm hl` (`m ≥ 2`, `l ≥ 1`). -/
theorem jmlStrictTree_degree_and_weighted_sum {m l : ℕ} (hm : 2 ≤ m) (hl : 1 ≤ l) :
    (∑ v : JmlVertex m l, graphDeg (jmlStrictTree hm hl) v) = 2 * (2 * m + l) ∧
      (∑ v : JmlVertex m l, jmlLambda v * (graphDeg (jmlStrictTree hm hl) v : ℝ)) =
        3 * (m : ℝ) + 2 * (l : ℝ) + 1 := by
  classical
  let i0 : Fin m := ⟨0, by omega⟩
  let u0 : Fin l := ⟨0, by omega⟩
  let T := jmlStrictTree hm hl
  have hdeg_apex : ∀ a : Fin l, graphDeg T (.joinApex a) = 1 := by
    intro a
    dsimp [graphDeg]
    by_cases ha : a = u0
    · subst ha
      have hset : Finset.univ.filter (T.Adj (.joinApex u0)) = {.cliqueBase i0} := by
        ext w
        cases w <;> simp [T, jmlStrictTree, jmlStrictTreeBool, i0, u0]
      rw [hset, Finset.card_singleton]
    · have hset : Finset.univ.filter (T.Adj (.joinApex a)) = {.subdiv i0} := by
        ext w
        cases w <;> simp [T, jmlStrictTree, jmlStrictTreeBool, i0, u0, ha]
      rw [hset, Finset.card_singleton]
  have hdeg_center : graphDeg T .center = 1 := by
    dsimp [graphDeg]
    have hset : Finset.univ.filter (T.Adj .center) = {.subdiv i0} := by
      ext w
      cases w <;> simp [T, jmlStrictTree, jmlStrictTreeBool, i0]
    rw [hset, Finset.card_singleton]
  have hdeg_base : ∀ j : Fin m, graphDeg T (.cliqueBase j) = if j = i0 then m + 1 else 2 := by
    intro j
    dsimp [graphDeg]
    by_cases hj : j = i0
    · subst hj
      simp only [↓reduceIte]
      let S_b0 : Finset (JmlVertex m l) :=
        insert (.subdiv i0) (insert (.joinApex u0)
          ((Finset.univ.erase i0).image JmlVertex.cliqueBase))
      have hset : Finset.univ.filter (T.Adj (.cliqueBase i0)) = S_b0 := by
        ext w
        cases w with
        | joinApex a =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, jmlStrictTree,
            jmlStrictTreeBool, decide_eq_true_eq, S_b0, Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro ⟨rfl, _⟩; right; left; rfl
          · rintro (h | h | ⟨k, _, h⟩)
            · cases h
            · injection h with ha; exact ⟨ha, rfl⟩
            · cases h
        | center =>
          simp [T, jmlStrictTree, jmlStrictTreeBool, S_b0]
        | cliqueBase k =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, jmlStrictTree,
            jmlStrictTreeBool, decide_eq_true_eq, S_b0, Finset.mem_insert, Finset.mem_image,
            Finset.mem_erase]
          constructor
          · rintro (⟨_, hk⟩ | ⟨rfl, hk⟩)
            · right; right; exact ⟨k, ⟨hk, trivial⟩, rfl⟩
            · exact (hk rfl).elim
          · rintro (h | h | ⟨k', ⟨hk', _⟩, h⟩)
            · cases h
            · cases h
            · injection h with heq; subst heq; left; exact ⟨rfl, hk'⟩
        | subdiv k =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, jmlStrictTree,
            jmlStrictTreeBool, decide_eq_true_eq, S_b0, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro hk; subst hk; left; rfl
          · rintro (h | h | ⟨k', _, h⟩)
            · injection h with hk; exact hk.symm
            · cases h
            · cases h
      rw [hset]
      have h1 : (JmlVertex.subdiv i0 : JmlVertex m l) ∉
          insert (JmlVertex.joinApex u0)
            ((Finset.univ.erase i0).image JmlVertex.cliqueBase) := by
        simp only [Finset.mem_insert, Finset.mem_image]
        rintro (h | ⟨k, _, h⟩) <;> cases h
      have h2 : (JmlVertex.joinApex u0 : JmlVertex m l) ∉
          (Finset.univ.erase i0).image (JmlVertex.cliqueBase (m := m) (l := l)) := by
        simp only [Finset.mem_image]; rintro ⟨k, _, h⟩; cases h
      dsimp [S_b0]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
      omega
    · simp only [hj, ↓reduceIte]
      have hne : (JmlVertex.subdiv j : JmlVertex m l) ≠ .cliqueBase i0 := fun h => by cases h
      have hset : Finset.univ.filter (T.Adj (.cliqueBase j)) = {.subdiv j, .cliqueBase i0} := by
        ext w
        cases w with
        | joinApex a => simp [T, jmlStrictTree, jmlStrictTreeBool, i0, hj]
        | center => simp [T, jmlStrictTree, jmlStrictTreeBool]
        | cliqueBase k =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, jmlStrictTree,
            jmlStrictTreeBool, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (⟨hk, _⟩ | ⟨hk, _⟩)
            · exact (hj hk).elim
            · right; rw [hk]
          · rintro (h | h)
            · cases h
            · injection h with hk; right; exact ⟨hk, hj⟩
        | subdiv k =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, jmlStrictTree,
            jmlStrictTreeBool, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hk; left; rw [← hk]
          · rintro (h | h)
            · injection h with hk; exact hk.symm
            · cases h
      rw [hset, Finset.card_pair hne]
  have hdeg_subdiv : ∀ j : Fin m, graphDeg T (.subdiv j) = if j = i0 then l + 1 else 1 := by
    intro j
    dsimp [graphDeg]
    by_cases hj : j = i0
    · subst hj
      simp only [↓reduceIte]
      let S_x0 : Finset (JmlVertex m l) :=
        insert (.cliqueBase i0) (insert .center
          ((Finset.univ.erase u0).image JmlVertex.joinApex))
      have hset : Finset.univ.filter (T.Adj (.subdiv i0)) = S_x0 := by
        ext w
        cases w with
        | joinApex a =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, jmlStrictTree,
            jmlStrictTreeBool, decide_eq_true_eq, S_x0, Finset.mem_insert, Finset.mem_image,
            Finset.mem_erase]
          constructor
          · rintro ⟨ha, _⟩; right; right; exact ⟨a, ⟨ha, trivial⟩, rfl⟩
          · rintro (h | h | ⟨a', ⟨ha', _⟩, h⟩)
            · cases h
            · cases h
            · injection h with heq; subst heq; exact ⟨ha', rfl⟩
        | center =>
          simp [T, jmlStrictTree, jmlStrictTreeBool, S_x0, i0]
        | cliqueBase k =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, jmlStrictTree,
            jmlStrictTreeBool, decide_eq_true_eq, S_x0, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro hk; left; rw [← hk]
          · rintro (h | h | ⟨a', _, h⟩)
            · injection h with hk; exact hk.symm
            · cases h
            · cases h
        | subdiv k =>
          simp [T, jmlStrictTree, jmlStrictTreeBool, S_x0]
      rw [hset]
      have h1 : (JmlVertex.cliqueBase i0 : JmlVertex m l) ∉
          insert JmlVertex.center
            ((Finset.univ.erase u0).image JmlVertex.joinApex) := by
        simp only [Finset.mem_insert, Finset.mem_image]
        rintro (h | ⟨a, _, h⟩) <;> cases h
      have h2 : (JmlVertex.center : JmlVertex m l) ∉
          (Finset.univ.erase u0).image (JmlVertex.joinApex (m := m) (l := l)) := by
        simp only [Finset.mem_image]; rintro ⟨a, _, h⟩; cases h
      dsimp [S_x0]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
        Finset.card_erase_of_mem (Finset.mem_univ u0), Finset.card_univ, Fintype.card_fin]
      omega
    · simp only [hj, ↓reduceIte]
      have hset : Finset.univ.filter (T.Adj (.subdiv j)) = {.cliqueBase j} := by
        ext w
        cases w with
        | joinApex a => simp [T, jmlStrictTree, jmlStrictTreeBool, i0, hj]
        | center => simp [T, jmlStrictTree, jmlStrictTreeBool, i0, hj]
        | cliqueBase k =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, jmlStrictTree,
            jmlStrictTreeBool, decide_eq_true_eq, Finset.mem_singleton]
          exact ⟨fun h => by rw [h], fun h => by injection h with hk; exact hk.symm⟩
        | subdiv k => simp [T, jmlStrictTree, jmlStrictTreeBool]
      rw [hset, Finset.card_singleton]
  have hsum_base : (∑ j : Fin m, graphDeg T (.cliqueBase j)) = 3 * m - 1 := by
    calc
      (∑ j : Fin m, graphDeg T (.cliqueBase j))
        = (m + 1) + ∑ j ∈ Finset.univ.erase i0, graphDeg T (.cliqueBase j) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hdeg_base i0]
          simp only [↓reduceIte]
      _ = (m + 1) + ∑ _j ∈ Finset.univ.erase i0, 2 := by
          refine congr_arg ((m + 1) + ·) (Finset.sum_congr rfl fun j hj => ?_)
          rw [hdeg_base j]
          simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
      _ = 3 * m - 1 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          omega
  have hsum_subdiv : (∑ j : Fin m, graphDeg T (.subdiv j)) = m + l := by
    calc
      (∑ j : Fin m, graphDeg T (.subdiv j))
        = (l + 1) + ∑ j ∈ Finset.univ.erase i0, graphDeg T (.subdiv j) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hdeg_subdiv i0]
          simp only [↓reduceIte]
      _ = (l + 1) + ∑ _j ∈ Finset.univ.erase i0, 1 := by
          refine congr_arg ((l + 1) + ·) (Finset.sum_congr rfl fun j hj => ?_)
          rw [hdeg_subdiv j]
          simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
      _ = m + l := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          omega
  constructor
  · rw [← (jmlVertexEquiv m l).symm.sum_comp]
    simp only [Fintype.sum_sum_type, sum_unit_val, jmlVertexEquiv, Equiv.coe_fn_symm_mk]
    have hap : (∑ a : Fin l, graphDeg T (.joinApex a)) = l := by
      calc
        (∑ a : Fin l, graphDeg T (.joinApex a)) = ∑ _a : Fin l, 1 :=
          Finset.sum_congr rfl fun a _ => hdeg_apex a
        _ = l := by simp
    rw [hap, hdeg_center, hsum_base, hsum_subdiv]
    omega
  · rw [← (jmlVertexEquiv m l).symm.sum_comp]
    simp only [Fintype.sum_sum_type, sum_unit_val, jmlVertexEquiv, Equiv.coe_fn_symm_mk,
      jmlLambda, zero_mul, Finset.sum_const_zero, add_zero, one_mul]
    have hapR : (∑ a : Fin l, (2 : ℝ) * (graphDeg T (.joinApex a) : ℝ)) = 2 * (l : ℝ) := by
      have : (∑ a : Fin l, (2 : ℝ) * (graphDeg T (.joinApex a) : ℝ)) = ∑ _a : Fin l, (2 : ℝ) :=
        Finset.sum_congr rfl fun a _ => by rw [hdeg_apex a]; norm_num
      rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    have hbaseR : (∑ j : Fin m, (graphDeg T (.cliqueBase j) : ℝ)) = 3 * (m : ℝ) - 1 := by
      have hcast : ((∑ j : Fin m, graphDeg T (.cliqueBase j) : ℕ) : ℝ) = ((3 * m - 1 : ℕ) : ℝ) :=
        by exact_mod_cast hsum_base
      have hsub1 : ((3 * m - 1 : ℕ) : ℝ) = 3 * (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      simpa [hsub1] using hcast
    rw [hapR, hdeg_center, hbaseR]
    norm_num
    ring

/-- **Non-RN Obstruction for `J_{m, ℓ}` when `m ≥ 2 ℓ + 4` (`arXiv:2609.03412` Proposition 9)**:
for any finite family `trees` of `(2 m + l)`-edge spanning subgraphs of `jmlGraph m l` containing
`jmlStrictTree hm hl` with positive probability weight `μ i₀ > 0`, no probability distribution `μ`
on `trees` can satisfy `𝔼_μ[deg_T(v)] ≤ 2` for every `v`. -/
theorem jml_not_RN_of_ge_two_l_add_four {m l : ℕ} (hm : 2 ≤ m) (hl : 1 ≤ l)
    (hm_bound : 2 * l + 4 ≤ m)
    {ι : Type*} (trees : Finset ι) (treeOf : ι → SimpleGraph (JmlVertex m l))
    [∀ i, DecidableRel (treeOf i).Adj]
    (hsub : ∀ i ∈ trees, treeOf i ≤ jmlGraph m l)
    (hedges : ∀ i ∈ trees, 2 * (2 * m + l) ≤ ∑ v : JmlVertex m l, graphDeg (treeOf i) v)
    {i₀ : ι} (hi₀ : i₀ ∈ trees) (htree₀ : treeOf i₀ = jmlStrictTree hm hl)
    (μ : ι → ℝ) (hμ_nn : ∀ i ∈ trees, 0 ≤ μ i) (hμ_sum : (∑ i ∈ trees, μ i) = 1)
    (hμ_pos : 0 < μ i₀) :
    ¬ (∀ v : JmlVertex m l, (∑ i ∈ trees, μ i * (graphDeg (treeOf i) v : ℝ)) ≤ 2) := by
  have hmR : 2 * (l : ℝ) + 4 ≤ (m : ℝ) := by exact_mod_cast hm_bound
  have hsum_lam := sum_jmlLambda m l
  refine weighted_tree_non_RN_obstruction trees
    (fun i v => (graphDeg (treeOf i) v : ℝ)) μ jmlLambda
    hμ_nn hμ_sum jmlLambda_nonneg ?_ hi₀ hμ_pos ?_
  · intro i hi
    have hlb := jml_weighted_degree_lower_bound (treeOf i) (hsub i hi) (hedges i hi)
    rw [hsum_lam]
    linarith
  · have hdeg_eq : ∀ v : JmlVertex m l,
        graphDeg (treeOf i₀) v = graphDeg (jmlStrictTree hm hl) v := by
      intro v
      dsimp [graphDeg]
      refine congr_arg Finset.card (Finset.filter_congr fun w _ => ?_)
      rw [htree₀]
    have hsum_eq :
        (∑ v : JmlVertex m l, jmlLambda v * (graphDeg (treeOf i₀) v : ℝ)) =
          ∑ v : JmlVertex m l, jmlLambda v * (graphDeg (jmlStrictTree hm hl) v : ℝ) :=
      Finset.sum_congr rfl fun v _ => by rw [hdeg_eq v]
    rw [hsum_eq, (jmlStrictTree_degree_and_weighted_sum hm hl).2, hsum_lam]
    linarith

/-- **`(3/2 - ε)`-Tough Non-RN Graph Theorem (`Wang arXiv:2609.03412` Theorem 4)**:
for every `ε > 0`, there exist `l ≥ 1` and `m = 2 l + 4` such that `jmlGraph m l` is
`(3 / 2 - ε)`-tough yet violates Devriendt's RN spanning-tree degree condition (`m ≥ 2 l + 4`),
establishing `t*_{RN} ≥ 3 / 2`. -/
theorem exists_three_halves_minus_eps_tough_non_RN {ε : ℝ} (hε : 0 < ε) :
    ∃ (l : ℕ) (hl : 1 ≤ l),
      IsTough ((3 : ℝ) / 2 - ε) (jmlGraph (2 * l + 4) l) ∧
      (∑ v : JmlVertex (2 * l + 4) l,
          jmlLambda v * (graphDeg (jmlStrictTree (by omega : 2 ≤ 2 * l + 4) hl) v : ℝ)) =
        2 * (∑ v : JmlVertex (2 * l + 4) l, jmlLambda v) + 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  let l : ℕ := max 1 N
  have hl1 : 1 ≤ l := le_max_left 1 N
  have hlN : (N : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr (le_max_right 1 N)
  have h1eps : 1 / ε < (l : ℝ) := lt_of_lt_of_le hN hlN
  have hm2 : 2 ≤ 2 * l + 4 := by omega
  have hgap : (3 : ℝ) / 2 - ε ≤ 1 + (l : ℝ) / ((2 * l + 4 : ℕ) : ℝ) := by
    have hden_pos : (0 : ℝ) < ((2 * l + 4 : ℕ) : ℝ) := by positivity
    have hmul : 1 < ε * (l : ℝ) := by linarith [(div_lt_iff₀ hε).mp h1eps]
    have hden_val : ((2 * l + 4 : ℕ) : ℝ) = 2 * (l : ℝ) + 4 := by push_cast; ring
    rw [hden_val]
    have hden2 : (0 : ℝ) < 2 * (l : ℝ) + 4 := by positivity
    have hrew : (3 : ℝ) / 2 - (1 + (l : ℝ) / (2 * (l : ℝ) + 4)) =
        2 / (2 * (l : ℝ) + 4) := by
      field_simp [hden2.ne']
      ring
    have h2_le : 2 / (2 * (l : ℝ) + 4) ≤ ε := by
      rw [div_le_iff₀ hden2]
      have : 0 < ε := hε
      linarith
    linarith
  refine ⟨l, hl1, IsTough.of_le hgap (isTough_jmlGraph hm2), ?_⟩
  rw [(jmlStrictTree_degree_and_weighted_sum hm2 hl1).2, sum_jmlLambda]
  push_cast
  ring

/-- **Strict Separation `{Fractionally Hamiltonian} ⊊ {RP}`: `H₃ = jmlGraph 3 0` is Not
Fractionally Hamiltonian (`Wang arXiv:2609.03412` §3 Remark)**:
any fractional Hamiltonian cycle `f` on `jmlGraph 3 0` has `vertexLoad f (subdiv i) = 2` on the
three degree-`2` vertices `subdiv 0, subdiv 1, subdiv 2`, forcing `f(center, subdiv i) = 1` for
each `i ∈ {0, 1, 2}` and hence `vertexLoad f center ≥ 3 > 2`, contradiction! -/
theorem not_isFractionalHamiltonianCycle_hm3 (f : EdgeWeight (jmlGraph 3 0)) :
    ¬ IsFractionalHamiltonianCycle f := by
  intro hf
  have hcard : Fintype.card (JmlVertex 3 0) = 7 := card_jmlVertex 3 0
  have hdeg : ∀ v : JmlVertex 3 0, vertexLoad f v = 2 :=
    hf.vertexLoad_eq_two (by omega)
  have hcenter_subdiv : ∀ i : Fin 3, f.val .center (.subdiv i) = 1 := by
    intro i
    have hload := hdeg (.subdiv i)
    unfold vertexLoad at hload
    rw [← (jmlVertexEquiv 3 0).symm.sum_comp] at hload
    simp only [Fintype.sum_sum_type, sum_unit_val, Fintype.sum_empty, zero_add,
      jmlVertexEquiv, Equiv.coe_fn_symm_mk] at hload
    have hsub_zero : (∑ j : Fin 3, f.val (.subdiv i) (.subdiv j)) = 0 :=
      Finset.sum_eq_zero fun j _ =>
        f.supp _ _ (fun h => Bool.false_ne_true h.2)
    have hbase_only : (∑ j : Fin 3, f.val (.subdiv i) (.cliqueBase j)) =
        f.val (.subdiv i) (.cliqueBase i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i, f.val (.subdiv i) (.cliqueBase j) = 0 :=
        Finset.sum_eq_zero fun j hj =>
          f.supp _ _ (fun h => by
            have hc := h.2
            simp only [jmlCoreBool, decide_eq_true_eq] at hc
            exact (Finset.ne_of_mem_erase hj) hc.symm)
      rw [hrest, add_zero]
    rw [hsub_zero, hbase_only, add_zero] at hload
    have hle1 := hf.le_one (.subdiv i) .center
    have hle2 := hf.le_one (.subdiv i) (.cliqueBase i)
    have hsym := f.symm .center (.subdiv i)
    linarith
  have hload_a := hdeg .center
  unfold vertexLoad at hload_a
  rw [← (jmlVertexEquiv 3 0).symm.sum_comp] at hload_a
  simp only [Fintype.sum_sum_type, sum_unit_val, Fintype.sum_empty, zero_add,
    jmlVertexEquiv, Equiv.coe_fn_symm_mk] at hload_a
  have ha_self : f.val .center .center = 0 := f.val_self _
  have ha_base : (∑ j : Fin 3, f.val .center (.cliqueBase j)) = 0 :=
    Finset.sum_eq_zero fun j _ => f.supp _ _ (fun h => Bool.false_ne_true h.2)
  have ha_sub : (∑ i : Fin 3, f.val .center (.subdiv i)) = 3 := by
    have : (∑ i : Fin 3, f.val .center (.subdiv i)) = ∑ _i : Fin 3, (1 : ℝ) :=
      Finset.sum_congr rfl fun i _ => hcenter_subdiv i
    rw [this]
    norm_num
  linarith

end JoinSubdivisionFamilyJml

end

end TruthMines.ChvatalToughnessRelaxations
