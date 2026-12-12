import TruthMines.ChvatalToughnessRelaxations.ToughnessAndTwoFactorBarrier

/-!
# Fractional Hamiltonicity LP Characterization, Cut Uncrossing, and Chordal Toughness Transfer

Zhiyu Wang (*Toughness Bounds for Fractional Hamiltonicity and Resistance Positivity*,
`arXiv:2609.03412`, Sep 2026) proved that the threshold for fractional Hamiltonicity under
toughness is governed by chordal graphs: any connected non-fractionally-Hamiltonian graph on
`n ≥ 3` vertices admits a laminar subtour-LP dual cut metric whose unit-ball spanning supergraph
is chordal, non-Hamiltonian, and at least as tough as the original graph.

This module machine-checks the complete structural pipeline:
1. **Scheinerman–Ullman Subtour-LP Characterization**: On `|V| ≥ 3` vertices, a symmetric
   nonnegative edge-weight vector `w` supported on `G` is a fractional Hamiltonian cycle
   (`0 ≤ w_e ≤ 1`, `totalEdgeWeight w = |V|`, `cutLoad w S ≥ 2` on all nontrivial shores `S`)
   if and only if `w` is subtour-LP feasible (`cutLoad w S ≥ 2`) with `totalEdgeWeight w ≤ |V|`.
   Both uniform vertex load `vertexLoad w u = 2` and unit edge capacity `w_e ≤ 1` follow
   automatically from singleton and pair shore inequalities without imposing `w_e ≤ 1` a priori.
2. **Edmonds–Giles Cut Uncrossing and Strict Potential Drop**: Pairwise shore indicators satisfy
   `shoreSep A + shoreSep B = shoreSep (A ∩ B) + shoreSep (A ∪ B) + 2 · crossDiff A B`, proving
   submodularity of `cutLoad w` while `shorePotential S = |S| · |V \ S|` drops strictly by
   `-2 |A \ B| |B \ A| < 0` on every crossing pair `(A, B)`.
3. **Buneman Four-Point Tree-Metric Theorem & Telescoping Chordality of Unit-Ball Supergraphs**:
   Every laminar dual cut certificate `D` induces a pseudometric `cutMetric D` satisfying
   Buneman's four-point tree-metric inequality
   `d(x, z) + d(u, w) ≤ max (d(x, u) + d(z, w)) (d(x, w) + d(z, u))`.
   By a telescoping four-point sum along chords `(v₀, v_m)` and `(v₁, v_{m+1})`, the unit-ball
   spanning supergraph `unitBallSupergraph D` (`u ≠ v ∧ cutMetric D u v ≤ 1`) contains *no
   induced cycle of any length `k ≥ 4`* (`IsChordalGraph`), preserves `t`-toughness (`G ≤ H`),
   and cannot admit any Hamiltonian cycle whenever `2 ∑_{S ∈ D.support} D.weight S > |V|`.
-/

namespace TruthMines.ChvatalToughnessRelaxations

noncomputable section

section SubtourLPAndFractionalHamiltonicity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetric nonnegative edge weights supported on the edges of `G : SimpleGraph V`. -/
structure EdgeWeight (G : SimpleGraph V) where
  val : V → V → ℝ
  symm : ∀ u v : V, val u v = val v u
  nonneg : ∀ u v : V, 0 ≤ val u v
  supp : ∀ u v : V, ¬ G.Adj u v → val u v = 0

omit [Fintype V] [DecidableEq V] in
/-- Diagonal entries of any `EdgeWeight G` vanish by irreflexivity of `G`. -/
@[simp] theorem EdgeWeight.val_self {G : SimpleGraph V} (w : EdgeWeight G) (u : V) :
    w.val u u = 0 :=
  w.supp u u (G.loopless.irrefl u)

/-- Total undirected edge weight `(1 / 2) ∑_{u, v} w(u, v)`. -/
def totalEdgeWeight {G : SimpleGraph V} (w : EdgeWeight G) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, w.val u v

/-- Incident weight load `∑_v w(u, v)` at a vertex `u : V`. -/
def vertexLoad {G : SimpleGraph V} (w : EdgeWeight G) (u : V) : ℝ :=
  ∑ v : V, w.val u v

/-- Boundary cut load `w(∂(S)) = ∑_{u ∈ S} ∑_{v ∈ V \ S} w(u, v)` across shore `S`. -/
def cutLoad {G : SimpleGraph V} (w : EdgeWeight G) (S : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, w.val u v

/-- Twice the internal edge weight `∑_{u ∈ S} ∑_{v ∈ S} w(u, v)` induced on `S`. -/
def internalDoubleWeight {G : SimpleGraph V} (w : EdgeWeight G) (S : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ S, w.val u v

omit [DecidableEq V] in
/-- Handshaking identity for edge weights: `∑_u vertexLoad w u = 2 · totalEdgeWeight w`. -/
theorem sum_vertexLoad {G : SimpleGraph V} (w : EdgeWeight G) :
    (∑ u : V, vertexLoad w u) = 2 * totalEdgeWeight w := by
  unfold vertexLoad totalEdgeWeight
  ring

/-- Partition of vertex loads over `S` into internal double weight plus boundary cut load. -/
theorem sum_vertexLoad_eq_internal_add_cutLoad {G : SimpleGraph V} (w : EdgeWeight G)
    (S : Finset V) :
    (∑ u ∈ S, vertexLoad w u) = internalDoubleWeight w S + cutLoad w S := by
  unfold vertexLoad internalDoubleWeight cutLoad
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hdisj : Disjoint S (Finset.univ \ S) := disjoint_sdiff_self_right
  have hunion : S ∪ (Finset.univ \ S) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ S)
  rw [← Finset.sum_union hdisj, hunion]

/-- Boundary cut load of a singleton shore `{u}` equals `vertexLoad w u`. -/
@[simp] theorem cutLoad_singleton {G : SimpleGraph V} (w : EdgeWeight G) (u : V) :
    cutLoad w {u} = vertexLoad w u := by
  have h := sum_vertexLoad_eq_internal_add_cutLoad w {u}
  simp only [Finset.sum_singleton, internalDoubleWeight, w.val_self, zero_add] at h
  exact h.symm

/-- Boundary cut load of a pair shore `{u, v}` (`u ≠ v`) equals
`vertexLoad w u + vertexLoad w v - 2 · w(u, v)`. -/
theorem cutLoad_pair {G : SimpleGraph V} (w : EdgeWeight G) {u v : V} (hne : u ≠ v) :
    cutLoad w {u, v} = vertexLoad w u + vertexLoad w v - 2 * w.val u v := by
  have h := sum_vertexLoad_eq_internal_add_cutLoad w {u, v}
  rw [Finset.sum_pair hne] at h
  have hint : internalDoubleWeight w {u, v} = 2 * w.val u v := by
    unfold internalDoubleWeight
    rw [Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
    rw [w.val_self u, w.val_self v, w.symm v u]
    ring
  linarith

/-- A shore `S ⊆ V` is nontrivial if `S ≠ ∅` and `S ≠ V`. -/
def IsNontrivialShore (S : Finset V) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ

/-- Subtour-LP feasibility (`x ≥ 0`, `x(∂(S)) ≥ 2` for all nontrivial shores `S`), without imposing
upper capacity bounds `x_e ≤ 1`. -/
def IsSubtourLPFeasible {G : SimpleGraph V} (w : EdgeWeight G) : Prop :=
  ∀ S : Finset V, IsNontrivialShore S → 2 ≤ cutLoad w S

/-- Fractional Hamiltonian cycle (`0 ≤ f_e ≤ 1`, `totalEdgeWeight f = |V|`, and `f(∂(S)) ≥ 2` for
all nontrivial shores `S`). -/
structure IsFractionalHamiltonianCycle {G : SimpleGraph V} (w : EdgeWeight G) : Prop where
  le_one : ∀ u v : V, w.val u v ≤ 1
  total_eq_card : totalEdgeWeight w = (Fintype.card V : ℝ)
  subtour_feasible : IsSubtourLPFeasible w

omit [DecidableEq V] in
/-- Singleton shores are nontrivial whenever `2 ≤ Fintype.card V`. -/
theorem isNontrivialShore_singleton (hcard : 2 ≤ Fintype.card V) (u : V) :
    IsNontrivialShore ({u} : Finset V) := by
  refine ⟨Finset.singleton_nonempty u, fun heq => ?_⟩
  have hc := congr_arg Finset.card heq
  simp only [Finset.card_singleton, Finset.card_univ] at hc
  omega

/-- Pair shores `{u, v}` (`u ≠ v`) are nontrivial whenever `3 ≤ Fintype.card V`. -/
theorem isNontrivialShore_pair (hcard : 3 ≤ Fintype.card V) {u v : V} (hne : u ≠ v) :
    IsNontrivialShore ({u, v} : Finset V) := by
  refine ⟨⟨u, by simp⟩, fun heq => ?_⟩
  have hc := congr_arg Finset.card heq
  rw [Finset.card_pair hne, Finset.card_univ] at hc
  omega

/-- **Lower Bound on the Subtour LP (`opt(P) ≥ |V|`, Wang `arXiv:2609.03412` Lemma 2)**:
on `|V| ≥ 2` vertices, every subtour-LP feasible weight vector `w` satisfies `vertexLoad w u ≥ 2`
at every vertex and `|V| ≤ totalEdgeWeight w`. -/
theorem card_le_totalEdgeWeight_of_subtourFeasible {G : SimpleGraph V} {w : EdgeWeight G}
    (hcard : 2 ≤ Fintype.card V) (hw : IsSubtourLPFeasible w) :
    (Fintype.card V : ℝ) ≤ totalEdgeWeight w := by
  have hv : ∀ u : V, 2 ≤ vertexLoad w u := fun u => by
    have h := hw {u} (isNontrivialShore_singleton hcard u)
    simpa [cutLoad_singleton] using h
  have hsum : ∑ _u : V, (2 : ℝ) ≤ ∑ u : V, vertexLoad w u :=
    Finset.sum_le_sum fun u _ => hv u
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [sum_vertexLoad] at hsum
  linarith

/-- **Uniform Degree-2 Forcing at Optimal Subtour Value**: if `w` is subtour-LP feasible on
`|V| ≥ 2` vertices and `totalEdgeWeight w ≤ |V|`, then `vertexLoad w u = 2` for every `u : V`. -/
theorem vertexLoad_eq_two_of_subtourFeasible_le_card {G : SimpleGraph V} {w : EdgeWeight G}
    (hcard : 2 ≤ Fintype.card V) (hw : IsSubtourLPFeasible w)
    (htot : totalEdgeWeight w ≤ (Fintype.card V : ℝ)) (u : V) :
    vertexLoad w u = 2 := by
  have hv : ∀ x : V, 2 ≤ vertexLoad w x := fun x => by
    simpa [cutLoad_singleton] using hw {x} (isNontrivialShore_singleton hcard x)
  by_contra hne
  have hgt : 2 < vertexLoad w u := lt_of_le_of_ne (hv u) (Ne.symm hne)
  have hsum_lt : ∑ _x : V, (2 : ℝ) < ∑ x : V, vertexLoad w x :=
    Finset.sum_lt_sum (fun x _ => hv x) ⟨u, Finset.mem_univ u, hgt⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
  rw [sum_vertexLoad] at hsum_lt
  linarith

/-- **Scheinerman–Ullman Subtour-LP Characterization (Wang `arXiv:2609.03412` Lemma 1)**:
on `|V| ≥ 3` vertices, `w` is a fractional Hamiltonian cycle if and only if `w` is subtour-LP
feasible and `totalEdgeWeight w ≤ |V|` (both `totalEdgeWeight w = |V|` and `w(u, v) ≤ 1` follow
automatically). -/
theorem isFractionalHamiltonianCycle_iff_subtourLP {G : SimpleGraph V} (w : EdgeWeight G)
    (hcard : 3 ≤ Fintype.card V) :
    IsFractionalHamiltonianCycle w ↔
      IsSubtourLPFeasible w ∧ totalEdgeWeight w ≤ (Fintype.card V : ℝ) := by
  constructor
  · intro hf
    exact ⟨hf.subtour_feasible, le_of_eq hf.total_eq_card⟩
  · rintro ⟨hw, hle⟩
    have hcard2 : 2 ≤ Fintype.card V := by omega
    have hge := card_le_totalEdgeWeight_of_subtourFeasible hcard2 hw
    have heq : totalEdgeWeight w = (Fintype.card V : ℝ) := le_antisymm hle hge
    have hdeg : ∀ x : V, vertexLoad w x = 2 :=
      vertexLoad_eq_two_of_subtourFeasible_le_card hcard2 hw hle
    refine ⟨?_, heq, hw⟩
    intro u v
    by_cases huv : u = v
    · subst huv
      rw [w.val_self]
      norm_num
    · have hpair := hw {u, v} (isNontrivialShore_pair hcard huv)
      rw [cutLoad_pair w huv, hdeg u, hdeg v] at hpair
      linarith

/-- Uniform vertex load `vertexLoad w u = 2` for every fractional Hamiltonian cycle on `|V| ≥ 2`. -/
theorem IsFractionalHamiltonianCycle.vertexLoad_eq_two {G : SimpleGraph V} {w : EdgeWeight G}
    (hf : IsFractionalHamiltonianCycle w) (hcard : 2 ≤ Fintype.card V) (u : V) :
    vertexLoad w u = 2 :=
  vertexLoad_eq_two_of_subtourFeasible_le_card hcard hf.subtour_feasible
    (le_of_eq hf.total_eq_card) u

end SubtourLPAndFractionalHamiltonicity

section CutUncrossingAndPotentialDrop

variable {V : Type*} [DecidableEq V]

/-- Symmetric `{0, 1}`-valued shore separation indicator: `1` when `{u, v}` crosses `S`, else `0`. -/
def shoreSep (S : Finset V) (u v : V) : ℝ :=
  if (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) then 1 else 0

/-- Diagonal indicator `1` when `{u, v}` connects `A \ B` to `B \ A`, else `0`. -/
def crossDiff (A B : Finset V) (u v : V) : ℝ :=
  if (u ∈ A \ B ∧ v ∈ B \ A) ∨ (u ∈ B \ A ∧ v ∈ A \ B) then 1 else 0

@[simp] theorem shoreSep_self (S : Finset V) (u : V) : shoreSep S u u = 0 := by
  unfold shoreSep
  by_cases h : u ∈ S <;> simp [h]

theorem shoreSep_symm (S : Finset V) (u v : V) : shoreSep S u v = shoreSep S v u := by
  unfold shoreSep
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

theorem shoreSep_nonneg (S : Finset V) (u v : V) : 0 ≤ shoreSep S u v := by
  unfold shoreSep
  split_ifs <;> positivity

theorem crossDiff_nonneg (A B : Finset V) (u v : V) : 0 ≤ crossDiff A B u v := by
  unfold crossDiff
  split_ifs <;> positivity

/-- Triangle inequality for a single shore cut indicator. -/
theorem shoreSep_triangle (S : Finset V) (x y z : V) :
    shoreSep S x z ≤ shoreSep S x y + shoreSep S y z := by
  unfold shoreSep
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases hz : z ∈ S <;>
    simp [hx, hy, hz]

/-- **Edmonds–Giles Pairwise Cut-Uncrossing Identity (Wang `arXiv:2609.03412` Lemma 3)**:
`shoreSep A + shoreSep B = shoreSep (A ∩ B) + shoreSep (A ∪ B) + 2 · crossDiff A B`. -/
theorem shoreSep_uncross_identity (A B : Finset V) (u v : V) :
    shoreSep A u v + shoreSep B u v =
      shoreSep (A ∩ B) u v + shoreSep (A ∪ B) u v + 2 * crossDiff A B u v := by
  unfold shoreSep crossDiff
  by_cases huA : u ∈ A <;> by_cases huB : u ∈ B <;>
    by_cases hvA : v ∈ A <;> by_cases hvB : v ∈ B <;>
    simp [huA, huB, hvA, hvB] <;> ring

/-- Pointwise submodularity of shore separation indicators. -/
theorem shoreSep_submodular (A B : Finset V) (u v : V) :
    shoreSep (A ∩ B) u v + shoreSep (A ∪ B) u v ≤ shoreSep A u v + shoreSep B u v := by
  have hid := shoreSep_uncross_identity A B u v
  have hnn := crossDiff_nonneg A B u v
  linarith

variable [Fintype V]

/-- Representation of `2 · cutLoad w S` as `∑_{u, v} w(u, v) · shoreSep S u v`. -/
theorem two_mul_cutLoad_eq_sum_shoreSep {G : SimpleGraph V} (w : EdgeWeight G) (S : Finset V) :
    2 * cutLoad w S = ∑ u : V, ∑ v : V, w.val u v * shoreSep S u v := by
  have hdisj : Disjoint S (Finset.univ \ S) := disjoint_sdiff_self_right
  have hunion : S ∪ (Finset.univ \ S) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ S)
  have hsplit :
      (∑ u : V, ∑ v : V, w.val u v * shoreSep S u v) =
        (∑ u ∈ S, ∑ v : V, w.val u v * shoreSep S u v) +
          (∑ u ∈ Finset.univ \ S, ∑ v : V, w.val u v * shoreSep S u v) := by
    rw [← Finset.sum_union hdisj, hunion]
  rw [hsplit]
  have h1 : (∑ u ∈ S, ∑ v : V, w.val u v * shoreSep S u v) = cutLoad w S := by
    unfold cutLoad
    refine Finset.sum_congr rfl fun u hu => ?_
    have hsplit_u : (∑ v : V, w.val u v * shoreSep S u v) =
        (∑ v ∈ S, w.val u v * shoreSep S u v) +
          (∑ v ∈ Finset.univ \ S, w.val u v * shoreSep S u v) := by
      rw [← Finset.sum_union hdisj, hunion]
    rw [hsplit_u]
    have hzero : ∑ v ∈ S, w.val u v * shoreSep S u v = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      simp [shoreSep, hu, hv]
    have hone : ∑ v ∈ Finset.univ \ S, w.val u v * shoreSep S u v =
        ∑ v ∈ Finset.univ \ S, w.val u v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv' : v ∉ S := (Finset.mem_sdiff.mp hv).2
      simp [shoreSep, hu, hv']
    rw [hzero, hone, zero_add]
  have h2 : (∑ u ∈ Finset.univ \ S, ∑ v : V, w.val u v * shoreSep S u v) = cutLoad w S := by
    have hsub : (∑ u ∈ Finset.univ \ S, ∑ v : V, w.val u v * shoreSep S u v) =
        ∑ u ∈ Finset.univ \ S, ∑ v ∈ S, w.val u v := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu' : u ∉ S := (Finset.mem_sdiff.mp hu).2
      have hsplit_u : (∑ v : V, w.val u v * shoreSep S u v) =
          (∑ v ∈ S, w.val u v * shoreSep S u v) +
            (∑ v ∈ Finset.univ \ S, w.val u v * shoreSep S u v) := by
        rw [← Finset.sum_union hdisj, hunion]
      rw [hsplit_u]
      have hone : ∑ v ∈ S, w.val u v * shoreSep S u v = ∑ v ∈ S, w.val u v := by
        refine Finset.sum_congr rfl fun v hv => ?_
        simp [shoreSep, hu', hv]
      have hzero : ∑ v ∈ Finset.univ \ S, w.val u v * shoreSep S u v = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        have hv' : v ∉ S := (Finset.mem_sdiff.mp hv).2
        simp [shoreSep, hu', hv']
      rw [hone, hzero, add_zero]
    rw [hsub, Finset.sum_comm]
    unfold cutLoad
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => w.symm u v
  rw [h1, h2]
  ring

/-- **Submodularity of Boundary Cut Load (`cutLoad w (A ∩ B) + cutLoad w (A ∪ B) ≤ cutLoad w A + cutLoad w B`)**. -/
theorem cutLoad_submodular {G : SimpleGraph V} (w : EdgeWeight G) (A B : Finset V) :
    cutLoad w (A ∩ B) + cutLoad w (A ∪ B) ≤ cutLoad w A + cutLoad w B := by
  suffices h2 : 2 * cutLoad w (A ∩ B) + 2 * cutLoad w (A ∪ B) ≤
      2 * cutLoad w A + 2 * cutLoad w B by linarith
  simp only [two_mul_cutLoad_eq_sum_shoreSep, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  have hsub := shoreSep_submodular A B u v
  have hw_nn := w.nonneg u v
  nlinarith

/-- Uncrossing shore potential `ρ(S) = |S| · |V \ S|` used by Wang (`arXiv:2609.03412` Lemma 3)
to guarantee finite termination of dual uncrossing into a laminar cut family. -/
def shorePotential (S : Finset V) : ℤ :=
  (S.card : ℤ) * ((Finset.univ \ S).card : ℤ)

/-- **Exact Uncrossing Potential-Drop Identity (Wang `arXiv:2609.03412` Lemma 3)**:
`ρ(A ∩ B) + ρ(A ∪ B) - ρ(A) - ρ(B) = - 2 |A \ B| · |B \ A|`. -/
theorem shorePotential_uncross_drop (A B : Finset V) :
    shorePotential (A ∩ B) + shorePotential (A ∪ B) - shorePotential A - shorePotential B =
      -2 * ((A \ B).card : ℤ) * ((B \ A).card : ℤ) := by
  unfold shorePotential
  have hA : A.card = (A ∩ B).card + (A \ B).card := (Finset.card_inter_add_card_sdiff A B).symm
  have hB : B.card = (A ∩ B).card + (B \ A).card := by
    rw [Finset.inter_comm]
    exact (Finset.card_inter_add_card_sdiff B A).symm
  have hU : (A ∪ B).card = (A ∩ B).card + (A \ B).card + (B \ A).card := by
    have h1 := Finset.card_union_add_card_inter A B
    omega
  have hcS : ∀ S : Finset V, (Finset.univ \ S).card + S.card = Fintype.card V := fun S => by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    simpa using h
  have hcA : ((Finset.univ \ A).card : ℤ) = (Fintype.card V : ℤ) - (A.card : ℤ) := by
    have := hcS A; omega
  have hcB : ((Finset.univ \ B).card : ℤ) = (Fintype.card V : ℤ) - (B.card : ℤ) := by
    have := hcS B; omega
  have hcI : ((Finset.univ \ (A ∩ B)).card : ℤ) = (Fintype.card V : ℤ) - ((A ∩ B).card : ℤ) := by
    have := hcS (A ∩ B); omega
  have hcU : ((Finset.univ \ (A ∪ B)).card : ℤ) = (Fintype.card V : ℤ) - ((A ∪ B).card : ℤ) := by
    have := hcS (A ∪ B); omega
  have hAZ : (A.card : ℤ) = ((A ∩ B).card : ℤ) + ((A \ B).card : ℤ) := by exact_mod_cast hA
  have hBZ : (B.card : ℤ) = ((A ∩ B).card : ℤ) + ((B \ A).card : ℤ) := by exact_mod_cast hB
  have hUZ : ((A ∪ B).card : ℤ) =
      ((A ∩ B).card : ℤ) + ((A \ B).card : ℤ) + ((B \ A).card : ℤ) := by exact_mod_cast hU
  rw [hcI, hcU, hcA, hcB, hAZ, hBZ, hUZ]
  ring

/-- Strict potential drop `ρ(A ∩ B) + ρ(A ∪ B) < ρ(A) + ρ(B)` whenever `A \ B` and `B \ A` are
both nonempty. -/
theorem shorePotential_strict_drop_of_crossing {A B : Finset V}
    (hAB : (A \ B).Nonempty) (hBA : (B \ A).Nonempty) :
    shorePotential (A ∩ B) + shorePotential (A ∪ B) < shorePotential A + shorePotential B := by
  have hid := shorePotential_uncross_drop A B
  have h1 : (1 : ℤ) ≤ ((A \ B).card : ℤ) := by
    exact_mod_cast Finset.card_pos.mpr hAB
  have h2 : (1 : ℤ) ≤ ((B \ A).card : ℤ) := by
    exact_mod_cast Finset.card_pos.mpr hBA
  have hprod : (1 : ℤ) ≤ ((A \ B).card : ℤ) * ((B \ A).card : ℤ) := by nlinarith
  linarith

end CutUncrossingAndPotentialDrop

section LaminarMetricAndChordalTransfer

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two vertex shores `S, T ⊆ V` are laminar (non-crossing as bipartitions `{S, V \ S}` and
`{T, V \ T}`) if one of the four quadrants `S ∩ T`, `S \ T`, `T \ S`, or `V \ (S ∪ T)` is empty. -/
def AreLaminarShores (S T : Finset V) : Prop :=
  Disjoint S T ∨ S ⊆ T ∨ T ⊆ S ∨ S ∪ T = Finset.univ

/-- Laminar subtour-LP dual certificate on `G : SimpleGraph V`, indexing nonnegative weights on a
laminar finite support of nontrivial shores with dual edge packing `∑_S y_S · 1_{e ∈ ∂(S)} ≤ 1`. -/
structure LaminarDualCertificate (G : SimpleGraph V) where
  support : Finset (Finset V)
  weight : Finset V → ℝ
  weight_nonneg : ∀ S ∈ support, 0 ≤ weight S
  nontrivial_of_mem : ∀ S ∈ support, IsNontrivialShore S
  laminar : ∀ S ∈ support, ∀ T ∈ support, AreLaminarShores S T
  edge_packing : ∀ u v : V, G.Adj u v → (∑ S ∈ support, weight S * shoreSep S u v) ≤ 1

/-- Induced laminar cut pseudometric `d_D(u, v) = ∑_{S ∈ D.support} y_S · shoreSep S u v`. -/
def cutMetric {G : SimpleGraph V} (D : LaminarDualCertificate G) (u v : V) : ℝ :=
  ∑ S ∈ D.support, D.weight S * shoreSep S u v

/-- Subtour-LP dual objective value `2 · ∑_{S ∈ D.support} y_S`. -/
def dualObjective {G : SimpleGraph V} (D : LaminarDualCertificate G) : ℝ :=
  2 * ∑ S ∈ D.support, D.weight S

@[simp] theorem cutMetric_self {G : SimpleGraph V} (D : LaminarDualCertificate G) (u : V) :
    cutMetric D u u = 0 := by
  unfold cutMetric
  refine Finset.sum_eq_zero fun S _ => ?_
  rw [shoreSep_self, mul_zero]

theorem cutMetric_symm {G : SimpleGraph V} (D : LaminarDualCertificate G) (u v : V) :
    cutMetric D u v = cutMetric D v u := by
  unfold cutMetric
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [shoreSep_symm]

theorem cutMetric_nonneg {G : SimpleGraph V} (D : LaminarDualCertificate G) (u v : V) :
    0 ≤ cutMetric D u v := by
  unfold cutMetric
  refine Finset.sum_nonneg fun S hS =>
    mul_nonneg (D.weight_nonneg S hS) (shoreSep_nonneg S u v)

theorem cutMetric_triangle {G : SimpleGraph V} (D : LaminarDualCertificate G) (x y z : V) :
    cutMetric D x z ≤ cutMetric D x y + cutMetric D y z := by
  unfold cutMetric
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S hS => ?_
  have htri := shoreSep_triangle S x y z
  have hw := D.weight_nonneg S hS
  nlinarith

/-- Key laminar quartet exclusion: two laminar shores `S` and `T` cannot simultaneously have `S`
strictly separate `{x, u} | {z, w}` while `T` strictly separates `{x, w} | {z, u}`. -/
theorem not_both_quartet_splits_of_laminar {S T : Finset V} (hlam : AreLaminarShores S T)
    (x z u w : V)
    (hS : shoreSep S x u + shoreSep S z w < shoreSep S x z + shoreSep S u w)
    (hT : shoreSep T x w + shoreSep T z u < shoreSep T x z + shoreSep T u w) :
    False := by
  have hS_cases : (x ∈ S ∧ u ∈ S ∧ z ∉ S ∧ w ∉ S) ∨ (x ∉ S ∧ u ∉ S ∧ z ∈ S ∧ w ∈ S) := by
    unfold shoreSep at hS
    by_cases hx : x ∈ S <;> by_cases hz : z ∈ S <;>
      by_cases hu : u ∈ S <;> by_cases hw : w ∈ S <;>
      simp [hx, hz, hu, hw] at hS ⊢ <;> norm_num at hS
  have hT_cases : (x ∈ T ∧ w ∈ T ∧ z ∉ T ∧ u ∉ T) ∨ (x ∉ T ∧ w ∉ T ∧ z ∈ T ∧ u ∈ T) := by
    unfold shoreSep at hT
    by_cases hx : x ∈ T <;> by_cases hz : z ∈ T <;>
      by_cases hu : u ∈ T <;> by_cases hw : w ∈ T <;>
      simp [hx, hz, hu, hw] at hT ⊢ <;> norm_num at hT
  rcases hlam with hdisj | hST | hTS | huniv
  · rcases hS_cases with ⟨hxS, huS, hzS, hwS⟩ | ⟨hxS, huS, hzS, hwS⟩ <;>
      rcases hT_cases with ⟨hxT, hwT, hzT, huT⟩ | ⟨hxT, hwT, hzT, huT⟩
    · exact Finset.disjoint_left.mp hdisj hxS hxT
    · exact Finset.disjoint_left.mp hdisj huS huT
    · exact Finset.disjoint_left.mp hdisj hwS hwT
    · exact Finset.disjoint_left.mp hdisj hzS hzT
  · rcases hS_cases with ⟨hxS, huS, hzS, hwS⟩ | ⟨hxS, huS, hzS, hwS⟩ <;>
      rcases hT_cases with ⟨hxT, hwT, hzT, huT⟩ | ⟨hxT, hwT, hzT, huT⟩
    · exact huT (hST huS)
    · exact hxT (hST hxS)
    · exact hzT (hST hzS)
    · exact hwT (hST hwS)
  · rcases hS_cases with ⟨hxS, huS, hzS, hwS⟩ | ⟨hxS, huS, hzS, hwS⟩ <;>
      rcases hT_cases with ⟨hxT, hwT, hzT, huT⟩ | ⟨hxT, hwT, hzT, huT⟩
    · exact hwS (hTS hwT)
    · exact hzS (hTS hzT)
    · exact hxS (hTS hxT)
    · exact huS (hTS huT)
  · have hmem_union : ∀ a : V, a ∈ S ∪ T := fun a => by rw [huniv]; exact Finset.mem_univ a
    rcases hS_cases with ⟨hxS, huS, hzS, hwS⟩ | ⟨hxS, huS, hzS, hwS⟩ <;>
      rcases hT_cases with ⟨hxT, hwT, hzT, huT⟩ | ⟨hxT, hwT, hzT, huT⟩
    · have := Finset.mem_union.mp (hmem_union z); tauto
    · have := Finset.mem_union.mp (hmem_union w); tauto
    · have := Finset.mem_union.mp (hmem_union u); tauto
    · have := Finset.mem_union.mp (hmem_union x); tauto

/-- **Buneman Four-Point Tree-Metric Inequality for Laminar Dual Cut Metrics**:
every laminar dual certificate `D` induces a tree-like pseudometric satisfying
`d(x, z) + d(u, w) ≤ max (d(x, u) + d(z, w)) (d(x, w) + d(z, u))`. -/
theorem cutMetric_four_point {G : SimpleGraph V} (D : LaminarDualCertificate G)
    (x z u w : V) :
    cutMetric D x z + cutMetric D u w ≤
      max (cutMetric D x u + cutMetric D z w) (cutMetric D x w + cutMetric D z u) := by
  by_cases hall :
      ∀ S ∈ D.support, shoreSep S x z + shoreSep S u w ≤ shoreSep S x u + shoreSep S z w
  · refine le_max_of_le_left ?_
    unfold cutMetric
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S hS => ?_
    have hS_le := hall S hS
    have hw := D.weight_nonneg S hS
    nlinarith
  · refine le_max_of_le_right ?_
    have hex : ∃ S₀ ∈ D.support,
        shoreSep S₀ x u + shoreSep S₀ z w < shoreSep S₀ x z + shoreSep S₀ u w := by
      by_contra hno
      apply hall
      intro S hS
      by_contra hlt
      exact hno ⟨S, hS, lt_of_not_ge hlt⟩
    rcases hex with ⟨S₀, hS₀, hS₀_lt⟩
    unfold cutMetric
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun T hT => ?_
    have hT_le : shoreSep T x z + shoreSep T u w ≤ shoreSep T x w + shoreSep T z u := by
      by_contra hlt
      exact not_both_quartet_splits_of_laminar (D.laminar S₀ hS₀ T hT) x z u w
        hS₀_lt (lt_of_not_ge hlt)
    have hw := D.weight_nonneg T hT
    nlinarith

/-- Unit-ball spanning supergraph `unitBallSupergraph D` (`u ≠ v ∧ cutMetric D u v ≤ 1`),
formalizing Wang's chordal supergraph `H_y` (`arXiv:2609.03412` §2). -/
def unitBallSupergraph {G : SimpleGraph V} (D : LaminarDualCertificate G) : SimpleGraph V where
  Adj u v := u ≠ v ∧ cutMetric D u v ≤ 1
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [cutMetric_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `unitBallSupergraph D` is a spanning supergraph of `G`. -/
theorem le_unitBallSupergraph {G : SimpleGraph V} (D : LaminarDualCertificate G) :
    G ≤ unitBallSupergraph D :=
  fun _ _ hadj => ⟨G.ne_of_adj hadj, D.edge_packing _ _ hadj⟩

/-- `unitBallSupergraph D` inherits `t`-toughness from `G`. -/
theorem isTough_unitBallSupergraph {t : ℝ} {G : SimpleGraph V} (D : LaminarDualCertificate G)
    (ht : IsTough t G) : IsTough t (unitBallSupergraph D) :=
  IsTough.mono (le_unitBallSupergraph D) ht

/-- Two indices `i, j : Fin k` (`k ≥ 4`) are consecutive around the `k`-cycle. -/
def IsCycleNeighborIdx {k : ℕ} (hk : 4 ≤ k) (i j : Fin k) : Prop :=
  let h0 : 0 < k := lt_of_lt_of_le (by decide : 0 < 4) hk
  j = finSuccMod h0 i ∨ i = finSuccMod h0 j

/-- An embedding `v : Fin k → V` (`k ≥ 4`, injective) is an induced (chordless) `k`-cycle in
`H : SimpleGraph V` if `H.Adj (v i) (v j)` holds for `i ≠ j` if and only if `i` and `j` are
consecutive along `Fin k`. -/
structure InducedCycleWitness (H : SimpleGraph V) (k : ℕ) where
  four_le : 4 ≤ k
  verts : Fin k → V
  injective : Function.Injective verts
  adj_iff : ∀ i j : Fin k, i ≠ j → (H.Adj (verts i) (verts j) ↔ IsCycleNeighborIdx four_le i j)

/-- A graph `H : SimpleGraph V` is chordal (`IsChordalGraph H`) if it contains no induced
(chordless) cycle of any length `k ≥ 4`. -/
def IsChordalGraph (H : SimpleGraph V) : Prop :=
  ∀ k : ℕ, IsEmpty (InducedCycleWitness H k)

/-- Arithmetic helper: for `4 ≤ k` and `2 ≤ m ≤ k - 2`, `(0 : Fin k)` and `(m : Fin k)` are not
consecutive mod `k`. -/
theorem not_isCycleNeighborIdx_zero {k : ℕ} (hk : 4 ≤ k) {m : ℕ}
    (hm_lo : 2 ≤ m) (hm_hi : m ≤ k - 2) :
    ¬ IsCycleNeighborIdx hk ⟨0, by omega⟩ ⟨m, by omega⟩ := by
  unfold IsCycleNeighborIdx finSuccMod
  rintro (h | h)
  · have hv := congr_arg Fin.val h
    dsimp at hv
    have h1 : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
    omega
  · have hv := congr_arg Fin.val h
    dsimp at hv
    have h1 : (m + 1) % k = m + 1 := Nat.mod_eq_of_lt (by omega)
    omega

/-- Arithmetic helper: for `4 ≤ k` and `2 ≤ m ≤ k - 2`, `(1 : Fin k)` and `(m + 1 : Fin k)` are
not consecutive mod `k`. -/
theorem not_isCycleNeighborIdx_one_succ {k : ℕ} (hk : 4 ≤ k) {m : ℕ}
    (hm_lo : 2 ≤ m) (hm_hi : m ≤ k - 2) :
    ¬ IsCycleNeighborIdx hk ⟨1, by omega⟩ ⟨m + 1, by omega⟩ := by
  unfold IsCycleNeighborIdx finSuccMod
  rintro (h | h)
  · have hv := congr_arg Fin.val h
    dsimp at hv
    have h1 : 2 % k = 2 := Nat.mod_eq_of_lt (by omega)
    omega
  · have hv := congr_arg Fin.val h
    dsimp at hv
    by_cases hlast : m + 2 < k
    · rw [Nat.mod_eq_of_lt hlast] at hv
      omega
    · have heq : m + 2 = k := by omega
      rw [heq, Nat.mod_self] at hv
      omega

/-- **Chordality of the Unit-Ball Spanning Supergraph (`arXiv:2609.03412` Lemma 5)**:
for every laminar dual certificate `D`, `unitBallSupergraph D` contains no induced cycle of any
length `k ≥ 4`, proved directly via a telescoping sum of Buneman four-point inequalities along
chords `(v₀, v_m)` and `(v₁, v_{m+1})`. -/
theorem isChordalGraph_unitBallSupergraph {G : SimpleGraph V} (D : LaminarDualCertificate G) :
    IsChordalGraph (unitBallSupergraph D) := by
  intro k
  refine ⟨fun C => ?_⟩
  have hk : 4 ≤ k := C.four_le
  let idx (m : ℕ) (hm : m < k) : Fin k := ⟨m, hm⟩
  have hadj_succ : ∀ (m : ℕ) (hm1 : m + 1 < k),
      cutMetric D (C.verts (idx m (by omega))) (C.verts (idx (m + 1) hm1)) ≤ 1 := by
    intro m hm1
    have hne : idx m (by omega) ≠ idx (m + 1) hm1 := by
      intro h; have := congr_arg Fin.val h; dsimp [idx] at this; omega
    have hnb : IsCycleNeighborIdx hk (idx m (by omega)) (idx (m + 1) hm1) := by
      left
      apply Fin.ext
      dsimp [idx, finSuccMod]
      exact (Nat.mod_eq_of_lt hm1).symm
    exact ((C.adj_iff _ _ hne).mpr hnb).2
  have hadj_wrap : cutMetric D (C.verts (idx 0 (by omega))) (C.verts (idx (k - 1) (by omega))) ≤ 1 := by
    have hne : idx 0 (by omega) ≠ idx (k - 1) (by omega) := by
      intro h; have := congr_arg Fin.val h; dsimp [idx] at this; omega
    have hnb : IsCycleNeighborIdx hk (idx 0 (by omega)) (idx (k - 1) (by omega)) := by
      right
      apply Fin.ext
      dsimp [idx, finSuccMod]
      have h1 : k - 1 + 1 = k := by omega
      rw [h1, Nat.mod_self]
    exact ((C.adj_iff _ _ hne).mpr hnb).2
  have hchord0 : ∀ (m : ℕ) (hm_lo : 2 ≤ m) (hm_hi : m ≤ k - 2),
      1 < cutMetric D (C.verts (idx 0 (by omega))) (C.verts (idx m (by omega))) := by
    intro m hm_lo hm_hi
    have hne_idx : idx 0 (by omega) ≠ idx m (by omega) := by
      intro h; have := congr_arg Fin.val h; dsimp [idx] at this; omega
    have hnot_adj : ¬ (unitBallSupergraph D).Adj
        (C.verts (idx 0 (by omega))) (C.verts (idx m (by omega))) := by
      rw [C.adj_iff _ _ hne_idx]
      exact not_isCycleNeighborIdx_zero hk hm_lo hm_hi
    by_contra hle
    exact hnot_adj ⟨fun hv => hne_idx (C.injective hv), le_of_not_gt hle⟩
  have hchord1 : ∀ (m : ℕ) (hm_lo : 2 ≤ m) (hm_hi : m ≤ k - 2),
      1 < cutMetric D (C.verts (idx 1 (by omega))) (C.verts (idx (m + 1) (by omega))) := by
    intro m hm_lo hm_hi
    have hne_idx : idx 1 (by omega) ≠ idx (m + 1) (by omega) := by
      intro h; have := congr_arg Fin.val h; dsimp [idx] at this; omega
    have hnot_adj : ¬ (unitBallSupergraph D).Adj
        (C.verts (idx 1 (by omega))) (C.verts (idx (m + 1) (by omega))) := by
      rw [C.adj_iff _ _ hne_idx]
      exact not_isCycleNeighborIdx_one_succ hk hm_lo hm_hi
    by_contra hle
    exact hnot_adj ⟨fun hv => hne_idx (C.injective hv), le_of_not_gt hle⟩
  have hstep : ∀ (i : ℕ) (hi : i < k - 3),
      cutMetric D (C.verts (idx 0 (by omega))) (C.verts (idx (i + 2) (by omega))) +
        cutMetric D (C.verts (idx 1 (by omega))) (C.verts (idx (i + 3) (by omega))) ≤
      cutMetric D (C.verts (idx 0 (by omega))) (C.verts (idx (i + 3) (by omega))) +
        cutMetric D (C.verts (idx 1 (by omega))) (C.verts (idx (i + 2) (by omega))) := by
    intro i hi
    have h4 := cutMetric_four_point D
      (C.verts (idx 0 (by omega))) (C.verts (idx (i + 2) (by omega)))
      (C.verts (idx 1 (by omega))) (C.verts (idx (i + 3) (by omega)))
    have hc0 := hchord0 (i + 2) (by omega) (by omega)
    have hc1 := hchord1 (i + 2) (by omega) (by omega)
    have he01 := hadj_succ 0 (by omega)
    have hem := hadj_succ (i + 2) (by omega)
    rcases le_max_iff.mp h4 with hleft | hright
    · linarith
    · rw [cutMetric_symm D (C.verts (idx (i + 2) (by omega))) (C.verts (idx 1 (by omega)))] at hright
      exact hright
  let f (j : ℕ) : ℝ :=
    if hj : j + 2 < k then
      cutMetric D (C.verts (idx 0 (by omega))) (C.verts (idx (j + 2) hj)) -
        cutMetric D (C.verts (idx 1 (by omega))) (C.verts (idx (j + 2) hj))
    else 0
  have htele : ∀ r : ℕ, r ≤ k - 3 → f 0 ≤ f r := by
    intro r hr
    induction r with
    | zero => exact le_rfl
    | succ r ih =>
      have hr' : r < k - 3 := by omega
      have hprev := ih (le_of_lt hr')
      have hs := hstep r hr'
      have hfr : f r =
          cutMetric D (C.verts (idx 0 (by omega))) (C.verts (idx (r + 2) (by omega))) -
            cutMetric D (C.verts (idx 1 (by omega))) (C.verts (idx (r + 2) (by omega))) := by
        have hlt : r + 2 < k := by omega
        simp [f, hlt]
      have hfr1 : f (r + 1) =
          cutMetric D (C.verts (idx 0 (by omega))) (C.verts (idx (r + 3) (by omega))) -
            cutMetric D (C.verts (idx 1 (by omega))) (C.verts (idx (r + 3) (by omega))) := by
        have hlt : (r + 1) + 2 < k := by omega
        have heq_idx : (r + 1) + 2 = r + 3 := by omega
        simp [f, hlt, heq_idx]
      linarith
  have hfinal := htele (k - 3) le_rfl
  have hf0 : f 0 =
      cutMetric D (C.verts (idx 0 (by omega))) (C.verts (idx 2 (by omega))) -
        cutMetric D (C.verts (idx 1 (by omega))) (C.verts (idx 2 (by omega))) := by
    have hlt : 0 + 2 < k := by omega
    simp [f, hlt]
  have hfk : f (k - 3) =
      cutMetric D (C.verts (idx 0 (by omega))) (C.verts (idx (k - 1) (by omega))) -
        cutMetric D (C.verts (idx 1 (by omega))) (C.verts (idx (k - 1) (by omega))) := by
    have hlt : (k - 3) + 2 < k := by omega
    dsimp [f]
    simp only [hlt, ↓reduceDIte]
    have hidx : idx ((k - 3) + 2) hlt = idx (k - 1) (by omega) := by
      apply Fin.ext; dsimp [idx]; omega
    rw [hidx]
  have hgt02 := hchord0 2 (by omega) (by omega)
  have hgt1k := hchord1 (k - 2) (by omega) (by omega)
  have heq_k2 : (k - 2) + 1 = k - 1 := by omega
  simp only [heq_k2] at hgt1k
  have hle12 := hadj_succ 1 (by omega)
  linarith

/-- Walking along `finSuccMod` from an index inside `P` to an index outside `P` crosses the
boundary `P c→ ¬ P` at least once. -/
theorem exists_step_out_of_pred {n : ℕ} (hn : 0 < n) (P : Fin n → Prop) [DecidablePred P]
    {start : Fin n} (hstart : P start) :
    ∀ steps : ℕ, ¬ P ((finSuccMod hn)^[steps] start) →
      ∃ i : Fin n, P i ∧ ¬ P (finSuccMod hn i) := by
  intro steps
  induction steps generalizing start with
  | zero =>
    intro h0
    exact (h0 hstart).elim
  | succ m ih =>
    intro hm
    by_cases hnext : P (finSuccMod hn start)
    · rw [Function.iterate_succ_apply] at hm
      exact ih hnext hm
    · exact ⟨start, hstart, hnext⟩

/-- Every `Fin n` index is reachable from `start` by iterating `finSuccMod hn`. -/
theorem exists_iterate_finSuccMod {n : ℕ} (hn : 0 < n) (start target : Fin n) :
    ∃ steps : ℕ, (finSuccMod hn)^[steps] start = target := by
  have hiter : ∀ s : ℕ, ((finSuccMod hn)^[s] start).1 = (start.1 + s) % n := by
    intro s
    induction s with
    | zero =>
      simp [Nat.mod_eq_of_lt start.2]
    | succ s ih =>
      rw [Function.iterate_succ_apply', finSuccMod]
      dsimp
      rw [ih]
      have hmod : ((start.1 + s) % n + 1) % n = (start.1 + (s + 1)) % n := by
        calc
          ((start.1 + s) % n + 1) % n = ((start.1 + s) % n + 1 % n) % n := by
            by_cases hn1 : n = 1
            · subst hn1; simp
            · rw [Nat.mod_eq_of_lt (by omega : 1 < n)]
          _ = (start.1 + s + 1) % n := (Nat.add_mod _ _ _).symm
          _ = (start.1 + (s + 1)) % n := by ring_nf
      exact hmod
  refine ⟨target.1 + n - start.1, Fin.ext ?_⟩
  rw [hiter]
  have hrew : start.1 + (target.1 + n - start.1) = target.1 + n := by omega
  rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt target.2]

/-- **Hamiltonian Shore-Crossing Parity Lower Bound**: every Hamiltonian cycle crosses every
nontrivial shore `S` at least twice (`2 ≤ ∑_{i : Fin n} shoreSep S (cyc i) (cyc (succ i))`). -/
theorem two_le_sum_shoreSep_of_hamiltonianCycle {H : SimpleGraph V} {n : ℕ}
    (C : HamiltonianCycleWitness H n) {S : Finset V} (hS : IsNontrivialShore S) :
    (2 : ℝ) ≤
      ∑ i : Fin n,
        shoreSep S (C.cyc i)
          (C.cyc (finSuccMod (lt_of_lt_of_le (by decide : 0 < 3) C.three_le) i)) := by
  classical
  let hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) C.three_le
  rcases hS with ⟨⟨v_in, hvin⟩, hne_univ⟩
  have hex_out : ∃ v_out : V, v_out ∉ S := by
    by_contra hall
    apply hne_univ
    ext x
    exact ⟨fun _ => Finset.mem_univ x, fun _ => by by_contra hx; exact hall ⟨x, hx⟩⟩
  rcases hex_out with ⟨v_out, hvout⟩
  let i_in : Fin n := C.cyc.symm v_in
  let i_out : Fin n := C.cyc.symm v_out
  have hi_in : C.cyc i_in ∈ S := by simpa [i_in] using hvin
  have hi_out : C.cyc i_out ∉ S := by simpa [i_out] using hvout
  obtain ⟨s1, hs1⟩ := exists_iterate_finSuccMod hn i_in i_out
  obtain ⟨a, ha_in, ha_out⟩ := exists_step_out_of_pred hn (fun i => C.cyc i ∈ S) hi_in s1
    (by simpa [hs1] using hi_out)
  obtain ⟨s2, hs2⟩ := exists_iterate_finSuccMod hn i_out i_in
  obtain ⟨b, hb_out, hb_in⟩ := exists_step_out_of_pred hn (fun i => C.cyc i ∉ S) hi_out s2
    (by simp [hs2, hi_in])
  have hab : a ≠ b := fun h => by subst h; exact hb_out ha_in
  have ha_val : shoreSep S (C.cyc a) (C.cyc (finSuccMod hn a)) = 1 := by
    simp [shoreSep, ha_in, ha_out]
  have hb_val : shoreSep S (C.cyc b) (C.cyc (finSuccMod hn b)) = 1 := by
    have hb_in' : C.cyc (finSuccMod hn b) ∈ S := by
      by_contra hnot; exact hb_in hnot
    simp [shoreSep, hb_out, hb_in']
  have hsub : ({a, b} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  calc
    (2 : ℝ) = shoreSep S (C.cyc a) (C.cyc (finSuccMod hn a)) +
        shoreSep S (C.cyc b) (C.cyc (finSuccMod hn b)) := by
      rw [ha_val, hb_val]; norm_num
    _ = ∑ i ∈ ({a, b} : Finset (Fin n)),
        shoreSep S (C.cyc i) (C.cyc (finSuccMod hn i)) := (by rw [Finset.sum_pair hab])
    _ ≤ ∑ i : Fin n, shoreSep S (C.cyc i) (C.cyc (finSuccMod hn i)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => shoreSep_nonneg S _ _

/-- **Non-Hamiltonicity of `unitBallSupergraph D` when `dualObjective D > |V|`**:
whenever `2 ∑_{S ∈ D.support} D.weight S > |V|`, the unit-ball spanning supergraph
`unitBallSupergraph D` admits no Hamiltonian cycle. -/
theorem isEmpty_hamiltonianCycle_unitBallSupergraph {G : SimpleGraph V}
    (D : LaminarDualCertificate G) (hobj : (Fintype.card V : ℝ) < dualObjective D) (n : ℕ) :
    IsEmpty (HamiltonianCycleWitness (unitBallSupergraph D) n) := by
  refine ⟨fun C => ?_⟩
  let hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) C.three_le
  have hcard_eq : n = Fintype.card V := by
    have := Fintype.card_congr C.cyc
    simpa using this
  have hlb : dualObjective D ≤
      ∑ i : Fin n, cutMetric D (C.cyc i) (C.cyc (finSuccMod hn i)) := by
    unfold dualObjective cutMetric
    rw [Finset.mul_sum]
    calc
      ∑ S ∈ D.support, 2 * D.weight S
        = ∑ S ∈ D.support, D.weight S * 2 := by
          refine Finset.sum_congr rfl fun S _ => mul_comm _ _
      _ ≤ ∑ S ∈ D.support, D.weight S *
          (∑ i : Fin n, shoreSep S (C.cyc i) (C.cyc (finSuccMod hn i))) := by
          refine Finset.sum_le_sum fun S hS =>
            mul_le_mul_of_nonneg_left
              (two_le_sum_shoreSep_of_hamiltonianCycle C (D.nontrivial_of_mem S hS))
              (D.weight_nonneg S hS)
      _ = ∑ S ∈ D.support, ∑ i : Fin n,
          D.weight S * shoreSep S (C.cyc i) (C.cyc (finSuccMod hn i)) := by
          refine Finset.sum_congr rfl fun S _ => Finset.mul_sum _ _ _
      _ = ∑ i : Fin n, ∑ S ∈ D.support,
          D.weight S * shoreSep S (C.cyc i) (C.cyc (finSuccMod hn i)) := Finset.sum_comm
  have hub : (∑ i : Fin n, cutMetric D (C.cyc i) (C.cyc (finSuccMod hn i))) ≤ (n : ℝ) := by
    calc
      (∑ i : Fin n, cutMetric D (C.cyc i) (C.cyc (finSuccMod hn i)))
        ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => (C.adj_succ i).2
      _ = (n : ℝ) := by simp
  have hnR : (n : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hcard_eq
  linarith

/-- **Wang's Laminar Chordal Toughness Transfer Theorem (`arXiv:2609.03412` Theorem 1)**:
if `G` is `t`-tough and admits a laminar subtour-LP dual certificate `D` with
`dualObjective D > |V|`, then `H = unitBallSupergraph D` is a spanning supergraph of `G` that is
simultaneously **chordal**, **`t`-tough**, and **non-Hamiltonian**. -/
theorem wang_chordal_toughness_transfer {t : ℝ} {G : SimpleGraph V}
    (ht : IsTough t G) (D : LaminarDualCertificate G)
    (hobj : (Fintype.card V : ℝ) < dualObjective D) :
    ∃ H : SimpleGraph V,
      G ≤ H ∧ IsChordalGraph H ∧ IsTough t H ∧
        ∀ n : ℕ, IsEmpty (HamiltonianCycleWitness H n) :=
  ⟨unitBallSupergraph D,
    le_unitBallSupergraph D,
    isChordalGraph_unitBallSupergraph D,
    isTough_unitBallSupergraph D ht,
    isEmpty_hamiltonianCycle_unitBallSupergraph D hobj⟩

/-- **Non-Weakening Chordal-to-Laminar-Fractional Reduction**: if every `t`-tough chordal graph
on `V` (`|V| ≥ 3`) admits a Hamiltonian cycle, then every `t`-tough graph `G` on `V` has laminar
subtour-LP dual optimum bounded above by `|V|` (`dualObjective D ≤ |V|`). -/
theorem dualObjective_le_card_of_chordal_toughness_hamiltonian {t : ℝ}
    (hchordal : ∀ H : SimpleGraph V, IsChordalGraph H → IsTough t H →
      Nonempty (HamiltonianCycleWitness H (Fintype.card V)))
    {G : SimpleGraph V} (ht : IsTough t G) (D : LaminarDualCertificate G) :
    dualObjective D ≤ (Fintype.card V : ℝ) := by
  by_contra hgt
  obtain ⟨H, _, hch, htH, hemp⟩ := wang_chordal_toughness_transfer ht D (lt_of_not_ge hgt)
  obtain ⟨C⟩ := hchordal H hch htH
  exact (hemp (Fintype.card V)).false C

end LaminarMetricAndChordalTransfer

end

end TruthMines.ChvatalToughnessRelaxations
