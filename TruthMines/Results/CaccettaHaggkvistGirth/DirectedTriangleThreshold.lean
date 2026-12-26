module

public import TruthMines.Results.CaccettaHaggkvistGirth.HarmonicFeedbackArcBound
public import TruthMines.Results.CaccettaHaggkvistGirth.FlagCertificate4Vertices
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.Positivity

/-!
# Unconditional Directed-Triangle Out-Degree Threshold `c₃ < 43299 / 125000`

Self-contained finitary assembly proving unconditionally that every nonempty finite `3`-free
digraph `D` satisfies `δ⁺(D) < (43299 / 125000) |V(D)|` (`= 0.346392 |V(D)|`), with zero infinite
flag-algebra limits, zero probability theory, and zero unproved external premises:

* `exists_isOutRegular_subdigraph`: deletion of excess outgoing arcs turns any digraph with minimum
  out-degree `d` into a `d`-out-regular subdigraph on the same vertex set.
* `selfBlowup`: lexicographic self-blowup `D ↦ D[D]` sends an `N`-vertex `d`-out-regular `3`-free
  digraph to an `N²`-vertex `d (N + 1)`-out-regular `3`-free digraph, strictly increasing `d / N`
  while growing `|V|` past any finite threshold.
* `outDegreeSup3Free_lt_43299_div_125000` and `exists_outDegree_lt_of_is3Free`: evaluating the
  exact 4-vertex certificate `FlagCertificate4Vertices` on injective 4-tuples of an iterated
  self-blowup forces `sSup outDegreeRatios3Free < 43299 / 125000`, hence every nonempty finite `3`-free
  digraph has a vertex of out-degree strictly below `(43299 / 125000) |V|`.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth

namespace Digraph

section OutRegularAndBlowup

/-- Deleting excess outgoing arcs from a finite digraph `D` with minimum out-degree `d` produces a
`d`-out-regular subdigraph on the same vertex set preserving `3`-freeness. -/
theorem exists_isOutRegular_subdigraph {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] {d : ℕ} (hmin : D.HasMinOutDegree d) :
    ∃ (D' : Digraph V) (_ : DecidableRel D'.Adj),
      (∀ u v, D'.Adj u v → D.Adj u v) ∧ D'.IsOutRegular d := by
  have hex : ∀ u : V, ∃ S : Finset V, S ⊆ D.outNeighbors u ∧ S.card = d :=
    fun u => Finset.exists_subset_card_eq (hmin u)
  choose S hS_sub hS_card using hex
  let D' : Digraph V :=
    { Adj := fun u v => v ∈ S u
      loopless := fun u hu => D.not_mem_outNeighbors_self u (hS_sub u hu) }
  let instDec : DecidableRel D'.Adj := fun u v => Finset.decidableMem v (S u)
  refine ⟨D', instDec, fun u v huv => D.mem_outNeighbors.mp (hS_sub u huv), ?_⟩
  intro u
  have heq : @outNeighbors V _ D' instDec u = S u := by
    ext v
    simp [outNeighbors, D']
  unfold outDegree
  rw [heq, hS_card u]

/-- Lexicographic self-blowup `D[D]` on `V × V`: `(u, x) → (v, y)` iff `u → v` or (`u = v` and
`x → y`). -/
def selfBlowup {V : Type*} (D : Digraph V) : Digraph (V × V) where
  Adj p q := D.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ D.Adj p.2 q.2)
  loopless p hp := by
    rcases hp with h1 | ⟨_, h2⟩
    · exact D.loopless p.1 h1
    · exact D.loopless p.2 h2

instance instDecidableRelSelfBlowup {V : Type*} [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] : DecidableRel D.selfBlowup.Adj :=
  fun _ _ => instDecidableOr

theorem Is3Free.selfBlowup {V : Type*} {D : Digraph V} (h : D.Is3Free) :
    D.selfBlowup.Is3Free := by
  rw [is3Free_iff]
  refine ⟨?_, ?_⟩
  · intro p q hpq hqp
    rcases hpq with h1 | ⟨heq1, h2⟩ <;> rcases hqp with h3 | ⟨heq2, h4⟩
    · exact h.not_adj_symm h1 h3
    · exact D.loopless p.1 (heq2 ▸ h1)
    · exact D.loopless q.1 (heq1 ▸ h3)
    · exact h.not_adj_symm h2 h4
  · intro p q w hpq hqw hwp
    rcases hpq with h1 | ⟨e1, h1⟩ <;>
      rcases hqw with h2 | ⟨e2, h2⟩ <;>
      rcases hwp with h3 | ⟨e3, h3⟩
    · exact h.not_triangle h1 h2 h3
    · exact h.not_adj_symm h1 (e3.symm ▸ h2)
    · exact h.not_adj_symm h1 (e2 ▸ h3)
    · exact D.loopless p.1 (e2.trans e3 ▸ h1)
    · exact h.not_adj_symm h2 (e1.symm ▸ h3)
    · exact D.loopless q.1 (e3.trans e1 ▸ h2)
    · exact D.loopless w.1 (e1.trans e2 ▸ h3)
    · exact h.not_triangle h1 h2 h3

theorem IsOutRegular.selfBlowup {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    [DecidableRel D.Adj] {d : ℕ} (hreg : D.IsOutRegular d) :
    D.selfBlowup.IsOutRegular (d * (Fintype.card V + 1)) := by
  intro p
  have huniv : D.selfBlowup.outNeighbors p =
      (D.outNeighbors p.1 ×ˢ (Finset.univ : Finset V)) ∪ ({p.1} ×ˢ D.outNeighbors p.2) := by
    ext q
    rw [D.selfBlowup.mem_outNeighbors]
    simp only [Digraph.selfBlowup, Finset.mem_union, Finset.mem_product,
      Finset.mem_univ, and_true, Finset.mem_singleton, mem_outNeighbors, eq_comm]
  have hdisj : Disjoint (D.outNeighbors p.1 ×ˢ (Finset.univ : Finset V))
      ({p.1} ×ˢ D.outNeighbors p.2) := by
    refine Finset.disjoint_left.mpr fun q hL hR => ?_
    have h1 : q.1 ∈ D.outNeighbors p.1 := (Finset.mem_product.mp hL).1
    have h2 : q.1 = p.1 := Finset.mem_singleton.mp (Finset.mem_product.mp hR).1
    exact D.not_mem_outNeighbors_self p.1 (h2 ▸ h1)
  unfold outDegree
  rw [huniv, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
    Finset.card_univ, Finset.card_singleton]
  have h1 : (D.outNeighbors p.1).card = d := hreg p.1
  have h2 : (D.outNeighbors p.2).card = d := hreg p.2
  rw [h1, h2]
  ring

/-- Transport a digraph across an equivalence `e : V ≃ W`. -/
def mapEquiv {V W : Type*} (D : Digraph V) (e : V ≃ W) : Digraph W where
  Adj x y := D.Adj (e.symm x) (e.symm y)
  loopless x := D.loopless (e.symm x)

instance instDecidableRelMapEquiv {V W : Type*} (D : Digraph V) [DecidableRel D.Adj] (e : V ≃ W) :
    DecidableRel (D.mapEquiv e).Adj :=
  fun x y => ‹DecidableRel D.Adj› (e.symm x) (e.symm y)

theorem Is3Free.mapEquiv {V W : Type*} {D : Digraph V} (h : D.Is3Free) (e : V ≃ W) :
    (D.mapEquiv e).Is3Free := by
  rw [is3Free_iff]
  exact ⟨fun u v huv => h.not_adj_symm huv, fun u v w huv hvw => h.not_triangle huv hvw⟩

theorem outDegree_mapEquiv {V W : Type*} [Fintype V] [Fintype W] (D : Digraph V)
    [DecidableRel D.Adj] (e : V ≃ W) (x : W) :
    (D.mapEquiv e).outDegree x = D.outDegree (e.symm x) := by
  unfold outDegree
  refine Finset.card_bij (fun y _ => e.symm y) ?_ ?_ ?_
  · intro y hy
    exact D.mem_outNeighbors.mpr ((D.mapEquiv e).mem_outNeighbors.mp hy)
  · intro y₁ _ y₂ _ heq
    exact e.symm.injective heq
  · intro z hz
    refine ⟨e z, ?_, e.symm_apply_apply z⟩
    apply (D.mapEquiv e).mem_outNeighbors.mpr
    simpa [mapEquiv] using D.mem_outNeighbors.mp hz

/-- Iterating `selfBlowup` `k` times from an `n₀`-vertex (`n₀ ≥ 2`), `d₀`-out-regular,
`3`-free digraph on `Fin n₀` yields a `3`-free `d`-out-regular digraph on `Fin N` with `N ≥ n₀ + k`
and `d₀ / n₀ ≤ d / N`. -/
theorem exists_large_outRegular_3Free :
    ∀ (k : ℕ) {n₀ d₀ : ℕ} (D₀ : Digraph (Fin n₀)) [DecidableRel D₀.Adj],
      2 ≤ n₀ → D₀.Is3Free → D₀.IsOutRegular d₀ →
      ∃ (N d : ℕ) (D : Digraph (Fin N)) (_ : DecidableRel D.Adj),
        n₀ + k ≤ N ∧ D.Is3Free ∧ D.IsOutRegular d ∧
        (d₀ : ℝ) / (n₀ : ℝ) ≤ (d : ℝ) / (N : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro n₀ d₀ D₀ _ _ h3f hreg
    exact ⟨n₀, d₀, D₀, inferInstance, by omega, h3f, hreg, le_rfl⟩
  | succ k ih =>
    intro n₀ d₀ D₀ _ hn₀ h3f hreg
    obtain ⟨N, d, D, instD, hN_ge, hD3f, hDreg, hratio⟩ := ih D₀ hn₀ h3f hreg
    let B := D.selfBlowup
    have hB3f : B.Is3Free := hD3f.selfBlowup
    have hBreg : B.IsOutRegular (d * (N + 1)) := by
      simpa [Fintype.card_fin] using hDreg.selfBlowup
    let e := Fintype.equivFin (Fin N × Fin N)
    have hcardB : Fintype.card (Fin N × Fin N) = N * N := by simp
    let e' : Fin N × Fin N ≃ Fin (N * N) := e.trans (finCongr hcardB)
    let D' := B.mapEquiv e'
    have hD'3f : D'.Is3Free := hB3f.mapEquiv e'
    have hD'reg : D'.IsOutRegular (d * (N + 1)) := by
      intro x
      rw [outDegree_mapEquiv B e' x]
      exact hBreg (e'.symm x)
    have hN2 : n₀ + (k + 1) ≤ N * N := by
      have hN2_ge : 2 ≤ N := by omega
      nlinarith
    have hratio' : (d : ℝ) / (N : ℝ) ≤ ((d * (N + 1) : ℕ) : ℝ) / ((N * N : ℕ) : ℝ) := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      push_cast
      rw [div_le_div_iff₀ hN_pos (mul_pos hN_pos hN_pos)]
      nlinarith
    exact ⟨N * N, d * (N + 1), D', inferInstance, hN2, hD'3f, hD'reg, le_trans hratio hratio'⟩

end OutRegularAndBlowup

section FlagAssembly

/-- Set of out-degree ratios `d / n` achievable by nonempty finite `3`-free digraphs. -/
def outDegreeRatios3Free : Set ℝ :=
  { r : ℝ | ∃ (n d : ℕ) (D : Digraph (Fin n)) (_ : DecidableRel D.Adj),
      0 < n ∧ D.Is3Free ∧ D.HasMinOutDegree d ∧ r = (d : ℝ) / (n : ℝ) }

theorem zero_mem_outDegreeRatios3Free : (0 : ℝ) ∈ outDegreeRatios3Free := by
  let D₀ : Digraph (Fin 1) := ⟨fun _ _ => False, fun _ h => h⟩
  have hdec : DecidableRel D₀.Adj := fun _ _ => isFalse id
  refine ⟨1, 0, D₀, hdec, by omega, ?_, fun _ => Nat.zero_le _, by simp⟩
  rw [is3Free_iff]
  exact ⟨fun _ _ h => h.elim, fun _ _ _ h => h.elim⟩

theorem mem_outDegreeRatios3Free_le_one {r : ℝ} (hr : r ∈ outDegreeRatios3Free) : r ≤ 1 := by
  obtain ⟨n, d, D, instD, hn, _, hmin, rfl⟩ := hr
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hd_lt : d < n := by
    have h1 := hmin ⟨0, hn⟩
    have h2 := D.outDegree_lt_card ⟨0, hn⟩
    simp only [Fintype.card_fin] at h2
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_one hn_pos]
  exact Nat.cast_le.mpr hd_lt.le

theorem bddAbove_outDegreeRatios3Free : BddAbove outDegreeRatios3Free :=
  ⟨1, fun _ hr => mem_outDegreeRatios3Free_le_one hr⟩

theorem ratio_mem_outDegreeRatios3Free {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj] (h3f : D.Is3Free) {d : ℕ}
    (hmin : D.HasMinOutDegree d) :
    (d : ℝ) / (Fintype.card V : ℝ) ∈ outDegreeRatios3Free := by
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  let e : V ≃ Fin n := Fintype.equivFin V
  let D' := D.mapEquiv e
  refine ⟨n, d, D', inferInstance, hn, h3f.mapEquiv e, ?_, rfl⟩
  intro x
  rw [outDegree_mapEquiv D e x]
  exact hmin (e.symm x)

/-- Global supremum `c₀` of minimum out-degree ratios over all nonempty finite `3`-free digraphs. -/
noncomputable def outDegreeSup3Free : ℝ :=
  sSup outDegreeRatios3Free

theorem outDegreeSup3Free_le_one : outDegreeSup3Free ≤ 1 :=
  csSup_le ⟨0, zero_mem_outDegreeRatios3Free⟩ fun _ hr => mem_outDegreeRatios3Free_le_one hr

theorem ratio_le_outDegreeSup3Free {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj] (h3f : D.Is3Free) {d : ℕ}
    (hmin : D.HasMinOutDegree d) :
    (d : ℝ) / (Fintype.card V : ℝ) ≤ outDegreeSup3Free :=
  le_csSup bddAbove_outDegreeRatios3Free (ratio_mem_outDegreeRatios3Free D h3f hmin)

/-- Set of injective `k`-tuples `Fin k → Fin N`. -/
def injTuples (k N : ℕ) : Finset (Fin k → Fin N) :=
  Finset.univ.filter Function.Injective

private theorem card_sdiff_image_fin {k N : ℕ} (g : Fin k → Fin N)
    (hg : Function.Injective g) :
    ((Finset.univ : Finset (Fin N)) \ Finset.univ.image g).card = N - k := by
  have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin N)) (Finset.univ.image g)
  rw [Finset.inter_eq_right.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin] at h1
  omega

abbrev snocTuple {k N : ℕ} (g : Fin k → Fin N) (z : Fin N) : Fin (k + 1) → Fin N :=
  Fin.snoc (α := fun _ => Fin N) g z

private theorem sum_injTuples_succ {α : Type*} [AddCommMonoid α] {k N : ℕ}
    (F : (Fin (k + 1) → Fin N) → α) :
    (∑ f ∈ injTuples (k + 1) N, F f) =
      ∑ g ∈ injTuples k N, ∑ z ∈ (Finset.univ : Finset (Fin N)) \ Finset.univ.image g,
        F (snocTuple g z) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun (f : Fin (k + 1) → Fin N) _ => ⟨Fin.init f, f (Fin.last k)⟩) ?_ ?_ ?_ ?_
  · intro f hf
    have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro i j hij
      have : f i.castSucc = f j.castSucc := hij
      exact Fin.castSucc_inj.mp (hinj this)
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      have : f i.castSucc = f (Fin.last k) := hi
      exact Fin.castSucc_ne_last i (hinj this)
  · intro f₁ _ f₂ _ heq
    have h1 : Fin.init f₁ = Fin.init f₂ := congrArg Sigma.fst heq
    have h2 : f₁ (Fin.last k) = f₂ (Fin.last k) := by
      simpa using congrArg Sigma.snd heq
    rw [← Fin.snoc_init_self f₁, ← Fin.snoc_init_self f₂, h1, h2]
  · rintro ⟨g, z⟩ hgz
    obtain ⟨hg, hz⟩ := Finset.mem_sigma.mp hgz
    have hginj : Function.Injective g := (Finset.mem_filter.mp hg).2
    have hz_not : z ∉ Finset.univ.image g := (Finset.mem_sdiff.mp hz).2
    refine ⟨snocTuple g z, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _; rfl
      · intro hij
        dsimp [snocTuple] at hij
        rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact False.elim (hz_not (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, hij.symm⟩))
      · intro hij
        dsimp [snocTuple] at hij
        rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact False.elim (hz_not (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, hij⟩))
      · intro hij
        dsimp [snocTuple] at hij
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
        rw [hginj hij]
    · have h1 : Fin.init (snocTuple g z) = g := by
        ext i
        simp [snocTuple, Fin.init]
      have h2 : snocTuple g z (Fin.last k) = z := by
        simp [snocTuple]
      exact Sigma.ext h1 (heq_of_eq h2)
  · intro f _
    dsimp [snocTuple]
    rw [Fin.snoc_init_self]

private theorem card_injTuples_step (k N : ℕ) :
    (injTuples (k + 1) N).card = (injTuples k N).card * (N - k) := by
  have h1 : (injTuples (k + 1) N).card = ∑ _f ∈ injTuples (k + 1) N, 1 :=
    Finset.card_eq_sum_ones _
  rw [h1, sum_injTuples_succ]
  have hinner : ∀ g ∈ injTuples k N,
      (∑ _z ∈ (Finset.univ : Finset (Fin N)) \ Finset.univ.image g, (1 : ℕ)) = N - k := by
    intro g hg
    rw [← Finset.card_eq_sum_ones]
    exact card_sdiff_image_fin g (Finset.mem_filter.mp hg).2
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]

private theorem card_injTuples_0 (N : ℕ) : (injTuples 0 N).card = 1 := by
  have : injTuples 0 N = Finset.univ := by
    ext f
    simp [injTuples, Function.Injective]
  rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  rfl

private theorem card_injTuples_2 (N : ℕ) : (injTuples 2 N).card = N * (N - 1) := by
  rw [card_injTuples_step 1 N, card_injTuples_step 0 N, card_injTuples_0 N, Nat.sub_zero, one_mul]

private theorem card_injTuples_3 (N : ℕ) : (injTuples 3 N).card = N * (N - 1) * (N - 2) := by
  rw [card_injTuples_step 2 N, card_injTuples_2 N]

private theorem card_injTuples_4 (N : ℕ) :
    (injTuples 4 N).card = N * (N - 1) * (N - 2) * (N - 3) := by
  rw [card_injTuples_step 3 N, card_injTuples_3 N]

/-- Induced `Fin 4 → Fin 4 → Bool` adjacency on a `4`-tuple `f : Fin 4 → Fin N`. -/
def tupleAdj {N : ℕ} (D : Digraph (Fin N)) [DecidableRel D.Adj] (f : Fin 4 → Fin N) :
    Fin 4 → Fin 4 → Bool :=
  fun i j => decide (D.Adj (f i) (f j))

private theorem liftAdj4_perm {N : ℕ} (D : Digraph (Fin N)) [DecidableRel D.Adj]
    (f : Fin 4 → Fin N) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    liftAdj4 (tupleAdj D f) (σ i).val (σ j).val = liftAdj4 (tupleAdj D (f ∘ σ)) i.val j.val := by
  simp [liftAdj4, tupleAdj, (σ i).isLt, (σ j).isLt, i.isLt, j.isLt]

private theorem tupleTerms_perm {N : ℕ} (D : Digraph (Fin N)) [DecidableRel D.Adj]
    (f : Fin 4 → Fin N) (σ : Equiv.Perm (Fin 4)) :
    tupleConstTermNat (liftAdj4 (tupleAdj D f)) (σ 0).val (σ 1).val (σ 2).val (σ 3).val =
      tupleConstTermNat (liftAdj4 (tupleAdj D (f ∘ σ))) 0 1 2 3 ∧
    tupleSlopeTermNat (liftAdj4 (tupleAdj D f)) (σ 0).val (σ 1).val (σ 2).val (σ 3).val =
      tupleSlopeTermNat (liftAdj4 (tupleAdj D (f ∘ σ))) 0 1 2 3 := by
  have heq : ∀ i j : Fin 4,
      liftAdj4 (tupleAdj D f) (σ i).val (σ j).val =
        liftAdj4 (tupleAdj D (f ∘ σ)) i.val j.val := liftAdj4_perm D f σ
  have hpair : ∀ i j : Fin 4,
      pairStateNat (liftAdj4 (tupleAdj D f)) (σ i).val (σ j).val =
        pairStateNat (liftAdj4 (tupleAdj D (f ∘ σ))) i.val j.val := by
    intro i j
    simp [pairStateNat, heq i j, heq j i]
  have hk1 : kIdx9Nat (liftAdj4 (tupleAdj D f)) (σ 0).val (σ 1).val (σ 2).val =
      kIdx9Nat (liftAdj4 (tupleAdj D (f ∘ σ))) 0 1 2 := by
    simpa [kIdx9Nat] using congrArg₂ (fun a b => 3 * a + b) (hpair 0 2) (hpair 1 2)
  have hk2 : kIdx9Nat (liftAdj4 (tupleAdj D f)) (σ 0).val (σ 1).val (σ 3).val =
      kIdx9Nat (liftAdj4 (tupleAdj D (f ∘ σ))) 0 1 3 := by
    simpa [kIdx9Nat] using congrArg₂ (fun a b => 3 * a + b) (hpair 0 3) (hpair 1 3)
  have ht3 : t3Idx27Nat (liftAdj4 (tupleAdj D f)) (σ 0).val (σ 1).val (σ 2).val =
      t3Idx27Nat (liftAdj4 (tupleAdj D (f ∘ σ))) 0 1 2 := by
    have h1 := hpair 0 1; have h2 := hpair 0 2; have h3 := hpair 1 2
    simp only [Fin.val_zero, Fin.val_one] at h1 h2 h3
    change pairStateNat _ (σ 0).val (σ 2).val = pairStateNat _ 0 2 at h2
    change pairStateNat _ (σ 1).val (σ 2).val = pairStateNat _ 1 2 at h3
    unfold t3Idx27Nat
    rw [h1, h2, h3]
  have e01 := heq 0 1; have e03 := heq 0 3; have e12 := heq 1 2; have e10 := heq 1 0
  have e20 := heq 2 0; have e30 := heq 3 0; have e31 := heq 3 1; have e32 := heq 3 2
  have e13 := heq 1 3; have e23 := heq 2 3; have e21 := heq 2 1; have e02 := heq 0 2
  simp only [Fin.val_zero, Fin.val_one] at e01 e03 e12 e10 e20 e30 e31 e32 e13 e23 e21 e02
  change _ = liftAdj4 _ 0 3 at e03; change _ = liftAdj4 _ 1 2 at e12
  change _ = liftAdj4 _ 2 0 at e20; change _ = liftAdj4 _ 3 0 at e30
  change _ = liftAdj4 _ 3 1 at e31; change _ = liftAdj4 _ 3 2 at e32
  change _ = liftAdj4 _ 1 3 at e13; change _ = liftAdj4 _ 2 3 at e23
  change _ = liftAdj4 _ 2 1 at e21; change _ = liftAdj4 _ 0 2 at e02
  refine ⟨?_, ?_⟩
  · unfold tupleConstTermNat
    rw [hk1, hk2, ht3, e01, e03, e12, e10, e20, e30, e31, e32, e13, e23, e21, e02]
  · unfold tupleSlopeTermNat
    rw [ht3, e12, e10, e20, e30, e31, e32, e03, e13, e23, e21]

private theorem sum_injTuples_sym {N : ℕ} (D : Digraph (Fin N)) [DecidableRel D.Adj] :
    (∑ f ∈ injTuples 4 N, (symConstSumNat (liftAdj4 (tupleAdj D f)) : ℝ)) =
      24 * ∑ f ∈ injTuples 4 N, (tupleConstTermNat (liftAdj4 (tupleAdj D f)) 0 1 2 3 : ℝ) ∧
    (∑ f ∈ injTuples 4 N, (symSlopeSumNat (liftAdj4 (tupleAdj D f)) : ℝ)) =
      24 * ∑ f ∈ injTuples 4 N, (tupleSlopeTermNat (liftAdj4 (tupleAdj D f)) 0 1 2 3 : ℝ) := by
  have hperm_bij : ∀ (Φ : (Fin 4 → Fin N) → ℝ) (σ : Equiv.Perm (Fin 4)),
      (∑ f ∈ injTuples 4 N, Φ (f ∘ σ)) = ∑ f ∈ injTuples 4 N, Φ f := by
    intro Φ σ
    refine Finset.sum_bij (fun f _ => f ∘ σ) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro f hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hf).2).comp σ.injective⟩
    · intro f₁ _ f₂ _ heq
      funext i
      have := congrFun heq (σ.symm i)
      simpa using this
    · intro g hg
      refine ⟨g ∘ σ.symm, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ((Finset.mem_filter.mp hg).2).comp σ.symm.injective⟩
      · funext i; simp
  have hcard_perm : (Finset.univ : Finset (Equiv.Perm (Fin 4))).card = 24 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    decide
  refine ⟨?_, ?_⟩
  · have h1 : ∀ f ∈ injTuples 4 N,
        (symConstSumNat (liftAdj4 (tupleAdj D f)) : ℝ) =
          ∑ σ : Equiv.Perm (Fin 4),
            (tupleConstTermNat (liftAdj4 (tupleAdj D (f ∘ σ))) 0 1 2 3 : ℝ) := by
      intro f _
      unfold symConstSumNat
      rw [← sum_univ_perm_fin4_eq_foldl]
      push_cast
      refine Finset.sum_congr rfl fun σ _ => ?_
      exact_mod_cast (tupleTerms_perm D f σ).1
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    simp only [hperm_bij (fun f => (tupleConstTermNat (liftAdj4 (tupleAdj D f)) 0 1 2 3 : ℝ))]
    rw [Finset.sum_const, nsmul_eq_mul, hcard_perm]
    norm_num
  · have h2 : ∀ f ∈ injTuples 4 N,
        (symSlopeSumNat (liftAdj4 (tupleAdj D f)) : ℝ) =
          ∑ σ : Equiv.Perm (Fin 4),
            (tupleSlopeTermNat (liftAdj4 (tupleAdj D (f ∘ σ))) 0 1 2 3 : ℝ) := by
      intro f _
      unfold symSlopeSumNat
      rw [← sum_univ_perm_fin4_eq_foldl]
      push_cast
      refine Finset.sum_congr rfl fun σ _ => ?_
      exact_mod_cast (tupleTerms_perm D f σ).2
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    simp only [hperm_bij (fun f => (tupleSlopeTermNat (liftAdj4 (tupleAdj D f)) 0 1 2 3 : ℝ))]
    rw [Finset.sum_const, nsmul_eq_mul, hcard_perm]
    norm_num

private theorem csVec_sq_le (k : Nat) :
    ((csVec1 k : ℝ) ^ 2 + (csVec2 k : ℝ) ^ 2 + (csVec3 k : ℝ) ^ 2 + (csVec4 k : ℝ) ^ 2) ≤
      (30000000 : ℝ) := by
  have hint : (csVec1 k) ^ 2 + (csVec2 k) ^ 2 + (csVec3 k) ^ 2 + (csVec4 k) ^ 2 ≤ (30000000 : Int) := by
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
    | _ + 9 => simp [csVec1, csVec2, csVec3, csVec4]
  exact_mod_cast hint

private theorem abs_regWeight_le (t : Nat) :
    |(regWeight t : ℝ)| ≤ (50000000 : ℝ) := by
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13
  | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 =>
    norm_num [regWeight]
  | _ + 27 =>
    simp [regWeight]

/-- State of an ordered vertex pair `(u, v)` in `D`: `1` if `u → v`, `2` if `v → u`, `0` otherwise. -/
def vPairState {N : ℕ} (D : Digraph (Fin N)) [DecidableRel D.Adj] (u v : Fin N) : Nat :=
  if D.Adj u v then 1 else if D.Adj v u then 2 else 0

def vKIdx9 {N : ℕ} (D : Digraph (Fin N)) [DecidableRel D.Adj] (u₀ u₁ u₂ : Fin N) : Nat :=
  3 * vPairState D u₀ u₂ + vPairState D u₁ u₂

def vT3Idx27 {N : ℕ} (D : Digraph (Fin N)) [DecidableRel D.Adj] (u₀ u₁ u₂ : Fin N) : Nat :=
  9 * vPairState D u₀ u₁ + 3 * vPairState D u₀ u₂ + vPairState D u₁ u₂

private theorem pairStateNat_liftAdj4_eq {N : ℕ} (D : Digraph (Fin N)) [DecidableRel D.Adj]
    (f : Fin 4 → Fin N) (i j : Fin 4) :
    pairStateNat (liftAdj4 (tupleAdj D f)) i.val j.val = vPairState D (f i) (f j) := by
  simp only [pairStateNat, liftAdj4, tupleAdj, i.isLt, j.isLt, ↓reduceDIte, vPairState]
  by_cases h1 : D.Adj (f i) (f j)
  · simp [h1]
  · by_cases h2 : D.Adj (f j) (f i) <;> simp [h1, h2]

/-- Decomposition of the unsymmetrized 4-tuple combination `Const + c₀ * Slope` on `D`. -/
private theorem unsym_tuple_decomp {N : ℕ} (D : Digraph (Fin N)) [DecidableRel D.Adj]
    (c₀ : ℝ) (f : Fin 4 → Fin N) :
    (tupleConstTermNat (liftAdj4 (tupleAdj D f)) 0 1 2 3 : ℝ) +
      c₀ * (tupleSlopeTermNat (liftAdj4 (tupleAdj D f)) 0 1 2 3 : ℝ) =
    (if D.Adj (f 0) (f 1) then
      let k₁ := vKIdx9 D (f 0) (f 1) (f 2)
      let k₂ := vKIdx9 D (f 0) (f 1) (f 3)
      (csVec1 k₁ : ℝ) * csVec1 k₂ + (csVec2 k₁ : ℝ) * csVec2 k₂ +
        (csVec3 k₁ : ℝ) * csVec3 k₂ + (csVec4 k₁ : ℝ) * csVec4 k₂
     else 0) +
    ((regWeight (vT3Idx27 D (f 0) (f 1) (f 2)) : ℝ) *
      ((if D.Adj (f 0) (f 3) then (1 : ℝ) else 0) - c₀)) +
    (if D.Adj (f 1) (f 2) ∧ D.Adj (f 1) (f 0) ∧ D.Adj (f 2) (f 0) then
      (weightIndT : ℝ) *
        ((if ¬(D.Adj (f 3) (f 0) ∨ D.Adj (f 3) (f 1) ∨ D.Adj (f 3) (f 2)) ∧
             ¬(D.Adj (f 0) (f 3) ∧ D.Adj (f 1) (f 3) ∧ D.Adj (f 2) (f 3))
          then (1 : ℝ) else 0) -
         c₀ * (if ¬(D.Adj (f 3) (f 0) ∨ D.Adj (f 3) (f 1) ∨ D.Adj (f 3) (f 2)) ∧
                  (D.Adj (f 0) (f 3) ∧ D.Adj (f 1) (f 3) ∧ D.Adj (f 2) (f 3))
               then (0 : ℝ) else 1))
     else 0) +
    (if D.Adj (f 1) (f 0) ∧ D.Adj (f 2) (f 0) ∧ ¬ D.Adj (f 1) (f 2) ∧ ¬ D.Adj (f 2) (f 1) then
      (weightIndV : ℝ) *
        ((if ¬(D.Adj (f 3) (f 0) ∨ D.Adj (f 3) (f 1) ∨ D.Adj (f 3) (f 2)) ∧
             ¬(D.Adj (f 0) (f 3) ∧ D.Adj (f 1) (f 3) ∧ D.Adj (f 2) (f 3))
          then (1 : ℝ) else 0) -
         c₀ * (if ¬(D.Adj (f 3) (f 0) ∨ D.Adj (f 3) (f 1) ∨ D.Adj (f 3) (f 2)) ∧
                  (D.Adj (f 0) (f 3) ∧ D.Adj (f 1) (f 3) ∧ D.Adj (f 2) (f 3))
               then (0 : ℝ) else 1))
     else 0) +
    (if D.Adj (f 0) (f 1) ∧ D.Adj (f 0) (f 2) ∧ ¬ D.Adj (f 1) (f 2) ∧ ¬ D.Adj (f 2) (f 1) then
      (weightFork : ℝ)
     else 0) := by
  have hk1 : kIdx9Nat (liftAdj4 (tupleAdj D f)) 0 1 2 = vKIdx9 D (f 0) (f 1) (f 2) := by
    have p02 := pairStateNat_liftAdj4_eq D f 0 2
    have p12 := pairStateNat_liftAdj4_eq D f 1 2
    simpa [kIdx9Nat, vKIdx9] using congrArg₂ (fun a b => 3 * a + b) p02 p12
  have hk2 : kIdx9Nat (liftAdj4 (tupleAdj D f)) 0 1 3 = vKIdx9 D (f 0) (f 1) (f 3) := by
    have p03 := pairStateNat_liftAdj4_eq D f 0 3
    have p13 := pairStateNat_liftAdj4_eq D f 1 3
    simpa [kIdx9Nat, vKIdx9] using congrArg₂ (fun a b => 3 * a + b) p03 p13
  have ht3 : t3Idx27Nat (liftAdj4 (tupleAdj D f)) 0 1 2 = vT3Idx27 D (f 0) (f 1) (f 2) := by
    have p01 := pairStateNat_liftAdj4_eq D f 0 1
    have p02 := pairStateNat_liftAdj4_eq D f 0 2
    have p12 := pairStateNat_liftAdj4_eq D f 1 2
    simp only [Fin.val_zero, Fin.val_one] at p01 p02 p12
    change pairStateNat _ 0 2 = _ at p02
    change pairStateNat _ 1 2 = _ at p12
    unfold t3Idx27Nat vT3Idx27
    rw [p01, p02, p12]
  unfold tupleConstTermNat tupleSlopeTermNat
  rw [hk1, hk2, ht3]
  have hL : ∀ (i j : Fin 4),
      liftAdj4 (tupleAdj D f) i.val j.val = decide (D.Adj (f i) (f j)) := by
    intro i j
    simp [liftAdj4, tupleAdj, i.isLt, j.isLt]
  have e01 := hL 0 1; have e02 := hL 0 2; have e03 := hL 0 3
  have e10 := hL 1 0; have e12 := hL 1 2; have e13 := hL 1 3
  have e20 := hL 2 0; have e21 := hL 2 1; have e23 := hL 2 3
  have e30 := hL 3 0; have e31 := hL 3 1; have e32 := hL 3 2
  simp only [Fin.val_zero, Fin.val_one] at e01 e02 e03 e10 e12 e13 e20 e21 e23 e30 e31 e32
  change liftAdj4 _ 0 2 = _ at e02; change liftAdj4 _ 0 3 = _ at e03
  change liftAdj4 _ 1 2 = _ at e12; change liftAdj4 _ 1 3 = _ at e13
  change liftAdj4 _ 2 0 = _ at e20; change liftAdj4 _ 2 1 = _ at e21; change liftAdj4 _ 2 3 = _ at e23
  change liftAdj4 _ 3 0 = _ at e30; change liftAdj4 _ 3 1 = _ at e31; change liftAdj4 _ 3 2 = _ at e32
  rw [e01, e02, e03, e10, e12, e13, e20, e21, e23, e30, e31, e32]
  push_cast
  have hcs_eq :
      (if decide (D.Adj (f 0) (f 1)) = true then
        (csVec1 (vKIdx9 D (f 0) (f 1) (f 2)) : ℝ) * csVec1 (vKIdx9 D (f 0) (f 1) (f 3)) +
          (csVec2 (vKIdx9 D (f 0) (f 1) (f 2)) : ℝ) * csVec2 (vKIdx9 D (f 0) (f 1) (f 3)) +
          (csVec3 (vKIdx9 D (f 0) (f 1) (f 2)) : ℝ) * csVec3 (vKIdx9 D (f 0) (f 1) (f 3)) +
          (csVec4 (vKIdx9 D (f 0) (f 1) (f 2)) : ℝ) * csVec4 (vKIdx9 D (f 0) (f 1) (f 3))
       else 0) =
      (if D.Adj (f 0) (f 1) then
        let k₁ := vKIdx9 D (f 0) (f 1) (f 2)
        let k₂ := vKIdx9 D (f 0) (f 1) (f 3)
        (csVec1 k₁ : ℝ) * csVec1 k₂ + (csVec2 k₁ : ℝ) * csVec2 k₂ +
          (csVec3 k₁ : ℝ) * csVec3 k₂ + (csVec4 k₁ : ℝ) * csVec4 k₂
       else 0) := by
    by_cases h : D.Adj (f 0) (f 1) <;> simp [h]
  have hreg_eq :
      (if decide (D.Adj (f 0) (f 3)) = true then (regWeight (vT3Idx27 D (f 0) (f 1) (f 2)) : ℝ) else 0) +
        c₀ * (-(regWeight (vT3Idx27 D (f 0) (f 1) (f 2)) : ℝ)) =
      (regWeight (vT3Idx27 D (f 0) (f 1) (f 2)) : ℝ) *
        ((if D.Adj (f 0) (f 3) then (1 : ℝ) else 0) - c₀) := by
    by_cases h : D.Adj (f 0) (f 3) <;> simp [h] <;> ring
  have hind_helper : ∀ (P B A : Prop) [Decidable P] [Decidable B] [Decidable A] (w : ℝ),
      (if decide P = true then
        if decide B = true then (0 : ℝ) else if decide A = true then 0 else w
       else 0) +
      c₀ * (if decide P = true then
              if (!decide B && decide A) = true then (0 : ℝ) else -w
            else 0) =
      (if P then w * ((if ¬B ∧ ¬A then (1 : ℝ) else 0) - c₀ * (if ¬B ∧ A then (0 : ℝ) else 1))
       else 0) := by
    intro P B A _ _ _ w
    by_cases hP : P <;> by_cases hB : B <;> by_cases hA : A <;> simp [hP, hB, hA] <;> ring
  have hdec_and : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      decide (P ∧ Q) = (decide P && decide Q) := by
    intro P Q _ _; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
  have hdec_or : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      decide (P ∨ Q) = (decide P || decide Q) := by
    intro P Q _ _; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
  have hdec_not : ∀ (P : Prop) [Decidable P], decide (¬ P) = !decide P := by
    intro P _; by_cases hP : P <;> simp [hP]
  have hindT_eq := hind_helper
    (D.Adj (f 1) (f 2) ∧ D.Adj (f 1) (f 0) ∧ D.Adj (f 2) (f 0))
    (D.Adj (f 3) (f 0) ∨ D.Adj (f 3) (f 1) ∨ D.Adj (f 3) (f 2))
    (D.Adj (f 0) (f 3) ∧ D.Adj (f 1) (f 3) ∧ D.Adj (f 2) (f 3))
    (weightIndT : ℝ)
  simp only [hdec_and, hdec_or] at hindT_eq
  have hindV_eq := hind_helper
    (D.Adj (f 1) (f 0) ∧ D.Adj (f 2) (f 0) ∧ ¬ D.Adj (f 1) (f 2) ∧ ¬ D.Adj (f 2) (f 1))
    (D.Adj (f 3) (f 0) ∨ D.Adj (f 3) (f 1) ∨ D.Adj (f 3) (f 2))
    (D.Adj (f 0) (f 3) ∧ D.Adj (f 1) (f 3) ∧ D.Adj (f 2) (f 3))
    (weightIndV : ℝ)
  simp only [hdec_and, hdec_or, hdec_not] at hindV_eq
  have hfk_eq :
      (if (decide (D.Adj (f 0) (f 1)) && decide (D.Adj (f 0) (f 2)) &&
           !decide (D.Adj (f 1) (f 2)) && !decide (D.Adj (f 2) (f 1))) = true
       then (weightFork : ℝ) else 0) =
      (if D.Adj (f 0) (f 1) ∧ D.Adj (f 0) (f 2) ∧ ¬ D.Adj (f 1) (f 2) ∧ ¬ D.Adj (f 2) (f 1)
       then (weightFork : ℝ) else 0) := by
    by_cases h1 : D.Adj (f 0) (f 1) <;> by_cases h2 : D.Adj (f 0) (f 2) <;>
    by_cases h3 : D.Adj (f 1) (f 2) <;> by_cases h4 : D.Adj (f 2) (f 1) <;>
    simp [h1, h2, h3, h4]
  simp only [Bool.and_assoc, Bool.or_assoc] at hindT_eq hindV_eq hfk_eq ⊢
  linarith [hcs_eq, hreg_eq, hindT_eq, hindV_eq, hfk_eq]

/-- Off-diagonal square identity: `∑_{x ∈ S} ∑_{y ∈ S \ {x}} φ(x) φ(y) ≥ - ∑_{x ∈ S} φ(x)²`. -/
private theorem sum_offDiag_mul_ge {α : Type*} [DecidableEq α] (S : Finset α) (φ : α → ℝ) :
    -(∑ x ∈ S, (φ x) ^ 2) ≤ ∑ x ∈ S, ∑ y ∈ S \ {x}, φ x * φ y := by
  have hexp : ∀ x ∈ S, (∑ y ∈ S \ {x}, φ x * φ y) = φ x * (∑ y ∈ S, φ y) - (φ x) ^ 2 := by
    intro x hx
    have hsplit : (∑ y ∈ S \ {x}, φ x * φ y) + φ x * φ x = ∑ y ∈ S, φ x * φ y := by
      have := Finset.sum_sdiff_eq_sub (s₁ := ({x} : Finset α)) (s₂ := S)
        (Finset.singleton_subset_iff.mpr hx) (f := fun y => φ x * φ y)
      simp only [Finset.sum_singleton] at this
      linarith
    have hrhs : ∑ y ∈ S, φ x * φ y = φ x * ∑ y ∈ S, φ y := (Finset.mul_sum S φ (φ x)).symm
    have hsq : φ x * φ x = (φ x) ^ 2 := by ring
    linarith
  have hsum : (∑ x ∈ S, ∑ y ∈ S \ {x}, φ x * φ y) = (∑ x ∈ S, φ x) ^ 2 - ∑ x ∈ S, (φ x) ^ 2 := by
    rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  linarith [sq_nonneg (∑ x ∈ S, φ x)]

/-- Lower bound on the Cauchy–Schwarz 4-tuple sum. -/
private theorem sum_cs_ge {N : ℕ} (hN : 4 ≤ N) (D : Digraph (Fin N)) [DecidableRel D.Adj] :
    -(30000000 * ((N : ℝ) * (N - 1 : ℝ) * (N - 2 : ℝ))) ≤
      ∑ f ∈ injTuples 4 N,
        (if D.Adj (f 0) (f 1) then
          let k₁ := vKIdx9 D (f 0) (f 1) (f 2)
          let k₂ := vKIdx9 D (f 0) (f 1) (f 3)
          (csVec1 k₁ : ℝ) * csVec1 k₂ + (csVec2 k₁ : ℝ) * csVec2 k₂ +
            (csVec3 k₁ : ℝ) * csVec3 k₂ + (csVec4 k₁ : ℝ) * csVec4 k₂
         else 0) := by
  rw [sum_injTuples_succ (k := 3), sum_injTuples_succ (k := 2)]
  have hcard2 : ((injTuples 2 N).card : ℝ) = (N : ℝ) * (N - 1 : ℝ) := by
    rw [card_injTuples_2 N, Nat.cast_mul, Nat.cast_sub (by omega)]
    norm_num
  have hinner : ∀ e ∈ injTuples 2 N,
      -(30000000 * (N - 2 : ℝ)) ≤
        ∑ x ∈ (Finset.univ : Finset (Fin N)) \ Finset.univ.image e,
          ∑ y ∈ (Finset.univ : Finset (Fin N)) \ Finset.univ.image (snocTuple e x),
            (if D.Adj (snocTuple (snocTuple e x) y (0 : Fin 4)) (snocTuple (snocTuple e x) y (1 : Fin 4)) then
              let k₁ := vKIdx9 D (snocTuple (snocTuple e x) y (0 : Fin 4))
                (snocTuple (snocTuple e x) y (1 : Fin 4)) (snocTuple (snocTuple e x) y (2 : Fin 4))
              let k₂ := vKIdx9 D (snocTuple (snocTuple e x) y (0 : Fin 4))
                (snocTuple (snocTuple e x) y (1 : Fin 4)) (snocTuple (snocTuple e x) y (3 : Fin 4))
              (csVec1 k₁ : ℝ) * csVec1 k₂ + (csVec2 k₁ : ℝ) * csVec2 k₂ +
                (csVec3 k₁ : ℝ) * csVec3 k₂ + (csVec4 k₁ : ℝ) * csVec4 k₂
             else 0) := by
    intro e he
    let S := (Finset.univ : Finset (Fin N)) \ Finset.univ.image e
    have hScard : (S.card : ℝ) = (N - 2 : ℝ) := by
      have hc := card_sdiff_image_fin e (Finset.mem_filter.mp he).2
      change S.card = N - 2 at hc
      rw [hc, Nat.cast_sub (by omega)]
      norm_num
    have hset_eq : ∀ x ∈ S,
        (Finset.univ : Finset (Fin N)) \ Finset.univ.image (snocTuple e x) = S \ {x} := by
      intro x _
      ext y
      simp only [S, snocTuple, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_singleton]
      constructor
      · intro hnot
        refine ⟨fun ⟨i, hi⟩ => hnot ⟨i.castSucc, by simpa using hi⟩, ?_⟩
        intro hyx
        exact hnot ⟨Fin.last 2, (Fin.snoc_last (α := fun _ => Fin N) x e).trans hyx.symm⟩
      · rintro ⟨hne, hyx⟩ ⟨i, hi⟩
        refine Fin.lastCases (fun hlast => ?_) (fun i' hi' => ?_) i hi
        · simp only [Fin.snoc_last] at hlast
          exact hyx hlast.symm
        · simp only [Fin.snoc_castSucc] at hi'
          exact hne ⟨i', hi'⟩
    have hcoord : ∀ (x y : Fin N),
        snocTuple (snocTuple e x) y (0 : Fin 4) = e 0 ∧
        snocTuple (snocTuple e x) y (1 : Fin 4) = e 1 ∧
        snocTuple (snocTuple e x) y (2 : Fin 4) = x ∧
        snocTuple (snocTuple e x) y (3 : Fin 4) = y := by
      intro x y
      exact ⟨rfl, rfl, rfl, rfl⟩
    by_cases hadj : D.Adj (e 0) (e 1)
    · have hrw : (∑ x ∈ S,
          ∑ y ∈ (Finset.univ : Finset (Fin N)) \ Finset.univ.image (snocTuple e x),
            (if D.Adj (snocTuple (snocTuple e x) y (0 : Fin 4)) (snocTuple (snocTuple e x) y (1 : Fin 4)) then
              let k₁ := vKIdx9 D (snocTuple (snocTuple e x) y (0 : Fin 4))
                (snocTuple (snocTuple e x) y (1 : Fin 4)) (snocTuple (snocTuple e x) y (2 : Fin 4))
              let k₂ := vKIdx9 D (snocTuple (snocTuple e x) y (0 : Fin 4))
                (snocTuple (snocTuple e x) y (1 : Fin 4)) (snocTuple (snocTuple e x) y (3 : Fin 4))
              (csVec1 k₁ : ℝ) * csVec1 k₂ + (csVec2 k₁ : ℝ) * csVec2 k₂ +
                (csVec3 k₁ : ℝ) * csVec3 k₂ + (csVec4 k₁ : ℝ) * csVec4 k₂
             else 0)) =
          (∑ x ∈ S, ∑ y ∈ S \ {x},
            (csVec1 (vKIdx9 D (e 0) (e 1) x) : ℝ) * csVec1 (vKIdx9 D (e 0) (e 1) y)) +
          (∑ x ∈ S, ∑ y ∈ S \ {x},
            (csVec2 (vKIdx9 D (e 0) (e 1) x) : ℝ) * csVec2 (vKIdx9 D (e 0) (e 1) y)) +
          (∑ x ∈ S, ∑ y ∈ S \ {x},
            (csVec3 (vKIdx9 D (e 0) (e 1) x) : ℝ) * csVec3 (vKIdx9 D (e 0) (e 1) y)) +
          (∑ x ∈ S, ∑ y ∈ S \ {x},
            (csVec4 (vKIdx9 D (e 0) (e 1) x) : ℝ) * csVec4 (vKIdx9 D (e 0) (e 1) y)) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [hset_eq x hx]
        refine Finset.sum_congr rfl fun y _ => ?_
        obtain ⟨c0, c1, c2, c3⟩ := hcoord x y
        rw [c0, c1, c2, c3]
        simp [hadj]
      rw [hrw]
      have b1 := sum_offDiag_mul_ge S (fun x => (csVec1 (vKIdx9 D (e 0) (e 1) x) : ℝ))
      have b2 := sum_offDiag_mul_ge S (fun x => (csVec2 (vKIdx9 D (e 0) (e 1) x) : ℝ))
      have b3 := sum_offDiag_mul_ge S (fun x => (csVec3 (vKIdx9 D (e 0) (e 1) x) : ℝ))
      have b4 := sum_offDiag_mul_ge S (fun x => (csVec4 (vKIdx9 D (e 0) (e 1) x) : ℝ))
      have bsum : (∑ x ∈ S,
          ((csVec1 (vKIdx9 D (e 0) (e 1) x) : ℝ) ^ 2 +
           (csVec2 (vKIdx9 D (e 0) (e 1) x) : ℝ) ^ 2 +
           (csVec3 (vKIdx9 D (e 0) (e 1) x) : ℝ) ^ 2 +
           (csVec4 (vKIdx9 D (e 0) (e 1) x) : ℝ) ^ 2)) ≤ 30000000 * (N - 2 : ℝ) := by
        calc _ ≤ ∑ _x ∈ S, (30000000 : ℝ) :=
              Finset.sum_le_sum fun x _ => csVec_sq_le (vKIdx9 D (e 0) (e 1) x)
          _ = S.card * (30000000 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = 30000000 * (N - 2 : ℝ) := by rw [hScard]; ring
      simp only [Finset.sum_add_distrib] at bsum
      linarith
    · have hzero : (∑ x ∈ S,
          ∑ y ∈ (Finset.univ : Finset (Fin N)) \ Finset.univ.image (snocTuple e x),
            (if D.Adj (snocTuple (snocTuple e x) y (0 : Fin 4)) (snocTuple (snocTuple e x) y (1 : Fin 4)) then
              let k₁ := vKIdx9 D (snocTuple (snocTuple e x) y (0 : Fin 4))
                (snocTuple (snocTuple e x) y (1 : Fin 4)) (snocTuple (snocTuple e x) y (2 : Fin 4))
              let k₂ := vKIdx9 D (snocTuple (snocTuple e x) y (0 : Fin 4))
                (snocTuple (snocTuple e x) y (1 : Fin 4)) (snocTuple (snocTuple e x) y (3 : Fin 4))
              (csVec1 k₁ : ℝ) * csVec1 k₂ + (csVec2 k₁ : ℝ) * csVec2 k₂ +
                (csVec3 k₁ : ℝ) * csVec3 k₂ + (csVec4 k₁ : ℝ) * csVec4 k₂
             else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        obtain ⟨c0, c1, _, _⟩ := hcoord x y
        rw [c0, c1]
        simp [hadj]
      rw [hzero]
      have : (0 : ℝ) ≤ N - 2 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
        linarith
      linarith
  calc -(30000000 * ((N : ℝ) * (N - 1 : ℝ) * (N - 2 : ℝ)))
      = -((injTuples 2 N).card * (30000000 * (N - 2 : ℝ))) := by rw [hcard2]; ring
    _ = ∑ _e ∈ injTuples 2 N, -(30000000 * (N - 2 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum hinner

/-- Lower bound on the out-regularity 4-tuple sum. -/
private theorem sum_reg_ge {N d : ℕ} (hN : 4 ≤ N) (D : Digraph (Fin N)) [DecidableRel D.Adj]
    (hreg : D.IsOutRegular d) {c₀ : ℝ} (hc₀_nonneg : 0 ≤ c₀) (hc₀_le : c₀ ≤ 1)
    (hdc₀ : (d : ℝ) ≤ c₀ * (N : ℝ)) :
    -(50000000 * ((N : ℝ) * (N - 1 : ℝ) * (N - 2 : ℝ)) * ((c₀ * (N : ℝ) - (d : ℝ)) + 3)) ≤
      ∑ f ∈ injTuples 4 N,
        (regWeight (vT3Idx27 D (f 0) (f 1) (f 2)) : ℝ) *
          ((if D.Adj (f 0) (f 3) then (1 : ℝ) else 0) - c₀) := by
  rw [sum_injTuples_succ (k := 3)]
  have hcard3 : ((injTuples 3 N).card : ℝ) = (N : ℝ) * (N - 1 : ℝ) * (N - 2 : ℝ) := by
    rw [card_injTuples_3 N, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    norm_num
  have hinner : ∀ g ∈ injTuples 3 N,
      -(50000000 * ((c₀ * (N : ℝ) - (d : ℝ)) + 3)) ≤
        ∑ z ∈ (Finset.univ : Finset (Fin N)) \ Finset.univ.image g,
          (regWeight (vT3Idx27 D (snocTuple g z (0 : Fin 4)) (snocTuple g z (1 : Fin 4))
            (snocTuple g z (2 : Fin 4))) : ℝ) *
            ((if D.Adj (snocTuple g z (0 : Fin 4)) (snocTuple g z (3 : Fin 4)) then (1 : ℝ) else 0) - c₀) := by
    intro g hg
    let Rg := (Finset.univ : Finset (Fin N)) \ Finset.univ.image g
    have hRg : (Rg.card : ℝ) = (N - 3 : ℝ) := by
      have hc := card_sdiff_image_fin g (Finset.mem_filter.mp hg).2
      change Rg.card = N - 3 at hc
      rw [hc, Nat.cast_sub (by omega)]
      norm_num
    have hrw : (∑ z ∈ Rg,
        (regWeight (vT3Idx27 D (snocTuple g z (0 : Fin 4)) (snocTuple g z (1 : Fin 4))
          (snocTuple g z (2 : Fin 4))) : ℝ) *
          ((if D.Adj (snocTuple g z (0 : Fin 4)) (snocTuple g z (3 : Fin 4)) then (1 : ℝ) else 0) - c₀)) =
        (regWeight (vT3Idx27 D (g 0) (g 1) (g 2)) : ℝ) *
          ((∑ z ∈ Rg, if D.Adj (g 0) z then (1 : ℝ) else 0) - c₀ * (N - 3 : ℝ)) := by
      have h1 : ∀ z ∈ Rg,
          (regWeight (vT3Idx27 D (snocTuple g z (0 : Fin 4)) (snocTuple g z (1 : Fin 4))
            (snocTuple g z (2 : Fin 4))) : ℝ) *
            ((if D.Adj (snocTuple g z (0 : Fin 4)) (snocTuple g z (3 : Fin 4)) then (1 : ℝ) else 0) - c₀) =
          (regWeight (vT3Idx27 D (g 0) (g 1) (g 2)) : ℝ) *
            ((if D.Adj (g 0) z then (1 : ℝ) else 0) - c₀) := fun z _ => rfl
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, hRg]
      ring
    rw [hrw]
    let outRg := (Rg.filter (D.Adj (g 0))).card
    have hsum_out : (∑ z ∈ Rg, if D.Adj (g 0) z then (1 : ℝ) else 0) = (outRg : ℝ) := by
      dsimp [outRg]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_out]
    have hout_le : outRg ≤ d := by
      have hsub : Rg.filter (D.Adj (g 0)) ⊆ D.outNeighbors (g 0) := fun z hz =>
        D.mem_outNeighbors.mpr (Finset.mem_filter.mp hz).2
      exact (Finset.card_le_card hsub).trans (hreg (g 0)).le
    have hout_ge : d - 3 ≤ outRg := by
      have heq_f : Rg.filter (D.Adj (g 0)) = D.outNeighbors (g 0) \ Finset.univ.image g := by
        ext z
        simp [Rg, outNeighbors, and_comm]
      dsimp [outRg]
      rw [heq_f]
      have h1 := Finset.card_sdiff_add_card_inter (D.outNeighbors (g 0)) (Finset.univ.image g)
      have h2 : (D.outNeighbors (g 0) ∩ Finset.univ.image g).card ≤ (Finset.univ.image g).card :=
        Finset.card_le_card Finset.inter_subset_right
      have h3 : (Finset.univ.image g).card ≤ 3 := Finset.card_image_le.trans (by simp)
      have h4 : (D.outNeighbors (g 0)).card = d := hreg (g 0)
      omega
    have habs_diff : |(outRg : ℝ) - c₀ * (N - 3 : ℝ)| ≤ (c₀ * (N : ℝ) - (d : ℝ)) + 3 := by
      rw [abs_le]
      have h_ub : (outRg : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hout_le
      have h_lb : (d : ℝ) - 3 ≤ (outRg : ℝ) := by
        by_cases hd3 : 3 ≤ d
        · have : ((d - 3 : ℕ) : ℝ) ≤ (outRg : ℝ) := Nat.cast_le.mpr hout_ge
          rw [Nat.cast_sub hd3] at this
          simpa using this
        · have : (d : ℝ) < 3 := by exact_mod_cast (Nat.lt_of_not_ge hd3)
          have : (0 : ℝ) ≤ (outRg : ℝ) := Nat.cast_nonneg _
          linarith
      constructor <;> linarith
    have hw_abs := abs_regWeight_le (vT3Idx27 D (g 0) (g 1) (g 2))
    have hprod_abs :
        |((regWeight (vT3Idx27 D (g 0) (g 1) (g 2)) : ℝ) *
          ((outRg : ℝ) - c₀ * (N - 3 : ℝ)))| ≤
          50000000 * ((c₀ * (N : ℝ) - (d : ℝ)) + 3) := by
      rw [abs_mul]
      exact mul_le_mul hw_abs habs_diff (abs_nonneg _) (by norm_num)
    linarith [(abs_le.mp hprod_abs).1]
  calc -(50000000 * ((N : ℝ) * (N - 1 : ℝ) * (N - 2 : ℝ)) * ((c₀ * (N : ℝ) - (d : ℝ)) + 3))
      = -((injTuples 3 N).card * (50000000 * ((c₀ * (N : ℝ) - (d : ℝ)) + 3))) := by
          rw [hcard3]; ring
    _ = ∑ _g ∈ injTuples 3 N, -(50000000 * ((c₀ * (N : ℝ) - (d : ℝ)) + 3)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum hinner

/-- Finitary Shen common-outneighborhood inner inequality for any triple `g ∈ injTuples 3 N`
with `g 1 → g 0` and `g 2 → g 0`. -/
private theorem shen_inner_ge {N d : ℕ} (hN : 4 ≤ N) (D : Digraph (Fin N)) [DecidableRel D.Adj]
    (h3f : D.Is3Free) (hreg : D.IsOutRegular d) (hc₀_pos : 0 ≤ outDegreeSup3Free)
    (g : Fin 3 → Fin N) (hg : g ∈ injTuples 3 N)
    (h10 : D.Adj (g 1) (g 0)) (h20 : D.Adj (g 2) (g 0)) :
    -(outDegreeSup3Free * (N : ℝ) - (d : ℝ)) ≤
      ∑ z ∈ (Finset.univ : Finset (Fin N)) \ Finset.univ.image g,
        ((if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
             ¬(D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
          then (1 : ℝ) else 0) -
         outDegreeSup3Free *
          (if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
              (D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
           then (0 : ℝ) else 1)) := by
  let c₀ := outDegreeSup3Free
  let Rg := (Finset.univ : Finset (Fin N)) \ Finset.univ.image g
  have hRg : (Rg.card : ℝ) = (N - 3 : ℝ) := by
    have hc := card_sdiff_image_fin g (Finset.mem_filter.mp hg).2
    change Rg.card = N - 3 at hc
    rw [hc, Nat.cast_sub (by omega)]
    norm_num
  let nonF0 := Rg.filter fun z =>
    ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
    ¬(D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
  let W := Rg.filter fun z =>
    D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z
  have hW_no_back : ∀ z ∈ W, ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) := by
    intro z hz
    obtain ⟨_, h0z, h1z, h2z⟩ := Finset.mem_filter.mp hz
    rintro (hz0 | hz1 | hz2)
    · exact h3f.not_adj_symm h0z hz0
    · exact h3f.not_adj_symm h1z hz1
    · exact h3f.not_adj_symm h2z hz2
  have hterm_rw : ∀ z ∈ Rg,
      ((if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
           ¬(D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
        then (1 : ℝ) else 0) -
       c₀ *
        (if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
            (D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
         then (0 : ℝ) else 1)) =
      (if z ∈ nonF0 then (1 : ℝ) else 0) + c₀ * (if z ∈ W then (1 : ℝ) else 0) - c₀ := by
    intro z hz
    by_cases hback : D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)
    · have hn1 : z ∉ nonF0 := fun hm => (Finset.mem_filter.mp hm).2.1 hback
      have hn2 : z ∉ W := fun hm => hW_no_back z hm hback
      simp [hback, hn1, hn2]
    · by_cases hall : D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z
      · have hn1 : z ∉ nonF0 := fun hm => (Finset.mem_filter.mp hm).2.2 hall
        have hw : z ∈ W := Finset.mem_filter.mpr ⟨hz, hall⟩
        simp [hback, hall, hn1, hw]
      · have hy1 : z ∈ nonF0 := Finset.mem_filter.mpr ⟨hz, hback, hall⟩
        have hn2 : z ∉ W := fun hm => hall (Finset.mem_filter.mp hm).2
        simp [hback, hall, hy1, hn2]
  have hsum_eq :
      (∑ z ∈ Rg,
        ((if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
             ¬(D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
          then (1 : ℝ) else 0) -
         c₀ *
          (if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
              (D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
           then (0 : ℝ) else 1))) =
      (nonF0.card : ℝ) + c₀ * (W.card : ℝ) - c₀ * (N - 3 : ℝ) := by
    rw [Finset.sum_congr rfl hterm_rw, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hRg]
    have c1 : (∑ z ∈ Rg, if z ∈ nonF0 then (1 : ℝ) else 0) = (nonF0.card : ℝ) := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have c2 : (∑ z ∈ Rg, if z ∈ W then (1 : ℝ) else 0) = (W.card : ℝ) := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [c1, c2]
    ring
  rw [hsum_eq]
  -- Show `(d : ℝ) ≤ nonF0.card + c₀ * W.card`
  have hmain : (d : ℝ) ≤ (nonF0.card : ℝ) + c₀ * (W.card : ℝ) := by
    by_cases hW : W.Nonempty
    · obtain ⟨w₀_val, hw₀_mem⟩ := hW
      let PW : Fin N → Prop := fun z => z ∈ W
      have : Nonempty {z : Fin N // PW z} := ⟨⟨w₀_val, hw₀_mem⟩⟩
      let DW := D.induce PW
      obtain ⟨w, _, hw_min⟩ :=
        Finset.exists_min_image (Finset.univ : Finset {z : Fin N // PW z})
          (fun y => DW.outDegree y) Finset.univ_nonempty
      let δW := DW.outDegree w
      have hminDW : DW.HasMinOutDegree δW := fun y => hw_min y (Finset.mem_univ y)
      have hcardW : Fintype.card {z : Fin N // PW z} = W.card := Fintype.card_coe W
      have hδW_le : (δW : ℝ) ≤ c₀ * (W.card : ℝ) := by
        have hrat := ratio_le_outDegreeSup3Free DW (h3f.induce PW) hminDW
        rw [hcardW] at hrat
        have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨w₀_val, hw₀_mem⟩)
        exact (div_le_iff₀ hWpos).mp hrat
      obtain ⟨_, hw0, hw1, hw2⟩ := Finset.mem_filter.mp w.2
      have hsub_w : D.outNeighbors w.1 ⊆
          (DW.outNeighbors w).map ⟨Subtype.val, Subtype.val_injective⟩ ∪ nonF0 := by
        intro z hz
        have hwz : D.Adj w.1 z := D.mem_outNeighbors.mp hz
        have hz_Rg : z ∈ Rg := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          rintro hmem
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
          fin_cases i
          · exact h3f.not_adj_symm hw0 (hi ▸ hwz)
          · exact h3f.not_adj_symm hw1 (hi ▸ hwz)
          · exact h3f.not_adj_symm hw2 (hi ▸ hwz)
        have hno_back : ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) := by
          rintro (hz0 | hz1 | hz2)
          · exact h3f.not_triangle hw0 hwz hz0
          · exact h3f.not_triangle hw1 hwz hz1
          · exact h3f.not_triangle hw2 hwz hz2
        by_cases hall : D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z
        · have hzW : PW z := Finset.mem_filter.mpr ⟨hz_Rg, hall⟩
          exact Finset.mem_union_left _
            (Finset.mem_map.mpr ⟨⟨z, hzW⟩, DW.mem_outNeighbors.mpr hwz, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz_Rg, hno_back, hall⟩)
      have hd_le_nat : d ≤ δW + nonF0.card := by
        calc d = D.outDegree w.1 := (hreg w.1).symm
          _ ≤ ((DW.outNeighbors w).map ⟨Subtype.val, Subtype.val_injective⟩ ∪ nonF0).card :=
              Finset.card_le_card hsub_w
          _ ≤ ((DW.outNeighbors w).map ⟨Subtype.val, Subtype.val_injective⟩).card + nonF0.card :=
              Finset.card_union_le _ _
          _ = δW + nonF0.card := by simp [δW]; rfl
      have hd_le_real : (d : ℝ) ≤ (δW : ℝ) + (nonF0.card : ℝ) := by exact_mod_cast hd_le_nat
      linarith
    · have hW_emp : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
      have hsub_u0 : D.outNeighbors (g 0) ⊆ nonF0 := by
        intro z hz
        have h0z : D.Adj (g 0) z := D.mem_outNeighbors.mp hz
        have hz_Rg : z ∈ Rg := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          rintro hmem
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
          fin_cases i
          · exact D.loopless (g 0) (hi ▸ h0z)
          · exact h3f.not_adj_symm h10 (hi ▸ h0z)
          · exact h3f.not_adj_symm h20 (hi ▸ h0z)
        have hno_back : ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) := by
          rintro (hz0 | hz1 | hz2)
          · exact h3f.not_adj_symm h0z hz0
          · exact h3f.not_triangle h10 h0z hz1
          · exact h3f.not_triangle h20 h0z hz2
        have hnall : ¬(D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z) := by
          intro hall
          have : z ∈ W := Finset.mem_filter.mpr ⟨hz_Rg, hall⟩
          rw [hW_emp] at this
          exact Finset.notMem_empty z this
        exact Finset.mem_filter.mpr ⟨hz_Rg, hno_back, hnall⟩
      have hd_le : d ≤ nonF0.card := by
        rw [← hreg (g 0)]
        exact Finset.card_le_card hsub_u0
      rw [hW_emp]
      simp only [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
      exact Nat.cast_le.mpr hd_le
  linarith

/-- Lower bound on the combined `Ind_T + Ind_V` 4-tuple sum. -/
private theorem sum_indTV_ge {N d : ℕ} (hN : 4 ≤ N) (D : Digraph (Fin N)) [DecidableRel D.Adj]
    (h3f : D.Is3Free) (hreg : D.IsOutRegular d)
    (hc₀_pos : 0 ≤ outDegreeSup3Free) (hdc₀ : (d : ℝ) ≤ outDegreeSup3Free * (N : ℝ)) :
    -(41000000 * ((N : ℝ) * (N - 1 : ℝ) * (N - 2 : ℝ)) * (outDegreeSup3Free * (N : ℝ) - (d : ℝ))) ≤
      ∑ f ∈ injTuples 4 N,
        ((if D.Adj (f 1) (f 2) ∧ D.Adj (f 1) (f 0) ∧ D.Adj (f 2) (f 0) then
          (weightIndT : ℝ) *
            ((if ¬(D.Adj (f 3) (f 0) ∨ D.Adj (f 3) (f 1) ∨ D.Adj (f 3) (f 2)) ∧
                 ¬(D.Adj (f 0) (f 3) ∧ D.Adj (f 1) (f 3) ∧ D.Adj (f 2) (f 3))
              then (1 : ℝ) else 0) -
             outDegreeSup3Free *
              (if ¬(D.Adj (f 3) (f 0) ∨ D.Adj (f 3) (f 1) ∨ D.Adj (f 3) (f 2)) ∧
                  (D.Adj (f 0) (f 3) ∧ D.Adj (f 1) (f 3) ∧ D.Adj (f 2) (f 3))
               then (0 : ℝ) else 1))
         else 0) +
        (if D.Adj (f 1) (f 0) ∧ D.Adj (f 2) (f 0) ∧ ¬ D.Adj (f 1) (f 2) ∧ ¬ D.Adj (f 2) (f 1) then
          (weightIndV : ℝ) *
            ((if ¬(D.Adj (f 3) (f 0) ∨ D.Adj (f 3) (f 1) ∨ D.Adj (f 3) (f 2)) ∧
                 ¬(D.Adj (f 0) (f 3) ∧ D.Adj (f 1) (f 3) ∧ D.Adj (f 2) (f 3))
              then (1 : ℝ) else 0) -
             outDegreeSup3Free *
              (if ¬(D.Adj (f 3) (f 0) ∨ D.Adj (f 3) (f 1) ∨ D.Adj (f 3) (f 2)) ∧
                  (D.Adj (f 0) (f 3) ∧ D.Adj (f 1) (f 3) ∧ D.Adj (f 2) (f 3))
               then (0 : ℝ) else 1))
         else 0)) := by
  rw [sum_injTuples_succ (k := 3)]
  have hcard3 : ((injTuples 3 N).card : ℝ) = (N : ℝ) * (N - 1 : ℝ) * (N - 2 : ℝ) := by
    rw [card_injTuples_3 N, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    norm_num
  have hdiff_nn : 0 ≤ outDegreeSup3Free * (N : ℝ) - (d : ℝ) := by linarith
  have hinner : ∀ g ∈ injTuples 3 N,
      -(41000000 * (outDegreeSup3Free * (N : ℝ) - (d : ℝ))) ≤
        ∑ z ∈ (Finset.univ : Finset (Fin N)) \ Finset.univ.image g,
          ((if D.Adj (g 1) (g 2) ∧ D.Adj (g 1) (g 0) ∧ D.Adj (g 2) (g 0) then
            (weightIndT : ℝ) *
              ((if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
                   ¬(D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
                then (1 : ℝ) else 0) -
               outDegreeSup3Free *
                (if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
                    (D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
                 then (0 : ℝ) else 1))
           else 0) +
          (if D.Adj (g 1) (g 0) ∧ D.Adj (g 2) (g 0) ∧ ¬ D.Adj (g 1) (g 2) ∧ ¬ D.Adj (g 2) (g 1) then
            (weightIndV : ℝ) *
              ((if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
                   ¬(D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
                then (1 : ℝ) else 0) -
               outDegreeSup3Free *
                (if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
                    (D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
                 then (0 : ℝ) else 1))
           else 0)) := by
    intro g hg
    by_cases hT : D.Adj (g 1) (g 2) ∧ D.Adj (g 1) (g 0) ∧ D.Adj (g 2) (g 0)
    · have hrew_z : ∀ z ∈ (Finset.univ : Finset (Fin N)) \ Finset.univ.image g,
          ((if D.Adj (g 1) (g 2) ∧ D.Adj (g 1) (g 0) ∧ D.Adj (g 2) (g 0) then
            (weightIndT : ℝ) *
              ((if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
                   ¬(D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
                then (1 : ℝ) else 0) -
               outDegreeSup3Free *
                (if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
                    (D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
                 then (0 : ℝ) else 1))
           else 0) +
          (if D.Adj (g 1) (g 0) ∧ D.Adj (g 2) (g 0) ∧ ¬ D.Adj (g 1) (g 2) ∧ ¬ D.Adj (g 2) (g 1) then
            (weightIndV : ℝ) *
              ((if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
                   ¬(D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
                then (1 : ℝ) else 0) -
               outDegreeSup3Free *
                (if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
                    (D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
                 then (0 : ℝ) else 1))
           else 0)) =
          (weightIndT : ℝ) *
            ((if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
                 ¬(D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
              then (1 : ℝ) else 0) -
             outDegreeSup3Free *
              (if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
                  (D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
               then (0 : ℝ) else 1)) := fun z _ => by simp [hT]
      rw [Finset.sum_congr rfl hrew_z, ← Finset.mul_sum]
      have hs := shen_inner_ge hN D h3f hreg hc₀_pos g hg hT.2.1 hT.2.2
      have hwT : (0 : ℝ) ≤ (weightIndT : ℝ) ∧ (weightIndT : ℝ) ≤ 41000000 := by
        norm_num [weightIndT]
      nlinarith
    · by_cases hV : D.Adj (g 1) (g 0) ∧ D.Adj (g 2) (g 0) ∧ ¬ D.Adj (g 1) (g 2) ∧ ¬ D.Adj (g 2) (g 1)
      · have hrew_z : ∀ z ∈ (Finset.univ : Finset (Fin N)) \ Finset.univ.image g,
            ((if D.Adj (g 1) (g 2) ∧ D.Adj (g 1) (g 0) ∧ D.Adj (g 2) (g 0) then
              (weightIndT : ℝ) *
                ((if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
                     ¬(D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
                  then (1 : ℝ) else 0) -
                 outDegreeSup3Free *
                  (if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
                      (D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
                   then (0 : ℝ) else 1))
             else 0) +
            (if D.Adj (g 1) (g 0) ∧ D.Adj (g 2) (g 0) ∧ ¬ D.Adj (g 1) (g 2) ∧ ¬ D.Adj (g 2) (g 1) then
              (weightIndV : ℝ) *
                ((if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
                     ¬(D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
                  then (1 : ℝ) else 0) -
                 outDegreeSup3Free *
                  (if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
                      (D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
                   then (0 : ℝ) else 1))
             else 0)) =
            (weightIndV : ℝ) *
              ((if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
                   ¬(D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
                then (1 : ℝ) else 0) -
               outDegreeSup3Free *
                (if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
                    (D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
                 then (0 : ℝ) else 1)) := fun z _ => by simp [hV]
        rw [Finset.sum_congr rfl hrew_z, ← Finset.mul_sum]
        have hs := shen_inner_ge hN D h3f hreg hc₀_pos g hg hV.1 hV.2.1
        have hwV : (0 : ℝ) ≤ (weightIndV : ℝ) ∧ (weightIndV : ℝ) ≤ 41000000 := by
          norm_num [weightIndV]
        nlinarith
      · have hrew_z : ∀ z ∈ (Finset.univ : Finset (Fin N)) \ Finset.univ.image g,
            ((if D.Adj (g 1) (g 2) ∧ D.Adj (g 1) (g 0) ∧ D.Adj (g 2) (g 0) then
              (weightIndT : ℝ) *
                ((if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
                     ¬(D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
                  then (1 : ℝ) else 0) -
                 outDegreeSup3Free *
                  (if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
                      (D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
                   then (0 : ℝ) else 1))
             else 0) +
            (if D.Adj (g 1) (g 0) ∧ D.Adj (g 2) (g 0) ∧ ¬ D.Adj (g 1) (g 2) ∧ ¬ D.Adj (g 2) (g 1) then
              (weightIndV : ℝ) *
                ((if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
                     ¬(D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
                  then (1 : ℝ) else 0) -
                 outDegreeSup3Free *
                  (if ¬(D.Adj z (g 0) ∨ D.Adj z (g 1) ∨ D.Adj z (g 2)) ∧
                      (D.Adj (g 0) z ∧ D.Adj (g 1) z ∧ D.Adj (g 2) z)
                   then (0 : ℝ) else 1))
             else 0)) = 0 := fun z _ => by simp [hT, hV]
        rw [Finset.sum_congr rfl hrew_z, Finset.sum_const_zero]
        nlinarith
  calc -(41000000 * ((N : ℝ) * (N - 1 : ℝ) * (N - 2 : ℝ)) * (outDegreeSup3Free * (N : ℝ) - (d : ℝ)))
      = -((injTuples 3 N).card * (41000000 * (outDegreeSup3Free * (N : ℝ) - (d : ℝ)))) := by
          rw [hcard3]; ring
    _ = ∑ _g ∈ injTuples 3 N, -(41000000 * (outDegreeSup3Free * (N : ℝ) - (d : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum fun g hg => (hinner g hg).trans_eq (by rfl)

/-- Lower bound on the fork 4-tuple sum from `sum_orderedForksAt_lower_bound_6_div_5`. -/
private theorem sum_fork_ge {N d : ℕ} (hN : 4 ≤ N) (D : Digraph (Fin N)) [DecidableRel D.Adj]
    (h3f : D.Is3Free) (hreg : D.IsOutRegular d) (hdense : N ≤ 3 * d + 1) :
    (6 : ℝ) / 5 * (weightFork : ℝ) * ((N : ℝ) * (N - 3 : ℝ) * (3 * (d : ℝ) - (N : ℝ) + 1) ^ 2) ≤
      ∑ f ∈ injTuples 4 N,
        (if D.Adj (f 0) (f 1) ∧ D.Adj (f 0) (f 2) ∧ ¬ D.Adj (f 1) (f 2) ∧ ¬ D.Adj (f 2) (f 1) then
          (weightFork : ℝ)
         else 0) := by
  rw [sum_injTuples_succ (k := 3)]
  have hinner : ∀ g ∈ injTuples 3 N,
      (∑ z ∈ (Finset.univ : Finset (Fin N)) \ Finset.univ.image g,
        (if D.Adj (snocTuple g z (0 : Fin 4)) (snocTuple g z (1 : Fin 4)) ∧
            D.Adj (snocTuple g z (0 : Fin 4)) (snocTuple g z (2 : Fin 4)) ∧
            ¬ D.Adj (snocTuple g z (1 : Fin 4)) (snocTuple g z (2 : Fin 4)) ∧
            ¬ D.Adj (snocTuple g z (2 : Fin 4)) (snocTuple g z (1 : Fin 4))
         then (weightFork : ℝ) else 0)) =
      (if D.Adj (g 0) (g 1) ∧ D.Adj (g 0) (g 2) ∧ ¬ D.Adj (g 1) (g 2) ∧ ¬ D.Adj (g 2) (g 1)
       then (weightFork : ℝ) * (N - 3 : ℝ) else 0) := by
    intro g hg
    have hRg : (((Finset.univ : Finset (Fin N)) \ Finset.univ.image g).card : ℝ) = (N - 3 : ℝ) := by
      rw [card_sdiff_image_fin g (Finset.mem_filter.mp hg).2, Nat.cast_sub (by omega)]
      norm_num
    have h1 : ∀ z ∈ (Finset.univ : Finset (Fin N)) \ Finset.univ.image g,
        (if D.Adj (snocTuple g z (0 : Fin 4)) (snocTuple g z (1 : Fin 4)) ∧
            D.Adj (snocTuple g z (0 : Fin 4)) (snocTuple g z (2 : Fin 4)) ∧
            ¬ D.Adj (snocTuple g z (1 : Fin 4)) (snocTuple g z (2 : Fin 4)) ∧
            ¬ D.Adj (snocTuple g z (2 : Fin 4)) (snocTuple g z (1 : Fin 4))
         then (weightFork : ℝ) else 0) =
        (if D.Adj (g 0) (g 1) ∧ D.Adj (g 0) (g 2) ∧ ¬ D.Adj (g 1) (g 2) ∧ ¬ D.Adj (g 2) (g 1)
         then (weightFork : ℝ) else 0) := fun _ _ => rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hRg]
    by_cases hf : D.Adj (g 0) (g 1) ∧ D.Adj (g 0) (g 2) ∧ ¬ D.Adj (g 1) (g 2) ∧ ¬ D.Adj (g 2) (g 1) <;>
      simp [hf, mul_comm]
  rw [Finset.sum_congr rfl hinner]
  have hcount_forks :
      (∑ g ∈ injTuples 3 N,
        if D.Adj (g 0) (g 1) ∧ D.Adj (g 0) (g 2) ∧ ¬ D.Adj (g 1) (g 2) ∧ ¬ D.Adj (g 2) (g 1)
        then (1 : ℝ) else 0) =
      ∑ u : Fin N, (D.orderedForksAt u : ℝ) := by
    have hbij :
        ((injTuples 3 N).filter fun g =>
          D.Adj (g 0) (g 1) ∧ D.Adj (g 0) (g 2) ∧ ¬ D.Adj (g 1) (g 2) ∧ ¬ D.Adj (g 2) (g 1)).card =
        ∑ u : Fin N, D.orderedForksAt u := by
      unfold orderedForksAt
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun g _ => ⟨g 0, (g 1, g 2)⟩) ?_ ?_ ?_
      · intro g hg
        obtain ⟨hginj, hf⟩ := Finset.mem_filter.mp hg
        have hinj : Function.Injective g := (Finset.mem_filter.mp hginj).2
        refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        exact ⟨hf.1, hf.2.1, fun heq => absurd (hinj heq) (by decide), hf.2.2.1, hf.2.2.2⟩
      · intro g₁ _ g₂ _ heq
        have h0 : g₁ 0 = g₂ 0 := congrArg Sigma.fst heq
        have h12 : (g₁ 1, g₁ 2) = (g₂ 1, g₂ 2) := by simpa using congrArg Sigma.snd heq
        funext i
        fin_cases i
        · exact h0
        · exact congrArg Prod.fst h12
        · exact congrArg Prod.snd h12
      · rintro ⟨u, ⟨x, y⟩⟩ huxy
        obtain ⟨_, hxy⟩ := Finset.mem_sigma.mp huxy
        obtain ⟨_, hux, huy, hxy_ne, hn1, hn2⟩ := Finset.mem_filter.mp hxy
        let g : Fin 3 → Fin N := ![u, x, y]
        have hu_x : u ≠ x := fun heq => D.loopless u (heq ▸ hux)
        have hu_y : u ≠ y := fun heq => D.loopless u (heq ▸ huy)
        refine ⟨g, ?_, by simp [g]⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
          · exact False.elim (hu_x hij)
          · exact False.elim (hu_y hij)
          · exact False.elim (hu_x hij.symm)
          · exact False.elim (hxy_ne hij)
          · exact False.elim (hu_y hij.symm)
          · exact False.elim (hxy_ne hij.symm)
        · simp [g, hux, huy, hn1, hn2]
    have h1 : (∑ g ∈ injTuples 3 N,
        if D.Adj (g 0) (g 1) ∧ D.Adj (g 0) (g 2) ∧ ¬ D.Adj (g 1) (g 2) ∧ ¬ D.Adj (g 2) (g 1)
        then (1 : ℝ) else 0) =
        (((injTuples 3 N).filter fun g =>
          D.Adj (g 0) (g 1) ∧ D.Adj (g 0) (g 2) ∧ ¬ D.Adj (g 1) (g 2) ∧ ¬ D.Adj (g 2) (g 1)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, hbij]
    push_cast
    rfl
  have hrw_const :
      (∑ g ∈ injTuples 3 N,
        if D.Adj (g 0) (g 1) ∧ D.Adj (g 0) (g 2) ∧ ¬ D.Adj (g 1) (g 2) ∧ ¬ D.Adj (g 2) (g 1)
        then (weightFork : ℝ) * (N - 3 : ℝ) else 0) =
      ((weightFork : ℝ) * (N - 3 : ℝ)) *
        ∑ g ∈ injTuples 3 N,
          if D.Adj (g 0) (g 1) ∧ D.Adj (g 0) (g 2) ∧ ¬ D.Adj (g 1) (g 2) ∧ ¬ D.Adj (g 2) (g 1)
          then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hf : D.Adj (g 0) (g 1) ∧ D.Adj (g 0) (g 2) ∧ ¬ D.Adj (g 1) (g 2) ∧ ¬ D.Adj (g 2) (g 1) <;>
      simp [hf]
  rw [hrw_const, hcount_forks]
  have hfk_ge := sum_orderedForksAt_lower_bound_6_div_5 D h3f hreg (by simpa using hdense)
  simp only [Fintype.card_fin] at hfk_ge
  have hwf_nn : (0 : ℝ) ≤ (weightFork : ℝ) * (N - 3 : ℝ) := by
    apply mul_nonneg (by norm_num [weightFork])
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    linarith
  nlinarith

/-- Standalone pure real-algebraic contradiction closing the finitary flag evaluation. -/
private theorem flag_eval_contradiction
    (c₀ NR dR S : ℝ)
    (hc₀_ge : (43299 : ℝ) / 125000 ≤ c₀)
    (hc₀_le : c₀ ≤ 1)
    (hN_ge : (100000000000 : ℝ) ≤ NR)
    (hd_gt : (c₀ - (1 : ℝ) / 10000000000) * NR < dR)
    (hS_ub : 24 * S - (144 : ℝ) / 5 * 1096452 * (3 * c₀ - 1) ^ 2 * (NR * (NR - 1) * (NR - 2) * (NR - 3)) ≤
      -196 * (NR * (NR - 1) * (NR - 2) * (NR - 3)))
    (hS_lb :
      -(30000000 * (NR * (NR - 1) * (NR - 2))) -
      50000000 * (NR * (NR - 1) * (NR - 2)) * ((c₀ * NR - dR) + 3) -
      41000000 * (NR * (NR - 1) * (NR - 2)) * (c₀ * NR - dR) +
      (6 : ℝ) / 5 * 1096452 * (NR * (NR - 3) * (3 * dR - NR + 1) ^ 2) ≤ S) : False := by
  let N3 := NR * (NR - 1) * (NR - 2)
  let M := N3 * (NR - 3)
  have hN3_pos : 0 < N3 := by
    dsimp [N3]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hM_pos : 0 < M := mul_pos hN3_pos (by linarith)
  have hM_eq : NR * (NR - 1) * (NR - 2) * (NR - 3) = M := rfl
  rw [hM_eq] at hS_ub
  have hdiff_lt : c₀ * NR - dR < NR / 10000000000 := by linarith
  have hlin_err :
      30000000 * N3 + 50000000 * N3 * ((c₀ * NR - dR) + 3) + 41000000 * N3 * (c₀ * NR - dR) ≤
        2 * M := by
    dsimp [M]
    have h1 : 30000000 + 50000000 * ((c₀ * NR - dR) + 3) + 41000000 * (c₀ * NR - dR) ≤
        2 * (NR - 3) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hN3_pos.le
    linarith
  have hM_le_N4 : M ≤ NR * (NR - 3) * NR ^ 2 := by
    have h1 : (NR - 1) * (NR - 2) ≤ NR ^ 2 := by nlinarith
    have h2 : 0 ≤ NR * (NR - 3) := mul_nonneg (by linarith) (by linarith)
    calc M = (NR * (NR - 3)) * ((NR - 1) * (NR - 2)) := by dsimp [M, N3]; ring
      _ ≤ (NR * (NR - 3)) * NR ^ 2 := mul_le_mul_of_nonneg_left h1 h2
      _ = NR * (NR - 3) * NR ^ 2 := by ring
  have h3d_ge : (3 * c₀ - 1 - 3 / 10000000000) * NR ≤ 3 * dR - NR + 1 := by linarith
  have h3c_pos : 0 ≤ 3 * c₀ - 1 - 3 / 10000000000 := by linarith
  have hsq1 : ((3 * c₀ - 1 - 3 / 10000000000) * NR) ^ 2 ≤ (3 * dR - NR + 1) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg h3c_pos (by linarith)) h3d_ge 2
  have hsq2 : (3 * c₀ - 1) ^ 2 - 12 / 10000000000 ≤ (3 * c₀ - 1 - 3 / 10000000000) ^ 2 := by
    nlinarith only [hc₀_le]
  have hfork_lb : M * ((3 * c₀ - 1) ^ 2 - 12 / 10000000000) ≤
      NR * (NR - 3) * (3 * dR - NR + 1) ^ 2 := by
    calc M * ((3 * c₀ - 1) ^ 2 - 12 / 10000000000)
        ≤ M * (3 * c₀ - 1 - 3 / 10000000000) ^ 2 := mul_le_mul_of_nonneg_left hsq2 hM_pos.le
      _ ≤ (NR * (NR - 3) * NR ^ 2) * (3 * c₀ - 1 - 3 / 10000000000) ^ 2 :=
          mul_le_mul_of_nonneg_right hM_le_N4 (sq_nonneg _)
      _ = (NR * (NR - 3)) * ((3 * c₀ - 1 - 3 / 10000000000) * NR) ^ 2 := by ring
      _ ≤ NR * (NR - 3) * (3 * dR - NR + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq1 (mul_nonneg (by linarith) (by linarith))
  have hfk_scaled := mul_le_mul_of_nonneg_left hfork_lb (by norm_num : (0 : ℝ) ≤ (6 : ℝ) / 5 * 1096452)
  have hfk_ring :
      ((6 : ℝ) / 5 * 1096452) * (M * ((3 * c₀ - 1) ^ 2 - 12 / 10000000000)) =
        (6 : ℝ) / 5 * 1096452 * (3 * c₀ - 1) ^ 2 * M - ((6 : ℝ) / 5 * 1096452 * 12 / 10000000000) * M := by
    ring
  rw [hfk_ring] at hfk_scaled
  dsimp [N3] at hlin_err
  linarith

/-- Unconditional strict bound `outDegreeSup3Free < 43299 / 125000` (`= 0.346392`). -/
theorem outDegreeSup3Free_lt_43299_div_125000 : outDegreeSup3Free < (43299 : ℝ) / 125000 := by
  by_contra hge
  have hc₀_ge : (43299 : ℝ) / 125000 ≤ outDegreeSup3Free := le_of_not_gt hge
  let c₀ := outDegreeSup3Free
  have hc₀_ge' : (43299 : ℝ) / 125000 ≤ c₀ := hc₀_ge
  have hc₀_le_one : c₀ ≤ 1 := outDegreeSup3Free_le_one
  have hc₀_nonneg : 0 ≤ c₀ := by linarith
  let ε : ℝ := (1 : ℝ) / 10000000000
  have hε_val : ε = (1 : ℝ) / 10000000000 := rfl
  have hlt_sup : c₀ - ε < sSup outDegreeRatios3Free := by
    change outDegreeSup3Free - (1 : ℝ) / 10000000000 < outDegreeSup3Free
    linarith
  obtain ⟨r, hr_mem, hr_gt⟩ := exists_lt_of_lt_csSup ⟨0, zero_mem_outDegreeRatios3Free⟩ hlt_sup
  obtain ⟨n₀, d₀, D₀_raw, instD₀_raw, hn₀_pos, hD₀_3f, hD₀_min, rfl⟩ := hr_mem
  have hd₀_pos : 0 < d₀ := by
    by_contra hd0
    have hd0' : d₀ = 0 := by omega
    rw [hd0'] at hr_gt
    simp only [Nat.cast_zero, zero_div] at hr_gt
    dsimp only [c₀, ε] at *
    linarith
  have hn₀_ge2 : 2 ≤ n₀ := by
    have : Nonempty (Fin n₀) := ⟨⟨0, hn₀_pos⟩⟩
    have hlt := D₀_raw.outDegree_lt_card ⟨0, hn₀_pos⟩
    have hle := hD₀_min ⟨0, hn₀_pos⟩
    simp only [Fintype.card_fin] at hlt
    omega
  obtain ⟨D₀, instD₀, hsub₀, hreg₀⟩ := exists_isOutRegular_subdigraph D₀_raw hD₀_min
  have hD₀'_3f : D₀.Is3Free := by
    rw [is3Free_iff]
    exact ⟨fun u v huv hvu => hD₀_3f.not_adj_symm (hsub₀ u v huv) (hsub₀ v u hvu),
      fun u v w huv hvw hwu => hD₀_3f.not_triangle (hsub₀ u v huv) (hsub₀ v w hvw) (hsub₀ w u hwu)⟩
  obtain ⟨N, d, D, instD, hN_big, h3f, hreg, hratio_grow⟩ :=
    exists_large_outRegular_3Free 100000000000 D₀ hn₀_ge2 hD₀'_3f hreg₀
  have hN_ge : 100000000000 ≤ N := by omega
  have hN4 : 4 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_div_gt : c₀ - ε < (d : ℝ) / (N : ℝ) := lt_of_lt_of_le hr_gt hratio_grow
  have hd_gt : (c₀ - (1 : ℝ) / 10000000000) * (N : ℝ) < (d : ℝ) :=
    (lt_div_iff₀ hN_pos).mp hd_div_gt
  have hd_div_le : (d : ℝ) / (N : ℝ) ≤ c₀ := by
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    have hminD : D.HasMinOutDegree d := fun u => (hreg u).ge
    simpa [c₀, Fintype.card_fin] using ratio_le_outDegreeSup3Free D h3f hminD
  have hdc₀ : (d : ℝ) ≤ c₀ * (N : ℝ) := (div_le_iff₀ hN_pos).mp hd_div_le
  have hdense : N ≤ 3 * d + 1 := by
    have h1 : ((43299 : ℝ) / 125000 - (1 : ℝ) / 10000000000) * (N : ℝ) ≤
        (c₀ - (1 : ℝ) / 10000000000) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hc₀_ge']) hN_pos.le
    have h2 : (N : ℝ) < 3 * (d : ℝ) + 1 := by linarith only [h1, hd_gt, hN_pos]
    exact_mod_cast h2.le
  let M : ℝ := ((injTuples 4 N).card : ℝ)
  have hM_eq : M = (N : ℝ) * (N - 1 : ℝ) * (N - 2 : ℝ) * (N - 3 : ℝ) := by
    dsimp [M]
    rw [card_injTuples_4 N, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  have hN_real_ge : (100000000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
  have hpoint_ub : ∀ f ∈ injTuples 4 N,
      (symConstSumNat (liftAdj4 (tupleAdj D f)) : ℝ) +
        c₀ * (symSlopeSumNat (liftAdj4 (tupleAdj D f)) : ℝ) -
        (144 : ℝ) / 5 * (weightFork : ℝ) * (3 * c₀ - 1) ^ 2 ≤ -196 := by
    intro f _
    have hloop : ∀ i, tupleAdj D f i i = false := fun i =>
      decide_eq_false (D.loopless (f i))
    have hdig : ∀ i j, tupleAdj D f i j = true → tupleAdj D f j i = false := by
      intro i j hij
      exact decide_eq_false (h3f.not_adj_symm (of_decide_eq_true hij))
    have htri : ∀ a b c, tupleAdj D f a b = true → tupleAdj D f b c = true →
        tupleAdj D f c a = false := by
      intro a b c hab hbc
      exact decide_eq_false (h3f.not_triangle (of_decide_eq_true hab) (of_decide_eq_true hbc))
    obtain ⟨hcert_int, hslope_int⟩ := flag_certificate_bound_of_3Free_fin4 (tupleAdj D f) hloop hdig htri
    have hcert_real : (scaledFlagCertHarmonicNat (liftAdj4 (tupleAdj D f)) : ℝ) ≤ -15312500000000 := by
      exact_mod_cast hcert_int
    have hslope_real : (symSlopeSumNat (liftAdj4 (tupleAdj D f)) : ℝ) ≤ 0 := by
      exact_mod_cast hslope_int
    unfold scaledFlagCertHarmonicNat at hcert_real
    push_cast at hcert_real
    have hslope_mono :
        c₀ * (symSlopeSumNat (liftAdj4 (tupleAdj D f)) : ℝ) ≤
          ((43299 : ℝ) / 125000) * (symSlopeSumNat (liftAdj4 (tupleAdj D f)) : ℝ) :=
      mul_le_mul_of_nonpos_right hc₀_ge' hslope_real
    have hfork_mono :
        (3 * ((43299 : ℝ) / 125000) - 1) ^ 2 ≤ (3 * c₀ - 1) ^ 2 := by
      nlinarith
    have hwf_val : (weightFork : ℝ) = 1096452 := by norm_num [weightFork]
    have hfork_scaled :
        (weightFork : ℝ) * 3453207696 ≤ (144 : ℝ) / 5 * (weightFork : ℝ) * (3 * c₀ - 1) ^ 2 * 78125000000 := by
      have hfk_num : (144 : ℝ) / 5 * (3 * ((43299 : ℝ) / 125000) - 1) ^ 2 * 78125000000 = 3453207696 := by
        norm_num
      have h1 := mul_le_mul_of_nonneg_left hfork_mono (by norm_num : (0 : ℝ) ≤ (144 : ℝ) / 5 * 1096452 * 78125000000)
      rw [hwf_val]
      linarith
    linarith
  have hsum_ub :
      (∑ f ∈ injTuples 4 N,
        ((symConstSumNat (liftAdj4 (tupleAdj D f)) : ℝ) +
          c₀ * (symSlopeSumNat (liftAdj4 (tupleAdj D f)) : ℝ) -
          (144 : ℝ) / 5 * (weightFork : ℝ) * (3 * c₀ - 1) ^ 2)) ≤ -196 * M := by
    calc _ ≤ ∑ _f ∈ injTuples 4 N, (-196 : ℝ) := Finset.sum_le_sum hpoint_ub
      _ = -196 * M := by rw [Finset.sum_const, nsmul_eq_mul]; dsimp [M]; ring
  obtain ⟨hsymC, hsymS⟩ := sum_injTuples_sym D
  let S_unsym : ℝ := ∑ f ∈ injTuples 4 N,
    ((tupleConstTermNat (liftAdj4 (tupleAdj D f)) 0 1 2 3 : ℝ) +
      c₀ * (tupleSlopeTermNat (liftAdj4 (tupleAdj D f)) 0 1 2 3 : ℝ))
  have hsum_split :
      (∑ f ∈ injTuples 4 N,
        ((symConstSumNat (liftAdj4 (tupleAdj D f)) : ℝ) +
          c₀ * (symSlopeSumNat (liftAdj4 (tupleAdj D f)) : ℝ) -
          (144 : ℝ) / 5 * (weightFork : ℝ) * (3 * c₀ - 1) ^ 2)) =
      24 * S_unsym - (144 : ℝ) / 5 * (weightFork : ℝ) * (3 * c₀ - 1) ^ 2 * M := by
    have h1 :
        (∑ f ∈ injTuples 4 N,
          ((symConstSumNat (liftAdj4 (tupleAdj D f)) : ℝ) +
            c₀ * (symSlopeSumNat (liftAdj4 (tupleAdj D f)) : ℝ) -
            (144 : ℝ) / 5 * (weightFork : ℝ) * (3 * c₀ - 1) ^ 2)) =
        (∑ f ∈ injTuples 4 N, (symConstSumNat (liftAdj4 (tupleAdj D f)) : ℝ)) +
          c₀ * (∑ f ∈ injTuples 4 N, (symSlopeSumNat (liftAdj4 (tupleAdj D f)) : ℝ)) -
          (144 : ℝ) / 5 * (weightFork : ℝ) * (3 * c₀ - 1) ^ 2 * M := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
      dsimp [M]
      ring
    have h2 :
        S_unsym =
          (∑ f ∈ injTuples 4 N, (tupleConstTermNat (liftAdj4 (tupleAdj D f)) 0 1 2 3 : ℝ)) +
          c₀ * (∑ f ∈ injTuples 4 N, (tupleSlopeTermNat (liftAdj4 (tupleAdj D f)) 0 1 2 3 : ℝ)) := by
      dsimp [S_unsym]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, h2, hsymC, hsymS]
    ring
  have hunsym_lb :
      -(30000000 * ((N : ℝ) * (N - 1 : ℝ) * (N - 2 : ℝ))) -
      50000000 * ((N : ℝ) * (N - 1 : ℝ) * (N - 2 : ℝ)) * ((c₀ * (N : ℝ) - (d : ℝ)) + 3) -
      41000000 * ((N : ℝ) * (N - 1 : ℝ) * (N - 2 : ℝ)) * (c₀ * (N : ℝ) - (d : ℝ)) +
      (6 : ℝ) / 5 * 1096452 * ((N : ℝ) * (N - 3 : ℝ) * (3 * (d : ℝ) - (N : ℝ) + 1) ^ 2) ≤ S_unsym := by
    have hrew : ∀ f ∈ injTuples 4 N,
        (tupleConstTermNat (liftAdj4 (tupleAdj D f)) 0 1 2 3 : ℝ) +
          c₀ * (tupleSlopeTermNat (liftAdj4 (tupleAdj D f)) 0 1 2 3 : ℝ) = _ :=
      fun f _ => unsym_tuple_decomp D c₀ f
    dsimp [S_unsym]
    rw [Finset.sum_congr rfl hrew]
    have b_cs := sum_cs_ge hN4 D
    have b_reg := sum_reg_ge hN4 D hreg hc₀_nonneg hc₀_le_one hdc₀
    have b_ind := sum_indTV_ge hN4 D h3f hreg hc₀_nonneg hdc₀
    have b_fk := sum_fork_ge hN4 D h3f hreg hdense
    have hsplit4 :
        (∑ f ∈ injTuples 4 N,
          ((((if D.Adj (f 0) (f 1) then
              let k₁ := vKIdx9 D (f 0) (f 1) (f 2)
              let k₂ := vKIdx9 D (f 0) (f 1) (f 3)
              (csVec1 k₁ : ℝ) * csVec1 k₂ + (csVec2 k₁ : ℝ) * csVec2 k₂ +
                (csVec3 k₁ : ℝ) * csVec3 k₂ + (csVec4 k₁ : ℝ) * csVec4 k₂
             else 0) +
            (regWeight (vT3Idx27 D (f 0) (f 1) (f 2)) : ℝ) *
              ((if D.Adj (f 0) (f 3) then (1 : ℝ) else 0) - c₀)) +
            (if D.Adj (f 1) (f 2) ∧ D.Adj (f 1) (f 0) ∧ D.Adj (f 2) (f 0) then
              (weightIndT : ℝ) *
                ((if ¬(D.Adj (f 3) (f 0) ∨ D.Adj (f 3) (f 1) ∨ D.Adj (f 3) (f 2)) ∧
                     ¬(D.Adj (f 0) (f 3) ∧ D.Adj (f 1) (f 3) ∧ D.Adj (f 2) (f 3))
                  then (1 : ℝ) else 0) -
                 c₀ * (if ¬(D.Adj (f 3) (f 0) ∨ D.Adj (f 3) (f 1) ∨ D.Adj (f 3) (f 2)) ∧
                          (D.Adj (f 0) (f 3) ∧ D.Adj (f 1) (f 3) ∧ D.Adj (f 2) (f 3))
                       then (0 : ℝ) else 1))
             else 0) +
            (if D.Adj (f 1) (f 0) ∧ D.Adj (f 2) (f 0) ∧ ¬ D.Adj (f 1) (f 2) ∧ ¬ D.Adj (f 2) (f 1) then
              (weightIndV : ℝ) *
                ((if ¬(D.Adj (f 3) (f 0) ∨ D.Adj (f 3) (f 1) ∨ D.Adj (f 3) (f 2)) ∧
                     ¬(D.Adj (f 0) (f 3) ∧ D.Adj (f 1) (f 3) ∧ D.Adj (f 2) (f 3))
                  then (1 : ℝ) else 0) -
                 c₀ * (if ¬(D.Adj (f 3) (f 0) ∨ D.Adj (f 3) (f 1) ∨ D.Adj (f 3) (f 2)) ∧
                          (D.Adj (f 0) (f 3) ∧ D.Adj (f 1) (f 3) ∧ D.Adj (f 2) (f 3))
                       then (0 : ℝ) else 1))
             else 0)) +
            (if D.Adj (f 0) (f 1) ∧ D.Adj (f 0) (f 2) ∧ ¬ D.Adj (f 1) (f 2) ∧ ¬ D.Adj (f 2) (f 1) then
              (weightFork : ℝ)
             else 0))) =
        (∑ f ∈ injTuples 4 N,
          (if D.Adj (f 0) (f 1) then
            let k₁ := vKIdx9 D (f 0) (f 1) (f 2)
            let k₂ := vKIdx9 D (f 0) (f 1) (f 3)
            (csVec1 k₁ : ℝ) * csVec1 k₂ + (csVec2 k₁ : ℝ) * csVec2 k₂ +
              (csVec3 k₁ : ℝ) * csVec3 k₂ + (csVec4 k₁ : ℝ) * csVec4 k₂
           else 0)) +
        (∑ f ∈ injTuples 4 N,
          (regWeight (vT3Idx27 D (f 0) (f 1) (f 2)) : ℝ) *
            ((if D.Adj (f 0) (f 3) then (1 : ℝ) else 0) - c₀)) +
        (∑ f ∈ injTuples 4 N,
          ((if D.Adj (f 1) (f 2) ∧ D.Adj (f 1) (f 0) ∧ D.Adj (f 2) (f 0) then
            (weightIndT : ℝ) *
              ((if ¬(D.Adj (f 3) (f 0) ∨ D.Adj (f 3) (f 1) ∨ D.Adj (f 3) (f 2)) ∧
                   ¬(D.Adj (f 0) (f 3) ∧ D.Adj (f 1) (f 3) ∧ D.Adj (f 2) (f 3))
                then (1 : ℝ) else 0) -
               c₀ * (if ¬(D.Adj (f 3) (f 0) ∨ D.Adj (f 3) (f 1) ∨ D.Adj (f 3) (f 2)) ∧
                        (D.Adj (f 0) (f 3) ∧ D.Adj (f 1) (f 3) ∧ D.Adj (f 2) (f 3))
                     then (0 : ℝ) else 1))
           else 0) +
          (if D.Adj (f 1) (f 0) ∧ D.Adj (f 2) (f 0) ∧ ¬ D.Adj (f 1) (f 2) ∧ ¬ D.Adj (f 2) (f 1) then
            (weightIndV : ℝ) *
              ((if ¬(D.Adj (f 3) (f 0) ∨ D.Adj (f 3) (f 1) ∨ D.Adj (f 3) (f 2)) ∧
                   ¬(D.Adj (f 0) (f 3) ∧ D.Adj (f 1) (f 3) ∧ D.Adj (f 2) (f 3))
                then (1 : ℝ) else 0) -
               c₀ * (if ¬(D.Adj (f 3) (f 0) ∨ D.Adj (f 3) (f 1) ∨ D.Adj (f 3) (f 2)) ∧
                        (D.Adj (f 0) (f 3) ∧ D.Adj (f 1) (f 3) ∧ D.Adj (f 2) (f 3))
                     then (0 : ℝ) else 1))
           else 0))) +
        (∑ f ∈ injTuples 4 N,
          (if D.Adj (f 0) (f 1) ∧ D.Adj (f 0) (f 2) ∧ ¬ D.Adj (f 1) (f 2) ∧ ¬ D.Adj (f 2) (f 1) then
            (weightFork : ℝ)
           else 0)) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => by ring
    rw [hsplit4]
    have hwf_val : (weightFork : ℝ) = 1096452 := by norm_num [weightFork]
    dsimp only [c₀] at *
    rw [hwf_val] at b_fk ⊢
    linarith [b_cs, b_reg, b_ind, b_fk]
  rw [hsum_split, hM_eq] at hsum_ub
  have hwf_val : (weightFork : ℝ) = 1096452 := by norm_num [weightFork]
  rw [hwf_val] at hsum_ub
  exact flag_eval_contradiction c₀ (N : ℝ) (d : ℝ) S_unsym
    hc₀_ge' hc₀_le_one hN_real_ge hd_gt hsum_ub hunsym_lb

/-- **Unconditional Directed-Triangle Out-Degree Theorem (`c₃ = 43299 / 125000 = 0.346392`)**:
every nonempty finite `3`-free digraph `D` contains a vertex of out-degree strictly less than
`(43299 / 125000) |V(D)|`. -/
theorem exists_outDegree_lt_of_is3Free {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj] (h3f : D.Is3Free) :
    ∃ u : V, (D.outDegree u : ℝ) < ((43299 : ℝ) / 125000) * (Fintype.card V : ℝ) := by
  obtain ⟨u, _, hu_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset V) (fun x => D.outDegree x) Finset.univ_nonempty
  let d := D.outDegree u
  have hmin : D.HasMinOutDegree d := fun x => hu_min x (Finset.mem_univ x)
  have hle_sup := ratio_le_outDegreeSup3Free D h3f hmin
  have hlt := lt_of_le_of_lt hle_sup outDegreeSup3Free_lt_43299_div_125000
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact ⟨u, (div_lt_iff₀ hcard_pos).mp hlt⟩

/-- Contrapositive form: if every vertex of a nonempty finite digraph `D` has out-degree at least
`(43299 / 125000) |V(D)|` (i.e. `43299 |V(D)| ≤ 125000 δ⁺(D)`), then `D` contains a directed cycle of
length at most `3`. -/
theorem hasCycleAtMost_3_of_minOutDegree_ge {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj] {r : ℕ} (hmin : D.HasMinOutDegree r)
    (hr : 43299 * Fintype.card V ≤ 125000 * r) :
    D.HasCycleAtMost 3 := by
  by_contra h3f
  obtain ⟨u, hu⟩ := exists_outDegree_lt_of_is3Free D h3f
  have hdeg : (r : ℝ) ≤ (D.outDegree u : ℝ) := Nat.cast_le.mpr (hmin u)
  have hr_real : (43299 : ℝ) * (Fintype.card V : ℝ) ≤ 125000 * (r : ℝ) := by exact_mod_cast hr
  linarith

end FlagAssembly

end Digraph

end TruthMines.Results.CaccettaHaggkvistGirth
