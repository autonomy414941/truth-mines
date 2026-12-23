module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TruthMines.Core.Probability.StatMech.RandomCluster.SpatialMarkov

/-!
# The random-cluster representation of the Potts model

Let `G` be a locally finite graph, `S` a finite set of `q` spin values, `Λ` a finite set of vertices
and `β ≥ 0`. The Potts measure `pottsMeasure G Λ β η` with boundary condition `η` is the law of a
random `σ : V → S` which agrees with `η` off `Λ`. The probability of `σ` is proportional to
`exp (β m(σ))`, where `m(σ)` is the number of edges `{x, y}` meeting `Λ` with `σ x = σ y`. For
`q = 2` this is the Ising model: with spins `±1`, `m(σ)` is `(1 / 2) ∑ σ x σ y` plus a constant, so
the inverse temperature in the usual normalization is `β / 2`.

Let `p = 1 - exp (-β)`. The main result is the formula of Fortuin and Kasteleyn for the constant
boundary condition `i` (`measureReal_pottsMeasure_eq`):

`μ(σ x = i) = 1 / q + (1 - 1 / q) φ(x is joined to the outside of Λ)`.

Here `φ` is the random-cluster measure `wiredCluster G Λ p q` on the edges which meet `Λ`, with all
vertices outside `Λ` identified. They are identified by adding all edges between them to the graph
(`wiredGraph G Λ`).

Proof. We have `exp (β 1[σ x = σ y]) = exp β ((1 - p) + p 1[σ x = σ y])`. The product over the
edges is a sum over sets `s` of open edges. For given `s`, the sum over `σ` runs over the `σ` which
are constant on every open cluster, and equal to `i` on the outside. Their number is `q ^ k`, where
`k` is the number of open clusters contained in `Λ`. The sums are computed directly, and the joint
law of spins and edges is not constructed as a measure.

References: R. B. Potts, *Proc. Cambridge Philos. Soc.* 48 (1952) 106–109; C. M. Fortuin and P. W.
Kasteleyn, *Physica* 57 (1972) 536–564; R. G. Edwards and A. D. Sokal, *Phys. Rev. D* 38 (1988)
2009–2012; G. Grimmett, *The Random-Cluster Model*, Springer, 2006, Section 1.4.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Measure ProbabilityTheory

variable {V S : Type*} {G : SimpleGraph V} {Λ : Finset V} {x : V} {β : ℝ} {i j : S}

/-! ## The graph with the outside identified -/

variable (G) in
/-- The graph `G` with additional edges between all vertices off `Λ`. -/
def wiredGraph (Λ : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x ∉ Λ ∧ y ∉ Λ ∧ x ≠ y)
  symm := ⟨fun _ _ h ↦ h.imp .symm fun h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.elim G.irrefl fun h ↦ h.2.2 rfl⟩

theorem le_wiredGraph (Λ : Finset V) : G ≤ wiredGraph G Λ := fun _ _ h ↦ .inl h

theorem wiredGraph_adj_of_mem (hx : x ∈ Λ) {y : V} : (wiredGraph G Λ).Adj x y ↔ G.Adj x y :=
  ⟨fun h ↦ h.resolve_right fun h ↦ h.1 hx, .inl⟩

theorem wiredGraph_anti {Λ Λ' : Finset V} (h : Λ ⊆ Λ') : wiredGraph G Λ' ≤ wiredGraph G Λ :=
  fun _ _ h' ↦ h'.imp_right fun h' ↦ ⟨fun hx ↦ h'.1 (h hx), fun hy ↦ h'.2.1 (h hy), h'.2.2⟩

/-- A vertex is joined to the outside of `Λ` in `wiredGraph G Λ` exactly if it is in `G`. -/
theorem cluster_wiredGraph_subset_iff (ω : Set (Sym2 V)) (x : V) :
    cluster (wiredGraph G Λ) ω x ⊆ Λ ↔ ¬Escapes G ω Set.univ Λ x := by
  have h₀ : ¬Escapes G ω Set.univ Λ x ↔ cluster G ω x ⊆ Λ := by
    simp only [Escapes, ← mem_cluster_iff, not_exists, not_and', not_not, Set.subset_def,
      Finset.mem_coe]
  rw [h₀]
  refine ⟨fun h y hy ↦ h (SimpleGraph.Reachable.mono (fun a b hab ↦ ?_) hy), fun h ↦ ?_⟩
  · obtain ⟨hab, ho⟩ := openGraph_adj.1 hab
    exact openGraph_adj.2 ⟨.inl hab, ho⟩
  · refine (cluster_subset (self_mem_cluster ω x) fun a _ ha b hab ho ↦ ?_).trans h
    exact mem_cluster_of_adj ha ((wiredGraph_adj_of_mem (h ha)).1 hab) ho

/-! ## Spin configurations constant on clusters -/

open Classical in
/-- The configuration which is `τ` on `Λ` and `η` off `Λ`. -/
noncomputable def extendSpin (Λ : Finset V) (η : V → S) (τ : Λ → S) : V → S :=
  fun x ↦ if h : x ∈ Λ then τ ⟨x, h⟩ else η x

theorem extendSpin_of_mem {η : V → S} {τ : Λ → S} (hx : x ∈ Λ) :
    extendSpin Λ η τ x = τ ⟨x, hx⟩ := dite_eq_left hx

theorem extendSpin_of_notMem {η : V → S} {τ : Λ → S} (hx : x ∉ Λ) :
    extendSpin Λ η τ x = η x := dite_eq_right hx

section Clusters

variable (G) in
/-- The open clusters which are contained in `Λ`. -/
private def innerClusters (Λ : Finset V) (ω : Set (Sym2 V)) : Set (Set V) :=
  {C | C ⊆ Λ ∧ ∃ x ∈ Λ, cluster (wiredGraph G Λ) ω x = C}

private theorem finite_innerClusters (Λ : Finset V) (ω : Set (Sym2 V)) :
    (innerClusters G Λ ω).Finite :=
  (Λ.finite_toSet.image (cluster (wiredGraph G Λ) ω)).subset fun _ h ↦ h.2

/-- A spin configuration which is constant on the open edges is constant on clusters. -/
private theorem eq_of_mem_cluster {H : SimpleGraph V} {ω : Set (Sym2 V)} {σ : V → S}
    (hσ : ∀ x y, H.Adj x y → s(x, y) ∈ ω → σ x = σ y) {x y : V} (h : y ∈ cluster H ω x) :
    σ y = σ x :=
  cluster_subset (S := {y | σ y = σ x}) rfl
    (fun a _ ha b hab ho ↦ (hσ a b hab ho).symm.trans ha) h

variable (G) in
/-- The configurations on `Λ` which are constant on open clusters, with value `i` off `Λ`. -/
private def Compatible (Λ : Finset V) (ω : Set (Sym2 V)) (i : S) (τ : Λ → S) : Prop :=
  ∀ x y, (wiredGraph G Λ).Adj x y → s(x, y) ∈ ω →
    extendSpin Λ (fun _ ↦ i) τ x = extendSpin Λ (fun _ ↦ i) τ y

open Classical in
/-- Compatible configurations are the assignments of a spin to each cluster inside `Λ`. -/
private noncomputable def compatibleEquiv (Λ : Finset V) (ω : Set (Sym2 V)) (i : S) :
    {τ : Λ → S // Compatible G Λ ω i τ} ≃ (innerClusters G Λ ω → S) where
  toFun τ C := τ.1 ⟨C.2.2.choose, C.2.2.choose_spec.1⟩
  invFun f := ⟨fun x ↦ if h : cluster (wiredGraph G Λ) ω x ⊆ Λ then f ⟨_, h, x, x.2, rfl⟩ else i, by
    intro x y hxy ho
    have hc : cluster (wiredGraph G Λ) ω y = cluster (wiredGraph G Λ) ω x :=
      cluster_eq_of_mem (mem_cluster_of_adj (self_mem_cluster ω x) hxy ho)
    have key (z : V) : extendSpin Λ (fun _ ↦ i) (fun x : Λ ↦
        if h : cluster (wiredGraph G Λ) ω x ⊆ Λ then f ⟨_, h, x, x.2, rfl⟩ else i) z =
        if h : cluster (wiredGraph G Λ) ω z ⊆ Λ then
          f ⟨_, h, z, h (self_mem_cluster ω z), rfl⟩ else i := by
      by_cases hz : z ∈ Λ
      · rw [extendSpin_of_mem hz]
      · rw [extendSpin_of_notMem hz, dite_eq_right fun h ↦ hz (h (self_mem_cluster ω z))]
    rw [key, key]
    simp only [hc]⟩
  left_inv τ := by
    ext x
    have hτ := τ.2
    by_cases h : cluster (wiredGraph G Λ) ω x ⊆ Λ
    · simp only [h, dite_true]
      have hC : ∃ y ∈ Λ, cluster (wiredGraph G Λ) ω y = cluster (wiredGraph G Λ) ω x :=
        ⟨x, x.2, rfl⟩
      have hm : hC.choose ∈ cluster (wiredGraph G Λ) ω x := by
        have := self_mem_cluster (G := wiredGraph G Λ) ω hC.choose
        rwa [hC.choose_spec.2] at this
      have := eq_of_mem_cluster hτ hm
      rwa [extendSpin_of_mem hC.choose_spec.1, extendSpin_of_mem x.2] at this
    · simp only [h, dite_false]
      obtain ⟨y, hy, hyΛ⟩ := Set.not_subset.1 h
      have := eq_of_mem_cluster hτ hy
      rwa [extendSpin_of_notMem hyΛ, extendSpin_of_mem x.2] at this
  right_inv f := by
    ext C
    have hC := C.2.2.choose_spec
    have h : cluster (wiredGraph G Λ) ω C.2.2.choose ⊆ Λ := hC.2.symm ▸ C.2.1
    simp only [h, dite_true]
    congr 1
    exact Subtype.ext hC.2

private theorem extendSpin_compatibleEquiv_symm {ω : Set (Sym2 V)} (hx : x ∈ Λ)
    (f : innerClusters G Λ ω → S) (h : cluster (wiredGraph G Λ) ω x ⊆ Λ) :
    extendSpin Λ (fun _ ↦ i) ((compatibleEquiv Λ ω i).symm f).1 x = f ⟨_, h, x, hx, rfl⟩ := by
  rw [extendSpin_of_mem hx]
  simp [compatibleEquiv, h]

private theorem extendSpin_eq_of_not_subset {ω : Set (Sym2 V)} {τ : Λ → S}
    (hτ : Compatible G Λ ω i τ) (h : ¬cluster (wiredGraph G Λ) ω x ⊆ Λ) :
    extendSpin Λ (fun _ ↦ i) τ x = i := by
  obtain ⟨y, hy, hyΛ⟩ := Set.not_subset.1 h
  rw [← eq_of_mem_cluster hτ hy, extendSpin_of_notMem hyΛ]

variable [Fintype S]

open Classical in
/-- The number of compatible configurations. -/
private theorem card_compatible (Λ : Finset V) (ω : Set (Sym2 V)) (i : S) :
    (Finset.univ.filter fun τ : Λ → S ↦ Compatible G Λ ω i τ).card =
      Fintype.card S ^ (innerClusters G Λ ω).ncard := by
  have := (finite_innerClusters (G := G) Λ ω).fintype
  rw [← Fintype.card_subtype, Fintype.card_congr (compatibleEquiv Λ ω i), Fintype.card_fun,
    ← Set.toFinset_card, Set.ncard_eq_toFinset_card']

open Classical in
/-- The number of compatible configurations with spin `j` at a vertex whose cluster is contained in
`Λ` does not depend on `j`. -/
private theorem card_compatible_eq {ω : Set (Sym2 V)} (i j : S) (hx : x ∈ Λ)
    (h : cluster (wiredGraph G Λ) ω x ⊆ Λ) :
    Fintype.card S * (Finset.univ.filter fun τ : Λ → S ↦ Compatible G Λ ω i τ ∧
      extendSpin Λ (fun _ ↦ i) τ x = j).card = Fintype.card S ^ (innerClusters G Λ ω).ncard := by
  have := (finite_innerClusters (G := G) Λ ω).fintype
  let C : innerClusters G Λ ω := ⟨_, h, x, hx, rfl⟩
  have key (k : S) : (Finset.univ.filter fun τ : Λ → S ↦ Compatible G Λ ω i τ ∧
      extendSpin Λ (fun _ ↦ i) τ x = k).card =
      Fintype.card {f : innerClusters G Λ ω → S // f C = k} := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
      ((compatibleEquiv Λ ω i).subtypeEquiv fun τ ↦ ?_))
    obtain ⟨f, rfl⟩ := (compatibleEquiv Λ ω i).symm.surjective τ
    rw [Equiv.apply_symm_apply, extendSpin_compatibleEquiv_symm hx f h]
  have hconst (k : S) : Fintype.card {f : innerClusters G Λ ω → S // f C = k} =
      Fintype.card {f : innerClusters G Λ ω → S // f C = j} :=
    Fintype.card_congr ((Equiv.arrowCongr (.refl _) (Equiv.swap k j)).subtypeEquiv fun f ↦ by
      simp [Equiv.swap_apply_eq_iff])
  have hsum : ∑ k : S, Fintype.card {f : innerClusters G Λ ω → S // f C = k} =
      Fintype.card (innerClusters G Λ ω → S) := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv fun f : innerClusters G Λ ω → S ↦ f C)
  rw [key, ← card_compatible Λ ω i, ← Fintype.card_subtype,
    Fintype.card_congr (compatibleEquiv Λ ω i), ← hsum, Finset.sum_congr rfl fun k _ ↦ hconst k,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]

end Clusters

/-! ## The Potts measure -/

section Potts

variable [G.LocallyFinite]

open Classical in
variable (G) in
/-- The weight `exp (β m)`, where `m` is the number of edges meeting `Λ` whose endpoints have the
same spin. -/
noncomputable def pottsWeight (Λ : Finset V) (β : ℝ) (σ : V → S) : ℝ :=
  Real.exp (β * ((edgesMeeting G Λ).filter fun e ↦ (e.map σ).IsDiag).card)

theorem pottsWeight_pos (Λ : Finset V) (β : ℝ) (σ : V → S) : 0 < pottsWeight G Λ β σ :=
  Real.exp_pos _

variable [Fintype S] [MeasurableSpace S]

open Classical in
variable (G) in
/-- The Potts measure in the finite volume `Λ` with inverse temperature `β` and boundary condition
`η`. -/
noncomputable def pottsMeasure (Λ : Finset V) (β : ℝ) (η : V → S) : Measure (V → S) :=
  ∑ τ : Λ → S, ENNReal.ofReal (pottsWeight G Λ β (extendSpin Λ η τ) /
    ∑ τ' : Λ → S, pottsWeight G Λ β (extendSpin Λ η τ')) • dirac (extendSpin Λ η τ)

open Classical in
/-- The probability of an event under the Potts measure. -/
theorem measureReal_pottsMeasure (Λ : Finset V) (β : ℝ) (η : V → S) {A : Set (V → S)}
    (hA : MeasurableSet A) : (pottsMeasure G Λ β η).real A =
      (∑ τ : Λ → S, A.indicator (pottsWeight G Λ β) (extendSpin Λ η τ)) /
        ∑ τ : Λ → S, pottsWeight G Λ β (extendSpin Λ η τ) := by
  have h₀ (τ : Λ → S) : 0 ≤ pottsWeight G Λ β (extendSpin Λ η τ) /
      ∑ τ' : Λ → S, pottsWeight G Λ β (extendSpin Λ η τ') :=
    div_nonneg (pottsWeight_pos _ _ _).le (Finset.sum_nonneg fun _ _ ↦ (pottsWeight_pos _ _ _).le)
  rw [measureReal_def, pottsMeasure, finsetSum_apply, ENNReal.toReal_sum, Finset.sum_div]
  · refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Measure.smul_apply, dirac_apply' _ hA, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (h₀ τ)]
    by_cases hτ : extendSpin Λ η τ ∈ A <;> simp [Set.indicator, hτ]
  · intro τ _
    rw [Measure.smul_apply, dirac_apply' _ hA, smul_eq_mul]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    by_cases hτ : extendSpin Λ η τ ∈ A <;> simp [Set.indicator, hτ]

/-! ## The Fortuin–Kasteleyn representation -/

/-- The probability `1 - exp (-β)` of the random-cluster model which belongs to the inverse
temperature `β ≥ 0`. -/
noncomputable def bondProbability (β : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (1 - Real.exp (-β))

theorem coe_bondProbability (hβ : 0 ≤ β) : (bondProbability β : ℝ) = 1 - Real.exp (-β) := by
  rw [bondProbability, Set.projIcc_of_mem zero_le_one
    ⟨sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)), by linarith [Real.exp_pos (-β)]⟩]

variable (G) in
/-- The random-cluster measure on the edges which meet `Λ`, with all vertices off `Λ` identified. -/
noncomputable def wiredCluster (Λ : Finset V) (p : unitInterval) (q : ℝ) : Measure (Set (Sym2 V)) :=
  randomCluster (wiredGraph G Λ) (edgesMeeting G Λ) p q (wiredGraph G Λ).edgeSet

omit [Fintype S] [MeasurableSpace S] in
open Classical in
/-- The expansion of the Potts weight as a sum over sets of open edges. -/
private theorem pottsWeight_eq (hβ : 0 ≤ β) (σ : V → S) : pottsWeight G Λ β σ =
    Real.exp β ^ (edgesMeeting G Λ).card * ∑ s ∈ (edgesMeeting G Λ).powerset,
      traceWeight (edgesMeeting G Λ) s (bondProbability β) *
        if ∀ e ∈ s, (e.map σ).IsDiag then 1 else 0 := by
  set E := edgesMeeting G Λ
  set p : ℝ := (bondProbability β : ℝ)
  have hp : Real.exp β * (1 - p) = 1 := by
    rw [show p = _ from coe_bondProbability hβ, sub_sub_cancel, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero]
  have h₁ : pottsWeight G Λ β σ =
      ∏ e ∈ E, Real.exp β * ((if (e.map σ).IsDiag then p else 0) + (1 - p)) := by
    rw [pottsWeight, mul_comm, Real.exp_nat_mul, ← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    split_ifs
    · rw [add_sub_cancel, mul_one]
    · rw [zero_add, hp]
  rw [h₁, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_add]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs := Finset.mem_powerset.1 hs
  have h₂ : traceWeight E s p = (∏ e ∈ s, p) * ∏ e ∈ E \ s, (1 - p) := by
    rw [traceWeight, ← Finset.prod_sdiff hs, mul_comm]
    exact congrArg₂ _ (Finset.prod_congr rfl fun e he ↦ ite_eq_left he)
      (Finset.prod_congr rfl fun e he ↦ ite_eq_right (Finset.mem_sdiff.1 he).2)
  rw [h₂]
  by_cases h : ∀ e ∈ s, (e.map σ).IsDiag
  · rw [ite_eq_left h, mul_one, Finset.prod_congr rfl fun e he ↦ ite_eq_left (h e he)]
  · rw [ite_eq_right h, mul_zero]
    push Not at h
    obtain ⟨e, he, hd⟩ := h
    rw [Finset.prod_eq_zero he (ite_eq_right hd), zero_mul]

omit [Fintype S] [MeasurableSpace S] in
private theorem compatible_merge_iff {s : Finset (Sym2 V)} (hs : s ⊆ edgesMeeting G Λ)
    (τ : Λ → S) :
    Compatible G Λ (merge (edgesMeeting G Λ) s (wiredGraph G Λ).edgeSet) i τ ↔
      ∀ e ∈ s, (e.map (extendSpin Λ (fun _ ↦ i) τ)).IsDiag := by
  constructor
  · intro h e he
    have hE := hs he
    induction e with | _ x y
    exact h x y (.inl (mem_edgesMeeting.1 hE).1) (.inl ⟨hE, he⟩)
  · rintro h x y hxy (⟨-, ho⟩ | ⟨hE, -⟩)
    · exact h _ ho
    · have hout {x y : V} (hxy : (wiredGraph G Λ).Adj x y) (hE : s(x, y) ∉ edgesMeeting G Λ) :
          x ∉ Λ := fun hx ↦
        hE (mem_edgesMeeting.2 ⟨(wiredGraph_adj_of_mem hx).1 hxy, x, hx, by simp⟩)
      rw [extendSpin_of_notMem (hout hxy hE),
        extendSpin_of_notMem (hout hxy.symm (by rwa [Sym2.eq_swap]))]

/-- The number of clusters in the weight of the random-cluster measure and the number of clusters
inside `Λ` differ by a constant. -/
private theorem exists_clusterCount_add_eq (Λ : Finset V) : ∃ a b : ℕ, ∀ s ⊆ edgesMeeting G Λ,
    clusterCount (wiredGraph G Λ) (endpoints (edgesMeeting G Λ))
        (merge (edgesMeeting G Λ) s (wiredGraph G Λ).edgeSet) + a =
      (innerClusters G Λ (merge (edgesMeeting G Λ) s (wiredGraph G Λ).edgeSet)).ncard + b := by
  set E := edgesMeeting G Λ
  set H := wiredGraph G Λ
  -- It suffices to compare with the number of clusters which meet a larger set.
  suffices h : ∃ (T : Set V) (c : ℕ), T.Finite ∧ endpoints E ⊆ T ∧ ∀ s ⊆ E,
      clusterCount H T (merge E s H.edgeSet) =
        (innerClusters G Λ (merge E s H.edgeSet)).ncard + c by
    obtain ⟨T, c, hT, hET, h⟩ := h
    refine ⟨clusterCount H T (H.edgeSet \ E), clusterCount H (endpoints E) (H.edgeSet \ E) + c,
      fun s hs ↦ ?_⟩
    have hm : merge E s H.edgeSet = H.edgeSet \ E ∪ s := by
      ext e
      have := @hs e
      simp only [merge, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff, Finset.mem_coe]
      tauto
    have hE : ∀ e ∈ s, ∀ x ∈ e, x ∈ endpoints E := fun e he x hx ↦ ⟨e, hs he, hx⟩
    have := clusterCount_add_union_eq (G := H) (endpoints_finite E) hT hE
      (fun e he x hx ↦ hET (hE e he x hx)) (H.edgeSet \ E)
    rw [← hm] at this
    have h' := h s hs
    omega
  by_cases hΛ : ∀ y, y ∈ Λ
  · refine ⟨Λ, 0, Λ.finite_toSet, fun y _ ↦ hΛ y, fun s _ ↦ ?_⟩
    rw [clusterCount, add_zero]
    congr 1
    ext C
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨fun y _ ↦ hΛ y, x, hx, h⟩, fun ⟨_, x, hx, h⟩ ↦ ⟨x, hx, h⟩⟩
  · push Not at hΛ
    obtain ⟨y, hy⟩ := hΛ
    refine ⟨insert y (Λ ∪ endpoints E), 1, (Λ.finite_toSet.union (endpoints_finite E)).insert y,
      fun _ h ↦ .inr (.inr h), fun s _ ↦ ?_⟩
    set ω := merge E s H.edgeSet
    have hout {z : V} (h : ¬cluster H ω z ⊆ Λ) : cluster H ω z = cluster H ω y := by
      obtain ⟨w, hw, hwΛ⟩ := Set.not_subset.1 h
      rw [← cluster_eq_of_mem hw]
      by_cases hwy : w = y
      · rw [hwy]
      · have hadj : H.Adj y w := .inr ⟨hy, hwΛ, Ne.symm hwy⟩
        refine cluster_eq_of_mem (mem_cluster_of_adj (self_mem_cluster ω y) hadj (.inr ⟨?_, hadj⟩))
        intro hE
        obtain ⟨-, u, hu, hu'⟩ := mem_edgesMeeting.1 hE
        rcases Sym2.mem_iff.1 hu' with rfl | rfl
        exacts [hy hu, hwΛ hu]
    have himage : cluster H ω '' insert y (Λ ∪ endpoints E) =
        insert (cluster H ω y) (innerClusters G Λ ω) := by
      ext C
      constructor
      · rintro ⟨z, hz, rfl⟩
        by_cases h : cluster H ω z ⊆ Λ
        · exact .inr ⟨h, z, h (self_mem_cluster ω z), rfl⟩
        · exact .inl (hout h)
      · rintro (rfl | ⟨-, z, hz, rfl⟩)
        · exact ⟨y, .inl rfl, rfl⟩
        · exact ⟨z, .inr (.inl hz), rfl⟩
    rw [clusterCount, himage, Set.ncard_insert_of_notMem
      (fun h ↦ hy (h.1 (self_mem_cluster ω y))) (finite_innerClusters Λ ω)]

open Classical in
/-- **The Fortuin–Kasteleyn representation of the Potts model.** For the constant boundary condition
`i`, the spin at `x ∈ Λ` is `i` if `x` is joined to the outside of `Λ` in the random-cluster model
with `p = 1 - exp (-β)`, and otherwise it is uniform. -/
theorem measureReal_pottsMeasure_eq [MeasurableSingletonClass S] (hβ : 0 ≤ β) (i j : S)
    (hx : x ∈ Λ) :
    (pottsMeasure G Λ β fun _ ↦ i).real {σ | σ x = j} =
      (if i = j then 1 else 0) * (wiredCluster G Λ (bondProbability β) (Fintype.card S)).real
        {ω | Escapes G ω Set.univ Λ x} +
      (1 - (wiredCluster G Λ (bondProbability β) (Fintype.card S)).real
        {ω | Escapes G ω Set.univ Λ x}) / Fintype.card S := by
  have hq : 0 < (Fintype.card S : ℝ) := by
    have : Nonempty S := ⟨i⟩
    exact_mod_cast Fintype.card_pos
  set q : ℝ := (Fintype.card S : ℝ)
  set p := bondProbability β
  set E := edgesMeeting G Λ
  set H := wiredGraph G Λ
  set δ : ℝ := if i = j then 1 else 0
  obtain ⟨a, b, hab⟩ := exists_clusterCount_add_eq (G := G) Λ
  -- For each set of open edges, count the compatible configurations.
  have hcount (s : Finset (Sym2 V)) (hs : s ∈ E.powerset) :
      (∑ τ : Λ → S, if ∀ e ∈ s, (e.map (extendSpin Λ (fun _ ↦ i) τ)).IsDiag then (1 : ℝ) else 0) *
        q ^ b = q ^ clusterCount H (endpoints E) (merge E s H.edgeSet) * q ^ a := by
    rw [← pow_add, hab s (Finset.mem_powerset.1 hs), pow_add, Finset.sum_boole]
    congr 1
    simp only [← compatible_merge_iff (Finset.mem_powerset.1 hs)]
    exact (congrArg (Nat.cast (R := ℝ)) (card_compatible Λ (merge E s H.edgeSet) i)).trans
      (Nat.cast_pow _ _)
  have hcount' (s : Finset (Sym2 V)) (hs : s ∈ E.powerset) :
      (∑ τ : Λ → S, if (∀ e ∈ s, (e.map (extendSpin Λ (fun _ ↦ i) τ)).IsDiag) ∧
        extendSpin Λ (fun _ ↦ i) τ x = j then (1 : ℝ) else 0) * q ^ b =
      q ^ clusterCount H (endpoints E) (merge E s H.edgeSet) * q ^ a *
        if Escapes G (merge E s H.edgeSet) Set.univ Λ x then δ else 1 / q := by
    have hsE := Finset.mem_powerset.1 hs
    split_ifs with h
    · have h' := (cluster_wiredGraph_subset_iff (merge E s H.edgeSet) x).not.2 (not_not.2 h)
      rw [← hcount s hs, mul_right_comm]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      by_cases hτ : ∀ e ∈ s, (e.map (extendSpin Λ (fun _ ↦ i) τ)).IsDiag
      · have := extendSpin_eq_of_not_subset ((compatible_merge_iff hsE τ).2 hτ) h'
        rw [this, ite_eq_left hτ, one_mul]
        exact if_congr (and_iff_right hτ) rfl rfl
      · simp [hτ]
    · have h' := (cluster_wiredGraph_subset_iff (merge E s H.edgeSet) x).2 h
      rw [← pow_add, hab s hsE, pow_add, Finset.sum_boole, mul_right_comm]
      congr 1
      simp only [← compatible_merge_iff hsE]
      rw [mul_one_div, eq_div_iff hq.ne', mul_comm]
      exact (Nat.cast_mul _ _).symm.trans ((congrArg (Nat.cast (R := ℝ))
        (card_compatible_eq i j hx h')).trans (Nat.cast_pow _ _))
  have hD : (∑ τ : Λ → S, pottsWeight G Λ β (extendSpin Λ (fun _ ↦ i) τ)) * q ^ b =
      Real.exp β ^ E.card * q ^ a * partitionFunction H E p q H.edgeSet := by
    simp only [pottsWeight_eq hβ]
    rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc, mul_assoc, partitionFunction, Finset.sum_mul,
      Finset.mul_sum (a := q ^ a)]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [← Finset.mul_sum, mul_assoc, hcount s hs, clusterWeight]
    ring
  have hN : (∑ τ : Λ → S, {σ : V → S | σ x = j}.indicator (pottsWeight G Λ β)
        (extendSpin Λ (fun _ ↦ i) τ)) * q ^ b =
      Real.exp β ^ E.card * q ^ a * ∑ s ∈ E.powerset, clusterWeight H E p q H.edgeSet s *
        if Escapes G (merge E s H.edgeSet) Set.univ Λ x then δ else 1 / q := by
    have : ∀ τ : Λ → S, {σ : V → S | σ x = j}.indicator (pottsWeight G Λ β)
        (extendSpin Λ (fun _ ↦ i) τ) = Real.exp β ^ E.card * ∑ s ∈ E.powerset, traceWeight E s p *
          if (∀ e ∈ s, (e.map (extendSpin Λ (fun _ ↦ i) τ)).IsDiag) ∧
            extendSpin Λ (fun _ ↦ i) τ x = j then 1 else 0 := fun τ ↦ by
      by_cases h : extendSpin Λ (fun _ ↦ i) τ x = j
      · rw [Set.indicator_of_mem (by exact h), pottsWeight_eq hβ]
        simp only [h, and_true]
        rfl
      · rw [Set.indicator_of_notMem (by exact h)]
        simp [h]
    simp only [this]
    rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc, mul_assoc, Finset.sum_mul,
      Finset.mul_sum (a := q ^ a)]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [← Finset.mul_sum, mul_assoc, hcount' s hs, clusterWeight]
    ring
  have hm : MeasurableSet {σ : V → S | σ x = j} :=
    (measurable_pi_apply x : Measurable fun σ : V → S ↦ σ x) (measurableSet_singleton j)
  have hZ : 0 < partitionFunction H E p q H.edgeSet := partitionFunction_pos hq
  have hK : 0 < Real.exp β ^ E.card * q ^ a := by positivity
  rw [measureReal_pottsMeasure Λ β _ hm, ← mul_div_mul_right _ _ (pow_pos hq b).ne', hN, hD,
    mul_div_mul_left _ _ hK.ne', wiredCluster,
    measureReal_randomCluster hq (measurableSet_escapes Λ Set.univ x)]
  set W := ∑ s ∈ E.powerset, (boundaryEvent E H.edgeSet
    {ω | Escapes G ω Set.univ Λ x}).indicator (clusterWeight H E p q H.edgeSet) s with hW
  have hsum : ∑ s ∈ E.powerset, clusterWeight H E p q H.edgeSet s *
      (if Escapes G (merge E s H.edgeSet) Set.univ Λ x then δ else 1 / q) =
      δ * W + (partitionFunction H E p q H.edgeSet - W) / q := by
    rw [partitionFunction, hW, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : Escapes G (merge E s H.edgeSet) Set.univ Λ x
    · simp [Set.indicator, boundaryEvent, h, mul_comm]
    · simp [Set.indicator, boundaryEvent, h, div_eq_mul_inv]
  rw [hsum, add_div, mul_div_assoc, div_right_comm, sub_div, div_self hZ.ne']

end Potts

end TruthMines.Core.Probability.StatMech
