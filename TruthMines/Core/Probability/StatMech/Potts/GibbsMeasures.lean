module

public import TruthMines.Core.Probability.StatMech.Potts.ConstantBoundary
public import TruthMines.Core.Probability.StatMech.Potts.Lattice
public import TruthMines.Core.Probability.StatMech.Potts.UniformConvergence

/-!
# Gibbs measures of the Potts model

-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Filter Topology

variable {V S : Type*} {G : SimpleGraph V} [G.LocallyFinite] [Countable V] [Fintype S]
  [MeasurableSpace S] [MeasurableSingletonClass S] {β : ℝ} {A : Set (V → S)}

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- A finite set can be made into an abelian group such that a given element is `0`. -/
private theorem exists_addCommGroup (i : S) : ∃ _ : AddCommGroup S, (0 : S) = i := by
  have : Nonempty S := ⟨i⟩
  have : NeZero (Fintype.card S) := ⟨Fintype.card_ne_zero⟩
  let e : S ≃ ZMod (Fintype.card S) := Fintype.equivOfCardEq (ZMod.card _).symm
  let e' := e.trans (Equiv.subRight (e i))
  refine ⟨e'.addCommGroup, e'.injective ?_⟩
  let _ := e'.addCommGroup
  exact (e'.apply_symm_apply 0).trans (sub_self (e i)).symm

omit [Countable V] in
theorem continuous_pottsMeasure_real [TopologicalSpace S] [DiscreteTopology S] (β : ℝ)
    (Λ F : Finset V) (A : Set (V → S)) (hA : DependsOn (· ∈ A) (F : Set V)) :
    Continuous fun η ↦ (pottsMeasure G Λ β η).real A := by
  classical
  exact continuous_of_dependsOn (dependsOn_pottsMeasure_real Λ F β (measurableSet_of_local hA) hA)

/-- **The Potts model has a Gibbs measure in infinite volume.** -/
theorem exists_isGibbsMeasure_potts [Nonempty S] (G : SimpleGraph V) [G.LocallyFinite] (β : ℝ) :
    ∃ μ : Measure (V → S), IsGibbsMeasure (fun Λ η ↦ pottsMeasure G Λ β η) μ := by
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  exact (isSpecification_pottsMeasure β).exists_isGibbsMeasure (continuous_pottsMeasure_real β)

omit [Countable V] [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem dependsOn_spin (x : V) (j : S) :
    DependsOn (· ∈ {σ : V → S | σ x = j}) (({x} : Finset V) : Set V) := fun σ σ' h ↦ by
  simp [h x (by simp)]

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem eq_zero_of_add_eq_sub [Nontrivial S] {M : ℝ}
    (h : 1 / (Fintype.card S : ℝ) + M = 1 / Fintype.card S - M / (Fintype.card S - 1)) : M = 0 := by
  have hq : (1 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.one_lt_card (α := S)
  have hq' : (Fintype.card S : ℝ) - 1 ≠ 0 := by linarith
  have h' : M * (Fintype.card S * Fintype.card S) = 0 := by
    field_simp at h
    linear_combination h
  exact (mul_eq_zero.1 h').resolve_right (by positivity)

/-- **Uniqueness of the Gibbs measure** (Aizenman, Chayes, Chayes and Newman). -/
theorem existsUnique_isGibbsMeasure_potts_iff [Nontrivial S] (hβ : 0 ≤ β) (i : S) :
    (∃! μ : Measure (V → S), IsGibbsMeasure (fun Λ η ↦ pottsMeasure G Λ β η) μ) ↔
      ∀ x, spontaneousMagnetization G β i x = 0 := by
  constructor
  · rintro ⟨μ, -, hμ⟩ x
    let _ : TopologicalSpace S := ⊥
    have : DiscreteTopology S := ⟨rfl⟩
    have hlim (j : S) := (isSpecification_pottsMeasure β).tendsto_of_unique
      (continuous_pottsMeasure_real (G := G) β) hμ (fun _ _ ↦ j) (dependsOn_spin x i)
    obtain ⟨j, hj⟩ := exists_ne i
    have h₁ := tendsto_nhds_unique (hlim i) (tendsto_pottsMeasure hβ i x)
    have h₂ := tendsto_nhds_unique (hlim j) (tendsto_pottsMeasure_of_ne hβ hj x)
    have hM : spontaneousMagnetization G β j x = spontaneousMagnetization G β i x := by
      rw [spontaneousMagnetization_eq hβ, spontaneousMagnetization_eq hβ]
    rw [h₁, hM] at h₂
    exact eq_zero_of_add_eq_sub h₂
  · intro hM
    obtain ⟨_, rfl⟩ := exists_addCommGroup i
    obtain ⟨μ, hμ⟩ := exists_isGibbsMeasure_potts (S := S) G β
    refine ⟨μ, hμ, fun ν hν ↦ IsGibbsMeasure.eq_of_forall_local (isSpecification_pottsMeasure β)
      (fun F A hF _ ↦ ?_) hν hμ⟩
    obtain ⟨c, hc⟩ := exists_forall_eventually_abs_sub_le (G := G) hβ hM hF
    exact ⟨c, fun ε hε ↦ (hc ε hε).exists⟩

/-- **Uniform convergence to the unique Gibbs measure.** If the spontaneous magnetization vanishes,
then the probability of a local event in a finite volume converges to its probability under the
Gibbs measure, uniformly in the boundary condition. -/
theorem tendstoUniformly_pottsMeasure [Nontrivial S] (hβ : 0 ≤ β) {i : S}
    (hM : ∀ x, spontaneousMagnetization G β i x = 0) {μ : Measure (V → S)}
    (hμ : IsGibbsMeasure (fun Λ η ↦ pottsMeasure G Λ β η) μ) {F : Finset V}
    (hA : DependsOn (· ∈ A) (F : Set V)) :
    TendstoUniformly (fun Λ η ↦ (pottsMeasure G Λ β η).real A) (fun _ ↦ μ.real A) atTop := by
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  have hμ' := (existsUnique_isGibbsMeasure_potts_iff hβ i).2 hM
  have h₁ := (isSpecification_pottsMeasure β).tendsto_of_unique (continuous_pottsMeasure_real β)
    (fun ν hν ↦ hμ'.unique hν hμ) (fun _ _ ↦ i) hA
  obtain ⟨_, rfl⟩ := exists_addCommGroup i
  obtain ⟨c, hc⟩ := exists_forall_eventually_abs_sub_le (G := G) hβ hM hA
  have h₂ : Tendsto (fun Λ ↦ (pottsMeasure G Λ β fun _ ↦ (0 : S)).real A) atTop (𝓝 c) :=
    Metric.tendsto_nhds.2 fun ε hε ↦ (hc (ε / 2) (half_pos hε)).mono fun Λ h ↦
      (h _).trans_lt (half_lt_self hε)
  rw [tendsto_nhds_unique h₁ h₂, Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hc (ε / 2) (half_pos hε)] with Λ h η
  rw [dist_comm]
  exact (h η).trans_lt (half_lt_self hε)

/-- **The pure phases.** The measures with the constant boundary condition `i` converge on local
events, and their limit is a Gibbs measure. -/
theorem exists_isGibbsMeasure_potts_tendsto (G : SimpleGraph V) [G.LocallyFinite] (hβ : 0 ≤ β)
    (i : S) : ∃ μ : Measure (V → S), IsGibbsMeasure (fun Λ η ↦ pottsMeasure G Λ β η) μ ∧
      ∀ (F : Finset V) (A : Set (V → S)), DependsOn (· ∈ A) (F : Set V) →
        Tendsto (fun Λ ↦ (pottsMeasure G Λ β fun _ ↦ i).real A) atTop (𝓝 (μ.real A)) := by
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  obtain ⟨μ, hμ, h⟩ := (isSpecification_pottsMeasure β).exists_isGibbsMeasure_tendsto
    (continuous_pottsMeasure_real (G := G) β) (Ultrafilter.of atTop) (Λs := id)
    (Ultrafilter.of_le atTop) fun _ _ ↦ i
  refine ⟨μ, hμ, fun F A hA ↦ ?_⟩
  obtain ⟨_, rfl⟩ := exists_addCommGroup i
  obtain ⟨c, hc⟩ := exists_tendsto_pottsMeasure_zero (G := G) hβ hA
  rwa [tendsto_nhds_unique (h F A hA) (hc.mono_left (Ultrafilter.of_le atTop))]

/-- **Coexistence of phases.** If the spontaneous magnetization is positive at a vertex, then the
Gibbs measures obtained from the constant boundary conditions are pairwise different. -/
theorem exists_injective_isGibbsMeasure_potts [Nontrivial S] (hβ : 0 ≤ β)
    (hM : ∃ (i : S) (x : V), spontaneousMagnetization G β i x ≠ 0) :
    ∃ μ : S → Measure (V → S), Function.Injective μ ∧
      ∀ i, IsGibbsMeasure (fun Λ η ↦ pottsMeasure G Λ β η) (μ i) ∧
        ∀ x, (μ i).real {σ | σ x = i} =
            1 / Fintype.card S + spontaneousMagnetization G β i x ∧
          ∀ j ≠ i, (μ i).real {σ | σ x = j} =
            1 / Fintype.card S - spontaneousMagnetization G β i x / (Fintype.card S - 1) := by
  choose μ hμ h using exists_isGibbsMeasure_potts_tendsto (S := S) G hβ
  have h₁ (i : S) (x : V) := tendsto_nhds_unique (h i _ _ (dependsOn_spin x i))
    (tendsto_pottsMeasure hβ i x)
  have h₂ (i j : S) (hj : j ≠ i) (x : V) := tendsto_nhds_unique (h i _ _ (dependsOn_spin x j))
    (tendsto_pottsMeasure_of_ne hβ hj.symm x)
  refine ⟨μ, fun i j hij ↦ ?_, fun i ↦ ⟨hμ i, fun x ↦ ⟨h₁ i x, fun j hj ↦ h₂ i j hj x⟩⟩⟩
  by_contra hne
  obtain ⟨k, x, hk⟩ := hM
  have h₃ := h₂ j i hne x
  rw [← hij, h₁ i x] at h₃
  have hM (l : S) : spontaneousMagnetization G β l x = spontaneousMagnetization G β k x := by
    rw [spontaneousMagnetization_eq hβ, spontaneousMagnetization_eq hβ]
  rw [hM i, hM j] at h₃
  exact hk (eq_zero_of_add_eq_sub h₃)

/-! ## The integer lattice -/

section Lattice

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- The probability that the cluster of `x` is infinite is invariant under automorphisms. -/
theorem randomClusterTheta_map {p : unitInterval} {q : ℝ} (hq : 1 ≤ q) {ξ : Set (Sym2 V)}
    (hξ : ξ = ∅ ∨ ξ = G.edgeSet) (φ : G ≃g G) (x : V) :
    randomClusterTheta G ξ (φ x) p q = randomClusterTheta G ξ x p q := by
  rw [randomClusterTheta, randomClusterTheta,
    ← infiniteRandomCluster_automorphism hq p hξ φ (measurableSet_infinite_cluster x)]
  congr 1
  ext ω
  have h : cluster G (Sym2.map φ ⁻¹' ω) x = φ ⁻¹' cluster G ω (φ x) :=
    Set.ext fun y ↦ (mem_cluster_map φ).symm
  simp only [Set.mem_ofPred_eq, h]
  exact (Set.infinite_coe_iff.symm.trans
    ((φ.toEquiv.subtypeEquiv fun _ ↦ Iff.rfl).infinite_iff.trans Set.infinite_coe_iff)).symm

variable {ι : Type*} [Fintype ι] [Nontrivial ι] [Nontrivial S]

theorem integerLattice_spontaneousMagnetization_eq_origin (hβ : 0 ≤ β) (i : S) (x : ι → ℤ) :
    spontaneousMagnetization (integerLattice ι) β i x =
      spontaneousMagnetization (integerLattice ι) β i 0 := by
  have hq : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  obtain ⟨φ, hφ⟩ := integerLattice_transitive (0 : ι → ℤ) x
  rw [integerLattice_spontaneousMagnetization_eq hβ, integerLattice_spontaneousMagnetization_eq hβ,
    ← hφ, randomClusterTheta_map hq (.inr rfl)]

/-- On the lattice, the Gibbs measure is unique if and only if the spontaneous magnetization at the
origin vanishes. -/
theorem integerLattice_existsUnique_isGibbsMeasure_iff (hβ : 0 ≤ β) (i : S) :
    (∃! μ : Measure ((ι → ℤ) → S),
      IsGibbsMeasure (fun Λ η ↦ pottsMeasure (integerLattice ι) Λ β η) μ) ↔
        spontaneousMagnetization (integerLattice ι) β i 0 = 0 := by
  rw [existsUnique_isGibbsMeasure_potts_iff hβ i]
  exact ⟨fun h ↦ h 0, fun h x ↦ (integerLattice_spontaneousMagnetization_eq_origin hβ i x).trans h⟩

/-- **Uniqueness at high temperature.** Below the critical inverse temperature, the Potts model on
the lattice has exactly one Gibbs measure. -/
theorem existsUnique_isGibbsMeasure_of_lt (hβ : 0 ≤ β) (h : β < pottsCriticalBeta ι S) :
    ∃! μ : Measure ((ι → ℤ) → S),
      IsGibbsMeasure (fun Λ η ↦ pottsMeasure (integerLattice ι) Λ β η) μ := by
  obtain ⟨i⟩ : Nonempty S := inferInstance
  exact (integerLattice_existsUnique_isGibbsMeasure_iff hβ i).2
    (spontaneousMagnetization_eq_zero_of_lt hβ h i)

/-- **Phase transition at low temperature.** Above the critical inverse temperature, the Potts model
on the lattice has a different Gibbs measure for every spin `i`, in which every vertex prefers the
spin `i`. -/
theorem exists_injective_isGibbsMeasure_of_lt (h : pottsCriticalBeta ι S < β) :
    ∃ μ : S → Measure ((ι → ℤ) → S), Function.Injective μ ∧
      ∀ i, IsGibbsMeasure (fun Λ η ↦ pottsMeasure (integerLattice ι) Λ β η) (μ i) ∧
        ∀ x, ∀ j ≠ i, (μ i).real {σ | σ x = j} < (μ i).real {σ | σ x = i} := by
  have hβ : 0 ≤ β := pottsCriticalBeta_pos.le.trans h.le
  have hM (i : S) := spontaneousMagnetization_pos_of_lt h i
  obtain ⟨i₀⟩ : Nonempty S := inferInstance
  obtain ⟨μ, hinj, hμ⟩ := exists_injective_isGibbsMeasure_potts hβ ⟨i₀, 0, (hM i₀).ne'⟩
  refine ⟨μ, hinj, fun i ↦ ⟨(hμ i).1, fun x j hj ↦ ?_⟩⟩
  rw [((hμ i).2 x).1, ((hμ i).2 x).2 j hj, integerLattice_spontaneousMagnetization_eq_origin hβ]
  have hq : (1 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.one_lt_card (α := S)
  linarith [hM i, div_pos (hM i) (sub_pos.2 hq)]

end Lattice

end TruthMines.Core.Probability.StatMech
