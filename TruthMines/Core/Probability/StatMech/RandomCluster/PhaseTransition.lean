module

public import TruthMines.Core.Probability.StatMech.Percolation.HarrisKesten
public import TruthMines.Core.Probability.StatMech.RandomCluster.InfiniteVolume

/-!
# The phase transition of the random-cluster model

Let `G` be a locally finite graph with countably many vertices, and let `q ≥ 1`. For the free and
the wired random-cluster measure, `randomClusterTheta G ξ x p q` is the probability that the open
cluster of `x` is infinite, and `randomClusterCriticalProbability G ξ x q` is the supremum of the
`p` for which it vanishes. It vanishes below the critical probability and is positive above it
(`randomClusterTheta_eq_zero_of_lt`, `randomClusterTheta_pos_of_lt`). Write `p_c⁰(q)` and `p_c¹(q)`
for `ξ = ∅` and `ξ = G.edgeSet`, and `p_c` for the critical probability of Bernoulli percolation.
Then

`p_c ≤ p_c¹(q) ≤ p_c⁰(q) ≤ q p_c / (1 + (q - 1) p_c)`

(`criticalProbability_le_randomCluster`, `randomClusterCriticalProbability_wired_le_free`,
`randomClusterCriticalProbability_le`). On `ℤ^d` with `d ≥ 2` it follows that both critical
probabilities lie strictly between `0` and `1`, and on `ℤ²` that they lie between `1 / 2` and
`q / (q + 1)`, by the Harris–Kesten theorem.

References: M. Aizenman, J. T. Chayes, L. Chayes and C. M. Newman, *J. Stat. Phys.* 50 (1988) 1–40;
G. Grimmett, *The Random-Cluster Model*, Springer, 2006, Theorem 5.5.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory unitInterval

variable {V : Type*} {G : SimpleGraph V} {ξ : Set (Sym2 V)} {x : V} {p p₁ p₂ : I} {q : ℝ}

variable (G) in
/-- The probability that the open cluster of `x` is infinite, for the random-cluster measure in
infinite volume with boundary condition `ξ`. -/
noncomputable def randomClusterTheta (ξ : Set (Sym2 V)) (x : V) (p : I) (q : ℝ) : ℝ :=
  (infiniteRandomCluster G p q ξ).real {ω | (cluster G ω x).Infinite}

variable (G) in
/-- The critical probability `sup {p | θ(p, q) = 0}` of the random-cluster model with boundary
condition `ξ`. -/
noncomputable def randomClusterCriticalProbability (ξ : Set (Sym2 V)) (x : V) (q : ℝ) : ℝ :=
  sSup ((↑) '' {p : I | randomClusterTheta G ξ x p q = 0})

/-- If `θ` vanishes at `p`, then `p` is at most the critical probability. -/
theorem le_randomClusterCriticalProbability (h : randomClusterTheta G ξ x p q = 0) :
    (p : ℝ) ≤ randomClusterCriticalProbability G ξ x q :=
  le_csSup ⟨1, by rintro _ ⟨p, -, rfl⟩; exact p.2.2⟩ ⟨p, h, rfl⟩

theorem randomClusterCriticalProbability_le_of_forall {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ p : I, randomClusterTheta G ξ x p q = 0 → (p : ℝ) ≤ c) :
    randomClusterCriticalProbability G ξ x q ≤ c :=
  Real.sSup_le (by rintro _ ⟨p, hp, rfl⟩; exact h p hp) hc

/-- Above the critical probability there is percolation. -/
theorem randomClusterTheta_pos_of_lt (h : randomClusterCriticalProbability G ξ x q < p) :
    0 < randomClusterTheta G ξ x p q :=
  lt_of_le_of_ne measureReal_nonneg fun h₀ ↦
    (le_randomClusterCriticalProbability h₀.symm).not_gt h

theorem randomClusterCriticalProbability_nonneg (ξ : Set (Sym2 V)) (x : V) (q : ℝ) :
    0 ≤ randomClusterCriticalProbability G ξ x q :=
  Real.sSup_nonneg (by rintro _ ⟨p, -, rfl⟩; exact p.2.1)

theorem criticalProbability_nonneg (x : V) : 0 ≤ criticalProbability G x :=
  Real.sSup_nonneg (by rintro _ ⟨p, -, rfl⟩; exact p.2.1)

variable [Countable V]

/-- For `q = 1` this is the percolation probability. -/
theorem randomClusterTheta_one (hξ : ξ = ∅ ∨ ξ = G.edgeSet) (x : V) (p : I) :
    randomClusterTheta G ξ x p 1 = theta G x p := by
  rw [randomClusterTheta, infiniteRandomCluster_one p hξ, theta]

variable [G.LocallyFinite]

/-- The percolation probability of the random-cluster model is monotone in `p`. -/
theorem randomClusterTheta_mono (hq : 1 ≤ q) (hξ : ξ = ∅ ∨ ξ = G.edgeSet) (x : V) (hp : p₁ ≤ p₂) :
    randomClusterTheta G ξ x p₁ q ≤ randomClusterTheta G ξ x p₂ q :=
  infiniteRandomCluster_le_of_le hp hq le_rfl hξ hξ subset_rfl (measurableSet_infinite_cluster x)
    (isUpperSet_infinite_cluster x)

/-- Below the critical probability there is no percolation. -/
theorem randomClusterTheta_eq_zero_of_lt (hq : 1 ≤ q) (hξ : ξ = ∅ ∨ ξ = G.edgeSet)
    (h : (p : ℝ) < randomClusterCriticalProbability G ξ x q) :
    randomClusterTheta G ξ x p q = 0 := by
  by_contra h₀
  refine h.not_ge (randomClusterCriticalProbability_le_of_forall p.2.1 fun p' hp' ↦ ?_)
  by_contra! hp
  exact h₀ (le_antisymm ((randomClusterTheta_mono hq hξ x (Subtype.coe_le_coe.1 hp.le)).trans_eq
    hp') measureReal_nonneg)

/-- The percolation probability is invariant under automorphisms of the graph. -/
theorem randomClusterTheta_automorphism (hq : 1 ≤ q) (hξ : ξ = ∅ ∨ ξ = G.edgeSet) (φ : G ≃g G)
    (x : V) (p : I) : randomClusterTheta G ξ (φ x) p q = randomClusterTheta G ξ x p q := by
  rw [randomClusterTheta, randomClusterTheta,
    ← infiniteRandomCluster_automorphism hq p hξ φ (measurableSet_infinite_cluster x)]
  congr 1
  ext ω
  have h : cluster G (Sym2.map φ ⁻¹' ω) x = φ ⁻¹' cluster G ω (φ x) :=
    Set.ext fun y ↦ (mem_cluster_map φ).symm
  simp only [Set.mem_ofPred_eq, h]
  exact (Set.infinite_coe_iff.symm.trans
    ((φ.toEquiv.subtypeEquiv fun _ ↦ Iff.rfl).infinite_iff.trans Set.infinite_coe_iff)).symm

theorem randomClusterTheta_free_le_wired (hq : 1 ≤ q) (x : V) (p : I) :
    randomClusterTheta G ∅ x p q ≤ randomClusterTheta G G.edgeSet x p q :=
  infiniteRandomCluster_le_of_le le_rfl hq le_rfl (.inl rfl) (.inr rfl) (Set.empty_subset _)
    (measurableSet_infinite_cluster x) (isUpperSet_infinite_cluster x)

/-- There is less percolation than for independent edges with the same `p`. -/
theorem randomClusterTheta_le_theta (hq : 1 ≤ q) (hξ : ξ = ∅ ∨ ξ = G.edgeSet) (x : V) (p : I) :
    randomClusterTheta G ξ x p q ≤ theta G x p := by
  rw [← randomClusterTheta_one hξ]
  exact infiniteRandomCluster_le_of_le le_rfl le_rfl hq hξ hξ subset_rfl
    (measurableSet_infinite_cluster x) (isUpperSet_infinite_cluster x)

/-- There is more percolation than for independent edges with a parameter `p₁` such that
`p₁ / (1 - p₁) ≤ p / (q (1 - p))`, here without division. -/
theorem theta_le_randomClusterTheta (hq : 1 ≤ q) (hξ : ξ = ∅ ∨ ξ = G.edgeSet) (x : V)
    (hp : p₁ * (1 - p) * q ≤ (1 - p₁) * p) : theta G x p₁ ≤ randomClusterTheta G ξ x p q := by
  rw [← randomClusterTheta_one hξ]
  exact infiniteRandomCluster_le_of_odds_le le_rfl hq (by simpa using hp) hξ hξ subset_rfl
    (measurableSet_infinite_cluster x) (isUpperSet_infinite_cluster x)

/-! ## Bounds for the critical probabilities -/

/-- The critical probability of the random-cluster model is at least that of percolation. -/
theorem criticalProbability_le_randomCluster (hq : 1 ≤ q) (hξ : ξ = ∅ ∨ ξ = G.edgeSet) (x : V) :
    criticalProbability G x ≤ randomClusterCriticalProbability G ξ x q := by
  refine Real.sSup_le ?_ (randomClusterCriticalProbability_nonneg ξ x q)
  rintro _ ⟨p, hp, rfl⟩
  exact le_randomClusterCriticalProbability
    (le_antisymm ((randomClusterTheta_le_theta hq hξ x p).trans_eq hp) measureReal_nonneg)

theorem randomClusterCriticalProbability_wired_le_free (hq : 1 ≤ q) (x : V) :
    randomClusterCriticalProbability G G.edgeSet x q ≤ randomClusterCriticalProbability G ∅ x q :=
  randomClusterCriticalProbability_le_of_forall (randomClusterCriticalProbability_nonneg _ x q)
    fun p hp ↦ le_randomClusterCriticalProbability
      (le_antisymm ((randomClusterTheta_free_le_wired hq x p).trans_eq hp) measureReal_nonneg)

/-- The critical probability of the random-cluster model is at most
`q p_c / (1 + (q - 1) p_c)`, where `p_c` is that of percolation. -/
theorem randomClusterCriticalProbability_le (hq : 1 ≤ q) (hξ : ξ = ∅ ∨ ξ = G.edgeSet) (x : V) :
    randomClusterCriticalProbability G ξ x q ≤
      q * criticalProbability G x / (1 + (q - 1) * criticalProbability G x) := by
  have hc := criticalProbability_nonneg (G := G) x
  have hq' : 0 ≤ q - 1 := sub_nonneg.2 hq
  refine randomClusterCriticalProbability_le_of_forall (by positivity) fun p hp ↦ ?_
  have hp₀ := p.2.1
  have hp₁ : (0 : ℝ) ≤ 1 - p := sub_nonneg.2 p.2.2
  have hd : 0 < p + q * (1 - p) := by nlinarith
  let p' : I := ⟨p / (p + q * (1 - p)), by positivity, (div_le_one hd).2 (by nlinarith)⟩
  have hp' : (p' : ℝ) = p / (p + q * (1 - p)) := rfl
  have h₁ : theta G x p' = 0 := by
    refine le_antisymm ((theta_le_randomClusterTheta hq hξ x ?_).trans_eq hp) measureReal_nonneg
    rw [hp']
    refine le_of_eq ?_
    field_simp
    ring
  have h₂ : p / (p + q * (1 - p)) ≤ criticalProbability G x :=
    le_csSup ⟨1, by rintro _ ⟨p, -, rfl⟩; exact p.2.2⟩ ⟨p', h₁, rfl⟩
  rw [div_le_iff₀ hd] at h₂
  rw [le_div_iff₀ (by positivity)]
  linarith

/-! ## The integer lattice -/

section Lattice

variable {ι : Type*} [Fintype ι]

/-- **Phase transition of the random-cluster model on `ℤ^d`** for `d ≥ 2` and `q ≥ 1`: the critical
probabilities lie strictly between `0` and `1`. -/
theorem integerLattice_randomClusterCriticalProbability_mem_Ioo [Nontrivial ι] (hq : 1 ≤ q)
    {ξ : Set (Sym2 (ι → ℤ))} (hξ : ξ = ∅ ∨ ξ = (integerLattice ι).edgeSet) :
    randomClusterCriticalProbability (integerLattice ι) ξ 0 q ∈ Set.Ioo (0 : ℝ) 1 := by
  have h := latticeCriticalProbability_mem_Icc (ι := ι)
  rw [latticeCriticalProbability] at h
  have hc : 0 < criticalProbability (integerLattice ι) 0 := lt_of_lt_of_le (by positivity) h.1
  refine ⟨hc.trans_le (criticalProbability_le_randomCluster hq hξ 0),
    (randomClusterCriticalProbability_le hq hξ 0).trans_lt ?_⟩
  have hq' : 0 ≤ q - 1 := sub_nonneg.2 hq
  rw [div_lt_one (by positivity)]
  linarith [h.2]

/-- On `ℤ²` the critical probabilities of the random-cluster model with `q ≥ 1` lie between `1 / 2`
and `q / (q + 1)`. -/
theorem integerLattice_two_randomClusterCriticalProbability_mem_Icc (hq : 1 ≤ q)
    {ξ : Set (Sym2 (Fin 2 → ℤ))} (hξ : ξ = ∅ ∨ ξ = (integerLattice (Fin 2)).edgeSet) :
    randomClusterCriticalProbability (integerLattice (Fin 2)) ξ 0 q ∈
      Set.Icc (1 / 2 : ℝ) (q / (q + 1)) := by
  have h := latticeCriticalProbability_two
  rw [latticeCriticalProbability] at h
  refine ⟨h ▸ criticalProbability_le_randomCluster hq hξ 0,
    (randomClusterCriticalProbability_le hq hξ 0).trans_eq ?_⟩
  rw [h]
  field_simp
  ring

end Lattice

end TruthMines.Core.Probability.StatMech
