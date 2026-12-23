module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TruthMines.Core.Probability.StatMech.Percolation.PlanarDuality

/-!
# The phase transition of bond percolation on `ℤ^d` is not trivial

* `criticalProbability_le_of_embedding`: the critical probability decreases along embeddings;
* `latticeCriticalProbability_two_le_half`: `p_c(ℤ²) ≤ 1 / 2`. Below `p_c` the crossing
  probabilities of large rectangles tend to `0` (`tendsto_measureReal_crossing_zero`, for any
  invariant law with exponential decay), but at `p = 1 / 2` they are `1 / 2` by duality;
* `latticeCriticalProbability_mem_Icc`: `1 / (2 d) ≤ p_c(ℤ^d) ≤ 1 / 2` for `d ≥ 2`;
* `le_theta_of_half_lt`: `θ(p) ≥ (2 p - 1) / p` for `d ≥ 2` and `p > 1 / 2`.

The upper bound is one of the two inequalities in the Harris–Kesten theorem `p_c(ℤ²) = 1 / 2`. The
other one, `p_c(ℤ²) ≥ 1 / 2` (Harris), is proved in `HarrisKesten.lean`.

References: H. Duminil-Copin and V. Tassion, *Enseign. Math.* 62 (2016) 199–206, remarks after
Theorem 1.1; H. Kesten, *Comm. Math. Phys.* 74 (1980) 41–59; S. R. Broadbent and J. M. Hammersley,
*Proc. Cambridge Philos. Soc.* 53 (1957) 629–641.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

/-! ## Monotonicity under graph embeddings -/

section Embedding

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The percolation probability increases along a graph embedding. -/
theorem theta_le_of_embedding [G.LocallyFinite] (φ : G ↪g H) (x : V) (p : I) :
    theta G x p ≤ theta H (φ x) p := by
  have hu (e : Sym2 V) : Sym2.map φ e ∈ H.edgeSet ↔ e ∈ G.edgeSet := by
    induction e; simp [φ.map_adj_iff]
  rw [theta, theta, measureReal_def, measureReal_def,
    ← setBernoulli_preimage_of_injective (Sym2.map.injective φ.injective) hu
      (measurableSet_infinite_cluster x) p]
  refine measureReal_mono (μ := setBer(H.edgeSet, p)) fun ω hω ↦ ?_
  let ψ : openGraph G (Sym2.map φ ⁻¹' ω) →g openGraph H ω :=
    { toFun := φ
      map_rel' := by intro a b; simp [φ.map_adj_iff] }
  refine ((Set.Infinite.image φ.injective.injOn hω).mono ?_ : (cluster H ω (φ x)).Infinite)
  rintro _ ⟨y, hy, rfl⟩
  exact SimpleGraph.Reachable.map ψ hy

/-- The critical probability decreases along a graph embedding. -/
theorem criticalProbability_le_of_embedding [G.LocallyFinite] (φ : G ↪g H) (x : V) :
    criticalProbability H (φ x) ≤ criticalProbability G x := by
  refine Real.sSup_le ?_ (Real.sSup_nonneg (by rintro _ ⟨p, -, rfl⟩; exact p.2.1))
  rintro _ ⟨p, hp, rfl⟩
  exact le_csSup ⟨1, by rintro _ ⟨q, -, rfl⟩; exact q.2.2⟩
    ⟨p, le_antisymm ((theta_le_of_embedding φ x p).trans_eq hp) measureReal_nonneg, rfl⟩

end Embedding

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `ℤ^κ` as a coordinate subspace of `ℤ^ι`. -/
noncomputable def integerLatticeEmbedding (e : κ ↪ ι) : integerLattice κ ↪g integerLattice ι where
  toFun x := Function.extend e x 0
  inj' x y h := funext fun k ↦ by simpa [e.injective.extend_apply] using congrFun h (e k)
  map_rel_iff' {x y} := by
    change ∑ i, |Function.extend e x 0 i - Function.extend e y 0 i| = 1 ↔ ∑ k, |x k - y k| = 1
    rw [Fintype.sum_of_injective e e.injective (fun k ↦ |x k - y k|)]
    · intro i hi
      simp [Function.extend_apply' _ _ _ hi]
    · simp [e.injective.extend_apply]

/-- The critical probability of `ℤ^d` decreases with the dimension. -/
theorem latticeCriticalProbability_anti (e : κ ↪ ι) :
    latticeCriticalProbability ι ≤ latticeCriticalProbability κ := by
  have h : integerLatticeEmbedding e 0 = 0 := by
    change Function.extend e (0 : κ → ℤ) 0 = 0
    exact Function.extend_const e 0
  have := criticalProbability_le_of_embedding (integerLatticeEmbedding e) 0
  rwa [h] at this

/-! ## The upper bound -/

section Invariant

variable {μ : Measure (Set (Sym2 (Fin 2 → ℤ)))} [IsFiniteMeasure μ]

/-- A crossing of `[0, m] × [0, n]` starts at one of the `n + 1` points on the left side. -/
theorem measureReal_crossing_le (hinv : ∀ (φ : integerLattice (Fin 2) ≃g integerLattice (Fin 2))
    (A : Set (Set (Sym2 (Fin 2 → ℤ)))), MeasurableSet A →
      μ.real {ω | Sym2.map φ ⁻¹' ω ∈ A} = μ.real A) (m n : ℕ) :
    μ.real (crossing m n) ≤ (n + 1) * μ.real (far (integerLattice (Fin 2)) 0 m) := by
  have hsub : crossing m n ⊆
      ⋃ i ∈ Finset.range (n + 1), far (integerLattice (Fin 2)) ![0, (i : ℤ)] m := by
    rintro ω ⟨i, j, h⟩
    have hi := mem_rectangle.1 h.left_mem
    lift i to ℕ using hi.2.2.1
    have hd := abs_sub_le_dist ![0, (i : ℤ)] ![(m : ℤ), j] 0
    simp only [Matrix.cons_val_zero, sub_zero, Nat.abs_cast, Nat.cast_le] at hd
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_range]
    exact ⟨i, by omega, _, mem_cluster_iff.2 (h.mono subset_rfl (Set.subset_univ _)), hd⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans_eq ?_)
  rw [Finset.sum_congr rfl fun i _ ↦ ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · push_cast; rfl
  · obtain ⟨φ, hφ⟩ := integerLattice_transitive 0 ![0, (i : ℤ)]
    rw [← hφ, far_map, hinv φ _ (measurableSet_of_dependsOn (dependsOn_far 0 m))]

/-- If the probability that the cluster of the origin reaches distance `n` decays exponentially,
then crossings of large rectangles `[0, n + 1] × [0, n]` are unlikely. -/
theorem tendsto_measureReal_crossing_zero
    (hinv : ∀ (φ : integerLattice (Fin 2) ≃g integerLattice (Fin 2))
      (A : Set (Set (Sym2 (Fin 2 → ℤ)))), MeasurableSet A →
        μ.real {ω | Sym2.map φ ⁻¹' ω ∈ A} = μ.real A) {c : ℝ} (hc : 0 < c)
    (h : ∀ n : ℕ, 1 ≤ n → μ.real (far (integerLattice (Fin 2)) 0 n) ≤ Real.exp (-c * n)) :
    Tendsto (fun n ↦ μ.real (crossing (n + 1) n)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ ↦ x * Real.exp (-c * x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (hlim.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  refine (measureReal_crossing_le hinv _ _).trans ?_
  simp only [Function.comp_apply]
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast h (n + 1) (by omega)

end Invariant

/-- **`p_c(ℤ²) ≤ 1 / 2`** (Kesten; proof from sharpness and self-duality). -/
theorem latticeCriticalProbability_two_le_half :
    latticeCriticalProbability (Fin 2) ≤ 1 / 2 := by
  by_contra! hlt
  let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨c, hc, h⟩ := exp_decay_of_lt_criticalProbability (p := p)
    integerLattice_connected integerLattice_transitive 0 hlt
  have hlim := tendsto_measureReal_crossing_zero (fun φ _ hA ↦
    congrArg ENNReal.toReal (setBernoulli_preimage_automorphism φ hA p)) hc h
  have := ge_of_tendsto' hlim fun n ↦ (measureReal_crossing_half n (p := p) rfl).ge
  norm_num at this

/-! ## The lower bound -/

/-- A point of `ℤ^d` has at most `2 d` neighbours. -/
theorem integerLattice_degree_zero_le :
    (integerLattice ι).degree 0 ≤ 2 * Fintype.card ι := by
  classical
  have hsub : (integerLattice ι).neighborFinset 0 ⊆
      (Finset.univ : Finset (Bool × ι)).image
        fun k ↦ Pi.single k.2 (if k.1 then (1 : ℤ) else -1) := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset, integerLattice_adj] at hx
    simp only [Pi.zero_apply, zero_sub, abs_neg] at hx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h0
      simp [h0] at hx
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hx
    have h₁ : 1 ≤ |x i| := Int.one_le_abs hi
    have h₂ : 0 ≤ ∑ j ∈ Finset.univ.erase i, |x j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h₃ : ∑ j ∈ Finset.univ.erase i, |x j| = 0 := by omega
    have h₄ (j : ι) (hj : j ≠ i) : x j = 0 := abs_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).1 h₃ j (by simp [hj]))
    have h₅ : x = Pi.single i (x i) := funext fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, h₄ j hj]
    refine Finset.mem_image.2 ?_
    rcases abs_cases (x i) with h | h
    · exact ⟨(true, i), Finset.mem_univ _, by rw [h₅]; simp; omega⟩
    · exact ⟨(false, i), Finset.mem_univ _, by rw [h₅]; simp; omega⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq ?_)
  simp

/-- **The phase transition on `ℤ^d` is not trivial for `d ≥ 2`**:
`1 / (2 d) ≤ p_c(ℤ^d) ≤ 1 / 2`. -/
theorem latticeCriticalProbability_mem_Icc [Nontrivial ι] :
    latticeCriticalProbability ι ∈ Set.Icc (1 / (2 * Fintype.card ι) : ℝ) (1 / 2) := by
  classical
  constructor
  · refine le_trans ?_ (inv_degree_le_criticalProbability integerLattice_connected
      integerLattice_transitive 0)
    have hpos : (0 : ℝ) < (integerLattice ι).degree 0 := by
      obtain ⟨i⟩ := (inferInstance : Nonempty ι)
      rw [Nat.cast_pos, SimpleGraph.degree_pos_iff_exists_adj]
      refine ⟨Pi.single i 1, ?_⟩
      rw [integerLattice_adj, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
      simp
    rw [one_div]
    exact inv_anti₀ hpos (by exact_mod_cast integerLattice_degree_zero_le)
  · obtain ⟨a, b, hab⟩ := exists_pair_ne ι
    refine (latticeCriticalProbability_anti ⟨![a, b], ?_⟩).trans
      latticeCriticalProbability_two_le_half
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hab, hab.symm]

/-- On `ℤ^d` with `d ≥ 2` there is percolation for every `p > 1 / 2`: the percolation probability
is at least `(2 p - 1) / p`. -/
theorem le_theta_of_half_lt [Nontrivial ι] {p : I} (hp : 1 / 2 < (p : ℝ)) :
    (2 * p - 1) / p ≤ theta (integerLattice ι) 0 p := by
  have hc := (latticeCriticalProbability_mem_Icc (ι := ι)).2
  refine le_trans ?_ (integerLattice_sharpness.2 p (hc.trans_lt hp))
  have hp1 := p.2.2
  rw [div_le_div_iff₀ (by linarith) (by nlinarith)]
  nlinarith [mul_nonneg (mul_nonneg p.2.1 (sub_nonneg.2 hp1)) (sub_nonneg.2 hc)]

end TruthMines.Core.Probability.StatMech
