module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TruthMines.Core.Probability.StatMech.ClusterExpansion.Correlations
public import TruthMines.Core.Probability.StatMech.Percolation.PhaseTransition
public import TruthMines.Core.Probability.StatMech.Percolation.Uniqueness

/-!
# The hard-core lattice gas at small activity

The hard-core lattice gas on a graph `G` with activity `z` is the polymer system whose polymers are
the vertices, all with weight `z`. In a finite set `Λ` its partition function is
`Z Λ z = ∑ I, z ^ |I|`, where `I` runs over the independent subsets of `Λ`.

Let all degrees be at most `Δ ≥ 1`, and let `ρ Δ = Δ ^ Δ / (Δ + 1) ^ (Δ + 1)`
(`latticeGasRadius`).

* `latticeGas_ne_zero`: `Z Λ z ≠ 0` for every finite `Λ` and every complex `z` with `|z| ≤ ρ Δ`.
* `differentiableOn_latticeGasPressure`, `norm_tsum_sub_card_mul_pressure_le`: on a
  vertex-transitive graph the pressure `p z` is analytic for `|z| < ρ Δ`. The logarithm of
  `Z Λ z` given by the cluster expansion differs from `|Λ| p z` by at most `log (1 + 1 / Δ)` times
  the size of the outer boundary of `Λ`.
* `tendsto_log_latticeGas_div_card`: for `0 ≤ z ≤ ρ Δ`, `log (Z Λ z) / |Λ|` converges to `p z` along
  finite sets whose boundaries are small compared with their volumes.
* `abs_latticeGas_truncated_le`: the truncated correlations decay exponentially for `0 ≤ z < ρ Δ`.
* `integerLattice_latticeGasPressure`: the case of the cubes in `ℤ^d`, with `Δ = 2 d`.

The radius `ρ Δ` is the one which follows from Dobrushin's condition. For `Δ ≥ 2`, the disc without
zeros of Shearer, of radius `(Δ - 1) ^ (Δ - 1) / Δ ^ Δ`, is larger and is not treated here.

References: R. L. Dobrushin, *Estimates of semi-invariants for the Ising model at low temperatures*,
Amer. Math. Soc. Transl. (2) 177 (1996) 59–81; A. D. Scott, A. D. Sokal, *The repulsive lattice gas,
the independent-set polynomial, and the Lovász local lemma*, J. Stat. Phys. 118 (2005) 1151–1261,
Corollary 5.3, and Corollary 5.7 for the larger radius; S. Friedli, Y. Velenik, *Statistical
Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 5.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Finset Filter Metric Topology
open scoped Nat

variable {V : Type*} {G : SimpleGraph V}

/-- The radius `Δ ^ Δ / (Δ + 1) ^ (Δ + 1)` of a disc of activities without zeros for graphs of
maximal degree `Δ`. -/
noncomputable def latticeGasRadius (Δ : ℕ) : ℝ := (Δ : ℝ) ^ Δ / ((Δ : ℝ) + 1) ^ (Δ + 1)

theorem latticeGasRadius_pos {Δ : ℕ} (hΔ : 0 < Δ) : 0 < latticeGasRadius Δ := by
  have : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  rw [latticeGasRadius]
  positivity

section Bounded

variable [G.LocallyFinite] {Δ : ℕ}

/-- The hard-core lattice gas satisfies Dobrushin's condition for `|z| ≤ ρ Δ`. -/
theorem latticeGas_dobrushinCondition (hΔ : 0 < Δ) (hG : ∀ x, G.degree x ≤ Δ) {z : ℂ}
    (hz : ‖z‖ ≤ latticeGasRadius Δ) :
    DobrushinCondition G (fun _ ↦ z) fun _ ↦ Real.log (1 + 1 / Δ) := by
  classical
  intro x F hF
  have hΔ' : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have h₁ : (0 : ℝ) < 1 + 1 / Δ := by positivity
  have h₂ : #F ≤ Δ := (card_le_card fun y hy ↦ (G.mem_neighborFinset x y).2 (hF y hy)).trans (hG x)
  have h₃ : Real.exp (∑ _y ∈ F, Real.log (1 + 1 / Δ)) ≤ (1 + 1 / Δ) ^ Δ := by
    rw [sum_const, nsmul_eq_mul, Real.exp_nat_mul, Real.exp_log h₁]
    exact pow_le_pow_right₀ (by simp) h₂
  calc ‖z‖ * Real.exp (∑ _y ∈ F, Real.log (1 + 1 / Δ))
      ≤ latticeGasRadius Δ * (1 + 1 / Δ) ^ Δ :=
        mul_le_mul hz h₃ (Real.exp_pos _).le (latticeGasRadius_pos hΔ).le
    _ = 1 - Real.exp (-Real.log (1 + 1 / Δ)) := by
        have h₄ : (1 + 1 / (Δ : ℝ)) = (Δ + 1) / Δ := by field_simp
        rw [Real.exp_neg, Real.exp_log h₁, latticeGasRadius, h₄, div_pow]
        field_simp
        ring

/-- **A disc without zeros for the hard-core lattice gas.** The bound does not depend on the
volume. -/
theorem latticeGas_ne_zero (hΔ : 0 < Δ) (hG : ∀ x, G.degree x ≤ Δ) {z : ℂ}
    (hz : ‖z‖ ≤ latticeGasRadius Δ) (Λ : Finset V) : polymerPartition G Λ (fun _ ↦ z) ≠ 0 :=
  (latticeGas_dobrushinCondition hΔ hG hz).partition_ne_zero Λ

open Classical in
/-- **Exponential decay of correlations.** For `0 ≤ z ≤ ρ Δ`, the quotient `Z (Λ \ A) / Z Λ` is the
probability that the set `A` contains no particle. If points of `A` and `B` in the same component of
`G` have distance at least `m`, the events that `A` and that `B` contain no particle are independent
up to an error of order `(z / ρ Δ) ^ m`, uniformly in `Λ`. -/
theorem abs_latticeGas_truncated_le (hΔ : 0 < Δ) (hG : ∀ x, G.degree x ≤ Δ) {z : ℝ} (hz₀ : 0 ≤ z)
    (hz : z ≤ latticeGasRadius Δ) (Λ A B : Finset V) {m : ℕ}
    (hm : ∀ x ∈ A, ∀ y ∈ B, G.Reachable x y → m ≤ G.dist x y) :
    |polymerPartition G (Λ \ (A ∪ B)) (fun _ ↦ z) / polymerPartition G Λ (fun _ ↦ z) -
      polymerPartition G (Λ \ A) (fun _ ↦ z) / polymerPartition G Λ (fun _ ↦ z) *
        (polymerPartition G (Λ \ B) (fun _ ↦ z) / polymerPartition G Λ (fun _ ↦ z))| ≤
      Real.exp ((z / latticeGasRadius Δ) ^ (m + 1) * (#A * Real.log (1 + 1 / Δ))) - 1 := by
  have hρ := latticeGasRadius_pos hΔ
  obtain ⟨S, hS, hexp⟩ := (latticeGas_dobrushinCondition (z := latticeGasRadius Δ) hΔ hG
    (by rw [Complex.norm_real, Real.norm_of_nonneg hρ.le])).exists_exp_mul_eq
    (w := fun _ ↦ (z : ℂ)) (div_nonneg hz₀ hρ.le) ((div_le_one hρ).2 hz)
    (fun _ ↦ by
      rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hz₀, Real.norm_of_nonneg hρ.le,
        div_mul_cancel₀ _ hρ.ne']) Λ A B hm
  rw [sum_const, nsmul_eq_mul] at hS
  have hcast (Λ : Finset V) : polymerPartition G Λ (fun _ ↦ (z : ℂ)) =
      ((polymerPartition G Λ (fun _ ↦ z) : ℝ) : ℂ) :=
    (map_polymerPartition Complex.ofRealHom Λ fun _ ↦ z).symm
  have hone (Λ : Finset V) : 1 ≤ polymerPartition G Λ (fun _ ↦ z) := by
    refine le_trans (by simp) (single_le_sum (s := {I ∈ Λ.powerset | G.IsIndepSet (I : Set V)})
      (f := fun I ↦ ∏ _x ∈ I, z) (fun I _ ↦ prod_nonneg fun _ _ ↦ hz₀) (a := ∅) (by simp))
  have hmono (A : Finset V) : polymerPartition G (Λ \ A) (fun _ ↦ z) ≤
      polymerPartition G Λ (fun _ ↦ z) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (powerset_mono.2 sdiff_subset))
      fun I _ _ ↦ prod_nonneg fun _ _ ↦ hz₀
  simp only [hcast] at hexp
  set Z := polymerPartition G Λ (fun _ ↦ z)
  set Za := polymerPartition G (Λ \ A) (fun _ ↦ z)
  set Zb := polymerPartition G (Λ \ B) (fun _ ↦ z)
  set Zab := polymerPartition G (Λ \ (A ∪ B)) (fun _ ↦ z)
  have hZ : 0 < Z := one_pos.trans_le (hone Λ)
  have hZa : 0 < Za := one_pos.trans_le (hone _)
  have hZb : 0 < Zb := one_pos.trans_le (hone _)
  have h₁ : ((Zab / Z - Za / Z * (Zb / Z) : ℝ) : ℂ) =
      (Complex.exp S - 1) * ((Za / Z * (Zb / Z) : ℝ) : ℂ) := by
    have hZ' : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
    push_cast
    field_simp
    linear_combination hexp
  have h₂ : ‖Complex.exp S - 1‖ ≤ Real.exp ‖S‖ - 1 := by
    simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum S 1
  have h₃ : Za / Z * (Zb / Z) ≤ 1 :=
    (mul_le_of_le_one_left (by positivity) ((div_le_one hZ).2 (hmono A))).trans
      ((div_le_one hZ).2 (hmono B))
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h₁, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  calc _ ≤ ‖Complex.exp S - 1‖ * 1 := mul_le_mul_of_nonneg_left h₃ (norm_nonneg _)
    _ ≤ Real.exp ‖S‖ - 1 := by rwa [mul_one]
    _ ≤ _ := sub_le_sub_right (Real.exp_le_exp.2 hS) 1

end Bounded

/-! ## The pressure -/

/-- The clusters whose first polymer is `x`. -/
def clustersFrom (x : V) : Set (Σ n, Fin n → V) := {c | ∃ h : 0 < c.1, c.2 ⟨0, h⟩ = x}

variable (G) in
/-- The pressure of the hard-core lattice gas with activity `z` on a vertex-transitive graph: the
sum of the weights of all clusters whose first point is a given vertex `o`. -/
noncomputable def latticeGasPressure (o : V) (z : ℂ) : ℂ :=
  ∑' c, (clustersFrom o).indicator (polymerClusterWeight G fun _ ↦ z) c

theorem clustersFrom_subset (x : V) : clustersFrom x ⊆ {c : Σ n, Fin n → V | ∃ i, c.2 i = x} :=
  fun _ ⟨h, hx⟩ ↦ ⟨⟨0, h⟩, hx⟩

/-- The pressure does not depend on the vertex. -/
theorem latticeGasPressure_map (g : G ≃g G) (o : V) (z : ℂ) :
    latticeGasPressure G (g o) z = latticeGasPressure G o z := by
  let e : (Σ n, Fin n → V) ≃ Σ n, Fin n → V :=
    Equiv.sigmaCongrRight fun n ↦ (Equiv.refl (Fin n)).arrowCongr g.toEquiv
  rw [latticeGasPressure, latticeGasPressure, ← e.tsum_eq]
  refine tsum_congr fun ⟨n, s⟩ ↦ ?_
  have h₁ : e ⟨n, s⟩ ∈ clustersFrom (g o) ↔ (⟨n, s⟩ : Σ n, Fin n → V) ∈ clustersFrom o :=
    exists_congr fun _ ↦ g.injective.eq_iff
  have h₂ : polymerClusterWeight G (fun _ ↦ z) (e ⟨n, s⟩) =
      polymerClusterWeight G (fun _ ↦ z) ⟨n, s⟩ := by
    have : incompatibilityGraph G (g ∘ s) = incompatibilityGraph G s := by
      ext i j
      simp [incompatibilityGraph, g.injective.eq_iff, g.map_adj_iff]
    exact congrArg (fun H ↦ (ursell H : ℂ) / (n ! : ℂ) * ∏ _i : Fin n, z) this
  classical
  simp only [Set.indicator_apply, h₁, h₂]

variable [G.LocallyFinite] {Δ : ℕ}

private theorem summable_from (hΔ : 0 < Δ) (hG : ∀ x, G.degree x ≤ Δ) {z : ℂ}
    (hz : ‖z‖ ≤ latticeGasRadius Δ) (x : V) :
    Summable ((clustersFrom x).indicator fun c ↦ ‖polymerClusterWeight G (fun _ ↦ z) c‖) :=
  .of_nonneg_of_le (fun c ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) c)
    (fun c ↦ Set.indicator_le_indicator_of_subset (clustersFrom_subset x)
      (fun _ ↦ norm_nonneg _) c)
    ((latticeGas_dobrushinCondition hΔ hG hz).summable_indicator_mem x)

/-- **Analyticity of the pressure** in the disc `|z| < ρ Δ`. -/
theorem differentiableOn_latticeGasPressure (hΔ : 0 < Δ) (hG : ∀ x, G.degree x ≤ Δ) (o : V) :
    DifferentiableOn ℂ (latticeGasPressure G o) (ball 0 (latticeGasRadius Δ)) := by
  have hρ := latticeGasRadius_pos hΔ
  refine Complex.differentiableOn_tsum_of_summable_norm
    (summable_from (z := latticeGasRadius Δ) hΔ hG
      (by rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]) o) (fun c ↦ ?_) isOpen_ball
    fun c z hz ↦ ?_
  · by_cases hc : c ∈ clustersFrom o
    · simp only [Set.indicator_of_mem hc, polymerClusterWeight, prod_const]
      fun_prop
    · simp only [Set.indicator_of_notMem hc]
      fun_prop
  · rw [norm_indicator_eq_indicator_norm]
    refine Set.indicator_le_indicator ?_
    have := norm_polymerClusterWeight_le (G := G) (θ := 1) (w := fun _ ↦ z)
      (w' := fun _ ↦ (latticeGasRadius Δ : ℂ)) (fun _ ↦ by
        rw [one_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
        exact (mem_ball_zero_iff.1 hz).le) c
    simpa using this

/-- **The pressure and the surface correction.** On a vertex-transitive graph, the logarithm of the
partition function given by the cluster expansion is `|Λ|` times the pressure, up to
`log (1 + 1 / Δ)` times the size of the outer boundary of `Λ`. -/
theorem norm_tsum_sub_card_mul_pressure_le (hΔ : 0 < Δ) (hG : ∀ x, G.degree x ≤ Δ)
    (htrans : ∀ x y : V, ∃ g : G ≃g G, g x = y) {z : ℂ} (hz : ‖z‖ ≤ latticeGasRadius Δ) (o : V)
    (Λ : Finset V) :
    ‖(∑' c : clustersIn (Λ : Set V), polymerClusterWeight G (fun _ ↦ z) c) -
      #Λ * latticeGasPressure G o z‖ ≤ #(outerBoundary G Λ) * Real.log (1 + 1 / Δ) := by
  classical
  have h := latticeGas_dobrushinCondition hΔ hG hz
  have hfrom (x : V) : Summable ((clustersFrom x).indicator (polymerClusterWeight G fun _ ↦ z)) :=
    .of_norm (by simpa only [norm_indicator_eq_indicator_norm] using summable_from hΔ hG hz x)
  have h₁ : (#Λ : ℂ) * latticeGasPressure G o z =
      ∑' c, ∑ x ∈ Λ, (clustersFrom x).indicator (polymerClusterWeight G fun _ ↦ z) c := by
    rw [Summable.tsum_finsetSum fun x _ ↦ hfrom x, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun x _ ↦ ?_
    obtain ⟨g, rfl⟩ := htrans o x
    exact (latticeGasPressure_map g o z).symm
  rw [h₁, _root_.tsum_subtype, ← (h.summable_indicator Λ).tsum_sub (summable_sum fun x _ ↦ hfrom x)]
  have hg := summable_sum fun y (_ : y ∈ outerBoundary G Λ) ↦ h.summable_indicator_mem y
  refine (tsum_of_norm_bounded hg.hasSum fun c ↦ ?_).trans ?_
  · have hnn (y : V) : 0 ≤ {c : Σ n, Fin n → V | ∃ i, c.2 i = y}.indicator
        (fun c ↦ ‖polymerClusterWeight G (fun _ ↦ z) c‖) c :=
      Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) c
    have hrhs := sum_nonneg fun y (_ : y ∈ outerBoundary G Λ) ↦ hnn y
    by_cases h₀ : polymerClusterWeight G (fun _ ↦ z) c = 0
    · simp [Set.indicator_apply, h₀]
    -- a cluster with nonzero weight is not empty
    have hpos : 0 < c.1 := by
      obtain ⟨i⟩ := (connected_of_polymerClusterWeight_ne_zero h₀).nonempty
      exact i.pos
    have h₂ : ∑ x ∈ Λ, (clustersFrom x).indicator (polymerClusterWeight G fun _ ↦ z) c =
        if c.2 ⟨0, hpos⟩ ∈ Λ then polymerClusterWeight G (fun _ ↦ z) c else 0 := by
      have (x : V) : c ∈ clustersFrom x ↔ c.2 ⟨0, hpos⟩ = x := ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hpos, h⟩⟩
      simp only [Set.indicator_apply, this]
      exact sum_ite_eq Λ _ _
    rw [h₂]
    by_cases hc : c ∈ clustersIn (Λ : Set V)
    · rw [Set.indicator_of_mem hc, ite_eq_left (mem_coe.1 (hc _)), sub_self, norm_zero]
      exact hrhs
    · rw [Set.indicator_of_notMem hc, zero_sub, norm_neg]
      split_ifs with h₃
      · simp only [clustersIn, Set.mem_ofPred_eq, not_forall] at hc
        obtain ⟨j, hj⟩ := hc
        obtain ⟨k, hk, x, hx, hadj⟩ :=
          exists_adj_of_polymerClusterWeight_ne_zero h₀ (mem_coe.2 h₃) hj
        refine le_trans (le_of_eq ?_) (single_le_sum (fun y _ ↦ hnn y)
          (mem_outerBoundary.2 ⟨hk, x, hx, hadj⟩ : c.2 k ∈ outerBoundary G Λ))
        exact (Set.indicator_of_mem (s := {c' : Σ n, Fin n → V | ∃ i, c'.2 i = c.2 k})
          ⟨k, rfl⟩ fun c ↦ ‖polymerClusterWeight G (fun _ ↦ z) c‖).symm
      · rwa [norm_zero]
  · rw [Summable.tsum_finsetSum fun y _ ↦ h.summable_indicator_mem y, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun y _ ↦ h.tsum_indicator_mem_le y

/-- For real activities the cluster expansion gives the real logarithm of the partition function. -/
theorem tsum_polymerClusterWeight_eq_log (hΔ : 0 < Δ) (hG : ∀ x, G.degree x ≤ Δ) {z : ℝ}
    (hz₀ : 0 ≤ z)
    (hz : z ≤ latticeGasRadius Δ) (Λ : Finset V) :
    ∑' c : clustersIn (Λ : Set V), polymerClusterWeight G (fun _ ↦ (z : ℂ)) c =
      (Real.log (polymerPartition G Λ fun _ ↦ z) : ℂ) := by
  have h := latticeGas_dobrushinCondition (z := z) hΔ hG
    (by rwa [Complex.norm_real, Real.norm_of_nonneg hz₀])
  have h₁ (c : Σ n, Fin n → V) : polymerClusterWeight G (fun _ ↦ (z : ℂ)) c =
      (((ursell (incompatibilityGraph G c.2) : ℝ) / (c.1 ! : ℝ) * ∏ _i : Fin c.1, z : ℝ) : ℂ) := by
    simp [polymerClusterWeight]
  have h₂ := h.exp_tsum_polymerClusterWeight Λ
  simp only [h₁] at h₂ ⊢
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_exp] at h₂
  have h₃ : polymerPartition G Λ (fun _ ↦ (z : ℂ)) =
      ((polymerPartition G Λ (fun _ ↦ z) : ℝ) : ℂ) :=
    (map_polymerPartition Complex.ofRealHom Λ fun _ ↦ z).symm
  rw [h₃, Complex.ofReal_inj] at h₂
  rw [← Complex.ofReal_tsum, ← h₂, Real.log_exp]

/-- **The thermodynamic limit of the pressure.** Let `Λ n` be finite sets of vertices of a
vertex-transitive graph whose outer boundaries are small compared with their volumes. For
`0 ≤ z ≤ ρ Δ`, `log (Z (Λ n) z) / |Λ n|` converges to the pressure. -/
theorem tendsto_log_latticeGas_div_card (hΔ : 0 < Δ) (hG : ∀ x, G.degree x ≤ Δ)
    (htrans : ∀ x y : V, ∃ g : G ≃g G, g x = y) {z : ℝ} (hz₀ : 0 ≤ z)
    (hz : z ≤ latticeGasRadius Δ) (o : V) {Λ : ℕ → Finset V} (hne : ∀ n, (Λ n).Nonempty)
    (hΛ : Tendsto (fun n ↦ (#(outerBoundary G (Λ n)) / #(Λ n) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((Real.log (polymerPartition G (Λ n) fun _ ↦ z) / #(Λ n) : ℝ) : ℂ)) atTop
      (𝓝 (latticeGasPressure G o z)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := hΛ.mul_const (Real.log (1 + 1 / Δ))
  rw [zero_mul] at hlim
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
  have hpos : (0 : ℝ) < #(Λ n) := by exact_mod_cast (hne n).card_pos
  have h := norm_tsum_sub_card_mul_pressure_le hΔ hG htrans (z := z)
    (by rwa [Complex.norm_real, Real.norm_of_nonneg hz₀]) o (Λ n)
  rw [tsum_polymerClusterWeight_eq_log hΔ hG hz₀ hz] at h
  have h₁ : ((Real.log (polymerPartition G (Λ n) fun _ ↦ z) / #(Λ n) : ℝ) : ℂ) -
      latticeGasPressure G o z = ((#(Λ n) : ℝ)⁻¹ : ℂ) *
        ((Real.log (polymerPartition G (Λ n) fun _ ↦ z) : ℂ) -
          #(Λ n) * latticeGasPressure G o z) := by
    have : ((#(Λ n) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    push_cast at this ⊢
    field_simp
  rw [h₁, norm_mul, div_mul_eq_mul_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_right h hpos.le

/-! ## The lattice `ℤ^d` -/

/-- **The hard-core lattice gas on `ℤ^d` at small activity.** Let `d ≥ 1` and
`ρ = (2 d) ^ (2 d) / (2 d + 1) ^ (2 d + 1)`. No partition function in a finite volume has a zero in
the disc `|z| ≤ ρ`, the pressure is analytic for `|z| < ρ`, and it is the limit of
`log (Z z) / |[-n, n]^d|` over the cubes `[-n, n]^d` for `0 ≤ z ≤ ρ`. -/
theorem integerLattice_latticeGasPressure {ι : Type*} [Fintype ι] [Nonempty ι] :
    (∀ (Λ : Finset (ι → ℤ)) (z : ℂ), ‖z‖ ≤ latticeGasRadius (2 * Fintype.card ι) →
      polymerPartition (integerLattice ι) Λ (fun _ ↦ z) ≠ 0) ∧
    DifferentiableOn ℂ (latticeGasPressure (integerLattice ι) 0)
      (ball 0 (latticeGasRadius (2 * Fintype.card ι))) ∧
    ∀ z : ℝ, 0 ≤ z → z ≤ latticeGasRadius (2 * Fintype.card ι) →
      Tendsto (fun n ↦ ((Real.log (polymerPartition (integerLattice ι) (cube ι n) fun _ ↦ z) /
        #(cube ι n) : ℝ) : ℂ)) atTop (𝓝 (latticeGasPressure (integerLattice ι) 0 z)) := by
  have hΔ : 0 < 2 * Fintype.card ι := by have := Fintype.card_pos (α := ι); omega
  have hG (x : ι → ℤ) : (integerLattice ι).degree x ≤ 2 * Fintype.card ι := by
    obtain ⟨g, rfl⟩ := integerLattice_transitive 0 x
    exact (g.degree_eq 0).trans_le integerLattice_degree_zero_le
  exact ⟨fun Λ z hz ↦ latticeGas_ne_zero hΔ hG hz Λ, differentiableOn_latticeGasPressure hΔ hG 0,
    fun z hz₀ hz ↦ tendsto_log_latticeGas_div_card hΔ hG integerLattice_transitive hz₀ hz 0
      (fun n ↦ ⟨0, by simp⟩) (tendsto_card_outerBoundary_cube_div (ι := ι))⟩

end TruthMines.Core.Probability.StatMech
