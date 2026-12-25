module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import TruthMines.Core.Probability.StatMech.ContinuousGas.Bounds

/-!
# The coefficients of the correlation functions in infinite volume

* `tendsto_clusterCoeff`: the coefficients in volumes `Λ i` converge to those in infinite volume, if
  every point lies in `Λ i` eventually.
* `clusterCoeff_perm`, `abs_clusterCoeff_le`, `clusterCoeff_map`: symmetry, the bounds, and
  invariance under the symmetries of the interaction pass to infinite volume.
* `tendsto_clusterCoeff_append`: if two groups of particles are moved apart so that the interaction
  between them vanishes, the coefficients for all particles converge to the coefficients of the
  product of the two power series.

The proofs are inductions along the Kirkwood–Salsburg recursion with dominated convergence. The sums
in the recursion are finite, and the coefficients of each order have a bound which does not depend
on the volume.

References: O. Penrose, *Convergence of fugacity expansions for fluids and lattice gases*, J. Math.
Phys. 4 (1963) 1312–1320; D. Ruelle, *Correlation functions of classical gases*, Ann. Phys. 25
(1963) 109–120; D. Ruelle, *Statistical Mechanics: Rigorous Results*, Benjamin, 1969, Chapter 4.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.ContinuousGas

open Finset Filter MeasureTheory Topology
open scoped Nat

variable {X : Type*} [MeasurableSpace X] {g : X → X → ℝ} {b C : ℝ} {μ : Measure X}

/-- The coefficients are continuous in the volume. The sets `Λ i` need not be bounded. -/
theorem tendsto_clusterCoeff [SigmaFinite μ] (hg : IsStableFactor g b)
    (hμ : IsRegularFactor g μ C) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Λ : ι → Set X} (hΛm : ∀ᶠ i in l, MeasurableSet (Λ i)) (hΛ : ∀ x, ∀ᶠ i in l, x ∈ Λ i)
    (k : ℕ) (L : List X) :
    Tendsto (fun i ↦ clusterCoeff g (μ.restrict (Λ i)) k L) l (𝓝 (clusterCoeff g μ k L)) := by
  induction k using Nat.strong_induction_on generalizing L with | _ k ihk
  induction L with
  | nil => simpa only [clusterCoeff_nil] using tendsto_const_nhds
  | cons x L ihL =>
    simp only [clusterCoeff_cons]
    refine (tendsto_finsetSum _ fun m _ ↦ Tendsto.const_mul _ ?_).const_mul _
    obtain ⟨M, hM₀, hM⟩ := exists_abs_clusterCoeff_le hg.abs_le C (k - m) (L.length + m)
    have h₁ (i : ι) (hi : MeasurableSet (Λ i)) : ∫ u : Fin m → X, (∏ j, (g x (u j) - 1)) *
        clusterCoeff g (μ.restrict (Λ i)) (k - m) (L ++ List.ofFn u)
          ∂(Measure.pi fun _ ↦ μ.restrict (Λ i)) =
        ∫ u : Fin m → X, (Set.univ.pi fun _ ↦ Λ i).indicator (fun u ↦ (∏ j, (g x (u j) - 1)) *
          clusterCoeff g (μ.restrict (Λ i)) (k - m) (L ++ List.ofFn u)) u
            ∂(Measure.pi fun _ ↦ μ) := by
      rw [integral_indicator (MeasurableSet.univ_pi fun _ ↦ hi), Measure.restrict_pi_pi]
    refine Tendsto.congr' (hΛm.mono fun i hi ↦ (h₁ i hi).symm) ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ (∏ j, |g x (u j) - 1|) * M) ?_ ?_ ?_ ?_
    · filter_upwards [hΛm] with i hi
      exact ((Finset.measurable_prod _ fun j _ ↦ (measurable_pairFactor hg.measurable
        measurable_const (measurable_pi_apply j)).sub_const 1).mul
          (((measurableOnTuples_clusterCoeff hg.measurable (μ.restrict (Λ i))
            (k - m)).append_left L) m)).aestronglyMeasurable.indicator
              (MeasurableSet.univ_pi fun _ ↦ hi)
    · refine Eventually.of_forall fun i ↦ Eventually.of_forall fun u ↦ ?_
      refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
      exact mul_le_mul_of_nonneg_left (hM _ (hμ.restrict _) _ (by simp))
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    · exact (Integrable.fintype_prod (f := fun _ y ↦ |g x y - 1|) fun _ ↦ (hμ x).1.abs).mul_const M
    · refine Eventually.of_forall fun u ↦ ?_
      have h₂ : ∀ᶠ i in l, u ∈ Set.univ.pi fun _ ↦ Λ i := by
        simpa only [Set.mem_univ_pi] using eventually_all.2 fun j ↦ hΛ (u j)
      refine Tendsto.congr' (h₂.mono fun i hi ↦ (Set.indicator_of_mem hi _).symm)
        (Tendsto.const_mul _ ?_)
      obtain ⟨_ | m, hm⟩ := m
      · simpa using ihL
      · exact ihk (k - (m + 1)) (by omega) _

theorem tendsto_clusterCoeff_spanningSets [SigmaFinite μ] (hg : IsStableFactor g b)
    (hμ : IsRegularFactor g μ C) (k : ℕ) (L : List X) :
    Tendsto (fun i ↦ clusterCoeff g (μ.restrict (spanningSets μ i)) k L) atTop
      (𝓝 (clusterCoeff g μ k L)) :=
  tendsto_clusterCoeff hg hμ (Eventually.of_forall (measurableSet_spanningSets μ))
    (eventually_mem_spanningSets μ) k L

/-- The coefficients are symmetric. -/
theorem clusterCoeff_perm [SigmaFinite μ] (hg : IsStableFactor g b) (hμ : IsRegularFactor g μ C)
    (k : ℕ) {L L' : List X} (h : L.Perm L') : clusterCoeff g μ k L = clusterCoeff g μ k L' := by
  refine tendsto_nhds_unique (tendsto_clusterCoeff_spanningSets hg hμ k L)
    ((tendsto_clusterCoeff_spanningSets hg hμ k L').congr fun i ↦ ?_)
  have : IsFiniteMeasure (μ.restrict (spanningSets μ i)) :=
    isFiniteMeasure_restrict.2 (measure_spanningSets_lt_top μ i).ne
  exact (clusterCoeff_perm_of_isFiniteMeasure hg (hμ.restrict _) k h).symm

/-- **The bound of Penrose and Ruelle** for the coefficients of the correlation functions, in finite
or infinite volume. -/
theorem abs_clusterCoeff_le [SigmaFinite μ] (hg : IsStableFactor g b) (hμ : IsRegularFactor g μ C)
    (k : ℕ) (L : List X) : |clusterCoeff g μ k L| ≤
      C ^ k * treeNumber L.length k * (b ^ 2) ^ (L.length + k - 1) := by
  refine le_of_tendsto (tendsto_clusterCoeff_spanningSets hg hμ k L).abs
    (Eventually.of_forall fun i ↦ ?_)
  have : IsFiniteMeasure (μ.restrict (spanningSets μ i)) :=
    isFiniteMeasure_restrict.2 (measure_spanningSets_lt_top μ i).ne
  exact abs_clusterCoeff_le_of_isFiniteMeasure hg (hμ.restrict _) k L

/-- The coefficients are invariant under the symmetries of the measure and the interaction. -/
theorem clusterCoeff_map [SigmaFinite μ] {ν : Measure X} [SigmaFinite ν] (e : X ≃ᵐ X)
    (he : MeasurePreserving e μ ν) (hge : ∀ x y, g (e x) (e y) = g x y) (k : ℕ) (L : List X) :
    clusterCoeff g ν k (L.map e) = clusterCoeff g μ k L := by
  induction k using Nat.strong_induction_on generalizing L with | _ k ihk
  induction L with
  | nil => simp only [List.map_nil, clusterCoeff_nil]
  | cons x L ihL =>
    rw [List.map_cons, clusterCoeff_cons, clusterCoeff_cons, List.map_map]
    simp only [Function.comp_def, hge]
    congr 1
    refine sum_congr rfl fun m _ ↦ ?_
    congr 1
    have h₁ : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin m ↦ e)
        (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ ν) := measurePreserving_pi _ _ fun _ ↦ he
    rw [← h₁.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    have h₂ : (List.ofFn fun j ↦ e (u j)) = (List.ofFn u).map e := by
      rw [List.map_ofFn]; rfl
    change (∏ j, (g (e x) (e (u j)) - 1)) *
      clusterCoeff g ν (k - m) (L.map e ++ List.ofFn fun j ↦ e (u j)) = _
    simp only [hge]
    rw [h₂, ← List.map_append]
    congr 1
    obtain ⟨_ | m, hm⟩ := m
    · simpa using ihL
    · exact ihk (k - (m + 1)) (by omega) _

/-- **Factorization at infinity.** Let `M i` be lists of a fixed length which move away from every
point, in the sense that the interaction factors with every point tend to `1`. Then the coefficients
for `L ++ M i` converge to the convolution of the coefficients for `L` and of the limits of those
for `M i`. -/
theorem tendsto_clusterCoeff_append [SigmaFinite μ] (hg : IsStableFactor g b)
    (hμ : IsRegularFactor g μ C) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {M : ι → List X} {n : ℕ} (hn : ∀ i, (M i).length = n)
    (hM : ∀ x, Tendsto (fun i ↦ ((M i).map (g x)).prod) l (𝓝 1)) {c : ℕ → ℝ}
    (hc : ∀ k, Tendsto (fun i ↦ clusterCoeff g μ k (M i)) l (𝓝 (c k))) (k : ℕ) (L : List X) :
    Tendsto (fun i ↦ clusterCoeff g μ k (L ++ M i)) l
      (𝓝 (∑ p ∈ antidiagonal k, clusterCoeff g μ p.1 L * c p.2)) := by
  induction k using Nat.strong_induction_on generalizing L with | _ k ihk
  induction L with
  | nil => simpa only [sum_antidiagonal_clusterCoeff_nil, List.nil_append] using hc k
  | cons x L ihL =>
    rw [sum_antidiagonal_clusterCoeff_cons hg hμ]
    simp only [List.cons_append, clusterCoeff_cons, List.map_append, List.prod_append]
    refine Tendsto.mul ?_ (tendsto_finsetSum _ fun m _ ↦ Tendsto.const_mul _ ?_)
    · simpa using (hM x).const_mul (L.map (g x)).prod
    obtain ⟨B, hB₀, hB⟩ := exists_abs_clusterCoeff_le hg.abs_le C (k - m) (L.length + n + m)
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ (∏ j, |g x (u j) - 1|) * B) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun i ↦ (hμ.integrable_mul x
        (fun u ↦ hB μ hμ _ (by simp [hn, add_assoc]))
        (((measurableOnTuples_clusterCoeff hg.measurable μ (k - m)).append_left (L ++ M i)) m)).1
    · refine Eventually.of_forall fun i ↦ Eventually.of_forall fun u ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
      exact mul_le_mul_of_nonneg_left (hB _ hμ _ (by simp [hn, add_assoc]))
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    · exact (Integrable.fintype_prod (f := fun _ y ↦ |g x y - 1|) fun _ ↦ (hμ x).1.abs).mul_const B
    · refine Eventually.of_forall fun u ↦ Tendsto.const_mul _ ?_
      have h₁ (i : ι) : clusterCoeff g μ (k - m) (L ++ M i ++ List.ofFn u) =
          clusterCoeff g μ (k - m) (L ++ List.ofFn u ++ M i) := by
        refine clusterCoeff_perm hg hμ _ ?_
        rw [List.append_assoc, List.append_assoc]
        exact List.perm_append_comm.append_left L
      simp only [h₁]
      obtain ⟨_ | m, hm⟩ := m
      · simpa using ihL
      · exact ihk (k - (m + 1)) (by omega) _

end TruthMines.Core.Probability.StatMech.ContinuousGas
