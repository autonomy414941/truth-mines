module

public import TruthMines.Results.NeumannSlicing.Box
public import TruthMines.Results.NeumannSlicing.Lattice
public import TruthMines.Results.NeumannSlicing.Overlap

/-!
# Lattice pairs with a given difference

Comparing each lattice point with the cube of side `N⁻¹` above it bounds the sum of
`(1 - q·q')²` over pairs of frequencies in the unit ball with `q' - q = k` by the overlap
integral for a slightly larger ball. The bound does not depend on `k`.
-/

open MeasureTheory Metric
open scoped Real InnerProductSpace

@[expose] public noncomputable section
namespace TruthMines.Results.NeumannSlicing

open NeumannCount

variable {n : ℕ}

private def cube (N : ℝ) (q : Fin n → ℝ) : Set (Space n) :=
  {x | ∀ i, q i ≤ x i ∧ x i < q i + N⁻¹}

private lemma cube_eq (N : ℝ) (q : Fin n → ℝ) :
    cube N q = (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
      Set.pi Set.univ fun i => Set.Ico (q i) (q i + N⁻¹) := by
  ext x
  simp only [cube, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico]
  rfl

private lemma cube_measurable (N : ℝ) (q : Fin n → ℝ) : MeasurableSet (cube N q) := by
  rw [cube_eq]
  exact (MeasurableEquiv.measurable _) (MeasurableSet.univ_pi fun i => measurableSet_Ico)

private lemma cube_volume {N : ℝ} (hN : 0 < N) (q : Fin n → ℝ) :
    volume (cube N q) = ENNReal.ofReal ((N^n)⁻¹) := by
  have h := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  rw [cube_eq, h.measure_preimage_equiv, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Ico, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (inv_pos.mpr hN).le, inv_pow]

private lemma cube_near {N : ℝ} (hN : 0 < N) {q : Fin n → ℝ} {x : Space n}
    (hx : x ∈ cube N q) : ‖x - WithLp.toLp 2 q‖ ≤ √n / N := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have h : ∀ i ∈ Finset.univ, ‖(x - WithLp.toLp 2 q) i‖^2 ≤ (N^2)⁻¹ := by
    intro i _
    have h1 := hx i
    rw [Real.norm_eq_abs, sq_abs, ← inv_pow]
    change (x i - q i)^2 ≤ _
    exact pow_le_pow_left₀ (by linarith [h1.1]) (by linarith [h1.2]) 2
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans (le_of_eq ?_)
  simp [div_eq_mul_inv]

variable {ι : Type*} [Fintype ι]

/-- Radius of the enlarged ball. -/
def wide (n : ℕ) (N : ℝ) : ℝ := 1 + √n / N

/-- **Uniform bound for pairs with a given difference.** -/
theorem lattice_overlap [NeZero n] {N : ℝ} (hN : 0 < N) {q : ι → Fin n → ℝ}
    (hq : OnLattice N q) (hb : ∀ c, freqSq (q c) < 1) (k : Fin n → ℝ) :
    ∑ p : ι × ι, (if q p.2 - q p.1 = k then (1 - ∑ i, q p.1 i * q p.2 i)^2 else 0) ≤
      N^n * (overlapRatio *
        ∫ x in ball (0 : Space n) (wide n N), ((wide n N)^2 - ‖x‖^2)^2) := by
  classical
  set ρ := wide n N
  set η := √n / N
  have hη : 0 ≤ η := by positivity
  have hρ : ρ = 1 + η := rfl
  have hρ0 : 0 < ρ := by linarith
  have hNn : 0 < N^n := by positivity
  let K : Space n := WithLp.toLp 2 k
  let f : Space n → ℝ := fun x => (ρ^2 - ⟪x, x + K⟫_ℝ)^2
  let S : ι → Set (Space n) := fun c => cube N (q c) ∩ overlap ρ K
  have hSm (c : ι) : MeasurableSet (S c) := (cube_measurable _ _).inter (overlap_measurable _ _)
  have hSi (c : ι) : IntegrableOn f (S c) := (overlap_integrable ρ K).mono_set Set.inter_subset_right
  have hf0 (x : Space n) : 0 ≤ f x := sq_nonneg _
  have hterm (c : ι) : ∑ d, (if q d - q c = k then (1 - ∑ i, q c i * q d i)^2 else 0) ≤
      N^n * ∫ x in S c, f x := by
    by_cases h : ∃ d, q d - q c = k
    · obtain ⟨d, hd⟩ := h
      rw [Finset.sum_eq_single d]
      · rw [ite_eq_left hd]
        let P : Space n := WithLp.toLp 2 (q c)
        let Q : Space n := WithLp.toLp 2 (q d)
        have hPQ : P + K = Q := by
          ext i
          have := congrFun hd i
          simp only [Pi.sub_apply] at this
          change q c i + k i = q d i
          linarith
        have hnorm (c : ι) : ‖(WithLp.toLp 2 (q c) : Space n)‖ < 1 := by
          have h1 := hb c
          rw [show freqSq (q c) = ‖(WithLp.toLp 2 (q c) : Space n)‖^2 by
            rw [EuclideanSpace.norm_sq_eq]; simp [freqSq]] at h1
          exact (sq_lt_one_iff₀ (norm_nonneg _)).mp h1
        have hP : ‖P‖ < 1 := hnorm c
        have hQ : ‖Q‖ < 1 := hnorm d
        have hin : ∑ i, q c i * q d i = ⟪P, Q⟫_ℝ := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [P, Q, mul_comm]
        have hPQ1 : 0 ≤ 1 - ⟪P, Q⟫_ℝ := by
          have h1 := real_inner_le_norm P Q
          have h2 : ‖P‖ * ‖Q‖ ≤ 1 := by nlinarith [norm_nonneg P, norm_nonneg Q]
          linarith
        have hsub : S c = cube N (q c) := by
          refine Set.inter_eq_left.mpr fun x hx => ?_
          have he := cube_near hN hx
          have h1 : x = P + (x - P) := by abel
          have h2 : x + K = Q + (x - P) := by rw [← hPQ]; abel
          constructor
          · rw [h1]
            refine (norm_add_le _ _).trans_lt ?_
            linarith
          · rw [h2]
            refine (norm_add_le _ _).trans_lt ?_
            linarith
        have hle : ∀ x ∈ cube N (q c), (1 - ⟪P, Q⟫_ℝ)^2 ≤ f x := by
          intro x hx
          have he : ‖x - P‖ ≤ η := cube_near hN hx
          have h1 : x = P + (x - P) := by abel
          have h2 : x + K = Q + (x - P) := by rw [← hPQ]; abel
          have h3 : ⟪x, x + K⟫_ℝ = ⟪P, Q⟫_ℝ + ⟪P, x - P⟫_ℝ + ⟪x - P, Q⟫_ℝ + ‖x - P‖^2 := by
            rw [h2]
            nth_rewrite 1 [h1]
            rw [inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
            ring
          have h4 : ⟪P, x - P⟫_ℝ ≤ η := (real_inner_le_norm _ _).trans
            ((mul_le_mul hP.le he (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
          have h5 : ⟪x - P, Q⟫_ℝ ≤ η := (real_inner_le_norm _ _).trans
            ((mul_le_mul he hQ.le (norm_nonneg _) hη).trans_eq (mul_one _))
          have h6 : ‖x - P‖^2 ≤ η^2 := pow_le_pow_left₀ (norm_nonneg _) he 2
          refine pow_le_pow_left₀ hPQ1 ?_ 2
          rw [h3, hρ]
          linarith
        have hv := cube_volume hN (q c)
        have hfin : volume (cube N (q c)) ≠ ⊤ := by rw [hv]; exact ENNReal.ofReal_ne_top
        have hi := setIntegral_mono_on (integrableOn_const hfin) (hsub ▸ hSi c)
          (cube_measurable _ _) hle
        rw [setIntegral_const, smul_eq_mul, Measure.real, hv,
          ENNReal.toReal_ofReal (inv_pos.mpr hNn).le] at hi
        rw [hin, hsub]
        have h7 := mul_le_mul_of_nonneg_left hi hNn.le
        rwa [← mul_assoc, mul_inv_cancel₀ hNn.ne', one_mul] at h7
      · intro e _ he
        refine ite_eq_right fun h => he (hq.inj ?_)
        rw [← hd] at h
        exact sub_left_inj.mp h
      · intro h
        exact absurd (Finset.mem_univ d) h
    · push Not at h
      rw [Finset.sum_eq_zero fun d _ => ite_eq_right (h d)]
      exact mul_nonneg hNn.le (integral_nonneg fun x => hf0 x)
  have hdis : Pairwise fun c d => Disjoint (S c) (S d) := by
    intro c d hcd
    refine Set.disjoint_left.mpr fun x hx hy => hcd (hq.inj (funext fun i => ?_))
    obtain ⟨a, ha⟩ := hq.coord c
    obtain ⟨b, hb⟩ := hq.coord d
    have h1 := hx.1 i
    have h2 := hy.1 i
    rw [ha i] at h1
    rw [hb i] at h2
    have e1 : (a i : ℝ) / N + N⁻¹ = (a i + 1) / N := by ring
    have e2 : (b i : ℝ) / N + N⁻¹ = (b i + 1) / N := by ring
    rw [e1] at h1
    rw [e2] at h2
    have h3 := (div_lt_div_iff_of_pos_right hN).mp (h1.1.trans_lt h2.2)
    have h4 := (div_lt_div_iff_of_pos_right hN).mp (h2.1.trans_lt h1.2)
    have h5 : a i < b i + 1 := by exact_mod_cast h3
    have h6 : b i < a i + 1 := by exact_mod_cast h4
    rw [ha i, hb i, show a i = b i by omega]
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun c _ => hterm c).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hNn.le
  rw [← integral_biUnion_finset _ (fun c _ => hSm c) (fun c _ d _ h => hdis h) fun c _ => hSi c]
  refine le_trans ?_ (overlap_le hρ0 K)
  refine setIntegral_mono_set (overlap_integrable ρ K) (Filter.Eventually.of_forall hf0)
    (Filter.Eventually.of_forall ?_)
  exact Set.iUnion₂_subset fun c _ => Set.inter_subset_right

end TruthMines.Results.NeumannSlicing
