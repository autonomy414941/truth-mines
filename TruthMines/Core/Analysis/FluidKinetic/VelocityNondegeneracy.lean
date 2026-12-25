module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TruthMines.Core.Analysis.FluidKinetic.TransportResolvent

/-!
# Nondegenerate velocity fields

The averaging lemma needs that the weight `ψ` puts little mass on the velocities for which `a(v)` is
almost orthogonal to a given direction: `∫_{|e · a(v)| ≤ ε} |ψ|² dμ ≤ C ε^α` for all unit vectors `e`
and all `ε > 0` (`IsNondegenerate`).

* `lintegral_resolventSymbol_le`: for `α < 2` this gives the bound
  `∫ |ψ(v)|² |δ + 2πi ξ · a(v)|⁻² dμ ≤ C c(α) δ^{α-2} (2π|ξ|)^{-α}`, by dyadic layers of
  `|ξ · a(v)|`;
* `volume_slab_le`: the volume of a slab in a ball is at most linear in its width;
* `isNondegenerate_id` and `exists_isNondegenerate_spacetimeVelocity`: for the stationary operator
  `v · ∇ₓ` and the time-dependent operator `∂ₜ + v · ∇ₓ`, every bounded weight that vanishes outside a
  ball satisfies the condition with `α = 1`.

## References

* F. Golse, P.-L. Lions, B. Perthame, R. Sentis, *Regularity of the moments of the solution of a
  transport equation*, J. Funct. Anal. 76 (1988), 110–125.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Module Set Filter
open scoped RealInnerProductSpace ENNReal NNReal

namespace TruthMines.Core.Analysis.FluidKinetic

section Resolvent

variable {X V : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X]
  [BorelSpace X] [MeasurableSpace V]

/-- The weight `ψ` puts mass at most `C ε^α` on the velocities whose field `a(v)` is within `ε` of
being orthogonal to a given unit vector, uniformly in that vector. -/
def IsNondegenerate (μ : Measure V) (a : V → X) (ψ : V → ℂ) (α : ℝ) (C : ℝ≥0) : Prop :=
  ∀ e : X, ‖e‖ = 1 → ∀ ε : ℝ, 0 < ε →
    ∫⁻ v in {v | |⟪e, a v⟫| ≤ ε}, ‖ψ v‖ₑ ^ 2 ∂μ ≤ C * ENNReal.ofReal (ε ^ α)

/-- The numerical constant in the resolvent bound. -/
def averagingConst (α : ℝ) : ℝ := 4 * (1 - 2 ^ (α - 2))⁻¹

lemma averagingConst_pos {α : ℝ} (hα : α < 2) : 0 < averagingConst α := by
  have : (2 : ℝ) ^ (α - 2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  exact mul_pos four_pos (inv_pos.mpr (by linarith))

/-- Dyadic layers of the resolvent. -/
private lemma inv_add_sq_le_tsum {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    ENNReal.ofReal ((δ ^ 2 + t ^ 2)⁻¹) ≤
      ∑' k : ℕ, if |t| ≤ 2 ^ k * δ then ENNReal.ofReal (4 * (δ ^ 2)⁻¹ * (4 ^ k)⁻¹) else 0 := by
  have hex : ∃ k : ℕ, |t| ≤ 2 ^ k * δ := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (|t| / δ) one_lt_two
    exact ⟨k, ((div_lt_iff₀ hδ).mp hk).le⟩
  classical
  let k := Nat.find hex
  have hk : |t| ≤ 2 ^ k * δ := Nat.find_spec hex
  refine le_trans ?_ (ENNReal.le_tsum k)
  rw [ite_eq_left hk]
  refine ENNReal.ofReal_le_ofReal ?_
  have hD : 0 < δ ^ 2 := by positivity
  suffices h : δ ^ 2 * 4 ^ k ≤ 4 * (δ ^ 2 + t ^ 2) by
    rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · rw [h0, pow_zero, mul_one]
    nlinarith [sq_nonneg t]
  · have hlt : 2 ^ (k - 1) * δ < |t| := not_le.mp (Nat.find_min hex (Nat.sub_lt h0 one_pos))
    have h1 : (2 ^ (k - 1) * δ) ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (by positivity) hlt.le 2
    have h2 : (4 : ℝ) ^ k = 4 * (2 ^ (k - 1)) ^ 2 := by
      rw [← pow_mul, mul_comm (k - 1) 2, pow_mul]
      norm_num
      rw [← pow_succ', Nat.sub_add_cancel h0]
    rw [h2]
    nlinarith

/-- **Resolvent bound.** For a nondegenerate weight the average of `|δ + 2πi a(v) · ξ|⁻²` decays like
`|ξ|^{-α}`. -/
theorem lintegral_resolventSymbol_le {μ : Measure V} {a : V → X} (ha : Measurable a) {ψ : V → ℂ}
    (hψ : AEStronglyMeasurable ψ μ) {α : ℝ} {C : ℝ≥0} (h : IsNondegenerate μ a ψ α C)
    (hα : α < 2) {δ : ℝ} (hδ : 0 < δ) {ξ : X} (hξ : ξ ≠ 0) :
    ∫⁻ v, ‖ψ v‖ₑ ^ 2 * ‖resolventSymbol δ (a v) ξ‖ₑ ^ 2 ∂μ ≤
      C * ENNReal.ofReal (averagingConst α * δ ^ (α - 2) * (2 * Real.pi * ‖ξ‖) ^ (-α)) := by
  set r : ℝ := 2 * Real.pi * ‖ξ‖ with hr
  have hr0 : 0 < r := by positivity
  let e : X := ‖ξ‖⁻¹ • ξ
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
  have ht : ∀ v, 2 * Real.pi * ⟪ξ, a v⟫ = r * ⟪e, a v⟫ := by
    intro v
    have : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
    simp only [e, hr, real_inner_smul_left]
    field_simp
  let S : ℕ → Set V := fun k => {v | |⟪e, a v⟫| ≤ 2 ^ k * δ / r}
  have hS : ∀ k, MeasurableSet (S k) := fun k =>
    measurableSet_le (by fun_prop) measurable_const
  let c : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (4 * (δ ^ 2)⁻¹ * (4 ^ k)⁻¹)
  have hpt : ∀ v, ‖ψ v‖ₑ ^ 2 * ‖resolventSymbol δ (a v) ξ‖ₑ ^ 2 ≤
      ∑' k, (S k).indicator (fun v => c k * ‖ψ v‖ₑ ^ 2) v := by
    intro v
    have e1 : ‖resolventSymbol δ (a v) ξ‖ₑ ^ 2 =
        ENNReal.ofReal ((δ ^ 2 + (r * ⟪e, a v⟫) ^ 2)⁻¹) := by
      rw [← ht, ← norm_resolventSymbol_sq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [e1, mul_comm]
    refine (mul_le_mul_left (inv_add_sq_le_tsum hδ _) _).trans ?_
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun k => ?_
    have hiff : |r * ⟪e, a v⟫| ≤ 2 ^ k * δ ↔ v ∈ S k := by
      rw [abs_mul, abs_of_pos hr0, mem_ofPred_eq, le_div_iff₀ hr0, mul_comm]
    by_cases hv : v ∈ S k
    · rw [ite_eq_left (hiff.mpr hv), indicator_of_mem hv]
    · rw [ite_eq_right (fun h => hv (hiff.mp h)), indicator_of_notMem hv, zero_mul]
  have hq : (2 : ℝ) ^ (α - 2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hq0 : (0 : ℝ) < 2 ^ (α - 2) := by positivity
  have hterm : ∀ k : ℕ, c k * ENNReal.ofReal ((2 ^ k * δ / r) ^ α) =
      ENNReal.ofReal (4 * δ ^ (α - 2) * r ^ (-α)) * ENNReal.ofReal ((2 ^ (α - 2)) ^ k) := by
    intro k
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    rw [Real.div_rpow (by positivity) hr0.le, Real.mul_rpow h2.le hδ.le, Real.rpow_neg hr0.le,
      Real.rpow_sub hδ, Real.rpow_two, ← Real.rpow_natCast (2 ^ (α - 2)) k, ← Real.rpow_mul two_pos.le,
      sub_mul, Real.rpow_sub two_pos, ← Real.rpow_natCast 2 k, ← Real.rpow_mul two_pos.le,
      mul_comm α (k : ℝ)]
    have h4 : (4 : ℝ) ^ k = 2 ^ ((2 : ℝ) * k) := by
      rw [Real.rpow_mul two_pos.le, Real.rpow_two, Real.rpow_natCast]
      norm_num
    rw [h4]
    field_simp
  calc ∫⁻ v, ‖ψ v‖ₑ ^ 2 * ‖resolventSymbol δ (a v) ξ‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ v, ∑' k, (S k).indicator (fun v => c k * ‖ψ v‖ₑ ^ 2) v ∂μ := lintegral_mono hpt
    _ = ∑' k, ∫⁻ v, (S k).indicator (fun v => c k * ‖ψ v‖ₑ ^ 2) v ∂μ :=
        lintegral_tsum fun k => ((hψ.enorm.pow_const 2).const_mul _).indicator (hS k)
    _ = ∑' k, c k * ∫⁻ v in S k, ‖ψ v‖ₑ ^ 2 ∂μ := by
        refine tsum_congr fun k => ?_
        rw [lintegral_indicator (hS k), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∑' k, c k * (C * ENNReal.ofReal ((2 ^ k * δ / r) ^ α)) :=
        ENNReal.tsum_le_tsum fun k => mul_le_mul_right (h e he _ (by positivity)) _
    _ = C * (ENNReal.ofReal (4 * δ ^ (α - 2) * r ^ (-α)) *
          ∑' k : ℕ, ENNReal.ofReal ((2 ^ (α - 2)) ^ k)) := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun k => ?_
        rw [← hterm k]
        ring
    _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          (summable_geometric_of_lt_one hq0.le hq), tsum_geometric_of_lt_one hq0.le hq,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [averagingConst]
        ring

end Resolvent

section Slab

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The part of a ball between two parallel hyperplanes has volume at most the distance of the
hyperplanes times a constant. -/
theorem volume_slab_le {R : ℝ} (hR : 0 ≤ R) {e : E} (he : ‖e‖ = 1) (s : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    volume {v : E | ‖v‖ ≤ R ∧ |s + ⟪e, v⟫| ≤ ε} ≤
      ENNReal.ofReal (2 * (2 * R) ^ (finrank ℝ E - 1) * ε) := by
  have hE : Nontrivial E := ⟨e, 0, fun h => by simp [h] at he⟩
  have hd : 0 < finrank ℝ E := finrank_pos
  let i₀ : Fin (finrank ℝ E) := ⟨0, hd⟩
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := E)
    (ι := Fin (finrank ℝ E)) (by simp) (v := fun _ => e) (s := {i₀}) (by
      refine ⟨fun _ => he, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩)
  have hb0 : b i₀ = e := hb i₀ rfl
  let T : Fin (finrank ℝ E) → Set ℝ := fun i => if i = i₀ then Icc (-s - ε) (-s + ε) else Icc (-R) R
  have hsub : {v : E | ‖v‖ ≤ R ∧ |s + ⟪e, v⟫| ≤ ε} ⊆
      (fun v => (b.repr v).ofLp) ⁻¹' (univ.pi T) := by
    rintro v ⟨hv, hs⟩
    rw [mem_preimage, mem_univ_pi]
    intro i
    change (b.repr v).ofLp i ∈ T i
    rw [b.repr_apply_apply v i]
    by_cases h : i = i₀
    · simp only [T, ite_eq_left h]
      rw [h, hb0]
      have := abs_le.mp hs
      constructor <;> linarith [this.1, this.2]
    · simp only [T, ite_eq_right h]
      have h1 : |⟪b i, v⟫| ≤ R := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [b.orthonormal.1 i, one_mul]
        exact hv
      exact abs_le.mp h1
  have hT : ∀ i, MeasurableSet (T i) := by
    intro i
    by_cases h : i = i₀ <;> simp [T, h, measurableSet_Icc]
  refine (measure_mono hsub).trans ?_
  have hmp : MeasurePreserving (fun v => (b.repr v).ofLp) volume volume :=
    (PiLp.volume_preserving_ofLp (Fin (finrank ℝ E))).comp b.measurePreserving_repr
  rw [hmp.measure_preimage (MeasurableSet.univ_pi hT).nullMeasurableSet, volume_pi_pi,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
  have h1 : volume (T i₀) = ENNReal.ofReal (2 * ε) := by
    simp only [T, ite_eq_left, Real.volume_Icc]
    congr 1
    ring
  have h2 : ∏ i ∈ Finset.univ.erase i₀, volume (T i) =
      ENNReal.ofReal ((2 * R) ^ (finrank ℝ E - 1)) := by
    rw [Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal (2 * R)) fun i hi => ?_]
    · rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, ENNReal.ofReal_pow (by positivity)]
    · simp only [T, ite_eq_right (Finset.ne_of_mem_erase hi), Real.volume_Icc]
      congr 1
      ring
  rw [h1, h2, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- A bounded weight supported in a ball is nondegenerate with `α = 1` if slabs in that ball have
volume at most linear in their width. -/
theorem isNondegenerate_of_slab {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {a : E → X} (ha : Continuous a) {ψ : E → ℂ} {M : ℝ≥0} (hM : ∀ v, ‖ψ v‖ ≤ M) {R : ℝ}
    (hR : ∀ v, R < ‖v‖ → ψ v = 0) {A : ℝ≥0}
    (hA : ∀ e : X, ‖e‖ = 1 → ∀ ε : ℝ, 0 < ε →
      volume {v : E | ‖v‖ ≤ R ∧ |⟪e, a v⟫| ≤ ε} ≤ ENNReal.ofReal (A * ε)) :
    IsNondegenerate volume a ψ 1 (M ^ 2 * A) := by
  intro e he ε hε
  have hS : MeasurableSet {v : E | |⟪e, a v⟫| ≤ ε} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hT : MeasurableSet {v : E | ‖v‖ ≤ R ∧ |⟪e, a v⟫| ≤ ε} :=
    (isClosed_le continuous_norm continuous_const).measurableSet.inter hS
  calc ∫⁻ v in {v | |⟪e, a v⟫| ≤ ε}, ‖ψ v‖ₑ ^ 2
      = ∫⁻ v, {v | |⟪e, a v⟫| ≤ ε}.indicator (fun v => ‖ψ v‖ₑ ^ 2) v :=
        (lintegral_indicator hS _).symm
    _ ≤ ∫⁻ v, {v : E | ‖v‖ ≤ R ∧ |⟪e, a v⟫| ≤ ε}.indicator (fun _ => (M : ℝ≥0∞) ^ 2) v := by
        refine lintegral_mono fun v => ?_
        by_cases hv : |⟪e, a v⟫| ≤ ε
        · rw [indicator_of_mem (by exact hv)]
          by_cases hvR : ‖v‖ ≤ R
          · rw [indicator_of_mem (by exact ⟨hvR, hv⟩)]
            gcongr
            rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal (hM v)
          · rw [hR v (not_le.mp hvR)]
            simp
        · rw [indicator_of_notMem (by exact hv)]
          exact zero_le
    _ = (M : ℝ≥0∞) ^ 2 * volume {v : E | ‖v‖ ≤ R ∧ |⟪e, a v⟫| ≤ ε} := by
        rw [lintegral_indicator_const hT]
    _ ≤ (M : ℝ≥0∞) ^ 2 * ENNReal.ofReal (A * ε) := by gcongr; exact hA e he ε hε
    _ = _ := by
        rw [Real.rpow_one, ENNReal.ofReal_mul (NNReal.coe_nonneg A), ENNReal.ofReal_coe_nnreal]
        push_cast
        ring

/-- **Stationary transport.** For `v · ∇ₓ` every bounded compactly supported weight is nondegenerate
with `α = 1`. -/
theorem isNondegenerate_id {ψ : E → ℂ} {M R : ℝ≥0} (hM : ∀ v, ‖ψ v‖ ≤ M)
    (hR : ∀ v, (R : ℝ) < ‖v‖ → ψ v = 0) :
    IsNondegenerate volume (id : E → E) ψ 1 (M ^ 2 * (2 * (2 * R) ^ (finrank ℝ E - 1))) := by
  refine isNondegenerate_of_slab continuous_id hM hR fun e he ε hε => ?_
  have := volume_slab_le R.2 he 0 hε.le
  simpa using this

/-- The space-time velocity `(1, v)` of the transport operator `∂ₜ + v · ∇ₓ`. -/
def spacetimeVelocity (v : E) : WithLp 2 (ℝ × E) := WithLp.toLp 2 (1, v)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma continuous_spacetimeVelocity : Continuous (spacetimeVelocity : E → WithLp 2 (ℝ × E)) :=
  (WithLp.prod_continuous_toLp 2 ℝ E).comp (by fun_prop)

/-- **Time-dependent transport.** For `∂ₜ + v · ∇ₓ` every bounded compactly supported weight is
nondegenerate with `α = 1`. -/
theorem exists_isNondegenerate_spacetimeVelocity {ψ : E → ℂ} {M R : ℝ≥0} (hM : ∀ v, ‖ψ v‖ ≤ M)
    (hR : ∀ v, (R : ℝ) < ‖v‖ → ψ v = 0) :
    ∃ C, IsNondegenerate volume (spacetimeVelocity : E → WithLp 2 (ℝ × E)) ψ 1 C := by
  set d := finrank ℝ E
  -- the frequency is mostly spatial if `‖η‖ ≥ c`, and mostly temporal otherwise
  let c : ℝ := (2 * (1 + R))⁻¹
  have hR0 : (0 : ℝ) ≤ R := R.2
  have hc : 0 < c := by positivity
  have hcR : c * R ≤ 1 / 2 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have hc2 : c ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    linarith
  let B : ℝ≥0 := (volume (closedBall (0 : E) R)).toNNReal
  have hB : volume (closedBall (0 : E) R) = B :=
    (ENNReal.coe_toNNReal measure_closedBall_lt_top.ne).symm
  let A : ℝ≥0 := ⟨2 * (2 * R) ^ (d - 1) / c, by positivity⟩ + 4 * B
  have hA : (A : ℝ) = 2 * (2 * R) ^ (d - 1) / c + 4 * B := rfl
  refine ⟨_, isNondegenerate_of_slab continuous_spacetimeVelocity hM hR (A := A)
    fun e he ε hε => ?_⟩
  have hin : ∀ v, ⟪e, spacetimeVelocity v⟫ = e.fst + ⟪e.snd, v⟫ := by
    intro v
    rw [WithLp.prod_inner_apply]
    simp [spacetimeVelocity]
  simp only [hin]
  have hnorm : e.fst ^ 2 + ‖e.snd‖ ^ 2 = 1 := by
    have := WithLp.prod_norm_sq_eq_of_L2 e
    rw [he, Real.norm_eq_abs, sq_abs] at this
    linarith
  rcases le_or_gt c ‖e.snd‖ with h | h
  · have hη : 0 < ‖e.snd‖ := hc.trans_le h
    have hsub : {v : E | ‖v‖ ≤ R ∧ |e.fst + ⟪e.snd, v⟫| ≤ ε} ⊆
        {v : E | ‖v‖ ≤ R ∧ |e.fst / ‖e.snd‖ + ⟪‖e.snd‖⁻¹ • e.snd, v⟫| ≤ ε / c} := by
      rintro v ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have : e.fst / ‖e.snd‖ + ⟪‖e.snd‖⁻¹ • e.snd, v⟫ = (e.fst + ⟪e.snd, v⟫) / ‖e.snd‖ := by
        rw [real_inner_smul_left]
        field_simp
      rw [this, abs_div, abs_of_pos hη]
      exact div_le_div₀ hε.le h2 hc h
    refine (measure_mono hsub).trans ((volume_slab_le hR0 ?_ _ (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_))
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hη.ne']
    · rw [hA, add_mul]
      have : 0 ≤ 4 * (B : ℝ) * ε := by positivity
      have e1 : 2 * (2 * (R : ℝ)) ^ (finrank ℝ E - 1) * (ε / c) =
          2 * (2 * R) ^ (d - 1) / c * ε := by ring
      linarith
  · rcases lt_or_ge ε (1 / 4) with h4 | h4
    · have hempty : {v : E | ‖v‖ ≤ R ∧ |e.fst + ⟪e.snd, v⟫| ≤ ε} = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        rintro v ⟨h1, h2⟩
        have h3 : |⟪e.snd, v⟫| ≤ 1 / 2 := by
          refine (abs_real_inner_le_norm _ _).trans (le_trans ?_ hcR)
          exact mul_le_mul h.le h1 (norm_nonneg _) hc.le
        have h5 : |e.fst| < 3 / 4 := by
          have : |e.fst| ≤ |e.fst + ⟪e.snd, v⟫| + |⟪e.snd, v⟫| := by
            have := abs_sub (e.fst + ⟪e.snd, v⟫) ⟪e.snd, v⟫
            rwa [add_sub_cancel_right] at this
          linarith
        have h6 : e.fst ^ 2 < (3 / 4) ^ 2 := by
          rw [← sq_abs]
          exact pow_lt_pow_left₀ h5 (abs_nonneg _) two_ne_zero
        have h7 : ‖e.snd‖ ^ 2 ≤ (1 / 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (h.le.trans hc2) 2
        norm_num at h6 h7
        linarith
      rw [hempty, measure_empty]
      exact zero_le
    · refine (measure_mono (t := closedBall (0 : E) R) fun v hv => by simpa using hv.1).trans ?_
      rw [hB, ← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hA, add_mul]
      have h1 : 0 ≤ 2 * (2 * (R : ℝ)) ^ (d - 1) / c * ε := by positivity
      have h2 : (B : ℝ) * 1 ≤ B * (4 * ε) := mul_le_mul_of_nonneg_left (by linarith) B.2
      linarith

end Slab

end TruthMines.Core.Analysis.FluidKinetic
