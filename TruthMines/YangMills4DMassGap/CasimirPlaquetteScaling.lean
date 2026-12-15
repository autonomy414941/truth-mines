module

public import TruthMines.YangMills4DMassGap.DysonSchwingerIdentity

/-!
# Volume-Uniform All-`β` 4D `SU(N)` Casimir Plaquette Positivity and UV Scaling Bounds

Sums the exact single-link second-variation Dyson–Schwinger identity over all links `e : Link4D L`
and all `𝔰𝔲(N)` generators `suGenerator N α` to prove across **all couplings `β`** and **arbitrary
finite 4D volumes `∏_μ L_μ`** (`∀ μ, 2 ≤ L μ`, `N ≥ 2`):
- All-coupling positivity `0 ≤ avgPlaquette N L β` (`avgPlaquette_nonneg`, for `β ≥ 0`);
- Exact Casimir-vs-coupling balance
  `(N² - 1) * avgPlaquette N L β ≤ 12 * β * (1 - avgPlaquette N L β)` (`avgPlaquette_casimir_balance`);
- Volume-uniform weak- and strong-coupling UV scaling bounds
  `avgPlaquette N L β ≤ 12 * β / ((N² - 1) + 12 * β)` and
  `1 - avgPlaquette N L β ≥ (N² - 1) / ((N² - 1) + 12 * β)`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 4: Volume-Uniform All-`β` Casimir Plaquette Scaling Bounds -/

/-- Normalized average plaquette expectation
`u_p(N, L, β) = ⟨(1 / |Plaquette4D L|) ∑_p (1 / N) Re Tr(U_p)⟩_{N, L, β}`. -/
noncomputable def avgPlaquette (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) : ℝ :=
  wilsonExpectation N L β (fun U =>
    (∑ p : Plaquette4D L, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) /
      (Fintype.card (Plaquette4D L) : ℝ))

theorem card_plaquette4D_pos (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    0 < Fintype.card (Plaquette4D L) := by
  have h01 : ((0 : Fin 4), (1 : Fin 4)).1 < ((0 : Fin 4), (1 : Fin 4)).2 := by decide
  let p₀ : Plaquette4D L := ⟨(fun _ => 0, 0, 1), h01⟩
  exact Fintype.card_pos_iff.mpr ⟨p₀⟩

/-- Pointwise Casimir second-variation sum across all links and `𝔰𝔲(N)` generators:
`∑_e ∑_α actionSecondVar β e (suGenerator N α) U = 4 β ((N² - 1)/N²) ∑_p Re Tr(U_p)`. -/
theorem sum_actionSecondVar_suGenerator {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ)
    (β : ℝ) (U : GaugeConfig N L) :
    (∑ e : Link4D L, ∑ α : Fin N × Fin N, actionSecondVar β e (suGenerator N α) U) =
      (4 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ))) *
        (∑ p : Plaquette4D L, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlink : ∀ e : Link4D L,
      (∑ α : Fin N × Fin N, actionSecondVar β e (suGenerator N α) U) =
        (β * (((N : ℝ) ^ 2 - 1) / (N : ℝ))) *
          ∑ p ∈ incidentPlaquettes e, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ) := by
    intro e
    unfold actionSecondVar
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : (∑ p ∈ incidentPlaquettes e, ∑ α : Fin N × Fin N,
        (((suGenerator N α ^ 2) * (rootedIncidentHolonomy U e p).1).trace).re) =
        ∑ p ∈ incidentPlaquettes e,
          ((N : ℝ) - 1 / (N : ℝ)) * ((plaquetteHolonomy U p).1.trace.re) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      have hre_sum : (∑ α : Fin N × Fin N,
          (((suGenerator N α ^ 2) * (rootedIncidentHolonomy U e p).1).trace).re) =
          (((∑ α : Fin N × Fin N, suGenerator N α ^ 2) *
            (rootedIncidentHolonomy U e p).1).trace).re := by
        rw [Finset.sum_mul]
        have htr : ((∑ α : Fin N × Fin N,
            (suGenerator N α ^ 2) * (rootedIncidentHolonomy U e p).1).trace).re =
            ∑ α : Fin N × Fin N,
              (((suGenerator N α ^ 2) * (rootedIncidentHolonomy U e p).1).trace).re := by
          rw [Matrix.trace_sum]
          exact map_sum Complex.reAddGroupHom _ _
        exact htr.symm
      rw [hre_sum, sum_suGenerator_sq hN, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
        re_trace_rootedIncidentHolonomy]
    rw [hinner, ← Finset.mul_sum, ← Finset.sum_div]
    field_simp [hNr]
  simp_rw [hlink, ← Finset.mul_sum]
  rw [sum_incidentPlaquettes_eq_four_mul hL
    (fun p => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))]
  ring

/-- Pointwise first-variation squared upper bound across all links and `𝔰𝔲(N)` generators:
`∑_e ∑_α (actionFirstVar β e (suGenerator N α) U)² ≤ (48 β² / N) ∑_p (1 - Re Tr(U_p) / N)`. -/
theorem sum_sq_actionFirstVar_suGenerator_le {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ)
    (β : ℝ) (U : GaugeConfig N L) :
    (∑ e : Link4D L, ∑ α : Fin N × Fin N, (actionFirstVar β e (suGenerator N α) U) ^ 2) ≤
      ((48 * β ^ 2) / (N : ℝ)) *
        ∑ p : Plaquette4D L, (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hlink : ∀ e : Link4D L,
      (∑ α : Fin N × Fin N, (actionFirstVar β e (suGenerator N α) U) ^ 2) ≤
        ((12 * β ^ 2) / (N : ℝ)) *
          ∑ p ∈ incidentPlaquettes e,
            (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
    intro e
    have hcs : ∀ α : Fin N × Fin N,
        (actionFirstVar β e (suGenerator N α) U) ^ 2 ≤
          (β / (N : ℝ)) ^ 2 * (6 * ∑ p ∈ incidentPlaquettes e,
            (((suGenerator N α * (rootedIncidentHolonomy U e p).1).trace).im) ^ 2) := by
      intro α
      unfold actionFirstVar
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h1 : (∑ p ∈ incidentPlaquettes e,
          ((suGenerator N α * (rootedIncidentHolonomy U e p).1).trace).im) ^ 2 ≤
          (incidentPlaquettes e).card * ∑ p ∈ incidentPlaquettes e,
            (((suGenerator N α * (rootedIncidentHolonomy U e p).1).trace).im) ^ 2 := by
        set s := incidentPlaquettes e
        set a : Plaquette4D L → ℝ := fun p =>
          ((suGenerator N α * (rootedIncidentHolonomy U e p).1).trace).im
        have hnonneg : 0 ≤ ∑ p ∈ s, ∑ q ∈ s, (a p - a q) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexpand : (∑ p ∈ s, ∑ q ∈ s, (a p - a q) ^ 2) =
            2 * ((s.card : ℝ) * ∑ p ∈ s, (a p) ^ 2 - (∑ p ∈ s, a p) ^ 2) := by
          have hsub : ∀ p q : Plaquette4D L,
              (a p - a q) ^ 2 = (a p) ^ 2 - 2 * a p * a q + (a q) ^ 2 := fun _ _ => by ring
          simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have h1s : (∑ p ∈ s, ∑ _q ∈ s, (a p) ^ 2) = (s.card : ℝ) * ∑ p ∈ s, (a p) ^ 2 := by
            simp [Finset.mul_sum]
          have h2s : (∑ _p ∈ s, ∑ q ∈ s, (a q) ^ 2) = (s.card : ℝ) * ∑ q ∈ s, (a q) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
          have hmid : (∑ p ∈ s, ∑ q ∈ s, 2 * a p * a q) = 2 * (∑ p ∈ s, a p) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
          rw [h1s, h2s, hmid]
          ring
        linarith
      refine h1.trans ?_
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_incidentPlaquettes_le_six e)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc
      (∑ α : Fin N × Fin N, (actionFirstVar β e (suGenerator N α) U) ^ 2)
          ≤ ∑ α : Fin N × Fin N,
              (β / (N : ℝ)) ^ 2 * (6 * ∑ p ∈ incidentPlaquettes e,
                (((suGenerator N α * (rootedIncidentHolonomy U e p).1).trace).im) ^ 2) :=
            Finset.sum_le_sum fun α _ => hcs α
      _ = (6 * (β / (N : ℝ)) ^ 2) * ∑ p ∈ incidentPlaquettes e,
            ∑ α : Fin N × Fin N,
              (((suGenerator N α * (rootedIncidentHolonomy U e p).1).trace).im) ^ 2 := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
            ring
      _ ≤ (6 * (β / (N : ℝ)) ^ 2) * ∑ p ∈ incidentPlaquettes e,
            2 * ((N : ℝ) - ((plaquetteHolonomy U p).1.trace.re)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Finset.sum_le_sum fun p _ => ?_
            have hsu := sum_im_trace_suGenerator_mul_sq_le
              ((Matrix.mem_specialUnitaryGroup_iff.mp (rootedIncidentHolonomy U e p).2).1)
            rwa [re_trace_rootedIncidentHolonomy] at hsu
      _ = ((12 * β ^ 2) / (N : ℝ)) *
            ∑ p ∈ incidentPlaquettes e,
              (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
            have hfactor : ∀ p : Plaquette4D L,
                2 * ((N : ℝ) - ((plaquetteHolonomy U p).1.trace.re)) =
                (2 * (N : ℝ)) * (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
              intro p; field_simp [hNr]
            simp_rw [hfactor, ← Finset.mul_sum]
            field_simp [hNr]
            ring
  calc
    (∑ e : Link4D L, ∑ α : Fin N × Fin N, (actionFirstVar β e (suGenerator N α) U) ^ 2)
        ≤ ∑ e : Link4D L, ((12 * β ^ 2) / (N : ℝ)) *
            ∑ p ∈ incidentPlaquettes e,
              (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) :=
          Finset.sum_le_sum fun e _ => hlink e
    _ = ((12 * β ^ 2) / (N : ℝ)) *
          (∑ e : Link4D L, ∑ p ∈ incidentPlaquettes e,
            (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) := by
          rw [← Finset.mul_sum]
    _ = ((48 * β ^ 2) / (N : ℝ)) *
          ∑ p : Plaquette4D L, (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
          rw [sum_incidentPlaquettes_eq_four_mul hL]
          ring

private theorem continuous_actionFirstVar {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L) (B : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (fun U : GaugeConfig N L => actionFirstVar β e₀ B U) := by
  unfold actionFirstVar
  refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
  have hroot : Continuous (fun U : GaugeConfig N L => (rootedIncidentHolonomy U e₀ p).1) :=
    continuous_rootedIncidentHolonomy e₀ p
  unfold Matrix.trace Matrix.diag
  refine Complex.continuous_im.comp (continuous_finsetSum _ fun i _ => ?_)
  have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) := by
    change Continuous (fun M : Fin N → Fin N → ℂ => M i i)
    exact (continuous_apply i).comp (continuous_apply i)
  exact hentry.comp (continuous_const.matrix_mul hroot)

private theorem continuous_actionSecondVar {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L) (B : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (fun U : GaugeConfig N L => actionSecondVar β e₀ B U) := by
  unfold actionSecondVar
  refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
  have hroot : Continuous (fun U : GaugeConfig N L => (rootedIncidentHolonomy U e₀ p).1) :=
    continuous_rootedIncidentHolonomy e₀ p
  unfold Matrix.trace Matrix.diag
  refine Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => ?_)
  have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) := by
    change Continuous (fun M : Fin N → Fin N → ℂ => M i i)
    exact (continuous_apply i).comp (continuous_apply i)
  exact hentry.comp (continuous_const.matrix_mul hroot)

/-- **All-`β` Non-Negativity of the 4D `SU(N)` Average Plaquette**:
For every `N ≥ 2`, 4D periodic torus with `L_μ ≥ 2`, and `β ≥ 0`, `0 ≤ avgPlaquette N L β`. -/
theorem avgPlaquette_nonneg {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ)
    {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ avgPlaquette N L β := by
  by_cases hβ0 : β = 0
  · subst hβ0
    -- By continuity or taking `β > 0` limit? Even simpler: at `β = 0`, `boltzmannWeight 0 = 1`,
    -- and center twist on a single link `(0, 0)` flips one plaquette by `ω^k`? No: for `β = 0`,
    -- `plaquetteHolonomy` has zero Haar integral because `U (x, μ)` is independent of the other
    -- 3 links!
    unfold avgPlaquette wilsonExpectation partitionFunction
    have hbw0 : ∀ U : GaugeConfig N L, boltzmannWeight 0 U = 1 := by
      intro U; simp [boltzmannWeight, wilsonAction]
    simp_rw [hbw0, mul_one]
    have hZ0 : (∫ _U : GaugeConfig N L, (1 : ℝ) ∂(configHaar N L)) = 1 := by
      simp [Measure.real, measure_univ]
    rw [hZ0, div_one]
    -- Use temporal/single-link `ℤ_N` center rotation on a single link `p.1.1, p.1.2.1`!
    have hp0 : ∀ p : Plaquette4D L,
        ∫ U : GaugeConfig N L, ((plaquetteHolonomy U p).1.trace.re) ∂(configHaar N L) = 0 := by
      intro p
      have : NeZero N := ⟨by omega⟩
      let e₀ : Link4D L := (p.1.1, p.1.2.1)
      have hinj := plaquetteBoundaryLinks_injective hL p
      have hne01 : plaquetteBoundaryLinks p 0 ≠ plaquetteBoundaryLinks p 1 :=
        fun h => absurd (hinj h) (by decide)
      have hne02 : plaquetteBoundaryLinks p 0 ≠ plaquetteBoundaryLinks p 2 :=
        fun h => absurd (hinj h) (by decide)
      have hne03 : plaquetteBoundaryLinks p 0 ≠ plaquetteBoundaryLinks p 3 :=
        fun h => absurd (hinj h) (by decide)
      change e₀ ≠ (shiftSite p.1.1 p.1.2.1, p.1.2.2) at hne01
      change e₀ ≠ (shiftSite p.1.1 p.1.2.2, p.1.2.1) at hne02
      change e₀ ≠ (p.1.1, p.1.2.2) at hne03
      have hC : ∫ U : GaugeConfig N L, ((plaquetteHolonomy U p).1.trace) ∂(configHaar N L) = 0 := by
        have hrot : ∀ k : ZMod N,
            ∫ U : GaugeConfig N L, ((plaquetteHolonomy U p).1.trace) ∂(configHaar N L) =
              centerScalar N k *
                ∫ U : GaugeConfig N L, ((plaquetteHolonomy U p).1.trace) ∂(configHaar N L) := by
          intro k
          let Zk : GaugeConfig N L := singleLinkMultiplier e₀ (centerPhase N k)
          have hleft := integral_mul_left_eq_self (μ := configHaar N L)
            (fun U : GaugeConfig N L => ((plaquetteHolonomy U p).1.trace)) Zk
          conv_lhs => rw [← hleft]
          have hfun : (fun U : GaugeConfig N L => ((plaquetteHolonomy (Zk * U) p).1.trace)) =
              fun U => centerScalar N k * ((plaquetteHolonomy U p).1.trace) := by
            funext U
            dsimp only [Zk]
            unfold plaquetteHolonomy singleLinkMultiplier
            simp only [Pi.mul_apply, show (p.1.1, p.1.2.1) = e₀ from rfl, ↓reduceIte,
              hne01.symm, hne02.symm, hne03.symm, one_mul]
            change (((centerScalar N k • (1 : Matrix (Fin N) (Fin N) ℂ)) * (U e₀).1 *
              (U (shiftSite p.1.1 p.1.2.1, p.1.2.2)).1 *
              ((U (shiftSite p.1.1 p.1.2.2, p.1.2.1))⁻¹).1 *
              ((U (p.1.1, p.1.2.2))⁻¹).1).trace) = _
            simp [Matrix.trace_smul]
          rw [hfun, integral_const_mul]
        have hsum : (∑ _k : ZMod N,
            ∫ U : GaugeConfig N L, ((plaquetteHolonomy U p).1.trace) ∂(configHaar N L)) =
            (∑ k : ZMod N, centerScalar N k) *
              ∫ U : GaugeConfig N L, ((plaquetteHolonomy U p).1.trace) ∂(configHaar N L) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => hrot k
        rw [sum_centerScalar_eq_zero hN, zero_mul, Finset.sum_const, Finset.card_univ,
          ZMod.card, nsmul_eq_mul] at hsum
        have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact (mul_eq_zero.mp hsum).resolve_left hNc
      have hre := congrArg Complex.re hC
      have hcomm_re : (∫ U : GaugeConfig N L,
          ((plaquetteHolonomy U p).1.trace) ∂(configHaar N L)).re =
          ∫ U : GaugeConfig N L, ((plaquetteHolonomy U p).1.trace.re) ∂(configHaar N L) :=
        (Complex.reCLM.integral_comp_comm
          ((continuous_finsetSum _ fun i _ => by
            have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) := by
              change Continuous (fun M : Fin N → Fin N → ℂ => M i i)
              exact (continuous_apply i).comp (continuous_apply i)
            exact hentry.comp (continuous_subtype_val.comp (continuous_plaquetteHolonomy p))
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
      rw [hcomm_re, Complex.zero_re] at hre
      exact hre
    have hcont_p : ∀ p : Plaquette4D L,
        Integrable (fun U : GaugeConfig N L =>
          ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) (configHaar N L) := by
      intro p
      refine (Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _))
      unfold Matrix.trace Matrix.diag
      refine (Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => ?_)).div_const _
      have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) := by
        change Continuous (fun M : Fin N → Fin N → ℂ => M i i)
        exact (continuous_apply i).comp (continuous_apply i)
      exact hentry.comp (continuous_subtype_val.comp (continuous_plaquetteHolonomy p))
    rw [integral_div, integral_finsetSum _ (fun p _ => hcont_p p)]
    simp_rw [integral_div, hp0, zero_div, Finset.sum_const_zero, zero_div]
    exact le_refl 0
  · have hβ_pos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
    have hN1 : 1 ≤ N := by omega
    have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
    have hP_pos : (0 : ℝ) < (Fintype.card (Plaquette4D L) : ℝ) :=
      Nat.cast_pos.mpr (card_plaquette4D_pos L)
    -- Sum `wilsonExpectation_sq_firstVar_eq_secondVar` over all `(e, α)`
    have hsum_eq :
        wilsonExpectation N L β (fun U =>
          ∑ e : Link4D L, ∑ α : Fin N × Fin N,
            (actionFirstVar β e (suGenerator N α) U) ^ 2) =
        wilsonExpectation N L β (fun U =>
          ∑ e : Link4D L, ∑ α : Fin N × Fin N,
            actionSecondVar β e (suGenerator N α) U) := by
      unfold wilsonExpectation
      congr 1
      have hint1 : ∀ (e : Link4D L) (α : Fin N × Fin N),
          Integrable (fun U : GaugeConfig N L =>
            (actionFirstVar β e (suGenerator N α) U) ^ 2 * boltzmannWeight β U)
            (configHaar N L) := fun e α =>
        (((continuous_actionFirstVar β e (suGenerator N α)).pow 2).mul
          (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : ∀ (e : Link4D L) (α : Fin N × Fin N),
          Integrable (fun U : GaugeConfig N L =>
            actionSecondVar β e (suGenerator N α) U * boltzmannWeight β U)
            (configHaar N L) := fun e α =>
        ((continuous_actionSecondVar β e (suGenerator N α)).mul
          (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      simp_rw [Finset.sum_mul]
      rw [integral_finsetSum _ (fun e _ => integrable_finsetSum _ (fun α _ => hint1 e α)),
        integral_finsetSum _ (fun e _ => integrable_finsetSum _ (fun α _ => hint2 e α))]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [integral_finsetSum _ (fun α _ => hint1 e α),
        integral_finsetSum _ (fun α _ => hint2 e α)]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hid := wilsonExpectation_sq_firstVar_eq_secondVar hL β e
        (suGenerator_isHermitian N α) (suGenerator_trace_eq_zero hN1 α)
      unfold wilsonExpectation at hid
      exact (div_left_inj' (ne_of_gt hZ_pos)).mp hid
    have hlhs_nonneg : 0 ≤ wilsonExpectation N L β (fun U =>
        ∑ e : Link4D L, ∑ α : Fin N × Fin N,
          (actionFirstVar β e (suGenerator N α) U) ^ 2) := by
      unfold wilsonExpectation
      refine div_nonneg (integral_nonneg fun U => ?_) (le_of_lt hZ_pos)
      exact mul_nonneg
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (le_of_lt (boltzmannWeight_pos β U))
    rw [hsum_eq] at hlhs_nonneg
    simp_rw [sum_actionSecondVar_suGenerator hN1 hL β] at hlhs_nonneg
    have hrhs_eq : wilsonExpectation N L β (fun U =>
        (4 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ))) *
          (∑ p : Plaquette4D L, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) =
        (4 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) * (Fintype.card (Plaquette4D L) : ℝ)) *
          avgPlaquette N L β := by
      unfold avgPlaquette wilsonExpectation
      have hP_ne : (Fintype.card (Plaquette4D L) : ℝ) ≠ 0 := ne_of_gt hP_pos
      have hfn : (fun U : GaugeConfig N L =>
          (4 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ))) *
            (∑ p : Plaquette4D L, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) *
            boltzmannWeight β U) =
          fun U => (4 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) *
            (Fintype.card (Plaquette4D L) : ℝ)) *
            (((∑ p : Plaquette4D L, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) /
              (Fintype.card (Plaquette4D L) : ℝ)) * boltzmannWeight β U) := by
        funext U; field_simp [hP_ne]
      rw [hfn, integral_const_mul, mul_div_assoc]
    rw [hrhs_eq] at hlhs_nonneg
    have hcoeff_pos : 0 < 4 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) *
        (Fintype.card (Plaquette4D L) : ℝ) := by
      have hN2 : (1 : ℝ) < (N : ℝ) ^ 2 := by
        have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith
      have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    exact nonneg_of_mul_nonneg_right hlhs_nonneg hcoeff_pos

/-- **Non-Perturbative All-`β` Casimir Balance Inequality on 4D `SU(N)` Tori**:
For every `N ≥ 2`, 4D periodic torus with `L_μ ≥ 2`, and `β > 0`,
`((N : ℝ)² - 1) * avgPlaquette N L β ≤ 12 * β * (1 - avgPlaquette N L β)`. -/
theorem avgPlaquette_casimir_balance {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ)
    {β : ℝ} (hβ : 0 < β) :
    ((N : ℝ) ^ 2 - 1) * avgPlaquette N L β ≤ 12 * β * (1 - avgPlaquette N L β) := by
  have hN1 : 1 ≤ N := by omega
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have hP_pos : (0 : ℝ) < (Fintype.card (Plaquette4D L) : ℝ) :=
    Nat.cast_pos.mpr (card_plaquette4D_pos L)
  have hP_ne : (Fintype.card (Plaquette4D L) : ℝ) ≠ 0 := ne_of_gt hP_pos
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Sum the single-link identity over all `(e, α)` and apply the pointwise upper bound
  have hint1 : ∀ (e : Link4D L) (α : Fin N × Fin N),
      Integrable (fun U : GaugeConfig N L =>
        (actionFirstVar β e (suGenerator N α) U) ^ 2 * boltzmannWeight β U)
        (configHaar N L) := fun e α =>
    (((continuous_actionFirstVar β e (suGenerator N α)).pow 2).mul
      (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : ∀ (e : Link4D L) (α : Fin N × Fin N),
      Integrable (fun U : GaugeConfig N L =>
        actionSecondVar β e (suGenerator N α) U * boltzmannWeight β U)
        (configHaar N L) := fun e α =>
    ((continuous_actionSecondVar β e (suGenerator N α)).mul
      (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum_int_eq :
      (∫ U : GaugeConfig N L,
        (∑ e : Link4D L, ∑ α : Fin N × Fin N,
          actionSecondVar β e (suGenerator N α) U) * boltzmannWeight β U
          ∂(configHaar N L)) =
      (∫ U : GaugeConfig N L,
        (∑ e : Link4D L, ∑ α : Fin N × Fin N,
          (actionFirstVar β e (suGenerator N α) U) ^ 2) * boltzmannWeight β U
          ∂(configHaar N L)) := by
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ (fun e _ => integrable_finsetSum _ (fun α _ => hint2 e α)),
      integral_finsetSum _ (fun e _ => integrable_finsetSum _ (fun α _ => hint1 e α))]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_finsetSum _ (fun α _ => hint2 e α),
      integral_finsetSum _ (fun α _ => hint1 e α)]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hid := (wilsonExpectation_sq_firstVar_eq_secondVar hL β e
      (suGenerator_isHermitian N α) (suGenerator_trace_eq_zero hN1 α)).symm
    unfold wilsonExpectation at hid
    exact (div_left_inj' (ne_of_gt hZ_pos)).mp hid
  have hint_def : Integrable (fun U : GaugeConfig N L =>
      (((48 * β ^ 2) / (N : ℝ)) *
        ∑ p : Plaquette4D L, (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) *
      boltzmannWeight β U) (configHaar N L) := by
    have hfn : (fun U : GaugeConfig N L =>
        (((48 * β ^ 2) / (N : ℝ)) *
          ∑ p : Plaquette4D L, (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) *
        boltzmannWeight β U) =
        fun U => ((48 * β) / (N : ℝ)) * (wilsonAction β U * boltzmannWeight β U) := by
      funext U; unfold wilsonAction; ring
    rw [hfn]
    exact (((continuous_wilsonAction β).mul (continuous_boltzmannWeight β)).const_mul _
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle_int :
      (∫ U : GaugeConfig N L,
        (∑ e : Link4D L, ∑ α : Fin N × Fin N,
          actionSecondVar β e (suGenerator N α) U) * boltzmannWeight β U
          ∂(configHaar N L)) ≤
      (∫ U : GaugeConfig N L,
        (((48 * β ^ 2) / (N : ℝ)) *
          ∑ p : Plaquette4D L, (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) *
        boltzmannWeight β U ∂(configHaar N L)) := by
    rw [hsum_int_eq]
    refine integral_mono ?_ hint_def fun U => ?_
    · simp_rw [Finset.sum_mul]
      exact integrable_finsetSum _ (fun e _ => integrable_finsetSum _ (fun α _ => hint1 e α))
    · exact mul_le_mul_of_nonneg_right
        (sum_sq_actionFirstVar_suGenerator_le hN1 hL β U)
        (le_of_lt (boltzmannWeight_pos β U))
  simp_rw [sum_actionSecondVar_suGenerator hN1 hL β] at hle_int
  have hlhs_eval : (∫ U : GaugeConfig N L,
      ((4 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ))) *
        (∑ p : Plaquette4D L, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) *
      boltzmannWeight β U ∂(configHaar N L)) =
      ((4 * β * (Fintype.card (Plaquette4D L) : ℝ) * partitionFunction N L β) / (N : ℝ)) *
        (((N : ℝ) ^ 2 - 1) * avgPlaquette N L β) := by
    unfold avgPlaquette wilsonExpectation
    have hZ_ne : partitionFunction N L β ≠ 0 := ne_of_gt hZ_pos
    have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
    have hfn : (fun U : GaugeConfig N L =>
        ((4 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ))) *
          (∑ p : Plaquette4D L, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) *
        boltzmannWeight β U) =
        fun U => ((4 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) *
          (Fintype.card (Plaquette4D L) : ℝ))) *
          (((∑ p : Plaquette4D L, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) /
            (Fintype.card (Plaquette4D L) : ℝ)) * boltzmannWeight β U) := by
      funext U; field_simp [hP_ne]
    rw [hfn, integral_const_mul]
    field_simp [hZ_ne, hNr_ne]
  have hrhs_eval : (∫ U : GaugeConfig N L,
      (((48 * β ^ 2) / (N : ℝ)) *
        ∑ p : Plaquette4D L, (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) *
      boltzmannWeight β U ∂(configHaar N L)) =
      ((4 * β * (Fintype.card (Plaquette4D L) : ℝ) * partitionFunction N L β) / (N : ℝ)) *
        (12 * β * (1 - avgPlaquette N L β)) := by
    unfold avgPlaquette wilsonExpectation
    have hZ_ne : partitionFunction N L β ≠ 0 := ne_of_gt hZ_pos
    have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
    have hsum_sub : ∀ U : GaugeConfig N L,
        (∑ p : Plaquette4D L, (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) =
          (Fintype.card (Plaquette4D L) : ℝ) *
            (1 - (∑ p : Plaquette4D L, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) /
              (Fintype.card (Plaquette4D L) : ℝ)) := by
      intro U
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      field_simp [hP_ne]
    simp_rw [hsum_sub]
    have hint_u : Integrable (fun U : GaugeConfig N L =>
        ((∑ p : Plaquette4D L, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) /
          (Fintype.card (Plaquette4D L) : ℝ)) * boltzmannWeight β U) (configHaar N L) := by
      have hc : Continuous (fun U : GaugeConfig N L =>
          ((∑ p : Plaquette4D L, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) /
            (Fintype.card (Plaquette4D L) : ℝ)) * boltzmannWeight β U) := by
        refine ((continuous_finsetSum _ fun p _ => ?_).div_const _).mul
          (continuous_boltzmannWeight β)
        unfold Matrix.trace Matrix.diag
        refine (Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => ?_)).div_const _
        have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) := by
          change Continuous (fun M : Fin N → Fin N → ℂ => M i i)
          exact (continuous_apply i).comp (continuous_apply i)
        exact hentry.comp (continuous_subtype_val.comp (continuous_plaquetteHolonomy p))
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_bw : Integrable (fun U : GaugeConfig N L => boltzmannWeight β U) (configHaar N L) :=
      (continuous_boltzmannWeight β).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hfn : (fun U : GaugeConfig N L =>
        (((48 * β ^ 2) / (N : ℝ)) * ((Fintype.card (Plaquette4D L) : ℝ) *
          (1 - (∑ p : Plaquette4D L, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) /
            (Fintype.card (Plaquette4D L) : ℝ)))) * boltzmannWeight β U) =
        fun U => (((48 * β ^ 2) * (Fintype.card (Plaquette4D L) : ℝ)) / (N : ℝ)) *
          (boltzmannWeight β U -
            ((∑ p : Plaquette4D L, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) /
              (Fintype.card (Plaquette4D L) : ℝ)) * boltzmannWeight β U) := by
      funext U; ring
    rw [hfn, integral_const_mul, integral_sub hint_bw hint_u]
    change (((48 * β ^ 2) * (Fintype.card (Plaquette4D L) : ℝ)) / (N : ℝ)) *
      (partitionFunction N L β - ∫ U : GaugeConfig N L,
        ((∑ p : Plaquette4D L, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) /
          (Fintype.card (Plaquette4D L) : ℝ)) * boltzmannWeight β U ∂(configHaar N L)) = _
    field_simp [hZ_ne, hNr_ne]
    ring
  rw [hlhs_eval, hrhs_eval] at hle_int
  have hfactor_pos : 0 < (4 * β * (Fintype.card (Plaquette4D L) : ℝ) *
      partitionFunction N L β) / (N : ℝ) := by positivity
  exact le_of_mul_le_mul_left hle_int hfactor_pos

/-- **All-`β` Volume-Uniform Average Plaquette Upper Bound (`u_p < 1`)**:
For every `N ≥ 2`, 4D periodic torus with `L_μ ≥ 2`, and `β > 0`,
`avgPlaquette N L β ≤ 12 * β / (((N : ℝ)² - 1) + 12 * β)`. -/
theorem avgPlaquette_le_casimir_ratio {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ)
    {β : ℝ} (hβ : 0 < β) :
    avgPlaquette N L β ≤ (12 * β) / (((N : ℝ) ^ 2 - 1) + 12 * β) := by
  have hbal := avgPlaquette_casimir_balance hN hL hβ
  have hN2 : (1 : ℝ) < (N : ℝ) ^ 2 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hden_pos : 0 < ((N : ℝ) ^ 2 - 1) + 12 * β := by linarith
  rw [le_div_iff₀ hden_pos]
  linarith

/-- **All-`β` Non-Perturbative Plaquette Defect Lower Bound (Weak-Coupling UV Scaling)**:
For every `N ≥ 2`, 4D periodic torus with `L_μ ≥ 2`, and `β > 0`,
`((N : ℝ)² - 1) / (((N : ℝ)² - 1) + 12 * β) ≤ 1 - avgPlaquette N L β`, uniformly in 4D lattice
volume `∏_μ L_μ`. -/
theorem plaquetteDefect_ge_casimir_ratio {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ)
    {β : ℝ} (hβ : 0 < β) :
    ((N : ℝ) ^ 2 - 1) / (((N : ℝ) ^ 2 - 1) + 12 * β) ≤ 1 - avgPlaquette N L β := by
  have hup := avgPlaquette_le_casimir_ratio hN hL hβ
  have hN2 : (1 : ℝ) < (N : ℝ) ^ 2 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hden_ne : ((N : ℝ) ^ 2 - 1) + 12 * β ≠ 0 := by linarith
  have h1 : 1 - (12 * β) / (((N : ℝ) ^ 2 - 1) + 12 * β) =
      ((N : ℝ) ^ 2 - 1) / (((N : ℝ) ^ 2 - 1) + 12 * β) := by
    field_simp [hden_ne]
    ring
  linarith

end TruthMines.YangMills4DMassGap
