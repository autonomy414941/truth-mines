module

public import TruthMines.VacuumShrinkingEndContinuation.RankedBianchi

/-!
# All-Order 4D Vacuum Ranked Curvature Energy-Flux Divergence Bounds

This module completes the all-order ranked Maxwell energy-flux divergence calculus on top of
`RankedBianchi.lean`:

1. `(1, 1)`-matrix observer-Riemannian contraction bounds `abs_maxwellStress4_contract_le` and
   `abs_rankedMaxwellStress4_contract_le` with rank-independent constant `2`.
2. Observer-contraction bound `abs_stressSlotDrift4_trace_le` on the recursive spectator-slot
   observer-metric drift `stressSlotDrift4`.
3. Arbitrary-rank inhomogeneous Maxwell stress principal divergence bound
   `abs_rankedMaxwellStress4_principal_div_le`, collapsing `T_r(DA, B) + T_r(A, DB)` to
   `divLastGen4` and `curlLastGen4`.
4. General densitized coordinate divergence bound
   `abs_coordDiv_densitized_rankedMaxwellCurrent4_le` and all-order 4D Einstein vacuum curvature
   current theorems `rankedCurvCurrent4_energy_and_causal`,
   `rankedCurvCurrent4_two_observer_flux_bounds`, `abs_coordDiv_densitized_rankedCurvCurrent4_le`,
   and `abs_coordDiv_densitized_rankedCurvCurrent4_zero_le`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set
open scoped ContDiff ENNReal NNReal Real Topology

namespace TruthMines.VacuumShrinkingEndContinuation

open TruthMines.VacuumTrappedSurfaces

/-- `(1, 1)`-matrix observer-Riemannian Hilbert–Schmidt norm
`‖W‖_{G_u} = √(∑_{λ, λ', ρ, ρ'} G_u^{λλ'} (G_u)_{ρρ'} W_{λρ} W_{λ'ρ'})`. -/
def mat11ObserverNorm4 (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ)
    (W : Fin 4 → Fin 4 → ℝ) : ℝ :=
  Real.sqrt
    (∑ lam : Fin 4, ∑ lam' : Fin 4, ∑ ρ : Fin 4, ∑ ρ' : Fin 4,
      unitObserverInv4 g4 p u lam lam' *
        unitObserverMetric4 g4 p u ρ ρ' *
        W lam ρ * W lam' ρ')

lemma mat11ObserverNorm4_nonneg (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ)
    (W : Fin 4 → Fin 4 → ℝ) :
    0 ≤ mat11ObserverNorm4 g4 p u W :=
  Real.sqrt_nonneg _

lemma mat11ObserverNorm4_covDerivVec4_eq (g4 : Sym2Field4)
    (u : SpacetimePt4 → Fin 4 → ℝ) (p : SpacetimePt4) :
    mat11ObserverNorm4 g4 p (u p) (covDerivVec4 g4 u p) =
      unitObserverDeformationNorm4 g4 u p :=
  rfl

/-- Base `r = 0` Maxwell stress contraction bound:
`|∑_{λ, ρ} W_{λρ} maxwellStress4 g4 p F G λ ρ| ≤ 2 ‖W‖_{G_u} |F|_{G_u} |G|_{G_u}`. -/
lemma abs_maxwellStress4_contract_le {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (hunit : dotProduct u ((g4 p).mulVec u) = -1)
    (W F G : Fin 4 → Fin 4 → ℝ) :
    |∑ lam : Fin 4, ∑ ρ : Fin 4, W lam ρ * maxwellStress4 g4 p F G lam ρ| ≤
      2 * mat11ObserverNorm4 g4 p u W *
        genObserverNorm4 g4 p u (r := 2) (fun I => F (I 0) (I 1)) *
        genObserverNorm4 g4 p u (r := 2) (fun I => G (I 0) (I 1)) := by
  obtain ⟨E, hE_unit, _, hEEt, hEtGE, _, hginv_E⟩ := exists_adaptedLorentzianFrame4 hlor hp hunit
  have hEEinv : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hE_unit
  let Em : Fin 4 → Fin 4 → ℝ := fun α a => E α a
  let Einv : Fin 4 → Fin 4 → ℝ := fun a α => E⁻¹ a α
  have hEEinv_pt : ∀ α β : Fin 4,
      (∑ a : Fin 4, Em α a * Einv a β) = if α = β then 1 else 0 := by
    intro α β
    simpa [Em, Einv, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hEEinv α) β
  have hH : ∀ α β : Fin 4, unitObserverInv4 g4 p u α β = ∑ a : Fin 4, Em α a * Em β a := by
    intro α β
    simpa [Em, Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hEEt.symm α) β
  have hGu_Einv : unitObserverMetric4 g4 p u = (E⁻¹)ᵀ * E⁻¹ := by
    have hEt_inv : (E⁻¹)ᵀ * Eᵀ = 1 := by
      rw [← Matrix.transpose_mul, hEEinv, Matrix.transpose_one]
    calc unitObserverMetric4 g4 p u
        = 1 * unitObserverMetric4 g4 p u * 1 := by simp
      _ = ((E⁻¹)ᵀ * Eᵀ) * unitObserverMetric4 g4 p u * (E * E⁻¹) := by rw [hEt_inv, hEEinv]
      _ = (E⁻¹)ᵀ * (Eᵀ * unitObserverMetric4 g4 p u * E) * E⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (E⁻¹)ᵀ * 1 * E⁻¹ := by rw [hEtGE]
      _ = (E⁻¹)ᵀ * E⁻¹ := by rw [Matrix.mul_one]
  have hGu_pt : ∀ ρ ρ' : Fin 4,
      unitObserverMetric4 g4 p u ρ ρ' = ∑ d : Fin 4, Einv d ρ * Einv d ρ' := by
    intro ρ ρ'
    simpa [Einv, Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hGu_Einv ρ) ρ'
  let ηf : Fin 4 → ℝ := fun a => if a = 0 then -1 else 1
  have hη_abs : ∀ a : Fin 4, |ηf a| = 1 := by
    intro a; dsimp only [ηf]; split_ifs <;> norm_num
  have hginv_η : ∀ α β : Fin 4,
      (g4 p)⁻¹ α β = ∑ a : Fin 4, ηf a * Em α a * Em β a := by
    intro α β
    rw [hginv_E α β]
    dsimp only [ηf, Em]
    simp only [Fin.sum_univ_four]
    norm_num
  let Wt : Fin 4 → Fin 4 → ℝ := fun a d =>
    ∑ lam : Fin 4, ∑ ρ : Fin 4, Em lam a * Einv d ρ * W lam ρ
  let Ft : Fin 4 → Fin 4 → ℝ := fun a b =>
    ∑ μ : Fin 4, ∑ ν : Fin 4, Em μ a * Em ν b * F μ ν
  let Gt : Fin 4 → Fin 4 → ℝ := fun a b =>
    ∑ μ : Fin 4, ∑ ν : Fin 4, Em μ a * Em ν b * G μ ν
  let P2 := Fin 4 × Fin 4
  have hL2 : ∀ f : P2 → ℝ, (∑ x : Fin 4, ∑ y : Fin 4, f (x, y)) = ∑ q : P2, f q :=
    fun _ => (Fintype.sum_prod_type _).symm
  have hW_norm :
      mat11ObserverNorm4 g4 p u W =
        Real.sqrt (∑ a : Fin 4, ∑ d : Fin 4, (Wt a d) ^ 2) := by
    unfold mat11ObserverNorm4
    congr 1
    let V : Fin 4 → Fin 4 → ℝ := fun lam d => ∑ ρ : Fin 4, Einv d ρ * W lam ρ
    have hstep_ρ : ∀ lam lam' : Fin 4,
        (∑ ρ : Fin 4, ∑ ρ' : Fin 4,
          unitObserverInv4 g4 p u lam lam' *
            unitObserverMetric4 g4 p u ρ ρ' * W lam ρ * W lam' ρ') =
        ∑ d : Fin 4, unitObserverInv4 g4 p u lam lam' * V lam d * V lam' d := by
      intro lam lam'
      simp_rw [hGu_pt]
      dsimp only [V]
      simp only [Fin.sum_univ_four]; ring
    simp_rw [hstep_ρ]
    trans (∑ d : Fin 4, ∑ lam : Fin 4, ∑ lam' : Fin 4,
        unitObserverInv4 g4 p u lam lam' * V lam d * V lam' d)
    · trans (∑ lam : Fin 4, ∑ d : Fin 4, ∑ lam' : Fin 4,
          unitObserverInv4 g4 p u lam lam' * V lam d * V lam' d)
      · exact Finset.sum_congr rfl fun lam _ => Finset.sum_comm
      · exact Finset.sum_comm
    · conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hWt_V : ∀ a : Fin 4, Wt a d = ∑ lam : Fin 4, Em lam a * V lam d := by
        intro a; dsimp only [Wt, V]
        exact Finset.sum_congr rfl fun lam _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ _ => by ring
      simp_rw [hH, hWt_V]
      simp only [Fin.sum_univ_four]; ring
  have h2form_norm : ∀ (H : Fin 4 → Fin 4 → ℝ),
      genObserverNorm4 g4 p u (r := 2) (fun I => H (I 0) (I 1)) =
        Real.sqrt (∑ a : Fin 4, ∑ b : Fin 4,
          (∑ μ : Fin 4, ∑ ν : Fin 4, Em μ a * Em ν b * H μ ν) ^ 2) := by
    intro H
    unfold genObserverNorm4 genObserverNormSq4 genObserverInner4
    congr 1
    rw [genMatrixInner4_eq_frame_sum _ Em hH, sum_fin_fun_succ4]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_fin_fun_succ4]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_unique, ← sq]
    congr 1
    rw [genFrameTransform4_cons]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [genFrameTransform4_cons, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ => by
      have h0 : (Fin.cons μ (Fin.cons ν Fin.elim0) : Fin 2 → Fin 4) 0 = μ := rfl
      have h1 : (Fin.cons μ (Fin.cons ν Fin.elim0) : Fin 2 → Fin 4) 1 = ν := rfl
      dsimp only [genFrameTransform4]
      rw [h0, h1]; ring
  have hF_norm : genObserverNorm4 g4 p u (r := 2) (fun I => F (I 0) (I 1)) =
      Real.sqrt (∑ a : Fin 4, ∑ b : Fin 4, (Ft a b) ^ 2) := h2form_norm F
  have hG_norm : genObserverNorm4 g4 p u (r := 2) (fun I => G (I 0) (I 1)) =
      Real.sqrt (∑ a : Fin 4, ∑ b : Fin 4, (Gt a b) ^ 2) := h2form_norm G
  have hhalf_pull : ∀ (H : Fin 4 → Fin 4 → ℝ) (ρ b : Fin 4),
      (∑ σ : Fin 4, Em σ b * H ρ σ) =
        ∑ d : Fin 4, Einv d ρ * (∑ ρ' : Fin 4, ∑ σ : Fin 4, Em ρ' d * Em σ b * H ρ' σ) := by
    intro H ρ b
    trans (∑ ρ' : Fin 4, (∑ d : Fin 4, Em ρ' d * Einv d ρ) * (∑ σ : Fin 4, Em σ b * H ρ' σ))
    · simp_rw [hEEinv_pt]; simp
    · trans (∑ d : Fin 4, ∑ ρ' : Fin 4, Einv d ρ * (Em ρ' d * (∑ σ : Fin 4, Em σ b * H ρ' σ)))
      · trans (∑ ρ' : Fin 4, ∑ d : Fin 4, Einv d ρ * (Em ρ' d * (∑ σ : Fin 4, Em σ b * H ρ' σ)))
        · refine Finset.sum_congr rfl fun ρ' _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun d _ => by ring
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun ρ' _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => by ring
  have hfull_pull : ∀ (H : Fin 4 → Fin 4 → ℝ) (a b : Fin 4),
      (∑ μ : Fin 4, Em μ a * (∑ ν : Fin 4, Em ν b * H μ ν)) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, Em μ a * Em ν b * H μ ν := by
    intro H a b
    exact Finset.sum_congr rfl fun μ _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by ring
  have hterm_bilin : ∀ (H1 H2 : Fin 4 → Fin 4 → ℝ),
      (∑ lam : Fin 4, ∑ ρ : Fin 4,
        W lam ρ * (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
          (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (H1 μ ν * H2 ρ σ))) =
      ∑ a : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4,
        Wt a d * ηf a * ηf b *
          (∑ μ : Fin 4, ∑ ν : Fin 4, Em μ a * Em ν b * H1 μ ν) *
          (∑ ρ' : Fin 4, ∑ σ : Fin 4, Em ρ' d * Em σ b * H2 ρ' σ) := by
    intro H1 H2
    obtain ⟨H1t, hH1t⟩ : ∃ H1t : Fin 4 → Fin 4 → ℝ,
        H1t = fun a b => ∑ μ : Fin 4, ∑ ν : Fin 4, Em μ a * Em ν b * H1 μ ν := ⟨_, rfl⟩
    obtain ⟨H2t, hH2t⟩ : ∃ H2t : Fin 4 → Fin 4 → ℝ,
        H2t = fun d b => ∑ ρ' : Fin 4, ∑ σ : Fin 4, Em ρ' d * Em σ b * H2 ρ' σ := ⟨_, rfl⟩
    have hH1t_ap : ∀ a b, (∑ μ : Fin 4, ∑ ν : Fin 4, Em μ a * Em ν b * H1 μ ν) = H1t a b :=
      fun a b => congrFun (congrFun hH1t.symm a) b
    have hH2t_ap : ∀ d b, (∑ ρ' : Fin 4, ∑ σ : Fin 4, Em ρ' d * Em σ b * H2 ρ' σ) = H2t d b :=
      fun d b => congrFun (congrFun hH2t.symm d) b
    simp_rw [hH1t_ap, hH2t_ap]
    have hhalf_H2 : ∀ ρ b : Fin 4,
        (∑ σ : Fin 4, Em σ b * H2 ρ σ) = ∑ d : Fin 4, Einv d ρ * H2t d b := by
      intro ρ b
      rw [hhalf_pull H2 ρ b]
      simp_rw [hH2t_ap]
    have hfull_H1 : ∀ a b : Fin 4,
        (∑ μ : Fin 4, Em μ a * (∑ ν : Fin 4, Em ν b * H1 μ ν)) = H1t a b := by
      intro a b
      rw [hfull_pull H1 a b, hH1t_ap]
    have h_inner : ∀ lam ρ : Fin 4,
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
          (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (H1 μ ν * H2 ρ σ)) =
        ∑ a : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4,
          Em lam a * Einv d ρ * (ηf a * ηf b * H1t a b * H2t d b) := by
      intro lam ρ
      simp_rw [hginv_η]
      have hσ_col : ∀ μ ν : Fin 4,
          (∑ σ : Fin 4,
            (∑ a : Fin 4, ηf a * Em lam a * Em μ a) *
              (∑ b : Fin 4, ηf b * Em ν b * Em σ b) * (H1 μ ν * H2 ρ σ)) =
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
            Em lam a * Einv d ρ * (ηf a * ηf b * H2t d b) * (Em μ a * (Em ν b * H1 μ ν)) := by
        intro μ ν
        trans (((∑ a : Fin 4, ηf a * Em lam a * Em μ a) * H1 μ ν) *
            ∑ b : Fin 4, (ηf b * Em ν b) * (∑ σ : Fin 4, Em σ b * H2 ρ σ))
        · simp only [Fin.sum_univ_four]; ring
        · simp_rw [hhalf_H2 ρ]
          simp only [Fin.sum_univ_four]; ring
      simp_rw [hσ_col]
      trans (∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
          (Em lam a * Einv d ρ * (ηf a * ηf b * H2t d b)) *
            (∑ μ : Fin 4, Em μ a * (∑ ν : Fin 4, Em ν b * H1 μ ν)))
      · trans (∑ μ : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, ∑ ν : Fin 4,
            (Em lam a * Einv d ρ * (ηf a * ηf b * H2t d b)) * (Em μ a * (Em ν b * H1 μ ν)))
        · refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          simp_rw [Finset.mul_sum]
      · simp_rw [hfull_H1]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by ring
    simp_rw [h_inner, Finset.mul_sum]
    trans (∑ lam : Fin 4, ∑ a : Fin 4, ∑ ρ : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4,
        (Em lam a * Einv d ρ * W lam ρ) * (ηf a * ηf b * H1t a b * H2t d b))
    · refine Finset.sum_congr rfl fun lam _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun ρ _ =>
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      trans (∑ d : Fin 4, ∑ lam : Fin 4, ∑ ρ : Fin 4, ∑ b : Fin 4,
          (Em lam a * Einv d ρ * W lam ρ) * (ηf a * ηf b * H1t a b * H2t d b))
      · trans (∑ lam : Fin 4, ∑ d : Fin 4, ∑ ρ : Fin 4, ∑ b : Fin 4,
            (Em lam a * Einv d ρ * W lam ρ) * (ηf a * ηf b * H1t a b * H2t d b))
        · exact Finset.sum_congr rfl fun lam _ => Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun d _ => ?_
        trans (∑ b : Fin 4, ∑ lam : Fin 4, ∑ ρ : Fin 4,
            (Em lam a * Einv d ρ * W lam ρ) * (ηf a * ηf b * H1t a b * H2t d b))
        · trans (∑ lam : Fin 4, ∑ b : Fin 4, ∑ ρ : Fin 4,
              (Em lam a * Einv d ρ * W lam ρ) * (ηf a * ηf b * H1t a b * H2t d b))
          · exact Finset.sum_congr rfl fun lam _ => Finset.sum_comm
          · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun b _ => ?_
          dsimp only [Wt]
          simp only [Fin.sum_univ_four]; ring
  have htrace_W : (∑ lam : Fin 4, ∑ ρ : Fin 4, W lam ρ * (if lam = ρ then 1 else 0)) =
      ∑ a : Fin 4, Wt a a := by
    trans (∑ lam : Fin 4, ∑ ρ : Fin 4, (if lam = ρ then 1 else 0) * W lam ρ)
    · exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun ρ _ => by ring
    · simp_rw [← hEEinv_pt]
      dsimp only [Wt]
      trans (∑ lam : Fin 4, ∑ a : Fin 4, ∑ ρ : Fin 4, Em lam a * Einv a ρ * W lam ρ)
      · refine Finset.sum_congr rfl fun lam _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ρ _ => by rw [Finset.sum_mul]
      · exact Finset.sum_comm
  have htrace_FG :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
        (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * F μ ν * G κ σ) =
      ∑ b : Fin 4, ∑ c : Fin 4, ηf b * ηf c * Ft b c * Gt b c := by
    simp_rw [hginv_η]
    trans (∑ μ : Fin 4, ∑ ν : Fin 4, F μ ν *
        (∑ b : Fin 4, ∑ c : Fin 4, ηf b * ηf c * Em μ b * Em ν c * Gt b c))
    · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      have hκσ :
          (∑ κ : Fin 4, ∑ σ : Fin 4,
            (∑ b : Fin 4, ηf b * Em μ b * Em κ b) *
              (∑ c : Fin 4, ηf c * Em ν c * Em σ c) * F μ ν * G κ σ) =
          F μ ν * ∑ b : Fin 4, ∑ c : Fin 4,
            (ηf b * ηf c * Em μ b * Em ν c) *
              (∑ κ : Fin 4, Em κ b * (∑ σ : Fin 4, Em σ c * G κ σ)) := by
        trans (F μ ν * ∑ κ : Fin 4, ∑ b : Fin 4, (ηf b * Em μ b * Em κ b) *
            (∑ c : Fin 4, ηf c * Em ν c * (∑ σ : Fin 4, Em σ c * G κ σ)))
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun κ _ => ?_
          simp only [Fin.sum_univ_four]; ring
        · congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [Fin.sum_univ_four]; ring
      rw [hκσ]
      congr 1
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
        rw [hfull_pull G b c]
    · trans (∑ b : Fin 4, ∑ c : Fin 4, (ηf b * ηf c * Gt b c) *
          (∑ μ : Fin 4, Em μ b * (∑ ν : Fin 4, Em ν c * F μ ν)))
      · trans (∑ μ : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ ν : Fin 4,
            (ηf b * ηf c * Gt b c) * (Em μ b * (Em ν c * F μ ν)))
        · refine Finset.sum_congr rfl fun μ _ => ?_
          trans (∑ ν : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
              (ηf b * ηf c * Gt b c) * (Em μ b * (Em ν c * F μ ν)))
          · refine Finset.sum_congr rfl fun ν _ => ?_
            simp only [Fin.sum_univ_four]; ring
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          simp_rw [Finset.mul_sum]
      · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        rw [hfull_pull F b c]
        dsimp only [Ft]
        ring
  have hcollapse :
      (∑ lam : Fin 4, ∑ ρ : Fin 4, W lam ρ * maxwellStress4 g4 p F G lam ρ) =
      (1 / 2 : ℝ) *
        (∑ a : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4, Wt a d * ηf a * ηf b * Ft a b * Gt d b) +
      (1 / 2 : ℝ) *
        (∑ a : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4, Wt a d * ηf a * ηf b * Gt a b * Ft d b) -
      (1 / 4 : ℝ) * (∑ a : Fin 4, Wt a a) *
        (∑ b : Fin 4, ∑ c : Fin 4, ηf b * ηf c * Ft b c * Gt b c) := by
    unfold maxwellStress4
    have hsplit_main :
        (∑ lam : Fin 4, ∑ ρ : Fin 4,
          W lam ρ *
            ((1 / 2 : ℝ) *
              (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
                (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (F μ ν * G ρ σ + G μ ν * F ρ σ)) -
             (1 / 4 : ℝ) * (if lam = ρ then 1 else 0) *
              (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
                (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * F μ ν * G κ σ))) =
        (1 / 2 : ℝ) * (∑ lam : Fin 4, ∑ ρ : Fin 4, W lam ρ *
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (F μ ν * G ρ σ))) +
        (1 / 2 : ℝ) * (∑ lam : Fin 4, ∑ ρ : Fin 4, W lam ρ *
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (G μ ν * F ρ σ))) -
        (1 / 4 : ℝ) * (∑ lam : Fin 4, ∑ ρ : Fin 4, W lam ρ * (if lam = ρ then 1 else 0)) *
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * F μ ν * G κ σ) := by
      obtain ⟨TrFG, hTrFG⟩ : ∃ TrFG : ℝ,
          TrFG = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * F μ ν * G κ σ := ⟨_, rfl⟩
      rw [← hTrFG]
      have h_in : ∀ lam ρ : Fin 4,
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (F μ ν * G ρ σ + G μ ν * F ρ σ)) =
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (F μ ν * G ρ σ)) +
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (G μ ν * F ρ σ)) := by
        intro lam ρ
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun σ _ => by ring
      simp_rw [h_in]
      obtain ⟨A1, hA1⟩ : ∃ A1 : Fin 4 → Fin 4 → ℝ,
          A1 = fun lam ρ => ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (F μ ν * G ρ σ) := ⟨_, rfl⟩
      obtain ⟨A2, hA2⟩ : ∃ A2 : Fin 4 → Fin 4 → ℝ,
          A2 = fun lam ρ => ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (G μ ν * F ρ σ) := ⟨_, rfl⟩
      have ha1 : ∀ lam ρ, (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
          (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (F μ ν * G ρ σ)) = A1 lam ρ :=
        fun lam ρ => congrFun (congrFun hA1.symm lam) ρ
      have ha2 : ∀ lam ρ, (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
          (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (G μ ν * F ρ σ)) = A2 lam ρ :=
        fun lam ρ => congrFun (congrFun hA2.symm lam) ρ
      simp_rw [ha1, ha2]
      simp only [Fin.sum_univ_four]; ring
    rw [hsplit_main, hterm_bilin F G, hterm_bilin G F, htrace_W, htrace_FG]
  rw [hcollapse, hW_norm, hF_norm, hG_norm]
  have hbilin_cs : ∀ (X Y : Fin 4 → Fin 4 → ℝ),
      |∑ a : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4, Wt a d * ηf a * ηf b * X a b * Y d b| ≤
      Real.sqrt (∑ a : Fin 4, ∑ d : Fin 4, (Wt a d) ^ 2) *
        Real.sqrt (∑ a : Fin 4, ∑ b : Fin 4, (X a b) ^ 2) *
        Real.sqrt (∑ d : Fin 4, ∑ b : Fin 4, (Y d b) ^ 2) := by
    intro X Y
    let nx : Fin 4 → ℝ := fun a => Real.sqrt (∑ b : Fin 4, (X a b) ^ 2)
    let ny : Fin 4 → ℝ := fun d => Real.sqrt (∑ b : Fin 4, (Y d b) ^ 2)
    have hinner_cs : ∀ a d : Fin 4,
        |∑ b : Fin 4, Wt a d * ηf a * ηf b * X a b * Y d b| ≤ |Wt a d| * (nx a * ny d) := by
      intro a d
      calc |∑ b : Fin 4, Wt a d * ηf a * ηf b * X a b * Y d b|
          ≤ ∑ b : Fin 4, |Wt a d * ηf a * ηf b * X a b * Y d b| := Finset.abs_sum_le_sum_abs _ _
        _ = |Wt a d| * ∑ b : Fin 4, |X a b| * |Y d b| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            have h1 : Wt a d * ηf a * ηf b * X a b * Y d b =
                Wt a d * (ηf a * (ηf b * (X a b * Y d b))) := by ring
            rw [h1, abs_mul, abs_mul, abs_mul, abs_mul, hη_abs a, hη_abs b]; ring
        _ ≤ |Wt a d| * (nx a * ny d) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            simpa [nx, ny, sq_abs] using
              Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun b => |X a b|) (fun b => |Y d b|)
    calc |∑ a : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4, Wt a d * ηf a * ηf b * X a b * Y d b|
        ≤ ∑ a : Fin 4, |∑ d : Fin 4, ∑ b : Fin 4, Wt a d * ηf a * ηf b * X a b * Y d b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin 4, ∑ d : Fin 4, |∑ b : Fin 4, Wt a d * ηf a * ηf b * X a b * Y d b| :=
          Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin 4, ∑ d : Fin 4, |Wt a d| * (nx a * ny d) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun d _ => hinner_cs a d
      _ = ∑ ad : P2, |Wt ad.1 ad.2| * (nx ad.1 * ny ad.2) :=
          hL2 (fun ad => |Wt ad.1 ad.2| * (nx ad.1 * ny ad.2))
      _ ≤ Real.sqrt (∑ ad : P2, |Wt ad.1 ad.2| ^ 2) *
            Real.sqrt (∑ ad : P2, (nx ad.1 * ny ad.2) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
      _ = Real.sqrt (∑ a : Fin 4, ∑ d : Fin 4, (Wt a d) ^ 2) *
            Real.sqrt (∑ a : Fin 4, ∑ b : Fin 4, (X a b) ^ 2) *
            Real.sqrt (∑ d : Fin 4, ∑ b : Fin 4, (Y d b) ^ 2) := by
          simp_rw [sq_abs]
          rw [← hL2 (fun ad => (Wt ad.1 ad.2) ^ 2)]
          have hprod_sq :
              (∑ ad : P2, (nx ad.1 * ny ad.2) ^ 2) =
                (∑ a : Fin 4, ∑ b : Fin 4, (X a b) ^ 2) *
                  (∑ d : Fin 4, ∑ b : Fin 4, (Y d b) ^ 2) := by
            rw [← hL2 (fun ad => (nx ad.1 * ny ad.2) ^ 2)]
            have hnx_sq : ∀ a : Fin 4, (nx a) ^ 2 = ∑ b : Fin 4, (X a b) ^ 2 :=
              fun a => Real.sq_sqrt (Finset.sum_nonneg fun b _ => sq_nonneg _)
            have hny_sq : ∀ d : Fin 4, (ny d) ^ 2 = ∑ b : Fin 4, (Y d b) ^ 2 :=
              fun d => Real.sq_sqrt (Finset.sum_nonneg fun b _ => sq_nonneg _)
            trans (∑ a : Fin 4, ∑ d : Fin 4, (nx a) ^ 2 * (ny d) ^ 2)
            · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring
            · simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hnx_sq, hny_sq]
          rw [hprod_sq,
              Real.sqrt_mul (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _),
              mul_assoc]
  have htr_W_le : |∑ a : Fin 4, Wt a a| ≤
      2 * Real.sqrt (∑ a : Fin 4, ∑ d : Fin 4, (Wt a d) ^ 2) := by
    calc |∑ a : Fin 4, Wt a a|
        ≤ ∑ a : Fin 4, (1 : ℝ) * |Wt a a| := by
          simpa using Finset.abs_sum_le_sum_abs (fun a => Wt a a) Finset.univ
      _ ≤ Real.sqrt (∑ _a : Fin 4, (1 : ℝ) ^ 2) * Real.sqrt (∑ a : Fin 4, |Wt a a| ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
      _ ≤ 2 * Real.sqrt (∑ a : Fin 4, ∑ d : Fin 4, (Wt a d) ^ 2) := by
          have h4 : Real.sqrt (∑ _a : Fin 4, (1 : ℝ) ^ 2) = 2 := by
            have hs4 : (∑ _a : Fin 4, (1 : ℝ) ^ 2) = (2 : ℝ) ^ 2 := by
              norm_num [Fin.sum_univ_four]
            rw [hs4, Real.sqrt_sq (by norm_num)]
          rw [h4]
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
          refine Finset.sum_le_sum fun a _ => ?_
          rw [sq_abs]
          exact Finset.single_le_sum (f := fun d => (Wt a d) ^ 2)
            (fun d _ => sq_nonneg _) (Finset.mem_univ a)
  have htr_FG_le :
      |∑ b : Fin 4, ∑ c : Fin 4, ηf b * ηf c * Ft b c * Gt b c| ≤
      Real.sqrt (∑ a : Fin 4, ∑ b : Fin 4, (Ft a b) ^ 2) *
        Real.sqrt (∑ a : Fin 4, ∑ b : Fin 4, (Gt a b) ^ 2) := by
    calc |∑ b : Fin 4, ∑ c : Fin 4, ηf b * ηf c * Ft b c * Gt b c|
        ≤ ∑ b : Fin 4, |∑ c : Fin 4, ηf b * ηf c * Ft b c * Gt b c| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b : Fin 4, ∑ c : Fin 4, |ηf b * ηf c * Ft b c * Gt b c| :=
          Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ bc : P2, |Ft bc.1 bc.2| * |Gt bc.1 bc.2| := by
          rw [← hL2 (fun bc => |Ft bc.1 bc.2| * |Gt bc.1 bc.2|)]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
          have h1 : ηf b * ηf c * Ft b c * Gt b c = ηf b * (ηf c * (Ft b c * Gt b c)) := by ring
          rw [h1, abs_mul, abs_mul, abs_mul, hη_abs b, hη_abs c]; ring
      _ ≤ Real.sqrt (∑ bc : P2, |Ft bc.1 bc.2| ^ 2) *
            Real.sqrt (∑ bc : P2, |Gt bc.1 bc.2| ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
      _ = _ := by
          simp_rw [sq_abs]
          rw [← hL2 (fun bc => (Ft bc.1 bc.2) ^ 2), ← hL2 (fun bc => (Gt bc.1 bc.2) ^ 2)]
  have hb1 := hbilin_cs Ft Gt
  have hb2 := hbilin_cs Gt Ft
  have hb2' : |∑ a : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4, Wt a d * ηf a * ηf b * Gt a b * Ft d b| ≤
      Real.sqrt (∑ a : Fin 4, ∑ d : Fin 4, (Wt a d) ^ 2) *
        Real.sqrt (∑ a : Fin 4, ∑ b : Fin 4, (Ft a b) ^ 2) *
        Real.sqrt (∑ a : Fin 4, ∑ b : Fin 4, (Gt a b) ^ 2) := by
    calc |∑ a : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4, Wt a d * ηf a * ηf b * Gt a b * Ft d b|
        ≤ Real.sqrt (∑ a : Fin 4, ∑ d : Fin 4, (Wt a d) ^ 2) *
            Real.sqrt (∑ a : Fin 4, ∑ b : Fin 4, (Gt a b) ^ 2) *
            Real.sqrt (∑ d : Fin 4, ∑ b : Fin 4, (Ft d b) ^ 2) := hb2
      _ = _ := by ring
  have hb3 :
      |(1 / 4 : ℝ) * (∑ a : Fin 4, Wt a a) *
        (∑ b : Fin 4, ∑ c : Fin 4, ηf b * ηf c * Ft b c * Gt b c)| ≤
      (1 / 2 : ℝ) * Real.sqrt (∑ a : Fin 4, ∑ d : Fin 4, (Wt a d) ^ 2) *
        Real.sqrt (∑ a : Fin 4, ∑ b : Fin 4, (Ft a b) ^ 2) *
        Real.sqrt (∑ a : Fin 4, ∑ b : Fin 4, (Gt a b) ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hprod := mul_le_mul htr_W_le htr_FG_le (abs_nonneg _)
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    nlinarith
  have htri : ∀ x y z : ℝ,
      |(1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y - z| ≤
        (1 / 2 : ℝ) * |x| + (1 / 2 : ℝ) * |y| + |z| := by
    intro x y z
    calc |(1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y - z|
        ≤ |(1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y| + |z| := abs_sub _ _
      _ ≤ |(1 / 2 : ℝ) * x| + |(1 / 2 : ℝ) * y| + |z| := by
          linarith [abs_add_le ((1 / 2 : ℝ) * x) ((1 / 2 : ℝ) * y)]
      _ = (1 / 2 : ℝ) * |x| + (1 / 2 : ℝ) * |y| + |z| := by
          simp [abs_mul]
  have hpos_prod :
      0 ≤ Real.sqrt (∑ a : Fin 4, ∑ d : Fin 4, (Wt a d) ^ 2) *
            Real.sqrt (∑ a : Fin 4, ∑ b : Fin 4, (Ft a b) ^ 2) *
            Real.sqrt (∑ a : Fin 4, ∑ b : Fin 4, (Gt a b) ^ 2) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  linarith [htri
    (∑ a : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4, Wt a d * ηf a * ηf b * Ft a b * Gt d b)
    (∑ a : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4, Wt a d * ηf a * ηf b * Gt a b * Ft d b)
    ((1 / 4 : ℝ) * (∑ a : Fin 4, Wt a a) *
      (∑ b : Fin 4, ∑ c : Fin 4, ηf b * ηf c * Ft b c * Gt b c)),
    hb1, hb2', hb3, hpos_prod]

/-- **Arbitrary-Rank Maxwell Stress `(1, 1)` Contraction Bound**:
`|∑_{λ, ρ} W_{λρ} rankedMaxwellStress4 g4 p u A B λ ρ| ≤ 2 ‖W‖_{G_u} |A|_{G_u} |B|_{G_u}`
with rank-independent constant `2`. -/
lemma abs_rankedMaxwellStress4_contract_le {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (hunit : dotProduct u ((g4 p).mulVec u) = -1)
    (W : Fin 4 → Fin 4 → ℝ) :
    ∀ {r : ℕ} (A B : GenTensorVal4 (r + 2)),
      |∑ lam : Fin 4, ∑ ρ : Fin 4, W lam ρ * rankedMaxwellStress4 g4 p u A B lam ρ| ≤
        2 * mat11ObserverNorm4 g4 p u W *
          genObserverNorm4 g4 p u A * genObserverNorm4 g4 p u B := by
  intro r
  induction r with
  | zero =>
      intro A B
      have hA_eq : (fun I : Fin 2 → Fin 4 => A ![I 0, I 1]) = A := by
        ext I; congr 1; funext m; fin_cases m <;> rfl
      have hB_eq : (fun I : Fin 2 → Fin 4 => B ![I 0, I 1]) = B := by
        ext I; congr 1; funext m; fin_cases m <;> rfl
      simpa [rankedMaxwellStress4, hA_eq, hB_eq] using
        abs_maxwellStress4_contract_le hlor hp hunit W
          (fun μ ν => A ![μ, ν]) (fun μ ν => B ![μ, ν])
  | succ k ih =>
      intro A B
      obtain ⟨E, _, _, hEEt, _, _, _⟩ := exists_adaptedLorentzianFrame4 hlor hp hunit
      let Em : Fin 4 → Fin 4 → ℝ := fun α a => E α a
      have hH : ∀ α β : Fin 4, unitObserverInv4 g4 p u α β = ∑ a : Fin 4, Em α a * Em β a := by
        intro α β
        simpa [Em, Matrix.mul_apply, Matrix.transpose_apply] using
          congrFun (congrFun hEEt.symm α) β
      let Aa : Fin 4 → GenTensorVal4 (k + 2) := fun a J => ∑ α : Fin 4, Em α a * A (Fin.cons α J)
      let Ba : Fin 4 → GenTensorVal4 (k + 2) := fun a J' => ∑ α' : Fin 4, Em α' a * B (Fin.cons α' J')
      have hS_diag : ∀ lam ρ : Fin 4,
          rankedMaxwellStress4 (r := k + 1) g4 p u A B lam ρ =
            ∑ a : Fin 4, rankedMaxwellStress4 g4 p u (Aa a) (Ba a) lam ρ := by
        intro lam ρ
        have hbil : ∀ a : Fin 4,
            rankedMaxwellStress4 g4 p u (Aa a) (Ba a) lam ρ =
              ∑ α : Fin 4, ∑ α' : Fin 4,
                (Em α a * Em α' a) *
                  rankedMaxwellStress4 g4 p u
                    (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J')) lam ρ := by
          intro a
          dsimp only [Aa, Ba]
          rw [rankedMaxwellStress4_finset_sum_left]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [rankedMaxwellStress4_smul_left, rankedMaxwellStress4_symm hlor hp,
              rankedMaxwellStress4_finset_sum_left, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α' _ => ?_
          rw [rankedMaxwellStress4_smul_left, rankedMaxwellStress4_symm hlor hp]
          ring
        have hdef : rankedMaxwellStress4 (r := k + 1) g4 p u A B lam ρ =
            ∑ α : Fin 4, ∑ α' : Fin 4,
              unitObserverInv4 g4 p u α α' *
                rankedMaxwellStress4 g4 p u
                  (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J')) lam ρ := rfl
        rw [hdef]
        simp_rw [hH, hbil]
        obtain ⟨Sab, hSab⟩ : ∃ Sab : Fin 4 → Fin 4 → ℝ,
            Sab = fun α α' =>
              rankedMaxwellStress4 g4 p u
                (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J')) lam ρ := ⟨_, rfl⟩
        have h1 : ∀ α α', rankedMaxwellStress4 g4 p u
            (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J')) lam ρ = Sab α α' :=
          fun α α' => congrFun (congrFun hSab.symm α) α'
        simp_rw [h1]
        simp only [Fin.sum_univ_four]; ring
      have hsum_A : (∑ a : Fin 4, (genObserverNorm4 g4 p u (Aa a)) ^ 2) =
          (genObserverNorm4 g4 p u A) ^ 2 := by
        simp_rw [genObserverNorm4_sq hlor hp hunit]
        unfold genObserverNormSq4 genObserverInner4
        rw [genMatrixInner4_eq_frame_sum _ Em hH A A, sum_fin_fun_succ4]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [genMatrixInner4_eq_frame_sum _ Em hH (Aa a) (Aa a)]
        refine Finset.sum_congr rfl fun J _ => ?_
        have hlin : genFrameTransform4 Em (Aa a) J = genFrameTransform4 Em A (Fin.cons a J) := by
          dsimp only [Aa]
          rw [genFrameTransform4_finset_sum]
          simp_rw [genFrameTransform4_smul]
          rw [genFrameTransform4_cons]
        rw [hlin]
      have hsum_B : (∑ a : Fin 4, (genObserverNorm4 g4 p u (Ba a)) ^ 2) =
          (genObserverNorm4 g4 p u B) ^ 2 := by
        simp_rw [genObserverNorm4_sq hlor hp hunit]
        unfold genObserverNormSq4 genObserverInner4
        rw [genMatrixInner4_eq_frame_sum _ Em hH B B, sum_fin_fun_succ4]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [genMatrixInner4_eq_frame_sum _ Em hH (Ba a) (Ba a)]
        refine Finset.sum_congr rfl fun J _ => ?_
        have hlin : genFrameTransform4 Em (Ba a) J = genFrameTransform4 Em B (Fin.cons a J) := by
          dsimp only [Ba]
          rw [genFrameTransform4_finset_sum]
          simp_rw [genFrameTransform4_smul]
          rw [genFrameTransform4_cons]
        rw [hlin]
      have hswap_a :
          (∑ lam : Fin 4, ∑ ρ : Fin 4, W lam ρ * rankedMaxwellStress4 g4 p u A B lam ρ) =
          ∑ a : Fin 4, ∑ lam : Fin 4, ∑ ρ : Fin 4,
            W lam ρ * rankedMaxwellStress4 g4 p u (Aa a) (Ba a) lam ρ := by
        simp_rw [hS_diag, Finset.mul_sum]
        trans (∑ lam : Fin 4, ∑ a : Fin 4, ∑ ρ : Fin 4,
            W lam ρ * rankedMaxwellStress4 g4 p u (Aa a) (Ba a) lam ρ)
        · exact Finset.sum_congr rfl fun lam _ => Finset.sum_comm
        · exact Finset.sum_comm
      rw [hswap_a]
      calc |∑ a : Fin 4, ∑ lam : Fin 4, ∑ ρ : Fin 4,
              W lam ρ * rankedMaxwellStress4 g4 p u (Aa a) (Ba a) lam ρ|
          ≤ ∑ a : Fin 4, |∑ lam : Fin 4, ∑ ρ : Fin 4,
              W lam ρ * rankedMaxwellStress4 g4 p u (Aa a) (Ba a) lam ρ| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Fin 4, (2 * mat11ObserverNorm4 g4 p u W *
              genObserverNorm4 g4 p u (Aa a) * genObserverNorm4 g4 p u (Ba a)) :=
            Finset.sum_le_sum fun a _ => ih (Aa a) (Ba a)
        _ = (2 * mat11ObserverNorm4 g4 p u W) *
              ∑ a : Fin 4, genObserverNorm4 g4 p u (Aa a) * genObserverNorm4 g4 p u (Ba a) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by ring
        _ ≤ (2 * mat11ObserverNorm4 g4 p u W) *
              (genObserverNorm4 g4 p u A * genObserverNorm4 g4 p u B) := by
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (by norm_num) (mat11ObserverNorm4_nonneg _ _ _ _))
            calc ∑ a : Fin 4, genObserverNorm4 g4 p u (Aa a) * genObserverNorm4 g4 p u (Ba a)
                ≤ Real.sqrt (∑ a : Fin 4, (genObserverNorm4 g4 p u (Aa a)) ^ 2) *
                    Real.sqrt (∑ a : Fin 4, (genObserverNorm4 g4 p u (Ba a)) ^ 2) :=
                  Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
              _ = genObserverNorm4 g4 p u A * genObserverNorm4 g4 p u B := by
                  rw [hsum_A, hsum_B,
                      Real.sqrt_sq (genObserverNorm4_nonneg _ _ _ _),
                      Real.sqrt_sq (genObserverNorm4_nonneg _ _ _ _)]
        _ = 2 * mat11ObserverNorm4 g4 p u W *
              genObserverNorm4 g4 p u A * genObserverNorm4 g4 p u B := by ring

lemma stressSlotDrift4_bilin_sum {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    (u : SpacetimePt4 → Fin 4 → ℝ) (lam α_up ρ_dn : Fin 4)
    (x y : Fin 4 → ℝ) :
    ∀ {r : ℕ} (X Y : Fin 4 → GenTensorVal4 (r + 2)),
      stressSlotDrift4 g4 u p lam α_up ρ_dn
        (fun J => ∑ α : Fin 4, x α * X α J)
        (fun J' => ∑ α' : Fin 4, y α' * Y α' J') =
      ∑ α : Fin 4, ∑ α' : Fin 4,
        (x α * y α') * stressSlotDrift4 g4 u p lam α_up ρ_dn (X α) (Y α')
  | 0, _, _ => by simp [stressSlotDrift4]
  | k + 1, X, Y => by
      have hS_bil : ∀ (β β' : Fin 4),
          rankedMaxwellStress4 g4 p (u p)
            (fun J => ∑ α : Fin 4, x α * X α (Fin.cons β J))
            (fun J' => ∑ α' : Fin 4, y α' * Y α' (Fin.cons β' J')) α_up ρ_dn =
          ∑ α : Fin 4, ∑ α' : Fin 4,
            (x α * y α') *
              rankedMaxwellStress4 g4 p (u p)
                (fun J => X α (Fin.cons β J))
                (fun J' => Y α' (Fin.cons β' J')) α_up ρ_dn := by
        intro β β'
        rw [rankedMaxwellStress4_finset_sum_left]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [rankedMaxwellStress4_smul_left, rankedMaxwellStress4_symm hlor hp,
            rankedMaxwellStress4_finset_sum_left, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α' _ => ?_
        rw [rankedMaxwellStress4_smul_left, rankedMaxwellStress4_symm hlor hp]; ring
      have hD_bil : ∀ (β β' : Fin 4),
          stressSlotDrift4 g4 u p lam α_up ρ_dn
            (fun J => ∑ α : Fin 4, x α * X α (Fin.cons β J))
            (fun J' => ∑ α' : Fin 4, y α' * Y α' (Fin.cons β' J')) =
          ∑ α : Fin 4, ∑ α' : Fin 4,
            (x α * y α') *
              stressSlotDrift4 g4 u p lam α_up ρ_dn
                (fun J => X α (Fin.cons β J))
                (fun J' => Y α' (Fin.cons β' J')) :=
        fun β β' => stressSlotDrift4_bilin_sum hlor hp u lam α_up ρ_dn x y
          (fun α J => X α (Fin.cons β J)) (fun α' J' => Y α' (Fin.cons β' J'))
      have hdef : ∀ (A' B' : GenTensorVal4 ((k + 1) + 2)),
          stressSlotDrift4 (r := k + 1) g4 u p lam α_up ρ_dn A' B' =
            (∑ β : Fin 4, ∑ β' : Fin 4,
              (2 * covDerivVec4 g4 u p lam β * u p β' + 2 * u p β * covDerivVec4 g4 u p lam β') *
                rankedMaxwellStress4 g4 p (u p)
                  (fun J => A' (Fin.cons β J)) (fun J' => B' (Fin.cons β' J')) α_up ρ_dn) +
            (∑ β : Fin 4, ∑ β' : Fin 4,
              unitObserverInv4 g4 p (u p) β β' *
                stressSlotDrift4 g4 u p lam α_up ρ_dn
                  (fun J => A' (Fin.cons β J)) (fun J' => B' (Fin.cons β' J'))) :=
        fun _ _ => rfl
      simp_rw [hdef, hS_bil, hD_bil]
      obtain ⟨SXY, hSXY⟩ : ∃ SXY : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
          SXY = fun α α' β β' =>
            rankedMaxwellStress4 g4 p (u p)
              (fun J => X α (Fin.cons β J))
              (fun J' => Y α' (Fin.cons β' J')) α_up ρ_dn := ⟨_, rfl⟩
      obtain ⟨DXY, hDXY⟩ : ∃ DXY : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
          DXY = fun α α' β β' =>
            stressSlotDrift4 g4 u p lam α_up ρ_dn
              (fun J => X α (Fin.cons β J))
              (fun J' => Y α' (Fin.cons β' J')) := ⟨_, rfl⟩
      obtain ⟨Gp, hGp⟩ : ∃ Gp : Fin 4 → Fin 4 → ℝ,
          Gp = fun β β' => unitObserverInv4 g4 p (u p) β β' := ⟨_, rfl⟩
      have h1 : ∀ α α' β β', rankedMaxwellStress4 g4 p (u p)
          (fun J => X α (Fin.cons β J)) (fun J' => Y α' (Fin.cons β' J')) α_up ρ_dn =
          SXY α α' β β' :=
        fun α α' β β' => congrFun (congrFun (congrFun (congrFun hSXY.symm α) α') β) β'
      have h2 : ∀ α α' β β', stressSlotDrift4 g4 u p lam α_up ρ_dn
          (fun J => X α (Fin.cons β J)) (fun J' => Y α' (Fin.cons β' J')) =
          DXY α α' β β' :=
        fun α α' β β' => congrFun (congrFun (congrFun (congrFun hDXY.symm α) α') β) β'
      have h3 : ∀ β β', unitObserverInv4 g4 p (u p) β β' = Gp β β' :=
        fun β β' => congrFun (congrFun hGp.symm β) β'
      simp_rw [h1, h2, h3]
      have hswap2 : ∀ (c : Fin 4 → Fin 4 → ℝ) (M : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
          (∑ β : Fin 4, ∑ β' : Fin 4, c β β' *
            (∑ α : Fin 4, ∑ α' : Fin 4, (x α * y α') * M α α' β β')) =
          ∑ α : Fin 4, ∑ α' : Fin 4, (x α * y α') *
            (∑ β : Fin 4, ∑ β' : Fin 4, c β β' * M α α' β β') := by
        intro c M
        trans (∑ β : Fin 4, ∑ α : Fin 4, ∑ β' : Fin 4, ∑ α' : Fin 4,
            (x α * y α') * (c β β' * M α α' β β'))
        · refine Finset.sum_congr rfl fun β _ => ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β' _ =>
            Finset.sum_congr rfl fun α' _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          trans (∑ α' : Fin 4, ∑ β : Fin 4, ∑ β' : Fin 4,
              (x α * y α') * (c β β' * M α α' β β'))
          · trans (∑ β : Fin 4, ∑ α' : Fin 4, ∑ β' : Fin 4,
                (x α * y α') * (c β β' * M α α' β β'))
            · exact Finset.sum_congr rfl fun β _ => Finset.sum_comm
            · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun α' _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun β _ => (Finset.mul_sum _ _ _).symm
      rw [hswap2 _ SXY, hswap2 _ DXY, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun α' _ => by ring

/-- **Observer-Contraction Bound on `stressSlotDrift4`**:
`|∑_{λ, ρ} u^ρ stressSlotDrift4 g4 u p λ λ ρ A B| ≤ 8 r |∇u|_{G_u} |A|_{G_u} |B|_{G_u}`
at arbitrary spectator rank `r : ℕ`. -/
lemma abs_stressSlotDrift4_trace_le {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : SpacetimePt4 → Fin 4 → ℝ}
    (hunit : dotProduct (u p) ((g4 p).mulVec (u p)) = -1) :
    ∀ {r : ℕ} (A B : GenTensorVal4 (r + 2)),
      |∑ lam : Fin 4, ∑ ρ : Fin 4,
        u p ρ * stressSlotDrift4 g4 u p lam lam ρ A B| ≤
      (8 * (r : ℝ)) * unitObserverDeformationNorm4 g4 u p *
        genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B := by
  intro r
  induction r with
  | zero =>
      intro A B
      simp [stressSlotDrift4]
  | succ k ih =>
      intro A B
      obtain ⟨E, hE_unit, hE0, hEEt, hEtGE, _, _⟩ := exists_adaptedLorentzianFrame4 hlor hp hunit
      have hEEinv : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hE_unit
      let Em : Fin 4 → Fin 4 → ℝ := fun α a => E α a
      let Einv : Fin 4 → Fin 4 → ℝ := fun a α => E⁻¹ a α
      have hEEinv_pt : ∀ α β : Fin 4,
          (∑ a : Fin 4, Em α a * Einv a β) = if α = β then 1 else 0 := by
        intro α β
        simpa [Em, Einv, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hEEinv α) β
      have hH : ∀ α β : Fin 4, unitObserverInv4 g4 p (u p) α β = ∑ a : Fin 4, Em α a * Em β a := by
        intro α β
        simpa [Em, Matrix.mul_apply, Matrix.transpose_apply] using
          congrFun (congrFun hEEt.symm α) β
      have hGu_Einv : unitObserverMetric4 g4 p (u p) = (E⁻¹)ᵀ * E⁻¹ := by
        have hEt_inv : (E⁻¹)ᵀ * Eᵀ = 1 := by
          rw [← Matrix.transpose_mul, hEEinv, Matrix.transpose_one]
        calc unitObserverMetric4 g4 p (u p)
            = 1 * unitObserverMetric4 g4 p (u p) * 1 := by simp
          _ = ((E⁻¹)ᵀ * Eᵀ) * unitObserverMetric4 g4 p (u p) * (E * E⁻¹) := by rw [hEt_inv, hEEinv]
          _ = (E⁻¹)ᵀ * (Eᵀ * unitObserverMetric4 g4 p (u p) * E) * E⁻¹ := by
              simp only [Matrix.mul_assoc]
          _ = (E⁻¹)ᵀ * 1 * E⁻¹ := by rw [hEtGE]
          _ = (E⁻¹)ᵀ * E⁻¹ := by rw [Matrix.mul_one]
      have hGu_pt : ∀ ρ ρ' : Fin 4,
          unitObserverMetric4 g4 p (u p) ρ ρ' = ∑ d : Fin 4, Einv d ρ * Einv d ρ' := by
        intro ρ ρ'
        simpa [Einv, Matrix.mul_apply, Matrix.transpose_apply] using
          congrFun (congrFun hGu_Einv ρ) ρ'
      have hu_Gquad :
          (∑ ρ : Fin 4, ∑ ρ' : Fin 4,
            unitObserverMetric4 g4 p (u p) ρ ρ' * u p ρ * u p ρ') = 1 := by
        have h1 : (∑ ρ : Fin 4, ∑ ρ' : Fin 4,
            unitObserverMetric4 g4 p (u p) ρ ρ' * u p ρ * u p ρ') =
          dotProduct (u p) ((g4 p).mulVec (u p)) +
            2 * (dotProduct (u p) ((g4 p).mulVec (u p))) ^ 2 := by
          unfold unitObserverMetric4 unitObserverCovec4 Matrix.mulVec dotProduct
          simp only [Matrix.of_apply, Fin.sum_univ_four]; ring
        rw [h1, hunit]; norm_num
      let Aa : Fin 4 → GenTensorVal4 (k + 2) := fun b J => ∑ α : Fin 4, Em α b * A (Fin.cons α J)
      let Ba : Fin 4 → GenTensorVal4 (k + 2) := fun b J' => ∑ α' : Fin 4, Em α' b * B (Fin.cons α' J')
      have hAa0 : Aa 0 = fun J => ∑ α : Fin 4, u p α * A (Fin.cons α J) := by
        ext J; dsimp only [Aa, Em]; exact Finset.sum_congr rfl fun α _ => by rw [hE0 α]
      have hBa0 : Ba 0 = fun J' => ∑ α' : Fin 4, u p α' * B (Fin.cons α' J') := by
        ext J'; dsimp only [Ba, Em]; exact Finset.sum_congr rfl fun α' _ => by rw [hE0 α']
      have hsum_A : (∑ b : Fin 4, (genObserverNorm4 g4 p (u p) (Aa b)) ^ 2) =
          (genObserverNorm4 g4 p (u p) A) ^ 2 := by
        simp_rw [genObserverNorm4_sq hlor hp hunit]
        unfold genObserverNormSq4 genObserverInner4
        rw [genMatrixInner4_eq_frame_sum _ Em hH A A, sum_fin_fun_succ4]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [genMatrixInner4_eq_frame_sum _ Em hH (Aa b) (Aa b)]
        refine Finset.sum_congr rfl fun J _ => ?_
        have hlin : genFrameTransform4 Em (Aa b) J = genFrameTransform4 Em A (Fin.cons b J) := by
          dsimp only [Aa]
          rw [genFrameTransform4_finset_sum]
          simp_rw [genFrameTransform4_smul]
          rw [genFrameTransform4_cons]
        rw [hlin]
      have hsum_B : (∑ b : Fin 4, (genObserverNorm4 g4 p (u p) (Ba b)) ^ 2) =
          (genObserverNorm4 g4 p (u p) B) ^ 2 := by
        simp_rw [genObserverNorm4_sq hlor hp hunit]
        unfold genObserverNormSq4 genObserverInner4
        rw [genMatrixInner4_eq_frame_sum _ Em hH B B, sum_fin_fun_succ4]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [genMatrixInner4_eq_frame_sum _ Em hH (Ba b) (Ba b)]
        refine Finset.sum_congr rfl fun J _ => ?_
        have hlin : genFrameTransform4 Em (Ba b) J = genFrameTransform4 Em B (Fin.cons b J) := by
          dsimp only [Ba]
          rw [genFrameTransform4_finset_sum]
          simp_rw [genFrameTransform4_smul]
          rw [genFrameTransform4_cons]
        rw [hlin]
      have hA0_le : genObserverNorm4 g4 p (u p) (Aa 0) ≤ genObserverNorm4 g4 p (u p) A := by
        rw [← Real.sqrt_sq (genObserverNorm4_nonneg _ _ _ (Aa 0)),
            ← Real.sqrt_sq (genObserverNorm4_nonneg _ _ _ A), ← hsum_A]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum
          (f := fun b => (genObserverNorm4 g4 p (u p) (Aa b)) ^ 2)
          (fun b _ => sq_nonneg _) (Finset.mem_univ 0))
      have hB0_le : genObserverNorm4 g4 p (u p) (Ba 0) ≤ genObserverNorm4 g4 p (u p) B := by
        rw [← Real.sqrt_sq (genObserverNorm4_nonneg _ _ _ (Ba 0)),
            ← Real.sqrt_sq (genObserverNorm4_nonneg _ _ _ B), ← hsum_B]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum
          (f := fun b => (genObserverNorm4 g4 p (u p) (Ba b)) ^ 2)
          (fun b _ => sq_nonneg _) (Finset.mem_univ 0))
      let vcov : Fin 4 → Fin 4 → ℝ := fun b lam =>
        ∑ γ : Fin 4, Einv b γ * covDerivVec4 g4 u p lam γ
      have hcov_decomp : ∀ lam α : Fin 4,
          covDerivVec4 g4 u p lam α = ∑ b : Fin 4, vcov b lam * Em α b := by
        intro lam α
        dsimp only [vcov]
        trans (∑ γ : Fin 4, (∑ b : Fin 4, Em α b * Einv b γ) * covDerivVec4 g4 u p lam γ)
        · simp_rw [hEEinv_pt]; simp
        · simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun γ _ => by ring
      let Wb : Fin 4 → Fin 4 → Fin 4 → ℝ := fun b lam ρ => vcov b lam * u p ρ
      have hWb_sq : ∀ b : Fin 4,
          (mat11ObserverNorm4 g4 p (u p) (Wb b)) ^ 2 =
            ∑ lam : Fin 4, ∑ lam' : Fin 4,
              unitObserverInv4 g4 p (u p) lam lam' * vcov b lam * vcov b lam' := by
        intro b
        have hrad_eq :
            (∑ lam : Fin 4, ∑ lam' : Fin 4, ∑ ρ : Fin 4, ∑ ρ' : Fin 4,
              unitObserverInv4 g4 p (u p) lam lam' *
                unitObserverMetric4 g4 p (u p) ρ ρ' *
                Wb b lam ρ * Wb b lam' ρ') =
            (∑ lam : Fin 4, ∑ lam' : Fin 4,
              unitObserverInv4 g4 p (u p) lam lam' * vcov b lam * vcov b lam') *
            (∑ ρ : Fin 4, ∑ ρ' : Fin 4,
              unitObserverMetric4 g4 p (u p) ρ ρ' * u p ρ * u p ρ') := by
          dsimp only [Wb]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun lam _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun lam' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ρ' _ => by ring
        have hrad_nn :
            0 ≤ ∑ lam : Fin 4, ∑ lam' : Fin 4,
              unitObserverInv4 g4 p (u p) lam lam' * vcov b lam * vcov b lam' := by
          have heq_sq :
              (∑ lam : Fin 4, ∑ lam' : Fin 4,
                unitObserverInv4 g4 p (u p) lam lam' * vcov b lam * vcov b lam') =
              ∑ a : Fin 4, (∑ lam : Fin 4, Em lam a * vcov b lam) ^ 2 := by
            simp_rw [hH]
            simp only [Fin.sum_univ_four]; ring
          rw [heq_sq]
          exact Finset.sum_nonneg fun a _ => sq_nonneg _
        unfold mat11ObserverNorm4
        rw [hrad_eq, hu_Gquad, mul_one, Real.sq_sqrt hrad_nn]
      have hWb_sum_sq :
          (∑ b : Fin 4, (mat11ObserverNorm4 g4 p (u p) (Wb b)) ^ 2) =
            (unitObserverDeformationNorm4 g4 u p) ^ 2 := by
        have hsum_eq :
            (∑ b : Fin 4, (mat11ObserverNorm4 g4 p (u p) (Wb b)) ^ 2) =
            ∑ lam : Fin 4, ∑ lam' : Fin 4, ∑ γ : Fin 4, ∑ γ' : Fin 4,
              unitObserverInv4 g4 p (u p) lam lam' *
                unitObserverMetric4 g4 p (u p) γ γ' *
                covDerivVec4 g4 u p lam γ * covDerivVec4 g4 u p lam' γ' := by
          simp_rw [hWb_sq, hGu_pt]
          trans (∑ lam : Fin 4, ∑ lam' : Fin 4,
              unitObserverInv4 g4 p (u p) lam lam' *
                (∑ b : Fin 4, vcov b lam * vcov b lam'))
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun lam _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun lam' _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => by ring
          · refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun lam' _ => ?_
            dsimp only [vcov]
            rw [Finset.mul_sum]
            simp only [Fin.sum_univ_four]; ring
        have hdef_nn :
            0 ≤ ∑ lam : Fin 4, ∑ lam' : Fin 4, ∑ γ : Fin 4, ∑ γ' : Fin 4,
              unitObserverInv4 g4 p (u p) lam lam' *
                unitObserverMetric4 g4 p (u p) γ γ' *
                covDerivVec4 g4 u p lam γ * covDerivVec4 g4 u p lam' γ' := by
          rw [← hsum_eq]
          exact Finset.sum_nonneg fun b _ => sq_nonneg _
        unfold unitObserverDeformationNorm4
        rw [Real.sq_sqrt hdef_nn, hsum_eq]
      have hsplit_drift :
          (∑ lam : Fin 4, ∑ ρ : Fin 4,
            u p ρ * stressSlotDrift4 (r := k + 1) g4 u p lam lam ρ A B) =
          2 * (∑ b : Fin 4, ∑ lam : Fin 4, ∑ ρ : Fin 4,
                Wb b lam ρ * rankedMaxwellStress4 g4 p (u p) (Aa b) (Ba 0) lam ρ) +
          2 * (∑ b : Fin 4, ∑ lam : Fin 4, ∑ ρ : Fin 4,
                Wb b lam ρ * rankedMaxwellStress4 g4 p (u p) (Aa 0) (Ba b) lam ρ) +
          (∑ b : Fin 4, ∑ lam : Fin 4, ∑ ρ : Fin 4,
            u p ρ * stressSlotDrift4 g4 u p lam lam ρ (Aa b) (Ba b)) := by
        have hpt : ∀ lam ρ : Fin 4,
            stressSlotDrift4 (r := k + 1) g4 u p lam lam ρ A B =
              2 * (∑ b : Fin 4, vcov b lam *
                    rankedMaxwellStress4 g4 p (u p) (Aa b) (Ba 0) lam ρ) +
              2 * (∑ b : Fin 4, vcov b lam *
                    rankedMaxwellStress4 g4 p (u p) (Aa 0) (Ba b) lam ρ) +
              (∑ b : Fin 4, stressSlotDrift4 g4 u p lam lam ρ (Aa b) (Ba b)) := by
          intro lam ρ
          have hdef : stressSlotDrift4 (r := k + 1) g4 u p lam lam ρ A B =
              (∑ α : Fin 4, ∑ α' : Fin 4,
                (2 * covDerivVec4 g4 u p lam α * u p α' + 2 * u p α * covDerivVec4 g4 u p lam α') *
                  rankedMaxwellStress4 g4 p (u p)
                    (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J')) lam ρ) +
              (∑ α : Fin 4, ∑ α' : Fin 4,
                unitObserverInv4 g4 p (u p) α α' *
                  stressSlotDrift4 g4 u p lam lam ρ
                    (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J'))) := rfl
          rw [hdef]
          have hp1 : ∀ b : Fin 4,
              rankedMaxwellStress4 g4 p (u p) (Aa b) (Ba 0) lam ρ =
                ∑ α : Fin 4, ∑ α' : Fin 4,
                  (Em α b * u p α') *
                    rankedMaxwellStress4 g4 p (u p)
                      (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J')) lam ρ := by
            intro b
            rw [hBa0]; dsimp only [Aa]
            rw [rankedMaxwellStress4_finset_sum_left]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [rankedMaxwellStress4_smul_left, rankedMaxwellStress4_symm hlor hp,
                rankedMaxwellStress4_finset_sum_left, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α' _ => ?_
            rw [rankedMaxwellStress4_smul_left, rankedMaxwellStress4_symm hlor hp]; ring
          have hp2 : ∀ b : Fin 4,
              rankedMaxwellStress4 g4 p (u p) (Aa 0) (Ba b) lam ρ =
                ∑ α : Fin 4, ∑ α' : Fin 4,
                  (u p α * Em α' b) *
                    rankedMaxwellStress4 g4 p (u p)
                      (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J')) lam ρ := by
            intro b
            rw [hAa0]; dsimp only [Ba]
            rw [rankedMaxwellStress4_finset_sum_left]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [rankedMaxwellStress4_smul_left, rankedMaxwellStress4_symm hlor hp,
                rankedMaxwellStress4_finset_sum_left, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α' _ => ?_
            rw [rankedMaxwellStress4_smul_left, rankedMaxwellStress4_symm hlor hp]; ring
          have hp3 : ∀ b : Fin 4,
              stressSlotDrift4 g4 u p lam lam ρ (Aa b) (Ba b) =
                ∑ α : Fin 4, ∑ α' : Fin 4,
                  (Em α b * Em α' b) *
                    stressSlotDrift4 g4 u p lam lam ρ
                      (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J')) :=
            fun b => stressSlotDrift4_bilin_sum hlor hp u lam lam ρ
              (fun α => Em α b) (fun α' => Em α' b)
              (fun α J => A (Fin.cons α J)) (fun α' J' => B (Fin.cons α' J'))
          simp_rw [hp1, hp2, hp3, hcov_decomp lam, hH]
          obtain ⟨Sab, hSab⟩ : ∃ Sab : Fin 4 → Fin 4 → ℝ,
              Sab = fun α α' =>
                rankedMaxwellStress4 g4 p (u p)
                  (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J')) lam ρ := ⟨_, rfl⟩
          obtain ⟨Dab, hDab⟩ : ∃ Dab : Fin 4 → Fin 4 → ℝ,
              Dab = fun α α' =>
                stressSlotDrift4 g4 u p lam lam ρ
                  (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J')) := ⟨_, rfl⟩
          have h1 : ∀ α α', rankedMaxwellStress4 g4 p (u p)
              (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J')) lam ρ = Sab α α' :=
            fun α α' => congrFun (congrFun hSab.symm α) α'
          have h2 : ∀ α α', stressSlotDrift4 g4 u p lam lam ρ
              (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J')) = Dab α α' :=
            fun α α' => congrFun (congrFun hDab.symm α) α'
          simp_rw [h1, h2]
          simp only [Fin.sum_univ_four]; ring
        simp_rw [hpt]
        dsimp only [Wb]
        simp only [Fin.sum_univ_four]; ring
      rw [hsplit_drift]
      have ht1 :
          |∑ b : Fin 4, ∑ lam : Fin 4, ∑ ρ : Fin 4,
            Wb b lam ρ * rankedMaxwellStress4 g4 p (u p) (Aa b) (Ba 0) lam ρ| ≤
          2 * unitObserverDeformationNorm4 g4 u p *
            genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B := by
        calc |∑ b : Fin 4, ∑ lam : Fin 4, ∑ ρ : Fin 4,
                Wb b lam ρ * rankedMaxwellStress4 g4 p (u p) (Aa b) (Ba 0) lam ρ|
            ≤ ∑ b : Fin 4, |∑ lam : Fin 4, ∑ ρ : Fin 4,
                Wb b lam ρ * rankedMaxwellStress4 g4 p (u p) (Aa b) (Ba 0) lam ρ| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ b : Fin 4, (2 * mat11ObserverNorm4 g4 p (u p) (Wb b) *
                genObserverNorm4 g4 p (u p) (Aa b) * genObserverNorm4 g4 p (u p) (Ba 0)) :=
              Finset.sum_le_sum fun b _ =>
                abs_rankedMaxwellStress4_contract_le hlor hp hunit (Wb b) (Aa b) (Ba 0)
          _ = (2 * genObserverNorm4 g4 p (u p) (Ba 0)) *
                ∑ b : Fin 4, mat11ObserverNorm4 g4 p (u p) (Wb b) *
                  genObserverNorm4 g4 p (u p) (Aa b) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
          _ ≤ (2 * genObserverNorm4 g4 p (u p) B) *
                (unitObserverDeformationNorm4 g4 u p * genObserverNorm4 g4 p (u p) A) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hB0_le (by norm_num)) ?_
                (Finset.sum_nonneg fun b _ =>
                  mul_nonneg (mat11ObserverNorm4_nonneg _ _ _ _) (genObserverNorm4_nonneg _ _ _ _))
                (mul_nonneg (by norm_num) (genObserverNorm4_nonneg _ _ _ _))
              calc ∑ b : Fin 4, mat11ObserverNorm4 g4 p (u p) (Wb b) *
                      genObserverNorm4 g4 p (u p) (Aa b)
                  ≤ Real.sqrt (∑ b : Fin 4, (mat11ObserverNorm4 g4 p (u p) (Wb b)) ^ 2) *
                      Real.sqrt (∑ b : Fin 4, (genObserverNorm4 g4 p (u p) (Aa b)) ^ 2) :=
                    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
                _ = unitObserverDeformationNorm4 g4 u p * genObserverNorm4 g4 p (u p) A := by
                    have hu_nn : 0 ≤ unitObserverDeformationNorm4 g4 u p := by
                      unfold unitObserverDeformationNorm4; exact Real.sqrt_nonneg _
                    rw [hWb_sum_sq, hsum_A,
                        Real.sqrt_sq hu_nn,
                        Real.sqrt_sq (genObserverNorm4_nonneg _ _ _ _)]
          _ = 2 * unitObserverDeformationNorm4 g4 u p *
                genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B := by ring
      have ht2 :
          |∑ b : Fin 4, ∑ lam : Fin 4, ∑ ρ : Fin 4,
            Wb b lam ρ * rankedMaxwellStress4 g4 p (u p) (Aa 0) (Ba b) lam ρ| ≤
          2 * unitObserverDeformationNorm4 g4 u p *
            genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B := by
        calc |∑ b : Fin 4, ∑ lam : Fin 4, ∑ ρ : Fin 4,
                Wb b lam ρ * rankedMaxwellStress4 g4 p (u p) (Aa 0) (Ba b) lam ρ|
            ≤ ∑ b : Fin 4, |∑ lam : Fin 4, ∑ ρ : Fin 4,
                Wb b lam ρ * rankedMaxwellStress4 g4 p (u p) (Aa 0) (Ba b) lam ρ| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ b : Fin 4, (2 * mat11ObserverNorm4 g4 p (u p) (Wb b) *
                genObserverNorm4 g4 p (u p) (Aa 0) * genObserverNorm4 g4 p (u p) (Ba b)) :=
              Finset.sum_le_sum fun b _ =>
                abs_rankedMaxwellStress4_contract_le hlor hp hunit (Wb b) (Aa 0) (Ba b)
          _ = (2 * genObserverNorm4 g4 p (u p) (Aa 0)) *
                ∑ b : Fin 4, mat11ObserverNorm4 g4 p (u p) (Wb b) *
                  genObserverNorm4 g4 p (u p) (Ba b) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
          _ ≤ (2 * genObserverNorm4 g4 p (u p) A) *
                (unitObserverDeformationNorm4 g4 u p * genObserverNorm4 g4 p (u p) B) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hA0_le (by norm_num)) ?_
                (Finset.sum_nonneg fun b _ =>
                  mul_nonneg (mat11ObserverNorm4_nonneg _ _ _ _) (genObserverNorm4_nonneg _ _ _ _))
                (mul_nonneg (by norm_num) (genObserverNorm4_nonneg _ _ _ _))
              calc ∑ b : Fin 4, mat11ObserverNorm4 g4 p (u p) (Wb b) *
                      genObserverNorm4 g4 p (u p) (Ba b)
                  ≤ Real.sqrt (∑ b : Fin 4, (mat11ObserverNorm4 g4 p (u p) (Wb b)) ^ 2) *
                      Real.sqrt (∑ b : Fin 4, (genObserverNorm4 g4 p (u p) (Ba b)) ^ 2) :=
                    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
                _ = unitObserverDeformationNorm4 g4 u p * genObserverNorm4 g4 p (u p) B := by
                    have hu_nn : 0 ≤ unitObserverDeformationNorm4 g4 u p := by
                      unfold unitObserverDeformationNorm4; exact Real.sqrt_nonneg _
                    rw [hWb_sum_sq, hsum_B,
                        Real.sqrt_sq hu_nn,
                        Real.sqrt_sq (genObserverNorm4_nonneg _ _ _ _)]
          _ = 2 * unitObserverDeformationNorm4 g4 u p *
                genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B := by ring
      have ht3 :
          |∑ b : Fin 4, ∑ lam : Fin 4, ∑ ρ : Fin 4,
            u p ρ * stressSlotDrift4 g4 u p lam lam ρ (Aa b) (Ba b)| ≤
          (8 * (k : ℝ)) * unitObserverDeformationNorm4 g4 u p *
            genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B := by
        calc |∑ b : Fin 4, ∑ lam : Fin 4, ∑ ρ : Fin 4,
                u p ρ * stressSlotDrift4 g4 u p lam lam ρ (Aa b) (Ba b)|
            ≤ ∑ b : Fin 4, |∑ lam : Fin 4, ∑ ρ : Fin 4,
                u p ρ * stressSlotDrift4 g4 u p lam lam ρ (Aa b) (Ba b)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ b : Fin 4, ((8 * (k : ℝ)) * unitObserverDeformationNorm4 g4 u p *
                genObserverNorm4 g4 p (u p) (Aa b) * genObserverNorm4 g4 p (u p) (Ba b)) :=
              Finset.sum_le_sum fun b _ => ih (Aa b) (Ba b)
          _ = ((8 * (k : ℝ)) * unitObserverDeformationNorm4 g4 u p) *
                ∑ b : Fin 4, genObserverNorm4 g4 p (u p) (Aa b) *
                  genObserverNorm4 g4 p (u p) (Ba b) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
          _ ≤ ((8 * (k : ℝ)) * unitObserverDeformationNorm4 g4 u p) *
                (genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B) := by
              refine mul_le_mul_of_nonneg_left ?_
                (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
              calc ∑ b : Fin 4, genObserverNorm4 g4 p (u p) (Aa b) *
                      genObserverNorm4 g4 p (u p) (Ba b)
                  ≤ Real.sqrt (∑ b : Fin 4, (genObserverNorm4 g4 p (u p) (Aa b)) ^ 2) *
                      Real.sqrt (∑ b : Fin 4, (genObserverNorm4 g4 p (u p) (Ba b)) ^ 2) :=
                    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
                _ = genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B := by
                    rw [hsum_A, hsum_B,
                        Real.sqrt_sq (genObserverNorm4_nonneg _ _ _ _),
                        Real.sqrt_sq (genObserverNorm4_nonneg _ _ _ _)]
          _ = _ := by ring
      have htri3 : ∀ x y z : ℝ, |2 * x + 2 * y + z| ≤ 2 * |x| + 2 * |y| + |z| := by
        intro x y z
        calc |2 * x + 2 * y + z|
            ≤ |2 * x + 2 * y| + |z| := abs_add_le _ _
          _ ≤ |2 * x| + |2 * y| + |z| := by linarith [abs_add_le (2 * x) (2 * y)]
          _ = 2 * |x| + 2 * |y| + |z| := by simp [abs_mul]
      have htri_ap := htri3
        (∑ b : Fin 4, ∑ lam : Fin 4, ∑ ρ : Fin 4,
          Wb b lam ρ * rankedMaxwellStress4 g4 p (u p) (Aa b) (Ba 0) lam ρ)
        (∑ b : Fin 4, ∑ lam : Fin 4, ∑ ρ : Fin 4,
          Wb b lam ρ * rankedMaxwellStress4 g4 p (u p) (Aa 0) (Ba b) lam ρ)
        (∑ b : Fin 4, ∑ lam : Fin 4, ∑ ρ : Fin 4,
          u p ρ * stressSlotDrift4 g4 u p lam lam ρ (Aa b) (Ba b))
      have hrhs_eq :
          2 * (2 * unitObserverDeformationNorm4 g4 u p *
                genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B) +
          2 * (2 * unitObserverDeformationNorm4 g4 u p *
                genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B) +
          (8 * (k : ℝ)) * unitObserverDeformationNorm4 g4 u p *
            genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B =
          (8 * ((k + 1 : ℕ) : ℝ)) * unitObserverDeformationNorm4 g4 u p *
            genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B := by
        push_cast; ring
      linarith [htri_ap, ht1, ht2, ht3, hrhs_eq]

/-- **Arbitrary-Rank Inhomogeneous Maxwell Stress Principal Divergence Bound**:
For right-skew `(0, r + 2)` tensors `A, B` and right-skew `3`-slots `DA, DB : Fin 4 → GenTensorVal4 (r + 2)`,
contracting `∑_λ (T_r(DA λ, B)^λ_ρ + T_r(A, DB λ)^λ_ρ)` against `u^ρ` collapses identically to
`divLastGen4` and `curlLastGen4` with rank-independent constants `1 / 2` and `1 / 4`. -/
lemma abs_rankedMaxwellStress4_principal_div_le {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (hunit : dotProduct u ((g4 p).mulVec u) = -1) :
    ∀ {r : ℕ} {A B : GenTensorVal4 (r + 2)}
      {DA DB : Fin 4 → GenTensorVal4 (r + 2)},
      IsRightSkewGen4 A →
      IsRightSkewGen4 B →
      (∀ lam : Fin 4, IsRightSkewGen4 (DA lam)) →
      (∀ lam : Fin 4, IsRightSkewGen4 (DB lam)) →
      |∑ ρ : Fin 4, u ρ *
        ∑ lam : Fin 4,
          (rankedMaxwellStress4 g4 p u (DA lam) B lam ρ +
           rankedMaxwellStress4 g4 p u A (DB lam) lam ρ)| ≤
      (1 / 2 : ℝ) *
        (genObserverNorm4 g4 p u (divLastGen4 (fun a b => (g4 p)⁻¹ a b) DA) *
          genObserverNorm4 g4 p u B +
         genObserverNorm4 g4 p u (divLastGen4 (fun a b => (g4 p)⁻¹ a b) DB) *
          genObserverNorm4 g4 p u A) +
      (1 / 4 : ℝ) *
        (genObserverNorm4 g4 p u A * genObserverNorm4 g4 p u (curlLastGen4 DB) +
         genObserverNorm4 g4 p u B * genObserverNorm4 g4 p u (curlLastGen4 DA)) := by
  intro r
  obtain ⟨E, _, hE0, hEEt, _, _, hginv_E⟩ := exists_adaptedLorentzianFrame4 hlor hp hunit
  let Em : Fin 4 → Fin 4 → ℝ := fun α a => E α a
  have hH : ∀ α β : Fin 4, unitObserverInv4 g4 p u α β = ∑ a : Fin 4, Em α a * Em β a := by
    intro α β
    simpa [Em, Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hEEt.symm α) β
  let ηf : Fin 4 → ℝ := fun a => if a = 0 then -1 else 1
  have hη_abs : ∀ a : Fin 4, |ηf a| = 1 := by
    intro a; dsimp only [ηf]; split_ifs <;> norm_num
  have hginv_η : ∀ α β : Fin 4,
      (g4 p)⁻¹ α β = ∑ a : Fin 4, ηf a * Em α a * Em β a := by
    intro α β
    rw [hginv_E α β]
    dsimp only [ηf, Em]
    simp only [Fin.sum_univ_four]
    norm_num
  have hginv_sym : ∀ a b : Fin 4, (g4 p)⁻¹ a b = (g4 p)⁻¹ b a := by
    intro a b
    rw [hginv_E a b, hginv_E b a]; ring
  induction r with
  | zero =>
      intro A B DA DB hA hB hDA hDB
      let F : Fin 4 → Fin 4 → ℝ := fun μ ν => A ![μ, ν]
      let G : Fin 4 → Fin 4 → ℝ := fun μ ν => B ![μ, ν]
      let DF : Fin 4 → Fin 4 → Fin 4 → ℝ := fun lam μ ν => DA lam ![μ, ν]
      let DG : Fin 4 → Fin 4 → Fin 4 → ℝ := fun lam μ ν => DB lam ![μ, ν]
      have hdiv_pt : ∀ ρ : Fin 4,
          (∑ lam : Fin 4,
            (rankedMaxwellStress4 (r := 0) g4 p u (DA lam) B lam ρ +
             rankedMaxwellStress4 (r := 0) g4 p u A (DB lam) lam ρ)) =
          (1 / 2 : ℝ) *
            (∑ ν : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ ν σ *
                (divLastGen4 (fun a b => (g4 p)⁻¹ a b) DA ![ν] * G ρ σ +
                 divLastGen4 (fun a b => (g4 p)⁻¹ a b) DB ![ν] * F ρ σ)) -
          (1 / 4 : ℝ) *
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ *
                (F μ ν * curlLastGen4 DB ![ρ, κ, σ] +
                 G μ ν * curlLastGen4 DA ![ρ, κ, σ])) := by
        intro ρ
        have h1 :
            (∑ lam : Fin 4,
              (rankedMaxwellStress4 (r := 0) g4 p u (DA lam) B lam ρ +
               rankedMaxwellStress4 (r := 0) g4 p u A (DB lam) lam ρ)) =
            ∑ lam : Fin 4,
              ((1 / 2 : ℝ) *
                (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
                  (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ *
                    (DF lam μ ν * G ρ σ + F μ ν * DG lam ρ σ +
                     DG lam μ ν * F ρ σ + G μ ν * DF lam ρ σ)) -
               (1 / 4 : ℝ) * (if lam = ρ then 1 else 0) *
                (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
                  (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ *
                    (DF lam μ ν * G κ σ + F μ ν * DG lam κ σ))) := by
          refine Finset.sum_congr rfl fun lam _ => ?_
          unfold rankedMaxwellStress4 maxwellStress4
          change ((1 / 2 : ℝ) * (∑ μ, ∑ ν, ∑ σ,
              (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (DF lam μ ν * G ρ σ + G μ ν * DF lam ρ σ)) -
            (1 / 4 : ℝ) * (if lam = ρ then 1 else 0) *
              (∑ μ, ∑ ν, ∑ κ, ∑ σ, (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * DF lam μ ν * G κ σ)) +
            ((1 / 2 : ℝ) * (∑ μ, ∑ ν, ∑ σ,
              (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (F μ ν * DG lam ρ σ + DG lam μ ν * F ρ σ)) -
            (1 / 4 : ℝ) * (if lam = ρ then 1 else 0) *
              (∑ μ, ∑ ν, ∑ κ, ∑ σ, (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * F μ ν * DG lam κ σ)) = _
          have ha :
              (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
                (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (DF lam μ ν * G ρ σ + G μ ν * DF lam ρ σ)) +
              (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
                (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (F μ ν * DG lam ρ σ + DG lam μ ν * F ρ σ)) =
              ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
                (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ *
                  (DF lam μ ν * G ρ σ + F μ ν * DG lam ρ σ +
                   DG lam μ ν * F ρ σ + G μ ν * DF lam ρ σ) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun μ _ => by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun ν _ => by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun σ _ => by ring
          have hb :
              (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
                (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * DF lam μ ν * G κ σ) +
              (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
                (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * F μ ν * DG lam κ σ) =
              ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
                (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * (DF lam μ ν * G κ σ + F μ ν * DG lam κ σ) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun μ _ => by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun ν _ => by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun κ _ => by
                  rw [← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun σ _ => by ring
          rw [← ha, ← hb]; ring
        rw [h1, maxwellStress4_inhomogeneous_principal_div hginv_sym hA hB hDA hDB ρ]
        rfl
      -- Helper 1: `|∑_ρ u ρ * ∑_{ν, σ} (g4 p)⁻¹ ν σ * (V ![ν] * H ![ρ, σ])| ≤ |V|_{G_u} |H|_{G_u}`
      have hdiv_pair_le : ∀ (V : GenTensorVal4 1) (H : GenTensorVal4 2),
          |∑ ρ : Fin 4, u ρ * ∑ ν : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ ν σ * (V ![ν] * H ![ρ, σ])| ≤
          genObserverNorm4 g4 p u V * genObserverNorm4 g4 p u H := by
        intro V H
        let Vt : Fin 4 → ℝ := fun b => ∑ ν : Fin 4, Em ν b * V ![ν]
        let Ht : Fin 4 → Fin 4 → ℝ := fun a b => ∑ ρ : Fin 4, ∑ σ : Fin 4, Em ρ a * Em σ b * H ![ρ, σ]
        have hV_norm : genObserverNorm4 g4 p u V = Real.sqrt (∑ b : Fin 4, (Vt b) ^ 2) := by
          unfold genObserverNorm4 genObserverNormSq4 genObserverInner4
          congr 1
          rw [genMatrixInner4_eq_frame_sum _ Em hH, sum_fin_fun_succ4]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Fintype.sum_unique, ← sq]
          congr 1
        have hH_norm : genObserverNorm4 g4 p u H =
            Real.sqrt (∑ a : Fin 4, ∑ b : Fin 4, (Ht a b) ^ 2) := by
          unfold genObserverNorm4 genObserverNormSq4 genObserverInner4
          congr 1
          rw [genMatrixInner4_eq_frame_sum _ Em hH, sum_fin_fun_succ4]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [sum_fin_fun_succ4]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Fintype.sum_unique, ← sq]
          congr 1
          rw [genFrameTransform4_cons]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [genFrameTransform4_cons, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          have ht : (Fin.cons ρ (Fin.cons σ Fin.elim0) : Fin 2 → Fin 4) = ![ρ, σ] := by
            funext m; fin_cases m <;> rfl
          dsimp only [genFrameTransform4]; rw [ht]; ring
        have hpair_eq :
            (∑ ρ : Fin 4, u ρ * ∑ ν : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ ν σ * (V ![ν] * H ![ρ, σ])) =
            ∑ b : Fin 4, ηf b * Vt b * Ht 0 b := by
          have huE : ∀ ρ : Fin 4, u ρ = Em ρ 0 := fun ρ => (hE0 ρ).symm
          simp_rw [huE, hginv_η]
          dsimp only [Vt, Ht]
          simp only [Fin.sum_univ_four]; ring
        rw [hpair_eq, hV_norm, hH_norm]
        calc |∑ b : Fin 4, ηf b * Vt b * Ht 0 b|
            ≤ ∑ b : Fin 4, |ηf b * Vt b * Ht 0 b| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ b : Fin 4, |Vt b| * |Ht 0 b| := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [mul_assoc, abs_mul, abs_mul, hη_abs b, one_mul]
          _ ≤ Real.sqrt (∑ b : Fin 4, |Vt b| ^ 2) * Real.sqrt (∑ b : Fin 4, |Ht 0 b| ^ 2) :=
              Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
          _ ≤ Real.sqrt (∑ b : Fin 4, (Vt b) ^ 2) *
                Real.sqrt (∑ a : Fin 4, ∑ b : Fin 4, (Ht a b) ^ 2) := by
              simp_rw [sq_abs]
              refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
              exact Finset.single_le_sum (f := fun a => ∑ b : Fin 4, (Ht a b) ^ 2)
                (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ 0)
      -- Helper 2: `|∑_ρ u ρ * ∑_{μ, ν, κ, σ} g^{μκ} g^{νσ} (H ![μ, ν] * C ![ρ, κ, σ])| ≤ |H|_{G_u} |C|_{G_u}`
      have hcurl_pair_le : ∀ (H : GenTensorVal4 2) (C : GenTensorVal4 3),
          |∑ ρ : Fin 4, u ρ * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * (H ![μ, ν] * C ![ρ, κ, σ])| ≤
          genObserverNorm4 g4 p u H * genObserverNorm4 g4 p u C := by
        intro H C
        let Ht : Fin 4 → Fin 4 → ℝ := fun b c => ∑ μ : Fin 4, ∑ ν : Fin 4, Em μ b * Em ν c * H ![μ, ν]
        let Ct : Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c =>
          ∑ ρ : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4, Em ρ a * Em κ b * Em σ c * C ![ρ, κ, σ]
        have hH_norm : genObserverNorm4 g4 p u H =
            Real.sqrt (∑ b : Fin 4, ∑ c : Fin 4, (Ht b c) ^ 2) := by
          unfold genObserverNorm4 genObserverNormSq4 genObserverInner4
          congr 1
          rw [genMatrixInner4_eq_frame_sum _ Em hH, sum_fin_fun_succ4]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [sum_fin_fun_succ4]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Fintype.sum_unique, ← sq]
          congr 1
          rw [genFrameTransform4_cons]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [genFrameTransform4_cons, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => ?_
          have ht : (Fin.cons μ (Fin.cons ν Fin.elim0) : Fin 2 → Fin 4) = ![μ, ν] := by
            funext m; fin_cases m <;> rfl
          dsimp only [genFrameTransform4]; rw [ht]; ring
        have hC_norm : genObserverNorm4 g4 p u C =
            Real.sqrt (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, (Ct a b c) ^ 2) := by
          unfold genObserverNorm4 genObserverNormSq4 genObserverInner4
          congr 1
          rw [genMatrixInner4_eq_frame_sum _ Em hH, sum_fin_fun_succ4]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [sum_fin_fun_succ4]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [sum_fin_fun_succ4]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Fintype.sum_unique, ← sq]
          congr 1
          rw [genFrameTransform4_cons]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [genFrameTransform4_cons, Finset.mul_sum]
          refine Finset.sum_congr rfl fun κ _ => ?_
          rw [genFrameTransform4_cons, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          have ht : (Fin.cons ρ (Fin.cons κ (Fin.cons σ Fin.elim0)) : Fin 3 → Fin 4) = ![ρ, κ, σ] := by
            funext m; fin_cases m <;> rfl
          dsimp only [genFrameTransform4]; rw [ht]; ring
        have hpair_eq :
            (∑ ρ : Fin 4, u ρ * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * (H ![μ, ν] * C ![ρ, κ, σ])) =
            ∑ b : Fin 4, ∑ c : Fin 4, ηf b * ηf c * Ht b c * Ct 0 b c := by
          have huE : ∀ ρ : Fin 4, u ρ = Em ρ 0 := fun ρ => (hE0 ρ).symm
          have hC0 : ∀ κ σ : Fin 4,
              (∑ ρ : Fin 4, Em ρ 0 * C ![ρ, κ, σ]) =
                let f0 := fun κ' σ' => ∑ ρ : Fin 4, Em ρ 0 * C ![ρ, κ', σ']
                f0 κ σ := fun _ _ => rfl
          -- Factor `(∑ ρ, Em ρ 0 * C ![ρ, κ, σ])` out first so we turn a 5-index sum into a 2-form trace!
          let C0 : Fin 4 → Fin 4 → ℝ := fun κ σ => ∑ ρ : Fin 4, Em ρ 0 * C ![ρ, κ, σ]
          have hstep1 :
              (∑ ρ : Fin 4, u ρ * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
                (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * (H ![μ, ν] * C ![ρ, κ, σ])) =
              ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
                (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * H ![μ, ν] * C0 κ σ := by
            simp_rw [huE, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun κ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ => ?_
            dsimp only [C0]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun ρ _ => by ring
          rw [hstep1]
          have hC0_pull : ∀ b c : Fin 4,
              (∑ κ : Fin 4, Em κ b * (∑ σ : Fin 4, Em σ c * C0 κ σ)) = Ct 0 b c := by
            intro b c
            dsimp only [C0, Ct]
            simp only [Fin.sum_univ_four]; ring
          have hH_pull : ∀ b c : Fin 4,
              (∑ μ : Fin 4, Em μ b * (∑ ν : Fin 4, Em ν c * H ![μ, ν])) = Ht b c := by
            intro b c
            dsimp only [Ht]
            exact Finset.sum_congr rfl fun μ _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by ring
          simp_rw [hginv_η]
          trans (∑ μ : Fin 4, ∑ ν : Fin 4, H ![μ, ν] *
              (∑ b : Fin 4, ∑ c : Fin 4, ηf b * ηf c * Em μ b * Em ν c * Ct 0 b c))
          · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
            have hκσ :
                (∑ κ : Fin 4, ∑ σ : Fin 4,
                  (∑ b : Fin 4, ηf b * Em μ b * Em κ b) *
                    (∑ c : Fin 4, ηf c * Em ν c * Em σ c) * H ![μ, ν] * C0 κ σ) =
                H ![μ, ν] * ∑ b : Fin 4, ∑ c : Fin 4,
                  (ηf b * ηf c * Em μ b * Em ν c) *
                    (∑ κ : Fin 4, Em κ b * (∑ σ : Fin 4, Em σ c * C0 κ σ)) := by
              trans (H ![μ, ν] * ∑ κ : Fin 4, ∑ b : Fin 4, (ηf b * Em μ b * Em κ b) *
                  (∑ c : Fin 4, ηf c * Em ν c * (∑ σ : Fin 4, Em σ c * C0 κ σ)))
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun κ _ => ?_
                simp only [Fin.sum_univ_four]; ring
              · congr 1
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ => ?_
                simp only [Fin.sum_univ_four]; ring
            rw [hκσ]
            congr 1
            exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
              rw [hC0_pull b c]
          · trans (∑ b : Fin 4, ∑ c : Fin 4, (ηf b * ηf c * Ct 0 b c) *
                (∑ μ : Fin 4, Em μ b * (∑ ν : Fin 4, Em ν c * H ![μ, ν])))
            · trans (∑ μ : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ ν : Fin 4,
                  (ηf b * ηf c * Ct 0 b c) * (Em μ b * (Em ν c * H ![μ, ν])))
              · refine Finset.sum_congr rfl fun μ _ => ?_
                trans (∑ ν : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
                    (ηf b * ηf c * Ct 0 b c) * (Em μ b * (Em ν c * H ![μ, ν])))
                · refine Finset.sum_congr rfl fun ν _ => ?_
                  simp only [Fin.sum_univ_four]; ring
                · rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ => ?_
                simp_rw [Finset.mul_sum]
            · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
              rw [hH_pull b c]; ring
        rw [hpair_eq, hH_norm, hC_norm]
        let P2 := Fin 4 × Fin 4
        have hL2 : ∀ f : P2 → ℝ, (∑ x : Fin 4, ∑ y : Fin 4, f (x, y)) = ∑ q : P2, f q :=
          fun _ => (Fintype.sum_prod_type _).symm
        calc |∑ b : Fin 4, ∑ c : Fin 4, ηf b * ηf c * Ht b c * Ct 0 b c|
            ≤ ∑ b : Fin 4, |∑ c : Fin 4, ηf b * ηf c * Ht b c * Ct 0 b c| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ b : Fin 4, ∑ c : Fin 4, |ηf b * ηf c * Ht b c * Ct 0 b c| :=
              Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
          _ = ∑ bc : P2, |Ht bc.1 bc.2| * |Ct 0 bc.1 bc.2| := by
              rw [← hL2 (fun bc => |Ht bc.1 bc.2| * |Ct 0 bc.1 bc.2|)]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
              have h1 : ηf b * ηf c * Ht b c * Ct 0 b c =
                  ηf b * (ηf c * (Ht b c * Ct 0 b c)) := by ring
              rw [h1, abs_mul, abs_mul, abs_mul, hη_abs b, hη_abs c]; ring
          _ ≤ Real.sqrt (∑ bc : P2, |Ht bc.1 bc.2| ^ 2) *
                Real.sqrt (∑ bc : P2, |Ct 0 bc.1 bc.2| ^ 2) :=
              Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
          _ ≤ Real.sqrt (∑ b : Fin 4, ∑ c : Fin 4, (Ht b c) ^ 2) *
                Real.sqrt (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, (Ct a b c) ^ 2) := by
              simp_rw [sq_abs]
              rw [← hL2 (fun bc => (Ht bc.1 bc.2) ^ 2), ← hL2 (fun bc => (Ct 0 bc.1 bc.2) ^ 2)]
              refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
              exact Finset.single_le_sum
                (f := fun a => ∑ b : Fin 4, ∑ c : Fin 4, (Ct a b c) ^ 2)
                (fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => sq_nonneg _)
                (Finset.mem_univ 0)
      simp_rw [hdiv_pt]
      have hlin_split :
          (∑ ρ : Fin 4, u ρ *
            ((1 / 2 : ℝ) *
              (∑ ν : Fin 4, ∑ σ : Fin 4,
                (g4 p)⁻¹ ν σ *
                  (divLastGen4 (fun a b => (g4 p)⁻¹ a b) DA ![ν] * G ρ σ +
                   divLastGen4 (fun a b => (g4 p)⁻¹ a b) DB ![ν] * F ρ σ)) -
             (1 / 4 : ℝ) *
              (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
                (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ *
                  (F μ ν * curlLastGen4 DB ![ρ, κ, σ] +
                   G μ ν * curlLastGen4 DA ![ρ, κ, σ])))) =
          (1 / 2 : ℝ) *
            ((∑ ρ : Fin 4, u ρ * ∑ ν : Fin 4, ∑ σ : Fin 4,
                (g4 p)⁻¹ ν σ * (divLastGen4 (fun a b => (g4 p)⁻¹ a b) DA ![ν] * B ![ρ, σ])) +
             (∑ ρ : Fin 4, u ρ * ∑ ν : Fin 4, ∑ σ : Fin 4,
                (g4 p)⁻¹ ν σ * (divLastGen4 (fun a b => (g4 p)⁻¹ a b) DB ![ν] * A ![ρ, σ]))) -
          (1 / 4 : ℝ) *
            ((∑ ρ : Fin 4, u ρ * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
                (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * (A ![μ, ν] * curlLastGen4 DB ![ρ, κ, σ])) +
             (∑ ρ : Fin 4, u ρ * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
                (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * (B ![μ, ν] * curlLastGen4 DA ![ρ, κ, σ]))) := by
        dsimp only [F, G]
        have h1 : ∀ ρ : Fin 4,
            (∑ ν : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ ν σ *
                (divLastGen4 (fun a b => (g4 p)⁻¹ a b) DA ![ν] * B ![ρ, σ] +
                 divLastGen4 (fun a b => (g4 p)⁻¹ a b) DB ![ν] * A ![ρ, σ])) =
            (∑ ν : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ ν σ * (divLastGen4 (fun a b => (g4 p)⁻¹ a b) DA ![ν] * B ![ρ, σ])) +
            (∑ ν : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ ν σ * (divLastGen4 (fun a b => (g4 p)⁻¹ a b) DB ![ν] * A ![ρ, σ])) := by
          intro ρ
          simp_rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun σ _ => by ring
        have h2 : ∀ ρ : Fin 4,
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ *
                (A ![μ, ν] * curlLastGen4 DB ![ρ, κ, σ] +
                 B ![μ, ν] * curlLastGen4 DA ![ρ, κ, σ])) =
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * (A ![μ, ν] * curlLastGen4 DB ![ρ, κ, σ])) +
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * (B ![μ, ν] * curlLastGen4 DA ![ρ, κ, σ])) := by
          intro ρ
          simp_rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
            Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun σ _ => by ring
        simp_rw [h1, h2]
        trans (∑ ρ : Fin 4,
            ((1 / 2 : ℝ) * (u ρ * ∑ ν, ∑ σ,
                (g4 p)⁻¹ ν σ * (divLastGen4 (fun a b => (g4 p)⁻¹ a b) DA ![ν] * B ![ρ, σ])) +
             (1 / 2 : ℝ) * (u ρ * ∑ ν, ∑ σ,
                (g4 p)⁻¹ ν σ * (divLastGen4 (fun a b => (g4 p)⁻¹ a b) DB ![ν] * A ![ρ, σ])) -
             ((1 / 4 : ℝ) * (u ρ * ∑ μ, ∑ ν, ∑ κ, ∑ σ,
                (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * (A ![μ, ν] * curlLastGen4 DB ![ρ, κ, σ])) +
              (1 / 4 : ℝ) * (u ρ * ∑ μ, ∑ ν, ∑ κ, ∑ σ,
                (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * (B ![μ, ν] * curlLastGen4 DA ![ρ, κ, σ])))))
        · exact Finset.sum_congr rfl fun ρ _ => by ring
        · simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      rw [hlin_split]
      have htri4 : ∀ a b c d : ℝ,
          |(1 / 2 : ℝ) * (a + b) - (1 / 4 : ℝ) * (c + d)| ≤
            (1 / 2 : ℝ) * (|a| + |b|) + (1 / 4 : ℝ) * (|c| + |d|) := by
        intro a b c d
        calc |(1 / 2 : ℝ) * (a + b) - (1 / 4 : ℝ) * (c + d)|
            ≤ |(1 / 2 : ℝ) * (a + b)| + |(1 / 4 : ℝ) * (c + d)| := abs_sub _ _
          _ = (1 / 2 : ℝ) * |a + b| + (1 / 4 : ℝ) * |c + d| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
                abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          _ ≤ (1 / 2 : ℝ) * (|a| + |b|) + (1 / 4 : ℝ) * (|c| + |d|) := by
              linarith [abs_add_le a b, abs_add_le c d]
      linarith [htri4
        (∑ ρ : Fin 4, u ρ * ∑ ν, ∑ σ,
          (g4 p)⁻¹ ν σ * (divLastGen4 (fun a b => (g4 p)⁻¹ a b) DA ![ν] * B ![ρ, σ]))
        (∑ ρ : Fin 4, u ρ * ∑ ν, ∑ σ,
          (g4 p)⁻¹ ν σ * (divLastGen4 (fun a b => (g4 p)⁻¹ a b) DB ![ν] * A ![ρ, σ]))
        (∑ ρ : Fin 4, u ρ * ∑ μ, ∑ ν, ∑ κ, ∑ σ,
          (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * (A ![μ, ν] * curlLastGen4 DB ![ρ, κ, σ]))
        (∑ ρ : Fin 4, u ρ * ∑ μ, ∑ ν, ∑ κ, ∑ σ,
          (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * (B ![μ, ν] * curlLastGen4 DA ![ρ, κ, σ])),
        hdiv_pair_le (divLastGen4 (fun a b => (g4 p)⁻¹ a b) DA) B,
        hdiv_pair_le (divLastGen4 (fun a b => (g4 p)⁻¹ a b) DB) A,
        hcurl_pair_le A (curlLastGen4 DB),
        hcurl_pair_le B (curlLastGen4 DA)]
  | succ k ih =>
      intro A B DA DB hA hB hDA hDB
      let Aa : Fin 4 → GenTensorVal4 (k + 2) := fun a J => ∑ α : Fin 4, Em α a * A (Fin.cons α J)
      let Ba : Fin 4 → GenTensorVal4 (k + 2) := fun a J => ∑ α : Fin 4, Em α a * B (Fin.cons α J)
      let DAa : Fin 4 → Fin 4 → GenTensorVal4 (k + 2) :=
        fun a lam J => ∑ α : Fin 4, Em α a * DA lam (Fin.cons α J)
      let DBa : Fin 4 → Fin 4 → GenTensorVal4 (k + 2) :=
        fun a lam J => ∑ α : Fin 4, Em α a * DB lam (Fin.cons α J)
      have hAa_sk : ∀ a : Fin 4, IsRightSkewGen4 (Aa a) :=
        fun a => isRightSkewGen4_finset_sum Finset.univ fun α _ =>
          isRightSkewGen4_smul (Em α a) (hA α)
      have hBa_sk : ∀ a : Fin 4, IsRightSkewGen4 (Ba a) :=
        fun a => isRightSkewGen4_finset_sum Finset.univ fun α _ =>
          isRightSkewGen4_smul (Em α a) (hB α)
      have hDAa_sk : ∀ a lam : Fin 4, IsRightSkewGen4 (DAa a lam) :=
        fun a lam => isRightSkewGen4_finset_sum Finset.univ fun α _ =>
          isRightSkewGen4_smul (Em α a) (hDA lam α)
      have hDBa_sk : ∀ a lam : Fin 4, IsRightSkewGen4 (DBa a lam) :=
        fun a lam => isRightSkewGen4_finset_sum Finset.univ fun α _ =>
          isRightSkewGen4_smul (Em α a) (hDB lam α)
      have hnorm_slice_sum : ∀ {m : ℕ} (T : GenTensorVal4 (m + 1)),
          (∑ a : Fin 4,
            (genObserverNorm4 g4 p u (fun J => ∑ α : Fin 4, Em α a * T (Fin.cons α J))) ^ 2) =
          (genObserverNorm4 g4 p u T) ^ 2 := by
        intro m T
        simp_rw [genObserverNorm4_sq hlor hp hunit]
        unfold genObserverNormSq4 genObserverInner4
        rw [genMatrixInner4_eq_frame_sum _ Em hH T T, sum_fin_fun_succ4]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [genMatrixInner4_eq_frame_sum _ Em hH]
        refine Finset.sum_congr rfl fun J _ => ?_
        have hlin : genFrameTransform4 Em (fun J' => ∑ α : Fin 4, Em α a * T (Fin.cons α J')) J =
            genFrameTransform4 Em T (Fin.cons a J) := by
          rw [genFrameTransform4_finset_sum]
          simp_rw [genFrameTransform4_smul]
          rw [genFrameTransform4_cons]
        rw [hlin]
      have hdiv_head : ∀ (D : Fin 4 → GenTensorVal4 ((k + 1) + 2)) (a : Fin 4),
          divLastGen4 (fun x y => (g4 p)⁻¹ x y)
            (fun lam J => ∑ α : Fin 4, Em α a * D lam (Fin.cons α J)) =
          (fun J => ∑ α : Fin 4, Em α a *
            divLastGen4 (fun x y => (g4 p)⁻¹ x y) D (Fin.cons α J)) := by
        intro D a; ext J
        rw [divLastGen4_finset_sum Finset.univ]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [divLastGen4_smul]
        rfl
      have hcurl_head : ∀ (D : Fin 4 → GenTensorVal4 ((k + 1) + 2)) (a : Fin 4),
          curlLastGen4 (fun lam J => ∑ α : Fin 4, Em α a * D lam (Fin.cons α J)) =
          (fun J => ∑ α : Fin 4, Em α a * curlLastGen4 D (Fin.cons α J)) := by
        intro D a; ext J
        have hfin_curl : ∀ {m : ℕ} (f : Fin 4 → Fin 4 → GenTensorVal4 (m + 2))
            (J' : Fin (m + 3) → Fin 4),
            curlLastGen4 (fun lam L => ∑ α : Fin 4, Em α a * f α lam L) J' =
              ∑ α : Fin 4, Em α a * curlLastGen4 (f α) J' := by
          intro m
          induction m with
          | zero =>
              intro f J'
              simp only [curlLastGen4]
              simp only [Fin.sum_univ_four]; ring
          | succ m' ihm =>
              intro f J'
              exact ihm (fun α lam L => f α lam (Fin.cons (J' 0) L)) (Fin.tail J')
        exact hfin_curl (fun α lam L => D lam (Fin.cons α L)) J
      have hS_diag : ∀ (X Y : GenTensorVal4 ((k + 1) + 2)) (lam ρ : Fin 4),
          rankedMaxwellStress4 (r := k + 1) g4 p u X Y lam ρ =
            ∑ a : Fin 4,
              rankedMaxwellStress4 g4 p u
                (fun J => ∑ α : Fin 4, Em α a * X (Fin.cons α J))
                (fun J => ∑ α : Fin 4, Em α a * Y (Fin.cons α J)) lam ρ := by
        intro X Y lam ρ
        have hbil : ∀ a : Fin 4,
            rankedMaxwellStress4 g4 p u
              (fun J => ∑ α : Fin 4, Em α a * X (Fin.cons α J))
              (fun J => ∑ α : Fin 4, Em α a * Y (Fin.cons α J)) lam ρ =
            ∑ α : Fin 4, ∑ α' : Fin 4,
              (Em α a * Em α' a) *
                rankedMaxwellStress4 g4 p u
                  (fun J => X (Fin.cons α J)) (fun J' => Y (Fin.cons α' J')) lam ρ := by
          intro a
          rw [rankedMaxwellStress4_finset_sum_left]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [rankedMaxwellStress4_smul_left, rankedMaxwellStress4_symm hlor hp,
              rankedMaxwellStress4_finset_sum_left, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α' _ => ?_
          rw [rankedMaxwellStress4_smul_left, rankedMaxwellStress4_symm hlor hp]; ring
        have hdef : rankedMaxwellStress4 (r := k + 1) g4 p u X Y lam ρ =
            ∑ α : Fin 4, ∑ α' : Fin 4,
              unitObserverInv4 g4 p u α α' *
                rankedMaxwellStress4 g4 p u
                  (fun J => X (Fin.cons α J)) (fun J' => Y (Fin.cons α' J')) lam ρ := rfl
        rw [hdef]
        simp_rw [hH, hbil]
        obtain ⟨Sxy, hSxy⟩ : ∃ Sxy : Fin 4 → Fin 4 → ℝ,
            Sxy = fun α α' =>
              rankedMaxwellStress4 g4 p u
                (fun J => X (Fin.cons α J)) (fun J' => Y (Fin.cons α' J')) lam ρ := ⟨_, rfl⟩
        have h1 : ∀ α α', rankedMaxwellStress4 g4 p u
            (fun J => X (Fin.cons α J)) (fun J' => Y (Fin.cons α' J')) lam ρ = Sxy α α' :=
          fun α α' => congrFun (congrFun hSxy.symm α) α'
        simp_rw [h1]
        simp only [Fin.sum_univ_four]; ring
      have hlhs_sum_a :
          (∑ ρ : Fin 4, u ρ *
            ∑ lam : Fin 4,
              (rankedMaxwellStress4 (r := k + 1) g4 p u (DA lam) B lam ρ +
               rankedMaxwellStress4 (r := k + 1) g4 p u A (DB lam) lam ρ)) =
          ∑ a : Fin 4, ∑ ρ : Fin 4, u ρ *
            ∑ lam : Fin 4,
              (rankedMaxwellStress4 g4 p u (DAa a lam) (Ba a) lam ρ +
               rankedMaxwellStress4 g4 p u (Aa a) (DBa a lam) lam ρ) := by
        simp_rw [hS_diag]
        dsimp only [Aa, Ba, DAa, DBa]
        trans (∑ ρ : Fin 4, ∑ a : Fin 4, u ρ *
            ∑ lam : Fin 4,
              (rankedMaxwellStress4 g4 p u
                (fun J => ∑ α : Fin 4, Em α a * DA lam (Fin.cons α J))
                (fun J => ∑ α : Fin 4, Em α a * B (Fin.cons α J)) lam ρ +
               rankedMaxwellStress4 g4 p u
                (fun J => ∑ α : Fin 4, Em α a * A (Fin.cons α J))
                (fun J => ∑ α : Fin 4, Em α a * DB lam (Fin.cons α J)) lam ρ))
        · refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          simp_rw [← Finset.sum_add_distrib]
          exact Finset.sum_comm
        · exact Finset.sum_comm
      rw [hlhs_sum_a]
      have hcs_pair : ∀ {m₁ m₂ : ℕ} (T₁ : GenTensorVal4 (m₁ + 1)) (T₂ : GenTensorVal4 (m₂ + 1)),
          (∑ a : Fin 4,
            genObserverNorm4 g4 p u (fun J => ∑ α : Fin 4, Em α a * T₁ (Fin.cons α J)) *
              genObserverNorm4 g4 p u (fun J => ∑ α : Fin 4, Em α a * T₂ (Fin.cons α J))) ≤
          genObserverNorm4 g4 p u T₁ * genObserverNorm4 g4 p u T₂ := by
        intro m₁ m₂ T₁ T₂
        calc ∑ a : Fin 4, _ * _
            ≤ Real.sqrt (∑ a : Fin 4,
                (genObserverNorm4 g4 p u (fun J => ∑ α : Fin 4, Em α a * T₁ (Fin.cons α J))) ^ 2) *
              Real.sqrt (∑ a : Fin 4,
                (genObserverNorm4 g4 p u (fun J => ∑ α : Fin 4, Em α a * T₂ (Fin.cons α J))) ^ 2) :=
              Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
          _ = genObserverNorm4 g4 p u T₁ * genObserverNorm4 g4 p u T₂ := by
              rw [hnorm_slice_sum T₁, hnorm_slice_sum T₂,
                  Real.sqrt_sq (genObserverNorm4_nonneg _ _ _ _),
                  Real.sqrt_sq (genObserverNorm4_nonneg _ _ _ _)]
      have hstep_a : ∀ a : Fin 4,
          |∑ ρ : Fin 4, u ρ *
            ∑ lam : Fin 4,
              (rankedMaxwellStress4 g4 p u (DAa a lam) (Ba a) lam ρ +
               rankedMaxwellStress4 g4 p u (Aa a) (DBa a lam) lam ρ)| ≤
          (1 / 2 : ℝ) *
            (genObserverNorm4 g4 p u
              (fun J => ∑ α : Fin 4, Em α a *
                divLastGen4 (fun x y => (g4 p)⁻¹ x y) DA (Fin.cons α J)) *
              genObserverNorm4 g4 p u (Ba a) +
             genObserverNorm4 g4 p u
              (fun J => ∑ α : Fin 4, Em α a *
                divLastGen4 (fun x y => (g4 p)⁻¹ x y) DB (Fin.cons α J)) *
              genObserverNorm4 g4 p u (Aa a)) +
          (1 / 4 : ℝ) *
            (genObserverNorm4 g4 p u (Aa a) *
              genObserverNorm4 g4 p u
                (fun J => ∑ α : Fin 4, Em α a * curlLastGen4 DB (Fin.cons α J)) +
             genObserverNorm4 g4 p u (Ba a) *
              genObserverNorm4 g4 p u
                (fun J => ∑ α : Fin 4, Em α a * curlLastGen4 DA (Fin.cons α J))) := by
        intro a
        simpa only [DAa, DBa, hdiv_head DA a, hdiv_head DB a, hcurl_head DA a, hcurl_head DB a]
          using ih (hAa_sk a) (hBa_sk a) (hDAa_sk a) (hDBa_sk a)
      have hsum_le :
          |∑ a : Fin 4, ∑ ρ : Fin 4, u ρ *
            ∑ lam : Fin 4,
              (rankedMaxwellStress4 g4 p u (DAa a lam) (Ba a) lam ρ +
               rankedMaxwellStress4 g4 p u (Aa a) (DBa a lam) lam ρ)| ≤
          (1 / 2 : ℝ) *
            ((∑ a : Fin 4,
                genObserverNorm4 g4 p u
                  (fun J => ∑ α : Fin 4, Em α a *
                    divLastGen4 (fun x y => (g4 p)⁻¹ x y) DA (Fin.cons α J)) *
                  genObserverNorm4 g4 p u (Ba a)) +
             (∑ a : Fin 4,
                genObserverNorm4 g4 p u
                  (fun J => ∑ α : Fin 4, Em α a *
                    divLastGen4 (fun x y => (g4 p)⁻¹ x y) DB (Fin.cons α J)) *
                  genObserverNorm4 g4 p u (Aa a))) +
          (1 / 4 : ℝ) *
            ((∑ a : Fin 4,
                genObserverNorm4 g4 p u (Aa a) *
                  genObserverNorm4 g4 p u
                    (fun J => ∑ α : Fin 4, Em α a * curlLastGen4 DB (Fin.cons α J))) +
             (∑ a : Fin 4,
                genObserverNorm4 g4 p u (Ba a) *
                  genObserverNorm4 g4 p u
                    (fun J => ∑ α : Fin 4, Em α a * curlLastGen4 DA (Fin.cons α J)))) := by
        calc |∑ a : Fin 4, _|
            ≤ ∑ a : Fin 4, |∑ ρ : Fin 4, u ρ * _| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a : Fin 4, _ := Finset.sum_le_sum fun a _ => hstep_a a
          _ = _ := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
      linarith [hsum_le,
        hcs_pair (divLastGen4 (fun x y => (g4 p)⁻¹ x y) DA) B,
        hcs_pair (divLastGen4 (fun x y => (g4 p)⁻¹ x y) DB) A,
        hcs_pair A (curlLastGen4 DB),
        hcs_pair B (curlLastGen4 DA)]

/-- **Densitized Coordinate Divergence Bound for `rankedMaxwellCurrent4` at Arbitrary Rank `r`**:
For any `C¹` Lorentzian metric `g4` on open `U`, any differentiable unit timelike field `u` at
`p ∈ U`, and any differentiable right-skew `(0, r + 2)` tensor field `A`,
`|∑_λ ∂_λ (√(-det g) J_u^λ(A))(p)| ≤
   √(-det g(p)) * (((8 r + 2) |∇u(p)|_{G_u}) |A(p)|_{G_u}² +
     |A(p)|_{G_u} (|divLast(∇A)(p)|_{G_u} + (1 / 2) |curlLast(∇A)(p)|_{G_u}))`. -/
theorem abs_coordDiv_densitized_rankedMaxwellCurrent4_le
    {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun q => g4 q α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {u : SpacetimePt4 → Fin 4 → ℝ} {p : SpacetimePt4} (hp : p ∈ U)
    (hunit : dotProduct (u p) ((g4 p).mulVec (u p)) = -1)
    (hu_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun q => u q μ) p)
    {r : ℕ} {A : GenTensorField4 (r + 2)}
    (hA_skew : ∀ q : SpacetimePt4, IsRightSkewGen4 (A q))
    (hA_diff : ∀ I : Fin (r + 2) → Fin 4, DifferentiableAt ℝ (fun q => A q I) p) :
    |∑ lam : Fin 4,
      pderivE4 lam
        (fun q => Real.sqrt (- (g4 q).det) * rankedMaxwellCurrent4 g4 q (u q) (A q) lam) p| ≤
    Real.sqrt (- (g4 p).det) *
      (((8 * (r : ℝ) + 2) * unitObserverDeformationNorm4 g4 u p) *
        genObserverNormSq4 g4 p (u p) (A p) +
       genObserverNorm4 g4 p (u p) (A p) *
        (genObserverNorm4 g4 p (u p)
          (divLastGen4 (fun a b => (g4 p)⁻¹ a b)
            (fun lam I => covDerivGen4 g4 A p (Fin.cons lam I))) +
         (1 / 2 : ℝ) *
          genObserverNorm4 g4 p (u p)
            (curlLastGen4 (fun lam I => covDerivGen4 g4 A p (Fin.cons lam I))))) := by
  let S : SpacetimePt4 → Fin 4 → Fin 4 → ℝ :=
    fun q lam ρ => rankedMaxwellStress4 g4 q (u q) (A q) (A q) lam ρ
  have hS_diff : ∀ lam ρ : Fin 4, DifferentiableAt ℝ (fun q => S q lam ρ) p :=
    fun lam ρ => differentiableAt_rankedMaxwellStress4 hU hg4 hlor hp hu_diff lam ρ hA_diff hA_diff
  have hJ_diff : ∀ lam : Fin 4,
      DifferentiableAt ℝ (fun q => rankedMaxwellCurrent4 g4 q (u q) (A q) lam) p := by
    intro lam
    unfold rankedMaxwellCurrent4
    exact (DifferentiableAt.fun_sum fun ρ _ => (hu_diff ρ).fun_mul (hS_diff lam ρ)).neg
  rw [pderiv_sqrt_neg_det_mul_vec_eq_covDiv4 hU hg4 hlor hp hJ_diff]
  have hJ_eq : (fun q lam => rankedMaxwellCurrent4 g4 q (u q) (A q) lam) =
      (fun q lam => - ∑ ρ : Fin 4, u q ρ * S q lam ρ) := rfl
  rw [hJ_eq, covDiv_neg_observer_contract11_eq g4 hu_diff hS_diff,
      abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  let DA : Fin 4 → GenTensorVal4 (r + 2) :=
    fun lam I => covDerivGen4 g4 A p (Fin.cons lam I)
  have hDA_skew : ∀ lam : Fin 4, IsRightSkewGen4 (DA lam) :=
    isRightSkewGen4_covDerivGen4 g4 p hA_skew
  have hdiv_S : ∀ ρ : Fin 4,
      covDiv11Tensor4 g4 S p ρ =
        (∑ lam : Fin 4,
          (rankedMaxwellStress4 g4 p (u p) (DA lam) (A p) lam ρ +
           rankedMaxwellStress4 g4 p (u p) (A p) (DA lam) lam ρ)) +
        (∑ lam : Fin 4, stressSlotDrift4 g4 u p lam lam ρ (A p) (A p)) := by
    intro ρ
    unfold covDiv11Tensor4
    dsimp only [S]
    simp_rw [covDeriv11Tensor4_rankedMaxwellStress4_eq hU hg4 hlor hp hu_diff _ _ ρ hA_diff hA_diff]
    rw [← Finset.sum_add_distrib]
  simp_rw [hdiv_S]
  have hsplit3 :
      - (∑ lam : Fin 4, ∑ ρ : Fin 4, covDerivVec4 g4 u p lam ρ * S p lam ρ) -
        (∑ ρ : Fin 4, u p ρ *
          ((∑ lam : Fin 4,
              (rankedMaxwellStress4 g4 p (u p) (DA lam) (A p) lam ρ +
               rankedMaxwellStress4 g4 p (u p) (A p) (DA lam) lam ρ)) +
           (∑ lam : Fin 4, stressSlotDrift4 g4 u p lam lam ρ (A p) (A p)))) =
      - (∑ lam : Fin 4, ∑ ρ : Fin 4,
          covDerivVec4 g4 u p lam ρ * rankedMaxwellStress4 g4 p (u p) (A p) (A p) lam ρ) -
        (∑ ρ : Fin 4, u p ρ *
          ∑ lam : Fin 4,
            (rankedMaxwellStress4 g4 p (u p) (DA lam) (A p) lam ρ +
             rankedMaxwellStress4 g4 p (u p) (A p) (DA lam) lam ρ)) -
        (∑ lam : Fin 4, ∑ ρ : Fin 4,
          u p ρ * stressSlotDrift4 g4 u p lam lam ρ (A p) (A p)) := by
    have hcomm_drift :
        (∑ ρ : Fin 4, u p ρ * ∑ lam : Fin 4, stressSlotDrift4 g4 u p lam lam ρ (A p) (A p)) =
        ∑ lam : Fin 4, ∑ ρ : Fin 4, u p ρ * stressSlotDrift4 g4 u p lam lam ρ (A p) (A p) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    have hadd_u :
        (∑ ρ : Fin 4, u p ρ *
          ((∑ lam : Fin 4,
              (rankedMaxwellStress4 g4 p (u p) (DA lam) (A p) lam ρ +
               rankedMaxwellStress4 g4 p (u p) (A p) (DA lam) lam ρ)) +
           (∑ lam : Fin 4, stressSlotDrift4 g4 u p lam lam ρ (A p) (A p)))) =
        (∑ ρ : Fin 4, u p ρ *
          ∑ lam : Fin 4,
            (rankedMaxwellStress4 g4 p (u p) (DA lam) (A p) lam ρ +
             rankedMaxwellStress4 g4 p (u p) (A p) (DA lam) lam ρ)) +
        (∑ ρ : Fin 4, u p ρ * ∑ lam : Fin 4, stressSlotDrift4 g4 u p lam lam ρ (A p) (A p)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ρ _ => by ring
    rw [hadd_u, hcomm_drift]
    dsimp only [S]
    ring
  rw [hsplit3]
  have hb_def :
      |∑ lam : Fin 4, ∑ ρ : Fin 4,
        covDerivVec4 g4 u p lam ρ * rankedMaxwellStress4 g4 p (u p) (A p) (A p) lam ρ| ≤
      2 * unitObserverDeformationNorm4 g4 u p * genObserverNormSq4 g4 p (u p) (A p) := by
    calc |∑ lam : Fin 4, ∑ ρ : Fin 4,
            covDerivVec4 g4 u p lam ρ * rankedMaxwellStress4 g4 p (u p) (A p) (A p) lam ρ|
        ≤ 2 * mat11ObserverNorm4 g4 p (u p) (covDerivVec4 g4 u p) *
            genObserverNorm4 g4 p (u p) (A p) * genObserverNorm4 g4 p (u p) (A p) :=
          abs_rankedMaxwellStress4_contract_le hlor hp hunit (covDerivVec4 g4 u p) (A p) (A p)
      _ = 2 * unitObserverDeformationNorm4 g4 u p * (genObserverNorm4 g4 p (u p) (A p)) ^ 2 := by
          rw [mat11ObserverNorm4_covDerivVec4_eq]; ring
      _ = 2 * unitObserverDeformationNorm4 g4 u p * genObserverNormSq4 g4 p (u p) (A p) := by
          rw [genObserverNorm4_sq hlor hp hunit]
  have hb_drift :
      |∑ lam : Fin 4, ∑ ρ : Fin 4,
        u p ρ * stressSlotDrift4 g4 u p lam lam ρ (A p) (A p)| ≤
      (8 * (r : ℝ)) * unitObserverDeformationNorm4 g4 u p *
        genObserverNormSq4 g4 p (u p) (A p) := by
    calc |∑ lam : Fin 4, ∑ ρ : Fin 4,
            u p ρ * stressSlotDrift4 g4 u p lam lam ρ (A p) (A p)|
        ≤ (8 * (r : ℝ)) * unitObserverDeformationNorm4 g4 u p *
            genObserverNorm4 g4 p (u p) (A p) * genObserverNorm4 g4 p (u p) (A p) :=
          abs_stressSlotDrift4_trace_le hlor hp hunit (A p) (A p)
      _ = (8 * (r : ℝ)) * unitObserverDeformationNorm4 g4 u p *
            (genObserverNorm4 g4 p (u p) (A p)) ^ 2 := by ring
      _ = (8 * (r : ℝ)) * unitObserverDeformationNorm4 g4 u p *
            genObserverNormSq4 g4 p (u p) (A p) := by
          rw [genObserverNorm4_sq hlor hp hunit]
  have hb_prin :
      |∑ ρ : Fin 4, u p ρ *
        ∑ lam : Fin 4,
          (rankedMaxwellStress4 g4 p (u p) (DA lam) (A p) lam ρ +
           rankedMaxwellStress4 g4 p (u p) (A p) (DA lam) lam ρ)| ≤
      genObserverNorm4 g4 p (u p) (A p) *
        (genObserverNorm4 g4 p (u p) (divLastGen4 (fun a b => (g4 p)⁻¹ a b) DA) +
         (1 / 2 : ℝ) * genObserverNorm4 g4 p (u p) (curlLastGen4 DA)) := by
    have h1 := abs_rankedMaxwellStress4_principal_div_le hlor hp hunit
      (hA_skew p) (hA_skew p) hDA_skew hDA_skew
    linarith
  have htri3 : ∀ x y z : ℝ, |- x - y - z| ≤ |x| + |y| + |z| := by
    intro x y z
    have heq : - x - y - z = - (x + y + z) := by ring
    rw [heq, abs_neg]
    calc |x + y + z|
        ≤ |x + y| + |z| := abs_add_le _ _
      _ ≤ |x| + |y| + |z| := by linarith [abs_add_le x y]
  have htri_ap := htri3
    (∑ lam : Fin 4, ∑ ρ : Fin 4,
      covDerivVec4 g4 u p lam ρ * rankedMaxwellStress4 g4 p (u p) (A p) (A p) lam ρ)
    (∑ ρ : Fin 4, u p ρ *
      ∑ lam : Fin 4,
        (rankedMaxwellStress4 g4 p (u p) (DA lam) (A p) lam ρ +
         rankedMaxwellStress4 g4 p (u p) (A p) (DA lam) lam ρ))
    (∑ lam : Fin 4, ∑ ρ : Fin 4,
      u p ρ * stressSlotDrift4 g4 u p lam lam ρ (A p) (A p))
  dsimp only [DA] at htri_ap hb_prin
  linarith [htri_ap, hb_def, hb_prin, hb_drift]

/-! ### 3E. All-order 4D vacuum ranked curvature energy-flux currents `rankedCurvCurrent4` -/

/-- All-order `j`-th commuted 4D vacuum curvature energy-flux vector field
`J_u^{(j), λ}(p) = rankedMaxwellCurrent4 g4 p (u p) (∇^j Rm(p)) λ`, viewing
`iteratedCovRiemannGen4 g4 j p : GenTensorVal4 ((j + 2) + 2)` with `j + 2` spectator slots and
its right-antisymmetric `2`-form tail. -/
def rankedCurvCurrent4 (g4 : Sym2Field4) (u : SpacetimePt4 → Fin 4 → ℝ)
    (j : ℕ) (p : SpacetimePt4) (lam : Fin 4) : ℝ :=
  rankedMaxwellCurrent4 (r := j + 2) g4 p (u p) (iteratedCovRiemannGen4 g4 j p) lam

/-- **Future-Causality and Exact `(1 / 4) |∇^j Rm|_{G_u}²` Energy Identity for `rankedCurvCurrent4`**:
For every rank `j : ℕ` and any unit timelike observer `u(p)` at `p ∈ U`,
`rankedCurvCurrent4 g4 u j p` lies in the future causal cone `IsFutureCausalRel4 g4 p (u p)` and
satisfies `- g(J_u^{(j)}(p), u(p)) = (1 / 4) |∇^j Rm(p)|_{G_u}²`. -/
theorem rankedCurvCurrent4_energy_and_causal {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : SpacetimePt4 → Fin 4 → ℝ}
    (hunit : dotProduct (u p) ((g4 p).mulVec (u p)) = -1) (j : ℕ) :
    IsFutureCausalRel4 g4 p (u p) (rankedCurvCurrent4 g4 u j p) ∧
    - dotProduct (rankedCurvCurrent4 g4 u j p) ((g4 p).mulVec (u p)) =
      (1 / 4 : ℝ) * genObserverNormSq4 g4 p (u p) (iteratedCovRiemannGen4 g4 j p) :=
  rankedMaxwellCurrent4_energy_and_causal hlor hp hunit
    (isRightSkewGen4_iteratedCovRiemannGen4 g4 j p)

/-- **Two-Observer Flux Coercivity and Upper Bound for `rankedCurvCurrent4`**:
For any two future-oriented unit timelike vectors `u(p), v` with `b = - g(u(p), v) > 0`,
`((8 b)⁻¹) |∇^j Rm(p)|_{G_u}² ≤ - g(J_u^{(j)}(p), v) ≤ (b / 2) |∇^j Rm(p)|_{G_u}²`. -/
theorem rankedCurvCurrent4_two_observer_flux_bounds {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : SpacetimePt4 → Fin 4 → ℝ} {v : Fin 4 → ℝ}
    (hu : dotProduct (u p) ((g4 p).mulVec (u p)) = -1)
    (hv : dotProduct v ((g4 p).mulVec v) = -1)
    (huv_pos : 0 < - dotProduct (u p) ((g4 p).mulVec v)) (j : ℕ) :
    let b : ℝ := - dotProduct (u p) ((g4 p).mulVec v)
    ((8 * b)⁻¹) * genObserverNormSq4 g4 p (u p) (iteratedCovRiemannGen4 g4 j p) ≤
      - dotProduct (rankedCurvCurrent4 g4 u j p) ((g4 p).mulVec v) ∧
    - dotProduct (rankedCurvCurrent4 g4 u j p) ((g4 p).mulVec v) ≤
      (b / 2) * genObserverNormSq4 g4 p (u p) (iteratedCovRiemannGen4 g4 j p) :=
  rankedMaxwellCurrent4_two_observer_flux_bounds hlor hp hu hv huv_pos
    (isRightSkewGen4_iteratedCovRiemannGen4 g4 j p)

/-- **All-Order 4D Vacuum Densitized Divergence Bound for `rankedCurvCurrent4`**:
For every differentiation order `j : ℕ`, there exists a universal rank-only constant `C_j ≥ 0`
such that on any open `C^{j+3}` 4D Einstein vacuum region `(U, g4)` (`Ric(g4) = 0`), any
differentiable unit timelike observer field `u` at `p ∈ U` satisfies
`|∑_λ ∂_λ (√(-det g) J_u^{(j), λ})(p)| ≤
   √(-det g(p)) * (((8 j + 18) |∇u(p)|_{G_u}) |∇^j Rm(p)|_{G_u}² +
     C_j |∇^j Rm(p)|_{G_u} ∑_{i < j} |∇^i Rm(p)|_{G_u} |∇^{j - 1 - i} Rm(p)|_{G_u})`. -/
theorem abs_coordDiv_densitized_rankedCurvCurrent4_le (j : ℕ) :
    ∃ C_j : ℝ, 0 ≤ C_j ∧
      ∀ {g4 : Sym2Field4} {U : Set SpacetimePt4},
        IsOpen U →
        (∀ α β : Fin 4, ContDiffOn ℝ ((j + 3 : ℕ)) (fun q => g4 q α β) U) →
        SatisfiesEinsteinVacuum4 g4 U →
        ∀ {u : SpacetimePt4 → Fin 4 → ℝ} {p : SpacetimePt4}, p ∈ U →
        dotProduct (u p) ((g4 p).mulVec (u p)) = -1 →
        (∀ μ : Fin 4, DifferentiableAt ℝ (fun q => u q μ) p) →
          |∑ lam : Fin 4,
            pderivE4 lam
              (fun q => Real.sqrt (- (g4 q).det) * rankedCurvCurrent4 g4 u j q lam) p| ≤
          Real.sqrt (- (g4 p).det) *
            (((8 * (j : ℝ) + 18) * unitObserverDeformationNorm4 g4 u p) *
              genObserverNormSq4 g4 p (u p) (iteratedCovRiemannGen4 g4 j p) +
             C_j * genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 j p) *
              ∑ i ∈ Finset.range j,
                genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 i p) *
                  genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 (j - 1 - i) p)) := by
  obtain ⟨C_j, hCj_nn, hbianchi⟩ := iteratedCovRiemannGen4_curl_and_div_le j
  refine ⟨C_j, hCj_nn, ?_⟩
  intro g4 U hU hg4 hvac u p hp hunit hu_diff
  have hg4_1 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun q => g4 q α β) U :=
    fun α β => (hg4 α β).of_le (by exact_mod_cast (by omega : 1 ≤ j + 3))
  have hFj_diff : ∀ I : Fin ((j + 2) + 2) → Fin 4,
      DifferentiableAt ℝ (fun q => iteratedCovRiemannGen4 g4 j q I) p := by
    intro I
    have hg4_j : ∀ α β : Fin 4, ContDiffOn ℝ ((1 + j + 2 : ℕ)) (fun q => g4 q α β) U := by
      have heq : 1 + j + 2 = j + 3 := by omega
      simpa [heq] using hg4
    exact differentiableAt_of_contDiffOn hU (le_refl 1)
      (contDiffOn_iteratedCovRiemannGen4 hU hvac.lorentzian j 1 hg4_j I) hp
  have hdiv_max := abs_coordDiv_densitized_rankedMaxwellCurrent4_le
    (r := j + 2) hU hg4_1 hvac.lorentzian hp hunit hu_diff
    (isRightSkewGen4_iteratedCovRiemannGen4 g4 j) hFj_diff
  have hb_pt := hbianchi hU hg4 hvac hp hunit
  have hcurl_nn : 0 ≤ genObserverNorm4 g4 p (u p) (bianchiCurlField4 g4 j p) :=
    genObserverNorm4_nonneg _ _ _ _
  have hsum_le :
      genObserverNorm4 g4 p (u p) (bianchiDivField4 g4 j p) +
        (1 / 2 : ℝ) * genObserverNorm4 g4 p (u p) (bianchiCurlField4 g4 j p) ≤
      C_j * ∑ i ∈ Finset.range j,
        genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 i p) *
          genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 (j - 1 - i) p) := by
    linarith
  have hprod_le :
      genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 j p) *
        (genObserverNorm4 g4 p (u p) (bianchiDivField4 g4 j p) +
          (1 / 2 : ℝ) * genObserverNorm4 g4 p (u p) (bianchiCurlField4 g4 j p)) ≤
      C_j * genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 j p) *
        ∑ i ∈ Finset.range j,
          genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 i p) *
            genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 (j - 1 - i) p) := by
    have hF_nn := genObserverNorm4_nonneg g4 p (u p) (iteratedCovRiemannGen4 g4 j p)
    calc genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 j p) * _
        ≤ genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 j p) *
            (C_j * ∑ i ∈ Finset.range j,
              genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 i p) *
                genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 (j - 1 - i) p)) :=
          mul_le_mul_of_nonneg_left hsum_le hF_nn
      _ = _ := by ring
  have hcoef : (8 * ((j + 2 : ℕ) : ℝ) + 2) = 8 * (j : ℝ) + 18 := by push_cast; ring
  have hinner_le :
      ((8 * ((j + 2 : ℕ) : ℝ) + 2) * unitObserverDeformationNorm4 g4 u p) *
        genObserverNormSq4 g4 p (u p) (iteratedCovRiemannGen4 g4 j p) +
       genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 j p) *
        (genObserverNorm4 g4 p (u p) (bianchiDivField4 g4 j p) +
         (1 / 2 : ℝ) * genObserverNorm4 g4 p (u p) (bianchiCurlField4 g4 j p)) ≤
      ((8 * (j : ℝ) + 18) * unitObserverDeformationNorm4 g4 u p) *
        genObserverNormSq4 g4 p (u p) (iteratedCovRiemannGen4 g4 j p) +
       C_j * genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 j p) *
        ∑ i ∈ Finset.range j,
          genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 i p) *
            genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 (j - 1 - i) p) := by
    rw [hcoef]; linarith [hprod_le]
  exact le_trans hdiv_max (mul_le_mul_of_nonneg_left hinner_le (Real.sqrt_nonneg _))

/-- **Uncommuted (`j = 0`) 4D Vacuum Densitized Curvature Divergence Bound**:
On any open `C³` 4D Einstein vacuum region `(U, g4)`, `divLast(∇Rm) = 0` and `curlLast(∇Rm) = 0`
identically, so the quadratic error vanishes and
`|∑_λ ∂_λ (√(-det g) J_u^{(0), λ})(p)| ≤ 18 √(-det g(p)) |∇u(p)|_{G_u} |Rm(p)|_{G_u}²`. -/
theorem abs_coordDiv_densitized_rankedCurvCurrent4_zero_le
    {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ (3 : ℕ) (fun q => g4 q α β) U)
    (hvac : SatisfiesEinsteinVacuum4 g4 U)
    {u : SpacetimePt4 → Fin 4 → ℝ} {p : SpacetimePt4} (hp : p ∈ U)
    (hunit : dotProduct (u p) ((g4 p).mulVec (u p)) = -1)
    (hu_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun q => u q μ) p) :
    |∑ lam : Fin 4,
      pderivE4 lam
        (fun q => Real.sqrt (- (g4 q).det) * rankedCurvCurrent4 g4 u 0 q lam) p| ≤
    18 * Real.sqrt (- (g4 p).det) *
      unitObserverDeformationNorm4 g4 u p *
      genObserverNormSq4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p) := by
  obtain ⟨C₀, _, h0⟩ := abs_coordDiv_densitized_rankedCurvCurrent4_le 0
  have hbound := h0 hU (by simpa using hg4) hvac hp hunit hu_diff
  simpa [Finset.range_zero, mul_assoc, mul_left_comm, mul_comm] using hbound

end TruthMines.VacuumShrinkingEndContinuation
end
