/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.PeriodicAxialIntegral
public import TruthMines.Results.YangMills4DMassGap.WilsonChordLength
public import TruthMines.Results.YangMills4DMassGap.HaarLaplaceBound
public import TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.Duality

/-!
# Volume-uniform Haar elimination bound with the true Wilson denominator

The lower bound is for the actual Wilson weight at coupling `g⁻²`; no
positivity claim follows from an arbitrary upper envelope on the numerator.
The chart assumption supplies the Haar power bounds and is separate from
the compact simple topological group predicate in the frozen Statement.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Finset
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Results.YangMills4DMassGap.HaarLocalChart

namespace TruthMines.Results.YangMills4DMassGap.AxialSweep

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
variable (L : Fin 4 → ℕ) [∀ i, NeZero (L i)]
variable {D : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin D) ℂ) (hρ : Continuous ρ)

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem card_chordLinks : Fintype.card (ChordLinkSub (maximalAxialCombTree L)) =
    3 * Fintype.card (Site4D L)+1 := by
  let T := maximalAxialCombTree L
  have h := Fintype.card_subtype_compl (InForest T)
  have hT : Fintype.card (ForestLinkSub T) = T.card := by
    convert Fintype.card_coe T
    rfl
  rw [hT, card_maximalAxialCombTree L] at h
  rw [Fintype.card_prod,Fintype.card_fin] at h
  have hv : 0 < Fintype.card (Site4D L) := Fintype.card_pos_iff.mpr ⟨0⟩
  exact h.trans (by omega)

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] in
theorem continuous_pinnedConfig : Continuous (pinnedConfig L :
    (ChordLinkSub (maximalAxialCombTree L) → G) → Link4D L → G) := by
  apply continuous_pi
  intro e
  by_cases h : e ∈ maximalAxialCombTree L
  · simpa [pinnedConfig,h] using (continuous_const :
      Continuous (fun _ : ChordLinkSub (maximalAxialCombTree L) → G => (1:G)))
  · simpa [pinnedConfig,h] using (continuous_apply
      (⟨e,h⟩ : ChordLinkSub (maximalAxialCombTree L)) :
      Continuous (fun U : ChordLinkSub (maximalAxialCombTree L) → G => U ⟨e,h⟩))

include hρ in
theorem wilson_denominator_smallBall (hD : 0 < D) {g : ℝ} (hg : 0 < g) :
    Real.exp (-3*(Fintype.card (Site4D L):ℝ)) *
      ((groupHaar G).real (lengthBall (chordLength ρ) 1 (g/4)))^
        (3*Fintype.card (Site4D L)+1) ≤ partitionFunctionG ρ L (g⁻¹^2) := by
  let : IsProbabilityMeasure (freeHaar (G := G) L) := by unfold freeHaar; infer_instance
  let T := maximalAxialCombTree L
  let B := lengthBall (chordLength ρ) 1 (g/4)
  let Ω : Set (ChordLinkSub T → G) := Set.univ.pi fun _ => B
  have hB : MeasurableSet B := measurableSet_lengthBall _ (continuous_chordLength ρ hρ) _ _
  have hΩ : MeasurableSet Ω := MeasurableSet.univ_pi fun _ => hB
  let c := Real.exp (-3*(Fintype.card (Site4D L):ℝ))
  let F (U : ChordLinkSub T → G) := Real.exp (-wilsonActionG ρ (g⁻¹^2) (pinnedConfig L U))
  have hInt : Integrable F (freeHaar (G := G) L) :=
    ((continuous_wilsonWeightG L ρ hρ _).comp (continuous_pinnedConfig L)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpoint (U : ChordLinkSub T → G) : Ω.indicator (fun _ => c) U ≤ F U := by
    by_cases hU : U ∈ Ω
    · rw [Set.indicator_of_mem hU]
      have hlink (e : Link4D L) : chordLength ρ (pinnedConfig L U e) ≤ g/4 := by
        by_cases he : e ∈ T
        · simpa [pinnedConfig,T,he] using (show (0:ℝ) ≤ g/4 by positivity)
        · have hu : U ⟨e,he⟩ ∈ B := hU ⟨e,he⟩ (Set.mem_univ _)
          simpa [pinnedConfig,T,he,B,lengthBall] using hu
      have hp (p : Plaquette4D L) : 1 - (ρ (plaquetteHolonomyG (pinnedConfig L U) p)).val.trace.re/(D:ℝ)
          ≤ g^2/2 := by
        have h := chordLength_plaquette_le ρ (pinnedConfig L U) p hlink
        have h0 := chordLength_nonneg ρ (plaquetteHolonomyG (pinnedConfig L U) p)
        have hsq : chordLength ρ (plaquetteHolonomyG (pinnedConfig L U) p)^2 ≤ g^2 :=
          pow_le_pow_left₀ h0 (by linarith) 2
        rw [chordLength_sq ρ hD] at hsq
        linarith
      have hs : (∑ p : Plaquette4D L,
          (1 - (ρ (plaquetteHolonomyG (pinnedConfig L U) p)).val.trace.re/(D:ℝ))) ≤
          3*(Fintype.card (Site4D L):ℝ)*g^2 := by
        calc
          _ ≤ ∑ _p : Plaquette4D L,g^2/2 := sum_le_sum fun p _ => hp p
          _ = _ := by
            rw [sum_const,nsmul_eq_mul,card_univ,Wegner.card_plaquette4D]
            push_cast
            ring
      have hact : wilsonActionG ρ (g⁻¹^2) (pinnedConfig L U) ≤ 3*(Fintype.card (Site4D L):ℝ) := by
        unfold wilsonActionG
        refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
        field_simp
      apply Real.exp_le_exp.mpr
      linarith
    · rw [Set.indicator_of_notMem hU]
      exact (Real.exp_pos _).le
  rw [partitionFunctionG_eq_freeHaar L ρ hρ]
  have hm := integral_mono ((integrable_const c).indicator hΩ) hInt hpoint
  rw [integral_indicator_const _ hΩ,smul_eq_mul] at hm
  have hvol : (freeHaar (G := G) L).real Ω = ((groupHaar G).real B)^(3*Fintype.card (Site4D L)+1) := by
    unfold Measure.real freeHaar Ω
    rw [Measure.pi_pi,prod_const,card_univ,card_chordLinks L,ENNReal.toReal_pow]
  rw [hvol,mul_comm] at hm
  exact hm

include hρ in
/-- The residual factor is independent of volume except for a fixed
per-site cost. The factor `g⁻⁴ᵈ` is an upper bound, not an asserted asymptotic. -/
theorem exists_wilson_haar_ratio_bound (hD : 0 < D) (d : ℕ)
    (φ : (Fin d → ℝ) → G) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hchart : ∀ x ∈ cube d, ∀ y ∈ cube d,
      a*‖x-y‖ ≤ chordLength ρ ((φ x)⁻¹*φ y) ∧
        chordLength ρ ((φ x)⁻¹*φ y) ≤ b*‖x-y‖)
    (hopen : ∃ O : Set G, IsOpen O ∧ O.Nonempty ∧ O ⊆ φ '' cube d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : Fin 4 → ℕ) [∀ i, NeZero (L i)] (_ : ∀ i, 2 ≤ L i),
      ∀ g strength : ℝ, 0 < g → g ≤ 1 → 0 < strength → strength ≤ 1 →
      ∀ w : G → ℝ, Continuous w → (∀ U, 0 ≤ w U) →
        (∀ U, w U ≤ Real.exp (-strength*chordLength ρ U/g)) →
      (∫ U, ∏ p : Plaquette4D L,w (plaquetteHolonomyG U p) ∂configHaarG G L) /
        partitionFunctionG ρ L (g⁻¹^2) ≤
      C^(Fintype.card (Site4D L)) * (strength⁻¹)^(3*d*Fintype.card (Site4D L)) *
        g⁻¹^(4*d) := by
  obtain ⟨A,B,hA,hA1,hB,hlo,hhi⟩ := exists_ball_power_bounds (chordLength ρ)
    (continuous_chordLength ρ hρ) (chordLength_inv ρ) (chordLength_mul_le ρ)
    d φ a b ha hb hchart hopen
  obtain ⟨K,hK,hLap⟩ := exists_laplace_bound (chordLength ρ) (continuous_chordLength ρ hρ)
    (chordLength_nonneg ρ) d B hB hhi
  let A₀ := A/4^d
  have hA₀ : 0 < A₀ := by positivity
  have hA₀₁ : A₀ ≤ 1 := by
    apply (div_le_one (by positivity)).2
    exact hA1.trans (one_le_pow₀ (by norm_num))
  let C := Real.exp 3*K^3*(A₀⁻¹)^4
  have hC : 1 ≤ C := by
    apply one_le_mul_of_one_le_of_one_le
    · apply one_le_mul_of_one_le_of_one_le
      · exact Real.one_le_exp (by norm_num)
      · exact one_le_pow₀ hK
    · exact one_le_pow₀ ((one_le_inv₀ hA₀).2 hA₀₁)
  refine ⟨C,hC,?_⟩
  intro L hinst hL g strength hg hg1 hs hs1 w hw hw0 hwup
  let c := Fintype.card (Site4D L)
  have hc : 1 ≤ c := Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨0⟩)
  let E := g/strength
  have hE : 0 < E := by positivity
  have hw1 (U : G) : w U ≤ 1 :=
    (hwup U).trans (Real.exp_le_one_iff.mpr (by
      have h := chordLength_nonneg ρ U
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hg.le))
  have hwi : (∫ U,w U ∂groupHaar G) ≤ K*E^d := by
    have heq (U : G) : -strength*chordLength ρ U/g = -chordLength ρ U/E := by
      dsimp [E]; field_simp
    refine (integral_mono (hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((Real.continuous_exp.comp ((continuous_chordLength ρ hρ).neg.div_const E)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (fun U => ?_)).trans (hLap E hE)
    change w U ≤ Real.exp (-chordLength ρ U/E)
    simpa only [heq U] using hwup U
  have hnum := (integral_plaquette_product_le L hL w hw hw0 hw1).trans
    (pow_le_pow_left₀ (integral_nonneg hw0) hwi (3*c-3))
  have hb₀ : A₀*g^d ≤ (groupHaar G).real (lengthBall (chordLength ρ) 1 (g/4)) := by
    convert hlo (g/4) (by positivity) (by linarith) using 1
    unfold A₀
    rw [div_pow]
    ring
  have hden := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb₀ (3*c+1))
    (Real.exp_pos _).le).trans (wilson_denominator_smallBall L ρ hρ hD hg)
  have hden' : 0 < partitionFunctionG ρ L (g⁻¹^2) := lt_of_lt_of_le (by positivity) hden
  have hlow : 0 < Real.exp (-3*(c:ℝ))*(A₀*g^d)^(3*c+1) := by positivity
  have hfrac := div_le_div_of_nonneg_right hnum hden'.le
  refine hfrac.trans ((div_le_div_of_nonneg_left (by positivity) hlow hden).trans ?_)
  have hn : 3*c-3+4 = 3*c+1 := by omega
  have hcl : 3*c-3 ≤ 3*c := Nat.sub_le _ _
  have hcl' : 3*c+1 ≤ 4*c := by omega
  have hrec := (one_le_inv₀ hA₀).2 hA₀₁
  have hrecS := (one_le_inv₀ hs).2 hs1
  have hbase := pow_le_pow_right₀ hK hcl
  have hbaseA := pow_le_pow_right₀ hrec hcl'
  have hbaseS := pow_le_pow_right₀ hrecS (show d*(3*c-3) ≤ 3*d*c by
    calc
      _ ≤ d*(3*c) := Nat.mul_le_mul_left d hcl
      _ = _ := by ring)
  have hratio : (K*E^d)^(3*c-3)/(Real.exp (-3*(c:ℝ))*(A₀*g^d)^(3*c+1)) =
      (Real.exp 3)^c*K^(3*c-3)*(A₀⁻¹)^(3*c+1)*(strength⁻¹)^(d*(3*c-3))*g⁻¹^(4*d) := by
    dsimp [E]
    rw [mul_pow,mul_pow,div_pow,div_pow,← pow_mul,← pow_mul,← pow_mul]
    have hExp : Real.exp (-3*(c:ℝ)) = ((Real.exp 3)^c)⁻¹ := by
      rw [show -3*(c:ℝ) = -((c:ℝ)*3) by ring,Real.exp_neg,Real.exp_nat_mul]
    rw [hExp]
    have he : d*(3*c+1)=d*(3*c-3)+4*d := by rw [← hn,Nat.mul_add]; ring
    rw [he,pow_add]
    simp only [inv_pow]
    field_simp [hg.ne',hs.ne',hA₀.ne',(Real.exp_pos 3).ne']
    ring
  rw [hratio]
  unfold C
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
  gcongr

end TruthMines.Results.YangMills4DMassGap.AxialSweep
