module

public import TruthMines.ThermalPressure.Step
public import TruthMines.ThermalPressure.StepEstimates

/-!
# Balancing the two errors of a transfer step
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open Filter Topology

theorem suppress_tail {u ε : ℝ} (hu : 0 < u) (he : 0 < ε) (M : ℝ) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → (1+u)⁻¹^(p-2) * M^2 ≤ ε := by
  have h1 : (1+u)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h1).mul_const (M^2)
  rw [zero_mul] at h
  obtain ⟨n,hn⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds he))
  exact ⟨n+2, fun p hp => (hn (p-2) (by omega)).le⟩

private theorem budget {u ε : ℝ} (hu : 0 < u) (he : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ (1+u⁻¹)*e ≤ ε ∧ (1+u)^2*(1+u⁻¹)*e + e ≤ ε := by
  let a := 1+u⁻¹
  let b := (1+u)^2*a
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  let e := ε / (1+a+b)
  have he' : 0 < e := by unfold e; positivity
  have h : (1+a+b)*e = ε := by unfold e; field_simp
  refine ⟨e, he', ?_, ?_⟩
  · change a*e ≤ ε
    linarith [mul_nonneg hb.le he'.le]
  change b*e + e ≤ ε
  linarith [mul_nonneg ha.le he'.le]

/-- One step contracts the spectral band up to an arbitrarily small cost.
The small slack u in the growth of the full mass is chosen independently. -/
theorem step_estimates {β ε u : ℝ} (hβ : 0 < β) (hu : 0 < u) (he : 0 < ε)
    (n : ℕ) (b : ℝ) :
    ∃ M : ℝ, ∃ p₀ : ℕ, ∀ (L : ℕ) [NeZero L] (s : Finset (Edge L)) (X : Op L),
      s.card ≤ n → Inside s X → Tame X b →
      ∃ Y : Op L, Inside (shell s) Y ∧ Tame Y M ∧
        ∀ p : ℕ, p₀ ≤ p → ∀ r q : ℝ,
          let T := transfer 2 (cube L) hβ.le
          intervalMass T p r q (star (dress β X)) ≤
            (1+u)*q^2 * intervalMass T p r q (star (dress β Y)) + ε ∧
          thermalSq T p (dress β Y) ≤ (1+u)^3 * thermalSq T p (dress β X) + ε := by
  obtain ⟨e, he', he1, he2⟩ := budget hu he
  obtain ⟨M, _, hm⟩ := local_step hβ n b he'
  obtain ⟨p₀,ht⟩ := suppress_tail hu he' M
  refine ⟨M,max 3 p₀,?_⟩
  intro L inst s X hs hx hX
  obtain ⟨Y,Z,hy,hY,_,hZ,h,ha⟩ := hm L s X hs hx hX
  refine ⟨Y,hy,hY,?_⟩
  intro p hp r q
  let T := transfer 2 (cube L) hβ.le
  have hs' := ha p (by omega)
  constructor
  · have h0 := step_band T (by omega : 0 < p) h hs'.2
      (fun z => r*T.value z.1 ≤ T.value z.2 ∧ T.value z.2 ≤ q*T.value z.1)
      (q := q) (fun _ hz => hz.2) hu
    exact h0.trans (add_le_add_right he1 _)
  have h0 := step_total T (by omega : 2 ≤ p) h hs'.1 hZ hu
  exact h0.trans (add_le_add_right ((add_le_add_right (ht p (by omega)) _).trans he2) _)

end TruthMines.ThermalPressure
