module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.UnitaryDual
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopReflection
public import TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionPositivity

/-!
# Every spin has nonnegative expectation on a deleted plaquette

Use reflection through the middle of the deleted face on the actual
periodic Wilson measure. The reflected entries belong to the genuine
spin representation, with no truncation or restriction on its degree.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin

open _root_.MeasureTheory SU2WilsonBessel CompactGraph CompactHarmonic
open scoped Matrix

theorem trace_pair (m : ℕ) (a b : SUN 2) :
    (spinCharacter m (a*b⁻¹) : ℂ) =
      ∑ p : Fin (spinDualEquiv m).dimension × Fin (spinDualEquiv m).dimension,
        star (((spinDualEquiv m).representative.matrices b).1 p.1 p.2) *
          ((spinDualEquiv m).representative.matrices a).1 p.1 p.2 := by
  rw [← spinDualEquiv_character]
  change LinearMap.trace ℂ _ ((spinDualEquiv m).representative.matrices (a*b⁻¹)).1.toLin' = _
  rw [Matrix.trace_toLin'_eq, map_mul, map_inv]
  change (((spinDualEquiv m).representative.matrices a).1 *
      star ((spinDualEquiv m).representative.matrices b).1).trace = _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

variable {L : Fin 4 → ℕ} [∀ κ, NeZero (L κ)]

def test (β : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(β / 2 * x)) * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (x/2)

theorem continuous_test (β : ℝ) (m : ℕ) : Continuous (test β m) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
    ((Polynomial.Chebyshev.U ℝ (m : ℤ)).continuous.comp (continuous_id.div_const _))

theorem time {β : ℝ} (hβ : 0 ≤ β) (heven : Even (L 0)) (h4 : 4 ≤ L 0)
    {ν : Fin 4} (hν : ν ≠ 0) (m : ℕ) :
    0 ≤ wilsonExpectation 2 L β fun U =>
      test β m (rectangleHolonomy U 0 0 ν 1 1).1.trace.re := by
  classical
  obtain ⟨M, hM⟩ := heven
  rw [← two_mul] at hM
  have hν0 : 0 < ν := Fin.pos_of_ne_zero hν
  let q : CrossingPlaqSub M L := ⟨⟨(0, 0, ν), hν0⟩, rfl, Or.inl (by simp)⟩
  let e : Link4D L := (shiftSite 0 0,ν)
  let R := (spinDualEquiv m).representative
  have hpos : IsLinkPosHalf M e := by
    have hh : (shiftSite (0 : Site4D L) 0 0).val = 1 := by
      have h : shiftSite (0 : Site4D L) 0 0 = 1 := by simp [shiftSite]
      rw [h, ← Nat.cast_one, ZMod.val_cast_of_lt (by omega)]
    simp only [e, IsLinkPosHalf, hν, ↓reduceIte, hh]
    omega
  have href (U : GaugeConfig 2 L) : linkReflectConfig U e = U (0,ν) := by
    have h : linkReflectSite (shiftSite (0 : Site4D L) 0) = 0 := by
      funext i
      by_cases hi : i = 0
      · subst i
        simp [linkReflectSite, shiftSite, timeShiftSite, siteReflect]
      · simp [linkReflectSite, shiftSite, timeShiftSite, siteReflect, hi]
    simp [linkReflectConfig_apply, e, hν, linkReflectPartner, h]
  let f (U : GaugeConfig 2 L) := test β m (plaquetteHolonomy U q.1).1.trace.re
  have hf : Continuous f :=
    (continuous_test _ _).comp (Complex.continuous_re.comp
      (continuous_subtype_val.comp (continuous_plaquetteHolonomy q.1)).matrix_trace)
  have hg : Continuous (fun U => (f U : ℂ)) := Complex.continuous_ofReal.comp hf
  have h := (wilsonExpectationC_linkReflect_sum_pos hM (by omega) hβ (t := Pi.single q 1)
    (fun p => by rw [Pi.single_apply]; split_ifs <;> norm_num)
    (F := fun (p : Fin (spinDualEquiv m).dimension × Fin (spinDualEquiv m).dimension) U =>
      (R.matrices (U e)).1 p.1 p.2)
    (fun p => (continuous_subtype_val.matrix_elem p.1 p.2).comp
      (R.continuous_matrices.comp (continuous_apply e)))
    (fun p U V hUV => by rw [hUV e hpos]) hg
    (fun g U => by simp only [f, trace_plaquetteHolonomy_gaugeTransform]) fun U hU => by
      have h1 : U (0,0) = 1 := hU _ ⟨rfl, Or.inl (by simp)⟩
      have h2 : U (shiftSite 0 ν,0) = 1 := hU _ ⟨rfl, Or.inl (by simp [shiftSite,hν.symm])⟩
      have hp : plaquetteHolonomy U q.1 = U e * (U (0,ν))⁻¹ := by
        simp [plaquetteHolonomy, q, e, h1, h2]
      simp only [f,test,Complex.ofReal_mul,href,R,← trace_pair, Nat.cast_ofNat]
      simp [Pi.single_apply, ← hp, spinCharacter, halfTrace]).2
  have hr : (wilsonExpectationC 2 L β (fun U => (f U : ℂ))).re =
      wilsonExpectation 2 L β fun U => (f U : ℂ).re := by
    rw [← integral_wilsonMeasure_complex, ← integral_wilsonMeasure]
    exact (Complex.reCLM.integral_comp_comm
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
  rw [hr] at h
  simpa only [Complex.ofReal_re,rectangleHolonomy_one_one _ _ hν0,f,q] using h

theorem rectangle {β : ℝ} (hβ : 0 ≤ β) {μ ν : Fin 4} (hμν : μ ≠ ν)
    (heven : Even (L μ)) (h4 : 4 ≤ L μ) (x : Site4D L) (m : ℕ) :
    0 ≤ wilsonExpectation 2 L β fun U =>
      test β m (rectangleHolonomy U x μ ν 1 1).1.trace.re := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap μ 0
  have hσ : spacetimePermDim σ L 0 = L μ := by simp [σ, spacetimePermDim]
  have h := time (L := spacetimePermDim σ L) hβ (by rwa [hσ]) (by rwa [hσ])
    (ν := σ ν) (fun h => hμν (σ.injective (by rw [h]; exact Equiv.swap_apply_left μ 0))) m
  rw [wilsonExpectation_rectangle_base β (continuous_test β m) _
    (spacetimePermSiteEquiv σ L x) 0 (σ ν) 1 1] at h
  rw [← wilsonExpectation_pullSpacetimePerm 2 σ L β]
  simpa only [rectangleHolonomy_pullSpacetimePerm, σ, Equiv.swap_apply_left] using h

theorem plaquette {β : ℝ} (hβ : 0 ≤ β) (p : Plaquette4D L)
    (heven : Even (L p.1.2.1)) (h4 : 4 ≤ L p.1.2.1) (m : ℕ) :
    0 ≤ wilsonExpectation 2 L β fun U =>
      test β m (plaquetteHolonomy U p).1.trace.re := by
  have hμν : p.1.2.1 < p.1.2.2 := p.2
  have h := rectangle hβ hμν.ne heven h4 p.1.1 m
  simp_rw [rectangleHolonomy_one_one _ _ hμν] at h
  exact h

end TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin
