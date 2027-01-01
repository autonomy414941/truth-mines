module

public import TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge.HalfLines
public import TruthMines.Core.MeasureTheory.GaugeTheory.Ginibre.FundamentalAdjoint
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopReflection

/-!
# The spin-one winding trace in the periodic Wilson law

The actual winding holonomy splits into a positive-half line and the inverse of its
site reflection. Matrix entries of each genuine unitary spin representation are
therefore closed-half continuous observables. Site reflection positivity gives
nonnegative character expectation, without a projected-trace or spectral premise.
The adjoint character identity yields the required second moment of the
fundamental spatial Polyakov loop.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.YangMills4DMassGap.PolyakovCeiling

open _root_.MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
open scoped BigOperators Matrix

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

private theorem trace_unitary_mul_inv {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix.unitaryGroup I ℂ) :
    (A * B⁻¹).1.trace = ∑ p : I × I, star (B.1 p.1 p.2) * A.1 p.1 p.2 := by
  change (A.1 * star B.1).trace = _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Site-RP of the true winding character of any continuous unitary representation. -/
theorem winding_unitary_character_nonneg {H : ℕ} (he : L 0 = 2*H)
    {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : SUN 2 →* Matrix.unitaryGroup I ℂ)
    (hρ : Continuous (fun g => (ρ g).1))
    (β : ℝ) (x : Site4D L) (hx : x 0 = 0) :
    0 ≤ (wilsonExpectationC 2 L β (fun U =>
      (asRepresentation ρ).character (straightHolonomy U 0 (L 0) x))).re := by
  let F (a : I × I) (U : GaugeConfig 2 L) : ℂ :=
    (ρ (straightHolonomy U 0 H x)).1 a.1 a.2
  have hc (a : I × I) : Continuous (F a) := by
    exact (continuous_apply a.2).comp ((continuous_apply a.1).comp
      (hρ.comp (continuous_straightHolonomy 0 H x)))
  have hs (a : I × I) (U V : GaugeConfig 2 L)
      (h : ∀ e, IsClosedPosHalfLink H e → U e = V e) : F a U = F a V := by
    simp only [F, StaticCharge.halfLine_local he x hx U V h]
  have heq : (fun U : GaugeConfig 2 L =>
      (asRepresentation ρ).character (straightHolonomy U 0 (L 0) x)) =
      fun U => ∑ a : I × I, star (F a (siteReflectConfig U)) * F a U := by
    funext U
    change LinearMap.trace ℂ (I → ℂ)
      ((ρ (straightHolonomy U 0 (L 0) x)).1.toLin') = _
    rw [Matrix.trace_toLin'_eq, ← StaticCharge.halfLine_winds he x hx U, map_mul,
      map_inv, trace_unitary_mul_inv]
  rw [heq, wilsonExpectationC_finsetSum Finset.univ β
    (fun a U => star (F a (siteReflectConfig U)) * F a U)
    (fun a _ => (continuous_star.comp ((hc a).comp continuous_siteReflectConfig)).mul (hc a))]
  simp only [Complex.sum_re]
  exact Finset.sum_nonneg fun a _ => (wilsonExpectationC_siteReflect_pos he β (hc a) (hs a)).2

/-- In an even direction, the actual spin-one character has nonnegative Wilson
expectation. The base point lies on the reflection plane after permutation. -/
theorem winding_spinOne_nonneg (β : ℝ) (d : Fin 4) {H : ℕ}
    (he : L d = 2*H) (x : Site4D L) (hx : x d = 0) :
    0 ≤ wilsonExpectation 2 L β (fun U => spinCharacter 2
      (straightHolonomy U d (L d) x)) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap d 0
  have hσ : σ d = 0 := Equiv.swap_apply_left d 0
  have hlen : spacetimePermDim σ L 0 = L d := by simp [σ, spacetimePermDim]
  have hbase : spacetimePermSiteEquiv σ L x 0 = 0 := by
    change x (σ.symm 0) = 0
    rw [show σ.symm 0 = d by simp [σ, Equiv.swap_apply_right]]
    exact hx
  have h := winding_unitary_character_nonneg
    (L := spacetimePermDim σ L) (hlen.trans he)
    (spinDualEquiv 2).representative.matrices
    (continuous_subtype_val.comp (spinDualEquiv 2).representative.continuous_matrices) β
    (spacetimePermSiteEquiv σ L x) hbase
  simp only [spinDualEquiv_character, wilsonExpectationC_ofReal_eq, Complex.ofReal_re] at h
  rw [← wilsonExpectation_pullSpacetimePerm 2 σ L β]
  simpa only [straightHolonomy_pullSpacetimePerm, hσ, hlen] using h

/-- True finite-volume lower bound for the square of the normalized fundamental
Polyakov loop, used before the cylinder limit. -/
theorem windingTrace_secondMoment_ge (β : ℝ) (d : Fin 4) {H : ℕ}
    (he : L d = 2*H) (x : Site4D L) (hx : x d = 0) :
    (1/4 : ℝ) ≤ wilsonExpectation 2 L β (fun U => (windingTrace d x U)^2) := by
  have h := winding_spinOne_nonneg β d he x hx
  simp only [spinCharacter_two] at h
  change 0 ≤ wilsonExpectation 2 L β (fun U => 4 * (windingTrace d x U)^2 - 1) at h
  rw [← integral_wilsonMeasure] at h ⊢
  have hc : Integrable (fun U : GaugeConfig 2 L => (4:ℝ)*(windingTrace d x U)^2)
      (wilsonMeasure 2 L β) :=
    (continuous_const.mul ((continuous_windingTrace d x).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hc (integrable_const 1), integral_const_mul] at h
  simp at h
  linarith

end TruthMines.Results.YangMills4DMassGap.PolyakovCeiling
