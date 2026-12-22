module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.CompactifiedAffineX
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.KummerDuplication

/-!
# Continuity of doubling in the local coordinate topology

The tangent formulas handle the ordinary chart. When the double is the
identity, the reciprocal x-coordinate of the double is the ratio of
the two homogeneous duplication coordinates, whose first component
stays nonzero. This handles the identity and every two-torsion point.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open Set Filter WeierstrassCurve LocalReduction TateKummer
open scoped Classical Topology

variable {F : Type*} [NormedField F] (W : WeierstrassCurve F) [W.IsElliptic]
local notation "G" => W.toAffine.Point

local instance : TopologicalSpace G := nativePointAffineCompactificationTopology W

omit [W.IsElliptic] in
/-- Each homogeneous duplication coordinate is continuous in a
coordinatewise continuous representative. -/
theorem continuousAt_duplicationLift_eval {β : Type*} [TopologicalSpace β] {b : β} {R : β → Fin 2 → F}
    (h₀ : ContinuousAt (fun x ↦ R x 0) b)
    (h₁ : ContinuousAt (fun x ↦ R x 1) b) (i : Fin 2) :
    ContinuousAt (fun x ↦ duplicationLift W (R x) i) b := by
  fin_cases i
  · simp only [duplicationLift_eq]
    fun_prop
  · simp only [duplicationLift_eq]
    fun_prop

omit [W.IsElliptic] in
private theorem duplicationLift_eq_smul_of_rep {P : G} {R : Fin 2 → F}
    (hRep : ∃ a : F, a ≠ 0 ∧ R = a • P.xRep) :
    ∃ b : F, b ≠ 0 ∧ duplicationLift W R = b • ((2 : ℕ) • P).xRep := by
  obtain ⟨a, ha, rfl⟩ := hRep
  obtain ⟨b, hb, hEq⟩ := duplicationLift_eq_smul_xRep P
  exact ⟨a ^ 4 * b, mul_ne_zero (pow_ne_zero _ ha) hb,
    by rw [duplicationLift_smul, hEq, smul_smul]⟩

private theorem nativePointDouble_continuousAt_of_scaled_rep {P₀ : G} (hDouble : (2 : ℕ) • P₀ = 0)
    {R : G → Fin 2 → F} (hRep₀ : R P₀ = P₀.xRep)
    (hRep : ∀ᶠ P in 𝓝 P₀, ∃ a : F, a ≠ 0 ∧ R P = a • P.xRep)
    (hR₀ : ContinuousAt (fun P ↦ R P 0) P₀)
    (hR₁ : ContinuousAt (fun P ↦ R P 1) P₀) :
    ContinuousAt (fun P : G ↦ (2 : ℕ) • P) P₀ := by
  let V (P : G) := duplicationLift W (R P)
  have hV₀ : ContinuousAt (fun P ↦ V P 0) P₀ := continuousAt_duplicationLift_eval W hR₀ hR₁ 0
  have hV₁ : ContinuousAt (fun P ↦ V P 1) P₀ := continuousAt_duplicationLift_eval W hR₀ hR₁ 1
  obtain ⟨b, hb, hEq⟩ := duplicationLift_eq_smul_xRep P₀
  have hEq₀ : V P₀ = b • (0 : G).xRep := by
    exact (congrArg (duplicationLift W) hRep₀).trans
      (hEq.trans (congrArg (fun Q : G ↦ b • Q.xRep) hDouble))
  have hV₀val : V P₀ 0 = b := by
    rw [hEq₀]
    change b * 1 = b
    exact mul_one b
  have hV₁val : V P₀ 1 = 0 := by
    rw [hEq₀]
    change b * 0 = 0
    exact mul_zero b
  have hNZ₀ : V P₀ 0 ≠ 0 := by rwa [hV₀val]
  have hNZ : ∀ᶠ P in 𝓝 P₀, V P 0 ≠ 0 :=
    hV₀.tendsto.eventually (isOpen_compl_singleton.mem_nhds hNZ₀)
  have hRatio : Tendsto (fun P ↦ V P 1 / V P 0) (𝓝 P₀) (𝓝 0) := by
    have hT := hV₁.tendsto.div hV₀.tendsto hNZ₀
    change Tendsto (fun P : G ↦ V P 1 / V P 0) (𝓝 P₀) (𝓝 (V P₀ 1 / V P₀ 0)) at hT
    simpa only [hV₁val, zero_div] using hT
  have hData : ∀ᶠ P in 𝓝 P₀, ((2 : ℕ) • P).xRep 0 ≠ 0 ∧
      nativePointReciprocalX W ((2 : ℕ) • P) = V P 1 / V P 0 := by
    filter_upwards [hNZ, hRep] with P hNZP hRP
    obtain ⟨a, ha, hAP⟩ := duplicationLift_eq_smul_of_rep W hRP
    have hX : ((2 : ℕ) • P).xRep 0 ≠ 0 := by
      intro hz
      apply hNZP
      change duplicationLift W (R P) 0 = 0
      rw [hAP]
      simp only [Pi.smul_apply, smul_eq_mul, hz, mul_zero]
    refine ⟨hX, ?_⟩
    change ((2 : ℕ) • P).xRep 1 / ((2 : ℕ) • P).xRep 0 =
      duplicationLift W (R P) 1 / duplicationLift W (R P) 0
    rw [hAP]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [ha, hX]
  change Tendsto (fun P : G ↦ (2 : ℕ) • P) (𝓝 P₀) (𝓝 ((2 : ℕ) • P₀))
  rw [hDouble]
  exact nativePoint_tendsto_zero_of_reciprocalX W (hData.mono fun _ h ↦ h.1)
    (hRatio.congr' (hData.mono fun _ h ↦ h.2.symm))

private def tangentPair (p : F × F) : F × F :=
  let x := p.1
  let y := p.2
  let l := (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / (y - W.toAffine.negY x y)
  (W.toAffine.addX x x l, W.toAffine.addY x x y l)

omit [W.IsElliptic] in
private theorem tangentPair_spec {P : G} (hP : P ≠ 0)
    (hy : (nativeAffineCoordinates W P).2 ≠
      W.toAffine.negY (nativeAffineCoordinates W P).1 (nativeAffineCoordinates W P).2) :
    (2 : ℕ) • P ≠ 0 ∧ nativeAffineCoordinates W ((2 : ℕ) • P) =
      tangentPair W (nativeAffineCoordinates W P) := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
    have hne : y ≠ W.toAffine.negY x y := hy
    rw [two_nsmul, Affine.Point.add_self_of_Y_ne hne]
    refine ⟨Affine.Point.some_ne_zero _, ?_⟩
    simp only [nativeAffineCoordinates, tangentPair, Affine.slope_of_Y_ne rfl hne]

private theorem nativePointDouble_continuousAt_regular {P₀ : G} (hDouble : (2 : ℕ) • P₀ ≠ 0) :
    ContinuousAt (fun P : G ↦ (2 : ℕ) • P) P₀ := by
  have hP₀ : P₀ ≠ 0 := fun h ↦ hDouble (by rw [h, nsmul_zero])
  let x (P : G) := (nativeAffineCoordinates W P).1
  let y (P : G) := (nativeAffineCoordinates W P).2
  let den (P : G) := y P - W.toAffine.negY (x P) (y P)
  let slope (P : G) := (3 * (x P) ^ 2 + 2 * W.a₂ * x P + W.a₄ - W.a₁ * y P) / den P
  have hxy := nativeAffineCoordinates_continuousAt W P₀ hP₀
  have hx : ContinuousAt x P₀ := hxy.fst
  have hy : ContinuousAt y P₀ := hxy.snd
  have hDen : ContinuousAt den P₀ := by unfold den Affine.negY; fun_prop
  have hY₀ : y P₀ ≠ W.toAffine.negY (x P₀) (y P₀) := by
    cases P₀ with
    | zero => exact (hP₀ rfl).elim
    | some a b h =>
      intro he
      apply hDouble
      rw [two_nsmul]
      exact Affine.Point.add_self_of_Y_eq he
  have hDen₀ : den P₀ ≠ 0 := sub_ne_zero.mpr hY₀
  have hSlope : ContinuousAt slope P₀ := by
    unfold slope
    exact (by fun_prop : ContinuousAt
      (fun P ↦ 3 * (x P) ^ 2 + 2 * W.a₂ * x P + W.a₄ - W.a₁ * y P) P₀).div hDen hDen₀
  have hPair : ContinuousAt (fun P ↦ tangentPair W (nativeAffineCoordinates W P)) P₀ := by
    change ContinuousAt (fun P ↦
      (W.toAffine.addX (x P) (x P) (slope P), W.toAffine.addY (x P) (x P) (y P) (slope P))) P₀
    unfold Affine.addY Affine.negAddY Affine.addX Affine.negY
    fun_prop
  have hEv : ∀ᶠ P in 𝓝 P₀, (2 : ℕ) • P ≠ 0 ∧
      nativeAffineCoordinates W ((2 : ℕ) • P) = tangentPair W (nativeAffineCoordinates W P) := by
    filter_upwards [nativePoint_eventually_ne_identity W P₀ hP₀,
      hDen.tendsto.eventually (isOpen_compl_singleton.mem_nhds hDen₀)] with P hP hD
    exact tangentPair_spec W hP (sub_ne_zero.mp hD)
  have hEq₀ := (tangentPair_spec W hP₀ hY₀).2
  have hCoordT : Tendsto (fun P : G ↦ nativeAffineCoordinates W ((2 : ℕ) • P)) (𝓝 P₀)
      (𝓝 (nativeAffineCoordinates W ((2 : ℕ) • P₀))) := by
    rw [hEq₀]
    exact hPair.tendsto.congr' (hEv.mono fun _ h ↦ h.2.symm)
  exact nativePoint_tendsto_of_affineCoordinates W hDouble (hEv.mono fun _ h ↦ h.1) hCoordT

/-- Doubling is continuous on the actual local elliptic point group in
the coordinate topology, including at the identity and two-torsion. -/
theorem nativePointDouble_continuous [ProperSpace F] :
    letI : TopologicalSpace G := nativePointAffineCompactificationTopology W
    Continuous (fun P : G ↦ (2 : ℕ) • P) := by
  refine continuous_iff_continuousAt.2 fun P₀ ↦ ?_
  by_cases hD : (2 : ℕ) • P₀ = 0
  · by_cases hP : P₀ = 0
    · subst P₀
      have hRep : ∀ᶠ P in 𝓝 (0 : G), ∃ a : F, a ≠ 0 ∧ nativePointInfinityRep W P = a • P.xRep :=
        (nativePoint_eventually_xRep0_ne_zero W).mono fun P hNZ ↦
          ⟨(P.xRep 0)⁻¹, inv_ne_zero hNZ, nativePointInfinityRep_eq_smul W hNZ⟩
      exact nativePointDouble_continuousAt_of_scaled_rep W hD (nativePointInfinityRep_zero W) hRep continuousAt_const
        (nativePointReciprocalX_continuousAt_zero W)
    · exact nativePointDouble_continuousAt_of_scaled_rep W hD rfl
        (Eventually.of_forall fun P ↦ ⟨1, one_ne_zero, (one_smul F P.xRep).symm⟩)
        (nativePoint_xRep_continuousAt W P₀ hP 0) (nativePoint_xRep_continuousAt W P₀ hP 1)
  · exact nativePointDouble_continuousAt_regular W hD

end TruthMines.Core.NumberTheory.EllipticArithmetic

end

end
