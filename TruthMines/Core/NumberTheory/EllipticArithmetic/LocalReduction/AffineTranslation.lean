module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.AffinePointCoordinates
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.InfinityChart
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Native translations of the Weierstrass identity residue disk

Cancel the secant poles in the infinity parameter using a unit denominator. The
complementary partial derivative governs each unit-Jacobian affine residue
coordinate, so the native translation preserves distances and reaches the
entire coordinate disk. No residue-characteristic restrictions are needed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

section Algebra

open WeierstrassCurve

variable {K : Type*} [Field K]

private def secantDen (x t u : K) : K := 1 - x * t ^ 2 * u

private def secantNormRho (W : WeierstrassCurve K) (t u : K) : K :=
  (W.a₁ + W.a₂ * t) * u + t ^ 2 * (W.a₃ + W.a₄ * t) * u ^ 2 +
    W.a₆ * t ^ 5 * u ^ 3

private def secantNormRho₁ (W : WeierstrassCurve K) (t u : K) : K :=
  W.a₁ * secantNormRho W t u + W.a₂ * u +
    t * (W.a₃ + W.a₄ * t) * u ^ 2 + W.a₆ * t ^ 4 * u ^ 3

private def secantB (x y t u : K) : K := u * (x + y * t) / secantDen x t u

private def secantC (W : WeierstrassCurve K) (x y t u : K) : K :=
  (x * secantNormRho W t u + y * u + x ^ 2 * t * u) / secantDen x t u

private def secantC₁ (W : WeierstrassCurve K) (x y t u : K) : K :=
  (x * secantNormRho₁ W t u + y * secantNormRho W t u + x ^ 2 * u +
    (x * W.a₁ + y) * x * t * u) / secantDen x t u

private def translatedXStep (W : WeierstrassCurve K) (x y t u : K) : K :=
  2 * secantC W x y t u - W.a₁ * secantB x y t u + (W.a₃ + W.a₄ * t) * u +
    t * (secantB x y t u) ^ 2 + W.a₆ * t ^ 3 * u ^ 2

private def translatedYStep (W : WeierstrassCurve K) (x y t u : K) : K :=
  2 * secantC₁ W x y t u - W.a₁ * secantC W x y t u + W.a₃ * secantNormRho W t u +
    W.a₄ * u + (secantB x y t u) ^ 2 + W.a₆ * t ^ 2 * u ^ 2 +
    t * secantB x y t u * translatedXStep W x y t u - W.a₁ * translatedXStep W x y t u

private theorem translatedSteps_at_zero (W : WeierstrassCurve K) (x y : K) :
    translatedXStep W x y 0 1 = 2 * y + W.a₁ * x + W.a₃ ∧
    translatedYStep W x y 0 1 = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
  constructor <;>
    simp [translatedXStep, translatedYStep, secantB, secantC, secantC₁, secantDen,
      secantNormRho, secantNormRho₁] <;> ring

/-- Cancels all negative powers of the infinity parameter in the native secant-addition
coordinates. The remaining denominator has constant term one. -/
private theorem affine_add_coordinates_of_infinity_unit (W : WeierstrassCurve K)
    (x y t u : K) (ht : t ≠ 0) (hu : u ≠ 0) (ha : secantDen x t u ≠ 0)
    (hU : u - 1 = t * secantNormRho W t u) :
    let z := t / (t ^ 3 * u)
    let l := (-1 / (t ^ 3 * u) - y) / (z - x)
    W.toAffine.addX x z l = x + t * translatedXStep W x y t u ∧
    W.toAffine.addY x z y l = y + t * translatedYStep W x y t u := by
  let a := secantDen x t u
  let B := secantB x y t u
  let C := secantC W x y t u
  let C₁ := secantC₁ W x y t u
  let ρ := secantNormRho W t u
  let ρ₁ := secantNormRho₁ W t u
  let D := translatedXStep W x y t u
  let E := translatedYStep W x y t u
  let R := 1 + t ^ 2 * B
  let d := 2 * y + W.a₁ * x + W.a₃
  have hρ : ρ - W.a₁ = t * ρ₁ := by
    dsimp only [ρ₁, secantNormRho₁]
    change ρ - W.a₁ = t *
      (W.a₁ * ρ + W.a₂ * u + t * (W.a₃ + W.a₄ * t) * u ^ 2 + W.a₆ * t ^ 4 * u ^ 3)
    unfold ρ
    have hU' : u - 1 = t * ρ := hU
    dsimp only [ρ, secantNormRho] at hU' ⊢
    linear_combination W.a₁ * hU'
  have hB : B - x = t * C := by
    change (u * (x + y * t) / a) - x =
      t * ((x * ρ + y * u + x ^ 2 * t * u) / a)
    have ha' : a ≠ 0 := ha
    field_simp [ha']
    dsimp only [a, secantDen]
    have hU' : u - 1 = t * ρ := hU
    linear_combination x * hU'
  have hC : C - (x * W.a₁ + y) = t * C₁ := by
    change ((x * ρ + y * u + x ^ 2 * t * u) / a) - (x * W.a₁ + y) =
      t * ((x * ρ₁ + y * ρ + x ^ 2 * u + (x * W.a₁ + y) * x * t * u) / a)
    have ha' : a ≠ 0 := ha
    field_simp [ha']
    dsimp only [a, secantDen]
    have hU' : u - 1 = t * ρ := hU
    linear_combination x * hρ + y * hU'
  have hinv : u⁻¹ = 1 - (W.a₁ * t + W.a₂ * t ^ 2) -
      (W.a₃ + W.a₄ * t) * t ^ 3 * u - W.a₆ * t ^ 6 * u ^ 2 := by
    field_simp [hu]
    unfold secantNormRho at hU
    linear_combination -hU
  have hz : t / (t ^ 3 * u) = u⁻¹ / t ^ 2 := by
    field_simp [ht, hu]
  have hden : t / (t ^ 3 * u) - x = a / (t ^ 2 * u) := by
    dsimp only [a, secantDen]
    field_simp [ht, hu]
  have ha' : a ≠ 0 := ha
  have hl : (-1 / (t ^ 3 * u) - y) / (t / (t ^ 3 * u) - x) = -R / t := by
    rw [hden]
    change (-1 / (t ^ 3 * u) - y) / (a / (t ^ 2 * u)) =
      -(1 + t ^ 2 * (u * (x + y * t) / a)) / t
    field_simp [ht, hu, ha']
    dsimp only [a, secantDen]
    ring
  have hD : D - d = t *
      (2 * C₁ - W.a₁ * C + W.a₃ * ρ + W.a₄ * u + B ^ 2 + W.a₆ * t ^ 2 * u ^ 2) := by
    change (2 * C - W.a₁ * B + (W.a₃ + W.a₄ * t) * u + t * B ^ 2 +
        W.a₆ * t ^ 3 * u ^ 2) - d = _
    dsimp only [d]
    have hU' : u - 1 = t * ρ := hU
    linear_combination 2 * hC - W.a₁ * hB + W.a₃ * hU'
  have hX : W.toAffine.addX x (t / (t ^ 3 * u)) (-R / t) = x + t * D := by
    unfold Affine.addX
    rw [hz, hinv]
    change (-R / t) ^ 2 + W.a₁ * (-R / t) - W.a₂ - x -
      (1 - (W.a₁ * t + W.a₂ * t ^ 2) - (W.a₃ + W.a₄ * t) * t ^ 3 * u -
        W.a₆ * t ^ 6 * u ^ 2) / t ^ 2 = x + t *
      (2 * C - W.a₁ * B + (W.a₃ + W.a₄ * t) * u + t * B ^ 2 + W.a₆ * t ^ 3 * u ^ 2)
    dsimp only [R]
    field_simp [ht]
    linear_combination 2 * t ^ 2 * hB
  dsimp only
  rw [hl]
  refine ⟨hX, ?_⟩
  unfold Affine.addY Affine.negAddY Affine.negY
  rw [hX]
  change -((-R / t) * (x + t * D - x) + y) - W.a₁ * (x + t * D) - W.a₃ = y + t * E
  have hmul : (-R / t) * (x + t * D - x) = -R * D := by
    field_simp [ht]
    ring
  rw [hmul]
  change -(-R * D + y) - W.a₁ * (x + t * D) - W.a₃ = y + t *
    (2 * C₁ - W.a₁ * C + W.a₃ * ρ + W.a₄ * u + B ^ 2 + W.a₆ * t ^ 2 * u ^ 2 +
      t * B * D - W.a₁ * D)
  dsimp only [R]
  linear_combination hD

/-- The coefficient of `z^3` in the ordinary infinity coordinate
`w = -1/y`, equal to `y²/x³` away from the two coordinate axes. -/
def nativeSecantInfinityUnit (W : WeierstrassCurve K) : W.toAffine.Point → K
  | .zero => 1
  | .some x y _ => y ^ 2 / x ^ 3

/-- Evaluate native translation once the infinity-coordinate algebraic
normalization has been established; the calculation is field-generic. -/
private theorem native_add_affine_of_infinity_unit (W : WeierstrassCurve K)
    [W.IsElliptic] [DecidableEq K] {x y z v t u : K}
    (hP : W.toAffine.Nonsingular x y) (hV : W.toAffine.Nonsingular z v)
    (ht' : t ≠ 0) (hu : u ≠ 0) (ha : secantDen x t u ≠ 0)
    (hU : u - 1 = t * secantNormRho W t u)
    (hz : z = t / (t ^ 3 * u)) (hveq : v = -(1 : K) / (t ^ 3 * u)) :
    ∃ hR : W.toAffine.Nonsingular
        (x + t * translatedXStep W x y t u) (y + t * translatedYStep W x y t u),
      Affine.Point.some x y hP + Affine.Point.some z v hV =
        Affine.Point.some (x + t * translatedXStep W x y t u)
          (y + t * translatedYStep W x y t u) hR := by
  have hne : x ≠ z := by
    intro he
    rw [hz] at he
    apply ha
    unfold secantDen
    rw [he]
    field_simp [ht', hu]; ring
  let m := W.toAffine.slope x z y v
  have hm : m = (-(1 : K) / (t ^ 3 * u) - y) / (t / (t ^ 3 * u) - x) := by
    change W.toAffine.slope x z y v = _
    rw [Affine.slope, ite_eq_right hne, ← hz, ← hveq]
    rw [show v - y = -(y - v) by abel, show z - x = -(x - z) by abel, neg_div_neg_eq]
  obtain ⟨hX, hY⟩ := affine_add_coordinates_of_infinity_unit W x y t u ht' hu ha hU
  rw [← hm, ← hz] at hX hY
  have hne' : ¬(x = z ∧ y = W.toAffine.negY z v) := fun h => hne h.1
  have hNS := Affine.nonsingular_add hP hV hne'
  change ∃ hR : W.toAffine.Nonsingular
      (x + t * translatedXStep W x y t u) (y + t * translatedYStep W x y t u),
    Affine.Point.some x y hP + Affine.Point.some z v hV =
      Affine.Point.some (x + t * translatedXStep W x y t u) (y + t * translatedYStep W x y t u) hR
  let hR := show W.toAffine.Nonsingular
      (x + t * translatedXStep W x y t u) (y + t * translatedYStep W x y t u) by
    rw [← hX, ← hY]
    exact hNS
  refine ⟨hR, ?_⟩
  rw [Affine.Point.add_some hne']
  simp only [Affine.Point.some.injEq]
  exact ⟨hX, hY⟩

end Algebra

section NormedInfinity

open Filter Set WeierstrassCurve
open scoped Topology

variable {K : Type*} [NontriviallyNormedField K]

/-- The normalized secant formula extends translation through the ordinary
point at infinity, with no valuation hypothesis. The two input limits
refer to the actual native point coordinates. -/
theorem nativeAffineTranslate_tendsto_of_infinity_unit (W : WeierstrassCurve K)
    [W.IsElliptic] [DecidableEq K] {x y : K} (hP : W.toAffine.Nonsingular x y)
    {α : Type*} {l : Filter α} {Q : α → W.toAffine.Point}
    (hX : ∀ᶠ a in l, (Q a).xRep 0 ≠ 0)
    (hZ : Tendsto (fun a ↦ nativeZ W (Q a)) l (𝓝 0))
    (hU : Tendsto (fun a ↦ nativeSecantInfinityUnit W (Q a)) l (𝓝 1)) :
    Tendsto (fun a ↦ nativeAffineCoordinates W (Affine.Point.some x y hP + Q a)) l
      (𝓝 (x, y)) ∧ (∀ᶠ a in l, Affine.Point.some x y hP + Q a ≠ 0) := by
  let G := W.toAffine.Point
  let t (a : α) := nativeZ W (Q a)
  let u (a : α) := nativeSecantInfinityUnit W (Q a)
  let F (p : K × K) : K × K :=
    (x + p.1 * translatedXStep W x y p.1 p.2, y + p.1 * translatedYStep W x y p.1 p.2)
  have huN : ∀ᶠ a in l, u a ≠ 0 :=
    hU.eventually (isOpen_compl_singleton.mem_nhds (by simp))
  have hD : Tendsto (fun a ↦ secantDen x (t a) (u a)) l (𝓝 1) := by
    simpa [secantDen, t, u] using tendsto_const_nhds.sub (((hZ.pow 2).const_mul x).mul hU)
  have hdN : ∀ᶠ a in l, secantDen x (t a) (u a) ≠ 0 :=
    hD.eventually (isOpen_compl_singleton.mem_nhds (by simp))
  have hF : ContinuousAt F ((0 : K), 1) := by
    unfold F translatedYStep translatedXStep secantC₁ secantC secantB secantNormRho₁ secantNormRho
      secantDen
    fun_prop (disch := simp)
  have hLim : Tendsto (fun a ↦ F (t a, u a)) l (𝓝 (x, y)) := by
    have hf0 : F (0, 1) = (x, y) := by simp [F]
    rw [← hf0]
    exact hF.tendsto.comp (hZ.prodMk_nhds hU)
  have hExact : ∀ᶠ a in l, ∃ hR : W.toAffine.Nonsingular (F (t a, u a)).1 (F (t a, u a)).2,
      Affine.Point.some x y hP + Q a =
        Affine.Point.some (F (t a, u a)).1 (F (t a, u a)).2 hR := by
    filter_upwards [hX, huN, hdN] with a hxa hua hda
    cases hQ : Q a with
    | zero =>
      have ht0 : t a = 0 := by simp [t, hQ, nativeZ]
      simp only [F, ht0, zero_mul, add_zero]
      exact ⟨hP, by change Affine.Point.some x y hP + (0 : G) = _; exact add_zero _⟩
    | some z v hV =>
      have hzn : z ≠ 0 := by
        rw [hQ] at hxa
        exact hxa
      have huval : u a = v ^ 2 / z ^ 3 := by simp [u, hQ, nativeSecantInfinityUnit]
      have hvn : v ≠ 0 := by
        intro hv
        apply hua
        simp [huval, hv]
      have htval : t a = -(z / v) := by simp [t, hQ, nativeZ]
      have htn : t a ≠ 0 := by simp [htval, hzn, hvn]
      have hz : z = t a / ((t a)^3 * u a) := by
        rw [htval, huval]
        field_simp [hzn, hvn]
      have hv : v = -(1 : K) / ((t a)^3 * u a) := by
        rw [htval, huval]
        field_simp [hzn, hvn]
      have hw : (t a)^3 * u a ≠ 0 := mul_ne_zero (pow_ne_zero 3 htn) hua
      have hfw : fw W (t a) ((t a)^3 * u a) = (t a)^3 * u a := by
        apply (nativeEquation_chart_iff W hw).mp
        rw [← hz, show -(((t a)^3 * u a)⁻¹) = v by simpa [one_div, neg_div] using hv.symm]
        exact hV.1
      have hrel : (t a)^3 * (u a - 1 - t a * secantNormRho W (t a) (u a)) = 0 := by
        unfold fw fwLin fwQuad at hfw
        unfold secantNormRho
        linear_combination -hfw
      have hnorm := sub_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 3 htn))
      simpa only [F, hQ] using native_add_affine_of_infinity_unit W hP hV htn hua hda hnorm hz hv
  refine ⟨hLim.congr' ?_, ?_⟩
  · filter_upwards [hExact] with a ⟨hR, ha⟩
    rw [ha]
    rfl
  · filter_upwards [hExact] with a ⟨hR, ha⟩
    rw [ha]
    intro hz
    cases hz

end NormedInfinity

section Metric

open WeierstrassCurve Set Metric
open scoped Topology

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

private def SmallDisc : Set K := {t | ‖t‖ < 1}

private structure IntegralLip (f : K → K) : Prop where
  norm_le : ∀ t ∈ SmallDisc, ‖f t‖ ≤ 1
  norm_diff : ∀ t ∈ SmallDisc, ∀ s ∈ SmallDisc, ‖f t - f s‖ ≤ ‖t - s‖

omit [IsUltrametricDist K] in
private theorem IntegralLip.const {c : K} (hc : ‖c‖ ≤ 1) :
    IntegralLip (fun _ : K => c) :=
  ⟨fun _ _ => hc, fun _ _ _ _ => by simp⟩

omit [IsUltrametricDist K] in
private theorem IntegralLip.id : IntegralLip (fun t : K => t) :=
  ⟨fun _ ht => ht.le, fun _ _ _ _ => le_rfl⟩

private theorem IntegralLip.add {f g : K → K} (hf : IntegralLip f) (hg : IntegralLip g) :
    IntegralLip (fun t => f t + g t) where
  norm_le t ht := add_norm_bound (hf.norm_le t ht) (hg.norm_le t ht)
  norm_diff t ht s hs := by
    rw [show f t + g t - (f s + g s) = (f t - f s) + (g t - g s) by abel]
    exact add_norm_bound (hf.norm_diff t ht s hs) (hg.norm_diff t ht s hs)

omit [IsUltrametricDist K] in
private theorem IntegralLip.neg {f : K → K} (hf : IntegralLip f) :
    IntegralLip (fun t => -f t) where
  norm_le t ht := by simpa using hf.norm_le t ht
  norm_diff t ht s hs := by
    rw [show -f t - (-f s) = -(f t - f s) by abel, norm_neg]
    exact hf.norm_diff t ht s hs

private theorem IntegralLip.sub {f g : K → K} (hf : IntegralLip f) (hg : IntegralLip g) :
    IntegralLip (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private theorem IntegralLip.mul {f g : K → K} (hf : IntegralLip f) (hg : IntegralLip g) :
    IntegralLip (fun t => f t * g t) where
  norm_le t ht := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf.norm_le t ht)).trans (hg.norm_le t ht)
  norm_diff t ht s hs := by
    rw [show f t * g t - f s * g s =
      f t * (g t - g s) + (f t - f s) * g s by ring]
    apply add_norm_bound
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf.norm_le t ht)).trans (hg.norm_diff t ht s hs)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hg.norm_le s hs)).trans (hf.norm_diff t ht s hs)

private theorem IntegralLip.pow {f : K → K} (hf : IntegralLip f) (n : ℕ) :
    IntegralLip (fun t => f t ^ n) := by
  induction n with
  | zero => simpa using (IntegralLip.const (K := K) (c := 1) (by simp))
  | succ n ih => simpa only [pow_succ] using ih.mul hf

omit [IsUltrametricDist K] in
private theorem IntegralLip.inv_unit {f : K → K} (hf : IntegralLip f)
    (hunit : ∀ t ∈ SmallDisc, ‖f t‖ = 1) : IntegralLip (fun t => (f t)⁻¹) where
  norm_le t ht := by rw [norm_inv, hunit t ht, inv_one]
  norm_diff t ht s hs := by
    have hn (v) (hv : v ∈ SmallDisc) : f v ≠ 0 := by
      intro he
      have h := hunit v hv
      rw [he, norm_zero] at h
      exact zero_ne_one h
    have he : (f t)⁻¹ - (f s)⁻¹ = (f s - f t) / (f t * f s) := by
      field_simp [hn t ht, hn s hs]
    rw [he, norm_div, norm_mul, hunit t ht, hunit s hs, mul_one, div_one, norm_sub_rev]
    exact hf.norm_diff t ht s hs

private theorem isometry_of_integralLip_unit_at_zero {f : K → K} (hf : IntegralLip f)
    (hf0 : ‖f 0‖ = 1) (a : K) :
    ∀ t ∈ SmallDisc, ∀ s ∈ SmallDisc,
      ‖(a + t * f t) - (a + s * f s)‖ = ‖t - s‖ := by
  intro t ht s hs
  by_cases he : t = s
  · simp [he]
  have h0 : (0 : K) ∈ SmallDisc := by simp [SmallDisc]
  have hft : ‖f t‖ = 1 := by
    have hn : ‖f t - f 0‖ < ‖f 0‖ := by
      rw [hf0]
      exact (hf.norm_diff t ht 0 h0).trans_lt (by simpa only [sub_zero] using (show ‖t‖ < 1 from ht))
    have hnorm := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hn.ne
    rwa [sub_add_cancel, max_eq_right hn.le, hf0] at hnorm
  let v := (t - s) * f t
  let r := s * (f t - f s)
  have hv : ‖v‖ = ‖t - s‖ := by dsimp only [v]; rw [norm_mul, hft, mul_one]
  have hr : ‖r‖ < ‖v‖ := by
    dsimp only [r]
    rw [norm_mul, hv]
    refine (mul_le_mul_of_nonneg_left (hf.norm_diff t ht s hs) (norm_nonneg s)).trans_lt ?_
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr he)) hs
  have hh : ‖v + r‖ = ‖v‖ := by
    simpa only [max_eq_left hr.le] using
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hr.ne.symm
  rw [show (a + t * f t) - (a + s * f s) = v + r by dsimp only [v, r]; ring]
  exact hh.trans hv

private def normFixed (W : WeierstrassCurve K) (t u : K) : K :=
  1 + fwLin W t * u + fwQuad W t * t ^ 3 * u ^ 2 + W.a₆ * t ^ 6 * u ^ 3

private theorem normFixedInParam (W : WeierstrassCurve K) (hW : NormIntegral W)
    {u : K} (hu : ‖u‖ ≤ 1) : IntegralLip (fun t => normFixed W t u) := by
  have a₁ := IntegralLip.const (K := K) hW.norm_a₁
  have a₂ := IntegralLip.const (K := K) hW.norm_a₂
  have a₃ := IntegralLip.const (K := K) hW.norm_a₃
  have a₄ := IntegralLip.const (K := K) hW.norm_a₄
  have a₆ := IntegralLip.const (K := K) hW.norm_a₆
  have c := IntegralLip.const (K := K) hu
  have one := IntegralLip.const (K := K) (c := 1) (by simp)
  have t := IntegralLip.id (K := K)
  exact ((one.add (((a₁.mul t).add (a₂.mul (t.pow 2))).mul c)).add
    (((a₃.add (a₄.mul t)).mul (t.pow 3)).mul (c.pow 2))).add
      ((a₆.mul (t.pow 6)).mul (c.pow 3))

private theorem normFixedCoefficients (W : WeierstrassCurve K) (hW : NormIntegral W)
    {t : K} (ht : ‖t‖ ≤ 1) :
    ‖fwLin W t‖ ≤ ‖t‖ ∧ ‖fwQuad W t * t ^ 3‖ ≤ ‖t‖ ∧
      ‖W.a₆ * t ^ 6‖ ≤ ‖t‖ := by
  have hn := norm_nonneg t
  have hpow {n : ℕ} (hn' : n ≠ 0) : ‖t ^ n‖ ≤ ‖t‖ := by
    cases n with
    | zero => exact (hn' rfl).elim
    | succ n =>
      rw [norm_pow, pow_succ]
      exact mul_le_of_le_one_left hn (pow_le_one₀ hn ht)
  refine ⟨?_, ?_, ?_⟩
  · unfold fwLin
    apply add_norm_bound
    · rw [norm_mul]
      exact mul_le_of_le_one_left hn hW.norm_a₁
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hW.norm_a₂).trans (hpow (by decide))
  · have hq : ‖fwQuad W t‖ ≤ 1 := by
      unfold fwQuad
      exact add_norm_bound hW.norm_a₃ (by
        rw [norm_mul]
        exact (mul_le_of_le_one_left hn hW.norm_a₄).trans ht)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hq).trans (hpow (by decide))
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hW.norm_a₆).trans (hpow (by decide))

private theorem normFixedContract (W : WeierstrassCurve K) (hW : NormIntegral W)
    {t u v : K} (ht : ‖t‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖normFixed W t u - normFixed W t v‖ ≤ ‖t‖ * ‖u - v‖ := by
  obtain ⟨h₁, h₂, h₃⟩ := normFixedCoefficients W hW ht
  rw [show normFixed W t u - normFixed W t v =
      fwLin W t * (u - v) + fwQuad W t * t ^ 3 * (u ^ 2 - v ^ 2) +
        W.a₆ * t ^ 6 * (u ^ 3 - v ^ 3) by unfold normFixed; ring]
  have hs : ‖u ^ 2 - v ^ 2‖ ≤ ‖u - v‖ := by
    simpa only [one_mul] using norm_sq_gap hu hv
  have hc : ‖u ^ 3 - v ^ 3‖ ≤ ‖u - v‖ := by
    simpa only [one_pow, one_mul] using norm_cube_gap hu hv
  apply add_norm_bound (add_norm_bound ?_ ?_) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul h₂ hs (norm_nonneg _) (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul h₃ hc (norm_nonneg _) (norm_nonneg _)

variable [CompleteSpace K]

private theorem exists_normFixed (W : WeierstrassCurve K) (hW : NormIntegral W)
    {t : K} (ht : t ∈ SmallDisc) : ∃ u : K, ‖u‖ ≤ 1 ∧ normFixed W t u = u := by
  let B : Set K := {u | ‖u‖ ≤ 1}
  have hBc : IsClosed B := isClosed_le continuous_norm continuous_const
  let _ : CompleteSpace B := hBc.completeSpace_coe
  let _ : Nonempty B := ⟨⟨0, by simp [B]⟩⟩
  let f : B → B := fun u => ⟨normFixed W t u, (normFixedInParam W hW u.property).norm_le t ht⟩
  let r : NNReal := ⟨‖t‖, norm_nonneg _⟩
  have hf : ContractingWith r f := by
    refine ⟨ht, LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    change dist (normFixed W t u) (normFixed W t v) ≤ ‖t‖ * dist u.val v.val
    simpa only [dist_eq_norm] using normFixedContract W hW ht.le u.property v.property
  exact ⟨(ContractingWith.fixedPoint f hf).val, (ContractingWith.fixedPoint f hf).property,
    congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hf)⟩

private noncomputable def formalDiscUnit (W : WeierstrassCurve K) (hW : NormIntegral W) (t : K) : K := by
  classical
  exact if ht : t ∈ SmallDisc then (exists_normFixed W hW ht).choose else 1

private theorem formalDiscUnit_spec (W : WeierstrassCurve K) (hW : NormIntegral W)
    {t : K} (ht : t ∈ SmallDisc) :
    ‖formalDiscUnit W hW t‖ ≤ 1 ∧ normFixed W t (formalDiscUnit W hW t) = formalDiscUnit W hW t := by
  simp only [formalDiscUnit, dite_eq_left ht]
  exact (exists_normFixed W hW ht).choose_spec

private theorem formalDiscUnit_integralLip (W : WeierstrassCurve K) (hW : NormIntegral W) :
    IntegralLip (formalDiscUnit W hW) where
  norm_le _ ht := (formalDiscUnit_spec W hW ht).1
  norm_diff t ht s hs := by
    let u := formalDiscUnit W hW t
    let v := formalDiscUnit W hW s
    have hu := formalDiscUnit_spec W hW ht
    have hv := formalDiscUnit_spec W hW hs
    change ‖u - v‖ ≤ ‖t - s‖
    have h₁ := normFixedContract W hW ht.le hu.1 hv.1
    have h₂ := (normFixedInParam W hW hv.1).norm_diff t ht s hs
    have he : u - v = (normFixed W t u - normFixed W t v) +
        (normFixed W t v - normFixed W s v) := by rw [hu.2, hv.2]; abel
    by_contra! hbad
    have hpos : 0 < ‖u - v‖ := (norm_nonneg (_ : K)).trans_lt hbad
    have hlt : ‖t‖ * ‖u - v‖ < ‖u - v‖ := mul_lt_of_lt_one_left hpos ht
    have h := ((IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h₁.trans_lt hlt) (h₂.trans_lt hbad)))
    rw [← he] at h
    exact (lt_irrefl _) h

private theorem formalDiscUnit_zero (W : WeierstrassCurve K) (hW : NormIntegral W) :
    formalDiscUnit W hW 0 = 1 := by
  have h0 : (0 : K) ∈ SmallDisc := by simp [SmallDisc]
  simpa [normFixed, fwLin, fwQuad] using (formalDiscUnit_spec W hW h0).2.symm

private theorem formalDiscUnit_norm (W : WeierstrassCurve K) (hW : NormIntegral W)
    {t : K} (ht : t ∈ SmallDisc) : ‖formalDiscUnit W hW t‖ = 1 := by
  let U := formalDiscUnit W hW
  have h0 : (0 : K) ∈ SmallDisc := by simp [SmallDisc]
  have h := (formalDiscUnit_integralLip W hW).norm_diff t ht 0 h0
  have hzero : U 0 = 1 := formalDiscUnit_zero W hW
  change ‖U t - U 0‖ ≤ ‖t - 0‖ at h
  rw [hzero, sub_zero] at h
  have hn : ‖U t - 1‖ < ‖(1 : K)‖ := by simpa only [norm_one] using h.trans_lt ht
  have hnorm := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hn.ne
  rwa [sub_add_cancel, max_eq_right hn.le, norm_one] at hnorm

private theorem formalDiscW_eq_t_cube_mul_formalDiscUnit (W : WeierstrassCurve K)
    (hW : NormIntegral W) {t : K} (ht : t ∈ SmallDisc) :
    formalDiscW W hW t = t ^ 3 * formalDiscUnit W hW t := by
  let u := formalDiscUnit W hW t
  have huf := (formalDiscUnit_spec W hW ht).2
  change normFixed W t u = u at huf
  have hf : fw W t (t ^ 3 * u) = t ^ 3 * u := by
    unfold fw normFixed at *
    linear_combination t ^ 3 * huf
  have hn : ‖t ^ 3 * u‖ < 1 := by
    rw [norm_mul, norm_pow, formalDiscUnit_norm W hW ht, mul_one]
    exact pow_lt_one₀ (norm_nonneg _) ht (by decide)
  exact (formalW_existsUnique W hW ht).unique (formalDiscW_spec W hW ht) ⟨hn, hf⟩

omit [CompleteSpace K] in
private theorem secantDen_norm_one_of_small {x t u : K}
    (hsmall : ‖x * t ^ 2 * u‖ < 1) :
    ‖secantDen x t u‖ = 1 := by
  have hnear : ‖secantDen x t u - 1‖ < ‖(1 : K)‖ := by
    unfold secantDen
    rw [show 1 - x * t ^ 2 * u - 1 = -(x * t ^ 2 * u) by abel, norm_neg, norm_one]
    exact hsmall
  have hnorm := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hnear.ne
  rwa [sub_add_cancel, max_eq_right hnear.le, norm_one] at hnorm

omit [CompleteSpace K] in
private theorem secantDen_norm_one {x t u : K}
    (hx : ‖x‖ ≤ 1) (ht : t ∈ SmallDisc) (hu : ‖u‖ ≤ 1) :
    ‖secantDen x t u‖ = 1 := by
  have hsmall : ‖x * t ^ 2 * u‖ < 1 := by
    rw [norm_mul, norm_mul, norm_pow]
    refine (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (sq_nonneg _)) hu).trans_lt ?_
    refine (mul_le_of_le_one_left (sq_nonneg _) hx).trans_lt ?_
    exact pow_lt_one₀ (norm_nonneg _) ht (by decide)
  exact secantDen_norm_one_of_small hsmall

omit [CompleteSpace K] in
private theorem secantSteps_integralLip (W : WeierstrassCurve K) (hW : NormIntegral W)
    {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) {u : K → K} (hu : IntegralLip u) :
    IntegralLip (fun t => translatedXStep W x y t (u t)) ∧
      IntegralLip (fun t => translatedYStep W x y t (u t)) := by
  have h₁ := IntegralLip.const (K := K) hW.norm_a₁
  have h₂ := IntegralLip.const (K := K) hW.norm_a₂
  have h₃ := IntegralLip.const (K := K) hW.norm_a₃
  have h₄ := IntegralLip.const (K := K) hW.norm_a₄
  have h₆ := IntegralLip.const (K := K) hW.norm_a₆
  have hx' := IntegralLip.const (K := K) hx
  have hy' := IntegralLip.const (K := K) hy
  have ht := IntegralLip.id (K := K)
  have h1 := IntegralLip.const (K := K) (c := 1) (by simp)
  have hden : IntegralLip (fun t => secantDen x t (u t)) :=
    h1.sub ((hx'.mul (ht.pow 2)).mul hu)
  have hinv := hden.inv_unit (fun t h => secantDen_norm_one hx h (hu.norm_le t h))
  have hB : IntegralLip (fun t => secantB x y t (u t)) := by
    simpa only [secantB, div_eq_mul_inv] using (hu.mul (hx'.add (hy'.mul ht))).mul hinv
  have hρ : IntegralLip (fun t => secantNormRho W t (u t)) :=
    ((((h₁.add (h₂.mul ht)).mul hu).add
      (((ht.pow 2).mul (h₃.add (h₄.mul ht))).mul (hu.pow 2))).add
      ((h₆.mul (ht.pow 5)).mul (hu.pow 3)))
  have hρ₁ : IntegralLip (fun t => secantNormRho₁ W t (u t)) :=
    ((((h₁.mul hρ).add (h₂.mul hu)).add
      ((ht.mul (h₃.add (h₄.mul ht))).mul (hu.pow 2))).add
      ((h₆.mul (ht.pow 4)).mul (hu.pow 3)))
  have hC : IntegralLip (fun t => secantC W x y t (u t)) := by
    simpa only [secantC, div_eq_mul_inv] using
      (((hx'.mul hρ).add (hy'.mul hu)).add (((hx'.pow 2).mul ht).mul hu)).mul hinv
  have hC₁ : IntegralLip (fun t => secantC₁ W x y t (u t)) := by
    simpa only [secantC₁, div_eq_mul_inv] using
      ((((hx'.mul hρ₁).add (hy'.mul hρ)).add ((hx'.pow 2).mul hu)).add
        (((((hx'.mul h₁).add hy').mul hx').mul ht).mul hu)).mul hinv
  have hD : IntegralLip (fun t => translatedXStep W x y t (u t)) := by
    simpa only [translatedXStep, two_mul] using
      ((((hC.add hC).sub (h₁.mul hB)).add ((h₃.add (h₄.mul ht)).mul hu)).add
        (ht.mul (hB.pow 2))).add ((h₆.mul (ht.pow 3)).mul (hu.pow 2))
  refine ⟨hD, ?_⟩
  simpa only [translatedYStep, two_mul] using
    (((((((hC₁.add hC₁).sub (h₁.mul hC)).add (h₃.mul hρ)).add (h₄.mul hu)).add
      (hB.pow 2)).add ((h₆.mul (ht.pow 2)).mul (hu.pow 2))).add
        ((ht.mul hB).mul hD)).sub (h₁.mul hD)

private theorem translatedAffineSteps_isometries (W : WeierstrassCurve K) (hW : NormIntegral W)
    {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    let U := formalDiscUnit W hW
    let X := fun t => x + t * translatedXStep W x y t (U t)
    let Y := fun t => y + t * translatedYStep W x y t (U t)
    (‖affineGradientY W x y‖ = 1 →
      ∀ t ∈ SmallDisc, ∀ s ∈ SmallDisc, ‖X t - X s‖ = ‖t - s‖) ∧
    (‖affineGradientX W x y‖ = 1 →
      ∀ t ∈ SmallDisc, ∀ s ∈ SmallDisc, ‖Y t - Y s‖ = ‖t - s‖) := by
  obtain ⟨hX, hY⟩ := secantSteps_integralLip W hW hx hy (formalDiscUnit_integralLip W hW)
  dsimp only
  constructor <;> intro h
  · apply isometry_of_integralLip_unit_at_zero hX
    rw [formalDiscUnit_zero, (translatedSteps_at_zero W x y).1]
    exact h
  · apply isometry_of_integralLip_unit_at_zero hY
    rw [formalDiscUnit_zero, (translatedSteps_at_zero W x y).2]
    rw [show 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y = -affineGradientX W x y by
      unfold affineGradientX; ring, norm_neg]
    exact h

/-- The unit-coordinate formulas evaluate actual translation by an affine
point when the product of its x norm and the squared parameter norm is below one. -/
private theorem native_add_formal_unit_coordinates_of_small (W : WeierstrassCurve K) [W.IsElliptic]
    [DecidableEq K] (hW : NormIntegral W) {x y : K}
    (hP : W.toAffine.Nonsingular x y) (Q : W.toAffine.Point)
    (hQ : nativeProjectiveSpecializesInfinity W Q) (hnear : ‖x‖ * ‖nativeZ W Q‖ ^ 2 < 1) :
    let t := nativeZ W Q
    let u := formalDiscUnit W hW t
    let X := x + t * translatedXStep W x y t u
    let Y := y + t * translatedYStep W x y t u
    ∃ hR : W.toAffine.Nonsingular X Y,
      Affine.Point.some x y hP + Q = Affine.Point.some X Y hR := by
  cases Q with
  | zero =>
    simp only [nativeZ, zero_mul, add_zero]
    refine ⟨hP, ?_⟩
    change Affine.Point.some x y hP + (0 : W.toAffine.Point) = Affine.Point.some x y hP
    exact add_zero _
  | some z v hV =>
    let Qp : W.toAffine.Point := Affine.Point.some z v hV
    let t := nativeZ W Qp
    let u := formalDiscUnit W hW t
    let w := nativeW W Qp
    have hred := (nativeProjectiveSpecializesInfinity_iff W Qp).mp hQ
    have hvbig : 1 < ‖v‖ := (reduces_infinity_affine_iff.mp hred).1
    have hv : v ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hvbig)
    have hsmall := nativeChart_small_fixed W hred
    have ht : t ∈ SmallDisc := hsmall.1
    have hnorm : ‖u‖ = 1 := formalDiscUnit_norm W hW ht
    have hu : u ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact zero_lt_one)
    have hw : t ^ 3 * u = w :=
      (formalDiscW_eq_t_cube_mul_formalDiscUnit W hW ht).symm.trans
        ((formalW_existsUnique W hW ht).unique (formalDiscW_spec W hW ht) hsmall.2)
    have ht' : t ≠ 0 := by
      intro heq
      rw [heq, zero_pow (by decide), zero_mul] at hw
      exact (neg_ne_zero.mpr (inv_ne_zero hv)) hw.symm
    have hz : z = t / (t ^ 3 * u) := by
      rw [hw]
      change z = (-(z / v)) / (-(v⁻¹))
      field_simp [hv]
    have hveq : v = -(1 : K) / (t ^ 3 * u) := by
      rw [hw]
      change v = (-1 : K) / (-(v⁻¹))
      simp only [div_neg, neg_div, neg_neg, one_div, inv_inv]
    have hds : ‖x * t ^ 2 * u‖ < 1 := by
      simpa only [norm_mul, norm_pow, hnorm, mul_one] using hnear
    have ha : secantDen x t u ≠ 0 :=
      norm_pos_iff.mp (by rw [secantDen_norm_one_of_small hds]; exact zero_lt_one)
    have hU : u - 1 = t * secantNormRho W t u := by
      have hfixed : normFixed W t u = u := (formalDiscUnit_spec W hW ht).2
      unfold normFixed fwLin fwQuad at hfixed
      unfold secantNormRho
      linear_combination -hfixed
    exact native_add_affine_of_infinity_unit W hP hV ht' hu ha hU hz hveq

/-- Integral affine points satisfy the smallness condition on the entire formal disc. -/
private theorem native_add_formal_unit_coordinates (W : WeierstrassCurve K) [W.IsElliptic]
    [DecidableEq K] (hW : NormIntegral W) {x y : K} (hx : ‖x‖ ≤ 1)
    (hP : W.toAffine.Nonsingular x y) (Q : W.toAffine.Point)
    (hQ : nativeProjectiveSpecializesInfinity W Q) :
    let t := nativeZ W Q
    let u := formalDiscUnit W hW t
    let X := x + t * translatedXStep W x y t u
    let Y := y + t * translatedYStep W x y t u
    ∃ hR : W.toAffine.Nonsingular X Y,
      Affine.Point.some x y hP + Q = Affine.Point.some X Y hR := by
  apply native_add_formal_unit_coordinates_of_small W hW hP Q hQ
  have ht : ‖nativeZ W Q‖ < 1 := by
    cases Q with
    | zero => simp [nativeZ]
    | some =>
      exact (nativeChart_small_fixed W ((nativeProjectiveSpecializesInfinity_iff W _).mp hQ)).1
  exact (mul_le_of_le_one_left (sq_nonneg _) hx).trans_lt
    (pow_lt_one₀ (norm_nonneg _) ht (by decide))

/-- A scalar unit step plus an integral Lipschitz error is onto the open
unit disk. The contraction is on the closed ball of the target radius. -/
private theorem surjective_smallDisc_unit_step {f : K → K} (hf : IntegralLip f)
    (hf0 : ‖f 0‖ = 1) {z : K} (hz : z ∈ SmallDisc) :
    ∃ t ∈ SmallDisc, t * f t = z := by
  let d := f 0
  let r := ‖z‖
  let B : Set K := {v | ‖v‖ ≤ r}
  have hd : d ≠ 0 := norm_pos_iff.mp (by
    change 0 < ‖f 0‖
    rw [hf0]
    exact zero_lt_one)
  have hBc : IsClosed B := isClosed_le continuous_norm continuous_const
  let _ : CompleteSpace B := hBc.completeSpace_coe
  let _ : Nonempty B := ⟨⟨0, by
    change ‖(0 : K)‖ ≤ ‖z‖
    simpa only [norm_zero] using norm_nonneg z⟩⟩
  have h0 : (0 : K) ∈ SmallDisc := by simp [SmallDisc]
  have hBD {v : K} (hv : v ∈ B) : v ∈ SmallDisc := by
    change ‖v‖ ≤ ‖z‖ at hv
    change ‖v‖ < 1
    exact hv.trans_lt hz
  have hΔ {v : K} (hv : v ∈ B) : ‖f v - d‖ ≤ r := by
    have h := hf.norm_diff v (hBD hv) 0 h0
    rw [sub_zero] at h
    exact h.trans hv
  let T (v : K) := (z - v * (f v - d)) / d
  have hTb {v : K} (hv : v ∈ B) : T v ∈ B := by
    change ‖(z - v * (f v - d)) / d‖ ≤ r
    rw [norm_div, show ‖d‖ = 1 from hf0, div_one, sub_eq_add_neg]
    apply add_norm_bound (le_refl _)
    rw [norm_neg, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((hΔ hv).trans hz.le)).trans hv
  let G : B → B := fun v => ⟨T v, hTb v.property⟩
  let c : NNReal := ⟨r, norm_nonneg z⟩
  have hG : ContractingWith c G := by
    refine ⟨hz, LipschitzWith.of_dist_le_mul ?_⟩
    intro v w
    change dist (T v) (T w) ≤ r * dist v.val w.val
    simp only [dist_eq_norm]
    have hdiff : T v - T w =
        -((v.val - w.val) * (f v - d) + w.val * (f v - f w)) / d := by
      dsimp only [T]
      ring
    rw [hdiff, norm_div, show ‖d‖ = 1 from hf0, div_one, norm_neg]
    apply add_norm_bound
    · rw [norm_mul, mul_comm ‖(v : K) - (w : K)‖]
      exact mul_le_mul_of_nonneg_right (hΔ v.property) (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul w.property (hf.norm_diff v (hBD v.property) w (hBD w.property))
        (norm_nonneg _) (norm_nonneg z)
  let t := ContractingWith.fixedPoint G hG
  have ht : T t = t.val := congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hG)
  change (z - t.val * (f t - d)) / d = t.val at ht
  have ht' := (div_eq_iff hd).mp ht
  refine ⟨t, hBD t.property, ?_⟩
  linear_combination -ht'

private theorem translatedAffineSteps_surjective (W : WeierstrassCurve K) (hW : NormIntegral W)
    {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    let U := formalDiscUnit W hW
    let X := fun t => x + t * translatedXStep W x y t (U t)
    let Y := fun t => y + t * translatedYStep W x y t (U t)
    (‖affineGradientY W x y‖ = 1 → ∀ z, z - x ∈ SmallDisc →
      ∃ t ∈ SmallDisc, X t = z) ∧
    (‖affineGradientX W x y‖ = 1 → ∀ z, z - y ∈ SmallDisc →
      ∃ t ∈ SmallDisc, Y t = z) := by
  obtain ⟨hX, hY⟩ := secantSteps_integralLip W hW hx hy (formalDiscUnit_integralLip W hW)
  dsimp only
  constructor
  · intro h z hz
    have h0 : ‖translatedXStep W x y 0 (formalDiscUnit W hW 0)‖ = 1 := by
      rw [formalDiscUnit_zero, (translatedSteps_at_zero W x y).1]
      exact h
    obtain ⟨t, ht, he⟩ := surjective_smallDisc_unit_step hX h0 hz
    exact ⟨t, ht, by rw [he]; abel⟩
  · intro h z hz
    have h0 : ‖translatedYStep W x y 0 (formalDiscUnit W hW 0)‖ = 1 := by
      rw [formalDiscUnit_zero, (translatedSteps_at_zero W x y).2]
      rw [show 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y = -affineGradientX W x y by
        unfold affineGradientX; ring, norm_neg]
      exact h
    obtain ⟨t, ht, he⟩ := surjective_smallDisc_unit_step hY h0 hz
    exact ⟨t, ht, by rw [he]; abel⟩

open TruthMines.Core.NumberTheory.Arith.Local (integers mem_integers residue_eq_zero_iff_norm)

/-- Translation of the identity residue disk by an integral affine point is
a metric isometry onto its free coordinate residue disk in either unit
Jacobian chart. It uses native point addition and includes residue
characteristics two and three. -/
theorem exists_nativeAffineTranslateFormalDisc (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsIntegral (integers K)] [DecidableEq K] {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hP : W.toAffine.Nonsingular x y) :
    ∃ X Y : K → K,
      X 0 = x ∧ Y 0 = y ∧
      (∀ t : K, ‖t‖ < 1 → ‖X t - x‖ ≤ ‖t‖ ∧ ‖Y t - y‖ ≤ ‖t‖) ∧
      (∀ Q : W.toAffine.Point, nativeProjectiveSpecializesInfinity W Q →
        ∃ hR : W.toAffine.Nonsingular (X (nativeZ W Q)) (Y (nativeZ W Q)),
          Affine.Point.some x y hP + Q =
            Affine.Point.some (X (nativeZ W Q)) (Y (nativeZ W Q)) hR) ∧
      (‖affineGradientY W x y‖ = 1 →
        (∀ t s : K, ‖t‖ < 1 → ‖s‖ < 1 → ‖X t - X s‖ = ‖t - s‖) ∧
          ∀ v : K, ‖v - x‖ < 1 →
            ∃ Q : W.toAffine.Point, nativeProjectiveSpecializesInfinity W Q ∧ X (nativeZ W Q) = v) ∧
      (‖affineGradientX W x y‖ = 1 →
        (∀ t s : K, ‖t‖ < 1 → ‖s‖ < 1 → ‖Y t - Y s‖ = ‖t - s‖) ∧
          ∀ v : K, ‖v - y‖ < 1 →
            ∃ Q : W.toAffine.Point, nativeProjectiveSpecializesInfinity W Q ∧ Y (nativeZ W Q) = v) := by
  let hW := normIntegral_of_isIntegral W
  let X := fun t => x + t * translatedXStep W x y t (formalDiscUnit W hW t)
  let Y := fun t => y + t * translatedYStep W x y t (formalDiscUnit W hW t)
  have hparam {t : K} (ht : ‖t‖ < 1) :
      ∃ Q : W.toAffine.Point, nativeProjectiveSpecializesInfinity W Q ∧ nativeZ W Q = t := by
    let T : integers K := ⟨t, mem_integers.mpr ht.le⟩
    have hT : T ∈ IsLocalRing.maximalIdeal (integers K) := (IsLocalRing.residue_eq_zero_iff T).mp
      ((residue_eq_zero_iff_norm (x := T)).mpr ht)
    exact (nativeSpecializationKernel_parameter W T hT).exists
  obtain ⟨hX₁, hY₁⟩ := translatedAffineSteps_isometries W hW hx hy
  obtain ⟨hX₂, hY₂⟩ := translatedAffineSteps_surjective W hW hx hy
  obtain ⟨hDX, hDY⟩ := secantSteps_integralLip W hW hx hy (formalDiscUnit_integralLip W hW)
  refine ⟨X, Y, by simp [X], by simp [Y], ?_,
    native_add_formal_unit_coordinates W hW hx hP, ?_, ?_⟩
  · intro t ht
    constructor
    · rw [show X t - x = t * translatedXStep W x y t (formalDiscUnit W hW t) by
        dsimp only [X]; abel, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hDX.norm_le t ht)
    · rw [show Y t - y = t * translatedYStep W x y t (formalDiscUnit W hW t) by
        dsimp only [Y]; abel, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hDY.norm_le t ht)
  · intro h
    refine ⟨fun t s ht hs => hX₁ h t ht s hs, fun v hv => ?_⟩
    obtain ⟨t, ht, he⟩ := hX₂ h v hv
    obtain ⟨Q, hQ, hQt⟩ := hparam ht
    exact ⟨Q, hQ, hQt.symm ▸ he⟩
  · intro h
    refine ⟨fun t s ht hs => hY₁ h t ht s hs, fun v hv => ?_⟩
    obtain ⟨t, ht, he⟩ := hY₂ h v hv
    obtain ⟨Q, hQ, hQt⟩ := hparam ht
    exact ⟨Q, hQ, hQt.symm ▸ he⟩

open Filter

private theorem formalDiscUnit_continuousAt_zero (W : WeierstrassCurve K) (hW : NormIntegral W) :
    ContinuousAt (formalDiscUnit W hW) 0 := by
  change Tendsto (formalDiscUnit W hW) (𝓝 (0 : K)) (𝓝 (formalDiscUnit W hW 0))
  rw [formalDiscUnit_zero W hW]
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : K) (lt_min zero_lt_one hε)] with t ht
  have htn : ‖t‖ < min 1 ε := by simpa only [Metric.mem_ball, dist_zero_right] using ht
  have hsmall : t ∈ SmallDisc := (lt_min_iff.mp htn).1
  have h0 : (0 : K) ∈ SmallDisc := by simp [SmallDisc]
  have hc := (formalDiscUnit_integralLip W hW).norm_diff t hsmall 0 h0
  rw [formalDiscUnit_zero W hW, sub_zero] at hc
  rw [dist_eq_norm]
  exact hc.trans_lt (lt_min_iff.mp htn).2

private theorem translatedPair_continuousAt_zero (W : WeierstrassCurve K) (hW : NormIntegral W)
    (x y : K) :
    ContinuousAt (fun t : K ↦
      (x + t * translatedXStep W x y t (formalDiscUnit W hW t),
       y + t * translatedYStep W x y t (formalDiscUnit W hW t))) 0 := by
  have hu := formalDiscUnit_continuousAt_zero W hW
  unfold translatedYStep translatedXStep secantC₁ secantC secantB secantNormRho₁ secantNormRho secantDen
  fun_prop (disch := simp)

/-- Translating by an arbitrarily small identity-disc parameter tends to the
true affine coordinates of every affine point, even at singular reduction. -/
theorem tendsto_nativeAffineCoords_add_of_nativeZ_tendsto_zero (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsIntegral (integers K)] [DecidableEq K] {x y : K} (hP : W.toAffine.Nonsingular x y)
    {α : Type*} {l : Filter α} {Q : α → W.toAffine.Point}
    (hQ : ∀ᶠ i in l, nativeProjectiveSpecializesInfinity W (Q i))
    (hZ : Tendsto (fun i ↦ nativeZ W (Q i)) l (𝓝 0)) :
    Tendsto (fun i ↦ nativeAffineCoordinates W (Affine.Point.some x y hP + Q i)) l (𝓝 (x, y)) := by
  classical
  let hW := normIntegral_of_isIntegral W
  let T (t : K) : K × K :=
    (x + t * translatedXStep W x y t (formalDiscUnit W hW t),
     y + t * translatedYStep W x y t (formalDiscUnit W hW t))
  have hT : ContinuousAt T 0 := translatedPair_continuousAt_zero W hW x y
  have hL : Tendsto (fun i ↦ T (nativeZ W (Q i))) l (𝓝 (x, y)) := by
    simpa [T, Function.comp_def] using hT.tendsto.comp hZ
  have hsmall : ∀ᶠ i in l, ‖x‖ * ‖nativeZ W (Q i)‖ ^ 2 < 1 := by
    have hc : ContinuousAt (fun t : K ↦ ‖x‖ * ‖t‖ ^ 2) 0 := by fun_prop
    have hd : Tendsto (fun i ↦ ‖x‖ * ‖nativeZ W (Q i)‖ ^ 2) l (𝓝 0) := by
      simpa [Function.comp_def] using hc.tendsto.comp hZ
    exact hd.eventually (Iio_mem_nhds zero_lt_one)
  refine hL.congr' ?_
  filter_upwards [hQ, hsmall] with i hi hd
  obtain ⟨hR, hEq⟩ := native_add_formal_unit_coordinates_of_small W hW hP (Q i) hi hd
  rw [hEq]
  rfl

end Metric

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
