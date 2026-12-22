module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.IntrinsicRodCorner
public import TruthMines.Core.Geometry.Lorentzian.Ernst.RodComparison
public import TruthMines.Core.Geometry.Lorentzian.Ernst.ProlateCovariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endpoint geometry supplies the corner part of the prolate comparison

Transport the geometric endpoint axial scale to the prolate variables
used by `MatchedRodData.localScale`. Each regular nondegenerate endpoint
supplies this part of the comparison directly; matching asymptotic data
and the remaining open-axis / interior-horizon cover are separate inputs.
-/

@[expose] public section

open Set TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open scoped ContDiff Manifold

namespace TruthMines.Core.Geometry.Lorentzian.Ernst

noncomputable section

/-- The geometric Weyl axial scale measured from the chosen rod endpoint.
The south coordinates reverse the sign of the Weyl height. -/
def prolateEndpointAxialScale (north : Bool) (c : ℝ) (p : OrbitPoint) : ℝ :=
  endpointAxialScale (√(densitySq c p))
    (if north then cylindricalZ p - c else -cylindricalZ p - c)

private theorem north_formula {c : ℝ} (hc : 0 ≤ c) {p : OrbitPoint} (hp : p ∈ domain c) :
    prolateEndpointAxialScale true c p = (p.1+c)*(1-p.2) := by
  have hρ : 0 ≤ densitySq c p := mul_nonneg (radialWeight_pos hc hp).le (polarWeight_pos hp).le
  have hsq : densitySq c p + (cylindricalZ p-c)^2 = (p.1-c*p.2)^2 := by
    unfold densitySq radialWeight polarWeight cylindricalZ
    ring
  have hS : 0 ≤ p.1 - c*p.2 := by
    have hy : p.2 ≤ 1 := hp.2.2.le
    have h := mul_le_mul_of_nonneg_left hy hc
    have hr := hp.1.le
    linarith
  simp only [prolateEndpointAxialScale,endpointAxialScale,ite_true,Real.sq_sqrt hρ]
  rw [hsq,Real.sqrt_sq_eq_abs,abs_of_nonneg hS]
  unfold cylindricalZ
  ring

private theorem south_formula {c : ℝ} (hc : 0 ≤ c) {p : OrbitPoint} (hp : p ∈ domain c) :
    prolateEndpointAxialScale false c p = (p.1+c)*(1+p.2) := by
  have hρ : 0 ≤ densitySq c p := mul_nonneg (radialWeight_pos hc hp).le (polarWeight_pos hp).le
  have hsq : densitySq c p + (-cylindricalZ p-c)^2 = (p.1+c*p.2)^2 := by
    unfold densitySq radialWeight polarWeight cylindricalZ
    ring
  have hS : 0 ≤ p.1 + c*p.2 := by
    have hy : -1 ≤ p.2 := hp.2.1.le
    have h := mul_le_mul_of_nonneg_left hy hc
    have hr := hp.1.le
    linarith
  simp only [prolateEndpointAxialScale,endpointAxialScale,ite_false,Bool.false_eq_true,Real.sq_sqrt hρ]
  rw [hsq,Real.sqrt_sq_eq_abs,abs_of_nonneg hS]
  unfold cylindricalZ
  ring

/-- On the half-strip containing the chosen endpoint and below any finite
cutoff, the geometric Weyl axial scale and the prolate polar weight are
uniformly comparable. The strictly positive lower comparison uses the
nondegenerate half-length. -/
theorem prolateEndpointAxialScale_div_polarWeight_bounds (north : Bool)
    {c R : ℝ} (hc : 0 < c) {p : OrbitPoint} (hp : p ∈ domain c) (hR : p.1 ≤ R)
    (hy : if north then 0 ≤ p.2 else p.2 ≤ 0) :
    c ≤ prolateEndpointAxialScale north c p / polarWeight p ∧
    prolateEndpointAxialScale north c p / polarWeight p ≤ R+c := by
  have hb := polarWeight_pos hp
  cases north
  · have hy' : p.2 ≤ 0 := hy
    have hD : 0 < 1-p.2 := by linarith
    have hg : prolateEndpointAxialScale false c p/polarWeight p = (p.1+c)/(1-p.2) := by
      rw [south_formula hc.le hp]
      field_simp [ne_of_gt hb, ne_of_gt hD]
      unfold polarWeight
      ring
    rw [hg]
    constructor
    · apply (le_div_iff₀ hD).mpr
      have hi := mul_le_mul_of_nonneg_left hp.2.1.le hc.le
      have hr := hp.1.le
      linarith
    · apply (div_le_iff₀ hD).mpr
      have hRc : 0 ≤ R+c := by linarith [hp.1.le,hc.le]
      nlinarith only [hR,mul_nonneg hRc (neg_nonneg.mpr hy')]
  · have hy' : 0 ≤ p.2 := hy
    have hD : 0 < 1+p.2 := by linarith
    have hg : prolateEndpointAxialScale true c p/polarWeight p = (p.1+c)/(1+p.2) := by
      rw [north_formula hc.le hp]
      field_simp [ne_of_gt hb, ne_of_gt hD]
      unfold polarWeight
      ring
    rw [hg]
    constructor
    · apply (le_div_iff₀ hD).mpr
      have hi := mul_le_mul_of_nonneg_left hp.2.2.le hc.le
      have hr := hp.1.le
      linarith
    · apply (div_le_iff₀ hD).mpr
      have hRc : 0 ≤ R+c := by linarith [hp.1.le,hc.le]
      nlinarith only [hR,mul_nonneg hRc hy']

/-- Rewrite the native geometric corner estimates directly into the
prolate Weyl endpoint coordinates. The two equalities express use of
the same area radius and centered height in the two chart descriptions. -/
theorem IntrinsicRodCorner.exists_prolate_endpoint_bounds
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : PseudoRiemannianMetric I M}
    {conn : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {η ξ : (p : M) → TangentSpace I p} {ι : ℝ × ℝ → M} {R : ℝ} {z U : ℝ × ℝ → ℝ}
    (h : IntrinsicRodCorner g conn η ξ ι R z U) (hR : 0 < R) :
    ∃ r l L C : ℝ, 0 < r ∧ r ≤ R ∧ 0 < l ∧ 0 < L ∧ 0 ≤ C ∧
      ∀ (north : Bool) (c : ℝ) (p q : OrbitPoint), q.1 ∈ Ioo 0 r → q.2 ∈ Ioo 0 r →
        killingAreaRadius g (ι q) (η (ι q)) (ξ (ι q)) = √(densitySq c p) →
        z q = (if north then cylindricalZ p-c else -cylindricalZ p-c) →
        let S := prolateEndpointAxialScale north c p
        let X := g.form (ι q) (η (ι q)) (η (ι q))
        l*S ≤ X ∧ X ≤ L*S ∧ |U q-U 0| ≤ C*S := by
  obtain ⟨r,l,L,C,hr,hrR,hl,hL,hC,_,hb⟩ := h.intrinsic_ernst_corner_estimates hR
  refine ⟨r,l,L,C,hr,hrR,hl,hL,hC,?_⟩
  intro north c p q hq₁ hq₂ hρ hz
  have H' := hb q.1 hq₁ q.2 hq₂
  dsimp only at H'
  rw [Prod.eta,hρ,hz] at H'
  exact H'

/-- Combine a pair of prolate endpoint Ernst bounds of the shape produced by
the regular-corner estimates to
supply the endpoint contribution to `MatchedRodData.localScale`.
The common axis value fixes the twist subtraction; the axial scale is
the same scalar function in the matched Weyl coordinates. -/
theorem matchedRod_localScale_on_endpoint
    (north : Bool) {c R ν l₁ l₂ L₁ L₂ C₁ C₂ : ℝ}
    {s : Set OrbitPoint} {X₁ Y₁ X₂ Y₂ : OrbitPoint → ℝ}
    (hc : 0 < c) (hR : c < R) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hs : ∀ p ∈ s, if north then 0 ≤ p.2 else p.2 ≤ 0)
    (h₁ : ∀ p ∈ s, let S := prolateEndpointAxialScale north c p
      l₁*S ≤ X₁ p ∧ X₁ p ≤ L₁*S ∧ |Y₁ p-ν| ≤ C₁*S)
    (h₂ : ∀ p ∈ s, let S := prolateEndpointAxialScale north c p
      l₂*S ≤ X₂ p ∧ X₂ p ≤ L₂*S ∧ |Y₂ p-ν| ≤ C₂*S) :
    ∃ m M, 0 < m ∧ 0 ≤ M ∧ ∀ p ∈ s ∩ domain c, p.1 ≤ R →
      m ≤ X₁ p / polarWeight p ∧ X₁ p / polarWeight p ≤ M ∧
      m ≤ X₂ p / polarWeight p ∧ X₂ p / polarWeight p ≤ M ∧
      |(Y₂ p-Y₁ p) / polarWeight p| ≤ M := by
  let m := min (l₁*c) (l₂*c)
  let M := max (max (L₁*(R+c)) (L₂*(R+c))) ((C₂+C₁)*(R+c))
  have hRc : 0 ≤ R+c := by linarith
  have hM : 0 ≤ M := (mul_nonneg (add_nonneg hC₂ hC₁) hRc).trans (le_max_right _ _)
  refine ⟨m,M,lt_min (by positivity) (by positivity),hM,?_⟩
  intro p hp hpR
  let S := prolateEndpointAxialScale north c p
  let b := polarWeight p
  have hb : 0 < b := polarWeight_pos hp.2
  obtain ⟨hsl,hsu⟩ := prolateEndpointAxialScale_div_polarWeight_bounds north hc hp.2 hpR (hs p hp.1)
  have hlow : c*b ≤ S := (le_div_iff₀ hb).mp hsl
  have hhigh : S ≤ (R+c)*b := (div_le_iff₀ hb).mp hsu
  obtain ⟨h1L,h1U,h1T⟩ := h₁ p hp.1
  obtain ⟨h2L,h2U,h2T⟩ := h₂ p hp.1
  have lowerP {l X : ℝ} (hl : 0 < l) (hX : l*S ≤ X) : l*c ≤ X/b := by
    apply (le_div_iff₀ hb).mpr
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hlow hl.le).trans hX
  have upperP {L X : ℝ} (hL : 0 ≤ L) (hX : X ≤ L*S) : X/b ≤ L*(R+c) := by
    apply (div_le_iff₀ hb).mpr
    rw [mul_assoc]
    exact hX.trans (mul_le_mul_of_nonneg_left hhigh hL)
  refine ⟨(min_le_left _ _).trans (lowerP hl₁ h1L),
    (upperP hL₁.le h1U).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (min_le_right _ _).trans (lowerP hl₂ h2L),
    (upperP hL₂.le h2U).trans ((le_max_right _ _).trans (le_max_left _ _)),?_⟩
  have hdiff : |Y₂ p-Y₁ p| ≤ (C₂+C₁)*S := by
    calc
      |Y₂ p-Y₁ p| ≤ |Y₂ p-ν|+|ν-Y₁ p| := abs_sub_le _ _ _
      _ ≤ C₂*S+C₁*S := add_le_add h2T (by simpa only [abs_sub_comm] using h1T)
      _ = _ := by ring
  change |(Y₂ p-Y₁ p)/b| ≤ M
  rw [abs_div,abs_of_pos hb]
  exact (upperP (add_nonneg hC₂ hC₁) hdiff).trans (le_max_right _ _)

end

end TruthMines.Core.Geometry.Lorentzian.Ernst
