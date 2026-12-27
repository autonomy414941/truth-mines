module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BandWilsonExit
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSeamMoments

/-!
# The nominal two-band test is a pair of Wilson log moments

Take the center to be an unmodified Wilson action. The weights on both
bands include the exact spatial factors and the kernels of all slabs.
In particular the criterion below involves no comparison of the
partition functions of the nominal and changed theories.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSeamSlabs

open _root_.MeasureTheory WilsonTransfer MidbandAffinity SlabContrast
open WilsonShapeTwo WilsonSlabExit BandPurity

section General

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {K : C(X × X, ℝ)} {Q : Pair}

omit [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [MeasurableSpace X] in
theorem nominal_twin (Q : Pair) (K : C(X × X, ℝ)) (z : (X × X) × (X × X)) :
    twin (joint Q K K) z = twin (short K K) z / Q.small^2 := by
  rw [twin, joint, joint, twin, sq, div_mul_div_comm]

omit [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem nominal_stat (Q : Pair) (hp : ∀ z, 0 < K z) (z : (X × X) × (X × X)) :
    stat (joint Q K K) z = delta K z ^ 2 := by
  have e (x : (X × X) × (X × X)) : Real.sqrt (twin (joint Q K K) x) =
      twin K x / Q.small := by
    rw [nominal_twin, show twin (short K K) x = (twin K x)^2 by
      simp only [twin, short]; ring, ← div_pow]
    exact Real.sqrt_sq (div_pos (mul_pos (hp _) (hp _)) Q.s).le
  rw [stat, delta, e, e, odds, odds, div_div_div_cancel_right₀ Q.s.ne']

theorem nominal_even (Q : Pair) (hp : ∀ z, 0 < K z) (j : ℕ) :
    let m := (μ.prod μ).prod (μ.prod μ)
    let f := fun z => twin (joint Q K K) z * stat (joint Q K K) z ^ j
    Integrable f m ∧ (∫ z, f z ∂m) = (∫ z, value K (2*j) z ∂m)/Q.small^2 := by
  dsimp only
  have e : (fun z => twin (joint Q K K) z * stat (joint Q K K) z ^ j) =
      fun z => value K (2*j) z / Q.small^2 := by
    funext z
    rw [nominal_twin, nominal_stat Q hp, ← pow_mul, value, div_mul_eq_mul_div]
  rw [e, integral_div]
  exact ⟨(int_value hp _).div_const _, rfl⟩

theorem nominal_fourth (h : EndLaw μ μ Q K K) (hp : ∀ z, 0 < K z) (c : ℝ) :
    let m := (μ.prod μ).prod (μ.prod μ)
    let P := joint Q K K
    let f := fun z => twin P z * (stat P z - c)^2
    Integrable f m ∧ (∫ z, f z ∂m) =
      (∫ z, value K 4 z ∂m)/Q.small^2 - 2*c*((∫ z, value K 2 z ∂m)/Q.small^2) + c^2 := by
  have h₁ := nominal_even (μ := μ) Q hp 1
  have h₂ := nominal_even (μ := μ) Q hp 2
  simp only [pow_one, Nat.mul_one, show 2*2 = (4:ℕ) from rfl] at h₁ h₂
  let P := joint Q K K
  have he : (fun z => twin P z * (stat P z - c)^2) =
      fun z => twin P z * stat P z ^ 2 - 2*c*(twin P z*stat P z) + c^2*twin P z := by
    funext z
    ring
  have h₀ := h.joint_law.twinLaw
  have hi : Integrable (fun z => twin P z * stat P z ^ 2 - 2*c*(twin P z*stat P z))
      ((μ.prod μ).prod (μ.prod μ)) := h₂.1.sub (h₁.1.const_mul (2*c))
  dsimp only
  rw [he]
  refine ⟨hi.add (h₀.int.const_mul _), ?_⟩
  rw [integral_add hi (h₀.int.const_mul (c^2))]
  unfold P
  rw [integral_sub h₂.1 (h₁.1.const_mul (2*c)),
    integral_const_mul, integral_const_mul, h₀.mass, mul_one, h₁.2, h₂.2]

end General

variable (N t : ℕ) [NeZero t] {β : ℝ}

local notation "μs" => sunProductHaar N (SliceLink (side t))
local notation "X" => SliceSpace (side t) N

def nominal (β : ℝ) : X × X → ℝ :=
  joint (original N β (2*t)) (band N (side t) β t) (band N (side t) β t)

/-- Two ordinary moments at the unperturbed center and two tilted
expectations suffice for the numerical tube budget. -/
theorem nominal_test (hβ : 0 ≤ β)
    (hs : moment N t β 2 ≤ 0.026)
    (hf : moment N t β 4 - 2*0.026*moment N t β 2 + 0.026^2 ≤ 0.0022)
    {F G R : X × X → ℝ} {Q : Pair}
    (h : EndLaw μs μs Q F G) (hi : Law ((μs).prod μs) R)
    (w : X × X → ℝ) (hw : ∀ x, 0 ≤ w x) (he : ∀ x, R x = nominal N t β x * w x)
    (ht : twin w ∘ swapBand = twin w)
    (hw' : Integrable (fun x => nominal N t β x * w x ^ 2) ((μs).prod μs))
    (h₂ : (∫ x, nominal N t β x * w x ^ 2 ∂(μs).prod μs) ≤ 1.024)
    (ha : 0.99765 ≤ affinity ((μs).prod μs) R (joint Q F G) ^ 2) :
    Q.excess ≤ 0.0425 := by
  have hp := positive_band N (side t) β t
  have hb := ends N t hβ
  have h₁ := nominal_even (μ := μs) (original N β (2*t)) hp 1
  simp only [pow_one, Nat.mul_one] at h₁
  have h₄ := nominal_fourth hb hp 0.026
  exact h.tube (P := nominal N t β) (R := R)
    ⟨hb.joint_law, hi, h.joint_law, fun z => div_pos (mul_pos (hp _) (hp _)) (original _ _ _).s,
     ⟨w,hw,he,ht,hw',h₂⟩, ⟨h₁.1,h₁.2.trans_le hs⟩, ⟨h₄.1,h₄.2.trans_le hf⟩, ha⟩

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSeamSlabs
