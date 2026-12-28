module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TruthMines.Results.DegenerateErgoregionKillingExtension.TwistAndErgosurface4
public import TruthMines.Results.SmoothExtremalKerrUniqueness.Defs

/-!
# Stationary Asymptotically Flat End Witness on 4D Extremal Kerr (`|a| = M > 0`)

Constructs `asymptoticallyFlatExtremalKerr4 M a hM ha`, equipping
`extremalKerrRotatingDegenerateExterior4 M a hM ha` (`M > 0`, `|a| = M`) with the stationary
logarithmic time-shifted asymptotically flat end chart
`Φ̂_end(t, y) = (t + M log ‖y‖², y)` on `ℝ × {y ∈ ℝ³ | ‖y‖ > 2 M}`.

In raw Cartesian Kerr–Schild coordinates `(x₀, y)`, `g_{0i} = H ℓ_i = 2 M y_i / ‖y‖² + O(‖y‖⁻²)`
decays only at rate `O(‖y‖⁻¹)`. Under `x₀ = t + M log ‖y‖²` (`∂_i τ_end = 2 M y_i / ‖y‖²`), the
leading `-2 M y_i / ‖y‖²` term from `g_{00} ∂_i τ_end = (-1 + H) ∂_i τ_end` cancels `+H ℓ_i`,
yielding `g_{end, μν} = η_{μν} + O₂(‖y‖⁻¹)` together with the ADM zero-NUT-charge mixed decay
`g_{end, 0i} = O₂(‖y‖⁻²)` required by `AsymptoticallyFlatRotatingDegenerateVacuumExterior4`.
-/

@[expose] public section

noncomputable section

open Finset Filter Matrix Set Topology
open scoped ContDiff

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension

/-! ### 1. Stationary exterior end calculus and `O₂(R^n)` decay algebra -/

/-- Stationary asymptotic end cylinder `ℝ × {y ∈ ℝ³ | R₀² < ‖y‖²}` in `ℝ⁴`. -/
def endCylinder4 (R₀ : ℝ) : Set Vec4 :=
  stationaryCylinder4 (exteriorBall3 R₀)

private lemma isOpen_endCylinder4 (R₀ : ℝ) : IsOpen (endCylinder4 R₀) :=
  (isOpen_exteriorBall3 R₀).preimage continuous_spatialProj4

private lemma endRadius_gt_of_mem {R₀ : ℝ} (hR₀ : 0 < R₀) {x : Vec4}
    (hx : x ∈ endCylinder4 R₀) :
    R₀ < euclidNorm3 (spatialProj4 x) := by
  have hsq : R₀ ^ 2 < euclidNormSq3 (spatialProj4 x) := hx
  rw [← Real.sqrt_sq (le_of_lt hR₀)]
  exact Real.sqrt_lt_sqrt (sq_nonneg R₀) hsq

private lemma endRadius_pos_of_mem {R₀ : ℝ} (hR₀ : 0 < R₀) {x : Vec4}
    (hx : x ∈ endCylinder4 R₀) :
    0 < euclidNorm3 (spatialProj4 x) :=
  lt_trans hR₀ (endRadius_gt_of_mem hR₀ hx)

private lemma abs_spatial_coord_le_endRadius (x : Vec4) (i : Fin 3) :
    |x i.succ| ≤ euclidNorm3 (spatialProj4 x) := by
  have hle : (x i.succ) ^ 2 ≤ euclidNormSq3 (spatialProj4 x) := by
    unfold euclidNormSq3 spatialProj4
    simp only [Fin.sum_univ_three]
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hle

/-- Two-derivative spatial radial bound `O₂(R^n)` on `endCylinder4 R₀`:
`|f(x)| ≤ C R^n`, `|∂_{k+1} f(x)| ≤ C R^{n-1}`, and `|∂_{j+1} ∂_{k+1} f(x)| ≤ C R^{n-2}` for
`R = euclidNorm3 (spatialProj4 x)`. -/
private structure Decay2Bound4 (R₀ : ℝ) (n : ℤ) (C : ℝ) (f : Vec4 → ℝ) : Prop where
  C_nonneg : 0 ≤ C
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) f (endCylinder4 R₀)
  val_le : ∀ x ∈ endCylinder4 R₀,
    |f x| ≤ C * (euclidNorm3 (spatialProj4 x)) ^ n
  d1_le : ∀ x ∈ endCylinder4 R₀, ∀ k : Fin 3,
    |pderiv4 k.succ f x| ≤ C * (euclidNorm3 (spatialProj4 x)) ^ (n - 1)
  d2_le : ∀ x ∈ endCylinder4 R₀, ∀ j k : Fin 3,
    |pderiv4 j.succ (pderiv4 k.succ f) x| ≤ C * (euclidNorm3 (spatialProj4 x)) ^ (n - 2)

private lemma Decay2Bound4.congr_on {R₀ : ℝ} {n : ℤ} {C : ℝ} {f g : Vec4 → ℝ}
    (hf : Decay2Bound4 R₀ n C f)
    (heq : ∀ x ∈ endCylinder4 R₀, g x = f x) :
    Decay2Bound4 R₀ n C g := by
  have hopen := isOpen_endCylinder4 R₀
  have h1 : ∀ y ∈ endCylinder4 R₀, ∀ k : Fin 3, pderiv4 k.succ g y = pderiv4 k.succ f y := by
    intro y hy k
    refine pderiv4_eq_of_eventuallyEq ?_ k.succ
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact heq z hz
  refine
    { C_nonneg := hf.C_nonneg
      smooth := hf.smooth.congr heq
      val_le := fun x hx => by rw [heq x hx]; exact hf.val_le x hx
      d1_le := fun x hx k => by rw [h1 x hx k]; exact hf.d1_le x hx k
      d2_le := fun x hx j k => by
        have h2 : pderiv4 j.succ (pderiv4 k.succ g) x = pderiv4 j.succ (pderiv4 k.succ f) x := by
          refine pderiv4_eq_of_eventuallyEq ?_ j.succ
          filter_upwards [hopen.mem_nhds hx] with z hz
          exact h1 z hz k
        rw [h2]
        exact hf.d2_le x hx j k }

private lemma zpow_le_const_mul_zpow_of_lt {R₀ R : ℝ} (hR₀ : 0 < R₀) (hlt : R₀ < R)
    {n n' : ℤ} (hnn : n ≤ n') :
    R ^ n ≤ R₀ ^ (n - n') * R ^ n' := by
  have hR : 0 < R := lt_trans hR₀ hlt
  have hratio : 1 ≤ R / R₀ := (one_le_div hR₀).mpr (le_of_lt hlt)
  have hd : 0 ≤ n' - n := sub_nonneg.mpr hnn
  have hz : (1 : ℝ) ≤ (R / R₀) ^ (n' - n) := one_le_zpow₀ hratio hd
  have hmul := mul_le_mul_of_nonneg_right hz (le_of_lt (zpow_pos hR n))
  rw [one_mul, div_zpow, div_eq_mul_inv, ← zpow_neg, neg_sub] at hmul
  calc R ^ n ≤ R ^ (n' - n) * R₀ ^ (n - n') * R ^ n := hmul
    _ = R₀ ^ (n - n') * (R ^ (n' - n) * R ^ n) := by ring
    _ = R₀ ^ (n - n') * R ^ n' := by
        rw [← zpow_add₀ (ne_of_gt hR), sub_add_cancel]

private lemma Decay2Bound4.mono_exp {R₀ : ℝ} (hR₀ : 0 < R₀) {n n' : ℤ} (hnn : n ≤ n')
    {C : ℝ} {f : Vec4 → ℝ} (hf : Decay2Bound4 R₀ n C f) :
    Decay2Bound4 R₀ n' (C * R₀ ^ (n - n')) f where
  C_nonneg := mul_nonneg hf.C_nonneg (le_of_lt (zpow_pos hR₀ _))
  smooth := hf.smooth
  val_le := fun x hx => by
    have hlt := endRadius_gt_of_mem hR₀ hx
    calc |f x| ≤ C * (euclidNorm3 (spatialProj4 x)) ^ n := hf.val_le x hx
      _ ≤ C * (R₀ ^ (n - n') * (euclidNorm3 (spatialProj4 x)) ^ n') :=
          mul_le_mul_of_nonneg_left (zpow_le_const_mul_zpow_of_lt hR₀ hlt hnn) hf.C_nonneg
      _ = (C * R₀ ^ (n - n')) * (euclidNorm3 (spatialProj4 x)) ^ n' := by ring
  d1_le := fun x hx k => by
    have hlt := endRadius_gt_of_mem hR₀ hx
    have hsub : (n - 1) - (n' - 1) = n - n' := by ring
    calc |pderiv4 k.succ f x| ≤ C * (euclidNorm3 (spatialProj4 x)) ^ (n - 1) := hf.d1_le x hx k
      _ ≤ C * (R₀ ^ ((n - 1) - (n' - 1)) * (euclidNorm3 (spatialProj4 x)) ^ (n' - 1)) :=
          mul_le_mul_of_nonneg_left
            (zpow_le_const_mul_zpow_of_lt hR₀ hlt (by omega)) hf.C_nonneg
      _ = (C * R₀ ^ (n - n')) * (euclidNorm3 (spatialProj4 x)) ^ (n' - 1) := by
          rw [hsub]; ring
  d2_le := fun x hx j k => by
    have hlt := endRadius_gt_of_mem hR₀ hx
    have hsub : (n - 2) - (n' - 2) = n - n' := by ring
    calc |pderiv4 j.succ (pderiv4 k.succ f) x|
        ≤ C * (euclidNorm3 (spatialProj4 x)) ^ (n - 2) := hf.d2_le x hx j k
      _ ≤ C * (R₀ ^ ((n - 2) - (n' - 2)) * (euclidNorm3 (spatialProj4 x)) ^ (n' - 2)) :=
          mul_le_mul_of_nonneg_left
            (zpow_le_const_mul_zpow_of_lt hR₀ hlt (by omega)) hf.C_nonneg
      _ = (C * R₀ ^ (n - n')) * (euclidNorm3 (spatialProj4 x)) ^ (n' - 2) := by
          rw [hsub]; ring

private lemma Decay2Bound4.differentiableAt {R₀ : ℝ} {n : ℤ} {C : ℝ} {f : Vec4 → ℝ}
    (hf : Decay2Bound4 R₀ n C f) {x : Vec4} (hx : x ∈ endCylinder4 R₀) :
    DifferentiableAt ℝ f x :=
  ((hf.smooth.contDiffAt ((isOpen_endCylinder4 R₀).mem_nhds hx)).of_le
    (by simp)).differentiableAt one_ne_zero

private lemma Decay2Bound4.differentiableAt_pderiv {R₀ : ℝ} {n : ℤ} {C : ℝ} {f : Vec4 → ℝ}
    (hf : Decay2Bound4 R₀ n C f) (k : Fin 3) {x : Vec4} (hx : x ∈ endCylinder4 R₀) :
    DifferentiableAt ℝ (pderiv4 k.succ f) x :=
  (((contDiffOn_pderiv4_top k.succ (isOpen_endCylinder4 R₀) hf.smooth).contDiffAt
    ((isOpen_endCylinder4 R₀).mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero

private lemma Decay2Bound4.const {R₀ : ℝ} (hR₀ : 0 < R₀) (c : ℝ) :
    Decay2Bound4 R₀ 0 |c| (fun _ => c) where
  C_nonneg := abs_nonneg c
  smooth := contDiffOn_const
  val_le := fun _ _ => by simp
  d1_le := fun x hx k => by
    have hR := endRadius_pos_of_mem hR₀ hx
    rw [pderiv4_const, abs_zero]
    exact mul_nonneg (abs_nonneg c) (le_of_lt (zpow_pos hR _))
  d2_le := fun x hx j k => by
    have hR := endRadius_pos_of_mem hR₀ hx
    have hfn : pderiv4 k.succ (fun _ : Vec4 => c) = fun _ => 0 := by
      ext z; exact pderiv4_const k.succ c z
    rw [hfn, pderiv4_const, abs_zero]
    exact mul_nonneg (abs_nonneg c) (le_of_lt (zpow_pos hR _))

private lemma Decay2Bound4.spatial_coord {R₀ : ℝ} (hR₀ : 0 < R₀) (i : Fin 3) :
    Decay2Bound4 R₀ 1 1 (fun x => x i.succ) where
  C_nonneg := by norm_num
  smooth := contDiffOn_coord4 i.succ _
  val_le := fun x _ => by
    rw [one_mul, zpow_one]
    exact abs_spatial_coord_le_endRadius x i
  d1_le := fun x _ k => by
    rw [pderiv4_coord, sub_self, zpow_zero, one_mul]
    split_ifs <;> norm_num
  d2_le := fun x hx j k => by
    have hR := endRadius_pos_of_mem hR₀ hx
    have hfn : pderiv4 k.succ (fun z : Vec4 => z i.succ) =
        fun _ => if i.succ = k.succ then (1 : ℝ) else 0 := by
      ext z; exact pderiv4_coord k.succ i.succ z
    rw [hfn, pderiv4_const, abs_zero, one_mul]
    exact le_of_lt (zpow_pos hR _)

private lemma Decay2Bound4.add {R₀ : ℝ} {n : ℤ} {C₁ C₂ : ℝ} {f₁ f₂ : Vec4 → ℝ}
    (h₁ : Decay2Bound4 R₀ n C₁ f₁) (h₂ : Decay2Bound4 R₀ n C₂ f₂) :
    Decay2Bound4 R₀ n (C₁ + C₂) (fun x => f₁ x + f₂ x) where
  C_nonneg := add_nonneg h₁.C_nonneg h₂.C_nonneg
  smooth := h₁.smooth.add h₂.smooth
  val_le := fun x hx => by
    calc |f₁ x + f₂ x| ≤ |f₁ x| + |f₂ x| := abs_add_le _ _
      _ ≤ C₁ * (euclidNorm3 (spatialProj4 x)) ^ n + C₂ * (euclidNorm3 (spatialProj4 x)) ^ n :=
          add_le_add (h₁.val_le x hx) (h₂.val_le x hx)
      _ = (C₁ + C₂) * (euclidNorm3 (spatialProj4 x)) ^ n := by ring
  d1_le := fun x hx k => by
    rw [pderiv4_add (h₁.differentiableAt hx) (h₂.differentiableAt hx) k.succ]
    calc |pderiv4 k.succ f₁ x + pderiv4 k.succ f₂ x|
        ≤ |pderiv4 k.succ f₁ x| + |pderiv4 k.succ f₂ x| := abs_add_le _ _
      _ ≤ C₁ * (euclidNorm3 (spatialProj4 x)) ^ (n - 1) +
            C₂ * (euclidNorm3 (spatialProj4 x)) ^ (n - 1) :=
          add_le_add (h₁.d1_le x hx k) (h₂.d1_le x hx k)
      _ = (C₁ + C₂) * (euclidNorm3 (spatialProj4 x)) ^ (n - 1) := by ring
  d2_le := fun x hx j k => by
    have hopen := isOpen_endCylinder4 R₀
    have hev : pderiv4 k.succ (fun z => f₁ z + f₂ z) =ᶠ[nhds x]
        fun z => pderiv4 k.succ f₁ z + pderiv4 k.succ f₂ z := by
      filter_upwards [hopen.mem_nhds hx] with z hz
      exact pderiv4_add (h₁.differentiableAt hz) (h₂.differentiableAt hz) k.succ
    rw [pderiv4_eq_of_eventuallyEq hev j.succ,
        pderiv4_add (h₁.differentiableAt_pderiv k hx) (h₂.differentiableAt_pderiv k hx) j.succ]
    calc |pderiv4 j.succ (pderiv4 k.succ f₁) x + pderiv4 j.succ (pderiv4 k.succ f₂) x|
        ≤ |pderiv4 j.succ (pderiv4 k.succ f₁) x| +
            |pderiv4 j.succ (pderiv4 k.succ f₂) x| := abs_add_le _ _
      _ ≤ C₁ * (euclidNorm3 (spatialProj4 x)) ^ (n - 2) +
            C₂ * (euclidNorm3 (spatialProj4 x)) ^ (n - 2) :=
          add_le_add (h₁.d2_le x hx j k) (h₂.d2_le x hx j k)
      _ = (C₁ + C₂) * (euclidNorm3 (spatialProj4 x)) ^ (n - 2) := by ring

private lemma Decay2Bound4.neg {R₀ : ℝ} {n : ℤ} {C : ℝ} {f : Vec4 → ℝ}
    (hf : Decay2Bound4 R₀ n C f) :
    Decay2Bound4 R₀ n C (fun x => -f x) where
  C_nonneg := hf.C_nonneg
  smooth := hf.smooth.neg
  val_le := fun x hx => by rw [abs_neg]; exact hf.val_le x hx
  d1_le := fun x hx k => by rw [pderiv4_neg, abs_neg]; exact hf.d1_le x hx k
  d2_le := fun x hx j k => by
    have hfn : pderiv4 k.succ (fun z => -f z) = fun z => -pderiv4 k.succ f z := by
      ext z; exact pderiv4_neg k.succ
    rw [hfn, pderiv4_neg, abs_neg]
    exact hf.d2_le x hx j k

private lemma Decay2Bound4.sub {R₀ : ℝ} {n : ℤ} {C₁ C₂ : ℝ} {f₁ f₂ : Vec4 → ℝ}
    (h₁ : Decay2Bound4 R₀ n C₁ f₁) (h₂ : Decay2Bound4 R₀ n C₂ f₂) :
    Decay2Bound4 R₀ n (C₁ + C₂) (fun x => f₁ x - f₂ x) :=
  (h₁.add h₂.neg).congr_on fun _ _ => sub_eq_add_neg _ _

private lemma Decay2Bound4.mul {R₀ : ℝ} (hR₀ : 0 < R₀) {m n : ℤ} {C₁ C₂ : ℝ}
    {f₁ f₂ : Vec4 → ℝ}
    (h₁ : Decay2Bound4 R₀ m C₁ f₁) (h₂ : Decay2Bound4 R₀ n C₂ f₂) :
    Decay2Bound4 R₀ (m + n) (4 * C₁ * C₂) (fun x => f₁ x * f₂ x) where
  C_nonneg := mul_nonneg (mul_nonneg (by norm_num) h₁.C_nonneg) h₂.C_nonneg
  smooth := h₁.smooth.mul h₂.smooth
  val_le := fun x hx => by
    let R := euclidNorm3 (spatialProj4 x)
    have hR : 0 < R := endRadius_pos_of_mem hR₀ hx
    have hR_ne : R ≠ 0 := ne_of_gt hR
    have hprod : |f₁ x| * |f₂ x| ≤ (C₁ * R ^ m) * (C₂ * R ^ n) :=
      mul_le_mul (h₁.val_le x hx) (h₂.val_le x hx) (abs_nonneg _)
        (mul_nonneg h₁.C_nonneg (le_of_lt (zpow_pos hR m)))
    rw [abs_mul]
    calc |f₁ x| * |f₂ x| ≤ (C₁ * R ^ m) * (C₂ * R ^ n) := hprod
      _ = (C₁ * C₂) * R ^ (m + n) := by
          rw [show (C₁ * R ^ m) * (C₂ * R ^ n) = (C₁ * C₂) * (R ^ m * R ^ n) by ring,
              ← zpow_add₀ hR_ne]
      _ ≤ (4 * C₁ * C₂) * R ^ (m + n) := by
          have hc : C₁ * C₂ ≤ 4 * C₁ * C₂ := by nlinarith [h₁.C_nonneg, h₂.C_nonneg]
          exact mul_le_mul_of_nonneg_right hc (le_of_lt (zpow_pos hR _))
  d1_le := fun x hx k => by
    let R := euclidNorm3 (spatialProj4 x)
    have hR : 0 < R := endRadius_pos_of_mem hR₀ hx
    have hR_ne : R ≠ 0 := ne_of_gt hR
    rw [pderiv4_mul (h₁.differentiableAt hx) (h₂.differentiableAt hx) k.succ]
    have ht1 : |pderiv4 k.succ f₁ x * f₂ x| ≤ (C₁ * C₂) * R ^ (m + n - 1) := by
      rw [abs_mul]
      calc |pderiv4 k.succ f₁ x| * |f₂ x|
          ≤ (C₁ * R ^ (m - 1)) * (C₂ * R ^ n) :=
            mul_le_mul (h₁.d1_le x hx k) (h₂.val_le x hx) (abs_nonneg _)
              (mul_nonneg h₁.C_nonneg (le_of_lt (zpow_pos hR _)))
        _ = (C₁ * C₂) * (R ^ (m - 1) * R ^ n) := by ring
        _ = (C₁ * C₂) * R ^ (m + n - 1) := by
            rw [← zpow_add₀ hR_ne, show m - 1 + n = m + n - 1 by ring]
    have ht2 : |f₁ x * pderiv4 k.succ f₂ x| ≤ (C₁ * C₂) * R ^ (m + n - 1) := by
      rw [abs_mul]
      calc |f₁ x| * |pderiv4 k.succ f₂ x|
          ≤ (C₁ * R ^ m) * (C₂ * R ^ (n - 1)) :=
            mul_le_mul (h₁.val_le x hx) (h₂.d1_le x hx k) (abs_nonneg _)
              (mul_nonneg h₁.C_nonneg (le_of_lt (zpow_pos hR _)))
        _ = (C₁ * C₂) * (R ^ m * R ^ (n - 1)) := by ring
        _ = (C₁ * C₂) * R ^ (m + n - 1) := by
            rw [← zpow_add₀ hR_ne, show m + (n - 1) = m + n - 1 by ring]
    calc |pderiv4 k.succ f₁ x * f₂ x + f₁ x * pderiv4 k.succ f₂ x|
        ≤ |pderiv4 k.succ f₁ x * f₂ x| + |f₁ x * pderiv4 k.succ f₂ x| := abs_add_le _ _
      _ ≤ (2 * C₁ * C₂) * R ^ (m + n - 1) := by linarith
      _ ≤ (4 * C₁ * C₂) * R ^ (m + n - 1) := by
          have hc : 2 * C₁ * C₂ ≤ 4 * C₁ * C₂ := by nlinarith [h₁.C_nonneg, h₂.C_nonneg]
          exact mul_le_mul_of_nonneg_right hc (le_of_lt (zpow_pos hR _))
  d2_le := fun x hx j k => by
    let R := euclidNorm3 (spatialProj4 x)
    have hR : 0 < R := endRadius_pos_of_mem hR₀ hx
    have hR_ne : R ≠ 0 := ne_of_gt hR
    have hopen := isOpen_endCylinder4 R₀
    have hev : pderiv4 k.succ (fun z => f₁ z * f₂ z) =ᶠ[nhds x]
        fun z => pderiv4 k.succ f₁ z * f₂ z + f₁ z * pderiv4 k.succ f₂ z := by
      filter_upwards [hopen.mem_nhds hx] with z hz
      exact pderiv4_mul (h₁.differentiableAt hz) (h₂.differentiableAt hz) k.succ
    rw [pderiv4_eq_of_eventuallyEq hev j.succ,
        pderiv4_add ((h₁.differentiableAt_pderiv k hx).fun_mul (h₂.differentiableAt hx))
          ((h₁.differentiableAt hx).fun_mul (h₂.differentiableAt_pderiv k hx)) j.succ,
        pderiv4_mul (h₁.differentiableAt_pderiv k hx) (h₂.differentiableAt hx) j.succ,
        pderiv4_mul (h₁.differentiableAt hx) (h₂.differentiableAt_pderiv k hx) j.succ]
    have ht1 : |pderiv4 j.succ (pderiv4 k.succ f₁) x * f₂ x| ≤ (C₁ * C₂) * R ^ (m + n - 2) := by
      rw [abs_mul]
      calc |pderiv4 j.succ (pderiv4 k.succ f₁) x| * |f₂ x|
          ≤ (C₁ * R ^ (m - 2)) * (C₂ * R ^ n) :=
            mul_le_mul (h₁.d2_le x hx j k) (h₂.val_le x hx) (abs_nonneg _)
              (mul_nonneg h₁.C_nonneg (le_of_lt (zpow_pos hR _)))
        _ = (C₁ * C₂) * R ^ (m + n - 2) := by
            rw [show (C₁ * R ^ (m - 2)) * (C₂ * R ^ n) = (C₁ * C₂) * (R ^ (m - 2) * R ^ n) by ring,
                ← zpow_add₀ hR_ne, show m - 2 + n = m + n - 2 by ring]
    have ht2 : |pderiv4 k.succ f₁ x * pderiv4 j.succ f₂ x| ≤ (C₁ * C₂) * R ^ (m + n - 2) := by
      rw [abs_mul]
      calc |pderiv4 k.succ f₁ x| * |pderiv4 j.succ f₂ x|
          ≤ (C₁ * R ^ (m - 1)) * (C₂ * R ^ (n - 1)) :=
            mul_le_mul (h₁.d1_le x hx k) (h₂.d1_le x hx j) (abs_nonneg _)
              (mul_nonneg h₁.C_nonneg (le_of_lt (zpow_pos hR _)))
        _ = (C₁ * C₂) * R ^ (m + n - 2) := by
            rw [show (C₁ * R ^ (m - 1)) * (C₂ * R ^ (n - 1)) =
                  (C₁ * C₂) * (R ^ (m - 1) * R ^ (n - 1)) by ring,
                ← zpow_add₀ hR_ne, show m - 1 + (n - 1) = m + n - 2 by ring]
    have ht3 : |pderiv4 j.succ f₁ x * pderiv4 k.succ f₂ x| ≤ (C₁ * C₂) * R ^ (m + n - 2) := by
      rw [abs_mul]
      calc |pderiv4 j.succ f₁ x| * |pderiv4 k.succ f₂ x|
          ≤ (C₁ * R ^ (m - 1)) * (C₂ * R ^ (n - 1)) :=
            mul_le_mul (h₁.d1_le x hx j) (h₂.d1_le x hx k) (abs_nonneg _)
              (mul_nonneg h₁.C_nonneg (le_of_lt (zpow_pos hR _)))
        _ = (C₁ * C₂) * R ^ (m + n - 2) := by
            rw [show (C₁ * R ^ (m - 1)) * (C₂ * R ^ (n - 1)) =
                  (C₁ * C₂) * (R ^ (m - 1) * R ^ (n - 1)) by ring,
                ← zpow_add₀ hR_ne, show m - 1 + (n - 1) = m + n - 2 by ring]
    have ht4 : |f₁ x * pderiv4 j.succ (pderiv4 k.succ f₂) x| ≤ (C₁ * C₂) * R ^ (m + n - 2) := by
      rw [abs_mul]
      calc |f₁ x| * |pderiv4 j.succ (pderiv4 k.succ f₂) x|
          ≤ (C₁ * R ^ m) * (C₂ * R ^ (n - 2)) :=
            mul_le_mul (h₁.val_le x hx) (h₂.d2_le x hx j k) (abs_nonneg _)
              (mul_nonneg h₁.C_nonneg (le_of_lt (zpow_pos hR _)))
        _ = (C₁ * C₂) * R ^ (m + n - 2) := by
            rw [show (C₁ * R ^ m) * (C₂ * R ^ (n - 2)) = (C₁ * C₂) * (R ^ m * R ^ (n - 2)) by ring,
                ← zpow_add₀ hR_ne, show m + (n - 2) = m + n - 2 by ring]
    have habs :
        |(pderiv4 j.succ (pderiv4 k.succ f₁) x * f₂ x +
            pderiv4 k.succ f₁ x * pderiv4 j.succ f₂ x) +
          (pderiv4 j.succ f₁ x * pderiv4 k.succ f₂ x +
            f₁ x * pderiv4 j.succ (pderiv4 k.succ f₂) x)| ≤
        |pderiv4 j.succ (pderiv4 k.succ f₁) x * f₂ x| +
        |pderiv4 k.succ f₁ x * pderiv4 j.succ f₂ x| +
        |pderiv4 j.succ f₁ x * pderiv4 k.succ f₂ x| +
        |f₁ x * pderiv4 j.succ (pderiv4 k.succ f₂) x| := by
      have h12 := abs_add_le
        (pderiv4 j.succ (pderiv4 k.succ f₁) x * f₂ x + pderiv4 k.succ f₁ x * pderiv4 j.succ f₂ x)
        (pderiv4 j.succ f₁ x * pderiv4 k.succ f₂ x + f₁ x * pderiv4 j.succ (pderiv4 k.succ f₂) x)
      have ha := abs_add_le (pderiv4 j.succ (pderiv4 k.succ f₁) x * f₂ x)
        (pderiv4 k.succ f₁ x * pderiv4 j.succ f₂ x)
      have hb := abs_add_le (pderiv4 j.succ f₁ x * pderiv4 k.succ f₂ x)
        (f₁ x * pderiv4 j.succ (pderiv4 k.succ f₂) x)
      linarith
    linarith [habs, ht1, ht2, ht3, ht4]

private lemma Decay2Bound4.inv_of_pos_lower {R₀ : ℝ} (hR₀ : 0 < R₀) {m : ℤ} {C c₀ : ℝ}
    (hc₀ : 0 < c₀) {f : Vec4 → ℝ} (hf : Decay2Bound4 R₀ m C f)
    (hlow : ∀ x ∈ endCylinder4 R₀, c₀ * (euclidNorm3 (spatialProj4 x)) ^ m ≤ f x) :
    Decay2Bound4 R₀ (-m) (c₀⁻¹ + C / c₀ ^ 2 + 2 * C ^ 2 / c₀ ^ 3) (fun x => (f x)⁻¹) := by
  have hpos_f : ∀ x ∈ endCylinder4 R₀, 0 < f x := fun x hx =>
    lt_of_lt_of_le (mul_pos hc₀ (zpow_pos (endRadius_pos_of_mem hR₀ hx) m)) (hlow x hx)
  have hne_f : ∀ x ∈ endCylinder4 R₀, f x ≠ 0 := fun x hx => ne_of_gt (hpos_f x hx)
  have hd1_eq : ∀ x ∈ endCylinder4 R₀, ∀ k : Fin 3,
      pderiv4 k.succ (fun z => (f z)⁻¹) x = -pderiv4 k.succ f x / (f x) ^ 2 := by
    intro x hx k
    have hfn : (fun z => (f z)⁻¹) = fun z => (1 : ℝ) / f z := by
      ext z; exact (one_div (f z)).symm
    rw [hfn, pderiv4_div (differentiableAt_const 1) (hf.differentiableAt hx) (hne_f x hx) k.succ,
        pderiv4_const]
    ring
  have hC_tot : 0 ≤ c₀⁻¹ + C / c₀ ^ 2 + 2 * C ^ 2 / c₀ ^ 3 :=
    add_nonneg (add_nonneg (inv_nonneg.mpr (le_of_lt hc₀))
      (div_nonneg hf.C_nonneg (sq_nonneg c₀)))
      (div_nonneg (by positivity) (pow_nonneg (le_of_lt hc₀) 3))
  refine
    { C_nonneg := hC_tot
      smooth := hf.smooth.inv hne_f
      val_le := fun x hx => by
        let R := euclidNorm3 (spatialProj4 x)
        have hR : 0 < R := endRadius_pos_of_mem hR₀ hx
        have hl := hlow x hx
        have hcl_pos : 0 < c₀ * R ^ m := mul_pos hc₀ (zpow_pos hR m)
        rw [abs_of_pos (inv_pos.mpr (hpos_f x hx))]
        have hinv_le : (f x)⁻¹ ≤ (c₀ * R ^ m)⁻¹ :=
          (inv_le_inv₀ (hpos_f x hx) hcl_pos).mpr hl
        have hrw : (c₀ * R ^ m)⁻¹ = c₀⁻¹ * R ^ (-m) := by
          rw [mul_inv, zpow_neg]
        rw [hrw] at hinv_le
        have hextra : c₀⁻¹ ≤ c₀⁻¹ + C / c₀ ^ 2 + 2 * C ^ 2 / c₀ ^ 3 := by
          have h1 : 0 ≤ C / c₀ ^ 2 := div_nonneg hf.C_nonneg (sq_nonneg c₀)
          have h2 : 0 ≤ 2 * C ^ 2 / c₀ ^ 3 :=
            div_nonneg (by positivity) (pow_nonneg (le_of_lt hc₀) 3)
          linarith
        exact le_trans hinv_le (mul_le_mul_of_nonneg_right hextra (le_of_lt (zpow_pos hR _)))
      d1_le := fun x hx k => by
        let R := euclidNorm3 (spatialProj4 x)
        have hR : 0 < R := endRadius_pos_of_mem hR₀ hx
        have hR_ne : R ≠ 0 := ne_of_gt hR
        rw [hd1_eq x hx k, abs_div, abs_neg, abs_sq]
        have hden : (c₀ * R ^ m) ^ 2 ≤ (f x) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt (mul_pos hc₀ (zpow_pos hR m))) (hlow x hx) 2
        have hden_pos : 0 < (c₀ * R ^ m) ^ 2 := sq_pos_of_pos (mul_pos hc₀ (zpow_pos hR m))
        calc |pderiv4 k.succ f x| / (f x) ^ 2
            ≤ (C * R ^ (m - 1)) / (c₀ * R ^ m) ^ 2 :=
              div_le_div₀ (mul_nonneg hf.C_nonneg (le_of_lt (zpow_pos hR _)))
                (hf.d1_le x hx k) hden_pos hden
          _ = (C / c₀ ^ 2) * R ^ (-m - 1) := by
              have hsq : (c₀ * R ^ m) ^ 2 = c₀ ^ 2 * (R ^ m * R ^ m) := by ring
              rw [hsq, ← zpow_add₀ hR_ne, div_eq_mul_inv, mul_inv, ← zpow_neg]
              have hexp : R ^ (m - 1) * R ^ (-(m + m)) = R ^ (-m - 1) := by
                rw [← zpow_add₀ hR_ne]; congr 1; ring
              calc C * R ^ (m - 1) * ((c₀ ^ 2)⁻¹ * R ^ (-(m + m)))
                  = (C * (c₀ ^ 2)⁻¹) * (R ^ (m - 1) * R ^ (-(m + m))) := by ring
                _ = (C / c₀ ^ 2) * R ^ (-m - 1) := by rw [hexp, div_eq_mul_inv]
          _ ≤ (c₀⁻¹ + C / c₀ ^ 2 + 2 * C ^ 2 / c₀ ^ 3) * R ^ (-m - 1) := by
              have hextra : C / c₀ ^ 2 ≤ c₀⁻¹ + C / c₀ ^ 2 + 2 * C ^ 2 / c₀ ^ 3 := by
                have h1 : 0 ≤ c₀⁻¹ := inv_nonneg.mpr (le_of_lt hc₀)
                have h2 : 0 ≤ 2 * C ^ 2 / c₀ ^ 3 :=
                  div_nonneg (by positivity) (pow_nonneg (le_of_lt hc₀) 3)
                linarith
              exact mul_le_mul_of_nonneg_right hextra (le_of_lt (zpow_pos hR _))
      d2_le := fun x hx j k => by
        let R := euclidNorm3 (spatialProj4 x)
        have hR : 0 < R := endRadius_pos_of_mem hR₀ hx
        have hR_ne : R ≠ 0 := ne_of_gt hR
        have hopen := isOpen_endCylinder4 R₀
        have hev : pderiv4 k.succ (fun z => (f z)⁻¹) =ᶠ[nhds x]
            fun z => -pderiv4 k.succ f z / (f z) ^ 2 := by
          filter_upwards [hopen.mem_nhds hx] with z hz
          exact hd1_eq z hz k
        have hnum_d : DifferentiableAt ℝ (fun z => -pderiv4 k.succ f z) x :=
          (hf.differentiableAt_pderiv k hx).neg
        have hden_d : DifferentiableAt ℝ (fun z => (f z) ^ 2) x :=
          ((hf.differentiableAt hx).hasFDerivAt.pow 2).differentiableAt
        have hfx_ne := hne_f x hx
        have hf2_ne : (f x) ^ 2 ≠ 0 := pow_ne_zero 2 hfx_ne
        rw [pderiv4_eq_of_eventuallyEq hev j.succ,
            pderiv4_div hnum_d hden_d hf2_ne j.succ,
            pderiv4_neg, pderiv4_pow (hf.differentiableAt hx) 2 j.succ]
        have halg :
            (-pderiv4 j.succ (pderiv4 k.succ f) x * (f x) ^ 2 -
              -pderiv4 k.succ f x * ((2 : ℕ) * (f x) ^ (2 - 1) * pderiv4 j.succ f x)) /
              ((f x) ^ 2) ^ 2 =
            -(pderiv4 j.succ (pderiv4 k.succ f) x / (f x) ^ 2) +
              (2 * (pderiv4 k.succ f x * pderiv4 j.succ f x)) / (f x) ^ 3 := by
          norm_num
          field_simp [hfx_ne]
        rw [halg]
        have hcl_pos : 0 < c₀ * R ^ m := mul_pos hc₀ (zpow_pos hR m)
        have hden2 : (c₀ * R ^ m) ^ 2 ≤ (f x) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt hcl_pos) (hlow x hx) 2
        have hden3 : (c₀ * R ^ m) ^ 3 ≤ (f x) ^ 3 :=
          pow_le_pow_left₀ (le_of_lt hcl_pos) (hlow x hx) 3
        have ht1 : |-(pderiv4 j.succ (pderiv4 k.succ f) x / (f x) ^ 2)| ≤
            (C / c₀ ^ 2) * R ^ (-m - 2) := by
          rw [abs_neg, abs_div, abs_sq]
          calc |pderiv4 j.succ (pderiv4 k.succ f) x| / (f x) ^ 2
              ≤ (C * R ^ (m - 2)) / (c₀ * R ^ m) ^ 2 :=
                div_le_div₀ (mul_nonneg hf.C_nonneg (le_of_lt (zpow_pos hR _)))
                  (hf.d2_le x hx j k) (pow_pos hcl_pos 2) hden2
            _ = (C / c₀ ^ 2) * R ^ (-m - 2) := by
                have hsq : (c₀ * R ^ m) ^ 2 = c₀ ^ 2 * (R ^ m * R ^ m) := by ring
                rw [hsq, ← zpow_add₀ hR_ne, div_eq_mul_inv, mul_inv, ← zpow_neg]
                have hexp : R ^ (m - 2) * R ^ (-(m + m)) = R ^ (-m - 2) := by
                  rw [← zpow_add₀ hR_ne]; congr 1; ring
                calc C * R ^ (m - 2) * ((c₀ ^ 2)⁻¹ * R ^ (-(m + m)))
                    = (C * (c₀ ^ 2)⁻¹) * (R ^ (m - 2) * R ^ (-(m + m))) := by ring
                  _ = (C / c₀ ^ 2) * R ^ (-m - 2) := by rw [hexp, div_eq_mul_inv]
        have ht2 : |(2 * (pderiv4 k.succ f x * pderiv4 j.succ f x)) / (f x) ^ 3| ≤
            (2 * C ^ 2 / c₀ ^ 3) * R ^ (-m - 2) := by
          rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos (pow_pos (hpos_f x hx) 3)]
          have hnum : 2 * (|pderiv4 k.succ f x| * |pderiv4 j.succ f x|) ≤
              2 * ((C * R ^ (m - 1)) * (C * R ^ (m - 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul (hf.d1_le x hx k) (hf.d1_le x hx j) (abs_nonneg _)
              (mul_nonneg hf.C_nonneg (le_of_lt (zpow_pos hR _)))
          calc 2 * (|pderiv4 k.succ f x| * |pderiv4 j.succ f x|) / (f x) ^ 3
              ≤ (2 * ((C * R ^ (m - 1)) * (C * R ^ (m - 1)))) / (c₀ * R ^ m) ^ 3 :=
                div_le_div₀
                  (mul_nonneg (by norm_num)
                    (mul_nonneg (mul_nonneg hf.C_nonneg (le_of_lt (zpow_pos hR _)))
                      (mul_nonneg hf.C_nonneg (le_of_lt (zpow_pos hR _)))))
                  hnum (pow_pos hcl_pos 3) hden3
            _ = (2 * C ^ 2 / c₀ ^ 3) * R ^ (-m - 2) := by
                have hcb : (c₀ * R ^ m) ^ 3 = c₀ ^ 3 * (R ^ m * (R ^ m * R ^ m)) := by ring
                rw [hcb, ← zpow_add₀ hR_ne, ← zpow_add₀ hR_ne, div_eq_mul_inv, mul_inv, ← zpow_neg]
                have hexp : R ^ (m - 1) * (R ^ (m - 1) * R ^ (-(m + (m + m)))) = R ^ (-m - 2) := by
                  rw [← zpow_add₀ hR_ne, ← zpow_add₀ hR_ne]; congr 1; ring
                calc 2 * (C * R ^ (m - 1) * (C * R ^ (m - 1))) *
                        ((c₀ ^ 3)⁻¹ * R ^ (-(m + (m + m))))
                    = (2 * C ^ 2 * (c₀ ^ 3)⁻¹) *
                        (R ^ (m - 1) * (R ^ (m - 1) * R ^ (-(m + (m + m))))) := by ring
                  _ = (2 * C ^ 2 / c₀ ^ 3) * R ^ (-m - 2) := by rw [hexp, div_eq_mul_inv]
        have habs := abs_add_le (-(pderiv4 j.succ (pderiv4 k.succ f) x / (f x) ^ 2))
          ((2 * (pderiv4 k.succ f x * pderiv4 j.succ f x)) / (f x) ^ 3)
        have hc0_nn : 0 ≤ c₀⁻¹ * R ^ (-m - 2) :=
          mul_nonneg (inv_nonneg.mpr (le_of_lt hc₀)) (le_of_lt (zpow_pos hR _))
        linarith [habs, ht1, ht2, hc0_nn] }

/-! ### 2. `O₂(R¹)` radial bound for `kerrSchildRadius4` and logarithmic stationary time-shift -/

private lemma exteriorBall_twoM_sub_extremalKerrExterior3 {M : ℝ} (hM : 0 < M) :
    exteriorBall3 (2 * M) ⊆ extremalKerrExterior3 M := by
  intro q hq
  have hsq : (2 * M) ^ 2 < euclidNormSq3 q := hq
  have hsum : euclidNormSq3 q = (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 := by
    unfold euclidNormSq3
    simp only [Fin.sum_univ_three]
  rw [hsum] at hsq
  change (1 : ℝ) < ((q 0) ^ 2 + (q 1) ^ 2) / (2 * M ^ 2) + (q 2) ^ 2 / M ^ 2
  have h2M2 : (0 : ℝ) < 2 * M ^ 2 := by positivity
  have hrhs :
      (((q 0) ^ 2 + (q 1) ^ 2) / (2 * M ^ 2) + (q 2) ^ 2 / M ^ 2) * (2 * M ^ 2) =
        (q 0) ^ 2 + (q 1) ^ 2 + 2 * (q 2) ^ 2 := by
    field_simp [ne_of_gt hM]
  nlinarith [sq_nonneg (q 2)]

private lemma endCylinder_twoM_sub_kerrSchildRegDomain4 {M a : ℝ}
    (hM : 0 < M) (ha : |a| = M) :
    endCylinder4 (2 * M) ⊆ kerrSchildRegDomain4 a := by
  intro x hx
  have hq_ext : spatialProj4 x ∈ extremalKerrExterior3 M :=
    exteriorBall_twoM_sub_extremalKerrExterior3 hM hx
  have hq_amb : spatialProj4 x ∈ extremalKerrAmbient3 M := by
    change (1 : ℝ) < _ at hq_ext
    change (3 / 4 : ℝ) < _
    linarith
  exact (extremalKerrAmbient_sub_kerrSchildRegDomain4 hM ha hq_amb).1

private lemma kerrSchildRadius4_bounds_on_end {M a : ℝ}
    (hM : 0 < M) (ha : |a| = M) {x : Vec4} (hx : x ∈ endCylinder4 (2 * M)) :
    let R := euclidNorm3 (spatialProj4 x)
    let r := kerrSchildRadius4 a x
    (1 / 2 : ℝ) * R < r ∧ r ≤ R ∧ 0 ≤ R ^ 2 - r ^ 2 ∧ R ^ 2 - r ^ 2 ≤ M ^ 2 := by
  intro R r
  have ha2 : a ^ 2 = M ^ 2 := by rw [← sq_abs, ha]
  have h2M : 0 < 2 * M := by positivity
  have hR_gt : 2 * M < R := endRadius_gt_of_mem h2M hx
  have hR_pos : 0 < R := lt_trans h2M hR_gt
  have hx_reg : x ∈ kerrSchildRegDomain4 a :=
    endCylinder_twoM_sub_kerrSchildRegDomain4 hM ha hx
  have hr_pos : 0 < r := kerrSchildRadius4_pos hx_reg
  have hF := kerrSchildRadius4_ellipsoid_eq a x (le_of_lt hx_reg.2)
  dsimp only at hF
  have hR2 : R ^ 2 = (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
    dsimp only [R]
    rw [sq_euclidNorm3]
    unfold euclidNormSq3 spatialProj4
    simp only [Fin.sum_univ_three]
    rfl
  have hx3_le : (x 3) ^ 2 ≤ r ^ 2 := by
    have hra : 0 < r ^ 2 + a ^ 2 := by positivity
    have h1 : (r ^ 2 + a ^ 2) * (x 3) ^ 2 ≤ r ^ 2 * (r ^ 2 + a ^ 2) := by
      dsimp only [r] at hF ⊢
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    nlinarith
  have hdiff_eq : r ^ 2 * (R ^ 2 - r ^ 2) = M ^ 2 * (r ^ 2 - (x 3) ^ 2) := by
    rw [hR2, ← ha2]
    dsimp only [r] at hF ⊢
    linarith
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  have hdiff_nn : 0 ≤ R ^ 2 - r ^ 2 := by
    have hrhs : 0 ≤ M ^ 2 * (r ^ 2 - (x 3) ^ 2) := mul_nonneg (sq_nonneg M) (by linarith)
    rw [← hdiff_eq] at hrhs
    exact nonneg_of_mul_nonneg_right hrhs hr2_pos
  have hdiff_le : R ^ 2 - r ^ 2 ≤ M ^ 2 := by
    have hrhs : r ^ 2 * (R ^ 2 - r ^ 2) ≤ r ^ 2 * M ^ 2 := by
      rw [hdiff_eq]; nlinarith [sq_nonneg (x 3)]
    nlinarith
  have hr_le_R : r ≤ R := by nlinarith
  have hhalf_lt : (1 / 2 : ℝ) * R < r := by
    have h4M2 : 4 * M ^ 2 < R ^ 2 := by nlinarith
    have hr2_gt : ((1 / 2 : ℝ) * R) ^ 2 < r ^ 2 := by nlinarith
    nlinarith
  exact ⟨hhalf_lt, hr_le_R, hdiff_nn, hdiff_le⟩

private lemma decay2_kerrSchildRadius4 {M a : ℝ} (hM : 0 < M) (ha : |a| = M) :
    Decay2Bound4 (2 * M) 1 133120 (kerrSchildRadius4 a) := by
  have ha2 : a ^ 2 = M ^ 2 := by rw [← sq_abs, ha]
  have h2M : 0 < 2 * M := by positivity
  have hsub_reg := endCylinder_twoM_sub_kerrSchildRegDomain4 hM ha
  have hr_cd : ContDiffOn ℝ (⊤ : ℕ∞) (kerrSchildRadius4 a) (endCylinder4 (2 * M)) :=
    (contDiffOn_kerrSchildRadius4 a).mono hsub_reg
  have hd1_raw : ∀ x ∈ endCylinder4 (2 * M), ∀ k : Fin 3,
      |pderiv4 k.succ (kerrSchildRadius4 a) x| ≤ 32 := by
    intro x hx k
    let R := euclidNorm3 (spatialProj4 x)
    let r := kerrSchildRadius4 a x
    let D := r ^ 4 + a ^ 2 * (x 3) ^ 2
    have hR_gt : 2 * M < R := endRadius_gt_of_mem h2M hx
    have hR_pos : 0 < R := lt_trans h2M hR_gt
    rcases kerrSchildRadius4_bounds_on_end hM ha hx with ⟨hr_gt, hr_le, _, _⟩
    have hr_pos : 0 < r := lt_trans (by positivity) hr_gt
    have hD_low : R ^ 4 / 16 ≤ D := by
      have hr4 : ((1 / 2 : ℝ) * R) ^ 4 ≤ r ^ 4 :=
        pow_le_pow_left₀ (by positivity) (le_of_lt hr_gt) 4
      dsimp only [D]
      have hnn : 0 ≤ a ^ 2 * (x 3) ^ 2 := by positivity
      linarith [show ((1 / 2 : ℝ) * R) ^ 4 = R ^ 4 / 16 by ring]
    have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_low
    rcases pderiv4_kerrSchildRadius4 (hsub_reg hx) with ⟨_, hp1, hp2, hp3⟩
    have ha2_le : a ^ 2 ≤ R ^ 2 := by rw [ha2]; nlinarith
    fin_cases k
    · change |pderiv4 1 (kerrSchildRadius4 a) x| ≤ 32
      rw [hp1, abs_div, abs_mul, abs_of_pos (pow_pos hr_pos 3), abs_of_pos hD_pos]
      have hnum : r ^ 3 * |x 1| ≤ R ^ 4 := by
        calc r ^ 3 * |x 1| ≤ R ^ 3 * R :=
              mul_le_mul (pow_le_pow_left₀ (le_of_lt hr_pos) hr_le 3)
                (abs_spatial_coord_le_endRadius x 0) (abs_nonneg _) (by positivity)
          _ = R ^ 4 := by ring
      have h16 : R ^ 4 / (R ^ 4 / 16) = 16 := by field_simp [ne_of_gt hR_pos]
      have hdiv := div_le_div₀ (by positivity) hnum (by positivity : 0 < R ^ 4 / 16) hD_low
      linarith
    · change |pderiv4 2 (kerrSchildRadius4 a) x| ≤ 32
      rw [hp2, abs_div, abs_mul, abs_of_pos (pow_pos hr_pos 3), abs_of_pos hD_pos]
      have hnum : r ^ 3 * |x 2| ≤ R ^ 4 := by
        calc r ^ 3 * |x 2| ≤ R ^ 3 * R :=
              mul_le_mul (pow_le_pow_left₀ (le_of_lt hr_pos) hr_le 3)
                (abs_spatial_coord_le_endRadius x 1) (abs_nonneg _) (by positivity)
          _ = R ^ 4 := by ring
      have h16 : R ^ 4 / (R ^ 4 / 16) = 16 := by field_simp [ne_of_gt hR_pos]
      have hdiv := div_le_div₀ (by positivity) hnum (by positivity : 0 < R ^ 4 / 16) hD_low
      linarith
    · change |pderiv4 3 (kerrSchildRadius4 a) x| ≤ 32
      rw [hp3, abs_div, abs_mul, abs_mul, abs_of_pos hr_pos,
          abs_of_pos (by positivity : 0 < r ^ 2 + a ^ 2), abs_of_pos hD_pos]
      have hra_le : r ^ 2 + a ^ 2 ≤ 2 * R ^ 2 := by nlinarith
      have hnum : r * (r ^ 2 + a ^ 2) * |x 3| ≤ 2 * R ^ 4 := by
        calc r * (r ^ 2 + a ^ 2) * |x 3| ≤ (R * (2 * R ^ 2)) * R :=
              mul_le_mul (mul_le_mul hr_le hra_le (by positivity) (le_of_lt hR_pos))
                (abs_spatial_coord_le_endRadius x 2) (abs_nonneg _) (by positivity)
          _ = 2 * R ^ 4 := by ring
      have h32 : (2 * R ^ 4) / (R ^ 4 / 16) = 32 := by field_simp [ne_of_gt hR_pos]; ring
      have hdiv := div_le_div₀ (by positivity) hnum (by positivity : 0 < R ^ 4 / 16) hD_low
      linarith
  refine
    { C_nonneg := by norm_num
      smooth := hr_cd
      val_le := fun x hx => by
        let R := euclidNorm3 (spatialProj4 x)
        have hR_pos : 0 < R := endRadius_pos_of_mem h2M hx
        rcases kerrSchildRadius4_bounds_on_end hM ha hx with ⟨hr_gt, hr_le, _, _⟩
        have hr_pos : 0 < kerrSchildRadius4 a x := lt_trans (by positivity) hr_gt
        rw [abs_of_pos hr_pos, zpow_one]
        linarith
      d1_le := fun x hx k => by
        rw [sub_self, zpow_zero, mul_one]
        exact le_trans (hd1_raw x hx k) (by norm_num)
      d2_le := fun x hx j k => by
        let R := euclidNorm3 (spatialProj4 x)
        let r := kerrSchildRadius4 a x
        have hR_gt : 2 * M < R := endRadius_gt_of_mem h2M hx
        have hR_pos : 0 < R := lt_trans h2M hR_gt
        have hR_ne : R ≠ 0 := ne_of_gt hR_pos
        rcases kerrSchildRadius4_bounds_on_end hM ha hx with ⟨hr_gt, hr_le, _, _⟩
        have hr_pos : 0 < r := lt_trans (by positivity) hr_gt
        have ha2_le : a ^ 2 ≤ R ^ 2 := by rw [ha2]; nlinarith
        have hopen := isOpen_endCylinder4 (2 * M)
        have hr_d : DifferentiableAt ℝ (kerrSchildRadius4 a) x :=
          ((hr_cd.contDiffAt (hopen.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
        let Dfn : Vec4 → ℝ := fun z => (kerrSchildRadius4 a z) ^ 4 + a ^ 2 * (z 3) ^ 2
        have hD_d : DifferentiableAt ℝ Dfn x :=
          ((hr_d.hasFDerivAt.pow 4).differentiableAt).fun_add
            (((differentiableAt_coord4 3 x).hasFDerivAt.pow 2).differentiableAt.const_mul (a ^ 2))
        have hD_low : R ^ 4 / 16 ≤ Dfn x := by
          have hr4 : ((1 / 2 : ℝ) * R) ^ 4 ≤ r ^ 4 :=
            pow_le_pow_left₀ (by positivity) (le_of_lt hr_gt) 4
          dsimp only [Dfn, r]
          linarith [show ((1 / 2 : ℝ) * R) ^ 4 = R ^ 4 / 16 by ring,
            show 0 ≤ a ^ 2 * (x 3) ^ 2 by positivity]
        have hD_pos : 0 < Dfn x := lt_of_lt_of_le (by positivity) hD_low
        have hD_ne : Dfn x ≠ 0 := ne_of_gt hD_pos
        have hD_up : Dfn x ≤ 2 * R ^ 4 := by
          dsimp only [Dfn]
          have hr4 : r ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ (le_of_lt hr_pos) hr_le 4
          have hx3_2 : (x 3) ^ 2 ≤ R ^ 2 := by
            have hcoord : |x 3| ≤ R := abs_spatial_coord_le_endRadius x 2
            rw [← sq_abs (x 3)]
            exact pow_le_pow_left₀ (abs_nonneg _) hcoord 2
          have hax3 : a ^ 2 * (x 3) ^ 2 ≤ R ^ 4 := by
            calc a ^ 2 * (x 3) ^ 2 ≤ R ^ 2 * R ^ 2 :=
                  mul_le_mul ha2_le hx3_2 (sq_nonneg _) (by positivity)
              _ = R ^ 4 := by ring
          dsimp only [r] at hr4
          linarith
        have hD_der : |pderiv4 j.succ Dfn x| ≤ 130 * R ^ 3 := by
          dsimp only [Dfn]
          rw [pderiv4_add ((hr_d.hasFDerivAt.pow 4).differentiableAt)
                (((differentiableAt_coord4 3 x).hasFDerivAt.pow 2).differentiableAt.const_mul (a ^ 2))
                j.succ,
              pderiv4_pow hr_d 4 j.succ,
              pderiv4_const_mul (((differentiableAt_coord4 3 x).hasFDerivAt.pow 2).differentiableAt)
                (a ^ 2) j.succ,
              pderiv4_pow (differentiableAt_coord4 3 x) 2 j.succ,
              pderiv4_coord]
          have ht1 : |(4 : ℕ) * (kerrSchildRadius4 a x) ^ (4 - 1) *
              pderiv4 j.succ (kerrSchildRadius4 a) x| ≤ 128 * R ^ 3 := by
            norm_num
            rw [abs_of_pos hr_pos]
            calc 4 * r ^ 3 * |pderiv4 j.succ (kerrSchildRadius4 a) x|
                ≤ 4 * R ^ 3 * 32 := by
                  refine mul_le_mul ?_ (hd1_raw x hx j) (abs_nonneg _) (by positivity)
                  exact mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (le_of_lt hr_pos) hr_le 3) (by norm_num)
              _ = 128 * R ^ 3 := by ring
          have ht2 : |a ^ 2 * ((2 : ℕ) * (x 3) ^ (2 - 1) *
              if (3 : Fin 4) = j.succ then 1 else 0)| ≤ 2 * R ^ 3 := by
            split_ifs
            · norm_num
              calc a ^ 2 * (2 * |x 3|) ≤ R ^ 2 * (2 * R) :=
                    mul_le_mul ha2_le
                      (mul_le_mul_of_nonneg_left (abs_spatial_coord_le_endRadius x 2) (by norm_num))
                      (by positivity) (by positivity)
                _ = 2 * R ^ 3 := by ring
            · simp; positivity
          have habs := abs_add_le
            ((4 : ℕ) * (kerrSchildRadius4 a x) ^ (4 - 1) * pderiv4 j.succ (kerrSchildRadius4 a) x)
            (a ^ 2 * ((2 : ℕ) * (x 3) ^ (2 - 1) * if (3 : Fin 4) = j.succ then 1 else 0))
          linarith
        -- Helper bound for any numerator `N` with `|N x| ≤ 2 R⁴` and `|∂_{j+1} N x| ≤ 130 R³`
        have hquot_bound : ∀ N : Vec4 → ℝ, DifferentiableAt ℝ N x →
            |N x| ≤ 2 * R ^ 4 → |pderiv4 j.succ N x| ≤ 130 * R ^ 3 →
            |pderiv4 j.succ (fun z => N z / Dfn z) x| ≤
              133120 * R ^ ((1 : ℤ) - 2) := by
          intro N hN_d hN_up hN_der
          rw [pderiv4_div hN_d hD_d hD_ne j.succ, abs_div, abs_sq]
          have hnum_le : |pderiv4 j.succ N x * Dfn x - N x * pderiv4 j.succ Dfn x| ≤
              520 * R ^ 7 := by
            have hsub := abs_sub (pderiv4 j.succ N x * Dfn x) (N x * pderiv4 j.succ Dfn x)
            have hp1 : |pderiv4 j.succ N x * Dfn x| ≤ 260 * R ^ 7 := by
              rw [abs_mul, abs_of_pos hD_pos]
              calc |pderiv4 j.succ N x| * Dfn x ≤ (130 * R ^ 3) * (2 * R ^ 4) :=
                    mul_le_mul hN_der hD_up (le_of_lt hD_pos) (by positivity)
                _ = 260 * R ^ 7 := by ring
            have hp2 : |N x * pderiv4 j.succ Dfn x| ≤ 260 * R ^ 7 := by
              rw [abs_mul]
              calc |N x| * |pderiv4 j.succ Dfn x| ≤ (2 * R ^ 4) * (130 * R ^ 3) :=
                    mul_le_mul hN_up hD_der (abs_nonneg _) (by positivity)
                _ = 260 * R ^ 7 := by ring
            linarith
          have hden2 : (R ^ 4 / 16) ^ 2 ≤ (Dfn x) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hD_low 2
          calc |pderiv4 j.succ N x * Dfn x - N x * pderiv4 j.succ Dfn x| / (Dfn x) ^ 2
              ≤ (520 * R ^ 7) / (R ^ 4 / 16) ^ 2 :=
                div_le_div₀ (by positivity) hnum_le (by positivity) hden2
            _ = 133120 * R ^ ((1 : ℤ) - 2) := by
                have hexp : (1 : ℤ) - 2 = -1 := by norm_num
                rw [hexp, zpow_neg_one]
                field_simp [hR_ne]
                ring
        fin_cases k
        · let N₁ : Vec4 → ℝ := fun z => (kerrSchildRadius4 a z) ^ 3 * z 1
          have hev : pderiv4 1 (kerrSchildRadius4 a) =ᶠ[nhds x] fun z => N₁ z / Dfn z := by
            filter_upwards [hopen.mem_nhds hx] with z hz
            exact (pderiv4_kerrSchildRadius4 (hsub_reg hz)).2.1
          change |pderiv4 j.succ (pderiv4 1 (kerrSchildRadius4 a)) x| ≤ _
          rw [pderiv4_eq_of_eventuallyEq hev j.succ]
          refine hquot_bound N₁
            (((hr_d.hasFDerivAt.pow 3).differentiableAt).fun_mul (differentiableAt_coord4 1 x))
            ?_ ?_
          · dsimp only [N₁]
            rw [abs_mul, abs_of_pos (pow_pos hr_pos 3)]
            calc r ^ 3 * |x 1| ≤ R ^ 3 * R :=
                  mul_le_mul (pow_le_pow_left₀ (le_of_lt hr_pos) hr_le 3)
                    (abs_spatial_coord_le_endRadius x 0) (abs_nonneg _) (by positivity)
              _ ≤ 2 * R ^ 4 := by nlinarith [pow_pos hR_pos 4]
          · dsimp only [N₁]
            rw [pderiv4_mul ((hr_d.hasFDerivAt.pow 3).differentiableAt)
                  (differentiableAt_coord4 1 x) j.succ,
                pderiv4_pow hr_d 3 j.succ, pderiv4_coord]
            have ha1 : |(3 : ℕ) * (kerrSchildRadius4 a x) ^ (3 - 1) *
                pderiv4 j.succ (kerrSchildRadius4 a) x * x 1| ≤ 96 * R ^ 3 := by
              norm_num
              calc 3 * r ^ 2 * |pderiv4 j.succ (kerrSchildRadius4 a) x| * |x 1|
                  ≤ (3 * R ^ 2 * 32) * R := by
                    refine mul_le_mul ?_ (abs_spatial_coord_le_endRadius x 0)
                      (abs_nonneg _) (by positivity)
                    refine mul_le_mul ?_ (hd1_raw x hx j) (abs_nonneg _) (by positivity)
                    exact mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (le_of_lt hr_pos) hr_le 2) (by norm_num)
                _ = 96 * R ^ 3 := by ring
            have ha2' : |(kerrSchildRadius4 a x) ^ 3 *
                if (1 : Fin 4) = j.succ then 1 else 0| ≤ R ^ 3 := by
              split_ifs
              · rw [mul_one, abs_of_pos (pow_pos hr_pos 3)]
                exact pow_le_pow_left₀ (le_of_lt hr_pos) hr_le 3
              · simp; positivity
            have habs := abs_add_le
              ((3 : ℕ) * (kerrSchildRadius4 a x) ^ (3 - 1) *
                pderiv4 j.succ (kerrSchildRadius4 a) x * x 1)
              ((kerrSchildRadius4 a x) ^ 3 * if (1 : Fin 4) = j.succ then 1 else 0)
            nlinarith [pow_pos hR_pos 3]
        · let N₂ : Vec4 → ℝ := fun z => (kerrSchildRadius4 a z) ^ 3 * z 2
          have hev : pderiv4 2 (kerrSchildRadius4 a) =ᶠ[nhds x] fun z => N₂ z / Dfn z := by
            filter_upwards [hopen.mem_nhds hx] with z hz
            exact (pderiv4_kerrSchildRadius4 (hsub_reg hz)).2.2.1
          change |pderiv4 j.succ (pderiv4 2 (kerrSchildRadius4 a)) x| ≤ _
          rw [pderiv4_eq_of_eventuallyEq hev j.succ]
          refine hquot_bound N₂
            (((hr_d.hasFDerivAt.pow 3).differentiableAt).fun_mul (differentiableAt_coord4 2 x))
            ?_ ?_
          · dsimp only [N₂]
            rw [abs_mul, abs_of_pos (pow_pos hr_pos 3)]
            calc r ^ 3 * |x 2| ≤ R ^ 3 * R :=
                  mul_le_mul (pow_le_pow_left₀ (le_of_lt hr_pos) hr_le 3)
                    (abs_spatial_coord_le_endRadius x 1) (abs_nonneg _) (by positivity)
              _ ≤ 2 * R ^ 4 := by nlinarith [pow_pos hR_pos 4]
          · dsimp only [N₂]
            rw [pderiv4_mul ((hr_d.hasFDerivAt.pow 3).differentiableAt)
                  (differentiableAt_coord4 2 x) j.succ,
                pderiv4_pow hr_d 3 j.succ, pderiv4_coord]
            have ha1 : |(3 : ℕ) * (kerrSchildRadius4 a x) ^ (3 - 1) *
                pderiv4 j.succ (kerrSchildRadius4 a) x * x 2| ≤ 96 * R ^ 3 := by
              norm_num
              calc 3 * r ^ 2 * |pderiv4 j.succ (kerrSchildRadius4 a) x| * |x 2|
                  ≤ (3 * R ^ 2 * 32) * R := by
                    refine mul_le_mul ?_ (abs_spatial_coord_le_endRadius x 1)
                      (abs_nonneg _) (by positivity)
                    refine mul_le_mul ?_ (hd1_raw x hx j) (abs_nonneg _) (by positivity)
                    exact mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (le_of_lt hr_pos) hr_le 2) (by norm_num)
                _ = 96 * R ^ 3 := by ring
            have ha2' : |(kerrSchildRadius4 a x) ^ 3 *
                if (2 : Fin 4) = j.succ then 1 else 0| ≤ R ^ 3 := by
              split_ifs
              · rw [mul_one, abs_of_pos (pow_pos hr_pos 3)]
                exact pow_le_pow_left₀ (le_of_lt hr_pos) hr_le 3
              · simp; positivity
            have habs := abs_add_le
              ((3 : ℕ) * (kerrSchildRadius4 a x) ^ (3 - 1) *
                pderiv4 j.succ (kerrSchildRadius4 a) x * x 2)
              ((kerrSchildRadius4 a x) ^ 3 * if (2 : Fin 4) = j.succ then 1 else 0)
            nlinarith [pow_pos hR_pos 3]
        · let N₃ : Vec4 → ℝ :=
            fun z => (kerrSchildRadius4 a z) ^ 3 * z 3 + a ^ 2 * kerrSchildRadius4 a z * z 3
          have hev : pderiv4 3 (kerrSchildRadius4 a) =ᶠ[nhds x] fun z => N₃ z / Dfn z := by
            filter_upwards [hopen.mem_nhds hx] with z hz
            have hp3 := (pderiv4_kerrSchildRadius4 (hsub_reg hz)).2.2.2
            rw [hp3]; dsimp only [N₃, Dfn]; ring
          change |pderiv4 j.succ (pderiv4 3 (kerrSchildRadius4 a)) x| ≤ _
          rw [pderiv4_eq_of_eventuallyEq hev j.succ]
          have hN3a_d := ((hr_d.hasFDerivAt.pow 3).differentiableAt).fun_mul
            (differentiableAt_coord4 3 x)
          have hN3b_d := (hr_d.const_mul (a ^ 2)).fun_mul (differentiableAt_coord4 3 x)
          refine hquot_bound N₃ (hN3a_d.fun_add hN3b_d) ?_ ?_
          · dsimp only [N₃]
            have h1 : |(kerrSchildRadius4 a x) ^ 3 * x 3| ≤ R ^ 4 := by
              rw [abs_mul, abs_of_pos (pow_pos hr_pos 3)]
              calc r ^ 3 * |x 3| ≤ R ^ 3 * R :=
                    mul_le_mul (pow_le_pow_left₀ (le_of_lt hr_pos) hr_le 3)
                      (abs_spatial_coord_le_endRadius x 2) (abs_nonneg _) (by positivity)
                _ = R ^ 4 := by ring
            have h2 : |a ^ 2 * kerrSchildRadius4 a x * x 3| ≤ R ^ 4 := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a), abs_of_pos hr_pos]
              calc a ^ 2 * r * |x 3| ≤ (R ^ 2 * R) * R :=
                    mul_le_mul (mul_le_mul ha2_le hr_le (le_of_lt hr_pos) (by positivity))
                      (abs_spatial_coord_le_endRadius x 2) (abs_nonneg _) (by positivity)
                _ = R ^ 4 := by ring
            linarith [abs_add_le ((kerrSchildRadius4 a x) ^ 3 * x 3)
              (a ^ 2 * kerrSchildRadius4 a x * x 3)]
          · dsimp only [N₃]
            rw [pderiv4_add hN3a_d hN3b_d j.succ,
                pderiv4_mul ((hr_d.hasFDerivAt.pow 3).differentiableAt)
                  (differentiableAt_coord4 3 x) j.succ,
                pderiv4_pow hr_d 3 j.succ,
                pderiv4_mul (hr_d.const_mul (a ^ 2)) (differentiableAt_coord4 3 x) j.succ,
                pderiv4_const_mul hr_d (a ^ 2) j.succ,
                pderiv4_coord]
            have ha1 : |(3 : ℕ) * (kerrSchildRadius4 a x) ^ (3 - 1) *
                pderiv4 j.succ (kerrSchildRadius4 a) x * x 3| ≤ 96 * R ^ 3 := by
              norm_num
              calc 3 * r ^ 2 * |pderiv4 j.succ (kerrSchildRadius4 a) x| * |x 3|
                  ≤ (3 * R ^ 2 * 32) * R := by
                    refine mul_le_mul ?_ (abs_spatial_coord_le_endRadius x 2)
                      (abs_nonneg _) (by positivity)
                    refine mul_le_mul ?_ (hd1_raw x hx j) (abs_nonneg _) (by positivity)
                    exact mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (le_of_lt hr_pos) hr_le 2) (by norm_num)
                _ = 96 * R ^ 3 := by ring
            have ha2' : |(kerrSchildRadius4 a x) ^ 3 *
                if (3 : Fin 4) = j.succ then 1 else 0| ≤ R ^ 3 := by
              split_ifs
              · rw [mul_one, abs_of_pos (pow_pos hr_pos 3)]
                exact pow_le_pow_left₀ (le_of_lt hr_pos) hr_le 3
              · simp; positivity
            have hb1 : |a ^ 2 * pderiv4 j.succ (kerrSchildRadius4 a) x * x 3| ≤ 32 * R ^ 3 := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a)]
              calc a ^ 2 * |pderiv4 j.succ (kerrSchildRadius4 a) x| * |x 3|
                  ≤ (R ^ 2 * 32) * R := by
                    refine mul_le_mul
                      (mul_le_mul ha2_le (hd1_raw x hx j) (abs_nonneg _) (by positivity))
                      (abs_spatial_coord_le_endRadius x 2) (abs_nonneg _) (by positivity)
                _ = 32 * R ^ 3 := by ring
            have hb2 : |a ^ 2 * kerrSchildRadius4 a x *
                if (3 : Fin 4) = j.succ then 1 else 0| ≤ R ^ 3 := by
              split_ifs
              · rw [mul_one, abs_mul, abs_of_nonneg (sq_nonneg a), abs_of_pos hr_pos]
                calc a ^ 2 * r ≤ R ^ 2 * R :=
                      mul_le_mul ha2_le hr_le (le_of_lt hr_pos) (by positivity)
                  _ = R ^ 3 := by ring
              · simp; positivity
            have hsum1 := abs_add_le
              ((3 : ℕ) * (kerrSchildRadius4 a x) ^ (3 - 1) *
                pderiv4 j.succ (kerrSchildRadius4 a) x * x 3 +
                (kerrSchildRadius4 a x) ^ 3 * if (3 : Fin 4) = j.succ then 1 else 0)
              (a ^ 2 * pderiv4 j.succ (kerrSchildRadius4 a) x * x 3 +
                a ^ 2 * kerrSchildRadius4 a x * if (3 : Fin 4) = j.succ then 1 else 0)
            have hsum2 := abs_add_le
              ((3 : ℕ) * (kerrSchildRadius4 a x) ^ (3 - 1) *
                pderiv4 j.succ (kerrSchildRadius4 a) x * x 3)
              ((kerrSchildRadius4 a x) ^ 3 * if (3 : Fin 4) = j.succ then 1 else 0)
            have hsum3 := abs_add_le
              (a ^ 2 * pderiv4 j.succ (kerrSchildRadius4 a) x * x 3)
              (a ^ 2 * kerrSchildRadius4 a x * if (3 : Fin 4) = j.succ then 1 else 0)
            linarith }

/-! ### 3. Stationary logarithmic end shift and complete `AsymptoticallyFlatRotatingDegenerateVacuumExterior4` witness -/

/-- Logarithmic stationary time shift `τ_end(y) = M log ‖y‖² = 2 M log ‖y‖` cancelling the
`O(‖y‖⁻¹)` mixed `g_{0i}` term of Cartesian Kerr–Schild Kerr at spatial infinity. -/
def extremalKerrEndTau3 (M : ℝ) (y : Vec3) : ℝ :=
  M * Real.log (euclidNormSq3 y)

private lemma contDiffOn_extremalKerrEndTau3 {M : ℝ} (hM : 0 < M) :
    ContDiffOn ℝ (⊤ : ℕ∞) (extremalKerrEndTau3 M) (exteriorBall3 (2 * M)) := by
  unfold extremalKerrEndTau3
  refine contDiffOn_const.mul (contDiff_euclidNormSq3.contDiffOn.log fun y hy => ?_)
  have hsq : (2 * M) ^ 2 < euclidNormSq3 y := hy
  exact ne_of_gt (lt_trans (by positivity) hsq)

private lemma kerrSchildKerrMetric4_stationaryEndMap_id (M a : ℝ) (τ : Vec3 → ℝ) (x : Vec4) :
    kerrSchildKerrMetric4 M a (stationaryEndMap4 τ id x) = kerrSchildKerrMetric4 M a x := by
  have h1 : stationaryEndMap4 τ id x 1 = x 1 := rfl
  have h2 : stationaryEndMap4 τ id x 2 = x 2 := rfl
  have h3 : stationaryEndMap4 τ id x 3 = x 3 := rfl
  have hrsq : kerrSchildRadiusSq4 a (stationaryEndMap4 τ id x) = kerrSchildRadiusSq4 a x := by
    unfold kerrSchildRadiusSq4; dsimp only; rw [h1, h2, h3]
  have hr : kerrSchildRadius4 a (stationaryEndMap4 τ id x) = kerrSchildRadius4 a x := by
    unfold kerrSchildRadius4; rw [hrsq]
  have hH : kerrSchildProfile4 M a (stationaryEndMap4 τ id x) = kerrSchildProfile4 M a x := by
    unfold kerrSchildProfile4; dsimp only; rw [hr, h3]
  have hl : kerrSchildNullCov4 a (stationaryEndMap4 τ id x) = kerrSchildNullCov4 a x := by
    unfold kerrSchildNullCov4; dsimp only; rw [hr, h1, h2, h3]
  unfold kerrSchildKerrMetric4
  dsimp only
  rw [hH, hl]

private def endTauDeriv4 (M : ℝ) (i : Fin 3) (x : Vec4) : ℝ :=
  2 * M * x i.succ * ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)⁻¹

private lemma jacobianMat4_extremalKerrEndMap {M : ℝ} (hM : 0 < M)
    {x : Vec4} (hx : x ∈ endCylinder4 (2 * M)) :
    let Φ_hat := stationaryEndMap4 (extremalKerrEndTau3 M) id
    jacobianMat4 Φ_hat x 0 0 = 1 ∧
    (∀ k : Fin 3, jacobianMat4 Φ_hat x 0 k.succ = endTauDeriv4 M k x) ∧
    (∀ m : Fin 3, jacobianMat4 Φ_hat x m.succ 0 = 0) ∧
    (∀ m k : Fin 3, jacobianMat4 Φ_hat x m.succ k.succ = if m = k then 1 else 0) := by
  intro Φ_hat
  have hopen := isOpen_endCylinder4 (2 * M)
  have hRsq_pos : 0 < (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
    have hsq : (2 * M) ^ 2 < euclidNormSq3 (spatialProj4 x) := hx
    have heq : euclidNormSq3 (spatialProj4 x) = (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
      unfold euclidNormSq3 spatialProj4; simp only [Fin.sum_univ_three]; rfl
    rw [heq] at hsq
    exact lt_trans (by positivity) hsq
  have hΦ0_eq : ∀ z : Vec4,
      Φ_hat z 0 = z 0 + M * Real.log ((z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2) := by
    intro z
    dsimp only [Φ_hat, stationaryEndMap4, extremalKerrEndTau3]
    simp only [spacetimePoint4_zero_coord]
    congr 2
    unfold euclidNormSq3 spatialProj4
    simp only [Fin.sum_univ_three]
    rfl
  have hΦ0_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Φ_hat z 0) (endCylinder4 (2 * M)) := by
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : Vec4 => z 0 + M * Real.log ((z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2))
        (endCylinder4 (2 * M)) := by
      refine (contDiffOn_coord4 0 _).add (contDiffOn_const.mul ?_)
      refine ((((contDiffOn_coord4 1 _).pow 2).add ((contDiffOn_coord4 2 _).pow 2)).add
        ((contDiffOn_coord4 3 _).pow 2)).log fun z hz => ?_
      have hsq : (2 * M) ^ 2 < euclidNormSq3 (spatialProj4 z) := hz
      have heq : euclidNormSq3 (spatialProj4 z) = (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2 := by
        unfold euclidNormSq3 spatialProj4; simp only [Fin.sum_univ_three]; rfl
      rw [heq] at hsq
      exact ne_of_gt (lt_trans (by positivity) hsq)
    exact hcd.congr fun z _ => hΦ0_eq z
  have hΦ0_diff : DifferentiableAt ℝ (fun z => Φ_hat z 0) x :=
    ((hΦ0_cd.contDiffAt (hopen.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold jacobianMat4
    simp only [Matrix.of_apply]
    refine pderiv4_eq_of_hasDerivAt hΦ0_diff ?_
    have hfn : (fun t : ℝ => Φ_hat (x + t • basisVec4 0) 0) =
        fun t : ℝ => (x 0 + M * Real.log ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)) + t := by
      ext t
      rw [hΦ0_eq]
      simp only [shift_basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
      ring
    rw [hfn]
    simpa using (hasDerivAt_id (0 : ℝ)).const_add
      (x 0 + M * Real.log ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2))
  · intro k
    unfold jacobianMat4
    simp only [Matrix.of_apply]
    refine pderiv4_eq_of_hasDerivAt hΦ0_diff ?_
    have hid : ∀ u : ℝ, HasDerivAt (fun t : ℝ => u + t) 1 0 :=
      fun u => by simpa only [id_eq] using (hasDerivAt_id (0 : ℝ)).const_add u
    fin_cases k
    · change HasDerivAt (fun t : ℝ => Φ_hat (x + t • basisVec4 1) 0) (endTauDeriv4 M 0 x) 0
      have hfn : (fun t : ℝ => Φ_hat (x + t • basisVec4 1) 0) =
          fun t : ℝ => x 0 + M * Real.log ((x 1 + t) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) := by
        ext t; rw [hΦ0_eq]
        simp only [shift_basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
      rw [hfn]
      have hq : HasDerivAt (fun t : ℝ => (x 1 + t) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)
          (2 * x 1) 0 := by
        convert (((hid (x 1)).pow 2).add_const ((x 2) ^ 2)).add_const ((x 3) ^ 2) using 1
        norm_num
      have hlog := (hq.log (by simpa using ne_of_gt hRsq_pos)).const_mul M
      convert hlog.const_add (x 0) using 1
      dsimp only [endTauDeriv4]; simp only [add_zero]
      have hs0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
      rw [hs0]; ring
    · change HasDerivAt (fun t : ℝ => Φ_hat (x + t • basisVec4 2) 0) (endTauDeriv4 M 1 x) 0
      have hfn : (fun t : ℝ => Φ_hat (x + t • basisVec4 2) 0) =
          fun t : ℝ => x 0 + M * Real.log ((x 1) ^ 2 + (x 2 + t) ^ 2 + (x 3) ^ 2) := by
        ext t; rw [hΦ0_eq]
        simp only [shift_basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
      rw [hfn]
      have hq : HasDerivAt (fun t : ℝ => (x 1) ^ 2 + (x 2 + t) ^ 2 + (x 3) ^ 2)
          (2 * x 2) 0 := by
        convert (((hid (x 2)).pow 2).const_add ((x 1) ^ 2)).add_const ((x 3) ^ 2) using 1
        norm_num
      have hlog := (hq.log (by simpa using ne_of_gt hRsq_pos)).const_mul M
      convert hlog.const_add (x 0) using 1
      dsimp only [endTauDeriv4]; simp only [add_zero]
      have hs1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
      rw [hs1]; ring
    · change HasDerivAt (fun t : ℝ => Φ_hat (x + t • basisVec4 3) 0) (endTauDeriv4 M 2 x) 0
      have hfn : (fun t : ℝ => Φ_hat (x + t • basisVec4 3) 0) =
          fun t : ℝ => x 0 + M * Real.log ((x 1) ^ 2 + (x 2) ^ 2 + (x 3 + t) ^ 2) := by
        ext t; rw [hΦ0_eq]
        simp only [shift_basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
      rw [hfn]
      have hq : HasDerivAt (fun t : ℝ => (x 1) ^ 2 + (x 2) ^ 2 + (x 3 + t) ^ 2)
          (2 * x 3) 0 := by
        convert ((hid (x 3)).pow 2).const_add ((x 1) ^ 2 + (x 2) ^ 2) using 1
        norm_num
      have hlog := (hq.log (by simpa using ne_of_gt hRsq_pos)).const_mul M
      convert hlog.const_add (x 0) using 1
      dsimp only [endTauDeriv4]; simp only [add_zero]
      have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
      rw [hs2]; ring
  · intro m
    unfold jacobianMat4
    simp only [Matrix.of_apply]
    have hfn : (fun z => Φ_hat z m.succ) = fun z => z m.succ := rfl
    rw [hfn, pderiv4_coord]
    simp
  · intro m k
    unfold jacobianMat4
    simp only [Matrix.of_apply]
    have hfn : (fun z => Φ_hat z m.succ) = fun z => z m.succ := rfl
    rw [hfn, pderiv4_coord]
    simp [Fin.succ_inj]

private lemma pullback_extremalKerrEndMap_entries {M a : ℝ} (hM : 0 < M)
    {x : Vec4} (hx : x ∈ endCylinder4 (2 * M)) :
    let g_end := pullbackSym2_4 (stationaryEndMap4 (extremalKerrEndTau3 M) id)
      (kerrSchildKerrMetric4 M a)
    let H := kerrSchildProfile4 M a x
    let l := kerrSchildNullCov4 a x
    g_end x 0 0 - minkowskiMat4 0 0 = H ∧
    (∀ i : Fin 3,
      g_end x 0 i.succ = (H * l i.succ - endTauDeriv4 M i x) + H * endTauDeriv4 M i x ∧
      g_end x i.succ 0 = g_end x 0 i.succ ∧
      g_end x 0 i.succ - minkowskiMat4 0 i.succ = g_end x 0 i.succ ∧
      g_end x i.succ 0 - minkowskiMat4 i.succ 0 = g_end x 0 i.succ) ∧
    (∀ i j : Fin 3,
      g_end x i.succ j.succ - minkowskiMat4 i.succ j.succ =
        H * l i.succ * l j.succ +
        H * l j.succ * endTauDeriv4 M i x +
        H * l i.succ * endTauDeriv4 M j x +
        (-1 + H) * endTauDeriv4 M i x * endTauDeriv4 M j x) := by
  intro g_end H l
  rcases jacobianMat4_extremalKerrEndMap hM hx with ⟨hJ00, hJ0k, hJm0, hJmk⟩
  have hg_at : kerrSchildKerrMetric4 M a (stationaryEndMap4 (extremalKerrEndTau3 M) id x) =
      kerrSchildKerrMetric4 M a x :=
    kerrSchildKerrMetric4_stationaryEndMap_id M a _ x
  have hl0 : l 0 = 1 := rfl
  have hm00 : minkowskiMat4 0 0 = -1 := rfl
  have hs0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have hs1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have hJ10 : jacobianMat4 (stationaryEndMap4 (extremalKerrEndTau3 M) id) x 1 0 = 0 := hJm0 0
  have hJ20 : jacobianMat4 (stationaryEndMap4 (extremalKerrEndTau3 M) id) x 2 0 = 0 := hJm0 1
  have hJ30 : jacobianMat4 (stationaryEndMap4 (extremalKerrEndTau3 M) id) x 3 0 = 0 := hJm0 2
  have hJ1 : ∀ k : Fin 3, jacobianMat4 (stationaryEndMap4 (extremalKerrEndTau3 M) id) x 1 k.succ =
      if (0 : Fin 3) = k then 1 else 0 := hJmk 0
  have hJ2 : ∀ k : Fin 3, jacobianMat4 (stationaryEndMap4 (extremalKerrEndTau3 M) id) x 2 k.succ =
      if (1 : Fin 3) = k then 1 else 0 := hJmk 1
  have hJ3 : ∀ k : Fin 3, jacobianMat4 (stationaryEndMap4 (extremalKerrEndTau3 M) id) x 3 k.succ =
      if (2 : Fin 3) = k then 1 else 0 := hJmk 2
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [g_end]
    rw [pullbackSym2_4_apply, hg_at]
    simp only [Fin.sum_univ_four]
    rw [hJ00, hJ10, hJ20, hJ30]
    simp only [zero_mul, mul_zero, add_zero, one_mul, mul_one, kerrSchildKerrMetric4,
      Matrix.of_apply]
    dsimp only [H, l] at hl0 ⊢
    rw [hl0]; ring
  · intro i
    have hm0i : minkowskiMat4 0 i.succ = 0 := by fin_cases i <;> rfl
    have hmi0 : minkowskiMat4 i.succ 0 = 0 := by fin_cases i <;> rfl
    have h0i : g_end x 0 i.succ =
        (H * l i.succ - endTauDeriv4 M i x) + H * endTauDeriv4 M i x := by
      dsimp only [g_end]
      rw [pullbackSym2_4_apply, hg_at]
      simp only [Fin.sum_univ_four]
      rw [hJ00, hJ10, hJ20, hJ30, hJ0k i, hJ1 i, hJ2 i, hJ3 i]
      fin_cases i <;>
      · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
          ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one,
          hs0, hs1, hs2, kerrSchildKerrMetric4, Matrix.of_apply, hm00,
          show minkowskiMat4 0 1 = 0 from rfl,
          show minkowskiMat4 0 2 = 0 from rfl,
          show minkowskiMat4 0 3 = 0 from rfl]
        dsimp only [H, l] at hl0 ⊢
        rw [hl0]
        ring
    have hi0 : g_end x i.succ 0 = g_end x 0 i.succ := by
      dsimp only [g_end]
      rw [pullbackSym2_4_apply, pullbackSym2_4_apply, hg_at, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      have hsymm := isSymm_kerrSchildKerrMetric4 M a x
      have hmn : kerrSchildKerrMetric4 M a x n m = kerrSchildKerrMetric4 M a x m n := by
        have := congr_fun (congr_fun hsymm m) n
        simpa [Matrix.transpose_apply] using this
      rw [hmn]
      ring
    refine ⟨h0i, hi0, ?_, ?_⟩
    · rw [hm0i, sub_zero]
    · rw [hmi0, sub_zero, hi0]
  · intro i j
    dsimp only [g_end]
    rw [pullbackSym2_4_apply, hg_at]
    simp only [Fin.sum_univ_four]
    rw [hJ0k i, hJ0k j, hJ1 i, hJ1 j, hJ2 i, hJ2 j, hJ3 i, hJ3 j]
    fin_cases i <;> fin_cases j <;>
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
        ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one,
        hs0, hs1, hs2, kerrSchildKerrMetric4, Matrix.of_apply, hm00,
        show minkowskiMat4 0 1 = 0 from rfl, show minkowskiMat4 1 0 = 0 from rfl,
        show minkowskiMat4 0 2 = 0 from rfl, show minkowskiMat4 2 0 = 0 from rfl,
        show minkowskiMat4 0 3 = 0 from rfl, show minkowskiMat4 3 0 = 0 from rfl,
        show minkowskiMat4 1 1 = 1 from rfl, show minkowskiMat4 1 2 = 0 from rfl,
        show minkowskiMat4 1 3 = 0 from rfl, show minkowskiMat4 2 1 = 0 from rfl,
        show minkowskiMat4 2 2 = 1 from rfl, show minkowskiMat4 2 3 = 0 from rfl,
        show minkowskiMat4 3 1 = 0 from rfl, show minkowskiMat4 3 2 = 0 from rfl,
        show minkowskiMat4 3 3 = 1 from rfl]
      dsimp only [H, l] at hl0 ⊢
      rw [hl0]
      ring

private lemma exists_decay2_extremalKerrEndMetric {M a : ℝ}
    (hM : 0 < M) (ha : |a| = M) :
    let g_end := pullbackSym2_4 (stationaryEndMap4 (extremalKerrEndTau3 M) id)
      (kerrSchildKerrMetric4 M a)
    ∃ C_af > (0 : ℝ),
      (∀ μ ν : Fin 4, Decay2Bound4 (2 * M) (-1) C_af
        (fun x => g_end x μ ν - minkowskiMat4 μ ν)) ∧
      (∀ i : Fin 3, Decay2Bound4 (2 * M) (-2) C_af
        (fun x => g_end x 0 i.succ)) := by
  intro g_end
  have h2M : 0 < 2 * M := by positivity
  have hsub_reg := endCylinder_twoM_sub_kerrSchildRegDomain4 hM ha
  -- Coordinate and radius building blocks
  have hx1 := Decay2Bound4.spatial_coord h2M 0
  have hx2 := Decay2Bound4.spatial_coord h2M 1
  have hx3 := Decay2Bound4.spatial_coord h2M 2
  have hr := decay2_kerrSchildRadius4 hM ha
  have hr2 : ∃ C, Decay2Bound4 (2 * M) 2 C (fun x => (kerrSchildRadius4 a x) ^ 2) :=
    ⟨_, (hr.mul h2M hr).congr_on fun _ _ => sq _⟩
  rcases hr2 with ⟨C_r2, hr2⟩
  have hr3 : ∃ C, Decay2Bound4 (2 * M) 3 C (fun x => (kerrSchildRadius4 a x) ^ 3) :=
    ⟨_, (hr2.mul h2M hr).congr_on fun _ _ => by ring⟩
  rcases hr3 with ⟨C_r3, hr3⟩
  have hr4 : ∃ C, Decay2Bound4 (2 * M) 4 C (fun x => (kerrSchildRadius4 a x) ^ 4) :=
    ⟨_, (hr2.mul h2M hr2).congr_on fun _ _ => by ring⟩
  rcases hr4 with ⟨C_r4, hr4⟩
  have hx1_2 : ∃ C, Decay2Bound4 (2 * M) 2 C (fun x => (x 1) ^ 2) :=
    ⟨_, (hx1.mul h2M hx1).congr_on fun _ _ => sq _⟩
  rcases hx1_2 with ⟨_, hx1_2⟩
  have hx2_2 : ∃ C, Decay2Bound4 (2 * M) 2 C (fun x => (x 2) ^ 2) :=
    ⟨_, (hx2.mul h2M hx2).congr_on fun _ _ => sq _⟩
  rcases hx2_2 with ⟨_, hx2_2⟩
  have hx3_2 : ∃ C, Decay2Bound4 (2 * M) 2 C (fun x => (x 3) ^ 2) :=
    ⟨_, (hx3.mul h2M hx3).congr_on fun _ _ => sq _⟩
  rcases hx3_2 with ⟨_, hx3_2⟩
  have hRsq : ∃ C, Decay2Bound4 (2 * M) 2 C (fun x => (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) :=
    ⟨_, (hx1_2.add hx2_2).add hx3_2⟩
  rcases hRsq with ⟨_, hRsq⟩
  have hRsq_inv : ∃ C, Decay2Bound4 (2 * M) (-2) C
      (fun x => ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)⁻¹) := by
    refine ⟨_, hRsq.inv_of_pos_lower h2M (c₀ := 1) one_pos fun x _ => ?_⟩
    rw [one_mul, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, sq_euclidNorm3]
    have heq : euclidNormSq3 (spatialProj4 x) = (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
      unfold euclidNormSq3 spatialProj4; simp only [Fin.sum_univ_three]; rfl
    linarith
  rcases hRsq_inv with ⟨_, hRsq_inv⟩
  have hr_inv : ∃ C, Decay2Bound4 (2 * M) (-1) C (fun x => (kerrSchildRadius4 a x)⁻¹) := by
    refine ⟨_, hr.inv_of_pos_lower h2M (c₀ := 1 / 2) (by norm_num) fun x hx => ?_⟩
    rw [zpow_one]
    exact le_of_lt (kerrSchildRadius4_bounds_on_end hM ha hx).1
  rcases hr_inv with ⟨_, hr_inv⟩
  have hr2_inv : ∃ C, Decay2Bound4 (2 * M) (-2) C (fun x => ((kerrSchildRadius4 a x) ^ 2)⁻¹) :=
    ⟨_, (hr_inv.mul h2M hr_inv).congr_on fun _ _ => by rw [← mul_inv, sq]⟩
  rcases hr2_inv with ⟨_, hr2_inv⟩
  have ha2_c := Decay2Bound4.const h2M (a ^ 2)
  have ha2_2 := ha2_c.mono_exp h2M (show (0 : ℤ) ≤ 2 by norm_num)
  have hra : ∃ C, Decay2Bound4 (2 * M) 2 C (fun x => (kerrSchildRadius4 a x) ^ 2 + a ^ 2) :=
    ⟨_, hr2.add ha2_2⟩
  rcases hra with ⟨_, hra⟩
  have hra_inv : ∃ C, Decay2Bound4 (2 * M) (-2) C
      (fun x => ((kerrSchildRadius4 a x) ^ 2 + a ^ 2)⁻¹) := by
    refine ⟨_, hra.inv_of_pos_lower h2M (c₀ := 1 / 4) (by norm_num) fun x hx => ?_⟩
    rw [show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    have hgt := (kerrSchildRadius4_bounds_on_end hM ha hx).1
    have hR_pos := endRadius_pos_of_mem h2M hx
    have hsq : ((1 / 2 : ℝ) * euclidNorm3 (spatialProj4 x)) ^ 2 ≤ (kerrSchildRadius4 a x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (le_of_lt hgt) 2
    nlinarith [sq_nonneg a]
  rcases hra_inv with ⟨_, hra_inv⟩
  have ha2x3_2 : ∃ C, Decay2Bound4 (2 * M) 2 C (fun x => a ^ 2 * (x 3) ^ 2) :=
    ⟨_, (ha2_c.mul h2M hx3_2).congr_on fun _ _ => rfl⟩
  rcases ha2x3_2 with ⟨_, ha2x3_2⟩
  have hD : ∃ C, Decay2Bound4 (2 * M) 4 C
      (fun x => (kerrSchildRadius4 a x) ^ 4 + a ^ 2 * (x 3) ^ 2) :=
    ⟨_, hr4.add (ha2x3_2.mono_exp h2M (by norm_num))⟩
  rcases hD with ⟨_, hD⟩
  have hD_inv : ∃ C, Decay2Bound4 (2 * M) (-4) C
      (fun x => ((kerrSchildRadius4 a x) ^ 4 + a ^ 2 * (x 3) ^ 2)⁻¹) := by
    refine ⟨_, hD.inv_of_pos_lower h2M (c₀ := 1 / 16) (by norm_num) fun x hx => ?_⟩
    rw [show ((4 : ℤ)) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast]
    have hgt := (kerrSchildRadius4_bounds_on_end hM ha hx).1
    have hR_pos := endRadius_pos_of_mem h2M hx
    have hp4 : ((1 / 2 : ℝ) * euclidNorm3 (spatialProj4 x)) ^ 4 ≤ (kerrSchildRadius4 a x) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (le_of_lt hgt) 4
    linarith [show ((1 / 2 : ℝ) * euclidNorm3 (spatialProj4 x)) ^ 4 =
      (1 / 16 : ℝ) * (euclidNorm3 (spatialProj4 x)) ^ 4 by ring,
      show 0 ≤ a ^ 2 * (x 3) ^ 2 by positivity]
  rcases hD_inv with ⟨_, hD_inv⟩
  -- `H = 2 M r³ D⁻¹` is `O₂(R⁻¹)`
  have h2M_c := Decay2Bound4.const h2M (2 * M)
  have hH : ∃ C, Decay2Bound4 (2 * M) (-1) C (kerrSchildProfile4 M a) := by
    refine ⟨_, ((h2M_c.mul h2M hr3).mul h2M hD_inv).congr_on fun x _ => ?_⟩
    unfold kerrSchildProfile4; dsimp only; rw [div_eq_mul_inv]
  rcases hH with ⟨_, hH⟩
  -- `ℓ_1, ℓ_2, ℓ_3` are `O₂(R⁰)`
  have ha_c := Decay2Bound4.const h2M a
  have hl : ∀ i : Fin 3, ∃ C, Decay2Bound4 (2 * M) 0 C
      (fun x => kerrSchildNullCov4 a x i.succ) := by
    intro i
    fin_cases i
    · have hnum1 : ∃ C, Decay2Bound4 (2 * M) 2 C
          (fun x => kerrSchildRadius4 a x * x 1 - a * x 2) :=
        ⟨_, (hr.mul h2M hx1).sub ((ha_c.mul h2M hx2).mono_exp h2M (by norm_num))⟩
      rcases hnum1 with ⟨_, hnum1⟩
      refine ⟨_, (hnum1.mul h2M hra_inv).congr_on fun x _ => ?_⟩
      unfold kerrSchildNullCov4; simp [div_eq_mul_inv]
    · have hnum2 : ∃ C, Decay2Bound4 (2 * M) 2 C
          (fun x => kerrSchildRadius4 a x * x 2 + a * x 1) :=
        ⟨_, (hr.mul h2M hx2).add ((ha_c.mul h2M hx1).mono_exp h2M (by norm_num))⟩
      rcases hnum2 with ⟨_, hnum2⟩
      refine ⟨_, (hnum2.mul h2M hra_inv).congr_on fun x _ => ?_⟩
      unfold kerrSchildNullCov4; simp [div_eq_mul_inv]
    · refine ⟨_, (hx3.mul h2M hr_inv).congr_on fun x _ => ?_⟩
      unfold kerrSchildNullCov4; simp [div_eq_mul_inv]
  -- `τ_i = 2 M x_{i+1} (R²)⁻¹` is `O₂(R⁻¹)`
  have hτ : ∀ i : Fin 3, ∃ C, Decay2Bound4 (2 * M) (-1) C (endTauDeriv4 M i) := by
    intro i
    have hxi := Decay2Bound4.spatial_coord h2M i
    refine ⟨_, ((h2M_c.mul h2M hxi).mul h2M hRsq_inv).congr_on fun _ _ => rfl⟩
  -- `R² - r² = a² (r² - x₃²) r⁻²` is `O₂(R⁰)`
  have hR2_sub_r2 : ∃ C, Decay2Bound4 (2 * M) 0 C
      (fun x => ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) - (kerrSchildRadius4 a x) ^ 2) := by
    have hnum : ∃ C, Decay2Bound4 (2 * M) 2 C
        (fun x => a ^ 2 * ((kerrSchildRadius4 a x) ^ 2 - (x 3) ^ 2)) :=
      ⟨_, (ha2_c.mul h2M (hr2.sub hx3_2)).congr_on fun _ _ => rfl⟩
    rcases hnum with ⟨_, hnum⟩
    refine ⟨_, (hnum.mul h2M hr2_inv).congr_on fun x hx => ?_⟩
    have hx_reg := hsub_reg hx
    have hr_ne : kerrSchildRadius4 a x ≠ 0 := ne_of_gt (kerrSchildRadius4_pos hx_reg)
    have hF := kerrSchildRadius4_ellipsoid_eq a x (le_of_lt hx_reg.2)
    dsimp only at hF ⊢
    field_simp [hr_ne]
    linarith [hF]
  rcases hR2_sub_r2 with ⟨_, hR2_sub_r2⟩
  -- `H ℓ_i - τ_i` is `O₂(R⁻²)` for all `i : Fin 3`!
  have hcancel : ∀ i : Fin 3, ∃ C, Decay2Bound4 (2 * M) (-2) C
      (fun x => kerrSchildProfile4 M a x * kerrSchildNullCov4 a x i.succ - endTauDeriv4 M i x) := by
    intro i
    have hdelta : ∃ C, Decay2Bound4 (2 * M) 0 C
        (fun x => ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) - (kerrSchildRadius4 a x) ^ 2 - a ^ 2) :=
      ⟨_, hR2_sub_r2.sub ha2_c⟩
    rcases hdelta with ⟨_, hdelta⟩
    have hden8 : ∃ C, Decay2Bound4 (2 * M) (-8) C
        (fun x => ((kerrSchildRadius4 a x) ^ 4 + a ^ 2 * (x 3) ^ 2)⁻¹ *
          ((kerrSchildRadius4 a x) ^ 2 + a ^ 2)⁻¹ *
          ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)⁻¹) :=
      ⟨_, (hD_inv.mul h2M hra_inv).mul h2M hRsq_inv⟩
    rcases hden8 with ⟨_, hden8⟩
    fin_cases i
    · have ht1 : ∃ C, Decay2Bound4 (2 * M) 5 C
          (fun x => (kerrSchildRadius4 a x) ^ 4 * x 1 *
            (((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) - (kerrSchildRadius4 a x) ^ 2 - a ^ 2)) :=
        ⟨_, (hr4.mul h2M hx1).mul h2M hdelta⟩
      rcases ht1 with ⟨_, ht1⟩
      have ht2 : ∃ C, Decay2Bound4 (2 * M) 6 C
          (fun x => (kerrSchildRadius4 a x) ^ 3 * a * x 2 *
            ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)) :=
        ⟨_, ((hr3.mul h2M ha_c).mul h2M hx2).mul h2M hRsq⟩
      rcases ht2 with ⟨_, ht2⟩
      have ht3 : ∃ C, Decay2Bound4 (2 * M) 5 C
          (fun x => a ^ 2 * x 1 * (x 3) ^ 2 * ((kerrSchildRadius4 a x) ^ 2 + a ^ 2)) :=
        ⟨_, ((ha2_c.mul h2M hx1).mul h2M hx3_2).mul h2M hra⟩
      rcases ht3 with ⟨_, ht3⟩
      have hbr6 : ∃ C, Decay2Bound4 (2 * M) 6 C
          (fun x => 2 * M *
            ((kerrSchildRadius4 a x) ^ 4 * x 1 *
              (((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) - (kerrSchildRadius4 a x) ^ 2 - a ^ 2) -
             (kerrSchildRadius4 a x) ^ 3 * a * x 2 * ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) -
             a ^ 2 * x 1 * (x 3) ^ 2 * ((kerrSchildRadius4 a x) ^ 2 + a ^ 2))) :=
        ⟨_, h2M_c.mul h2M (((ht1.mono_exp h2M (by norm_num)).sub ht2).sub
              (ht3.mono_exp h2M (by norm_num)))⟩
      rcases hbr6 with ⟨_, hbr6⟩
      refine ⟨_, (hbr6.mul h2M hden8).congr_on fun x hx => ?_⟩
      have hx_reg := hsub_reg hx
      have hD_ne : (kerrSchildRadius4 a x) ^ 4 + a ^ 2 * (x 3) ^ 2 ≠ 0 :=
        ne_of_gt (kerrSchildDenom_pos hx_reg)
      have hra_ne : (kerrSchildRadius4 a x) ^ 2 + a ^ 2 ≠ 0 := by
        have := kerrSchildRadius4_pos hx_reg; positivity
      have hRsq_ne : (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 ≠ 0 := by
        have hsq : (2 * M) ^ 2 < euclidNormSq3 (spatialProj4 x) := hx
        have heq : euclidNormSq3 (spatialProj4 x) = (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
          unfold euclidNormSq3 spatialProj4; simp only [Fin.sum_univ_three]; rfl
        rw [heq] at hsq; exact ne_of_gt (lt_trans (by positivity) hsq)
      unfold kerrSchildProfile4 kerrSchildNullCov4 endTauDeriv4
      simp only [Fin.zero_eta, Fin.succ_zero_eq_one, mkVec4_one]
      field_simp [hD_ne, hra_ne, hRsq_ne]
      ring
    · have ht1 : ∃ C, Decay2Bound4 (2 * M) 5 C
          (fun x => (kerrSchildRadius4 a x) ^ 4 * x 2 *
            (((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) - (kerrSchildRadius4 a x) ^ 2 - a ^ 2)) :=
        ⟨_, (hr4.mul h2M hx2).mul h2M hdelta⟩
      rcases ht1 with ⟨_, ht1⟩
      have ht2 : ∃ C, Decay2Bound4 (2 * M) 6 C
          (fun x => (kerrSchildRadius4 a x) ^ 3 * a * x 1 *
            ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)) :=
        ⟨_, ((hr3.mul h2M ha_c).mul h2M hx1).mul h2M hRsq⟩
      rcases ht2 with ⟨_, ht2⟩
      have ht3 : ∃ C, Decay2Bound4 (2 * M) 5 C
          (fun x => a ^ 2 * x 2 * (x 3) ^ 2 * ((kerrSchildRadius4 a x) ^ 2 + a ^ 2)) :=
        ⟨_, ((ha2_c.mul h2M hx2).mul h2M hx3_2).mul h2M hra⟩
      rcases ht3 with ⟨_, ht3⟩
      have hbr6 : ∃ C, Decay2Bound4 (2 * M) 6 C
          (fun x => 2 * M *
            ((kerrSchildRadius4 a x) ^ 4 * x 2 *
              (((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) - (kerrSchildRadius4 a x) ^ 2 - a ^ 2) +
             (kerrSchildRadius4 a x) ^ 3 * a * x 1 * ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) -
             a ^ 2 * x 2 * (x 3) ^ 2 * ((kerrSchildRadius4 a x) ^ 2 + a ^ 2))) :=
        ⟨_, h2M_c.mul h2M (((ht1.mono_exp h2M (by norm_num)).add ht2).sub
              (ht3.mono_exp h2M (by norm_num)))⟩
      rcases hbr6 with ⟨_, hbr6⟩
      refine ⟨_, (hbr6.mul h2M hden8).congr_on fun x hx => ?_⟩
      have hx_reg := hsub_reg hx
      have hD_ne : (kerrSchildRadius4 a x) ^ 4 + a ^ 2 * (x 3) ^ 2 ≠ 0 :=
        ne_of_gt (kerrSchildDenom_pos hx_reg)
      have hra_ne : (kerrSchildRadius4 a x) ^ 2 + a ^ 2 ≠ 0 := by
        have := kerrSchildRadius4_pos hx_reg; positivity
      have hRsq_ne : (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 ≠ 0 := by
        have hsq : (2 * M) ^ 2 < euclidNormSq3 (spatialProj4 x) := hx
        have heq : euclidNormSq3 (spatialProj4 x) = (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
          unfold euclidNormSq3 spatialProj4; simp only [Fin.sum_univ_three]; rfl
        rw [heq] at hsq; exact ne_of_gt (lt_trans (by positivity) hsq)
      unfold kerrSchildProfile4 kerrSchildNullCov4 endTauDeriv4
      simp only [Fin.mk_one, Fin.succ_one_eq_two, mkVec4_two]
      field_simp [hD_ne, hra_ne, hRsq_ne]
      ring
    · have hbr3 : ∃ C, Decay2Bound4 (2 * M) 3 C
          (fun x => 2 * M * x 3 *
            ((kerrSchildRadius4 a x) ^ 2 *
              (((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) - (kerrSchildRadius4 a x) ^ 2) -
             a ^ 2 * (x 3) ^ 2)) :=
        ⟨_, (h2M_c.mul h2M hx3).mul h2M ((hr2.mul h2M hR2_sub_r2).sub ha2x3_2)⟩
      rcases hbr3 with ⟨_, hbr3⟩
      have hden6 : ∃ C, Decay2Bound4 (2 * M) (-6) C
          (fun x => ((kerrSchildRadius4 a x) ^ 4 + a ^ 2 * (x 3) ^ 2)⁻¹ *
            ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)⁻¹) :=
        ⟨_, hD_inv.mul h2M hRsq_inv⟩
      rcases hden6 with ⟨_, hden6⟩
      have hraw3 : ∃ C, Decay2Bound4 (2 * M) (-3) C
          (fun x => kerrSchildProfile4 M a x * kerrSchildNullCov4 a x 3 - endTauDeriv4 M 2 x) := by
        refine ⟨_, (hbr3.mul h2M hden6).congr_on fun x hx => ?_⟩
        have hx_reg := hsub_reg hx
        have hr_ne : kerrSchildRadius4 a x ≠ 0 := ne_of_gt (kerrSchildRadius4_pos hx_reg)
        have hD_ne : (kerrSchildRadius4 a x) ^ 4 + a ^ 2 * (x 3) ^ 2 ≠ 0 :=
          ne_of_gt (kerrSchildDenom_pos hx_reg)
        have hRsq_ne : (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 ≠ 0 := by
          have hsq : (2 * M) ^ 2 < euclidNormSq3 (spatialProj4 x) := hx
          have heq : euclidNormSq3 (spatialProj4 x) = (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
            unfold euclidNormSq3 spatialProj4; simp only [Fin.sum_univ_three]; rfl
          rw [heq] at hsq; exact ne_of_gt (lt_trans (by positivity) hsq)
        unfold kerrSchildProfile4 kerrSchildNullCov4 endTauDeriv4
        have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
        rw [hs2, mkVec4_three]
        field_simp [hr_ne, hD_ne, hRsq_ne]
        ring
      rcases hraw3 with ⟨_, hraw3⟩
      exact ⟨_, hraw3.mono_exp h2M (by norm_num)⟩
  -- Assemble `g_end x 0 i.succ` (`O₂(R⁻²)`) and `g_end x μ ν - minkowskiMat4 μ ν` (`O₂(R⁻¹)`)
  have h0i : ∀ i : Fin 3, ∃ C, Decay2Bound4 (2 * M) (-2) C (fun x => g_end x 0 i.succ) := by
    intro i
    rcases hcancel i with ⟨_, hc⟩
    rcases hτ i with ⟨_, hτi⟩
    refine ⟨_, (hc.add (hH.mul h2M hτi)).congr_on fun x hx => ?_⟩
    exact (pullback_extremalKerrEndMap_entries hM hx).2.1 i |>.1
  have hdiff : ∀ μ ν : Fin 4, ∃ C, Decay2Bound4 (2 * M) (-1) C
      (fun x => g_end x μ ν - minkowskiMat4 μ ν) := by
    intro μ ν
    refine Fin.cases ?_ ?_ μ
    · refine Fin.cases ?_ ?_ ν
      · exact ⟨_, hH.congr_on fun x hx => (pullback_extremalKerrEndMap_entries hM hx).1⟩
      · intro j
        rcases h0i j with ⟨_, hj⟩
        refine ⟨_, (hj.mono_exp h2M (by norm_num)).congr_on fun x hx => ?_⟩
        exact (pullback_extremalKerrEndMap_entries hM hx).2.1 j |>.2.2.1
    · intro i
      refine Fin.cases ?_ ?_ ν
      · rcases h0i i with ⟨_, hi⟩
        refine ⟨_, (hi.mono_exp h2M (by norm_num)).congr_on fun x hx => ?_⟩
        exact (pullback_extremalKerrEndMap_entries hM hx).2.1 i |>.2.2.2
      · intro j
        rcases hl i with ⟨_, hli⟩
        rcases hl j with ⟨_, hlj⟩
        rcases hτ i with ⟨_, hτi⟩
        rcases hτ j with ⟨_, hτj⟩
        have hs1 : ∃ C, Decay2Bound4 (2 * M) (-1) C
            (fun x => kerrSchildProfile4 M a x * kerrSchildNullCov4 a x i.succ *
              kerrSchildNullCov4 a x j.succ) :=
          ⟨_, (hH.mul h2M hli).mul h2M hlj⟩
        rcases hs1 with ⟨_, hs1⟩
        have hs2 : ∃ C, Decay2Bound4 (2 * M) (-2) C
            (fun x => kerrSchildProfile4 M a x * kerrSchildNullCov4 a x j.succ *
              endTauDeriv4 M i x) :=
          ⟨_, (hH.mul h2M hlj).mul h2M hτi⟩
        rcases hs2 with ⟨_, hs2⟩
        have hs3 : ∃ C, Decay2Bound4 (2 * M) (-2) C
            (fun x => kerrSchildProfile4 M a x * kerrSchildNullCov4 a x i.succ *
              endTauDeriv4 M j x) :=
          ⟨_, (hH.mul h2M hli).mul h2M hτj⟩
        rcases hs3 with ⟨_, hs3⟩
        have hm1_plus_H : ∃ C, Decay2Bound4 (2 * M) 0 C
            (fun x => -1 + kerrSchildProfile4 M a x) :=
          ⟨_, (Decay2Bound4.const h2M (-1)).add (hH.mono_exp h2M (by norm_num))⟩
        rcases hm1_plus_H with ⟨_, hm1_plus_H⟩
        have hs4 : ∃ C, Decay2Bound4 (2 * M) (-2) C
            (fun x => (-1 + kerrSchildProfile4 M a x) * endTauDeriv4 M i x *
              endTauDeriv4 M j x) :=
          ⟨_, (hm1_plus_H.mul h2M hτi).mul h2M hτj⟩
        rcases hs4 with ⟨_, hs4⟩
        have htot := ((hs1.add (hs2.mono_exp h2M (by norm_num))).add
          (hs3.mono_exp h2M (by norm_num))).add (hs4.mono_exp h2M (by norm_num))
        refine ⟨_, htot.congr_on fun x hx => ?_⟩
        exact (pullback_extremalKerrEndMap_entries hM hx).2.2 i j
  choose C1 hC1 using fun p : Fin 4 × Fin 4 => hdiff p.1 p.2
  choose C2 hC2 using h0i
  let C_af : ℝ := 1 + (∑ p : Fin 4 × Fin 4, C1 p) + (∑ i : Fin 3, C2 i)
  have hC1_nn : ∀ p : Fin 4 × Fin 4, 0 ≤ C1 p := fun p => (hC1 p).C_nonneg
  have hC2_nn : ∀ i : Fin 3, 0 ≤ C2 i := fun i => (hC2 i).C_nonneg
  have hC_af_pos : 0 < C_af := by
    have h1 : 0 ≤ ∑ p : Fin 4 × Fin 4, C1 p := Finset.sum_nonneg fun p _ => hC1_nn p
    have h2 : 0 ≤ ∑ i : Fin 3, C2 i := Finset.sum_nonneg fun i _ => hC2_nn i
    dsimp only [C_af]; linarith
  have hle_C1 : ∀ μ ν : Fin 4, C1 (μ, ν) ≤ C_af := by
    intro μ ν
    have h1 : C1 (μ, ν) ≤ ∑ p : Fin 4 × Fin 4, C1 p :=
      Finset.single_le_sum (fun p _ => hC1_nn p) (Finset.mem_univ (μ, ν))
    have h2 : 0 ≤ ∑ i : Fin 3, C2 i := Finset.sum_nonneg fun i _ => hC2_nn i
    dsimp only [C_af]; linarith
  have hle_C2 : ∀ i : Fin 3, C2 i ≤ C_af := by
    intro i
    have h1 : 0 ≤ ∑ p : Fin 4 × Fin 4, C1 p := Finset.sum_nonneg fun p _ => hC1_nn p
    have h2 : C2 i ≤ ∑ j : Fin 3, C2 j :=
      Finset.single_le_sum (fun j _ => hC2_nn j) (Finset.mem_univ i)
    dsimp only [C_af]; linarith
  have hmono_C : ∀ {n : ℤ} {C : ℝ} {f : Vec4 → ℝ},
      Decay2Bound4 (2 * M) n C f → C ≤ C_af → Decay2Bound4 (2 * M) n C_af f := by
    intro n C f hf hle
    refine
      { C_nonneg := le_of_lt hC_af_pos
        smooth := hf.smooth
        val_le := fun x hx => le_trans (hf.val_le x hx)
          (mul_le_mul_of_nonneg_right hle (le_of_lt (zpow_pos (endRadius_pos_of_mem h2M hx) _)))
        d1_le := fun x hx k => le_trans (hf.d1_le x hx k)
          (mul_le_mul_of_nonneg_right hle (le_of_lt (zpow_pos (endRadius_pos_of_mem h2M hx) _)))
        d2_le := fun x hx j k => le_trans (hf.d2_le x hx j k)
          (mul_le_mul_of_nonneg_right hle (le_of_lt (zpow_pos (endRadius_pos_of_mem h2M hx) _))) }
  refine ⟨C_af, hC_af_pos, ?_, ?_⟩
  · intro μ ν; exact hmono_C (hC1 (μ, ν)) (hle_C1 μ ν)
  · intro i; exact hmono_C (hC2 i) (hle_C2 i)

/-- Verified asymptotic-end properties for `asymptoticallyFlatExtremalKerr4Impl`. -/
theorem extremalKerrAsymptoticEnd_props
    (M a : ℝ) (hM : 0 < M) (ha : |a| = M) :
    exteriorBall3 (2 * M) ⊆ extremalKerrExterior3 M ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (extremalKerrEndTau3 M) (exteriorBall3 (2 * M)) ∧
    (∃ R_cov > (1 : ℝ),
      ∀ q ∈ extremalKerrExterior3 M, R_cov < euclidNorm3 (ekPsi3Inv M q) →
        q ∈ exteriorBall3 (2 * M)) ∧
    (∀ B > 2 * M, ∃ R_B > (1 : ℝ),
      ∀ q ∈ exteriorBall3 (2 * M), euclidNorm3 q ≤ B →
        euclidNorm3 (ekPsi3Inv M q) ≤ R_B) ∧
    (∃ C_af > (0 : ℝ),
      let g_end : Sym2Field4 :=
        pullbackSym2_4 (stationaryEndMap4 (extremalKerrEndTau3 M) id) (kerrSchildKerrMetric4 M a)
      ∀ x ∈ stationaryCylinder4 (exteriorBall3 (2 * M)),
        let r : ℝ := euclidNorm3 (spatialProj4 x)
        (∀ μ ν : Fin 4, |g_end x μ ν - minkowskiMat4 μ ν| ≤ C_af / r) ∧
        (∀ i : Fin 3, |g_end x 0 i.succ| ≤ C_af / r ^ 2) ∧
        (∀ (k : Fin 3) (μ ν : Fin 4),
          |pderiv4 k.succ (fun z => g_end z μ ν) x| ≤ C_af / r ^ 2) ∧
        (∀ (k i : Fin 3), |pderiv4 k.succ (fun z => g_end z 0 i.succ) x| ≤ C_af / r ^ 3) ∧
        (∀ (j k : Fin 3) (μ ν : Fin 4),
          |pderiv4 j.succ (pderiv4 k.succ (fun z => g_end z μ ν)) x| ≤ C_af / r ^ 3) ∧
        (∀ (j k i : Fin 3),
          |pderiv4 j.succ (pderiv4 k.succ (fun z => g_end z 0 i.succ)) x| ≤ C_af / r ^ 4)) := by
  have hpsi_bound : ∀ q : Vec3, euclidNormSq3 (ekPsi3Inv M q) ≤ euclidNormSq3 q / M ^ 2 := by
    intro q
    unfold euclidNormSq3 ekPsi3Inv
    simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
    have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hM_ne : M ≠ 0 := ne_of_gt hM
    have hs_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have h2M2 : (0 : ℝ) < 2 * M ^ 2 := by positivity
    have hl : ((q 0 / (Real.sqrt 2 * M)) ^ 2 + (q 1 / (Real.sqrt 2 * M)) ^ 2 +
        (q 2 / M) ^ 2) * (2 * M ^ 2) = (q 0) ^ 2 + (q 1) ^ 2 + 2 * (q 2) ^ 2 := by
      field_simp [hM_ne, hs_ne]; rw [hs2]; ring
    have hr : ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2) / M ^ 2 * (2 * M ^ 2) =
        2 * (q 0) ^ 2 + 2 * (q 1) ^ 2 + 2 * (q 2) ^ 2 := by
      field_simp [hM_ne]
    nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  refine ⟨exteriorBall_twoM_sub_extremalKerrExterior3 hM, contDiffOn_extremalKerrEndTau3 hM,
    ?_, ?_, ?_⟩
  · refine ⟨2, by norm_num, fun q _ hgt => ?_⟩
    change (2 : ℝ) < Real.sqrt (euclidNormSq3 (ekPsi3Inv M q)) at hgt
    have hsq : 4 < euclidNormSq3 (ekPsi3Inv M q) := by
      have h1 := pow_lt_pow_left₀ hgt (by norm_num) two_ne_zero
      rwa [Real.sq_sqrt (euclidNormSq3_nonneg _), show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
    have hlt : 4 < euclidNormSq3 q / M ^ 2 := lt_of_lt_of_le hsq (hpsi_bound q)
    change (2 * M) ^ 2 < euclidNormSq3 q
    have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
    have := (lt_div_iff₀ hM2).mp hlt
    linarith
  · intro B _
    refine ⟨max 2 (B / M), lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun q _ hle => ?_⟩
    have hB_nn : 0 ≤ B := le_trans (euclidNorm3_nonneg q) hle
    have hq_sq : euclidNormSq3 q ≤ B ^ 2 := by
      rw [← sq_euclidNorm3]
      exact pow_le_pow_left₀ (euclidNorm3_nonneg q) hle 2
    have hpsi : euclidNormSq3 (ekPsi3Inv M q) ≤ (B / M) ^ 2 := by
      calc euclidNormSq3 (ekPsi3Inv M q) ≤ euclidNormSq3 q / M ^ 2 := hpsi_bound q
        _ ≤ B ^ 2 / M ^ 2 := div_le_div_of_nonneg_right hq_sq (sq_nonneg M)
        _ = (B / M) ^ 2 := (div_pow B M 2).symm
    calc euclidNorm3 (ekPsi3Inv M q)
        ≤ Real.sqrt ((B / M) ^ 2) := Real.sqrt_le_sqrt hpsi
      _ = B / M := Real.sqrt_sq (div_nonneg hB_nn (le_of_lt hM))
      _ ≤ max 2 (B / M) := le_max_right _ _
  · rcases exists_decay2_extremalKerrEndMetric hM ha with ⟨C_af, hC_pos, hC1, hC2⟩
    refine ⟨C_af, hC_pos, ?_⟩
    intro g_end x hx
    let R := euclidNorm3 (spatialProj4 x)
    have hz_inv : ∀ k : ℕ, C_af * R ^ (-(k : ℤ)) = C_af / R ^ k := by
      intro k
      rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro μ ν
      simpa only [div_eq_mul_inv, zpow_neg_one] using (hC1 μ ν).val_le x hx
    · intro i
      have h := (hC2 i).val_le x hx
      rw [show (-2 : ℤ) = -(2 : ℕ) by norm_num, hz_inv 2] at h
      exact h
    · intro k μ ν
      have h := (hC1 μ ν).d1_le x hx k
      rw [show (-1 : ℤ) - 1 = -(2 : ℕ) by norm_num, hz_inv 2] at h
      have hconst : pderiv4 k.succ (fun z => g_end z μ ν - minkowskiMat4 μ ν) x =
          pderiv4 k.succ (fun z => g_end z μ ν) x := by
        have hd_diff := (hC1 μ ν).differentiableAt hx
        have hfn : (fun z => g_end z μ ν) =
            fun z => (g_end z μ ν - minkowskiMat4 μ ν) + minkowskiMat4 μ ν := by
          ext z; ring
        rw [hfn, pderiv4_add hd_diff (differentiableAt_const _) k.succ, pderiv4_const, add_zero]
      rwa [← hconst]
    · intro k i
      have h := (hC2 i).d1_le x hx k
      rw [show (-2 : ℤ) - 1 = -(3 : ℕ) by norm_num, hz_inv 3] at h
      exact h
    · intro j k μ ν
      have h := (hC1 μ ν).d2_le x hx j k
      rw [show (-1 : ℤ) - 2 = -(3 : ℕ) by norm_num, hz_inv 3] at h
      have hopen := isOpen_endCylinder4 (2 * M)
      have hev : pderiv4 k.succ (fun z => g_end z μ ν - minkowskiMat4 μ ν) =ᶠ[nhds x]
          pderiv4 k.succ (fun z => g_end z μ ν) := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        have hd_diff := (hC1 μ ν).differentiableAt hy
        have hfn : (fun z => g_end z μ ν) =
            fun z => (g_end z μ ν - minkowskiMat4 μ ν) + minkowskiMat4 μ ν := by
          ext z; ring
        rw [hfn, pderiv4_add hd_diff (differentiableAt_const _) k.succ, pderiv4_const, add_zero]
      rwa [← pderiv4_eq_of_eventuallyEq hev j.succ]
    · intro j k i
      have h := (hC2 i).d2_le x hx j k
      rw [show (-2 : ℤ) - 2 = -(4 : ℕ) by norm_num, hz_inv 4] at h
      exact h

/-- Complete verified `AsymptoticallyFlatRotatingDegenerateVacuumExterior4` witness on 4D
Kerr–Schild extremal Kerr (`M > 0`, `|a| = M`) using the stationary logarithmic end shift
`Φ̂_end(t, y) = (t + M log ‖y‖², y)` on `{y ∈ ℝ³ | ‖y‖ > 2 M}`. -/
def asymptoticallyFlatExtremalKerr4Impl
    (M a : ℝ) (hM : 0 < M) (ha : |a| = M) :
    AsymptoticallyFlatRotatingDegenerateVacuumExterior4 :=
  let hp := extremalKerrAsymptoticEnd_props M a hM ha
  { toExterior := extremalKerrRotatingDegenerateExterior4 M a hM ha
    R_end := 2 * M
    R_end_pos := by positivity
    Q_end := exteriorBall3 (2 * M)
    Q_end_open := isOpen_exteriorBall3 (2 * M)
    Q_end_sub_Q := hp.1
    Φ_end := id
    Φ_end_inv := id
    τ_end := extremalKerrEndTau3 M
    Φ_end_smooth := fun i => (coordCLM3 i).contDiff.contDiffOn
    Φ_end_inv_smooth := fun i => (coordCLM3 i).contDiff.contDiffOn
    τ_end_smooth := hp.2.1
    Φ_end_maps := fun _ hy => hy
    Φ_end_inv_maps := fun _ hq => hq
    Φ_end_left_inv := fun _ _ => rfl
    Φ_end_right_inv := fun _ _ => rfl
    end_covers_outer := hp.2.2.1
    end_proper_at_infinity := hp.2.2.2.1
    C_af := Classical.choose hp.2.2.2.2
    C_af_pos := (Classical.choose_spec hp.2.2.2.2).1
    asymptotic_flatness_decay := (Classical.choose_spec hp.2.2.2.2).2 }

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
