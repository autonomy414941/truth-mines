module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SlabLogContrast
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSeamSlabs

/-!
# Log moments of independent Wilson slabs

The even-moment input uses only positive arguments for all logarithms and continuous
functions on compact spaces. We integrate the rational inequalities on
the original probability, allowing a uniform parameter to be optimized
after integration. The conclusions control every larger spatial cube.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSeamSlabs

open _root_.MeasureTheory WilsonTransfer MidbandAffinity SlabContrast WilsonShapeTwo WilsonSlabExit

section General

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {K : C(X × X, ℝ)}

def delta (K : C(X × X, ℝ)) (z : (X × X) × (X × X)) :=
  odds (twin K z) (twin K (swapBand z))

def value (K : C(X × X, ℝ)) (k : ℕ) (z : (X × X) × (X × X)) :=
  twin (short K K) z * (delta K z)^k

theorem int_value (hp : ∀ z, 0 < K z) (k : ℕ) :
    Integrable (value K k) ((μ.prod μ).prod (μ.prod μ)) := by
  have h : Continuous (delta K) := by
    change Continuous fun z : (X × X) × (X × X) =>
      Real.log (K z.1 * K z.2 / (K (z.2.1,z.1.2) * K (z.1.1,z.2.2)))
    exact (Continuous.div (by fun_prop) (by fun_prop)
      (fun _ => (mul_pos (hp _) (hp _)).ne')).log
        (fun _ => (div_pos (mul_pos (hp _) (hp _)) (mul_pos (hp _) (hp _))).ne')
  have g : Continuous (value K k) := by
    unfold value twin short
    fun_prop
  exact g.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {Q : Pair}

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem mass_identity {F : X × X → ℝ} (h : EndLaw μ μ Q F F) :
    (∫ z, bill F F z ∂(μ.prod μ).prod (μ.prod μ)) = Q.small^2 - Q.big := by
  have e := (two_slabs h.mf h.mg h.pf h.pg h.brief.1 h.full.1).2.2 rfl
  rw [h.brief.2, h.full.2] at e
  linarith only [e]

/-- Compare any quadratic, quartic and sextic combination to either
sign of the defect. The multiplier d is usually 1 or -1. -/
theorem compare_raw (h : EndLaw μ μ Q K K) (hp : ∀ z, 0 < K z)
    {d a b c : ℝ} (hpoly : ∀ x, d * defect x ≤ a*x^2+b*x^4+c*x^6) :
    let m := fun n => (∫ z, value K n z ∂(μ.prod μ).prod (μ.prod μ)) / Q.small^2
    d*(1-Q.big/Q.small^2) ≤ a*m 2 + b*m 4 + c*m 6 := by
  let ν := (μ.prod μ).prod (μ.prod μ)
  have hi : Integrable (bill K K) ν :=
    (two_slabs h.mf h.mg h.pf h.pg h.brief.1 h.full.1).1
  have hv (k : ℕ) : Integrable (value K k) ν := int_value hp k
  have h1 := (hv 2).const_mul a
  have h2 := (hv 4).const_mul b
  have h3 := (hv 6).const_mul c
  have h12 : Integrable (fun z => a*value K 2 z+b*value K 4 z) ν := h1.add h2
  have le : (∫ z, d * bill K K z ∂ν) ≤
      ∫ z, a*value K 2 z + b*value K 4 z + c*value K 6 z ∂ν := by
    apply integral_mono (hi.const_mul d) (h12.add h3)
    intro z
    have ht (p) : 0 < twin K p := mul_pos (hp _) (hp _)
    have hs : 0 ≤ twin (short K K) z :=
      (mul_pos (mul_pos (hp _) (hp _)) (mul_pos (hp _) (hp _))).le
    have hc : cost K K z = defect (delta K z) := loss_defect (ht _) (ht _)
    dsimp only [bill, value, Pi.add_apply]
    rw [hc]
    linarith only [mul_le_mul_of_nonneg_left (hpoly (delta K z)) hs]
  rw [integral_const_mul, integral_add h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul] at le
  rw [show (∫ z, bill K K z ∂ν) = Q.small^2-Q.big from mass_identity h] at le
  dsimp only
  have hs := pow_pos Q.s 2
  rw [show 1-Q.big/Q.small^2 = (Q.small^2-Q.big)/Q.small^2 from by
    rw [sub_div, div_self hs.ne'],
    ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
    ← add_div, ← add_div, div_le_div_iff_of_pos_right hs]
  exact le

end General

variable (N t : ℕ) [NeZero t] {β : ℝ}

def moment (β : ℝ) (k : ℕ) : ℝ :=
  let μ := sunProductHaar N (WilsonTransfer.SliceLink (side t))
  let K := band N (side t) β t
  (∫ z, value K k z ∂(μ.prod μ).prod (μ.prod μ)) / (original N β (2*t)).small^2

theorem upper (hβ : 0 ≤ β) (a : ℝ) :
    lossMean N t β ≤ moment N t β 2 / 2 -
      (5/24)*((2*a-a^2)*moment N t β 4 - (5/12)*a^2*moment N t β 6) := by
  have h := compare_raw (ends N t hβ) (positive_band N (side t) β t)
    (d := 1) (a := 1/2) (b := -(5/24)*(2*a-a^2)) (c := (5/24)*(5/12)*a^2)
    (fun x => by linarith only [majorant x a])
  rw [lossMean_eq N t hβ]
  unfold moment
  dsimp only at h ⊢
  linarith only [h]

theorem lower (hβ : 0 ≤ β) (a : ℝ) :
    (-moment N t β 2+25*((2*a-a^2)*moment N t β 2 -
      (2/5)*a^2*moment N t β 4))/48 ≤ lossMean N t β := by
  have h := compare_raw (ends N t hβ) (positive_band N (side t) β t)
    (d := -1) (a := (1-25*(2*a-a^2))/48) (b := 25*(2/5)*a^2/48) (c := 0)
    (fun x => by linarith only [minorant x a])
  rw [lossMean_eq N t hβ]
  unfold moment
  dsimp only at h ⊢
  linarith only [h]

theorem lower_large (hβ : 0 ≤ β) (a : ℝ) :
    (2*a-2*a^2)*moment N t β 2-a^2*moment N t β 4 ≤ lossMean N t β := by
  have h := compare_raw (ends N t hβ) (positive_band N (side t) β t)
    (d := -1) (a := -(2*a-2*a^2)) (b := a^2) (c := 0)
    (fun x => by linarith only [large_minorant x a])
  rw [lossMean_eq N t hβ]
  unfold moment
  dsimp only at h ⊢
  linarith only [h]

theorem seam_of_loss (hβ : 0 ≤ β) {u j : ℝ} (h : lossMean N t β ≤ j)
    (he : 1 ≤ Real.exp u * (1-j)) : seam N β (2*t) ≤ u := by
  rw [lossMean_eq N t hβ] at h
  let Q := original N β (2*t)
  have hb : (1-j)*Q.small^2 ≤ Q.big :=
    (le_div_iff₀ (pow_pos Q.s 2)).mp (by unfold Q; linarith only [h])
  change Real.log (Q.small^2/Q.big) ≤ _
  rw [Real.log_le_iff_le_exp (div_pos (pow_pos Q.s _) Q.b), div_le_iff₀ Q.b]
  calc
    _ ≤ Real.exp u * (1-j) * Q.small^2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right he (sq_nonneg Q.small)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le

theorem small_input (hβ : 0 ≤ β) (h : lossMean N t β ≤ 0.029554) :
    seam N β (2*t) ≤ 0.03 := by
  refine seam_of_loss N t hβ h ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.03) 4) (by norm_num))
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem large_input (hβ : 0 ≤ β) (h : lossMean N t β ≤ 0.043524) :
    seam N β (2*t) ≤ 0.0445 := by
  refine seam_of_loss N t hβ h ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0445) 4) (by norm_num))
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exit {L : ℕ} [NeZero L] {r a : ℝ} (hβ : 0 ≤ β)
    (h : moment N t β 2 / 2 - (5/24)*((2*a-a^2)*moment N t β 4 -
      (5/12)*a^2*moment N t β 6) ≤ 0.043524)
    (hr : 0 ≤ r) (ht : r*↑(2*t) ≤ 0.00212) (hL : 2*(2*t) ≤ L) :
    Anchor N hβ L (Real.exp (-r)) :=
  even_large_rate hβ (large_input N t hβ ((upper N t hβ a).trans h)) hr ht hL

theorem exit_fast {L : ℕ} [NeZero L] {r : ℝ} (hβ : 0 ≤ β)
    (h : moment N t β 2 ≤ 0.059108) (hr : 0 ≤ r) (ht : r*↑(2*t) ≤ 0.276)
    (hL : 2*(2*t) ≤ L) : Anchor N hβ L (Real.exp (-r)) :=
  even_fast_rate hβ (small_input N t hβ
    ((upper N t hβ 0).trans (by linarith only [h]))) hr ht hL

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSeamSlabs
