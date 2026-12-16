module

public import TruthMines.WalshGrowth.Cube
public import TruthMines.AdderSquare.TwoPoint
public import Mathlib.Analysis.MeanInequalities

/-!
# Mixed Fourier estimates on a block of variables
-/

@[expose] public section

noncomputable section

namespace TruthMines.WalshGrowth

open Finset Real
open scoped Classical BigOperators

open TruthMines.AdderSquare

private theorem avg_minkowski {Ω : Type*} [Fintype Ω] {p : ℝ} (hp : 1 ≤ p)
    (f g : Ω → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (𝔼 i, (f i + g i)^p)^(1/p) ≤ (𝔼 i, f i^p)^(1/p) + (𝔼 i, g i^p)^(1/p) := by
  simp only [Fintype.expect_eq_sum_div_card, div_rpow (sum_nonneg (fun i _ => Real.rpow_nonneg (add_nonneg (hf i) (hg i)) p) : 0 ≤ ∑ i, (f i + g i)^p)
    (by positivity : 0 ≤ (Fintype.card Ω : ℝ)), div_rpow (sum_nonneg (fun i _ => Real.rpow_nonneg (hf i) p) : 0 ≤ ∑ i, f i^p)
    (by positivity : 0 ≤ (Fintype.card Ω : ℝ)), div_rpow (sum_nonneg (fun i _ => Real.rpow_nonneg (hg i) p) : 0 ≤ ∑ i, g i^p)
    (by positivity : 0 ≤ (Fintype.card Ω : ℝ)), ← add_div]
  exact div_le_div_of_nonneg_right (Real.Lp_add_le_of_nonneg _ hp (fun i _ => hf i)
    (fun i _ => hg i)) (by positivity)

private theorem holder_avg {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f g : Ω → ℝ)
    {p q : ℝ} (h : Real.HolderConjugate p q) :
    (𝔼 i, f i * g i) ≤ (𝔼 i, |f i|^p)^(1/p) * (𝔼 i, |g i|^q)^(1/q) := by
  simp only [Fintype.expect_eq_sum_div_card]
  have hN : 0 < (Fintype.card Ω : ℝ) := by positivity
  rw [div_rpow (by positivity) hN.le, div_rpow (by positivity) hN.le, div_mul_div_comm,
    ← Real.rpow_add hN, one_div, one_div, h.inv_add_inv_eq_one, Real.rpow_one]
  simpa only [one_div] using div_le_div_of_nonneg_right (Real.inner_le_Lp_mul_Lq univ f g h) hN.le

private theorem tensor_step {Ω : Type*} [Fintype Ω] {q : ℝ} (hq : 2 ≤ q) (f g : Ω → ℝ) :
    (𝔼 i, sym q (f i) (g i))^(2/q) ≤
      (𝔼 i, |f i|^q)^(2/q) + (q-1)*(𝔼 i, |g i|^q)^(2/q) := by
  have hp : 0 < q := by linarith
  have ht : 0 ≤ q-1 := by linarith
  have hp' : 0 < q/2 := by positivity
  have he (x : ℝ) : (x^2)^(q/2) = |x|^q := by
    rw [← sq_abs x, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; ring
  calc
    _ ≤ (𝔼 i, (f i ^2 + (q-1)*g i ^2)^(q/2))^(1/(q/2)) := by
      rw [show 1/(q/2) = 2/q by ring]
      apply Real.rpow_le_rpow (expect_nonneg fun _ _ => sym_nonneg ..) _
        (by positivity)
      apply expect_le_expect
      intro i _
      have h := Real.rpow_le_rpow (Real.rpow_nonneg (sym_nonneg ..) _)
        (bonami hq (f i) (g i)) hp'.le
      rwa [← Real.rpow_mul (sym_nonneg ..), show 2/q * (q/2) = 1 by field_simp, Real.rpow_one] at h
    _ ≤ _ := by
      have hh := avg_minkowski (by linarith : 1 ≤ q/2) (fun i => f i ^2)
        (fun i => (q-1)*g i ^2) (fun _ => by positivity) (fun _ => by positivity)
      simp only [Real.mul_rpow ht (sq_nonneg _), he, ← mul_expect,
        show 1/(q/2) = 2/q by ring] at hh
      rw [show 1/(q/2) = 2/q by ring]
      rwa [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht,
        show q/2 * (2/q) = 1 by field_simp, Real.rpow_one] at hh

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem bonami_cube {q : ℝ} (hq : 2 ≤ q) (U : Finset ι) (a : Finset ι → ℝ) :
    (𝔼 y, |poly U a (sign ∘ y)|^q)^(2/q) ≤
      ∑ S ∈ U.powerset, (a S)^2 * (q-1)^S.card := by
  have hp : 0 < q := by linarith
  induction U using Finset.induction_on generalizing a with
  | empty =>
    simp [poly, ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp.ne']
  | @insert i U hi ih =>
    let b (S : Finset ι) := a (insert i S)
    rw [refresh i]
    have h (y : ι → Bool) : (𝔼 j, |poly (insert i U) a (sign ∘ Function.update y i j)|^q) =
        sym q (poly U a (sign ∘ y)) (poly U b (sign ∘ y)) := by
      rw [bool_avg, poly_sign _ _ hi, poly_sign _ _ hi]
      simp [sign, sym, b, sub_eq_add_neg]
    simp_rw [h]
    refine (tensor_step hq _ _).trans ?_
    refine (add_le_add (ih a) (mul_le_mul_of_nonneg_left (ih b) (by linarith))).trans_eq ?_
    rw [cube_split _ _ hi, mul_sum]
    congr 1
    refine sum_congr rfl fun S hS => ?_
    rw [card_insert_of_notMem (fun h => hi (mem_powerset.mp hS h)), pow_succ]
    unfold b
    ring

theorem cube_pairing (U : Finset ι) (a b : Finset ι → ℝ) :
    (𝔼 y, poly U a (sign ∘ y) * poly U b (sign ∘ y)) =
      ∑ S ∈ U.powerset, a S * b S := by
  induction U using Finset.induction_on generalizing a b with
  | empty => simp [poly]
  | @insert i U hi ih =>
    rw [refresh i, cube_split _ _ hi, ← ih a b, ← ih (fun S => a (insert i S))
      (fun S => b (insert i S)), ← expect_add_distrib]
    refine expect_congr rfl fun y _ => ?_
    simp only [bool_avg, poly_sign _ _ hi, sign, Bool.false_eq_true, ↓reduceIte]
    ring

/-- Critical exponent for a level and square of its noise parameter. -/
def pr (r : ℝ) := 2*r/(r+1)

def noise (s : ℝ) := (s-1)/(s+1)

lemma pr_pos {s : ℝ} (hs : 0 < s) : 0 < pr s := by unfold pr; positivity

lemma noise_pos {s : ℝ} (hs : 1 < s) : 0 < noise s := by
  unfold noise
  exact div_pos (by linarith) (by linarith)

theorem weighted_cube (U : Finset ι) (a : Finset ι → ℝ) {s : ℝ} (hs : 1 < s) :
    (∑ S ∈ U.powerset, (a S)^2 * (noise s)^S.card)^(s/(s+1)) ≤
      𝔼 y, |poly U a (sign ∘ y)|^pr s := by
  let q := 2*s/(s-1)
  have h0 : 0 < s := by linarith
  have he : 0 < s-1 := by linarith
  have hq : 2 ≤ q := (le_div_iff₀ he).mpr (by linarith)
  have hp := pr_pos h0
  have hc : Real.HolderConjugate (pr s) q := by
    refine Real.holderConjugate_iff.mpr ⟨?_,?_⟩
    · exact (lt_div_iff₀ (by positivity : 0 < s+1)).mpr (by linarith)
    · unfold q pr
      field_simp
      ring
  let b (S : Finset ι) := a S * (noise s)^S.card
  let W := ∑ S ∈ U.powerset, (a S)^2 * (noise s)^S.card
  have ht := noise_pos hs
  have hpair := cube_pairing U a b
  have hp' : W = ∑ S ∈ U.powerset, a S * b S := by
    unfold W b
    exact sum_congr rfl fun _ _ => by ring
  have hn : ∑ S ∈ U.powerset, b S^2 * (q-1)^S.card = W := by
    have hx : noise s * (q-1) = 1 := by unfold q noise; field_simp; ring
    refine sum_congr rfl fun S _ => ?_
    unfold b
    rw [mul_pow, pow_two ((noise s)^_), mul_assoc, mul_assoc, ← mul_pow, hx, one_pow, mul_one]
  let X := 𝔼 y, |poly U a (sign ∘ y)|^pr s
  let Y := 𝔼 y, |poly U b (sign ∘ y)|^q
  have hX : 0 ≤ X := expect_nonneg fun _ _ => by positivity
  have hY : 0 ≤ Y := expect_nonneg fun _ _ => by positivity
  have h1 : W ≤ X^(1/pr s) * Y^(1/q) := by
    rw [hp', ← hpair]
    exact holder_avg (fun y => poly U a (sign ∘ y)) (fun y => poly U b (sign ∘ y)) hc
  have h2 : (Y^(1/q))^2 ≤ W := by
    rw [← hn, ← Real.rpow_mul_natCast hY, show 1/q * ((2:ℕ):ℝ) = 2/q by push_cast; ring]
    exact bonami_cube hq _ _
  have hw : 0 ≤ W := by unfold W; positivity
  have h3 : W ≤ (X^(1/pr s))^2 := by
    rcases hw.eq_or_lt with heq|hpw
    · rw [← heq]; positivity
    apply le_of_mul_le_mul_right _ hpw
    have hh := pow_le_pow_left₀ hw h1 2
    rw [mul_pow, pow_two W] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h4 := Real.rpow_le_rpow hw h3 (by positivity : 0 ≤ s/(s+1))
  rwa [← Real.rpow_mul_natCast hX, ← Real.rpow_mul hX,
    show 1/pr s * ((2:ℕ):ℝ) * (s/(s+1)) = 1 by push_cast; unfold pr; field_simp,
    Real.rpow_one] at h4

end TruthMines.WalshGrowth
