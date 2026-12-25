module

public import TruthMines.Results.UserGap.Quartic
public import TruthMines.Results.UserGap.Loss

/-!
# How much can biases lower the probability of a constant column?
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.UserGap

open Finset Function Real
open scoped Classical

variable {h : ℕ}

def flatRatio (y : Fin h → ℝ) :=
  ((∏ i, (1+y i))+(∏ i, (1-y i)))/2

def energy (y : Fin h → ℝ) := ∑ i, (y i)^2

private theorem product_lower (y : Fin h → ℝ) (hy : ∀ i, |y i| ≤ 1) (s : Finset (Fin h)) :
    1-∑ i ∈ s, (y i)^2 ≤ ∏ i ∈ s, (1-(y i)^2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,sum_insert ha]
    have hn : (y a)^2 ≤ 1 := by simpa only [one_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hy a) 2
    linarith only [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hn),
      mul_nonneg (sq_nonneg (y a)) (sum_nonneg (s := s) fun i _ ↦ sq_nonneg (y i))]

private theorem general (y : Fin h → ℝ) (hy : ∀ i, |y i| ≤ 1) :
    0 ≤ flatRatio y ∧ 1-energy y ≤ flatRatio y := by
  let a := ∏ i, (1+y i)
  let b := ∏ i, (1-y i)
  have ha : 0 ≤ a := prod_nonneg fun i _ ↦ by linarith [(abs_le.mp (hy i)).1]
  have hb : 0 ≤ b := prod_nonneg fun i _ ↦ sub_nonneg.mpr (abs_le.mp (hy i)).2
  have he : a*b = ∏ i, (1-(y i)^2) := by
    unfold a b
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun _ _ ↦ by ring
  have hu : a*b ≤ 1 := by
    rw [he]
    exact prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr
      (by simpa only [one_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hy i) 2))
      (fun i _ ↦ sub_le_self _ (sq_nonneg _))
  change 0 ≤ (a+b)/2 ∧ _
  refine ⟨by positivity, (product_lower y hy univ).trans ?_⟩
  rw [← he]
  change a*b ≤ (a+b)/2
  by_contra! h
  nlinarith [sq_nonneg (a-b),mul_pos (sub_pos.mpr h) (by linarith : 0 < a*b+(a+b)/2)]

private theorem three (y : Fin 3 → ℝ) : 1-1/2*energy y ≤ flatRatio y := by
  norm_num [flatRatio,energy,Fin.prod_univ_succ, Fin.sum_univ_succ]
  linarith only [sq_nonneg (y 0+y 1+y 2)]

private theorem four (y : Fin 4 → ℝ) (h0 : 0 ≤ flatRatio y) :
    1-5/8*energy y ≤ flatRatio y := by
  rcases le_or_gt 2 (energy y) with hh|hh
  · linarith
  have hn : 0 ≤ energy y := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hq := mul_nonneg hn (sub_nonneg.mpr hh.le)
  norm_num [flatRatio, energy, Fin.prod_univ_succ, Fin.sum_univ_succ] at hq ⊢
  linarith only [four_product (y 0) (y 1) (y 2) (y 3),sq_nonneg (y 0+y 1+y 2+y 3),hq]

private theorem five (y : Fin 5 → ℝ) (h0 : 0 ≤ flatRatio y) :
    1-3/4*energy y ≤ flatRatio y := by
  rcases le_or_gt (4/3) (energy y) with hh|hh
  · linarith
  have hn : 0 ≤ energy y := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hq := mul_nonneg hn (sub_nonneg.mpr hh.le)
  norm_num [flatRatio, energy, Fin.prod_univ_succ, Fin.sum_univ_succ] at hq ⊢
  linarith only [five_products (y 0) (y 1) (y 2) (y 3) (y 4),
    sq_nonneg (y 0+y 1+y 2+y 3+y 4),hq]

theorem deficit (y : Fin h → ℝ) (hy : ∀ i, |y i| ≤ 1) :
    1-coeff h*energy y ≤ flatRatio y := by
  obtain ⟨hn,hl⟩ := general y hy
  unfold coeff
  split_ifs with h₃ h₄ h₅
  · subst h; exact three y
  · subst h; exact four y hn
  · subst h; exact five y hn
  rwa [one_mul]

theorem energy_bound (hh : 3 ≤ h) (y : Fin h → ℝ) (hy : ∀ i, |y i| ≤ 1) :
    slope h * (q h - q h * flatRatio y) ≤ energy y / (2*h) := by
  have h₀ : 0 < h := by omega
  have hc := coeff_pos h
  unfold slope q
  field_simp
  linarith only [deficit y hy]

end TruthMines.Results.UserGap
