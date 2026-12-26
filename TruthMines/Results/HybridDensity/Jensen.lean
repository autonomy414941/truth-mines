module

public import TruthMines.Results.HybridDensity.Crowd
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.LocalCount
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Multiplicity and the local Jensen bound

A mark consists of a primitive character, a point of the plane, and a
zero-based index smaller than the local analytic multiplicity.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

open Complex Finset Metric MeromorphicOn
open TruthMines.Core.NumberTheory.Analytic
open scoped Classical

abbrev Mark := Twist × ℂ × ℕ

def ordinate (p : Mark) := p.2.1.im
def abscissa (p : Mark) := p.2.1.re

theorem zero_mark {F : Twist → ℂ → ℂ} {p : Mark}
    (hm : p.2.2 < analyticOrderNatAt (F p.1) p.2.1) :
    F p.1 p.2.1 = 0 := by
  by_contra h
  by_cases ha : AnalyticAt ℂ (F p.1) p.2.1
  · simp [analyticOrderNatAt, ha.analyticOrderAt_eq_zero.mpr h] at hm
  · simp [analyticOrderNatAt_of_not_analyticAt ha] at hm

private theorem card_marks_le (S : Finset Mark) (x : Twist) (f : ℂ → ℂ)
    (hx : ∀ p ∈ S, p.1 = x) (hm : ∀ p ∈ S, p.2.2 < analyticOrderNatAt f p.2.1) :
    S.card ≤ ∑ z ∈ S.image (fun p => p.2.1), analyticOrderNatAt f z := by
  let g (p : Mark) := p.2.1
  change S.card ≤ ∑ z ∈ S.image g, _
  have he : S.card = ∑ z ∈ S.image g, (S.filter (fun p => g p = z)).card := by
    simpa using (sum_fiberwise_of_maps_to (s := S) (t := S.image g) (g := g)
      (fun p hp => mem_image_of_mem g hp) (fun _ => (1:ℕ))).symm
  rw [he]
  refine sum_le_sum fun z _ => ?_
  let I := S.filter (fun p => g p = z)
  have hi (p : Mark) (hp : p ∈ I) : p = (x, z, p.2.2) := by
    obtain ⟨hp', he⟩ := mem_filter.mp hp
    change p.2.1 = z at he
    exact Prod.ext (hx p hp') (Prod.ext he rfl)
  have hj : Set.InjOn (fun p : Mark => p.2.2) (↑I : Set Mark) := by
    intro p hp q hq he
    exact (hi p hp).trans ((congrArg (fun m : ℕ => (x, z, m)) he).trans (hi q hq).symm)
  have hsub : I.image (fun p => p.2.2) ⊆ range (analyticOrderNatAt f z) := by
    intro m h
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    obtain ⟨hp', he⟩ := mem_filter.mp hp
    change p.2.1 = z at he
    rw [mem_range, ← he]
    exact hm _ hp'
  simpa only [card_image_of_injOn hj, card_range] using card_le_card hsub

private theorem jensen_marks {S : Finset Mark} {x : Twist} {t : ℝ}
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hdisc : ∀ p ∈ S, p.2.1 ∈ closedBall (dirichletZeroCenter t) (29 / 16))
    (hx : ∀ p ∈ S, p.1 = x) (hm : ∀ p ∈ S, p.2.2 < analyticOrderNatAt f p.2.1)
    {B L : ℝ} (hB : 1 ≤ B)
    (hlo : 1 ≤ ‖f (dirichletZeroCenter t)‖ * L)
    (hhi : ∀ w : ℂ, ‖w - dirichletZeroCenter t‖ ≤ 15 / 8 → ‖f w‖ ≤ B) :
    (S.card : ℝ) ≤ Real.log (B * L) / Real.log (30 / 29) := by
  let c := dirichletZeroCenter t
  have hne : f c ≠ 0 := by
    intro he
    change 1 ≤ ‖f c‖ * L at hlo
    norm_num [he] at hlo
  have ha : AnalyticOnNhd ℂ f (closedBall c |15 / 8|) := fun w _ => hf.analyticAt w
  have hj := ha.sum_divisor_le (r := (29 / 16 : ℝ)) (R := (15 / 8 : ℝ))
    (by norm_num) (by norm_num) hB hne (fun w hw => hhi w (by
      simpa only [mem_closedBall_iff_norm, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 8)]
        using sphere_subset_closedBall hw))
  rw [show |(29 / 16 : ℝ)| = 29 / 16 by norm_num,
    show (15 / 8 : ℝ) / (29 / 16) = 30 / 29 by norm_num] at hj
  have hd := sum_analyticOrderNat_le_disc hf c (29 / 16) (S.image (fun p => p.2.1))
    (by intro z hz; obtain ⟨p, hp, rfl⟩ := mem_image.mp hz; exact hdisc _ hp)
  have hn : (S.card : ℤ) ≤ ∑ᶠ z, divisor f (closedBall c (29 / 16)) z := by
    refine le_trans ?_ hd
    exact_mod_cast card_marks_le S x f hx hm
  have hh : B / ‖f c‖ ≤ B * L := by
    rw [div_le_iff₀ (norm_pos_iff.mpr hne), mul_assoc, mul_comm L]
    exact le_mul_of_one_le_right (by linarith) hlo
  refine le_trans (by exact_mod_cast hn) (hj.trans ?_)
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos (by linarith) (norm_pos_iff.mpr hne)) hh)
    (Real.log_nonneg (by norm_num))

theorem windowMass_bound {S : Finset Mark} {F : Twist → ℂ → ℂ} {T B : ℝ} {m : ℕ}
    (hT : 2 ≤ T) (hB : 1 ≤ B)
    (hc : ∀ p ∈ S, ((p.1.q : ℝ) * (1 + |ordinate p|)) ≤ T)
    (hσ : ∀ p ∈ S, 1 / 2 ≤ abscissa p ∧ abscissa p ≤ 1)
    (hm : ∀ p ∈ S, p.2.2 < analyticOrderNatAt (F p.1) p.2.1)
    (hf : ∀ p ∈ S, Differentiable ℂ (F p.1))
    (hlo : ∀ p ∈ S, ∀ s : ℂ, s.re = 2 → 1 ≤ ‖F p.1 s‖ * B)
    (hhi : ∀ p ∈ S, ∀ s : ℂ, 1 / 8 ≤ s.re → s.re ≤ 4 →
      ‖F p.1 s‖ ≤ B * ((p.1.q : ℝ) * (1 + |s.im|)) ^ m)
    (x : Twist) (v : ℝ) :
    windowMass S Prod.fst ordinate x v ≤
      Real.log (B * (4 * T) ^ m * B) / Real.log (30 / 29) := by
  let U := S.filter (fun p => p.1 = x ∧ |ordinate p - v| ≤ 1)
  change (U.card : ℝ) ≤ _
  have hM : 1 ≤ B * (4 * T) ^ m := one_le_mul_of_one_le_of_one_le hB
    (one_le_pow₀ (by linarith))
  rcases U.eq_empty_or_nonempty with he | ⟨p, hp⟩
  · rw [he, card_empty, Nat.cast_zero]
    exact div_nonneg (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hM hB))
      (Real.log_nonneg (by norm_num))
  obtain ⟨hpS, hpx, hpv⟩ := mem_filter.mp hp
  have hdisc (l : Mark) (hl : l ∈ U) : l.2.1 ∈ closedBall (dirichletZeroCenter v) (29 / 16) := by
    obtain ⟨hlS, _, hlv⟩ := mem_filter.mp hl
    exact mem_dirichlet_jensen_disk (hσ _ hlS).1 (hσ _ hlS).2 hlv
  refine jensen_marks (x := x) (hf p hpS) hdisc (fun l hl => (mem_filter.mp hl).2.1) ?_
    hM (hlo p hpS _ (dirichletZeroCenter_re _)) ?_
  · intro l hl
    obtain ⟨hlS, hlx, _⟩ := mem_filter.mp hl
    rw [hpx, ← hlx]
    exact hm _ hlS
  · intro w hw
    have hr := (Complex.abs_re_le_norm _).trans hw
    have hi := (Complex.abs_im_le_norm _).trans hw
    rw [sub_re, dirichletZeroCenter_re, abs_le] at hr
    rw [sub_im, dirichletZeroCenter_im] at hi
    have hi' : |w.im| ≤ |ordinate p| + 3 := by
      have h := abs_sub_le w.im v (ordinate p)
      rw [abs_sub_comm v] at h
      linarith [abs_sub_abs_le_abs_sub w.im (ordinate p)]
    have hh : (p.1.q : ℝ) * (1 + |w.im|) ≤ 4 * T := by
      calc
        _ ≤ (p.1.q : ℝ) * (4 * (1 + |ordinate p|)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [abs_nonneg (ordinate p)]
        _ ≤ _ := by linarith [hc p hpS]
    exact (hhi p hpS w (by linarith) (by linarith)).trans (by gcongr)

theorem crowd_bound {S : Finset Mark} {F : Twist → ℂ → ℂ} {T B ε : ℝ} {m : ℕ}
    (hT : 2 ≤ T) (hB : 1 ≤ B) (hε : 0 < ε)
    (hc : ∀ p ∈ S, ((p.1.q : ℝ) * (1 + |ordinate p|)) ≤ T)
    (hσ : ∀ p ∈ S, 1 / 2 ≤ abscissa p ∧ abscissa p ≤ 1)
    (hm : ∀ p ∈ S, p.2.2 < analyticOrderNatAt (F p.1) p.2.1)
    (hf : ∀ p ∈ S, Differentiable ℂ (F p.1))
    (hlo : ∀ p ∈ S, ∀ s : ℂ, s.re = 2 → 1 ≤ ‖F p.1 s‖ * B)
    (hhi : ∀ p ∈ S, ∀ s : ℂ, 1 / 8 ≤ s.re → s.re ≤ 4 →
      ‖F p.1 s‖ ≤ B * ((p.1.q : ℝ) * (1 + |s.im|)) ^ m)
    (j : Mark) :
    crowd S Prod.fst ordinate j ≤
      (rowConstant * ((Real.log (B * 4 ^ m * B) + (m : ℝ) / ε) / Real.log (30 / 29))) *
      T ^ ε := by
  have hm' : 1 ≤ B * (4 * T) ^ m * B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (by linarith))) hB
  have hr := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 30 / 29)
  have ht : 1 ≤ T := by linarith
  have hpos : 0 ≤ Real.log (B * 4 ^ m * B) := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (by norm_num))) hB)
  refine (crowd_le _ _ _ (div_nonneg (Real.log_nonneg hm') hr)
    (windowMass_bound hT hB hc hσ hm hf hlo hhi) j).trans ?_
  rw [mul_assoc rowConstant, div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_left _ rowConstant_nonneg
  apply div_le_div_of_nonneg_right _ hr
  rw [show B * (4 * T) ^ m * B = B * 4 ^ m * B * T ^ m by rw [mul_pow]; ring,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, add_mul]
  refine add_le_add (le_mul_of_one_le_right hpos (Real.one_le_rpow ht hε.le)) ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Real.log_le_rpow_div (by linarith) hε) (by positivity)

end TruthMines.Results.HybridDensity

