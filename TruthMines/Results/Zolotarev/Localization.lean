module

public import TruthMines.Results.Zolotarev.Statement
public import TruthMines.Results.Zolotarev.Radial

/-!
# Localization of tests normalized at the origin
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open scoped ContDiff

variable {p i d : ℕ} {R L H : ℝ} {x : Space d} {f χ : Space d → ℝ}

lemma term (h : Anchored f p L) (c : Cutoff χ p R) (hR : 0 < R)
    (hx : ‖x‖ ≤ 2*R) (hi : i ≤ p) :
    ‖iteratedFDeriv ℝ i χ x‖ * ‖iteratedFDeriv ℝ (p-i) f x‖ ≤ (Real.exp 32)^p * L := by
  have hn := h.nonneg
  have hb : ‖iteratedFDeriv ℝ (p-i) f x‖ ≤ L * (2*R)^i / i.factorial :=
    (h.jet (Nat.sub_add_cancel hi) x).trans (by gcongr)
  refine (mul_le_mul (c.deriv i hi x hx) hb (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = ((p*32:ℝ)^i / i.factorial) * L := by
      rw [div_pow,mul_pow (2:ℝ),mul_pow (p:ℝ),show (32:ℝ) = 2*16 by norm_num,mul_pow,
        mul_pow (2:ℝ)]
      field_simp
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp _ (by positivity) i) hn

lemma local_pos : 0 < localConstant := by unfold localConstant; positivity

theorem Anchored.localize (h : Anchored f p L) (c : Cutoff χ p R) (hR : 0 < R) :
    Smooth (fun x => χ x * f x) p (localConstant^p * L) := by
  have hn := h.nonneg
  refine ⟨c.regular.mul h.regular,fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ 2*R
  · refine (norm_iteratedFDeriv_mul_le c.regular h.regular x (n := p) (by simp)).trans
      ((sum_le_sum (g := fun i => (p.choose i:ℝ) * (Real.exp 32^p * L)) ?_).trans_eq ?_)
    · intro i hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (term h c hR hx (Nat.le_of_lt_succ (mem_range.mp hi)))
        (by positivity)
    rw [← sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat,
      localConstant,mul_pow,mul_assoc]
  have he : (fun y => χ y * f y) =ᶠ[𝓝 x] fun _ => 0 :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds (not_le.mp hx))).mono
      fun y hy => by simp [c.outer y hy]
  rw [(he.iteratedFDeriv ℝ p).eq_of_nhds]
  cases p with
  | zero => simp [hn]
  | succ n =>
    rw [iteratedFDeriv_const_of_ne (by omega)]
    simp only [Pi.zero_apply,norm_zero]
    exact mul_nonneg (pow_nonneg local_pos.le _) hn

lemma Smooth.sub {g : Space d → ℝ} (h : Smooth f p L) (k : Smooth g p H) :
    Smooth (f - g) p (L + H) := by
  refine ⟨h.regular.sub k.regular,fun x => ?_⟩
  rw [iteratedFDeriv_sub (h.regular.of_le (by simp)) (k.regular.of_le (by simp)),Pi.sub_apply]
  exact (norm_sub_le ..).trans (add_le_add (h.bound x) (k.bound x))

end TruthMines.Zolotarev
