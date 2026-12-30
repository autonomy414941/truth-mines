module

public import TruthMines.Results.Zolotarev.Arrangement

/-!
# Choosing the number of directions at each spatial resolution
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

namespace Plates

open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {n d : ℕ} {h κ : ℝ}

lemma choose_scale (d r : ℕ) (hd : 0 < d) :
    ∃ κ : ℝ, 0 < κ ∧ width d r * κ ≤ 1/2 ∧ crowding d r * κ^d ≤ 1 / 2^r / 2 := by
  have ha := width_pos d r
  have hc := crowding_pos d r
  let κ := min 1 (min (1/2 / width d r) (1/2^r/2 / crowding d r))
  have hk : 0 < κ := by unfold κ; positivity
  have hb : κ ≤ 1 := min_le_left ..
  have hh : κ ≤ 1/2 / width d r := (min_le_right ..).trans (min_le_left ..)
  have he : κ ≤ 1/2^r/2 / crowding d r := (min_le_right ..).trans (min_le_right ..)
  exact ⟨κ,hk,(le_div_iff₀' ha).mp hh,
    (le_div_iff₀' hc).mp ((pow_le_of_le_one hk.le hb hd.ne').trans he)⟩

lemma last_grid (hn : 0 < n) (hh : 0 < h) (hk : h ≤ κ) (d : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ((m:ℝ)^n)^2 * h^d ≤ κ^d ∧
      κ^d < (((m:ℝ)+1)^n)^2 * h^d := by
  have hi : ∃ m : ℕ, κ^d < (((m:ℝ)+1)^n)^2 * h^d := by
    obtain ⟨m,hm⟩ := exists_nat_gt (κ^d / h^d)
    have h₁ : 1 ≤ (m:ℝ)+1 := by simp
    have h₂ := le_self_pow₀ h₁ hn.ne'
    refine ⟨m,(div_lt_iff₀ (by positivity)).mp (hm.trans_le ?_)⟩
    exact (le_add_of_nonneg_right zero_le_one).trans
      (h₂.trans (le_self_pow₀ (h₁.trans h₂) (by simp)))
  have ht := Nat.find_spec hi
  cases he : Nat.find hi with
  | zero =>
    rw [he] at ht
    simp only [Nat.cast_zero,zero_add,one_pow,one_mul] at ht
    exact False.elim (ht.not_ge (pow_le_pow_left₀ hh.le hk _))
  | succ k =>
    rw [he] at ht
    refine ⟨k+1,Nat.succ_pos _,?_,ht⟩
    have hb := Nat.find_min hi (m := k) (by omega)
    rw [Nat.cast_succ]
    exact le_of_not_gt hb

lemma grid_width (hn : 0 < n) (hh : 0 < h) (hk : 0 < κ) {m : ℕ} (hm : 0 < m)
    (hu : ((m:ℝ)^n)^2 * h^(n+1) ≤ κ^(n+1)) : (m:ℝ)*h ≤ κ := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero n) hk.le
  rw [mul_pow]
  rw [← pow_mul] at hu
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm' (by omega : n+1 ≤ n*2))
    (by positivity)).trans hu

lemma factor_count {m : ℕ} (hm : 0 < m) (n : ℕ) (h : ℝ) :
    Fintype.card (Labels n m) * ((m:ℝ)*h)^(n+1) / m = ((m:ℝ)^n)^2 * h^(n+1) := by
  rw [grid_count,Nat.cast_pow,mul_pow,pow_succ (m:ℝ)]
  field_simp

end Plates

end TruthMines.Zolotarev
