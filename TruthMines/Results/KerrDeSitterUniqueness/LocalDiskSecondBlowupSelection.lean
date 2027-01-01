/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSecondBlowupScaling
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskDoublingSelection
import Mathlib.Tactic

/-! # Selecting the actual second blow-up centers

A failure of eventual boundedness of a continuous nonnegative local size
selects a strict original subsequence, whose recentered inverse-size
scales tend to zero and whose physical rescaling is defined on expanding
disks with an exact doubling bound.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology ContDiff
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

structure SecondDoublingSelection (M : ℕ→Plane→ℝ) (R : ℝ) where
  index : ℕ→ℕ
  index_mono : StrictMono index
  center : ℕ→Plane
  scale : ℕ→ℝ
  scale_pos : ∀ n,0<scale n
  scale_le : ∀ n,scale n≤(2*((n:ℝ)+1))⁻¹
  center_mem : ∀ n,center n∈ball 0 (R+2)
  size_center : ∀ n,scale n*M (index n) (center n)=1
  image_mem : ∀ (n : ℕ) z,z∈closedBall (0:Plane) ((n:ℝ)+1)→
    blowupAffine (center n) (scale n) z∈ball 0 (R+2)
  doubling : ∀ (n : ℕ) z,z∈closedBall (0:Plane) ((n:ℝ)+1)→
    M (index n) (blowupAffine (center n) (scale n) z)≤2*M (index n) (center n)

/-- Strict original indices are selected from the actual failure of
eventual boundedness, not from a hypothesized blow-up sequence. -/
theorem exists_secondDoublingSelection {M : ℕ→Plane→ℝ} {R : ℝ} (_hR : 0<R)
    (hcont : ∀ᶠ n in atTop,ContinuousOn (M n) (ball 0 (R+2)))
    (hnon : ∀ n z,0≤M n z)
    (hbad : ¬∃ C≥0,∀ᶠ n in atTop,∀ z∈closedBall (0:Plane) R,M n z≤C) :
    Nonempty (SecondDoublingSelection M R) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 hcont
  have hex (k m : ℕ) : ∃ n, m≤n∧N≤n∧
      ∃ x∈closedBall (0:Plane) R,2*((k:ℝ)+1)<M n x := by
    by_contra! h
    apply hbad
    refine ⟨2*((k:ℝ)+1),by positivity,?_⟩
    apply eventually_atTop.2
    refine ⟨max N m,?_⟩
    intro n hn x hx
    exact h n (le_trans (le_max_right N m) hn) (le_trans (le_max_left N m) hn) x hx
  choose a ha haN x hx hxl using hex
  let f : ℕ→ℕ := Nat.rec (a 0 0) (fun k prev=>a (k+1) (prev+1))
  have hfS (k : ℕ) : f (k+1)=a (k+1) (f k+1) := rfl
  have hf : StrictMono f := strictMono_nat_of_lt_succ fun k=>by
    rw [hfS]
    exact Nat.lt_of_succ_le (ha (k+1) (f k+1))
  have hfN (k : ℕ) : N≤f k := by
    cases k with
    | zero => exact haN 0 0
    | succ k => exact haN (k+1) (f k+1)
  have hxf (k : ℕ) : ∃ z∈closedBall (0:Plane) R,2*((k:ℝ)+1)<M (f k) z := by
    cases k with
    | zero => exact ⟨x 0 0,hx 0 0,hxl 0 0⟩
    | succ k => exact ⟨x (k+1) (f k+1),hx (k+1) (f k+1),hxl (k+1) (f k+1)⟩
  choose z hz hzl using hxf
  have hsub (k : ℕ) : ball (z k) 1⊆ball (0:Plane) (R+2) := by
    intro w hw
    have h := dist_triangle w (z k) 0
    have hk := mem_closedBall.mp (hz k)
    have hw' := mem_ball.mp hw
    exact mem_ball.mpr (by linarith)
  have hD (k : ℕ) : ∃ y∈ball (z k) 1, M (f k) (z k)≤M (f k) y∧0<M (f k) y∧
      closedBall y (((k:ℝ)+1)/M (f k) y)⊆ball (z k) 1∧
      ∀ w∈closedBall y (((k:ℝ)+1)/M (f k) y),M (f k) w≤2*M (f k) y :=
    doubling_selection (by positivity) (by norm_num) ((hN (f k) (hfN k)).mono (hsub k))
      (fun w _=>hnon _ _) (by simpa using hzl k)
  choose y hy hym hyp hyB hbound using hD
  let r (k : ℕ) := (M (f k) (y k))⁻¹
  have hr (k : ℕ) : 0<r k := inv_pos.mpr (hyp k)
  have hrle (k : ℕ) : r k≤(2*((k:ℝ)+1))⁻¹ :=
    (inv_le_inv₀ (hyp k) (by positivity)).2 ((hzl k).le.trans (hym k))
  have himage (k : ℕ) (w : Plane) (hw : w∈closedBall (0:Plane) ((k:ℝ)+1)) :
      blowupAffine (y k) (r k) w∈closedBall (y k) (((k:ℝ)+1)/M (f k) (y k)) := by
    rw [mem_closedBall,blowupAffine,dist_eq_norm,add_sub_cancel_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos (hr k),div_eq_mul_inv]
    have hh : ‖w‖≤(k:ℝ)+1 := by simpa [mem_closedBall,dist_eq_norm] using hw
    rw [mul_comm ((k:ℝ)+1)]
    exact mul_le_mul_of_nonneg_left hh (hr k).le
  refine ⟨⟨f,hf,y,r,hr,hrle,fun k=>hsub k (hy k),?_,?_,?_⟩⟩
  · intro k
    exact inv_mul_cancel₀ (hyp k).ne'
  · intro k w hw
    exact hsub k (hyB k (himage k w hw))
  · intro k w hw
    exact hbound k _ (himage k w hw)

/-- Specialization to square root of the literal hyperbolic energy. -/
theorem exists_hyperbolicSecondSelection {p Y : ℕ→Plane→ℝ} {R : ℝ} (hR : 0<R)
    (hs : ∀ᶠ n in atTop,ContDiffOn ℝ ∞ (p n) (ball 0 (R+2))∧
      ContDiffOn ℝ ∞ (Y n) (ball 0 (R+2)))
    (hbad : ¬∃ C≥0,∀ᶠ n in atTop,∀ z∈closedBall (0:Plane) R,
      hyperbolicEnergy (p n) (Y n) z≤C) :
    Nonempty (SecondDoublingSelection (fun n z=>Real.sqrt (hyperbolicEnergy (p n) (Y n) z)) R) := by
  apply exists_secondDoublingSelection hR
  · filter_upwards [hs] with n hn
    exact Real.continuous_sqrt.comp_continuousOn
      (hyperbolicEnergy_continuousOn isOpen_ball hn.1 hn.2)
  · exact fun n z=>Real.sqrt_nonneg _
  · rintro ⟨C,hC,hh⟩
    apply hbad
    refine ⟨C^2,sq_nonneg _,?_⟩
    filter_upwards [hh] with n hn z hz
    rw [← Real.sq_sqrt (hyperbolicEnergy_nonneg (p n) (Y n) z)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hn z hz) 2

namespace SecondDoublingSelection

theorem scale_tendsto_zero {M : ℕ→Plane→ℝ} {R : ℝ} (S : SecondDoublingSelection M R) :
    Tendsto S.scale atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ=>(2*((n:ℝ)+1))⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp ((tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0:ℝ)<2)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n=>(S.scale_pos n).le) S.scale_le

theorem energy_center {p Y : ℕ→Plane→ℝ} {R : ℝ}
    (S : SecondDoublingSelection (fun n z=>Real.sqrt (hyperbolicEnergy (p n) (Y n) z)) R)
    (n : ℕ) :
    S.scale n^2*hyperbolicEnergy (p (S.index n)) (Y (S.index n)) (S.center n)=1 := by
  have h := S.size_center n
  rw [← Real.sq_sqrt (hyperbolicEnergy_nonneg (p (S.index n)) (Y (S.index n)) (S.center n))]
  rw [← mul_pow,h,one_pow]

theorem energy_bound {p Y : ℕ→Plane→ℝ} {R : ℝ}
    (S : SecondDoublingSelection (fun n z=>Real.sqrt (hyperbolicEnergy (p n) (Y n) z)) R)
    (n : ℕ) {z : Plane} (hz : z∈closedBall (0:Plane) ((n:ℝ)+1)) :
    S.scale n^2*hyperbolicEnergy (p (S.index n)) (Y (S.index n))
      (blowupAffine (S.center n) (S.scale n) z)≤4 := by
  have h := S.doubling n z hz
  have hh := mul_le_mul_of_nonneg_left h (S.scale_pos n).le
  change S.scale n*Real.sqrt (hyperbolicEnergy (p (S.index n)) (Y (S.index n))
      (blowupAffine (S.center n) (S.scale n) z))≤S.scale n*(2*Real.sqrt _) at hh
  have hcen : S.scale n*Real.sqrt (hyperbolicEnergy (p (S.index n)) (Y (S.index n)) (S.center n))=1 := S.size_center n
  rw [show S.scale n*(2*Real.sqrt (hyperbolicEnergy (p (S.index n)) (Y (S.index n)) (S.center n)))=
      2*(S.scale n*Real.sqrt (hyperbolicEnergy (p (S.index n)) (Y (S.index n)) (S.center n))) by ring,
    hcen,mul_one] at hh
  have hsq := pow_le_pow_left₀ (mul_nonneg (S.scale_pos n).le (Real.sqrt_nonneg _)) hh 2
  rw [mul_pow,Real.sq_sqrt (hyperbolicEnergy_nonneg _ _ _)] at hsq
  norm_num at hsq
  exact hsq

end SecondDoublingSelection
end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
