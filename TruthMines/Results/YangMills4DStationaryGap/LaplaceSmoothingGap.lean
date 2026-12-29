/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryGap.OppositeEndBounds
public import TruthMines.Results.YangMills4DStationaryGap.Sobolev4D
public import TruthMines.Results.YangMills4DStationaryGap.LaplaceKernel1D
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Separable 4D Laplace-Box Smoothing for Vacuum Isolation and the `2 π²` Asymptotic Lower Bound

Couples the infinite-volume `ℤ⁴` `SU(2)` quaternionic Weitzenböck–Kato inequalities
(`FundamentalWeitzenbock.lean`, `OppositeEndBounds.lean`) with the compact-box 4D Aubin–Talenti
and `L³` Gagliardo–Nirenberg inequalities (`Sobolev4D.lean`) through the separable 4D Laplace-box
partition-of-unity kernel `W_r(x, z) = ∏_{k=0}^3 laplaceBox1D r (z_k - x_k)` (`LaplaceKernel1D.lean`).

Supports:
- **Clause 2** (`small_curvature_vacuum_isolation_twelve_pi_sq_div_eleven`):
  Every stationary `SU(2)` link configuration on `ℤ⁴` with `plaquetteDefectZ4 U p ≤ 1 / 180000`
  and `wilsonDefectActionZ4 U ≤ 12 * π² / 11` is globally pure gauge.
- **Clause 3** (`small_curvature_stationary_action_floor_two_pi_sq`):
  For every `ε > 0`, there exists `δ > 0` such that every non-pure-gauge stationary `SU(2)` link
  configuration on `ℤ⁴` with `plaquetteDefectZ4 U p ≤ δ` satisfies
  `2 * π² - ε ≤ wilsonDefectActionZ4 U`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators

/-! ### 1. `SiteZ4` Coordinate Splitting, 4D Laplace-Box Kernel, and `boxInt4` Series Utilities -/

/-- Insert integer coordinate `n` at axis `l : Fin 4` among remaining coordinates `(m₀, m₁, m₂)`,
matching `insCoord4` axis-by-axis. -/
def insInt4 : Fin 4 → ℤ → ℤ → ℤ → ℤ → SiteZ4
  | 0, n, m₀, m₁, m₂ => fun | 0 => n | 1 => m₀ | 2 => m₁ | 3 => m₂
  | 1, n, m₀, m₁, m₂ => fun | 0 => m₀ | 1 => n | 2 => m₁ | 3 => m₂
  | 2, n, m₀, m₁, m₂ => fun | 0 => m₀ | 1 => m₁ | 2 => n | 3 => m₂
  | 3, n, m₀, m₁, m₂ => fun | 0 => m₀ | 1 => m₁ | 2 => m₂ | 3 => n

/-- Extract the 3 non-`l` coordinates and the `l`-th coordinate of `x : SiteZ4`. -/
def projInt4 : Fin 4 → SiteZ4 → (ℤ × ℤ × ℤ) × ℤ
  | 0, x => ((x 1, x 2, x 3), x 0)
  | 1, x => ((x 0, x 2, x 3), x 1)
  | 2, x => ((x 0, x 1, x 3), x 2)
  | 3, x => ((x 0, x 1, x 2), x 3)

/-- Equivalence splitting `SiteZ4` into 3 transverse integer coordinates and the `l`-th coordinate. -/
def siteSplitEquiv (l : Fin 4) : ((ℤ × ℤ × ℤ) × ℤ) ≃ SiteZ4 where
  toFun p := insInt4 l p.2 p.1.1 p.1.2.1 p.1.2.2
  invFun x := projInt4 l x
  left_inv p := by
    rcases p with ⟨⟨m₀, m₁, m₂⟩, n⟩
    fin_cases l <;> rfl
  right_inv x := by
    fin_cases l <;> (ext i; fin_cases i <;> rfl)

@[simp] theorem insInt4_self (l : Fin 4) (n m₀ m₁ m₂ : ℤ) :
    insInt4 l n m₀ m₁ m₂ l = n := by
  fin_cases l <;> rfl

@[simp] theorem insCoord4_self (l : Fin 4) (t y₀ y₁ y₂ : ℝ) :
    insCoord4 l t y₀ y₁ y₂ l = t := by
  fin_cases l <;> rfl

theorem shiftSiteZ4_insInt4 (l : Fin 4) (n m₀ m₁ m₂ : ℤ) :
    shiftSiteZ4 (insInt4 l n m₀ m₁ m₂) l = insInt4 l (n + 1) m₀ m₁ m₂ := by
  fin_cases l <;> (ext i; fin_cases i <;> simp [shiftSiteZ4, insInt4])

/-- 3D transverse Laplace-box product omitting axis `l`. -/
noncomputable def laplaceBox3D (r : ℝ) (l : Fin 4) (x : SiteZ4) (z : Pt4) : ℝ :=
  ∏ j ∈ Finset.univ.erase l, laplaceBox1D r (z j - (x j : ℝ))

/-- 4D separable Laplace-box partition-of-unity kernel `W_r(x, z) = ∏_{k=0}^3 w_r(z_k - x_k)`. -/
noncomputable def laplaceBox4D (r : ℝ) (x : SiteZ4) (z : Pt4) : ℝ :=
  ∏ k : Fin 4, laplaceBox1D r (z k - (x k : ℝ))

theorem laplaceBox4D_eq_mul_erase (r : ℝ) (l : Fin 4) (x : SiteZ4) (z : Pt4) :
    laplaceBox4D r x z = laplaceBox3D r l x z * laplaceBox1D r (z l - (x l : ℝ)) := by
  unfold laplaceBox4D laplaceBox3D
  rw [mul_comm]
  exact (Finset.mul_prod_erase Finset.univ
    (fun k : Fin 4 => laplaceBox1D r (z k - (x k : ℝ))) (Finset.mem_univ l)).symm

theorem laplaceBox3D_ins (r : ℝ) (l : Fin 4) (n m₀ m₁ m₂ : ℤ) (t y₀ y₁ y₂ : ℝ) :
    laplaceBox3D r l (insInt4 l n m₀ m₁ m₂) (insCoord4 l t y₀ y₁ y₂) =
      laplaceBox1D r (y₀ - (m₀ : ℝ)) * laplaceBox1D r (y₁ - (m₁ : ℝ)) *
        laplaceBox1D r (y₂ - (m₂ : ℝ)) := by
  have he : ∀ (a : Fin 4) (s : Finset (Fin 4)), a ∉ s →
      ∀ f : Fin 4 → ℝ, ∏ j ∈ insert a s, f j = f a * ∏ j ∈ s, f j :=
    fun _ _ h _ => Finset.prod_insert h
  fin_cases l
  · change laplaceBox3D r 0 (insInt4 0 n m₀ m₁ m₂) (insCoord4 0 t y₀ y₁ y₂) = _
    have hs : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    unfold laplaceBox3D; rw [hs]; simp [insInt4, insCoord4, vec4, mul_assoc]
  · change laplaceBox3D r 1 (insInt4 1 n m₀ m₁ m₂) (insCoord4 1 t y₀ y₁ y₂) = _
    have hs : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    unfold laplaceBox3D; rw [hs]; simp [insInt4, insCoord4, vec4, mul_assoc]
  · change laplaceBox3D r 2 (insInt4 2 n m₀ m₁ m₂) (insCoord4 2 t y₀ y₁ y₂) = _
    have hs : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    unfold laplaceBox3D; rw [hs]; simp [insInt4, insCoord4, vec4, mul_assoc]
  · change laplaceBox3D r 3 (insInt4 3 n m₀ m₁ m₂) (insCoord4 3 t y₀ y₁ y₂) = _
    have hs : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    unfold laplaceBox3D; rw [hs]
    rw [he 0 {1, 2} (by decide), he 1 {2} (by decide), Finset.prod_singleton]
    simp [insInt4, insCoord4, vec4, mul_assoc]

theorem continuous_laplaceBox4D (r : ℝ) (x : SiteZ4) : Continuous (laplaceBox4D r x) :=
  continuous_finsetProd Finset.univ fun k _ =>
    (continuous_laplaceBox1D r).comp ((continuous_apply k).sub continuous_const)

theorem continuous_laplaceBox3D (r : ℝ) (l : Fin 4) (x : SiteZ4) :
    Continuous (laplaceBox3D r l x) :=
  continuous_finsetProd (Finset.univ.erase l) fun k _ =>
    (continuous_laplaceBox1D r).comp ((continuous_apply k).sub continuous_const)

theorem laplaceBox4D_pos {r : ℝ} (hr : 0 < r) (x : SiteZ4) (z : Pt4) :
    0 < laplaceBox4D r x z :=
  Finset.prod_pos fun k _ => laplaceBox1D_pos hr (z k - (x k : ℝ))

theorem laplaceBox3D_pos {r : ℝ} (hr : 0 < r) (l : Fin 4) (x : SiteZ4) (z : Pt4) :
    0 < laplaceBox3D r l x z :=
  Finset.prod_pos fun k _ => laplaceBox1D_pos hr (z k - (x k : ℝ))

theorem laplaceBox4D_nonneg {r : ℝ} (hr : 0 < r) (x : SiteZ4) (z : Pt4) :
    0 ≤ laplaceBox4D r x z :=
  le_of_lt (laplaceBox4D_pos hr x z)

theorem laplaceBox3D_nonneg {r : ℝ} (hr : 0 < r) (l : Fin 4) (x : SiteZ4) (z : Pt4) :
    0 ≤ laplaceBox3D r l x z :=
  le_of_lt (laplaceBox3D_pos hr l x z)

theorem laplaceBox4D_le_one {r : ℝ} (hr : 0 < r) (x : SiteZ4) (z : Pt4) :
    laplaceBox4D r x z ≤ 1 := by
  unfold laplaceBox4D
  exact Finset.prod_le_one₀ (fun k _ => le_of_lt (laplaceBox1D_pos hr _))
    (fun k _ => laplaceBox1D_le_one hr _)

theorem laplaceBox3D_le_one {r : ℝ} (hr : 0 < r) (l : Fin 4) (x : SiteZ4) (z : Pt4) :
    laplaceBox3D r l x z ≤ 1 := by
  unfold laplaceBox3D
  exact Finset.prod_le_one₀ (fun k _ => le_of_lt (laplaceBox1D_pos hr _))
    (fun k _ => laplaceBox1D_le_one hr _)

theorem laplaceBox4D_step_le {r : ℝ} (hr : 0 < r) (y : SiteZ4) (d : SignedDir) (z : Pt4) :
    laplaceBox4D r (stepSiteZ4 y d) z ≤ Real.exp r * laplaceBox4D r y z := by
  rw [laplaceBox4D_eq_mul_erase r d.2 (stepSiteZ4 y d) z,
      laplaceBox4D_eq_mul_erase r d.2 y z]
  have h3 : laplaceBox3D r d.2 (stepSiteZ4 y d) z = laplaceBox3D r d.2 y z := by
    unfold laplaceBox3D
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ d.2 := (Finset.mem_erase.mp hj).1
    rcases d with ⟨b, μ⟩
    cases b <;> simp [stepSiteZ4, shiftSiteZ4, unShiftSiteZ4, Function.update_of_ne hne]
  rw [h3]
  have h1 : laplaceBox1D r (z d.2 - ((stepSiteZ4 y d d.2 : ℤ) : ℝ)) ≤
      Real.exp r * laplaceBox1D r (z d.2 - (y d.2 : ℝ)) := by
    rcases d with ⟨b, μ⟩
    cases b
    · have hstep : ((stepSiteZ4 y (false, μ) μ : ℤ) : ℝ) = (y μ : ℝ) - 1 := by
        simp [stepSiteZ4, unShiftSiteZ4]
      dsimp only
      rw [hstep, show z μ - ((y μ : ℝ) - 1) = (z μ - (y μ : ℝ)) + 1 by ring]
      exact laplaceBox1D_shift_le hr _ 1 (by norm_num)
    · have hstep : ((stepSiteZ4 y (true, μ) μ : ℤ) : ℝ) = (y μ : ℝ) + 1 := by
        simp [stepSiteZ4, shiftSiteZ4]
      dsimp only
      rw [hstep, show z μ - ((y μ : ℝ) + 1) = (z μ - (y μ : ℝ)) + (-1) by ring]
      exact laplaceBox1D_shift_le hr _ (-1) (by norm_num)
  calc laplaceBox3D r d.2 y z * laplaceBox1D r (z d.2 - ((stepSiteZ4 y d d.2 : ℤ) : ℝ))
      ≤ laplaceBox3D r d.2 y z * (Real.exp r * laplaceBox1D r (z d.2 - (y d.2 : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (laplaceBox3D_nonneg hr d.2 y z)
    _ = Real.exp r * (laplaceBox3D r d.2 y z * laplaceBox1D r (z d.2 - (y d.2 : ℝ))) := by ring

/-- Axis shift of `z` in `Pt4`: `shiftPt4 z i s` adds `s` to coordinate `i`. -/
def shiftPt4 (z : Pt4) (i : Fin 4) (s : ℝ) : Pt4 :=
  Function.update z i (z i + s)

theorem continuous_shiftPt4 (i : Fin 4) (s : ℝ) :
    Continuous (fun z : Pt4 => shiftPt4 z i s) := by
  refine continuous_pi fun k => ?_
  by_cases h : k = i
  · subst h
    have heq : (fun z : Pt4 => shiftPt4 z k s k) = fun z : Pt4 => z k + s := by
      funext z; simp [shiftPt4]
    rw [heq]; exact (continuous_apply k).add continuous_const
  · have heq : (fun z : Pt4 => shiftPt4 z i s k) = fun z : Pt4 => z k := by
      funext z; simp [shiftPt4, Function.update_of_ne h]
    rw [heq]; exact continuous_apply k

theorem laplaceBox4D_shiftSiteZ4_eq (r : ℝ) (x : SiteZ4) (i : Fin 4) (z : Pt4) :
    laplaceBox4D r (shiftSiteZ4 x i) z = laplaceBox4D r x (shiftPt4 z i (-1)) := by
  unfold laplaceBox4D
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases h : k = i
  · subst h
    simp only [shiftSiteZ4, shiftPt4, Function.update_self, Int.cast_add, Int.cast_one]
    congr 1; ring
  · simp [shiftSiteZ4, shiftPt4, Function.update_of_ne h]

theorem laplaceBox4D_unShiftSiteZ4_eq (r : ℝ) (x : SiteZ4) (i : Fin 4) (z : Pt4) :
    laplaceBox4D r (unShiftSiteZ4 x i) z = laplaceBox4D r x (shiftPt4 z i 1) := by
  unfold laplaceBox4D
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases h : k = i
  · subst h
    simp only [unShiftSiteZ4, shiftPt4, Function.update_self, Int.cast_sub, Int.cast_one]
    congr 1; ring
  · simp [unShiftSiteZ4, shiftPt4, Function.update_of_ne h]

theorem hasSum_prod_mul {α β : Type*} {p : α → ℝ} {q : β → ℝ} {sp sq : ℝ}
    (hp_nn : ∀ a, 0 ≤ p a) (hq_nn : ∀ b, 0 ≤ q b)
    (hp : HasSum p sp) (hq : HasSum q sq) :
    HasSum (fun x : α × β => p x.1 * q x.2) (sp * sq) :=
  hp.mul hq ((summable_prod_of_nonneg fun x => mul_nonneg (hp_nn x.1) (hq_nn x.2)).mpr
    ⟨fun a => hq.summable.mul_left (p a), by
      simpa only [tsum_mul_left, hq.tsum_eq] using hp.summable.mul_right sq⟩)

theorem hasSum_laplaceBox3_int3 {r : ℝ} (hr : 0 < r) (y₀ y₁ y₂ : ℝ) :
    HasSum (fun m : ℤ × ℤ × ℤ =>
      laplaceBox1D r (y₀ - (m.1 : ℝ)) * laplaceBox1D r (y₁ - (m.2.1 : ℝ)) *
        laplaceBox1D r (y₂ - (m.2.2 : ℝ))) 1 := by
  have h0 := hasSum_laplaceBox1D_int hr y₀
  have h1 := hasSum_laplaceBox1D_int hr y₁
  have h2 := hasSum_laplaceBox1D_int hr y₂
  have h12 := hasSum_prod_mul (fun _ => le_of_lt (laplaceBox1D_pos hr _))
    (fun _ => le_of_lt (laplaceBox1D_pos hr _)) h1 h2
  rw [mul_one] at h12
  have h012 := hasSum_prod_mul (fun _ => le_of_lt (laplaceBox1D_pos hr _))
    (fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (le_of_lt (laplaceBox1D_pos hr _)))
    h0 h12
  rw [mul_one] at h012
  exact h012.congr_fun fun _ => by ring

theorem hasSum_laplaceBox4D {r : ℝ} (hr : 0 < r) (z : Pt4) :
    HasSum (fun x : SiteZ4 => laplaceBox4D r x z) 1 := by
  rw [← (siteSplitEquiv 3).hasSum_iff]
  have hz : z = insCoord4 3 (z 3) (z 0) (z 1) (z 2) := by
    ext i; fin_cases i <;> rfl
  have h3 := hasSum_laplaceBox3_int3 hr (z 0) (z 1) (z 2)
  have h1 := hasSum_laplaceBox1D_int hr (z 3)
  have hprod := hasSum_prod_mul
    (fun _ => mul_nonneg (mul_nonneg (le_of_lt (laplaceBox1D_pos hr _))
      (le_of_lt (laplaceBox1D_pos hr _))) (le_of_lt (laplaceBox1D_pos hr _)))
    (fun _ => le_of_lt (laplaceBox1D_pos hr _)) h3 h1
  rw [mul_one] at hprod
  refine hprod.congr_fun fun p => ?_
  rcases p with ⟨⟨m₀, m₁, m₂⟩, n⟩
  change laplaceBox4D r (insInt4 3 n m₀ m₁ m₂) z = _
  conv_lhs => rw [hz]
  rw [laplaceBox4D_eq_mul_erase r 3, laplaceBox3D_ins, insCoord4_self, insInt4_self]

theorem summable_laplaceBox4D {r : ℝ} (hr : 0 < r) (z : Pt4) :
    Summable (fun x : SiteZ4 => laplaceBox4D r x z) :=
  (hasSum_laplaceBox4D hr z).summable

theorem tsum_laplaceBox4D {r : ℝ} (hr : 0 < r) (z : Pt4) :
    (∑' x : SiteZ4, laplaceBox4D r x z) = 1 :=
  (hasSum_laplaceBox4D hr z).tsum_eq

theorem boxInt4_laplaceBox4D_eq (r A : ℝ) (x : SiteZ4) :
    boxInt4 A (laplaceBox4D r x) =
      ∏ k : Fin 4, ∫ t in (-A)..A, laplaceBox1D r (t - (x k : ℝ)) := by
  have hrew : laplaceBox4D r x = fun z : Pt4 =>
      laplaceBox1D r (z 0 - (x 0 : ℝ)) * laplaceBox1D r (z 1 - (x 1 : ℝ)) *
        laplaceBox1D r (z 2 - (x 2 : ℝ)) * laplaceBox1D r (z 3 - (x 3 : ℝ)) := by
    funext z; unfold laplaceBox4D
    rw [Fin.prod_univ_four]
  rw [hrew,
      boxInt4_prod4 (f₀ := fun t => laplaceBox1D r (t - (x 0 : ℝ)))
        (f₁ := fun t => laplaceBox1D r (t - (x 1 : ℝ)))
        (f₂ := fun t => laplaceBox1D r (t - (x 2 : ℝ)))
        (f₃ := fun t => laplaceBox1D r (t - (x 3 : ℝ))),
      Fin.prod_univ_four]

theorem boxInt4_laplaceBox4D_le_one {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (x : SiteZ4) :
    boxInt4 A (laplaceBox4D r x) ≤ 1 := by
  rw [boxInt4_laplaceBox4D_eq]
  refine Finset.prod_le_one₀ (fun k _ => ?_) (fun k _ => ?_)
  · exact integral_nonneg (by linarith) fun t _ => le_of_lt (laplaceBox1D_pos hr _)
  · have hchg := intervalIntegral.integral_comp_sub_right (laplaceBox1D r) (x k : ℝ)
      (a := -A) (b := A)
    rw [hchg]
    exact integral_laplaceBox1D_shifted_le_one hr (by linarith)

theorem tendsto_boxInt4_laplaceBox4D {r : ℝ} (hr : 0 < r) (x : SiteZ4) :
    Tendsto (fun A : ℝ => boxInt4 A (laplaceBox4D r x)) atTop (𝓝 1) := by
  have hrew : (fun A : ℝ => boxInt4 A (laplaceBox4D r x)) =
      fun A : ℝ => ∏ k : Fin 4, ∫ t in (-A)..A, laplaceBox1D r (t - (x k : ℝ)) := by
    funext A; exact boxInt4_laplaceBox4D_eq r A x
  rw [hrew]
  have h1 : (1 : ℝ) = ∏ _k : Fin 4, (1 : ℝ) := by simp
  rw [h1]
  exact tendsto_finsetProd Finset.univ fun k _ => tendsto_integral_laplaceBox1D_shifted hr (x k : ℝ)

theorem abs_boxInt4_le {A C : ℝ} (hA : 0 ≤ A) (_hC : 0 ≤ C) {F : Pt4 → ℝ}
    (hF : Continuous F) (hle : ∀ z : Pt4, |F z| ≤ C) :
    |boxInt4 A F| ≤ (2 * A) ^ 4 * C := by
  rw [abs_le]
  constructor
  · have h1 := boxInt4_mono hA (continuous_const : Continuous fun _ : Pt4 => -C) hF
      fun z => (abs_le.mp (hle z)).1
    rw [boxInt4_const] at h1; linarith
  · have h2 := boxInt4_mono hA hF (continuous_const : Continuous fun _ : Pt4 => C)
      fun z => (abs_le.mp (hle z)).2
    rw [boxInt4_const] at h2; exact h2

/-- Uniformly summable continuous series commute with `boxInt4`. -/
theorem hasSum_boxInt4 {ι : Type*} {A : ℝ} (hA : 0 ≤ A)
    {f : ι → Pt4 → ℝ} (hf : ∀ i, Continuous (f i))
    {u : ι → ℝ} (hu : Summable u) (hfu : ∀ (i : ι) (z : Pt4), |f i z| ≤ u i) :
    HasSum (fun i : ι => boxInt4 A (f i)) (boxInt4 A (fun z => ∑' i : ι, f i z)) := by
  have hfu_norm : ∀ (i : ι) (z : Pt4), ‖f i z‖ ≤ u i := fun i z => by
    simpa [Real.norm_eq_abs] using hfu i z
  have hcont_sum : Continuous (fun z : Pt4 => ∑' i : ι, f i z) :=
    continuous_tsum hf hu hfu_norm
  have hunif : TendstoUniformly (fun (s : Finset ι) (z : Pt4) => ∑ i ∈ s, f i z)
      (fun z : Pt4 => ∑' i : ι, f i z) atTop :=
    tendstoUniformly_tsum hu hfu_norm
  rw [HasSum, Metric.tendsto_nhds]
  intro ε hε
  by_cases hA0 : A = 0
  · refine Filter.Eventually.of_forall fun s => ?_
    subst hA0
    have hz0 : ∀ G : Pt4 → ℝ, boxInt4 0 G = 0 := fun G => by
      unfold boxInt4; simp
    simp [hz0, hε]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hvol_pos : 0 < (2 * A) ^ 4 := by positivity
    let η : ℝ := ε / (2 * (2 * A) ^ 4)
    have hη : 0 < η := div_pos hε (by positivity)
    filter_upwards [(Metric.tendstoUniformly_iff.mp hunif) η hη] with s hs
    rw [Real.dist_eq]
    have hsum_eq : (∑ i ∈ s, boxInt4 A (f i)) = boxInt4 A (fun z => ∑ i ∈ s, f i z) :=
      (boxInt4_finset_sum s fun i _ => hf i).symm
    rw [hsum_eq, ← boxInt4_sub (continuous_finsetSum s fun i _ => hf i) hcont_sum]
    have hbd : |boxInt4 A (fun z => (∑ i ∈ s, f i z) - ∑' i : ι, f i z)| ≤ (2 * A) ^ 4 * η :=
      abs_boxInt4_le hA (le_of_lt hη)
        ((continuous_finsetSum s fun i _ => hf i).sub hcont_sum) fun z => by
          have hz := hs z
          rw [Real.dist_eq, abs_sub_comm] at hz
          exact le_of_lt hz
    have hcalc : (2 * A) ^ 4 * η = ε / 2 := by
      dsimp only [η]
      field_simp [ne_of_gt hvol_pos]
    linarith

theorem boxInt4_tsum {ι : Type*} {A : ℝ} (hA : 0 ≤ A)
    {f : ι → Pt4 → ℝ} (hf : ∀ i, Continuous (f i))
    {u : ι → ℝ} (hu : Summable u) (hfu : ∀ (i : ι) (z : Pt4), |f i z| ≤ u i) :
    boxInt4 A (fun z => ∑' i : ι, f i z) = ∑' i : ι, boxInt4 A (f i) :=
  (hasSum_boxInt4 hA hf hu hfu).tsum_eq.symm

/-! ### 2. Mean-Cube Inequality and 4D Efron–Stein Variance Tensorization -/

/-- Bounded functions are integrable against any nonnegative probability mass function. -/
theorem summable_prob_mul_of_abs_le {α : Type*} {p : α → ℝ} (hp_nn : ∀ a, 0 ≤ p a)
    (hp_sum : Summable p) (H : ℝ) {g : α → ℝ} (hg : ∀ a, |g a| ≤ H) :
    Summable (fun a : α => p a * g a) :=
  Summable.of_norm_bounded (hp_sum.mul_right H) fun a => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn a)]
    exact mul_le_mul_of_nonneg_left (hg a) (hp_nn a)

/-- Expectation against a probability mass function preserves uniform `|·| ≤ H` bounds. -/
theorem abs_tsum_prob_mul_le {α : Type*} {p : α → ℝ} (hp_nn : ∀ a, 0 ≤ p a)
    (hp1 : HasSum p 1) (H : ℝ) {g : α → ℝ} (hg : ∀ a, |g a| ≤ H) :
    |∑' a : α, p a * g a| ≤ H := by
  have hs : Summable (fun a : α => p a * g a) :=
    summable_prob_mul_of_abs_le hp_nn hp1.summable H hg
  have hs_abs : Summable (fun a : α => |p a * g a|) := hs.abs
  calc |∑' a : α, p a * g a|
      ≤ ∑' a : α, |p a * g a| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' a : α, p a * H := Summable.tsum_le_tsum
          (fun a => by
            rw [abs_mul, abs_of_nonneg (hp_nn a)]
            exact mul_le_mul_of_nonneg_left (hg a) (hp_nn a))
          hs_abs (hp1.summable.mul_right H)
    _ = H := by rw [tsum_mul_right, hp1.tsum_eq, one_mul]

theorem summable_prob_mul_sq_sub {α : Type*} {p : α → ℝ} (hp_nn : ∀ a, 0 ≤ p a)
    (hp_sum : Summable p) {H : ℝ} {u v : α → ℝ}
    (hu : ∀ a, |u a| ≤ H) (hv : ∀ a, |v a| ≤ H) :
    Summable (fun a : α => p a * (u a - v a) ^ 2) :=
  summable_prob_mul_of_abs_le (g := fun a => (u a - v a) ^ 2) hp_nn hp_sum ((2 * H) ^ 2) fun a => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    linarith [abs_sub (u a) (v a), hu a, hv a]

/-- Discrete Jensen inequality `(∑' a, p a * g a)² ≤ ∑' a, p a * (g a)²` for bounded `g`
against a probability mass function `HasSum p 1`. -/
theorem sq_tsum_prob_mul_le {α : Type*} {p : α → ℝ} (hp_nn : ∀ a, 0 ≤ p a)
    (hp1 : HasSum p 1) {H : ℝ} (_hH : 0 ≤ H) {g : α → ℝ} (hg : ∀ a, |g a| ≤ H) :
    (∑' a : α, p a * g a) ^ 2 ≤ ∑' a : α, p a * g a ^ 2 := by
  let c : ℝ := ∑' a : α, p a * g a
  have hsum1 : Summable (fun a : α => p a * g a) :=
    summable_prob_mul_of_abs_le hp_nn hp1.summable H hg
  have hsum2 : Summable (fun a : α => p a * g a ^ 2) :=
    summable_prob_mul_of_abs_le hp_nn hp1.summable (H ^ 2) fun a => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg a) 2
  have hsum_var : Summable (fun a : α => p a * (g a - c) ^ 2) := by
    have heq : (fun a : α => p a * (g a - c) ^ 2) =
        fun a : α => p a * g a ^ 2 - 2 * c * (p a * g a) + c ^ 2 * p a := by
      funext a; ring
    rw [heq]
    exact (hsum2.sub (hsum1.mul_left (2 * c))).add (hp1.summable.mul_left (c ^ 2))
  have hnn : 0 ≤ ∑' a : α, p a * (g a - c) ^ 2 :=
    tsum_nonneg fun a => mul_nonneg (hp_nn a) (sq_nonneg _)
  have hexp : (∑' a : α, p a * (g a - c) ^ 2) = (∑' a : α, p a * g a ^ 2) - c ^ 2 := by
    have heq : (fun a : α => p a * (g a - c) ^ 2) =
        fun a : α => (p a * g a ^ 2 - 2 * c * (p a * g a)) + c ^ 2 * p a := by
      funext a; ring
    rw [heq,
        Summable.tsum_add (hsum2.sub (hsum1.mul_left (2 * c))) (hp1.summable.mul_left (c ^ 2)),
        Summable.tsum_sub hsum2 (hsum1.mul_left (2 * c)),
        tsum_mul_left, tsum_mul_left, hp1.tsum_eq]
    dsimp only [c]; ring
  linarith only [hnn, hexp]

/-- **Mean-Cube vs. Cubed-RMS Inequality**:
For any probability mass function `W : SiteZ4 → ℝ` (`0 ≤ W`, `HasSum W 1`) and bounded
nonnegative field `0 ≤ h x ≤ H`,
`∑' x, W x * h x ^ 3 ≤ (√(∑' x, W x * h x ^ 2)) ^ 3 + (3 / 2) * H * ∑' x, W x * (h x - μ) ^ 2`. -/
theorem tsum_cube_le_rms_cube_add_var {W h : SiteZ4 → ℝ} {H : ℝ}
    (hW_nn : ∀ x, 0 ≤ W x) (hW1 : HasSum W 1)
    (hh_nn : ∀ x, 0 ≤ h x) (hh_le : ∀ x, h x ≤ H) :
    let U2 := ∑' x : SiteZ4, W x * h x ^ 2
    let μ := ∑' x : SiteZ4, W x * h x
    let V := ∑' x : SiteZ4, W x * (h x - μ) ^ 2
    (∑' x : SiteZ4, W x * h x ^ 3) ≤ Real.sqrt U2 ^ 3 + (3 / 2 : ℝ) * H * V := by
  intro U2 μ V
  have hH_nn : 0 ≤ H := le_trans (hh_nn originSiteZ4) (hh_le originSiteZ4)
  have h_abs : ∀ x, |h x| ≤ H := fun x => by
    rw [abs_of_nonneg (hh_nn x)]; exact hh_le x
  have hsum1 : Summable (fun x => W x * h x) :=
    summable_prob_mul_of_abs_le hW_nn hW1.summable H h_abs
  have hsum2 : Summable (fun x => W x * h x ^ 2) :=
    summable_prob_mul_of_abs_le hW_nn hW1.summable (H ^ 2) fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hh_nn x) (hh_le x) 2
  have hsum3 : Summable (fun x => W x * h x ^ 3) :=
    summable_prob_mul_of_abs_le hW_nn hW1.summable (H ^ 3) fun x => by
      rw [abs_of_nonneg (pow_nonneg (hh_nn x) 3)]; exact pow_le_pow_left₀ (hh_nn x) (hh_le x) 3
  have hμ_nn : 0 ≤ μ := tsum_nonneg fun x => mul_nonneg (hW_nn x) (hh_nn x)
  have hμ_le : μ ≤ H := by
    calc μ = ∑' x : SiteZ4, W x * h x := rfl
      _ ≤ ∑' x : SiteZ4, W x * H :=
          Summable.tsum_le_tsum (fun x => mul_le_mul_of_nonneg_left (hh_le x) (hW_nn x))
            hsum1 (hW1.summable.mul_right H)
      _ = H := by rw [tsum_mul_right, hW1.tsum_eq, one_mul]
  have hV_nn : 0 ≤ V := tsum_nonneg fun x => mul_nonneg (hW_nn x) (sq_nonneg _)
  have hsum_var : Summable (fun x => W x * (h x - μ) ^ 2) := by
    have heq : (fun x => W x * (h x - μ) ^ 2) =
        fun x => (W x * h x ^ 2 - 2 * μ * (W x * h x)) + μ ^ 2 * W x := by
      funext x; ring
    rw [heq]
    exact (hsum2.sub (hsum1.mul_left (2 * μ))).add (hW1.summable.mul_left (μ ^ 2))
  have hV_eq : V = U2 - μ ^ 2 := by
    dsimp only [V, U2, μ]
    have heq : (fun x => W x * (h x - ∑' y, W y * h y) ^ 2) =
        fun x => (W x * h x ^ 2 - 2 * (∑' y, W y * h y) * (W x * h x)) +
          (∑' y, W y * h y) ^ 2 * W x := by
      funext x; ring
    rw [heq,
        Summable.tsum_add (hsum2.sub (hsum1.mul_left _)) (hW1.summable.mul_left _),
        Summable.tsum_sub hsum2 (hsum1.mul_left _),
        tsum_mul_left, tsum_mul_left, hW1.tsum_eq]
    ring
  have hU2_eq : U2 = μ ^ 2 + V := by linarith only [hV_eq]
  have hpt : ∀ x : SiteZ4,
      W x * h x ^ 3 ≤
        μ ^ 3 * W x + 3 * μ ^ 2 * (W x * h x - μ * W x) +
          (H + 2 * μ) * (W x * (h x - μ) ^ 2) := by
    intro x
    have hid : W x * h x ^ 3 - (μ ^ 3 * W x + 3 * μ ^ 2 * (W x * h x - μ * W x)) =
        (h x + 2 * μ) * (W x * (h x - μ) ^ 2) := by ring
    have hle : (h x + 2 * μ) * (W x * (h x - μ) ^ 2) ≤
        (H + 2 * μ) * (W x * (h x - μ) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hh_le x])
        (mul_nonneg (hW_nn x) (sq_nonneg _))
    linarith only [hid, hle]
  have hsum_rhs : Summable (fun x : SiteZ4 =>
      μ ^ 3 * W x + 3 * μ ^ 2 * (W x * h x - μ * W x) +
        (H + 2 * μ) * (W x * (h x - μ) ^ 2)) :=
    ((hW1.summable.mul_left (μ ^ 3)).add
      ((hsum1.sub (hW1.summable.mul_left μ)).mul_left (3 * μ ^ 2))).add
      (hsum_var.mul_left (H + 2 * μ))
  have hcube_le1 : (∑' x : SiteZ4, W x * h x ^ 3) ≤ μ ^ 3 + (H + 2 * μ) * V := by
    refine le_trans (Summable.tsum_le_tsum hpt hsum3 hsum_rhs) (le_of_eq ?_)
    rw [Summable.tsum_add
          ((hW1.summable.mul_left (μ ^ 3)).add
            ((hsum1.sub (hW1.summable.mul_left μ)).mul_left (3 * μ ^ 2)))
          (hsum_var.mul_left (H + 2 * μ)),
        Summable.tsum_add (hW1.summable.mul_left (μ ^ 3))
          ((hsum1.sub (hW1.summable.mul_left μ)).mul_left (3 * μ ^ 2)),
        tsum_mul_left, tsum_mul_left, tsum_mul_left,
        Summable.tsum_sub hsum1 (hW1.summable.mul_left μ),
        tsum_mul_left, hW1.tsum_eq]
    dsimp only [μ, V]; ring
  have hpoly : (μ ^ 3 + (3 / 2 : ℝ) * μ * V) ^ 2 ≤ U2 ^ 3 := by
    rw [hU2_eq]
    have hdiff : (μ ^ 2 + V) ^ 3 - (μ ^ 3 + (3 / 2 : ℝ) * μ * V) ^ 2 =
        (3 / 4 : ℝ) * μ ^ 2 * V ^ 2 + V ^ 3 := by ring
    have hnn : 0 ≤ (3 / 4 : ℝ) * μ ^ 2 * V ^ 2 + V ^ 3 :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
        (pow_nonneg hV_nn 3)
    linarith only [hdiff, hnn]
  have hU2_nn : 0 ≤ U2 := by rw [hU2_eq]; positivity
  have hrms_eq : (Real.sqrt U2 ^ 3) ^ 2 = U2 ^ 3 := by
    calc (Real.sqrt U2 ^ 3) ^ 2 = (Real.sqrt U2 ^ 2) ^ 3 := by ring
      _ = U2 ^ 3 := by rw [Real.sq_sqrt hU2_nn]
  have hrms_le : μ ^ 3 + (3 / 2 : ℝ) * μ * V ≤ Real.sqrt U2 ^ 3 := by
    rw [← hrms_eq] at hpoly
    have ha : 0 ≤ μ ^ 3 + (3 / 2 : ℝ) * μ * V := by positivity
    have hb : 0 ≤ Real.sqrt U2 ^ 3 := pow_nonneg (Real.sqrt_nonneg _) 3
    nlinarith [sq_nonneg (Real.sqrt U2 ^ 3 - (μ ^ 3 + (3 / 2 : ℝ) * μ * V))]
  have hμV : (1 / 2 : ℝ) * μ * V ≤ (1 / 2 : ℝ) * H * V :=
    mul_le_mul_of_nonneg_right (by linarith only [hμ_le]) hV_nn
  linarith only [hcube_le1, hrms_le, hμV]

/-- **One-Step Law of Total Variance on `ℤ × β` (Peeling the First Factor `ℤ`)**:
Given probability weights `q : ℤ → ℝ` (`HasSum q 1`) and `p : β → ℝ` (`HasSum p 1`) and bounded
`f : ℤ × β → ℝ` (`|f x| ≤ H`), put `m b := ∑' n : ℤ, q n * f (n, b)`. Then `|m b| ≤ H`,
`∑' x : ℤ × β, (q x.1 * p x.2) * f x = ∑' b : β, p b * m b`, and the joint variance splits into
the `p`-averaged 1D variance in `n : ℤ` plus the `p`-variance of `m`. -/
theorem cond_var_split_first {β : Type*} {q : ℤ → ℝ} {p : β → ℝ} {H : ℝ}
    (hq_nn : ∀ n, 0 ≤ q n) (hq1 : HasSum q 1)
    (hp_nn : ∀ b, 0 ≤ p b) (hp1 : HasSum p 1)
    (_hH : 0 ≤ H) {f : ℤ × β → ℝ} (hf : ∀ x, |f x| ≤ H) :
    let m : β → ℝ := fun b => ∑' n : ℤ, q n * f (n, b)
    let μ : ℝ := ∑' x : ℤ × β, (q x.1 * p x.2) * f x
    (∀ b : β, |m b| ≤ H) ∧
      μ = (∑' b : β, p b * m b) ∧
      (∑' x : ℤ × β, (q x.1 * p x.2) * (f x - μ) ^ 2) =
        (∑' b : β, p b * ∑' n : ℤ, q n * (f (n, b) - m b) ^ 2) +
          (∑' b : β, p b * (m b - μ) ^ 2) := by
  intro m μ
  have hqp1 : HasSum (fun x : ℤ × β => q x.1 * p x.2) 1 := by
    simpa only [one_mul] using hasSum_prod_mul hq_nn hp_nn hq1 hp1
  have hqp_nn : ∀ x : ℤ × β, 0 ≤ q x.1 * p x.2 := fun x => mul_nonneg (hq_nn x.1) (hp_nn x.2)
  have hm_bd : ∀ b : β, |m b| ≤ H := fun b => by
    have hsum_b := summable_prob_mul_of_abs_le hq_nn hq1.summable H fun n => hf (n, b)
    have hsum_abs := summable_prob_mul_of_abs_le hq_nn hq1.summable H fun n => by
      rw [abs_abs]; exact hf (n, b)
    calc |m b| = |∑' n : ℤ, q n * f (n, b)| := rfl
      _ ≤ ∑' n : ℤ, |q n * f (n, b)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_b.norm
      _ ≤ ∑' n : ℤ, q n * H := Summable.tsum_le_tsum
          (fun n => by
            rw [abs_mul, abs_of_nonneg (hq_nn n)]
            exact mul_le_mul_of_nonneg_left (hf (n, b)) (hq_nn n))
          (by simpa only [abs_mul, abs_of_nonneg (hq_nn _)] using hsum_abs)
          (hq1.summable.mul_right H)
      _ = H := by rw [tsum_mul_right, hq1.tsum_eq, one_mul]
  have hsum_joint : Summable (fun x : ℤ × β => (q x.1 * p x.2) * f x) :=
    summable_prob_mul_of_abs_le hqp_nn hqp1.summable H hf
  have hμ_eq : μ = ∑' b : β, p b * m b := by
    dsimp only [μ, m]
    rw [← (Equiv.prodComm β ℤ).tsum_eq]; dsimp only [Equiv.prodComm_apply, Prod.swap]
    have hswap : Summable (fun y : β × ℤ => (q y.2 * p y.1) * f (y.2, y.1)) :=
      (Equiv.prodComm β ℤ).summable_iff.mpr hsum_joint
    rw [hswap.tsum_prod' fun b => by
      have hb := (summable_prob_mul_of_abs_le hq_nn hq1.summable H fun n => hf (n, b)).mul_left (p b)
      exact hb.congr fun n => by ring]
    refine tsum_congr fun b => ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by ring
  have hμ_bd : |μ| ≤ H := by
    rw [hμ_eq]
    have hsum_m := summable_prob_mul_of_abs_le hp_nn hp1.summable H hm_bd
    have hsum_mabs := summable_prob_mul_of_abs_le hp_nn hp1.summable H fun b => by
      rw [abs_abs]; exact hm_bd b
    calc |∑' b : β, p b * m b|
        ≤ ∑' b : β, |p b * m b| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_m.norm
      _ ≤ ∑' b : β, p b * H := Summable.tsum_le_tsum
          (fun b => by
            rw [abs_mul, abs_of_nonneg (hp_nn b)]
            exact mul_le_mul_of_nonneg_left (hm_bd b) (hp_nn b))
          (by simpa only [abs_mul, abs_of_nonneg (hp_nn _)] using hsum_mabs)
          (hp1.summable.mul_right H)
      _ = H := by rw [tsum_mul_right, hp1.tsum_eq, one_mul]
  have hsum_var_joint : Summable (fun x : ℤ × β => (q x.1 * p x.2) * (f x - μ) ^ 2) :=
    summable_prob_mul_sq_sub hqp_nn hqp1.summable hf (fun _ => hμ_bd)
  have hfiber : ∀ b : β,
      (∑' n : ℤ, q n * (f (n, b) - μ) ^ 2) =
        (∑' n : ℤ, q n * (f (n, b) - m b) ^ 2) + (m b - μ) ^ 2 := by
    intro b
    have hs1 : Summable (fun n : ℤ => q n * (f (n, b) - m b) ^ 2) :=
      summable_prob_mul_sq_sub hq_nn hq1.summable (fun n => hf (n, b)) (fun _ => hm_bd b)
    have hs_lin : Summable (fun n : ℤ => q n * (f (n, b) - m b)) :=
      summable_prob_mul_of_abs_le (g := fun n => f (n, b) - m b) hq_nn hq1.summable (2 * H) fun n => by
        linarith [abs_sub (f (n, b)) (m b), hf (n, b), hm_bd b]
    have hzero : (∑' n : ℤ, q n * (f (n, b) - m b)) = 0 := by
      have heq : (fun n : ℤ => q n * (f (n, b) - m b)) =
          fun n : ℤ => q n * f (n, b) - m b * q n := by funext n; ring
      rw [heq, Summable.tsum_sub
            (summable_prob_mul_of_abs_le hq_nn hq1.summable H fun n => hf (n, b))
            (hq1.summable.mul_left (m b)),
          tsum_mul_left, hq1.tsum_eq, mul_one]
      dsimp only [m]; ring
    have hexp : (fun n : ℤ => q n * (f (n, b) - μ) ^ 2) =
        fun n : ℤ => (q n * (f (n, b) - m b) ^ 2 +
          2 * (m b - μ) * (q n * (f (n, b) - m b))) + (m b - μ) ^ 2 * q n := by
      funext n; ring
    rw [hexp,
        Summable.tsum_add (hs1.add (hs_lin.mul_left (2 * (m b - μ))))
          (hq1.summable.mul_left ((m b - μ) ^ 2)),
        Summable.tsum_add hs1 (hs_lin.mul_left (2 * (m b - μ))),
        tsum_mul_left, hzero, mul_zero, add_zero, tsum_mul_left, hq1.tsum_eq, mul_one]
  refine ⟨hm_bd, hμ_eq, ?_⟩
  rw [← (Equiv.prodComm β ℤ).tsum_eq]; dsimp only [Equiv.prodComm_apply, Prod.swap]
  have hswap : Summable (fun y : β × ℤ => (q y.2 * p y.1) * (f (y.2, y.1) - μ) ^ 2) :=
    (Equiv.prodComm β ℤ).summable_iff.mpr hsum_var_joint
  rw [hswap.tsum_prod' fun b =>
    ((summable_prob_mul_sq_sub hq_nn hq1.summable (fun n => hf (n, b)) (fun _ => hμ_bd)).mul_left (p b)).congr
      fun n => by ring]
  have hpull : (fun b : β => ∑' n : ℤ, (q n * p b) * (f (n, b) - μ) ^ 2) =
      fun b : β => p b * (∑' n : ℤ, q n * (f (n, b) - m b) ^ 2) + p b * (m b - μ) ^ 2 := by
    funext b
    have h1 : (∑' n : ℤ, (q n * p b) * (f (n, b) - μ) ^ 2) =
        p b * ∑' n : ℤ, q n * (f (n, b) - μ) ^ 2 := by
      rw [← tsum_mul_left]; exact tsum_congr fun n => by ring
    rw [h1, hfiber b, mul_add]
  rw [hpull]
  refine Summable.tsum_add ?_ ?_
  · refine summable_prob_mul_of_abs_le hp_nn hp1.summable ((2 * H) ^ 2) fun b => ?_
    rw [abs_of_nonneg (tsum_nonneg fun n => mul_nonneg (hq_nn n) (sq_nonneg _))]
    calc (∑' n : ℤ, q n * (f (n, b) - m b) ^ 2)
        ≤ ∑' n : ℤ, q n * (2 * H) ^ 2 := Summable.tsum_le_tsum
            (fun n => mul_le_mul_of_nonneg_left
              (by
                rw [← sq_abs]
                refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
                linarith [abs_sub (f (n, b)) (m b), hf (n, b), hm_bd b])
              (hq_nn n))
            (summable_prob_mul_sq_sub hq_nn hq1.summable (fun n => hf (n, b)) (fun _ => hm_bd b))
            (hq1.summable.mul_right ((2 * H) ^ 2))
      _ = (2 * H) ^ 2 := by rw [tsum_mul_right, hq1.tsum_eq, one_mul]
  · exact summable_prob_mul_sq_sub hp_nn hp1.summable hm_bd (fun _ => hμ_bd)

/-- Equivalence `ℤ × ℤ × ℤ × ℤ ≃ SiteZ4` matching the iterated order `(x₀, x₁, x₂, x₃)` of `boxInt4`. -/
def siteEquivInt4 : (ℤ × ℤ × ℤ × ℤ) ≃ SiteZ4 where
  toFun p := fun
    | 0 => p.1
    | 1 => p.2.1
    | 2 => p.2.2.1
    | 3 => p.2.2.2
  invFun x := (x 0, x 1, x 2, x 3)
  left_inv p := by rcases p with ⟨n₀, n₁, n₂, n₃⟩; rfl
  right_inv x := by ext i; fin_cases i <;> rfl

theorem laplaceBox4D_siteEquivInt4 (r : ℝ) (p : ℤ × ℤ × ℤ × ℤ) (z : Pt4) :
    laplaceBox4D r (siteEquivInt4 p) z =
      laplaceBox1D r (z 0 - (p.1 : ℝ)) *
        (laplaceBox1D r (z 1 - (p.2.1 : ℝ)) *
          (laplaceBox1D r (z 2 - (p.2.2.1 : ℝ)) *
            laplaceBox1D r (z 3 - (p.2.2.2 : ℝ)))) := by
  unfold laplaceBox4D
  rw [Fin.prod_univ_four]
  simp [siteEquivInt4, mul_assoc]

/-- Inductive product-measure Poincaré step: combines the 1D Laplace-box variance bound in the
first `ℤ` coordinate with a `k`-shift Poincaré bound on `β`. -/
theorem prod_var_pt_step {β : Type*} {k : ℕ} (σ : Fin k → β → β)
    {r t H : ℝ} (hr : 0 < r) (hH : 0 ≤ H)
    {p : β → ℝ} (hp_nn : ∀ b, 0 ≤ p b) (hp1 : HasSum p 1)
    {f : ℤ × β → ℝ} (hf : ∀ x, |f x| ≤ H)
    (hβ : let m : β → ℝ := fun b => ∑' n : ℤ, laplaceBox1D r (t - (n : ℝ)) * f (n, b)
          (∑' b : β, p b * (m b - ∑' b', p b' * m b') ^ 2) ≤
            (Real.exp (2 * r) / (1 - Real.exp (-r / 2)) ^ 2) *
              ∑' b : β, p b * ∑ j : Fin k, (m (σ j b) - m b) ^ 2) :
    let q : ℤ → ℝ := fun n => laplaceBox1D r (t - (n : ℝ))
    (∑' x : ℤ × β, (q x.1 * p x.2) *
        (f x - ∑' y : ℤ × β, (q y.1 * p y.2) * f y) ^ 2) ≤
      (Real.exp (2 * r) / (1 - Real.exp (-r / 2)) ^ 2) *
        ∑' x : ℤ × β, (q x.1 * p x.2) *
          ((f (x.1 + 1, x.2) - f x) ^ 2 + ∑ j : Fin k, (f (x.1, σ j x.2) - f x) ^ 2) := by
  intro q
  let C : ℝ := Real.exp (2 * r) / (1 - Real.exp (-r / 2)) ^ 2
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hq_nn : ∀ n, 0 ≤ q n := fun _ => le_of_lt (laplaceBox1D_pos hr _)
  have hq1 : HasSum q 1 := hasSum_laplaceBox1D_int hr t
  have hqp1 : HasSum (fun x : ℤ × β => q x.1 * p x.2) 1 := by
    simpa only [one_mul] using hasSum_prod_mul hq_nn hp_nn hq1 hp1
  have hqp_nn : ∀ x : ℤ × β, 0 ≤ q x.1 * p x.2 := fun x => mul_nonneg (hq_nn x.1) (hp_nn x.2)
  obtain ⟨hm_bd, hμ_eq, hsplit⟩ := cond_var_split_first hq_nn hq1 hp_nn hp1 hH hf
  let m : β → ℝ := fun b => ∑' n : ℤ, q n * f (n, b)
  change ∀ b : β, |m b| ≤ H at hm_bd
  change _ = ∑' b : β, p b * m b at hμ_eq
  change _ = (∑' b : β, p b * ∑' n : ℤ, q n * (f (n, b) - m b) ^ 2) +
    (∑' b : β, p b * (m b - _) ^ 2) at hsplit
  rw [hsplit, hμ_eq]
  have h1d : ∀ b : β,
      (∑' n : ℤ, q n * (f (n, b) - m b) ^ 2) ≤
        C * ∑' n : ℤ, q n * (f (n + 1, b) - f (n, b)) ^ 2 :=
    fun b => tsum_laplaceBox1D_var_le hr (fun n => hf (n, b)) t
  have hsum_d1 : Summable (fun x : ℤ × β => (q x.1 * p x.2) * (f (x.1 + 1, x.2) - f x) ^ 2) :=
    summable_prob_mul_sq_sub hqp_nn hqp1.summable (fun x => hf (x.1 + 1, x.2)) hf
  have hsum_d2 : Summable (fun x : ℤ × β =>
      (q x.1 * p x.2) * ∑ j : Fin k, (f (x.1, σ j x.2) - f x) ^ 2) :=
    summable_prob_mul_of_abs_le hqp_nn hqp1.summable ((k : ℝ) * (2 * H) ^ 2) fun x => by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      calc (∑ j : Fin k, (f (x.1, σ j x.2) - f x) ^ 2)
          ≤ ∑ _j : Fin k, (2 * H) ^ 2 := Finset.sum_le_sum fun j _ => by
              rw [← sq_abs]
              refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
              linarith [abs_sub (f (x.1, σ j x.2)) (f x), hf (x.1, σ j x.2), hf x]
        _ = (k : ℝ) * (2 * H) ^ 2 := by simp
  have hfirst :
      (∑' b : β, p b * ∑' n : ℤ, q n * (f (n, b) - m b) ^ 2) ≤
        C * ∑' x : ℤ × β, (q x.1 * p x.2) * (f (x.1 + 1, x.2) - f x) ^ 2 := by
    have hrhs_eq : (∑' x : ℤ × β, (q x.1 * p x.2) * (f (x.1 + 1, x.2) - f x) ^ 2) =
        ∑' b : β, p b * ∑' n : ℤ, q n * (f (n + 1, b) - f (n, b)) ^ 2 := by
      rw [← (Equiv.prodComm β ℤ).tsum_eq]; dsimp only [Equiv.prodComm_apply, Prod.swap]
      have hsw : Summable (fun y : β × ℤ => (q y.2 * p y.1) * (f (y.2 + 1, y.1) - f (y.2, y.1)) ^ 2) :=
        ((Equiv.prodComm β ℤ).summable_iff.mpr hsum_d1).congr fun _ => rfl
      rw [hsw.tsum_prod' fun b =>
        ((summable_prob_mul_sq_sub hq_nn hq1.summable (fun n => hf (n + 1, b)) (fun n => hf (n, b))).mul_left (p b)).congr
          fun n => by ring]
      refine tsum_congr fun b => ?_
      rw [← tsum_mul_left]; exact tsum_congr fun n => by ring
    rw [hrhs_eq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum
      (fun b => by have hm := mul_le_mul_of_nonneg_left (h1d b) (hp_nn b); linarith only [hm])
      (summable_prob_mul_of_abs_le (g := fun b => ∑' n : ℤ, q n * (f (n, b) - m b) ^ 2)
        hp_nn hp1.summable ((2 * H) ^ 2) fun b => by
        rw [abs_of_nonneg (tsum_nonneg fun n => mul_nonneg (hq_nn n) (sq_nonneg _))]
        calc (∑' n : ℤ, q n * (f (n, b) - m b) ^ 2)
            ≤ ∑' n : ℤ, q n * (2 * H) ^ 2 := Summable.tsum_le_tsum
                (fun n => mul_le_mul_of_nonneg_left (by
                  rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
                  linarith [abs_sub (f (n, b)) (m b), hf (n, b), hm_bd b]) (hq_nn n))
                (summable_prob_mul_sq_sub hq_nn hq1.summable (fun n => hf (n, b)) (fun _ => hm_bd b))
                (hq1.summable.mul_right ((2 * H) ^ 2))
          _ = (2 * H) ^ 2 := by rw [tsum_mul_right, hq1.tsum_eq, one_mul])
      ((summable_prob_mul_of_abs_le (g := fun b => ∑' n : ℤ, q n * (f (n + 1, b) - f (n, b)) ^ 2)
        hp_nn hp1.summable ((2 * H) ^ 2) fun b => by
        rw [abs_of_nonneg (tsum_nonneg fun n => mul_nonneg (hq_nn n) (sq_nonneg _))]
        calc (∑' n : ℤ, q n * (f (n + 1, b) - f (n, b)) ^ 2)
            ≤ ∑' n : ℤ, q n * (2 * H) ^ 2 := Summable.tsum_le_tsum
                (fun n => mul_le_mul_of_nonneg_left (by
                  rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
                  linarith [abs_sub (f (n + 1, b)) (f (n, b)), hf (n + 1, b), hf (n, b)]) (hq_nn n))
                (summable_prob_mul_sq_sub hq_nn hq1.summable (fun n => hf (n + 1, b)) (fun n => hf (n, b)))
                (hq1.summable.mul_right ((2 * H) ^ 2))
          _ = (2 * H) ^ 2 := by rw [tsum_mul_right, hq1.tsum_eq, one_mul]).mul_left C)
  have hsecond :
      (∑' b : β, p b * (m b - ∑' b', p b' * m b') ^ 2) ≤
        C * ∑' x : ℤ × β, (q x.1 * p x.2) * ∑ j : Fin k, (f (x.1, σ j x.2) - f x) ^ 2 := by
    refine le_trans hβ (mul_le_mul_of_nonneg_left ?_ hC_nn)
    have hrhs_eq : (∑' x : ℤ × β, (q x.1 * p x.2) * ∑ j : Fin k, (f (x.1, σ j x.2) - f x) ^ 2) =
        ∑' b : β, p b * ∑' n : ℤ, q n * ∑ j : Fin k, (f (n, σ j b) - f (n, b)) ^ 2 := by
      rw [← (Equiv.prodComm β ℤ).tsum_eq]; dsimp only [Equiv.prodComm_apply, Prod.swap]
      have hsw : Summable (fun y : β × ℤ =>
          (q y.2 * p y.1) * ∑ j : Fin k, (f (y.2, σ j y.1) - f (y.2, y.1)) ^ 2) :=
        ((Equiv.prodComm β ℤ).summable_iff.mpr hsum_d2).congr fun _ => rfl
      rw [hsw.tsum_prod' fun b => by
        have hb : Summable (fun n : ℤ => p b * (q n * ∑ j : Fin k, (f (n, σ j b) - f (n, b)) ^ 2)) :=
          (summable_prob_mul_of_abs_le (g := fun n => ∑ j : Fin k, (f (n, σ j b) - f (n, b)) ^ 2)
            hq_nn hq1.summable ((k : ℝ) * (2 * H) ^ 2) fun n => by
              rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
              calc (∑ j : Fin k, (f (n, σ j b) - f (n, b)) ^ 2)
                  ≤ ∑ _j : Fin k, (2 * H) ^ 2 := Finset.sum_le_sum fun j _ => by
                      rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
                      linarith [abs_sub (f (n, σ j b)) (f (n, b)), hf (n, σ j b), hf (n, b)]
                _ = (k : ℝ) * (2 * H) ^ 2 := by simp).mul_left (p b)
        exact hb.congr fun n => by ring]
      refine tsum_congr fun b => ?_
      rw [← tsum_mul_left]; exact tsum_congr fun n => by ring
    rw [hrhs_eq]
    refine Summable.tsum_le_tsum
      (fun b => mul_le_mul_of_nonneg_left (by
        have hj : ∀ j : Fin k, (m (σ j b) - m b) ^ 2 ≤
            ∑' n : ℤ, q n * (f (n, σ j b) - f (n, b)) ^ 2 := fun j => by
          have hsub : m (σ j b) - m b = ∑' n : ℤ, q n * (f (n, σ j b) - f (n, b)) := by
            dsimp only [m]
            rw [← Summable.tsum_sub
              (summable_prob_mul_of_abs_le hq_nn hq1.summable H fun n => hf (n, σ j b))
              (summable_prob_mul_of_abs_le hq_nn hq1.summable H fun n => hf (n, b))]
            exact tsum_congr fun n => by ring
          rw [hsub]
          exact sq_tsum_prob_mul_le (H := 2 * H) hq_nn hq1 (by linarith) fun n => by
            linarith [abs_sub (f (n, σ j b)) (f (n, b)), hf (n, σ j b), hf (n, b)]
        refine le_trans (Finset.sum_le_sum fun j _ => hj j) (le_of_eq ?_)
        rw [← Summable.tsum_finsetSum fun j _ =>
          summable_prob_mul_sq_sub hq_nn hq1.summable (fun n => hf (n, σ j b)) (fun n => hf (n, b))]
        exact tsum_congr fun n => (Finset.mul_sum _ _ _).symm) (hp_nn b))
      (summable_prob_mul_of_abs_le (g := fun b => ∑ j : Fin k, (m (σ j b) - m b) ^ 2)
        hp_nn hp1.summable ((k : ℝ) * (2 * H) ^ 2) fun b => by
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        calc (∑ j : Fin k, (m (σ j b) - m b) ^ 2)
            ≤ ∑ _j : Fin k, (2 * H) ^ 2 := Finset.sum_le_sum fun j _ => by
                rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
                linarith [abs_sub (m (σ j b)) (m b), hm_bd (σ j b), hm_bd b]
          _ = (k : ℝ) * (2 * H) ^ 2 := by simp)
      (summable_prob_mul_of_abs_le (g := fun b => ∑' n : ℤ, q n * ∑ j : Fin k, (f (n, σ j b) - f (n, b)) ^ 2)
        hp_nn hp1.summable ((k : ℝ) * (2 * H) ^ 2) fun b => by
        rw [abs_of_nonneg (tsum_nonneg fun n => mul_nonneg (hq_nn n)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
        calc (∑' n : ℤ, q n * ∑ j : Fin k, (f (n, σ j b) - f (n, b)) ^ 2)
            ≤ ∑' n : ℤ, q n * ((k : ℝ) * (2 * H) ^ 2) := Summable.tsum_le_tsum
                (fun n => mul_le_mul_of_nonneg_left (by
                  calc (∑ j : Fin k, (f (n, σ j b) - f (n, b)) ^ 2)
                      ≤ ∑ _j : Fin k, (2 * H) ^ 2 := Finset.sum_le_sum fun j _ => by
                          rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
                          linarith [abs_sub (f (n, σ j b)) (f (n, b)), hf (n, σ j b), hf (n, b)]
                    _ = (k : ℝ) * (2 * H) ^ 2 := by simp) (hq_nn n))
                (summable_prob_mul_of_abs_le (g := fun n => ∑ j : Fin k, (f (n, σ j b) - f (n, b)) ^ 2)
                  hq_nn hq1.summable ((k : ℝ) * (2 * H) ^ 2) fun n => by
                  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
                  calc (∑ j : Fin k, (f (n, σ j b) - f (n, b)) ^ 2)
                      ≤ ∑ _j : Fin k, (2 * H) ^ 2 := Finset.sum_le_sum fun j _ => by
                          rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
                          linarith [abs_sub (f (n, σ j b)) (f (n, b)), hf (n, σ j b), hf (n, b)]
                    _ = (k : ℝ) * (2 * H) ^ 2 := by simp)
                (hq1.summable.mul_right ((k : ℝ) * (2 * H) ^ 2))
          _ = (k : ℝ) * (2 * H) ^ 2 := by rw [tsum_mul_right, hq1.tsum_eq, one_mul])
  have hadd_sum :
      (∑' x : ℤ × β, (q x.1 * p x.2) * (f (x.1 + 1, x.2) - f x) ^ 2) +
        (∑' x : ℤ × β, (q x.1 * p x.2) * ∑ j : Fin k, (f (x.1, σ j x.2) - f x) ^ 2) =
      ∑' x : ℤ × β, (q x.1 * p x.2) *
        ((f (x.1 + 1, x.2) - f x) ^ 2 + ∑ j : Fin k, (f (x.1, σ j x.2) - f x) ^ 2) := by
    rw [← Summable.tsum_add hsum_d1 hsum_d2]
    exact tsum_congr fun x => by ring
  change _ ≤ C * _
  rw [← hadd_sum, mul_add]
  exact add_le_add hfirst hsecond

private theorem shiftSiteZ4_siteEquivInt4 (n₀ n₁ n₂ n₃ : ℤ) :
    shiftSiteZ4 (siteEquivInt4 (n₀, n₁, n₂, n₃)) 0 = siteEquivInt4 (n₀ + 1, n₁, n₂, n₃) ∧
      shiftSiteZ4 (siteEquivInt4 (n₀, n₁, n₂, n₃)) 1 = siteEquivInt4 (n₀, n₁ + 1, n₂, n₃) ∧
      shiftSiteZ4 (siteEquivInt4 (n₀, n₁, n₂, n₃)) 2 = siteEquivInt4 (n₀, n₁, n₂ + 1, n₃) ∧
      shiftSiteZ4 (siteEquivInt4 (n₀, n₁, n₂, n₃)) 3 = siteEquivInt4 (n₀, n₁, n₂, n₃ + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp [shiftSiteZ4, siteEquivInt4])

/-- **Pointwise 4D Laplace-Box Poincaré / Variance Inequality on `ℤ⁴`**:
For every `r > 0`, bounded `|h x| ≤ H`, and `z : Pt4`,
`∑'_x W_r(x, z) (h x - μ(z))² ≤ (e^{2r} / (1 - e^{-r/2})²) * ∑'_x W_r(x, z) ∑_{i=0}^3 (h(x + e_i) - h x)²`. -/
theorem laplaceBox4D_var_pt_le {r H : ℝ} (hr : 0 < r) (hH : 0 ≤ H)
    {h : SiteZ4 → ℝ} (hh : ∀ x, |h x| ≤ H) (z : Pt4) :
    (∑' x : SiteZ4, laplaceBox4D r x z *
        (h x - ∑' y : SiteZ4, laplaceBox4D r y z * h y) ^ 2) ≤
      (Real.exp (2 * r) / (1 - Real.exp (-r / 2)) ^ 2) *
        ∑' x : SiteZ4, laplaceBox4D r x z *
          ∑ i : Fin 4, (h (shiftSiteZ4 x i) - h x) ^ 2 := by
  let q (k : Fin 4) (n : ℤ) : ℝ := laplaceBox1D r (z k - (n : ℝ))
  have hq_nn : ∀ k n, 0 ≤ q k n := fun _ _ => le_of_lt (laplaceBox1D_pos hr _)
  have hq1 : ∀ k, HasSum (q k) 1 := fun k => hasSum_laplaceBox1D_int hr (z k)
  have hp₂₃ : HasSum (fun p : ℤ × ℤ => q 2 p.1 * q 3 p.2) 1 := by
    have h := hasSum_prod_mul (p := q 2) (q := q 3) (hq_nn 2) (hq_nn 3) (hq1 2) (hq1 3)
    rwa [one_mul] at h
  have hp₁₂₃ : HasSum (fun p : ℤ × ℤ × ℤ => q 1 p.1 * (q 2 p.2.1 * q 3 p.2.2)) 1 := by
    have h := hasSum_prod_mul (p := q 1) (q := fun p : ℤ × ℤ => q 2 p.1 * q 3 p.2)
      (hq_nn 1) (fun p => mul_nonneg (hq_nn 2 p.1) (hq_nn 3 p.2)) (hq1 1) hp₂₃
    rwa [one_mul] at h
  let σ₁ : Fin 1 → ℤ → ℤ := fun _ n => n + 1
  let σ₂ : Fin 2 → ℤ × ℤ → ℤ × ℤ
    | 0, (n₂, n₃) => (n₂ + 1, n₃)
    | 1, (n₂, n₃) => (n₂, n₃ + 1)
  let σ₃ : Fin 3 → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ
    | 0, (n₁, n₂, n₃) => (n₁ + 1, n₂, n₃)
    | 1, (n₁, n₂, n₃) => (n₁, n₂ + 1, n₃)
    | 2, (n₁, n₂, n₃) => (n₁, n₂, n₃ + 1)
  have h2d : ∀ {g : ℤ × ℤ → ℝ} (hg : ∀ x, |g x| ≤ H),
      (∑' x : ℤ × ℤ, (q 2 x.1 * q 3 x.2) *
          (g x - ∑' y : ℤ × ℤ, (q 2 y.1 * q 3 y.2) * g y) ^ 2) ≤
        (Real.exp (2 * r) / (1 - Real.exp (-r / 2)) ^ 2) *
          ∑' x : ℤ × ℤ, (q 2 x.1 * q 3 x.2) * ∑ j : Fin 2, (g (σ₂ j x) - g x) ^ 2 := by
    intro g hg
    have hbd₂ : ∀ n₃ : ℤ, |∑' n₂ : ℤ, q 2 n₂ * g (n₂, n₃)| ≤ H :=
      fun n₃ => abs_tsum_prob_mul_le (hq_nn 2) (hq1 2) H fun n₂ => hg (n₂, n₃)
    refine le_trans (prod_var_pt_step σ₁ hr hH (hq_nn 3) (hq1 3) hg ?_) (le_of_eq ?_)
    · dsimp only
      simpa only [Fin.sum_univ_one] using tsum_laplaceBox1D_var_le hr hbd₂ (z 3)
    · refine congrArg ((Real.exp (2 * r) / (1 - Real.exp (-r / 2)) ^ 2) * ·) (tsum_congr fun x => ?_)
      rcases x with ⟨n₂, n₃⟩
      rw [Fin.sum_univ_two, Fin.sum_univ_one]
  have h3d : ∀ {g : ℤ × ℤ × ℤ → ℝ} (hg : ∀ x, |g x| ≤ H),
      (∑' x : ℤ × ℤ × ℤ, (q 1 x.1 * (q 2 x.2.1 * q 3 x.2.2)) *
          (g x - ∑' y : ℤ × ℤ × ℤ, (q 1 y.1 * (q 2 y.2.1 * q 3 y.2.2)) * g y) ^ 2) ≤
        (Real.exp (2 * r) / (1 - Real.exp (-r / 2)) ^ 2) *
          ∑' x : ℤ × ℤ × ℤ, (q 1 x.1 * (q 2 x.2.1 * q 3 x.2.2)) *
            ∑ j : Fin 3, (g (σ₃ j x) - g x) ^ 2 := by
    intro g hg
    have hbd₁ : ∀ p : ℤ × ℤ, |∑' n₁ : ℤ, q 1 n₁ * g (n₁, p)| ≤ H :=
      fun p => abs_tsum_prob_mul_le (hq_nn 1) (hq1 1) H fun n₁ => hg (n₁, p)
    refine le_trans (prod_var_pt_step (p := fun p : ℤ × ℤ => q 2 p.1 * q 3 p.2) σ₂ hr hH
      (fun p => mul_nonneg (hq_nn 2 p.1) (hq_nn 3 p.2)) hp₂₃ hg (h2d hbd₁)) (le_of_eq ?_)
    refine congrArg ((Real.exp (2 * r) / (1 - Real.exp (-r / 2)) ^ 2) * ·) (tsum_congr fun x => ?_)
    rcases x with ⟨n₁, n₂, n₃⟩
    rw [Fin.sum_univ_three, Fin.sum_univ_two]
    dsimp only [σ₂, σ₃]
    ring
  let f₀ : ℤ × ℤ × ℤ × ℤ → ℝ := fun p => h (siteEquivInt4 p)
  have hf₀ : ∀ p, |f₀ p| ≤ H := fun p => hh (siteEquivInt4 p)
  have hbd₀ : ∀ p : ℤ × ℤ × ℤ, |∑' n₀ : ℤ, q 0 n₀ * f₀ (n₀, p)| ≤ H :=
    fun p => abs_tsum_prob_mul_le (hq_nn 0) (hq1 0) H fun n₀ => hf₀ (n₀, p)
  have h4d := prod_var_pt_step (p := fun p : ℤ × ℤ × ℤ => q 1 p.1 * (q 2 p.2.1 * q 3 p.2.2)) σ₃ hr hH
    (fun p => mul_nonneg (hq_nn 1 p.1) (mul_nonneg (hq_nn 2 p.2.1) (hq_nn 3 p.2.2))) hp₁₂₃ hf₀
    (h3d hbd₀)
  have hμ_site : (∑' y : SiteZ4, laplaceBox4D r y z * h y) =
      ∑' y : ℤ × ℤ × ℤ × ℤ, (q 0 y.1 * (q 1 y.2.1 * (q 2 y.2.2.1 * q 3 y.2.2.2))) * f₀ y := by
    rw [← siteEquivInt4.tsum_eq]
    refine tsum_congr fun p => ?_
    rw [laplaceBox4D_siteEquivInt4]
  have hlhs : (∑' x : SiteZ4, laplaceBox4D r x z *
        (h x - ∑' y : SiteZ4, laplaceBox4D r y z * h y) ^ 2) =
      ∑' x : ℤ × ℤ × ℤ × ℤ, (q 0 x.1 * (q 1 x.2.1 * (q 2 x.2.2.1 * q 3 x.2.2.2))) *
        (f₀ x - ∑' y : ℤ × ℤ × ℤ × ℤ,
          (q 0 y.1 * (q 1 y.2.1 * (q 2 y.2.2.1 * q 3 y.2.2.2))) * f₀ y) ^ 2 := by
    rw [← siteEquivInt4.tsum_eq, hμ_site]
    refine tsum_congr fun p => ?_
    rw [laplaceBox4D_siteEquivInt4]
  have hrhs : (∑' x : SiteZ4, laplaceBox4D r x z *
        ∑ i : Fin 4, (h (shiftSiteZ4 x i) - h x) ^ 2) =
      ∑' x : ℤ × ℤ × ℤ × ℤ, (q 0 x.1 * (q 1 x.2.1 * (q 2 x.2.2.1 * q 3 x.2.2.2))) *
        ((f₀ (x.1 + 1, x.2) - f₀ x) ^ 2 + ∑ j : Fin 3, (f₀ (x.1, σ₃ j x.2) - f₀ x) ^ 2) := by
    rw [← siteEquivInt4.tsum_eq]
    refine tsum_congr fun p => ?_
    rcases p with ⟨n₀, n₁, n₂, n₃⟩
    rw [laplaceBox4D_siteEquivInt4]
    congr 1
    rw [Fin.sum_univ_four, Fin.sum_univ_three]
    obtain ⟨hs0, hs1, hs2, hs3⟩ := shiftSiteZ4_siteEquivInt4 n₀ n₁ n₂ n₃
    rw [hs0, hs1, hs2, hs3]
    dsimp only [f₀, σ₃]; ring
  rw [hlhs, hrhs]
  exact h4d

/-- Uniformly summable continuous 1D series commute with `∫ t in a..b` (`a ≤ b`). -/
theorem hasSum_intervalIntegral {ι : Type*} {a b : ℝ} (hab : a ≤ b)
    {f : ι → ℝ → ℝ} (hf : ∀ i, Continuous (f i))
    {u : ι → ℝ} (hu : Summable u) (hfu : ∀ (i : ι) (t : ℝ), |f i t| ≤ u i) :
    HasSum (fun i : ι => ∫ t in a..b, f i t) (∫ t in a..b, ∑' i : ι, f i t) := by
  have hfu_norm : ∀ (i : ι) (t : ℝ), ‖f i t‖ ≤ u i := fun i t => by
    simpa [Real.norm_eq_abs] using hfu i t
  have hcont_sum : Continuous (fun t : ℝ => ∑' i : ι, f i t) :=
    continuous_tsum hf hu hfu_norm
  have hunif : TendstoUniformly (fun (s : Finset ι) (t : ℝ) => ∑ i ∈ s, f i t)
      (fun t : ℝ => ∑' i : ι, f i t) atTop :=
    tendstoUniformly_tsum hu hfu_norm
  rw [HasSum, Metric.tendsto_nhds]
  intro ε hε
  by_cases heq_ab : a = b
  · refine Filter.Eventually.of_forall fun s => ?_
    subst heq_ab; simp [hε]
  · have hlt : a < b := lt_of_le_of_ne hab heq_ab
    have hlen : 0 < b - a := sub_pos.mpr hlt
    let η : ℝ := ε / (2 * (b - a))
    have hη : 0 < η := div_pos hε (by positivity)
    filter_upwards [(Metric.tendstoUniformly_iff.mp hunif) η hη] with s hs
    rw [Real.dist_eq]
    have hsum_int : (∑ i ∈ s, ∫ t in a..b, f i t) = ∫ t in a..b, ∑ i ∈ s, f i t :=
      (intervalIntegral.integral_finsetSum fun i _ => (hf i).intervalIntegrable a b).symm
    rw [hsum_int, ← intervalIntegral.integral_sub
          ((continuous_finsetSum s fun i _ => hf i).intervalIntegrable a b)
          (hcont_sum.intervalIntegrable a b)]
    have hbd1 : (∫ t in a..b, ((∑ i ∈ s, f i t) - ∑' i : ι, f i t)) ≤ (b - a) * η := by
      calc (∫ t in a..b, ((∑ i ∈ s, f i t) - ∑' i : ι, f i t))
          ≤ ∫ _t in a..b, η := integral_mono_on hab
              (((continuous_finsetSum s fun i _ => hf i).sub hcont_sum).intervalIntegrable a b)
              (continuous_const.intervalIntegrable a b) fun t _ => by
                have ht := hs t; rw [Real.dist_eq] at ht; exact le_trans (le_abs_self _) (le_of_lt (by rwa [abs_sub_comm]))
        _ = (b - a) * η := by rw [intervalIntegral.integral_const, smul_eq_mul]
    have hbd2 : -((b - a) * η) ≤ ∫ t in a..b, ((∑ i ∈ s, f i t) - ∑' i : ι, f i t) := by
      calc -((b - a) * η)
          = ∫ _t in a..b, (-η) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ t in a..b, ((∑ i ∈ s, f i t) - ∑' i : ι, f i t) := integral_mono_on hab
              (continuous_const.intervalIntegrable a b)
              (((continuous_finsetSum s fun i _ => hf i).sub hcont_sum).intervalIntegrable a b)
              fun t _ => by
                have ht := hs t; rw [Real.dist_eq, abs_sub_comm] at ht
                exact (abs_le.mp (le_of_lt ht)).1
    have habs : |∫ t in a..b, ((∑ i ∈ s, f i t) - ∑' i : ι, f i t)| ≤ (b - a) * η :=
      abs_le.mpr ⟨hbd2, hbd1⟩
    have hcalc : (b - a) * η = ε / 2 := by
      dsimp only [η]; field_simp [ne_of_gt hlen]
    linarith

theorem intervalIntegral_tsum {ι : Type*} {a b : ℝ} (hab : a ≤ b)
    {f : ι → ℝ → ℝ} (hf : ∀ i, Continuous (f i))
    {u : ι → ℝ} (hu : Summable u) (hfu : ∀ (i : ι) (t : ℝ), |f i t| ≤ u i) :
    (∫ t in a..b, ∑' i : ι, f i t) = ∑' i : ι, ∫ t in a..b, f i t :=
  (hasSum_intervalIntegral hab hf hu hfu).tsum_eq.symm

theorem continuous_laplace1D_mean_of_sq {r H : ℝ} (hr : 0 < r) (hH : 0 ≤ H)
    {g : ℤ → ℝ} (hg : ∀ n, |g n| ≤ H) :
    Continuous (fun t : ℝ => ∑' n : ℤ, laplaceBox1D r (t - (n : ℝ)) * g n) :=
  continuous_tsum_laplaceBox1D_mul hr hH hg

theorem continuous_laplace1D_var {r H : ℝ} (hr : 0 < r) (hH : 0 ≤ H)
    {g : ℤ → ℝ} (hg : ∀ n, |g n| ≤ H) :
    Continuous (fun t : ℝ =>
      ∑' n : ℤ, laplaceBox1D r (t - (n : ℝ)) *
        (g n - ∑' m : ℤ, laplaceBox1D r (t - (m : ℝ)) * g m) ^ 2) := by
  have h1 : Continuous (fun t : ℝ => ∑' n : ℤ, laplaceBox1D r (t - (n : ℝ)) * g n ^ 2) :=
    continuous_tsum_laplaceBox1D_mul hr (sq_nonneg H) fun n => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg n) 2
  have h2 : Continuous (fun t : ℝ => ∑' n : ℤ, laplaceBox1D r (t - (n : ℝ)) * g n) :=
    continuous_tsum_laplaceBox1D_mul hr hH hg
  have heq : (fun t : ℝ =>
      ∑' n : ℤ, laplaceBox1D r (t - (n : ℝ)) *
        (g n - ∑' m : ℤ, laplaceBox1D r (t - (m : ℝ)) * g m) ^ 2) =
      fun t : ℝ =>
        (∑' n : ℤ, laplaceBox1D r (t - (n : ℝ)) * g n ^ 2) -
          (∑' m : ℤ, laplaceBox1D r (t - (m : ℝ)) * g m) ^ 2 := by
    funext t
    let q : ℤ → ℝ := fun n => laplaceBox1D r (t - (n : ℝ))
    have hq_nn : ∀ n, 0 ≤ q n := fun _ => le_of_lt (laplaceBox1D_pos hr _)
    have hq1 : HasSum q 1 := hasSum_laplaceBox1D_int hr t
    let c : ℝ := ∑' m : ℤ, q m * g m
    have hs1 : Summable (fun n : ℤ => q n * g n) :=
      summable_prob_mul_of_abs_le hq_nn hq1.summable H hg
    have hs2 : Summable (fun n : ℤ => q n * g n ^ 2) :=
      summable_prob_mul_of_abs_le hq_nn hq1.summable (H ^ 2) fun n => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg n) 2
    have hexp : (fun n : ℤ => q n * (g n - c) ^ 2) =
        fun n : ℤ => (q n * g n ^ 2 - 2 * c * (q n * g n)) + c ^ 2 * q n := by
      funext n; ring
    change (∑' n : ℤ, q n * (g n - c) ^ 2) = (∑' n : ℤ, q n * g n ^ 2) - c ^ 2
    rw [hexp,
        Summable.tsum_add (hs2.sub (hs1.mul_left (2 * c))) (hq1.summable.mul_left (c ^ 2)),
        Summable.tsum_sub hs2 (hs1.mul_left (2 * c)),
        tsum_mul_left, tsum_mul_left, hq1.tsum_eq]
    dsimp only [c]; ring
  rw [heq]
  exact h1.sub (h2.pow 2)

/-- For bounded `g : ℤ → ℝ`, the 1D Laplace-box variance is bounded uniformly by `∑' n, g n ^ 2`
whenever `Summable (fun n => g n ^ 2)`. -/
theorem laplace1D_var_le_tsum_sq {r H : ℝ} (hr : 0 < r) (_hH : 0 ≤ H)
    {g : ℤ → ℝ} (hg : ∀ n, |g n| ≤ H) (hsq : Summable (fun n : ℤ => g n ^ 2)) (t : ℝ) :
    (∑' n : ℤ, laplaceBox1D r (t - (n : ℝ)) *
        (g n - ∑' m : ℤ, laplaceBox1D r (t - (m : ℝ)) * g m) ^ 2) ≤
      ∑' n : ℤ, g n ^ 2 := by
  let q : ℤ → ℝ := fun n => laplaceBox1D r (t - (n : ℝ))
  have hq_nn : ∀ n, 0 ≤ q n := fun _ => le_of_lt (laplaceBox1D_pos hr _)
  have hq1 : HasSum q 1 := hasSum_laplaceBox1D_int hr t
  let c : ℝ := ∑' m : ℤ, q m * g m
  have hs1 : Summable (fun n : ℤ => q n * g n) :=
    summable_prob_mul_of_abs_le hq_nn hq1.summable H hg
  have hs2 : Summable (fun n : ℤ => q n * g n ^ 2) :=
    summable_prob_mul_of_abs_le hq_nn hq1.summable (H ^ 2) fun n => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg n) 2
  have hexp : (∑' n : ℤ, q n * (g n - c) ^ 2) = (∑' n : ℤ, q n * g n ^ 2) - c ^ 2 := by
    have hfun : (fun n : ℤ => q n * (g n - c) ^ 2) =
        fun n : ℤ => (q n * g n ^ 2 - 2 * c * (q n * g n)) + c ^ 2 * q n := by
      funext n; ring
    rw [hfun,
        Summable.tsum_add (hs2.sub (hs1.mul_left (2 * c))) (hq1.summable.mul_left (c ^ 2)),
        Summable.tsum_sub hs2 (hs1.mul_left (2 * c)),
        tsum_mul_left, tsum_mul_left, hq1.tsum_eq]
    dsimp only [c]; ring
  have hle2 : (∑' n : ℤ, q n * g n ^ 2) ≤ ∑' n : ℤ, g n ^ 2 :=
    Summable.tsum_le_tsum
      (fun n => mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _))
      hs2 hsq
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  change (∑' n : ℤ, q n * (g n - c) ^ 2) ≤ ∑' n : ℤ, g n ^ 2
  linarith only [hexp, hle2, hc2]

/-- Parametric continuity of `p ↦ ∑' n : ℤ, laplaceBox1D r (τ p - n) * g n p` for bounded
continuous `g n`. -/
theorem continuous_param_laplaceBox1D_tsum {E : Type*} [TopologicalSpace E]
    {r B : ℝ} (hr : 0 < r) (_hB : 0 ≤ B) {τ : E → ℝ} (hτ : Continuous τ)
    {g : ℤ → E → ℝ} (hg_cont : ∀ n, Continuous (g n)) (hg_bd : ∀ n p, |g n p| ≤ B) :
    Continuous (fun p : E => ∑' n : ℤ, laplaceBox1D r (τ p - (n : ℝ)) * g n p) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  let L : ℝ := |τ p₀| + 1
  let U_open : Set E := τ ⁻¹' Metric.ball (τ p₀) 1
  have hU_open : IsOpen U_open := Metric.isOpen_ball.preimage hτ
  have hp₀_mem : p₀ ∈ U_open := Metric.mem_ball_self zero_lt_one
  have hcontOn : ContinuousOn
      (fun p : E => ∑' n : ℤ, laplaceBox1D r (τ p - (n : ℝ)) * g n p) U_open := by
    refine continuousOn_tsum
      (fun n => (((continuous_laplaceBox1D r).comp (hτ.sub continuous_const)).mul (hg_cont n)).continuousOn)
      ((summable_laplaceBox1D_int hr 0).mul_left (Real.exp (r * L) * B))
      fun n p hp => ?_
    have hdist : |τ p - τ p₀| < 1 := by
      simpa [U_open, Real.dist_eq] using hp
    have hτL : |τ p| ≤ L := by
      have htri := abs_add_le (τ p - τ p₀) (τ p₀)
      rw [sub_add_cancel] at htri
      dsimp only [L]; linarith
    have hw := laplaceBox1D_shift_le_of_abs_le hr (0 - (n : ℝ)) (τ p) hτL
    rw [show 0 - (n : ℝ) + τ p = τ p - (n : ℝ) by ring] at hw
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_of_lt (laplaceBox1D_pos hr _))]
    calc laplaceBox1D r (τ p - (n : ℝ)) * |g n p|
        ≤ (Real.exp (r * L) * laplaceBox1D r (0 - (n : ℝ))) * B :=
          mul_le_mul hw (hg_bd n p) (abs_nonneg _)
            (mul_nonneg (Real.exp_nonneg _) (le_of_lt (laplaceBox1D_pos hr _)))
      _ = (Real.exp (r * L) * B) * laplaceBox1D r (0 - (n : ℝ)) := by ring
  exact hcontOn.continuousAt (hU_open.mem_nhds hp₀_mem)

/-- Parametric continuity of the 1D Laplace-box variance `p ↦ Var_{w_r(τ p - ·)}(g · p)`. -/
theorem continuous_param_laplaceBox1D_var {E : Type*} [TopologicalSpace E]
    {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) {τ : E → ℝ} (hτ : Continuous τ)
    {g : ℤ → E → ℝ} (hg_cont : ∀ n, Continuous (g n)) (hg_bd : ∀ n p, |g n p| ≤ B) :
    Continuous (fun p : E =>
      ∑' n : ℤ, laplaceBox1D r (τ p - (n : ℝ)) *
        (g n p - ∑' m : ℤ, laplaceBox1D r (τ p - (m : ℝ)) * g m p) ^ 2) := by
  have h1 : Continuous (fun p : E => ∑' n : ℤ, laplaceBox1D r (τ p - (n : ℝ)) * g n p ^ 2) :=
    continuous_param_laplaceBox1D_tsum hr (sq_nonneg B) hτ (fun n => (hg_cont n).pow 2) fun n p => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd n p) 2
  have h2 : Continuous (fun p : E => ∑' m : ℤ, laplaceBox1D r (τ p - (m : ℝ)) * g m p) :=
    continuous_param_laplaceBox1D_tsum hr hB hτ hg_cont hg_bd
  have heq : (fun p : E =>
      ∑' n : ℤ, laplaceBox1D r (τ p - (n : ℝ)) *
        (g n p - ∑' m : ℤ, laplaceBox1D r (τ p - (m : ℝ)) * g m p) ^ 2) =
      fun p : E =>
        (∑' n : ℤ, laplaceBox1D r (τ p - (n : ℝ)) * g n p ^ 2) -
          (∑' m : ℤ, laplaceBox1D r (τ p - (m : ℝ)) * g m p) ^ 2 := by
    funext p
    let q : ℤ → ℝ := fun n => laplaceBox1D r (τ p - (n : ℝ))
    have hq_nn : ∀ n, 0 ≤ q n := fun _ => le_of_lt (laplaceBox1D_pos hr _)
    have hq1 : HasSum q 1 := hasSum_laplaceBox1D_int hr (τ p)
    let c : ℝ := ∑' m : ℤ, q m * g m p
    have hs1 : Summable (fun n : ℤ => q n * g n p) :=
      summable_prob_mul_of_abs_le hq_nn hq1.summable B fun n => hg_bd n p
    have hs2 : Summable (fun n : ℤ => q n * g n p ^ 2) :=
      summable_prob_mul_of_abs_le hq_nn hq1.summable (B ^ 2) fun n => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd n p) 2
    have hfun : (fun n : ℤ => q n * (g n p - c) ^ 2) =
        fun n : ℤ => (q n * g n p ^ 2 - 2 * c * (q n * g n p)) + c ^ 2 * q n := by
      funext n; ring
    change (∑' n : ℤ, q n * (g n p - c) ^ 2) = (∑' n : ℤ, q n * g n p ^ 2) - c ^ 2
    rw [hfun,
        Summable.tsum_add (hs2.sub (hs1.mul_left (2 * c))) (hq1.summable.mul_left (c ^ 2)),
        Summable.tsum_sub hs2 (hs1.mul_left (2 * c)),
        tsum_mul_left, tsum_mul_left, hq1.tsum_eq]
    dsimp only [c]; ring
  rw [heq]
  exact h1.sub (h2.pow 2)

private abbrev varF0 (h : SiteZ4 → ℝ) (p : ℤ × ℤ × ℤ × ℤ) : ℝ := h (siteEquivInt4 p)

private noncomputable def varF1 (r : ℝ) (h : SiteZ4 → ℝ) (x₀ : ℝ) (b : ℤ × ℤ × ℤ) : ℝ :=
  ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varF0 h (n₀, b)

private noncomputable def varF2 (r : ℝ) (h : SiteZ4 → ℝ) (x₀ x₁ : ℝ) (c : ℤ × ℤ) : ℝ :=
  ∑' n₁ : ℤ, laplaceBox1D r (x₁ - (n₁ : ℝ)) * varF1 r h x₀ (n₁, c)

private noncomputable def varF3 (r : ℝ) (h : SiteZ4 → ℝ) (x₀ x₁ x₂ : ℝ) (n₃ : ℤ) : ℝ :=
  ∑' n₂ : ℤ, laplaceBox1D r (x₂ - (n₂ : ℝ)) * varF2 r h x₀ x₁ (n₂, n₃)

private noncomputable def varU1 (h : SiteZ4 → ℝ) (b : ℤ × ℤ × ℤ) : ℝ :=
  ∑' n₀ : ℤ, varF0 h (n₀, b) ^ 2

private noncomputable def varU2 (h : SiteZ4 → ℝ) (c : ℤ × ℤ) : ℝ :=
  ∑' n₁ : ℤ, varU1 h (n₁, c)

private noncomputable def varU3 (h : SiteZ4 → ℝ) (n₃ : ℤ) : ℝ :=
  ∑' n₂ : ℤ, varU2 h (n₂, n₃)

private noncomputable def varV0 (r : ℝ) (h : SiteZ4 → ℝ) (x₀ : ℝ) (b : ℤ × ℤ × ℤ) : ℝ :=
  ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * (varF0 h (n₀, b) - varF1 r h x₀ b) ^ 2

private noncomputable def varV1 (r : ℝ) (h : SiteZ4 → ℝ) (x₀ x₁ : ℝ) (c : ℤ × ℤ) : ℝ :=
  ∑' n₁ : ℤ, laplaceBox1D r (x₁ - (n₁ : ℝ)) * (varF1 r h x₀ (n₁, c) - varF2 r h x₀ x₁ c) ^ 2

private noncomputable def varV2 (r : ℝ) (h : SiteZ4 → ℝ) (x₀ x₁ x₂ : ℝ) (n₃ : ℤ) : ℝ :=
  ∑' n₂ : ℤ, laplaceBox1D r (x₂ - (n₂ : ℝ)) * (varF2 r h x₀ x₁ (n₂, n₃) - varF3 r h x₀ x₁ x₂ n₃) ^ 2

private noncomputable def varV3 (r : ℝ) (h : SiteZ4 → ℝ) (x₀ x₁ x₂ x₃ : ℝ) : ℝ :=
  ∑' n₃ : ℤ, laplaceBox1D r (x₃ - (n₃ : ℝ)) *
    (varF3 r h x₀ x₁ x₂ n₃ - ∑' m₃ : ℤ, laplaceBox1D r (x₃ - (m₃ : ℝ)) * varF3 r h x₀ x₁ x₂ m₃) ^ 2

private noncomputable def varT0 (r : ℝ) (h : SiteZ4 → ℝ) (z : Pt4) : ℝ :=
  ∑' b : ℤ × ℤ × ℤ,
    (laplaceBox1D r (z 1 - (b.1 : ℝ)) *
      (laplaceBox1D r (z 2 - (b.2.1 : ℝ)) * laplaceBox1D r (z 3 - (b.2.2 : ℝ)))) *
      varV0 r h (z 0) b

private noncomputable def varT1 (r : ℝ) (h : SiteZ4 → ℝ) (z : Pt4) : ℝ :=
  ∑' c : ℤ × ℤ,
    (laplaceBox1D r (z 2 - (c.1 : ℝ)) * laplaceBox1D r (z 3 - (c.2 : ℝ))) *
      varV1 r h (z 0) (z 1) c

private noncomputable def varT2 (r : ℝ) (h : SiteZ4 → ℝ) (z : Pt4) : ℝ :=
  ∑' n₃ : ℤ, laplaceBox1D r (z 3 - (n₃ : ℝ)) * varV2 r h (z 0) (z 1) (z 2) n₃

private noncomputable def varT3 (r : ℝ) (h : SiteZ4 → ℝ) (z : Pt4) : ℝ :=
  varV3 r h (z 0) (z 1) (z 2) (z 3)

private abbrev varΔ0 (h : SiteZ4 → ℝ) (n₀ : ℤ) (b : ℤ × ℤ × ℤ) : ℝ :=
  (varF0 h (n₀ + 1, b) - varF0 h (n₀, b)) ^ 2

private abbrev varΔ1 (h : SiteZ4 → ℝ) (n₀ n₁ : ℤ) (c : ℤ × ℤ) : ℝ :=
  (varF0 h (n₀, n₁ + 1, c) - varF0 h (n₀, n₁, c)) ^ 2

private abbrev varΔ2 (h : SiteZ4 → ℝ) (n₀ n₁ n₂ n₃ : ℤ) : ℝ :=
  (varF0 h (n₀, n₁, n₂ + 1, n₃) - varF0 h (n₀, n₁, n₂, n₃)) ^ 2

private abbrev varΔ3 (h : SiteZ4 → ℝ) (n₀ n₁ n₂ n₃ : ℤ) : ℝ :=
  (varF0 h (n₀, n₁, n₂, n₃ + 1) - varF0 h (n₀, n₁, n₂, n₃)) ^ 2

private noncomputable def varD3 (r : ℝ) (h : SiteZ4 → ℝ) (z : Pt4) : ℝ :=
  ∑' p : ℤ × ℤ × ℤ × ℤ,
    (laplaceBox1D r (z 0 - (p.1 : ℝ)) *
      (laplaceBox1D r (z 1 - (p.2.1 : ℝ)) * laplaceBox1D r (z 2 - (p.2.2.1 : ℝ)))) *
      varΔ3 h p.1 p.2.1 p.2.2.1 p.2.2.2

private theorem summable_varDiff_axis {h : SiteZ4 → ℝ}
    (hh2 : Summable (fun x : SiteZ4 => h x ^ 2)) (i : Fin 4) :
    Summable (fun x : SiteZ4 => (h (shiftSiteZ4 x i) - h x) ^ 2) := by
  have hsh : Summable (fun x : SiteZ4 => h (shiftSiteZ4 x i) ^ 2) :=
    (stepSiteEquiv (true, i)).summable_iff.mpr hh2
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun x => ?_) ((hsh.add hh2).mul_left 2)
  nlinarith [sq_nonneg (h (shiftSiteZ4 x i) + h x)]

private theorem varF1_bd {r H : ℝ} (hr : 0 < r) {h : SiteZ4 → ℝ} (hh : ∀ x, |h x| ≤ H)
    (x₀ : ℝ) (b : ℤ × ℤ × ℤ) : |varF1 r h x₀ b| ≤ H := by
  unfold varF1
  exact abs_tsum_prob_mul_le (fun _ => le_of_lt (laplaceBox1D_pos hr _))
    (hasSum_laplaceBox1D_int hr x₀) H fun n₀ => hh (siteEquivInt4 (n₀, b))

private theorem varF2_bd {r H : ℝ} (hr : 0 < r) {h : SiteZ4 → ℝ} (hh : ∀ x, |h x| ≤ H)
    (x₀ x₁ : ℝ) (c : ℤ × ℤ) : |varF2 r h x₀ x₁ c| ≤ H := by
  unfold varF2
  exact abs_tsum_prob_mul_le (fun _ => le_of_lt (laplaceBox1D_pos hr _))
    (hasSum_laplaceBox1D_int hr x₁) H fun n₁ => varF1_bd hr hh x₀ (n₁, c)

private theorem varF3_bd {r H : ℝ} (hr : 0 < r) {h : SiteZ4 → ℝ} (hh : ∀ x, |h x| ≤ H)
    (x₀ x₁ x₂ : ℝ) (n₃ : ℤ) : |varF3 r h x₀ x₁ x₂ n₃| ≤ H := by
  unfold varF3
  exact abs_tsum_prob_mul_le (fun _ => le_of_lt (laplaceBox1D_pos hr _))
    (hasSum_laplaceBox1D_int hr x₂) H fun n₂ => varF2_bd hr hh x₀ x₁ (n₂, n₃)

private theorem varU_summable_props {h : SiteZ4 → ℝ}
    (hh2 : Summable (fun x : SiteZ4 => h x ^ 2)) :
    (∀ b, 0 ≤ varU1 h b) ∧
    (∀ b, Summable (fun n₀ : ℤ => varF0 h (n₀, b) ^ 2)) ∧
    Summable (varU1 h) ∧
    (∀ c, 0 ≤ varU2 h c) ∧
    (∀ c, Summable (fun n₁ : ℤ => varU1 h (n₁, c))) ∧
    Summable (varU2 h) ∧
    (∀ n₃, 0 ≤ varU3 h n₃) ∧
    (∀ n₃, Summable (fun n₂ : ℤ => varU2 h (n₂, n₃))) ∧
    Summable (varU3 h) := by
  have hf₀_sq : Summable (fun p : ℤ × ℤ × ℤ × ℤ => varF0 h p ^ 2) :=
    (siteEquivInt4.summable_iff.mpr hh2).congr fun _ => rfl
  have hf₀_swap : Summable (fun y : (ℤ × ℤ × ℤ) × ℤ => varF0 h (y.2, y.1) ^ 2) :=
    ((Equiv.prodComm (ℤ × ℤ × ℤ) ℤ).summable_iff.mpr hf₀_sq).congr fun _ => rfl
  have hu₁_each : ∀ b : ℤ × ℤ × ℤ, Summable (fun n₀ : ℤ => varF0 h (n₀, b) ^ 2) := fun b =>
    (summable_prod_of_nonneg (f := fun y : (ℤ × ℤ × ℤ) × ℤ => varF0 h (y.2, y.1) ^ 2)
      (fun _ => sq_nonneg _)).mp hf₀_swap |>.1 b
  have hu₁_nn : ∀ b, 0 ≤ varU1 h b := fun b => by unfold varU1; exact tsum_nonneg fun _ => sq_nonneg _
  have hu₁_sum : Summable (varU1 h) := by
    unfold varU1
    exact (summable_prod_of_nonneg (f := fun y : (ℤ × ℤ × ℤ) × ℤ => varF0 h (y.2, y.1) ^ 2)
      (fun _ => sq_nonneg _)).mp hf₀_swap |>.2
  have hu₁_swap : Summable (fun y : (ℤ × ℤ) × ℤ => varU1 h (y.2, y.1)) :=
    ((Equiv.prodComm (ℤ × ℤ) ℤ).summable_iff.mpr hu₁_sum).congr fun _ => rfl
  have hu₂_each : ∀ c : ℤ × ℤ, Summable (fun n₁ : ℤ => varU1 h (n₁, c)) := fun c =>
    (summable_prod_of_nonneg (f := fun y : (ℤ × ℤ) × ℤ => varU1 h (y.2, y.1))
      (fun y => hu₁_nn (y.2, y.1))).mp hu₁_swap |>.1 c
  have hu₂_nn : ∀ c, 0 ≤ varU2 h c := fun c => by unfold varU2; exact tsum_nonneg fun n₁ => hu₁_nn (n₁, c)
  have hu₂_sum : Summable (varU2 h) := by
    unfold varU2
    exact (summable_prod_of_nonneg (f := fun y : (ℤ × ℤ) × ℤ => varU1 h (y.2, y.1))
      (fun y => hu₁_nn (y.2, y.1))).mp hu₁_swap |>.2
  have hu₂_swap : Summable (fun y : ℤ × ℤ => varU2 h (y.2, y.1)) :=
    ((Equiv.prodComm ℤ ℤ).summable_iff.mpr hu₂_sum).congr fun _ => rfl
  have hu₃_each : ∀ n₃ : ℤ, Summable (fun n₂ : ℤ => varU2 h (n₂, n₃)) := fun n₃ =>
    (summable_prod_of_nonneg (f := fun y : ℤ × ℤ => varU2 h (y.2, y.1))
      (fun y => hu₂_nn (y.2, y.1))).mp hu₂_swap |>.1 n₃
  have hu₃_nn : ∀ n₃, 0 ≤ varU3 h n₃ := fun n₃ => by unfold varU3; exact tsum_nonneg fun n₂ => hu₂_nn (n₂, n₃)
  have hu₃_sum : Summable (varU3 h) := by
    unfold varU3
    exact (summable_prod_of_nonneg (f := fun y : ℤ × ℤ => varU2 h (y.2, y.1))
      (fun y => hu₂_nn (y.2, y.1))).mp hu₂_swap |>.2
  exact ⟨hu₁_nn, hu₁_each, hu₁_sum, hu₂_nn, hu₂_each, hu₂_sum, hu₃_nn, hu₃_each, hu₃_sum⟩

private theorem varF_sq_and_V_bounds {r H : ℝ} (hr : 0 < r) (hH : 0 ≤ H)
    {h : SiteZ4 → ℝ} (hh : ∀ x, |h x| ≤ H) (hh2 : Summable (fun x : SiteZ4 => h x ^ 2)) :
    (∀ x₀ b, varF1 r h x₀ b ^ 2 ≤ varU1 h b) ∧
    (∀ x₀ x₁ c, varF2 r h x₀ x₁ c ^ 2 ≤ varU2 h c) ∧
    (∀ x₀ x₁ x₂ n₃, varF3 r h x₀ x₁ x₂ n₃ ^ 2 ≤ varU3 h n₃) ∧
    (∀ x₀ b, |varV0 r h x₀ b| ≤ varU1 h b) ∧
    (∀ x₀ x₁ c, |varV1 r h x₀ x₁ c| ≤ varU2 h c) ∧
    (∀ x₀ x₁ x₂ n₃, |varV2 r h x₀ x₁ x₂ n₃| ≤ varU3 h n₃) := by
  obtain ⟨_, hu₁_each, _, _, hu₂_each, _, _, hu₃_each, _⟩ := varU_summable_props hh2
  have hf₀ : ∀ p, |varF0 h p| ≤ H := fun p => hh (siteEquivInt4 p)
  have hf₁_sq_le : ∀ x₀ b, varF1 r h x₀ b ^ 2 ≤ varU1 h b := fun x₀ b => by
    unfold varF1 varU1
    refine le_trans (sq_tsum_prob_mul_le (fun _ => le_of_lt (laplaceBox1D_pos hr _))
      (hasSum_laplaceBox1D_int hr x₀) hH (fun n₀ => hf₀ (n₀, b))) ?_
    exact Summable.tsum_le_tsum
      (fun n₀ => mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _))
      (summable_prob_mul_of_abs_le (g := fun n₀ => varF0 h (n₀, b) ^ 2)
        (fun _ => le_of_lt (laplaceBox1D_pos hr _))
        (summable_laplaceBox1D_int hr x₀) (H ^ 2) fun n₀ => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hf₀ (n₀, b)) 2)
      (hu₁_each b)
  have hf₂_sq_le : ∀ x₀ x₁ c, varF2 r h x₀ x₁ c ^ 2 ≤ varU2 h c := fun x₀ x₁ c => by
    unfold varF2 varU2
    refine le_trans (sq_tsum_prob_mul_le (fun _ => le_of_lt (laplaceBox1D_pos hr _))
      (hasSum_laplaceBox1D_int hr x₁) hH (fun n₁ => varF1_bd hr hh x₀ (n₁, c))) ?_
    exact Summable.tsum_le_tsum
      (fun n₁ => le_trans (mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _))
        (hf₁_sq_le x₀ (n₁, c)))
      (summable_prob_mul_of_abs_le (g := fun n₁ => varF1 r h x₀ (n₁, c) ^ 2)
        (fun _ => le_of_lt (laplaceBox1D_pos hr _))
        (summable_laplaceBox1D_int hr x₁) (H ^ 2) fun n₁ => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (varF1_bd hr hh x₀ (n₁, c)) 2)
      (hu₂_each c)
  have hf₃_sq_le : ∀ x₀ x₁ x₂ n₃, varF3 r h x₀ x₁ x₂ n₃ ^ 2 ≤ varU3 h n₃ := fun x₀ x₁ x₂ n₃ => by
    unfold varF3 varU3
    refine le_trans (sq_tsum_prob_mul_le (fun _ => le_of_lt (laplaceBox1D_pos hr _))
      (hasSum_laplaceBox1D_int hr x₂) hH (fun n₂ => varF2_bd hr hh x₀ x₁ (n₂, n₃))) ?_
    exact Summable.tsum_le_tsum
      (fun n₂ => le_trans (mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _))
        (hf₂_sq_le x₀ x₁ (n₂, n₃)))
      (summable_prob_mul_of_abs_le (g := fun n₂ => varF2 r h x₀ x₁ (n₂, n₃) ^ 2)
        (fun _ => le_of_lt (laplaceBox1D_pos hr _))
        (summable_laplaceBox1D_int hr x₂) (H ^ 2) fun n₂ => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (varF2_bd hr hh x₀ x₁ (n₂, n₃)) 2)
      (hu₃_each n₃)
  have hV₀_le : ∀ x₀ b, |varV0 r h x₀ b| ≤ varU1 h b := fun x₀ b => by
    unfold varV0 varF1 varU1
    rw [abs_of_nonneg (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))]
    exact laplace1D_var_le_tsum_sq hr hH (fun n₀ => hf₀ (n₀, b)) (hu₁_each b) x₀
  have hV₁_le : ∀ x₀ x₁ c, |varV1 r h x₀ x₁ c| ≤ varU2 h c := fun x₀ x₁ c => by
    unfold varV1 varF2
    rw [abs_of_nonneg (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))]
    have hs : Summable (fun n₁ : ℤ => varF1 r h x₀ (n₁, c) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n₁ => hf₁_sq_le x₀ (n₁, c)) (hu₂_each c)
    refine le_trans (laplace1D_var_le_tsum_sq hr hH (fun n₁ => varF1_bd hr hh x₀ (n₁, c)) hs x₁) ?_
    unfold varU2
    exact Summable.tsum_le_tsum (fun n₁ => hf₁_sq_le x₀ (n₁, c)) hs (hu₂_each c)
  have hV₂_le : ∀ x₀ x₁ x₂ n₃, |varV2 r h x₀ x₁ x₂ n₃| ≤ varU3 h n₃ := fun x₀ x₁ x₂ n₃ => by
    unfold varV2 varF3
    rw [abs_of_nonneg (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))]
    have hs : Summable (fun n₂ : ℤ => varF2 r h x₀ x₁ (n₂, n₃) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n₂ => hf₂_sq_le x₀ x₁ (n₂, n₃)) (hu₃_each n₃)
    refine le_trans (laplace1D_var_le_tsum_sq hr hH (fun n₂ => varF2_bd hr hh x₀ x₁ (n₂, n₃)) hs x₂) ?_
    unfold varU3
    exact Summable.tsum_le_tsum (fun n₂ => hf₂_sq_le x₀ x₁ (n₂, n₃)) hs (hu₃_each n₃)
  exact ⟨hf₁_sq_le, hf₂_sq_le, hf₃_sq_le, hV₀_le, hV₁_le, hV₂_le⟩

private theorem var_pt_eq_sum_T {r H : ℝ} (hr : 0 < r) (hH : 0 ≤ H)
    {h : SiteZ4 → ℝ} (hh : ∀ x, |h x| ≤ H) (z : Pt4) :
    (∑' x : SiteZ4, laplaceBox4D r x z *
      (h x - ∑' y : SiteZ4, laplaceBox4D r y z * h y) ^ 2) =
    varT0 r h z + varT1 r h z + varT2 r h z + varT3 r h z := by
  let q (k : Fin 4) (n : ℤ) : ℝ := laplaceBox1D r (z k - (n : ℝ))
  have hq_nn : ∀ k n, 0 ≤ q k n := fun _ _ => le_of_lt (laplaceBox1D_pos hr _)
  have hq1 : ∀ k, HasSum (q k) 1 := fun k => hasSum_laplaceBox1D_int hr (z k)
  have hp₂₃ : HasSum (fun p : ℤ × ℤ => q 2 p.1 * q 3 p.2) 1 := by
    have h0 := hasSum_prod_mul (p := q 2) (q := q 3) (hq_nn 2) (hq_nn 3) (hq1 2) (hq1 3)
    rwa [one_mul] at h0
  have hp₁₂₃ : HasSum (fun p : ℤ × ℤ × ℤ => q 1 p.1 * (q 2 p.2.1 * q 3 p.2.2)) 1 := by
    have h0 := hasSum_prod_mul (p := q 1) (q := fun p : ℤ × ℤ => q 2 p.1 * q 3 p.2)
      (hq_nn 1) (fun p => mul_nonneg (hq_nn 2 p.1) (hq_nn 3 p.2)) (hq1 1) hp₂₃
    rwa [one_mul] at h0
  obtain ⟨_, hμ₀, hsp₀⟩ := cond_var_split_first
    (q := q 0) (p := fun p : ℤ × ℤ × ℤ => q 1 p.1 * (q 2 p.2.1 * q 3 p.2.2))
    (hq_nn 0) (hq1 0)
    (fun p => mul_nonneg (hq_nn 1 p.1) (mul_nonneg (hq_nn 2 p.2.1) (hq_nn 3 p.2.2)))
    hp₁₂₃ hH (fun p => hh (siteEquivInt4 p))
  obtain ⟨_, hμ₁, hsp₁⟩ := cond_var_split_first
    (q := q 1) (p := fun p : ℤ × ℤ => q 2 p.1 * q 3 p.2)
    (hq_nn 1) (hq1 1)
    (fun p => mul_nonneg (hq_nn 2 p.1) (hq_nn 3 p.2)) hp₂₃ hH (varF1_bd hr hh (z 0))
  obtain ⟨_, hμ₂, hsp₂⟩ := cond_var_split_first (hq_nn 2) (hq1 2) (hq_nn 3) (hq1 3) hH
    (varF2_bd hr hh (z 0) (z 1))
  change _ = ∑' b : ℤ × ℤ × ℤ, (q 1 b.1 * (q 2 b.2.1 * q 3 b.2.2)) * varF1 r h (z 0) b at hμ₀
  change _ = (∑' b : ℤ × ℤ × ℤ, (q 1 b.1 * (q 2 b.2.1 * q 3 b.2.2)) * varV0 r h (z 0) b) +
    (∑' b : ℤ × ℤ × ℤ, (q 1 b.1 * (q 2 b.2.1 * q 3 b.2.2)) *
      (varF1 r h (z 0) b - _) ^ 2) at hsp₀
  change _ = ∑' c : ℤ × ℤ, (q 2 c.1 * q 3 c.2) * varF2 r h (z 0) (z 1) c at hμ₁
  change _ = (∑' c : ℤ × ℤ, (q 2 c.1 * q 3 c.2) * varV1 r h (z 0) (z 1) c) +
    (∑' c : ℤ × ℤ, (q 2 c.1 * q 3 c.2) * (varF2 r h (z 0) (z 1) c - _) ^ 2) at hsp₁
  change _ = ∑' n₃ : ℤ, q 3 n₃ * varF3 r h (z 0) (z 1) (z 2) n₃ at hμ₂
  change _ = (∑' n₃ : ℤ, q 3 n₃ * varV2 r h (z 0) (z 1) (z 2) n₃) +
    (∑' n₃ : ℤ, q 3 n₃ * (varF3 r h (z 0) (z 1) (z 2) n₃ - _) ^ 2) at hsp₂
  have hμ_site : (∑' y : SiteZ4, laplaceBox4D r y z * h y) =
      ∑' y : ℤ × ℤ × ℤ × ℤ, (q 0 y.1 * (q 1 y.2.1 * (q 2 y.2.2.1 * q 3 y.2.2.2))) * varF0 h y := by
    rw [← siteEquivInt4.tsum_eq]; refine tsum_congr fun p => ?_
    rw [laplaceBox4D_siteEquivInt4]
  have hlhs : (∑' x : SiteZ4, laplaceBox4D r x z *
        (h x - ∑' y : SiteZ4, laplaceBox4D r y z * h y) ^ 2) =
      ∑' x : ℤ × ℤ × ℤ × ℤ, (q 0 x.1 * (q 1 x.2.1 * (q 2 x.2.2.1 * q 3 x.2.2.2))) *
        (varF0 h x - ∑' y : ℤ × ℤ × ℤ × ℤ,
          (q 0 y.1 * (q 1 y.2.1 * (q 2 y.2.2.1 * q 3 y.2.2.2))) * varF0 h y) ^ 2 := by
    rw [← siteEquivInt4.tsum_eq, hμ_site]; refine tsum_congr fun p => ?_
    rw [laplaceBox4D_siteEquivInt4]
  rw [hlhs, hsp₀, hμ₀, hsp₁, hμ₁, hsp₂, hμ₂]
  unfold varT0 varT1 varT2 varT3 varV3
  dsimp only [q]
  ring

private theorem cont_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : X → Y} (hf : Continuous f) (h : ∀ x, f x = g x) : Continuous g := by
  have heq : g = f := funext fun x => (h x).symm
  rwa [heq]

private theorem cont_pt4_coord (i : Fin 4) : Continuous (fun z : Pt4 => z i) :=
  continuous_apply i

private theorem mul2_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    a * b ≤ 1 :=
  le_trans (mul_le_of_le_one_right ha0 hb1) ha1

private theorem mul3_le_one {a b c : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) : a * (b * c) ≤ 1 :=
  le_trans (mul_le_of_le_one_right ha0 (le_trans (mul_le_of_le_one_right hb0 hc1) hb1)) ha1

private theorem varV_and_T_continuous {r H : ℝ} (hr : 0 < r) (hH : 0 ≤ H)
    {h : SiteZ4 → ℝ} (hh : ∀ x, |h x| ≤ H) (hh2 : Summable (fun x : SiteZ4 => h x ^ 2)) :
    (∀ b, Continuous (fun x₀ : ℝ => varV0 r h x₀ b)) ∧
    (∀ c, Continuous (fun p : ℝ × ℝ => varV1 r h p.1 p.2 c)) ∧
    (∀ n₃, Continuous (fun p : ℝ × ℝ × ℝ => varV2 r h p.1 p.2.1 p.2.2 n₃)) ∧
    Continuous (varT0 r h) ∧
    Continuous (varT1 r h) ∧
    Continuous (varT2 r h) ∧
    Continuous (varT3 r h) := by
  obtain ⟨_, _, hu₁_sum, _, _, hu₂_sum, _, _, hu₃_sum⟩ := varU_summable_props hh2
  obtain ⟨_, _, _, hV₀_le, hV₁_le, hV₂_le⟩ := varF_sq_and_V_bounds hr hH hh hh2
  have hf₀ : ∀ p, |varF0 h p| ≤ H := fun p => hh (siteEquivInt4 p)
  have hcont_f₁ : ∀ b, Continuous (fun x₀ : ℝ => varF1 r h x₀ b) := fun b => by
    unfold varF1
    exact continuous_tsum_laplaceBox1D_mul hr hH fun n₀ => hf₀ (n₀, b)
  have hcont_f₂ : ∀ c, Continuous (fun p : ℝ × ℝ => varF2 r h p.1 p.2 c) := fun c => by
    unfold varF2
    exact continuous_param_laplaceBox1D_tsum (g := fun n₁ p => varF1 r h p.1 (n₁, c)) hr hH continuous_snd
      (fun n₁ => cont_congr ((hcont_f₁ (n₁, c)).comp continuous_fst) (fun _ => rfl))
      (fun n₁ p => varF1_bd hr hh p.1 (n₁, c))
  have hcont_f₃ : ∀ n₃, Continuous (fun p : ℝ × ℝ × ℝ => varF3 r h p.1 p.2.1 p.2.2 n₃) := fun n₃ => by
    unfold varF3
    exact continuous_param_laplaceBox1D_tsum (g := fun n₂ p => varF2 r h p.1 p.2.1 (n₂, n₃)) hr hH
      (cont_congr (continuous_snd.comp continuous_snd) (fun _ => rfl))
      (fun n₂ => cont_congr
        ((hcont_f₂ (n₂, n₃)).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
        (fun _ => rfl))
      (fun n₂ p => varF2_bd hr hh p.1 p.2.1 (n₂, n₃))
  have hcont_V₀ : ∀ b, Continuous (fun x₀ : ℝ => varV0 r h x₀ b) := fun b => by
    unfold varV0 varF1
    exact continuous_laplace1D_var hr hH fun n₀ => hf₀ (n₀, b)
  have hcont_V₁ : ∀ c, Continuous (fun p : ℝ × ℝ => varV1 r h p.1 p.2 c) := fun c => by
    unfold varV1 varF2
    exact continuous_param_laplaceBox1D_var (g := fun n₁ p => varF1 r h p.1 (n₁, c)) hr hH continuous_snd
      (fun n₁ => cont_congr ((hcont_f₁ (n₁, c)).comp continuous_fst) (fun _ => rfl))
      (fun n₁ p => varF1_bd hr hh p.1 (n₁, c))
  have hcont_V₂ : ∀ n₃, Continuous (fun p : ℝ × ℝ × ℝ => varV2 r h p.1 p.2.1 p.2.2 n₃) := fun n₃ => by
    unfold varV2 varF3
    exact continuous_param_laplaceBox1D_var (g := fun n₂ p => varF2 r h p.1 p.2.1 (n₂, n₃)) hr hH
      (cont_congr (continuous_snd.comp continuous_snd) (fun _ => rfl))
      (fun n₂ => cont_congr
        ((hcont_f₂ (n₂, n₃)).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
        (fun _ => rfl))
      (fun n₂ p => varF2_bd hr hh p.1 p.2.1 (n₂, n₃))
  have hcont_T₃ : Continuous (varT3 r h) := by
    unfold varT3 varV3
    have ha0 : Continuous (fun z : Pt4 => z 0) := continuous_apply 0
    have ha1 : Continuous (fun z : Pt4 => z 1) := continuous_apply 1
    have ha2 : Continuous (fun z : Pt4 => z 2) := continuous_apply 2
    have ha3 : Continuous (fun z : Pt4 => z 3) := continuous_apply 3
    exact continuous_param_laplaceBox1D_var (g := fun n₃ z => varF3 r h (z 0) (z 1) (z 2) n₃) hr hH
      ha3
      (fun n₃ => cont_congr ((hcont_f₃ n₃).comp (ha0.prodMk (ha1.prodMk ha2))) (fun _ => rfl))
      (fun n₃ z => varF3_bd hr hh (z 0) (z 1) (z 2) n₃)
  have hcont_T₀ : Continuous (varT0 r h) := by
    unfold varT0
    refine continuous_tsum
      (fun b => cont_congr ((((continuous_laplaceBox1D r).comp ((cont_pt4_coord 1).sub continuous_const)).mul
        (((continuous_laplaceBox1D r).comp ((cont_pt4_coord 2).sub continuous_const)).mul
          ((continuous_laplaceBox1D r).comp ((cont_pt4_coord 3).sub continuous_const)))).mul
        ((hcont_V₀ b).comp (cont_pt4_coord 0))) (fun _ => rfl))
      hu₁_sum fun b z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (le_of_lt (laplaceBox1D_pos hr _))
      (mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (le_of_lt (laplaceBox1D_pos hr _))))]
    have hw : laplaceBox1D r (z 1 - (b.1 : ℝ)) *
        (laplaceBox1D r (z 2 - (b.2.1 : ℝ)) * laplaceBox1D r (z 3 - (b.2.2 : ℝ))) ≤ 1 :=
      mul3_le_one (le_of_lt (laplaceBox1D_pos hr _)) (le_of_lt (laplaceBox1D_pos hr _))
        (laplaceBox1D_le_one hr _) (laplaceBox1D_le_one hr _) (laplaceBox1D_le_one hr _)
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hw) (hV₀_le (z 0) b)
  have hcont_T₁ : Continuous (varT1 r h) := by
    unfold varT1
    refine continuous_tsum
      (fun c => cont_congr ((((continuous_laplaceBox1D r).comp ((cont_pt4_coord 2).sub continuous_const)).mul
        ((continuous_laplaceBox1D r).comp ((cont_pt4_coord 3).sub continuous_const))).mul
        ((hcont_V₁ c).comp ((cont_pt4_coord 0).prodMk (cont_pt4_coord 1)))) (fun _ => rfl))
      hu₂_sum fun c z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (le_of_lt (laplaceBox1D_pos hr _))
      (le_of_lt (laplaceBox1D_pos hr _)))]
    have hw : laplaceBox1D r (z 2 - (c.1 : ℝ)) * laplaceBox1D r (z 3 - (c.2 : ℝ)) ≤ 1 :=
      mul2_le_one (le_of_lt (laplaceBox1D_pos hr _))
        (laplaceBox1D_le_one hr _) (laplaceBox1D_le_one hr _)
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hw) (hV₁_le (z 0) (z 1) c)
  have hcont_T₂ : Continuous (varT2 r h) := by
    unfold varT2
    refine continuous_tsum
      (fun n₃ => cont_congr (((continuous_laplaceBox1D r).comp ((cont_pt4_coord 3).sub continuous_const)).mul
        ((hcont_V₂ n₃).comp
          ((cont_pt4_coord 0).prodMk ((cont_pt4_coord 1).prodMk (cont_pt4_coord 2))))) (fun _ => rfl))
      hu₃_sum fun n₃ z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_of_lt (laplaceBox1D_pos hr _))]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (laplaceBox1D_le_one hr _))
      (hV₂_le (z 0) (z 1) (z 2) n₃)
  exact ⟨hcont_V₀, hcont_V₁, hcont_V₂, hcont_T₀, hcont_T₁, hcont_T₂, hcont_T₃⟩

private theorem integral_laplaceBox1D_int_le_one {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (n : ℤ) :
    (0 ≤ ∫ t in (-A)..A, laplaceBox1D r (t - (n : ℝ))) ∧
    (∫ t in (-A)..A, laplaceBox1D r (t - (n : ℝ))) ≤ 1 := by
  refine ⟨integral_nonneg (by linarith) fun _ _ => le_of_lt (laplaceBox1D_pos hr _), ?_⟩
  rw [intervalIntegral.integral_comp_sub_right (laplaceBox1D r) (n : ℝ)]
  exact integral_laplaceBox1D_shifted_le_one hr (by linarith)

private theorem integral_laplaceBox1D_tsum_le {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    {g : ℤ → ℝ} (hg_nn : ∀ n, 0 ≤ g n) (hg_sum : Summable g) :
    (∫ t in (-A)..A, ∑' n : ℤ, laplaceBox1D r (t - (n : ℝ)) * g n) ≤ ∑' n : ℤ, g n := by
  have hab : -A ≤ A := by linarith
  rw [intervalIntegral_tsum (f := fun (n : ℤ) (t : ℝ) => laplaceBox1D r (t - (n : ℝ)) * g n) hab
    (fun n => ((continuous_laplaceBox1D r).comp (continuous_id.sub continuous_const)).mul continuous_const)
    hg_sum
    (fun n t => by
      rw [abs_mul, abs_of_nonneg (le_of_lt (laplaceBox1D_pos hr _)), abs_of_nonneg (hg_nn n)]
      exact mul_le_of_le_one_left (hg_nn n) (laplaceBox1D_le_one hr _))]
  refine Summable.tsum_le_tsum
    (fun n => by
      rw [intervalIntegral.integral_mul_const]
      exact mul_le_of_le_one_left (hg_nn n) (integral_laplaceBox1D_int_le_one hr hA n).2)
    (Summable.of_nonneg_of_le
      (fun n => integral_nonneg hab fun _ _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (hg_nn n))
      (fun n => by
        rw [intervalIntegral.integral_mul_const]
        exact mul_le_of_le_one_left (hg_nn n) (integral_laplaceBox1D_int_le_one hr hA n).2)
      hg_sum)
    hg_sum

private theorem integral2_laplaceBox1D_tsum_le {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    {g : ℤ → ℤ → ℝ} (hg_nn : ∀ n₁ n₀, 0 ≤ g n₁ n₀)
    (hg_n0 : ∀ n₁, Summable (fun n₀ => g n₁ n₀))
    (hg_n1 : Summable (fun n₁ => ∑' n₀, g n₁ n₀)) :
    (∫ x₀ in (-A)..A, ∫ x₁ in (-A)..A,
      ∑' n₁ : ℤ, laplaceBox1D r (x₁ - (n₁ : ℝ)) *
        ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * g n₁ n₀) ≤
    ∑' n₁ : ℤ, ∑' n₀ : ℤ, g n₁ n₀ := by
  have hab : -A ≤ A := by linarith
  have hc_inner : ∀ n₁, Continuous (fun x₀ : ℝ =>
      ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * g n₁ n₀) := fun n₁ =>
    continuous_tsum
      (fun n₀ => ((continuous_laplaceBox1D r).comp (continuous_id.sub continuous_const)).mul continuous_const)
      (hg_n0 n₁) fun n₀ x₀ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_of_lt (laplaceBox1D_pos hr _)),
            abs_of_nonneg (hg_nn n₁ n₀)]
        exact mul_le_of_le_one_left (hg_nn n₁ n₀) (laplaceBox1D_le_one hr _)
  have hbd_inner : ∀ n₁ x₀,
      (∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * g n₁ n₀) ≤ ∑' n₀ : ℤ, g n₁ n₀ := fun n₁ x₀ =>
    Summable.tsum_le_tsum
      (fun n₀ => mul_le_of_le_one_left (hg_nn n₁ n₀) (laplaceBox1D_le_one hr _))
      (Summable.of_nonneg_of_le
        (fun n₀ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (hg_nn n₁ n₀))
        (fun n₀ => mul_le_of_le_one_left (hg_nn n₁ n₀) (laplaceBox1D_le_one hr _))
        (hg_n0 n₁))
      (hg_n0 n₁)
  have hc_pair : Continuous (fun p : ℝ × ℝ =>
      ∑' n₁ : ℤ, laplaceBox1D r (p.2 - (n₁ : ℝ)) *
        ∑' n₀ : ℤ, laplaceBox1D r (p.1 - (n₀ : ℝ)) * g n₁ n₀) :=
    continuous_tsum
      (fun n₁ => ((continuous_laplaceBox1D r).comp (continuous_snd.sub continuous_const)).mul
        ((hc_inner n₁).comp continuous_fst))
      hg_n1 fun n₁ p => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_of_lt (laplaceBox1D_pos hr _)),
            abs_of_nonneg (tsum_nonneg fun n₀ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (hg_nn n₁ n₀))]
        exact le_trans (mul_le_of_le_one_left
          (tsum_nonneg fun n₀ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (hg_nn n₁ n₀))
          (laplaceBox1D_le_one hr _)) (hbd_inner n₁ p.1)
  have hc_rhs : Continuous (fun x₀ : ℝ =>
      ∑' n₁ : ℤ, ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * g n₁ n₀) :=
    continuous_tsum hc_inner hg_n1 fun n₁ x₀ => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (tsum_nonneg fun n₀ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (hg_nn n₁ n₀))]
      exact hbd_inner n₁ x₀
  refine le_trans (integral_mono_on hab
    ((continuous_int_last1 (A := A) hc_pair).intervalIntegrable (-A) A)
    (hc_rhs.intervalIntegrable (-A) A) fun x₀ _ =>
      integral_laplaceBox1D_tsum_le hr hA
        (fun n₁ => tsum_nonneg fun n₀ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (hg_nn n₁ n₀))
        (Summable.of_nonneg_of_le
          (fun n₁ => tsum_nonneg fun n₀ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (hg_nn n₁ n₀))
          (fun n₁ => hbd_inner n₁ x₀) hg_n1)) ?_
  rw [intervalIntegral_tsum hab hc_inner hg_n1 fun n₁ x₀ => by
    rw [abs_of_nonneg (tsum_nonneg fun n₀ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (hg_nn n₁ n₀))]
    exact hbd_inner n₁ x₀]
  exact Summable.tsum_le_tsum
    (fun n₁ => integral_laplaceBox1D_tsum_le hr hA (fun n₀ => hg_nn n₁ n₀) (hg_n0 n₁))
    (hasSum_intervalIntegral hab hc_inner hg_n1 fun n₁ x₀ => by
      rw [abs_of_nonneg (tsum_nonneg fun n₀ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (hg_nn n₁ n₀))]
      exact hbd_inner n₁ x₀).summable
    hg_n1

private theorem boxInt4_varT0_le {r H A : ℝ} (hr : 0 < r) (hH : 0 ≤ H) (hA : 0 ≤ A)
    {h : SiteZ4 → ℝ} (hh : ∀ x, |h x| ≤ H) (hh2 : Summable (fun x : SiteZ4 => h x ^ 2)) :
    boxInt4 A (varT0 r h) ≤
      (2 / r ^ 2 + 1 / 12) * ∑' x : SiteZ4, (h (shiftSiteZ4 x 0) - h x) ^ 2 := by
  have hab : -A ≤ A := by linarith
  let C : ℝ := 2 / r ^ 2 + 1 / 12
  obtain ⟨_, _, hu₁_sum, _, _, _, _, _, _⟩ := varU_summable_props hh2
  obtain ⟨_, _, _, hV₀_le, _, _⟩ := varF_sq_and_V_bounds hr hH hh hh2
  obtain ⟨hcont_V₀, _, _, _, _, _, _⟩ := varV_and_T_continuous hr hH hh hh2
  have hT₀_term_cont : ∀ b : ℤ × ℤ × ℤ, Continuous (fun z : Pt4 =>
      (laplaceBox1D r (z 1 - (b.1 : ℝ)) *
        (laplaceBox1D r (z 2 - (b.2.1 : ℝ)) * laplaceBox1D r (z 3 - (b.2.2 : ℝ)))) *
        varV0 r h (z 0) b) := fun b =>
    (((continuous_laplaceBox1D r).comp ((continuous_apply 1).sub continuous_const)).mul
      (((continuous_laplaceBox1D r).comp ((continuous_apply 2).sub continuous_const)).mul
        ((continuous_laplaceBox1D r).comp ((continuous_apply 3).sub continuous_const)))).mul
      ((hcont_V₀ b).comp (continuous_apply 0))
  have hT₀_term_bd : ∀ (b : ℤ × ℤ × ℤ) (z : Pt4),
      |(laplaceBox1D r (z 1 - (b.1 : ℝ)) *
        (laplaceBox1D r (z 2 - (b.2.1 : ℝ)) * laplaceBox1D r (z 3 - (b.2.2 : ℝ)))) *
        varV0 r h (z 0) b| ≤ varU1 h b := fun b z => by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (le_of_lt (laplaceBox1D_pos hr _))
      (mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (le_of_lt (laplaceBox1D_pos hr _))))]
    have hw : laplaceBox1D r (z 1 - (b.1 : ℝ)) *
        (laplaceBox1D r (z 2 - (b.2.1 : ℝ)) * laplaceBox1D r (z 3 - (b.2.2 : ℝ))) ≤ 1 :=
      mul3_le_one (le_of_lt (laplaceBox1D_pos hr _)) (le_of_lt (laplaceBox1D_pos hr _))
        (laplaceBox1D_le_one hr _) (laplaceBox1D_le_one hr _) (laplaceBox1D_le_one hr _)
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hw) (hV₀_le (z 0) b)
  have hΔ₀_eq : ∀ p : ℤ × ℤ × ℤ × ℤ,
      varΔ0 h p.1 p.2 = (h (shiftSiteZ4 (siteEquivInt4 p) 0) - h (siteEquivInt4 p)) ^ 2 := fun p => by
    rcases p with ⟨n₀, n₁, n₂, n₃⟩
    rw [(shiftSiteZ4_siteEquivInt4 n₀ n₁ n₂ n₃).1]
  have hΔ₀_sum : Summable (fun p : ℤ × ℤ × ℤ × ℤ => varΔ0 h p.1 p.2) :=
    (siteEquivInt4.summable_iff.mpr (summable_varDiff_axis hh2 0)).congr fun p => (hΔ₀_eq p).symm
  unfold varT0
  rw [boxInt4_tsum hA hT₀_term_cont hu₁_sum hT₀_term_bd]
  have hΔ₀_sw : Summable (fun y : (ℤ × ℤ × ℤ) × ℤ => varΔ0 h y.2 y.1) :=
    ((Equiv.prodComm (ℤ × ℤ × ℤ) ℤ).summable_iff.mpr hΔ₀_sum).congr fun _ => rfl
  have hΔ₀_each : ∀ b, Summable (fun n₀ => varΔ0 h n₀ b) :=
    (summable_prod_of_nonneg (f := fun y : (ℤ × ℤ × ℤ) × ℤ => varΔ0 h y.2 y.1)
      (fun _ => sq_nonneg _)).mp hΔ₀_sw |>.1
  have hΔ₀_b : Summable (fun b : ℤ × ℤ × ℤ => ∑' n₀ : ℤ, varΔ0 h n₀ b) :=
    (summable_prod_of_nonneg (f := fun y : (ℤ × ℤ × ℤ) × ℤ => varΔ0 h y.2 y.1)
      (fun _ => sq_nonneg _)).mp hΔ₀_sw |>.2
  have hb_le : ∀ b : ℤ × ℤ × ℤ,
      boxInt4 A (fun z =>
        (laplaceBox1D r (z 1 - (b.1 : ℝ)) *
          (laplaceBox1D r (z 2 - (b.2.1 : ℝ)) * laplaceBox1D r (z 3 - (b.2.2 : ℝ)))) *
          varV0 r h (z 0) b) ≤
        C * ∑' n₀ : ℤ, varΔ0 h n₀ b := fun b => by
    have hrew : (fun z : Pt4 =>
        (laplaceBox1D r (z 1 - (b.1 : ℝ)) *
          (laplaceBox1D r (z 2 - (b.2.1 : ℝ)) * laplaceBox1D r (z 3 - (b.2.2 : ℝ)))) *
          varV0 r h (z 0) b) =
        fun z : Pt4 =>
          varV0 r h (z 0) b * laplaceBox1D r (z 1 - (b.1 : ℝ)) *
            laplaceBox1D r (z 2 - (b.2.1 : ℝ)) * laplaceBox1D r (z 3 - (b.2.2 : ℝ)) := by
      funext z; ring
    rw [hrew,
        boxInt4_prod4 (f₀ := fun u₀ => varV0 r h u₀ b)
          (f₁ := fun u₁ => laplaceBox1D r (u₁ - (b.1 : ℝ)))
          (f₂ := fun u₂ => laplaceBox1D r (u₂ - (b.2.1 : ℝ)))
          (f₃ := fun u₃ => laplaceBox1D r (u₃ - (b.2.2 : ℝ)))]
    have hi0 : 0 ≤ ∫ u₀ in (-A)..A, varV0 r h u₀ b :=
      integral_nonneg hab fun u₀ _ => by
        unfold varV0; exact tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _)
    have hprod1 : (∫ u₀ in (-A)..A, varV0 r h u₀ b) *
        (∫ u₁ in (-A)..A, laplaceBox1D r (u₁ - (b.1 : ℝ))) *
        (∫ u₂ in (-A)..A, laplaceBox1D r (u₂ - (b.2.1 : ℝ))) *
        (∫ u₃ in (-A)..A, laplaceBox1D r (u₃ - (b.2.2 : ℝ))) ≤
        ∫ u₀ in (-A)..A, varV0 r h u₀ b := by
      have h1 := mul_le_of_le_one_right hi0 (integral_laplaceBox1D_int_le_one hr hA b.1).2
      have h2 := mul_le_of_le_one_right (mul_nonneg hi0 (integral_laplaceBox1D_int_le_one hr hA b.1).1)
        (integral_laplaceBox1D_int_le_one hr hA b.2.1).2
      have h3 := mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg hi0 (integral_laplaceBox1D_int_le_one hr hA b.1).1)
          (integral_laplaceBox1D_int_le_one hr hA b.2.1).1)
        (integral_laplaceBox1D_int_le_one hr hA b.2.2).2
      linarith
    refine le_trans hprod1 ?_
    unfold varV0 varF1
    exact integral_laplaceBox1D_var_le hr hab (fun n₀ => hh (siteEquivInt4 (n₀, b))) (hΔ₀_each b)
  calc (∑' b : ℤ × ℤ × ℤ, boxInt4 A (fun z =>
          (laplaceBox1D r (z 1 - (b.1 : ℝ)) *
            (laplaceBox1D r (z 2 - (b.2.1 : ℝ)) * laplaceBox1D r (z 3 - (b.2.2 : ℝ)))) *
            varV0 r h (z 0) b))
      ≤ ∑' b : ℤ × ℤ × ℤ, C * ∑' n₀ : ℤ, varΔ0 h n₀ b :=
        Summable.tsum_le_tsum hb_le
          (hasSum_boxInt4 hA hT₀_term_cont hu₁_sum hT₀_term_bd).summable
          (hΔ₀_b.mul_left C)
    _ = C * ∑' x : SiteZ4, (h (shiftSiteZ4 x 0) - h x) ^ 2 := by
        rw [tsum_mul_left]; congr 1
        rw [← hΔ₀_sw.tsum_prod' hΔ₀_each, ← (Equiv.prodComm ℤ (ℤ × ℤ × ℤ)).tsum_eq]
        dsimp only [Equiv.prodComm_apply, Prod.swap]
        rw [← siteEquivInt4.tsum_eq]
        exact tsum_congr hΔ₀_eq

private theorem boxInt4_varT1_le {r H A : ℝ} (hr : 0 < r) (hH : 0 ≤ H) (hA : 0 ≤ A)
    {h : SiteZ4 → ℝ} (hh : ∀ x, |h x| ≤ H) (hh2 : Summable (fun x : SiteZ4 => h x ^ 2)) :
    boxInt4 A (varT1 r h) ≤
      (2 / r ^ 2 + 1 / 12) * ∑' x : SiteZ4, (h (shiftSiteZ4 x 1) - h x) ^ 2 := by
  have hab : -A ≤ A := by linarith
  let C : ℝ := 2 / r ^ 2 + 1 / 12
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨_, _, _, _, _, hu₂_sum, _, _, _⟩ := varU_summable_props hh2
  obtain ⟨_, _, _, _, hV₁_le, _⟩ := varF_sq_and_V_bounds hr hH hh hh2
  obtain ⟨_, hcont_V₁, _, _, _, _, _⟩ := varV_and_T_continuous hr hH hh hh2
  have hT₁_term_cont : ∀ c : ℤ × ℤ, Continuous (fun z : Pt4 =>
      (laplaceBox1D r (z 2 - (c.1 : ℝ)) * laplaceBox1D r (z 3 - (c.2 : ℝ))) *
        varV1 r h (z 0) (z 1) c) := fun c =>
    cont_congr ((((continuous_laplaceBox1D r).comp ((cont_pt4_coord 2).sub continuous_const)).mul
      ((continuous_laplaceBox1D r).comp ((cont_pt4_coord 3).sub continuous_const))).mul
      ((hcont_V₁ c).comp ((cont_pt4_coord 0).prodMk (cont_pt4_coord 1)))) (fun _ => rfl)
  have hT₁_term_bd : ∀ (c : ℤ × ℤ) (z : Pt4),
      |(laplaceBox1D r (z 2 - (c.1 : ℝ)) * laplaceBox1D r (z 3 - (c.2 : ℝ))) *
        varV1 r h (z 0) (z 1) c| ≤ varU2 h c := fun c z => by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (le_of_lt (laplaceBox1D_pos hr _))
      (le_of_lt (laplaceBox1D_pos hr _)))]
    have hw : laplaceBox1D r (z 2 - (c.1 : ℝ)) * laplaceBox1D r (z 3 - (c.2 : ℝ)) ≤ 1 :=
      mul2_le_one (le_of_lt (laplaceBox1D_pos hr _))
        (laplaceBox1D_le_one hr _) (laplaceBox1D_le_one hr _)
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hw) (hV₁_le (z 0) (z 1) c)
  have hΔ₁_eq : ∀ p : ℤ × ℤ × ℤ × ℤ,
      varΔ1 h p.1 p.2.1 p.2.2 =
        (h (shiftSiteZ4 (siteEquivInt4 p) 1) - h (siteEquivInt4 p)) ^ 2 := fun p => by
    rcases p with ⟨n₀, n₁, n₂, n₃⟩
    rw [(shiftSiteZ4_siteEquivInt4 n₀ n₁ n₂ n₃).2.1]
  have hΔ₁_sum : Summable (fun p : ℤ × ℤ × ℤ × ℤ => varΔ1 h p.1 p.2.1 p.2.2) :=
    (siteEquivInt4.summable_iff.mpr (summable_varDiff_axis hh2 1)).congr fun p => (hΔ₁_eq p).symm
  unfold varT1
  rw [boxInt4_tsum hA hT₁_term_cont hu₂_sum hT₁_term_bd]
  have hΔ₁_sw0 : Summable (fun y : (ℤ × ℤ × ℤ) × ℤ => varΔ1 h y.2 y.1.1 y.1.2) :=
    ((Equiv.prodComm (ℤ × ℤ × ℤ) ℤ).summable_iff.mpr hΔ₁_sum).congr fun _ => rfl
  have hΔ₁_n0 : ∀ b : ℤ × ℤ × ℤ, Summable (fun n₀ : ℤ => varΔ1 h n₀ b.1 b.2) :=
    (summable_prod_of_nonneg (f := fun y : (ℤ × ℤ × ℤ) × ℤ => varΔ1 h y.2 y.1.1 y.1.2)
      (fun _ => sq_nonneg _)).mp hΔ₁_sw0 |>.1
  have hΔ₁_b : Summable (fun b : ℤ × ℤ × ℤ => ∑' n₀ : ℤ, varΔ1 h n₀ b.1 b.2) :=
    (summable_prod_of_nonneg (f := fun y : (ℤ × ℤ × ℤ) × ℤ => varΔ1 h y.2 y.1.1 y.1.2)
      (fun _ => sq_nonneg _)).mp hΔ₁_sw0 |>.2
  have hΔ₁_sw1 : Summable (fun y : (ℤ × ℤ) × ℤ => ∑' n₀ : ℤ, varΔ1 h n₀ y.2 y.1) :=
    ((Equiv.prodComm (ℤ × ℤ) ℤ).summable_iff.mpr hΔ₁_b).congr fun _ => rfl
  have hΔ₁_n1 : ∀ c : ℤ × ℤ, Summable (fun n₁ : ℤ => ∑' n₀ : ℤ, varΔ1 h n₀ n₁ c) :=
    (summable_prod_of_nonneg (f := fun y : (ℤ × ℤ) × ℤ => ∑' n₀ : ℤ, varΔ1 h n₀ y.2 y.1)
      (fun _ => tsum_nonneg fun _ => sq_nonneg _)).mp hΔ₁_sw1 |>.1
  have hΔ₁_c : Summable (fun c : ℤ × ℤ => ∑' n₁ : ℤ, ∑' n₀ : ℤ, varΔ1 h n₀ n₁ c) :=
    (summable_prod_of_nonneg (f := fun y : (ℤ × ℤ) × ℤ => ∑' n₀ : ℤ, varΔ1 h n₀ y.2 y.1)
      (fun _ => tsum_nonneg fun _ => sq_nonneg _)).mp hΔ₁_sw1 |>.2
  have hdiff_f₁ : ∀ (x₀ : ℝ) (n₁ : ℤ) (c : ℤ × ℤ),
      (varF1 r h x₀ (n₁ + 1, c) - varF1 r h x₀ (n₁, c)) ^ 2 ≤
        ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ1 h n₀ n₁ c := fun x₀ n₁ c => by
    have hsub : varF1 r h x₀ (n₁ + 1, c) - varF1 r h x₀ (n₁, c) =
        ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * (varF0 h (n₀, n₁ + 1, c) - varF0 h (n₀, n₁, c)) := by
      unfold varF1
      rw [← Summable.tsum_sub
        (summable_prob_mul_of_abs_le (fun _ => le_of_lt (laplaceBox1D_pos hr _))
          (summable_laplaceBox1D_int hr x₀) H fun n₀ => hh (siteEquivInt4 (n₀, n₁ + 1, c)))
        (summable_prob_mul_of_abs_le (fun _ => le_of_lt (laplaceBox1D_pos hr _))
          (summable_laplaceBox1D_int hr x₀) H fun n₀ => hh (siteEquivInt4 (n₀, n₁, c)))]
      exact tsum_congr fun n₀ => by ring
    rw [hsub]
    exact sq_tsum_prob_mul_le (H := 2 * H) (fun _ => le_of_lt (laplaceBox1D_pos hr _))
      (hasSum_laplaceBox1D_int hr x₀) (by linarith) fun n₀ => by
        linarith [abs_sub (varF0 h (n₀, n₁ + 1, c)) (varF0 h (n₀, n₁, c)),
          hh (siteEquivInt4 (n₀, n₁ + 1, c)), hh (siteEquivInt4 (n₀, n₁, c))]
  have hc_le : ∀ c : ℤ × ℤ,
      boxInt4 A (fun z =>
        (laplaceBox1D r (z 2 - (c.1 : ℝ)) * laplaceBox1D r (z 3 - (c.2 : ℝ))) *
          varV1 r h (z 0) (z 1) c) ≤
        C * ∑' n₁ : ℤ, ∑' n₀ : ℤ, varΔ1 h n₀ n₁ c := fun c => by
    unfold boxInt4
    simp only [vec4_0, vec4_1, vec4_2, vec4_3]
    have hfactor : ∀ x₀ x₁ : ℝ,
        (∫ x₂ in (-A)..A, ∫ x₃ in (-A)..A,
          (laplaceBox1D r (x₂ - (c.1 : ℝ)) * laplaceBox1D r (x₃ - (c.2 : ℝ))) * varV1 r h x₀ x₁ c) ≤
        varV1 r h x₀ x₁ c := fun x₀ x₁ => by
      have hrew : (fun x₂ : ℝ => ∫ x₃ in (-A)..A,
          (laplaceBox1D r (x₂ - (c.1 : ℝ)) * laplaceBox1D r (x₃ - (c.2 : ℝ))) * varV1 r h x₀ x₁ c) =
          fun x₂ : ℝ => (varV1 r h x₀ x₁ c * (∫ x₃ in (-A)..A, laplaceBox1D r (x₃ - (c.2 : ℝ)))) *
            laplaceBox1D r (x₂ - (c.1 : ℝ)) := by
        funext x₂
        have h1 : (fun x₃ : ℝ =>
            (laplaceBox1D r (x₂ - (c.1 : ℝ)) * laplaceBox1D r (x₃ - (c.2 : ℝ))) * varV1 r h x₀ x₁ c) =
            fun x₃ : ℝ => (varV1 r h x₀ x₁ c * laplaceBox1D r (x₂ - (c.1 : ℝ))) *
              laplaceBox1D r (x₃ - (c.2 : ℝ)) := by funext x₃; ring
        rw [h1, intervalIntegral.integral_const_mul]; ring
      rw [hrew, intervalIntegral.integral_const_mul]
      have hv0 : 0 ≤ varV1 r h x₀ x₁ c := by
        unfold varV1; exact tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _)
      have h1 := mul_le_of_le_one_right hv0 (integral_laplaceBox1D_int_le_one hr hA c.2).2
      have h2 := mul_le_of_le_one_right (mul_nonneg hv0 (integral_laplaceBox1D_int_le_one hr hA c.2).1)
        (integral_laplaceBox1D_int_le_one hr hA c.1).2
      linarith
    have hV₁_int : ∀ x₀ : ℝ,
        (∫ x₁ in (-A)..A, varV1 r h x₀ x₁ c) ≤
          C * ∑' n₁ : ℤ, ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ1 h n₀ n₁ c := fun x₀ => by
      have hdom : ∀ n₁ : ℤ,
          (∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ1 h n₀ n₁ c) ≤ ∑' n₀ : ℤ, varΔ1 h n₀ n₁ c :=
        fun n₁ => Summable.tsum_le_tsum
          (fun n₀ => mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _))
          (Summable.of_nonneg_of_le
            (fun n₀ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))
            (fun n₀ => mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _))
            (hΔ₁_n0 (n₁, c)))
          (hΔ₁_n0 (n₁, c))
      have hs_df₁ : Summable (fun n₁ : ℤ => (varF1 r h x₀ (n₁ + 1, c) - varF1 r h x₀ (n₁, c)) ^ 2) :=
        Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
          (fun n₁ => le_trans (hdiff_f₁ x₀ n₁ c) (hdom n₁)) (hΔ₁_n1 c)
      have hs_rhs : Summable (fun n₁ : ℤ =>
          ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ1 h n₀ n₁ c) :=
        Summable.of_nonneg_of_le
          (fun n₁ => tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))
          hdom (hΔ₁_n1 c)
      have hinter : (∫ x₁ in (-A)..A, varV1 r h x₀ x₁ c) ≤
          C * ∑' n₁ : ℤ, (varF1 r h x₀ (n₁ + 1, c) - varF1 r h x₀ (n₁, c)) ^ 2 := by
        unfold varV1 varF2
        exact integral_laplaceBox1D_var_le hr hab (fun n₁ => varF1_bd hr hh x₀ (n₁, c)) hs_df₁
      exact le_trans hinter
        (mul_le_mul_of_nonneg_left
          (Summable.tsum_le_tsum (fun n₁ => hdiff_f₁ x₀ n₁ c) hs_df₁ hs_rhs) hC_nn)
    have hstep_x₀ :
        (∫ x₀ in (-A)..A, ∫ x₁ in (-A)..A, ∫ x₂ in (-A)..A, ∫ x₃ in (-A)..A,
          (laplaceBox1D r (x₂ - (c.1 : ℝ)) * laplaceBox1D r (x₃ - (c.2 : ℝ))) * varV1 r h x₀ x₁ c) ≤
        ∫ x₀ in (-A)..A, C * ∑' n₁ : ℤ, ∑' n₀ : ℤ,
          laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ1 h n₀ n₁ c := by
      have hF4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
          (laplaceBox1D r (p.2.2.1 - (c.1 : ℝ)) * laplaceBox1D r (p.2.2.2 - (c.2 : ℝ))) *
            varV1 r h p.1 p.2.1 c) :=
        cont_congr ((((continuous_laplaceBox1D r).comp ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub continuous_const)).mul
          ((continuous_laplaceBox1D r).comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub continuous_const))).mul
          ((hcont_V₁ c).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))) (fun _ => rfl)
      have hF1 := continuous_int_last1 (A := A) (continuous_int_last2 (A := A) (continuous_int_last (A := A) hF4))
      have hG1 : Continuous (fun x₀ : ℝ =>
          C * ∑' n₁ : ℤ, ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ1 h n₀ n₁ c) :=
        continuous_const.mul (continuous_tsum
          (fun n₁ => continuous_tsum
            (fun n₀ => ((continuous_laplaceBox1D r).comp (continuous_id.sub continuous_const)).mul continuous_const)
            (hΔ₁_n0 (n₁, c))
            (fun n₀ x₀ => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_of_lt (laplaceBox1D_pos hr _)),
                  abs_of_nonneg (sq_nonneg _)]
              exact mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _)))
          (hΔ₁_n1 c)
          (fun n₁ x₀ => by
            rw [Real.norm_eq_abs, abs_of_nonneg
              (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))]
            exact Summable.tsum_le_tsum
              (fun n₀ => mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _))
              (Summable.of_nonneg_of_le
                (fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))
                (fun n₀ => mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _))
                (hΔ₁_n0 (n₁, c)))
              (hΔ₁_n0 (n₁, c))))
      refine integral_mono_on hab (hF1.intervalIntegrable (-A) A) (hG1.intervalIntegrable (-A) A)
        fun x₀ _ => le_trans ?_ (hV₁_int x₀)
      exact integral_mono_on hab
        ((cont_congr ((continuous_int_last2 (A := A) (continuous_int_last (A := A) hF4)).comp
          (continuous_const.prodMk continuous_id)) (fun _ => rfl)).intervalIntegrable (-A) A)
        ((cont_congr ((hcont_V₁ c).comp (continuous_const.prodMk continuous_id))
          (fun _ => rfl)).intervalIntegrable (-A) A)
        fun x₁ _ => hfactor x₀ x₁
    refine le_trans hstep_x₀ ?_
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hC_nn
    have hc_inner₁ : ∀ n₁ : ℤ, Continuous (fun x₀ : ℝ =>
        ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ1 h n₀ n₁ c) := fun n₁ =>
      continuous_tsum
        (fun n₀ => show Continuous (fun x₀ : ℝ => laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ1 h n₀ n₁ c) from
          cont_congr
            (((continuous_laplaceBox1D r).comp ((continuous_id : Continuous fun x : ℝ => x).sub continuous_const)).mul
              continuous_const) (fun _ => rfl))
        (hΔ₁_n0 (n₁, c))
        (fun n₀ x₀ => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_of_lt (laplaceBox1D_pos hr _)),
              abs_of_nonneg (sq_nonneg _)]
          exact mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _))
    rw [intervalIntegral_tsum hab hc_inner₁
      (hΔ₁_n1 c)
      (fun n₁ x₀ => by
        rw [abs_of_nonneg (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))]
        exact Summable.tsum_le_tsum
          (fun n₀ => mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _))
          (Summable.of_nonneg_of_le
            (fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))
            (fun n₀ => mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _))
            (hΔ₁_n0 (n₁, c)))
          (hΔ₁_n0 (n₁, c)))]
    exact Summable.tsum_le_tsum
      (fun n₁ => integral_laplaceBox1D_tsum_le hr hA (fun _ => sq_nonneg _) (hΔ₁_n0 (n₁, c)))
      (hasSum_intervalIntegral hab hc_inner₁
        (hΔ₁_n1 c)
        (fun n₁ x₀ => by
          rw [abs_of_nonneg (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))]
          exact Summable.tsum_le_tsum
            (fun n₀ => mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _))
            (Summable.of_nonneg_of_le
              (fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))
              (fun n₀ => mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _))
              (hΔ₁_n0 (n₁, c)))
            (hΔ₁_n0 (n₁, c)))).summable
      (hΔ₁_n1 c)
  calc (∑' c : ℤ × ℤ, boxInt4 A (fun z =>
          (laplaceBox1D r (z 2 - (c.1 : ℝ)) * laplaceBox1D r (z 3 - (c.2 : ℝ))) *
            varV1 r h (z 0) (z 1) c))
      ≤ ∑' c : ℤ × ℤ, C * ∑' n₁ : ℤ, ∑' n₀ : ℤ, varΔ1 h n₀ n₁ c :=
        Summable.tsum_le_tsum hc_le
          (hasSum_boxInt4 hA hT₁_term_cont hu₂_sum hT₁_term_bd).summable
          (hΔ₁_c.mul_left C)
    _ = C * ∑' x : SiteZ4, (h (shiftSiteZ4 x 1) - h x) ^ 2 := by
        rw [tsum_mul_left]; congr 1
        rw [← hΔ₁_sw1.tsum_prod' hΔ₁_n1, ← (Equiv.prodComm ℤ (ℤ × ℤ)).tsum_eq]
        dsimp only [Equiv.prodComm_apply, Prod.swap]
        rw [← hΔ₁_sw0.tsum_prod' hΔ₁_n0, ← (Equiv.prodComm ℤ (ℤ × ℤ × ℤ)).tsum_eq]
        dsimp only [Equiv.prodComm_apply, Prod.swap]
        rw [← siteEquivInt4.tsum_eq]
        exact tsum_congr hΔ₁_eq

private theorem boxInt4_varT2_le {r H A : ℝ} (hr : 0 < r) (hH : 0 ≤ H) (hA : 0 ≤ A)
    {h : SiteZ4 → ℝ} (hh : ∀ x, |h x| ≤ H) (hh2 : Summable (fun x : SiteZ4 => h x ^ 2)) :
    boxInt4 A (varT2 r h) ≤
      (2 / r ^ 2 + 1 / 12) * ∑' x : SiteZ4, (h (shiftSiteZ4 x 2) - h x) ^ 2 := by
  have hab : -A ≤ A := by linarith
  let C : ℝ := 2 / r ^ 2 + 1 / 12
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨_, _, _, _, _, _, _, _, hu₃_sum⟩ := varU_summable_props hh2
  obtain ⟨_, _, _, _, _, hV₂_le⟩ := varF_sq_and_V_bounds hr hH hh hh2
  obtain ⟨_, _, hcont_V₂, _, _, _, _⟩ := varV_and_T_continuous hr hH hh hh2
  have hT₂_term_cont : ∀ n₃ : ℤ, Continuous (fun z : Pt4 =>
      laplaceBox1D r (z 3 - (n₃ : ℝ)) * varV2 r h (z 0) (z 1) (z 2) n₃) := fun n₃ =>
    cont_congr (((continuous_laplaceBox1D r).comp ((cont_pt4_coord 3).sub continuous_const)).mul
      ((hcont_V₂ n₃).comp
        ((cont_pt4_coord 0).prodMk ((cont_pt4_coord 1).prodMk (cont_pt4_coord 2))))) (fun _ => rfl)
  have hT₂_term_bd : ∀ (n₃ : ℤ) (z : Pt4),
      |laplaceBox1D r (z 3 - (n₃ : ℝ)) * varV2 r h (z 0) (z 1) (z 2) n₃| ≤ varU3 h n₃ := fun n₃ z => by
    rw [abs_mul, abs_of_nonneg (le_of_lt (laplaceBox1D_pos hr _))]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (laplaceBox1D_le_one hr _))
      (hV₂_le (z 0) (z 1) (z 2) n₃)
  have hΔ₂_eq : ∀ p : ℤ × ℤ × ℤ × ℤ,
      varΔ2 h p.1 p.2.1 p.2.2.1 p.2.2.2 =
        (h (shiftSiteZ4 (siteEquivInt4 p) 2) - h (siteEquivInt4 p)) ^ 2 := fun p => by
    rcases p with ⟨n₀, n₁, n₂, n₃⟩
    rw [(shiftSiteZ4_siteEquivInt4 n₀ n₁ n₂ n₃).2.2.1]
  have hΔ₂_sum : Summable (fun p : ℤ × ℤ × ℤ × ℤ => varΔ2 h p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    (siteEquivInt4.summable_iff.mpr (summable_varDiff_axis hh2 2)).congr fun p => (hΔ₂_eq p).symm
  unfold varT2
  rw [boxInt4_tsum hA hT₂_term_cont hu₃_sum hT₂_term_bd]
  have hΔ₂_sw0 : Summable (fun y : (ℤ × ℤ × ℤ) × ℤ => varΔ2 h y.2 y.1.1 y.1.2.1 y.1.2.2) :=
    ((Equiv.prodComm (ℤ × ℤ × ℤ) ℤ).summable_iff.mpr hΔ₂_sum).congr fun _ => rfl
  have hΔ₂_n0 : ∀ b : ℤ × ℤ × ℤ, Summable (fun n₀ : ℤ => varΔ2 h n₀ b.1 b.2.1 b.2.2) :=
    (summable_prod_of_nonneg (f := fun y : (ℤ × ℤ × ℤ) × ℤ => varΔ2 h y.2 y.1.1 y.1.2.1 y.1.2.2)
      (fun _ => sq_nonneg _)).mp hΔ₂_sw0 |>.1
  have hΔ₂_b : Summable (fun b : ℤ × ℤ × ℤ => ∑' n₀ : ℤ, varΔ2 h n₀ b.1 b.2.1 b.2.2) :=
    (summable_prod_of_nonneg (f := fun y : (ℤ × ℤ × ℤ) × ℤ => varΔ2 h y.2 y.1.1 y.1.2.1 y.1.2.2)
      (fun _ => sq_nonneg _)).mp hΔ₂_sw0 |>.2
  have hΔ₂_sw1 : Summable (fun y : (ℤ × ℤ) × ℤ => ∑' n₀ : ℤ, varΔ2 h n₀ y.2 y.1.1 y.1.2) :=
    ((Equiv.prodComm (ℤ × ℤ) ℤ).summable_iff.mpr hΔ₂_b).congr fun _ => rfl
  have hΔ₂_n1 : ∀ c : ℤ × ℤ, Summable (fun n₁ : ℤ => ∑' n₀ : ℤ, varΔ2 h n₀ n₁ c.1 c.2) :=
    (summable_prod_of_nonneg (f := fun y : (ℤ × ℤ) × ℤ => ∑' n₀ : ℤ, varΔ2 h n₀ y.2 y.1.1 y.1.2)
      (fun _ => tsum_nonneg fun _ => sq_nonneg _)).mp hΔ₂_sw1 |>.1
  have hΔ₂_c : Summable (fun c : ℤ × ℤ => ∑' n₁ : ℤ, ∑' n₀ : ℤ, varΔ2 h n₀ n₁ c.1 c.2) :=
    (summable_prod_of_nonneg (f := fun y : (ℤ × ℤ) × ℤ => ∑' n₀ : ℤ, varΔ2 h n₀ y.2 y.1.1 y.1.2)
      (fun _ => tsum_nonneg fun _ => sq_nonneg _)).mp hΔ₂_sw1 |>.2
  have hΔ₂_sw2 : Summable (fun y : ℤ × ℤ => ∑' n₁ : ℤ, ∑' n₀ : ℤ, varΔ2 h n₀ n₁ y.2 y.1) :=
    ((Equiv.prodComm ℤ ℤ).summable_iff.mpr hΔ₂_c).congr fun _ => rfl
  have hΔ₂_n2 : ∀ n₃ : ℤ, Summable (fun n₂ : ℤ => ∑' n₁ : ℤ, ∑' n₀ : ℤ, varΔ2 h n₀ n₁ n₂ n₃) :=
    (summable_prod_of_nonneg (f := fun y : ℤ × ℤ => ∑' n₁ : ℤ, ∑' n₀ : ℤ, varΔ2 h n₀ n₁ y.2 y.1)
      (fun _ => tsum_nonneg fun _ => tsum_nonneg fun _ => sq_nonneg _)).mp hΔ₂_sw2 |>.1
  have hΔ₂_n3 : Summable (fun n₃ : ℤ => ∑' n₂ : ℤ, ∑' n₁ : ℤ, ∑' n₀ : ℤ, varΔ2 h n₀ n₁ n₂ n₃) :=
    (summable_prod_of_nonneg (f := fun y : ℤ × ℤ => ∑' n₁ : ℤ, ∑' n₀ : ℤ, varΔ2 h n₀ n₁ y.2 y.1)
      (fun _ => tsum_nonneg fun _ => tsum_nonneg fun _ => sq_nonneg _)).mp hΔ₂_sw2 |>.2
  have hdiff_f₂ : ∀ (x₀ x₁ : ℝ) (n₂ n₃ : ℤ),
      (varF2 r h x₀ x₁ (n₂ + 1, n₃) - varF2 r h x₀ x₁ (n₂, n₃)) ^ 2 ≤
        ∑' n₁ : ℤ, laplaceBox1D r (x₁ - (n₁ : ℝ)) *
          ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ2 h n₀ n₁ n₂ n₃ := fun x₀ x₁ n₂ n₃ => by
    have hsub2 : varF2 r h x₀ x₁ (n₂ + 1, n₃) - varF2 r h x₀ x₁ (n₂, n₃) =
        ∑' n₁ : ℤ, laplaceBox1D r (x₁ - (n₁ : ℝ)) *
          (varF1 r h x₀ (n₁, n₂ + 1, n₃) - varF1 r h x₀ (n₁, n₂, n₃)) := by
      unfold varF2
      rw [← Summable.tsum_sub
        (summable_prob_mul_of_abs_le (fun _ => le_of_lt (laplaceBox1D_pos hr _))
          (summable_laplaceBox1D_int hr x₁) H fun n₁ => varF1_bd hr hh x₀ (n₁, n₂ + 1, n₃))
        (summable_prob_mul_of_abs_le (fun _ => le_of_lt (laplaceBox1D_pos hr _))
          (summable_laplaceBox1D_int hr x₁) H fun n₁ => varF1_bd hr hh x₀ (n₁, n₂, n₃))]
      exact tsum_congr fun _ => by ring
    rw [hsub2]
    refine le_trans (sq_tsum_prob_mul_le (H := 2 * H) (fun _ => le_of_lt (laplaceBox1D_pos hr _))
      (hasSum_laplaceBox1D_int hr x₁) (by linarith) fun n₁ => by
        linarith [abs_sub (varF1 r h x₀ (n₁, n₂ + 1, n₃)) (varF1 r h x₀ (n₁, n₂, n₃)),
          varF1_bd hr hh x₀ (n₁, n₂ + 1, n₃), varF1_bd hr hh x₀ (n₁, n₂, n₃)]) ?_
    refine Summable.tsum_le_tsum
      (fun n₁ => mul_le_mul_of_nonneg_left (by
        have hsub1 : varF1 r h x₀ (n₁, n₂ + 1, n₃) - varF1 r h x₀ (n₁, n₂, n₃) =
            ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) *
              (varF0 h (n₀, n₁, n₂ + 1, n₃) - varF0 h (n₀, n₁, n₂, n₃)) := by
          unfold varF1
          rw [← Summable.tsum_sub
            (summable_prob_mul_of_abs_le (fun _ => le_of_lt (laplaceBox1D_pos hr _))
              (summable_laplaceBox1D_int hr x₀) H fun n₀ => hh (siteEquivInt4 (n₀, n₁, n₂ + 1, n₃)))
            (summable_prob_mul_of_abs_le (fun _ => le_of_lt (laplaceBox1D_pos hr _))
              (summable_laplaceBox1D_int hr x₀) H fun n₀ => hh (siteEquivInt4 (n₀, n₁, n₂, n₃)))]
          exact tsum_congr fun _ => by ring
        rw [hsub1]
        exact sq_tsum_prob_mul_le (H := 2 * H) (fun _ => le_of_lt (laplaceBox1D_pos hr _))
          (hasSum_laplaceBox1D_int hr x₀) (by linarith) fun n₀ => by
            linarith [abs_sub (varF0 h (n₀, n₁, n₂ + 1, n₃)) (varF0 h (n₀, n₁, n₂, n₃)),
              hh (siteEquivInt4 (n₀, n₁, n₂ + 1, n₃)), hh (siteEquivInt4 (n₀, n₁, n₂, n₃))])
        (le_of_lt (laplaceBox1D_pos hr _)))
      (summable_prob_mul_sq_sub (fun _ => le_of_lt (laplaceBox1D_pos hr _))
        (summable_laplaceBox1D_int hr x₁)
        (fun n₁ => varF1_bd hr hh x₀ (n₁, n₂ + 1, n₃)) (fun n₁ => varF1_bd hr hh x₀ (n₁, n₂, n₃)))
      (Summable.of_nonneg_of_le
        (fun n₁ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _))
          (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _)))
        (fun n₁ => le_trans (mul_le_of_le_one_left
          (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))
          (laplaceBox1D_le_one hr _))
          (Summable.tsum_le_tsum
            (fun n₀ => mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _))
            (Summable.of_nonneg_of_le
              (fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))
              (fun _ => mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _))
              (hΔ₂_n0 (n₁, n₂, n₃)))
            (hΔ₂_n0 (n₁, n₂, n₃))))
        (hΔ₂_n1 (n₂, n₃)))
  have hn3_le : ∀ n₃ : ℤ,
      boxInt4 A (fun z => laplaceBox1D r (z 3 - (n₃ : ℝ)) * varV2 r h (z 0) (z 1) (z 2) n₃) ≤
        C * ∑' n₂ : ℤ, ∑' n₁ : ℤ, ∑' n₀ : ℤ, varΔ2 h n₀ n₁ n₂ n₃ := fun n₃ => by
    unfold boxInt4
    simp only [vec4_0, vec4_1, vec4_2, vec4_3]
    have hdom2 : ∀ x₀ x₁ n₂,
        (∑' n₁ : ℤ, laplaceBox1D r (x₁ - (n₁ : ℝ)) *
          ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ2 h n₀ n₁ n₂ n₃) ≤
        ∑' n₁ : ℤ, ∑' n₀ : ℤ, varΔ2 h n₀ n₁ n₂ n₃ := fun x₀ x₁ n₂ =>
      Summable.tsum_le_tsum
        (fun n₁ => le_trans (mul_le_of_le_one_left
          (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))
          (laplaceBox1D_le_one hr _))
          (Summable.tsum_le_tsum
            (fun n₀ => mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _))
            (Summable.of_nonneg_of_le
              (fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))
              (fun _ => mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _))
              (hΔ₂_n0 (n₁, n₂, n₃)))
            (hΔ₂_n0 (n₁, n₂, n₃))))
        (Summable.of_nonneg_of_le
          (fun n₁ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _))
            (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _)))
          (fun n₁ => le_trans (mul_le_of_le_one_left
            (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))
            (laplaceBox1D_le_one hr _))
            (Summable.tsum_le_tsum
              (fun n₀ => mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _))
              (Summable.of_nonneg_of_le
                (fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))
                (fun _ => mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _))
                (hΔ₂_n0 (n₁, n₂, n₃)))
              (hΔ₂_n0 (n₁, n₂, n₃))))
          (hΔ₂_n1 (n₂, n₃)))
        (hΔ₂_n1 (n₂, n₃))
    have hV₂_int : ∀ x₀ x₁ : ℝ,
        (∫ x₂ in (-A)..A, varV2 r h x₀ x₁ x₂ n₃) ≤
          C * ∑' n₂ : ℤ, ∑' n₁ : ℤ, laplaceBox1D r (x₁ - (n₁ : ℝ)) *
            ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ2 h n₀ n₁ n₂ n₃ := fun x₀ x₁ => by
      have hs_df₂ : Summable (fun n₂ : ℤ => (varF2 r h x₀ x₁ (n₂ + 1, n₃) - varF2 r h x₀ x₁ (n₂, n₃)) ^ 2) :=
        Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
          (fun n₂ => le_trans (hdiff_f₂ x₀ x₁ n₂ n₃) (hdom2 x₀ x₁ n₂)) (hΔ₂_n2 n₃)
      have hs_rhs : Summable (fun n₂ : ℤ =>
          ∑' n₁ : ℤ, laplaceBox1D r (x₁ - (n₁ : ℝ)) *
            ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ2 h n₀ n₁ n₂ n₃) :=
        Summable.of_nonneg_of_le
          (fun n₂ => tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _))
            (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _)))
          (fun n₂ => hdom2 x₀ x₁ n₂) (hΔ₂_n2 n₃)
      have hinter : (∫ x₂ in (-A)..A, varV2 r h x₀ x₁ x₂ n₃) ≤
          C * ∑' n₂ : ℤ, (varF2 r h x₀ x₁ (n₂ + 1, n₃) - varF2 r h x₀ x₁ (n₂, n₃)) ^ 2 := by
        unfold varV2 varF3
        exact integral_laplaceBox1D_var_le hr hab (fun n₂ => varF2_bd hr hh x₀ x₁ (n₂, n₃)) hs_df₂
      exact le_trans hinter
        (mul_le_mul_of_nonneg_left
          (Summable.tsum_le_tsum (fun n₂ => hdiff_f₂ x₀ x₁ n₂ n₃) hs_df₂ hs_rhs) hC_nn)
    have hc_n2 : ∀ n₂ : ℤ, Continuous (fun p : ℝ × ℝ =>
        ∑' n₁ : ℤ, laplaceBox1D r (p.2 - (n₁ : ℝ)) *
          ∑' n₀ : ℤ, laplaceBox1D r (p.1 - (n₀ : ℝ)) * varΔ2 h n₀ n₁ n₂ n₃) := fun n₂ => by
      have hc_inner₂ : ∀ n₁ : ℤ, Continuous (fun x₀ : ℝ =>
          ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ2 h n₀ n₁ n₂ n₃) := fun n₁ =>
        continuous_tsum
          (fun n₀ => show Continuous (fun x₀ : ℝ => laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ2 h n₀ n₁ n₂ n₃) from
            cont_congr
              (((continuous_laplaceBox1D r).comp ((continuous_id : Continuous fun x : ℝ => x).sub continuous_const)).mul
                continuous_const) (fun _ => rfl))
          (hΔ₂_n0 (n₁, n₂, n₃))
          (fun n₀ x₀ => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_of_lt (laplaceBox1D_pos hr _)),
                abs_of_nonneg (sq_nonneg _)]
            exact mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _))
      exact continuous_tsum
        (fun n₁ => show Continuous (fun p : ℝ × ℝ =>
            laplaceBox1D r (p.2 - (n₁ : ℝ)) *
              ∑' n₀ : ℤ, laplaceBox1D r (p.1 - (n₀ : ℝ)) * varΔ2 h n₀ n₁ n₂ n₃) from
          cont_congr
            (((continuous_laplaceBox1D r).comp ((continuous_snd : Continuous fun p : ℝ × ℝ => p.2).sub continuous_const)).mul
              ((hc_inner₂ n₁).comp continuous_fst)) (fun _ => rfl))
        (hΔ₂_n1 (n₂, n₃))
        (fun n₁ p => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_of_lt (laplaceBox1D_pos hr _)),
              abs_of_nonneg (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))]
          exact le_trans (mul_le_of_le_one_left
            (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))
            (laplaceBox1D_le_one hr _))
            (Summable.tsum_le_tsum
              (fun n₀ => mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _))
              (Summable.of_nonneg_of_le
                (fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))
                (fun _ => mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _))
                (hΔ₂_n0 (n₁, n₂, n₃)))
              (hΔ₂_n0 (n₁, n₂, n₃))))
    have hc_G2 : Continuous (fun p : ℝ × ℝ =>
        C * ∑' n₂ : ℤ, ∑' n₁ : ℤ, laplaceBox1D r (p.2 - (n₁ : ℝ)) *
          ∑' n₀ : ℤ, laplaceBox1D r (p.1 - (n₀ : ℝ)) * varΔ2 h n₀ n₁ n₂ n₃) :=
      continuous_const.mul (continuous_tsum hc_n2 (hΔ₂_n2 n₃) fun n₂ p => by
        rw [Real.norm_eq_abs, abs_of_nonneg
          (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _))
            (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _)))]
        exact hdom2 p.1 p.2 n₂)
    have hF4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
        laplaceBox1D r (p.2.2.2 - (n₃ : ℝ)) * varV2 r h p.1 p.2.1 p.2.2.1 n₃) :=
      cont_congr (((continuous_laplaceBox1D r).comp
        ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub continuous_const)).mul
        ((hcont_V₂ n₃).comp
          (continuous_fst.prodMk
            ((continuous_fst.comp continuous_snd).prodMk
              (continuous_fst.comp (continuous_snd.comp continuous_snd)))))) (fun _ => rfl)
    have hstep01 :
        (∫ x₀ in (-A)..A, ∫ x₁ in (-A)..A, ∫ x₂ in (-A)..A, ∫ x₃ in (-A)..A,
          laplaceBox1D r (x₃ - (n₃ : ℝ)) * varV2 r h x₀ x₁ x₂ n₃) ≤
        ∫ x₀ in (-A)..A, ∫ x₁ in (-A)..A,
          C * ∑' n₂ : ℤ, ∑' n₁ : ℤ, laplaceBox1D r (x₁ - (n₁ : ℝ)) *
            ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ2 h n₀ n₁ n₂ n₃ := by
      refine integral_mono_on hab
        ((continuous_int_last1 (A := A) (continuous_int_last2 (A := A) (continuous_int_last (A := A) hF4))).intervalIntegrable (-A) A)
        ((continuous_int_last1 (A := A) hc_G2).intervalIntegrable (-A) A) fun x₀ _ =>
        integral_mono_on hab
          ((cont_congr ((continuous_int_last2 (A := A) (continuous_int_last (A := A) hF4)).comp
            (continuous_const.prodMk continuous_id)) (fun _ => rfl)).intervalIntegrable (-A) A)
          ((cont_congr (hc_G2.comp (continuous_const.prodMk continuous_id)) (fun _ => rfl)).intervalIntegrable (-A) A)
          fun x₁ _ => le_trans ?_ (hV₂_int x₀ x₁)
      refine integral_mono_on hab
        ((cont_congr ((continuous_int_last (A := A) hF4).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))) (fun _ => rfl)).intervalIntegrable (-A) A)
        ((cont_congr ((hcont_V₂ n₃).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))) (fun _ => rfl)).intervalIntegrable (-A) A)
        fun x₂ _ => ?_
      rw [intervalIntegral.integral_mul_const]
      refine mul_le_of_le_one_left ?_ (integral_laplaceBox1D_int_le_one hr hA n₃).2
      unfold varV2
      exact tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _)
    refine le_trans hstep01 ?_
    simp_rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hC_nn
    have hswap_n2 : ∀ x₀ : ℝ,
        (∫ x₁ in (-A)..A, ∑' n₂ : ℤ, ∑' n₁ : ℤ, laplaceBox1D r (x₁ - (n₁ : ℝ)) *
          ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ2 h n₀ n₁ n₂ n₃) =
        ∑' n₂ : ℤ, ∫ x₁ in (-A)..A, ∑' n₁ : ℤ, laplaceBox1D r (x₁ - (n₁ : ℝ)) *
          ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ2 h n₀ n₁ n₂ n₃ := fun x₀ =>
      intervalIntegral_tsum hab
        (fun n₂ => cont_congr ((hc_n2 n₂).comp (continuous_const.prodMk continuous_id)) (fun _ => rfl))
        (hΔ₂_n2 n₃) fun n₂ x₁ => by
          rw [abs_of_nonneg (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _))
            (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _)))]
          exact hdom2 x₀ x₁ n₂
    simp_rw [hswap_n2]
    rw [intervalIntegral_tsum hab
      (fun n₂ => continuous_int_last1 (A := A) (hc_n2 n₂))
      ((hΔ₂_n2 n₃).mul_left (2 * A))
      (fun n₂ x₀ => by
        have hnn_int : 0 ≤ ∫ x₁ in (-A)..A, ∑' n₁ : ℤ, laplaceBox1D r (x₁ - (n₁ : ℝ)) *
            ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ2 h n₀ n₁ n₂ n₃ :=
          integral_nonneg hab fun _ _ =>
            tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _))
              (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))
        rw [abs_of_nonneg hnn_int]
        calc (∫ x₁ in (-A)..A, ∑' n₁ : ℤ, laplaceBox1D r (x₁ - (n₁ : ℝ)) *
                ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ2 h n₀ n₁ n₂ n₃)
            ≤ ∫ _x₁ in (-A)..A, (∑' n₁ : ℤ, ∑' n₀ : ℤ, varΔ2 h n₀ n₁ n₂ n₃) :=
              integral_mono_on hab
                ((cont_congr ((hc_n2 n₂).comp (continuous_const.prodMk continuous_id)) (fun _ => rfl)).intervalIntegrable (-A) A)
                (continuous_const.intervalIntegrable (-A) A) fun x₁ _ => hdom2 x₀ x₁ n₂
          _ = (2 * A) * (∑' n₁ : ℤ, ∑' n₀ : ℤ, varΔ2 h n₀ n₁ n₂ n₃) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring)]
    exact Summable.tsum_le_tsum
      (fun n₂ => integral2_laplaceBox1D_tsum_le hr hA (fun _ _ => sq_nonneg _)
        (fun n₁ => hΔ₂_n0 (n₁, n₂, n₃)) (hΔ₂_n1 (n₂, n₃)))
      (Summable.of_nonneg_of_le
        (fun n₂ => integral_nonneg hab fun _ _ => integral_nonneg hab fun _ _ =>
          tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _))
            (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _)))
        (fun n₂ => integral2_laplaceBox1D_tsum_le hr hA (fun _ _ => sq_nonneg _)
          (fun n₁ => hΔ₂_n0 (n₁, n₂, n₃)) (hΔ₂_n1 (n₂, n₃)))
        (hΔ₂_n2 n₃))
      (hΔ₂_n2 n₃)
  calc (∑' n₃ : ℤ, boxInt4 A (fun z => laplaceBox1D r (z 3 - (n₃ : ℝ)) * varV2 r h (z 0) (z 1) (z 2) n₃))
      ≤ ∑' n₃ : ℤ, C * ∑' n₂ : ℤ, ∑' n₁ : ℤ, ∑' n₀ : ℤ, varΔ2 h n₀ n₁ n₂ n₃ :=
        Summable.tsum_le_tsum hn3_le
          (hasSum_boxInt4 hA hT₂_term_cont hu₃_sum hT₂_term_bd).summable
          (hΔ₂_n3.mul_left C)
    _ = C * ∑' x : SiteZ4, (h (shiftSiteZ4 x 2) - h x) ^ 2 := by
        rw [tsum_mul_left]; congr 1
        rw [← hΔ₂_sw2.tsum_prod' hΔ₂_n2, ← (Equiv.prodComm ℤ ℤ).tsum_eq]
        dsimp only [Equiv.prodComm_apply, Prod.swap]
        rw [← hΔ₂_sw1.tsum_prod' hΔ₂_n1, ← (Equiv.prodComm ℤ (ℤ × ℤ)).tsum_eq]
        dsimp only [Equiv.prodComm_apply, Prod.swap]
        rw [← hΔ₂_sw0.tsum_prod' hΔ₂_n0, ← (Equiv.prodComm ℤ (ℤ × ℤ × ℤ)).tsum_eq]
        dsimp only [Equiv.prodComm_apply, Prod.swap]
        rw [← siteEquivInt4.tsum_eq]
        exact tsum_congr hΔ₂_eq

private theorem boxInt4_varT3_le {r H A : ℝ} (hr : 0 < r) (hH : 0 ≤ H) (hA : 0 ≤ A)
    {h : SiteZ4 → ℝ} (hh : ∀ x, |h x| ≤ H) (hh2 : Summable (fun x : SiteZ4 => h x ^ 2)) :
    boxInt4 A (varT3 r h) ≤
      (2 / r ^ 2 + 1 / 12) * ∑' x : SiteZ4, (h (shiftSiteZ4 x 3) - h x) ^ 2 := by
  have hab : -A ≤ A := by linarith
  let C : ℝ := 2 / r ^ 2 + 1 / 12
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨_, _, _, _, _, _, hcont_T₃⟩ := varV_and_T_continuous hr hH hh hh2
  have hΔ₃_eq : ∀ p : ℤ × ℤ × ℤ × ℤ,
      varΔ3 h p.1 p.2.1 p.2.2.1 p.2.2.2 =
        (h (shiftSiteZ4 (siteEquivInt4 p) 3) - h (siteEquivInt4 p)) ^ 2 := fun p => by
    rcases p with ⟨n₀, n₁, n₂, n₃⟩
    rw [(shiftSiteZ4_siteEquivInt4 n₀ n₁ n₂ n₃).2.2.2]
  have hΔ₃_sum : Summable (fun p : ℤ × ℤ × ℤ × ℤ => varΔ3 h p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    (siteEquivInt4.summable_iff.mpr (summable_varDiff_axis hh2 3)).congr fun p => (hΔ₃_eq p).symm
  have hΔ₃_sw0 : Summable (fun y : (ℤ × ℤ × ℤ) × ℤ => varΔ3 h y.2 y.1.1 y.1.2.1 y.1.2.2) :=
    ((Equiv.prodComm (ℤ × ℤ × ℤ) ℤ).summable_iff.mpr hΔ₃_sum).congr fun _ => rfl
  have hΔ₃_n0 : ∀ b : ℤ × ℤ × ℤ, Summable (fun n₀ : ℤ => varΔ3 h n₀ b.1 b.2.1 b.2.2) :=
    (summable_prod_of_nonneg (f := fun y : (ℤ × ℤ × ℤ) × ℤ => varΔ3 h y.2 y.1.1 y.1.2.1 y.1.2.2)
      (fun _ => sq_nonneg _)).mp hΔ₃_sw0 |>.1
  have hΔ₃_b : Summable (fun b : ℤ × ℤ × ℤ => ∑' n₀ : ℤ, varΔ3 h n₀ b.1 b.2.1 b.2.2) :=
    (summable_prod_of_nonneg (f := fun y : (ℤ × ℤ × ℤ) × ℤ => varΔ3 h y.2 y.1.1 y.1.2.1 y.1.2.2)
      (fun _ => sq_nonneg _)).mp hΔ₃_sw0 |>.2
  have hΔ₃_sw1 : Summable (fun y : (ℤ × ℤ) × ℤ => ∑' n₀ : ℤ, varΔ3 h n₀ y.2 y.1.1 y.1.2) :=
    ((Equiv.prodComm (ℤ × ℤ) ℤ).summable_iff.mpr hΔ₃_b).congr fun _ => rfl
  have hΔ₃_n1 : ∀ c : ℤ × ℤ, Summable (fun n₁ : ℤ => ∑' n₀ : ℤ, varΔ3 h n₀ n₁ c.1 c.2) :=
    (summable_prod_of_nonneg (f := fun y : (ℤ × ℤ) × ℤ => ∑' n₀ : ℤ, varΔ3 h n₀ y.2 y.1.1 y.1.2)
      (fun _ => tsum_nonneg fun _ => sq_nonneg _)).mp hΔ₃_sw1 |>.1
  have hΔ₃_c : Summable (fun c : ℤ × ℤ => ∑' n₁ : ℤ, ∑' n₀ : ℤ, varΔ3 h n₀ n₁ c.1 c.2) :=
    (summable_prod_of_nonneg (f := fun y : (ℤ × ℤ) × ℤ => ∑' n₀ : ℤ, varΔ3 h n₀ y.2 y.1.1 y.1.2)
      (fun _ => tsum_nonneg fun _ => sq_nonneg _)).mp hΔ₃_sw1 |>.2
  have hΔ₃_sw2 : Summable (fun y : ℤ × ℤ => ∑' n₁ : ℤ, ∑' n₀ : ℤ, varΔ3 h n₀ n₁ y.2 y.1) :=
    ((Equiv.prodComm ℤ ℤ).summable_iff.mpr hΔ₃_c).congr fun _ => rfl
  have hΔ₃_n2 : ∀ n₃ : ℤ, Summable (fun n₂ : ℤ => ∑' n₁ : ℤ, ∑' n₀ : ℤ, varΔ3 h n₀ n₁ n₂ n₃) :=
    (summable_prod_of_nonneg (f := fun y : ℤ × ℤ => ∑' n₁ : ℤ, ∑' n₀ : ℤ, varΔ3 h n₀ n₁ y.2 y.1)
      (fun _ => tsum_nonneg fun _ => tsum_nonneg fun _ => sq_nonneg _)).mp hΔ₃_sw2 |>.1
  have hΔ₃_n3 : Summable (fun n₃ : ℤ => ∑' n₂ : ℤ, ∑' n₁ : ℤ, ∑' n₀ : ℤ, varΔ3 h n₀ n₁ n₂ n₃) :=
    (summable_prod_of_nonneg (f := fun y : ℤ × ℤ => ∑' n₁ : ℤ, ∑' n₀ : ℤ, varΔ3 h n₀ n₁ y.2 y.1)
      (fun _ => tsum_nonneg fun _ => tsum_nonneg fun _ => sq_nonneg _)).mp hΔ₃_sw2 |>.2
  have hdom3_0 : ∀ x₀ n₁ n₂ n₃,
      (∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ3 h n₀ n₁ n₂ n₃) ≤ ∑' n₀ : ℤ, varΔ3 h n₀ n₁ n₂ n₃ :=
    fun x₀ n₁ n₂ n₃ => Summable.tsum_le_tsum
      (fun _ => mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _))
      (Summable.of_nonneg_of_le
        (fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))
        (fun _ => mul_le_of_le_one_left (sq_nonneg _) (laplaceBox1D_le_one hr _))
        (hΔ₃_n0 (n₁, n₂, n₃)))
      (hΔ₃_n0 (n₁, n₂, n₃))
  have hs3_1 : ∀ x₀ x₁ n₂ n₃,
      Summable (fun n₁ : ℤ => laplaceBox1D r (x₁ - (n₁ : ℝ)) *
        ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ3 h n₀ n₁ n₂ n₃) :=
    fun x₀ x₁ n₂ n₃ => Summable.of_nonneg_of_le
      (fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _))
        (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _)))
      (fun n₁ => le_trans (mul_le_of_le_one_left
        (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))
        (laplaceBox1D_le_one hr _)) (hdom3_0 x₀ n₁ n₂ n₃))
      (hΔ₃_n1 (n₂, n₃))
  have hdom3_1 : ∀ x₀ x₁ n₂ n₃,
      (∑' n₁ : ℤ, laplaceBox1D r (x₁ - (n₁ : ℝ)) *
        ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ3 h n₀ n₁ n₂ n₃) ≤
      ∑' n₁ : ℤ, ∑' n₀ : ℤ, varΔ3 h n₀ n₁ n₂ n₃ :=
    fun x₀ x₁ n₂ n₃ => Summable.tsum_le_tsum
      (fun n₁ => le_trans (mul_le_of_le_one_left
        (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))
        (laplaceBox1D_le_one hr _)) (hdom3_0 x₀ n₁ n₂ n₃))
      (hs3_1 x₀ x₁ n₂ n₃) (hΔ₃_n1 (n₂, n₃))
  have hs3_2 : ∀ x₀ x₁ x₂ n₃,
      Summable (fun n₂ : ℤ => laplaceBox1D r (x₂ - (n₂ : ℝ)) *
        ∑' n₁ : ℤ, laplaceBox1D r (x₁ - (n₁ : ℝ)) *
          ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ3 h n₀ n₁ n₂ n₃) :=
    fun x₀ x₁ x₂ n₃ => Summable.of_nonneg_of_le
      (fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _))
        (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _))
          (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))))
      (fun n₂ => le_trans (mul_le_of_le_one_left
        (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _))
          (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _)))
        (laplaceBox1D_le_one hr _)) (hdom3_1 x₀ x₁ n₂ n₃))
      (hΔ₃_n2 n₃)
  have hdom3 : ∀ x₀ x₁ x₂ n₃,
      (∑' n₂ : ℤ, laplaceBox1D r (x₂ - (n₂ : ℝ)) *
        ∑' n₁ : ℤ, laplaceBox1D r (x₁ - (n₁ : ℝ)) *
          ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ3 h n₀ n₁ n₂ n₃) ≤
      ∑' n₂ : ℤ, ∑' n₁ : ℤ, ∑' n₀ : ℤ, varΔ3 h n₀ n₁ n₂ n₃ :=
    fun x₀ x₁ x₂ n₃ => Summable.tsum_le_tsum
      (fun n₂ => le_trans (mul_le_of_le_one_left
        (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _))
          (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _)))
        (laplaceBox1D_le_one hr _)) (hdom3_1 x₀ x₁ n₂ n₃))
      (hs3_2 x₀ x₁ x₂ n₃) (hΔ₃_n2 n₃)
  have hdiff_f₃ : ∀ (x₀ x₁ x₂ : ℝ) (n₃ : ℤ),
      (varF3 r h x₀ x₁ x₂ (n₃ + 1) - varF3 r h x₀ x₁ x₂ n₃) ^ 2 ≤
        ∑' n₂ : ℤ, laplaceBox1D r (x₂ - (n₂ : ℝ)) *
          ∑' n₁ : ℤ, laplaceBox1D r (x₁ - (n₁ : ℝ)) *
            ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ3 h n₀ n₁ n₂ n₃ := fun x₀ x₁ x₂ n₃ => by
    have hsub3 : varF3 r h x₀ x₁ x₂ (n₃ + 1) - varF3 r h x₀ x₁ x₂ n₃ =
        ∑' n₂ : ℤ, laplaceBox1D r (x₂ - (n₂ : ℝ)) *
          (varF2 r h x₀ x₁ (n₂, n₃ + 1) - varF2 r h x₀ x₁ (n₂, n₃)) := by
      unfold varF3
      rw [← Summable.tsum_sub
        (summable_prob_mul_of_abs_le (fun _ => le_of_lt (laplaceBox1D_pos hr _))
          (summable_laplaceBox1D_int hr x₂) H fun n₂ => varF2_bd hr hh x₀ x₁ (n₂, n₃ + 1))
        (summable_prob_mul_of_abs_le (fun _ => le_of_lt (laplaceBox1D_pos hr _))
          (summable_laplaceBox1D_int hr x₂) H fun n₂ => varF2_bd hr hh x₀ x₁ (n₂, n₃))]
      exact tsum_congr fun _ => by ring
    rw [hsub3]
    refine le_trans (sq_tsum_prob_mul_le (H := 2 * H) (fun _ => le_of_lt (laplaceBox1D_pos hr _))
      (hasSum_laplaceBox1D_int hr x₂) (by linarith) fun n₂ => by
        linarith [abs_sub (varF2 r h x₀ x₁ (n₂, n₃ + 1)) (varF2 r h x₀ x₁ (n₂, n₃)),
          varF2_bd hr hh x₀ x₁ (n₂, n₃ + 1), varF2_bd hr hh x₀ x₁ (n₂, n₃)]) ?_
    refine Summable.tsum_le_tsum
      (fun n₂ => mul_le_mul_of_nonneg_left (by
        have hsub2 : varF2 r h x₀ x₁ (n₂, n₃ + 1) - varF2 r h x₀ x₁ (n₂, n₃) =
            ∑' n₁ : ℤ, laplaceBox1D r (x₁ - (n₁ : ℝ)) *
              (varF1 r h x₀ (n₁, n₂, n₃ + 1) - varF1 r h x₀ (n₁, n₂, n₃)) := by
          unfold varF2
          rw [← Summable.tsum_sub
            (summable_prob_mul_of_abs_le (fun _ => le_of_lt (laplaceBox1D_pos hr _))
              (summable_laplaceBox1D_int hr x₁) H fun n₁ => varF1_bd hr hh x₀ (n₁, n₂, n₃ + 1))
            (summable_prob_mul_of_abs_le (fun _ => le_of_lt (laplaceBox1D_pos hr _))
              (summable_laplaceBox1D_int hr x₁) H fun n₁ => varF1_bd hr hh x₀ (n₁, n₂, n₃))]
          exact tsum_congr fun _ => by ring
        rw [hsub2]
        refine le_trans (sq_tsum_prob_mul_le (H := 2 * H) (fun _ => le_of_lt (laplaceBox1D_pos hr _))
          (hasSum_laplaceBox1D_int hr x₁) (by linarith) fun n₁ => by
            linarith [abs_sub (varF1 r h x₀ (n₁, n₂, n₃ + 1)) (varF1 r h x₀ (n₁, n₂, n₃)),
              varF1_bd hr hh x₀ (n₁, n₂, n₃ + 1), varF1_bd hr hh x₀ (n₁, n₂, n₃)]) ?_
        refine Summable.tsum_le_tsum
          (fun n₁ => mul_le_mul_of_nonneg_left (by
            have hsub1 : varF1 r h x₀ (n₁, n₂, n₃ + 1) - varF1 r h x₀ (n₁, n₂, n₃) =
                ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) *
                  (varF0 h (n₀, n₁, n₂, n₃ + 1) - varF0 h (n₀, n₁, n₂, n₃)) := by
              unfold varF1
              rw [← Summable.tsum_sub
                (summable_prob_mul_of_abs_le (fun _ => le_of_lt (laplaceBox1D_pos hr _))
                  (summable_laplaceBox1D_int hr x₀) H fun n₀ => hh (siteEquivInt4 (n₀, n₁, n₂, n₃ + 1)))
                (summable_prob_mul_of_abs_le (fun _ => le_of_lt (laplaceBox1D_pos hr _))
                  (summable_laplaceBox1D_int hr x₀) H fun n₀ => hh (siteEquivInt4 (n₀, n₁, n₂, n₃)))]
              exact tsum_congr fun _ => by ring
            rw [hsub1]
            exact sq_tsum_prob_mul_le (H := 2 * H) (fun _ => le_of_lt (laplaceBox1D_pos hr _))
              (hasSum_laplaceBox1D_int hr x₀) (by linarith) fun n₀ => by
                linarith [abs_sub (varF0 h (n₀, n₁, n₂, n₃ + 1)) (varF0 h (n₀, n₁, n₂, n₃)),
                  hh (siteEquivInt4 (n₀, n₁, n₂, n₃ + 1)), hh (siteEquivInt4 (n₀, n₁, n₂, n₃))])
            (le_of_lt (laplaceBox1D_pos hr _)))
          (summable_prob_mul_sq_sub (fun _ => le_of_lt (laplaceBox1D_pos hr _))
            (summable_laplaceBox1D_int hr x₁)
            (fun n₁ => varF1_bd hr hh x₀ (n₁, n₂, n₃ + 1)) (fun n₁ => varF1_bd hr hh x₀ (n₁, n₂, n₃)))
          (hs3_1 x₀ x₁ n₂ n₃))
        (le_of_lt (laplaceBox1D_pos hr _)))
      (summable_prob_mul_sq_sub (fun _ => le_of_lt (laplaceBox1D_pos hr _))
        (summable_laplaceBox1D_int hr x₂)
        (fun n₂ => varF2_bd hr hh x₀ x₁ (n₂, n₃ + 1)) (fun n₂ => varF2_bd hr hh x₀ x₁ (n₂, n₃)))
      (hs3_2 x₀ x₁ x₂ n₃)
  have hD₃_term_cont : ∀ p : ℤ × ℤ × ℤ × ℤ, Continuous (fun z : Pt4 =>
      (laplaceBox1D r (z 0 - (p.1 : ℝ)) *
        (laplaceBox1D r (z 1 - (p.2.1 : ℝ)) *
          laplaceBox1D r (z 2 - (p.2.2.1 : ℝ)))) * varΔ3 h p.1 p.2.1 p.2.2.1 p.2.2.2) := fun p =>
    (((continuous_laplaceBox1D r).comp ((continuous_apply 0).sub continuous_const)).mul
      (((continuous_laplaceBox1D r).comp ((continuous_apply 1).sub continuous_const)).mul
        ((continuous_laplaceBox1D r).comp ((continuous_apply 2).sub continuous_const)))).mul
      continuous_const
  have hD₃_term_bd : ∀ (p : ℤ × ℤ × ℤ × ℤ) (z : Pt4),
      |(laplaceBox1D r (z 0 - (p.1 : ℝ)) *
        (laplaceBox1D r (z 1 - (p.2.1 : ℝ)) *
          laplaceBox1D r (z 2 - (p.2.2.1 : ℝ)))) * varΔ3 h p.1 p.2.1 p.2.2.1 p.2.2.2| ≤
        varΔ3 h p.1 p.2.1 p.2.2.1 p.2.2.2 := fun p z => by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (le_of_lt (laplaceBox1D_pos hr _))
          (mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (le_of_lt (laplaceBox1D_pos hr _)))),
        abs_of_nonneg (sq_nonneg _)]
    have hw : laplaceBox1D r (z 0 - (p.1 : ℝ)) *
        (laplaceBox1D r (z 1 - (p.2.1 : ℝ)) * laplaceBox1D r (z 2 - (p.2.2.1 : ℝ))) ≤ 1 :=
      mul3_le_one (le_of_lt (laplaceBox1D_pos hr _)) (le_of_lt (laplaceBox1D_pos hr _))
        (laplaceBox1D_le_one hr _) (laplaceBox1D_le_one hr _) (laplaceBox1D_le_one hr _)
    exact mul_le_of_le_one_left (sq_nonneg _) hw
  have hD₃_eq : ∀ x₀ x₁ x₂ : ℝ,
      (∑' n₃ : ℤ, ∑' n₂ : ℤ, laplaceBox1D r (x₂ - (n₂ : ℝ)) *
        ∑' n₁ : ℤ, laplaceBox1D r (x₁ - (n₁ : ℝ)) *
          ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ3 h n₀ n₁ n₂ n₃) =
      varD3 r h (vec4 x₀ x₁ x₂ 0) := fun x₀ x₁ x₂ => by
    let g (p : ℤ × ℤ × ℤ × ℤ) : ℝ :=
      (laplaceBox1D r (x₀ - (p.1 : ℝ)) *
        (laplaceBox1D r (x₁ - (p.2.1 : ℝ)) * laplaceBox1D r (x₂ - (p.2.2.1 : ℝ)))) *
        varΔ3 h p.1 p.2.1 p.2.2.1 p.2.2.2
    have hg_nn : ∀ p, 0 ≤ g p := fun p =>
      mul_nonneg (mul_nonneg (le_of_lt (laplaceBox1D_pos hr _))
        (mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (le_of_lt (laplaceBox1D_pos hr _))))
        (sq_nonneg _)
    have hg_sum : Summable g :=
      Summable.of_nonneg_of_le hg_nn
        (fun p => by simpa [g, abs_of_nonneg (hg_nn p)] using hD₃_term_bd p (vec4 x₀ x₁ x₂ 0))
        hΔ₃_sum
    have hsw0 : Summable (fun y : (ℤ × ℤ × ℤ) × ℤ => g (y.2, y.1)) :=
      ((Equiv.prodComm (ℤ × ℤ × ℤ) ℤ).summable_iff.mpr hg_sum).congr fun _ => rfl
    have hn0 := (summable_prod_of_nonneg (f := fun y : (ℤ × ℤ × ℤ) × ℤ => g (y.2, y.1))
      (fun y => hg_nn (y.2, y.1))).mp hsw0
    have hsw1 : Summable (fun y : (ℤ × ℤ) × ℤ => ∑' n₀, g (n₀, y.2, y.1)) :=
      ((Equiv.prodComm (ℤ × ℤ) ℤ).summable_iff.mpr hn0.2).congr fun _ => rfl
    have hn1 := (summable_prod_of_nonneg (f := fun y : (ℤ × ℤ) × ℤ => ∑' n₀, g (n₀, y.2, y.1))
      (fun _ => tsum_nonneg fun _ => hg_nn _)).mp hsw1
    have hsw2 : Summable (fun y : ℤ × ℤ => ∑' n₁, ∑' n₀, g (n₀, n₁, y.2, y.1)) :=
      ((Equiv.prodComm ℤ ℤ).summable_iff.mpr hn1.2).congr fun _ => rfl
    have hn2 := (summable_prod_of_nonneg
      (f := fun y : ℤ × ℤ => ∑' n₁, ∑' n₀, g (n₀, n₁, y.2, y.1))
      (fun _ => tsum_nonneg fun _ => tsum_nonneg fun _ => hg_nn _)).mp hsw2
    have hpull : (∑' n₃ : ℤ, ∑' n₂ : ℤ, laplaceBox1D r (x₂ - (n₂ : ℝ)) *
        ∑' n₁ : ℤ, laplaceBox1D r (x₁ - (n₁ : ℝ)) *
          ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ3 h n₀ n₁ n₂ n₃) =
        ∑' n₃ : ℤ, ∑' n₂ : ℤ, ∑' n₁ : ℤ, ∑' n₀ : ℤ, g (n₀, n₁, n₂, n₃) := by
      refine tsum_congr fun n₃ => tsum_congr fun n₂ => ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun n₁ => ?_
      rw [← mul_assoc, ← tsum_mul_left]
      refine tsum_congr fun n₀ => ?_
      dsimp only [g]
      ring
    rw [hpull, ← hsw2.tsum_prod' hn2.1, ← (Equiv.prodComm ℤ ℤ).tsum_eq]
    dsimp only [Equiv.prodComm_apply, Prod.swap]
    rw [← hsw1.tsum_prod' hn1.1, ← (Equiv.prodComm ℤ (ℤ × ℤ)).tsum_eq]
    dsimp only [Equiv.prodComm_apply, Prod.swap]
    rw [← hsw0.tsum_prod' hn0.1, ← (Equiv.prodComm ℤ (ℤ × ℤ × ℤ)).tsum_eq]
    dsimp only [Equiv.prodComm_apply, Prod.swap]
    unfold varD3
    dsimp only [g, vec4_0, vec4_1, vec4_2]
  have hV₃_int : ∀ x₀ x₁ x₂ : ℝ,
      (∫ x₃ in (-A)..A, varV3 r h x₀ x₁ x₂ x₃) ≤ C * varD3 r h (vec4 x₀ x₁ x₂ 0) := fun x₀ x₁ x₂ => by
    have hs_df₃ : Summable (fun n₃ : ℤ => (varF3 r h x₀ x₁ x₂ (n₃ + 1) - varF3 r h x₀ x₁ x₂ n₃) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun n₃ => le_trans (hdiff_f₃ x₀ x₁ x₂ n₃) (hdom3 x₀ x₁ x₂ n₃)) hΔ₃_n3
    have hs_rhs : Summable (fun n₃ : ℤ =>
        ∑' n₂ : ℤ, laplaceBox1D r (x₂ - (n₂ : ℝ)) *
          ∑' n₁ : ℤ, laplaceBox1D r (x₁ - (n₁ : ℝ)) *
            ∑' n₀ : ℤ, laplaceBox1D r (x₀ - (n₀ : ℝ)) * varΔ3 h n₀ n₁ n₂ n₃) :=
      Summable.of_nonneg_of_le
        (fun _ => tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _))
          (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _))
            (tsum_nonneg fun _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))))
        (fun n₃ => hdom3 x₀ x₁ x₂ n₃) hΔ₃_n3
    rw [← hD₃_eq x₀ x₁ x₂]
    have hinter : (∫ x₃ in (-A)..A, varV3 r h x₀ x₁ x₂ x₃) ≤
        C * ∑' n₃ : ℤ, (varF3 r h x₀ x₁ x₂ (n₃ + 1) - varF3 r h x₀ x₁ x₂ n₃) ^ 2 := by
      unfold varV3
      exact integral_laplaceBox1D_var_le hr hab (fun n₃ => varF3_bd hr hh x₀ x₁ x₂ n₃) hs_df₃
    exact le_trans hinter
      (mul_le_mul_of_nonneg_left
        (Summable.tsum_le_tsum (fun n₃ => hdiff_f₃ x₀ x₁ x₂ n₃) hs_df₃ hs_rhs) hC_nn)
  by_cases hA0 : A = 0
  · subst hA0
    have hz0 : boxInt4 0 (varT3 r h) = 0 := by unfold boxInt4; simp
    rw [hz0]
    exact mul_nonneg hC_nn (tsum_nonneg fun _ => sq_nonneg _)
  · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hc_D₃ : Continuous (varD3 r h) := by
      unfold varD3
      exact continuous_tsum hD₃_term_cont hΔ₃_sum fun p z => by
        simpa only [Real.norm_eq_abs] using hD₃_term_bd p z
    have hscale : (2 * A) * boxInt4 A (varT3 r h) ≤
        boxInt4 A (fun z => C * varD3 r h (vec4 (z 0) (z 1) (z 2) 0)) := by
      unfold boxInt4
      simp only [vec4_0, vec4_1, vec4_2]
      have hpull2A : (2 * A) *
          (∫ x₀ in (-A)..A, ∫ x₁ in (-A)..A, ∫ x₂ in (-A)..A, ∫ x₃ in (-A)..A,
            varT3 r h (vec4 x₀ x₁ x₂ x₃)) =
          ∫ x₀ in (-A)..A, ∫ x₁ in (-A)..A, ∫ x₂ in (-A)..A,
            (2 * A) * (∫ x₃ in (-A)..A, varT3 r h (vec4 x₀ x₁ x₂ x₃)) := by
        simp_rw [intervalIntegral.integral_const_mul]
      have hconst_x3 : ∀ x₀ x₁ x₂ : ℝ,
          (∫ _x₃ in (-A)..A, C * varD3 r h (vec4 x₀ x₁ x₂ 0)) = (2 * A) * (C * varD3 r h (vec4 x₀ x₁ x₂ 0)) :=
        fun _ _ _ => by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hpull2A]
      simp_rw [hconst_x3]
      have hT₃_4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => varT3 r h (vec4 p.1 p.2.1 p.2.2.1 p.2.2.2)) :=
        cont_congr (hcont_T₃.comp continuous_vec4) (fun _ => rfl)
      have hG_3 : Continuous (fun p : ℝ × ℝ × ℝ => (2 * A) * (C * varD3 r h (vec4 p.1 p.2.1 p.2.2 0))) :=
        cont_congr (continuous_const.mul (continuous_const.mul
          (hc_D₃.comp (continuous_vec4.comp
            (continuous_fst.prodMk
              ((continuous_fst.comp continuous_snd).prodMk
                ((continuous_snd.comp continuous_snd).prodMk continuous_const))))))) (fun _ => rfl)
      refine integral_mono_on hab
        ((continuous_int_last1 (A := A) (continuous_int_last2 (A := A)
          (continuous_const.mul (continuous_int_last (A := A) hT₃_4)))).intervalIntegrable (-A) A)
        ((continuous_int_last1 (A := A) (continuous_int_last2 (A := A) hG_3)).intervalIntegrable (-A) A)
        fun x₀ _ => integral_mono_on hab
          ((cont_congr ((continuous_int_last2 (A := A)
            (continuous_const.mul (continuous_int_last (A := A) hT₃_4))).comp
            (continuous_const.prodMk continuous_id)) (fun _ => rfl)).intervalIntegrable (-A) A)
          ((cont_congr ((continuous_int_last2 (A := A) hG_3).comp
            (continuous_const.prodMk continuous_id)) (fun _ => rfl)).intervalIntegrable (-A) A)
          fun x₁ _ => integral_mono_on hab
            ((cont_congr ((continuous_const.mul (continuous_int_last (A := A) hT₃_4)).comp
              (continuous_const.prodMk (continuous_const.prodMk continuous_id))) (fun _ => rfl)).intervalIntegrable (-A) A)
            ((cont_congr (hG_3.comp
              (continuous_const.prodMk (continuous_const.prodMk continuous_id))) (fun _ => rfl)).intervalIntegrable (-A) A)
            fun x₂ _ => by
              have hv : (∫ x₃ in (-A)..A, varT3 r h (vec4 x₀ x₁ x₂ x₃)) ≤
                  C * varD3 r h (vec4 x₀ x₁ x₂ 0) := by
                unfold varT3; simp only [vec4_0, vec4_1, vec4_2, vec4_3]; exact hV₃_int x₀ x₁ x₂
              exact mul_le_mul_of_nonneg_left hv (by positivity)
    have hbox_D₃ : boxInt4 A (fun z => varD3 r h (vec4 (z 0) (z 1) (z 2) 0)) ≤
        (2 * A) * ∑' x : SiteZ4, (h (shiftSiteZ4 x 3) - h x) ^ 2 := by
      have hD₃0_eq : (fun z : Pt4 => varD3 r h (vec4 (z 0) (z 1) (z 2) 0)) = varD3 r h := by
        funext z; unfold varD3; dsimp only [vec4_0, vec4_1, vec4_2]
      rw [hD₃0_eq]
      unfold varD3
      rw [boxInt4_tsum hA hD₃_term_cont hΔ₃_sum hD₃_term_bd]
      have hp_le : ∀ p : ℤ × ℤ × ℤ × ℤ,
          boxInt4 A (fun z =>
            (laplaceBox1D r (z 0 - (p.1 : ℝ)) *
              (laplaceBox1D r (z 1 - (p.2.1 : ℝ)) *
                laplaceBox1D r (z 2 - (p.2.2.1 : ℝ)))) * varΔ3 h p.1 p.2.1 p.2.2.1 p.2.2.2) ≤
            (2 * A) * varΔ3 h p.1 p.2.1 p.2.2.1 p.2.2.2 := fun p => by
        have hrew : (fun z : Pt4 =>
            (laplaceBox1D r (z 0 - (p.1 : ℝ)) *
              (laplaceBox1D r (z 1 - (p.2.1 : ℝ)) *
                laplaceBox1D r (z 2 - (p.2.2.1 : ℝ)))) * varΔ3 h p.1 p.2.1 p.2.2.1 p.2.2.2) =
            fun z : Pt4 =>
              laplaceBox1D r (z 0 - (p.1 : ℝ)) * laplaceBox1D r (z 1 - (p.2.1 : ℝ)) *
                laplaceBox1D r (z 2 - (p.2.2.1 : ℝ)) *
                ((fun _ : ℝ => varΔ3 h p.1 p.2.1 p.2.2.1 p.2.2.2) (z 3)) := by
          funext z; ring
        rw [hrew,
            boxInt4_prod4 (f₀ := fun u₀ => laplaceBox1D r (u₀ - (p.1 : ℝ)))
              (f₁ := fun u₁ => laplaceBox1D r (u₁ - (p.2.1 : ℝ)))
              (f₂ := fun u₂ => laplaceBox1D r (u₂ - (p.2.2.1 : ℝ)))
              (f₃ := fun _ => varΔ3 h p.1 p.2.1 p.2.2.1 p.2.2.2)]
        have hc3 : (∫ _u₃ in (-A)..A, varΔ3 h p.1 p.2.1 p.2.2.1 p.2.2.2) =
            (2 * A) * varΔ3 h p.1 p.2.1 p.2.2.1 p.2.2.2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [hc3]
        have hw3 : (∫ u₀ in (-A)..A, laplaceBox1D r (u₀ - (p.1 : ℝ))) *
            (∫ u₁ in (-A)..A, laplaceBox1D r (u₁ - (p.2.1 : ℝ))) *
            (∫ u₂ in (-A)..A, laplaceBox1D r (u₂ - (p.2.2.1 : ℝ))) ≤ 1 := by
          have h1 := (integral_laplaceBox1D_int_le_one hr hA p.1).2
          have h2 := mul_le_of_le_one_right (integral_laplaceBox1D_int_le_one hr hA p.1).1
            (integral_laplaceBox1D_int_le_one hr hA p.2.1).2
          have h3 := mul_le_of_le_one_right
            (mul_nonneg (integral_laplaceBox1D_int_le_one hr hA p.1).1
              (integral_laplaceBox1D_int_le_one hr hA p.2.1).1)
            (integral_laplaceBox1D_int_le_one hr hA p.2.2.1).2
          linarith
        exact mul_le_of_le_one_left (mul_nonneg (by positivity) (sq_nonneg _)) hw3
      calc (∑' p : ℤ × ℤ × ℤ × ℤ, boxInt4 A (fun z =>
              (laplaceBox1D r (z 0 - (p.1 : ℝ)) *
                (laplaceBox1D r (z 1 - (p.2.1 : ℝ)) *
                  laplaceBox1D r (z 2 - (p.2.2.1 : ℝ)))) * varΔ3 h p.1 p.2.1 p.2.2.1 p.2.2.2))
          ≤ ∑' p : ℤ × ℤ × ℤ × ℤ, (2 * A) * varΔ3 h p.1 p.2.1 p.2.2.1 p.2.2.2 :=
            Summable.tsum_le_tsum hp_le
              (hasSum_boxInt4 hA hD₃_term_cont hΔ₃_sum hD₃_term_bd).summable
              (hΔ₃_sum.mul_left (2 * A))
        _ = (2 * A) * ∑' x : SiteZ4, (h (shiftSiteZ4 x 3) - h x) ^ 2 := by
            rw [tsum_mul_left]; congr 1
            rw [← siteEquivInt4.tsum_eq]
            exact tsum_congr hΔ₃_eq
    rw [boxInt4_const_mul] at hscale
    have hcomb : (2 * A) * boxInt4 A (varT3 r h) ≤
        (2 * A) * (C * ∑' x : SiteZ4, (h (shiftSiteZ4 x 3) - h x) ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hbox_D₃ hC_nn
      linarith only [hscale, hm]
    exact le_of_mul_le_mul_left hcomb (by positivity)

/-- **Integrated 4D Box Laplace-Variance Inequality on `[-A, A]⁴` (`h ∈ ℓ²(ℤ⁴)`)**:
For `r > 0`, `A ≥ 0`, bounded `|h x| ≤ H`, `Summable (fun x => h x ^ 2)`,
`boxInt4 A (fun z => ∑'_x W_r(x, z) (h x - μ(z))²) ≤ (2 / r² + 1 / 12) * ∑'_x ∑_{i=0}^3 (h(x + e_i) - h x)²`. -/
theorem boxInt4_laplaceBox4D_var_le {r H A : ℝ} (hr : 0 < r) (hH : 0 ≤ H) (hA : 0 ≤ A)
    {h : SiteZ4 → ℝ} (hh : ∀ x, |h x| ≤ H)
    (hh2 : Summable (fun x : SiteZ4 => h x ^ 2)) :
    boxInt4 A (fun z =>
      ∑' x : SiteZ4, laplaceBox4D r x z *
        (h x - ∑' y : SiteZ4, laplaceBox4D r y z * h y) ^ 2) ≤
      (2 / r ^ 2 + 1 / 12) *
        ∑' x : SiteZ4, ∑ i : Fin 4, (h (shiftSiteZ4 x i) - h x) ^ 2 := by
  obtain ⟨_, _, _, hcont_T₀, hcont_T₁, hcont_T₂, hcont_T₃⟩ :=
    varV_and_T_continuous hr hH hh hh2
  have hB₀ := boxInt4_varT0_le hr hH hA hh hh2
  have hB₁ := boxInt4_varT1_le hr hH hA hh hh2
  have hB₂ := boxInt4_varT2_le hr hH hA hh hh2
  have hB₃ := boxInt4_varT3_le hr hH hA hh hh2
  have hfun_eq : (fun z : Pt4 =>
      ∑' x : SiteZ4, laplaceBox4D r x z *
        (h x - ∑' y : SiteZ4, laplaceBox4D r y z * h y) ^ 2) =
      fun z : Pt4 => ((varT0 r h z + varT1 r h z) + varT2 r h z) + varT3 r h z := by
    funext z; exact var_pt_eq_sum_T hr hH hh z
  have hc01 : Continuous (fun z : Pt4 => varT0 r h z + varT1 r h z) := hcont_T₀.add hcont_T₁
  have hc012 : Continuous (fun z : Pt4 => (varT0 r h z + varT1 r h z) + varT2 r h z) :=
    hc01.add hcont_T₂
  rw [hfun_eq,
      boxInt4_add hc012 hcont_T₃,
      boxInt4_add hc01 hcont_T₂,
      boxInt4_add hcont_T₀ hcont_T₁]
  have hsum_axis : (∑' x : SiteZ4, ∑ i : Fin 4, (h (shiftSiteZ4 x i) - h x) ^ 2) =
      (∑' x : SiteZ4, (h (shiftSiteZ4 x 0) - h x) ^ 2) +
        (∑' x : SiteZ4, (h (shiftSiteZ4 x 1) - h x) ^ 2) +
        (∑' x : SiteZ4, (h (shiftSiteZ4 x 2) - h x) ^ 2) +
        (∑' x : SiteZ4, (h (shiftSiteZ4 x 3) - h x) ^ 2) := by
    rw [Summable.tsum_finsetSum fun i _ => summable_varDiff_axis hh2 i, Fin.sum_univ_four]
  rw [hsum_axis]
  linarith only [hB₀, hB₁, hB₂, hB₃]


/-! ### 3. Smoothed Curvature `smoothedU2`, Radial Derivative Identity, and Gradient Dominance -/

/-- Separable Laplace-box smoothed curvature square `U₂(r, z) := ∑'_{x ∈ ℤ⁴} W_r(x, z) siteH2 U x`. -/
noncomputable def smoothedU2 (U : LinkField (SUN 2)) (r : ℝ) (z : Pt4) : ℝ :=
  ∑' x : SiteZ4, laplaceBox4D r x z * siteH2 U x

/-- Smoothed site-level covariant-derivative square `D_site(r, z) := ∑'_{x ∈ ℤ⁴} W_r(x, z) siteD U x`. -/
noncomputable def smoothedSiteD (U : LinkField (SUN 2)) (r : ℝ) (z : Pt4) : ℝ :=
  ∑' x : SiteZ4, laplaceBox4D r x z * siteD U x

theorem summable_smoothedU2_term {U : LinkField (SUN 2)} (hfin : HasFiniteWilsonActionZ4 U)
    {r : ℝ} (hr : 0 < r) (z : Pt4) :
    Summable (fun x : SiteZ4 => laplaceBox4D r x z * siteH2 U x) :=
  Summable.of_nonneg_of_le
    (fun x => mul_nonneg (laplaceBox4D_nonneg hr x z) (siteH2_nonneg U x))
    (fun x => mul_le_of_le_one_left (siteH2_nonneg U x) (laplaceBox4D_le_one hr x z))
    (summable_siteH2 hfin)

theorem summable_smoothedSiteD_term {U : LinkField (SUN 2)} (hstat : IsStationaryWilsonZ4 U)
    {δ : ℝ} (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ)
    {r : ℝ} (hr : 0 < r) (z : Pt4) :
    Summable (fun x : SiteZ4 => laplaceBox4D r x z * siteD U x) :=
  Summable.of_nonneg_of_le
    (fun x => mul_nonneg (laplaceBox4D_nonneg hr x z) (siteD_nonneg U x))
    (fun x => mul_le_of_le_one_left (siteD_nonneg U x) (laplaceBox4D_le_one hr x z))
    (summable_siteD hstat hδ)

theorem continuous_smoothedU2 {U : LinkField (SUN 2)} (hfin : HasFiniteWilsonActionZ4 U)
    {r : ℝ} (hr : 0 < r) : Continuous (smoothedU2 U r) :=
  continuous_tsum
    (fun x => (continuous_laplaceBox4D r x).mul continuous_const)
    (summable_siteH2 hfin)
    fun x z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (laplaceBox4D_nonneg hr x z),
          abs_of_nonneg (siteH2_nonneg U x)]
      exact mul_le_of_le_one_left (siteH2_nonneg U x) (laplaceBox4D_le_one hr x z)

theorem continuous_smoothedSiteD {U : LinkField (SUN 2)} (hstat : IsStationaryWilsonZ4 U)
    {δ : ℝ} (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ)
    {r : ℝ} (hr : 0 < r) : Continuous (smoothedSiteD U r) :=
  continuous_tsum
    (fun x => (continuous_laplaceBox4D r x).mul continuous_const)
    (summable_siteD hstat hδ)
    fun x z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (laplaceBox4D_nonneg hr x z),
          abs_of_nonneg (siteD_nonneg U x)]
      exact mul_le_of_le_one_left (siteD_nonneg U x) (laplaceBox4D_le_one hr x z)

theorem smoothedU2_nonneg {U : LinkField (SUN 2)} {r : ℝ} (hr : 0 < r) (z : Pt4) :
    0 ≤ smoothedU2 U r z :=
  tsum_nonneg fun x => mul_nonneg (laplaceBox4D_nonneg hr x z) (siteH2_nonneg U x)

theorem smoothedSiteD_nonneg {U : LinkField (SUN 2)} {r : ℝ} (hr : 0 < r) (z : Pt4) :
    0 ≤ smoothedSiteD U r z :=
  tsum_nonneg fun x => mul_nonneg (laplaceBox4D_nonneg hr x z) (siteD_nonneg U x)

theorem smoothedU2_le_twelve_mul_defect (U : LinkField (SUN 2)) {δ r : ℝ} (hr : 0 < r)
    (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ) (z : Pt4) :
    smoothedU2 U r z ≤ 12 * δ := by
  have hδ0 : 0 ≤ 12 * δ := le_trans (siteH2_nonneg U originSiteZ4)
    (siteH2_le_twelve_mul_defect U hδ originSiteZ4)
  calc smoothedU2 U r z
      ≤ ∑' x : SiteZ4, laplaceBox4D r x z * (12 * δ) :=
        Summable.tsum_le_tsum
          (fun x => mul_le_mul_of_nonneg_left (siteH2_le_twelve_mul_defect U hδ x)
            (laplaceBox4D_nonneg hr x z))
          (summable_prob_mul_of_abs_le (fun x => laplaceBox4D_nonneg hr x z)
            (summable_laplaceBox4D hr z) (12 * δ) fun x => by
              rw [abs_of_nonneg (siteH2_nonneg U x)]
              exact siteH2_le_twelve_mul_defect U hδ x)
          ((summable_laplaceBox4D hr z).mul_right (12 * δ))
    _ = 12 * δ := by rw [tsum_mul_right, tsum_laplaceBox4D hr z, one_mul]

theorem smoothedU2_shift_le {U : LinkField (SUN 2)} (hfin : HasFiniteWilsonActionZ4 U)
    {r : ℝ} (hr : 0 < r) (z : Pt4) (i : Fin 4) {s : ℝ} (hs : |s| ≤ 1) :
    smoothedU2 U r (shiftPt4 z i s) ≤ Real.exp r * smoothedU2 U r z := by
  unfold smoothedU2
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum
    (fun x => ?_)
    (summable_smoothedU2_term hfin hr (shiftPt4 z i s))
    ((summable_smoothedU2_term hfin hr z).mul_left (Real.exp r))
  rw [laplaceBox4D_eq_mul_erase r i x (shiftPt4 z i s),
      laplaceBox4D_eq_mul_erase r i x z]
  have h3 : laplaceBox3D r i x (shiftPt4 z i s) = laplaceBox3D r i x z := by
    unfold laplaceBox3D
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [shiftPt4, Function.update_of_ne hne]
  rw [h3]
  have h1 : laplaceBox1D r (shiftPt4 z i s i - (x i : ℝ)) ≤
      Real.exp r * laplaceBox1D r (z i - (x i : ℝ)) := by
    simp only [shiftPt4, Function.update_self]
    rw [show z i + s - (x i : ℝ) = (z i - (x i : ℝ)) + s by ring]
    exact laplaceBox1D_shift_le hr _ s hs
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h1 (laplaceBox3D_nonneg hr i x z))
    (siteH2_nonneg U x)
  linarith only [hm]

theorem boxInt4_smoothedU2_le {U : LinkField (SUN 2)} (hfin : HasFiniteWilsonActionZ4 U)
    {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A) :
    boxInt4 A (smoothedU2 U r) ≤ 2 * wilsonDefectActionZ4 U := by
  unfold smoothedU2
  rw [boxInt4_tsum (f := fun x z => laplaceBox4D r x z * siteH2 U x) hA
    (fun x => (continuous_laplaceBox4D r x).mul continuous_const)
    (summable_siteH2 hfin)
    (fun x z => by
      rw [abs_mul, abs_of_nonneg (laplaceBox4D_nonneg hr x z), abs_of_nonneg (siteH2_nonneg U x)]
      exact mul_le_of_le_one_left (siteH2_nonneg U x) (laplaceBox4D_le_one hr x z))]
  rw [← tsum_siteH2_eq_two_wilsonDefectActionZ4 hfin]
  refine Summable.tsum_le_tsum
    (fun x => by
      have hc : boxInt4 A (fun z => laplaceBox4D r x z * siteH2 U x) =
          siteH2 U x * boxInt4 A (laplaceBox4D r x) := by
        have hrew : (fun z => laplaceBox4D r x z * siteH2 U x) =
            fun z => siteH2 U x * laplaceBox4D r x z := by funext z; ring
        rw [hrew, boxInt4_const_mul]
      rw [hc]
      exact mul_le_of_le_one_right (siteH2_nonneg U x) (boxInt4_laplaceBox4D_le_one hr hA x))
    (hasSum_boxInt4 (f := fun x z => laplaceBox4D r x z * siteH2 U x) hA
      (fun x => (continuous_laplaceBox4D r x).mul continuous_const)
      (summable_siteH2 hfin)
      (fun x z => by
        rw [abs_mul, abs_of_nonneg (laplaceBox4D_nonneg hr x z), abs_of_nonneg (siteH2_nonneg U x)]
        exact mul_le_of_le_one_left (siteH2_nonneg U x) (laplaceBox4D_le_one hr x z))).summable
    (summable_siteH2 hfin)

theorem tendsto_boxInt4_smoothedU2 {U : LinkField (SUN 2)} (hfin : HasFiniteWilsonActionZ4 U)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun A : ℝ => boxInt4 A (smoothedU2 U r)) atTop
      (𝓝 (2 * wilsonDefectActionZ4 U)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum := (summable_siteH2 hfin).hasSum
  change Tendsto (fun s : Finset SiteZ4 => ∑ b ∈ s, siteH2 U b) atTop
    (𝓝 (∑' b : SiteZ4, siteH2 U b)) at hsum
  rw [Metric.tendsto_atTop] at hsum
  obtain ⟨F, hF⟩ := hsum (ε / 2) (half_pos hε)
  have hfin_lim : Tendsto
      (fun A : ℝ => ∑ x ∈ F, boxInt4 A (laplaceBox4D r x) * siteH2 U x) atTop
      (𝓝 (∑ x ∈ F, 1 * siteH2 U x)) :=
    tendsto_finsetSum F fun x _ => (tendsto_boxInt4_laplaceBox4D hr x).mul_const (siteH2 U x)
  rw [Metric.tendsto_atTop] at hfin_lim
  obtain ⟨A₀, hA₀⟩ := hfin_lim (ε / 2) (half_pos hε)
  refine ⟨max 0 A₀, fun A hA => ?_⟩
  have hA_nn : 0 ≤ A := le_trans (le_max_left 0 A₀) hA
  have hA_ge : A₀ ≤ A := le_trans (le_max_right 0 A₀) hA
  have hupper : boxInt4 A (smoothedU2 U r) ≤ 2 * wilsonDefectActionZ4 U :=
    boxInt4_smoothedU2_le hfin hr hA_nn
  have hlower_F : ∑ x ∈ F, boxInt4 A (laplaceBox4D r x) * siteH2 U x ≤
      boxInt4 A (smoothedU2 U r) := by
    unfold smoothedU2
    rw [boxInt4_tsum (f := fun x z => laplaceBox4D r x z * siteH2 U x) hA_nn
      (fun x => (continuous_laplaceBox4D r x).mul continuous_const)
      (summable_siteH2 hfin)
      (fun x z => by
        rw [abs_mul, abs_of_nonneg (laplaceBox4D_nonneg hr x z), abs_of_nonneg (siteH2_nonneg U x)]
        exact mul_le_of_le_one_left (siteH2_nonneg U x) (laplaceBox4D_le_one hr x z))]
    have hrew : (∑ x ∈ F, boxInt4 A (laplaceBox4D r x) * siteH2 U x) =
        ∑ x ∈ F, boxInt4 A (fun z => laplaceBox4D r x z * siteH2 U x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hr1 : (fun z => laplaceBox4D r x z * siteH2 U x) =
          fun z => siteH2 U x * laplaceBox4D r x z := by funext z; ring
      rw [hr1, boxInt4_const_mul]; ring
    rw [hrew]
    exact Summable.sum_le_tsum F
      (fun x _ => boxInt4_nonneg hA_nn fun z =>
        mul_nonneg (laplaceBox4D_nonneg hr x z) (siteH2_nonneg U x))
      (hasSum_boxInt4 (f := fun x z => laplaceBox4D r x z * siteH2 U x) hA_nn
        (fun x => (continuous_laplaceBox4D r x).mul continuous_const)
        (summable_siteH2 hfin)
        (fun x z => by
          rw [abs_mul, abs_of_nonneg (laplaceBox4D_nonneg hr x z), abs_of_nonneg (siteH2_nonneg U x)]
          exact mul_le_of_le_one_left (siteH2_nonneg U x) (laplaceBox4D_le_one hr x z))).summable
  have hd1 := hF F subset_rfl
  rw [Real.dist_eq, tsum_siteH2_eq_two_wilsonDefectActionZ4 hfin] at hd1
  have hd2 := hA₀ A hA_ge
  rw [Real.dist_eq] at hd2
  simp only [one_mul] at hd2
  rw [Real.dist_eq]
  have hlt1 := (abs_lt.mp hd1).1
  have hlt2 := (abs_lt.mp hd2).1
  rw [abs_lt]
  constructor <;> linarith

theorem summable_siteDStar {U : LinkField (SUN 2)} (hstat : IsStationaryWilsonZ4 U)
    {δ : ℝ} (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ) :
    Summable (siteDStar U) :=
  Summable.of_nonneg_of_le (siteDStar_nonneg U) (siteDStar_le_two_siteD U)
    ((summable_siteD hstat hδ).mul_left 2)

theorem summable_abs_siteANum_add_siteBNum {U : LinkField (SUN 2)} (hstat : IsStationaryWilsonZ4 U)
    {δ : ℝ} (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ) (hδ_lt : δ < 1) (l : Fin 4) :
    Summable (fun x : SiteZ4 => |siteANum U x l|) ∧
      Summable (fun x : SiteZ4 => |siteBNum U x l|) := by
  have h1m : 0 < 1 - δ := sub_pos.mpr hδ_lt
  have hmaj : Summable (fun x : SiteZ4 =>
      (1 / (2 * (1 - δ))) * (siteH2 U x + siteDStar U x)) :=
    ((summable_siteH2 hstat.1).add (summable_siteDStar hstat hδ)).mul_left _
  have hpt : ∀ x : SiteZ4,
      |siteANum U x l| ≤ (1 / (2 * (1 - δ))) * (siteH2 U x + siteDStar U x) ∧
        |siteBNum U x l| ≤ (1 / (2 * (1 - δ))) * (siteH2 U x + siteDStar U x) := fun x => by
    have hsum_ab := sum_siteANum_add_siteBNum_sq_le U hδ hδ_lt x
    have hsingle : siteANum U x l ^ 2 + siteBNum U x l ^ 2 ≤
        ∑ k : Fin 4, (siteANum U x k ^ 2 + siteBNum U x k ^ 2) :=
      Finset.single_le_sum (fun k _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ l)
    have hab := le_trans hsingle hsum_ab
    have hsq_maj : ((1 / (1 - δ)) * siteH U x * Real.sqrt (siteDStar U x)) ^ 2 =
        (1 / (1 - δ) ^ 2) * siteH2 U x * siteDStar U x := by
      calc ((1 / (1 - δ)) * siteH U x * Real.sqrt (siteDStar U x)) ^ 2
          = (1 / (1 - δ)) ^ 2 * siteH U x ^ 2 * Real.sqrt (siteDStar U x) ^ 2 := by ring
        _ = (1 / (1 - δ) ^ 2) * siteH2 U x * siteDStar U x := by
            rw [one_div_pow, siteH_sq, Real.sq_sqrt (siteDStar_nonneg U x)]
    have hamgm : (1 / (1 - δ)) * siteH U x * Real.sqrt (siteDStar U x) ≤
        (1 / (2 * (1 - δ))) * (siteH2 U x + siteDStar U x) := by
      have hsq : 0 ≤ (siteH U x - Real.sqrt (siteDStar U x)) ^ 2 := sq_nonneg _
      have hexp : (siteH U x - Real.sqrt (siteDStar U x)) ^ 2 =
          siteH2 U x + siteDStar U x - 2 * (siteH U x * Real.sqrt (siteDStar U x)) := by
        rw [sub_sq, siteH_sq, Real.sq_sqrt (siteDStar_nonneg U x)]; ring
      have hmul : 2 * (siteH U x * Real.sqrt (siteDStar U x)) ≤ siteH2 U x + siteDStar U x := by
        linarith only [hsq, hexp]
      have hdiv := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 1 / (2 * (1 - δ)))
      calc (1 / (1 - δ)) * siteH U x * Real.sqrt (siteDStar U x)
          = (1 / (2 * (1 - δ))) * (2 * (siteH U x * Real.sqrt (siteDStar U x))) := by
              field_simp [ne_of_gt h1m]
        _ ≤ (1 / (2 * (1 - δ))) * (siteH2 U x + siteDStar U x) := hdiv
    have hnn_m : 0 ≤ (1 / (1 - δ)) * siteH U x * Real.sqrt (siteDStar U x) :=
      mul_nonneg (mul_nonneg (by positivity) (siteH_nonneg U x)) (Real.sqrt_nonneg _)
    have hA_le : |siteANum U x l| ≤ (1 / (1 - δ)) * siteH U x * Real.sqrt (siteDStar U x) := by
      have hA2 : |siteANum U x l| ^ 2 ≤ ((1 / (1 - δ)) * siteH U x * Real.sqrt (siteDStar U x)) ^ 2 := by
        rw [sq_abs, hsq_maj]; linarith [sq_nonneg (siteBNum U x l)]
      nlinarith [abs_nonneg (siteANum U x l)]
    have hB_le : |siteBNum U x l| ≤ (1 / (1 - δ)) * siteH U x * Real.sqrt (siteDStar U x) := by
      have hB2 : |siteBNum U x l| ^ 2 ≤ ((1 / (1 - δ)) * siteH U x * Real.sqrt (siteDStar U x)) ^ 2 := by
        rw [sq_abs, hsq_maj]; linarith [sq_nonneg (siteANum U x l)]
      nlinarith [abs_nonneg (siteBNum U x l)]
    exact ⟨le_trans hA_le hamgm, le_trans hB_le hamgm⟩
  exact ⟨Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => (hpt x).1) hmaj,
         Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => (hpt x).2) hmaj⟩

/-- Half of the axis-`l` partial derivative of `smoothedU2 U r`:
`∑'_{x ∈ ℤ⁴} W_r^{(l)}(x, z) * (G_+(r, z_l - x_l) siteANum(x, l) + G_-(r, z_l - x_l) siteBNum(x, l))`. -/
noncomputable def smoothedHalfDeriv (U : LinkField (SUN 2)) (r : ℝ) (l : Fin 4) (z : Pt4) : ℝ :=
  ∑' x : SiteZ4,
    laplaceBox3D r l x z *
      (laplaceGPlus r (z l - (x l : ℝ)) * siteANum U x l +
        laplaceGMinus r (z l - (x l : ℝ)) * siteBNum U x l)

theorem continuous_smoothedHalfDeriv {U : LinkField (SUN 2)} (hstat : IsStationaryWilsonZ4 U)
    {δ : ℝ} (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ) (hδ_lt : δ < 1)
    {r : ℝ} (hr : 0 < r) (l : Fin 4) :
    Continuous (smoothedHalfDeriv U r l) := by
  obtain ⟨hsA, hsB⟩ := summable_abs_siteANum_add_siteBNum hstat hδ hδ_lt l
  refine continuous_tsum
    (fun x => (continuous_laplaceBox3D r l x).mul
      ((((continuous_laplaceGPlus r).comp ((continuous_apply l).sub continuous_const)).mul
          continuous_const).add
        (((continuous_laplaceGMinus r).comp ((continuous_apply l).sub continuous_const)).mul
          continuous_const)))
    ((hsA.mul_left (Real.exp r)).add (hsB.mul_left (r / 2)))
    fun x z => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (laplaceBox3D_nonneg hr l x z)]
  have h3 := laplaceBox3D_le_one hr l x z
  have hGp : |laplaceGPlus r (z l - (x l : ℝ))| ≤ Real.exp r := by
    rw [abs_of_pos (laplaceGPlus_pos hr _)]
    exact le_trans (laplaceGPlus_le hr _)
      (mul_le_of_le_one_right (by positivity) (laplaceBox1D_le_one hr _))
  have hGm : |laplaceGMinus r (z l - (x l : ℝ))| ≤ r / 2 :=
    le_trans (abs_laplaceGMinus_le hr _)
      (mul_le_of_le_one_right (by positivity) (laplaceBox1D_le_one hr _))
  have htri : |laplaceGPlus r (z l - (x l : ℝ)) * siteANum U x l +
      laplaceGMinus r (z l - (x l : ℝ)) * siteBNum U x l| ≤
      Real.exp r * |siteANum U x l| + (r / 2) * |siteBNum U x l| := by
    calc |laplaceGPlus r (z l - (x l : ℝ)) * siteANum U x l +
            laplaceGMinus r (z l - (x l : ℝ)) * siteBNum U x l|
        ≤ |laplaceGPlus r (z l - (x l : ℝ))| * |siteANum U x l| +
            |laplaceGMinus r (z l - (x l : ℝ))| * |siteBNum U x l| := by
          simpa only [abs_mul] using
            abs_add_le (laplaceGPlus r (z l - (x l : ℝ)) * siteANum U x l)
              (laplaceGMinus r (z l - (x l : ℝ)) * siteBNum U x l)
      _ ≤ Real.exp r * |siteANum U x l| + (r / 2) * |siteBNum U x l| :=
          add_le_add (mul_le_mul_of_nonneg_right hGp (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hGm (abs_nonneg _))
  exact le_trans (mul_le_of_le_one_left (abs_nonneg _) h3) htri

theorem laplaceBox3D_insCoord4_indep (r : ℝ) (l : Fin 4) (x : SiteZ4) (y₀ y₁ y₂ s t : ℝ) :
    laplaceBox3D r l x (insCoord4 l s y₀ y₁ y₂) =
      laplaceBox3D r l x (insCoord4 l t y₀ y₁ y₂) := by
  have hx : x = siteSplitEquiv l (projInt4 l x) := ((siteSplitEquiv l).right_inv x).symm
  rcases h : projInt4 l x with ⟨⟨m₀, m₁, m₂⟩, n⟩
  rw [hx, h]
  change laplaceBox3D r l (insInt4 l n m₀ m₁ m₂) (insCoord4 l s y₀ y₁ y₂) =
    laplaceBox3D r l (insInt4 l n m₀ m₁ m₂) (insCoord4 l t y₀ y₁ y₂)
  rw [laplaceBox3D_ins, laplaceBox3D_ins]

private theorem hasDerivAt_smoothedU2_raw {U : LinkField (SUN 2)} (hfin : HasFiniteWilsonActionZ4 U)
    {r : ℝ} (hr : 0 < r) (l : Fin 4) (y₀ y₁ y₂ t : ℝ) :
    HasDerivAt (fun s : ℝ => smoothedU2 U r (insCoord4 l s y₀ y₁ y₂))
      (∑' x : SiteZ4,
        laplaceBox3D r l x (insCoord4 l 0 y₀ y₁ y₂) *
          (laplaceDensity r (t - (x l : ℝ) + 1 / 2) -
            laplaceDensity r (t - (x l : ℝ) - 1 / 2)) * siteH2 U x) t := by
  have hdens_le : ∀ u : ℝ, |laplaceDensity r u| ≤ r / 2 := fun u => by
    rw [abs_of_pos (laplaceDensity_pos hr u)]
    unfold laplaceDensity
    have hexp1 : Real.exp (-r * |u|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg u])
    exact mul_le_of_le_one_right (by positivity) hexp1
  let g (x : SiteZ4) (s : ℝ) : ℝ :=
    laplaceBox4D r x (insCoord4 l s y₀ y₁ y₂) * siteH2 U x
  let g' (x : SiteZ4) (s : ℝ) : ℝ :=
    laplaceBox3D r l x (insCoord4 l 0 y₀ y₁ y₂) *
      (laplaceDensity r (s - (x l : ℝ) + 1 / 2) -
        laplaceDensity r (s - (x l : ℝ) - 1 / 2)) * siteH2 U x
  have hg_deriv : ∀ (x : SiteZ4) (s : ℝ), HasDerivAt (g x) (g' x s) s := fun x s => by
    have hfun : g x = fun τ : ℝ =>
        (laplaceBox3D r l x (insCoord4 l 0 y₀ y₁ y₂) * siteH2 U x) *
          laplaceBox1D r (τ - (x l : ℝ)) := by
      funext τ
      dsimp only [g]
      rw [laplaceBox4D_eq_mul_erase r l x (insCoord4 l τ y₀ y₁ y₂),
          laplaceBox3D_insCoord4_indep r l x y₀ y₁ y₂ τ 0, insCoord4_self]
      ring
    rw [hfun]
    have hsub : HasDerivAt (fun τ : ℝ => τ - (x l : ℝ)) 1 s :=
      (hasDerivAt_id' s).sub_const (x l : ℝ)
    have hcomp := HasDerivAt.comp s (hasDerivAt_laplaceBox1D r (s - (x l : ℝ))) hsub
    rw [mul_one] at hcomp
    have hd1 : HasDerivAt (fun τ : ℝ => laplaceBox1D r (τ - (x l : ℝ)))
        (laplaceDensity r (s - (x l : ℝ) + 1 / 2) -
          laplaceDensity r (s - (x l : ℝ) - 1 / 2)) s := hcomp
    convert hd1.const_mul (laplaceBox3D r l x (insCoord4 l 0 y₀ y₁ y₂) * siteH2 U x) using 1
    dsimp only [g']; ring
  have hg'_bd : ∀ (x : SiteZ4) (s : ℝ), ‖g' x s‖ ≤ r * siteH2 U x := fun x s => by
    dsimp only [g']
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (laplaceBox3D_nonneg hr l x _),
        abs_of_nonneg (siteH2_nonneg U x)]
    have h3 := laplaceBox3D_le_one hr l x (insCoord4 l 0 y₀ y₁ y₂)
    have hdiff : |laplaceDensity r (s - (x l : ℝ) + 1 / 2) -
        laplaceDensity r (s - (x l : ℝ) - 1 / 2)| ≤ r := by
      linarith [abs_sub (laplaceDensity r (s - (x l : ℝ) + 1 / 2))
                  (laplaceDensity r (s - (x l : ℝ) - 1 / 2)),
                hdens_le (s - (x l : ℝ) + 1 / 2),
                hdens_le (s - (x l : ℝ) - 1 / 2)]
    calc laplaceBox3D r l x (insCoord4 l 0 y₀ y₁ y₂) *
            |laplaceDensity r (s - (x l : ℝ) + 1 / 2) -
              laplaceDensity r (s - (x l : ℝ) - 1 / 2)| * siteH2 U x
        ≤ (1 * r) * siteH2 U x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h3 hdiff (abs_nonneg _) zero_le_one) (siteH2_nonneg U x)
      _ = r * siteH2 U x := by ring
  exact hasDerivAt_tsum ((summable_siteH2 hfin).mul_left r) hg_deriv hg'_bd
    (summable_smoothedU2_term hfin hr (insCoord4 l 0 y₀ y₁ y₂)) t

private theorem tsum_laplaceDensity_diff_fiber_eq (U : LinkField (SUN 2))
    {δ : ℝ} (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ) (hδ_lt : δ < 1)
    {r : ℝ} (hr : 0 < r) (l : Fin 4) (m₀ m₁ m₂ : ℤ) (t : ℝ)
    (hH2 : Summable (fun n : ℤ => siteH2 U (insInt4 l n m₀ m₁ m₂)))
    (hA : Summable (fun n : ℤ => |siteANum U (insInt4 l n m₀ m₁ m₂) l|))
    (hB : Summable (fun n : ℤ => |siteBNum U (insInt4 l n m₀ m₁ m₂) l|)) :
    (∑' n : ℤ,
      (laplaceDensity r (t - (n : ℝ) + 1 / 2) - laplaceDensity r (t - (n : ℝ) - 1 / 2)) *
        siteH2 U (insInt4 l n m₀ m₁ m₂)) =
    ∑' n : ℤ,
      2 * (laplaceGPlus r (t - (n : ℝ)) * siteANum U (insInt4 l n m₀ m₁ m₂) l +
        laplaceGMinus r (t - (n : ℝ)) * siteBNum U (insInt4 l n m₀ m₁ m₂) l) := by
  have hdens_le : ∀ u : ℝ, |laplaceDensity r u| ≤ r / 2 := fun u => by
    rw [abs_of_pos (laplaceDensity_pos hr u)]
    unfold laplaceDensity
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg u]))
  let xOf (n : ℤ) : SiteZ4 := insInt4 l n m₀ m₁ m₂
  have hs_p : Summable (fun n : ℤ => laplaceDensity r (t - (n : ℝ) + 1 / 2) * siteH2 U (xOf n)) :=
    Summable.of_nonneg_of_le
      (fun _ => mul_nonneg (le_of_lt (laplaceDensity_pos hr _)) (siteH2_nonneg U _))
      (fun n => mul_le_mul_of_nonneg_right
        (by have h := hdens_le (t - (n : ℝ) + 1 / 2); rwa [abs_of_pos (laplaceDensity_pos hr _)] at h)
        (siteH2_nonneg U _))
      (hH2.mul_left (r / 2))
  have hs_m : Summable (fun n : ℤ => laplaceDensity r (t - (n : ℝ) - 1 / 2) * siteH2 U (xOf n)) :=
    Summable.of_nonneg_of_le
      (fun _ => mul_nonneg (le_of_lt (laplaceDensity_pos hr _)) (siteH2_nonneg U _))
      (fun n => mul_le_mul_of_nonneg_right
        (by have h := hdens_le (t - (n : ℝ) - 1 / 2); rwa [abs_of_pos (laplaceDensity_pos hr _)] at h)
        (siteH2_nonneg U _))
      (hH2.mul_left (r / 2))
  have hsub_1d :
      (∑' n : ℤ,
        (laplaceDensity r (t - (n : ℝ) + 1 / 2) - laplaceDensity r (t - (n : ℝ) - 1 / 2)) *
          siteH2 U (xOf n)) =
      (∑' n : ℤ, laplaceDensity r (t - (n : ℝ) + 1 / 2) * siteH2 U (xOf n)) -
        (∑' n : ℤ, laplaceDensity r (t - (n : ℝ) - 1 / 2) * siteH2 U (xOf n)) := by
    rw [← Summable.tsum_sub hs_p hs_m]
    exact tsum_congr fun n => by ring
  have hreidx_p :
      (∑' k : ℤ, laplaceDensity r (t - (k : ℝ) + 1 / 2) * siteH2 U (xOf k)) =
      ∑' n : ℤ, laplaceDensity r (t - (n : ℝ) - 1 / 2) * siteH2 U (xOf (n + 1)) := by
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun n => ?_
    change laplaceDensity r (t - ((n + 1 : ℤ) : ℝ) + 1 / 2) * siteH2 U (xOf (n + 1)) = _
    push_cast
    rw [show t - ((n : ℝ) + 1) + 1 / 2 = t - (n : ℝ) - 1 / 2 by ring]
  have hs_p1 : Summable (fun n : ℤ =>
      laplaceDensity r (t - (n : ℝ) - 1 / 2) * siteH2 U (xOf (n + 1))) :=
    ((Equiv.addRight (1 : ℤ)).summable_iff.mpr hs_p).congr fun n => by
      change laplaceDensity r (t - ((n + 1 : ℤ) : ℝ) + 1 / 2) * siteH2 U (xOf (n + 1)) = _
      push_cast; rw [show t - ((n : ℝ) + 1) + 1 / 2 = t - (n : ℝ) - 1 / 2 by ring]
  rw [hsub_1d, hreidx_p, ← Summable.tsum_sub hs_p1 hs_m]
  have hdiff_H2 : ∀ n : ℤ,
      laplaceDensity r (t - (n : ℝ) - 1 / 2) * siteH2 U (xOf (n + 1)) -
        laplaceDensity r (t - (n : ℝ) - 1 / 2) * siteH2 U (xOf n) =
      laplaceDensity r (t - (n : ℝ) - 1 / 2) *
        (siteANum U (xOf n) l + siteBNum U (xOf n) l) +
      laplaceDensity r (t - (n : ℝ) - 1 / 2) *
        (siteANum U (xOf (n + 1)) l - siteBNum U (xOf (n + 1)) l) := fun n => by
    have hsh : xOf (n + 1) = shiftSiteZ4 (xOf n) l :=
      (shiftSiteZ4_insInt4 l n m₀ m₁ m₂).symm
    rw [hsh, ← mul_sub, siteH2_shift_sub_eq U hδ hδ_lt (xOf n) l, mul_add]
  simp_rw [hdiff_H2]
  have hs_ab0 : Summable (fun n : ℤ =>
      laplaceDensity r (t - (n : ℝ) - 1 / 2) * (siteANum U (xOf n) l + siteBNum U (xOf n) l)) :=
    Summable.of_norm_bounded ((hA.add hB).mul_left (r / 2)) fun n => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hdens_le _) (abs_add_le _ _) (abs_nonneg _) (by positivity)
  have hs_ab_base : Summable (fun k : ℤ =>
      laplaceDensity r (t - (k : ℝ) + 1 / 2) * (siteANum U (xOf k) l - siteBNum U (xOf k) l)) :=
    Summable.of_norm_bounded ((hA.add hB).mul_left (r / 2)) fun k => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hdens_le _) (abs_sub _ _) (abs_nonneg _) (by positivity)
  have hs_ab1 : Summable (fun n : ℤ =>
      laplaceDensity r (t - (n : ℝ) - 1 / 2) *
        (siteANum U (xOf (n + 1)) l - siteBNum U (xOf (n + 1)) l)) :=
    ((Equiv.addRight (1 : ℤ)).summable_iff.mpr hs_ab_base).congr fun n => by
      change laplaceDensity r (t - ((n + 1 : ℤ) : ℝ) + 1 / 2) *
          (siteANum U (xOf (n + 1)) l - siteBNum U (xOf (n + 1)) l) =
        laplaceDensity r (t - (n : ℝ) - 1 / 2) *
          (siteANum U (xOf (n + 1)) l - siteBNum U (xOf (n + 1)) l)
      push_cast
      rw [show t - ((n : ℝ) + 1) + 1 / 2 = t - (n : ℝ) - 1 / 2 by ring]
  rw [Summable.tsum_add hs_ab0 hs_ab1]
  have hreidx_ab :
      (∑' n : ℤ, laplaceDensity r (t - (n : ℝ) - 1 / 2) *
        (siteANum U (xOf (n + 1)) l - siteBNum U (xOf (n + 1)) l)) =
      ∑' k : ℤ, laplaceDensity r (t - (k : ℝ) + 1 / 2) *
        (siteANum U (xOf k) l - siteBNum U (xOf k) l) := by
    symm
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun n => ?_
    change laplaceDensity r (t - ((n + 1 : ℤ) : ℝ) + 1 / 2) *
        (siteANum U (xOf (n + 1)) l - siteBNum U (xOf (n + 1)) l) =
      laplaceDensity r (t - (n : ℝ) - 1 / 2) *
        (siteANum U (xOf (n + 1)) l - siteBNum U (xOf (n + 1)) l)
    push_cast
    rw [show t - ((n : ℝ) + 1) + 1 / 2 = t - (n : ℝ) - 1 / 2 by ring]
  rw [hreidx_ab, ← Summable.tsum_add hs_ab0 hs_ab_base]
  refine tsum_congr fun n => ?_
  unfold laplaceGPlus laplaceGMinus
  ring

/-- **Exact Radial / Opposite-End Derivative Identity for `smoothedU2`**:
Along every coordinate axis `l : Fin 4`, `∂_l smoothedU2(r, z) = 2 * smoothedHalfDeriv(r, l, z)`. -/
theorem hasDerivAt_smoothedU2_axis {U : LinkField (SUN 2)} (hstat : IsStationaryWilsonZ4 U)
    {δ : ℝ} (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ) (hδ_lt : δ < 1)
    {r : ℝ} (hr : 0 < r) (l : Fin 4) (y₀ y₁ y₂ t : ℝ) :
    HasDerivAt (fun s : ℝ => smoothedU2 U r (insCoord4 l s y₀ y₁ y₂))
      (2 * smoothedHalfDeriv U r l (insCoord4 l t y₀ y₁ y₂)) t := by
  have hd_raw := hasDerivAt_smoothedU2_raw hstat.1 hr l y₀ y₁ y₂ t
  let z₀ : Pt4 := insCoord4 l t y₀ y₁ y₂
  let g' (x : SiteZ4) : ℝ :=
    laplaceBox3D r l x (insCoord4 l 0 y₀ y₁ y₂) *
      (laplaceDensity r (t - (x l : ℝ) + 1 / 2) -
        laplaceDensity r (t - (x l : ℝ) - 1 / 2)) * siteH2 U x
  let hterm (x : SiteZ4) : ℝ :=
    laplaceBox3D r l x z₀ *
      (laplaceGPlus r (z₀ l - (x l : ℝ)) * siteANum U x l +
        laplaceGMinus r (z₀ l - (x l : ℝ)) * siteBNum U x l)
  have hg'_bd : ∀ x : SiteZ4, ‖g' x‖ ≤ r * siteH2 U x := fun x => by
    have hdens_le : ∀ u : ℝ, |laplaceDensity r u| ≤ r / 2 := fun u => by
      rw [abs_of_pos (laplaceDensity_pos hr u)]; unfold laplaceDensity
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg u]))
    dsimp only [g']
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (laplaceBox3D_nonneg hr l x _),
        abs_of_nonneg (siteH2_nonneg U x)]
    have hdiff : |laplaceDensity r (t - (x l : ℝ) + 1 / 2) -
        laplaceDensity r (t - (x l : ℝ) - 1 / 2)| ≤ r := by
      linarith [abs_sub (laplaceDensity r (t - (x l : ℝ) + 1 / 2))
                  (laplaceDensity r (t - (x l : ℝ) - 1 / 2)),
                hdens_le (t - (x l : ℝ) + 1 / 2), hdens_le (t - (x l : ℝ) - 1 / 2)]
    calc laplaceBox3D r l x (insCoord4 l 0 y₀ y₁ y₂) *
            |laplaceDensity r (t - (x l : ℝ) + 1 / 2) -
              laplaceDensity r (t - (x l : ℝ) - 1 / 2)| * siteH2 U x
        ≤ (1 * r) * siteH2 U x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (laplaceBox3D_le_one hr l x _) hdiff (abs_nonneg _) zero_le_one)
            (siteH2_nonneg U x)
      _ = r * siteH2 U x := by ring
  have hhterm_bd : ∀ x : SiteZ4,
      ‖hterm x‖ ≤ Real.exp r * |siteANum U x l| + (r / 2) * |siteBNum U x l| := fun x => by
    dsimp only [hterm]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (laplaceBox3D_nonneg hr l x z₀)]
    have hGp : |laplaceGPlus r (z₀ l - (x l : ℝ))| ≤ Real.exp r := by
      rw [abs_of_pos (laplaceGPlus_pos hr _)]
      exact le_trans (laplaceGPlus_le hr _)
        (mul_le_of_le_one_right (by positivity) (laplaceBox1D_le_one hr _))
    have hGm : |laplaceGMinus r (z₀ l - (x l : ℝ))| ≤ r / 2 :=
      le_trans (abs_laplaceGMinus_le hr _)
        (mul_le_of_le_one_right (by positivity) (laplaceBox1D_le_one hr _))
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) (laplaceBox3D_le_one hr l x z₀)) ?_
    calc |laplaceGPlus r (z₀ l - (x l : ℝ)) * siteANum U x l +
            laplaceGMinus r (z₀ l - (x l : ℝ)) * siteBNum U x l|
        ≤ |laplaceGPlus r (z₀ l - (x l : ℝ))| * |siteANum U x l| +
            |laplaceGMinus r (z₀ l - (x l : ℝ))| * |siteBNum U x l| := by
          simpa only [abs_mul] using
            abs_add_le (laplaceGPlus r (z₀ l - (x l : ℝ)) * siteANum U x l)
              (laplaceGMinus r (z₀ l - (x l : ℝ)) * siteBNum U x l)
      _ ≤ Real.exp r * |siteANum U x l| + (r / 2) * |siteBNum U x l| :=
          add_le_add (mul_le_mul_of_nonneg_right hGp (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hGm (abs_nonneg _))
  suffices hsum_eq : (∑' x : SiteZ4, g' x) = 2 * ∑' x : SiteZ4, hterm x by
    have hgoal : 2 * smoothedHalfDeriv U r l (insCoord4 l t y₀ y₁ y₂) = 2 * ∑' x : SiteZ4, hterm x := rfl
    rw [hgoal, ← hsum_eq]
    exact hd_raw
  obtain ⟨hsA, hsB⟩ := summable_abs_siteANum_add_siteBNum hstat hδ hδ_lt l
  have hg'_sum : Summable g' :=
    Summable.of_norm_bounded ((summable_siteH2 hstat.1).mul_left r) hg'_bd
  have hhalf_sum : Summable hterm :=
    Summable.of_norm_bounded ((hsA.mul_left (Real.exp r)).add (hsB.mul_left (r / 2))) hhterm_bd
  have hprod_lhs : Summable (fun p : (ℤ × ℤ × ℤ) × ℤ => g' (siteSplitEquiv l p)) :=
    ((siteSplitEquiv l).summable_iff.mpr hg'_sum).congr fun _ => rfl
  have hprod_rhs : Summable (fun p : (ℤ × ℤ × ℤ) × ℤ => 2 * hterm (siteSplitEquiv l p)) :=
    (((siteSplitEquiv l).summable_iff.mpr hhalf_sum).congr fun _ => rfl).mul_left 2
  have hH2_m : ∀ m : ℤ × ℤ × ℤ, Summable (fun n : ℤ => siteH2 U (siteSplitEquiv l (m, n))) :=
    (summable_prod_of_nonneg (fun p => siteH2_nonneg U (siteSplitEquiv l p))).mp
      (((siteSplitEquiv l).summable_iff.mpr (summable_siteH2 hstat.1)).congr fun _ => rfl) |>.1
  have hA_m : ∀ m : ℤ × ℤ × ℤ, Summable (fun n : ℤ => |siteANum U (siteSplitEquiv l (m, n)) l|) :=
    (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp
      (((siteSplitEquiv l).summable_iff.mpr hsA).congr fun _ => rfl) |>.1
  have hB_m : ∀ m : ℤ × ℤ × ℤ, Summable (fun n : ℤ => |siteBNum U (siteSplitEquiv l (m, n)) l|) :=
    (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp
      (((siteSplitEquiv l).summable_iff.mpr hsB).congr fun _ => rfl) |>.1
  have hfib_l : ∀ m : ℤ × ℤ × ℤ, Summable (fun n : ℤ => g' (siteSplitEquiv l (m, n))) :=
    fun m => Summable.of_norm_bounded ((hH2_m m).mul_left r) fun n => hg'_bd (siteSplitEquiv l (m, n))
  have hfib_r : ∀ m : ℤ × ℤ × ℤ, Summable (fun n : ℤ => 2 * hterm (siteSplitEquiv l (m, n))) :=
    fun m => (Summable.of_norm_bounded
      (((hA_m m).mul_left (Real.exp r)).add ((hB_m m).mul_left (r / 2)))
      fun n => hhterm_bd (siteSplitEquiv l (m, n))).mul_left 2
  rw [← (siteSplitEquiv l).tsum_eq g', ← (siteSplitEquiv l).tsum_eq hterm, ← tsum_mul_left,
      hprod_lhs.tsum_prod' hfib_l, hprod_rhs.tsum_prod' hfib_r]
  refine tsum_congr fun m => ?_
  rcases m with ⟨m₀, m₁, m₂⟩
  let w3 : ℝ := laplaceBox1D r (y₀ - (m₀ : ℝ)) * laplaceBox1D r (y₁ - (m₁ : ℝ)) *
    laplaceBox1D r (y₂ - (m₂ : ℝ))
  have hpull_l : (∑' n : ℤ, g' (siteSplitEquiv l ((m₀, m₁, m₂), n))) =
      w3 * ∑' n : ℤ,
        (laplaceDensity r (t - (n : ℝ) + 1 / 2) - laplaceDensity r (t - (n : ℝ) - 1 / 2)) *
          siteH2 U (insInt4 l n m₀ m₁ m₂) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    dsimp only [g']
    change laplaceBox3D r l (insInt4 l n m₀ m₁ m₂) (insCoord4 l 0 y₀ y₁ y₂) *
      (laplaceDensity r (t - ((insInt4 l n m₀ m₁ m₂ l : ℤ) : ℝ) + 1 / 2) -
        laplaceDensity r (t - ((insInt4 l n m₀ m₁ m₂ l : ℤ) : ℝ) - 1 / 2)) *
      siteH2 U (insInt4 l n m₀ m₁ m₂) = _
    rw [laplaceBox3D_ins, insInt4_self]; ring
  have hpull_r : (∑' n : ℤ, 2 * hterm (siteSplitEquiv l ((m₀, m₁, m₂), n))) =
      w3 * ∑' n : ℤ,
        2 * (laplaceGPlus r (t - (n : ℝ)) * siteANum U (insInt4 l n m₀ m₁ m₂) l +
          laplaceGMinus r (t - (n : ℝ)) * siteBNum U (insInt4 l n m₀ m₁ m₂) l) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    dsimp only [hterm, z₀]
    change 2 * (laplaceBox3D r l (insInt4 l n m₀ m₁ m₂) (insCoord4 l t y₀ y₁ y₂) *
      (laplaceGPlus r (insCoord4 l t y₀ y₁ y₂ l - ((insInt4 l n m₀ m₁ m₂ l : ℤ) : ℝ)) *
          siteANum U (insInt4 l n m₀ m₁ m₂) l +
        laplaceGMinus r (insCoord4 l t y₀ y₁ y₂ l - ((insInt4 l n m₀ m₁ m₂ l : ℤ) : ℝ)) *
          siteBNum U (insInt4 l n m₀ m₁ m₂) l)) = _
    rw [laplaceBox3D_ins, insCoord4_self, insInt4_self]; ring
  rw [hpull_l, hpull_r]
  congr 1
  exact tsum_laplaceDensity_diff_fiber_eq U hδ hδ_lt hr l m₀ m₁ m₂ t
    ((hH2_m (m₀, m₁, m₂)).congr fun _ => rfl)
    ((hA_m (m₀, m₁, m₂)).congr fun _ => rfl)
    ((hB_m (m₀, m₁, m₂)).congr fun _ => rfl)

/-- Regularized smoothed RMS curvature `a(z) := √(smoothedU2 U r z + ε²) ≥ ε > 0`. -/
noncomputable def regRMS (U : LinkField (SUN 2)) (r ε : ℝ) (z : Pt4) : ℝ :=
  Real.sqrt (smoothedU2 U r z + ε ^ 2)

/-- Axis-`l` partial derivative of `regRMS U r ε`. -/
noncomputable def regRMSDeriv (U : LinkField (SUN 2)) (r ε : ℝ) (l : Fin 4) (z : Pt4) : ℝ :=
  smoothedHalfDeriv U r l z / regRMS U r ε z

theorem regRMS_ge {U : LinkField (SUN 2)} {r ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε) (z : Pt4) :
    ε ≤ regRMS U r ε z := by
  unfold regRMS
  conv_lhs => rw [← Real.sqrt_sq hε]
  exact Real.sqrt_le_sqrt (by linarith [smoothedU2_nonneg (U := U) hr z])

theorem regRMS_pos {U : LinkField (SUN 2)} {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (z : Pt4) :
    0 < regRMS U r ε z :=
  lt_of_lt_of_le hε (regRMS_ge hr (le_of_lt hε) z)

theorem regRMS_sq {U : LinkField (SUN 2)} {r : ℝ} (hr : 0 < r) (ε : ℝ) (z : Pt4) :
    regRMS U r ε z ^ 2 = smoothedU2 U r z + ε ^ 2 :=
  Real.sq_sqrt (add_nonneg (smoothedU2_nonneg hr z) (sq_nonneg ε))

theorem regRMS_sub_le_sqrt {U : LinkField (SUN 2)} {r ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε) (z : Pt4) :
    regRMS U r ε z - ε ≤ Real.sqrt (smoothedU2 U r z) := by
  have hle : smoothedU2 U r z + ε ^ 2 ≤ (Real.sqrt (smoothedU2 U r z) + ε) ^ 2 := by
    rw [add_sq, Real.sq_sqrt (smoothedU2_nonneg hr z)]
    have hnn : 0 ≤ 2 * Real.sqrt (smoothedU2 U r z) * ε := by positivity
    linarith only [hnn]
  have hrt := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_sq (by positivity)] at hrt
  unfold regRMS; linarith only [hrt]

theorem continuous_regRMS {U : LinkField (SUN 2)} (hfin : HasFiniteWilsonActionZ4 U)
    {r : ℝ} (hr : 0 < r) (ε : ℝ) :
    Continuous (regRMS U r ε) :=
  Real.continuous_sqrt.comp ((continuous_smoothedU2 hfin hr).add continuous_const)

theorem continuous_regRMSDeriv {U : LinkField (SUN 2)} (hstat : IsStationaryWilsonZ4 U)
    {δ : ℝ} (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ) (hδ_lt : δ < 1)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (l : Fin 4) :
    Continuous (regRMSDeriv U r ε l) :=
  (continuous_smoothedHalfDeriv hstat hδ hδ_lt hr l).div
    (continuous_regRMS hstat.1 hr ε)
    fun z => ne_of_gt (regRMS_pos hr hε z)

theorem hasDerivAt_regRMS_axis {U : LinkField (SUN 2)} (hstat : IsStationaryWilsonZ4 U)
    {δ : ℝ} (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ) (hδ_lt : δ < 1)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (l : Fin 4) (y₀ y₁ y₂ t : ℝ) :
    HasDerivAt (fun s : ℝ => regRMS U r ε (insCoord4 l s y₀ y₁ y₂))
      (regRMSDeriv U r ε l (insCoord4 l t y₀ y₁ y₂)) t := by
  have hd_u := (hasDerivAt_smoothedU2_axis hstat hδ hδ_lt hr l y₀ y₁ y₂ t).add_const (ε ^ 2)
  have hpos : 0 < smoothedU2 U r (insCoord4 l t y₀ y₁ y₂) + ε ^ 2 :=
    add_pos_of_nonneg_of_pos (smoothedU2_nonneg hr _) (pow_pos hε 2)
  have hd_sq := hd_u.sqrt (ne_of_gt hpos)
  unfold regRMSDeriv regRMS
  convert hd_sq using 1
  have hne : Real.sqrt (smoothedU2 U r (insCoord4 l t y₀ y₁ y₂) + ε ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hpos)
  field_simp [hne]

/-- **Pointwise Gradient Dominance for `regRMS` (Arbitrary `r > 0`, All Chiralities)**:
`∑_{l=0}^3 (∂_l regRMS(r, ε, z))² ≤ e^r * (e^r * a_M + r / 2)² * smoothedSiteD(r, z)`. -/
theorem sum_regRMSDeriv_sq_pt_le {U : LinkField (SUN 2)} (hstat : IsStationaryWilsonZ4 U)
    {δ : ℝ} (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ) (hδ_lt : δ < 1)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (z : Pt4) :
    let a_M := Real.sqrt ((2 + Real.sqrt (2 * δ)) / 3) + δ / (1 - δ)
    (∑ l : Fin 4, regRMSDeriv U r ε l z ^ 2) ≤
      Real.exp r * (Real.exp r * a_M + r / 2) ^ 2 * smoothedSiteD U r z := by
  intro a_M
  have hδ0 : 0 ≤ δ := le_trans (plaquetteDefectZ4_nonneg (by decide) U
    (mkPlaq originSiteZ4 0 1 (by decide))) (hδ _)
  have haM_nn : 0 ≤ a_M := by
    have h1m : 0 < 1 - δ := sub_pos.mpr hδ_lt
    dsimp only [a_M]; positivity
  let v (l : Fin 4) : ℝ := smoothedHalfDeriv U r l z
  let V : ℝ := Real.sqrt (∑ l : Fin 4, v l ^ 2)
  have hV_nn : 0 ≤ V := Real.sqrt_nonneg _
  have hV_sq : V ^ 2 = ∑ l : Fin 4, v l ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- Bound `V ^ 2 = ∑ l, v l * v l` by pushing `∑ l` inside `∑' x`:
  have hs_l : ∀ l : Fin 4, Summable (fun x : SiteZ4 =>
      v l * (laplaceBox3D r l x z *
        (laplaceGPlus r (z l - (x l : ℝ)) * siteANum U x l +
          laplaceGMinus r (z l - (x l : ℝ)) * siteBNum U x l))) := fun l => by
    obtain ⟨hsA, hsB⟩ := summable_abs_siteANum_add_siteBNum hstat hδ hδ_lt l
    refine (Summable.of_norm_bounded
      ((hsA.mul_left (Real.exp r)).add (hsB.mul_left (r / 2))) fun x => ?_).mul_left (v l)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (laplaceBox3D_nonneg hr l x z)]
    have hGp : |laplaceGPlus r (z l - (x l : ℝ))| ≤ Real.exp r := by
      rw [abs_of_pos (laplaceGPlus_pos hr _)]
      exact le_trans (laplaceGPlus_le hr _)
        (mul_le_of_le_one_right (by positivity) (laplaceBox1D_le_one hr _))
    have hGm : |laplaceGMinus r (z l - (x l : ℝ))| ≤ r / 2 :=
      le_trans (abs_laplaceGMinus_le hr _)
        (mul_le_of_le_one_right (by positivity) (laplaceBox1D_le_one hr _))
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (laplaceBox3D_le_one hr l x z)) (by
      calc |laplaceGPlus r (z l - (x l : ℝ)) * siteANum U x l +
              laplaceGMinus r (z l - (x l : ℝ)) * siteBNum U x l|
          ≤ |laplaceGPlus r (z l - (x l : ℝ))| * |siteANum U x l| +
              |laplaceGMinus r (z l - (x l : ℝ))| * |siteBNum U x l| := by
            simpa only [abs_mul] using
              abs_add_le (laplaceGPlus r (z l - (x l : ℝ)) * siteANum U x l)
                (laplaceGMinus r (z l - (x l : ℝ)) * siteBNum U x l)
        _ ≤ Real.exp r * |siteANum U x l| + (r / 2) * |siteBNum U x l| :=
            add_le_add (mul_le_mul_of_nonneg_right hGp (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hGm (abs_nonneg _)))
  have hV2_sum : V ^ 2 = ∑' x : SiteZ4, ∑ l : Fin 4,
      v l * (laplaceBox3D r l x z *
        (laplaceGPlus r (z l - (x l : ℝ)) * siteANum U x l +
          laplaceGMinus r (z l - (x l : ℝ)) * siteBNum U x l)) := by
    rw [hV_sq, Summable.tsum_finsetSum fun l _ => hs_l l]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [tsum_mul_left, sq]; rfl
  -- Pointwise bound at each site `x : SiteZ4`:
  have hpt_x : ∀ x : SiteZ4,
      (∑ l : Fin 4, v l * (laplaceBox3D r l x z *
        (laplaceGPlus r (z l - (x l : ℝ)) * siteANum U x l +
          laplaceGMinus r (z l - (x l : ℝ)) * siteBNum U x l))) ≤
      V * (Real.exp r * a_M + r / 2) *
        (laplaceBox4D r x z * siteH U x * Real.sqrt (siteDStar U x)) := fun x => by
    have hstep1 :
        (∑ l : Fin 4, v l * (laplaceBox3D r l x z *
          (laplaceGPlus r (z l - (x l : ℝ)) * siteANum U x l +
            laplaceGMinus r (z l - (x l : ℝ)) * siteBNum U x l))) ≤
        laplaceBox4D r x z *
          (Real.exp r * (∑ l : Fin 4, |v l| * |siteANum U x l|) +
            (r / 2) * (∑ l : Fin 4, |v l| * |siteBNum U x l|)) := by
      have hl : ∀ l : Fin 4,
          v l * (laplaceBox3D r l x z *
            (laplaceGPlus r (z l - (x l : ℝ)) * siteANum U x l +
              laplaceGMinus r (z l - (x l : ℝ)) * siteBNum U x l)) ≤
          laplaceBox4D r x z *
            (Real.exp r * (|v l| * |siteANum U x l|) +
              (r / 2) * (|v l| * |siteBNum U x l|)) := fun l => by
        refine le_trans (le_abs_self _) ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (laplaceBox3D_nonneg hr l x z)]
        have htri : |laplaceGPlus r (z l - (x l : ℝ)) * siteANum U x l +
            laplaceGMinus r (z l - (x l : ℝ)) * siteBNum U x l| ≤
            Real.exp r * laplaceBox1D r (z l - (x l : ℝ)) * |siteANum U x l| +
              (r / 2) * laplaceBox1D r (z l - (x l : ℝ)) * |siteBNum U x l| := by
          calc |laplaceGPlus r (z l - (x l : ℝ)) * siteANum U x l +
                  laplaceGMinus r (z l - (x l : ℝ)) * siteBNum U x l|
              ≤ |laplaceGPlus r (z l - (x l : ℝ))| * |siteANum U x l| +
                  |laplaceGMinus r (z l - (x l : ℝ))| * |siteBNum U x l| := by
                simpa only [abs_mul] using
                  abs_add_le (laplaceGPlus r (z l - (x l : ℝ)) * siteANum U x l)
                    (laplaceGMinus r (z l - (x l : ℝ)) * siteBNum U x l)
            _ ≤ Real.exp r * laplaceBox1D r (z l - (x l : ℝ)) * |siteANum U x l| +
                  (r / 2) * laplaceBox1D r (z l - (x l : ℝ)) * |siteBNum U x l| :=
                add_le_add
                  (mul_le_mul_of_nonneg_right
                    (by rw [abs_of_pos (laplaceGPlus_pos hr _)]; exact laplaceGPlus_le hr _)
                    (abs_nonneg _))
                  (mul_le_mul_of_nonneg_right (abs_laplaceGMinus_le hr _) (abs_nonneg _))
        have hm := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htri (laplaceBox3D_nonneg hr l x z)) (abs_nonneg (v l))
        refine le_trans hm (le_of_eq ?_)
        rw [laplaceBox4D_eq_mul_erase r l x z]; ring
      refine le_trans (Finset.sum_le_sum fun l _ => hl l) (le_of_eq ?_)
      simp only [Fin.sum_univ_four]; ring
    have hcsA : (∑ l : Fin 4, |v l| * |siteANum U x l|) ≤
        V * (a_M * siteH U x * Real.sqrt (siteDStar U x)) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
        (fun l => |v l|) (fun l => |siteANum U x l|)
      simp_rw [sq_abs] at h1
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_left
        (sum_siteANum_sq_le hstat hδ hδ_lt x) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hrhs_sq : (V * (a_M * siteH U x * Real.sqrt (siteDStar U x))) ^ 2 =
          (∑ l : Fin 4, v l ^ 2) * (a_M ^ 2 * siteH2 U x * siteDStar U x) := by
        calc (V * (a_M * siteH U x * Real.sqrt (siteDStar U x))) ^ 2
            = V ^ 2 * (a_M ^ 2 * siteH U x ^ 2 * Real.sqrt (siteDStar U x) ^ 2) := by ring
          _ = (∑ l : Fin 4, v l ^ 2) * (a_M ^ 2 * siteH2 U x * siteDStar U x) := by
              rw [hV_sq, siteH_sq, Real.sq_sqrt (siteDStar_nonneg U x)]
      rw [← hrhs_sq] at h2
      have hnn_r : 0 ≤ V * (a_M * siteH U x * Real.sqrt (siteDStar U x)) :=
        mul_nonneg hV_nn (mul_nonneg (mul_nonneg haM_nn (siteH_nonneg U x)) (Real.sqrt_nonneg _))
      nlinarith [Finset.sum_nonneg fun l (_ : l ∈ (Finset.univ : Finset (Fin 4))) =>
        mul_nonneg (abs_nonneg (v l)) (abs_nonneg (siteANum U x l))]
    have hcsB : (∑ l : Fin 4, |v l| * |siteBNum U x l|) ≤
        V * (siteH U x * Real.sqrt (siteDStar U x)) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
        (fun l => |v l|) (fun l => |siteBNum U x l|)
      simp_rw [sq_abs] at h1
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_left
        (sum_siteBNum_sq_le U x) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hrhs_sq : (V * (siteH U x * Real.sqrt (siteDStar U x))) ^ 2 =
          (∑ l : Fin 4, v l ^ 2) * (siteH2 U x * siteDStar U x) := by
        calc (V * (siteH U x * Real.sqrt (siteDStar U x))) ^ 2
            = V ^ 2 * (siteH U x ^ 2 * Real.sqrt (siteDStar U x) ^ 2) := by ring
          _ = (∑ l : Fin 4, v l ^ 2) * (siteH2 U x * siteDStar U x) := by
              rw [hV_sq, siteH_sq, Real.sq_sqrt (siteDStar_nonneg U x)]
      rw [← hrhs_sq] at h2
      have hnn_r : 0 ≤ V * (siteH U x * Real.sqrt (siteDStar U x)) :=
        mul_nonneg hV_nn (mul_nonneg (siteH_nonneg U x) (Real.sqrt_nonneg _))
      nlinarith [Finset.sum_nonneg fun l (_ : l ∈ (Finset.univ : Finset (Fin 4))) =>
        mul_nonneg (abs_nonneg (v l)) (abs_nonneg (siteBNum U x l))]
    have hcomb := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hcsA (Real.exp_nonneg r))
        (mul_le_mul_of_nonneg_left hcsB (div_nonneg (le_of_lt hr) zero_le_two)))
      (laplaceBox4D_nonneg hr x z)
    refine le_trans hstep1 (le_trans hcomb (le_of_eq ?_))
    ring
  -- Summability and infinite Cauchy–Schwarz for `W_r(x, z) * siteH U x * √(siteDStar U x)`:
  have hDStar_le := tsum_weighted_siteDStar_le U
    (fun x => laplaceBox4D r x z) (fun x => laplaceBox4D_nonneg hr x z)
    (Real.one_le_exp (le_of_lt hr))
    (fun y d => laplaceBox4D_step_le hr y d z)
    (summable_smoothedSiteD_term hstat hδ hr z)
  have hs_hd : Summable (fun x : SiteZ4 =>
      laplaceBox4D r x z * siteH U x * Real.sqrt (siteDStar U x)) := by
    refine Summable.of_nonneg_of_le
      (fun x => mul_nonneg (mul_nonneg (laplaceBox4D_nonneg hr x z) (siteH_nonneg U x))
        (Real.sqrt_nonneg _))
      (fun x => ?_)
      (((summable_smoothedU2_term hstat.1 hr z).add hDStar_le.1).mul_left (1 / 2))
    have hsq : 0 ≤ (siteH U x - Real.sqrt (siteDStar U x)) ^ 2 := sq_nonneg _
    have hexp : (siteH U x - Real.sqrt (siteDStar U x)) ^ 2 =
        siteH2 U x + siteDStar U x - 2 * (siteH U x * Real.sqrt (siteDStar U x)) := by
      rw [sub_sq, siteH_sq, Real.sq_sqrt (siteDStar_nonneg U x)]; ring
    have hm := mul_le_mul_of_nonneg_left
      (show siteH U x * Real.sqrt (siteDStar U x) ≤ (1 / 2 : ℝ) * (siteH2 U x + siteDStar U x) by
        linarith only [hsq, hexp])
      (laplaceBox4D_nonneg hr x z)
    linarith only [hm]
  have hcs_inf :
      (∑' x : SiteZ4, laplaceBox4D r x z * siteH U x * Real.sqrt (siteDStar U x)) ≤
      Real.sqrt (smoothedU2 U r z) * Real.sqrt (∑' x : SiteZ4, laplaceBox4D r x z * siteDStar U x) := by
    refine hs_hd.tsum_le_of_sum_le fun F => ?_
    let f₁ (x : SiteZ4) : ℝ := Real.sqrt (laplaceBox4D r x z) * siteH U x
    let f₂ (x : SiteZ4) : ℝ := Real.sqrt (laplaceBox4D r x z) * Real.sqrt (siteDStar U x)
    have hf_eq : ∀ x : SiteZ4,
        laplaceBox4D r x z * siteH U x * Real.sqrt (siteDStar U x) = f₁ x * f₂ x := fun x => by
      dsimp only [f₁, f₂]
      calc laplaceBox4D r x z * siteH U x * Real.sqrt (siteDStar U x)
          = Real.sqrt (laplaceBox4D r x z) ^ 2 * siteH U x * Real.sqrt (siteDStar U x) := by
              rw [Real.sq_sqrt (laplaceBox4D_nonneg hr x z)]
        _ = (Real.sqrt (laplaceBox4D r x z) * siteH U x) *
              (Real.sqrt (laplaceBox4D r x z) * Real.sqrt (siteDStar U x)) := by ring
    simp_rw [hf_eq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq F f₁ f₂
    have hle1 : ∑ x ∈ F, f₁ x ^ 2 ≤ smoothedU2 U r z := by
      have heq1 : ∀ x, f₁ x ^ 2 = laplaceBox4D r x z * siteH2 U x := fun x => by
        dsimp only [f₁]; rw [mul_pow, Real.sq_sqrt (laplaceBox4D_nonneg hr x z), siteH_sq]
      simp_rw [heq1]
      exact Summable.sum_le_tsum F
        (fun x _ => mul_nonneg (laplaceBox4D_nonneg hr x z) (siteH2_nonneg U x))
        (summable_smoothedU2_term hstat.1 hr z)
    have hle2 : ∑ x ∈ F, f₂ x ^ 2 ≤ ∑' x : SiteZ4, laplaceBox4D r x z * siteDStar U x := by
      have heq2 : ∀ x, f₂ x ^ 2 = laplaceBox4D r x z * siteDStar U x := fun x => by
        dsimp only [f₂]
        rw [mul_pow, Real.sq_sqrt (laplaceBox4D_nonneg hr x z), Real.sq_sqrt (siteDStar_nonneg U x)]
      simp_rw [heq2]
      exact Summable.sum_le_tsum F
        (fun x _ => mul_nonneg (laplaceBox4D_nonneg hr x z) (siteDStar_nonneg U x))
        hDStar_le.1
    have hcomb := le_trans hcs (mul_le_mul hle1 hle2
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (smoothedU2_nonneg hr z))
    have hrhs_sq : (Real.sqrt (smoothedU2 U r z) *
        Real.sqrt (∑' x : SiteZ4, laplaceBox4D r x z * siteDStar U x)) ^ 2 =
        smoothedU2 U r z * (∑' x : SiteZ4, laplaceBox4D r x z * siteDStar U x) := by
      rw [mul_pow, Real.sq_sqrt (smoothedU2_nonneg hr z),
          Real.sq_sqrt (tsum_nonneg fun x => mul_nonneg (laplaceBox4D_nonneg hr x z) (siteDStar_nonneg U x))]
    rw [← hrhs_sq] at hcomb
    have hnn_l : 0 ≤ ∑ x ∈ F, f₁ x * f₂ x :=
      Finset.sum_nonneg fun x _ => mul_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (siteH_nonneg U x))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hnn_r : 0 ≤ Real.sqrt (smoothedU2 U r z) *
        Real.sqrt (∑' x : SiteZ4, laplaceBox4D r x z * siteDStar U x) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hV2_le1 : V ^ 2 ≤
      V * ((Real.exp r * a_M + r / 2) *
        Real.sqrt (smoothedU2 U r z) *
        Real.sqrt (∑' x : SiteZ4, laplaceBox4D r x z * siteDStar U x)) := by
    rw [hV2_sum]
    refine le_trans (Summable.tsum_le_tsum hpt_x
      (summable_sum fun l _ => hs_l l)
      (hs_hd.mul_left (V * (Real.exp r * a_M + r / 2)))) ?_
    rw [tsum_mul_left]
    have hm := mul_le_mul_of_nonneg_left hcs_inf
      (mul_nonneg hV_nn (by positivity : 0 ≤ Real.exp r * a_M + r / 2))
    linarith only [hm]
  have hV_le : V ≤ (Real.exp r * a_M + r / 2) *
      Real.sqrt (smoothedU2 U r z) *
      Real.sqrt (∑' x : SiteZ4, laplaceBox4D r x z * siteDStar U x) := by
    by_cases hV0 : V = 0
    · rw [hV0]; positivity
    · have hVp : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
      rw [sq] at hV2_le1
      exact le_of_mul_le_mul_left hV2_le1 hVp
  have hV2_le2 : V ^ 2 ≤
      (Real.exp r * a_M + r / 2) ^ 2 * smoothedU2 U r z *
        (Real.exp r * smoothedSiteD U r z) := by
    have hsq := pow_le_pow_left₀ hV_nn hV_le 2
    have hrhs_eq : ((Real.exp r * a_M + r / 2) *
        Real.sqrt (smoothedU2 U r z) *
        Real.sqrt (∑' x : SiteZ4, laplaceBox4D r x z * siteDStar U x)) ^ 2 =
        (Real.exp r * a_M + r / 2) ^ 2 * smoothedU2 U r z *
          (∑' x : SiteZ4, laplaceBox4D r x z * siteDStar U x) := by
      calc ((Real.exp r * a_M + r / 2) * Real.sqrt (smoothedU2 U r z) *
              Real.sqrt (∑' x : SiteZ4, laplaceBox4D r x z * siteDStar U x)) ^ 2
          = (Real.exp r * a_M + r / 2) ^ 2 * Real.sqrt (smoothedU2 U r z) ^ 2 *
              Real.sqrt (∑' x : SiteZ4, laplaceBox4D r x z * siteDStar U x) ^ 2 := by ring
        _ = _ := by
            rw [Real.sq_sqrt (smoothedU2_nonneg hr z),
                Real.sq_sqrt (tsum_nonneg fun x =>
                  mul_nonneg (laplaceBox4D_nonneg hr x z) (siteDStar_nonneg U x))]
    rw [hrhs_eq] at hsq
    exact le_trans hsq (mul_le_mul_of_nonneg_left hDStar_le.2
      (mul_nonneg (sq_nonneg _) (smoothedU2_nonneg hr z)))
  -- Divide by `regRMS U r ε z ^ 2 ≥ smoothedU2 U r z`:
  have ha2_pos : 0 < regRMS U r ε z ^ 2 := pow_pos (regRMS_pos hr hε z) 2
  have hu_le_a2 : smoothedU2 U r z ≤ regRMS U r ε z ^ 2 := by
    rw [regRMS_sq hr ε z]; linarith [sq_nonneg ε]
  have hsum_div : (∑ l : Fin 4, regRMSDeriv U r ε l z ^ 2) * regRMS U r ε z ^ 2 = V ^ 2 := by
    rw [hV_sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold regRMSDeriv
    rw [div_pow, div_mul_cancel₀ _ (ne_of_gt ha2_pos)]
  have hfinal : (∑ l : Fin 4, regRMSDeriv U r ε l z ^ 2) * regRMS U r ε z ^ 2 ≤
      (Real.exp r * (Real.exp r * a_M + r / 2) ^ 2 * smoothedSiteD U r z) *
        regRMS U r ε z ^ 2 := by
    rw [hsum_div]
    refine le_trans hV2_le2 ?_
    have hm := mul_le_mul_of_nonneg_left hu_le_a2
      (mul_nonneg (mul_nonneg (Real.exp_nonneg r) (sq_nonneg (Real.exp r * a_M + r / 2)))
        (smoothedSiteD_nonneg (U := U) hr z))
    linarith only [hm]
  exact le_of_mul_le_mul_right hfinal ha2_pos

/-- **Asymptotic `L²` Gradient Dominance at `r = 4 / 5` on `[-A, A]⁴` (for Clause 2)**:
As `A → ∞`, the cross term `∫_{-A}^A G_+(4/5, t - n) G_-(4/5, t - n) / w_{4/5}(t - n) dt` vanishes
by oddness (`integral_laplaceGPlus_GMinus_div_eq_zero`), while `integral_laplaceScore_four_fifths_le`
(`513 / 500` and `127 / 1000`), `sum_siteANum_add_siteBNum_sq_le`, `sum_siteANum_sq_le`, and
`tsum_weighted_siteDStar_le` (`K = 1`) yield the asymptotic `L²` gradient bound. -/
theorem eventually_boxInt4_regRMSDeriv_four_fifths_le {U : LinkField (SUN 2)}
    (hstat : IsStationaryWilsonZ4 U)
    {δ : ℝ} (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ) (hδ_lt : δ < 1)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let a_M := Real.sqrt ((2 + Real.sqrt (2 * δ)) / 3) + δ / (1 - δ)
    let C_grad := (127 / 1000 : ℝ) / (1 - δ) ^ 2 + (899 / 1000 : ℝ) * a_M ^ 2
    ∀ᶠ A : ℝ in atTop,
      boxInt4 A (fun z => ∑ l : Fin 4, regRMSDeriv U (4 / 5) ε l z ^ 2) ≤
        C_grad * (∑' x : SiteZ4, siteD U x) + η := by
  intro a_M C_grad
  have hr : (0 : ℝ) < 4 / 5 := by norm_num
  have h1m : 0 < 1 - δ := sub_pos.mpr hδ_lt
  -- Normalized site numerators `normA` and `normB` (avoiding division by zero when `siteH U x = 0`):
  let normA (x : SiteZ4) (l : Fin 4) : ℝ :=
    if siteH U x = 0 then 0 else siteANum U x l / siteH U x
  let normB (x : SiteZ4) (l : Fin 4) : ℝ :=
    if siteH U x = 0 then 0 else siteBNum U x l / siteH U x
  have hA_eq : ∀ x l, siteANum U x l = siteH U x * normA x l := fun x l => by
    dsimp only [normA]
    split_ifs with h0
    · have hH2 : siteH2 U x = 0 := by rw [← siteH_sq, h0, zero_pow two_ne_zero]
      have hsq := sum_siteANum_add_siteBNum_sq_le U hδ hδ_lt x
      rw [hH2, mul_zero, zero_mul] at hsq
      have hsingle : siteANum U x l ^ 2 ≤
          ∑ k : Fin 4, (siteANum U x k ^ 2 + siteBNum U x k ^ 2) :=
        le_trans (le_add_of_nonneg_right (sq_nonneg _))
          (Finset.single_le_sum (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ l))
      have hA0 : siteANum U x l ^ 2 ≤ 0 := le_trans hsingle hsq
      rw [h0, zero_mul]; nlinarith [sq_nonneg (siteANum U x l)]
    · exact (mul_div_cancel₀ _ h0).symm
  have hB_eq : ∀ x l, siteBNum U x l = siteH U x * normB x l := fun x l => by
    dsimp only [normB]
    split_ifs with h0
    · have hH2 : siteH2 U x = 0 := by rw [← siteH_sq, h0, zero_pow two_ne_zero]
      have hsq := sum_siteBNum_sq_le U x
      rw [hH2, zero_mul] at hsq
      have hsingle : siteBNum U x l ^ 2 ≤ ∑ k : Fin 4, siteBNum U x k ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
      have hB0 : siteBNum U x l ^ 2 ≤ 0 := le_trans hsingle hsq
      rw [h0, zero_mul]; nlinarith [sq_nonneg (siteBNum U x l)]
    · exact (mul_div_cancel₀ _ h0).symm
  have hsum_normA : ∀ x : SiteZ4, ∑ l : Fin 4, normA x l ^ 2 ≤ a_M ^ 2 * siteDStar U x := fun x => by
    dsimp only [normA]
    split_ifs with h0
    · simp only [zero_pow two_ne_zero, Finset.sum_const_zero]
      exact mul_nonneg (sq_nonneg _) (siteDStar_nonneg U x)
    · have hH2_pos : 0 < siteH2 U x := by
        rw [← siteH_sq]; exact pow_pos (lt_of_le_of_ne (siteH_nonneg U x) (Ne.symm h0)) 2
      have hm : (∑ l : Fin 4, (siteANum U x l / siteH U x) ^ 2) * siteH2 U x ≤
          (a_M ^ 2 * siteDStar U x) * siteH2 U x := by
        rw [Finset.sum_mul]
        have heq : (∑ l : Fin 4, (siteANum U x l / siteH U x) ^ 2 * siteH2 U x) =
            ∑ l : Fin 4, siteANum U x l ^ 2 := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [div_pow, siteH_sq, div_mul_cancel₀ _ (ne_of_gt hH2_pos)]
        rw [heq]
        refine le_trans (sum_siteANum_sq_le hstat hδ hδ_lt x) (le_of_eq (by ring))
      exact le_of_mul_le_mul_right hm hH2_pos
  have hsum_normAB : ∀ x : SiteZ4,
      ∑ l : Fin 4, (normA x l ^ 2 + normB x l ^ 2) ≤
        (1 / (1 - δ) ^ 2) * siteDStar U x := fun x => by
    dsimp only [normA, normB]
    split_ifs with h0
    · simp only [zero_pow two_ne_zero, add_zero, Finset.sum_const_zero]
      exact mul_nonneg (by positivity) (siteDStar_nonneg U x)
    · have hH2_pos : 0 < siteH2 U x := by
        rw [← siteH_sq]; exact pow_pos (lt_of_le_of_ne (siteH_nonneg U x) (Ne.symm h0)) 2
      have hm : (∑ l : Fin 4, ((siteANum U x l / siteH U x) ^ 2 +
            (siteBNum U x l / siteH U x) ^ 2)) * siteH2 U x ≤
          ((1 / (1 - δ) ^ 2) * siteDStar U x) * siteH2 U x := by
        rw [Finset.sum_mul]
        have heq : (∑ l : Fin 4, ((siteANum U x l / siteH U x) ^ 2 +
              (siteBNum U x l / siteH U x) ^ 2) * siteH2 U x) =
            ∑ l : Fin 4, (siteANum U x l ^ 2 + siteBNum U x l ^ 2) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [add_mul, div_pow, div_pow, siteH_sq,
              div_mul_cancel₀ _ (ne_of_gt hH2_pos), div_mul_cancel₀ _ (ne_of_gt hH2_pos)]
        rw [heq]
        refine le_trans (sum_siteANum_add_siteBNum_sq_le U hδ hδ_lt x) (le_of_eq (by ring))
      exact le_of_mul_le_mul_right hm hH2_pos
  -- Pointwise Cauchy–Schwarz in `x : SiteZ4` for each fixed `l : Fin 4` and `z : Pt4`:
  let scoreTerm (x : SiteZ4) (l : Fin 4) (z : Pt4) : ℝ :=
    laplaceBox3D (4 / 5) l x z *
      ((laplaceGPlus (4 / 5) (z l - (x l : ℝ)) * normA x l +
        laplaceGMinus (4 / 5) (z l - (x l : ℝ)) * normB x l) ^ 2 /
        laplaceBox1D (4 / 5) (z l - (x l : ℝ)))
  have hscore_bd : ∀ (x : SiteZ4) (l : Fin 4) (z : Pt4),
      |scoreTerm x l z| ≤
        (2 * (Real.exp (4 / 5) ^ 2 + (2 / 5 : ℝ) ^ 2) / (1 - δ) ^ 2) * siteDStar U x :=
    fun x l z => by
      have hnn_st : 0 ≤ scoreTerm x l z :=
        mul_nonneg (laplaceBox3D_nonneg hr l x z)
          (div_nonneg (sq_nonneg _) (le_of_lt (laplaceBox1D_pos hr _)))
      rw [abs_of_nonneg hnn_st]
      dsimp only [scoreTerm]
      have h3 := laplaceBox3D_le_one hr l x z
      have hsq2 : (laplaceGPlus (4 / 5) (z l - (x l : ℝ)) * normA x l +
          laplaceGMinus (4 / 5) (z l - (x l : ℝ)) * normB x l) ^ 2 ≤
          2 * (laplaceGPlus (4 / 5) (z l - (x l : ℝ)) ^ 2 * normA x l ^ 2 +
            laplaceGMinus (4 / 5) (z l - (x l : ℝ)) ^ 2 * normB x l ^ 2) := by
        nlinarith [sq_nonneg (laplaceGPlus (4 / 5) (z l - (x l : ℝ)) * normA x l -
          laplaceGMinus (4 / 5) (z l - (x l : ℝ)) * normB x l)]
      have hGp2 : laplaceGPlus (4 / 5) (z l - (x l : ℝ)) ^ 2 ≤
          Real.exp (4 / 5) ^ 2 * laplaceBox1D (4 / 5) (z l - (x l : ℝ)) := by
        have h1 := pow_le_pow_left₀ (le_of_lt (laplaceGPlus_pos hr _))
          (laplaceGPlus_le hr (z l - (x l : ℝ))) 2
        rw [mul_pow] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_left
          (by
            rw [sq]
            exact mul_le_of_le_one_right (le_of_lt (laplaceBox1D_pos hr _))
              (laplaceBox1D_le_one hr _))
          (sq_nonneg _))
      have hGm2 : laplaceGMinus (4 / 5) (z l - (x l : ℝ)) ^ 2 ≤
          (2 / 5 : ℝ) ^ 2 * laplaceBox1D (4 / 5) (z l - (x l : ℝ)) := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _)
          (abs_laplaceGMinus_le hr (z l - (x l : ℝ))) 2
        rw [sq_abs, show (4 / 5 : ℝ) / 2 = 2 / 5 by norm_num, mul_pow] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_left
          (by
            rw [sq]
            exact mul_le_of_le_one_right (le_of_lt (laplaceBox1D_pos hr _))
              (laplaceBox1D_le_one hr _))
          (sq_nonneg _))
      have hw_pos := laplaceBox1D_pos hr (z l - (x l : ℝ))
      have hdiv_le : ((laplaceGPlus (4 / 5) (z l - (x l : ℝ)) * normA x l +
            laplaceGMinus (4 / 5) (z l - (x l : ℝ)) * normB x l) ^ 2 /
            laplaceBox1D (4 / 5) (z l - (x l : ℝ))) ≤
          2 * (Real.exp (4 / 5) ^ 2 * normA x l ^ 2 + (2 / 5 : ℝ) ^ 2 * normB x l ^ 2) := by
        rw [div_le_iff₀ hw_pos]
        refine le_trans hsq2 ?_
        have hm1 := mul_le_mul_of_nonneg_right hGp2 (sq_nonneg (normA x l))
        have hm2 := mul_le_mul_of_nonneg_right hGm2 (sq_nonneg (normB x l))
        have hrhs_eq :
            2 * (Real.exp (4 / 5) ^ 2 * normA x l ^ 2 + (2 / 5 : ℝ) ^ 2 * normB x l ^ 2) *
              laplaceBox1D (4 / 5) (z l - (x l : ℝ)) =
            2 * (Real.exp (4 / 5) ^ 2 * laplaceBox1D (4 / 5) (z l - (x l : ℝ)) * normA x l ^ 2 +
              (2 / 5 : ℝ) ^ 2 * laplaceBox1D (4 / 5) (z l - (x l : ℝ)) * normB x l ^ 2) := by ring
        rw [hrhs_eq]
        linarith only [hm1, hm2]
      have hab_le : normA x l ^ 2 + normB x l ^ 2 ≤ (1 / (1 - δ) ^ 2) * siteDStar U x :=
        le_trans (Finset.single_le_sum (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
          (Finset.mem_univ l)) (hsum_normAB x)
      refine le_trans (mul_le_of_le_one_left (div_nonneg (sq_nonneg _) (le_of_lt hw_pos)) h3) ?_
      refine le_trans hdiv_le ?_
      have hA_nn : 0 ≤ normA x l ^ 2 := sq_nonneg _
      have hB_nn : 0 ≤ normB x l ^ 2 := sq_nonneg _
      have he_nn : 0 ≤ Real.exp (4 / 5) ^ 2 := sq_nonneg _
      have hcomb : Real.exp (4 / 5) ^ 2 * normA x l ^ 2 + (2 / 5 : ℝ) ^ 2 * normB x l ^ 2 ≤
          (Real.exp (4 / 5) ^ 2 + (2 / 5 : ℝ) ^ 2) * (normA x l ^ 2 + normB x l ^ 2) := by
        nlinarith
      have hm := mul_le_mul_of_nonneg_left
        (le_trans hcomb (mul_le_mul_of_nonneg_left hab_le (by positivity))) (by norm_num : (0 : ℝ) ≤ 2)
      refine le_trans hm (le_of_eq ?_)
      ring
  have hscore_cont : ∀ x l, Continuous (scoreTerm x l) := fun x l =>
    (continuous_laplaceBox3D (4 / 5) l x).mul
      (((((continuous_laplaceGPlus (4 / 5)).comp ((continuous_apply l).sub continuous_const)).mul
          continuous_const).add
        (((continuous_laplaceGMinus (4 / 5)).comp ((continuous_apply l).sub continuous_const)).mul
          continuous_const)).pow 2 |>.div
        ((continuous_laplaceBox1D (4 / 5)).comp ((continuous_apply l).sub continuous_const))
        fun z => ne_of_gt (laplaceBox1D_pos hr _))
  have hs_DStar : Summable (siteDStar U) := summable_siteDStar hstat hδ
  have hderiv_pt_le : ∀ (l : Fin 4) (z : Pt4),
      regRMSDeriv U (4 / 5) ε l z ^ 2 ≤ ∑' x : SiteZ4, scoreTerm x l z := fun l z => by
    have hs_st : Summable (fun x : SiteZ4 => scoreTerm x l z) :=
      Summable.of_norm_bounded
        (hs_DStar.mul_left (2 * (Real.exp (4 / 5) ^ 2 + (2 / 5 : ℝ) ^ 2) / (1 - δ) ^ 2))
        fun x => by simpa only [Real.norm_eq_abs] using hscore_bd x l z
    obtain ⟨hsA, hsB⟩ := summable_abs_siteANum_add_siteBNum hstat hδ hδ_lt l
    have hs_half : Summable (fun x : SiteZ4 =>
        laplaceBox3D (4 / 5) l x z *
          (laplaceGPlus (4 / 5) (z l - (x l : ℝ)) * siteANum U x l +
            laplaceGMinus (4 / 5) (z l - (x l : ℝ)) * siteBNum U x l)) := by
      refine Summable.of_norm_bounded
        ((hsA.mul_left (Real.exp (4 / 5))).add (hsB.mul_left (2 / 5 : ℝ))) fun x => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (laplaceBox3D_nonneg hr l x z)]
      have hGp : |laplaceGPlus (4 / 5) (z l - (x l : ℝ))| ≤ Real.exp (4 / 5) := by
        rw [abs_of_pos (laplaceGPlus_pos hr _)]
        exact le_trans (laplaceGPlus_le hr _)
          (mul_le_of_le_one_right (by positivity) (laplaceBox1D_le_one hr _))
      have hGm : |laplaceGMinus (4 / 5) (z l - (x l : ℝ))| ≤ 2 / 5 := by
        have h1 := abs_laplaceGMinus_le hr (z l - (x l : ℝ))
        rw [show (4 / 5 : ℝ) / 2 = 2 / 5 by norm_num] at h1
        exact le_trans h1 (mul_le_of_le_one_right (by positivity) (laplaceBox1D_le_one hr _))
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (laplaceBox3D_le_one hr l x z)) (by
        calc |laplaceGPlus (4 / 5) (z l - (x l : ℝ)) * siteANum U x l +
                laplaceGMinus (4 / 5) (z l - (x l : ℝ)) * siteBNum U x l|
            ≤ |laplaceGPlus (4 / 5) (z l - (x l : ℝ))| * |siteANum U x l| +
                |laplaceGMinus (4 / 5) (z l - (x l : ℝ))| * |siteBNum U x l| := by
              simpa only [abs_mul] using
                abs_add_le (laplaceGPlus (4 / 5) (z l - (x l : ℝ)) * siteANum U x l)
                  (laplaceGMinus (4 / 5) (z l - (x l : ℝ)) * siteBNum U x l)
          _ ≤ Real.exp (4 / 5) * |siteANum U x l| + (2 / 5 : ℝ) * |siteBNum U x l| :=
              add_le_add (mul_le_mul_of_nonneg_right hGp (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hGm (abs_nonneg _)))
    -- Finite partial sums satisfy Cauchy–Schwarz, then pass to `tsum`:
    have hhalf_sq : smoothedHalfDeriv U (4 / 5) l z ^ 2 ≤
        smoothedU2 U (4 / 5) z * ∑' x : SiteZ4, scoreTerm x l z := by
      let f₁ (x : SiteZ4) : ℝ := Real.sqrt (laplaceBox4D (4 / 5) x z) * siteH U x
      let f₂ (x : SiteZ4) : ℝ :=
        Real.sqrt (laplaceBox3D (4 / 5) l x z / laplaceBox1D (4 / 5) (z l - (x l : ℝ))) *
          (laplaceGPlus (4 / 5) (z l - (x l : ℝ)) * normA x l +
            laplaceGMinus (4 / 5) (z l - (x l : ℝ)) * normB x l)
      have hterm_eq : ∀ x : SiteZ4,
          laplaceBox3D (4 / 5) l x z *
            (laplaceGPlus (4 / 5) (z l - (x l : ℝ)) * siteANum U x l +
              laplaceGMinus (4 / 5) (z l - (x l : ℝ)) * siteBNum U x l) =
          f₁ x * f₂ x := fun x => by
        dsimp only [f₁, f₂]
        rw [hA_eq x l, hB_eq x l, laplaceBox4D_eq_mul_erase (4 / 5) l x z]
        have h3_nn := laplaceBox3D_nonneg hr l x z
        have h1_pos := laplaceBox1D_pos hr (z l - (x l : ℝ))
        rw [Real.sqrt_mul h3_nn, Real.sqrt_div h3_nn]
        have h1_ne : Real.sqrt (laplaceBox1D (4 / 5) (z l - (x l : ℝ))) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr h1_pos)
        have hsq3 : Real.sqrt (laplaceBox3D (4 / 5) l x z) *
            Real.sqrt (laplaceBox3D (4 / 5) l x z) = laplaceBox3D (4 / 5) l x z :=
          Real.mul_self_sqrt h3_nn
        calc laplaceBox3D (4 / 5) l x z *
                (laplaceGPlus (4 / 5) (z l - (x l : ℝ)) * (siteH U x * normA x l) +
                  laplaceGMinus (4 / 5) (z l - (x l : ℝ)) * (siteH U x * normB x l))
            = (Real.sqrt (laplaceBox3D (4 / 5) l x z) * Real.sqrt (laplaceBox3D (4 / 5) l x z)) *
                siteH U x *
                (laplaceGPlus (4 / 5) (z l - (x l : ℝ)) * normA x l +
                  laplaceGMinus (4 / 5) (z l - (x l : ℝ)) * normB x l) := by
              rw [hsq3]; ring
          _ = _ := by field_simp [h1_ne]
      have hfin_cs : ∀ F : Finset SiteZ4,
          (∑ x ∈ F, f₁ x * f₂ x) ^ 2 ≤
            smoothedU2 U (4 / 5) z * ∑' x : SiteZ4, scoreTerm x l z := fun F => by
        refine le_trans (Finset.sum_mul_sq_le_sq_mul_sq F f₁ f₂) ?_
        have hle1 : ∑ x ∈ F, f₁ x ^ 2 ≤ smoothedU2 U (4 / 5) z := by
          have heq1 : ∀ x, f₁ x ^ 2 = laplaceBox4D (4 / 5) x z * siteH2 U x := fun x => by
            dsimp only [f₁]; rw [mul_pow, Real.sq_sqrt (laplaceBox4D_nonneg hr x z), siteH_sq]
          simp_rw [heq1]
          exact Summable.sum_le_tsum F
            (fun x _ => mul_nonneg (laplaceBox4D_nonneg hr x z) (siteH2_nonneg U x))
            (summable_smoothedU2_term hstat.1 hr z)
        have hle2 : ∑ x ∈ F, f₂ x ^ 2 ≤ ∑' x : SiteZ4, scoreTerm x l z := by
          have heq2 : ∀ x, f₂ x ^ 2 = scoreTerm x l z := fun x => by
            dsimp only [f₂, scoreTerm]
            rw [mul_pow, Real.sq_sqrt (div_nonneg (laplaceBox3D_nonneg hr l x z)
              (le_of_lt (laplaceBox1D_pos hr _)))]
            ring
          simp_rw [heq2]
          exact Summable.sum_le_tsum F
            (fun x _ => mul_nonneg (laplaceBox3D_nonneg hr l x z)
              (div_nonneg (sq_nonneg _) (le_of_lt (laplaceBox1D_pos hr _))))
            hs_st
        exact mul_le_mul hle1 hle2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (smoothedU2_nonneg hr z)
      have hlim : Tendsto (fun F : Finset SiteZ4 => (∑ x ∈ F, f₁ x * f₂ x) ^ 2) atTop
          (𝓝 (smoothedHalfDeriv U (4 / 5) l z ^ 2)) := by
        have hh : HasSum (fun x : SiteZ4 => f₁ x * f₂ x) (smoothedHalfDeriv U (4 / 5) l z) := by
          unfold smoothedHalfDeriv
          exact hs_half.hasSum.congr_fun fun x => (hterm_eq x).symm
        exact hh.pow 2
      exact le_of_tendsto hlim (Filter.Eventually.of_forall hfin_cs)
    have ha2_pos : 0 < regRMS U (4 / 5) ε z ^ 2 := pow_pos (regRMS_pos hr hε z) 2
    have hu_le : smoothedU2 U (4 / 5) z ≤ regRMS U (4 / 5) ε z ^ 2 := by
      rw [regRMS_sq hr ε z]; linarith [sq_nonneg ε]
    unfold regRMSDeriv
    rw [div_pow, div_le_iff₀ ha2_pos]
    refine le_trans hhalf_sq ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hu_le
      (tsum_nonneg fun x => mul_nonneg (laplaceBox3D_nonneg hr l x z)
        (div_nonneg (sq_nonneg _) (le_of_lt (laplaceBox1D_pos hr _))))
  -- Show the cross-term integral tends to `0` as `A → ∞` for each site `x` and axis `l`:
  let cross1D (n : ℤ) (A : ℝ) : ℝ :=
    ∫ t in (-A)..A,
      (laplaceGPlus (4 / 5) (t - (n : ℝ)) * laplaceGMinus (4 / 5) (t - (n : ℝ))) /
        laplaceBox1D (4 / 5) (t - (n : ℝ))
  have hcross1D_tendsto : ∀ n : ℤ, Tendsto (cross1D n) atTop (𝓝 0) := fun n => by
    let f : ℝ → ℝ := fun u =>
      (laplaceGPlus (4 / 5) u * laplaceGMinus (4 / 5) u) / laplaceBox1D (4 / 5) u
    have hf_cont : Continuous f :=
      ((continuous_laplaceGPlus (4 / 5)).mul (continuous_laplaceGMinus (4 / 5))).div
        (continuous_laplaceBox1D (4 / 5))
        fun u => ne_of_gt (laplaceBox1D_pos hr u)
    have hf_bd : ∀ u : ℝ, |f u| ≤ (2 / 5 : ℝ) * Real.exp (4 / 5) * laplaceBox1D (4 / 5) u := fun u => by
      dsimp only [f]
      rw [abs_div, abs_mul, abs_of_pos (laplaceGPlus_pos hr u),
          abs_of_pos (laplaceBox1D_pos hr u)]
      have hGp := laplaceGPlus_le hr u
      have hGm := abs_laplaceGMinus_le hr u
      rw [show (4 / 5 : ℝ) / 2 = 2 / 5 by norm_num] at hGm
      rw [div_le_iff₀ (laplaceBox1D_pos hr u)]
      have hm := mul_le_mul hGp hGm (abs_nonneg _)
        (mul_nonneg (Real.exp_nonneg _) (le_of_lt (laplaceBox1D_pos hr _)))
      linarith only [hm]
    -- Compare `∫_{-A - n}^{A - n} f` with `∫_{-(A - |n|)}^{A - |n|} f = 0` for `A ≥ |n|`:
    have ht_plus : Tendsto (fun A : ℝ => ∫ u in (-(A + |(n : ℝ)|))..(A + |(n : ℝ)|),
        laplaceBox1D (4 / 5) u) atTop (𝓝 1) := by
      have h0 := tendsto_integral_laplaceBox1D_shifted hr 0
      simp only [sub_zero] at h0
      exact h0.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have ht_minus : Tendsto (fun A : ℝ => ∫ u in (-(A - |(n : ℝ)|))..(A - |(n : ℝ)|),
        laplaceBox1D (4 / 5) u) atTop (𝓝 1) := by
      have h0 := tendsto_integral_laplaceBox1D_shifted hr 0
      simp only [sub_zero] at h0
      exact h0.comp (tendsto_atTop_add_const_right atTop (-|(n : ℝ)|) tendsto_id)
    have ht_diff : Tendsto (fun A : ℝ =>
        ((2 / 5 : ℝ) * Real.exp (4 / 5)) *
          ((∫ u in (-(A + |(n : ℝ)|))..(A + |(n : ℝ)|), laplaceBox1D (4 / 5) u) -
            (∫ u in (-(A - |(n : ℝ)|))..(A - |(n : ℝ)|), laplaceBox1D (4 / 5) u)))
        atTop (𝓝 0) := by
      simpa using (ht_plus.sub ht_minus).const_mul ((2 / 5 : ℝ) * Real.exp (4 / 5))
    rw [Metric.tendsto_nhds]
    intro ε₀ hε₀
    rw [Metric.tendsto_nhds] at ht_diff
    filter_upwards [eventually_ge_atTop (|(n : ℝ)| + 1), ht_diff ε₀ hε₀] with A _hA_ge hdiff_lt
    rw [Real.dist_eq, sub_zero]
    rw [Real.dist_eq, sub_zero] at hdiff_lt
    dsimp only [cross1D]
    have hchg := intervalIntegral.integral_comp_sub_right f (n : ℝ) (a := -A) (b := A)
    change |∫ t in (-A)..A, f (t - (n : ℝ))| < ε₀
    rw [hchg]
    let B₁ : ℝ := A - |(n : ℝ)|
    let B₂ : ℝ := A + |(n : ℝ)|
    have hab1 : -A - (n : ℝ) ≤ -B₁ := by
      dsimp only [B₁]; linarith [neg_abs_le (n : ℝ), le_abs_self (n : ℝ)]
    have hab3 : B₁ ≤ A - (n : ℝ) := by
      dsimp only [B₁]; linarith [neg_abs_le (n : ℝ), le_abs_self (n : ℝ)]
    have hsub1 : -B₂ ≤ -A - (n : ℝ) := by
      dsimp only [B₂]; linarith [neg_abs_le (n : ℝ), le_abs_self (n : ℝ)]
    have hsub2 : A - (n : ℝ) ≤ B₂ := by
      dsimp only [B₂]; linarith [neg_abs_le (n : ℝ), le_abs_self (n : ℝ)]
    have hsplit_f : (∫ u in (-A - (n : ℝ))..(A - (n : ℝ)), f u) =
        (∫ u in (-A - (n : ℝ))..(-B₁), f u) + (∫ u in B₁..(A - (n : ℝ)), f u) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
            (hf_cont.intervalIntegrable (-A - (n : ℝ)) (-B₁))
            (hf_cont.intervalIntegrable (-B₁) (A - (n : ℝ))),
          ← intervalIntegral.integral_add_adjacent_intervals
            (hf_cont.intervalIntegrable (-B₁) B₁)
            (hf_cont.intervalIntegrable B₁ (A - (n : ℝ)))]
      have hmid : (∫ u in (-B₁)..B₁, f u) = 0 :=
        integral_laplaceGPlus_GMinus_div_eq_zero hr B₁
      rw [hmid, zero_add]
    rw [hsplit_f]
    have hw_cont := continuous_laplaceBox1D (4 / 5)
    have hleft_le : |∫ u in (-A - (n : ℝ))..(-B₁), f u| ≤
        ((2 / 5 : ℝ) * Real.exp (4 / 5)) * ∫ u in (-B₂)..(-B₁), laplaceBox1D (4 / 5) u := by
      have h1 : |∫ u in (-A - (n : ℝ))..(-B₁), f u| ≤
          ∫ u in (-A - (n : ℝ))..(-B₁), |f u| :=
        intervalIntegral.abs_integral_le_integral_abs hab1
      have h2 : (∫ u in (-A - (n : ℝ))..(-B₁), |f u|) ≤
          ∫ u in (-A - (n : ℝ))..(-B₁), ((2 / 5 : ℝ) * Real.exp (4 / 5)) * laplaceBox1D (4 / 5) u :=
        integral_mono_on hab1 (hf_cont.abs.intervalIntegrable _ _)
          ((continuous_const.mul hw_cont).intervalIntegrable _ _) fun u _ => hf_bd u
      rw [intervalIntegral.integral_const_mul] at h2
      have h3 : (∫ u in (-A - (n : ℝ))..(-B₁), laplaceBox1D (4 / 5) u) ≤
          ∫ u in (-B₂)..(-B₁), laplaceBox1D (4 / 5) u := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
              (hw_cont.intervalIntegrable (-B₂) (-A - (n : ℝ)))
              (hw_cont.intervalIntegrable (-A - (n : ℝ)) (-B₁))]
        have hrem : 0 ≤ ∫ u in (-B₂)..(-A - (n : ℝ)), laplaceBox1D (4 / 5) u :=
          integral_nonneg hsub1 fun _ _ => le_of_lt (laplaceBox1D_pos hr _)
        linarith
      exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_left h3 (by positivity)))
    have hright_le : |∫ u in B₁..(A - (n : ℝ)), f u| ≤
        ((2 / 5 : ℝ) * Real.exp (4 / 5)) * ∫ u in B₁..B₂, laplaceBox1D (4 / 5) u := by
      have h1 : |∫ u in B₁..(A - (n : ℝ)), f u| ≤
          ∫ u in B₁..(A - (n : ℝ)), |f u| :=
        intervalIntegral.abs_integral_le_integral_abs hab3
      have h2 : (∫ u in B₁..(A - (n : ℝ)), |f u|) ≤
          ∫ u in B₁..(A - (n : ℝ)), ((2 / 5 : ℝ) * Real.exp (4 / 5)) * laplaceBox1D (4 / 5) u :=
        integral_mono_on hab3 (hf_cont.abs.intervalIntegrable _ _)
          ((continuous_const.mul hw_cont).intervalIntegrable _ _) fun u _ => hf_bd u
      rw [intervalIntegral.integral_const_mul] at h2
      have h3 : (∫ u in B₁..(A - (n : ℝ)), laplaceBox1D (4 / 5) u) ≤
          ∫ u in B₁..B₂, laplaceBox1D (4 / 5) u := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
              (hw_cont.intervalIntegrable B₁ (A - (n : ℝ)))
              (hw_cont.intervalIntegrable (A - (n : ℝ)) B₂)]
        have hrem : 0 ≤ ∫ u in (A - (n : ℝ))..B₂, laplaceBox1D (4 / 5) u :=
          integral_nonneg hsub2 fun _ _ => le_of_lt (laplaceBox1D_pos hr _)
        linarith
      exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_left h3 (by positivity)))
    have htails_eq : (∫ u in (-B₂)..(-B₁), laplaceBox1D (4 / 5) u) +
        (∫ u in B₁..B₂, laplaceBox1D (4 / 5) u) =
        (∫ u in (-B₂)..B₂, laplaceBox1D (4 / 5) u) -
          (∫ u in (-B₁)..B₁, laplaceBox1D (4 / 5) u) := by
      have htot : (∫ u in (-B₂)..B₂, laplaceBox1D (4 / 5) u) =
          (∫ u in (-B₂)..(-B₁), laplaceBox1D (4 / 5) u) +
            ((∫ u in (-B₁)..B₁, laplaceBox1D (4 / 5) u) +
              (∫ u in B₁..B₂, laplaceBox1D (4 / 5) u)) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
              (hw_cont.intervalIntegrable (-B₁) B₁)
              (hw_cont.intervalIntegrable B₁ B₂),
            intervalIntegral.integral_add_adjacent_intervals
              (hw_cont.intervalIntegrable (-B₂) (-B₁))
              (hw_cont.intervalIntegrable (-B₁) B₂)]
      linarith only [htot]
    have htri := abs_add_le (∫ u in (-A - (n : ℝ))..(-B₁), f u) (∫ u in B₁..(A - (n : ℝ)), f u)
    have hle_tot : |(∫ u in (-A - (n : ℝ))..(-B₁), f u) + (∫ u in B₁..(A - (n : ℝ)), f u)| ≤
        ((2 / 5 : ℝ) * Real.exp (4 / 5)) *
          ((∫ u in (-B₂)..B₂, laplaceBox1D (4 / 5) u) -
            (∫ u in (-B₁)..B₁, laplaceBox1D (4 / 5) u)) := by
      calc |(∫ u in (-A - (n : ℝ))..(-B₁), f u) + (∫ u in B₁..(A - (n : ℝ)), f u)|
          ≤ ((2 / 5 : ℝ) * Real.exp (4 / 5)) * (∫ u in (-B₂)..(-B₁), laplaceBox1D (4 / 5) u) +
              ((2 / 5 : ℝ) * Real.exp (4 / 5)) * (∫ u in B₁..B₂, laplaceBox1D (4 / 5) u) :=
            le_trans htri (add_le_add hleft_le hright_le)
        _ = _ := by rw [← mul_add, htails_eq]
    exact lt_of_le_of_lt hle_tot (le_trans (le_abs_self _) (le_of_lt hdiff_lt) |> fun _ =>
      lt_of_le_of_lt (le_abs_self _) hdiff_lt)
  -- Uniform bound on `|cross1D n A|` for all `n : ℤ` and `A ≥ 0`:
  have hcross1D_bd : ∀ (n : ℤ) {A : ℝ}, 0 ≤ A →
      |cross1D n A| ≤ (2 / 5 : ℝ) * Real.exp (4 / 5) := fun n {A} hA => by
    dsimp only [cross1D]
    have hab : -A ≤ A := by linarith
    refine le_trans (intervalIntegral.abs_integral_le_integral_abs hab) ?_
    have hpt : ∀ t : ℝ,
        |(laplaceGPlus (4 / 5) (t - (n : ℝ)) * laplaceGMinus (4 / 5) (t - (n : ℝ))) /
          laplaceBox1D (4 / 5) (t - (n : ℝ))| ≤
        ((2 / 5 : ℝ) * Real.exp (4 / 5)) * laplaceBox1D (4 / 5) (t - (n : ℝ)) := fun t => by
      rw [abs_div, abs_mul, abs_of_pos (laplaceGPlus_pos hr _),
          abs_of_pos (laplaceBox1D_pos hr _), div_le_iff₀ (laplaceBox1D_pos hr _)]
      have hGp := laplaceGPlus_le hr (t - (n : ℝ))
      have hGm := abs_laplaceGMinus_le hr (t - (n : ℝ))
      rw [show (4 / 5 : ℝ) / 2 = 2 / 5 by norm_num] at hGm
      have hm := mul_le_mul hGp hGm (abs_nonneg _)
        (mul_nonneg (Real.exp_nonneg _) (le_of_lt (laplaceBox1D_pos hr _)))
      linarith only [hm]
    have hf_cont : Continuous (fun t : ℝ =>
        |(laplaceGPlus (4 / 5) (t - (n : ℝ)) * laplaceGMinus (4 / 5) (t - (n : ℝ))) /
          laplaceBox1D (4 / 5) (t - (n : ℝ))|) :=
      ((((continuous_laplaceGPlus (4 / 5)).comp (continuous_id.sub continuous_const)).mul
        ((continuous_laplaceGMinus (4 / 5)).comp (continuous_id.sub continuous_const))).div
        ((continuous_laplaceBox1D (4 / 5)).comp (continuous_id.sub continuous_const))
        fun _ => ne_of_gt (laplaceBox1D_pos hr _)).abs
    have hmaj_cont : Continuous (fun t : ℝ =>
        ((2 / 5 : ℝ) * Real.exp (4 / 5)) * laplaceBox1D (4 / 5) (t - (n : ℝ))) :=
      continuous_const.mul ((continuous_laplaceBox1D (4 / 5)).comp (continuous_id.sub continuous_const))
    refine le_trans (integral_mono_on hab (hf_cont.intervalIntegrable _ _)
      (hmaj_cont.intervalIntegrable _ _) fun t _ => hpt t) ?_
    rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (laplaceBox1D (4 / 5)) (n : ℝ)]
    exact mul_le_of_le_one_right (by positivity)
      (integral_laplaceBox1D_shifted_le_one hr (by linarith))
  -- For each site `x` and `A ≥ 0`, evaluate `∑ l, boxInt4 A (scoreTerm x l)`:
  have hbox_score_le : ∀ (x : SiteZ4) {A : ℝ} (hA : 0 ≤ A),
      (∑ l : Fin 4, boxInt4 A (scoreTerm x l)) ≤
        C_grad * siteDStar U x +
          ∑ l : Fin 4, 2 * |normA x l * normB x l| * |cross1D (x l) A| := fun x {A} hA => by
    have hab : -A ≤ A := by linarith
    have hl_le : ∀ l : Fin 4,
        boxInt4 A (scoreTerm x l) ≤
          (513 / 500 : ℝ) * normA x l ^ 2 + (127 / 1000 : ℝ) * normB x l ^ 2 +
            2 * |normA x l * normB x l| * |cross1D (x l) A| := fun l => by
      rw [boxInt4_move_coord_inner (hscore_cont x l) l]
      have hx_ins : x = insInt4 l (x l) ((projInt4 l x).1.1) ((projInt4 l x).1.2.1) ((projInt4 l x).1.2.2) := by
        have h : x = insInt4 l (projInt4 l x).2 (projInt4 l x).1.1 (projInt4 l x).1.2.1 (projInt4 l x).1.2.2 :=
          ((siteSplitEquiv l).right_inv x).symm
        have hp2 : (projInt4 l x).2 = x l := by fin_cases l <;> rfl
        rwa [hp2] at h
      let c₀ : ℤ := (projInt4 l x).1.1
      let c₁ : ℤ := (projInt4 l x).1.2.1
      let c₂ : ℤ := (projInt4 l x).1.2.2
      have h3_ins : ∀ y₀ y₁ y₂ t : ℝ,
          laplaceBox3D (4 / 5) l x (insCoord4 l t y₀ y₁ y₂) =
            laplaceBox1D (4 / 5) (y₀ - (c₀ : ℝ)) * laplaceBox1D (4 / 5) (y₁ - (c₁ : ℝ)) *
              laplaceBox1D (4 / 5) (y₂ - (c₂ : ℝ)) := fun y₀ y₁ y₂ t => by
        conv_lhs => rw [hx_ins]
        exact laplaceBox3D_ins (4 / 5) l (x l) c₀ c₁ c₂ t y₀ y₁ y₂
      let I_l : ℝ := ∫ t in (-A)..A,
        ((laplaceGPlus (4 / 5) (t - (x l : ℝ)) * normA x l +
          laplaceGMinus (4 / 5) (t - (x l : ℝ)) * normB x l) ^ 2 /
          laplaceBox1D (4 / 5) (t - (x l : ℝ)))
      have hI_l_nn : 0 ≤ I_l :=
        integral_nonneg hab fun _ _ => div_nonneg (sq_nonneg _) (le_of_lt (laplaceBox1D_pos hr _))
      have hfactor :
          (∫ y₀ in (-A)..A, ∫ y₁ in (-A)..A, ∫ y₂ in (-A)..A, ∫ t in (-A)..A,
            scoreTerm x l (insCoord4 l t y₀ y₁ y₂)) =
          (∫ y₀ in (-A)..A, laplaceBox1D (4 / 5) (y₀ - (c₀ : ℝ))) *
            (∫ y₁ in (-A)..A, laplaceBox1D (4 / 5) (y₁ - (c₁ : ℝ))) *
            (∫ y₂ in (-A)..A, laplaceBox1D (4 / 5) (y₂ - (c₂ : ℝ))) * I_l := by
        have h1 : ∀ y₀ y₁ y₂ : ℝ,
            (∫ t in (-A)..A, scoreTerm x l (insCoord4 l t y₀ y₁ y₂)) =
            (laplaceBox1D (4 / 5) (y₀ - (c₀ : ℝ)) * laplaceBox1D (4 / 5) (y₁ - (c₁ : ℝ)) *
              laplaceBox1D (4 / 5) (y₂ - (c₂ : ℝ))) * I_l := fun y₀ y₁ y₂ => by
          have heq : (fun t : ℝ => scoreTerm x l (insCoord4 l t y₀ y₁ y₂)) =
              fun t : ℝ =>
                (laplaceBox1D (4 / 5) (y₀ - (c₀ : ℝ)) * laplaceBox1D (4 / 5) (y₁ - (c₁ : ℝ)) *
                  laplaceBox1D (4 / 5) (y₂ - (c₂ : ℝ))) *
                  ((laplaceGPlus (4 / 5) (t - (x l : ℝ)) * normA x l +
                    laplaceGMinus (4 / 5) (t - (x l : ℝ)) * normB x l) ^ 2 /
                    laplaceBox1D (4 / 5) (t - (x l : ℝ))) := by
            funext t; dsimp only [scoreTerm]; rw [h3_ins y₀ y₁ y₂ t, insCoord4_self]
          rw [heq, intervalIntegral.integral_const_mul]
        simp_rw [h1, mul_assoc, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_mul_const]
      rw [hfactor]
      have hw_le : ∀ m : ℤ, (∫ u in (-A)..A, laplaceBox1D (4 / 5) (u - (m : ℝ))) ≤ 1 ∧
          0 ≤ ∫ u in (-A)..A, laplaceBox1D (4 / 5) (u - (m : ℝ)) := fun m =>
        ⟨by
          rw [intervalIntegral.integral_comp_sub_right (laplaceBox1D (4 / 5)) (m : ℝ)]
          exact integral_laplaceBox1D_shifted_le_one hr (by linarith),
         integral_nonneg hab fun _ _ => le_of_lt (laplaceBox1D_pos hr _)⟩
      have h3_le1 : (∫ y₀ in (-A)..A, laplaceBox1D (4 / 5) (y₀ - (c₀ : ℝ))) *
          (∫ y₁ in (-A)..A, laplaceBox1D (4 / 5) (y₁ - (c₁ : ℝ))) *
          (∫ y₂ in (-A)..A, laplaceBox1D (4 / 5) (y₂ - (c₂ : ℝ))) ≤ 1 := by
        have h0 := (hw_le c₀).1
        have h1 := mul_le_of_le_one_right (hw_le c₀).2 (hw_le c₁).1
        have h2 := mul_le_of_le_one_right (mul_nonneg (hw_le c₀).2 (hw_le c₁).2) (hw_le c₂).1
        linarith
      refine le_trans (mul_le_of_le_one_left hI_l_nn h3_le1) ?_
      -- Expand `I_l` into `normA² * ∫ G_+²/w + normB² * ∫ G_-²/w + 2 normA normB * cross1D`:
      have hI_expand : I_l =
          normA x l ^ 2 *
              (∫ t in (-A)..A, laplaceGPlus (4 / 5) (t - (x l : ℝ)) ^ 2 /
                laplaceBox1D (4 / 5) (t - (x l : ℝ))) +
            normB x l ^ 2 *
              (∫ t in (-A)..A, laplaceGMinus (4 / 5) (t - (x l : ℝ)) ^ 2 /
                laplaceBox1D (4 / 5) (t - (x l : ℝ))) +
            (2 * (normA x l * normB x l)) * cross1D (x l) A := by
        dsimp only [I_l, cross1D]
        have hfun : (fun t : ℝ =>
            ((laplaceGPlus (4 / 5) (t - (x l : ℝ)) * normA x l +
              laplaceGMinus (4 / 5) (t - (x l : ℝ)) * normB x l) ^ 2 /
              laplaceBox1D (4 / 5) (t - (x l : ℝ)))) =
            fun t : ℝ =>
              (normA x l ^ 2 *
                  (laplaceGPlus (4 / 5) (t - (x l : ℝ)) ^ 2 /
                    laplaceBox1D (4 / 5) (t - (x l : ℝ))) +
                normB x l ^ 2 *
                  (laplaceGMinus (4 / 5) (t - (x l : ℝ)) ^ 2 /
                    laplaceBox1D (4 / 5) (t - (x l : ℝ)))) +
              (2 * (normA x l * normB x l)) *
                ((laplaceGPlus (4 / 5) (t - (x l : ℝ)) *
                    laplaceGMinus (4 / 5) (t - (x l : ℝ))) /
                  laplaceBox1D (4 / 5) (t - (x l : ℝ))) := by
          funext t; ring
        have hc1 : Continuous (fun t : ℝ =>
            laplaceGPlus (4 / 5) (t - (x l : ℝ)) ^ 2 / laplaceBox1D (4 / 5) (t - (x l : ℝ))) :=
          (((continuous_laplaceGPlus (4 / 5)).comp (continuous_id.sub continuous_const)).pow 2).div
            ((continuous_laplaceBox1D (4 / 5)).comp (continuous_id.sub continuous_const))
            fun _ => ne_of_gt (laplaceBox1D_pos hr _)
        have hc2 : Continuous (fun t : ℝ =>
            laplaceGMinus (4 / 5) (t - (x l : ℝ)) ^ 2 / laplaceBox1D (4 / 5) (t - (x l : ℝ))) :=
          (((continuous_laplaceGMinus (4 / 5)).comp (continuous_id.sub continuous_const)).pow 2).div
            ((continuous_laplaceBox1D (4 / 5)).comp (continuous_id.sub continuous_const))
            fun _ => ne_of_gt (laplaceBox1D_pos hr _)
        have hc3 : Continuous (fun t : ℝ =>
            (laplaceGPlus (4 / 5) (t - (x l : ℝ)) * laplaceGMinus (4 / 5) (t - (x l : ℝ))) /
              laplaceBox1D (4 / 5) (t - (x l : ℝ))) :=
          ((((continuous_laplaceGPlus (4 / 5)).comp (continuous_id.sub continuous_const)).mul
            ((continuous_laplaceGMinus (4 / 5)).comp (continuous_id.sub continuous_const)))).div
            ((continuous_laplaceBox1D (4 / 5)).comp (continuous_id.sub continuous_const))
            fun _ => ne_of_gt (laplaceBox1D_pos hr _)
        have hc1_m : Continuous (fun t : ℝ =>
            normA x l ^ 2 *
              (laplaceGPlus (4 / 5) (t - (x l : ℝ)) ^ 2 / laplaceBox1D (4 / 5) (t - (x l : ℝ)))) :=
          continuous_const.mul hc1
        have hc2_m : Continuous (fun t : ℝ =>
            normB x l ^ 2 *
              (laplaceGMinus (4 / 5) (t - (x l : ℝ)) ^ 2 / laplaceBox1D (4 / 5) (t - (x l : ℝ)))) :=
          continuous_const.mul hc2
        have hc3_m : Continuous (fun t : ℝ =>
            (2 * (normA x l * normB x l)) *
              ((laplaceGPlus (4 / 5) (t - (x l : ℝ)) * laplaceGMinus (4 / 5) (t - (x l : ℝ))) /
                laplaceBox1D (4 / 5) (t - (x l : ℝ)))) :=
          continuous_const.mul hc3
        have hc12_m : Continuous (fun t : ℝ =>
            normA x l ^ 2 *
                (laplaceGPlus (4 / 5) (t - (x l : ℝ)) ^ 2 / laplaceBox1D (4 / 5) (t - (x l : ℝ))) +
              normB x l ^ 2 *
                (laplaceGMinus (4 / 5) (t - (x l : ℝ)) ^ 2 / laplaceBox1D (4 / 5) (t - (x l : ℝ)))) :=
          hc1_m.add hc2_m
        rw [hfun,
            intervalIntegral.integral_add
              (hc12_m.intervalIntegrable _ _)
              (hc3_m.intervalIntegrable _ _),
            intervalIntegral.integral_add
              (hc1_m.intervalIntegrable _ _)
              (hc2_m.intervalIntegrable _ _),
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul]
      rw [hI_expand]
      have hsc := integral_laplaceScore_four_fifths_le (a := -A - (x l : ℝ)) (b := A - (x l : ℝ))
        (by linarith)
      have hchg_p := intervalIntegral.integral_comp_sub_right
        (fun u => laplaceGPlus (4 / 5) u ^ 2 / laplaceBox1D (4 / 5) u) (x l : ℝ) (a := -A) (b := A)
      have hchg_m := intervalIntegral.integral_comp_sub_right
        (fun u => laplaceGMinus (4 / 5) u ^ 2 / laplaceBox1D (4 / 5) u) (x l : ℝ) (a := -A) (b := A)
      rw [hchg_p, hchg_m]
      have hcross_le : (2 * (normA x l * normB x l)) * cross1D (x l) A ≤
          2 * |normA x l * normB x l| * |cross1D (x l) A| := by
        calc (2 * (normA x l * normB x l)) * cross1D (x l) A
            ≤ |(2 * (normA x l * normB x l)) * cross1D (x l) A| := le_abs_self _
          _ = 2 * |normA x l * normB x l| * |cross1D (x l) A| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsc1 := mul_le_mul_of_nonneg_left hsc.1 (sq_nonneg (normA x l))
      have hsc2 := mul_le_mul_of_nonneg_left hsc.2 (sq_nonneg (normB x l))
      linarith only [hsc1, hsc2, hcross_le]
    refine le_trans (Finset.sum_le_sum fun l _ => hl_le l) ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ le_rfl
    have hsplit_513 : (∑ l : Fin 4,
        ((513 / 500 : ℝ) * normA x l ^ 2 + (127 / 1000 : ℝ) * normB x l ^ 2)) =
        (127 / 1000 : ℝ) * (∑ l : Fin 4, (normA x l ^ 2 + normB x l ^ 2)) +
          (899 / 1000 : ℝ) * (∑ l : Fin 4, normA x l ^ 2) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit_513]
    have hm1 := mul_le_mul_of_nonneg_left (hsum_normAB x) (by norm_num : (0 : ℝ) ≤ 127 / 1000)
    have hm2 := mul_le_mul_of_nonneg_left (hsum_normA x) (by norm_num : (0 : ℝ) ≤ 899 / 1000)
    have hrew_c : C_grad * siteDStar U x =
        (127 / 1000 : ℝ) * ((1 / (1 - δ) ^ 2) * siteDStar U x) +
          (899 / 1000 : ℝ) * (a_M ^ 2 * siteDStar U x) := by
      dsimp only [C_grad]; ring
    rw [hrew_c]
    linarith only [hm1, hm2]
  -- Sum over `x : SiteZ4` and use tail truncation + `hcross1D_tendsto` to make the cross sum `< η`:
  have hDStar_le1 := (tsum_weighted_siteDStar_le U (fun _ => 1) (fun _ => zero_le_one)
    le_rfl (fun _ _ => by simp) (by simpa only [one_mul] using summable_siteD hstat hδ)).2
  simp only [one_mul] at hDStar_le1
  let M_cross : ℝ := ((2 / 5 : ℝ) * Real.exp (4 / 5) / (1 - δ) ^ 2)
  have hM_cross_pos : 0 < M_cross := by dsimp only [M_cross]; positivity
  have hcross_site_bd : ∀ (x : SiteZ4) {A : ℝ} (hA : 0 ≤ A),
      (∑ l : Fin 4, 2 * |normA x l * normB x l| * |cross1D (x l) A|) ≤
        M_cross * siteDStar U x := fun x {A} hA => by
    have hl : ∀ l : Fin 4,
        2 * |normA x l * normB x l| * |cross1D (x l) A| ≤
          ((2 / 5 : ℝ) * Real.exp (4 / 5)) * (normA x l ^ 2 + normB x l ^ 2) := fun l => by
      have h2ab : 2 * |normA x l * normB x l| ≤ normA x l ^ 2 + normB x l ^ 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|normA x l| - |normB x l|), sq_abs (normA x l), sq_abs (normB x l)]
      have hm := mul_le_mul h2ab (hcross1D_bd (x l) hA) (abs_nonneg _)
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
      linarith only [hm]
    refine le_trans (Finset.sum_le_sum fun l _ => hl l) ?_
    rw [← Finset.mul_sum]
    have hm := mul_le_mul_of_nonneg_left (hsum_normAB x) (by positivity : 0 ≤ (2 / 5 : ℝ) * Real.exp (4 / 5))
    have hrew_m : M_cross * siteDStar U x =
        ((2 / 5 : ℝ) * Real.exp (4 / 5)) * ((1 / (1 - δ) ^ 2) * siteDStar U x) := by
      dsimp only [M_cross]; ring
    rw [hrew_m]; exact hm
  have hs_M : Summable (fun x : SiteZ4 => M_cross * siteDStar U x) :=
    hs_DStar.mul_left M_cross
  have hhas := hs_M.hasSum
  change Tendsto (fun s : Finset SiteZ4 => ∑ b ∈ s, M_cross * siteDStar U b) atTop
    (𝓝 (∑' b : SiteZ4, M_cross * siteDStar U b)) at hhas
  rw [Metric.tendsto_atTop] at hhas
  obtain ⟨F, hF⟩ := hhas (η / 2) (half_pos hη)
  have htail_lt : (∑' x : SiteZ4, M_cross * siteDStar U x) -
      (∑ x ∈ F, M_cross * siteDStar U x) < η / 2 := by
    have hd := hF F subset_rfl
    rw [Real.dist_eq] at hd
    have hnn : 0 ≤ (∑' x : SiteZ4, M_cross * siteDStar U x) -
        (∑ x ∈ F, M_cross * siteDStar U x) :=
      sub_nonneg.mpr (Summable.sum_le_tsum F
        (fun x _ => mul_nonneg (le_of_lt hM_cross_pos) (siteDStar_nonneg U x)) hs_M)
    rwa [abs_sub_comm, abs_of_nonneg hnn] at hd
  have hfin_cross : Tendsto
      (fun A : ℝ => ∑ x ∈ F, ∑ l : Fin 4, 2 * |normA x l * normB x l| * |cross1D (x l) A|)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _x ∈ F, ∑ _l : Fin 4, (0 : ℝ) := by simp
    rw [h0]
    exact tendsto_finsetSum F fun x _ => tendsto_finsetSum Finset.univ fun l _ => by
      simpa using (hcross1D_tendsto (x l)).abs.const_mul (2 * |normA x l * normB x l|)
  rw [Metric.tendsto_nhds] at hfin_cross
  filter_upwards [eventually_ge_atTop (0 : ℝ), hfin_cross (η / 2) (half_pos hη)] with A hA hfin_lt
  rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (abs_nonneg _))] at hfin_lt
  -- Bound `boxInt4 A (∑ l, (∂_l regRMS)²)` by `∑' x, ∑ l, boxInt4 A (scoreTerm x l)`:
  rw [boxInt4_finset_sum (F := fun l z => regRMSDeriv U (4 / 5) ε l z ^ 2) Finset.univ fun l _ =>
    (continuous_regRMSDeriv hstat hδ hδ_lt hr hε l).pow 2]
  have hl_int : ∀ l : Fin 4,
      boxInt4 A (fun z => regRMSDeriv U (4 / 5) ε l z ^ 2) ≤
        ∑' x : SiteZ4, boxInt4 A (scoreTerm x l) := fun l => by
    have hcont_tsum : Continuous (fun z : Pt4 => ∑' x : SiteZ4, scoreTerm x l z) :=
      continuous_tsum (fun x => hscore_cont x l)
        (hs_DStar.mul_left (2 * (Real.exp (4 / 5) ^ 2 + (2 / 5 : ℝ) ^ 2) / (1 - δ) ^ 2))
        fun x z => by simpa only [Real.norm_eq_abs] using hscore_bd x l z
    refine le_trans (boxInt4_mono hA
      ((continuous_regRMSDeriv hstat hδ hδ_lt hr hε l).pow 2) hcont_tsum
      (fun z => hderiv_pt_le l z)) ?_
    rw [boxInt4_tsum hA (fun x => hscore_cont x l)
      (hs_DStar.mul_left (2 * (Real.exp (4 / 5) ^ 2 + (2 / 5 : ℝ) ^ 2) / (1 - δ) ^ 2))
      (fun x z => hscore_bd x l z)]
  have hs_box : ∀ l : Fin 4, Summable (fun x : SiteZ4 => boxInt4 A (scoreTerm x l)) := fun l =>
    (hasSum_boxInt4 hA (fun x => hscore_cont x l)
      (hs_DStar.mul_left (2 * (Real.exp (4 / 5) ^ 2 + (2 / 5 : ℝ) ^ 2) / (1 - δ) ^ 2))
      (fun x z => hscore_bd x l z)).summable
  have hs_cross : Summable (fun x : SiteZ4 =>
      ∑ l : Fin 4, 2 * |normA x l * normB x l| * |cross1D (x l) A|) :=
    Summable.of_nonneg_of_le
      (fun _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (abs_nonneg _))
      (fun x => hcross_site_bd x hA) hs_M
  have hC_grad_nn : 0 ≤ C_grad := by dsimp only [C_grad]; positivity
  calc (∑ l : Fin 4, boxInt4 A (fun z => regRMSDeriv U (4 / 5) ε l z ^ 2))
      ≤ ∑ l : Fin 4, ∑' x : SiteZ4, boxInt4 A (scoreTerm x l) :=
        Finset.sum_le_sum fun l _ => hl_int l
    _ = ∑' x : SiteZ4, ∑ l : Fin 4, boxInt4 A (scoreTerm x l) :=
        (Summable.tsum_finsetSum fun l _ => hs_box l).symm
    _ ≤ ∑' x : SiteZ4,
          (C_grad * siteDStar U x +
            ∑ l : Fin 4, 2 * |normA x l * normB x l| * |cross1D (x l) A|) :=
        Summable.tsum_le_tsum (fun x => hbox_score_le x hA)
          (summable_sum fun l _ => hs_box l)
          ((hs_DStar.mul_left C_grad).add hs_cross)
    _ = C_grad * (∑' x : SiteZ4, siteDStar U x) +
          ∑' x : SiteZ4, ∑ l : Fin 4, 2 * |normA x l * normB x l| * |cross1D (x l) A| := by
        rw [Summable.tsum_add (hs_DStar.mul_left C_grad) hs_cross, tsum_mul_left]
    _ ≤ C_grad * (∑' x : SiteZ4, siteD U x) + η := by
        have h1 : C_grad * (∑' x : SiteZ4, siteDStar U x) ≤
            C_grad * (∑' x : SiteZ4, siteD U x) :=
          mul_le_mul_of_nonneg_left hDStar_le1 hC_grad_nn
        -- Split `∑' x, cross` into `x ∈ F` (`< η / 2`) plus `x ∉ F` (`≤ ∑'_{x ∉ F} M_cross * siteDStar < η / 2`):
        have h2 : (∑' x : SiteZ4, ∑ l : Fin 4, 2 * |normA x l * normB x l| * |cross1D (x l) A|) ≤ η := by
          have hsub_le : (∑' x : SiteZ4,
                ∑ l : Fin 4, 2 * |normA x l * normB x l| * |cross1D (x l) A|) -
              (∑ x ∈ F, ∑ l : Fin 4, 2 * |normA x l * normB x l| * |cross1D (x l) A|) ≤
              (∑' x : SiteZ4, M_cross * siteDStar U x) - (∑ x ∈ F, M_cross * siteDStar U x) := by
            rw [← hs_cross.sum_add_tsum_compl (s := F), add_sub_cancel_left,
                ← hs_M.sum_add_tsum_compl (s := F), add_sub_cancel_left]
            exact Summable.tsum_le_tsum (fun x => hcross_site_bd x.1 hA)
              (hs_cross.subtype _) (hs_M.subtype _)
          linarith only [hsub_le, htail_lt, hfin_lt]
        linarith only [h1, h2]

end TruthMines.Results.YangMills4DStationaryGap
