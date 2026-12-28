/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StationaryKillingPrehorizonExclusion.HorizontalDisk
public import TruthMines.Results.StationaryPrehorizonClosure.Limit
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Shared polar flatness and cylinder controls

These are the calculus and control estimates used by finite-order vanishing
of the stationary norm and by local singular Ernst-fiber/image theorems.
They do not require a global exterior or any causal-exclusion assumption.
-/

@[expose] public section

noncomputable section
open Filter Finset Metric Set Real
open scoped ContDiff Nat Real Topology
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.StationaryKillingPrehorizonExclusion

/-- A curve `f : ℝ → F` vanishes to infinite 1D order at `0 : ℝ`. -/
def IsFlat1D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) : Prop :=
  ∀ m : ℕ, iteratedDeriv m f 0 = 0

section PolarRadialFlatness

open TruthMines.Results.StationaryPrehorizonClosure (Plane along ex ey)

def alongExIter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ℕ → (Plane → E) → (Plane → E)
  | 0, F => F
  | m + 1, F => along ex (alongExIter m F)

lemma contDiff_alongExIter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → E} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (alongExIter m F) := by
  induction m with
  | zero => exact hF
  | succ k ih =>
    exact TruthMines.Results.StationaryPrehorizonClosure.Disk.smooth_along ih ex

lemma alongExIter_eq_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → E} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (m : ℕ) (r θ : ℝ) :
    alongExIter m F (r, θ) = iteratedDeriv m (fun s => F (s, θ)) r := by
  induction m generalizing r with
  | zero => simp [alongExIter]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfn : iteratedDeriv k (fun s => F (s, θ)) = fun s => alongExIter k F (s, θ) := by
      funext s; exact (ih s).symm
    rw [hfn]
    exact (TruthMines.Results.StationaryPrehorizonClosure.Disk.has_x
      (contDiff_alongExIter hF k) r θ).deriv.symm

lemma alongExIter_along_ey_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → E} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (m : ℕ) :
    alongExIter m (along ey F) = along ey (alongExIter m F) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    funext w
    change along ex (alongExIter k (along ey F)) w = along ey (along ex (alongExIter k F)) w
    rw [ih]
    exact TruthMines.Results.StationaryPrehorizonClosure.along_comm
      (contDiff_alongExIter hF k).contDiffAt ex ey

lemma isFlat1D_along_ey_of_radial_flat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → E} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hflat : ∀ θ : ℝ, IsFlat1D (fun r => F (r, θ))) (θ : ℝ) :
    IsFlat1D (fun r => along ey F (r, θ)) := by
  intro m
  have hsm_ey := TruthMines.Results.StationaryPrehorizonClosure.Disk.smooth_along hF ey
  rw [← alongExIter_eq_iteratedDeriv hsm_ey m 0 θ, alongExIter_along_ey_comm hF m]
  have hy := TruthMines.Results.StationaryPrehorizonClosure.Disk.has_y
    (contDiff_alongExIter hF m) 0 θ
  have hzero : (fun y : ℝ => alongExIter m F (0, y)) = fun _ : ℝ => (0 : E) := by
    funext y
    rw [alongExIter_eq_iteratedDeriv hF m 0 y]
    exact hflat y m
  rw [hzero] at hy
  exact hy.unique (hasDerivAt_const θ (0 : E))

lemma uniform_exp_bound_of_radial_flat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → E} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hflat : ∀ θ : ℝ, IsFlat1D (fun r => F (r, θ)))
    (T : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ≤ T, ∀ θ ∈ Icc 0 (2 * Real.pi),
        ‖F (Real.exp t, θ)‖ ≤ C * (Real.exp t) ^ (N + 1) := by
  let R : ℝ := Real.exp T
  have hR_pos : 0 < R := Real.exp_pos T
  let K_set : Set Plane := Icc 0 R ×ˢ Icc 0 (2 * Real.pi)
  have hK_comp : IsCompact K_set := isCompact_Icc.prod isCompact_Icc
  have hFN_cont : Continuous (alongExIter (N + 1) F) :=
    (contDiff_alongExIter hF (N + 1)).continuous
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hFN_cont.continuousOn
  let C : ℝ := max 0 M
  have hC_nn : 0 ≤ C := le_max_left 0 M
  refine ⟨C, hC_nn, fun t ht θ hθ => ?_⟩
  let r : ℝ := Real.exp t
  have hr_mem : r ∈ Icc 0 R := ⟨(Real.exp_pos t).le, Real.exp_le_exp.mpr ht⟩
  let g : ℝ → E := fun s => F (s, θ)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    hF.comp (contDiff_id.prodMk contDiff_const)
  have hu_Icc : UniqueDiffOn ℝ (Icc 0 R) := uniqueDiffOn_Icc hR_pos
  have htaylor_zero : taylorWithinEval g N (Icc 0 R) 0 r = 0 := by
    rw [taylor_within_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv hu_Icc
      (hg_cd.contDiffAt.of_le (by simp)) (left_mem_Icc.mpr hR_pos.le)]
    change ((k ! : ℝ)⁻¹ * (r - 0) ^ k) • iteratedDeriv k (fun s => F (s, θ)) 0 = 0
    rw [hflat θ k, smul_zero]
  have hbound_Icc : ∀ y ∈ Icc 0 R, ‖iteratedDerivWithin (N + 1) g (Icc 0 R) y‖ ≤ C := by
    intro y hy
    rw [iteratedDerivWithin_eq_iteratedDeriv hu_Icc
      (hg_cd.contDiffAt.of_le (by simp)) hy]
    change ‖iteratedDeriv (N + 1) (fun s => F (s, θ)) y‖ ≤ C
    rw [← alongExIter_eq_iteratedDeriv hF (N + 1) y θ]
    exact (hM (y, θ) ⟨hy, hθ⟩).trans (le_max_right 0 M)
  have hrem := taylor_mean_remainder_bound hR_pos.le
    (hg_cd.contDiffOn.of_le (by simp)) hr_mem hbound_Icc
  rw [htaylor_zero, sub_zero, sub_zero] at hrem
  have hfac_ge1 : (1 : ℝ) ≤ (N ! : ℝ) := by
    exact_mod_cast Nat.factorial_pos N
  have hnum_nn : 0 ≤ C * r ^ (N + 1) := mul_nonneg hC_nn (pow_nonneg (Real.exp_pos t).le _)
  exact hrem.trans (div_le_self hnum_nn hfac_ge1)

end PolarRadialFlatness

theorem disk_controls_exist {D : Disk} {x : Base} {K : ℝ} (h : D.Smooth)
    (ht : ∀ᶠ y in 𝓝 (x,(0:Plane)), D.Tests K y) :
    ∃ T C B : ℝ, (D.cylinder x).Controls rot (2*π) T C B := by
  obtain ⟨M, hm, δ, hδ, hh⟩ := h.uniform_good ht
  let C := Disk.budget K M
  let B := 2 * (C + 1)
  obtain ⟨T,hT,hB,hR⟩ := Disk.terminal hδ B
  have hC := (Disk.budget_ge hm.le K).1
  have hf := hh.self_of_nhds
  have hs {t : ℝ} (ht : t ≤ T) : exp t ≤ δ := (exp_le_exp.mpr ht).trans hT
  refine ⟨T,C,B,?_,?_,?_,(by norm_num : (0:ℝ) ≤ 2).trans hC,le_rfl,hB,hR⟩
  · intro t ht θ hθ
    have hg := hf (exp t) ⟨(exp_pos _).le, hs ht⟩ θ hθ
    exact ⟨hg.lower, hg.upper.trans hC⟩
  · intro t ht θ hθ
    exact h.drift hm (fun s hy => hf s ⟨hy.1, hy.2.trans (hs ht)⟩ θ hθ)
  · intro t ht θ hθ
    exact h.residual hm (hf (exp t) ⟨(exp_pos _).le, hs ht⟩ θ hθ)

/-- Polar radial Taylor jets supply the rapid-decay input of the flat-cylinder theorem. -/
theorem disk_cylinder_flat {D : Disk} {x : Base} (h : D.Smooth)
    (huj : ∀ θ : ℝ, IsFlat1D (fun r => D.u (D.polar x r θ)))
    (hzj : ∀ θ : ℝ, IsFlat1D (fun r => D.z (D.polar x r θ)))
    {T : ℝ} (hT : exp T ≤ 1) :
    HorizontalDisk.Cylinder.Flat (D.cylinder x) rot (2*π) T := by
  let u : Plane → DataSpace := fun y => D.u (D.polar x y.1 y.2)
  let z : Plane → ℂ := fun y => D.z (D.polar x y.1 y.2)
  have huc : ContDiff ℝ ∞ u := Disk.smooth_slice (h.u.comp h.smooth_polar) x
  have hzc : ContDiff ℝ ∞ z := Disk.smooth_slice (h.z.comp h.smooth_polar) x
  let v := along ey u
  have hvc : ContDiff ℝ ∞ v := Disk.smooth_along huc ey
  have hvj := isFlat1D_along_ey_of_radial_flat huc huj
  intro s hs
  let N : ℕ := Nat.ceil s
  have hN : s ≤ (2 * (N + 1) : ℝ) := by
    have hceil : s ≤ (N : ℝ) := Nat.le_ceil s
    have hnn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  obtain ⟨A,hA,hAu⟩ :=
    uniform_exp_bound_of_radial_flat huc huj T N
  obtain ⟨B,hB,hBv⟩ :=
    uniform_exp_bound_of_radial_flat hvc hvj T N
  obtain ⟨C,hC,hCz⟩ :=
    uniform_exp_bound_of_radial_flat hzc hzj T N
  refine ⟨A^2+B^2+C^2,by positivity,?_⟩
  intro t ht θ hθ
  have hu_eq : (D.cylinder x).u t θ = u (exp t, θ) := rfl
  have hv_eq : (D.cylinder x).uθ t θ = v (exp t, θ) := Disk.logRad_dy huc t θ
  have hz_eq : (D.cylinder x).z t θ = z (exp t, θ) := rfl
  rw [hu_eq,hv_eq,hz_eq,rot_norm]
  have hb (d : ℝ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ d * exp t ^ (N+1)) :
      a^2 ≤ d^2 * (exp t ^ (N+1))^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ ha ha' 2
  have h1 := hb A (norm_nonneg _) (hAu t ht θ hθ)
  have h2 := hb B (norm_nonneg _) (hBv t ht θ hθ)
  have h3 := hb C (norm_nonneg _) (hCz t ht θ hθ)
  have hpow : (exp t ^ (N+1))^2 ≤ exp (s*t) := by
    have he : (exp t ^ (N+1))^2 = exp ((2*(N+1) : ℝ)*t) := by
      rw [← pow_mul, ← exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [he]
    apply exp_le_exp.mpr
    have ht0 : t ≤ 0 := exp_le_one_iff.mp ((exp_le_exp.mpr ht).trans hT)
    nlinarith
  calc ‖u (exp t,θ)‖ ^ 2 + ‖v (exp t,θ)‖ ^ 2 + ‖z (exp t,θ)‖ ^ 2
      ≤ (A^2+B^2+C^2)*(exp t^(N+1))^2 := by linarith
    _ ≤ (A^2+B^2+C^2)*exp (s*t) := mul_le_mul_of_nonneg_left hpow (by positivity)

end TruthMines.Results.StationaryKillingPrehorizonExclusion
end
