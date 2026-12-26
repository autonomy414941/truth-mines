module

public import TruthMines.Results.WeakNullPatchEnergy.Damping
public import TruthMines.Results.WeakNullPatchEnergy.Flux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A localized vertical multiplier with favorable top-boundary sign -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Optical Chart

variable {g : Optical} {Y : Chart} {p : Event}
  {h : ℝ → ℝ} {δ C K G : ℝ}

def testField (g : Optical) {Y : Chart} (M : Marker Y) (C : ℝ) (h : ℝ → ℝ)
    (δ : ℝ) (p : Event) : ℝ :=
  mask δ p.1 * (M.φ p * M.φ p * weighted g Y C h p)

lemma testField_zero (g : Optical) (M : Marker Y) (C : ℝ) (h : ℝ → ℝ)
    (hd : 0 < δ) (hp : p ∈ slab) (hn : p ∉ trunc δ) :
    testField g M C h δ =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [M.cutoff_zero hd hp hn] with z hz
  rcases hz with h'|h' <;> simp [testField, h']

lemma testField_smooth (M : Marker Y)
    (hY : Attached Y) (hp : p ∈ slab) (hv : -1 < p.1) (hr : g.RegularAt p)
    (hcont : ContinuousOn h (Ico (-1) 0)) :
    ContDiffAt ℝ 1 (testField g M C h δ) p := by
  have hφ := (M.smooth p hp).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hD := damping_smooth (C := C) (p := p) hcont ⟨hv, hp.1.2⟩
  have hS := (speed_smooth hY hp hr).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hmask : ContDiffAt ℝ 1 (fun z : Event => mask δ z.1) p :=
    ((mask_smooth δ).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt.comp p contDiffAt_fst
  exact hmask.mul ((hφ.mul hφ).mul (hD.mul hS))

lemma testField_flux (M : Marker Y) (hY : Attached Y) (hd : 0 < δ)
    (hr : g.regular) (hcont : ContinuousOn h (Ico (-1) 0)) :
    IntegrableOn (flux Y (testField g M C h δ)) slab ∧
    (∫ p in slab, flux Y (testField g M C h δ) p) = 0 := by
  apply flux_zero hY (trunc_compact δ) (trunc_interior hd)
  · intro p hp
    have hz := interior_subset (trunc_interior hd hp)
    exact testField_smooth M hY hz (trunc_near hp) (hr p hz) hcont
  exact fun _ => testField_zero g M C h hd

lemma testField_deriv (M : Marker Y)
    (hY : Attached Y) (hp : p ∈ slab) (hv : -1 < p.1)
    (hr : g.RegularAt p) (hcont : ContinuousOn h (Ico (-1) 0)) :
    let V := vertical Y p
    let W := weighted g Y C h
    fderiv ℝ (testField g M C h δ) p V =
      mask δ p.1 * (M.φ p ^ 2 * fderiv ℝ W p V +
        2 * M.φ p * fderiv ℝ M.φ p V * W p) +
      deriv (mask δ) p.1 * V.1 * (M.φ p ^ 2 * W p) := by
  have hφ := ((M.smooth p hp).differentiableAt (by simp)).hasFDerivAt
  have hD := (damping_smooth (C := C) (p := p) hcont ⟨hv, hp.1.2⟩).differentiableAt (by simp)
  have hW : DifferentiableAt ℝ (weighted g Y C h) p :=
    hD.mul ((speed_smooth hY hp hr).differentiableAt (by simp))
  have hm := ((mask_smooth δ).differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt
    (f := Prod.fst) p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have he := hm.fun_mul ((hφ.fun_mul hφ).fun_mul hW.hasFDerivAt)
  refine (DFunLike.congr_fun he.fderiv (vertical Y p)).trans ?_
  simp only [add_apply, smul_apply, smul_eq_mul, comp_apply,
    show ContinuousLinearMap.fst ℝ ℝ (Plane × ℝ) (vertical Y p) = (vertical Y p).1 from rfl]
  ring

private lemma multiply_bound {P D B Z dZ W' m m' n : ℝ}
    (hP : 0 ≤ P) (hD : 0 ≤ D) (hZ : 0 ≤ Z) (hZ' : Z ≤ 1) (hdZ : dZ ≤ B)
    (hm : 0 ≤ m) (hm' : m' ≤ 0) (hn : 0 ≤ n)
    (hW : W' ≤ D * (K ^ 2 * G * P - 3 * P ^ 2)) :
    m * (Z ^ 2 * W' + 2 * Z * dZ * (D * P)) + m' * n * (Z ^ 2 * (D * P)) ≤
      m * D * (B ^ 2 + K ^ 4 * G ^ 2 - (Z * P) ^ 2) := by
  have hB : 2 * Z * dZ * P ≤ B ^ 2 + (Z * P) ^ 2 := by
    nlinarith only [sq_nonneg (B - Z * P),
      mul_le_mul_of_nonneg_left hdZ (mul_nonneg hZ hP)]
  have hG : Z ^ 2 * (K ^ 2 * G * P) ≤ K ^ 4 * G ^ 2 + (Z * P) ^ 2 := by
    have hz1 : Z ^ 2 ≤ 1 := pow_le_one₀ hZ hZ'
    nlinarith only [sq_nonneg (K ^ 2 * G * Z - Z * P),
      mul_le_mul_of_nonneg_right hz1 (sq_nonneg (K ^ 2 * G)), sq_nonneg (Z * P)]
  have hN : m' * n * (Z ^ 2 * (D * P)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hm' hn) (by positivity)
  apply (add_le_of_nonpos_right hN).trans
  rw [mul_assoc m D]
  apply mul_le_mul_of_nonneg_left _ hm
  nlinarith only [mul_le_mul_of_nonneg_left hB hD, mul_le_mul_of_nonneg_left hG hD,
    mul_le_mul_of_nonneg_left hW (sq_nonneg Z)]

lemma testField_upper (M : Marker Y) (hY : Attached Y) (hp : p ∈ slab) (hd : 0 < δ)
    (hg : g.BoundedAt C (h p.1) p) (hr : g.RegularAt p) (hl : g.NullAt p)
    (hu : UniformAt g Y K p) (hc : 1 ≤ C) (hK : 1 ≤ K)
    (hcont : ContinuousOn h (Ico (-1) 0)) (hh : 1 ≤ h p.1) (hcon : ConnectionAt g Y G p) :
    fderiv ℝ (testField g M C h δ) p (vertical Y p) ≤ mask δ p.1 * damping C h p *
      (M.B ^ 2 + K ^ 4 * G ^ 2 - (M.φ p * speed g Y p) ^ 2) := by
  by_cases hmem : p ∈ trunc δ
  · have hv := trunc_near hmem
    rw [testField_deriv M hY hp hv hr hcont]
    exact multiply_bound (speed_pos hu (hg.apos hc)).le (Real.exp_pos _).le
      (M.nonneg _) (M.upper _) (M.deriv _ hp) (mask_nonneg _ _) (mask_decreasing hd _)
      hu.futureV.le (weighted_upper hY hp hv hg hr hl hu hc hK hcont hh hcon)
  · rw [(testField_zero g M C h hd hp hmem).fderiv_eq, fderiv_fun_const]
    rcases (M.cutoff_zero hd hp hmem).self_of_nhds with hz|hz
    · rw [hz, zero_mul, zero_pow (by decide : 2 ≠ 0), sub_zero]
      have := mask_nonneg δ p.1
      have : 0 < damping C h p := Real.exp_pos _
      change 0 ≤ _
      positivity
    simp [hz]

end TruthMines.Results.WeakNullPatchEnergy
