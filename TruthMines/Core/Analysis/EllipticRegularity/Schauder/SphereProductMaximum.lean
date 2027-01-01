/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductIntrinsicNorm
import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductZonalOperator
import Mathlib.Analysis.Calculus.DerivativeTest

/-! # Maximum principle on a round sphere product

A maximum of the true sphere function is a local maximum of its radial
extension because the cutoff is one on a neighborhood. The positive
constant shift therefore gives a coercive uniform estimate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1100000

open Set Filter Function
open scoped NNReal ContDiff Topology

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

private theorem second_nonpos_of_localMax {f : ℝ→ℝ} (hf : ContDiff ℝ 2 f)
    (hmax : IsLocalMax f 0) : iteratedDeriv 2 f 0≤0 := by
  by_contra! hp
  let c := iteratedDeriv 2 f 0 / 4
  have hc : 0<c := by dsimp [c]; positivity
  let g : ℝ→ℝ := fun t=>f t-c*t^2
  have hdg (t : ℝ) : deriv g t=deriv f t-c*(2*t) := by
    have hdf := (hf.differentiable (by simp) t).hasDerivAt
    have hdq := ((hasDerivAt_id t).pow 2).const_mul c
    have h := (hdf.sub hdq).deriv
    simp only [id_eq,Nat.reduceSubDiff,pow_one,Nat.cast_ofNat,mul_one] at h
    exact h
  have hD : Differentiable ℝ (deriv f) := by
    rw [← iteratedDeriv_one]
    exact hf.differentiable_iteratedDeriv (m:=1) (by norm_num)
  have hg2 : deriv (deriv g) 0=iteratedDeriv 2 f 0-2*c := by
    rw [funext hdg]
    have h' := (hD 0).hasDerivAt.sub (((hasDerivAt_id 0).const_mul 2).const_mul c)
    rw [show iteratedDeriv 2 f 0=deriv (deriv f) 0 by rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]]
    have h'' := h'.deriv
    change deriv (fun t=>deriv f t-c*(2*t)) 0=deriv (deriv f) 0-c*(2*1) at h''
    rw [h'']
    ring
  have hd0 : deriv g 0=0 := by rw [hdg,hmax.deriv_eq_zero]; ring
  have hmin : IsLocalMin g 0 := isLocalMin_of_deriv_deriv_pos
    (by rw [hg2]; dsimp [c]; linarith) hd0
    (hf.continuous.continuousAt.sub (continuous_const.mul (continuous_id.pow 2)).continuousAt)
  have hh : ∀ᶠ t : ℝ in 𝓝[≠] 0, f t≤f 0 ∧ g 0≤g t ∧ t≠0 := by
    have h₁ : ∀ᶠ t : ℝ in 𝓝[≠] 0,f t≤f 0 := hmax.filter_mono nhdsWithin_le_nhds
    have h₂ : ∀ᶠ t : ℝ in 𝓝[≠] 0,g 0≤g t := hmin.filter_mono nhdsWithin_le_nhds
    have h₃ : ({0}:Set ℝ)ᶜ ∈ 𝓝[≠] (0:ℝ) := self_mem_nhdsWithin
    filter_upwards [h₁,h₂,h₃] with t h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨t,ht,ht',hne⟩ := hh.exists
  have hpos : 0<c*t^2 := mul_pos hc (sq_pos_of_ne_zero hne)
  dsimp [g] at ht'
  nlinarith

variable {i j m : ℕ} {α : ℝ≥0} {k : ℝ}
local notation "P" => AngularAmbient i j

namespace SphereProductHolder

variable {χ : SphereProductCutoff i j k}

private theorem angularLocalMax (hk : 0<k) (u : SphereProductHolder χ (m+2) α)
    {z : P} (hz : z∈sphereProduct k) (hmax : IsMaxOn (u.val:P→ℝ) (sphereProduct k) z)
    (e : P) : iteratedFDeriv ℝ 2 (u.val:P→ℝ) z (fun _=>e)≤0 := by
  let f : ℝ→ℝ := (u.val:P→ℝ) ∘ ambientLine z e
  have hf : ContDiff ℝ 2 f := (u.val.contDiff.of_le (by simp)).comp
    ((ambientLine_contDiff z e).of_le (by simp))
  have h0 : ambientLine z e 0=z := by simp [ambientLine]
  have hcont : Continuous (ambientLine z e) := (ambientLine_contDiff z e).continuous
  have hc := hcont.continuousAt.tendsto.eventually (h0 ▸ χ.one_near z hz)
  have hs : ∀ᶠ t : ℝ in 𝓝 0,ambientLine z e t∈nonzeroProduct :=
    hcont.continuousAt.preimage_mem_nhds
      (by rw [h0]; exact nonzeroProduct_open.mem_nhds (sphereProduct_subset_nonzero hk hz))
  have hm : IsLocalMax f 0 := by
    change ∀ᶠ t : ℝ in 𝓝 0,f t≤f 0
    filter_upwards [hc,hs] with t ht ht'
    change u.val (ambientLine z e t)≤u.val (ambientLine z e 0)
    rw [h0,radial_formula u (ambientLine z e t),show χ.toFun (ambientLine z e t)=1 from ht,one_mul]
    exact hmax (sphereRadialProjection_mem hk ht')
  rw [← ambientLine_second ((u.val.contDiff.of_le (by simp : (2: WithTop ℕ∞)≤m+2))).contDiffAt]
  exact second_nonpos_of_localMax hf hm

private theorem positive_value_le (hk : 0<k) (hα : α≤1) {ν : ℝ} (hν : 0<ν)
    (u : SphereProductHolder χ (m+2) α) (z : sphereProduct (i:=i) (j:=j) k) :
    ν*u.val z.val≤ intrinsicUniformNorm (laplaceCLM hk hα χ ν u) := by
  obtain ⟨w,hw,hm⟩ := (sphereProduct_compact (i:=i) (j:=j) hk).exists_isMaxOn
    ⟨z.val,z.property⟩ u.val.contDiff.continuous.continuousOn
  have hx : angularLapX u.val w≤0 := Finset.sum_nonpos fun s _=>angularLocalMax hk u hw hm _
  have hy : angularLapY u.val w≤0 := Finset.sum_nonpos fun s _=>angularLocalMax hk u hw hm _
  have hL := laplaceCLM_at_sphere χ hk hα ν u hw
  rw [ambientAngular,show k^2*‖w.fst‖^2=1 from hw.1,show ‖w.snd‖^2=1 from hw.2,one_mul,one_mul] at hL
  calc
    ν*u.val z.val ≤ ν*u.val w := mul_le_mul_of_nonneg_left (hm z.property) hν.le
    _ ≤ -(laplaceCLM hk hα χ ν u).val w := by linarith
    _ ≤ ‖(laplaceCLM hk hα χ ν u).val w‖ := neg_le_abs _
    _ ≤ intrinsicUniformNorm (laplaceCLM hk hα χ ν u) :=
      norm_apply_le_intrinsicUniformNorm _ ⟨w,hw⟩

/-- Maximum principle in the true uniform norm. -/
theorem intrinsicUniformNorm_le_shifted (hk : 0<k) (hα : α≤1) {ν : ℝ} (hν : 0<ν)
    (u : SphereProductHolder χ (m+2) α) :
    intrinsicUniformNorm u≤ν⁻¹*intrinsicUniformNorm (laplaceCLM hk hα χ ν u) := by
  apply intrinsicUniformNorm_le hk
  intro z
  have hp := positive_value_le hk hα hν u z
  have hn := positive_value_le hk hα hν (-u) z
  have he : intrinsicUniformNorm (laplaceCLM hk hα χ ν (-u))≤
      intrinsicUniformNorm (laplaceCLM hk hα χ ν u) := by
    apply intrinsicUniformNorm_le hk
    intro x
    rw [map_neg]
    change ‖-(laplaceCLM hk hα χ ν u).val x.val‖≤_
    rw [norm_neg]
    exact norm_apply_le_intrinsicUniformNorm _ x
  have hn' : -(ν*u.val z.val)≤ intrinsicUniformNorm (laplaceCLM hk hα χ ν u) := by
    have hh := hn.trans he
    change ν*(-u.val z.val)≤_ at hh
    linarith
  rw [Real.norm_eq_abs,← div_eq_inv_mul,le_div_iff₀ hν]
  have ha : |ν*u.val z.val|≤ intrinsicUniformNorm (laplaceCLM hk hα χ ν u) :=
    abs_le.mpr ⟨by linarith,hp⟩
  calc
    _ = |ν*u.val z.val| := by rw [abs_mul,abs_of_pos hν,mul_comm]
    _ ≤ _ := ha

/-- The full Hölder coercive estimate at a positive shift. -/
theorem exists_positiveShift_coercive (m : ℕ) (α : ℝ≥0)
    (hα : 0<α) (hα₁ : α<1) (hk : 0<k) (χ : SphereProductCutoff i j k)
    {ν : ℝ} (hν : 0<ν) : ∃ C : ℝ,0<C ∧
    ∀ u : SphereProductHolder χ (m+2) α, ‖u‖≤C*‖laplaceCLM hk hα₁.le χ ν u‖ := by
  obtain ⟨D,hD,hD'⟩ := exists_intrinsicSphereProductSchauder m α hα hα₁ hk χ ν
  refine ⟨D*(1+ν⁻¹),by positivity,?_⟩
  intro u
  have hu := intrinsicUniformNorm_le_shifted hk hα₁.le hν u
  have hv : intrinsicUniformNorm (laplaceCLM hk hα₁.le χ ν u)≤
      ‖laplaceCLM hk hα₁.le χ ν u‖ := intrinsicUniformNorm_le hk _ _ (fun z=> (laplaceCLM hk hα₁.le χ ν u).val.norm_apply_le z.val)
  have hh : intrinsicUniformNorm u≤ν⁻¹*‖laplaceCLM hk hα₁.le χ ν u‖ :=
    hu.trans (mul_le_mul_of_nonneg_left hv
      (inv_nonneg.mpr hν.le))
  exact (hD' u).trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) hD.le).trans_eq (by ring))

end SphereProductHolder

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
