/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCylinderSkew
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Exact coefficient extension for the compact chart tests

A single angular/radial cutoff is identically one in a
neighborhood of the compact spatial support of a test. Extending
the local periodic coefficients by a constant outside the chart
therefore changes none of the actual derivatives in the
weighted identities. A positive local density is extended by
one and remains positive. The extension can depend on the
compact test support; no bounds on its artificial transition
region enter the estimate.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix Function
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

/-- An actual smooth spatial cutoff equal to one on an open
neighborhood of a compact subset. -/
theorem exists_cyl_spatial_cutoff {W K:Set E4} (hW:IsOpen W)
    (hK:IsCompact K) (hKW:K⊆W) :
    ∃ (V:Set E4) (χ:E4→ℝ),IsOpen V ∧ K⊆V ∧
      ContDiff ℝ ∞ χ ∧ tsupport χ⊆W ∧
      (∀ y,0≤χ y ∧ χ y≤1) ∧ (∀ y∈V,χ y=1) := by
  obtain ⟨V,hV,hKV,hVW⟩:=normal_exists_closure_subset hK.isClosed hW hKW
  obtain ⟨O,hO,hVO,hOW⟩:=normal_exists_closure_subset isClosed_closure hW hVW
  obtain ⟨χ,hχ,hrange,hsupp,hone⟩:=
    exists_contDiff_support_eq_eq_one_iff (n:=(⊤:ℕ∞)) hO isClosed_closure hVO
  refine ⟨V,χ,hV,hKV,hχ,?_,?_ ,?_⟩
  · simpa [tsupport,hsupp] using hOW
  · exact fun y=>hrange ⟨y,rfl⟩
  · exact fun y hy=>(hone y).mp (subset_closure hy)

def cylCoefficientPaste (χ:E4→ℝ) (f:E→ℝ) (b:ℝ) (z:E) : ℝ :=
  χ (proj4 z)*f z+(1-χ (proj4 z))*b

lemma cylCoefficientPaste_smooth {W:Set E4} (hW:IsOpen W)
    {χ:E4→ℝ} (hχ:ContDiff ℝ ∞ χ) (hχW:tsupport χ⊆W)
    {f:E→ℝ} (hf:ContDiffOn ℝ ∞ f (proj4 ⁻¹' W)) (b:ℝ) :
    ContDiff ℝ ∞ (cylCoefficientPaste χ f b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz:proj4 z∈W
  · have hs:= (hχ.comp contDiff_proj4).contDiffAt (x:=z)
    unfold cylCoefficientPaste
    exact (hs.mul (hf.contDiffAt ((hW.preimage continuous_proj4).mem_nhds hz))).add
      ((contDiffAt_const.sub hs).mul contDiffAt_const)
  · have hnot:proj4 z∉tsupport χ:=fun h=>hz (hχW h)
    have he:cylCoefficientPaste χ f b=ᶠ[𝓝 z] (fun _ :E=>b) := by
      filter_upwards [(isClosed_closure.isOpen_compl.preimage continuous_proj4).mem_nhds
        (show proj4 z ∈ (tsupport χ)ᶜ from hnot)] with y hy
      have h0:χ (proj4 y)=0:=notMem_support.mp fun hm=>hy (subset_closure hm)
      simp [cylCoefficientPaste,h0]
    exact contDiffAt_const.congr_of_eventuallyEq he

lemma cylCoefficientPaste_periodic {P:ℝ} {W:Set E4}
    {χ:E4→ℝ} (hχW:tsupport χ⊆W)
    {f:E→ℝ}
    (hf:∀ v:ℝ,∀ y∈W,f (embed4 (v+P) y)=f (embed4 v y)) (b:ℝ) (v:ℝ) (y:E4) :
    cylCoefficientPaste χ f b (embed4 (v+P) y)=cylCoefficientPaste χ f b (embed4 v y) := by
  unfold cylCoefficientPaste
  simp only [proj4_embed4]
  by_cases hy:y∈W
  · rw [hf v y hy]
  · have hχ:χ y=0:=notMem_support.mp fun hm=>hy (hχW (subset_closure hm))
    simp [hχ]

theorem cylCoefficientPaste_coeff {P:ℝ} {W:Set E4} (hW:IsOpen W)
    {χ:E4→ℝ} (hχ:ContDiff ℝ ∞ χ) (hχW:tsupport χ⊆W)
    {f:E→ℝ} (hf:ContDiffOn ℝ ∞ f (proj4 ⁻¹' W))
    (hper:∀ v:ℝ,∀ y∈W,f (embed4 (v+P) y)=f (embed4 v y)) (b:ℝ) :
    CylCoeff P (cylCoefficientPaste χ f b) :=
  ⟨cylCoefficientPaste_smooth hW hχ hχW hf b,cylCoefficientPaste_periodic hχW hper b⟩

lemma cylCoefficientPaste_pos {W:Set E4} {χ:E4→ℝ}
    (hχ:∀ y,0≤χ y∧χ y≤1) (hχW:tsupport χ⊆W)
    {f:E→ℝ} (hf:∀ z∈proj4 ⁻¹' W,0<f z) {b:ℝ} (hb:0<b) (z:E) :
    0<cylCoefficientPaste χ f b z := by
  by_cases hz:proj4 z∈W
  · have hf':0<f z:=hf z hz
    obtain ⟨hp,hq⟩:=hχ (proj4 z)
    unfold cylCoefficientPaste
    by_cases hzero:χ (proj4 z)=0
    · simpa [hzero] using hb
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hp (Ne.symm hzero)) hf')
        (mul_nonneg (sub_nonneg.mpr hq) hb.le)
  · have h0:χ (proj4 z)=0:=notMem_support.mp fun hm=>hz (hχW (subset_closure hm))
    simpa [cylCoefficientPaste,h0] using hb

lemma cylCoefficientPaste_agrees {V:Set E4} (hV:IsOpen V)
    {χ:E4→ℝ} (hχ:∀ y∈V,χ y=1) (f:E→ℝ) (b:ℝ) {z:E} (hz:proj4 z∈V) :
    cylCoefficientPaste χ f b=ᶠ[𝓝 z] f := by
  filter_upwards [(hV.preimage continuous_proj4).mem_nhds hz] with y hy
  simp [cylCoefficientPaste,hχ _ hy]

/-- The actual compact test, extended by zero when its support
lies strictly within the local cylinder. -/
theorem cylLocalTest_extend {P:ℝ} {W K:Set E4} (hW:IsOpen W) (hK:IsCompact K) (hKW:K⊆W)
    {f:E→ℝ} (hf:ContDiffOn ℝ ∞ f (proj4 ⁻¹' W))
    (hper:∀ v:ℝ,∀ y∈W,f (embed4 (v+P) y)=f (embed4 v y))
    (hzero:∀ z: E,proj4 z∈W → proj4 z∉K→f z=0) :
    ∃ u:E→ℝ,CylTest P u ∧ (∀ z,proj4 z∈W→u z=f z) ∧ (∀ z,proj4 z∉K→u z=0) := by
  obtain ⟨V,χ,hV,hKV,hχ,hχW,hrange,h1⟩:=exists_cyl_spatial_cutoff hW hK hKW
  let u:=cylCoefficientPaste χ f 0
  have hc:=cylCoefficientPaste_coeff hW hχ hχW hf hper 0
  have h0(z:E) (hz:proj4 z∉K):u z=0 := by
    by_cases hy:proj4 z∈W
    · simp [u,cylCoefficientPaste,hzero z hy hz]
    · have hχ0:χ (proj4 z)=0:=notMem_support.mp fun hm=>hy (hχW (subset_closure hm))
      simp [u,cylCoefficientPaste,hχ0]
  refine ⟨u,⟨hc.smooth,hc.periodic,⟨K,hK,h0⟩⟩,?_,h0⟩
  intro z hz
  by_cases hk:proj4 z∈K
  · simp [u,cylCoefficientPaste,h1 _ (hKV hk)]
  · rw [h0 z hk,hzero z hz hk]

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
