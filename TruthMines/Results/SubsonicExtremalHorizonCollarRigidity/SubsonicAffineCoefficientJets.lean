/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicAllGeneratorJets

/-!
# The actual affine coefficient fields have all generator jets

The affine metric and connection have the previously proved
all-order generator jet property. The scaled metric and
transported regular frame coefficients preserve it under signed
division, finite algebra and genuine matrix inversion. This
supplies the smooth extensions needed to control scaled
derivatives on compact chart strips, including at the horizon.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity

lemma AllGeneratorFlat.mono {U V:Set E} (hU:IsOpen U) (hV:IsOpen V)
    {f:E→ℝ} (hf:AllGeneratorFlat U f) (hsub:V⊆U) : AllGeneratorFlat V f := by
  obtain ⟨hs,h⟩:=(allGeneratorFlat_iff hU).mp hf
  exact (allGeneratorFlat_iff hV).mpr ⟨hs.mono hsub,fun n z hz hr=>h n z (hsub hz) hr⟩

lemma AllGeneratorFlat.neg {U:Set E} (hU:IsOpen U) {f:E→ℝ} (hf:AllGeneratorFlat U f) :
    AllGeneratorFlat U (fun z=> -f z) := fun m=>
  (hf m).neg (hU.preimage euclideanCoordinates5.continuous)

lemma AllGeneratorFlat.sub {U:Set E} (hU:IsOpen U) {f g:E→ℝ}
    (hf:AllGeneratorFlat U f) (hg:AllGeneratorFlat U g) :
    AllGeneratorFlat U (fun z=>f z-g z) := fun m=>
  (hf m).sub (hU.preimage euclideanCoordinates5.continuous) (hg m)

lemma AllGeneratorFlat.sum {U:Set E} (hU:IsOpen U) {ι:Type*} (s:Finset ι) {f:ι→E→ℝ}
    (hf:∀ i∈s,AllGeneratorFlat U (f i)) :
    AllGeneratorFlat U (fun z=>∑ i∈s,f i z) := fun m=>
  IsUFlatUpTo.sum s (hU.preimage euclideanCoordinates5.continuous) (fun i hi=>hf i hi m)

lemma AllGeneratorFlat.const {U:Set E} (hU:IsOpen U) (a:ℝ) :
    AllGeneratorFlat U (fun _=>a) := fun m=>
  isUFlatUpTo_const (hU.preimage euclideanCoordinates5.continuous) m a

lemma AllGeneratorFlat.congr {U:Set E} (hU:IsOpen U) {f g:E→ℝ}
    (hf:AllGeneratorFlat U f) (h:∀ y∈U,f y=g y) :
    AllGeneratorFlat U g := fun m=>
  (hf m).congr_on (hU.preimage euclideanCoordinates5.continuous) (fun y hy=>h _ hy)

lemma allGeneratorFlat_matrix_inverse {U:Set E} (hU:IsOpen U) {G:MetricField}
    (hG:∀ i j,AllGeneratorFlat U (fun z=>G z i j))
    (hd:∀ z∈U,(G z).det≠0) (i j:I) :
    AllGeneratorFlat U (fun z=>(G z)⁻¹ i j) := fun m=>
  isUFlatUpTo_matrix_inv_entry (hU.preimage euclideanCoordinates5.continuous)
    (M:=G∘euclideanCoordinates5) (fun _ hy=>hd _ hy) (fun a b=>hG a b m) i j

lemma AllGeneratorFlat.inv {U:Set E} (hU:IsOpen U) {f:E→ℝ}
    (hf:AllGeneratorFlat U f) (hn:∀ z∈U,f z≠0) :
    AllGeneratorFlat U (fun z=>(f z)⁻¹) := by
  let G:MetricField:=fun z=>Matrix.diagonal (fun _ : I=>f z)
  have hG (i j:I):AllGeneratorFlat U (fun z=>G z i j) := by
    by_cases hij:i=j
    · subst j
      simpa [G,Matrix.diagonal_apply] using hf
    · simpa [G,Matrix.diagonal_apply,hij] using AllGeneratorFlat.const hU 0
  have hd (z:E) (hz:z∈U):(G z).det≠0 := by
    unfold G
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _=>hn z hz
  have h:=allGeneratorFlat_matrix_inverse hU hG hd 0 0
  refine h.congr hU fun z hz=>?_
  let H:Matrix I I ℝ:=Matrix.diagonal (fun _ : I=>(f z)⁻¹)
  have hm:G z*H=1 := by
    unfold G H
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij:i=j
    · subst j; simp [Matrix.diagonal_apply,hn z hz]
    · simp [Matrix.diagonal_apply,Matrix.one_apply,hij]
  have he:(G z)⁻¹=H := by
    calc
      _=(G z)⁻¹*(G z*H) := by rw [hm,mul_one]
      _=H := by rw [←mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hd z hz)),one_mul]
  rw [he]
  simp [H]


namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

theorem chartMetric_allGeneratorFlat {Ω:ℝ} {g:MetricField}
    (hg:GaussianNullVacuumData4 S Ω g) (hΩ:Ω≠0) (i j:I) :
    AllGeneratorFlat c.spacetimeDomain (fun z=>c.metric g z i j) :=
  fun m=>c.euclideanMetric_flat_all hg hΩ m i j

theorem chartConnection_allGeneratorFlat {Ω:ℝ} {g:MetricField}
    (hg:GaussianNullVacuumData4 S Ω g) (hΩ:Ω≠0) (a i j:I) :
    AllGeneratorFlat c.spacetimeDomain (fun z=>c.Γc g z a i j) := by
  intro m
  have h:=c.euclideanConnection_flat_pred hg
    (fun p q=>c.euclideanMetric_flat_all hg hΩ (m+1) p q) a i j
  exact h.congr_on c.euclideanDomain_open (fun z hz=>c.euclideanConnection_eq hg hz a i j)

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
