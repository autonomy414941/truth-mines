/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicScalarDivergence
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogMetric

/-!
# Scalar-wave localization with the actual normalized inverse

The cutoff error is the exact scalar-wave product rule. In the
log chart each inverse-metric component carries the two matching
basis scale factors. They cancel the coordinate growth when the
error is expressed in scaled derivatives. This identity is
independent of the weight or the angular partition.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

lemma D_product {V:Set E} (hV:IsOpen V) {f g:E→ℝ}
    (hf:ContDiffOn ℝ ∞ f V) (hg:ContDiffOn ℝ ∞ g V)
    {z:E} (hz:z∈V) (a:I):
    D a (fun y=>f y*g y) z=D a f z*g z+f z*D a g z :=
  Coordinate.partialAlong_mul e
    ((hf.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp))
    ((hg.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)) a

lemma D_product_second {V:Set E} (hV:IsOpen V) {f g:E→ℝ}
    (hf:ContDiffOn ℝ ∞ f V) (hg:ContDiffOn ℝ ∞ g V)
    {z:E} (hz:z∈V) (a b:I):
    D a (D b (fun y=>f y*g y)) z=
      D a (D b f) z*g z+f z*D a (D b g) z+
        (D b f z*D a g z+D a f z*D b g z) :=by
  have he:D b (fun y=>f y*g y)=ᶠ[𝓝 z](fun y=>D b f y*g y+f y*D b g y):=by
    filter_upwards [hV.mem_nhds hz] with y hy
    exact D_product hV hf hg hy b
  have hdf:=D_smooth hV hf b
  have hdg:=D_smooth hV hg b
  rw [D_congr_nhds he]
  rw [show D a (fun y=>D b f y*g y+f y*D b g y) z=
    D a (fun y=>D b f y*g y) z+D a (fun y=>f y*D b g y) z from
      Coordinate.partialAlong_add e
        (((hdf.mul hg).contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp))
        (((hf.mul hdg).contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)) a,
    D_product hV hdf hg hz a,D_product hV hf hdg hz a]
  ring

theorem coordinateScalarWave_product {V:Set E} (hV:IsOpen V)
    (m:MetricField) {f g:E→ℝ} (hf:ContDiffOn ℝ ∞ f V) (hg:ContDiffOn ℝ ∞ g V)
    {z:E} (hz:z∈V):
    coordinateScalarWave m (fun y=>f y*g y) z=
      g z*coordinateScalarWave m f z+f z*coordinateScalarWave m g z+
      ∑ a:I,∑ b:I,(m z)⁻¹ a b*(D a f z*D b g z+D a g z*D b f z) :=by
  unfold coordinateScalarWave
  simp_rw [D_product_second hV hf hg hz,D_product hV hf hg hz]
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  have he(a b:I):
      (∑ k:I,Coordinate.christoffel D m z k a b*(D k f z*g z))=
      g z*∑ k:I,Coordinate.christoffel D m z k a b*D k f z:=by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _=>by ring
  have he'(a b:I):
      (∑ k:I,Coordinate.christoffel D m z k a b*(f z*D k g z))=
      f z*∑ k:I,Coordinate.christoffel D m z k a b*D k g z:=by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _=>by ring
  simp only [he,he',mul_sub,Finset.sum_sub_distrib]
  simp only [←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>by ring

/-- Scaling a diagonal inverse entry changes only the two matching
first derivatives, not the scalar-wave product identity. -/
lemma coordinateScalarWave_product_scaled {V:Set E} (hV:IsOpen V)
    (M:MetricField) {f g:E→ℝ} (hf:ContDiffOn ℝ ∞ f V) (hg:ContDiffOn ℝ ∞ g V)
    {z:E} (hz:z∈V) (Q:Matrix I I ℝ) (d:I→ℝ)
    (hQ:(M z)⁻¹=Matrix.diagonal d*Q*Matrix.diagonal d):
    coordinateScalarWave M (fun y=>f y*g y) z=
      g z*coordinateScalarWave M f z+f z*coordinateScalarWave M g z+
        ∑ a:I,∑ b:I,Q a b*((d a*D a f z)*(d b*D b g z)+(d a*D a g z)*(d b*D b f z)) :=by
  rw [coordinateScalarWave_product hV M hf hg hz]
  congr 1
  rw [hQ]
  refine Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>?_
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  ring

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

theorem chartLogScalarWave_product {Ω δ:ℝ} {m:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω m Γ k δ) {U:Set E} {R:ℝ}
    (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1)
    {f g:E→ℝ} (hf:ContDiffOn ℝ ∞ f (c.chartLogDomain Γ U R))
    (hG:ContDiffOn ℝ ∞ g (c.chartLogDomain Γ U R)) {z:E} (hz:z∈c.chartLogDomain Γ U R):
    let M:=c.chartLogMetric m Γ sgn
    let Q:=(c.chartScaledBlock m Γ (c.chartAffineFromLog Γ sgn z))⁻¹
    let Dsc:=fun (a:I) (f:E→ℝ)=>logBasisScale z a*D a f z
    coordinateScalarWave M (fun y=>f y*g y) z=
      g z*coordinateScalarWave M f z+f z*coordinateScalarWave M g z+
        ∑ a:I,∑ b:I,Q a b*(Dsc a f*Dsc b g+Dsc a g*Dsc b f) :=by
  intro M Q Dsc
  exact coordinateScalarWave_product_scaled (c.chartLogDomain_open hg.smooth_Γ hR hU hsub)
    M hf hG hz Q (logBasisScale z) (c.chartLogMetric_inverse hg hR hsub htrans hs hz)

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
