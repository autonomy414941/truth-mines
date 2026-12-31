/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicDividedJetFlatness
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.EuclideanHorizonJetInduction

/-!
# Full generator-jet calculus in the actual affine chart

The Euclidean-norm coordinate tuple is exactly the same tuple as the
native affine-chart coordinates. Transfer the established full-list
jet algebra through that norm equivalence, and use the genuine radial
division recurrence in the original chart. This retains arbitrary
angular derivatives and arbitrary radial orders simultaneously.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-- The actual iterated coordinate derivative in affine-chart norm. -/
def chartIterPartial : List I→(E→ℝ)→E→ℝ
  | [],f=>f
  | i::L,f=>D i (chartIterPartial L f)

lemma chartIterPartial_smooth {U:Set E} (hU:IsOpen U) {f:E→ℝ}
    (hf:ContDiffOn ℝ ∞ f U) : ∀ L:List I,ContDiffOn ℝ ∞ (chartIterPartial L f) U
  | []=>hf
  | i::L=>D_smooth hU (chartIterPartial_smooth hU hf L) i

lemma iterPderiv5_euclidean_chart {U:Set E} (hU:IsOpen U) {f:E→ℝ}
    (hf:ContDiffOn ℝ ∞ f U) (L:List I) {x:Vec5} (hx:euclideanCoordinates5 x∈U) :
    iterPderiv5 L (f∘euclideanCoordinates5) x =
      chartIterPartial L f (euclideanCoordinates5 x) := by
  induction L generalizing x with
  | nil=>rfl
  | cons i L ih=>
    change pderiv5 i (iterPderiv5 L (f∘euclideanCoordinates5)) x=_
    rw [pderiv5_congr_nhds (f₂:=chartIterPartial L f∘euclideanCoordinates5) _ i]
    · exact pderiv5_comp_euclideanCoordinates5
        (((chartIterPartial_smooth hU hf L).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) i
    · filter_upwards [(hU.preimage euclideanCoordinates5.continuous).mem_nhds hx] with y hy
      exact ih hy

lemma chartIterPartial_replicate (i:I) (n:ℕ) (f:E→ℝ) :
    chartIterPartial (List.replicate n i) f=(D i)^[n] f := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change D i (chartIterPartial (List.replicate n i) f)=(D i)^[n+1] f
    rw [ih,Function.iterate_succ_apply']

def AllGeneratorFlat (U:Set E) (f:E→ℝ) : Prop :=
  ∀ m:ℕ,IsUFlatUpTo (euclideanCoordinates5 ⁻¹' U) m (f∘euclideanCoordinates5)

/-- Equivalence with smoothness and all transverse derivatives of the
generator derivative. Tangential differentiation is justified by
the previously established full mixed-list theorem. -/
theorem allGeneratorFlat_iff {U:Set E} (hU:IsOpen U) {f:E→ℝ} :
    AllGeneratorFlat U f ↔ ContDiffOn ℝ ∞ f U ∧
      ∀ n:ℕ,∀ z∈U,z 1=0→(D 1)^[n] (D 0 f) z=0 := by
  let V:=euclideanCoordinates5 ⁻¹' U
  have hV:IsOpen V := hU.preimage euclideanCoordinates5.continuous
  constructor
  · intro h
    have hf : ContDiffOn ℝ ∞ f U := by
      have he: f=(f∘euclideanCoordinates5)∘euclideanCoordinates5.symm := by
        funext z; simp
      rw [he]
      exact (h 0).1.comp euclideanCoordinates5.symm.contDiff.contDiffOn (fun z hz=>by
        change euclideanCoordinates5 (euclideanCoordinates5.symm z)∈U
        simpa using hz)
    refine ⟨hf,?_⟩
    intro n z hz hr
    let x:=euclideanCoordinates5.symm z
    have hx:x∈V:=by change euclideanCoordinates5 x∈U; simpa [x] using hz
    have hx0:x 1=0:=by
      rw [←euclideanCoordinates5_apply,show euclideanCoordinates5 x=z by simp [x],hr]
    have hflat:iterPderiv5 (List.replicate n 1) (pderiv5 0 (f∘euclideanCoordinates5)) x=0 :=
      (h n).2.2 _ (by simp) x hx hx0
    have heq : pderiv5 0 (f∘euclideanCoordinates5)=ᶠ[𝓝 x] D 0 f∘euclideanCoordinates5 := by
      filter_upwards [hV.mem_nhds hx] with y hy
      exact pderiv5_comp_euclideanCoordinates5
        (((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))) 0
    rw [iterPderiv5_congr_nhds _ heq,iterPderiv5_euclidean_chart hU (D_smooth hU hf 0) _
      (show euclideanCoordinates5 x∈U from hx),chartIterPartial_replicate] at hflat
    simpa [x] using hflat
  · rintro ⟨hf,hflat⟩ m
    have hs : ContDiffOn ℝ ∞ (f∘euclideanCoordinates5) V :=
      hf.comp euclideanCoordinates5.contDiff.contDiffOn (fun _ h=>h)
    refine ⟨hs,isHorFlatUpTo_of_replicate5 hV (contDiffOn_pderiv5_of_isOpen hV hs 0) ?_⟩
    intro n _ x hx hx0
    have heq : pderiv5 0 (f∘euclideanCoordinates5)=ᶠ[𝓝 x] D 0 f∘euclideanCoordinates5 := by
      filter_upwards [hV.mem_nhds hx] with y hy
      exact pderiv5_comp_euclideanCoordinates5
        (((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))) 0
    rw [iterPderiv5_congr_nhds _ heq,iterPderiv5_euclidean_chart hU (D_smooth hU hf 0) _
      (show euclideanCoordinates5 x∈U from hx),chartIterPartial_replicate]
    exact hflat n _ hx hx0

lemma AllGeneratorFlat.mul {U:Set E} (hU:IsOpen U) {f g:E→ℝ}
    (hf:AllGeneratorFlat U f) (hg:AllGeneratorFlat U g) :
    AllGeneratorFlat U (fun z=>f z*g z) := fun m=>
  (hf m).mul (hU.preimage euclideanCoordinates5.continuous) (hg m)

lemma AllGeneratorFlat.add {U:Set E} (hU:IsOpen U) {f g:E→ℝ}
    (hf:AllGeneratorFlat U f) (hg:AllGeneratorFlat U g) :
    AllGeneratorFlat U (fun z=>f z+g z) := fun m=>
  (hf m).add (hU.preimage euclideanCoordinates5.continuous) (hg m)

lemma AllGeneratorFlat.D {U:Set E} (hU:IsOpen U) {f:E→ℝ}
    (hf:AllGeneratorFlat U f) (i:I) :
    AllGeneratorFlat U (D i f) := by
  have hs:ContDiffOn ℝ ∞ f U:=((allGeneratorFlat_iff hU).mp hf).1
  intro m
  have hp : IsUFlatUpTo (euclideanCoordinates5 ⁻¹' U) m (pderiv5 i (f∘euclideanCoordinates5)) := by
    let V:=euclideanCoordinates5 ⁻¹' U
    have hV:IsOpen V:=hU.preimage euclideanCoordinates5.continuous
    have hm:=hf (m+1)
    refine ⟨contDiffOn_pderiv5_of_isOpen hV hm.1 i,?_,?_⟩
    · exact contDiffOn_pderiv5_of_isOpen hV (contDiffOn_pderiv5_of_isOpen hV hm.1 i) 0
    · intro L hL z hz hr
      have he:iterPderiv5 L (pderiv5 0 (pderiv5 i (f∘euclideanCoordinates5))) z =
          iterPderiv5 (L++[i]) (pderiv5 0 (f∘euclideanCoordinates5)) z := by
        rw [iterPderiv5_append]
        have heq : pderiv5 0 (pderiv5 i (f∘euclideanCoordinates5))=ᶠ[𝓝 z]
            pderiv5 i (pderiv5 0 (f∘euclideanCoordinates5)) := by
          filter_upwards [hV.mem_nhds hz] with y hy
          exact TruthMines.Core.Geometry.Lorentzian.Coordinate.partial_comm basisVec5 hV hm.1 hy 0 i
        exact iterPderiv5_congr_nhds L heq
      rw [he]
      exact hm.2.2 _ (by simp only [List.count_append,List.count_cons,List.count_nil]; split <;> omega) z hz hr
  exact hp.congr_on (hU.preimage euclideanCoordinates5.continuous) (fun z hz=>
    pderiv5_comp_euclideanCoordinates5 (((hs.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))) i)

lemma AllGeneratorFlat.radialDivision {U:Set E} {R:ℝ} (hU:IsOpen U)
    {f:E→ℝ} (hf:AllGeneratorFlat (radialCylinder U R) f)
    (h0:∀ z∈radialCylinder U R,z 1=0→f z=0) :
    AllGeneratorFlat (radialCylinder U R) (radialDivision f) := by
  obtain ⟨hs,hflat⟩:=(allGeneratorFlat_iff (radialCylinder_open hU R)).mp hf
  exact (allGeneratorFlat_iff (radialCylinder_open hU R)).mpr
    ⟨radialDivision_smooth hU hs,radialDivision_preserves_generator_flatness hU hs h0 hflat⟩

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
