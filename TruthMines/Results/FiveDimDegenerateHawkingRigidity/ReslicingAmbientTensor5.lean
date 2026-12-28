/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingRayColumns5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def spatialG4 (g : Sym2Field5) (q : Vec4) (i j : Fin 4) : ℝ :=
  g (embed4_5 0 q) i.succ j.succ

lemma spatialG4_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) (i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q => spatialG4 g q i j) S.U_shell :=
  (hg.smooth i.succ j.succ).comp embedSection_smooth.contDiffOn (embedSection_maps S)

lemma spatialG4_pair_eq (g : Sym2Field5) (q V W : Vec4) :
    bilinForm5 (g (embed4_5 0 q)) (embed4_5 0 V) (embed4_5 0 W)=
      ∑ i : Fin 4, ∑ j : Fin 4, spatialG4 g q i j*V i*W j := by
  unfold bilinForm5 spatialG4
  simp [Fin.sum_univ_five,Fin.sum_univ_four,embed4_5,mkVec5]

/-- First physical radial derivative of the induced metric on the
section, with the true derivative of the ray tangent retained. -/
def ambientJPair (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (q V W : Vec4) : ℝ :=
  (1/2:ℝ)*∑ i : Fin 4,∑ j : Fin 4,
    ((∑ k : Fin 4,S.gradR4 q k*pderiv4 k (fun q => spatialG4 g q i j) q)*V i*W j+
    spatialG4 g q i j*(fderiv ℝ S.gradR4 q V i)*W j+
    spatialG4 g q i j*V i*(fderiv ℝ S.gradR4 q W j))

lemma ambientJPair_deriv_ray {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) {q : Vec4} (hq : q∈S.U_shell)
    (V W : Vec4) :
    HasDerivAt (fun r : ℝ =>
      bilinForm5 (g (embed4_5 0 (radialRay S r q)))
        (embed4_5 0 (radialRayTangent S r q V))
        (embed4_5 0 (radialRayTangent S r q W)))
      (2*ambientJPair S g q V W) 0 := by
  let ν := S.gradR4 q
  let dV := fderiv ℝ S.gradR4 q V
  let dW := fderiv ℝ S.gradR4 q W
  have hr : HasDerivAt (fun r : ℝ => radialRay S r q) ν 0 := by
    have hh := (hasDerivAt_id (0:ℝ)).smul_const ν
    rw [one_smul] at hh
    exact hh.const_add q
  have hg' (i j : Fin 4) : HasDerivAt (fun r : ℝ => spatialG4 g (radialRay S r q) i j)
      (∑ k : Fin 4, ν k*pderiv4 k (fun q => spatialG4 g q i j) q) 0 := by
    have hd : DifferentiableAt ℝ (fun q => spatialG4 g q i j) (radialRay S 0 q) := by
      simpa [radialRay] using ((spatialG4_smooth hg i j).contDiffAt (S.isOpen_shell.mem_nhds hq)).differentiableAt (by simp)
    simpa [radialRay] using hasDerivAt_comp_vec4 hd hr
  have hV (i : Fin 4) : HasDerivAt (fun r : ℝ => radialRayTangent S r q V i) (dV i) 0 := by
    have h := (hasDerivAt_id (0:ℝ)).mul_const (dV i)
    rw [one_mul] at h
    exact h.const_add (V i)
  have hW (j : Fin 4) : HasDerivAt (fun r : ℝ => radialRayTangent S r q W j) (dW j) 0 := by
    have h := (hasDerivAt_id (0:ℝ)).mul_const (dW j)
    rw [one_mul] at h
    exact h.const_add (W j)
  have hterm (i j : Fin 4) :
      HasDerivAt (fun r : ℝ => spatialG4 g (radialRay S r q) i j*
        radialRayTangent S r q V i*radialRayTangent S r q W j)
        ((∑ k : Fin 4,ν k*pderiv4 k (fun q => spatialG4 g q i j) q)*V i*W j+
          spatialG4 g q i j*dV i*W j+spatialG4 g q i j*V i*dW j) 0 := by
    have h := ((hg' i j).mul (hV i)).mul (hW j)
    change HasDerivAt (fun r : ℝ => spatialG4 g (radialRay S r q) i j*
      radialRayTangent S r q V i*radialRayTangent S r q W j) _ 0 at h
    convert h using 1
    simp [radialRay,radialRayTangent,dV,dW]
    ring
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) (fun i _ => HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) (fun j _ => hterm i j))
  have heq : (fun r : ℝ => bilinForm5 (g (embed4_5 0 (radialRay S r q)))
       (embed4_5 0 (radialRayTangent S r q V)) (embed4_5 0 (radialRayTangent S r q W)))=
      fun r => ∑ i : Fin 4, ∑ j : Fin 4, spatialG4 g (radialRay S r q) i j*
        radialRayTangent S r q V i*radialRayTangent S r q W j :=
    funext fun r => spatialG4_pair_eq g _ _ _
  rw [heq]
  convert h using 1
  unfold ambientJPair
  ring

lemma transverseJ_eq_ambientPair {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) (a b : Fin 3) :
    transverseJ S g x a b =
      ambientJPair S g (sectionChartPoint S x) (sectionChartTangent S x b) (sectionChartTangent S x a) := by
  let q := sectionChartPoint S x
  let V := sectionChartTangent S x b
  let W := sectionChartTangent S x a
  let z := embedBelt3_5CLM x
  obtain ⟨hz,hz1⟩ := embedBelt3_5_mem_collarBeltRegSet5 D hx
  have hsm := contDiffOn_collarBeltMetric5 S D.vacuum.smooth (spatialIdx5 b) (spatialIdx5 a)
  have hd := hasDerivAt_along_basis5 (isOpen_collarBeltBox5 S) hsm hz.1 1
  let f : ℝ→ℝ := fun r => bilinForm5 (g (embed4_5 0 (radialRay S r q)))
    (embed4_5 0 (radialRayTangent S r q V)) (embed4_5 0 (radialRayTangent S r q W))
  have hOpen : IsOpen {r : ℝ | z+r • basisVec5 1∈collarBeltBox5 S} :=
    (isOpen_collarBeltBox5 S).preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hmem : (0:ℝ)∈{r : ℝ | z+r • basisVec5 1∈collarBeltBox5 S} := by simpa [z] using hz.1
  have hev : (fun r : ℝ => collarBeltMetric5 S g (z+r • basisVec5 1) (spatialIdx5 b) (spatialIdx5 a))=ᶠ[𝓝 (0:ℝ)] f := by
    filter_upwards [hOpen.mem_nhds hmem] with r hr
    let w := z+r • basisVec5 1
    have hw : w∈collarBeltBox5 S := hr
    have hw' : w=mkVec5 0 r (x 0) (x 1) (x 2) := by
      ext i
      fin_cases i <;> simp [w,z,embedBelt3_5CLM_eq_mkVec5,mkVec5,basisVec5,EuclideanSpace.single]
    have hpr : projBelt5_3 w=x := by
      rw [hw']
      ext i
      fin_cases i <;> simp [projBelt5_3,mkVec3,mkVec5]
    have hΦ : collarBeltChart5 S w=embed4_5 0 (radialRay S r q) := by
      rw [hw']
      simp [q,sectionChartPoint,collarBeltChart5,radialRay,mkVec5]
    have h1 : w 1=r := by rw [hw']; simp [mkVec5]
    change collarBeltMetric5 S g w (spatialIdx5 b) (spatialIdx5 a)=f r
    unfold collarBeltMetric5
    rw [pullbackSym2_5_eq_bilinForm5_colJ5,colJ5_collarBeltChart5_ray_spatial S hw b,
      colJ5_collarBeltChart5_ray_spatial S hw a,hpr,hΦ,h1]
  have hh := hd.congr_of_eventuallyEq hev.symm
  have hf := ambientJPair_deriv_ray D.vacuum (sectionChartPoint_mem S hx).1 V W
  have he := hh.unique hf
  unfold transverseJ
  change (1/2:ℝ)*pderiv5 1 (fun w => collarBeltMetric5 S g w (spatialIdx5 b) (spatialIdx5 a)) z=_
  rw [he]
  ring

def ambientRescaledTwistPair (S : CompactT2HorizonShell3) (g : Sym2Field5) (q V : Vec4) : ℝ :=
  S.horizonTwistForm5 g (embed4_5 0 q) (embed4_5 0 V)+2*fderiv ℝ (ambientNormalizedF S g) q V

lemma ambientRescaledTwist_eq_belt {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) (a : Fin 3) :
    rescaledTwist S g x a=ambientRescaledTwistPair S g (sectionChartPoint S x) (sectionChartTangent S x a) := by
  obtain ⟨hz,hz1⟩ := embedBelt3_5_mem_collarBeltRegSet5 D hx
  have hcol := colJ5_collarBeltChart5_ray_spatial S hz.1 a
  rw [projBelt5_3_embedBelt3_5,hz1] at hcol
  simp only [radialRayTangent,zero_smul,add_zero] at hcol
  have hev : normalizedBeltF S g=ᶠ[𝓝 x] fun y => ambientNormalizedF S g (sectionChartPoint S y) := by
    filter_upwards [isOpen_beltDomain3.mem_nhds hx] with y hy
    exact (ambientNormalizedF_eq_belt D hy).symm
  have hdF := ((ambientNormalizedF_smooth D.vacuum).contDiffAt
    (S.isOpen_shell.mem_nhds (sectionChartPoint_mem S hx).1)).differentiableAt (by simp)
  have hdX := ((sectionChartPoint_smooth S).contDiffAt
    (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp)
  have hh := hdF.hasFDerivAt.comp x hdX.hasFDerivAt
  change HasFDerivAt (fun y => ambientNormalizedF S g (sectionChartPoint S y)) _ x at hh
  unfold rescaledTwist nativeTwist ambientRescaledTwistPair
  rw [beltBeta_eq_twist D hx a,hcol,pderiv3_congr_at hev a]
  change _+2*fderiv ℝ (fun y => ambientNormalizedF S g (sectionChartPoint S y)) x (basisVec3 a)=_
  rw [hh.fderiv]
  rfl

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
