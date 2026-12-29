/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BoostMetricQuotients5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma bilinForm5_add_right (M : Matrix (Fin 5) (Fin 5) ℝ) (u v w : Vec5) :
    bilinForm5 M u (v+w)=bilinForm5 M u v+bilinForm5 M u w := by
  unfold bilinForm5
  simp only [Fin.sum_univ_five,PiLp.add_apply]
  ring

lemma bilinForm5_smul_right (M : Matrix (Fin 5) (Fin 5) ℝ) (c : ℝ) (u v : Vec5) :
    bilinForm5 M u (c • v)=c*bilinForm5 M u v := by
  unfold bilinForm5
  simp only [Fin.sum_univ_five,PiLp.smul_apply,smul_eq_mul]
  ring

def boostTangent4 (S : CompactT2HorizonShell3) (x w : Vec5) : Vec4 :=
  S.tangentProj4 (proj4 x) (proj4 w)

def boostNormalCoeff5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (x w : Vec5) : ℝ :=
  collingFactor5 S g x*⟪S.gradR4 (proj4 x),proj4 w⟫_ℝ+
    fderiv ℝ (collingFactor4 S g) (proj4 x) (boostTangent4 S x w)

def boostMixedCoeff5 (B : Fin 4→Vec5→ℝ) (x w : Vec5) : ℝ :=
  ∑ i : Fin 4,proj4 w i*B i x

/-- This is the smooth extension of the actual boosted metric
contraction, retaining the physical normalization of the null pair. -/
def boostMetricExtensionPair5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (A : Vec5→ℝ) (B : Fin 4→Vec5→ℝ) (x u v : Vec5) : ℝ :=
  u 0*v 0*A x+
    u 0*(boostMixedCoeff5 B x v+boostNormalCoeff5 S g x v)+
    v 0*(boostMixedCoeff5 B x u+boostNormalCoeff5 S g x u)+
    bilinForm5 (g x) (embed4_5 0 (boostTangent4 S x u)) (embed4_5 0 (boostTangent4 S x v))

lemma boostTangent4_sum (S : CompactT2HorizonShell3) (x w : Vec5) :
    embed4_5 0 (boostTangent4 S x w)=
      ∑ i : Fin 4,proj4 w i • boostTangentVec5 S i x := by
  have hproj : S.tangentProj4 (proj4 x) (proj4 w)=
      ∑ i : Fin 4,proj4 w i • S.tangentProj4 (proj4 x) (basisVec4 i) := by
    simp_rw [←tangentProj4CLM_apply]
    conv_lhs=>rw [vec4_eq_sum_basis (proj4 w)]
    simp only [map_sum,map_smul]
  rw [boostTangent4,hproj]
  ext i; fin_cases i <;> simp [boostTangentVec5,Fin.sum_univ_four,embed4_5,mkVec5]

lemma boostMetric_mixed_eval
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {B : Fin 4→Vec5→ℝ}
    (hB : ∀ i x,x∈S.collarDomain5→
      bilinForm5 (g x) (horizonNullGen5 x) (boostTangentVec5 S i x)=calR5 S g x*B i x)
    {x : Vec5} (hx : x∈S.collarDomain5) (w : Vec5) :
    bilinForm5 (g x) (horizonNullGen5 x) (embed4_5 0 (boostTangent4 S x w))=
      calR5 S g x*boostMixedCoeff5 B x w := by
  rw [boostTangent4_sum]
  have hsum : bilinForm5 (g x) (horizonNullGen5 x) (∑ i : Fin 4,proj4 w i • boostTangentVec5 S i x)=
      ∑ i : Fin 4,proj4 w i*bilinForm5 (g x) (horizonNullGen5 x) (boostTangentVec5 S i x) := by
    simp only [Fin.sum_univ_four,bilinForm5_add_right,bilinForm5_smul_right]
  rw [hsum]
  simp_rw [hB _ _ hx]
  unfold boostMixedCoeff5
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _=>by ring

lemma calibratedBoostVector5_decompose (S : CompactT2HorizonShell3) (g : Sym2Field5) (x w : Vec5) :
    calibratedBoostVector5 S g x w=
      (w 0/calR5 S g x) • horizonNullGen5 x+embed4_5 0 (boostTangent4 S x w)+
      (calR5 S g x*boostNormalCoeff5 S g x w) • S.radialDir5 x := by
  unfold calibratedBoostVector5 calibratedBoostSpatial4 boostTangent4 boostNormalCoeff5
    collingFactor5 calR5 horizonNullGen5 CompactT2HorizonShell3.radialDir5
  ext i; fin_cases i <;> simp [embed4_5,mkVec5,basisVec5,EuclideanSpace.single,boostTangent4] <;> ring <;> exact Or.inl trivial

/-- The extended metric is exactly the true pullback at each nonzero
calibrated radius. In particular, no metric transition is chosen
artificially at the polar axes. -/
theorem boostMetricExtensionPair5_eq
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hA : ∀ x∈S.collarDomain5,g x 0 0=(calR5 S g x)^2*A x)
    (hB : ∀ i x,x∈S.collarDomain5→
      bilinForm5 (g x) (horizonNullGen5 x) (boostTangentVec5 S i x)=calR5 S g x*B i x)
    {x : Vec5} (hx : x∈S.collarDomain5) (hρ : calR5 S g x≠0) (u v : Vec5) :
    bilinForm5 (g x) (calibratedBoostVector5 S g x u) (calibratedBoostVector5 S g x v)=
      boostMetricExtensionPair5 S g A B x u v := by
  let K := horizonNullGen5 x
  let L := S.radialDir5 x
  let U := embed4_5 0 (boostTangent4 S x u)
  let V := embed4_5 0 (boostTangent4 S x v)
  have hsym := (D.vacuum.lorentzian x hx).isSymm
  have hKK : bilinForm5 (g x) K K=(calR5 S g x)^2*A x := by
    have h := hA x hx
    simpa [K,bilinForm5,horizonNullGen5,basisVec5,EuclideanSpace.single,Fin.sum_univ_five] using h
  have hKV : bilinForm5 (g x) K V=calR5 S g x*boostMixedCoeff5 B x v :=
    boostMetric_mixed_eval hB hx v
  have hKL : bilinForm5 (g x) K L=1 := by
    rw [bilinForm5_symm hsym,D.gaussian_null_gauge x hx]
    simp [K,horizonNullGen5,basisVec5,EuclideanSpace.single]
  have hLK : bilinForm5 (g x) L K=1 := by rw [bilinForm5_symm hsym,hKL]
  have hLL : bilinForm5 (g x) L L=0 := by rw [D.gaussian_null_gauge x hx]; rfl
  have hLV : bilinForm5 (g x) L V=0 := by rw [D.gaussian_null_gauge x hx]; rfl
  have hUL : bilinForm5 (g x) U L=0 := by rw [bilinForm5_symm hsym,D.gaussian_null_gauge x hx]; rfl
  have hUK : bilinForm5 (g x) U K=calR5 S g x*boostMixedCoeff5 B x u := by rw [bilinForm5_symm hsym]; exact boostMetric_mixed_eval hB hx u
  rw [calibratedBoostVector5_decompose,calibratedBoostVector5_decompose]
  change bilinForm5 (g x) ((u 0/calR5 S g x) • K+U+(calR5 S g x*boostNormalCoeff5 S g x u) • L)
    ((v 0/calR5 S g x) • K+V+(calR5 S g x*boostNormalCoeff5 S g x v) • L)=_
  simp only [bilinForm5_add_left,bilinForm5_add_right,bilinForm5_smul_left,bilinForm5_smul_right,hKK,hKV,
    hKL,hLK,hLL,hLV,hUL,hUK,mul_zero,add_zero,mul_one]
  unfold boostMetricExtensionPair5
  change _=u 0*v 0*A x+u 0*(boostMixedCoeff5 B x v+boostNormalCoeff5 S g x v)+
    v 0*(boostMixedCoeff5 B x u+boostNormalCoeff5 S g x u)+bilinForm5 (g x) U V
  field_simp [hρ]
  ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
