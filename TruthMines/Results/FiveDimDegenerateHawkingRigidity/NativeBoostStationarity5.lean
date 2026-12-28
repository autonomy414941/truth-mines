/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostEquivariance5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-- Differentiating the actual combined time/torus flow yields the
exact torus Lie derivative as minus the generator-time derivative.
No separate axial invariance is assumed. -/
theorem stationary_generator_metric_relation5
    {S : CompactT2HorizonShell3} {M : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (hM : ∀ i j,ContDiffOn ℝ ∞ (fun z=>M z i j) S.collarDomain5)
    (hInv : ∀ t : ℝ,∀ z∈S.collarDomain5,pullbackSym2_5 (stationaryFlow5 Ω₁ Ω₂ t) M z=M z)
    {x : Vec5} (hx : x∈S.collarDomain5) (i j : Fin 5) :
    lieDerivMetric5 (fun z=>Ω₁ • torusGen1_5 z+Ω₂ • torusGen2_5 z) M x i j=
      -pderiv5 0 (fun z=>M z i j) x := by
  let F:=stationaryFlow5 Ω₁ Ω₂
  let J:=fun t=>jacobianMat5 (F t) x
  let X:=stationaryGen5 Ω₁ Ω₂
  let Z:VecField5:=fun z=>Ω₁ • torusGen1_5 z+Ω₂ • torusGen2_5 z
  have hF0 : F 0 x=x := stationaryFlow5_zero Ω₁ Ω₂ x
  have hJ0 : J 0=1 := by
    unfold J F
    rw [jacobianMat5_stationaryFlow5_eq,jacobianMat5_rotT2_5_eq]
    ext a b; fin_cases a <;> fin_cases b <;> simp
  have hgen (a : Fin 5) : HasDerivAt (fun t=>F t x a) (X x a) 0 :=
    hasDerivAt_stationaryFlow5_zero Ω₁ Ω₂ x a
  have hJac (a b : Fin 5) : HasDerivAt (fun t=>J t a b) (pderiv5 b (fun z=>Z z a) x) 0 := by
    unfold J F
    simp_rw [jacobianMat5_stationaryFlow5_eq]
    exact hasDerivAt_jacobian_rotT2_5_zero Ω₁ Ω₂ x a b
  have hdM (a b : Fin 5) :
      HasDerivAt (fun t=>M (F t x) a b)
        (∑ k : Fin 5,X x k*pderiv5 k (fun z=>M z a b) x) 0 := by
    have hd : DifferentiableAt ℝ (fun z=>M z a b) (F 0 x) := by
      rw [hF0]
      exact ((hM a b).contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp)
    have hc:=hasDerivAt_comp_vec5 hd (hasDerivAt_vec5_of_coords hgen)
    simpa only [hF0] using hc
  have hsum : HasDerivAt (fun t=>∑ a : Fin 5,∑ b : Fin 5,J t a i*M (F t x) a b*J t b j)
    (∑ a : Fin 5,∑ b : Fin 5,((pderiv5 i (fun z=>Z z a) x*M x a b+
      J 0 a i*(∑ k : Fin 5,X x k*pderiv5 k (fun z=>M z a b) x))*J 0 b j+
      J 0 a i*M x a b*pderiv5 j (fun z=>Z z b) x)) 0 := by
    refine HasDerivAt.fun_sum fun a _=>HasDerivAt.fun_sum fun b _=>?_
    simpa only [hF0] using (((hJac a i).fun_mul (hdM a b)).fun_mul (hJac b j))
  have he : (fun t=>∑ a : Fin 5,∑ b : Fin 5,J t a i*M (F t x) a b*J t b j)=(fun _=>M x i j) := by
    funext t
    have he : pullbackSym2_5 (F t) M x i j=M x i j := congrFun (congrFun (hInv t x hx) i) j
    rw [←he]
    unfold pullbackSym2_5 J
    rw [Coordinate.pullback_entry]
    exact Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>by ring
  rw [he] at hsum
  have hz:=hsum.unique (hasDerivAt_const (0:ℝ) (M x i j))
  rw [hJ0] at hz
  have hX (k : Fin 5) : X x k=Z x k+basisVec5 0 k := by
    unfold X Z stationaryGen5 horizonNullGen5
    simp [PiLp.add_apply,add_comm,add_assoc]
  simp_rw [hX] at hz
  change lieDerivMetric5 Z M x i j=-pderiv5 0 (fun z=>M z i j) x
  unfold lieDerivMetric5
  simp only [Matrix.one_apply,Fin.sum_univ_five] at hz ⊢
  fin_cases i <;> fin_cases j <;> simp [basisVec5,EuclideanSpace.single] at hz ⊢ <;> linear_combination hz

/-- In the actual boost coefficient, the apparently singular torus
Lie derivative is flat to every radial order. -/
theorem nativeBoostMetricExtension_torusLie_flat5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    (i j : Fin 5) :
    AmbientFlat5 S.collarDomain5 S.horizonSet5
      (fun x=>lieDerivMetric5 (fun z=>Ω₁ • torusGen1_5 z+Ω₂ • torusGen2_5 z)
        (nativeBoostMetricExtension5 S g A B) x i j) := by
  have hf := (nativeBoostMetricExtension_timeFlat5 D hAs hBs hA hB i j).flat
  have hN := hf.mul_left S.isOpen_collarDomain5 (fun _ h=>h.1) (contDiffOn_const (c:=(-1:ℝ)))
  apply hN.congr_on S.isOpen_collarDomain5 (fun _ h=>h.1)
  intro z hz
  have he := stationary_generator_metric_relation5 (nativeBoostMetricExtension_smooth5 D hAs hBs)
    (fun t z hz=>nativeBoostMetricExtension_stationary5 D hAs hBs hA hB t hz) hz i j
  change -1*pderiv5 0 (fun x=>nativeBoostMetricExtension5 S g A B x i j) z=
    lieDerivMetric5 (fun x=>Ω₁ • torusGen1_5 x+Ω₂ • torusGen2_5 x) (nativeBoostMetricExtension5 S g A B) z i j
  rw [he]
  ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
