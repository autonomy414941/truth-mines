/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingChart4Block5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma chart4PullbackChristoffel_tangent {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) (a b c : Fin 3) :
    Coordinate.christoffel pderiv4 (chart4PullbackMetric S g) (embedBelt3_4CLM x)
      c.succ a.succ b.succ=christoffel3 (S.sectionChartMetric3 g) x c a b := by
  unfold christoffel3 Coordinate.christoffel
  rw [chart4PullbackMetric_atSection S g hx,blockDiag13Mat4_inv (sectionChartMetric3_det_ne_zero D hx),
    Fin.sum_univ_succ]
  simp only [blockDiag13Mat4,Fin.succ_ne_zero,↓reduceDIte,zero_mul,zero_add,Fin.pred_succ]
  simp_rw [chart4PullbackMetric_tangential_deriv D.vacuum hx]

/-- Coordinate scalar Hessian, for the actual finite-coordinate Levi-Civita metric. -/
def covHess4 (G : Vec4→Matrix (Fin 4) (Fin 4) ℝ) (f : Vec4→ℝ)
    (q : Vec4) (a b : Fin 4) : ℝ :=
  pderiv4 a (pderiv4 b f) q-∑ c : Fin 4, Coordinate.christoffel pderiv4 G q c a b*pderiv4 c f q

lemma pderiv4_smooth {U : Set Vec4} (hU : IsOpen U) {f : Vec4→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (a : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 a f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

lemma chart4_frame (v : Vec4) : v=∑ i : Fin 4, proj4CLM i v • basisVec4 i := vec4_eq_sum_basis v

lemma chart4_partial_comp (S : CompactT2HorizonShell3) {f : Vec4→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.U_shell)
    {w : Vec4} (hw : w∈collarBelt4Box S) (a : Fin 4) :
    pderiv4 a (fun z => f (collarBeltChart4 S z)) w =
      ∑ i : Fin 4, chart4Jac S w i a*pderiv4 i f (collarBeltChart4 S w) :=
  partialAlong_comp basisVec4 proj4CLM chart4_frame (isOpen_collarBelt4Box S)
    S.isOpen_shell (collarBeltChart4_smooth S) (collarBeltChart4_maps S) hf hw a

lemma pderiv4_sum_mul {U : Set Vec4} (hU : IsOpen U)
    {x : Vec4} (hx : x∈U) (a : Fin 4)
    {f g : Fin 4→Vec4→ℝ}
    (hf : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U)
    (hg : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (g i) U) :
    pderiv4 a (fun z => ∑ i : Fin 4, f i z*g i z) x=
      ∑ i : Fin 4, (pderiv4 a (f i) x*g i x+f i x*pderiv4 a (g i) x) := by
  have hd (i : Fin 4) := ((hf i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have he (i : Fin 4) := ((hg i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  unfold pderiv4 Coordinate.partialAlong
  rw [fderiv_fun_sum (A := fun i z => f i z*g i z) (fun i _ => (hd i).fun_mul (he i)),_root_.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [fderiv_fun_mul (hd i) (he i)]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

private lemma hessianPullbackAlgebra4 (J : Matrix (Fin 4) (Fin 4) ℝ)
    (G : Fin 4→Fin 4→Fin 4→ℝ) (g : Fin 4→ℝ) (df : Fin 4→ℝ)
    (ddf : Fin 4→Fin 4→ℝ) (a b : Fin 4) :
    (∑ j, (((∑ r, J j r*g r)-∑ i,∑ k, G j i k*J i a*J k b)*df j+
        J j b*(∑ i, J i a*ddf i j)))-
      ∑ r, g r*(∑ j, J j r*df j)=
      ∑ i,∑ j, (ddf i j-∑ c, G c i j*df c)*J i a*J j b := by
  simp only [Fin.sum_univ_four]
  ring

lemma covHess4_chart_pullback {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {f : Vec4→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.U_shell)
    {x : Vec3} (hx : x∈beltDomain3) (a b : Fin 4) :
    let w := embedBelt3_4CLM x
    let q := sectionChartPoint S x
    covHess4 (chart4PullbackMetric S g) (fun z => f (collarBeltChart4 S z)) w a b=
      ∑ i : Fin 4, ∑ j : Fin 4, covHess4 (ambientSectionMetric S g) f q i j*
        chart4Jac S w i a*chart4Jac S w j b := by
  intro w q
  let J := chart4Jac S
  let U := collarBelt4Box S
  let F := collarBeltChart4 S
  have hU := isOpen_collarBelt4Box S
  have hw : w∈U := embedBelt3_4_mem S hx
  have hFq : F w=q := collarBeltChart4_section S x
  have hGn : (ambientSectionMetric S g (F w)).det≠0 := by
    rw [hFq]
    exact (sectionGramMat4_posDef D (sectionChartPoint_mem S hx)).det_pos.ne'
  have hgn : (chart4PullbackMetric S g w).det≠0 := by
    rw [chart4PullbackMetric_atSection S g hx,blockDiag13Mat4_det]
    exact sectionChartMetric3_det_ne_zero D hx
  have hJ (i : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => J z i b) U :=
    smooth_jacobian_entry basisVec4 proj4CLM hU (collarBeltChart4_smooth S) i b
  have hgJ (i : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => pderiv4 i f (F z)) U :=
    (pderiv4_smooth S.isOpen_shell hf i).comp (collarBeltChart4_smooth S) (collarBeltChart4_maps S)
  have hfirst : (pderiv4 b (fun z => f (F z)))=ᶠ[𝓝 w]
      (fun z => ∑ j : Fin 4, J z j b*pderiv4 j f (F z)) := by
    filter_upwards [hU.mem_nhds hw] with z hz
    exact chart4_partial_comp S hf hz b
  have hsecond : pderiv4 a (pderiv4 b (fun z => f (F z))) w=
      ∑ j : Fin 4, (pderiv4 a (fun z => J z j b) w*pderiv4 j f (F w)+
        J w j b*(∑ i : Fin 4, J w i a*pderiv4 i (pderiv4 j f) (F w))) := by
    unfold pderiv4 Coordinate.partialAlong at hfirst ⊢
    rw [hfirst.fderiv_eq]
    change pderiv4 a (fun z => ∑ j : Fin 4,J z j b*pderiv4 j f (F z)) w=_
    rw [pderiv4_sum_mul hU hw a hJ hgJ]
    exact sum_congr rfl fun j _ => by
      rw [chart4_partial_comp S (pderiv4_smooth S.isOpen_shell hf j) hw a]
      rfl
  have hΓ (j : Fin 4) :
      pderiv4 a (fun z => J z j b) w=
        (∑ r : Fin 4, J w j r*Coordinate.christoffel pderiv4 (chart4PullbackMetric S g) w r a b)-
        ∑ i : Fin 4,∑ k : Fin 4, Coordinate.christoffel pderiv4 (ambientSectionMetric S g) (F w) j i k*J w i a*J w k b :=
    Coordinate.christoffel_pullback basisVec4 proj4CLM chart4_frame hU S.isOpen_shell
      (collarBeltChart4_smooth S) (collarBeltChart4_maps S)
      (ambientSectionMetric_smooth D.vacuum) (fun _ h => ambientSectionMetric_symm D.vacuum h)
      (fun _ _ => rfl) hw hgn hGn j a b
  unfold covHess4
  change pderiv4 a (pderiv4 b (fun z => f (F z))) w-_=_
  rw [hsecond]
  simp_rw [hΓ,chart4_partial_comp S hf hw,hFq]
  rw [show collarBeltChart4 S w=q from hFq]
  exact hessianPullbackAlgebra4 (J w)
    (Coordinate.christoffel pderiv4 (ambientSectionMetric S g) q)
    (fun r => Coordinate.christoffel pderiv4 (chart4PullbackMetric S g) w r a b)
    (fun i => pderiv4 i f q) (fun i j => pderiv4 i (pderiv4 j f) q) a b

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
