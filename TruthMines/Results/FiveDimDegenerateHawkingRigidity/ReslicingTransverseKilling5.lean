/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingInvariantCoefficients5

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def covHess (γ : Vec3→Matrix (Fin 3) (Fin 3) ℝ) (f : Vec3→ℝ)
    (x : Vec3) (a b : Fin 3) : ℝ :=
  covDerivCovec3 γ (fun x b => pderiv3 b f x) x a b

def rescaledHorizonTensor (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (x : Vec3) (a b : Fin 3) : ℝ :=
  ricci3 (S.sectionChartMetric3 g) x a b -
  (1/2:ℝ)*(covDerivCovec3 (S.sectionChartMetric3 g) (rescaledTwist S g) x a b+
    covDerivCovec3 (S.sectionChartMetric3 g) (rescaledTwist S g) x b a) -
  (1/2:ℝ)*rescaledTwist S g x a*rescaledTwist S g x b

def rescaledTransverseJ (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec3) (a b : Fin 3) :=
  normalizedBeltA S g x*transverseJ S g x a b

lemma pd3_add {f g : Vec3→ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : Fin 3) :
    pderiv3 a (fun y => f y+g y) x=pderiv3 a f x+pderiv3 a g x := by
  unfold pderiv3 Coordinate.partialAlong
  change (fderiv ℝ (f+g) x) (basisVec3 a)=_
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  rfl

lemma pd3_const_mul (r : ℝ) {f : Vec3→ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (a : Fin 3) :
    pderiv3 a (fun y => r*f y) x=r*pderiv3 a f x := by
  unfold pderiv3 Coordinate.partialAlong
  have hh := hf.hasFDerivAt.const_mul r
  change HasFDerivAt (fun y => r*f y) _ x at hh
  rw [hh.fderiv]
  rfl

lemma pd3_mul {f g : Vec3→ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : Fin 3) :
    pderiv3 a (fun y => f y*g y) x=f x*pderiv3 a g x+pderiv3 a f x*g x := by
  unfold pderiv3 Coordinate.partialAlong
  have hh := hf.hasFDerivAt.mul hg.hasFDerivAt
  change HasFDerivAt (fun y => f y*g y) _ x at hh
  rw [hh.fderiv]
  simp [mul_comm,smul_eq_mul]

lemma pd3_exp_neg {f : Vec3→ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (a : Fin 3) :
    pderiv3 a (fun y => Real.exp (-f y)) x= -Real.exp (-f x)*pderiv3 a f x := by
  unfold pderiv3 Coordinate.partialAlong
  have hh := hf.hasFDerivAt.neg.exp
  change HasFDerivAt (fun y => Real.exp (-f y)) _ x at hh
  rw [hh.fderiv]
  simp [smul_eq_mul]

lemma normalizedBeltA_partial {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) (a : Fin 3) :
    pderiv3 a (normalizedBeltA S g) x= -normalizedBeltA S g x*pderiv3 a (normalizedBeltF S g) x :=
  pd3_exp_neg (((normalizedBeltF_smooth D).contDiffAt (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp)) a

lemma normalizedBeltA_second {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) (a b : Fin 3) :
    pderiv3 a (pderiv3 b (normalizedBeltA S g)) x=
      normalizedBeltA S g x*(pderiv3 a (normalizedBeltF S g) x*pderiv3 b (normalizedBeltF S g) x-
        pderiv3 a (pderiv3 b (normalizedBeltF S g)) x) := by
  let A := normalizedBeltA S g
  let F := normalizedBeltF S g
  have hev : pderiv3 b A =ᶠ[𝓝 x] fun y => -A y*pderiv3 b F y := by
    filter_upwards [isOpen_beltDomain3.mem_nhds hx] with y hy
    exact normalizedBeltA_partial D hy b
  rw [pderiv3_congr_at hev a]
  have hdA : DifferentiableAt ℝ A x := ((normalizedBeltA_smooth D).contDiffAt (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp)
  have hdF : DifferentiableAt ℝ (pderiv3 b F) x := ((contDiffOn_pderiv3 isOpen_beltDomain3 (normalizedBeltF_smooth D) b).contDiffAt
    (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp)
  have hdneg : DifferentiableAt ℝ (fun y => -A y) x := hdA.neg
  rw [pd3_mul hdneg hdF]
  have hneg : pderiv3 a (fun y => -A y) x= -pderiv3 a A x := by
    unfold pderiv3 Coordinate.partialAlong
    have hh := hdA.hasFDerivAt.neg
    change HasFDerivAt (fun y=>-A y) _ x at hh
    rw [hh.fderiv]
    rfl
  rw [hneg,normalizedBeltA_partial D hx]
  ring

lemma normalizedBeltA_hess {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) (a b : Fin 3) :
    covHess (S.sectionChartMetric3 g) (normalizedBeltA S g) x a b =
      normalizedBeltA S g x*(pderiv3 a (normalizedBeltF S g) x*pderiv3 b (normalizedBeltF S g) x-
        covHess (S.sectionChartMetric3 g) (normalizedBeltF S g) x a b) := by
  unfold covHess covDerivCovec3
  change pderiv3 a (pderiv3 b (normalizedBeltA S g)) x - _ = _
  rw [normalizedBeltA_second D hx]
  simp_rw [normalizedBeltA_partial D hx,Fin.sum_univ_three]
  ring

lemma rescaledTwist_covDeriv {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) (a b : Fin 3) :
    covDerivCovec3 (S.sectionChartMetric3 g) (rescaledTwist S g) x a b=
      covDerivCovec3 (S.sectionChartMetric3 g) (nativeTwist S g) x a b+
      2*covHess (S.sectionChartMetric3 g) (normalizedBeltF S g) x a b := by
  unfold covDerivCovec3 covHess rescaledTwist
  have hβ := ((nativeTwist_smooth D b).contDiffAt
    (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp)
  have hF := ((contDiffOn_pderiv3 isOpen_beltDomain3 (normalizedBeltF_smooth D) b).contDiffAt
    (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp)
  rw [pd3_add hβ (hF.const_mul 2),pd3_const_mul 2 hF]
  simp only [covDerivCovec3,Fin.sum_univ_three]
  ring

lemma covHess_symmetric {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {f : Vec3→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3)
    {x : Vec3} (hx : x∈beltDomain3) (a b : Fin 3) :
    covHess (S.sectionChartMetric3 g) f x a b=covHess (S.sectionChartMetric3 g) f x b a := by
  unfold covHess covDerivCovec3
  have h := Coordinate.partial_comm basisVec3 isOpen_beltDomain3 hf hx a b
  change pderiv3 a (pderiv3 b f) x=pderiv3 b (pderiv3 a f) x at h
  rw [h]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by
    have hh : christoffel3 (S.sectionChartMetric3 g) x c a b=christoffel3 (S.sectionChartMetric3 g) x c b a :=
      Coordinate.christoffel_symm basisVec3 isOpen_beltDomain3
        (fun y hy => sectionChartMetric3_isSymm D hy) hx c a b
    rw [hh]

lemma rescaledHorizonTensor_relation {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) (a b : Fin 3) :
    -(1/2:ℝ)*normalizedBeltA S g x*nativeHorizonTensor S g x a b =
      covHess (S.sectionChartMetric3 g) (normalizedBeltA S g) x a b+
      (1/2:ℝ)*(rescaledTwist S g x a*pderiv3 b (normalizedBeltA S g) x+
        rescaledTwist S g x b*pderiv3 a (normalizedBeltA S g) x)-
      (1/2:ℝ)*normalizedBeltA S g x*rescaledHorizonTensor S g x a b := by
  unfold nativeHorizonTensor rescaledHorizonTensor
  rw [rescaledTwist_covDeriv D hx a b,rescaledTwist_covDeriv D hx b a,
    normalizedBeltA_hess D hx,normalizedBeltA_partial D hx a,normalizedBeltA_partial D hx b,
    covHess_symmetric D (normalizedBeltF_smooth D) hx b a]
  unfold rescaledTwist
  ring

theorem vacuum_transverseKilling_identity {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) (a b : Fin 3) :
    beltLie Ω₁ Ω₂ (fun y => rescaledTransverseJ S g y a b) x =
      covHess (S.sectionChartMetric3 g) (normalizedBeltA S g) x a b+
      (1/2:ℝ)*(rescaledTwist S g x a*pderiv3 b (normalizedBeltA S g) x+
        rescaledTwist S g x b*pderiv3 a (normalizedBeltA S g) x)-
      (1/2:ℝ)*normalizedBeltA S g x*rescaledHorizonTensor S g x a b := by
  rw [←rescaledHorizonTensor_relation D hx]
  have hA := ((normalizedBeltA_smooth D).contDiffAt (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp)
  have hJ := ((transverseJ_smooth D a b).contDiffAt (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp)
  have hh := hA.hasFDerivAt.mul hJ.hasFDerivAt
  change HasFDerivAt (fun y => rescaledTransverseJ S g y a b) _ x at hh
  unfold beltLie
  rw [hh.fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  rw [normalizedBeltA_drift D hx]
  have hj := vacuum_transverseJ_equation D hx a b
  linarith [congr_arg (fun t => normalizedBeltA S g x*t) hj]

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
