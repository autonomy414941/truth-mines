/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingClockInverse5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

abbrev Grad5 := Vec5→L[ℝ] ℝ

/-- Native metric dual of a covector, using all five components of the
actual Lorentzian metric and its genuine nonsingular inverse. -/
def sharp5 (g : Sym2Field5) (x : Vec5) (cov : Grad5) : Vec5 :=
  (WithLp.equiv 2 (Fin 5→ℝ)).symm (fun μ => ∑ ν : Fin 5, (g x)⁻¹ μ ν*cov (basisVec5 ν))

lemma sharp5_coord (g : Sym2Field5) (x : Vec5) (cov : Grad5) (μ : Fin 5) :
    sharp5 g x cov μ=∑ ν : Fin 5,(g x)⁻¹ μ ν*cov (basisVec5 ν) := rfl

lemma covector5_expand (cov : Grad5) (V : Vec5) :
    cov V=∑ i : Fin 5,V i*cov (basisVec5 i) := by
  conv_lhs => rw [vec5_eq_sum_basis V,map_sum]
  simp

lemma sharp5_pair {g : Sym2Field5} {x : Vec5} (hs : (g x).IsSymm) (hn : (g x).det≠0)
    (cov : Grad5) (V : Vec5) :
    bilinForm5 (g x) (sharp5 g x cov) V=cov V := by
  let M := g x
  let Vcov : Fin 5→ℝ := fun i => cov (basisVec5 i)
  let W := M⁻¹.mulVec Vcov
  have hmul : M.mulVec W=Vcov := by
    unfold W
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),Matrix.one_mulVec]
  have hs' (i j : Fin 5) : M i j=M j i := congr_fun (congr_fun hs j) i
  have hW (i : Fin 5) : sharp5 g x cov i=W i := rfl
  rw [covector5_expand cov V]
  unfold bilinForm5
  change (∑ i : Fin 5, ∑ j : Fin 5, M i j*sharp5 g x cov i*V j)=_
  simp_rw [hW]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have he (i : Fin 5) : M i j*W i*V j=V j*(M j i*W i) := by rw [hs' i j]; ring
  simp_rw [he,←Finset.mul_sum]
  change V j*(M.mulVec W) j=_
  rw [hmul]

lemma sharp5_smooth {U : Set Vec5} {g : Sym2Field5} (_hU : IsOpen U)
    (hg : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x i j) U)
    (hn : ∀ x∈U, (g x).det≠0) {cov : Vec5→Grad5}
    (hcov : ContDiffOn ℝ (⊤ : ℕ∞) cov U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => sharp5 g x (cov x)) U := by
  have h (i : Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => sharp5 g x (cov x) i) U := by
    simp only [sharp5_coord]
    exact ContDiffOn.sum fun j _ => (Coordinate.smooth_inv hg hn i j).mul (hcov.clm_apply contDiffOn_const)
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => fun i : Fin 5 => sharp5 g x (cov x) i) U := contDiffOn_pi.mpr h
  exact e.symm.contDiff.comp_contDiffOn hc

def radialCovector5 (S : CompactT2HorizonShell3) (x : Vec5) : Grad5 :=
  fderiv ℝ (fun x => S.r_fn (proj4 x)) x

lemma radialCovector5_eval {S : CompactT2HorizonShell3} {x : Vec5}
    (hx : x∈S.collarDomain5) (V : Vec5) :
    radialCovector5 S x V=@inner ℝ Vec4 _ (S.gradR4 (proj4 x)) (proj4 V) := by
  have hx' : proj4 x∈S.U_shell := hx
  have hd := ((S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hx')).differentiableAt (by simp))
  unfold radialCovector5
  have hp : proj4=(spatialProj45CLM : Vec5→Vec4) :=
    funext fun z => (spatialProj45CLM_apply z).symm
  change fderiv ℝ (S.r_fn ∘ proj4) x V=_
  rw [hp]
  have hd' : DifferentiableAt ℝ S.r_fn (spatialProj45CLM x) := by rw [spatialProj45CLM_apply]; exact hd
  rw [(hd'.hasFDerivAt.comp x spatialProj45CLM.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  rw [spatialProj45CLM_apply,radialGradient_dot]

lemma radialCovector5_smooth (S : CompactT2HorizonShell3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (radialCovector5 S) S.collarDomain5 :=
  (S.smooth_r.comp contDiff_proj4.contDiffOn (fun _ h => h)).fderiv_of_isOpen S.isOpen_collarDomain5 (by simp)

lemma horizon_null_covector {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) {x : Vec5}
    (hx : x∈S.horizonSet5) (V : Vec5) :
    bilinForm5 (g x) (horizonNullGen5 x) V=radialCovector5 S x V := by
  let q := proj4 x
  let ν := S.gradR4 q
  let t := @inner ℝ Vec4 _ ν (proj4 V)
  let W := S.tangentProj4 q (proj4 V)
  have hq : q∈S.U_shell := hx.1
  have htan : @inner ℝ Vec4 _ ν W=0 := S.inner_gradR4_tangentProj4 hq (proj4 V)
  have hdec : V=V 0 • horizonNullGen5 x+embed4_5 0 W+t • S.radialDir5 x := by
    ext i
    fin_cases i <;> simp [horizonNullGen5,basisVec5,EuclideanSpace.single,embed4_5,mkVec5,CompactT2HorizonShell3.radialDir5,
      W,CompactT2HorizonShell3.tangentProj4,q,ν,t,proj4,mkVec4]
  have hnull := D.horizon_generator_null x hx
  have htanG := D.horizon_null_normal x hx (embed4_5 0 W) (by simp) (by simpa using htan)
  have hrad : bilinForm5 (g x) (horizonNullGen5 x) (S.radialDir5 x)=1 := by
    rw [bilinForm5_symm (D.vacuum.lorentzian x hx.1).isSymm,D.gaussian_null_gauge x hx.1]
    simp [horizonNullGen5,basisVec5,EuclideanSpace.single]
  have hl (u v : Vec5) (c : ℝ) :
      bilinForm5 (g x) (horizonNullGen5 x) (u+c • v)=
        bilinForm5 (g x) (horizonNullGen5 x) u+c*bilinForm5 (g x) (horizonNullGen5 x) v := by
    unfold bilinForm5
    simp [Fin.sum_univ_five]
    ring
  have ha (u v : Vec5) :
      bilinForm5 (g x) (horizonNullGen5 x) (u+v)=
        bilinForm5 (g x) (horizonNullGen5 x) u+bilinForm5 (g x) (horizonNullGen5 x) v := by
    simpa using hl u v 1
  have hsm (c : ℝ) : bilinForm5 (g x) (horizonNullGen5 x) (c • horizonNullGen5 x)=0 := by
    have he : bilinForm5 (g x) (horizonNullGen5 x) (c • horizonNullGen5 x)=
        c*bilinForm5 (g x) (horizonNullGen5 x) (horizonNullGen5 x) := by
      simpa [bilinForm5] using hl 0 (horizonNullGen5 x) c
    rw [he,←show quadForm5 (g x) (horizonNullGen5 x)=bilinForm5 (g x) (horizonNullGen5 x) (horizonNullGen5 x) from rfl,hnull,mul_zero]
  rw [radialCovector5_eval hx.1]
  change bilinForm5 (g x) (horizonNullGen5 x) V=t
  rw [hdec,hl,ha,hsm,htanG,hrad,zero_add,mul_one,zero_add]

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
