/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingAdaptedHorizonMetric5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingConnectionVelocity5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def metricDirectional5 (g : Sym2Field5) (x a u v : Vec5) : ℝ :=
  ∑ i : Fin 5,∑ j : Fin 5,(∑ k : Fin 5,a k*pderiv5 k (fun z => g z i j) x)*u i*v j

lemma metricPair_smooth {U : Set Vec5} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g U) (u v : Vec5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => bilinForm5 (g z) u v) U :=
  ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ((hg.smooth i j).mul contDiffOn_const).mul contDiffOn_const

lemma metricDirectional_eq_fderiv {U : Set Vec5} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g U) {x : Vec5} (hx : x∈U) (a u v : Vec5) :
    metricDirectional5 g x a u v=fderiv ℝ (fun z => bilinForm5 (g z) u v) x a := by
  let γ := fun t : ℝ => x+t • a
  have hγ0 : γ 0=x := by simp [γ]
  have hγ : HasDerivAt γ a 0 := by
    have h := (hasDerivAt_id (0:ℝ)).smul_const a
    rw [one_smul] at h
    exact h.const_add x
  have hd (i j : Fin 5) :
      HasDerivAt (fun t => g (γ t) i j) (∑ k : Fin 5,a k*pderiv5 k (fun z => g z i j) x) 0 := by
    have hD : DifferentiableAt ℝ (fun z => g z i j) (γ 0) := by
      rw [hγ0]
      exact ((hg.smooth i j).contDiffAt (hg.isOpen_domain.mem_nhds hx)).differentiableAt (by simp)
    simpa only [hγ0] using hasDerivAt_comp_vec5 hD hγ
  have hterm := HasDerivAt.fun_sum (u:=(univ : Finset (Fin 5))) fun i _ =>
    HasDerivAt.fun_sum (u:=(univ : Finset (Fin 5))) fun j _ => ((hd i j).mul_const (u i)).mul_const (v j)
  have hD : DifferentiableAt ℝ (fun z => bilinForm5 (g z) u v) (γ 0) := by
    rw [hγ0]
    exact (((metricPair_smooth hg u v).contDiffAt (hg.isOpen_domain.mem_nhds hx)).differentiableAt (by simp))
  have h := hD.hasFDerivAt.comp_hasDerivAt 0 hγ
  rw [hγ0] at h
  exact hterm.unique h

lemma metricDirectional_symm {U : Set Vec5} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g U) {x : Vec5} (hx : x∈U) (a u v : Vec5) :
    metricDirectional5 g x a u v=metricDirectional5 g x a v u := by
  rw [metricDirectional_eq_fderiv hg hx,metricDirectional_eq_fderiv hg hx]
  have he : (fun z => bilinForm5 (g z) u v)=ᶠ[𝓝 x] fun z => bilinForm5 (g z) v u := by
    filter_upwards [hg.isOpen_domain.mem_nhds hx] with y hy
    exact bilinForm5_symm (hg.lorentzian y hy).isSymm u v
  rw [he.fderiv_eq]

/-- Koszul's formula for the actual coordinate Levi-Civita connection
against constant vectors, in the native five-dimensional metric. -/
lemma connectionVector5_lowered {U : Set Vec5} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g U) {x : Vec5} (hx : x∈U) (u v w : Vec5) :
    bilinForm5 (g x) (connectionVector5 g x u v) w=
      (1/2:ℝ)*(metricDirectional5 g x u v w+metricDirectional5 g x v u w-
        metricDirectional5 g x w u v) := by
  let Γ := christoffel5 g x
  have hL (a i j : Fin 5) :
      (∑ b : Fin 5,g x a b*Γ b i j)=(1/2:ℝ)*(pderiv5 i (fun y => g y j a) x+
        pderiv5 j (fun y => g y i a) x-pderiv5 a (fun y => g y i j) x) :=
    Coordinate.lower_christoffel pderiv5 (hg.lorentzian x hx).det_neg.ne a i j
  rw [bilinForm5_symm (hg.lorentzian x hx).isSymm]
  unfold bilinForm5 connectionVector5
  simp only [WithLp.equiv_symm_apply,Finset.mul_sum]
  calc
    (∑ a : Fin 5,∑ b : Fin 5,∑ i : Fin 5,∑ j : Fin 5,g x a b*w a*(Γ b i j*u i*v j))=
        ∑ a : Fin 5,∑ i : Fin 5,∑ b : Fin 5,∑ j : Fin 5,g x a b*w a*(Γ b i j*u i*v j) :=
      sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : Fin 5,∑ i : Fin 5,∑ j : Fin 5,∑ b : Fin 5,g x a b*w a*(Γ b i j*u i*v j) :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : Fin 5,∑ i : Fin 5,∑ j : Fin 5,(∑ b : Fin 5,g x a b*Γ b i j)*w a*u i*v j := by
      simp only [Finset.sum_mul]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp_rw [hL]
      unfold metricDirectional5
      simp only [Fin.sum_univ_five]
      ring

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
