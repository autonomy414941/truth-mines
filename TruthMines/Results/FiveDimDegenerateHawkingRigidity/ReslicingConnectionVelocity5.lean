/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingConnectionContract5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

/-- The genuine connection transformation along a differentiable source
curve, differentiating the pushforward of a fixed coordinate vector.
This is the non-diagonal form of the geodesic transformation law. -/
theorem connection_pullback_velocity {U V : Set Vec5}
    {F : Vec5→Vec5} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g V) (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hmF : MapsTo F U V)
    {γ : ℝ→Vec5} {t : ℝ} {u v a : Vec5}
    (ht : γ t∈U) (hnd : (pullbackSym2_5 F g (γ t)).det≠0)
    (hγ : HasDerivAt γ u t)
    (ha : HasDerivAt (fun s => fderiv ℝ F (γ s) v) a t) :
    fderiv ℝ F (γ t) (connectionVector5 (pullbackSym2_5 F g) (γ t) u v)=
      a+connectionVector5 g (F (γ t)) (fderiv ℝ F (γ t) u) (fderiv ℝ F (γ t) v) := by
  let x := γ t
  let J := jacobianMat5 F x
  let H := fun k i j => pderiv5 i (fun z => jacobianMat5 F z k j) x
  let Γ := christoffel5 g (F x)
  let Γ' := christoffel5 (pullbackSym2_5 F g) x
  let w := fderiv ℝ F x u
  let z := fderiv ℝ F x v
  let Q := connectionVector5 (pullbackSym2_5 F g) x u v
  have hfd := (hf.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)
  have hw : J *ᵥ (fun i => u i)=(fun i => w i) := jacobianMat5_mulVec_deriv hfd u
  have hz : J *ᵥ (fun i => v i)=(fun i => z i) := jacobianMat5_mulVec_deriv hfd v
  have hD (k j : Fin 5) : HasDerivAt (fun s => jacobianMat5 F (γ s) k j)
      (∑ i : Fin 5,u i*H k i j) t := by
    exact hasDerivAt_comp_vec5
      (((smooth_jacobian_entry basisVec5 proj5CLM hU hf k j).contDiffAt
        (hU.mem_nhds ht)).differentiableAt (by simp)) hγ
  have hvel (k : Fin 5) :
      HasDerivAt (fun s => ∑ j : Fin 5,jacobianMat5 F (γ s) k j*v j)
        (∑ j : Fin 5,(∑ i : Fin 5,u i*H k i j)*v j) t :=
    HasDerivAt.fun_sum (u:=(univ : Finset (Fin 5))) fun j _ => (hD k j).mul_const (v j)
  have he (k : Fin 5) :
      (fun s => ∑ j : Fin 5,jacobianMat5 F (γ s) k j*v j)=ᶠ[𝓝 t] fun s => fderiv ℝ F (γ s) v k := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (hU.mem_nhds ht)] with s hs
    exact congr_fun (jacobianMat5_mulVec_deriv ((hf.contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp)) v) k
  have hacc (k : Fin 5) :
      (∑ j : Fin 5,(∑ i : Fin 5,u i*H k i j)*v j)=a k :=
    ((hvel k).congr_of_eventuallyEq (he k).symm).unique
      ((proj5CLM k).hasFDerivAt.comp_hasDerivAt t ha)
  have htrans (k i j : Fin 5) :
      H k i j=(∑ l : Fin 5,J k l*Γ' l i j)-∑ p : Fin 5,∑ q : Fin 5,Γ k p q*J p i*J q j :=
    Coordinate.christoffel_pullback basisVec5 proj5CLM vec5_eq_sum_proj_basis hU hg.isOpen_domain
      hf hmF hg.smooth (fun y hy => (hg.lorentzian y hy).isSymm) (fun _ _ => rfl)
      ht hnd (hg.lorentzian (F x) (hmF ht)).det_neg.ne k i j
  have hS (k : Fin 5) :
      (∑ b : Fin 5,(∑ i : Fin 5,u i*(∑ l : Fin 5,J k l*Γ' l i b))*v b)=
        ∑ l : Fin 5,J k l*Q l := by
    unfold Q connectionVector5
    simp only [WithLp.equiv_symm_apply,Finset.sum_mul,Finset.mul_sum]
    calc
      (∑ b : Fin 5,∑ i : Fin 5,∑ l : Fin 5,u i*(J k l*Γ' l i b)*v b)=
          ∑ b : Fin 5,∑ l : Fin 5,∑ i : Fin 5,u i*(J k l*Γ' l i b)*v b :=
        sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ l : Fin 5,∑ b : Fin 5,∑ i : Fin 5,u i*(J k l*Γ' l i b)*v b := Finset.sum_comm
      _ = ∑ l : Fin 5,∑ i : Fin 5,∑ b : Fin 5,u i*(J k l*Γ' l i b)*v b :=
        sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun b _ => by ring
  have hT (k : Fin 5) :
      (∑ b : Fin 5,(∑ i : Fin 5,u i*(∑ p : Fin 5,∑ q : Fin 5,Γ k p q*J p i*J q b))*v b)=
        ∑ p : Fin 5,∑ q : Fin 5,Γ k p q*w p*z q := by
    have hwi (p : Fin 5) : w p=∑ i : Fin 5,J p i*u i := (congr_fun hw p).symm
    have hzi (q : Fin 5) : z q=∑ b : Fin 5,J q b*v b := (congr_fun hz q).symm
    simp_rw [hwi,hzi,Finset.mul_sum,Finset.sum_mul]
    calc
      (∑ b : Fin 5,∑ i : Fin 5,∑ p : Fin 5,∑ q : Fin 5,u i*(Γ k p q*J p i*J q b)*v b)=
          ∑ i : Fin 5,∑ b : Fin 5,∑ p : Fin 5,∑ q : Fin 5,u i*(Γ k p q*J p i*J q b)*v b :=
        Finset.sum_comm
      _ = ∑ i : Fin 5,∑ p : Fin 5,∑ b : Fin 5,∑ q : Fin 5,u i*(Γ k p q*J p i*J q b)*v b :=
        sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p : Fin 5,∑ i : Fin 5,∑ b : Fin 5,∑ q : Fin 5,u i*(Γ k p q*J p i*J q b)*v b :=
        Finset.sum_comm
      _ = ∑ p : Fin 5,∑ i : Fin 5,∑ q : Fin 5,∑ b : Fin 5,u i*(Γ k p q*J p i*J q b)*v b :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p : Fin 5,∑ q : Fin 5,∑ i : Fin 5,∑ b : Fin 5,u i*(Γ k p q*J p i*J q b)*v b :=
        sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p : Fin 5,∑ q : Fin 5,∑ b : Fin 5,∑ i : Fin 5,u i*(Γ k p q*J p i*J q b)*v b :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
        sum_congr rfl fun b _ => sum_congr rfl fun i _ => by ring
  ext k
  change fderiv ℝ F x Q k=(a+connectionVector5 g (F x) w z) k
  have hh := hacc k
  simp_rw [htrans,mul_sub,Finset.sum_sub_distrib,sub_mul] at hh
  rw [Finset.sum_sub_distrib,hS,hT] at hh
  have hJQ := congr_fun (jacobianMat5_mulVec_deriv hfd Q) k
  change (∑ l : Fin 5,J k l*Q l)=_ at hJQ
  rw [←hJQ]
  simp only [PiLp.add_apply,connectionVector5,WithLp.equiv_symm_apply]
  linarith

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
