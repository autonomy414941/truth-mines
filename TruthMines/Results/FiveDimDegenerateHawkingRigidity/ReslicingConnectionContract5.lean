/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingRadialGeodesic5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

/-- Contract the full connection transformation with a constant source
velocity. The target acceleration and connection are the native ones. -/
theorem connection_pullback_contracted {U V : Set Vec5}
    {F G : Vec5→Vec5} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g V) (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G V)
    (hmF : MapsTo F U V) (hmG : MapsTo G V U) (hl : ∀ x∈U, G (F x)=x)
    (hr : ∀ y∈V, F (G y)=y) {γ : ℝ→Vec5} {t : ℝ} {u : Vec5}
    (ht : γ t∈U) (hγ : HasDerivAt γ u t)
    (ha : HasDerivAt (fun s => fderiv ℝ F (γ s) u)
      (-connectionVector5 g (F (γ t)) (fderiv ℝ F (γ t) u) (fderiv ℝ F (γ t) u)) t) :
    connectionVector5 (pullbackSym2_5 F g) (γ t) u u=0 := by
  let x := γ t
  let J := jacobianMat5 F x
  let H := fun k a b => pderiv5 a (fun z => jacobianMat5 F z k b) x
  let Γ := christoffel5 g (F x)
  let Γ' := christoffel5 (pullbackSym2_5 F g) x
  let w := fderiv ℝ F x u
  let Q := connectionVector5 (pullbackSym2_5 F g) x u u
  have hLor := pullback_lorentzian_of_inverse hU hg.isOpen_domain hf hG hmF hmG hl hr hg.lorentzian
  have hw : J *ᵥ (fun i => u i)=(fun i => w i) :=
    jacobianMat5_mulVec_deriv ((hf.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)) u
  have hD (k b : Fin 5) : HasDerivAt (fun s => jacobianMat5 F (γ s) k b)
      (∑ a : Fin 5,u a*H k a b) t := by
    exact hasDerivAt_comp_vec5
      (((smooth_jacobian_entry basisVec5 proj5CLM hU hf k b).contDiffAt
        (hU.mem_nhds ht)).differentiableAt (by simp)) hγ
  have hvel (k : Fin 5) :
      HasDerivAt (fun s => ∑ b : Fin 5,jacobianMat5 F (γ s) k b*u b)
        (∑ b : Fin 5,(∑ a : Fin 5,u a*H k a b)*u b) t :=
    HasDerivAt.fun_sum (u:=(univ : Finset (Fin 5))) fun b _ => (hD k b).mul_const (u b)
  have he (k : Fin 5) : (fun s => ∑ b : Fin 5,jacobianMat5 F (γ s) k b*u b)=ᶠ[𝓝 t]
      fun s => fderiv ℝ F (γ s) u k := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (hU.mem_nhds ht)] with s hs
    exact congr_fun (jacobianMat5_mulVec_deriv ((hf.contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp)) u) k
  have hacc (k : Fin 5) :
      (∑ b : Fin 5,(∑ a : Fin 5,u a*H k a b)*u b)=
        -(∑ i : Fin 5,∑ j : Fin 5,Γ k i j*w i*w j) := by
    have hh := (proj5CLM k).hasFDerivAt.comp_hasDerivAt t ha
    exact ((hvel k).congr_of_eventuallyEq (he k).symm).unique hh
  have htrans (k a b : Fin 5) :
      H k a b=(∑ l : Fin 5,J k l*Γ' l a b)-∑ i : Fin 5,∑ j : Fin 5,Γ k i j*J i a*J j b := by
    exact Coordinate.christoffel_pullback basisVec5 proj5CLM vec5_eq_sum_proj_basis hU hg.isOpen_domain
      hf hmF hg.smooth (fun y hy => (hg.lorentzian y hy).isSymm) (fun _ _ => rfl)
      ht (hLor x ht).det_neg.ne (hg.lorentzian (F x) (hmF ht)).det_neg.ne k a b
  have hS (k : Fin 5) :
      (∑ b : Fin 5,(∑ a : Fin 5,u a*(∑ l : Fin 5,J k l*Γ' l a b))*u b)=
        ∑ l : Fin 5,J k l*Q l := by
    unfold Q connectionVector5
    simp only [WithLp.equiv_symm_apply,Finset.sum_mul,Finset.mul_sum]
    calc
      (∑ b : Fin 5,∑ a : Fin 5,∑ l : Fin 5,u a*(J k l*Γ' l a b)*u b)=
          ∑ b : Fin 5,∑ l : Fin 5,∑ a : Fin 5,u a*(J k l*Γ' l a b)*u b :=
        sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ l : Fin 5,∑ b : Fin 5,∑ a : Fin 5,u a*(J k l*Γ' l a b)*u b := Finset.sum_comm
      _ = ∑ l : Fin 5,∑ a : Fin 5,∑ b : Fin 5,u a*(J k l*Γ' l a b)*u b :=
        sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := sum_congr rfl fun l _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have hT (k : Fin 5) :
      (∑ b : Fin 5,(∑ a : Fin 5,u a*(∑ i : Fin 5,∑ j : Fin 5,Γ k i j*J i a*J j b))*u b)=
        ∑ i : Fin 5,∑ j : Fin 5,Γ k i j*w i*w j := by
    have hwi (i : Fin 5) : w i=∑ a : Fin 5,J i a*u a := (congr_fun hw i).symm
    simp_rw [hwi,Finset.mul_sum,Finset.sum_mul]
    calc
      (∑ b : Fin 5,∑ a : Fin 5,∑ i : Fin 5,∑ j : Fin 5,u a*(Γ k i j*J i a*J j b)*u b)=
          ∑ a : Fin 5,∑ b : Fin 5,∑ i : Fin 5,∑ j : Fin 5,u a*(Γ k i j*J i a*J j b)*u b :=
        Finset.sum_comm
      _ = ∑ a : Fin 5,∑ i : Fin 5,∑ b : Fin 5,∑ j : Fin 5,u a*(Γ k i j*J i a*J j b)*u b :=
        sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin 5,∑ a : Fin 5,∑ b : Fin 5,∑ j : Fin 5,u a*(Γ k i j*J i a*J j b)*u b :=
        Finset.sum_comm
      _ = ∑ i : Fin 5,∑ a : Fin 5,∑ j : Fin 5,∑ b : Fin 5,u a*(Γ k i j*J i a*J j b)*u b :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin 5,∑ j : Fin 5,∑ a : Fin 5,∑ b : Fin 5,u a*(Γ k i j*J i a*J j b)*u b :=
        sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin 5,∑ j : Fin 5,∑ b : Fin 5,∑ a : Fin 5,u a*(Γ k i j*J i a*J j b)*u b :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring
  have hJQ : J *ᵥ (fun i => Q i)=0 := by
    funext k
    have hh := hacc k
    simp_rw [htrans,mul_sub,Finset.sum_sub_distrib,sub_mul] at hh
    rw [Finset.sum_sub_distrib,hS,hT] at hh
    change (∑ l : Fin 5,J k l*Q l)=0
    linarith
  have hInv := (jacobianMat5_left_right_inv hU hg.isOpen_domain hf hG hmF hmG hl hr).1 x ht
  have hzero : (fun i => Q i)=0 := by
    calc
      _ = (jacobianMat5 G (F x)*J) *ᵥ (fun i => Q i) := by rw [hInv,Matrix.one_mulVec]
      _ = 0 := by rw [←Matrix.mulVec_mulVec,hJQ,Matrix.mulVec_zero]
  ext i
  exact congr_fun hzero i

namespace ReslicingOrbitChart

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    {C : AffineClockChart S g Ω₁ Ω₂} {T : ReslicingGeodesicTube C}
    (B : ReslicingOrbitChart T)

lemma radialPath_geodesic (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) {r : ℝ} (hr : r∈Ioo (-B.ε) B.ε) :
    connectionVector5 B.adaptedMetric (radialPath S q r) (radialVelocity S q) (radialVelocity S q)=0 := by
  have hv : SatisfiesEinsteinVacuum5 g B.target :=
    ⟨B.target_isOpen,fun i j => (D.vacuum.smooth i j).mono B.target_subset,
      fun _ h => D.vacuum.lorentzian _ h.1,fun _ h => D.vacuum.ricci_zero _ h.1⟩
  exact connection_pullback_contracted hv B.source_open (B.forward_smooth D) (B.inverse_smooth D)
    B.forward_maps B.inverse_maps (fun _ h => B.full_left_inv h) (fun _ h => B.full_right_inv h)
      (B.radialPath_source hq hr) (radialPath_deriv q r) (B.radialPath_forward_acceleration D hq hr)

end ReslicingOrbitChart
end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
