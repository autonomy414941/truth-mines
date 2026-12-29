/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Matrix.Basic

@[expose] public noncomputable section

open Finset
open scoped InnerProductSpace

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-- The pointwise identity behind the covariant Rellich multiplier.
The derivative of the quadratic energy in direction W consists of one
coefficient derivative and two equal covariant derivative terms, by
the symmetry of the actual principal coefficient matrix G. -/
lemma metric_quadratic_directional_rule {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G dG : ι → ι → ℝ) (z dz : ι → E)
    (hG : ∀ i j, G i j=G j i) :
    (∑ i,∑ j,(dG i j*⟪z i,z j⟫_ℝ + G i j*(⟪dz i,z j⟫_ℝ+⟪z i,dz j⟫_ℝ)))=
      (∑ i,∑ j,dG i j*⟪z i,z j⟫_ℝ)+2*∑ i,⟪(∑ j,G i j • z j),dz i⟫_ℝ := by
  have hswap : (∑ i,∑ j,G i j*⟪z i,dz j⟫_ℝ)=
      ∑ i,∑ j,G i j*⟪dz i,z j⟫_ℝ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hG j i,real_inner_comm (z j) (dz i)]
  simp only [mul_add,Finset.sum_add_distrib,sum_inner,real_inner_smul_left]
  rw [hswap]
  have he : (∑ i,∑ j,G i j*⟪dz i,z j⟫_ℝ)=
      ∑ i,∑ j,G i j*⟪z j,dz i⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (dz i) (z j)]
  rw [he]
  ring

/-- Pointwise metric-corrected multiplier identity after the divergence
product rule. All vector quantities lie in the actual positive fibre
metric; no self-adjoint realization of an unbounded operator is used.

Here p is the unconjugated divergence, w=Wu, z=Vu, dz=W(Vu),
comm=[V,W]u, F=Gz, j=div W, H=G_DD, dλ=Dλ, and
dweight=W(λ²H). The two large brackets on the right are the divergence
of F·(Wu-bu) and the divergence of c/2·(λ²H|u|²−zᵀGz),
respectively; the remaining terms are the coercive interior identity. -/
theorem metric_corrected_multiplier_pointwise
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p u w : E) (F z dz comm : ι → E)
    (b lam H dlam j dweight dmetric : ℝ) :
    ⟪p+ (2*lam) • w+(lam^2*H+dlam*H+lam*j) • u,w-b • u⟫_ℝ =
      (⟪p,w-b • u⟫_ℝ+∑ i,⟪F i,dz i+comm i-b • z i⟫_ℝ) +
      (1/2:ℝ)*(j*(lam^2*H*⟪u,u⟫_ℝ-∑ i,⟪F i,z i⟫_ℝ)+
        dweight*⟪u,u⟫_ℝ+2*lam^2*H*⟪u,w⟫_ℝ-
        (dmetric+2*∑ i,⟪F i,dz i⟫_ℝ))+
      ((1/2:ℝ)*dmetric+(j/2+b)*∑ i,⟪F i,z i⟫_ℝ-
        (∑ i,⟪F i,comm i⟫_ℝ)+2*lam*⟪w,w⟫_ℝ+
        (dlam*H+lam*j-2*b*lam)*⟪u,w⟫_ℝ-
        ((dweight+j*lam^2*H)/2+b*(lam^2*H+dlam*H+lam*j))*⟪u,u⟫_ℝ) := by
  simp only [inner_add_left,inner_sub_right,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [real_inner_comm w u]
  ring

/-- A quantitative completed-square form of the strictly subcritical
principal angular quadratic. Its coercivity constant is explicit and
does not depend on the arithmetic type of the frequencies. -/
lemma subcritical_principal_quadratic {b d e : ℝ}
    (he₁ : e<b)
    (hgap : d^2≤4*(b-e)*(1-b-e)) (n x : ℝ) :
    e*(n^2+x^2)≤(1-b)*n^2-d*n*x+b*x^2 := by
  have hp : 0<b-e := sub_pos.mpr he₁
  have hsq := sq_nonneg (2*(b-e)*x-d*n)
  have hgap' := mul_nonneg (sub_nonneg.mpr hgap) (sq_nonneg n)
  have hs : 0≤4*(b-e)*((1-b-e)*n^2-d*n*x+(b-e)*x^2) := by
    nlinarith only [hsq,hgap']
  have hz : 0≤(1-b-e)*n^2-d*n*x+(b-e)*x^2 :=
    nonneg_of_mul_nonneg_right hs (by positivity)
  linarith

/-- Uniform principal coercivity from precisely the strict subcritical
threshold in the multiplier construction. -/
theorem exists_subcritical_principal_coercivity {b d : ℝ}
    (hb : b<1/2) (hsub : d^2<2*b) :
    ∃ e>0,∀ n x : ℝ,e*(n^2+x^2)≤(1-b)*n^2-d*n*x+b*x^2 := by
  have hb₀ : 0<b := by nlinarith [sq_nonneg d]
  let gap := 4*b*(1-b)-d^2
  have hg : 0<gap := by
    dsimp [gap]
    nlinarith [mul_pos hb₀ (sub_pos.mpr hb)]
  let e := min (b/2) (gap/8)
  have he : 0<e := lt_min (by positivity) (by positivity)
  have heb : e≤b/2 := min_le_left _ _
  have heg : e≤gap/8 := min_le_right _ _
  refine ⟨e,he,fun n x => subcritical_principal_quadratic (by linarith) ?_ n x⟩
  dsimp [gap] at heg
  nlinarith [sq_nonneg e]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
