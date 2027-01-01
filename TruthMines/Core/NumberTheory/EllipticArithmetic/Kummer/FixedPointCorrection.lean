/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.GaloisTorsionCoordinates
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Fixed-point correction for Kummer descent

The same finite-level Sah correction used in the existing rational,
Gaussian, number-field and CM point descent proofs. The kernel of the
given torsion representation acts trivially on the point and prime
torsion, while the chosen scalar acts by negation on prime torsion.
The resulting fixed point supplies the fixed-field step of the descent.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory.Transcendence
open scoped WeierstrassCurve.Affine

private theorem mem_torsion_of_dvd
    {W : WeierstrassCurve ℚ} {d N : ℕ} (hd : d ∣ N)
    {P : (W.toAffine⁄qbar).Point} (hP : P ∈ torsionAddSubgroup (W.toAffine⁄qbar) d) :
    P ∈ torsionAddSubgroup (W.toAffine⁄qbar) N := by
  change N • P = 0
  obtain ⟨k, hk⟩ := hd
  change d • P = 0 at hP
  rw [hk, mul_comm d k, mul_nsmul', hP, smul_zero]

/-- The identity matrix in a genuine torsion basis fixes every point
of torsion order dividing the basis modulus. -/
theorem galoisTorsionRep_fix_torsion
    {W : WeierstrassCurve ℚ} {d N : ℕ} [NeZero N]
    (Ψ : (Fin 2 → ZMod N) ≃+ torsionAddSubgroup (W.toAffine⁄qbar) N)
    (σ : GQ) (hd : d ∣ N) (hσ : galoisTorsionRep Ψ σ = 1)
    (P : (W.toAffine⁄qbar).Point) (hP : P ∈ torsionAddSubgroup (W.toAffine⁄qbar) d) :
    Point.map (W' := W.toAffine) σ.toAlgHom P = P := by
  obtain ⟨v, hv⟩ := Ψ.surjective ⟨P, mem_torsion_of_dvd hd hP⟩
  have hv1 : (Ψ v).1 = P := congrArg Subtype.val hv
  rw [← hv1]
  apply (galoisTorsionRep_mulVec_iff Ψ σ v v).mp
  rw [hσ]
  simp

/-- Negative identity in a genuine torsion basis acts by point negation,
also on each lower-order torsion subgroup. -/
theorem galoisTorsionRep_neg_torsion
    {W : WeierstrassCurve ℚ} {d N : ℕ} [NeZero N]
    (Ψ : (Fin 2 → ZMod N) ≃+ torsionAddSubgroup (W.toAffine⁄qbar) N)
    (σ : GQ) (hd : d ∣ N) (hσ : (galoisTorsionRep Ψ σ).val = -1)
    (P : (W.toAffine⁄qbar).Point) (hP : P ∈ torsionAddSubgroup (W.toAffine⁄qbar) d) :
    Point.map (W' := W.toAffine) σ.toAlgHom P = -P := by
  obtain ⟨v, hv⟩ := Ψ.surjective ⟨P, mem_torsion_of_dvd hd hP⟩
  have hv1 : (Ψ v).1 = P := congrArg Subtype.val hv
  have hneg1 : (Ψ (-v)).1 = -(Ψ v).1 := by rw [map_neg, AddSubgroup.coe_neg]
  rw [← hv1, ← hneg1]
  apply (galoisTorsionRep_mulVec_iff Ψ σ v (-v)).mp
  rw [hσ, Matrix.neg_mulVec, Matrix.one_mulVec]

/-- The existing Sah correction is Galois-fixed when the finite-level
scalar is negative identity, the kernel fixes the point and the prime
torsion, and each orbit difference is killed by the prime. -/
theorem correctedPoint_fixed
    {K : IntermediateField ℚ ℂ} [NumberField K] {W : WeierstrassCurve ℚ}
    {ℓ m N : ℕ} [NeZero N]
    (Ψ : (Fin 2 → ZMod N) ≃+ torsionAddSubgroup (W.toAffine⁄qbar) N)
    (σ : GK K) (P : (W.toAffine⁄qbar).Point)
    (hσ : (galoisTorsionRep Ψ (σ : GQ)).val = -1)
    (hshift : ∀ g : GK K,
      Point.map (W' := W.toAffine) (g : GQ).toAlgHom P - P ∈
        torsionAddSubgroup (W.toAffine⁄qbar) ℓ)
    (hP : ∀ {h : GK K}, galoisTorsionRep Ψ (h : GQ) = 1 →
      Point.map (W' := W.toAffine) (h : GQ).toAlgHom P = P)
    (hT : ∀ {h : GK K}, galoisTorsionRep Ψ (h : GQ) = 1 →
      ∀ T ∈ torsionAddSubgroup (W.toAffine⁄qbar) ℓ,
        Point.map (W' := W.toAffine) (h : GQ).toAlgHom T = T)
    (hneg : ∀ T ∈ torsionAddSubgroup (W.toAffine⁄qbar) ℓ,
      Point.map (W' := W.toAffine) (σ : GQ).toAlgHom T = -T)
    (hm : 2 * m = ℓ + 1) :
    ∀ g : GK K,
      Point.map (W' := W.toAffine) (g : GQ).toAlgHom
        (P + m • (Point.map (W' := W.toAffine) (σ : GQ).toAlgHom P - P)) =
        P + m • (Point.map (W' := W.toAffine) (σ : GQ).toAlgHom P - P) := by
  set T₁ : (W.toAffine⁄qbar).Point :=
    Point.map (W' := W.toAffine) (σ : GQ).toAlgHom P - P
  have hT₁_tors : T₁ ∈ torsionAddSubgroup (W.toAffine⁄qbar) ℓ :=
    hshift σ
  let R₀ : (W.toAffine⁄qbar).Point := P + m • T₁
  change ∀ g : GK K, Point.map (W' := W.toAffine) (g : GQ).toAlgHom R₀ = R₀
  intro g
  set h_g : GK K := g * σ * g⁻¹ * σ⁻¹
  have hh_g_mem : galoisTorsionRep Ψ (h_g : GQ) = 1 := by
    apply Units.ext
    dsimp [h_g]
    rw [map_mul, map_mul, map_mul, map_inv, map_inv,
      Units.val_mul, Units.val_mul, Units.val_mul]
    have hinv_σ : ((galoisTorsionRep Ψ (σ : GQ))⁻¹).val = -1 := by
      have hsq : galoisTorsionRep Ψ (σ : GQ) *
          galoisTorsionRep Ψ (σ : GQ) = 1 :=
        Units.ext (by rw [Units.val_mul, hσ, neg_mul_neg, one_mul, Units.val_one])
      rw [inv_eq_of_mul_eq_one_right hsq, hσ]
    rw [hσ, hinv_σ]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, neg_neg]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hmul_rel : g * σ = h_g * (σ * g) := by dsimp [h_g]; group
  have hact_comp (u v : GK K) (Q : (Affine.baseChange W.toAffine qbar).Point) :
      Point.map (W' := W.toAffine) ((u * v : GK K) : GQ).toAlgHom Q =
        Point.map (u : GQ).toAlgHom (Point.map (v : GQ).toAlgHom Q) :=
    (Point.map_map (W' := W.toAffine) (v : GQ).toAlgHom (u : GQ).toAlgHom Q).symm
  set U_g := Point.map (W' := W.toAffine) (g : GQ).toAlgHom P - P
  have hUg_tors : U_g ∈ torsionAddSubgroup (Affine.baseChange W.toAffine qbar) ℓ :=
    hshift g
  have hg_Pc : Point.map (W' := W.toAffine) (g : GQ).toAlgHom P = P + U_g := by
    dsimp [U_g]; abel
  have hσn_g_Pc : Point.map (W' := W.toAffine) ((g * σ : GK K) : GQ).toAlgHom P =
      P + T₁ - U_g := by
    rw [hmul_rel, hact_comp h_g (σ * g), hact_comp σ g, hg_Pc, map_add,
      hneg U_g hUg_tors]
    have hσ_Pc : Point.map (W' := W.toAffine) (σ : GQ).toAlgHom P = P + T₁ := by
      dsimp [T₁]; abel
    rw [hσ_Pc, map_add, map_add, hP hh_g_mem,
      hT hh_g_mem T₁ hT₁_tors, map_neg,
      hT hh_g_mem U_g hUg_tors]
    abel
  have hg_T₁ : Point.map (W' := W.toAffine) (g : GQ).toAlgHom T₁ = T₁ - (2 : ℕ) • U_g := by
    change Point.map (W' := W.toAffine) (g : GQ).toAlgHom
      (Point.map (σ : GQ).toAlgHom P - P) = T₁ - (2 : ℕ) • U_g
    rw [map_sub, ← hact_comp g σ P, hσn_g_Pc, hg_Pc, two_nsmul]
    abel
  have hT₁_split : T₁ = (T₁ - (2 : ℕ) • U_g) + (2 : ℕ) • U_g := by abel
  have hm_T₁ : m • T₁ =
      m • (T₁ - (2 : ℕ) • U_g) + (ℓ + 1) • U_g := by
    conv_lhs => rhs; rw [hT₁_split]
    rw [nsmul_add, ← mul_nsmul', mul_comm m 2, hm]
  have hℓ_Ug : ℓ • U_g = 0 := hUg_tors
  rw [add_nsmul, one_nsmul, hℓ_Ug, zero_add] at hm_T₁
  dsimp [R₀]
  rw [map_add, map_nsmul, hg_Pc, hg_T₁, hm_T₁]
  abel

/-- In the finite-level correction the two torsion-action hypotheses follow
from the chosen basis itself whenever the small torsion modulus divides the
basis modulus. In particular no separate matrix descent along a compatible
tower is necessary for this step. -/
theorem correctedPoint_fixed_of_dvd
    {K : IntermediateField ℚ ℂ} [NumberField K] {W : WeierstrassCurve ℚ}
    {ℓ m N : ℕ} [NeZero N]
    (Ψ : (Fin 2 → ZMod N) ≃+ torsionAddSubgroup (W.toAffine⁄qbar) N)
    (σ : GK K) (P : (W.toAffine⁄qbar).Point) (hd : ℓ ∣ N)
    (hσ : (galoisTorsionRep Ψ (σ : GQ)).val = -1)
    (hshift : ∀ g : GK K,
      Point.map (W' := W.toAffine) (g : GQ).toAlgHom P - P ∈
        torsionAddSubgroup (W.toAffine⁄qbar) ℓ)
    (hP : ∀ {h : GK K}, galoisTorsionRep Ψ (h : GQ) = 1 →
      Point.map (W' := W.toAffine) (h : GQ).toAlgHom P = P)
    (hm : 2 * m = ℓ + 1) :
    ∀ g : GK K,
      Point.map (W' := W.toAffine) (g : GQ).toAlgHom
        (P + m • (Point.map (W' := W.toAffine) (σ : GQ).toAlgHom P - P)) =
        P + m • (Point.map (W' := W.toAffine) (σ : GQ).toAlgHom P - P) := by
  exact correctedPoint_fixed Ψ σ P hσ hshift hP
    (fun {h} hh T hT ↦ galoisTorsionRep_fix_torsion Ψ (h : GQ) hd hh T hT)
    (galoisTorsionRep_neg_torsion Ψ (σ : GQ) hd hσ) hm

end TruthMines.Core.NumberTheory.EllipticArithmetic
