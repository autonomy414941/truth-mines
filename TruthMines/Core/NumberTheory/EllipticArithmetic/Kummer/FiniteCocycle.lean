/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.GaloisTorsionCoordinates
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.FiniteLevelLifting

/-!
# Finite Kummer coordinate identities

For actual division points, the difference between a Galois translate
and the original point is read in an additive torsion basis. The
coordinate cocycle, its restriction to the representation kernel, and
the residue comparison of consecutive division levels are the shared
identities in the rational, Gaussian and number-field Kummer arguments.
-/

@[expose] public section

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory.Transcendence
open scoped WeierstrassCurve.Affine

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

/-- Coordinates of an actual orbit difference satisfy the crossed
homomorphism identity for the genuine finite torsion representation.
The action may be restricted to any group mapping to the absolute
Galois group. -/
theorem finiteKummerVector_mul
    {G : Type*} [Group G] {W : WeierstrassCurve ℚ} {N : ℕ} [NeZero N]
    (ρ : G →* GQ)
    (Ψ : (Fin 2 → ZMod N) ≃+ torsionAddSubgroup (W.toAffine⁄qbar) N)
    (P : (W.toAffine⁄qbar).Point) (c : G → Fin 2 → ZMod N)
    (hc : ∀ g, Point.map (W' := W.toAffine) (ρ g).toAlgHom P = P + (Ψ (c g)).1)
    (g h : G) :
    c (g * h) = c g + (galoisTorsionRep Ψ (ρ g)).val.mulVec (c h) := by
  have hact : Point.map (W' := W.toAffine) (ρ (g * h)).toAlgHom P =
      Point.map (ρ g).toAlgHom (Point.map (ρ h).toAlgHom P) := by
    rw [map_mul]
    exact (Point.map_map (W' := W.toAffine) (ρ h).toAlgHom (ρ g).toAlgHom P).symm
  have hmv : Point.map (ρ g).toAlgHom (Ψ (c h)).1 =
      (Ψ ((galoisTorsionRep Ψ (ρ g)).val.mulVec (c h))).1 :=
    (galoisTorsionRep_mulVec_iff Ψ (ρ g) (c h) _).mp rfl
  have heq := hc (g * h)
  rw [hact, hc h, map_add, hc g, hmv] at heq
  apply Ψ.injective
  apply Subtype.ext
  rw [map_add, AddSubgroup.coe_add]
  exact add_left_cancel (by simpa only [add_assoc] using heq.symm)

/-- On the kernel of the torsion representation the coordinate cocycle
is additive. This identity applies simultaneously to a family of points. -/
theorem finiteKummerVectors_kernel_add
    {G I : Type*} [Group G] {W : WeierstrassCurve ℚ} {N : ℕ} [NeZero N]
    (ρ : G →* GQ)
    (Ψ : (Fin 2 → ZMod N) ≃+ torsionAddSubgroup (W.toAffine⁄qbar) N)
    (c : G → I → Fin 2 → ZMod N)
    (hc : ∀ g h i,
      c (g * h) i = c g i + (galoisTorsionRep Ψ (ρ g)).val.mulVec (c h i))
    {g : G} (h : G) (hg : galoisTorsionRep Ψ (ρ g) = 1) :
    c (g * h) = c g + c h := by
  funext i
  simpa [hg, Matrix.one_mulVec] using hc g h i

/-- The coordinates of the identity element vanish. -/
theorem finiteKummerVectors_one
    {G I : Type*} [Group G] {W : WeierstrassCurve ℚ} {N : ℕ} [NeZero N]
    (ρ : G →* GQ)
    (Ψ : (Fin 2 → ZMod N) ≃+ torsionAddSubgroup (W.toAffine⁄qbar) N)
    (c : G → I → Fin 2 → ZMod N)
    (hc : ∀ g h i,
      c (g * h) i = c g i + (galoisTorsionRep Ψ (ρ g)).val.mulVec (c h i)) :
    c 1 = 0 := by
  have h := finiteKummerVectors_kernel_add ρ Ψ c hc (g := 1) 1 (by simp)
  rw [mul_one] at h
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

/-- Powers of a kernel element multiply its Kummer coordinates. -/
theorem finiteKummerVectors_kernel_pow
    {G I : Type*} [Group G] {W : WeierstrassCurve ℚ} {N : ℕ} [NeZero N]
    (ρ : G →* GQ)
    (Ψ : (Fin 2 → ZMod N) ≃+ torsionAddSubgroup (W.toAffine⁄qbar) N)
    (c : G → I → Fin 2 → ZMod N)
    (hc : ∀ g h i,
      c (g * h) i = c g i + (galoisTorsionRep Ψ (ρ g)).val.mulVec (c h i))
    {g : G} (hg : galoisTorsionRep Ψ (ρ g) = 1) (m : ℕ) :
    c (g ^ m) = m • c g := by
  induction m with
  | zero => rw [pow_zero, zero_nsmul, finiteKummerVectors_one ρ Ψ c hc]
  | succ m ih =>
    rw [pow_succ', finiteKummerVectors_kernel_add ρ Ψ c hc (g ^ m) hg, ih, succ_nsmul']

/-- Actual division by the same factor at two levels, and compatible
torsion coordinates, imply compatibility of the orbit-difference
coordinates. -/
theorem finiteKummerVector_cast_of_nsmul
    {W : WeierstrassCurve ℚ} {L N : ℕ} [NeZero L] [NeZero N]
    (Ψlo : (Fin 2 → ZMod L) ≃+ torsionAddSubgroup (W.toAffine⁄qbar) L)
    (Ψhi : (Fin 2 → ZMod N) ≃+ torsionAddSubgroup (W.toAffine⁄qbar) N)
    (σ : GQ) (Plo Phi : (W.toAffine⁄qbar).Point)
    (vlo : Fin 2 → ZMod L) (vhi : Fin 2 → ZMod N)
    (hlo : Point.map (W' := W.toAffine) σ.toAlgHom Plo = Plo + (Ψlo vlo).1)
    (hhi : Point.map (W' := W.toAffine) σ.toAlgHom Phi = Phi + (Ψhi vhi).1)
    (k : ℕ) (hdiv : k • Phi = Plo)
    (htors : k • (Ψhi vhi).1 = (Ψlo (fun j ↦ (vhi j).cast)).1) :
    ∀ j, (vhi j).cast = vlo j := by
  have heq := congrArg (fun P ↦ k • P) hhi
  rw [← map_nsmul, nsmul_add, hdiv, htors, hlo] at heq
  have hv : vlo = fun j ↦ (vhi j).cast :=
    Ψlo.injective (Subtype.ext (add_left_cancel heq))
  intro j
  exact (congrFun hv j).symm

/-- The kernels of residue-compatible finite-level matrices descend
along the prime-power tower. The original compatibility hypothesis is
retained in the existing arguments. -/
theorem galoisTorsionRep_eq_one_of_level_le
    {W : WeierstrassCurve ℚ} {ℓ : ℕ} [NeZero ℓ]
    (Ψ : ∀ n : ℕ, (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
      torsionAddSubgroup (W.toAffine⁄qbar) (ellLvl ℓ n))
    (σ : GQ)
    (hcompat : ∀ n : ℕ, (galoisTorsionRep (Ψ (n + 1)) σ).val.map
      (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ n) σ).val)
    {k m : ℕ} (hkm : k ≤ m) (hm : galoisTorsionRep (Ψ m) σ = 1) :
    galoisTorsionRep (Ψ k) σ = 1 := by
  induction m, hkm using Nat.le_induction with
  | base => exact hm
  | succ m _ ihm =>
    apply ihm
    apply Units.ext
    rw [← hcompat m, hm, Units.val_one, Units.val_one]
    exact Matrix.map_one _ (map_zero _) (map_one _)

end TruthMines.Core.NumberTheory.EllipticArithmetic
