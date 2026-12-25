module

public import TruthMines.Results.MorreySymmetricStrainQuartic.Statement
import TruthMines.Results.MorreySymmetricStrainQuartic.Basic
import TruthMines.Results.MorreySymmetricStrainQuartic.AlgebraicClassification

/-!
# Proofs of Headline Claims for Planar `O(2)`-Invariant Quartic Strain Energies on `ℝ^{2×2}_Sym`

This module proves every `Claim.<name>` defined in
`TruthMines.Results.MorreySymmetricStrainQuartic.Statement`.
-/

namespace TruthMines.Results.MorreySymmetricStrainQuartic

open TruthMines.Results.MorreyAnisotropicDM

public theorem symmetricRankOneConvex_symStrainQuartic_iff :
    Claim.symmetricRankOneConvex_symStrainQuartic_iff := by
  intro a b c
  constructor
  · exact symmetricRankOneConvex_imp_srcRegion
  · intro hreg
    rw [symmetricRankOneConvex_iff_rankOneConvex_lift]
    exact Quasiconvex.rankOneConvex (continuous_symStrainQuarticLift a b c)
      (srcRegion_imp_quasiconvex_lift hreg)

public theorem symmetricQuasiconvex_symStrainQuartic_iff :
    Claim.symmetricQuasiconvex_symStrainQuartic_iff := by
  intro a b c
  have hlift : Quasiconvex (symStrainQuarticLift a b c) ↔ SymStrainSRCRegion a b c := by
    constructor
    · intro hqc
      apply symmetricRankOneConvex_imp_srcRegion
      rw [symmetricRankOneConvex_iff_rankOneConvex_lift]
      exact Quasiconvex.rankOneConvex (continuous_symStrainQuarticLift a b c) hqc
    · exact srcRegion_imp_quasiconvex_lift
  exact ⟨(symmetricQuasiconvex_iff_quasiconvex_lift _).trans hlift, hlift⟩

public theorem symmetricQuasiconvex_iff_symmetricRankOneConvex_of_o2Invariant :
    Claim.symmetricQuasiconvex_iff_symmetricRankOneConvex_of_o2Invariant := by
  intro W hW
  obtain ⟨a, b, c, heq⟩ := exists_symStrainQuartic_of_isO2Invariant hW
  have hsqc_eq : SymmetricQuasiconvex W ↔ SymmetricQuasiconvex (symStrainQuartic a b c) := by
    constructor
    · intro h S hS φ hφ hsupp
      have hpt : ∀ x, W (S + symGrad φ x) = symStrainQuartic a b c (S + symGrad φ x) := fun x =>
        heq _ (by
          rw [isSymMat2_iff] at hS ⊢
          have hg := (isSymMat2_iff _).mp (isSymMat2_symPart (jac φ x))
          dsimp [symGrad]
          simp [hS, hg])
      simpa only [← heq S hS, ← hpt] using h S hS φ hφ hsupp
    · intro h S hS φ hφ hsupp
      have hpt : ∀ x, W (S + symGrad φ x) = symStrainQuartic a b c (S + symGrad φ x) := fun x =>
        heq _ (by
          rw [isSymMat2_iff] at hS ⊢
          have hg := (isSymMat2_iff _).mp (isSymMat2_symPart (jac φ x))
          dsimp [symGrad]
          simp [hS, hg])
      simpa only [heq S hS, hpt] using h S hS φ hφ hsupp
  have hsrc_eq : SymmetricRankOneConvex W ↔ SymmetricRankOneConvex (symStrainQuartic a b c) := by
    constructor
    · intro h S hS u v
      have hpt : (fun s : ℝ => symStrainQuartic a b c (S + s • symRankOne u v)) =
          fun s : ℝ => W (S + s • symRankOne u v) := by
        ext s
        symm
        refine heq _ ?_
        rw [isSymMat2_iff] at hS ⊢
        have hr := (isSymMat2_iff _).mp (isSymMat2_symPart (rankOne u v))
        dsimp [symRankOne]
        simp [hS, hr]
      rw [hpt]
      exact h S hS u v
    · intro h S hS u v
      have hpt : (fun s : ℝ => W (S + s • symRankOne u v)) =
          fun s : ℝ => symStrainQuartic a b c (S + s • symRankOne u v) := by
        ext s
        refine heq _ ?_
        rw [isSymMat2_iff] at hS ⊢
        have hr := (isSymMat2_iff _).mp (isSymMat2_symPart (rankOne u v))
        dsimp [symRankOne]
        simp [hS, hr]
      rw [hpt]
      exact h S hS u v
  rw [hsqc_eq, hsrc_eq, (symmetricQuasiconvex_symStrainQuartic_iff a b c).1,
    symmetricRankOneConvex_symStrainQuartic_iff a b c]

public theorem symmetricPolyconvex_and_polyconvexAtSym_symStrainQuartic_iff :
    Claim.symmetricPolyconvex_and_polyconvexAtSym_symStrainQuartic_iff := by
  intro a b c
  have hspc_pcs : SymmetricPolyconvex (symStrainQuartic a b c) →
      PolyconvexAtSym (symStrainQuartic a b c) := by
    intro hpc
    refine ⟨symStrainQuarticLift a b c, hpc, fun S hS => ?_⟩
    dsimp [symStrainQuarticLift]
    rw [symPart_eq_self hS]
  have hspc : SymmetricPolyconvex (symStrainQuartic a b c) ↔
      SymStrainSRCRegion a b c ∧ 0 ≤ 16 * a + 4 * b + c := by
    constructor
    · intro hpc
      have hrc : RankOneConvex (symStrainQuarticLift a b c) := Polyconvex.rankOneConvex hpc
      have hsrc : SymmetricRankOneConvex (symStrainQuartic a b c) :=
        (symmetricRankOneConvex_iff_rankOneConvex_lift _).mpr hrc
      have hreg := symmetricRankOneConvex_imp_srcRegion hsrc
      exact ⟨hreg, polyconvexAtSym_imp_nonneg_at_id hreg.1 (hspc_pcs hpc)⟩
    · rintro ⟨hreg, h16⟩
      exact srcRegion_and_nonneg_imp_symmetricPolyconvex hreg h16
  refine ⟨hspc, fun hsqc => ?_⟩
  have hreg : SymStrainSRCRegion a b c :=
    ((symmetricQuasiconvex_symStrainQuartic_iff a b c).1).mp hsqc
  constructor
  · exact polyconvexAtSym_imp_nonneg_at_id hreg.1
  · intro h16
    exact hspc_pcs (srcRegion_and_nonneg_imp_symmetricPolyconvex hreg h16)

end TruthMines.Results.MorreySymmetricStrainQuartic
