/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.Hodge.GradedPoincareDuality.CattaniCut

/-!
# From ordinary to mixed Hodge–Riemann on convex sets

The ordinary/mixed equivalence and mixed Hard Lefschetz in a graded Poincaré duality
algebra on an arbitrary convex polarization set. The proof uses the elementary
hyperplane-section Kähler descent in `CattaniCut` and induction on the number of
polarization factors. These are the generic declarations formerly proved in the
ConvexMixedHodgeRiemann Result.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.GradedPoincareDuality

open DirectSum
open scoped BigOperators

section ConvexTheorem

/-- Ordinary Hodge–Riemann on `K` implies Hard Lefschetz on `K`: any nonzero element in the kernel
of `M^{m - 2k}` on `X.piece k` would be `M`-primitive with zero Hodge–Riemann pairing. -/
theorem hardLefschetz_of_hodgeRiemann {m : ℕ} {X : GradedPoincareDualityAlgebra m}
    {K : Set (X.piece 1)} (hHR : SatisfiesHodgeRiemann X K) :
    SatisfiesHardLefschetz X K := by
  intro k hk M hM
  rw [isLefschetzMultiplier_iff_inj X hk (pow_mem_piece_one X M.2 (m - 2 * k))]
  intro x hx hzero
  by_contra hne
  have hp := hHR k hk M hM x hx hne (by rw [pow_succ', mul_assoc, hzero, mul_zero])
  rw [hzero, zero_mul, map_zero, mul_zero] at hp
  exact lt_irrefl _ hp

/-- Cattani's mixed Hodge–Riemann sign on any convex subset `K ⊆ X.piece 1`, proved by induction on
`d = m - 2k` via hyperplane-section descent `X ⧸ (0 : L₀)`. -/
theorem mixedHodgeRiemann_of_convex_hodgeRiemann {m : ℕ}
    {X : GradedPoincareDualityAlgebra m} {K : Set (X.piece 1)}
    (hK : Convex ℝ K) (hHR : SatisfiesHodgeRiemann X K) :
    SatisfiesMixedHodgeRiemann X K := by
  classical
  intro k hk
  generalize hd : m - 2 * k = d
  induction d generalizing m with
  | zero =>
    intro M L hM _ z hz hne hprim
    have ho : (∏ j : Fin 0, (L j : X.Carrier)) = 1 := by simp
    rw [ho, mul_one] at hprim
    rw [ho, one_mul]
    have hzprim : (M : X.Carrier) ^ (m - 2 * k + 1) * z = 0 := by
      rw [hd, zero_add, pow_one, hprim]
    simpa only [hd, pow_zero, one_mul] using hHR k hk M hM z hz hne hzprim
  | succ d ih =>
    intro M L hM hL z hz hne hprim
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m, rfl⟩
    let a := L 0
    have ha : a ∈ K := hL 0
    have hHL := hardLefschetz_of_hodgeRiemann hHR
    have hpos := deg_pow_pos_of_hodgeRiemann X hHR ha
    let Y := cutGPDA X a hpos
    let KY := cutCone X a K hpos
    have hKY : Convex ℝ KY := by
      dsimp only [KY]
      rw [cutCone_eq_image]
      exact hK.linear_image _
    have hHRY : SatisfiesHodgeRiemann Y KY :=
      (kahlerPackage_of_convex_hyperplaneCut hK ⟨hHL, hHR⟩ ha
        (isHyperplaneCutGPDA_cutGPDA X a K hpos)).2
    let M' := cutPieceOneMap X a hpos M
    let L' : Fin d → Y.piece 1 := fun j => cutPieceOneMap X a hpos (L j.succ)
    have hM' : M' ∈ KY := ⟨M, hM, rfl⟩
    have hL' : ∀ j, L' j ∈ KY := fun j => ⟨L j.succ, hL j.succ, rfl⟩
    let z' : Y.Carrier := cutMk X a z
    have hz' : z' ∈ Y.piece k := ⟨z, hz, rfl⟩
    have hne' : z' ≠ 0 := by
      intro he
      have haz := (cutMk_eq_zero_iff X a z).mp he
      apply hne
      apply (hHL k hk a ha).2.1 z hz
      rw [hd, pow_succ, mul_assoc, haz, mul_zero]
    let P := ∏ j : Fin d, (L j.succ : X.Carrier)
    have hprod : (∏ j : Fin (d + 1), (L j : X.Carrier)) = (a : X.Carrier) * P := by
      rw [Fin.prod_univ_succ]
    have hqprod : (∏ j : Fin d, (L' j : Y.Carrier)) = cutMk X a P := by
      change (∏ j : Fin d, cutMk X a (L j.succ : X.Carrier)) = cutMk X a P
      rw [← map_prod]
    have hprim' : (M' : Y.Carrier) * (∏ j : Fin d, (L' j : Y.Carrier)) * z' = 0 := by
      rw [hqprod]
      change cutMk X a (M : X.Carrier) * cutMk X a P * cutMk X a z = 0
      rw [← map_mul, ← map_mul, cutMk_eq_zero_iff]
      rw [hprod] at hprim
      convert hprim using 1
      ring
    have h := ih hKY hHRY (by omega) (by omega) M' L' hM' hL' z' hz' hne' hprim'
    rw [hqprod] at h
    change 0 < (-1 : ℝ) ^ k * cutDeg X a
      (cutMk X a P * cutMk X a z * cutMk X a z) at h
    rw [← map_mul, ← map_mul, cutDeg_mk] at h
    rw [hprod]
    simpa only [mul_assoc] using h

/-- Both mixed Hard Lefschetz and mixed Hodge–Riemann follow from ordinary Hodge–Riemann on any
convex subset `K ⊆ X.piece 1`. -/
theorem satisfiesMixedPackage_of_convex_hodgeRiemann {m : ℕ}
    {X : GradedPoincareDualityAlgebra m} {K : Set (X.piece 1)}
    (hK : Convex ℝ K) (hHR : SatisfiesHodgeRiemann X K) :
    SatisfiesMixedHardLefschetz X K ∧ SatisfiesMixedHodgeRiemann X K := by
  have hmix := mixedHodgeRiemann_of_convex_hodgeRiemann hK hHR
  refine ⟨?_, hmix⟩
  intro k hk L hL
  rw [isLefschetzMultiplier_iff_inj X hk (prod_mem_piece_one X L)]
  intro z hz hzero
  by_cases h : m - 2 * k = 0
  · have : IsEmpty (Fin (m - 2 * k)) := by rw [h]; infer_instance
    simpa using hzero
  let j : Fin (m - 2 * k) := ⟨0, Nat.pos_of_ne_zero h⟩
  by_contra hne
  have hp := hmix k hk (L j) L (hL j) hL z hz hne (by rw [mul_assoc, hzero, mul_zero])
  rw [hzero, zero_mul, map_zero, mul_zero] at hp
  exact lt_irrefl _ hp

/-- On any convex parameter set `K ⊆ X.piece 1`, ordinary and mixed Hodge–Riemann are equivalent. -/
theorem hodgeRiemann_iff_mixedHodgeRiemann_of_convex {m : ℕ}
    {X : GradedPoincareDualityAlgebra m} {K : Set (X.piece 1)}
    (hK : Convex ℝ K) :
    SatisfiesHodgeRiemann X K ↔ SatisfiesMixedHodgeRiemann X K := by
  refine ⟨mixedHodgeRiemann_of_convex_hodgeRiemann hK, ?_⟩
  intro hm k hk M hM z hz hne hprim
  have h := hm k hk M (fun _ => M) hM (fun _ => hM) z hz hne
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  apply h
  rwa [← pow_succ']

end ConvexTheorem

end TruthMines.Core.AlgebraicGeometry.Hodge.GradedPoincareDuality
