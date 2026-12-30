module

public import TruthMines.Results.GaleExterior.Statement
import TruthMines.Results.GaleExterior.Duality

/-! Exact exterior bounds, determinant supply and simultaneous cuts. -/

public section

namespace TruthMines.Results.GaleExterior

open Finset Module exteriorPower

theorem duality : Claim.duality := by
  intro K V ι _ _ _ _ _ _ d h c b B vol e x
  exact orthogonal_iff b B vol e x

theorem supply : Claim.supply := by
  intro K V ι A _ _ _ _ _ _ _ _ d h c b B vol e T hT
  obtain ⟨a, ha⟩ : ∃ a, T a ≠ 0 := by
    by_contra! h
    exact hT (LinearMap.ext h)
  have hvol : vol (T a) ≠ 0 := (map_ne_zero_iff vol vol.injective).mpr ha
  refine ⟨a, fun x => ?_⟩
  change x ∈ cut b B d c ∧ x ∈ cut b Bᶜ d c ↔ _
  rw [orthogonal_iff b B vol e x, orthogonal_iff b Bᶜ vol e x]
  constructor
  · rintro ⟨hB,hC⟩
    refine ⟨(vol (T a))⁻¹ • wedgePairing vol e x, ?_, ?_, ?_⟩
    · intro y hy
      rw [LinearMap.smul_apply, hB y hy, smul_zero]
    · intro y hy
      rw [LinearMap.smul_apply, hC y hy, smul_zero]
    · rw [contract, smul_inv_smul₀ hvol]
      exact (wedgePairing vol e).toPerfPair.symm_apply_apply x
  · rintro ⟨φ,hB,hC,rfl⟩
    have hp : wedgePairing vol e (contract vol e (T a) φ) = vol (T a) • φ :=
      (wedgePairing vol e).toPerfPair.apply_symm_apply _
    rw [hp]
    constructor
    · intro y hy
      rw [LinearMap.smul_apply, hB y hy, smul_zero]
    · intro y hy
      rw [LinearMap.smul_apply, hC y hy, smul_zero]

theorem orbit : Claim.orbit := by
  intro K V ι Ω _ _ _ _ _ d h c f b B e hdual hlow hmin
  simp only [inf_eq_top_iff, cut_eq_top _ _ e, card_compl]
  constructor
  · intro hall
    obtain ⟨i,hi⟩ := hmin
    rw [← hi]
    exact (hall i).1
  · intro hc i
    obtain ⟨j,hj⟩ := hdual i
    have hi := hlow i
    have hj' := hlow j
    omega

end TruthMines.Results.GaleExterior
