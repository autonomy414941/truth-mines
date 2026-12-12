import TruthMines.ThirteenBlockTripleCoverings.ColumnMoments
import TruthMines.ThirteenBlockTripleCoverings.AffineAttainment

/-!
# A density bound of 25/13 for triple coverings with at most thirteen blocks

Rescale to capacity 13, compress the support, and apply the second moment bound.
The affine construction then gives an exact covering number for every offset
`c ≥ 2` and block size `k > 13 * c`.
-/

set_option autoImplicit false

namespace TruthMines.ThirteenBlockTripleCoverings

open Finset

/-- At capacity `K`, a three-wise intersecting family on thirteen labels
has total weight at most `25 * K / 13`. -/
theorem fractional_density_le
    {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ} {K : ℝ}
    (h3 : IsThreeWiseIntersecting S) (hfeas : IsFeasibleWeighting S w K) (hK : 0 < K) :
    13 * (∑ s ∈ S, w s) ≤ 25 * K := by
  by_contra! h
  let M := (13 * ∑ s ∈ S, w s) / K
  have hm : 25 < M := (lt_div_iff₀ hK).mpr h
  have eq : M * K = 13 * ∑ s ∈ S, w s := div_mul_cancel₀ _ hK.ne'
  obtain ⟨S₀, w₀, -, h₀⟩ := rescale_weighting (k := 13) (M := M)
    (by norm_num) (by norm_num) (by linarith) h3 hfeas hK eq.le
  obtain ⟨_, _, hc, hw⟩ := compress_normalized_le_thirteen S₀.card le_rfl h₀
  exact hm.not_ge (ColumnMoments.mass_le hw hc)

/-- A triple covering by at most thirteen blocks of size `k` has at most
`25 * k / 13` points. -/
theorem thirteen_block_density_le {v k b : ℕ}
    (hk : 3 ≤ k) (hkv : k ≤ v) (hb : b ≤ 13)
    {blocks : Fin b → Finset (Fin v)} (hcov : IsTripleCovering v k b blocks) :
    13 * v ≤ 25 * k := by
  obtain ⟨S, w, h3, hfeas, hsum⟩ := tripleCovering_induces_feasibleWeighting hk hkv hb hcov
  have h := fractional_density_le h3 hfeas (by positivity)
  rw [hsum] at h
  exact_mod_cast h

/-- Fourteen blocks are necessary and sufficient above density `25/13`
in the range of the affine plane construction. -/
theorem coveringNumber3_eq_fourteen_of_density {v k : ℕ}
    (hk : 3 ≤ k) (hkv : k ≤ v) (hv : v ≤ 2 * k - 2) (hdens : 25 * k < 13 * v) :
    coveringNumber3 v k = 14 := by
  refine le_antisymm (coveringNumber3_le_fourteen hk hkv hv) ?_
  apply le_coveringNumber3_of_forall_not
  · obtain ⟨blocks, hcov⟩ := exists_fourteen_block_covering hk hkv hv
    exact ⟨14, blocks, hcov⟩
  · intro b hb blocks hcov
    exact hdens.not_ge (thirteen_block_density_le hk hkv (by omega) hcov)

/-- Exact triple-covering number for all offsets `c ≥ 2` and `k > 13 * c`. -/
theorem coveringNumber3_eq_fourteen_of_offset {c k : ℕ}
    (hc : 2 ≤ c) (hck : 13 * c < k) :
    coveringNumber3 (2 * k - c) k = 14 :=
  coveringNumber3_eq_fourteen_of_density (by omega) (by omega) (by omega) (by omega)

/-- The first offset-three case below the previous threshold `2 * k ≥ 27 * c`. -/
theorem coveringNumber3_seventy_seven_forty : coveringNumber3 77 40 = 14 :=
  coveringNumber3_eq_fourteen_of_offset (c := 3) (k := 40) (by decide) (by decide)

end TruthMines.ThirteenBlockTripleCoverings
