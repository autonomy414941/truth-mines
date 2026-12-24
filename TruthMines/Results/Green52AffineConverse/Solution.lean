module

public import TruthMines.Results.Green52AffineConverse.Statement
import TruthMines.Results.Green52AffineConverse.CentralWalkParity
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Headline Solutions for `TruthMines.Results.Green52AffineConverse`

Proves the three public theorems matching `Statement.lean`:
* `quantitative_affine_converse`
* `green52_iff_cubelike_chromatic_diverges`
* `green53_six_part_counterexample`
-/

open scoped Pointwise

namespace TruthMines.Results.Green52AffineConverse

/-- Quantitative quasilinear affine converse for Ben Green's Open Problem 52. -/
public theorem quantitative_affine_converse : Claim.quantitative_affine_converse := by
  intro d
  obtain ⟨σ, U, q, hU, hq⟩ := exists_threeScore_parity_data d
  let M6 := mkSixBitAuxiliaryMap d (dyadicM d) (dyadicB d) σ U q hU hq
  exact ⟨two_le_cubelikeUniversalChromatic d,
    cubelikeUniversalChromatic_le_minUniversalComplement d,
    minUniversalComplement_le_minUniversalSubspaceTiling d,
    minUniversalSubspaceTiling_le_of_sixBitMap M6⟩

private lemma affineSubspace_nonempty_of_lt_finrank_add {n c : ℕ}
    {V : AffineSubspace (ZMod 2) (BinaryCube n)}
    (hcodim : n ≤ Module.finrank (ZMod 2) V.direction + c)
    (hlt : c < n) :
    (V : Set (BinaryCube n)).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, AffineSubspace.coe_eq_bot_iff] at hempty
  rw [hempty, AffineSubspace.direction_bot, finrank_bot] at hcodim
  omega

/-- Cubelike chromatic equivalence for Ben Green's Open Problem 52. -/
public theorem green52_iff_cubelike_chromatic_diverges :
    Claim.green52_iff_cubelike_chromatic_diverges := by
  constructor
  · rintro ⟨c, hc⟩
    rw [Filter.tendsto_atTop_atTop]
    intro B
    let upperBound (g : ℕ) : ℕ :=
      let l := Nat.clog 2 g
      let s := Nat.clog 2 (l + 1)
      2 ^ (l + 1 + 6 * s)
    let Kmax : ℕ := (Finset.range (B + 1)).sup upperBound
    let Dmax : ℕ := ((Finset.range (Kmax + 1)).sup c) + 1
    refine ⟨Dmax, ?_⟩
    intro d hd
    by_contra! hlt_B
    have hquant := quantitative_affine_converse d
    dsimp only at hquant
    have ha_le_upper : minUniversalComplement d ≤ upperBound (cubelikeUniversalChromatic d) :=
      hquant.2.2.1.trans hquant.2.2.2
    have hupper_le_Kmax : upperBound (cubelikeUniversalChromatic d) ≤ Kmax :=
      Finset.le_sup (Finset.mem_range.mpr (by omega))
    set K₀ := minUniversalComplement d
    have hK₀_le : K₀ ≤ Kmax := ha_le_upper.trans hupper_le_Kmax
    have hc_lt_d : c K₀ < d := by
      have hc_le : c K₀ ≤ (Finset.range (Kmax + 1)).sup c :=
        Finset.le_sup (Finset.mem_range.mpr (by omega))
      dsimp [Dmax] at hd
      omega
    rcases Nat.sInf_mem (universalComplementSet_nonempty d) with ⟨n, A, S, hScard, hcomp, huniv⟩
    have hd_lt_n : d < n := by
      by_contra! hn_le
      let V0 : AffineSubspace (ZMod 2) (BinaryCube n) := AffineSubspace.mk' 0 ⊥
      have hV0_ne : (V0 : Set (BinaryCube n)).Nonempty := ⟨0, AffineSubspace.self_mem_mk' 0 ⊥⟩
      have hV0_codim : n ≤ Module.finrank (ZMod 2) V0.direction + d := by omega
      rcases huniv V0 hV0_ne hV0_codim with ⟨u, huV0, huCompl⟩
      have hu0 : u = 0 := by
        have hmem : u -ᵥ (0 : BinaryCube n) ∈ (⊥ : Submodule (ZMod 2) (BinaryCube n)) := by
          rw [← AffineSubspace.direction_mk' (0 : BinaryCube n) ⊥]
          exact AffineSubspace.vsub_mem_direction huV0 (AffineSubspace.self_mem_mk' 0 ⊥)
        simpa using hmem
      have h0_mem_univ : (0 : BinaryCube n) ∈ A + (S : Set (BinaryCube n)) := by
        rw [hcomp]; trivial
      rcases Set.mem_add.mp h0_mem_univ with ⟨a₀, ha₀, _, _, _⟩
      have h0_in_AA : (0 : BinaryCube n) ∈ A + A :=
        Set.mem_add.mpr ⟨a₀, ha₀, a₀, ha₀, vec_add_self a₀⟩
      exact huCompl (hu0 ▸ h0_in_AA)
    obtain ⟨V, hV_sub, hV_codim⟩ := hc n K₀ A S hScard hcomp
    have hV_ne : (V : Set (BinaryCube n)).Nonempty :=
      affineSubspace_nonempty_of_lt_finrank_add hV_codim (lt_trans hc_lt_d hd_lt_n)
    rcases huniv V hV_ne (by omega) with ⟨u, huV, huCompl⟩
    exact huCompl (hV_sub huV)
  · intro htend
    rw [Filter.tendsto_atTop_atTop] at htend
    choose dOf hdOf using fun K : ℕ => htend (K + 1)
    refine ⟨dOf, ?_⟩
    intro n K A S hScard hcomp
    by_contra! hno_V
    have huniv : IsUniversalStepSet (dOf K) (A + A)ᶜ := by
      intro V hV_ne hV_codim
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : (V : Set (BinaryCube n)) ⊆ A + A := by
        intro x hxV
        by_contra hx_not
        exact Set.eq_empty_iff_forall_notMem.mp hempty x ⟨hxV, hx_not⟩
      have hlt_codim := hno_V V hsub
      omega
    have hK_mem : K ∈ {K' : ℕ | ∃ (n' : ℕ) (A' : Set (BinaryCube n')) (S' : Finset (BinaryCube n')),
        S'.card = K' ∧ IsAdditiveComplement A' S' ∧ IsUniversalStepSet (dOf K) (A' + A')ᶜ} :=
      ⟨n, A, S, hScard, hcomp, huniv⟩
    have ha_le : minUniversalComplement (dOf K) ≤ K := Nat.sInf_le hK_mem
    have hg_le : cubelikeUniversalChromatic (dOf K) ≤ K :=
      (cubelikeUniversalChromatic_le_minUniversalComplement (dOf K)).trans ha_le
    have hgt : K + 1 ≤ cubelikeUniversalChromatic (dOf K) := hdOf K (dOf K) (le_refl _)
    omega

/-- Six-part partition disproof of Ben Green's Open Problem 53. -/
public theorem green53_six_part_counterexample : Claim.green53_six_part_counterexample := by
  have hpart : ∀ d : ℕ, ∃ (n : ℕ) (A : Fin 6 → Set (BinaryCube n)),
      d < n ∧
      (⋃ i, A i) = Set.univ ∧
      Pairwise (Function.onFun Disjoint A) ∧
      ∀ i : Fin 6, IsUniversalStepSet d (A i + A i)ᶜ := by
    intro d
    obtain ⟨σ, U, q, hU, hq⟩ := exists_threeScore_parity_data d
    exact sixPartPartition_of_threeScores (dyadic_dim_gt d) σ (U 1) q (hU 1)
      (fun x y hx hy hxy => hq 1 x y hx hy hxy)
  refine ⟨?_, hpart⟩
  rintro ⟨c, hc⟩
  obtain ⟨n, A, hdn, hunion, hdisj, huniv⟩ := hpart (c 6)
  obtain ⟨i, V, hV_sub, hV_codim⟩ := hc n 6 A hunion hdisj
  have hV_ne : (V : Set (BinaryCube n)).Nonempty :=
    affineSubspace_nonempty_of_lt_finrank_add hV_codim hdn
  rcases huniv i V hV_ne hV_codim with ⟨u, huV, huCompl⟩
  exact huCompl (hV_sub huV)

end TruthMines.Results.Green52AffineConverse
