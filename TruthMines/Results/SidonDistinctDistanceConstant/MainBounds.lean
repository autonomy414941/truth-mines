module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import TruthMines.Results.SidonDistinctDistanceConstant.BranchAndBoundSoundness
public import TruthMines.Results.SidonDistinctDistanceConstant.DoublingCompletionAndLowerBound
public import TruthMines.Results.SidonDistinctDistanceConstant.UpperBoundCertificate

/-!
# Unconditional Upper and Lower Bounds on the Distinct Distance Constant

Combines the pure-kernel bitmask branch-and-bound certificate (`UpperBoundCertificate`),
the discrete refined Lindström inequality and two-block telescoping tail
(`LindstromDifferenceBound`, `BranchAndBoundSoundness`), and the infinite doubling completion of
Kleinwaks's prefix (`DoublingCompletionAndLowerBound`) to establish:

* **Summability and universal upper bound for all positive Sidon sets**
  (`summable_and_sidonReciprocalSum_le_proof`): every finite or infinite positive Sidon set `S ⊆ ℕ⁺`
  has summable reciprocals satisfying `∑'_{s ∈ S} 1 / s ≤ 2183998999999 / 10^{12} < 273 / 125 = 2.184`.
* **Upper bound on the Distinct Distance Constant**
  (`distinctDistanceConstant_lt_273_div_125_proof`):
  `distinctDistanceConstant ≤ 2183998999999 / 10^{12} < 273 / 125 = 2.184`,
  improving the prior certified bound `< 219 / 100 = 2.19` as well as Yovanof and Taylor
  (*Comput. Math. Appl.* 39, 2000, `< 2.24732646`) and Riblet and Schehr
  (`arXiv:2505.20851v2`, Theorem 5.1, `≤ 2.247307`) by more than `0.0633`, closing `73.79%`
  of the open interval `(2.1615001, 2.247307]`.
* **Certified initial prefix lower bound**
  (`distinctDistanceConstant_gt_lower_bound`):
  `43201 / 20000 = 2.16005 < distinctDistanceConstant` (sharpened further to
  `2161546498 / 10^9 = 2.161546498 < distinctDistanceConstant` in `ReciprocalLowerBound`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.SidonDistinctDistanceConstant

/-- Every positive Sidon `Finset F` has reciprocal sum at most `2183998999999 / 10^{12}`. -/
theorem finsetReciprocalSum_le_certified_bound (F : Finset ℕ) (hF : IsPositiveSidonFinset F) :
    finsetReciprocalSum F ≤ (2183998999999 : ℝ) / (1000000000000 : ℝ) := by
  have hraw := finsetReciprocalSum_le_of_verifyMaskTree
    (by unfold sidonUpperTargetScaled; omega)
    sidonLindstromTable_valid sidonTailTable_valid sidonUpperCertTree_valid F hF
  simpa [sidonUpperTargetScaled, certScale] using hraw

/-- Every positive Sidon set `S ⊆ ℕ⁺` (finite or infinite) has summable reciprocals bounded above
by `2183998999999 / 10^{12}`. -/
theorem summable_and_sidonReciprocalSum_le_proof {S : Set ℕ} (hS : IsPositiveSidonSet S) :
    Summable (fun s : S => (1 : ℝ) / (s.1 : ℝ)) ∧
      sidonReciprocalSum S ≤ (2183998999999 : ℝ) / (1000000000000 : ℝ) := by
  classical
  have hfin_le : ∀ u : Finset S,
      ∑ s ∈ u, (1 : ℝ) / (s.1 : ℝ) ≤ (2183998999999 : ℝ) / (1000000000000 : ℝ) := by
    intro u
    let F : Finset ℕ := u.image Subtype.val
    have hinj : Set.InjOn (Subtype.val : S → ℕ) (u : Set S) := fun _ _ _ _ h => Subtype.ext h
    have hsub : (F : Set ℕ) ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
      exact s.2
    have hF_sidon : IsPositiveSidonFinset F := isPositiveSidonSet_subset hS hsub
    have hsum_eq : ∑ s ∈ u, (1 : ℝ) / (s.1 : ℝ) = finsetReciprocalSum F := by
      unfold finsetReciprocalSum
      symm
      exact Finset.sum_image fun a ha b hb h => hinj ha hb h
    rw [hsum_eq]
    exact finsetReciprocalSum_le_certified_bound F hF_sidon
  have hnonneg : ∀ s : S, 0 ≤ (1 : ℝ) / (s.1 : ℝ) := fun _ => by positivity
  have hsum : Summable (fun s : S => (1 : ℝ) / (s.1 : ℝ)) :=
    summable_of_sum_le hnonneg hfin_le
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_le⟩

/-- Explicit infinite positive Sidon set obtained by doubling-completing `kleinwaksInitialFinset`. -/
def kleinwaksInfiniteSidonSet : Set ℕ :=
  doublingCompletion kleinwaksInitialFinset
    (kleinwaksInitialFinset.max' kleinwaksInitialFinset_nonempty)

theorem isPositiveSidonSet_kleinwaksInfiniteSidonSet :
    IsPositiveSidonSet kleinwaksInfiniteSidonSet ∧ kleinwaksInfiniteSidonSet.Infinite :=
  isPositiveSidonSet_doublingCompletion_proof
    isPositiveSidonFinset_kleinwaksInitialFinset kleinwaksInitialFinset_nonempty

theorem sidonReciprocalSum_kleinwaksInfiniteSidonSet_gt :
    (43201 : ℝ) / 20000 < sidonReciprocalSum kleinwaksInfiniteSidonSet := by
  classical
  have hsidon := isPositiveSidonSet_kleinwaksInfiniteSidonSet.1
  have hsummable := (summable_and_sidonReciprocalSum_le_proof hsidon).1
  let emb : { x // x ∈ kleinwaksInitialFinset } ↪ kleinwaksInfiniteSidonSet :=
    ⟨fun x => ⟨x.1, Or.inl x.2⟩, fun a b h => by
      injection h with hval
      exact Subtype.ext hval⟩
  let subFinset : Finset kleinwaksInfiniteSidonSet :=
    kleinwaksInitialFinset.attach.map emb
  have hsub_sum :
      finsetReciprocalSum kleinwaksInitialFinset =
        ∑ s ∈ subFinset, (1 : ℝ) / (s.1 : ℝ) := by
    unfold finsetReciprocalSum
    simp only [subFinset, Finset.sum_map, emb]
    exact (Finset.sum_attach kleinwaksInitialFinset fun x => (1 : ℝ) / (x : ℝ)).symm
  have hle_tsum :
      ∑ s ∈ subFinset, (1 : ℝ) / (s.1 : ℝ) ≤ sidonReciprocalSum kleinwaksInfiniteSidonSet :=
    hsummable.sum_le_tsum subFinset fun _ _ => by positivity
  rw [← hsub_sum] at hle_tsum
  exact lt_of_lt_of_le finsetReciprocalSum_kleinwaksInitialFinset_gt hle_tsum

private theorem sidonReciprocalValues_bddAbove :
    BddAbove { x : ℝ | ∃ S : Set ℕ, IsPositiveSidonSet S ∧ x = sidonReciprocalSum S } := by
  refine ⟨(2183998999999 : ℝ) / (1000000000000 : ℝ), ?_⟩
  rintro x ⟨S, hS, rfl⟩
  exact (summable_and_sidonReciprocalSum_le_proof hS).2

private theorem sidonReciprocalValues_nonempty :
    { x : ℝ | ∃ S : Set ℕ, IsPositiveSidonSet S ∧ x = sidonReciprocalSum S }.Nonempty :=
  ⟨sidonReciprocalSum kleinwaksInfiniteSidonSet,
    kleinwaksInfiniteSidonSet, isPositiveSidonSet_kleinwaksInfiniteSidonSet.1, rfl⟩

/-- Certified rational upper bound `distinctDistanceConstant ≤ 2183998999999 / 10^{12}`. -/
theorem distinctDistanceConstant_le_certified_bound_proof :
    distinctDistanceConstant ≤ (2183998999999 : ℝ) / (1000000000000 : ℝ) := by
  unfold distinctDistanceConstant
  refine csSup_le sidonReciprocalValues_nonempty ?_
  rintro x ⟨S, hS, rfl⟩
  exact (summable_and_sidonReciprocalSum_le_proof hS).2

/-- **Sharpened Main Upper-Bound Theorem**:
The Distinct Distance Constant satisfies `distinctDistanceConstant < 273 / 125 = 2.184`,
strictly improving the prior `< 219 / 100 = 2.19` bound as well as Riblet–Schehr
(`arXiv:2505.20851v2`, `≤ 2.247307`) and Yovanof–Taylor (2000, `< 2.24732646`) by more than `0.0633`. -/
theorem distinctDistanceConstant_lt_273_div_125_proof :
    distinctDistanceConstant < (273 : ℝ) / 125 := by
  have hle := distinctDistanceConstant_le_certified_bound_proof
  have hlt : (2183998999999 : ℝ) / (1000000000000 : ℝ) < (273 : ℝ) / 125 := by norm_num
  exact lt_of_le_of_lt hle hlt

/-- Corollary preserving the `< 219 / 100 = 2.19` bound. -/
theorem distinctDistanceConstant_lt_219_div_100 :
    distinctDistanceConstant < (219 : ℝ) / 100 := by
  have h := distinctDistanceConstant_lt_273_div_125_proof
  linarith

/-- Strict improvement over `224 / 100 = 2.240` and Riblet–Schehr's `2247307 / 1000000`. -/
theorem distinctDistanceConstant_lt_riblet_schehr :
    distinctDistanceConstant < (224 : ℝ) / 100 ∧
      distinctDistanceConstant < (2247307 : ℝ) / 1000000 := by
  have hmain := distinctDistanceConstant_lt_273_div_125_proof
  constructor <;> linarith

/-- **Certified Initial Lower-Bound Theorem**:
`43201 / 20000 = 2.16005 < distinctDistanceConstant` (in particular `54 / 25 = 2.16 < DDC`). -/
theorem distinctDistanceConstant_gt_lower_bound :
    (43201 : ℝ) / 20000 < distinctDistanceConstant ∧
      (54 : ℝ) / 25 < distinctDistanceConstant := by
  have hmem :
      sidonReciprocalSum kleinwaksInfiniteSidonSet ∈
        { x : ℝ | ∃ S : Set ℕ, IsPositiveSidonSet S ∧ x = sidonReciprocalSum S } :=
    ⟨kleinwaksInfiniteSidonSet, isPositiveSidonSet_kleinwaksInfiniteSidonSet.1, rfl⟩
  have hle : sidonReciprocalSum kleinwaksInfiniteSidonSet ≤ distinctDistanceConstant :=
    le_csSup sidonReciprocalValues_bddAbove hmem
  have hgt := lt_of_lt_of_le sidonReciprocalSum_kleinwaksInfiniteSidonSet_gt hle
  exact ⟨hgt, by linarith⟩

/-- Equivalence of `distinctDistanceConstant` with the supremum over all finite positive Sidon
sets `F : Finset ℕ`. -/
theorem distinctDistanceConstant_eq_sSup_finset_proof :
    distinctDistanceConstant =
      sSup { x : ℝ | ∃ F : Finset ℕ, IsPositiveSidonFinset F ∧ x = finsetReciprocalSum F } := by
  classical
  let finValues := { x : ℝ | ∃ F : Finset ℕ, IsPositiveSidonFinset F ∧ x = finsetReciprocalSum F }
  have hfin_nonempty : finValues.Nonempty :=
    ⟨finsetReciprocalSum kleinwaksInitialFinset,
      kleinwaksInitialFinset, isPositiveSidonFinset_kleinwaksInitialFinset, rfl⟩
  have hfin_bdd : BddAbove finValues := by
    refine ⟨(2183998999999 : ℝ) / (1000000000000 : ℝ), ?_⟩
    rintro x ⟨F, hF, rfl⟩
    exact finsetReciprocalSum_le_certified_bound F hF
  apply le_antisymm
  · unfold distinctDistanceConstant
    refine csSup_le sidonReciprocalValues_nonempty ?_
    rintro x ⟨S, hS, rfl⟩
    have hsummable := (summable_and_sidonReciprocalSum_le_proof hS).1
    refine hsummable.tsum_le_of_sum_le fun u => ?_
    let F : Finset ℕ := u.image Subtype.val
    have hinj : Set.InjOn (Subtype.val : S → ℕ) (u : Set S) := fun _ _ _ _ h => Subtype.ext h
    have hsub : (F : Set ℕ) ⊆ S := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨s, _, rfl⟩
      exact s.2
    have hF_sidon : IsPositiveSidonFinset F := isPositiveSidonSet_subset hS hsub
    have hsum_eq : ∑ s ∈ u, (1 : ℝ) / (s.1 : ℝ) = finsetReciprocalSum F := by
      unfold finsetReciprocalSum
      symm
      exact Finset.sum_image fun a ha b hb h => hinj ha hb h
    rw [hsum_eq]
    exact le_csSup hfin_bdd ⟨F, hF_sidon, rfl⟩
  · refine csSup_le hfin_nonempty ?_
    rintro x ⟨F, hF, rfl⟩
    have hF_set : IsPositiveSidonSet (F : Set ℕ) := hF
    have htsum_eq : sidonReciprocalSum (F : Set ℕ) = finsetReciprocalSum F := by
      unfold sidonReciprocalSum finsetReciprocalSum
      rw [tsum_fintype]
      exact Finset.sum_coe_sort F fun s => (1 : ℝ) / (s : ℝ)
    rw [← htsum_eq]
    exact le_csSup sidonReciprocalValues_bddAbove ⟨(F : Set ℕ), hF_set, rfl⟩

end TruthMines.Results.SidonDistinctDistanceConstant
