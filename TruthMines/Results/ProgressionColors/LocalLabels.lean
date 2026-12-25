/-
Adapted from Danil Pokulevskii, E160Upper/LocalLabels.lean (Apache-2.0).
Source revision and changes are documented in NOTICE.md.
-/
module

public import TruthMines.Results.ProgressionColors.HashCover
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Choosing local hash labels and one list per vertex across all scales

The families can be exponentially numerous; the list cost uses only the
number of families that are dangerous at that particular vertex and scale.
Centre indices need not be the same type at different scales. No uniqueness
assumption is needed about the closest centre.
-/

@[expose] public section

namespace TruthMines.Results.ProgressionColors

open scoped Classical
open Finset Real

variable {X E : Type*} [PseudoMetricSpace E] {T m : ℕ}

/-- Only the coarse identifiers and the list must be stored as colours.
The centres are public, fixed data of the construction. -/
structure LocalLabels (u : Fin T → X → Fin m → E) (rd ri r R : ℝ)
    (L F B ℓ : ℕ) where
  coarse : Fin T → X → Fin L × (Fin m → Fin F × Fin (2*B))
  centres : Fin T → Fin L → Fin m → Set E
  list : X → Fin ℓ → Fin m
  good : ∀ s x j w, w ∈ centres s (coarse s x).1 j → ri < dist (u s x j) w
  same : ∀ s x y j, coarse s x = coarse s y → dist (u s x j) (u s y j) + r ≤ R →
    ∃ w ∈ centres s (coarse s x).1 j, dist (u s x j) w ≤ r ∧ dist (u s y j) w ≤ r
  hit : ∀ s x t, m ≤ 32 * #{j | ∃ w ∈ centres s t j, dist (u s x j) w ≤ rd} →
    ∃ i, ∃ w ∈ centres s t (list x i), dist (u s x (list x i)) w ≤ rd

/-- All scales at once, from finite centre data at each separate scale. -/
theorem nonempty_local_labels [Fintype X] (u : Fin T → X → Fin m → E)
    {rd ri r R : ℝ} {L J F B ℓ : ℕ}
    (hm : 0 < m) (hB : 0 < B) (hF : Fintype.card X < 2 ^ F)
    (hℓ : (T : ℝ) * J * exp (-(ℓ : ℝ) / 32) < 1)
    (hc : ∀ s, ∃ (Q : ℕ) (C : Fin L → Fin m → Fin Q → E), 0 < Q ∧
        (∀ x, ∃ t, ∀ j, (∃ i, dist (u s x j) (C t j i) ≤ r) ∧
          (∀ i, ri < dist (u s x j) (C t j i))) ∧
        (∀ x, #{t | m ≤ 32 * #{j | ∃ i, dist (u s x j) (C t j i) ≤ rd}} < J) ∧
        (∀ x t j, #{i | dist (u s x j) (C t j i) ≤ R} < B)) :
    Nonempty (LocalLabels u rd ri r R L F B ℓ) := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  choose Q C _hQ hg hd hN using hc
  choose fam hfam using hg
  have hn : ∀ s x j, ∃ i, dist (u s x j) (C s (fam s x) j i) ≤ r :=
    fun s x j => (hfam s x j).1
  choose near hnear using hn
  let A (s : Fin T) (t : Fin L) (j : Fin m) (x : X) : Finset (Fin (Q s)) :=
    {i | dist (u s x j) (C s t j i) ≤ R}
  have hh (s : Fin T) (t : Fin L) (j : Fin m) :=
    exists_hashes (univ : Finset X) (A s t j) (fun x => near s x j) B F hB
      (fun z _ => (hN s z t j).le) (by rwa [card_univ])
  choose hash hHash using hh
  have hI : ∀ s x j, ∃ p, ∀ i ∈ A s (fam s x) j x,
      hash s (fam s x) j p i = hash s (fam s x) j p (near s x j) →
      i = near s x j :=
    fun s x j => hHash s (fam s x) j x (mem_univ _)
  choose ix hIx using hI
  let code (s : Fin T) (x : X) :=
    (fam s x, fun j => (ix s x j, hash s (fam s x) j (ix s x j) (near s x j)))
  let danger (s : Fin T) (x : X) (t : Fin L) : Finset (Fin m) :=
    {j | ∃ i, dist (u s x j) (C s t j i) ≤ rd}
  let severe (x : X) (s : Fin T) : Finset (Fin L) := {t | m ≤ 32 * (danger s x t).card}
  let tests (x : X) : Finset (Σ _ : Fin T, Fin L) := (univ : Finset (Fin T)).sigma (severe x)
  have hc' (x : X) : (tests x).card ≤ T * J := by
    have hh' (s : Fin T) (_ : s ∈ (univ : Finset (Fin T))) : (severe x s).card ≤ J :=
      (hd s x).le
    rw [show (tests x).card = ∑ s, (severe x s).card from card_sigma _ _]
    simpa using sum_le_sum hh'
  let tested (x : X) (p : Σ _ : Fin T, Fin L) := danger p.1 x p.2
  have ht (x : X) : ∀ p ∈ tests x, Fintype.card (Fin m) ≤ 32 * (tested x p).card := by
    intro p hp
    rw [Fintype.card_fin]
    exact (mem_filter.mp (mem_sigma.mp hp).2).2
  have hl (x : X) : ((tests x).card : ℝ) * exp (-(ℓ : ℝ) / 32) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show ((tests x).card : ℝ) ≤ (T : ℝ) * J by exact_mod_cast hc' x) (exp_pos _).le) hℓ
  have hpick (x : X) := exists_hitting_list (tests x) (tested x) ℓ (ht x) (hl x)
  choose pick hPick using hpick
  refine ⟨⟨code, (fun s t j => Set.range (C s t j)), pick, ?_, ?_, ?_⟩⟩
  · intro s x j w hw
    obtain ⟨i,rfl⟩ := hw
    exact (hfam s x j).2 i
  · intro s x y j he hdist
    have ht' : fam s x = fam s y := congrArg Prod.fst he
    have hix : ix s x j = ix s y j := congrArg (fun p => (p.2 j).1) he
    have hval : hash s (fam s x) j (ix s x j) (near s x j) =
        hash s (fam s y) j (ix s y j) (near s y j) :=
      congrArg (fun p => (p.2 j).2) he
    rw [← ht', ← hix] at hval
    have hy : dist (u s y j) (C s (fam s x) j (near s y j)) ≤ r := by
      rw [ht']
      exact hnear s y j
    have hmem : near s y j ∈ A s (fam s x) j x := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      exact (dist_triangle _ (u s y j) _).trans ((add_le_add_right hy _).trans hdist)
    have hEq := hIx s x j (near s y j) hmem hval.symm
    rw [hEq] at hy
    exact ⟨_, ⟨near s x j,rfl⟩, hnear s x j, hy⟩
  · intro s x t hsize
    have hd' : m ≤ 32 * (danger s x t).card := by
      refine hsize.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
      intro j hj
      obtain ⟨_,w,⟨i,rfl⟩,hi⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_univ _,i,hi⟩
    have hp : (⟨s,t⟩ : Σ _ : Fin T, Fin L) ∈ tests x :=
      mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hd'⟩⟩
    obtain ⟨i,hi⟩ := hPick x _ hp
    obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
    exact ⟨i,_,⟨j,rfl⟩,hj⟩

end TruthMines.Results.ProgressionColors
