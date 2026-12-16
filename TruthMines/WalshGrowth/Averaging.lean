module

public import TruthMines.WalshGrowth.Weight

/-!
# From entropy of projections to a strict gain in expectation
-/

@[expose] public section

noncomputable section

namespace TruthMines.WalshGrowth

open Finset Real
open scoped Classical BigOperators

variable {ι J : Type*} [DecidableEq ι] [DecidableEq J] [Fintype J]

/-- At the higher levels we only need nonzero entries. -/
def high (U : Finset ι) (a : Finset ι → ℝ) :=
  U.powerset.filter fun S => 3 ≤ S.card ∧ a S ≠ 0

def highPart (V : ℝ → ℝ) (U : Finset ι) (a : Finset ι → ℝ) :=
  ∑ S ∈ high U a, (S.card+1:ℝ)*atom V a S

variable {U S : Finset ι} {a : Finset ι → ℝ} {F : Finset (Finset ι)}
    {w : Finset ι → ℝ} {L : ℝ}

lemma gain_entry (hL : 1000 ≤ L) (hl : (Fintype.card J:ℝ) = L)
    (hS : S ⊆ U) (hs : 3 ≤ S.card) {c : ι → J} (hc : balanced S c) (hw : 0 ≤ w S) :
    w S * credit L S.card (second S c) (third S c) - w S * log (w S) ≤
      ∑ j : J, (projected (scale L) w F (block U c j) S +
        w S * (log (cell F w (block U c j) S) - log (w S))) := by
  have hr : 0 < (S.card:ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have he (j : J) :
      projected (scale L) w F (block U c j) S +
        w S * (log (cell F w (block U c j) S) - log (w S)) =
      w S * (((S \ block U c j).card:ℝ)+1 +
        cost (scale L) S.card (S \ block U c j).card) -
          count S c j * (w S * log (w S) / S.card) := by
    unfold projected
    dsimp only
    field_simp
    linear_combination w S * log (w S) * (size_drop hS c j)
  simp_rw [he]
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, count_sum, mul_div_cancel₀ _ hr.ne']
  exact sub_le_sub (mul_le_mul_of_nonneg_left (aggregate_gain hS hs hL hl hc) hw) le_rfl

theorem credit_projection (hL : 1000 ≤ L) (hl : (Fintype.card J:ℝ) = L)
    (hf : F ⊆ high U a) {c : ι → J} (hc : ∀ S ∈ F, balanced S c)
    (hw : ∀ S ∈ F, 0 < w S) (hn : ∑ S ∈ F, w S ≤ 1) :
    ∑ S ∈ F, w S * credit L S.card (second S c) (third S c) ≤
      ∑ j : J, ∑ S ∈ F, projected (scale L) w F (block U c j) S := by
  have h1 := sum_le_sum (s := F) (fun S hS =>
    gain_entry (F := F) hL hl (mem_powerset.mp (mem_filter.mp (hf hS)).1)
      (mem_filter.mp (hf hS)).2.1 (hc S hS) (hw S hS).le)
  rw [sum_sub_distrib, sum_comm (s := F) (t := univ)] at h1
  simp only [sum_add_distrib] at h1
  have h2 := deletion_entropy hw hn univ (block U c) (block_disjoint U c)
  unfold lost at h2
  exact (sub_le_sub_iff_right _).mp ((h1.trans (add_le_add le_rfl h2)).trans_eq (sub_eq_add_neg _ _).symm)

variable [Fintype ι]

theorem one_coloring (hL : 1000 ≤ L) (hl : (Fintype.card J:ℝ) = L)
    (hn : potential (scale L) U a ≤ 1) (c : ι → J) :
    ∑ S ∈ high U a, atom (scale L) a S * credit L S.card (second S c) (third S c) ≤
      ∑ j : J, 𝔼 y, potential (scale L) (U \ block U c j)
        (fixBlock (block U c j) a (sign ∘ y)) := by
  let F := (high U a).filter (fun S => balanced S c)
  have hf : F ⊆ high U a := filter_subset _ _
  have hsub : F ⊆ focus U := by
    intro S h
    obtain ⟨hS,hs,_⟩ := mem_filter.mp (hf h)
    exact mem_filter.mpr ⟨hS,by omega⟩
  have hc : ∀ S ∈ F, balanced S c := fun _ h => (mem_filter.mp h).2
  have ha : ∀ S ∈ F, a S ≠ 0 := fun _ h => (mem_filter.mp (hf h)).2.2
  have hw : ∀ S ∈ F, 0 < atom (scale L) a S := fun _ h => atom_pos (scale_pos _) (ha _ h)
  have hn' : ∑ S ∈ F, atom (scale L) a S ≤ 1 := by
    apply le_trans _ hn
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub
      (fun S _ _ => mul_nonneg (by positivity) (atom_nn (scale_pos _) _ _)))
    exact sum_le_sum fun S hS => le_mul_of_one_le_left (hw S hS).le (by simp)
  have hh := credit_projection hL hl hf hc hw hn'
  refine le_trans ?_ (hh.trans ?_)
  · rw [← sum_filter_add_sum_filter_not (high U a) (fun S => balanced S c)]
    refine add_le_of_nonpos_right (sum_nonpos fun S hS => ?_)
    exact mul_nonpos_of_nonneg_of_nonpos (atom_nn (scale_pos _) _ _)
      (bad_credit (mem_filter.mp (mem_filter.mp hS).1).2.1 hL (mem_filter.mp hS).2)
  · refine sum_le_sum fun j _ => block_projection (scale_pos L) ha (block U c j) U ?_
    intro S hS
    obtain ⟨hS',hs,_⟩ := mem_filter.mp (hf hS)
    have hsub' := mem_powerset.mp hS'
    exact mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset_sdiff hsub' (Subset.refl _)),
      size_two hsub' hs (hc _ hS) j⟩

variable [Nonempty J]

theorem high_bound (hL : 1000 ≤ L) (hl : (Fintype.card J:ℝ) = L)
    (hn : potential (scale L) U a ≤ 1)
    (hfix : ∀ D ⊆ U, ∀ y, potential (scale L) (U \ D) (fixBlock D a (sign ∘ y)) ≤ 1) :
    (L + 1/L) * highPart (scale L) U a ≤ L := by
  have hc (c : ι → J) :
      ∑ S ∈ high U a, atom (scale L) a S * credit L S.card (second S c) (third S c) ≤ L := by
    apply (one_coloring hL hl hn c).trans
    have hu : ∑ _j : J, (1:ℝ) = L := by simp [hl]
    refine le_trans (sum_le_sum (s := univ) ?_) hu.le
    exact fun j _ => expect_le univ_nonempty fun y _ => hfix _ (filter_subset _ _) y
  have he := expect_le univ_nonempty (fun c _ => hc c)
  rw [expect_sum_comm] at he
  apply le_trans _ he
  rw [highPart, mul_sum]
  refine sum_le_sum fun S hS => ?_
  rw [← mul_expect, ← mul_assoc, mul_comm _ (atom ..)]
  exact mul_le_mul_of_nonneg_left (expected_credit (mem_filter.mp hS).2.1 hL hl)
    (atom_nn (scale_pos _) _ _)

end TruthMines.WalshGrowth
