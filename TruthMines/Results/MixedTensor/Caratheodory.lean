module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import TruthMines.Results.MixedTensor.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-dimensional positive-cone Carathéodory reduction

Any finite nonnegative linear combination of vectors in `Fin D → ℝ` equals a
strictly positive linear combination of at most `D` of those vectors.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.MixedTensor

open Finset

/-- Elementary Gaussian elimination on `Finset`: more columns than rows have a
nontrivial kernel vector supported on `s`. -/
lemma finset_kernel_exists {ι : Type} [DecidableEq ι] :
    ∀ (D : ℕ) {s : Finset ι}, D < s.card → ∀ (A : Fin D → ι → ℝ),
      ∃ g : ι → ℝ, (∀ d : Fin D, ∑ j ∈ s, g j * A d j = 0) ∧ ∃ j ∈ s, g j ≠ 0
  | 0, s, hs, _ => by
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hs
    refine ⟨fun j => if j = j₀ then 1 else 0, fun d => Fin.elim0 d, j₀, hj₀, ?_⟩
    simp
  | D + 1, s, hs, A => by
    by_cases hall : ∀ j ∈ s, A 0 j = 0
    · obtain ⟨g, hg, hj⟩ := finset_kernel_exists D (Nat.lt_of_succ_lt hs) (fun d => A d.succ)
      refine ⟨g, fun d => ?_, hj⟩
      refine Fin.cases ?_ (fun d' => hg d') d
      exact Finset.sum_eq_zero (fun j hj => by rw [hall j hj, mul_zero])
    · push Not at hall
      obtain ⟨p, hp, hp0⟩ := hall
      let s' := s.erase p
      have hcard : D < s'.card := by
        dsimp only [s']
        have := Finset.card_erase_add_one hp
        omega
      let A' : Fin D → ι → ℝ := fun d j =>
        A d.succ j - (A d.succ p / A 0 p) * A 0 j
      obtain ⟨h, hh, j₀, hj₀, hj₀_ne⟩ := finset_kernel_exists D hcard A'
      have hj₀_ne_p : j₀ ≠ p := (Finset.mem_erase.mp hj₀).1
      have hj₀_s : j₀ ∈ s := (Finset.mem_erase.mp hj₀).2
      let gp : ℝ := -(∑ i ∈ s', h i * A 0 i) / A 0 p
      let g : ι → ℝ := fun j => if j = p then gp else h j
      have hsum_eq : ∀ f : ι → ℝ, ∑ j ∈ s, g j * f j = gp * f p + ∑ i ∈ s', h i * f i := by
        intro f
        rw [← Finset.add_sum_erase s (fun j => g j * f j) hp]
        congr 1
        · simp [g]
        · refine Finset.sum_congr rfl (fun i hi => ?_)
          have hip : i ≠ p := (Finset.mem_erase.mp hi).1
          simp [g, hip]
      refine ⟨g, fun d => ?_, j₀, hj₀_s, by simp [g, hj₀_ne_p, hj₀_ne]⟩
      refine Fin.cases ?_ (fun d' => ?_) d
      · rw [hsum_eq (A 0)]
        unfold gp
        have : -(∑ i ∈ s', h i * A 0 i) / A 0 p * A 0 p = -(∑ i ∈ s', h i * A 0 i) :=
          div_mul_cancel₀ _ hp0
        linarith
      · rw [hsum_eq (A d'.succ)]
        have hd' := hh d'
        have hexp : (∑ i ∈ s', h i * A' d' i) =
            (∑ i ∈ s', h i * A d'.succ i) -
              (A d'.succ p / A 0 p) * (∑ i ∈ s', h i * A 0 i) := by
          unfold A'
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        have hgp : gp * A d'.succ p =
            -(A d'.succ p / A 0 p) * (∑ i ∈ s', h i * A 0 i) := by
          unfold gp; ring
        linarith

/-- Conical Carathéodory theorem: any finite nonnegative combination of vectors
in `Fin D → ℝ` reduces to a strictly positive combination of at most `D` points. -/
lemma caratheodory_cone {ι : Type} [DecidableEq ι] (D : ℕ) :
    ∀ (s : Finset ι) (w : ι → ℝ), (∀ j ∈ s, 0 ≤ w j) →
      ∀ (V : ι → Fin D → ℝ),
        ∃ (t : Finset ι) (w' : ι → ℝ),
          t ⊆ s ∧ t.card ≤ D ∧ (∀ j ∈ t, 0 < w' j) ∧
          ∀ d : Fin D, ∑ j ∈ t, w' j * V j d = ∑ j ∈ s, w j * V j d := by
  suffices haux : ∀ (n : ℕ) (s : Finset ι), s.card ≤ n → ∀ (w : ι → ℝ),
      (∀ j ∈ s, 0 ≤ w j) → ∀ (V : ι → Fin D → ℝ),
        ∃ (t : Finset ι) (w' : ι → ℝ),
          t ⊆ s ∧ t.card ≤ D ∧ (∀ j ∈ t, 0 < w' j) ∧
          ∀ d : Fin D, ∑ j ∈ t, w' j * V j d = ∑ j ∈ s, w j * V j d from
    fun s => haux s.card s le_rfl
  intro n
  induction n with
  | zero =>
    intro s hs w _ V
    have hemp : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    subst hemp
    exact ⟨∅, w, Subset.rfl, Nat.zero_le D, fun _ h => absurd h (notMem_empty _), fun _ => rfl⟩
  | succ n ih =>
    intro s hn w hw V
    let sPos := s.filter (fun j => 0 < w j)
    have hsPos_sub : sPos ⊆ s := Finset.filter_subset _ s
    have hsPos_pos : ∀ j ∈ sPos, 0 < w j := fun j hj => (Finset.mem_filter.mp hj).2
    have hsum_pos : ∀ d : Fin D, ∑ j ∈ sPos, w j * V j d = ∑ j ∈ s, w j * V j d := by
      intro d
      refine Finset.sum_subset hsPos_sub (fun j hjs hjn => ?_)
      have hnp : ¬ 0 < w j := fun hp => hjn (Finset.mem_filter.mpr ⟨hjs, hp⟩)
      have hw0 : w j = 0 := le_antisymm (not_lt.mp hnp) (hw j hjs)
      rw [hw0, zero_mul]
    by_cases hle : sPos.card ≤ D
    · exact ⟨sPos, w, hsPos_sub, hle, hsPos_pos, hsum_pos⟩
    · have hgt : D < sPos.card := not_le.mp hle
      obtain ⟨g₀, hg₀_sum, j₀, hj₀, hj₀_ne⟩ :=
        finset_kernel_exists D hgt (fun d j => V j d)
      have hex_pos : ∃ (g : ι → ℝ),
          (∀ d : Fin D, ∑ j ∈ sPos, g j * V j d = 0) ∧ ∃ j₁ ∈ sPos, 0 < g j₁ := by
        rcases lt_or_gt_of_ne hj₀_ne with hneg | hpos
        · refine ⟨fun j => -g₀ j, fun d => ?_, j₀, hj₀, by linarith⟩
          have : (∑ j ∈ sPos, -g₀ j * V j d) = -(∑ j ∈ sPos, g₀ j * V j d) := by
            simp only [neg_mul, Finset.sum_neg_distrib]
          rw [this, hg₀_sum d, neg_zero]
        · exact ⟨g₀, hg₀_sum, j₀, hj₀, hpos⟩
      obtain ⟨g, hg_sum, j₁, hj₁, hj₁_pos⟩ := hex_pos
      let P := sPos.filter (fun j => 0 < g j)
      have hPne : P.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨hj₁, hj₁_pos⟩⟩
      obtain ⟨p, hpP, hp_min⟩ := Finset.exists_min_image P (fun j => w j / g j) hPne
      have hpsPos : p ∈ sPos := (Finset.mem_filter.mp hpP).1
      have hgp_pos : 0 < g p := (Finset.mem_filter.mp hpP).2
      let lam : ℝ := w p / g p
      have hlam_pos : 0 < lam := div_pos (hsPos_pos p hpsPos) hgp_pos
      let w₁ : ι → ℝ := fun j => w j - lam * g j
      have hw₁_nn : ∀ j ∈ sPos, 0 ≤ w₁ j := by
        intro j hj
        unfold w₁
        by_cases hgj : 0 < g j
        · have hjP : j ∈ P := Finset.mem_filter.mpr ⟨hj, hgj⟩
          have hmin : lam ≤ w j / g j := hp_min j hjP
          have := (le_div_iff₀ hgj).mp hmin
          linarith
        · have hgj_le : g j ≤ 0 := not_lt.mp hgj
          have hmul_np : lam * g j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam_pos.le hgj_le
          linarith [hsPos_pos j hj]
      have hw₁_p : w₁ p = 0 := by
        unfold w₁ lam
        have := div_mul_cancel₀ (w p) hgp_pos.ne'
        linarith
      let s₁ := sPos.erase p
      have hs₁_sub : s₁ ⊆ s := (Finset.erase_subset p sPos).trans hsPos_sub
      have hs₁_le : s₁.card ≤ n := by
        have h1 : s₁.card < sPos.card := Finset.card_erase_lt_of_mem hpsPos
        have h2 : sPos.card ≤ s.card := Finset.card_le_card hsPos_sub
        exact Nat.le_of_lt_succ (lt_of_lt_of_le (lt_of_lt_of_le h1 h2) hn)
      have hs₁_sum : ∀ d : Fin D, ∑ j ∈ s₁, w₁ j * V j d = ∑ j ∈ s, w j * V j d := by
        intro d
        have her : ∑ j ∈ sPos, w₁ j * V j d = w₁ p * V p d + ∑ j ∈ s₁, w₁ j * V j d := by
          rw [← Finset.add_sum_erase sPos (fun j => w₁ j * V j d) hpsPos]
        rw [hw₁_p, zero_mul, zero_add] at her
        rw [← her]
        have hlin : (∑ j ∈ sPos, w₁ j * V j d) =
            (∑ j ∈ sPos, w j * V j d) - lam * (∑ j ∈ sPos, g j * V j d) := by
          unfold w₁
          simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [hlin, hg_sum d, mul_zero, sub_zero, hsum_pos d]
      obtain ⟨t, w', ht_sub, ht_card, hw'_pos, ht_sum⟩ :=
        ih s₁ hs₁_le w₁ (fun j hj => hw₁_nn j (Finset.erase_subset p sPos hj)) V
      exact ⟨t, w', ht_sub.trans hs₁_sub, ht_card, hw'_pos, fun d => (ht_sum d).trans (hs₁_sum d)⟩

end TruthMines.Results.MixedTensor
