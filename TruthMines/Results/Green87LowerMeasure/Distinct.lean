module

public import TruthMines.Results.Green87LowerMeasure.Collisions

/-! Growth of a list with all subset sums distinct. -/
@[expose] public section

noncomputable section
namespace TruthMines.Results.Green87LowerMeasure
open Finset

def Full (a : List ℤ) := (sums a).card = 2 ^ a.length

def diffs : List ℤ → Finset ℤ
  | [] => {0}
  | x :: a => diffs a ∪ (diffs a).image (x + ·) ∪ (diffs a).image (· - x)

lemma diffs_card (a : List ℤ) : (diffs a).card ≤ 3^a.length := by
  induction a with
  | nil => simp [diffs]
  | cons x a ih =>
    rw [diffs, List.length_cons, pow_succ]
    refine (card_union_le _ _).trans ?_
    have h := (card_union_le (diffs a) ((diffs a).image (x + ·))).trans
      (Nat.add_le_add_left card_image_le _)
    have h' : ((diffs a).image (· - x)).card ≤ (diffs a).card := card_image_le
    omega

lemma sub_mem_diffs {a : List ℤ} {u v : ℤ} (hu : u ∈ sums a) (hv : v ∈ sums a) :
    u - v ∈ diffs a := by
  induction a generalizing u v with
  | nil => simp [sums] at hu hv; simp [diffs, hu, hv]
  | cons x a ih =>
    simp only [sums, mem_union, mem_image] at hu hv
    simp only [diffs, mem_union, mem_image]
    rcases hu with hu|⟨u,hu,rfl⟩ <;> rcases hv with hv|⟨v,hv,rfl⟩
    · exact .inl (.inl (ih hu hv))
    · exact .inr ⟨_, ih hu hv, by ring⟩
    · exact .inl (.inr ⟨_, ih hu hv, by ring⟩)
    · rw [add_sub_add_left_eq_sub]
      exact .inl (.inl (ih hu hv))

lemma Full.cons {a : List ℤ} (ha : Full a) {x : ℤ} (hx : x ∉ diffs a) : Full (x::a) := by
  have he : overlap a x = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun u hu => hx ?_
    obtain ⟨hu,hv⟩ := mem_inter.mp hu
    obtain ⟨v,hv2,rfl⟩ := mem_image.mp hv
    simpa using sub_mem_diffs hu hv2
  have h := sums_cons x a
  unfold Full at *
  rw [he, card_empty, ha] at h
  rw [List.length_cons, pow_succ]
  omega

def keep : ℝ := 9999 / 10000

lemma keep_nonneg : 0 ≤ keep := by norm_num [keep]

lemma one_draw_full (i : ℕ) (g : ℤ → ℝ) (hg : ∀ x, 0 ≤ g x)
    {a : List ℤ} (ha : Full a) (hsize : (3:ℝ)^a.length * (8/2^i) ≤ 1/10000)
    {v : ℝ} (hv : 0 ≤ v) (h : ∀ x, Full (x :: a) → v ≤ g x) :
    keep * v ≤ ∑ k ∈ range (2^(i+1)), atom i k * g ((k:ℤ)+1) := by
  have hm := mass_le i (diffs a)
  have he : ((diffs a).card : ℝ) ≤ 3^a.length := by exact_mod_cast diffs_card a
  have hbad := hm.trans ((mul_le_mul_of_nonneg_right he (by positivity)).trans hsize)
  calc
    _ ≤ (∑ k ∈ range (2^(i+1)), (atom i k -
        if (k:ℤ)+1 ∈ diffs a then atom i k else 0)) * v := by
      apply mul_le_mul_of_nonneg_right _ hv
      rw [sum_sub_distrib, atom_total, keep]
      linarith
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply sum_le_sum
      intro k _
      split
      · rw [sub_self, zero_mul]
        exact mul_nonneg (atom_nonneg _ _) (hg _)
      · rename_i hx
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left (h _ (ha.cons hx)) (atom_nonneg _ _)

lemma draws_full (i j : ℕ) {f : List ℤ → ℝ} (hf : ∀ a, 0 ≤ f a)
    {a : List ℤ} (ha : Full a) (hs : (3:ℝ)^(a.length+j) * (8/2^i) ≤ 1/10000)
    {v : ℝ} (hv : 0 ≤ v)
    (h : ∀ a' : List ℤ, a'.length = a.length + j → Full a' → v ≤ f a') :
    keep^j * v ≤ draws i f j a := by
  induction j generalizing a with
  | zero => simpa [draws] using h a rfl ha
  | succ j ih =>
    rw [draws, pow_succ', mul_assoc]
    have hl : (3:ℝ)^a.length * (8/2^i) ≤ 1/10000 := by
      refine le_trans ?_ hs
      gcongr <;> norm_num
    apply one_draw_full i (fun x => draws i f j (x::a))
      (fun x => draws_nonneg i hf j _) ha hl (mul_nonneg (pow_nonneg keep_nonneg j) hv)
    intro x hx
    apply ih hx
    · rw [List.length_cons, show a.length + 1 + j = a.length + (j+1) by omega]
      exact hs
    · intro a' h' ha'
      simp only [List.length_cons] at h'
      exact h a' (by omega) ha'

end TruthMines.Results.Green87LowerMeasure
