module

public import TruthMines.Results.SevenQuadratics.PairMass

/-!
# Summing the five correlation weights

A small exceptional set of numerators may contain many resonances. For
all remaining numerators the projection obstruction beats the critical
mass. This separation is needed for an absolute first moment.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {q K : ℕ} [NeZero q] {Q : Form} {E : Finset (Param (ZMod q))}
  {f : I → ZMod q → ℂ}

lemma weight_pos (Q : Form) (f : I → ZMod q → ℂ) (p) : 0 ≤ five (obsWeight Q f) p :=
  five_nonneg (fun _ _ ↦ amb_nonneg _ _) p

lemma weight_le_one (hf : ∀ i x, ‖f i x‖ ≤ 1) (p) : five (obsWeight Q f) p ≤ 1 :=
  prod_le_one₀ (fun _ _ ↦ amb_nonneg _ _) (fun i _ ↦ amb_le (hf i) _)

lemma total_mass (hQ : Q.Generic) (hg : ∀ p ∈ E, Q.good p)
    (hh : Q.height ≤ K) (ht : #q.divisors ≤ K) (hf : ∀ i x, ‖f i x‖ ≤ 1) :
    ∑ p ∈ E, five (obsWeight Q f) p ≤ (K:ℝ)^3 * (q:ℝ)^2 :=
  sum_five (fun _ _ ↦ amb_nonneg _ _) (fun i _ ↦ amb_le (hf i) _)
    (mass_bound hQ hg hh ht hf)

lemma resonance_size (hQ : Q.Generic) (hg : ∀ p ∈ E, Q.good p)
    (hh : Q.height ≤ K) (ht : #q.divisors ≤ K) (hf : ∀ i x, ‖f i x‖ ≤ 1)
    (hr : ∀ p ∈ E, Resonant Q f (K^10) p) : #E ≤ K^44 * q^2 := by
  have h10 : K ≤ K^10 := Nat.le_self_pow (by decide) _
  have hs := (concentrated_of_large (hh.trans h10) (ht.trans h10) hg hf hr).thin
  calc
    _ = ∑ _ ∈ E, (1:ℕ) := by simp
    _ ≤ ∑ p ∈ E, ann p.2 := sum_le_sum fun p _ ↦ ann_pos _
    _ ≤ ((K^10)^2 * Q.height * #q.divisors)^2 * q^2 :=
      weighted_pair hQ (show (0:I) ≠ 1 by decide) hg (hs 0)
        (fun p hp ↦ mem_image_of_mem (Q.obs 0) hp) (hs 1)
        (fun p hp ↦ mem_image_of_mem (Q.obs 1) hp)
    _ ≤ ((K^10)^2 * K * K)^2 * q^2 := by gcongr
    _ = _ := by ring

def heavyRows (Q : Form) (f : I → ZMod q → ℂ) (K : ℕ)
    (E : Finset (Param (ZMod q))) : Finset (ZMod q) :=
  univ.filter fun r ↦ K^60 * q < #{p ∈ E.filter (Resonant Q f (K^10)) | p.1 = r}

lemma heavy_rows (hQ : Q.Generic) (hg : ∀ p ∈ E, Q.good p)
    (hh : Q.height ≤ K) (ht : #q.divisors ≤ K) (hf : ∀ i x, ‖f i x‖ ≤ 1) :
    K^16 * #(heavyRows Q f K E) ≤ q := by
  have hp := (height_two Q).trans hh
  let L := E.filter (Resonant Q f (K^10))
  let B := heavyRows Q f K E
  have hl : #L ≤ K^44 * q^2 := resonance_size hQ (fun p hp ↦ hg p (mem_filter.mp hp).1)
    hh ht hf (fun p hp ↦ (mem_filter.mp hp).2)
  have hc : #B * (K^60 * q) ≤ #L := by
    calc
      _ = ∑ _ ∈ B, K^60 * q := by simp
      _ ≤ ∑ r ∈ B, #{p ∈ L | p.1 = r} := sum_le_sum fun r hr ↦
        (show K^60 * q < #{p ∈ L | p.1 = r} from (mem_filter.mp hr).2).le
      _ ≤ ∑ r, #{p ∈ L | p.1 = r} := sum_le_sum_of_subset (subset_univ _)
      _ = #L := (card_eq_sum_card_fiberwise (s := L) (t := univ) (f := Prod.fst)
        (fun _ _ ↦ mem_univ _)).symm
  have hq := NeZero.pos q
  apply Nat.le_of_mul_le_mul_right _ (show 0 < K^44*q by positivity)
  change K^16 * #B * _ ≤ _
  calc
    _ = #B * (K^60 * q) := by ring
    _ ≤ K^44 * q^2 := hc.trans hl
    _ = _ := by ring

def savingExp (Q : Form) := 60 * concentrationExp Q

lemma light_mass (hQ : Q.Generic) (hg : ∀ p ∈ E, Q.good p)
    (hh : Q.height ≤ K) (ht : #q.divisors ≤ K) (hf : ∀ i x, ‖f i x‖ ≤ 1)
    (hq : K ^ savingExp Q < q) {T : Finset (Param (ZMod q))} (hT : T ⊆ E)
    (hrow : ∀ p ∈ T, p.1 ∉ heavyRows Q f K E) :
    (K:ℝ)^2 * ∑ p ∈ T, five (obsWeight Q f) p ≤ 6 * (q:ℝ)^2 := by
  let L := T.filter (Resonant Q f (K^10))
  let A := T.filter fun p ↦ ¬ Resonant Q f (K^10) p
  have hk := (height_two Q).trans hh
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hl : Capped L (K^60 * q) := by
    intro r
    by_cases hr : r ∈ heavyRows Q f K E
    · have he : {p ∈ L | p.1 = r} = ∅ := by
        apply eq_empty_of_forall_notMem
        intro p hp
        obtain ⟨hp',he⟩ := mem_filter.mp hp
        exact hrow p (mem_filter.mp hp').1 (he.symm ▸ hr)
      rw [he,card_empty]; exact Nat.zero_le _
    · have hnot := mt (fun h ↦ mem_filter.mpr ⟨mem_univ r,h⟩ :
          K^60 * q < #{p ∈ E.filter (Resonant Q f (K^10)) | p.1 = r} →
          r ∈ heavyRows Q f K E) hr
      exact (card_le_card (filter_subset_filter _ (filter_subset_filter _ hT))).trans
        (le_of_not_gt hnot)
  have h60 : K ≤ K^60 := Nat.le_self_pow (by decide) _
  have hs : K^60 * #L < q^2 := by
    refine few_resonances hQ (hh.trans h60) (ht.trans h60)
      (fun p hp ↦ hg p (hT (mem_filter.mp hp).1)) hf ?_ hl ?_
    · intro p hp i
      refine ((mem_filter.mp hp).2 i).trans ?_
      apply mul_le_mul_of_nonneg_right _ (amb_nonneg _ _)
      exact_mod_cast Nat.pow_le_pow_right (show 0 < K by omega) (by decide : 10 ≤ 60)
    · rwa [← pow_mul]
  have hL : (K:ℝ)^2 * ∑ p ∈ L, five (obsWeight Q f) p ≤ (q:ℝ)^2 := by
    calc
      _ ≤ (K:ℝ)^2 * ∑ _ ∈ L, (1:ℝ) := mul_le_mul_of_nonneg_left
        (sum_le_sum fun p _ ↦ weight_le_one hf p) (by positivity)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast (Nat.mul_le_mul_right (#L) (Nat.pow_le_pow_right (show 0 < K by omega)
          (by decide : 2 ≤ 60))).trans hs.le
  have hA : (K:ℝ)^2 * ∑ p ∈ A, five (obsWeight Q f) p ≤ 5 * (q:ℝ)^2 := by
    have hc : (K:ℝ)^10 * ∑ p ∈ A, five (obsWeight Q f) p ≤ 5 * ((K:ℝ)^3 * (q:ℝ)^2) := by
      apply sum_five_small (fun _ _ ↦ amb_nonneg _ _)
        (mass_bound hQ (fun p hp ↦ hg p (hT (mem_filter.mp hp).1)) hh ht hf)
      intro p hp
      have hn : ¬ Resonant Q f (K^10) p := (mem_filter.mp hp).2
      unfold Resonant at hn
      obtain ⟨i,hi⟩ := not_forall.mp hn
      push_cast at hi
      exact ⟨i,(lt_of_not_ge hi).le⟩
    apply le_of_mul_le_mul_left _ (show 0 < (K:ℝ)^3 by positivity)
    calc
      _ = (K:ℝ)^5 * ∑ p ∈ A, five (obsWeight Q f) p := by ring
      _ ≤ (K:ℝ)^10 * ∑ p ∈ A, five (obsWeight Q f) p :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk' (by decide : 5 ≤ 10))
          (sum_nonneg fun _ _ ↦ weight_pos _ _ _)
      _ ≤ _ := hc.trans_eq (by ring)
  rw [← sum_filter_add_sum_filter_not T (Resonant Q f (K^10)), mul_add]
  exact (add_le_add hL hA).trans_eq (by ring)

end TruthMines.Results.SevenQuadratics
