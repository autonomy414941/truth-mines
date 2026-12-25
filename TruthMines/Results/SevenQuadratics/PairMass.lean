module

public import TruthMines.Results.SevenQuadratics.Concentration

/-!
# Four factors suffice at the critical exponent

The fifth factor gives a saving unless all five ambiguity functions are
large. The four-factor argument also applies to binned frequencies.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

section

variable {α : Type} {s : Finset α} {G : I → α → ℝ} {M : ℝ}

def five (G : I → α → ℝ) (x : α) : ℝ := ∏ i, G i x

def four (G : I → α → ℝ) (i : I) (x : α) : ℝ := ∏ j ∈ univ.erase i, G j x

lemma five_split (G : I → α → ℝ) (x : α) (i : I) :
    five G x = G i x * four G i x :=
  (mul_prod_erase _ _ (mem_univ i)).symm

lemma four_split (G : I → α → ℝ) (x : α) (i : I) :
    four G i x = G (i+1) x * G (i+2) x * (G (i+3) x * G (i+4) x) := by
  have he : univ.erase i = {i+1,i+2,i+3,i+4} := by revert i; decide
  have h1 : i+1 ∉ ({i+2,i+3,i+4} : Finset I) := by revert i; decide
  have h2 : i+2 ∉ ({i+3,i+4} : Finset I) := by revert i; decide
  have h3 : i+3 ∉ ({i+4} : Finset I) := by revert i; decide
  rw [four,he,prod_insert h1,prod_insert h2,prod_insert h3,prod_singleton,mul_assoc]

lemma five_nonneg (hg : ∀ i x, 0 ≤ G i x) (x) : 0 ≤ five G x :=
  prod_nonneg fun i _ ↦ hg i x

lemma four_nonneg (hg : ∀ i x, 0 ≤ G i x) (i x) : 0 ≤ four G i x :=
  prod_nonneg fun j _ ↦ hg j x

lemma sum_four (hp : ∀ i j, i ≠ j → ∑ x ∈ s, (G i x * G j x)^2 ≤ M)
    (i : I) : ∑ x ∈ s, four G i x ≤ M := by
  have h1 := hp (i+1) (i+2) (by revert i; decide)
  have h2 := hp (i+3) (i+4) (by clear h1; revert i; decide)
  have h0 := (sum_nonneg fun _ _ ↦ sq_nonneg _).trans h1
  simp_rw [four_split]
  have hb := sum_mul_sq_le_sq_mul_sq s (fun x ↦ G (i+1) x * G (i+2) x)
    (fun x ↦ G (i+3) x * G (i+4) x)
  have hh := hb.trans (mul_le_mul h1 h2 (sum_nonneg fun _ _ ↦ sq_nonneg _) h0)
  rw [← sq] at hh
  exact le_of_sq_le_sq hh h0

lemma sum_five (hg : ∀ i x, 0 ≤ G i x) (hu : ∀ i x, G i x ≤ 1)
    (hp : ∀ i j, i ≠ j → ∑ x ∈ s, (G i x * G j x)^2 ≤ M) :
    ∑ x ∈ s, five G x ≤ M := by
  refine le_trans ?_ (sum_four hp 0)
  refine sum_le_sum fun x _ ↦ ?_
  rw [five_split G x 0]
  exact mul_le_of_le_one_left (four_nonneg hg _ _) (hu _ _)

lemma sum_five_small (hg : ∀ i x, 0 ≤ G i x)
    (hp : ∀ i j, i ≠ j → ∑ x ∈ s, (G i x * G j x)^2 ≤ M)
    (B : ℝ) (hs : ∀ x ∈ s, ∃ i, B * G i x ≤ 1) :
    B * ∑ x ∈ s, five G x ≤ 5 * M := by
  calc
    _ ≤ ∑ x ∈ s, ∑ i, four G i x := by
      rw [mul_sum]
      apply sum_le_sum
      intro x hx
      obtain ⟨i,hi⟩ := hs x hx
      rw [five_split G x i, ← mul_assoc]
      exact (mul_le_of_le_one_left (four_nonneg hg i x) hi).trans
        (single_le_sum (f := fun j ↦ four G j x) (fun j _ ↦ four_nonneg hg j x) (mem_univ i))
    _ ≤ ∑ _i : I, M := by rw [sum_comm]; exact sum_le_sum fun i _ ↦ sum_four hp i
    _ = _ := by simp [I]

end

variable {q K : ℕ} [NeZero q] {Q : Form} {E : Finset (Param (ZMod q))}

lemma pivot_total (hQ : Q.Generic) {i j : I} (hij : i ≠ j) (q : ℕ) [NeZero q] :
    ∑ z : Plane (ZMod q), (Q.height : ℝ) * cost (Q.pivot i j z.1 z.2) ≤
      (Q.height : ℝ)^2 * #q.divisors * (q:ℝ)^2 := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _u : ZMod q, (Q.height : ℝ) * (Q.height * (q * #q.divisors)) := by
      refine sum_le_sum fun u _ ↦ ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast sum_pivot hQ hij u) (by positivity)
    _ = _ := by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]; ring

def obsWeight (Q : Form) (f : I → ZMod q → ℂ) (i : I) (p : Param (ZMod q)) : ℝ :=
  amb (f i) (Q.obs i p)

lemma pair_mass (hQ : Q.Generic) (hg : ∀ p ∈ E, Q.good p) {f : I → ZMod q → ℂ}
    (hf : ∀ i x, ‖f i x‖ ≤ 1) {i j : I} (hij : i ≠ j) :
    ∑ p ∈ E, (obsWeight Q f i p * obsWeight Q f j p)^2 ≤
      (Q.height:ℝ)^2 * #q.divisors * (q:ℝ)^2 := by
  refine le_trans ?_ (pivot_total hQ hij q)
  apply sum_count_all (s := E) (fun p ↦ (p.2 i, p.2 j))
  intro z T ht he
  let c := (Q.height:ℝ) * cost (Q.pivot i j z.1 z.2)
  let a (v : ZMod q) := amb (f i) (z.1,v)^2
  let b (w : ZMod q) := amb (f j) (z.2,w)^2
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    _ ≤ ∑ y : Plane (ZMod q), c * (a y.1 * b y.2) := by
      apply sum_count_all (s := T) (fun p ↦ ((Q.obs i p).2,(Q.obs j p).2))
      intro y U hu hu'
      have hi (p) (hp : p ∈ U) : Q.obs i p = (z.1,y.1) :=
        by
          have e := congrArg Prod.fst (he p (hu hp))
          have e' := congrArg Prod.fst (hu' p hp)
          exact Prod.ext e e'
      have hj (p) (hp : p ∈ U) : Q.obs j p = (z.2,y.2) :=
        by
          have e := congrArg Prod.snd (he p (hu hp))
          have e' := congrArg Prod.snd (hu' p hp)
          exact Prod.ext e e'
      have hU : (#U:ℝ) ≤ c := by
        unfold c
        exact_mod_cast pair_fiber hQ hij (fun p hp ↦ hg p (ht (hu hp))) _ _ hi hj
      calc
        _ = ∑ _ ∈ U, a y.1 * b y.2 := by
          apply sum_congr rfl
          intro p hp
          rw [obsWeight,obsWeight,hi p hp,hj p hp,mul_pow]
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hU (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = c * ((∑ v, a v) * ∑ w, b w) := by
      rw [← mul_sum,Fintype.sum_prod_type,sum_mul]
      simp_rw [mul_sum]
    _ ≤ c := mul_le_of_le_one_right hc <|
      (mul_le_of_le_one_left (sum_nonneg fun _ _ ↦ sq_nonneg _) (amb_sq (hf i) z.1)).trans
        (amb_sq (hf j) z.2)

lemma mass_bound (hQ : Q.Generic) (hg : ∀ p ∈ E, Q.good p)
    (hh : Q.height ≤ K) (ht : #q.divisors ≤ K) {f : I → ZMod q → ℂ}
    (hf : ∀ i x, ‖f i x‖ ≤ 1) (i j : I) (hij : i ≠ j) :
    ∑ p ∈ E, (obsWeight Q f i p * obsWeight Q f j p)^2 ≤
      (K:ℝ)^3 * (q:ℝ)^2 := by
  refine (pair_mass hQ hg hf hij).trans ?_
  rw [pow_succ (K:ℝ) 2]
  gcongr

end TruthMines.Results.SevenQuadratics
