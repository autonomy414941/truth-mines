module

public import TruthMines.Results.SquarefulTriples.SievedEstimate

/-!
# Counting predicates on the positive integers
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

variable {P Q : ℕ → Prop} {p d n : ℕ} {t : ℝ}

def dilate (m : ℕ) (P : ℕ → Prop) (n : ℕ) := ∃ k, n = m*k ∧ P k

def omitPrime (p d n : ℕ) := multiple d n ∧ ¬ p ∣ n

lemma total_congr (t : ℝ) (h : ∀ n, P n ↔ Q n) : total P t = total Q t := by
  rw [funext fun n => propext (h n)]

lemma total_dilate (P : ℕ → Prop) (hp : 0 < p) (t : ℝ) :
    total (dilate p P) t = total P (t/p) := by
  unfold total
  symm
  congr 1
  refine card_bij (fun k _ => p*k) ?_ ?_ ?_
  · intro k hk
    obtain ⟨⟨hx,hu⟩,hf⟩ := mem_pop.mp hk
    rw [le_div_iff₀ (by positivity),mul_comm] at hu
    exact mem_pop.mpr ⟨⟨Nat.mul_pos hp hx,by rwa [Nat.cast_mul]⟩,k,rfl,hf⟩
  · intro a _ b _ he
    exact Nat.eq_of_mul_eq_mul_left hp he
  · intro n hn
    obtain ⟨⟨hx,hu⟩,k,rfl,hf⟩ := mem_pop.mp hn
    refine ⟨k,mem_pop.mpr ⟨⟨Nat.pos_of_mul_pos_left hx,?_⟩,hf⟩,rfl⟩
    rwa [le_div_iff₀ (by positivity),mul_comm,← Nat.cast_mul]

lemma total_union (t : ℝ) (h : ∀ n, P n → ¬ Q n) :
    total (fun n => P n ∨ Q n) t = total P t + total Q t := by
  have he : pop (fun n => P n ∨ Q n) t = pop P t ∪ pop Q t := by
    ext x; simp only [mem_union,mem_pop]; tauto
  have hd : Disjoint (pop P t) (pop Q t) := by
    rw [disjoint_left]
    intro n ha hb
    exact h n (mem_pop.mp ha).2 (mem_pop.mp hb).2
  rw [total,he,card_union_of_disjoint hd,Nat.cast_add]
  rfl

lemma omit_split (hc : p.Coprime d) (t : ℝ) :
    total (multiple d) t = total (multiple (p*d)) t + total (omitPrime p d) t := by
  rw [← total_union]
  · apply total_congr
    intro n
    unfold omitPrime multiple
    have he : p*d ∣ n ↔ p ∣ n ∧ d ∣ n := ⟨fun h => ⟨(dvd_mul_right _ _).trans h,
      (dvd_mul_left _ _).trans h⟩,fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    rw [he]
    tauto
  · rintro n ⟨h,_⟩ ⟨_,hn⟩
    exact hn ((dvd_mul_right _ _).trans h)

end SquarefulTriples.Hyperbola
