module

public import TruthMines.Results.AffineTriples.Extremal

/-! # Moving the last point of an interval at multiples of three -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

/-- Replace n−1 in the interval [0,n) by n. -/
def moved (n : ℕ) := (Icc (0:ℤ) n).erase ((n:ℤ)-1)

@[simp] theorem mem_moved {x : ℤ} {n : ℕ} :
    x ∈ moved n ↔ x ≠ (n:ℤ)-1 ∧ 0 ≤ x ∧ x ≤ n := by simp [moved]

theorem card_moved {n : ℕ} (h : 0 < n) : (moved n).card = n := by
  have hn : (n:ℤ)-1 ∈ Icc (0:ℤ) n := by rw [mem_Icc]; omega
  rw [moved,card_erase_of_mem hn,Int.card_Icc]
  omega

private theorem moved_heavy (m : ℕ) :
    (m:ℝ)+1 ≤ wt (slice (moved (3*m)) 3 0) := by
  have h : (range (m+1)).card ≤ (slice (moved (3*m)) 3 0).card := by
    apply card_le_card_of_injOn (fun i : ℕ => (3:ℤ)*i)
    · intro i hi
      have hh := mem_range.mp hi
      simp only [mem_coe,mem_slice,mem_moved,Nat.cast_mul,Nat.cast_ofNat]
      omega
    · intro i _ j _ e
      change (3:ℤ)*i = 3*j at e
      omega
  rw [card_range] at h
  unfold wt
  exact_mod_cast h

private theorem moved_block (n : ℕ) (r : ℤ) :
    let A := slice (moved n) 3 r
    wt A * wt A ≤ hits A (moved n) A 0 + (if (n:ℤ)%3 = r then 1 else 0) := by
  let A := slice (moved n) 3 r
  let F : ℤ × ℤ := (n,(n:ℤ)-3)
  have hc : ((A ×ˢ A).erase F).card ≤ (triples A (moved n) A 0).card := by
    apply card_le_card_of_injOn (fun (x,z) => (x,(2*x+z)/3,z))
    · rintro ⟨x,z⟩ h
      obtain ⟨hf,h⟩ := mem_erase.mp h
      obtain ⟨a,b⟩ := mem_product.mp h
      have hf' : ¬(x = (n:ℤ) ∧ z = (n:ℤ) - 3) := fun e => hf (Prod.ext e.1 e.2)
      refine mem_triples.mpr ⟨a,?_,b,?_⟩
      all_goals
        simp only [A,mem_slice,mem_moved] at a b ⊢
        omega
    · rintro ⟨x,z⟩ _ ⟨s,t⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1,h.2.2⟩
  have h : A.card*A.card ≤ (triples A (moved n) A 0).card + (if (n:ℤ)%3 = r then 1 else 0) := by
    by_cases h : F ∈ A ×ˢ A
    · have he := (mem_slice.mp (mem_product.mp h).1).2
      change (n:ℤ)%3 = r at he
      rw [ite_eq_left he, ← card_product,← card_erase_add_one h]
      omega
    · rw [erase_eq_of_notMem h,card_product] at hc
      omega
  dsimp only [wt,hits]
  exact_mod_cast h

private theorem moved_surplus (m : ℕ) (hm : 0 < m) :
    (3*m)^2 < 3*(copies (moved (3*m)) + 3*m) := by
  let X := moved (3*m)
  have hn : wt X = 3*(m:ℝ) := by
    rw [wt,card_moved (by omega : 0 < 3*m)]
    push_cast
    rfl
  have ha := moved_block (3*m) 0
  have hb := moved_block (3*m) 1
  have hc := moved_block (3*m) 2
  have e : ((↑(3*m:ℕ)):ℤ)%3 = 0 := by omega
  rw [ite_eq_left e] at ha
  rw [ite_eq_right (by omega : ((↑(3*m:ℕ)):ℤ)%3 ≠ 1)] at hb
  rw [ite_eq_right (by omega : ((↑(3*m:ℕ)):ℤ)%3 ≠ 2)] at hc
  have hp : pair (bins X 1) (bins X 1) ≤ hits X X X 0 + 1 := by
    rw [equal_thirds X X X (s := 1) (Or.inl rfl)]
    simp only [pair,bins0,bins1,bins2,show (3:ℤ)-1 = 2 by decide,X]
    linarith only [ha,hb,hc]
  have hdev (u : Tri) : (3*u 0 - tot u)^2 ≤ 2*(3*pair u u - tot u ^ 2) := by
    unfold pair tot
    linarith only [sq_nonneg (u 1-u 2)]
  have hh := hdev (bins X 1)
  rw [bins_tot X (Or.inl rfl),hn] at hh
  have hlu : (3:ℝ) ≤ 3*bins X 1 0 - 3*m := by
    rw [bins0]
    unfold X
    linarith only [moved_heavy m]
  rw [hits_copies,hn] at hp
  have hlt : (3*(m:ℝ))^2 < 3*((copies X:ℝ) + 3*m) := by
    linarith only [hh,hp,pow_le_pow_left₀ (by norm_num) hlu 2]
  exact_mod_cast hlt

theorem exact_lower (n : ℕ) (hn : 0 < n) : n^2/3 + 1 ≤ extremal n+n := by
  by_cases h : 3 ∣ n
  · obtain ⟨m,rfl⟩ := h
    have hg : copies (moved (3*m)) ≤ extremal (3*m) :=
      le_csSup (copies_bounded _) ⟨_,card_moved hn,rfl⟩
    have hh := moved_surplus m (by omega)
    omega
  · have hs : n^2%3 ≠ 0 := by
      rw [sq,Nat.mul_mod]
      rcases (show n%3 = 1 ∨ n%3 = 2 by omega) with e | e <;> rw [e] <;> decide
    have hl := extremal_lower n
    omega

end TruthMines.Results.AffineTriples
