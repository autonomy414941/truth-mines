module

public import TruthMines.Results.AgreementExtraction.Capacity
public import TruthMines.Results.AgreementExtraction.Half

/-!
# A guaranteed obstruction for every smaller agreement level
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AgreementExtraction

open scoped Classical
open Finset Function

variable {P V I : Type} {f : Table P V} {k : ℕ}

private theorem descend [Fintype I] (hf : DLSA f k) {i j : I} (ne : i ≠ j)
    (v : P ↪ V) (d : ℕ) {h : History P V} {s : Finset P}
    (room : k < (answers f h).card + d + Fintype.card I)
    (size : Fintype.card I * 2 ^ d ≤ s.card)
    (solo : ∀ p ∈ s, f h (p,v p) = v p)
    (fresh : ∀ p ∈ s, v p ∉ answers f h) :
    ∃ t : Test P V I, t.init.length ≤ h.length + d ∧ Blocked f t := by
  induction d generalizing h s with
  | zero =>
    simp only [pow_zero,Nat.mul_one] at size
    obtain ⟨t,e,b⟩ := blocked_of_capacity hf room size solo fresh
    exact ⟨t, by rw [e,Nat.add_zero], b⟩
  | succ d ih =>
    let R := fun x y : P => x = y ∨ f ((x,v x) :: h) (y,v y) = v y
    by_cases oriented : ∀ x ∈ s, ∀ y ∈ s, R x y ∨ R y x
    · have hp : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
      have hh : 2 * (Fintype.card I * 2 ^ d) ≤ s.card := by
        rwa [pow_succ,← Nat.mul_assoc,Nat.mul_comm _ 2] at size
      obtain ⟨x,hx,t,le,nx,ht,adj⟩ := half R oriented
        (Nat.mul_pos hp (Nat.pow_pos (by decide))) hh
      suffices ∃ t : Test P V I, t.init.length ≤ ((x,v x) :: h).length + d ∧ Blocked f t by
        obtain ⟨u,hl,b⟩ := this
        exact ⟨u,by rw [List.length_cons] at hl; omega,b⟩
      refine ih (h := (x,v x) :: h) ?_ ht ?_ ?_
      · rw [answers,solo _ hx,card_insert_of_notMem (fresh _ hx)]
        omega
      · intro y hy
        exact (adj y hy).resolve_left (fun e => nx (e ▸ hy))
      · intro y hy
        rw [answers,solo _ hx]
        exact fun e => (mem_insert.mp e).elim
          (fun eq => nx (v.injective eq ▸ hy)) (fresh y (le hy))
    · push Not at oriented
      obtain ⟨x,hx,y,hy,hn,hm⟩ := oriented
      obtain ⟨t,e,b⟩ := pair_test (f := f) (h := h) (x := (x,v x)) (y := (y,v y))
        (fun e => hn (.inl e))
        (fun e => hn (.inr (e.trans (solo _ hy))))
        (fun e => hm (.inr (e.trans (solo _ hx)))) ne
      exact ⟨t,by rw [e]; omega,b⟩

/-- Among at most j+1 calls on one initialized instance, some response
must differ from its solo response, in every order of those calls. -/
theorem extract [Fintype P] (hf : DLSA f k) (v : P ↪ V)
    {j : ℕ} (hj : 0 < j) (lt : j < k)
    (hn : (j + 1) * 2 ^ (k - j) ≤ Fintype.card P) :
    ∃ t : Test P V (Fin (j+1)), t.init.length ≤ k-j ∧ Blocked f t := by
  let a : Fin (j+1) := ⟨0,by omega⟩
  let b : Fin (j+1) := ⟨1,by omega⟩
  simpa only [List.length_nil,Nat.zero_add] using descend hf (show a ≠ b from fun e => Nat.zero_ne_one (congrArg Fin.val e))
    v (k-j) (h := []) (s := univ)
    (by rw [Fintype.card_fin]; omega)
    (by rw [card_univ,Fintype.card_fin]; exact hn)
    (fun p _ => hf.first (p,v p)) (by simp [answers])

end TruthMines.Results.AgreementExtraction
