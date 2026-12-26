module

public import TruthMines.Results.FixedOrderBases.Parts

/-! # Counting the sums decoded in the nonlinear block -/

@[expose] public section

open Finset TruthMines.Results.CyclicTripleBasis

namespace TruthMines.Results.FixedOrderBases.Codec

variable {T J : Type} [Fintype J] [DecidableEq J] {L K C R : ℕ} {w : J ↪ T}
    (E : Codec w L K C R)

abbrev length (L K : ℕ) := (L + 1) + (K + 1)
abbrev dim (J : Type) [Fintype J] := Fintype.card J + 2

lemma card_U : Fintype.card E.U = E.s.N ^ length L K := by
  simp [U, Fintype.card_sum, Stage, length]

lemma Q_bounds : E.s.N ^ (length L K * dim J) ≤ E.Q ∧ E.Q ≤ E.s.top ^ (length L K * dim J) := by
  have ha : Fintype.card (Fin (L + 1)) + Fintype.card (PrimeIndex J L K) = length L K * dim J := by
    simp [PrimeIndex, Stage, length, dim, Fintype.card_sum]
    ring
  have hl (l : Fin (L + 1)) : E.s.N ≤ E.radix l := by
    have := (E.prime (.inl (.inl l))).above
    unfold radix high
    omega
  have hu (l : Fin (L + 1)) : E.radix l ≤ E.s.top :=
    (Nat.sub_le _ _).trans (E.prime (.inl (.inl l))).below.le
  rw [← ha, pow_add, pow_add]
  constructor
  · apply Nat.mul_le_mul
    · simpa [M] using prod_le_prod (s := univ) (f := fun _ => E.s.N) (g := E.radix)
        (fun l _ => hl l)
    · simpa using prod_le_prod (s := univ) (f := fun _ => E.s.N) (g := E.p)
        (fun i _ => (E.prime i).above.le)
  · apply Nat.mul_le_mul
    · simpa [M] using prod_le_prod (s := univ) (f := E.radix) (g := fun _ => E.s.top)
        (fun l _ => hu l)
    · simpa using prod_le_prod (s := univ) (f := E.p) (g := fun _ => E.s.top)
        (fun i _ => (E.prime i).below.le)

private lemma omit_one {n : ℕ} (x : Fin n) : ∃ f : Fin (n - 1) ↪ Fin n, ∀ i, x ≠ f i := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ k => exact ⟨x.succAboveEmb, x.ne_succAbove⟩

theorem double_count (f : J ↪ T) :
    (E.s.N - 1) ^ (length L K * dim J) ≤ (outputs (E.double f)).card := by
  choose p hp using fun x : Fin E.s.N => omit_one x
  let V := Stage L K → Fin (E.s.N - 1)
  let g (x : E.U × V × (J → E.U)) : E.U × E.U × (J → E.U) :=
    (x.1, fun t => p (x.1 t) (x.2.1 t), x.2.2)
  have hg : Function.Injective (E.double f ∘ g) := by
    rintro ⟨u, v, z⟩ ⟨x, y, a⟩ he
    obtain ⟨rfl, h, rfl⟩ := E.double_inj f
      (u := u) (v := fun t => p (u t) (v t)) (u' := x) (v' := fun t => p (x t) (y t))
      (x := z) (y := a) (fun t => hp _ _) he
    rw [show v = y from funext fun t => (p _).injective (congrFun h t)]
  apply le_trans _ (outputs_lower g hg)
  have hv : Fintype.card V = (E.s.N - 1) ^ length L K := by
    simp [V, Fintype.card_sum, Stage, length]
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun (α := J), hv, E.card_U,
    pow_mul, dim, pow_add, pow_two]
  calc
    _ = (E.s.N - 1) ^ length L K * ((E.s.N - 1) ^ length L K *
        ((E.s.N - 1) ^ length L K) ^ Fintype.card J) := by ring
    _ ≤ _ := by gcongr <;> omega

theorem total_count (g : Fin (dim J) ↪ Bool ⊕ T) :
    (E.s.N - 1) ^ (length L K * dim J) ≤ (outputs (total E.points g)).card := by
  let e : AllRows J ≃ Fin (dim J) := Fintype.equivFinOfCardEq (by simp [AllRows, dim])
  apply le_trans _ (card_le_card (parts_reindex E.points g e))
  rcases E.classify (e.toEmbedding.trans g) with ⟨f, hf⟩ | ⟨b, f, hf⟩ | ⟨f, hf⟩
  · apply le_trans _ (card_le_card hf)
    rw [card_outputs_inj (E.plain_inj f), Fintype.card_fun, E.card_U, ← pow_mul]
    simp only [AllRows, Fintype.card_option, dim]
    exact Nat.pow_le_pow_left (Nat.sub_le _ _) _
  · apply le_trans _ (card_le_card hf)
    rw [card_outputs_inj (E.single_inj b f), Fintype.card_prod, Fintype.card_fun (α := Option J),
      E.card_U, Fintype.card_option, ← pow_succ', ← pow_mul]
    exact Nat.pow_le_pow_left (Nat.sub_le _ _) _
  · exact (E.double_count f).trans (card_le_card hf)

end TruthMines.Results.FixedOrderBases.Codec
