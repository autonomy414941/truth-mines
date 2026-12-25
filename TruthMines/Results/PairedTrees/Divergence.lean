module

public import TruthMines.Results.PairedTrees.Span

/-! Characteristic-zero obstruction for arbitrary paired matrix weights.

Compare Mghirbi and Douglas, arXiv:2611.04599, Corollary 8.2.
Each scalar letter weight here becomes a possibly singular matrix,
with rows and columns recording the two matching states. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.Results.PairedTrees

open scoped ComplexOrder

variable {T A : Type} {P : T → Type} [Fintype T] [Fintype A] [∀ t, Fintype (P t)]

variable {B : Type} {S : T → Type} [Fintype B] [∀ t, Fintype (S t)]
    {U : (s : Letter T) → Matrix A (P s.2) ℂ}
    {V : (s : Letter T) → Matrix B (S s.2) ℂ}

/-- For each letter pair, a completely unrestricted block of complex
flow values, with the opposite values used for the reverse edges. -/
theorem rank_divergence (a : Energy U) (b : Energy V)
    (D : (s : Letter T) → Matrix (P s.2) (S s.2) ℂ)
    (hd : ∀ t, D (true, t) = -D (false, t)) (hn : ∃ t, D (false, t) ≠ 0) :
    2 ≤ (∑ s, U s * D s * (V s)ᴴ).rank := by
  let K := fun t => Fin (D (false, t)).rank
  have hk : 0 < ∑ t, Fintype.card (K t) := by
    obtain ⟨t, ht⟩ := hn
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨t, mem_univ t, ?_⟩
    simp only [K, Fintype.card_fin]
    apply Nat.pos_of_ne_zero
    intro h
    obtain ⟨L, R, _, _, he⟩ := rank_factors (D (false, t))
    have : IsEmpty (Fin (D (false, t)).rank) := ⟨fun i => Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt) h⟩
    apply ht
    rw [← he]
    ext
    simp [Matrix.mul_apply]
  choose L R hl hr he using fun t => rank_factors (D (false, t))
  let X : (s : Letter T) → Matrix A (K s.2) ℂ := fun s => U s * L s.2
  let Y : (s : Letter T) → Matrix B (K s.2) ℂ :=
    fun s => if s.1 then -(V s * R s.2) else V s * R s.2
  have hx := a.expansion L hl X (fun _ => Or.inl rfl) hk
  have hy := b.expansion R hr Y (fun s => by unfold Y; split <;> simp) hk
  have hxy : pack X * (pack Y)ᴴ = ∑ s, U s * D s * (V s)ᴴ := by
    rw [pack_mul (K := K) X Y]
    refine Finset.sum_congr rfl ?_
    rintro ⟨(_ | _), t⟩ _
    · change U (false, t) * L t * (V (false, t) * R t)ᴴ = _
      rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (L t), he]
    · change U (true, t) * L t * (-(V (true, t) * R t))ᴴ = _
      rw [hd, conjTranspose_neg, conjTranspose_mul, Matrix.mul_neg, Matrix.mul_neg,
        Matrix.neg_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (L t), he]
  have h := rank_mul_ge (pack X) (pack Y)ᴴ
  rw [hxy, rank_conjTranspose, card_ports (K := K)] at h
  change (∑ t, Fintype.card (K t)) < (pack X).rank at hx
  change (∑ t, Fintype.card (K t)) < (pack Y).rank at hy
  omega

end TruthMines.Results.PairedTrees
