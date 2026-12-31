module

public import TruthMines.Results.MahlerPeriods.ShortTransitions
public import TruthMines.Results.MahlerPeriods.ForcedPaths

/-!
# Compressing an infinite word at one scale

From a marked position, stop at the first mark at least n steps
ahead. The part up to the preceding mark is short and uses the two
coefficients of the ordered pair of endpoints. The final gap is
forced by its initial mark and one further digit. The list of
coefficients is independent of how far along the word we go.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits
open TruthMines.Core.Combinatorics.Words (along)

export TruthMines.Core.Combinatorics.Words (digit_bounds digitFin digitFin_eq)

variable {b n m K : ℕ} {x : ℝ}

abbrev Tag (K : ℕ) := Fin (K + 2)

abbrev Channels (b K : ℕ) :=
  (Tag K × Tag K) ⊕ ((Tag K × Tag K) ⊕ (Tag K × Fin b))

private theorem forced_coeff (hb : 1 < b) (hn : 0 < n) (hm : 2 * n ≤ m)
    (hw : complexity b x m ≤ K * n) (M : Marking (digit b x) m K) (e : Tag K × Fin b) :
    ∃ D : ℚ, Sized b ((K + 1) * n) D ∧ ∀ u v, M.Gap u v → M.tag u = e.1 →
      digitFin hb x (u + m) = e.2 → (code b x (v - u) u : ℚ) = D := by
  obtain ⟨D, hD, hd⟩ := M.forced_table (finite_digits hb x) hn hm hw
    (fun u t => (code b x t u : ℚ)) (fun h => congrArg Int.cast (code_of_block h))
    (Sized.zero hb _) (fun p t ht => Sized.code hb x p ht) e.1 (e.2.val : ℤ)
  refine ⟨D, hD, fun u v h ht hf => hd u v h ht ?_⟩
  rw [← digitFin_eq hb, hf]

/-- Each step consumes at least n digits. Only the shifts and the
selection from the same three tables can depend on the position. -/
def Steps (b n K : ℕ) (x : ℝ) (z : Channels b K → ℚ) (P : ℕ → Prop) : Prop :=
  ∀ i, P i → ∃ (c e g : Channels b K) (v a u : ℕ), i + n ≤ v ∧ P v ∧
    rest b x i = (b : ℝ)⁻¹ ^ a * ((z c : ℝ) + z e) -
      (b : ℝ)⁻¹ ^ u * z e + (b : ℝ)⁻¹ ^ v * z g + rest b x v

theorem compress (hb : 1 < b) (hn : 0 < n) (hx : complexity b x (4 * n) ≤ K * n)
    (start : ℕ) :
    ∃ (z : Channels b K → ℚ) (P : ℕ → Prop),
      (∀ c, Sized b ((K + 1) * n) (z c)) ∧ P start ∧ Steps b n K x z P := by
  obtain ⟨m, hm, -, hw, hbr⟩ := few_branches (finite_digits hb x) hn hx
  obtain ⟨M, hi⟩ := marking (finite_digits hb x) hbr start
  choose r A B hA hB hs using fun e => short_transitions hb (M.tagLinks hm e)
  choose D hD hd using forced_coeff hb hn hm hw M
  refine ⟨Sum.elim A (Sum.elim B D), M.mark, ?_, hi, ?_⟩
  · rintro (e | (e | e))
    · exact Sized.mono hb (hA e) (by rw [add_mul]; omega)
    · exact Sized.mono hb (hB e) (by rw [add_mul]; omega)
    · exact hD e
  intro i hmi
  obtain ⟨u, v, hu, hu', hv, hg⟩ := M.split hmi hn
  let e := (M.tag i, M.tag u)
  let f := (M.tag u, digitFin hb x (u + m))
  have h₁ := hs e i (u - i) (M.tagRel_sub hmi hg.2.1 hu hu')
  rw [Nat.add_sub_of_le hu] at h₁
  have h₂ := rest_split hb x u (v - u)
  rw [Nat.add_sub_of_le hg.1.le] at h₂
  refine ⟨.inl e, .inr (.inl e), .inr (.inr f), v, i + r e, u, hv, hg.2.2.1, ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, ← hd f u v hg rfl rfl, Rat.cast_intCast,
    h₁, h₂, add_assoc]

end TruthMines.MahlerPeriods.Digits
