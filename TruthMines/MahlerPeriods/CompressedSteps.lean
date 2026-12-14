module

public import TruthMines.MahlerPeriods.ShortTransitions
public import TruthMines.MahlerPeriods.ForcedPaths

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

variable {b n m K : ℕ} {x : ℝ}

theorem digit_bounds (hb : 1 < b) (x : ℝ) (i : ℕ) :
    0 ≤ digit b x i ∧ digit b x i < (b : ℤ) := by
  simpa only [digit, pow_one] using code_bounds hb x 1 i

def digitFin (hb : 1 < b) (x : ℝ) (i : ℕ) : Fin b :=
  ⟨(digit b x i).toNat, by have := digit_bounds hb x i; omega⟩

theorem digitFin_eq (hb : 1 < b) (x : ℝ) (i : ℕ) :
    ((digitFin hb x i).val : ℤ) = digit b x i := Int.toNat_of_nonneg (digit_bounds hb x i).1

abbrev Tag (K : ℕ) := Fin (K + 2)

abbrev Channels (b K : ℕ) :=
  (Tag K × Tag K) ⊕ ((Tag K × Tag K) ⊕ (Tag K × Fin b))

private theorem forced_coeff (hb : 1 < b) (hn : 0 < n) (hm : 2 * n ≤ m)
    (hw : complexity b x m ≤ K * n) (M : Marking (digit b x) m K) (e : Tag K × Fin b) :
    ∃ D : ℚ, Sized b ((K + 1) * n) D ∧ ∀ u v, M.Gap u v → M.tag u = e.1 →
      digitFin hb x (u + m) = e.2 → (code b x (v - u) u : ℚ) = D := by
  by_cases he : ∃ u v, M.Gap u v ∧ M.tag u = e.1 ∧ digitFin hb x (u + m) = e.2
  · obtain ⟨p, q, h, ht, hd⟩ := he
    have hl := M.gap_bound (finite_digits hb x) h
    change q - p ≤ complexity b x m + 1 at hl
    refine ⟨_, Sized.code hb x p (show q - p ≤ (K + 1) * n by rw [add_mul]; omega),
      fun u v h' ht' hd' => ?_⟩
    have hdig : digit b x (u + m) = digit b x (p + m) := by
      rw [← digitFin_eq hb, ← digitFin_eq hb x (p + m), hd', hd]
    obtain ⟨hle, hbl⟩ := Marking.gap_word (by omega) h' h (ht'.trans ht.symm) hdig
    rw [code_of_block hbl, hle]
  · exact ⟨0, Sized.zero hb _, fun u v h ht hd => (he ⟨u, v, h, ht, hd⟩).elim⟩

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
  let R (e : Tag K × Tag K) (i s : ℕ) :=
    s < n ∧ M.mark i ∧ M.tag i = e.1 ∧ M.mark (i + s) ∧ M.tag (i + s) = e.2
  have hl (e) : Links (digit b x) m n (R e) := by
    refine ⟨hm, fun h => h.1, ?_, ?_⟩
    · exact fun h k => M.read h.2.1 k.2.1 (h.2.2.1.trans k.2.2.1.symm)
    · exact fun h k => M.read h.2.2.2.1 k.2.2.2.1 (h.2.2.2.2.trans k.2.2.2.2.symm)
  choose r A B hA hB hs using fun e => short_transitions hb (hl e)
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
  have hr : R e i (u - i) := by
    unfold R
    rw [Nat.add_sub_of_le hu]
    exact ⟨by omega, hmi, rfl, hg.2.1, rfl⟩
  have h₁ := hs e i (u - i) hr
  rw [Nat.add_sub_of_le hu] at h₁
  have h₂ := rest_split hb x u (v - u)
  rw [Nat.add_sub_of_le hg.1.le] at h₂
  refine ⟨.inl e, .inr (.inl e), .inr (.inr f), v, i + r e, u, hv, hg.2.2.1, ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, ← hd f u v hg rfl rfl, Rat.cast_intCast,
    h₁, h₂, add_assoc]

end TruthMines.MahlerPeriods.Digits
