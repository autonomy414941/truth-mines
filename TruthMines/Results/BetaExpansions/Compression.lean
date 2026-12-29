module

public import TruthMines.Results.BetaExpansions.Short

/-!
# A finite table at a low-complexity scale

A step consumes a short transition followed by a forced gap. Its
length lies between n and (B+2)n. Its value uses just three entries
in the table, multiplied by powers of the base.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BetaExpansions

open Core.NumberTheory Arith Core.Combinatorics.Words
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {α : K} {f : ℤ → K} {d : ℕ → ℤ}
  {m n B : ℕ} {C : ℝ}

abbrev Pair (B : ℕ) := Fin (B+2) × Fin (B+2)
abbrev Key (d : ℕ → ℤ) (B : ℕ) :=
  Pair B ⊕ Pair B ⊕ (Fin (B+2) × Set.range d)

/-- Prefix update from one marked position to the first mark at least n steps ahead. -/
def Updates {T : Type} (α : K) (f : ℤ → K) (d : ℕ → ℤ) (B n : ℕ) (z : T → K)
    (P : ℕ → Prop) : Prop :=
  ∀ i, P i → ∃ (c e g : T) (v u : ℕ),
    i+n ≤ v ∧ v ≤ i+(B+2)*n ∧ u ≤ v ∧ P v ∧
    chunk α f d 0 v = chunk α f d 0 i + z c * α^i - z e * α^u + z g * α^u

/-- The table indexed by the letters occurring in the word itself. -/
def Steps (α : K) (f : ℤ → K) (d : ℕ → ℤ) (B n : ℕ) (z : Key d B → K)
    (P : ℕ → Prop) : Prop :=
  Updates α f d B n z P

/-- The selected long step ends at the first eligible mark.
For shorter distances the same table can stop at any prescribed mark. -/
structure MarkedUpdates {T : Type} (α : K) (f : ℤ → K) (d : ℕ → ℤ) (B n : ℕ)
    (z : T → K) (P : ℕ → Prop) : Prop where
  same : ∀ {i j}, block d (4*n) i = block d (4*n) j → (P i ↔ P j)
  finish : ∀ i j, P i → P j → i ≤ j → j < i+n → ∃ c e : T,
    chunk α f d 0 j = chunk α f d 0 i + z c * α^i - z e * α^j
  step : ∀ i, P i → ∃ (c e g : T) (v u : ℕ),
    i+n ≤ v ∧ v ≤ i+(B+2)*n ∧ u ≤ v ∧ P v ∧ (∀ j, P j → i+n ≤ j → v ≤ j) ∧
    chunk α f d 0 v = chunk α f d 0 i + z c * α^i - z e * α^u + z g * α^u

theorem compress_marked {d₀ : ℕ → ℤ} (he : ∀ i, d i ∈ Set.range d₀)
    (hb : Budget α f d C) (ha : ∀ k : ℕ, 0 < k → α ^ k ≠ 1)
    (hd : (Set.range d).Finite) (hn : 0 < n) (hw : words d (4*n) ≤ B*n) :
    ∃ (z : Key d₀ B → K) (P : ℕ → Prop),
      (∀ a, height (z a) ≤ (6 + (B+1 : ℝ)) * C * n) ∧ P 0 ∧ MarkedUpdates α f d B n z P := by
  obtain ⟨m,hm,hm',hw,hbr⟩ := few_branches hd hn hw
  obtain ⟨M,hi⟩ := marking hd hbr 0
  choose A E hA hE hs using fun e => short hb ha (M.tagLinks hm e)
  have hz0 : height (0 : K) ≤ C * ↑((B+1)*n) := by
    rw [height_zero]; have := hb.nonneg; positivity
  choose D hD hgap using fun (e : Fin (B+2) × Set.range d₀) =>
    M.forced_table (bound := fun z => height z ≤ C * ↑((B+1)*n))
      hd hn hm hw (chunk α f d) (chunk_eq α f) hz0 (fun p t ht => hb.le p ht) e.1 e.2.val
  refine ⟨Sum.elim A (Sum.elim E D), M.mark, ?_, hi, ?_⟩
  · have hc := hb.nonneg
    have hle : 6 * C * n ≤ (6 + (B+1 : ℝ)) * C * n := by gcongr; linarith
    rintro (e | (e | e))
    · exact (hA e).trans hle
    · exact (hE e).trans hle
    · apply (hD e).trans
      push_cast
      rw [← mul_assoc, mul_comm C]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by norm_num)) hc) (Nat.cast_nonneg _)
  refine ⟨fun h => M.same (block_mono h hm'),?_,?_⟩
  · intro i j hi hj hij hj'
    let e := (M.tag i,M.tag j)
    refine ⟨.inl e, .inr (.inl e), ?_⟩
    have h₁ := chunk_add α f d 0 i (j-i)
    rw [Nat.add_sub_of_le hij,zero_add,hs _ _ _ (M.tagRel_sub hi hj hij hj')] at h₁
    have h₂ := pow_add α i (j-i)
    rw [Nat.add_sub_of_le hij] at h₂
    simp only [Sum.elim_inl,Sum.elim_inr,h₁,h₂]
    ring
  intro i hmi
  obtain ⟨u,v,hu,hu',hv,hg⟩ := M.split hmi hn
  let e := (M.tag i,M.tag u)
  let g : Fin (B+2) × Set.range d₀ := (M.tag u,⟨d (u+m),he _⟩)
  have hv' : v ≤ i+(B+2)*n := by
    have := M.gap_bound hd hg
    rw [add_mul]
    omega
  refine ⟨.inl e, .inr (.inl e), .inr (.inr g), v, u, hv, hv', hg.1.le, hg.2.2.1, ?_, ?_⟩
  · intro j hj hj'
    exact le_of_not_gt fun hjv => hg.2.2.2 j (hu'.trans_le hj') hjv hj
  have h₁ := chunk_add α f d 0 i (u-i)
  have h₂ := chunk_add α f d 0 u (v-u)
  rw [Nat.add_sub_of_le hu, zero_add, hs _ _ _ (M.tagRel_sub hmi hg.2.1 hu hu')] at h₁
  rw [Nat.add_sub_of_le hg.1.le, zero_add, hgap g u v hg rfl rfl] at h₂
  have he := pow_add α i (u-i)
  rw [Nat.add_sub_of_le hu] at he
  simp only [Sum.elim_inl, Sum.elim_inr, h₂, h₁, he]
  ring

theorem compress_over {d₀ : ℕ → ℤ} (he : ∀ i, d i ∈ Set.range d₀)
    (hb : Budget α f d C) (ha : ∀ k : ℕ, 0 < k → α ^ k ≠ 1)
    (hd : (Set.range d).Finite) (hn : 0 < n) (hw : words d (4*n) ≤ B*n) :
    ∃ (z : Key d₀ B → K) (P : ℕ → Prop),
      (∀ a, height (z a) ≤ (6 + (B+1 : ℝ)) * C * n) ∧ P 0 ∧ Updates α f d B n z P := by
  obtain ⟨z,P,hz,h₀,h⟩ := compress_marked he hb ha hd hn hw
  refine ⟨z,P,hz,h₀,fun i hi => ?_⟩
  obtain ⟨c,e,g,v,u,hv,hv',hu,hP,-,he⟩ := h.step i hi
  exact ⟨c,e,g,v,u,hv,hv',hu,hP,he⟩

theorem compress (hb : Budget α f d C) (ha : ∀ k : ℕ, 0 < k → α ^ k ≠ 1)
    (hd : (Set.range d).Finite) (hn : 0 < n) (hw : words d (4*n) ≤ B*n) :
    ∃ (z : Key d B → K) (P : ℕ → Prop),
      (∀ a, height (z a) ≤ (6 + (B+1 : ℝ)) * C * n) ∧ P 0 ∧ Steps α f d B n z P :=
  compress_over (fun _ => Set.mem_range_self _) hb ha hd hn hw

end TruthMines.BetaExpansions
