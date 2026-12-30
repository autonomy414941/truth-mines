module

public import TruthMines.Results.MultidegreeKernels.Statement
public import TruthMines.Results.MultidegreeKernels.Descent

/-! An eventual comparison from one additive law and a congruence. -/

public section

namespace TruthMines.Results.MultidegreeKernels

open Function Finset

variable {β : Type*} [PartialOrder β]


/-- A common modulus for the whole tail in a single coordinate. -/
theorem residue_tail [WellFoundedLT β] {f : ℕ → β} (hf : AddBound f) :
    ∃ d B : ℕ, 0 < d ∧ 0 < B ∧ ∀ a b : ℕ, B ≤ a → B ≤ b → Nat.ModEq d a b → f a = f b := by
  have h : Antitone (fun _ : ℕ => f) := fun _ _ _ => le_rfl
  obtain ⟨i, d, hd, hmin⟩ := joint_minimum h (fun _ => hf)
  have hstep (a : ℕ) (ha : 0 < a) : f (a+d) ≤ f a :=
    hf _ _ _ le_rfl (hmin i le_rfl a ha)
  let seq (r k : ℕ) := f (r + d*(k+1))
  have hseq (r : ℕ) : Antitone (seq r) := by
    apply antitone_nat_of_succ_le
    intro k
    dsimp [seq]
    rw [Nat.mul_succ d (k+1), ← Nat.add_assoc]
    apply hstep
    exact lt_of_lt_of_le (Nat.mul_pos hd (Nat.succ_pos k)) (Nat.le_add_left _ _)
  choose m hm using fun r => WellFoundedLT.antitone_chain_condition (hseq r)
  let B := ((range d).sup m + 1)*d
  have he (a : ℕ) (ha : B ≤ a) : f a = seq (a%d) (m (a%d)) := by
    have hq : (range d).sup m + 1 ≤ a/d := (Nat.le_div_iff_mul_le hd).mpr ha
    have hb : m (a%d) ≤ (range d).sup m := le_sup (f := m) (mem_range.mpr (Nat.mod_lt a hd))
    rw [hm (a%d) (a/d-1) (by omega)]
    dsimp [seq]
    rw [show a/d-1+1 = a/d by omega, Nat.mod_add_div]
  refine ⟨d, B, hd, Nat.mul_pos (Nat.succ_pos _) hd, ?_⟩
  intro a b ha hb hab
  change a % d = b % d at hab
  rw [he a ha, he b hb, hab]

/-- A positive, arbitrarily large multiple of a prescribed residue class. -/
theorem multiple_congruent {a b d : ℕ} (hd : 0 < d) (h : Nat.gcd a d ∣ b) (B : ℕ) :
    ∃ r : ℕ, B < r ∧ Nat.ModEq d (a*r) b := by
  obtain ⟨q, rfl⟩ := h
  let c : ℤ := Nat.gcdA a d * (q : ℤ)
  let j := (c % (d : ℤ)).toNat
  have hj : (j : ℤ) = c - d*(c/d) := by
    have hnon : 0 ≤ c % (d : ℤ) := Int.emod_nonneg c (by omega)
    unfold j
    rw [Int.toNat_of_nonneg hnon]
    exact eq_sub_of_add_eq (Int.emod_add_mul_ediv c d)
  refine ⟨j + d*(B+1), ?_, Nat.modEq_iff_dvd.mpr ?_⟩
  · have := Nat.le_mul_of_pos_left (B+1) hd
    omega
  · refine ⟨(a : ℤ)*(c/d-((B : ℤ)+1)) + Nat.gcdB a d * (q : ℤ), ?_⟩
    push_cast
    rw [Nat.gcd_eq_gcd_ab, hj]
    dsimp [c]
    ring

theorem one_comparison [WellFoundedLT β] {f : ℕ → β} (hf : AddBound f) :
    ∃ d B : ℕ, 0 < d ∧ 0 < B ∧ ∀ a b : ℕ, Step d B a b → f b ≤ f a := by
  obtain ⟨d, B, hd, hB, he⟩ := residue_tail hf
  refine ⟨d, B, hd, hB, ?_⟩
  rintro a b (rfl | ⟨ha, hb, hg⟩)
  · exact le_rfl
  obtain ⟨r, hr, hm⟩ := multiple_congruent hd hg B
  have hbr : B ≤ a*r := hr.le.trans (Nat.le_mul_of_pos_left r ha)
  rw [← he _ _ hbr hb hm]
  exact hf.multiple a (by omega)


end TruthMines.Results.MultidegreeKernels
