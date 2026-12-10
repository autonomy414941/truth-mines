import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import TruthMines.QueensCompletionThreshold.PolyaProductQueens

/-!
# Asymptotic Upper Bound `qc(n) < 0.212 n` via Central Pólya Blowups and Tent/W-Wave Weights

Combining:
1. the integer-scaled line-weighting non-completability criterion (`not_completable_of_line_weighting`),
2. the infinite Pólya thirteen-queens family `polyaProductQueens (6 * q + 1) concentricThirteenTemplate`
   with exact `L∞` moment `3840 * q² + 1280 * q + 106` (`PolyaProductQueens.lean`), and
3. exact rational slope `α = 33 / 10` tent/W-wave line weights (covering all four outer quadrants
   via a direct triangle-inequality identity, plus a two-line border lift from odd boards `n - 1`
   to even boards `n`),

this module proves unconditionally that for every integer `n ≥ 2500000`,
`250 * queensCompletionThreshold n < 53 * n`,
and hence `∀ᶠ n in Filter.atTop, (queensCompletionThreshold n : ℝ) < (53 / 250 : ℝ) * (n : ℝ)`
(`0.212 n`), strictly improving Hugo Møller Nielsen's June 2026 bound `qc(n) < 0.216 n`
(`arXiv:2606.24400v1`, Theorem 2) and Glock, Munhá Correia, Sudakov, and Vukadinović's bound
`qc(n) ≤ 0.241 n` (2022).
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.QueensCompletionThreshold

/-! ### Central board shift of an `m`-queens configuration -/

/-- Translate a configuration `Qm ⊆ {0, ..., m - 1}²` by `(s, s)` into `{s, ..., s + m - 1}²`. -/
def centralShiftQueens (s : ℕ) (Qm : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  Qm.image (fun p => (p.1 + s, p.2 + s))

theorem card_centralShiftQueens (s : ℕ) (Qm : Finset (ℕ × ℕ)) :
    (centralShiftQueens s Qm).card = Qm.card := by
  unfold centralShiftQueens
  apply Finset.card_image_of_injOn
  intro p _ q _ heq
  have hfst : p.1 + s = q.1 + s := congrArg Prod.fst heq
  have hsnd : p.2 + s = q.2 + s := congrArg Prod.snd heq
  ext <;> omega

theorem isPartialQueensConfig_centralShiftQueens {m s n : ℕ} {Qm : Finset (ℕ × ℕ)}
    (hpart : IsPartialQueensConfig m Qm) (hfit : 2 * s + m ≤ n) :
    IsPartialQueensConfig n (centralShiftQueens s Qm) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    have hbounds := hpart.1 p hp
    omega
  · intro x hx y hy hxy hattack
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    have hpq : p ≠ q := by
      intro heq; subst heq; exact hxy rfl
    apply hpart.2 p hp q hq hpq
    rcases hattack with hrow | hcol | hdiag | hanti
    · exact Or.inl (by dsimp at hrow; omega)
    · exact Or.inr (Or.inl (by dsimp at hcol; omega))
    · exact Or.inr (Or.inr (Or.inl (by dsimp at hdiag; omega)))
    · exact Or.inr (Or.inr (Or.inr (by dsimp at hanti; omega)))

/-! ### Integer-scaled slope `33 / 10` W-wave / tent line weights on odd boards `n = 2 * s + m` -/

/-- Outer W-wave row/column weight at scale `M = 20 * (2 * s + m - 1)` (`α = 33 / 10`). -/
def tentOuterWeight (s m : ℕ) (i : ℕ) : ℕ :=
  if i < s then
    33 * (2 * (i : ℤ) - ((s : ℤ) - 1)).natAbs
  else if s + m ≤ i ∧ i < 2 * s + m then
    33 * (2 * (((2 * s + m - 1) - i : ℕ) : ℤ) - ((s : ℤ) - 1)).natAbs
  else
    0

/-- Unzeroed diagonal tent weight `max(0, 20 * D - 66 * |d|)`. -/
def baseDiagWeight (D : ℕ) (d : ℤ) : ℕ :=
  (20 * (D : ℤ) - 66 * |d|).toNat

/-- Unzeroed anti-diagonal tent weight `max(0, 20 * D - 66 * |u - D|)`. -/
def baseAntiWeight (D : ℕ) (u : ℕ) : ℕ :=
  (20 * (D : ℤ) - 66 * |(u : ℤ) - (D : ℤ)|).toNat

/-- Diagonal weight zeroed out on the `m` diagonals occupied by `centralShiftQueens s Qm`. -/
def zeroedDiagWeight (D : ℕ) (Qm : Finset (ℕ × ℕ)) (d : ℤ) : ℕ :=
  if d ∈ Qm.image (fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ)) then 0
  else baseDiagWeight D d

/-- Anti-diagonal weight zeroed out on the `m` anti-diagonals occupied by `centralShiftQueens s Qm`. -/
def zeroedAntiWeight (D s : ℕ) (Qm : Finset (ℕ × ℕ)) (u : ℕ) : ℕ :=
  if u ∈ Qm.image (fun p : ℕ × ℕ => p.1 + p.2 + 2 * s) then 0
  else baseAntiWeight D u

private theorem two_mul_le_natAbs_add_natAbs (a b c : ℤ) :
    2 * |a - b| ≤ |2 * a - c| + |2 * b - c| := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> omega

/-- Every square `(r, c)` on `{0, ..., 2*s + m - 1}²` not attacked by `centralShiftQueens s Qm`
receives total line weight at least `20 * (2 * s + m - 1)`. -/
theorem tentWave_covers_unattacked_odd {m s : ℕ} {Qm : Finset (ℕ × ℕ)}
    (hfull : IsFullQueensConfig m Qm) (hm : 1 ≤ m)
    (r c : ℕ) (hr : r < 2 * s + m) (hc : c < 2 * s + m)
    (hunatt : ∀ q ∈ centralShiftQueens s Qm, ¬ QueensAttack q (r, c)) :
    20 * (2 * s + m - 1) ≤
      tentOuterWeight s m r + tentOuterWeight s m c +
      zeroedDiagWeight (2 * s + m - 1) Qm ((c : ℤ) - (r : ℤ)) +
      zeroedAntiWeight (2 * s + m - 1) s Qm (r + c) := by
  rcases hfull with ⟨hpart, hcard⟩
  have hr_out : r < s ∨ s + m ≤ r := by
    by_contra hmid
    have hrs : r - s < m := by omega
    have hinj : Set.InjOn Prod.fst (Qm : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      by_contra hne
      exact hpart.2 p hp q hq hne (Or.inl heq)
    have himg : Qm.image Prod.fst = Finset.range m := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        exact Finset.mem_range.mpr (hpart.1 p hp).1
      · rw [Finset.card_image_of_injOn hinj, hcard, Finset.card_range]
    have hmem : r - s ∈ Qm.image Prod.fst := by rw [himg]; exact Finset.mem_range.mpr hrs
    rcases Finset.mem_image.mp hmem with ⟨p, hp, hp_fst⟩
    have hq_mem : (p.1 + s, p.2 + s) ∈ centralShiftQueens s Qm :=
      Finset.mem_image_of_mem _ hp
    exact hunatt (p.1 + s, p.2 + s) hq_mem (Or.inl (by dsimp; omega))
  have hc_out : c < s ∨ s + m ≤ c := by
    by_contra hmid
    have hcs : c - s < m := by omega
    have hinj : Set.InjOn Prod.snd (Qm : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      by_contra hne
      exact hpart.2 p hp q hq hne (Or.inr (Or.inl heq))
    have himg : Qm.image Prod.snd = Finset.range m := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        exact Finset.mem_range.mpr (hpart.1 p hp).2
      · rw [Finset.card_image_of_injOn hinj, hcard, Finset.card_range]
    have hmem : c - s ∈ Qm.image Prod.snd := by rw [himg]; exact Finset.mem_range.mpr hcs
    rcases Finset.mem_image.mp hmem with ⟨p, hp, hp_snd⟩
    have hq_mem : (p.1 + s, p.2 + s) ∈ centralShiftQueens s Qm :=
      Finset.mem_image_of_mem _ hp
    exact hunatt (p.1 + s, p.2 + s) hq_mem (Or.inr (Or.inl (by dsimp; omega)))
  have hdiag_eq :
      zeroedDiagWeight (2 * s + m - 1) Qm ((c : ℤ) - (r : ℤ)) =
        baseDiagWeight (2 * s + m - 1) ((c : ℤ) - (r : ℤ)) := by
    unfold zeroedDiagWeight
    split_ifs with hmem
    · rcases Finset.mem_image.mp hmem with ⟨p, hp, hd⟩
      have hq_mem : (p.1 + s, p.2 + s) ∈ centralShiftQueens s Qm :=
        Finset.mem_image_of_mem _ hp
      exact False.elim (hunatt (p.1 + s, p.2 + s) hq_mem (Or.inr (Or.inr (Or.inl (by dsimp; omega)))))
    · rfl
  have hanti_eq :
      zeroedAntiWeight (2 * s + m - 1) s Qm (r + c) =
        baseAntiWeight (2 * s + m - 1) (r + c) := by
    unfold zeroedAntiWeight
    split_ifs with hmem
    · rcases Finset.mem_image.mp hmem with ⟨p, hp, hu⟩
      have hq_mem : (p.1 + s, p.2 + s) ∈ centralShiftQueens s Qm :=
        Finset.mem_image_of_mem _ hp
      exact False.elim (hunatt (p.1 + s, p.2 + s) hq_mem (Or.inr (Or.inr (Or.inr (by dsimp; omega)))))
    · rfl
  rw [hdiag_eq, hanti_eq]
  set D := 2 * s + m - 1 with hD_def
  rcases hr_out with hr_lo | hr_hi <;> rcases hc_out with hc_lo | hc_hi
  · have hwR : (tentOuterWeight s m r : ℤ) = 33 * |2 * (r : ℤ) - ((s : ℤ) - 1)| := by
      unfold tentOuterWeight; simp [hr_lo]
    have hwC : (tentOuterWeight s m c : ℤ) = 33 * |2 * (c : ℤ) - ((s : ℤ) - 1)| := by
      unfold tentOuterWeight; simp [hc_lo]
    have hwD : 20 * (D : ℤ) - 66 * |(c : ℤ) - (r : ℤ)| ≤
        (baseDiagWeight D ((c : ℤ) - (r : ℤ)) : ℤ) := by
      unfold baseDiagWeight; omega
    have htri := two_mul_le_natAbs_add_natAbs (c : ℤ) (r : ℤ) ((s : ℤ) - 1)
    suffices hZ : (20 * (D : ℤ)) ≤
        (tentOuterWeight s m r : ℤ) + (tentOuterWeight s m c : ℤ) +
        (baseDiagWeight D ((c : ℤ) - (r : ℤ)) : ℤ) + (baseAntiWeight D (r + c) : ℤ) by
      exact_mod_cast hZ
    have hanti_nn : (0 : ℤ) ≤ (baseAntiWeight D (r + c) : ℤ) := Nat.cast_nonneg _
    linarith
  · have hwR : (tentOuterWeight s m r : ℤ) = 33 * |2 * (r : ℤ) - ((s : ℤ) - 1)| := by
      unfold tentOuterWeight; simp [hr_lo]
    have hwC : (tentOuterWeight s m c : ℤ) =
        33 * |2 * ((D - c : ℕ) : ℤ) - ((s : ℤ) - 1)| := by
      have hc_not_lt : ¬ c < s := by omega
      unfold tentOuterWeight; simp [hc_not_lt, hc_hi, hc, ← hD_def]
    have hwA : 20 * (D : ℤ) - 66 * |((r + c : ℕ) : ℤ) - (D : ℤ)| ≤
        (baseAntiWeight D (r + c) : ℤ) := by
      unfold baseAntiWeight; omega
    have htri := two_mul_le_natAbs_add_natAbs (r : ℤ) ((D - c : ℕ) : ℤ) ((s : ℤ) - 1)
    have hdiff : |(r : ℤ) - ((D - c : ℕ) : ℤ)| = |((r + c : ℕ) : ℤ) - (D : ℤ)| := by
      have hcD : c ≤ D := by omega
      push_cast [hcD]; congr 1; ring
    suffices hZ : (20 * (D : ℤ)) ≤
        (tentOuterWeight s m r : ℤ) + (tentOuterWeight s m c : ℤ) +
        (baseDiagWeight D ((c : ℤ) - (r : ℤ)) : ℤ) + (baseAntiWeight D (r + c) : ℤ) by
      exact_mod_cast hZ
    have hdiag_nn : (0 : ℤ) ≤ (baseDiagWeight D ((c : ℤ) - (r : ℤ)) : ℤ) := Nat.cast_nonneg _
    linarith
  · have hwR : (tentOuterWeight s m r : ℤ) =
        33 * |2 * ((D - r : ℕ) : ℤ) - ((s : ℤ) - 1)| := by
      have hr_not_lt : ¬ r < s := by omega
      unfold tentOuterWeight; simp [hr_not_lt, hr_hi, hr, ← hD_def]
    have hwC : (tentOuterWeight s m c : ℤ) = 33 * |2 * (c : ℤ) - ((s : ℤ) - 1)| := by
      unfold tentOuterWeight; simp [hc_lo]
    have hwA : 20 * (D : ℤ) - 66 * |((r + c : ℕ) : ℤ) - (D : ℤ)| ≤
        (baseAntiWeight D (r + c) : ℤ) := by
      unfold baseAntiWeight; omega
    have htri := two_mul_le_natAbs_add_natAbs ((D - r : ℕ) : ℤ) (c : ℤ) ((s : ℤ) - 1)
    have hdiff : |((D - r : ℕ) : ℤ) - (c : ℤ)| = |((r + c : ℕ) : ℤ) - (D : ℤ)| := by
      have hrD : r ≤ D := by omega
      push_cast [hrD]
      rw [← abs_neg]
      congr 1; ring
    suffices hZ : (20 * (D : ℤ)) ≤
        (tentOuterWeight s m r : ℤ) + (tentOuterWeight s m c : ℤ) +
        (baseDiagWeight D ((c : ℤ) - (r : ℤ)) : ℤ) + (baseAntiWeight D (r + c) : ℤ) by
      exact_mod_cast hZ
    have hdiag_nn : (0 : ℤ) ≤ (baseDiagWeight D ((c : ℤ) - (r : ℤ)) : ℤ) := Nat.cast_nonneg _
    linarith
  · have hwR : (tentOuterWeight s m r : ℤ) =
        33 * |2 * ((D - r : ℕ) : ℤ) - ((s : ℤ) - 1)| := by
      have hr_not_lt : ¬ r < s := by omega
      unfold tentOuterWeight; simp [hr_not_lt, hr_hi, hr, ← hD_def]
    have hwC : (tentOuterWeight s m c : ℤ) =
        33 * |2 * ((D - c : ℕ) : ℤ) - ((s : ℤ) - 1)| := by
      have hc_not_lt : ¬ c < s := by omega
      unfold tentOuterWeight; simp [hc_not_lt, hc_hi, hc, ← hD_def]
    have hwD : 20 * (D : ℤ) - 66 * |(c : ℤ) - (r : ℤ)| ≤
        (baseDiagWeight D ((c : ℤ) - (r : ℤ)) : ℤ) := by
      unfold baseDiagWeight; omega
    have htri := two_mul_le_natAbs_add_natAbs ((D - r : ℕ) : ℤ) ((D - c : ℕ) : ℤ) ((s : ℤ) - 1)
    have hdiff : |((D - r : ℕ) : ℤ) - ((D - c : ℕ) : ℤ)| = |(c : ℤ) - (r : ℤ)| := by
      have hrD : r ≤ D := by omega
      have hcD : c ≤ D := by omega
      push_cast [hrD, hcD]; congr 1; ring
    suffices hZ : (20 * (D : ℤ)) ≤
        (tentOuterWeight s m r : ℤ) + (tentOuterWeight s m c : ℤ) +
        (baseDiagWeight D ((c : ℤ) - (r : ℤ)) : ℤ) + (baseAntiWeight D (r + c) : ℤ) by
      exact_mod_cast hZ
    have hanti_nn : (0 : ℤ) ≤ (baseAntiWeight D (r + c) : ℤ) := Nat.cast_nonneg _
    linarith

/-! ### Exact discrete summation of the odd-board line weights -/

private theorem sum_ite_zero_add_sum_mem {α : Type*} [DecidableEq α]
    (T S : Finset α) (f : α → ℕ) (hsub : S ⊆ T) :
    (∑ x ∈ T, if x ∈ S then 0 else f x) + ∑ x ∈ S, f x = ∑ x ∈ T, f x := by
  have hpart : S ∪ (T \ S) = T := Finset.union_sdiff_of_subset hsub
  conv_rhs => rw [← hpart]
  conv in (∑ x ∈ T, _) => rw [← hpart]
  rw [Finset.sum_union Finset.disjoint_sdiff, Finset.sum_union Finset.disjoint_sdiff]
  have hS : (∑ x ∈ S, if x ∈ S then 0 else f x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx; split_ifs; rfl
  have hdiff : (∑ x ∈ T \ S, if x ∈ S then 0 else f x) = ∑ x ∈ T \ S, f x := by
    apply Finset.sum_congr rfl
    intro x hx
    have hnot : x ∉ S := (Finset.mem_sdiff.mp hx).2
    split_ifs; rfl
  rw [hS, hdiff]
  omega

private theorem sum_tentOuterWeight_eq (s m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range (2 * s + m), tentOuterWeight s m i = 66 * (s ^ 2 / 2) := by
  rw [Finset.range_eq_Ico]
  have hcons_first := Finset.sum_Ico_consecutive (tentOuterWeight s m) (Nat.zero_le s) (by omega : s ≤ s + m)
  have hcons_second := Finset.sum_Ico_consecutive (tentOuterWeight s m) (Nat.zero_le (s + m))
    (by omega : s + m ≤ 2 * s + m)
  have hmid : ∑ i ∈ Finset.Ico s (s + m), tentOuterWeight s m i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi; rw [Finset.mem_Ico] at hi
    unfold tentOuterWeight; split_ifs <;> omega
  have hleft : ((∑ i ∈ Finset.Ico 0 s, tentOuterWeight s m i : ℕ) : ℤ) =
      33 * ((s ^ 2 / 2 : ℕ) : ℤ) := by
    rw [← Finset.range_eq_Ico, Nat.cast_sum]
    have hc : ∑ i ∈ Finset.range s, (tentOuterWeight s m i : ℤ) =
        ∑ i ∈ Finset.range s, (33 * |2 * (i : ℤ) - ((s : ℤ) - 1)|) := by
      apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_range] at hi
      unfold tentOuterWeight; simp [hi]
    rw [hc, ← Finset.mul_sum, sum_abs_centered_range_eq]
  have hright : ((∑ i ∈ Finset.Ico (s + m) (2 * s + m), tentOuterWeight s m i : ℕ) : ℤ) =
      33 * ((s ^ 2 / 2 : ℕ) : ℤ) := by
    have hinj_ref : Set.InjOn (fun j => (2 * s + m - 1) - j) (Finset.range s : Set ℕ) := by
      intro j hj j' hj' heq
      rw [Finset.mem_coe, Finset.mem_range] at hj hj'
      dsimp at heq
      omega
    have himg : (Finset.range s).image (fun j => (2 * s + m - 1) - j) =
        Finset.Ico (s + m) (2 * s + m) := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Ico]; omega
      · rw [Finset.card_image_of_injOn hinj_ref, Finset.card_range, Nat.card_Ico]
        omega
    rw [← himg, Finset.sum_image hinj_ref, Nat.cast_sum]
    have hc : ∑ j ∈ Finset.range s, (tentOuterWeight s m ((2 * s + m - 1) - j) : ℤ) =
        ∑ j ∈ Finset.range s, (33 * |2 * (j : ℤ) - ((s : ℤ) - 1)|) := by
      apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_range] at hj
      have hj_not_lt : ¬ (2 * s + m - 1) - j < s := by omega
      have hj_lo : s + m ≤ (2 * s + m - 1) - j := by omega
      have hj_hi : (2 * s + m - 1) - j < 2 * s + m := by omega
      have hinv : (2 * s + m - 1) - ((2 * s + m - 1) - j) = j := by omega
      unfold tentOuterWeight
      simp [hj_not_lt, hj_lo, hj_hi, hinv]
    rw [hc, ← Finset.mul_sum, sum_abs_centered_range_eq]
  have htotZ : ((∑ i ∈ Finset.Ico 0 (2 * s + m), tentOuterWeight s m i : ℕ) : ℤ) =
      66 * ((s ^ 2 / 2 : ℕ) : ℤ) := by
    have hsplit_nat : ∑ i ∈ Finset.Ico 0 (2 * s + m), tentOuterWeight s m i =
        (∑ i ∈ Finset.Ico 0 s, tentOuterWeight s m i) +
        (∑ i ∈ Finset.Ico s (s + m), tentOuterWeight s m i) +
        (∑ i ∈ Finset.Ico (s + m) (2 * s + m), tentOuterWeight s m i) := by omega
    have hcast := congrArg (Nat.cast : ℕ → ℤ) hsplit_nat
    rw [Nat.cast_add, Nat.cast_add, hmid, Nat.cast_zero, hleft, hright] at hcast
    linarith
  exact_mod_cast htotZ

private theorem sum_Icc_symm_nat (K : ℕ) (f : ℤ → ℕ) :
    ∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f d =
      f 0 + ∑ t ∈ Finset.Ico 1 (K + 1), (f (t : ℤ) + f (-(t : ℤ))) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hset : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
        insert (-((k + 1 : ℕ) : ℤ))
          (insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hset, Finset.sum_insert, Finset.sum_insert, ih,
      Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
    · omega
    · simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; omega

private theorem sum_baseDiagWeight_le (D : ℕ) :
    33 * (∑ d ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), (baseDiagWeight D d : ℤ)) ≤
      200 * (D : ℤ) ^ 2 + 544 := by
  rw [← Nat.cast_sum, sum_Icc_symm_nat D (baseDiagWeight D)]
  let H := (10 * D) / 33
  have hH_le : H ≤ D := by dsimp [H]; omega
  have hsplit :
      ∑ t ∈ Finset.Ico 1 (D + 1), (baseDiagWeight D (t : ℤ) + baseDiagWeight D (-(t : ℤ))) =
        ∑ t ∈ Finset.Ico 1 (H + 1), (baseDiagWeight D (t : ℤ) + baseDiagWeight D (-(t : ℤ))) := by
    have hcons := (Finset.sum_Ico_consecutive
      (fun t : ℕ => baseDiagWeight D (t : ℤ) + baseDiagWeight D (-(t : ℤ)))
      (by omega : 1 ≤ H + 1) (by omega : H + 1 ≤ D + 1)).symm
    rw [hcons]
    have htail : ∑ t ∈ Finset.Ico (H + 1) (D + 1),
        (baseDiagWeight D (t : ℤ) + baseDiagWeight D (-(t : ℤ))) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht; rw [Finset.mem_Ico] at ht
      have ht_gt : 10 * D < 33 * t := by dsimp [H] at ht; omega
      unfold baseDiagWeight
      rw [abs_of_nonneg (by positivity), abs_neg, abs_of_nonneg (by positivity)]
      have hnonpos : 20 * (D : ℤ) - 66 * (t : ℤ) ≤ 0 := by omega
      simp [Int.toNat_of_nonpos hnonpos]
    omega
  rw [hsplit]
  have heval :
      ((baseDiagWeight D 0 +
          ∑ t ∈ Finset.Ico 1 (H + 1),
            (baseDiagWeight D (t : ℤ) + baseDiagWeight D (-(t : ℤ))) : ℕ) : ℤ) =
        20 * (D : ℤ) * (2 * (H : ℤ) + 1) - 66 * (H : ℤ) * ((H : ℤ) + 1) := by
    push_cast
    have hzero : (baseDiagWeight D 0 : ℤ) = 20 * (D : ℤ) := by
      unfold baseDiagWeight; simp
    have hpos :
        ∑ t ∈ Finset.Ico 1 (H + 1),
            ((baseDiagWeight D (t : ℤ) : ℤ) + (baseDiagWeight D (-(t : ℤ)) : ℤ)) =
          ∑ t ∈ Finset.Ico 1 (H + 1), (40 * (D : ℤ) - 132 * (t : ℤ)) := by
      apply Finset.sum_congr rfl
      intro t ht; rw [Finset.mem_Ico] at ht
      have ht_le : 33 * t ≤ 10 * D := by dsimp [H] at ht; omega
      unfold baseDiagWeight
      rw [abs_of_nonneg (by positivity), abs_neg, abs_of_nonneg (by positivity)]
      have hnn : 0 ≤ 20 * (D : ℤ) - 66 * (t : ℤ) := by omega
      rw [Int.toNat_of_nonneg hnn]
      ring
    rw [hzero, hpos]
    have hIco :
        ∑ t ∈ Finset.Ico 1 (H + 1), (40 * (D : ℤ) - 132 * (t : ℤ)) =
          (∑ t ∈ Finset.range (H + 1), (40 * (D : ℤ) - 132 * (t : ℤ))) - 40 * (D : ℤ) := by
      have hc := Finset.sum_Ico_consecutive (fun t : ℕ => 40 * (D : ℤ) - 132 * (t : ℤ))
        (Nat.zero_le 1) (by omega : 1 ≤ H + 1)
      have hzero_ico : ∑ t ∈ Finset.Ico (0 : ℕ) 1, (40 * (D : ℤ) - 132 * (t : ℤ)) = 40 * (D : ℤ) := by
        simp
      rw [Finset.range_eq_Ico]
      linarith
    rw [hIco]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_t :
        ∑ t ∈ Finset.range (H + 1), (132 * (t : ℤ)) = 66 * ((H : ℤ) + 1) * (H : ℤ) := by
      have htwo := two_mul_sum_range_int (H + 1)
      calc
        ∑ t ∈ Finset.range (H + 1), (132 * (t : ℤ))
          = 66 * (2 * ∑ t ∈ Finset.range (H + 1), (t : ℤ)) := by
            rw [← Finset.mul_sum]; ring
        _ = 66 * (((H + 1 : ℕ) : ℤ) * (((H + 1 : ℕ) : ℤ) - 1)) := by rw [htwo]
        _ = 66 * ((H : ℤ) + 1) * (H : ℤ) := by push_cast; ring
    rw [hsum_t]
    push_cast
    ring
  rw [heval]
  let rem := (10 * D) % 33
  have hdiv : (10 : ℤ) * (D : ℤ) = 33 * (H : ℤ) + (rem : ℤ) := by
    have : 10 * D = 33 * H + rem := (Nat.div_add_mod (10 * D) 33).symm
    exact_mod_cast this
  have hrem_bounds : (0 : ℤ) ≤ (rem : ℤ) ∧ (rem : ℤ) ≤ 32 := by
    dsimp [rem]; omega
  have hquad :
      33 * (20 * (D : ℤ) * (2 * (H : ℤ) + 1) - 66 * (H : ℤ) * ((H : ℤ) + 1)) =
        200 * (D : ℤ) ^ 2 + 2 * (rem : ℤ) * (33 - (rem : ℤ)) := by
    have hD_sub : 200 * (D : ℤ) ^ 2 = 2 * (10 * (D : ℤ)) ^ 2 := by ring
    rw [hD_sub, hdiv]
    have htwenty : 20 * (D : ℤ) = 2 * (33 * (H : ℤ) + (rem : ℤ)) := by linarith
    rw [htwenty]
    ring
  rw [hquad]
  have hmax_rem : 2 * (rem : ℤ) * (33 - (rem : ℤ)) ≤ 544 := by
    have hsq : (2 * (rem : ℤ) - 33) ^ 2 ≥ 1 := by
      by_cases hle : (rem : ℤ) ≤ 16
      · have : 2 * (rem : ℤ) - 33 ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ 2 * (rem : ℤ) - 33 := by omega
        nlinarith
    nlinarith
  linarith

private theorem sum_baseAntiWeight_eq_sum_baseDiagWeight (D : ℕ) :
    ∑ u ∈ Finset.range (2 * (D + 1)), baseAntiWeight D u =
      ∑ d ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), baseDiagWeight D d := by
  have hlast : 2 * (D + 1) = (2 * D + 1) + 1 := by omega
  rw [hlast, Finset.sum_range_succ]
  have htop_zero : baseAntiWeight D (2 * D + 1) = 0 := by
    unfold baseAntiWeight
    have habs : |((2 * D + 1 : ℕ) : ℤ) - (D : ℤ)| = (D : ℤ) + 1 := by
      rw [abs_of_nonneg (by omega)]
      omega
    rw [habs]
    exact Int.toNat_of_nonpos (by omega)
  rw [htop_zero, Nat.add_zero]
  have hinj_sh : Set.InjOn (fun d : ℤ => (d + (D : ℤ)).toNat)
      (Finset.Icc (-(D : ℤ)) (D : ℤ) : Set ℤ) := by
    intro d hd d' hd' heq
    rw [Finset.mem_coe, Finset.mem_Icc] at hd hd'
    dsimp at heq
    omega
  have himg :
      (Finset.Icc (-(D : ℤ)) (D : ℤ)).image (fun d : ℤ => (d + (D : ℤ)).toNat) =
        Finset.range (2 * D + 1) := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨d, hd, rfl⟩
      rw [Finset.mem_Icc] at hd
      rw [Finset.mem_range]; omega
    · rw [Finset.card_image_of_injOn hinj_sh, Int.card_Icc, Finset.card_range]
      omega
  rw [← himg, Finset.sum_image hinj_sh]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mem_Icc] at hd
  unfold baseAntiWeight baseDiagWeight
  have hcast : (((d + (D : ℤ)).toNat : ℕ) : ℤ) - (D : ℤ) = d := by omega
  rw [hcast]

private theorem abs_sub_add_abs_add_eq_max (r c m : ℤ) :
    |c - r| + |r + c - (m - 1)| = max |2 * r - (m - 1)| |2 * c - (m - 1)| := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> omega

/-- Master odd-board total weight bound: when `n = 2 * s + m`, `D = n - 1`, and `33 * (m - 1) ≤ 10 * D`,
the total weight `W` of `(tentOuterWeight, tentOuterWeight, zeroedDiagWeight, zeroedAntiWeight)` satisfies
`33 * W ≤ 33 * 66 * s² + 400 * D² + 1088 - 33 * 40 * D * m + 33 * 66 * queensLinfMoment m Qm`. -/
theorem oddBoard_totalWeight_bound {m s : ℕ} {Qm : Finset (ℕ × ℕ)}
    (hfull : IsFullQueensConfig m Qm) (hm : 1 ≤ m)
    (hlinear : 33 * (m - 1) ≤ 10 * (2 * s + m - 1)) :
    let n := 2 * s + m
    let D := n - 1
    33 * (((∑ r ∈ Finset.range n, tentOuterWeight s m r) +
           (∑ c ∈ Finset.range n, tentOuterWeight s m c) +
           (∑ d ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1), zeroedDiagWeight D Qm d) +
           (∑ u ∈ Finset.range (2 * n), zeroedAntiWeight D s Qm u) : ℕ) : ℤ) ≤
      33 * 66 * ((s : ℤ) ^ 2) + 400 * (D : ℤ) ^ 2 + 1088 -
        33 * 40 * (D : ℤ) * (m : ℤ) + 33 * 66 * queensLinfMoment m Qm := by
  intro n D
  rcases hfull with ⟨hpart, hcard⟩
  have hn_eq : n = D + 1 := by dsimp [n, D]; omega
  have hIcc_eq : Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1) = Finset.Icc (-(D : ℤ)) (D : ℤ) := by
    congr 1 <;> dsimp [n, D] <;> omega
  have hRC : (∑ r ∈ Finset.range n, tentOuterWeight s m r) +
      (∑ c ∈ Finset.range n, tentOuterWeight s m c) ≤ 66 * s ^ 2 := by
    dsimp [n]
    rw [sum_tentOuterWeight_eq s m hm]
    omega
  let S_diag := Qm.image (fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ))
  have hsub_diag : S_diag ⊆ Finset.Icc (-(D : ℤ)) (D : ℤ) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
    have hb := hpart.1 p hp
    rw [Finset.mem_Icc]; dsimp [D, n]; omega
  have hinj_diag : Set.InjOn (fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ)) (Qm : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    by_contra hne
    exact hpart.2 p hp q hq hne (Or.inr (Or.inr (Or.inl heq)))
  have hdiag_add :
      (∑ d ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), zeroedDiagWeight D Qm d) +
        (∑ p ∈ Qm, baseDiagWeight D ((p.2 : ℤ) - (p.1 : ℤ))) =
      ∑ d ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), baseDiagWeight D d := by
    rw [← Finset.sum_image (f := baseDiagWeight D) hinj_diag]
    unfold zeroedDiagWeight
    exact sum_ite_zero_add_sum_mem _ S_diag (baseDiagWeight D) hsub_diag
  let S_anti := Qm.image (fun p : ℕ × ℕ => p.1 + p.2 + 2 * s)
  have hsub_anti : S_anti ⊆ Finset.range (2 * n) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
    have hb := hpart.1 p hp
    rw [Finset.mem_range]; dsimp [n]; omega
  have hinj_anti : Set.InjOn (fun p : ℕ × ℕ => p.1 + p.2 + 2 * s) (Qm : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    dsimp at heq
    by_contra hne
    exact hpart.2 p hp q hq hne (Or.inr (Or.inr (Or.inr (by omega))))
  have hanti_add :
      (∑ u ∈ Finset.range (2 * n), zeroedAntiWeight D s Qm u) +
        (∑ p ∈ Qm, baseAntiWeight D (p.1 + p.2 + 2 * s)) =
      ∑ d ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), baseDiagWeight D d := by
    rw [← Finset.sum_image (f := baseAntiWeight D) hinj_anti]
    unfold zeroedAntiWeight
    rw [sum_ite_zero_add_sum_mem _ S_anti (baseAntiWeight D) hsub_anti]
    rw [hn_eq]
    exact sum_baseAntiWeight_eq_sum_baseDiagWeight D
  have hsaved_eq :
      ((∑ p ∈ Qm, baseDiagWeight D ((p.2 : ℤ) - (p.1 : ℤ)) : ℕ) : ℤ) +
      ((∑ p ∈ Qm, baseAntiWeight D (p.1 + p.2 + 2 * s) : ℕ) : ℤ) =
        40 * (D : ℤ) * (m : ℤ) - 66 * queensLinfMoment m Qm := by
    push_cast
    rw [← Finset.sum_add_distrib]
    have hpt :
        ∑ p ∈ Qm, ((baseDiagWeight D ((p.2 : ℤ) - (p.1 : ℤ)) : ℤ) +
            (baseAntiWeight D (p.1 + p.2 + 2 * s) : ℤ)) =
          ∑ p ∈ Qm, (40 * (D : ℤ) -
            66 * max |2 * (p.1 : ℤ) - ((m : ℤ) - 1)| |2 * (p.2 : ℤ) - ((m : ℤ) - 1)|) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hb := hpart.1 p hp
      unfold baseDiagWeight baseAntiWeight
      have hd_abs : |(p.2 : ℤ) - (p.1 : ℤ)| ≤ (m : ℤ) - 1 := by
        rw [abs_le]; omega
      have hu_shift : ((p.1 + p.2 + 2 * s : ℕ) : ℤ) - (D : ℤ) =
          (p.1 : ℤ) + (p.2 : ℤ) - ((m : ℤ) - 1) := by
        dsimp [D, n]; omega
      rw [hu_shift]
      have hu_abs : |(p.1 : ℤ) + (p.2 : ℤ) - ((m : ℤ) - 1)| ≤ (m : ℤ) - 1 := by
        rw [abs_le]; omega
      have hlinZ : 33 * ((m : ℤ) - 1) ≤ 10 * (D : ℤ) := by
        dsimp [D, n]; omega
      have hnn_diag : 0 ≤ 20 * (D : ℤ) - 66 * |(p.2 : ℤ) - (p.1 : ℤ)| := by linarith
      have hnn_anti : 0 ≤ 20 * (D : ℤ) - 66 * |(p.1 : ℤ) + (p.2 : ℤ) - ((m : ℤ) - 1)| := by
        linarith
      rw [Int.toNat_of_nonneg hnn_diag, Int.toNat_of_nonneg hnn_anti]
      have hmax_id := abs_sub_add_abs_add_eq_max (p.1 : ℤ) (p.2 : ℤ) (m : ℤ)
      linarith
    rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, ← Finset.mul_sum]
    unfold queensLinfMoment
    ring
  rw [hIcc_eq]
  have hbase := sum_baseDiagWeight_le D
  have hRC_Z : (((∑ r ∈ Finset.range n, tentOuterWeight s m r) +
      (∑ c ∈ Finset.range n, tentOuterWeight s m c) : ℕ) : ℤ) ≤ 66 * (s : ℤ) ^ 2 := by
    have hcast : (((∑ r ∈ Finset.range n, tentOuterWeight s m r) +
        (∑ c ∈ Finset.range n, tentOuterWeight s m c) : ℕ) : ℤ) ≤ ((66 * s ^ 2 : ℕ) : ℤ) :=
      Nat.cast_le.mpr hRC
    have hrhs : ((66 * s ^ 2 : ℕ) : ℤ) = 66 * (s : ℤ) ^ 2 := by push_cast; ring
    rw [Nat.cast_add, hrhs] at hcast
    exact hcast
  have hdiag_Z := congrArg (Nat.cast : ℕ → ℤ) hdiag_add
  rw [Nat.cast_add, Nat.cast_sum (Finset.Icc _ _) (baseDiagWeight D)] at hdiag_Z
  have hanti_Z := congrArg (Nat.cast : ℕ → ℤ) hanti_add
  rw [Nat.cast_add, Nat.cast_sum (Finset.Icc _ _) (baseDiagWeight D)] at hanti_Z
  rw [Nat.cast_add] at hRC_Z
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add]
  linarith

/-! ### Two-line border lift from odd boards `n'` to even boards `n' + 1` -/

/-- If an `n' × n'` partial configuration `Q'` admits an `M`-covering line weighting whose total
weight `W'` has slack at least `M` (`W' + M < M * (n' - Q'.card)`), then `Q'` is also uncompletable
on the `(n' + 1) × (n' + 1)` board (by assigning weight `M` to the new border row `n'` and border
column `n'`). -/
theorem not_completable_succ_of_line_weighting_slack {n' M : ℕ} {Q' : Finset (ℕ × ℕ)}
    (hpart : IsPartialQueensConfig n' Q') (hn' : 1 ≤ n')
    (wRow wCol : ℕ → ℕ) (wDiag : ℤ → ℕ) (wAnti : ℕ → ℕ)
    (hcover : ∀ r < n', ∀ c < n', (∀ q ∈ Q', ¬ QueensAttack q (r, c)) →
      M ≤ wRow r + wCol c + wDiag ((c : ℤ) - (r : ℤ)) + wAnti (r + c))
    (hslack :
      (∑ r ∈ Finset.range n', wRow r) +
      (∑ c ∈ Finset.range n', wCol c) +
      (∑ d ∈ Finset.Icc (1 - (n' : ℤ)) ((n' : ℤ) - 1), wDiag d) +
      (∑ u ∈ Finset.range (2 * n'), wAnti u) + M < M * (n' - Q'.card)) :
    ¬ IsCompletableQueensConfig (n' + 1) Q' := by
  let wRow' : ℕ → ℕ := fun r => if r = n' then M else wRow r
  let wCol' : ℕ → ℕ := fun c => if c = n' then M else wCol c
  let wDiag' : ℤ → ℕ := fun d =>
    if 1 - (n' : ℤ) ≤ d ∧ d ≤ (n' : ℤ) - 1 then wDiag d else 0
  let wAnti' : ℕ → ℕ := fun u => if u < 2 * n' then wAnti u else 0
  apply not_completable_of_line_weighting (M := M) wRow' wCol' wDiag' wAnti'
  · intro r hr c hc hunatt
    by_cases hr_top : r = n'
    · have hw : wRow' r = M := by simp [wRow', hr_top]
      omega
    · by_cases hc_top : c = n'
      · have hw : wCol' c = M := by simp [wCol', hc_top]
        omega
      · have hr' : r < n' := by omega
        have hc' : c < n' := by omega
        have hbase := hcover r hr' c hc' hunatt
        have hd_in : 1 - (n' : ℤ) ≤ (c : ℤ) - (r : ℤ) ∧ (c : ℤ) - (r : ℤ) ≤ (n' : ℤ) - 1 := by
          omega
        have hu_in : r + c < 2 * n' := by omega
        have hR : wRow' r = wRow r := by simp [wRow', hr_top]
        have hC : wCol' c = wCol c := by simp [wCol', hc_top]
        have hD : wDiag' ((c : ℤ) - (r : ℤ)) = wDiag ((c : ℤ) - (r : ℤ)) := by
          dsimp [wDiag']; split_ifs; rfl
        have hA : wAnti' (r + c) = wAnti (r + c) := by simp [wAnti', hu_in]
        rw [hR, hC, hD, hA]
        exact hbase
  · have hsumR : ∑ r ∈ Finset.range (n' + 1), wRow' r = (∑ r ∈ Finset.range n', wRow r) + M := by
      rw [Finset.sum_range_succ]
      have hsum_init : ∑ r ∈ Finset.range n', wRow' r = ∑ r ∈ Finset.range n', wRow r := by
        apply Finset.sum_congr rfl; intro r hr; rw [Finset.mem_range] at hr
        have hne : r ≠ n' := by omega
        simp [wRow', hne]
      have hlast_val : wRow' n' = M := by simp [wRow']
      rw [hsum_init, hlast_val]
    have hsumC : ∑ c ∈ Finset.range (n' + 1), wCol' c = (∑ c ∈ Finset.range n', wCol c) + M := by
      rw [Finset.sum_range_succ]
      have hsum_init : ∑ c ∈ Finset.range n', wCol' c = ∑ c ∈ Finset.range n', wCol c := by
        apply Finset.sum_congr rfl; intro c hc; rw [Finset.mem_range] at hc
        have hne : c ≠ n' := by omega
        simp [wCol', hne]
      have hlast_val : wCol' n' = M := by simp [wCol']
      rw [hsum_init, hlast_val]
    have hsumD :
        ∑ d ∈ Finset.Icc (1 - ((n' + 1 : ℕ) : ℤ)) (((n' + 1 : ℕ) : ℤ) - 1), wDiag' d =
          ∑ d ∈ Finset.Icc (1 - (n' : ℤ)) ((n' : ℤ) - 1), wDiag d := by
      have hset :
          Finset.Icc (1 - ((n' + 1 : ℕ) : ℤ)) (((n' + 1 : ℕ) : ℤ) - 1) =
            insert (-(n' : ℤ))
              (insert (n' : ℤ) (Finset.Icc (1 - (n' : ℤ)) ((n' : ℤ) - 1))) := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert, Finset.sum_insert]
      · have hneg : wDiag' (-(n' : ℤ)) = 0 := by
          dsimp [wDiag']; split_ifs with hcond
          · omega
          · rfl
        have hpos : wDiag' (n' : ℤ) = 0 := by
          dsimp [wDiag']; split_ifs with hcond
          · omega
          · rfl
        have hmid : ∑ d ∈ Finset.Icc (1 - (n' : ℤ)) ((n' : ℤ) - 1), wDiag' d =
            ∑ d ∈ Finset.Icc (1 - (n' : ℤ)) ((n' : ℤ) - 1), wDiag d := by
          apply Finset.sum_congr rfl; intro d hd; rw [Finset.mem_Icc] at hd
          dsimp [wDiag']; split_ifs with hcond
          · rfl
          · exact False.elim (hcond hd)
        rw [hneg, hpos, hmid]; omega
      · simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hsumA :
        ∑ u ∈ Finset.range (2 * (n' + 1)), wAnti' u = ∑ u ∈ Finset.range (2 * n'), wAnti u := by
      have hlast_val : 2 * (n' + 1) = (2 * n' + 1) + 1 := by omega
      rw [hlast_val, Finset.sum_range_succ, Finset.sum_range_succ]
      have ha_top : wAnti' (2 * n' + 1) = 0 := by
        dsimp [wAnti']; split_ifs with hcond
        · omega
        · rfl
      have ha_mid : wAnti' (2 * n') = 0 := by
        dsimp [wAnti']; split_ifs with hcond
        · omega
        · rfl
      have hmid : ∑ u ∈ Finset.range (2 * n'), wAnti' u = ∑ u ∈ Finset.range (2 * n'), wAnti u := by
        apply Finset.sum_congr rfl; intro u hu; rw [Finset.mem_range] at hu
        simp [wAnti', hu]
      rw [ha_top, ha_mid, hmid]; omega
    have hcard_le : Q'.card ≤ n' := card_le_of_isPartialQueensConfig hpart
    have hrhs : M * (n' + 1 - Q'.card) = M * (n' - Q'.card) + M := by
      have hsub : n' + 1 - Q'.card = (n' - Q'.card) + 1 := by omega
      rw [hsub, Nat.mul_add, Nat.mul_one]
    rw [hsumR, hsumC, hsumD, hsumA, hrhs]
    omega

/-! ### Unconditional `0.212 n` (`53 / 250`) Upper Bound for All `n ≥ 2500000` -/

/-- Exact polynomial negativity lemma powering both odd and even boards for `n ≥ 2500000`. -/
private theorem polynomial_slack_negative {n m D : ℤ}
    (hn : 2500000 ≤ n)
    (hm_hi : 250 * m ≤ 53 * n - 1)
    (hm_lo : 53 * n - 19500 ≤ 250 * m)
    (hD : D = n - 1 ∨ D = n - 2) :
    184041 * (D + 1 - m) ^ 2 + 135200 * D ^ 2 - 446160 * D * m + 464640 * m ^ 2 +
      223080 * D - 223080 * D * (D + 1 - m) - 123032 < 0 := by
  set v : ℤ := n - 2500000
  set u : ℤ := 53 * n - 1 - 250 * m
  set w : ℤ := 19500 - u
  have hv : 0 ≤ v := by dsimp [v]; omega
  have hu : 0 ≤ u := by dsimp [u]; omega
  have hw_lo : 1 ≤ w := by dsimp [w, u]; omega
  have hw_hi : w ≤ 19500 := by dsimp [w]; omega
  have h_w_term : 0 ≤ w * (197600881295862 - 648681 * w) := by nlinarith
  have h_w_term_even : 0 ≤ w * (197601029086362 - 648681 * w) := by nlinarith
  suffices hscaled_neg :
      62500 * (184041 * (D + 1 - m) ^ 2 + 135200 * D ^ 2 - 446160 * D * m + 464640 * m ^ 2 +
        223080 * D - 223080 * D * (D + 1 - m) - 123032) < 0 by
    linarith
  rcases hD with rfl | rfl
  · have hident :
        62500 * (184041 * ((n - 1) + 1 - m) ^ 2 + 135200 * (n - 1) ^ 2 -
          446160 * (n - 1) * m + 464640 * m ^ 2 + 223080 * (n - 1) -
          223080 * (n - 1) * ((n - 1) + 1 - m) - 123032) =
        -689071 * v ^ 2 - 79030314 * v * w - 1890244036686 * v -
          w * (197601029086362 - 648681 * w) - 418670756218312319 := by
      dsimp [w, u, v]
      ring
    rw [hident]
    nlinarith
  · have hident :
        62500 * (184041 * ((n - 2) + 1 - m) ^ 2 + 135200 * (n - 2) ^ 2 -
          446160 * (n - 2) * m + 464640 * m ^ 2 + 223080 * (n - 2) -
          223080 * (n - 2) * ((n - 2) + 1 - m) - 123032) =
        -689071 * v ^ 2 - 79030314 * v * w - 1894431265186 * v -
          w * (197600881295862 - 648681 * w) - 429141714505790319 := by
      dsimp [w, u, v]
      ring
    rw [hident]
    nlinarith

/-- **Main Unconditional Finite-Threshold Theorem**:
For every integer `n ≥ 2500000`, the `n`-queens completion threshold satisfies
`250 * queensCompletionThreshold n < 53 * n` (`qc(n) < 0.212 n`), strictly improving
Nielsen's June 2026 record `qc(n) < 0.216 n` (`arXiv:2606.24400v1`). -/
theorem queensCompletionThreshold_lt_fiftyThree_over_twoHundredFifty_of_ge
    (n : ℕ) (hn : 2500000 ≤ n) :
    250 * queensCompletionThreshold n < 53 * n := by
  let maxM := (53 * n - 1) / 250
  let q := (maxM / 13 - 1) / 6
  let k := 6 * q + 1
  let m := 13 * k
  have hm_hi : 250 * m ≤ 53 * n - 1 := by
    dsimp [m, k, q, maxM]; omega
  have hm_lo : 53 * n - 19500 ≤ 250 * m := by
    dsimp [m, k, q, maxM]; omega
  have hm_pos : 1 ≤ m := by dsimp [m, k]; omega
  let Qm := polyaProductQueens k concentricThirteenTemplate
  have hfullQm : IsFullQueensConfig m Qm :=
    isFullQueensConfig_polyaProduct isFullQueensConfig_concentricThirteenTemplate q
  have hmom : 3 * queensLinfMoment m Qm = 320 * (k : ℤ) ^ 2 - 2 :=
    three_mul_queensLinfMoment_polyaThirteen q
  let nOdd := if n % 2 = 1 then n else n - 1
  have hnOdd_odd : nOdd % 2 = 1 := by dsimp [nOdd]; split_ifs <;> omega
  have hm_odd : m % 2 = 1 := by dsimp [m, k]; omega
  let s := (nOdd - m) / 2
  have hnOdd_eq : 2 * s + m = nOdd := by dsimp [s, nOdd]; split_ifs <;> omega
  let D := nOdd - 1
  have hD_cases : (D : ℤ) = (n : ℤ) - 1 ∨ (D : ℤ) = (n : ℤ) - 2 := by
    dsimp [D, nOdd]
    split_ifs with hpar
    · left; omega
    · right; omega
  have hlinear : 33 * (m - 1) ≤ 10 * (2 * s + m - 1) := by
    rw [hnOdd_eq]; dsimp [nOdd]; split_ifs <;> omega
  let Q' := centralShiftQueens s Qm
  have hQ'_card : Q'.card = m := by
    rw [card_centralShiftQueens, hfullQm.2]
  have hQ'_part_odd : IsPartialQueensConfig nOdd Q' :=
    isPartialQueensConfig_centralShiftQueens hfullQm.1 (by omega)
  let W_odd : ℕ :=
    (∑ r ∈ Finset.range nOdd, tentOuterWeight s m r) +
    (∑ c ∈ Finset.range nOdd, tentOuterWeight s m c) +
    (∑ d ∈ Finset.Icc (1 - (nOdd : ℤ)) ((nOdd : ℤ) - 1), zeroedDiagWeight D Qm d) +
    (∑ u ∈ Finset.range (2 * nOdd), zeroedAntiWeight D s Qm u)
  have hslack_odd : W_odd + 20 * D < (20 * D) * (nOdd - m) := by
    have hbound_scaled :
        33 * (W_odd : ℤ) ≤
          33 * 66 * (s : ℤ) ^ 2 + 400 * (D : ℤ) ^ 2 + 1088 -
            33 * 40 * (D : ℤ) * (m : ℤ) + 33 * 66 * queensLinfMoment m Qm := by
      have hb := oddBoard_totalWeight_bound hfullQm hm_pos hlinear
      simpa only [hnOdd_eq] using hb
    have htwo_s : 2 * (s : ℤ) = (D : ℤ) + 1 - (m : ℤ) := by
      have hDs : 2 * s + m = D + 1 := by dsimp [D]; omega
      omega
    have hmom_scaled : 169 * (66 * queensLinfMoment m Qm) = 7040 * (m : ℤ) ^ 2 - 7436 := by
      have hm_k : (m : ℤ) = 13 * (k : ℤ) := by push_cast [m]; rfl
      calc
        169 * (66 * queensLinfMoment m Qm)
          = 3718 * (3 * queensLinfMoment m Qm) := by ring
        _ = 3718 * (320 * (k : ℤ) ^ 2 - 2) := by rw [hmom]
        _ = 7040 * (13 * (k : ℤ)) ^ 2 - 7436 := by ring
        _ = 7040 * (m : ℤ) ^ 2 - 7436 := by rw [← hm_k]
    have hpoly_neg :
        184041 * ((D : ℤ) + 1 - (m : ℤ)) ^ 2 + 135200 * (D : ℤ) ^ 2 -
          446160 * (D : ℤ) * (m : ℤ) + 464640 * (m : ℤ) ^ 2 +
          223080 * (D : ℤ) - 223080 * (D : ℤ) * ((D : ℤ) + 1 - (m : ℤ)) - 123032 < 0 :=
      polynomial_slack_negative (by exact_mod_cast hn) (by omega) (by omega) hD_cases
    have hfull_scaled :
        11154 * ((W_odd : ℤ) + 20 * (D : ℤ) - 20 * (D : ℤ) * ((D : ℤ) + 1 - (m : ℤ))) ≤
          184041 * ((D : ℤ) + 1 - (m : ℤ)) ^ 2 + 135200 * (D : ℤ) ^ 2 -
            446160 * (D : ℤ) * (m : ℤ) + 464640 * (m : ℤ) ^ 2 +
            223080 * (D : ℤ) - 223080 * (D : ℤ) * ((D : ℤ) + 1 - (m : ℤ)) - 123032 := by
      have hs_sq : 4 * (s : ℤ) ^ 2 = ((D : ℤ) + 1 - (m : ℤ)) ^ 2 := by
        rw [← htwo_s]; ring
      linarith
    have hnegZ : (W_odd : ℤ) + 20 * (D : ℤ) < 20 * (D : ℤ) * ((D : ℤ) + 1 - (m : ℤ)) := by
      linarith
    have hm_le_nOdd : m ≤ nOdd := by omega
    have hnOdd_sub : ((nOdd - m : ℕ) : ℤ) = (D : ℤ) + 1 - (m : ℤ) := by
      omega
    rw [← hnOdd_sub] at hnegZ
    exact_mod_cast hnegZ
  have hcover_odd :
      ∀ r < nOdd, ∀ c < nOdd, (∀ q' ∈ Q', ¬ QueensAttack q' (r, c)) →
        20 * D ≤ tentOuterWeight s m r + tentOuterWeight s m c +
          zeroedDiagWeight D Qm ((c : ℤ) - (r : ℤ)) + zeroedAntiWeight D s Qm (r + c) := by
    intro r hr c hc hunatt
    have hD_eq : D = 2 * s + m - 1 := by dsimp [D]; omega
    rw [hD_eq]
    rw [← hnOdd_eq] at hr hc
    exact tentWave_covers_unattacked_odd hfullQm hm_pos r c hr hc hunatt
  by_cases hodd : n % 2 = 1
  · have hn_eq : nOdd = n := by dsimp [nOdd]; split_ifs; rfl
    have hnot : ¬ IsCompletableQueensConfig n Q' := by
      rw [← hn_eq]
      apply not_completable_of_line_weighting (tentOuterWeight s m) (tentOuterWeight s m)
        (zeroedDiagWeight D Qm) (zeroedAntiWeight D s Qm) hcover_odd
      rw [hQ'_card]
      change W_odd < (20 * D) * (nOdd - m)
      omega
    have hpart_n : IsPartialQueensConfig n Q' := by rw [← hn_eq]; exact hQ'_part_odd
    have hqc_lt : queensCompletionThreshold n < m := by
      rw [← hQ'_card]
      exact queensCompletionThreshold_lt_of_not_completable hpart_n (by omega) hnot
    omega
  · have hn_eq : n = nOdd + 1 := by simp only [nOdd, hodd, ↓reduceIte]; omega
    have hnot : ¬ IsCompletableQueensConfig n Q' := by
      rw [hn_eq]
      apply not_completable_succ_of_line_weighting_slack hQ'_part_odd (by omega)
        (tentOuterWeight s m) (tentOuterWeight s m)
        (zeroedDiagWeight D Qm) (zeroedAntiWeight D s Qm) hcover_odd
      rw [hQ'_card]
      exact hslack_odd
    have hpart_n : IsPartialQueensConfig n Q' :=
      isPartialQueensConfig_centralShiftQueens hfullQm.1 (by omega)
    have hqc_lt : queensCompletionThreshold n < m := by
      rw [← hQ'_card]
      exact queensCompletionThreshold_lt_of_not_completable hpart_n (by omega) hnot
    omega

/-- **Asymptotic Real Upper Bound (`qc(n) < 0.212 n` Eventually)**:
For all sufficiently large `n`, `(queensCompletionThreshold n : ℝ) < (53 / 250 : ℝ) * n`,
improving Hugo Møller Nielsen's June 2026 bound `qc(n) < 0.216 n` (`arXiv:2606.24400v1`). -/
theorem eventually_queensCompletionThreshold_lt_fiftyThree_over_twoHundredFifty :
    ∀ᶠ n : ℕ in Filter.atTop,
      (queensCompletionThreshold n : ℝ) < (53 / 250 : ℝ) * (n : ℝ) := by
  rw [Filter.eventually_atTop]
  refine ⟨2500000, fun n hn => ?_⟩
  have hnat := queensCompletionThreshold_lt_fiftyThree_over_twoHundredFifty_of_ge n hn
  have hreal : (250 : ℝ) * (queensCompletionThreshold n : ℝ) < (53 : ℝ) * (n : ℝ) := by
    exact_mod_cast hnat
  linarith

end TruthMines.QueensCompletionThreshold
