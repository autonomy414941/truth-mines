module

/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import TruthMines.Results.OneDimDirichletSpectrum.ContinuedFractionBounds

/-!
# Pure-Kernel Finite Search Certificate for `𝒟 ∩ (6.008, 6.011) = ∅`

Implements a fast, GCD-free `Nat × Nat` continuant-interval evaluator and finite-search
verifier `checkNoSurvivors`, proves its soundness with respect to `evalWordRat` and
`dirichletValue`, and certifies `checkNoSurvivors 6008 1000 6011 1000 9 = true` by `decide`.
This proves unconditionally that `dirichletSpectrum ∩ Set.Ioo (6008 / 1000) (6011 / 1000) = ∅`,
strictly advancing the gap and ray-origin lower bound of Maksim Lavrov (`arXiv:2610.03787v1`,
`μ ≥ 5.9596...`) to `μ ≥ 6.011`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.OneDimDirichletSpectrum

/-! ## Section 1: GCD-Free `Nat` Interval Evaluator and Equivalence to `evalWordRat` -/

/-- Exact `Nat × Nat` representation of `mRat d`. -/
def mNat : ℕ → ℕ × ℕ
  | 1 => (1207106, 1000000)
  | 2 => (2353553, 1000000)
  | 3 => (3546917, 1000000)
  | 4 => (4546917, 1000000)
  | _ => (1, 1)

/-- Exact `Nat × Nat` representation of `MRat d`. -/
def MNat : ℕ → ℕ × ℕ
  | 1 => (1828429, 1000000)
  | 2 => (2828429, 1000000)
  | 3 => (3828429, 1000000)
  | 4 => (4828429, 1000000)
  | _ => (5, 1)

/-- Exact `Nat × Nat` representation of `minTailRat d`. -/
def minTailNat (d : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  match d with
  | 1 => (mNat 1, MNat 4)
  | 2 => (mNat 1, MNat 2)
  | 3 => (mNat 1, MNat 1)
  | 4 => (mNat 1, MNat 1)
  | _ => ((1, 1), (5, 1))

/-- GCD-free `Nat` interval evaluator for a nonempty word `u`. -/
def evalWordNat : List ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | [] => ((1, 1), (5, 1))
  | [d] =>
    let p := minTailNat d
    ((d * p.2.1 + p.2.2, p.2.1), (d * p.1.1 + p.1.2, p.1.1))
  | a :: b :: t =>
    let p := evalWordNat (b :: t)
    ((a * p.2.1 + p.2.2, p.2.1), (a * p.1.1 + p.1.2, p.1.1))

lemma minTailNat_eq_minTailRat (d : ℕ) :
    ((minTailNat d).1.1 : ℚ) / (minTailNat d).1.2 = (minTailRat d).1 ∧
    ((minTailNat d).2.1 : ℚ) / (minTailNat d).2.2 = (minTailRat d).2 ∧
    0 < (minTailNat d).1.1 ∧ 0 < (minTailNat d).1.2 ∧
    0 < (minTailNat d).2.1 ∧ 0 < (minTailNat d).2.2 := by
  rcases d with _ | _ | _ | _ | _ | k <;>
    simp [minTailNat, minTailRat, mNat, MNat, mRat, MRat]

lemma evalWordNat_eq_evalWordRat {u : List ℕ} (hu : u ≠ []) (hpos : ∀ x ∈ u, 1 ≤ x ∧ x ≤ 4) :
    ((evalWordNat u).1.1 : ℚ) / (evalWordNat u).1.2 = (evalWordRat u).1 ∧
    ((evalWordNat u).2.1 : ℚ) / (evalWordNat u).2.2 = (evalWordRat u).2 ∧
    0 < (evalWordNat u).1.1 ∧ 0 < (evalWordNat u).1.2 ∧
    0 < (evalWordNat u).2.1 ∧ 0 < (evalWordNat u).2.2 := by
  induction u with
  | nil => exact absurd rfl hu
  | cons a t ih =>
    cases t with
    | nil =>
      have hm := minTailNat_eq_minTailRat a
      have ha1 : 0 < a := (hpos a (by simp)).1
      simp only [evalWordNat, evalWordRat]
      have h1 : (a : ℚ) + ((minTailRat a).2)⁻¹ =
          ((a * (minTailNat a).2.1 + (minTailNat a).2.2 : ℕ) : ℚ) / (minTailNat a).2.1 := by
        rw [← hm.2.1]
        have h21 : ((minTailNat a).2.1 : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm.2.2.2.2.1
        field_simp
        push_cast
        ring
      have h2 : (a : ℚ) + ((minTailRat a).1)⁻¹ =
          ((a * (minTailNat a).1.1 + (minTailNat a).1.2 : ℕ) : ℚ) / (minTailNat a).1.1 := by
        rw [← hm.1]
        have h11 : ((minTailNat a).1.1 : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm.2.2.1
        field_simp
        push_cast
        ring
      refine ⟨h1.symm, h2.symm, ?_, hm.2.2.2.2.1, ?_, hm.2.2.1⟩ <;> nlinarith [hm.2.2.1, hm.2.2.2.2.1]
    | cons b s =>
      have hbs : b :: s ≠ [] := List.cons_ne_nil b s
      have ih' := ih hbs (fun x hx => hpos x (List.mem_cons_of_mem a hx))
      have ha1 : 0 < a := (hpos a (by simp)).1
      simp only [evalWordNat, evalWordRat]
      have h1 : (a : ℚ) + ((evalWordRat (b :: s)).2)⁻¹ =
          ((a * (evalWordNat (b :: s)).2.1 + (evalWordNat (b :: s)).2.2 : ℕ) : ℚ) /
            (evalWordNat (b :: s)).2.1 := by
        rw [← ih'.2.1]
        have h21 : ((evalWordNat (b :: s)).2.1 : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ih'.2.2.2.2.1
        field_simp
        push_cast
        ring
      have h2 : (a : ℚ) + ((evalWordRat (b :: s)).1)⁻¹ =
          ((a * (evalWordNat (b :: s)).1.1 + (evalWordNat (b :: s)).1.2 : ℕ) : ℚ) /
            (evalWordNat (b :: s)).1.1 := by
        rw [← ih'.1]
        have h11 : ((evalWordNat (b :: s)).1.1 : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ih'.2.2.1
        field_simp
        push_cast
        ring
      refine ⟨h1.symm, h2.symm, ?_, ih'.2.2.2.2.1, ?_, ih'.2.2.1⟩ <;> nlinarith [ih'.2.2.1, ih'.2.2.2.2.1]

/-! ## Section 2: Finite-Search Survival Checker & Pure-Kernel Certificate -/

/-- Allowed extension digits for `d ∈ {1, 2, 3, 4}`. -/
def allowedDigits : ℕ → List ℕ
  | 1 => [1, 2, 3, 4]
  | 2 => [1, 2]
  | 3 => [1]
  | 4 => [1]
  | _ => []

/-- `evalLeftNat w p` computes the `Nat × Nat` interval for `(w.take (p + 1)).reverse`. -/
def evalLeftNat (w : List ℕ) (p : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  evalWordNat ((w.take (p + 1)).reverse)

/-- `evalRightNat w p` computes the `Nat × Nat` interval for `w.drop (p + 1)` (or `minTailNat` at end). -/
def evalRightNat (w : List ℕ) (p : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let tail := w.drop (p + 1)
  if tail.isEmpty then minTailNat (w.getLastD 1) else evalWordNat tail

/-- Check whether `w` of even length `2r` survives `[Lnum / Lden, Rnum / Rden]` (`L < λ̄₀`, `∀ p, λ̲_p < R`). -/
def doesWordSurvive (Lnum Lden Rnum Rden : ℕ) (w : List ℕ) : Bool :=
  let p0 := w.length / 2 - 1
  let l0 := (evalLeftNat w p0).2
  let r0 := (evalRightNat w p0).2
  if l0.1 * r0.1 * Lden ≤ Lnum * l0.2 * r0.2 then false
  else
    (List.range w.length).all fun p =>
      let lp := (evalLeftNat w p).1
      let rp := (evalRightNat w p).1
      lp.1 * rp.1 * Rden < Rnum * lp.2 * rp.2

/-- Expand surviving words of length `2k` to length `2(k + 1)`. -/
def expandWords (ws : List (List ℕ)) : List (List ℕ) :=
  ws.flatMap fun w =>
    (allowedDigits (w.headD 0)).flatMap fun ld =>
      (allowedDigits (w.getLastD 0)).map fun rd =>
        ld :: (w ++ [rd])

/-- Initial surviving-candidate list of length `2`. -/
def initWords : List (List ℕ) :=
  [1, 2, 3, 4].flatMap fun a =>
    (allowedDigits a).map fun b => [a, b]

/-- Iterative BFS: runs up to `steps` rounds; returns `true` iff `S_k = ∅` for some `1 ≤ k ≤ steps`. -/
def checkNoSurvivorsAux (Lnum Lden Rnum Rden : ℕ) : ℕ → List (List ℕ) → Bool
  | 0, _ => false
  | steps + 1, cands =>
    let surv := cands.filter (doesWordSurvive Lnum Lden Rnum Rden)
    if surv.isEmpty then true
    else checkNoSurvivorsAux Lnum Lden Rnum Rden steps (expandWords surv)

def checkNoSurvivors (Lnum Lden Rnum Rden steps : ℕ) : Bool :=
  checkNoSurvivorsAux Lnum Lden Rnum Rden steps initWords

/-- **Kernel Certificate**: `S_9 = ∅` for `(6008 / 1000, 6011 / 1000)`. -/
theorem noSurvivors_6008_6011 :
    checkNoSurvivors 6008 1000 6011 1000 9 = true := by
  decide

/-! ## Section 3: Soundness of `checkNoSurvivors` and Empty Gap Theorem -/

lemma allowedDigits_mem_iff {a b : ℕ} (ha1 : 1 ≤ a) (ha4 : a ≤ 4) :
    b ∈ allowedDigits a ↔ AdmissiblePair a b := by
  interval_cases a <;> (simp [allowedDigits, AdmissiblePair]; try omega)

lemma evalLeftNat_eq_evalWordRat {w : List ℕ} {p : ℕ} (hp : p < w.length)
    (hpos : ∀ x ∈ w, 1 ≤ x ∧ x ≤ 4) :
    ((evalLeftNat w p).1.1 : ℚ) / (evalLeftNat w p).1.2 =
      (evalWordRat ((w.take (p + 1)).reverse)).1 ∧
    ((evalLeftNat w p).2.1 : ℚ) / (evalLeftNat w p).2.2 =
      (evalWordRat ((w.take (p + 1)).reverse)).2 ∧
    0 < (evalLeftNat w p).1.2 ∧ 0 < (evalLeftNat w p).2.2 := by
  have hne : (w.take (p + 1)).reverse ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, List.length_reverse, List.length_take]
    omega
  have hmem : ∀ x ∈ (w.take (p + 1)).reverse, 1 ≤ x ∧ x ≤ 4 := by
    intro x hx
    rw [List.mem_reverse] at hx
    exact hpos x (List.mem_of_mem_take hx)
  have h := evalWordNat_eq_evalWordRat hne hmem
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

lemma evalRightNat_eq_evalWordRat {w : List ℕ} {p : ℕ} (_hp : p < w.length)
    (hpos : ∀ x ∈ w, 1 ≤ x ∧ x ≤ 4) :
    (if (w.drop (p + 1)).isEmpty then
      ((evalRightNat w p).1.1 : ℚ) / (evalRightNat w p).1.2 = (minTailRat (w.getLastD 1)).1 ∧
      ((evalRightNat w p).2.1 : ℚ) / (evalRightNat w p).2.2 = (minTailRat (w.getLastD 1)).2
    else
      ((evalRightNat w p).1.1 : ℚ) / (evalRightNat w p).1.2 = (evalWordRat (w.drop (p + 1))).1 ∧
      ((evalRightNat w p).2.1 : ℚ) / (evalRightNat w p).2.2 = (evalWordRat (w.drop (p + 1))).2) ∧
    0 < (evalRightNat w p).1.2 ∧ 0 < (evalRightNat w p).2.2 := by
  simp only [evalRightNat]
  split_ifs with he
  · have hm := minTailNat_eq_minTailRat (w.getLastD 1)
    exact ⟨⟨hm.1, hm.2.1⟩, hm.2.2.2.1, hm.2.2.2.2.2⟩
  · have hne : w.drop (p + 1) ≠ [] := by
      intro h0; simp [h0] at he
    have hmem : ∀ x ∈ w.drop (p + 1), 1 ≤ x ∧ x ≤ 4 :=
      fun x hx => hpos x (List.mem_of_mem_drop hx)
    have h := evalWordNat_eq_evalWordRat hne hmem
    exact ⟨⟨h.1, h.2.1⟩, h.2.2.2.1, h.2.2.2.2.2⟩

/-- Real survival predicate for a word `w` of even length `2r` on `(L, R)`. -/
def WordSurvivesReal (L R : ℝ) (w : List ℕ) : Prop :=
  let p0 := w.length / 2 - 1
  L < ((evalWordRat ((w.take (p0 + 1)).reverse)).2 : ℝ) *
      (if (w.drop (p0 + 1)).isEmpty then ((minTailRat (w.getLastD 1)).2 : ℝ)
       else ((evalWordRat (w.drop (p0 + 1))).2 : ℝ)) ∧
  ∀ p < w.length,
    ((evalWordRat ((w.take (p + 1)).reverse)).1 : ℝ) *
      (if (w.drop (p + 1)).isEmpty then ((minTailRat (w.getLastD 1)).1 : ℝ)
       else ((evalWordRat (w.drop (p + 1))).1 : ℝ)) < R

lemma doesWordSurvive_of_wordSurvivesReal {Lnum Lden Rnum Rden : ℕ}
    (hLden : 0 < Lden) (hRden : 0 < Rden)
    {w : List ℕ} (hw : 2 ≤ w.length) (hpos : ∀ x ∈ w, 1 ≤ x ∧ x ≤ 4)
    (hsurv : WordSurvivesReal ((Lnum : ℝ) / Lden) ((Rnum : ℝ) / Rden) w) :
    doesWordSurvive Lnum Lden Rnum Rden w = true := by
  have hp0 : w.length / 2 - 1 < w.length := by omega
  have hL := evalLeftNat_eq_evalWordRat hp0 hpos
  have hR := evalRightNat_eq_evalWordRat hp0 hpos
  have h0 := hsurv.1
  simp only [doesWordSurvive]
  have hnot_le : ¬ ((evalLeftNat w (w.length / 2 - 1)).2.1 *
      (evalRightNat w (w.length / 2 - 1)).2.1 * Lden ≤
      Lnum * (evalLeftNat w (w.length / 2 - 1)).2.2 *
      (evalRightNat w (w.length / 2 - 1)).2.2) := by
    intro hle
    have hleR : (((evalLeftNat w (w.length / 2 - 1)).2.1 : ℝ) *
        ((evalRightNat w (w.length / 2 - 1)).2.1 : ℝ)) * (Lden : ℝ) ≤
        (Lnum : ℝ) * ((evalLeftNat w (w.length / 2 - 1)).2.2 : ℝ) *
        ((evalRightNat w (w.length / 2 - 1)).2.2 : ℝ) := by
      exact_mod_cast hle
    have hl2 : (0 : ℝ) < ((evalLeftNat w (w.length / 2 - 1)).2.2 : ℝ) := by exact_mod_cast hL.2.2.2
    have hr2 : (0 : ℝ) < ((evalRightNat w (w.length / 2 - 1)).2.2 : ℝ) := by exact_mod_cast hR.2.2
    have hLd : (0 : ℝ) < (Lden : ℝ) := by exact_mod_cast hLden
    have hdiv : (((evalLeftNat w (w.length / 2 - 1)).2.1 : ℝ) /
        ((evalLeftNat w (w.length / 2 - 1)).2.2 : ℝ)) *
        (((evalRightNat w (w.length / 2 - 1)).2.1 : ℝ) /
        ((evalRightNat w (w.length / 2 - 1)).2.2 : ℝ)) ≤ (Lnum : ℝ) / (Lden : ℝ) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hl2 hr2) hLd]
      nlinarith
    have hL2R : (((evalLeftNat w (w.length / 2 - 1)).2.1 : ℝ) /
        ((evalLeftNat w (w.length / 2 - 1)).2.2 : ℝ)) =
        ((evalWordRat ((w.take (w.length / 2 - 1 + 1)).reverse)).2 : ℝ) := by
      have hq := congrArg (Rat.cast (K := ℝ)) hL.2.1
      push_cast at hq
      exact hq
    rw [hL2R] at hdiv
    split_ifs at h0 hR with he
    · have hR2R : (((evalRightNat w (w.length / 2 - 1)).2.1 : ℝ) /
          ((evalRightNat w (w.length / 2 - 1)).2.2 : ℝ)) =
          ((minTailRat (w.getLastD 1)).2 : ℝ) := by
        have hq := congrArg (Rat.cast (K := ℝ)) hR.1.2
        push_cast at hq
        exact hq
      rw [hR2R] at hdiv
      linarith
    · have hR2R : (((evalRightNat w (w.length / 2 - 1)).2.1 : ℝ) /
          ((evalRightNat w (w.length / 2 - 1)).2.2 : ℝ)) =
          ((evalWordRat (w.drop (w.length / 2 - 1 + 1))).2 : ℝ) := by
        have hq := congrArg (Rat.cast (K := ℝ)) hR.1.2
        push_cast at hq
        exact hq
      rw [hR2R] at hdiv
      linarith
  simp only [hnot_le, ↓reduceIte, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro p hp
  have hLp := evalLeftNat_eq_evalWordRat hp hpos
  have hRp := evalRightNat_eq_evalWordRat hp hpos
  have hp_lt := hsurv.2 p hp
  have hl1 : (0 : ℝ) < ((evalLeftNat w p).1.2 : ℝ) := by exact_mod_cast hLp.2.2.1
  have hr1 : (0 : ℝ) < ((evalRightNat w p).1.2 : ℝ) := by exact_mod_cast hRp.2.1
  have hRd : (0 : ℝ) < (Rden : ℝ) := by exact_mod_cast hRden
  have hL1R : (((evalLeftNat w p).1.1 : ℝ) / ((evalLeftNat w p).1.2 : ℝ)) =
      ((evalWordRat ((w.take (p + 1)).reverse)).1 : ℝ) := by
    have hq := congrArg (Rat.cast (K := ℝ)) hLp.1
    push_cast at hq
    exact hq
  have hltR : (((evalLeftNat w p).1.1 : ℝ) / ((evalLeftNat w p).1.2 : ℝ)) *
      (((evalRightNat w p).1.1 : ℝ) / ((evalRightNat w p).1.2 : ℝ)) < (Rnum : ℝ) / (Rden : ℝ) := by
    rw [hL1R]
    split_ifs at hp_lt hRp with he
    · have hR1R : (((evalRightNat w p).1.1 : ℝ) / ((evalRightNat w p).1.2 : ℝ)) =
          ((minTailRat (w.getLastD 1)).1 : ℝ) := by
        have hq := congrArg (Rat.cast (K := ℝ)) hRp.1.1
        push_cast at hq
        exact hq
      rw [hR1R]; exact hp_lt
    · have hR1R : (((evalRightNat w p).1.1 : ℝ) / ((evalRightNat w p).1.2 : ℝ)) =
          ((evalWordRat (w.drop (p + 1))).1 : ℝ) := by
        have hq := congrArg (Rat.cast (K := ℝ)) hRp.1.1
        push_cast at hq
        exact hq
      rw [hR1R]; exact hp_lt
  rw [div_mul_div_comm, div_lt_div_iff₀ (mul_pos hl1 hr1) hRd] at hltR
  have hltNat : ((evalLeftNat w p).1.1 * (evalRightNat w p).1.1 * Rden : ℝ) <
      (Rnum * (evalLeftNat w p).1.2 * (evalRightNat w p).1.2 : ℝ) := by linarith
  exact_mod_cast hltNat

/-- If a sequence of words `w : ℕ → List ℕ` satisfies `w 0 ∈ cands`, `doesWordSurvive (w k) = true`,
and `w (k + 1) ∈ expandWords [w k]` for all `k < steps`, then `checkNoSurvivorsAux ... steps cands = false`. -/
lemma checkNoSurvivorsAux_eq_false_of_chain {Lnum Lden Rnum Rden : ℕ}
    (steps : ℕ) (cands : List (List ℕ)) (w : ℕ → List ℕ)
    (hw0 : w 0 ∈ cands)
    (hsurv : ∀ k < steps, doesWordSurvive Lnum Lden Rnum Rden (w k) = true)
    (hexp : ∀ k < steps, w (k + 1) ∈ expandWords [w k]) :
    checkNoSurvivorsAux Lnum Lden Rnum Rden steps cands = false := by
  induction steps generalizing cands w with
  | zero => rfl
  | succ steps ih =>
    simp only [checkNoSurvivorsAux]
    have hmem_surv : w 0 ∈ cands.filter (doesWordSurvive Lnum Lden Rnum Rden) :=
      List.mem_filter.mpr ⟨hw0, hsurv 0 (Nat.zero_lt_succ steps)⟩
    have hnot_empty : (cands.filter (doesWordSurvive Lnum Lden Rnum Rden)).isEmpty = false := by
      rw [← Bool.not_eq_true, List.isEmpty_iff]
      exact List.ne_nil_of_mem hmem_surv
    rw [hnot_empty]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply ih (expandWords (cands.filter (doesWordSurvive Lnum Lden Rnum Rden))) (fun k => w (k + 1))
    · have hexp0 := hexp 0 (Nat.zero_lt_succ steps)
      simp only [expandWords, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hexp0 ⊢
      exact List.mem_flatMap.mpr ⟨w 0, hmem_surv, hexp0⟩
    · intro k hk
      exact hsurv (k + 1) (Nat.succ_lt_succ hk)
    · intro k hk
      exact hexp (k + 1) (Nat.succ_lt_succ hk)

/-- Helper: extracting a subsequence index `n ≥ M` with `dirichletTerm α n > L` when
`dirichletValue α = (d : EReal)` and `L < d`. -/
lemma exists_dirichletTerm_gt_of_limsup_eq {α : ℝ} {d L : ℝ}
    (hd : dirichletValue α = (d : EReal)) (hL : L < d) (M : ℕ) :
    ∃ n ≥ M, L < dirichletTerm α n := by
  have hfreq : ∃ᶠ n in Filter.atTop, (L : EReal) < (dirichletTerm α n : EReal) := by
    have hlt : (L : EReal) < Filter.limsup (fun n => (dirichletTerm α n : EReal)) Filter.atTop := by
      change (L : EReal) < dirichletValue α
      rw [hd]
      exact EReal.coe_lt_coe_iff.mpr hL
    exact Filter.frequently_lt_of_lt_limsup
      (Filter.isCoboundedUnder_le_of_le Filter.atTop (x := (⊥ : EReal)) (fun _ => bot_le)) hlt
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨n, hnM, hnL⟩ := hfreq M
  exact ⟨n, hnM, EReal.coe_lt_coe_iff.mp hnL⟩

/-- Window word `wordWindow α n k := [a_{n-k+1}, ..., a_{n+k}]` of length `2k`. -/
noncomputable def wordWindow (α : ℝ) (n k : ℕ) : List ℕ :=
  (List.range (2 * k)).map fun i => cfDigit α (n - k + 1 + i)

lemma wordWindow_length (α : ℝ) (n k : ℕ) : (wordWindow α n k).length = 2 * k := by
  simp [wordWindow]

lemma wordWindow_succ {α : ℝ} {n k : ℕ} (hk : k + 1 ≤ n) :
    wordWindow α n (k + 1) =
      cfDigit α (n - k) :: (wordWindow α n k ++ [cfDigit α (n + k + 1)]) := by
  apply List.ext_getElem
  · simp [wordWindow]
    omega
  · intro i hi1 hi2
    simp only [wordWindow] at hi1 hi2 ⊢
    rcases i with _ | i
    · simp only [List.getElem_map, List.getElem_range, List.getElem_cons_zero]
      congr 1; omega
    · simp only [List.getElem_cons_succ]
      by_cases hi : i < 2 * k
      · rw [List.getElem_append_left (by simp [hi])]
        simp only [List.getElem_map, List.getElem_range]
        congr 1; omega
      · have hi_eq : i = 2 * k := by simp at hi1; omega
        subst hi_eq
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_singleton,
          List.getElem_map, List.getElem_range]
        congr 1; omega

lemma admissiblePair_symm {a b : ℕ} (h : AdmissiblePair a b) : AdmissiblePair b a := by
  rcases h with ⟨rfl, hb1, hb4⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · interval_cases b <;> simp [AdmissiblePair]
  · simp [AdmissiblePair]
  · simp [AdmissiblePair]
  · simp [AdmissiblePair]
  · simp [AdmissiblePair]

lemma adjChain_of_map {g : ℕ → ℕ} {len : ℕ}
    (hadm : ∀ i, i + 1 < len → AdmissiblePair (g i) (g (i + 1))) :
    AdjChain ((List.range len).map g) := by
  induction len generalizing g with
  | zero => simp [AdjChain]
  | succ len ih =>
    cases len with
    | zero => simp [AdjChain]
    | succ len' =>
      have h1 : (List.range (len' + 2)).map g =
          g 0 :: g 1 :: ((List.range len').map fun i => g (i + 2)) := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          rcases i with _ | _ | i
          · simp
          · simp
          · simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      rw [h1]
      refine ⟨hadm 0 (by omega), ?_⟩
      have hsub := ih (g := fun i => g (i + 1)) (fun i hi => hadm (i + 1) (by omega))
      have h2 : (List.range (len' + 1)).map (fun i => g (i + 1)) =
          g 1 :: ((List.range len').map fun i => g (i + 2)) := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          rcases i with _ | i
          · simp
          · simp [Nat.add_assoc]
      rwa [← h2]

lemma adjChain_of_range_rev {f : ℕ → ℕ} {start len : ℕ}
    (hadm : ∀ i, i + 1 < len → AdmissiblePair (f (start + i + 1)) (f (start + i))) :
    AdjChain ((List.range len).reverse.map fun i => f (start + i)) := by
  have hrev : (List.range len).reverse.map (fun i => f (start + i)) =
      (List.range len).map (fun i => f (start + (len - 1 - i))) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_map, List.length_reverse, List.length_range] at hi1 hi2
      simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
  rw [hrev]
  apply adjChain_of_map
  intro i hi
  have h := hadm (len - 2 - i) (by omega)
  have ha : start + (len - 2 - i) + 1 = start + (len - 1 - i) := by omega
  have hb : start + (len - 2 - i) = start + (len - 1 - (i + 1)) := by omega
  rwa [← ha, ← hb]

lemma one_le_evalFinCF_of_pos {u : List ℕ} (hu : u ≠ []) (hpos : ∀ a ∈ u, 1 ≤ a) :
    (1 : ℝ) ≤ (evalFinCF u : ℝ) := by
  induction u with
  | nil => exact absurd rfl hu
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [evalFinCF]
      exact_mod_cast hpos a (by simp)
    | cons b s =>
      have hbs : b :: s ≠ [] := List.cons_ne_nil b s
      have ih' := ih hbs (fun x hx => hpos x (List.mem_cons_of_mem a hx))
      rw [evalFinCF_cons_ne_nil a hbs]
      push_cast
      have ha : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hpos a (by simp)
      have hinv : 0 ≤ (evalFinCF (b :: s) : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
      linarith

lemma list_range_reverse_map_split (f : ℕ → ℕ) {m r : ℕ} (hr : r ≤ m) :
    (List.range m).reverse.map f =
      ((List.range r).reverse.map fun j => f (m - r + j)) ++
      ((List.range (m - r)).reverse.map f) := by
  have hsplit : List.range m = List.range (m - r) ++ (List.range r).map (fun j => (m - r) + j) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.length_range] at hi1
      by_cases hi : i < m - r
      · rw [List.getElem_append_left (by simp [hi])]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_range, List.getElem_map, List.getElem_range]
        omega
  rw [hsplit, List.reverse_append, List.map_append, List.map_reverse, List.map_map]
  simp only [Function.comp_def, List.map_reverse]

lemma gaussIter_eq_evalCFWithTail_range {α : ℝ} (hα : Irrational α) (m len : ℕ) :
    gaussIter α (m + 1) =
      evalCFWithTail ((List.range len).map fun i => cfDigit α (m + 1 + i))
        (gaussIter α (m + 1 + len)) := by
  induction len generalizing m with
  | zero => simp [evalCFWithTail]
  | succ len ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, Function.comp_def, evalCFWithTail]
    rw [gaussIter_succ_eq hα m]
    congr 1
    congr 1
    have h1 : (List.range len).map (fun x => cfDigit α (m + 1 + (x + 1))) =
        (List.range len).map (fun i => cfDigit α (m + 1 + 1 + i)) := by
      apply List.map_congr_left
      intro i _; congr 1; omega
    rw [h1]
    have ih' := ih (m + 1)
    have hsum : m + 1 + 1 + len = m + 1 + (len + 1) := by omega
    rwa [hsum] at ih'

lemma getLastD_eq_getLast_of_ne_nil {l : List ℕ} (d : ℕ) (h : l ≠ []) :
    l.getLastD d = l.getLast h := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => simp [List.getLastD]

/-- For any window `w = [cfDigit α start, ..., cfDigit α (start + len - 1)]` with `start ≥ N₀ + 35`
and any `p < len`, `dirichletTerm α (start + p)` lies inside the rational interval of `w` at `p`. -/
lemma dirichletTerm_mem_wordInterval {α : ℝ} (hα : Irrational α) {N₀ start len p : ℕ}
    (hN₀ : ∀ m, N₀ ≤ m → cfDigit α m ≤ 4 ∧ dirichletTerm α m < 6049 / 1000)
    (hstart : N₀ + 35 ≤ start) (hp : p < len)
    (hadm_all : ∀ m, N₀ + 2 ≤ m → AdmissiblePair (cfDigit α m) (cfDigit α (m + 1))) :
    let w := (List.range len).map fun i => cfDigit α (start + i)
    ((evalWordRat ((w.take (p + 1)).reverse)).1 : ℝ) *
      (if (w.drop (p + 1)).isEmpty then ((minTailRat (w.getLastD 1)).1 : ℝ)
       else ((evalWordRat (w.drop (p + 1))).1 : ℝ)) ≤ dirichletTerm α (start + p) ∧
    dirichletTerm α (start + p) ≤
    ((evalWordRat ((w.take (p + 1)).reverse)).2 : ℝ) *
      (if (w.drop (p + 1)).isEmpty then ((minTailRat (w.getLastD 1)).2 : ℝ)
       else ((evalWordRat (w.drop (p + 1))).2 : ℝ)) := by
  intro w
  have hdig : ∀ m, N₀ + 1 ≤ m → 1 ≤ cfDigit α m ∧ cfDigit α m ≤ 4 := by
    intro m hm
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    refine ⟨?_, (hN₀ m (by omega)).1⟩
    rw [hm', Nat.succ_eq_add_one]
    exact one_le_cfDigit_succ hα m'
  have hw_pos : ∀ x ∈ w, 1 ≤ x ∧ x ≤ 4 := by
    intro x hx
    simp only [w, List.mem_map, List.mem_range] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact hdig (start + i) (by omega)
  -- Left factor: `(cfBack α (start + p) : ℝ)`
  have htake_eq : (w.take (p + 1)).reverse =
      (List.range (p + 1)).reverse.map fun j => cfDigit α (start + j) := by
    have htake : w.take (p + 1) = (List.range (p + 1)).map fun j => cfDigit α (start + j) := by
      simp only [w, ← List.map_take, List.take_range, Nat.min_eq_left (by omega : p + 1 ≤ len)]
    rw [htake, List.map_reverse]
  have hL_ne : (w.take (p + 1)).reverse ≠ [] := by
    rw [htake_eq, ← List.length_pos_iff_ne_nil, List.length_map, List.length_reverse, List.length_range]
    omega
  have hL_last : (w.take (p + 1)).reverse.getLast hL_ne = cfDigit α start := by
    have h1 : (w.take (p + 1)).reverse =
        ((List.range p).reverse.map fun j => cfDigit α (start + 1 + j)) ++ [cfDigit α start] := by
      rw [htake_eq]
      have := list_range_reverse_map_split (fun j => cfDigit α (start + j)) (m := p + 1) (r := p) (by omega)
      simp only [Nat.add_sub_cancel_left] at this
      rw [this]
      congr 1
      apply List.map_congr_left
      intro j _
      congr 1; omega
    simp only [h1, List.getLast_append_singleton]
  have hcfBack_split : (cfBack α (start + p) : ℝ) =
      evalCFWithTail ((w.take (p + 1)).reverse)
        (evalCFWithTail ((List.range 31).reverse.map fun j => cfDigit α (start - 31 + j))
          (evalFinCF ((List.range (start - 32)).reverse.map fun j => cfDigit α (j + 1)) : ℝ)) := by
    simp only [cfBack]
    have hsp : p + 1 ≤ start + p := by omega
    have h1 := list_range_reverse_map_split (fun j => cfDigit α (j + 1)) (m := start + p) (r := p + 1) hsp
    have h1' : (List.range (p + 1)).reverse.map (fun j => cfDigit α (start + p - (p + 1) + j + 1)) =
        (w.take (p + 1)).reverse := by
      rw [htake_eq]
      apply List.map_congr_left
      intro j _
      have : start + p - (p + 1) + j + 1 = start + j := by omega
      rw [this]
    have hs1 : start + p - (p + 1) = start - 1 := by omega
    rw [h1, h1', hs1]
    have h2 := list_range_reverse_map_split (fun j => cfDigit α (j + 1)) (m := start - 1) (r := 31) (by omega)
    have h2' : (List.range 31).reverse.map (fun j => cfDigit α (start - 1 - 31 + j + 1)) =
        (List.range 31).reverse.map (fun j => cfDigit α (start - 31 + j)) := by
      apply List.map_congr_left
      intro j _
      have : start - 1 - 31 + j + 1 = start - 31 + j := by omega
      rw [this]
    have hs32 : start - 1 - 31 = start - 32 := by omega
    rw [h2, h2', hs32]
    have hrest_ne : (List.range (start - 32)).reverse.map (fun j => cfDigit α (j + 1)) ≠ [] := by
      rw [← List.length_pos_iff_ne_nil, List.length_map, List.length_reverse, List.length_range]
      omega
    have hpref_ne : ((List.range 31).reverse.map fun j => cfDigit α (start - 31 + j)) ++
        ((List.range (start - 32)).reverse.map fun j => cfDigit α (j + 1)) ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ hrest_ne
    rw [evalFinCF_append_eq_evalCFWithTail _ hpref_ne,
      evalFinCF_append_eq_evalCFWithTail _ hrest_ne]
  have hrest_bounds : (1 : ℝ) ≤ (evalFinCF ((List.range (start - 32)).reverse.map fun j => cfDigit α (j + 1)) : ℝ) ∧
      (evalFinCF ((List.range (start - 32)).reverse.map fun j => cfDigit α (j + 1)) : ℝ) ≤ 5 := by
    have hsplit_head := list_range_reverse_map_split (fun j => cfDigit α (j + 1))
      (m := start - 32) (r := 1) (by omega)
    have hhead : (List.range 1).reverse.map (fun j => cfDigit α (start - 32 - 1 + j + 1)) =
        [cfDigit α (start - 32)] := by
      simp only [List.range_one, List.reverse_singleton, List.map_singleton]
      have : start - 32 - 1 + 0 + 1 = start - 32 := by omega
      rw [this]
    rw [hsplit_head, hhead, List.singleton_append]
    have ha_le : cfDigit α (start - 32) ≤ 4 := (hdig (start - 32) (by omega)).2
    have ha_ge : 1 ≤ cfDigit α (start - 32) := (hdig (start - 32) (by omega)).1
    cases htail : (List.range (start - 32 - 1)).reverse.map (fun j => cfDigit α (j + 1)) with
    | nil =>
      simp only [evalFinCF]
      constructor
      · exact_mod_cast ha_ge
      · exact_mod_cast (by omega : cfDigit α (start - 32) ≤ 5)
    | cons b s =>
      have hpos_tail : ∀ x ∈ b :: s, 1 ≤ x := by
        intro x hx
        rw [← htail] at hx
        simp only [List.mem_map, List.mem_reverse, List.mem_range] at hx
        obtain ⟨j, _, rfl⟩ := hx
        exact one_le_cfDigit_succ hα j
      have h1 : (1 : ℝ) ≤ (evalFinCF (b :: s) : ℝ) :=
        one_le_evalFinCF_of_pos (List.cons_ne_nil b s) hpos_tail
      rw [evalFinCF_cons_ne_nil _ (List.cons_ne_nil b s)]
      push_cast
      have hinv1 : 0 ≤ (evalFinCF (b :: s) : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
      have hinv2 : (evalFinCF (b :: s) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      have ha_geR : (1 : ℝ) ≤ (cfDigit α (start - 32) : ℝ) := by exact_mod_cast ha_ge
      have ha_leR : (cfDigit α (start - 32) : ℝ) ≤ 4 := by exact_mod_cast ha_le
      constructor <;> linarith
  have hprefL_eq : (List.range 31).reverse.map (fun j => cfDigit α (start - 31 + j)) =
      cfDigit α (start - 1) :: ((List.range 30).reverse.map fun j => cfDigit α (start - 31 + j)) := by
    have hsplit := list_range_reverse_map_split (fun j => cfDigit α (start - 31 + j)) (m := 31) (r := 1) (by omega)
    rw [hsplit]
    simp only [List.range_one, List.reverse_singleton, List.map_singleton, List.singleton_append]
    have : start - 31 + (31 - 1 + 0) = start - 1 := by omega
    rw [this]
  have hprefL_mem : (mRat (cfDigit α (start - 1)) : ℝ) ≤
        evalCFWithTail ((List.range 31).reverse.map fun j => cfDigit α (start - 31 + j))
          (evalFinCF ((List.range (start - 32)).reverse.map fun j => cfDigit α (j + 1)) : ℝ) ∧
      evalCFWithTail ((List.range 31).reverse.map fun j => cfDigit α (start - 31 + j))
        (evalFinCF ((List.range (start - 32)).reverse.map fun j => cfDigit α (j + 1)) : ℝ) ≤
        (MRat (cfDigit α (start - 1)) : ℝ) := by
    rw [hprefL_eq]
    apply evalCFWithTail_mem_mRat_MRat_of_prefix30
    · simp
    · intro x hx
      rw [← hprefL_eq] at hx
      simp only [List.mem_map, List.mem_reverse, List.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      exact hdig (start - 31 + j) (by omega)
    · rw [← hprefL_eq]
      apply adjChain_of_range_rev
      intro i hi
      exact admissiblePair_symm (hadm_all (start - 31 + i) (by omega))
    · exact hrest_bounds.1
    · exact hrest_bounds.2
  have hadmL : AdmissiblePair (cfDigit α start) (cfDigit α (start - 1)) := by
    have := hadm_all (start - 1) (by omega)
    have hs : start - 1 + 1 = start := by omega
    rw [hs] at this
    exact admissiblePair_symm this
  have hminL := minTailRat_mem_of_admissible (hdig start (by omega)).1 (hdig start (by omega)).2 hadmL
  have hL_bounds : ((evalWordRat ((w.take (p + 1)).reverse)).1 : ℝ) ≤ (cfBack α (start + p) : ℝ) ∧
      (cfBack α (start + p) : ℝ) ≤ ((evalWordRat ((w.take (p + 1)).reverse)).2 : ℝ) := by
    rw [hcfBack_split]
    apply evalCFWithTail_mem_evalWordRat hL_ne
    · intro x hx
      rw [List.mem_reverse] at hx
      exact hw_pos x (List.mem_of_mem_take hx)
    · rw [hL_last]
      have : ((minTailRat (cfDigit α start)).1 : ℝ) ≤ (mRat (cfDigit α (start - 1)) : ℝ) := by
        exact_mod_cast hminL.1
      linarith [hprefL_mem.1]
    · rw [hL_last]
      have : (MRat (cfDigit α (start - 1)) : ℝ) ≤ ((minTailRat (cfDigit α start)).2 : ℝ) := by
        exact_mod_cast hminL.2
      linarith [hprefL_mem.2]
  -- Right factor: `gaussIter α (start + p + 1)`
  have htailR_mem : (mRat (cfDigit α (start + len)) : ℝ) ≤
        evalCFWithTail ((List.range 31).map fun i => cfDigit α (start + len + i))
          (gaussIter α (start + len + 31)) ∧
      evalCFWithTail ((List.range 31).map fun i => cfDigit α (start + len + i))
        (gaussIter α (start + len + 31)) ≤ (MRat (cfDigit α (start + len)) : ℝ) := by
    have h31_eq : (List.range 31).map (fun i => cfDigit α (start + len + i)) =
        cfDigit α (start + len) :: ((List.range 30).map fun i => cfDigit α (start + len + 1 + i)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero, Function.comp_def, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro a _
      congr 1; omega
    rw [h31_eq]
    apply evalCFWithTail_mem_mRat_MRat_of_prefix30
    · simp
    · intro x hx
      rw [← h31_eq] at hx
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨i, _, rfl⟩ := hx
      exact hdig (start + len + i) (by omega)
    · rw [← h31_eq]
      apply adjChain_of_map
      intro i hi
      have h := hadm_all (start + len + i) (by omega)
      have hs : start + len + (i + 1) = start + len + i + 1 := by omega
      rwa [hs]
    · have hgt : start + len + 31 = (start + len + 30) + 1 := by omega
      rw [hgt]
      exact le_of_lt (one_lt_gaussIter_succ hα (start + len + 30))
    · have hgt : start + len + 31 = (start + len + 30) + 1 := by omega
      rw [hgt]
      have hlt := gaussIter_succ_lt_cfDigit_add_one hα (start + len + 30)
      have hd4 : (cfDigit α (start + len + 31) : ℝ) ≤ 4 := by
        exact_mod_cast (hdig (start + len + 31) (by omega)).2
      linarith
  have hlen1 : 1 ≤ len := by omega
  have hadmR : AdmissiblePair (cfDigit α (start + len - 1)) (cfDigit α (start + len)) := by
    have := hadm_all (start + len - 1) (by omega)
    have hs : start + len - 1 + 1 = start + len := by omega
    rwa [hs] at this
  have hminR := minTailRat_mem_of_admissible
    (hdig (start + len - 1) (by omega)).1 (hdig (start + len - 1) (by omega)).2 hadmR
  have hR_bounds : (if (w.drop (p + 1)).isEmpty then ((minTailRat (w.getLastD 1)).1 : ℝ)
        else ((evalWordRat (w.drop (p + 1))).1 : ℝ)) ≤ gaussIter α (start + p + 1) ∧
      gaussIter α (start + p + 1) ≤
      (if (w.drop (p + 1)).isEmpty then ((minTailRat (w.getLastD 1)).2 : ℝ)
       else ((evalWordRat (w.drop (p + 1))).2 : ℝ)) := by
    by_cases he : (w.drop (p + 1)).isEmpty
    · simp only [he, ↓reduceIte]
      have hp_eq : p + 1 = len := by
        have hlen : (w.drop (p + 1)).length = 0 := List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp he)
        simp only [w, List.length_drop, List.length_map, List.length_range] at hlen
        omega
      have hlastD : w.getLastD 1 = cfDigit α (start + len - 1) := by
        have hw_ne : w ≠ [] := by
          simp only [w, ← List.length_pos_iff_ne_nil, List.length_map, List.length_range]; omega
        rw [getLastD_eq_getLast_of_ne_nil 1 hw_ne]
        simp only [w, List.getLast_eq_getElem, List.length_map, List.length_range,
          List.getElem_map, List.getElem_range]
        congr 1; omega
      rw [hlastD]
      have hgi : gaussIter α (start + p + 1) =
          evalCFWithTail ((List.range 31).map fun i => cfDigit α (start + len + i))
            (gaussIter α (start + len + 31)) := by
        have hg := gaussIter_eq_evalCFWithTail_range hα (start + p) 31
        have hs1 : start + p + 1 = start + len := by omega
        have hs2 : start + p + 1 + 31 = start + len + 31 := by omega
        rw [hs2] at hg
        rw [hg]
        congr 1
        apply List.map_congr_left
        intro i _; congr 1; omega
      rw [hgi]
      have hminR1 : ((minTailRat (cfDigit α (start + len - 1))).1 : ℝ) ≤
          (mRat (cfDigit α (start + len)) : ℝ) := by exact_mod_cast hminR.1
      have hminR2 : (MRat (cfDigit α (start + len)) : ℝ) ≤
          ((minTailRat (cfDigit α (start + len - 1))).2 : ℝ) := by exact_mod_cast hminR.2
      constructor <;> linarith [htailR_mem.1, htailR_mem.2]
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      have hdrop_ne : w.drop (p + 1) ≠ [] := by intro h0; simp [h0] at he
      have hdrop_len : p + 1 < len := by
        have h1 : 0 < (w.drop (p + 1)).length := List.length_pos_of_ne_nil hdrop_ne
        simp only [w, List.length_drop, List.length_map, List.length_range] at h1
        omega
      have hdrop_eq : w.drop (p + 1) =
          (List.range (len - (p + 1))).map fun i => cfDigit α (start + p + 1 + i) := by
        apply List.ext_getElem
        · simp [w]
        · intro i hi1 hi2
          simp only [w, List.getElem_drop, List.getElem_map, List.getElem_range]
          congr 1; omega
      have hdrop_last : (w.drop (p + 1)).getLast hdrop_ne = cfDigit α (start + len - 1) := by
        simp only [List.getLast_eq_getElem, hdrop_eq, List.length_map, List.length_range,
          List.getElem_map, List.getElem_range]
        congr 1; omega
      have hgi : gaussIter α (start + p + 1) =
          evalCFWithTail (w.drop (p + 1))
            (evalCFWithTail ((List.range 31).map fun i => cfDigit α (start + len + i))
              (gaussIter α (start + len + 31))) := by
        have hg := gaussIter_eq_evalCFWithTail_range hα (start + p) (len - (p + 1) + 31)
        have hsplit : (List.range (len - (p + 1) + 31)).map (fun i => cfDigit α (start + p + 1 + i)) =
            w.drop (p + 1) ++ ((List.range 31).map fun i => cfDigit α (start + len + i)) := by
          rw [hdrop_eq, List.range_add, List.map_append, List.map_map]
          congr 1
          apply List.map_congr_left
          intro i _
          simp only [Function.comp_apply]
          congr 1; omega
        have hs : start + p + 1 + (len - (p + 1) + 31) = start + len + 31 := by omega
        rw [hsplit, hs, evalCFWithTail_append] at hg
        exact hg
      rw [hgi]
      apply evalCFWithTail_mem_evalWordRat hdrop_ne
      · intro x hx
        exact hw_pos x (List.mem_of_mem_drop hx)
      · rw [hdrop_last]
        have hminR1 : ((minTailRat (cfDigit α (start + len - 1))).1 : ℝ) ≤
            (mRat (cfDigit α (start + len)) : ℝ) := by exact_mod_cast hminR.1
        linarith [htailR_mem.1]
      · rw [hdrop_last]
        have hminR2 : (MRat (cfDigit α (start + len)) : ℝ) ≤
            ((minTailRat (cfDigit α (start + len - 1))).2 : ℝ) := by exact_mod_cast hminR.2
        linarith [htailR_mem.2]
  -- Multiply the left and right interval bounds
  have hL_pos : (0 : ℝ) ≤ ((evalWordRat ((w.take (p + 1)).reverse)).1 : ℝ) := by
    have h := evalWordRat_pos hL_ne (fun x hx => hw_pos x (List.mem_of_mem_take (List.mem_reverse.mp hx)))
    exact_mod_cast le_trans (by norm_num) h.1
  have hcf_pos : (0 : ℝ) ≤ (cfBack α (start + p) : ℝ) := by
    exact_mod_cast le_trans (by norm_num) (one_le_cfBack hα (by omega : 1 ≤ start + p))
  have hR_pos : (0 : ℝ) ≤ (if (w.drop (p + 1)).isEmpty then ((minTailRat (w.getLastD 1)).1 : ℝ)
      else ((evalWordRat (w.drop (p + 1))).1 : ℝ)) := by
    by_cases he : (w.drop (p + 1)).isEmpty
    · simp only [he, ↓reduceIte]
      have hw_ne : w ≠ [] := by
        simp only [w, ← List.length_pos_iff_ne_nil, List.length_map, List.length_range]; omega
      have hlastD : w.getLastD 1 ∈ w := by
        rw [getLastD_eq_getLast_of_ne_nil 1 hw_ne]
        exact List.getLast_mem hw_ne
      rcases hw_pos (w.getLastD 1) hlastD with ⟨h1, h4⟩
      interval_cases (w.getLastD 1) <;> norm_num [minTailRat, mRat]
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      have hdrop_ne : w.drop (p + 1) ≠ [] := by intro h0; simp [h0] at he
      have h := evalWordRat_pos hdrop_ne (fun x hx => hw_pos x (List.mem_of_mem_drop hx))
      exact_mod_cast le_trans (by norm_num) h.1
  have hgi_pos : (0 : ℝ) ≤ gaussIter α (start + p + 1) :=
    le_of_lt (lt_trans (by norm_num) (one_lt_gaussIter_succ hα (start + p)))
  change _ ≤ (cfBack α (start + p) : ℝ) * gaussIter α (start + p + 1) ∧
    (cfBack α (start + p) : ℝ) * gaussIter α (start + p + 1) ≤ _
  constructor
  · exact mul_le_mul hL_bounds.1 hR_bounds.1 hR_pos hcf_pos
  · exact mul_le_mul hL_bounds.2 hR_bounds.2 hgi_pos (le_trans hcf_pos hL_bounds.2)

/-- **Main Empty Gap Theorem**: `𝒟 ∩ (6.008, 6.011) = ∅`. -/
theorem dirichletSpectrum_inter_Ioo_empty :
    dirichletSpectrum ∩ Set.Ioo (6008 / 1000 : ℝ) (6011 / 1000 : ℝ) = ∅ := by
  ext d
  simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨α, hα, hd⟩ hL hR
  have hR' : d < 6049 / 1000 := lt_trans hR (by norm_num)
  have hev_lt : ∀ᶠ m in Filter.atTop, dirichletTerm α m < 6011 / 1000 :=
    eventually_lt_of_dirichletValue_eq hd hR
  have hev_lt' : ∀ᶠ m in Filter.atTop, dirichletTerm α m < 6049 / 1000 :=
    eventually_lt_of_dirichletValue_eq hd hR'
  have hev_le4 : ∀ᶠ m in Filter.atTop, cfDigit α m ≤ 4 :=
    eventually_cfDigit_le_four hα hev_lt'
  rw [Filter.eventually_atTop] at hev_lt hev_le4
  obtain ⟨N₁, hN₁⟩ := hev_lt
  obtain ⟨N₂, hN₂⟩ := hev_le4
  let N₀ := max N₁ N₂ + 2
  have hN₀ : ∀ m, N₀ ≤ m → cfDigit α m ≤ 4 ∧ dirichletTerm α m < 6049 / 1000 := by
    intro m hm
    exact ⟨hN₂ m (by omega), lt_trans (hN₁ m (by omega)) (by norm_num)⟩
  have hN₀_lt : ∀ m, N₀ ≤ m → dirichletTerm α m < 6011 / 1000 :=
    fun m hm => hN₁ m (by omega)
  obtain ⟨n, hnM, hnL⟩ := exists_dirichletTerm_gt_of_limsup_eq hd hL (N₀ + 50)
  let w : ℕ → List ℕ := fun k => wordWindow α n (k + 1)
  have hdig_pos : ∀ m, N₀ ≤ m → 1 ≤ cfDigit α m ∧ cfDigit α m ≤ 4 := by
    intro m hm
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    refine ⟨?_, (hN₀ m hm).1⟩
    rw [hm', Nat.succ_eq_add_one]
    exact one_le_cfDigit_succ hα m'
  have hadm_all : ∀ m, N₀ + 2 ≤ m → AdmissiblePair (cfDigit α m) (cfDigit α (m + 1)) :=
    fun m hm => admissiblePair_of_bounds hα hN₀ hm
  have hw0 : w 0 ∈ initWords := by
    have hw0_eq : w 0 = [cfDigit α n, cfDigit α (n + 1)] := by
      simp only [w, wordWindow, Nat.zero_add, Nat.mul_one, List.range_succ_eq_map,
        List.range_zero, List.map_cons, List.map_nil]
      have h1 : n - 1 + 1 = n := by omega
      simp [h1]
    rw [hw0_eq]
    have ha := hdig_pos n (by omega)
    have hb := hdig_pos (n + 1) (by omega)
    have hadm := hadm_all n (by omega)
    simp only [initWords, List.mem_flatMap, List.mem_map]
    refine ⟨cfDigit α n, ?_, cfDigit α (n + 1), (allowedDigits_mem_iff ha.1 ha.2).mpr hadm, rfl⟩
    rcases ha with ⟨ha1, ha4⟩
    interval_cases (cfDigit α n) <;> simp
  have hexp : ∀ k < 9, w (k + 1) ∈ expandWords [w k] := by
    intro k hk
    have hsucc := wordWindow_succ (α := α) (n := n) (k := k + 1) (by omega)
    change w (k + 1) = cfDigit α (n - (k + 1)) :: (w k ++ [cfDigit α (n + (k + 1) + 1)]) at hsucc
    rw [hsucc]
    simp only [expandWords, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_flatMap, List.mem_map]
    have hwk_ne : w k ≠ [] := by
      rw [← List.length_pos_iff_ne_nil]
      simp [w, wordWindow_length]
    have hhead : (w k).headD 0 = cfDigit α (n - k) := by
      simp only [w, wordWindow, List.headD]
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [show (2 * (k + 1)) = 1 + (2 * k + 1) from by omega, List.range_add, List.range_one,
        List.map_append, List.map_singleton, List.singleton_append]
      change cfDigit α (n - (k + 1) + 1 + 0) = cfDigit α (n - k)
      congr 1; omega
    have hlast : (w k).getLastD 0 = cfDigit α (n + k + 1) := by
      rw [getLastD_eq_getLast_of_ne_nil 0 hwk_ne]
      simp only [w, wordWindow, List.getLast_eq_getElem, List.length_map, List.length_range,
        List.getElem_map, List.getElem_range]
      congr 1; omega
    have hadm_l : AdmissiblePair ((w k).headD 0) (cfDigit α (n - (k + 1))) := by
      rw [hhead]
      have h := hadm_all (n - (k + 1)) (by omega)
      have hs : n - (k + 1) + 1 = n - k := by omega
      rw [hs] at h
      exact admissiblePair_symm h
    have hadm_r : AdmissiblePair ((w k).getLastD 0) (cfDigit α (n + (k + 1) + 1)) := by
      rw [hlast]
      have h := hadm_all (n + k + 1) (by omega)
      have hs : n + k + 1 + 1 = n + (k + 1) + 1 := by omega
      rwa [hs] at h
    have hl_dig := hdig_pos (n - k) (by omega)
    have hr_dig := hdig_pos (n + k + 1) (by omega)
    refine ⟨cfDigit α (n - (k + 1)), ?_, cfDigit α (n + (k + 1) + 1), ?_, rfl⟩
    · rw [allowedDigits_mem_iff]; exact hadm_l; rw [hhead]; exact hl_dig.1; rw [hhead]; exact hl_dig.2
    · rw [allowedDigits_mem_iff]; exact hadm_r; rw [hlast]; exact hr_dig.1; rw [hlast]; exact hr_dig.2
  have hsurv : ∀ k < 9, doesWordSurvive 6008 1000 6011 1000 (w k) = true := by
    intro k hk
    apply doesWordSurvive_of_wordSurvivesReal (by norm_num) (by norm_num)
    · simp [w, wordWindow_length]
    · intro x hx
      simp only [w, wordWindow, List.mem_map, List.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hdig_pos (n - (k + 1) + 1 + i) (by omega)
    · have hlen_k : (w k).length = 2 * (k + 1) := wordWindow_length α n (k + 1)
      have hstart_eq : w k = (List.range (2 * (k + 1))).map fun i => cfDigit α ((n - k) + i) := by
        simp only [w, wordWindow]
        apply List.map_congr_left
        intro i _; congr 1; omega
      constructor
      · have hp0 : (w k).length / 2 - 1 = k := by rw [hlen_k]; omega
        change (6008 : ℝ) / 1000 < _
        rw [hp0, hstart_eq]
        have hmem := dirichletTerm_mem_wordInterval hα hN₀ (start := n - k) (len := 2 * (k + 1))
          (p := k) (by omega) (by omega) hadm_all
        have hnk : n - k + k = n := by omega
        rw [hnk] at hmem
        have hL_rat : (6008 : ℝ) / 1000 < dirichletTerm α n := by exact_mod_cast hnL
        linarith [hmem.2]
      · intro p hp
        rw [hstart_eq]
        have hmem := dirichletTerm_mem_wordInterval hα hN₀ (start := n - k) (len := 2 * (k + 1))
          (p := p) (by omega) (by rw [hlen_k] at hp; exact hp) hadm_all
        have hlt := hN₀_lt (n - k + p) (by omega)
        linarith [hmem.1]
  have hfalse : checkNoSurvivors 6008 1000 6011 1000 9 = false :=
    checkNoSurvivorsAux_eq_false_of_chain 9 initWords w hw0 hsurv hexp
  have htrue := noSurvivors_6008_6011
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

end TruthMines.Results.OneDimDirichletSpectrum
