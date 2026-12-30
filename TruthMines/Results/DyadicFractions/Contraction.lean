module

public import TruthMines.Results.DyadicFractions.Packet

/-!
# Contraction of the width

Move the weights across a step by averaging with one in the
unaffected slots and setting the others to zero. On each slice
the two sides of the balance estimate allow us to drop the
remaining signed contribution. This halves the width at each
step without assumptions on the frequency of a digit change.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.Core.NumberTheory.ContinuedFractions TruthMines.SparseFractions Matrix

variable {J K : Type} [Fintype J] [Field K]

variable {O : Type} {A : J → Prop} {t : K} {D : ℕ}

variable {R : Set (Packet O J K)} {P Q : Packet O J K} {r : J → ℝ} {w : ℝ}

theorem Width.halve (hw : Width Q r w) (hr : ∀ j, 0 ≤ r j)
    (ht : Ordinary t) (hp : Restricted P) (hs : Travels t A P Q) :
    Width P (past A r) (w/2) := by
  obtain ⟨h,hh⟩ := hs
  have hr' (j) : 1 ≤ 1 + r j := le_add_of_nonneg_right (hr j)
  intro o k b hb o' k' b' hb'
  obtain ⟨c,hc,hv,hx⟩ := balance ht (hp o k) hr' A 0 hb
  obtain ⟨c',hc',hv',hx'⟩ := balance ht (hp o' k') hr' A 1 hb'
  obtain ⟨i,hi,hu⟩ := hh _ _ _ hv
  obtain ⟨i',hi',hu'⟩ := hh _ _ _ hv'
  have he := hw _ _ _ hu _ _ _ hu'
  rw [score_eq hc hi,score_eq hc' hi'] at he
  rw [cost_zero] at hx
  linarith

theorem Family.contract (f : Family t D R) (n : ℕ) (hp : P ∈ R) :
    ∃ r : J → ℝ, (∀ j, 0 ≤ r j) ∧ Width P r (2*D/2^n) := by
  induction n generalizing P with
  | zero =>
    refine ⟨0,fun j => le_rfl,?_⟩
    intro o k b hb o' k' b' _
    have hl : (k : ℝ) ≤ D := by exact_mod_cast f.bounds hp hb
    simp [score,signAt]
    linarith [Nat.cast_nonneg (α := ℝ) k']
  | succ n ih =>
    obtain ⟨A,Q,hq,hs⟩ := f.step _ hp
    obtain ⟨r,hr,hw⟩ := ih hq
    rw [pow_succ,← div_div]
    refine ⟨past A r,?_,hw.halve hr f.ordinary (f.parity _ hp) hs⟩
    intro j
    unfold past
    have := hr j
    split <;> positivity

theorem Width.cost_bound (hw : Width Q r w) (hr : ∀ j, 0 ≤ r j)
    (ht : Ordinary t) (hp : Restricted P) (hs : Travels t A P Q)
    (o : O) (k : ℕ) (b : Bits J) (hb : (act A (shock t) *ᵥ layerAt P o k) b ≠ 0) :
    |cost A (fun j => 1+r j) 1 b| ≤ w := by
  obtain ⟨h,hh⟩ := hs
  have hr' (j) : 1 ≤ 1 + r j := le_add_of_nonneg_right (hr j)
  obtain ⟨d,hd,hd'⟩ := source hb
  obtain ⟨c,hc,hv,hx⟩ := balance ht (hp o k) hr' A 0 hd'
  obtain ⟨c',hc',hv',hx'⟩ := balance ht (hp o k) hr' A 1 hd'
  obtain ⟨i,hi,hu⟩ := hh _ _ _ hv
  obtain ⟨i',hi',hu'⟩ := hh _ _ _ hv'
  obtain ⟨l,hl,hl'⟩ := hh _ _ _ hb
  have h₁ := hw _ _ _ hu _ _ _ hl'
  have h₂ := hw _ _ _ hl' _ _ _ hu'
  rw [score_eq hc hi,score_eq (agree_of_entry hd).symm hl] at h₁
  rw [score_eq hc' hi',score_eq (agree_of_entry hd).symm hl] at h₂
  rw [cost_zero] at hx
  rw [abs_le]
  constructor <;> linarith

theorem Family.stable [CharZero K] (f : Family t D R) (hp : P ∈ R) (hq : Q ∈ R)
    (hs : Travels t A P Q) (o : O) (k : ℕ) : Stable A (layerAt P o k) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*(D : ℝ)) (by norm_num : (1 : ℝ) < 2)
  have he : 2 * (D : ℝ)/2^n < 1 := by rwa [div_lt_one (by positivity)]
  obtain ⟨r,hr,hw⟩ := f.contract n hq
  have hr' (j) : 1 ≤ 1 + r j := le_add_of_nonneg_right (hr j)
  apply stable_of_small f.ordinary (f.parity _ hp o k) hr'
  intro x b hb
  have h := (hw.cost_bound hr f.ordinary (f.parity _ hp) hs o k b hb).trans_lt he
  fin_cases x
  · change |cost A (fun j => 1+r j) 0 b| < 1
    rw [cost_zero,abs_neg]
    exact h
  · exact h

end TruthMines.DyadicFractions
