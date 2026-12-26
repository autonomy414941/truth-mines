module

public import TruthMines.Results.PadicDynamics.Separation
public import TruthMines.Results.PadicDynamics.Alignment
import TruthMines.Core.NumberTheory.Arith.AlgHeight.Int

/-!
# Large states inside substitution prefixes

For a fixed label and offset, small states can be aligned to at most
one position by separation. Only finitely many intervals of n steps
can therefore contain states of height ≤ n along the chosen scales.
Beyond these intervals all states are large, for as long as any fixed
multiple of n. The starting index must itself be O(n) here.
-/

public section
noncomputable section

namespace TruthMines.PadicDynamics.Lattice

open Core.NumberTheory Arith MahlerPeriods Core.Combinatorics.Words Filter Real
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {r t : ℤ → ℚ} {d u : ℕ → ℤ}
  {A : Type} [Fintype A] {W : A → ℕ → List ℤ} {B M : ℕ} {C : ℝ}

private def Bad [Sampling] (u : ℕ → ℤ) (h : ℕ) :=
  ∀ᶠ n in along, ∃ i, h*n ≤ i ∧ i ≤ (h+1)*n ∧ height (u i : ℚ) ≤ n

private def Tagged [Sampling] (d u : ℕ → ℤ) (W : A → ℕ → List ℤ)
    (B : ℕ) (C : ℝ) (a : A) (s h : ℕ) :=
  ∀ᶠ n in along, ∃ k, h*n ≤ k ∧ k ≤ (h+(B+3))*n ∧
    height (u k : ℚ) ≤ (C+1) * (↑(spanFactor B s*n : ℕ) : ℝ) ∧ Aligned d W B a s n k

omit [Fintype A] in
private theorem tag [Sampling] (T : Tiles d W (B*(B+2)) M)
    (hC : 0 < C) (hg : ∀ i m, height (u (i+m) : ℚ) ≤ height (u i : ℚ) + C*m)
    {h : ℕ} (hh : Bad u h) :
    ∃ (a : A) (s : Fin (M+2)), Tagged d u W B C a s.val h := by
  obtain ⟨S,hS,hS'⟩ := eventually_iff_exists_mem.mp hh
  choose! i hi hi' hu using hS'
  obtain ⟨a,s,hs⟩ := T.align (i := i) (H := h+1)
    (by filter_upwards [hS] with n hn; exact hi' n hn)
  refine ⟨a,s,?_⟩
  filter_upwards [hs,hS] with n hn hsn
  obtain ⟨k,hk,hk',hal⟩ := hn
  have hb := Nat.mul_le_mul_right n (span_bounds B s.val).2
  have hn := hi' n hsn
  refine ⟨k,(hi n hsn).trans hk,?_,?_,hal⟩
  · rw [add_mul] at hn
    rw [add_mul h,Nat.succ_mul]
    omega
  · have hs' : n ≤ spanFactor B s.val * n :=
      Nat.le_mul_of_pos_left _ (span_bounds B s.val).1
    have hh := hg (i n) (k-i n)
    rw [Nat.add_sub_of_le hk] at hh
    have hc : C * ((k-i n : ℕ) : ℝ) ≤ C * ↑(spanFactor B s.val * n : ℕ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hC.le
    linarith only [hu n hsn,hh,hc,show (n : ℝ) ≤ ↑(spanFactor B s.val * n : ℕ) by
      exact_mod_cast hs']

omit [Fintype A] in
private theorem unique [Sampling] {a : A} {s : ℕ}
    (hsep : ∀ (m i j : ℕ), 0 < m →
      height (u i : ℚ) ≤ (C+1)*m → height (u j : ℚ) ≤ (C+1)*m →
      block d (B*m) i = block d (B*m) j → i = j)
    {h h' : ℕ} (hh : Tagged d u W B C a s h) (hh' : Tagged d u W B C a s h') :
    h ≤ h' + (B+3) := by
  obtain ⟨n,⟨k,hk,-,hc,ha⟩,⟨k',-,hk',hc',ha'⟩,hn⟩ :=
    (hh.and (hh'.and ((eventually_gt_atTop 0).filter_mono along_le))).exists
  have he := hsep _ k k' (Nat.mul_pos (span_bounds B s).1 hn) hc hc' (ha.agree ha')
  exact Nat.le_of_mul_le_mul_right (hk.trans (he ▸ hk')) hn

private theorem beyond [Sampling] {H : ℕ} (hh : ∀ h, Bad u h → h < H) :
    Large realPlace (fun i => (u i : ℚ)) (fun n => H*n) := by
  have hl (h : ℕ) (hle : H ≤ h) :
      ∀ᶠ n in along, ∀ i, h*n ≤ i → i ≤ (h+1)*n → exp n ≤ ‖u i‖ := by
    have hn : ¬ Bad u h := fun hb => (hh _ hb).not_ge hle
    unfold Bad at hn
    filter_upwards [Ultrafilter.eventually_not.mpr hn] with n h i hi hi'
    by_contra! hlt
    apply h ⟨i,hi,hi',?_⟩
    rw [height_intCast,log_le_iff_le_exp (by positivity)]
    exact max_le (one_le_exp_iff.mpr (Nat.cast_nonneg _)) hlt.le
  intro L
  refine ⟨1,one_pos,?_⟩
  simp only [one_mul,at_real]
  induction L with
  | zero =>
    filter_upwards [hl H le_rfl] with n hn i hi hi'
    apply hn i hi
    rw [Nat.succ_mul]
    omega
  | succ L ih =>
    filter_upwards [ih,hl (H+L) (Nat.le_add_right ..)] with n hn hh i hi hi'
    by_cases h : i ≤ H*n + L*n
    · exact hn i hi h
    · apply hh i
      · rw [add_mul]; omega
      · rw [Nat.add_assoc, add_mul]; exact hi'

theorem intervals (H : Lattice p r t d u) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ [_s : Sampling] {A : Type} [Fintype A]
      {W : A → ℕ → List ℤ} {M : ℕ}, Tiles d W (B*(B+2)) M →
      ∃ h : ℕ, Large realPlace (fun i => (u i : ℚ)) (fun n => h*n) := by
  obtain ⟨C,hC,hg⟩ := H.orbit.height_growth
  obtain ⟨B,hB,hsep⟩ := H.separation (C+1)
  refine ⟨B,hB,?_⟩
  intro s A _ W M T
  have hb (j : A × Fin (M+2)) :
      ∃ k, ∀ h, Tagged d u W B C j.1 j.2.val h → h < k := by
    by_cases he : ∃ h, Tagged d u W B C j.1 j.2.val h
    · obtain ⟨h,hh⟩ := he
      exact ⟨h+(B+3)+1,fun _ h' => Nat.lt_succ_of_le (unique hsep h' hh)⟩
    · exact ⟨0,fun h hh => (he ⟨h,hh⟩).elim⟩
  choose k hk using hb
  refine ⟨Finset.univ.sup k,beyond fun h hh => ?_⟩
  obtain ⟨a,t,ht⟩ := tag T hC hg hh
  exact (hk (a,t) _ ht).trans_le (Finset.le_sup (Finset.mem_univ _))

end TruthMines.PadicDynamics.Lattice
