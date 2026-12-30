module

public import TruthMines.Results.BetaDistance.Statement
public import TruthMines.Results.BetaExpansions.Prefixes
public import TruthMines.Core.Combinatorics.Words.SubwordComplexity

/-!
# Extracting a window of small Hamming distance

Each finite word may use new letters. Recode these letters into the
original alphabet before padding. At the selected scales the number
of discrepancies on [n,2^j n) is O(j), for every fixed j.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BetaDistance

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods TruthMines.BetaExpansions TruthMines.Cobham
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open Filter Real Finset
open scoped Classical Topology

open TruthMines.Core.Combinatorics.Words

variable {d w : ℕ → ℤ} {K N R : ℕ} {C : ℝ}

/-- Positions of the discrepancies in the half-open interval. -/
def differences (d w : ℕ → ℤ) (n m : ℕ) :=
  (Ico n m).filter fun i => d i ≠ w i

private theorem recode (hw : PrefixBound w N K) (f : ℤ → ℤ) : PrefixBound (f ∘ w) N K := by
  intro n hn
  let W := (range (N+1-n)).image (block w n)
  have he : (range (N+1-n)).image (block (f ∘ w) n) =
      W.image (fun a => f ∘ a) := by
    unfold W
    rw [image_image]
    rfl
  rw [he]
  exact card_image_le.trans (hw n hn)

private theorem compare (d : ℕ → ℤ) (hw : PrefixBound w N K) :
    ∃ e : ℕ → ℤ, (∀ i, e i ∈ Set.range d) ∧
      (∀ m : ℕ, 0 < m → words e m ≤ (K+1)*m) ∧ distance d e N ≤ distance d w N := by
  let f (z : ℤ) := if z ∈ Set.range d then z else d 0
  let e (i : ℕ) := if i < N then (f ∘ w) i else d 0
  refine ⟨e,?_,(recode hw f).padded (a := d 0) (fun _ => rfl),?_⟩
  · intro i
    simp only [e, Function.comp_apply, f]
    split_ifs with h h'
    · exact h'
    · exact Set.mem_range_self _
    · exact Set.mem_range_self _
  apply card_le_card
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi, fun h => he ?_⟩
  simp only [e,ite_eq_left (mem_range.mp hi),Function.comp_apply,f,← h,
    ite_eq_left (Set.mem_range_self _)]

private theorem windows
    (h : ∃ᶠ N in atTop, ∃ w, PrefixBound w N K ∧ (distance d w N : ℝ) ≤ R * log N) :
    ∃ᶠ n in atTop, ∃ w : ℕ → ℤ, (∀ i, w i ∈ Set.range d) ∧
      words w (4*n) ≤ (K+1)*4*n ∧
      ∀ j : ℕ, 2^j ≤ n → #(differences d w n (2^j*n)) ≤ (R+1)*8*j := by
  refine frequently_atTop.mpr fun A => ?_
  obtain ⟨N,hN,w,hw,h⟩ := frequently_atTop.mp h (2^(4*(A+2)))
  obtain ⟨e,he,hb,hc⟩ := compare d hw
  have hg : Monotone (distance d e) := fun _ _ ht =>
    card_le_card (filter_subset_filter _ (range_mono ht))
  obtain ⟨n,hn,hs⟩ := dyadic_window (A := A+1) (distance d e) hg
    ((Nat.cast_le.mpr hc).trans h) hN
  refine ⟨n,by omega,e,he,by rw [mul_assoc]; exact hb _ (by omega),fun j hj => ?_⟩
  have hl : n ≤ 2^j*n := Nat.le_mul_of_pos_left _ (by positivity)
  have hd := Ico_disjoint_Ico_consecutive 0 n (2^j*n)
  have ha : distance d e n + #(differences d e n (2^j*n)) = distance d e (2^j*n) := by
    unfold distance differences
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      ← card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _)),
      ← filter_union, Ico_union_Ico_eq_Ico (Nat.zero_le _) hl]
  exact Nat.le_of_add_le_add_left (ha.le.trans (hs j hj))

/-- The comparison word and the prefix length it came from need not
be consistent with the choices at any other scale. -/
structure Comparison [Sampling] (d : ℕ → ℤ) where
  B : ℕ
  R : ℕ
  w : ℕ → ℕ → ℤ
  letters : ∀ n i, w n i ∈ Set.range d
  bound : ∀ᶠ n in along, words (w n) (4*n) ≤ B*n
  count : ∀ j : ℕ, ∀ᶠ n in along, #(differences d (w n) n (2^j*n)) ≤ R*j

theorem sample
    (h : ¬ ∀ᶠ N in atTop, ∀ w, PrefixBound w N K → C * log N < (distance d w N : ℝ)) :
    ∃ _ : Sampling, Nonempty (Comparison d) := by
  obtain ⟨R,hR⟩ := exists_nat_gt C
  have hh : ∃ᶠ N in atTop, ∃ w, PrefixBound w N K ∧ (distance d w N : ℝ) ≤ R * log N := by
    apply (not_eventually.mp h).mono
    intro N h
    push Not at h
    obtain ⟨w,hw,h⟩ := h
    exact ⟨w,hw,h.trans (mul_le_mul_of_nonneg_right hR.le (log_natCast_nonneg _))⟩
  obtain ⟨s,hs⟩ := sampling_of_frequently (windows hh)
  obtain ⟨E,hE,h⟩ := eventually_iff_exists_mem.mp hs
  choose! w hw hb hc using h
  let e (n : ℕ) := if n ∈ E then w n else d
  refine ⟨s,⟨⟨(K+1)*4,(R+1)*8,e,?_,?_,?_⟩⟩⟩
  · intro n i
    unfold e
    split
    · exact hw _ (by assumption) _
    · exact Set.mem_range_self _
  · filter_upwards [hE] with n hn
    rw [show e n = w n from ite_eq_left hn]
    exact hb n hn
  · intro j
    filter_upwards [hE,(eventually_ge_atTop (2^j)).filter_mono along_le] with n hn hj
    rw [show e n = w n from ite_eq_left hn]
    exact hc n hn j hj

end TruthMines.BetaDistance
