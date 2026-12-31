module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion.Compression
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion.Powers

/-!
# Reading arbitrarily long prefixes from the same table

The ultrafilter fixes the three keys used by any given step. For each
fixed number of steps the shift exponents remain linear in the scale.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently letter_bound)

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion

open Core.NumberTheory Arith Filter
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Sampling] {α : K} {f : ℤ → K}
  {d : ℕ → ℤ} {B : ℕ}

private theorem read {T : Type} [Finite T] {e : ℕ → ℕ → ℤ} (ha : α ≠ 0)
    {x : Option T → ℕ → K} {P : ℕ → ℕ → Prop}
    (hs : ∀ᶠ n in along, Updates α f (e n) B n (fun a => x (some a) n) (P n))
    (h₀ : ∀ᶠ n in along, P n 0) (L : ℕ) :
    ∃ p ∈ shiftedBy (powers α) x, ∃ i : ℕ → ℕ, ∀ᶠ n in along,
      L*n ≤ i n ∧ i n ≤ L*(B+2)*n ∧ P n (i n) ∧ p n = chunk α f (e n) 0 (i n) := by
  induction L with
  | zero =>
    exact ⟨0, Submodule.zero_mem _, fun _ => 0, h₀.mono fun n hn => by simp [hn]⟩
  | succ L ih =>
    obtain ⟨p,hp,i,hi⟩ := ih
    have hex := (hs.and hi).mono fun n hn => hn.1 (i n) hn.2.2.2.1
    obtain ⟨a,ha'⟩ := Ultrafilter.eventually_exists_iff.mp hex
    obtain ⟨e,he⟩ := Ultrafilter.eventually_exists_iff.mp ha'
    obtain ⟨g,hg⟩ := Ultrafilter.eventually_exists_iff.mp he
    obtain ⟨s,h,h'⟩ := eventually_iff_exists_mem.mp hg
    choose! v u hv hv' hu hP hval using h'
    have hlen : ∀ᶠ n in along, v n ≤ (L+1)*(B+2)*n := by
      filter_upwards [h,hi] with n hn hn'
      rw [Nat.succ_mul, add_mul]
      exact (hv' n hn).trans (Nat.add_le_add_right hn'.2.1 _)
    have hpow := mem_powers ha (hi.mono fun _ hn => hn.2.1)
    have hu' : ∀ᶠ n in along, u n ≤ (L+1)*(B+2)*n := by
      filter_upwards [h,hlen] with n hn hn'
      exact (hu n hn).trans hn'
    have hpow' := mem_powers ha hu'
    let W := shiftedBy (powers α) x
    refine ⟨_, W.add_mem (W.sub_mem (W.add_mem hp (mem_shiftedBy x (some a) hpow))
      (mem_shiftedBy x (some e) hpow')) (mem_shiftedBy x (some g) hpow'), v, ?_⟩
    filter_upwards [h,hi,hlen] with n hn hn' hlen'
    rw [Nat.succ_mul]
    refine ⟨(Nat.add_le_add_right hn'.1 _).trans (hv n hn), hlen', hP n hn, ?_⟩
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, hn'.2.2.2, hval n hn]

omit [Sampling] in
/-- The table size and the height constant can be fixed even before
choosing the sampling filter and the words to read. -/
theorem uniform_prefixes (ha : α ≠ 0) (hα : ∀ k : ℕ, 0 < k → α ^ k ≠ 1)
    (f : ℤ → K) (hd : (Set.range d).Finite) (B : ℕ) :
    ∃ (A : Type) (_ : Fintype A) (C : ℝ), 0 < C ∧
      ∀ [Sampling] (e : ℕ → ℕ → ℤ), (∀ n i, e n i ∈ Set.range d) →
      (∀ᶠ n in along, Core.Combinatorics.Words.words (e n) (4*n) ≤ B*n) →
      ∃ x : A → ℕ → K, (∀ a, ∀ᶠ n in along, height (x a n) ≤ C*n) ∧
        (∃ a, x a = 1) ∧ ∀ L : ℕ, ∃ p ∈ shiftedBy (powers α) x, ∃ i : ℕ → ℕ,
          ∀ᶠ n in along, L*n ≤ i n ∧ i n ≤ L*(B+2)*n ∧ p n = chunk α f (e n) 0 (i n) := by
  obtain ⟨D,hD,h⟩ := letter_bound hd fun a => height (f a)
  obtain ⟨C,hC,h₂,hb,hc⟩ := chunk_height_of_bound α f hD
  let : Fintype (Set.range d) := hd.fintype
  refine ⟨Option (Key d B),inferInstance,(6 + (B+1 : ℝ)) * C + 1,by positivity,?_⟩
  intro σ e he hw
  have hd' (n) : (Set.range (e n)).Finite := hd.subset (Set.range_subset_iff.mpr (he n))
  have H (n) : Budget α f (e n) C := by
    refine ⟨hC,h₂,hb,hc fun i => ?_⟩
    obtain ⟨k,hk⟩ := he n i
    rw [← hk]
    exact h k
  have ht := (((eventually_gt_atTop 0).filter_mono along_le).and hw).mono fun n hn =>
    compress_over (he n) (H n) hα (hd' n) hn.1 hn.2
  obtain ⟨s,hs,hs'⟩ := eventually_iff_exists_mem.mp ht
  choose! z P hz h₀ hstep using hs'
  let x (a : Option (Key d B)) (n : ℕ) := a.elim 1 (z n)
  refine ⟨x,?_,⟨none,rfl⟩,fun L => ?_⟩
  · rintro (_|a)
    · filter_upwards with n
      change height (1 : K) ≤ _
      rw [height_one]
      positivity
    filter_upwards [hs] with n hn
    rw [add_mul _ 1, one_mul]
    exact (hz n hn a).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · obtain ⟨p,hp,i,hi⟩ := read (e := e) (B := B) (f := f) (x := x) (P := P) ha
      (by filter_upwards [hs] with n hn; exact hstep n hn)
      (by filter_upwards [hs] with n hn; exact h₀ n hn) L
    exact ⟨p,hp,i,hi.mono fun _ h => ⟨h.1,h.2.1,h.2.2.2⟩⟩

/-- The word may vary with the scale. Only the ambient alphabet and
the complexity constant must be uniform. -/
theorem varying_prefixes {e : ℕ → ℕ → ℤ} (ha : α ≠ 0) (hα : ∀ k : ℕ, 0 < k → α ^ k ≠ 1)
    (f : ℤ → K) (hd : (Set.range d).Finite)
    (he : ∀ n i, e n i ∈ Set.range d)
    (hw : ∀ᶠ n in along, Core.Combinatorics.Words.words (e n) (4*n) ≤ B*n) :
    ∃ (A : Type) (_ : Fintype A) (x : A → ℕ → K), (∀ a, Moderate (x a)) ∧
      (∃ a, x a = 1) ∧ ∀ L : ℕ, ∃ p ∈ shiftedBy (powers α) x, ∃ i : ℕ → ℕ,
        ∀ᶠ n in along, L*n ≤ i n ∧ i n ≤ L*(B+2)*n ∧ p n = chunk α f (e n) 0 (i n) := by
  obtain ⟨A,hA,C,hC,h⟩ := uniform_prefixes ha hα f hd B
  obtain ⟨x,hx,h₁,hp⟩ := h e he hw
  exact ⟨A,hA,x,fun i => moderate_iff.mpr ⟨C,hC,hx i⟩,h₁,hp⟩

/-- At every precision, a prefix with length comparable to the
scale is exactly a linear combination of power shifts of fixed blocks. -/
theorem prefixes (ha : α ≠ 0) (hα : ∀ k : ℕ, 0 < k → α ^ k ≠ 1)
    (f : ℤ → K) (hd : (Set.range d).Finite)
    (hw : ∀ᶠ n in along, Core.Combinatorics.Words.words d (4*n) ≤ B*n) :
    ∃ (A : Type) (_ : Fintype A) (x : A → ℕ → K), (∀ a, Moderate (x a)) ∧
      (∃ a, x a = 1) ∧ ∀ L : ℕ, ∃ p ∈ shiftedBy (powers α) x, ∃ i : ℕ → ℕ,
        ∀ᶠ n in along, L*n ≤ i n ∧ i n ≤ L*(B+2)*n ∧ p n = chunk α f d 0 (i n) :=
  varying_prefixes (e := fun _ => d) ha hα f hd (fun _ _ => Set.mem_range_self _) hw

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion
