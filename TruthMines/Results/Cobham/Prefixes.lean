module

public import TruthMines.Results.Cobham.Scales
public import TruthMines.Results.Cobham.Dictionary

/-!
# Morphic words have a fixed table at all precisions

For the starting letter a stop at k = k(n), the first iterate reaching
length n. To increase precision write the (k+s)th word as the kth image
of the sth word. The latter is a fixed list independent of n.
-/

public section
noncomputable section

namespace TruthMines.Cobham.Morphism

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables

open Filter Finset
open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)
open scoped Classical

variable {A B K : Type} [Fintype A] {σ : A → List A} {a : A} {code : A → B} {d : ℕ → B}

theorem Generates.range (hg : Generates σ a code d) (he : Exponential σ a) (i : ℕ) :
    ∃ b, code b = d i := by
  obtain ⟨k,hk⟩ := he.unbounded (i+1)
  exact ⟨_,hg k i hk⟩

/-- The same finite table gives arbitrarily long prefixes by a fixed
concatenation for each requested precision. The bound also covers erasing
substitutions and the coding need not be injective. -/
theorem Generates.table (hg : Generates σ a code d) (he : Exponential σ a) :
    ∃ (W : A → ℕ → List A) (M : ℕ), (∀ b n, (W b n).length ≤ M*(n+1)) ∧
      ∀ L : ℕ, ∃ l : List A, ∀ n : ℕ,
        let w := l.flatMap (fun b => W b n)
        L*n ≤ w.length ∧ ∀ i (hi : i < w.length), code w[i] = d i := by
  obtain ⟨k,M,hk,hM⟩ := he.scales
  let W (b : A) (n : ℕ) := if Reach σ a b then word σ (k n) b else []
  refine ⟨W,M,fun b n => ?_,fun L => ?_⟩
  · by_cases h : Reach σ a b
    · simpa only [W,ite_eq_left h,len] using hM b h n
    · simp [W,h]
  obtain ⟨s,hs⟩ := he.amplify L
  refine ⟨word σ s a,fun n => ?_⟩
  have hw : (word σ s a).flatMap (fun i => W i n) = word σ (k n + s) a := by
    rw [Nat.add_comm,word_add]
    apply List.flatMap_congr
    intro b hb
    exact ite_eq_left (show Reach σ a b from ⟨s,hb⟩)
  dsimp only
  rw [hw]
  exact ⟨(Nat.mul_le_mul_left L (hk n)).trans (hs _),hg _⟩

variable [Field K] [NumberField K] [Algebra K ℂ] (r t : B → K)

omit [NumberField K] in
theorem Generates.bounds (hg : Generates σ a code d) (he : Exponential σ a)
    (hr : ∀ b, ‖algebraMap K ℂ (r (code b))‖ < 1) :
    ∃ ρ D : ℝ, ρ < 1 ∧ (∀ i, ‖algebraMap K ℂ (r (d i))‖ ≤ ρ) ∧
      ∀ i, ‖algebraMap K ℂ (t (d i))‖ ≤ D := by
  obtain ⟨b,_,hb⟩ := univ.exists_max_image (fun b => ‖algebraMap K ℂ (r (code b))‖)
    ⟨a,mem_univ _⟩
  obtain ⟨c,_,hc⟩ := univ.exists_max_image (fun c => ‖algebraMap K ℂ (t (code c))‖)
    ⟨a,mem_univ _⟩
  refine ⟨_,‖algebraMap K ℂ (t (code c))‖,hr b,fun i => ?_,fun i => ?_⟩
  · obtain ⟨j,hj⟩ := hg.range he i
    rw [← hj]
    exact hb j (mem_univ _)
  · obtain ⟨j,hj⟩ := hg.range he i
    rw [← hj]
    exact hc j (mem_univ _)

theorem Generates.approximable [Sampling] (hg : Generates σ a code d) (he : Exponential σ a)
    (hn : ∀ b, r (code b) ≠ 0) (hr : ∀ b, ‖algebraMap K ℂ (r (code b))‖ < 1) :
    Approximable K (Affine.series (r ∘ d) (t ∘ d)) := by
  obtain ⟨ρ,D,hρ,hu,hv⟩ := hg.bounds r t he hr
  obtain ⟨W,M,hW,hl⟩ := hg.table he
  apply Affine.approximable (r ∘ code) (t ∘ code) hn _ _ hρ hu hv W
    (M := M) (fun b => .of_forall (hW b))
  intro L
  obtain ⟨l,h⟩ := hl L
  exact ⟨l,.of_forall fun n => ⟨(h n).1,fun i hi => congrArg r ((h n).2 i hi),
    fun i hi => congrArg t ((h n).2 i hi)⟩⟩

end TruthMines.Cobham.Morphism
