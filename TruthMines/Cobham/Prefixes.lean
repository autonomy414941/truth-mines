module

public import TruthMines.Cobham.Scales
public import TruthMines.Cobham.Dictionary

/-!
# Morphic words have a fixed table at all precisions

For the starting letter a stop at k = k(n), the first iterate reaching
length n. To increase precision write the (k+s)th word as the kth image
of the sth word. The latter is a fixed list independent of n.
-/

public section
noncomputable section

namespace TruthMines.Cobham.Morphism

open MahlerPeriods Filter Finset
open scoped Classical

variable {A B K : Type} [Fintype A] {σ : A → List A} {a : A} {code : A → B} {d : ℕ → B}

theorem Generates.range (hg : Generates σ a code d) (he : Exponential σ a) (i : ℕ) :
    ∃ b, code b = d i := by
  obtain ⟨k,hk⟩ := he.unbounded (i+1)
  exact ⟨_,hg k i hk⟩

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
  obtain ⟨k,M,hk,hM⟩ := he.scales
  let W (b : A) (n : ℕ) := if Reach σ a b then word σ (k n) b else []
  apply Affine.approximable (r ∘ code) (t ∘ code) hn _ _ hρ hu hv W (M := M)
  · intro b
    apply Eventually.of_forall
    intro n
    by_cases h : Reach σ a b
    · simpa only [W,ite_eq_left h,len] using hM b h n
    · simp [W,h]
  intro L
  obtain ⟨s,hs⟩ := he.amplify L
  refine ⟨word σ s a,Eventually.of_forall fun n => ?_⟩
  have hw : (word σ s a).flatMap (fun i => W i n) = word σ (k n + s) a := by
    rw [Nat.add_comm,word_add]
    apply List.flatMap_congr
    intro b hb
    exact ite_eq_left (show Reach σ a b from ⟨s,hb⟩)
  dsimp only
  rw [hw]
  exact ⟨(Nat.mul_le_mul_left L (hk n)).trans (hs _),
    fun i hi => congrArg r (hg _ i hi),fun i hi => congrArg t (hg _ i hi)⟩

end TruthMines.Cobham.Morphism
