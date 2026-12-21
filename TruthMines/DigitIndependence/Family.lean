module

public import TruthMines.DigitIndependence.Coefficients

/-!
# Algebraic independence relative to all other bases

Members of the chosen family have pairwise independent bases. A
generator of the coefficient field may use any base independent of
each chosen base. No conditions on pairs of coefficient bases occur.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

open Core.Combinatorics.Words BetaExpansions

open IntermediateField

variable {I : Type} {a : I → ℕ} {x : I → ℝ} {S : Set ℝ} {K : IntermediateField qbar ℂ}

/-- The field obtained by adjoining the reals in S to K in the complex numbers. -/
abbrev generated (K : IntermediateField qbar ℂ) (S : Set ℝ) :=
  K.adjoinSet (Complex.ofReal '' S)

theorem family [Sampling] (hK : ProductField K) (ha : ∀ i, 1 < a i)
    (hi : Pairwise fun i j => Independent (a i) (a j)) (hx : ∀ i, Irrational (x i))
    (hn : ∀ i, ¬ Liouville (x i)) (hw : ∀ i, ∃ k, LinearBound (a i) (x i) k)
    (hS : ∀ i, ∀ y ∈ S, ∃ b, 1 < b ∧ Independent (a i) b ∧ Sampled b y) :
    AlgebraicIndependent (generated K S) (fun i => (x i : ℂ)) := by
  refine algebraicIndependent_of_finite_type' (algebraMap (generated K S) ℂ).injective fun t _ _ i h => ?_
  obtain ⟨k,hk⟩ := hw i
  have hS' : ∀ y ∈ S ∪ x '' t, ∃ b, 1 < b ∧ Independent (a i) b ∧ Sampled b y := by
    rintro y (hy|⟨j,hj,rfl⟩)
    · exact hS i y hy
    obtain ⟨l,hl⟩ := hw j
    exact ⟨a j,ha j,hi (fun h' => h (h'.symm ▸ hj)),sampled hl⟩
  have ht : Transcendental (generated K (S ∪ x '' t)) (x i : ℂ) :=
    relative hK (ha i) (hx i) (hn i) hk hS'
  rw [generated,Set.image_union,adjoinSet_union,Set.image_image] at ht
  exact transcendental_adjoin_iff.mp ht

/-- All reals of linear complexity in any integer base multiplicatively
independent of every chosen base. -/
def otherBases (a : I → ℕ) : Set ℝ :=
  {y | ∃ b, 1 < b ∧ (∀ i, Independent (a i) b) ∧ ∃ k, LinearBound b y k}

theorem over_other_bases (hK : ProductField K) (ha : ∀ i, 1 < a i)
    (hi : Pairwise fun i j => Independent (a i) (a j)) (hx : ∀ i, Irrational (x i))
    (hn : ∀ i, ¬ Liouville (x i)) (hw : ∀ i, ∃ k, LinearBound (a i) (x i) k) :
    AlgebraicIndependent (generated K (otherBases a)) (fun i => (x i : ℂ)) := by
  obtain ⟨σ,_⟩ := sampling_of_frequently (p := fun _ => True)
    (Eventually.of_forall fun _ => trivial).frequently
  apply family hK ha hi hx hn hw
  rintro i y ⟨b,hb,h,k,hk⟩
  exact ⟨b,hb,h i,sampled hk⟩

end TruthMines.DigitIndependence
