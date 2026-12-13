module

public import TruthMines.FourierTail.Frequency

/-!
# Exact realization of all admissible sequences
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTail

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset

open CriticalFourierDisk.Examples FourierTransport.Sharp SlicingSharpness

variable {d : ℕ} {a b : ℝ}

/-- The entire requested law is the distance law of one plan that is
stochastically minimal among all couplings of its marginals. -/
def Attainable (M : Budget a b) (d : ℕ) (u : ℝ) (t g : ℕ → ℝ) : Prop :=
  ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    Inside μ 1 ∧ Inside ν 1 ∧ M.Pointwise μ ν ∧
    ∃ γ : Measure (Space d × Space d), IsProbabilityMeasure γ ∧
      γ.fst = μ ∧ γ.snd = ν ∧ Realizes γ u t g

/-- Only the lower exponent of the Fourier budget needs to be positive.
In particular, this direction also covers the range a + d/2 ≤ 1. -/
theorem lower (d : ℕ) [NeZero d] (ha : 0 < a) (b : ℝ) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ ∀ (M : Budget a b) (t g : ℕ → ℝ),
      Grid t → Admissible M d t g → Attainable M d u t g := by
  obtain ⟨k,K⟩ := contraction ha
  have he : Sharp.spacing d ⌈b⌉₊ ≤ 1 :=
    Sharp.spacing_le d ⌈b⌉₊
  refine ⟨k * Sharp.spacing d ⌈b⌉₊,mul_pos K.pos (Sharp.spacing_pos ..),
    (mul_le_of_le_one_right K.pos.le he).trans (by linarith [K.small]),?_⟩
  intro M t g T A
  let L := fun i => k * side M d t g i
  let s := fun i => t i / side M d t g i
  have hs (i : ℕ) : 0 < s i := div_pos (T.pos i) (side_pos M d g T i)
  have hu (i : ℕ) : s i ≤ 1 := (div_le_one (side_pos M d g T i)).mpr (le_max_left ..)
  have hx (i : ℕ) : s i * L i = t i * k := by
    have := side_pos M d g T i
    unfold s L
    field_simp
  choose V hf using fun i => exists_match d ⌈b⌉₊ (hs i) (hu i)
  obtain ⟨c,C⟩ := A.cells T K.pos K.small
  have hp := pointwise (c := c) ha K A T V C.pos hs hx (A.amplitude T) hf
  have hstep (i : ℕ) : L i * (Sharp.spacing d ⌈b⌉₊ * s i) =
      k * Sharp.spacing d ⌈b⌉₊ * t i := by
    rw [mul_left_comm,mul_comm (L i),hx]
    ring
  refine ⟨_,_,A.mix_prob _,A.mix_prob _,C.supported _ (fun i => (V i).placed.left),
    C.supported _ (fun i => (V i).placed.right),hp,?_⟩
  exact C.realization A T V (mul_pos K.pos (Sharp.spacing_pos ..)) hstep

end TruthMines.FourierTail
