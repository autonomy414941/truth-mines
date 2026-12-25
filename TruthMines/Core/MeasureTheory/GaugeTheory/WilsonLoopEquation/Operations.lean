module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation.HaarIBP

/-! # The four operations of the finite-N special-unitary loop equation

For each marked occurrence, this is the signed split/merge/deform/expand
construction of the Makeenko–Migdal equation. The right-action cyclic
representatives differ from other conventions only by choices of starting
point and free cancellation. All maps act directly on the native signed words.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Matrix Finset
namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation

variable {N : ℕ} {L : Fin 4 → ℕ}

/-- Split the marked cyclic word at a second, distinct occurrence. -/
def splitFamily (d : LinkOccurrence L) (r : LoopFamily L) : LoopFamily L :=
  gapLeft d :: gapRight d :: r

/-- Merge two cyclic words at their marked occurrences, removing the second word from the family. -/
def mergeFamily (c d : LinkOccurrence L) (q : Occurrence (Word L)) : LoopFamily L :=
  (rotate c ++ rotate d) :: (q.pre ++ q.post)

/-- Deformation by the signed elementary plaquette word. -/
def deformFamily (c : LinkOccurrence L) (v : Word L) (r : LoopFamily L) : LoopFamily L :=
  (rotate c ++ v) :: r

/-- Expansion inserts the plaquette as an extra Wilson word. -/
def expandFamily (c : LinkOccurrence L) (v : Word L) (r : LoopFamily L) : LoopFamily L :=
  c.word :: v :: r

/-- Signed split sum for the marked occurrence's native link, with the distinguished occurrence omitted. -/
def splitAt (φ : LoopFamily L → ℂ) (c : LinkOccurrence L) (r : LoopFamily L) : ℂ :=
  ((properRotatedOccurrences c).map (fun d => (charge c.letter.1 d.letter : ℂ) *
    φ (splitFamily d r))).sum

/-- Signed merge sum over the other words, with all ordered occurrences. -/
def mergeAt (φ : LoopFamily L → ℂ) (c : LinkOccurrence L) (r : LoopFamily L) : ℂ :=
  ((occurrences r).map (fun q =>
    ((occurrences q.letter).map (fun d => (charge c.letter.1 d.letter : ℂ) *
      φ (mergeFamily c d q))).sum)).sum

/-- Signed plaquette interaction: negative minus positive deformation and
positive minus negative expansion, including every plaquette occurrence. -/
def interactionAt [∀ μ, NeZero (L μ)] (φ : LoopFamily L → ℂ)
    (c : LinkOccurrence L) (r : LoopFamily L) : ℂ :=
  ∑ p : Plaquette4D L, ((occurrences (plaquetteWord p)).map (fun d =>
    (charge c.letter.1 d.letter : ℂ) *
      (φ (deformFamily c (FreeGroup.invRev (rotate d)) r) -
        φ (deformFamily c (rotate d) r) +
        φ (expandFamily c (rotate d) r) -
        φ (expandFamily c (FreeGroup.invRev (rotate d)) r)))).sum

/-- Sum over all marked ordered occurrences in the family. -/
def markFold (s : LoopFamily L) (f : LinkOccurrence L → LoopFamily L → ℂ) : ℂ :=
  ((occurrences s).map fun q =>
    ((occurrences q.letter).map fun c => f c (q.pre ++ q.post)).sum).sum

/-- Signed occurrence sum, carrying the orientation of the first mark. -/
def signedMarkFold (s : LoopFamily L) (f : LinkOccurrence L → LoopFamily L → ℂ) : ℂ :=
  markFold s (fun c r => (orientation c.letter.2 : ℂ) * f c r)

/-- The squared signed edge count in the special-unitary correction. -/
def squaredCharge [∀ μ, NeZero (L μ)] (s : LoopFamily L) : ℤ :=
  ∑ e : Link4D L, familyCharge e s ^ 2

/-- Total length of the original list of signed words. -/
def familyLength (s : LoopFamily L) : ℕ := (s.map List.length).sum

/-- Normalized expectation of a product of Wilson words on the native finite torus. -/
def moment [∀ μ, NeZero (L μ)] (N : ℕ) (β : ℝ) (s : LoopFamily L) : ℂ :=
  wilsonExpectationC N L β (fun U => familyCharacter U s)

/-- A normalized version of the trace sandwich identity. -/
theorem sum_sandwich_character (hN : 0 < N) (U : GaugeConfig N L) (u v : Word L) :
    (∑ a : Fin N × Fin N,
      (generator a * wordMatrix U u * generator a * wordMatrix U v).trace / (N : ℂ)) =
      -(N : ℂ) * wordCharacter U u * wordCharacter U v +
        wordCharacter U (u ++ v) / (N : ℂ) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h := congrArg (fun A : Mat N => (A * wordMatrix U v).trace)
    (generator_sandwich hN (wordMatrix U u))
  -- Expand the linear trace and normalization; the trace correction is not omitted.
  simp only [Matrix.sum_mul, Matrix.trace_sum, add_mul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, one_mul] at h
  rw [← Finset.sum_div, h, wordCharacter, wordCharacter, wordCharacter, wordMatrix_append]
  field_simp

/-- Trace-pair identity on the same normalized free-group holonomies. -/
theorem sum_marked_pair (hN : 0 < N) (U : GaugeConfig N L) (u v : Word L) :
    (∑ a : Fin N × Fin N, markedCharacter U (generator a) u * markedCharacter U (generator a) v) =
      (-wordCharacter U (u ++ v) + wordCharacter U u * wordCharacter U v) / (N : ℂ) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [markedCharacter, div_mul_div_comm, ← Finset.sum_div, generator_trace_pair hN,
    wordCharacter, wordMatrix_append]
  field_simp

/-- The real part of a generator-marked character is the antisymmetric
combination of the two plaquette orientations, since the generator is skew. -/
theorem marked_re (U : GaugeConfig N L) (a : Fin N × Fin N) (w : Word L) :
    ((markedCharacter U (generator a) w).re : ℂ) =
      (markedCharacter U (generator a) w -
        markedCharacter U (generator a) (FreeGroup.invRev w)) / 2 := by
  have hstar : star (markedCharacter U (generator a) w) =
      -markedCharacter U (generator a) (FreeGroup.invRev w) := by
    rw [markedCharacter, star_div₀, star_natCast, ← Matrix.trace_conjTranspose,
      Matrix.conjTranspose_mul, generator_skew, Matrix.trace_mul_comm, Matrix.neg_mul,
      Matrix.trace_neg, neg_div, markedCharacter, wordMatrix_invRev]
  apply Complex.ext
  · have h := congrArg Complex.re hstar
    simp at h
    simp
    linarith
  · have h := congrArg Complex.im hstar
    simp at h
    simp
    linarith

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation
