module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation.Words
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient.LocalFlow

/-! # Differentiation along the native special-unitary link motion

All derivatives are ordinary real-parameter derivatives on the genuine
compact special-unitary configuration space. The cut sums are the full
product rule, counting every occurrence of a link. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Matrix Filter Set
namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation

open TruthMines.Core.LinearAlgebra

open WilsonGradient

variable {N : ℕ} {L : Fin 4 → ℕ}

/-- Right translation in precisely one link direction by the projected frame generator. -/
def linkMotion (hN : 0 < N) (e : Link4D L) (a : Fin N × Fin N)
    (t : ℝ) (U : GaugeConfig N L) : GaugeConfig N L :=
  U * Function.update (1 : GaugeConfig N L) e (sunExp (tracelessFrame a) (tracelessFrame_hermitian a)
    (tracelessFrame_trace hN a) t)

theorem linkMotion_apply (hN : 0 < N) (e : Link4D L) (a : Fin N × Fin N)
    (t : ℝ) (U : GaugeConfig N L) (j : Link4D L) :
    linkMotion hN e a t U j = if j = e then
      U j * sunExp (tracelessFrame a) (tracelessFrame_hermitian a)
        (tracelessFrame_trace hN a) t else U j := by
  by_cases h : j = e <;> simp [linkMotion, Pi.mul_apply, Function.update, h]

theorem linkMotion_zero (hN : 0 < N) (e : Link4D L) (a : Fin N × Fin N)
    (U : GaugeConfig N L) : linkMotion hN e a 0 U = U := by
  ext j
  have h : sunExp (tracelessFrame a) (tracelessFrame_hermitian a)
      (tracelessFrame_trace hN a) 0 = (1 : SUN N) := by
    apply Subtype.ext
    exact unitaryExp_zero _
  rw [linkMotion_apply, h]
  split_ifs <;> simp

theorem continuous_linkMotion (hN : 0 < N) (e : Link4D L) (a : Fin N × Fin N) :
    Continuous (fun p : ℝ × GaugeConfig N L => linkMotion hN e a p.1 p.2) := by
  apply continuous_pi
  intro j
  by_cases h : j = e
  · subst j
    simp only [linkMotion_apply, ↓reduceIte]
    apply ((continuous_apply e).comp continuous_snd).mul
    have hc : Continuous (fun t : ℝ =>
        sunExp (tracelessFrame a) (tracelessFrame_hermitian a) (tracelessFrame_trace hN a) t) := by
      apply Continuous.subtype_mk
      have hcExp : Continuous (fun t : ℝ => (1 : Mat N) * unitaryExp (tracelessFrame a) t) :=
        continuous_unitaryExpCurve (1 : Mat N) (tracelessFrame a)
      simpa using hcExp
    exact hc.comp continuous_fst
  · simp only [linkMotion_apply, h, ↓reduceIte]
    exact (continuous_apply j).comp continuous_snd

private theorem hasDerivAt_link (hN : 0 < N) (e j : Link4D L) (a : Fin N × Fin N)
    (U : GaugeConfig N L) (t : ℝ) :
    HasDerivAt (fun s => (linkMotion hN e a s U j).val)
      (if j = e then (linkMotion hN e a t U j).val * generator a else 0) t := by
  by_cases h : j = e
  · subst j
    simp only [linkMotion_apply, ↓reduceIte]
    apply hasDerivAt_pi.2
    intro i
    apply hasDerivAt_pi.2
    intro k
    exact hasDerivAt_unitaryExpCurve_entry (U e).val (tracelessFrame a) i k t
  · simp only [linkMotion_apply, h, ↓reduceIte]
    exact hasDerivAt_const t _

private theorem hasDerivAt_mulMat {A B : ℝ → Mat N} {t : ℝ} {A' B' : Mat N}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s => A s * B s) (A' * B t + A t * B') t :=
  (hasDerivWithinAt_matrix_mul (s := univ) hA.hasDerivWithinAt hB.hasDerivWithinAt).hasDerivAt univ_mem

private theorem hasDerivAt_adjointMat {A : ℝ → Mat N} {t : ℝ} {A' : Mat N}
    (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s => (A s)ᴴ) A'ᴴ t :=
  (hasDerivWithinAt_matrix_conjTranspose (s := univ) hA.hasDerivWithinAt).hasDerivAt univ_mem

theorem hasDerivAt_traceMat {A : ℝ → Mat N} {t : ℝ} {A' : Mat N}
    (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s => (A s).trace) A'.trace t := by
  exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    hasDerivAt_pi.1 (hasDerivAt_pi.1 hA i) i

private abbrev letterMatrix (U : GaugeConfig N L) (x : Link4D L × Bool) : Mat N :=
  (cond x.2 (U x.1) (U x.1)⁻¹).val

private def letterDerivative (U : GaugeConfig N L) (e : Link4D L) (T : Mat N)
    (x : Link4D L × Bool) : Mat N :=
  if x.1 = e then if x.2 then letterMatrix U x * T else -T * letterMatrix U x
  else 0

private theorem hasDerivAt_letter (hN : 0 < N) (e : Link4D L) (a : Fin N × Fin N)
    (U : GaugeConfig N L) (x : Link4D L × Bool) (t : ℝ) :
    HasDerivAt (fun s => letterMatrix (linkMotion hN e a s U) x)
      (letterDerivative (linkMotion hN e a t U) e (generator a) x) t := by
  rcases x with ⟨j,b⟩
  cases b
  · have h := hasDerivAt_adjointMat (hasDerivAt_link hN e j a U t)
    by_cases he : j = e
    · subst j
      simp [conjTranspose_mul, generator_skew] at h
      simp [letterDerivative, letterMatrix]
      exact h
    · simp only [he, ↓reduceIte, conjTranspose_zero] at h
      simp only [letterDerivative, he, ↓reduceIte]
      exact h
  · simpa [letterDerivative, letterMatrix] using hasDerivAt_link hN e j a U t

/-- A generator insertion at a particular signed occurrence of the differentiated link. -/
def insertion (U : GaugeConfig N L) (e : Link4D L) (T : Mat N) (c : LinkOccurrence L) : Mat N :=
  (charge e c.letter : ℂ) • (wordMatrix U (gapLeft c) * T * wordMatrix U (gapRight c))

/-- The actual complete derivative of a Wilson word, with ordered multiplicities. -/
def wordDerivative (U : GaugeConfig N L) (e : Link4D L) (T : Mat N) (w : Word L) : Mat N :=
  ((occurrences w).map (insertion U e T)).sum

private theorem insertion_head (U : GaugeConfig N L) (e : Link4D L) (T : Mat N)
    (x : Link4D L × Bool) (w : Word L) :
    insertion U e T ⟨[],x,w⟩ = letterDerivative U e T x * wordMatrix U w := by
  rcases x with ⟨j,b⟩
  by_cases he : j = e <;> cases b <;>
    simp [insertion, charge, orientation, gapLeft, gapRight, letterDerivative, he,
      wordMatrix_cons, wordMatrix_nil, mul_assoc, letterMatrix]

private theorem insertion_prepend (U : GaugeConfig N L) (e : Link4D L) (T : Mat N)
    (x : Link4D L × Bool) (c : LinkOccurrence L) :
    insertion U e T (c.prepend x) = letterMatrix U x * insertion U e T c := by
  cases h : c.letter.2 <;>
    simp [insertion, gapLeft, gapRight, Occurrence.prepend, h, wordMatrix_cons, mul_assoc, letterMatrix]

private theorem wordDerivative_cons (U : GaugeConfig N L) (e : Link4D L) (T : Mat N)
    (x : Link4D L × Bool) (w : Word L) :
    wordDerivative U e T (x :: w) = letterDerivative U e T x * wordMatrix U w +
      letterMatrix U x * wordDerivative U e T w := by
  simp only [wordDerivative, occurrences, List.map_cons, List.map_map, List.sum_cons,
    Function.comp_def, insertion_head, insertion_prepend, List.sum_map_mul_left]

theorem hasDerivAt_wordMatrix (hN : 0 < N) (e : Link4D L) (a : Fin N × Fin N)
    (U : GaugeConfig N L) (w : Word L) (t : ℝ) :
    HasDerivAt (fun s => wordMatrix (linkMotion hN e a s U) w)
      (wordDerivative (linkMotion hN e a t U) e (generator a) w) t := by
  induction w with
  | nil =>
    simp only [wordMatrix_nil, wordDerivative, occurrences, List.map_nil, List.sum_nil]
    exact hasDerivAt_const t (1 : Mat N)
  | cons x w ih =>
    simpa only [wordMatrix_cons, wordDerivative_cons] using
      hasDerivAt_mulMat (hasDerivAt_letter hN e a U x t) ih

/-- Normalized trace with a generator insertion at the beginning of the word. -/
def markedCharacter (U : GaugeConfig N L) (T : Mat N) (w : Word L) : ℂ :=
  (T * wordMatrix U w).trace / (N : ℂ)

/-- The word derivative, expressed on cyclically rotated words. -/
def characterDerivative (U : GaugeConfig N L) (e : Link4D L) (T : Mat N) (w : Word L) : ℂ :=
  ((occurrences w).map (fun c => (charge e c.letter : ℂ) *
    markedCharacter U T (rotate c))).sum

private theorem trace_insertion (U : GaugeConfig N L) (e : Link4D L) (T B : Mat N)
    (c : LinkOccurrence L) :
    (B * insertion U e T c).trace / (N : ℂ) =
      (charge e c.letter : ℂ) *
        ((B * wordMatrix U (gapLeft c) * T * wordMatrix U (gapRight c)).trace / (N : ℂ)) := by
  simp [insertion, Matrix.trace_smul, smul_eq_mul, mul_assoc, mul_div_assoc]

theorem markedDerivative (U : GaugeConfig N L) (e : Link4D L) (T B : Mat N)
    (w : Word L) :
    (B * wordDerivative U e T w).trace / (N : ℂ) =
      ((occurrences w).map (fun c => (charge e c.letter : ℂ) *
        ((B * wordMatrix U (gapLeft c) * T * wordMatrix U (gapRight c)).trace / (N : ℂ)))).sum := by
  unfold wordDerivative
  generalize occurrences w = l
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,Matrix.trace_add,add_div,ih,trace_insertion]

theorem characterDerivative_eq (U : GaugeConfig N L) (e : Link4D L) (T : Mat N)
    (w : Word L) :
    (wordDerivative U e T w).trace / (N : ℂ) = characterDerivative U e T w := by
  have h := markedDerivative U e T (1 : Mat N) w
  simp only [one_mul, mul_assoc, Matrix.trace_mul_comm (wordMatrix U (gapLeft _))] at h
  simpa [characterDerivative, markedCharacter, rotate, wordMatrix_append, mul_assoc] using h

theorem hasDerivAt_wordCharacter (hN : 0 < N) (e : Link4D L) (a : Fin N × Fin N)
    (U : GaugeConfig N L) (w : Word L) (t : ℝ) :
    HasDerivAt (fun s => wordCharacter (linkMotion hN e a s U) w)
      (characterDerivative (linkMotion hN e a t U) e (generator a) w) t := by
  rw [← characterDerivative_eq]
  exact (hasDerivAt_traceMat (hasDerivAt_wordMatrix hN e a U w t)).div_const _

theorem hasDerivAt_markedCharacter (hN : 0 < N) (e : Link4D L) (a : Fin N × Fin N)
    (B : Mat N) (U : GaugeConfig N L) (w : Word L) (t : ℝ) :
    HasDerivAt (fun s => markedCharacter (linkMotion hN e a s U) B w)
      ((B * wordDerivative (linkMotion hN e a t U) e (generator a) w).trace / (N : ℂ)) t := by
  have h := hasDerivAt_mulMat (hasDerivAt_const t B) (hasDerivAt_wordMatrix hN e a U w t)
  simpa [markedCharacter] using (hasDerivAt_traceMat h).div_const (N : ℂ)

/-- Complete derivative of a product of normalized Wilson characters. -/
def familyDerivative (U : GaugeConfig N L) (e : Link4D L) (T : Mat N) (s : LoopFamily L) : ℂ :=
  ((occurrences s).map (fun c => characterDerivative U e T c.letter *
    familyCharacter U (c.pre ++ c.post))).sum

theorem familyDerivative_cons (U : GaugeConfig N L) (e : Link4D L) (T : Mat N)
    (w : Word L) (s : LoopFamily L) :
    familyDerivative U e T (w :: s) =
      characterDerivative U e T w * familyCharacter U s +
      wordCharacter U w * familyDerivative U e T s := by
  simp only [familyDerivative, occurrences, List.map_cons, List.map_map, List.sum_cons,
    Occurrence.prepend, Function.comp_def, List.cons_append, List.nil_append,
    familyCharacter_cons, mul_left_comm (characterDerivative U e T _),
    List.sum_map_mul_left]

theorem hasDerivAt_familyCharacter (hN : 0 < N) (e : Link4D L) (a : Fin N × Fin N)
    (U : GaugeConfig N L) (s : LoopFamily L) (t : ℝ) :
    HasDerivAt (fun r => familyCharacter (linkMotion hN e a r U) s)
      (familyDerivative (linkMotion hN e a t U) e (generator a) s) t := by
  induction s with
  | nil => simpa [familyCharacter, familyDerivative, occurrences] using hasDerivAt_const t (1 : ℂ)
  | cons w s ih =>
    simpa only [familyCharacter_cons, familyDerivative_cons] using
      (hasDerivAt_wordCharacter hN e a U w t).fun_mul ih

theorem continuous_insertion (e : Link4D L) (T : Mat N) (c : LinkOccurrence L) :
    Continuous (fun U : GaugeConfig N L => insertion U e T c) := by
  unfold insertion
  exact (((continuous_wordMatrix (gapLeft c)).matrix_mul continuous_const).matrix_mul
    (continuous_wordMatrix (gapRight c))).const_smul (charge e c.letter : ℂ)

theorem continuous_wordDerivative (e : Link4D L) (T : Mat N) (w : Word L) :
    Continuous (fun U : GaugeConfig N L => wordDerivative U e T w) := by
  unfold wordDerivative
  exact continuous_list_sum _ (fun c _ => continuous_insertion e T c)

theorem continuous_markedCharacter (T : Mat N) (w : Word L) :
    Continuous (fun U : GaugeConfig N L => markedCharacter U T w) :=
  ((continuous_const.matrix_mul (continuous_wordMatrix w)).matrix_trace).div_const _

theorem continuous_characterDerivative (e : Link4D L) (T : Mat N) (w : Word L) :
    Continuous (fun U : GaugeConfig N L => characterDerivative U e T w) := by
  simp_rw [← characterDerivative_eq]
  exact ((continuous_wordDerivative e T w).matrix_trace).div_const _

theorem continuous_familyDerivative (e : Link4D L) (T : Mat N) (s : LoopFamily L) :
    Continuous (fun U : GaugeConfig N L => familyDerivative U e T s) := by
  unfold familyDerivative
  exact continuous_list_sum _ (fun c _ =>
    (continuous_characterDerivative e T c.letter).mul (continuous_familyCharacter (c.pre ++ c.post)))

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation
