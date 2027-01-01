module

public import TruthMines.Results.AverageTrace.Alignment

/-!
# Short ordinary experiments and tests insensitive to the continuation
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests

variable {p : Parameter} {m i W B : ℕ}

/-- First mismatch, indexed from zero. -/
def splitAt {ι : Type} (x y : List ι) (i : ℕ) :=
  x.take i = y.take i ∧ x.take (i+1) ≠ y.take (i+1)

def cut (W : ℕ) (f : Test) : Test := fun x => f (x.take W)

lemma cut_bounded {f : Test} (hf : bounded f) (W : ℕ) : bounded (cut W f) :=
  fun _ => hf _

/-- A concrete obstruction in the ordinary, unshifted deletion channel. -/
def hard (p : Parameter) (m W i : ℕ) (x y : Bits) :=
  ∀ f : Test, bounded f →
    |probe p x (cut W f) i - probe p y (cut W f) i| ≤ 3 * precision m

/-- The window, together with all the advances incurred in shift removal,
lies well inside a typical read of B bits. -/
structure Scale (p : Parameter) where
  b : Marker p
  k : ℕ
  hk : 0 < k
  m : ℕ
  L : ℕ
  D : ℕ
  W : ℕ
  B : ℕ
  enough : k*b.C ≤ D
  buffer : m*L ≤ D
  room : 2*D < B
  smooth : 4 * (↑(2*(k*b.C)):ℝ)^2 ≤ variance p L
  window : (↑(m*L + m*(2*(k*b.C)) + 2*(k*b.C) + W):ℝ) ≤ rate p / 2 * B
  short : exp (-(rate p / 2)^2*B/8) ≤ gap m / 32

namespace Scale

variable (s : Scale p)

def eta := gap s.m / 32

lemma eta_pos : 0 < s.eta := div_pos (gap_pos _) (by norm_num)

/-- Hardness simultaneously at all starting points in the common prefix. -/
def exceptional :=
  ∃ x y : Bits, x.length = s.D+s.B ∧ y.length = s.D+s.B ∧ splitAt x y s.D ∧
    ∀ z ≤ s.D, hard p s.m s.W (s.m*s.L) (x.drop z) (y.drop z)

lemma separated (h : ¬ s.exceptional) {x y : Bits} (hx : x.length = s.D+s.B)
    (hy : y.length = s.D+s.B) (hs : splitAt x y s.D) :
    ∃ z ≤ s.D, ∃ f : Test, bounded f ∧ 3 * precision s.m <
      |probe p (x.drop z) (cut s.W f) (s.m*s.L) -
        probe p (y.drop z) (cut s.W f) (s.m*s.L)| := by
  have hn : ¬ ∀ z ≤ s.D, hard p s.m s.W (s.m*s.L) (x.drop z) (y.drop z) :=
    fun hh => h ⟨x,y,hx,hy,hs,hh⟩
  unfold hard at hn
  push Not at hn
  exact hn

lemma localize {x : Bits} (hx : s.B ≤ x.length)
    (hi : i ≤ s.m*s.L + s.m*(2*(s.k*s.b.C)) + 2*(s.k*s.b.C)) {f : Test} (hf : bounded f) (y : Bits) :
    |probe p (x ++ y) (cut s.W f) i - probe p x (cut s.W f) i| ≤ 2 * s.eta := by
  unfold probe
  rw [trace_append]
  have hb : (↑(i+s.W):ℝ) ≤ rate p / 2 * x.length := by
    exact (Nat.cast_le.mpr (Nat.add_le_add_right hi _)).trans (s.window.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx) (half_pos (rate_pos p)).le))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((short_tail p x hb).trans
    ((exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr hx)
        (sq_nonneg (rate p / 2))])).trans s.short)) (by norm_num))
  refine bad_mean (fun _ => abs_mean _ fun _ _ => hf _) (fun _ => hf _) ?_
  intro a _ ha
  have hh : i+s.W ≤ a.length := le_of_not_gt ha
  have he (z : Bits) : cut s.W f ((a ++ z).drop i) = cut s.W f (a.drop i) :=
    congrArg f (slice_first hh)
  simp only [he,Experiment.point_const]

lemma shifted_localize {x : Bits} (hx : s.B ≤ x.length) (u : Bits)
    (hi : i ≤ s.m*s.L + s.m*(2*(s.k*s.b.C))) {f : Test} (hf : bounded f) (y : Bits) :
    |advance (s.b.shiftLaw s.k u) (probe p (x ++ y) (cut s.W f)) i -
      advance (s.b.shiftLaw s.k u) (probe p x (cut s.W f)) i| ≤ 2 * s.eta := by
  unfold advance
  rw [← Experiment.sub]
  apply abs_mean
  intro j hj
  have := s.b.shift_spread s.k u j hj
  exact s.localize hx (by omega) hf y

end Scale

end

end TruthMines.Results.AverageTrace
