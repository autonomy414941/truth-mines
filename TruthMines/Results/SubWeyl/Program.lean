module

public import TruthMines.Results.SubWeyl.Difference
public import TruthMines.Results.SubWeyl.Dual

/-!
# Iterating local operations

Acceptance of a window involves only smoothness, size, difference and
one-dimensional Fourier transform. The two windows need not belong
to the same phase family.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology

def Base (L : Scale) : Test := fun _ f => Tame L f ∧ ∀ᶠ n in L.F, Smooth (f n)

def Flip (L : Scale) (V : Test) (u : ℝ) (f : Window) : Prop :=
  ∃ p : ℕ → ℝ, ∃ F : Window, L.Size (fun n => |p n|) u ∧ V u F ∧
    Accurate L (outputs f p) F ∧ (0 < u → ∀ᶠ n in L.F, F n 0 = 0)

def Shift (L : Scale) (V : Test) (u : ℝ) (f : Window) : Prop :=
  ∀ (h : ℕ → ℝ) (s : ℝ), L.Size (fun i => |h i|) (-s) → 0 ≤ s →
    (0 < u → 0 < s) → V (max 0 (u-s)) (delta f h)

def Accept (L : Scale) : Word → Test
  | .start => Base L
  | .A w => fun u f => Base L u f ∧ Flip L (Base L) u f ∧ Shift L (Accept L w) u f
  | .B w => fun u f => Base L u f ∧ Flip L (Accept L w) u f

variable {L : Scale} {u : ℝ} {w : Word} {f g : Window}

theorem Accept.base (h : Accept L w u f) : Base L u f := by
  cases w with
  | start => exact h
  | A _ | B _ => exact h.1

theorem base_mild (L : Scale) : Mild L (Base L) := fun _ _ h => h.1

theorem accept_mild (L : Scale) (w : Word) : Mild L (Accept L w) :=
  fun _ _ h => h.base.1

theorem Base.congr (h : Base L u f) (e : f =ᶠ[L.F] g) : Base L u g := by
  obtain ⟨⟨r,hr,he⟩,hs⟩ := h
  refine ⟨⟨r,hr,?_⟩,?_⟩
  · filter_upwards [he,e] with i hi ei using ei ▸ hi
  · filter_upwards [hs,e] with i hi ei using ei ▸ hi

theorem Flip.congr {V : Test} (h : Flip L V u f) (e : f =ᶠ[L.F] g) : Flip L V u g := by
  obtain ⟨p,F,hp,hf,he,hz⟩ := h
  refine ⟨p,F,hp,hf,?_,hz⟩
  intro a
  filter_upwards [he a,e] with i hi ei
  simpa only [outputs,ei] using hi

theorem Accept.congr (h : Accept L w u f) (e : f =ᶠ[L.F] g) : Accept L w u g := by
  induction w generalizing u f g with
  | start => exact h.base.congr e
  | B w _ => exact ⟨h.base.congr e,h.2.congr e⟩
  | A w ih =>
    refine ⟨h.base.congr e,h.2.1.congr e,?_⟩
    intro p s hp hs ht
    apply ih (h.2.2 p s hp hs ht)
    filter_upwards [e] with i ei
    unfold delta
    rw [ei]

theorem Word.good (w : Word) : w.pair.Good := by
  induction w with
  | start => exact Pair.good_easy
  | A _ ih => exact ih.diff
  | B _ ih => exact ih.dual

theorem iterate_pairs (L : Scale) (A : Angle) (w : Word) :
    Estimate L A (Accept L w) w.pair := by
  induction w with
  | start => exact easy_estimate (base_mild L)
  | B w ih =>
    have ht : Transform L (Accept L (.B w)) (Accept L w) := by
      intro u f h _
      exact ⟨h.1.2,h.2⟩
    exact estimate_dual (accept_mild _ _) ht ih
  | A w ih =>
    have ht : Transform L (Accept L (.A w)) (Base L) := by
      intro u f h _
      exact ⟨h.1.2,h.2.1⟩
    have hd : Difference L (Accept L (.A w)) (Accept L w) := by
      intro u f h _
      exact h.2.2
    exact estimate_diff w.good (accept_mild _ _) (basic_dual (base_mild _) ht) hd ih

end TruthMines.Results.SubWeyl
