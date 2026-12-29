module

public import TruthMines.Results.MetricVoting.ThreeTypes.Maximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A chord bounds the prefix averages at a maximizing choice

The maximizing choice may use a mixture on any axis. If replacing
the mixed axis by the longer interval is insufficient compensation
for shortening the first interval, move the mixture to the first axis.
-/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes.Mix

variable {F G H : Axis} {m A B C d p D τ t u : ℝ}

theorem on_chord (slope : H.pre C - H.pre d = τ*(C-d)) (q : ℝ) :
    blend q (H.pre C) (H.pre d) = H.pre d + τ*(blend q C d - d) := by
  unfold blend
  linarith only [congrArg (fun x : ℝ => x*q) slope]

private theorem interpolation (le : d ≤ D) (high : D ≤ C) (lt : d < C) :
    ∃ q, 0 ≤ q ∧ q ≤ 1 ∧ blend q C d = D := by
  have pos := sub_pos.mpr lt
  refine ⟨(D-d)/(C-d),div_nonneg (sub_nonneg.mpr le) pos.le,
    (div_le_one pos).mpr (sub_le_sub high le_rfl),?_⟩
  unfold blend
  linarith only [div_mul_cancel₀ (D-d) pos.ne']

private theorem chord_bound (fit : Fits F G H m A B C d p)
    (best : Upper F G H m (score F G H A B C d p))
    (other : Upper G H F m (score F G H A B C d p))
    (eq : blend p C d = D) (low : d < D) (high : D < C)
    (slope : H.pre C - H.pre d = τ*(C-d)) (hu : 0 ≤ u) (le : u ≤ A) :
    F.pre u ≤ F.pre A + τ*(u-A) := by
  have total : A+B+D=2*m := eq ▸ fit.eq
  have he := on_chord slope p
  rw [eq] at he
  rcases le_or_gt (D+A-u) C with h|h
  · obtain ⟨q,hq,hq',mix⟩ := interpolation (show d ≤ D+A-u by linarith) h (low.trans high)
    have hfit : Fits F G H m u B C d q :=
      ⟨fit.x.shorten hu le,fit.y,fit.z,fit.lo,fit.le,hq,hq',by linarith only [mix,total]⟩
    have e := best _ _ _ _ _ hfit
    have he' := on_chord slope q
    rw [mix] at he'
    unfold score at e
    linarith only [he,he',e]
  obtain ⟨q,hq,hq',mix⟩ := interpolation (show u ≤ D+A-C by linarith)
    (show D+A-C ≤ A by linarith) (show u < A by linarith)
  have pos : 0 < 1-q := by
    rcases hq'.eq_or_lt with he|hl
    · simp [he,blend] at mix
      linarith
    exact sub_pos.mpr hl
  have hfit : Fits G H F m B C A u q :=
    ⟨fit.y,fit.z,fit.x,hu,le,hq,hq',by linarith only [mix,total]⟩
  have e := other _ _ _ _ _ hfit
  unfold score at e
  rw [he] at e
  unfold blend at mix e
  apply le_of_mul_le_mul_left _ pos
  linarith only [e,slope,congrArg (fun x : ℝ => x*τ) mix]

theorem terminal (fit : Fits F G H m A B C d p)
    (best : Upper F G H m (score F G H A B C d p))
    (other : Upper G H F m (score F G H A B C d p))
    (eq : blend p C d = D) (low : d < D) (high : D < C)
    (slope : H.pre C - H.pre d = τ*(C-d)) (hu : 0 ≤ u) (lt : u < A) :
    F.pre A + τ*u ≤ mean F.f u A := by
  have he := chord_bound fit best other eq low high slope hu lt.le
  unfold Axis.pre at he ⊢
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linarith only [mul_le_mul_of_nonneg_left he hu,mean_split F.cont 0 u A]

end TruthMines.MetricVoting.ThreeTypes.Mix
