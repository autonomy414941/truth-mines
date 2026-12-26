module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeModes

/-!
# The two smooth latitude kernels, including zero and both signs of the mode
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Latitude
open Filter Set Topology
open scoped ContDiff RealInnerProductSpace


/-- Spin-two and spin-zero amplitudes of the incident data. -/
def amplitude (k : ℤ) (f : Fn) (hf : Regular f) := weight k * restrict f hf
def lapseAmplitude (k : ℤ) (w : Fn) (hw : Regular w) := radial ^ k.natAbs * restrict w hw

theorem second_moment_kernel {b : ℝ} (hb : |b| < 1) (k : ℤ)
    {f g : Fn} (hf : Regular f) (hg : Regular g)
    (eq : PairEquation b (2*k) (1-b^2) (amplitude k f hf) (amplitude (-k) g hg)) :
    ∀ z ∈ inside, f z = 0 ∧ g z = 0 :=
  even_zero hb ⟨by nlinarith [(abs_lt.mp hb).1, (abs_lt.mp hb).2], le_rfl⟩ k hf hg eq

theorem first_moment_kernel {b : ℝ} (hb : |b| < 1) (k : ℤ)
    {f g w : Fn} (hf : Regular f) (hg : Regular g) (hw : Regular w)
    (eq : FirstMoment b (2*k) (amplitude k f hf) (amplitude (-k) g hg)
      (lapseAmplitude k w hw)) :
    ∀ z ∈ inside, f z = 0 ∧ g z = 0 ∧ w z = 0 := by
  have hδ : halfGap b ∈ Icc 0 (1-b^2) := by
    unfold halfGap
    constructor <;> nlinarith [(abs_lt.mp hb).1, (abs_lt.mp hb).2]
  have hs := even_zero hb hδ k hf hg eq.reduce
  have ha : amplitude k f hf = 0 := by
    rw [amplitude, restrict_zero hf (fun z hz => (hs z hz).1), mul_zero]
  have hg' : amplitude (-k) g hg = 0 := by
    rw [amplitude, restrict_zero hg (fun z hz => (hs z hz).2), mul_zero]
  have hw' := eq.lapse hb ha hg'
  intro z hz
  refine ⟨(hs z hz).1, (hs z hz).2, ?_⟩
  have he := congrArg (ev ⟨z,hz⟩) hw'
  rw [lapseAmplitude, map_mul, map_pow, ev_restrict, map_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (radial_ne _))

end TruthMines.SubextremalKerrHorizonGluing.Latitude
