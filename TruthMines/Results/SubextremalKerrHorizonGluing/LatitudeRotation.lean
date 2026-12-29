module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeEuler
public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeFour
public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudePhase
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Boundary flux and rigidity for rotating modes
-/

@[expose] public section
noncomputable section

namespace TruthMines.SubextremalKerrHorizonGluing.Latitude

open Filter Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ## Boundary form of the fourth derivative -/

section LatitudeFlux

abbrev second (f : Fn) := slope (slope f)
abbrev third (f : Fn) := slope (second f)
abbrev fourth (f : Fn) := slope (third f)

lemma slope_regular {f : Fn} (hf : Regular f) : Regular (slope f) :=
  hf.derivWithin (uniqueDiffOn_Icc (by norm_num)) (by simp)

def flat (f : Fn) (x : ℝ) : Prop :=
  f x = 0 ∧ slope f x = 0 ∧ second f x = 0 ∧ third f x = 0

def flux (f g : Fn) : Fn := fun z =>
  third f z * star (g z) - second f z * star (slope g z) +
    slope f z * star (second g z) - f z * star (third g z)

def balance (f g : Fn) : Fn := fun z =>
  fourth f z * star (g z) - f z * star (fourth g z)

variable {f g : Fn} (hf : Regular f) (hg : Regular g)

include hf hg in
theorem flux_deriv {x : ℝ} (hx : x ∈ inside) :
    HasDerivAt (flux f g) (balance f g x) x := by
  have hf₁ := slope_regular hf
  have hf₂ := slope_regular hf₁
  have hf₃ := slope_regular hf₂
  have hg₁ := slope_regular hg
  have hg₂ := slope_regular hg₁
  have hg₃ := slope_regular hg₂
  have h := ((((derivative hf₃ hx).mul (derivative hg hx).star).sub
    ((derivative hf₂ hx).mul (derivative hg₁ hx).star)).add
      ((derivative hf₁ hx).mul (derivative hg₂ hx).star)).sub
        ((derivative hf hx).mul (derivative hg₃ hx).star)
  convert h using 1
  · rfl
  · unfold balance fourth third second
    ring

include hf hg in
lemma flux_continuous : ContinuousOn (flux f g) segment := by
  have hf₁ := slope_regular hf
  have hf₂ := slope_regular hf₁
  have hf₃ := slope_regular hf₂
  have hg₁ := slope_regular hg
  have hg₂ := slope_regular hg₁
  have hg₃ := slope_regular hg₂
  exact (((hf₃.continuousOn.mul hg.continuousOn.star).sub
    (hf₂.continuousOn.mul hg₁.continuousOn.star)).add
      (hf₁.continuousOn.mul hg₂.continuousOn.star)).sub
        (hf.continuousOn.mul hg₃.continuousOn.star)

include hf hg in
theorem balance_rigidity (h₁ : flat f 1) (h₂ : flat g (-1)) (b : ℝ)
    (h : ∀ x ∈ inside, b * (balance f g x).im ≤ 0) :
    ∀ x ∈ inside, b * (balance f g x).im = 0 := by
  let J := fun z => b * (flux f g z).im
  have hj : ContinuousOn J segment := continuousOn_const.mul
    (Complex.imCLM.continuous.comp_continuousOn (flux_continuous hf hg))
  have hd (x : ℝ) (hx : x ∈ inside) :
      HasDerivAt J (b * (balance f g x).im) x :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (flux_deriv hf hg hx)).const_mul b
  have hm : AntitoneOn J segment := antitoneOn_of_deriv_nonpos (convex_Icc _ _) hj
    (by
      rw [interior_Icc]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (by
      rw [interior_Icc]
      exact fun x hx => (hd x hx).deriv.le.trans (h x hx))
  have hL : J (-1) = 0 := by simp [J, flux, h₂.1, h₂.2.1, h₂.2.2.1, h₂.2.2.2]
  have hR : J 1 = 0 := by simp [J, flux, h₁.1, h₁.2.1, h₁.2.2.1, h₁.2.2.2]
  have he : EqOn J (fun _ => 0) segment := fun x hx =>
    le_antisymm ((hm (left_mem_Icc.mpr (by norm_num)) hx hx.1).trans hL.le)
      (hR.ge.trans (hm hx (right_mem_Icc.mpr (by norm_num)) hx.2))
  intro x hx
  exact (hd x hx).unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    (he.eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2)))

end LatitudeFlux

/-! ## Factoring a zero of order at least four at one pole -/

def weighted (s : ℝ) (n : ℕ) (f : Fn) : Fn := fun z => (s+z)^n • f z

lemma weighted_regular {f : Fn} (hf : Regular f) (s : ℝ) (n : ℕ) :
    Regular (weighted s n f) :=
  ((contDiffOn_const.add contDiffOn_id).pow n).smul hf

lemma weighted_step {f g : Fn} (hf : Regular f) (s : ℝ) (n : ℕ)
    (h : EqOn g (weighted s (n+1) f) segment) :
    EqOn (slope g) (weighted s n (euler s (n+1) f)) segment := by
  intro z hz
  have h₁ : HasDerivWithinAt (fun x : ℝ => s+x) 1 segment z :=
    ((hasDerivAt_id' z).const_add s).hasDerivWithinAt
  have h₂ := ((h₁.pow (n+1)).smul
    (hf.differentiableOn (by simp) z hz).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) z hz)
  change derivWithin g segment z = _
  rw [derivWithin_congr h (h hz)]
  erw [h₂]
  simp only [Pi.pow_apply, weighted, euler, slope, Nat.add_sub_cancel, mul_one, smul_add,
    ← mul_smul, pow_succ]
  rw [mul_comm ((n+1 : ℕ) : ℝ)]

theorem weighted_flat_fourth {f : Fn} (hf : Regular f) (s : ℝ) (n : ℕ)
    (hs : -s ∈ segment) :
    flat (weighted s (n+4) f) (-s) ∧
    EqOn (fourth (weighted s (n+4) f)) (weighted s n (four s s n (n+2) f)) segment := by
  have h₁ := weighted_step hf s (n+3) (g := weighted s (n+4) f) (fun _ _ => rfl)
  have hf₁ := euler_regular hf s (n+4)
  have h₂ := weighted_step hf₁ s (n+2) h₁
  have hf₂ := euler_regular hf₁ s (n+3)
  have h₃ := weighted_step hf₂ s (n+1) h₂
  have hf₃ := euler_regular hf₂ s (n+2)
  have h₄ := weighted_step hf₃ s n h₃
  refine ⟨?_, ?_⟩
  · unfold flat third second
    rw [h₃ hs, h₂ hs, h₁ hs]
    simp [weighted]
  · exact h₄

/-! ## Rigidity of the coupled helicity equations in the rotating case -/

/-- After the pole factors have been taken out, the only off-diagonal
coupling is multiplication by a single frequency and an exponential. -/
def System (b m δ s t : ℝ) (n p : ℕ) (f g : Fn) : Prop :=
  ∀ z ∈ inside,
    four s (-1) n p f z = -coupling b m δ z * g z ∧
    four t 1 n p g z = -coupling b m δ (-z) * f z

private lemma flux_im (A B C D : ℝ) (x y l r : ℂ) :
    ((A • (-l * y)) * star (B • y) - (C • x) * star (D • (-r * x))).im =
      -(A * B * l.im * ‖y‖ ^ 2 + C * D * r.im * ‖x‖ ^ 2) := by
  have h : (A • (-l * y)) * star (B • y) - (C • x) * star (D • (-r * x)) =
      -↑A * ↑B * l * (y * star y) + ↑C * ↑D * star r * (x * star x) := by
    simp only [Complex.real_smul, Complex.star_def, map_mul, map_neg, Complex.conj_ofReal]
    ring
  rw [h, Complex.star_def, Complex.mul_conj', Complex.mul_conj']
  simp [Complex.mul_im, Complex.mul_re, pow_two]
  ring

theorem rotating_zero {b m δ : ℝ} (hb : |b| < 1) (hδ : δ ∈ Icc 0 (1-b^2)) (hb0 : b ≠ 0) (hm : 2 ≤ m)
    {n : ℕ} (hn : Even n) {f g : Fn} (hf : Regular f) (hg : Regular g)
    (h : System b m δ (-1) 1 n (n+2) f g) :
    ∀ z ∈ inside, f z = 0 ∧ g z = 0 := by
  let F := weighted (-1) (n+4) f
  let G := weighted 1 (n+4) g
  obtain ⟨hF, dF⟩ := weighted_flat_fourth hf (-1) n (by norm_num [segment])
  obtain ⟨hG, dG⟩ := weighted_flat_fourth hg 1 n (by norm_num [segment])
  have hF' : flat F 1 := by simpa [F] using hF
  let A := fun z => (-1+z)^n * (1+z)^(n+4) * (b * (coupling b m δ z).im)
  let B := fun z => (-1+z)^(n+4) * (1+z)^n * (b * (coupling b m δ (-z)).im)
  have hp (z : ℝ) (hz : z ∈ inside) : 0 < A z ∧ 0 < B z := by
    have hl : -1+z ≠ 0 := by linarith [hz.2]
    have hl' := hn.pow_pos hl
    have hl'' := (hn.add (by decide : Even 4)).pow_pos hl
    have hr : 0 < 1+z := by linarith [hz.1]
    have hc := coupling_sign hb hδ hb0 hm (abs_lt.mpr hz).le
    have hc' := coupling_sign hb hδ hb0 hm (z := -z) (by rw [abs_neg]; exact (abs_lt.mpr hz).le)
    unfold A B
    constructor <;> positivity
  have he (z : ℝ) (hz : z ∈ inside) :
      b * (balance F G z).im = -(A z * ‖g z‖ ^ 2 + B z * ‖f z‖ ^ 2) := by
    have hz' := Ioo_subset_Icc_self hz
    unfold balance F G
    rw [dF hz', dG hz']
    simp only [weighted, (h z hz).1, (h z hz).2, flux_im]
    unfold A B
    ring
  have hid := balance_rigidity (weighted_regular hf (-1) (n+4))
    (weighted_regular hg 1 (n+4)) hF' hG b (fun z hz => by
      rw [he z hz]
      obtain ⟨h₁, h₂⟩ := hp z hz
      exact neg_nonpos.mpr (by positivity))
  intro z hz
  have h0 := hid z hz
  rw [he z hz] at h0
  obtain ⟨h₁, h₂⟩ := hp z hz
  constructor
  · by_contra hx
    have hx' := norm_pos_iff.mpr hx
    have ha : 0 < A z * ‖g z‖ ^ 2 + B z * ‖f z‖ ^ 2 := by positivity
    linarith
  · by_contra hy
    have hy' := norm_pos_iff.mpr hy
    have ha : 0 < A z * ‖g z‖ ^ 2 + B z * ‖f z‖ ^ 2 := by positivity
    linarith

end TruthMines.SubextremalKerrHorizonGluing.Latitude
