/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpOpticalEscape.Fermi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

open Set Filter Topology Real
open scoped ContDiff
namespace TruthMines.Results.SharpOpticalEscape
noncomputable section

/-! We prescribe transverse derivatives in an actual open strip.
Only the curvature of the base and the second normal derivative of log lapse
remain to be chosen after fixing the geodesic and both first derivatives. -/

private def poly (f p q : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  f z.1 + p z.1 * z.2 + q z.1 * z.2 ^ 2 / 2

private theorem poly_smooth {f p q : ℝ → ℝ} {s : ℝ} (y : ℝ)
    (hf : ContDiffAt ℝ ∞ f s) (hp : ContDiffAt ℝ ∞ p s) (hq : ContDiffAt ℝ ∞ q s) :
    ContDiffAt ℝ ∞ (poly f p q) (s,y) := by
  have h₁ := hf.comp (s,y) (contDiffAt_fst (E := ℝ) (F := ℝ))
  have h₂ := hp.comp (s,y) (contDiffAt_fst (E := ℝ) (F := ℝ))
  have h₃ := hq.comp (s,y) (contDiffAt_fst (E := ℝ) (F := ℝ))
  unfold poly
  exact (h₁.add (h₂.mul contDiffAt_snd)).add
    ((h₃.mul (contDiffAt_snd.pow 2)).div_const 2)

private theorem poly_first {f p q : ℝ → ℝ} {s : ℝ} (y : ℝ)
    (hf : ContDiffAt ℝ ∞ f s) (hp : ContDiffAt ℝ ∞ p s) (hq : ContDiffAt ℝ ∞ q s) :
    normal (poly f p q) (s,y) = p s + q s * y := by
  rw [normal_eq (poly_smooth y hf hp hq)]
  apply HasDerivAt.deriv
  convert ((hasDerivAt_const y (f s)).add ((hasDerivAt_id' y).const_mul (p s))).add
    ((((hasDerivAt_id' y).pow 2).const_mul (q s)).div_const 2) using 1
  · rfl
  · ring

private theorem poly_second {f p q : ℝ → ℝ} {s : ℝ}
    (hf : ContDiffAt ℝ ∞ f s) (hp : ContDiffAt ℝ ∞ p s) (hq : ContDiffAt ℝ ∞ q s) :
    normal (normal (poly f p q)) (s,0) = q s := by
  rw [normal_eq (normal_smooth (poly_smooth 0 hf hp hq))]
  simp_rw [poly_first _ hf hp hq]
  simp

private def tube (L c U k : ℝ → ℝ) (e : ℝ) : Strip where
  J := poly (fun _ => 1) c (fun s => -k s)
  l := poly L c (fun s => e - U s - c s ^ 2)

private theorem positive_block {k u v e : ℝ} (he : 0 < e) (hk : e < k)
    (hn : u ^ 2 + v ^ 2 < (k - e) ^ 2) :
    0 < u + (e - u) ∧ 0 < k - u ∧ 0 < k - (e - u) ∧
      v ^ 2 < (k - u) * (k - (e - u)) := by
  have hu : u ^ 2 < (k - e) ^ 2 := by linarith [sq_nonneg v]
  have h₁ := le_of_sq_le_sq hu.le (sub_nonneg.mpr hk.le)
  have h₂ : -u < k - e := by nlinarith
  have hdet : v ^ 2 < (k - u) * (k - (e - u)) := by
    -- Strict slack in the norm is used below.
    nlinarith only [hn, mul_pos he (show 0 < k - e + u by linarith)]
  exact ⟨by linarith, by linarith, by linarith, hdet⟩

/-- Smoothness of the four functions used in the transverse polynomials. -/
def Profiles (L c U k : ℝ → ℝ) (s : ℝ) : Prop :=
  ContDiffAt ℝ ∞ L s ∧ ContDiffAt ℝ ∞ c s ∧ ContDiffAt ℝ ∞ U s ∧ ContDiffAt ℝ ∞ k s

private theorem jets {L c U k : ℝ → ℝ} {s : ℝ} (e : ℝ) (h : Profiles L c U k s) :
    let g := tube L c U k e
    g.J (s,0) = 1 ∧ normal g.J (s,0) = c s ∧ g.across s = c s ∧
    g.K s = k s ∧ g.Hyy s = e - U s := by
  obtain ⟨hL,hc,hu,hk⟩ := h
  have hl := poly_first 0 hL hc (((contDiffAt_const (c := e)).sub hu).sub (hc.pow 2))
  have hj := poly_first 0 (contDiffAt_const (c := (1:ℝ))) hc hk.neg
  simp only [mul_zero, add_zero] at hl hj
  refine ⟨by simp [tube,poly], hj, hl, ?_, ?_⟩
  · exact (congrArg Neg.neg (poly_second (contDiffAt_const (c := (1:ℝ))) hc hk.neg)).trans
      (neg_neg _)
  · simp only [Strip.Hyy, Strip.across, tube, hl,
      poly_second hL hc (((contDiffAt_const (c := e)).sub hu).sub (hc.pow 2))]
    ring

private theorem make_strip {L c U k : ℝ → ℝ} (e : ℝ)
    (hs : ∀ s ∈ Icc (0:ℝ) 1, ∀ᶠ x in 𝓝 s, Profiles L c U k x)
    (h0 : deriv L 0 = 0)
    (hu : ∀ s ∈ Icc (0:ℝ) 1, deriv (deriv L) s + deriv L s ^ 2 + c s ^ 2 = U s)
    : ∃ g : Strip, g.Ray ∧
        (∀ s ∈ Icc (0:ℝ) 1, g.K s = k s ∧ g.Hss s = U s ∧
          g.Hsy s = deriv c s ∧ g.Hyy s = e - U s) ∧
        g.total = (∫ s in (0:ℝ)..1, k s) ∧ g.acceleration = |c 0| := by
  let g := tube L c U k e
  have hl : (fun s : ℝ => g.l (s,0)) = L := by ext; simp [g, tube, poly]
  have hal : g.along = deriv L := by unfold Strip.along; rw [hl]
  have hj (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) :=
    jets e (hs s h).self_of_nhds
  refine ⟨g, ⟨by rw [hl,h0], ?_⟩, ?_, ?_, ?_⟩
  · intro s h
    obtain ⟨h1,h2,h3,_⟩ := hj s h
    refine ⟨?_, h1,h2.trans h3.symm⟩
    have hsm : ∀ᶠ z : ℝ × ℝ in 𝓝 (s,(0:ℝ)), ContDiffAt ℝ ∞ g.J z ∧
        ContDiffAt ℝ ∞ g.l z := by
      have hf : ContinuousAt (fun z : ℝ × ℝ => z.1) (s,(0:ℝ)) := continuousAt_fst
      filter_upwards [hf.eventually (hs s h)] with z hz
      exact ⟨poly_smooth z.2 contDiffAt_const hz.2.1 hz.2.2.2.neg,
        poly_smooth z.2 hz.1 hz.2.1 ((contDiffAt_const.sub hz.2.2.1).sub (hz.2.1.pow 2))⟩
    have hp : 0 < g.J (s,0) := h1.symm ▸ zero_lt_one
    exact (hsm.self_of_nhds.1.continuousAt.eventually (lt_mem_nhds hp)).and hsm
  · intro s h
    obtain ⟨_,h2,h3,h4,h5⟩ := hj s h
    have hc : g.across =ᶠ[𝓝 s] c := by
      filter_upwards [hs s h] with x hx using (jets e hx).2.2.1
    have ha : g.Hss s = U s := by
      unfold Strip.Hss
      rw [hal, show normal g.J (s,0) = c s from h2,
        show g.across s = c s from h3, ← sq, hu s h]
    have hb : g.Hsy s = deriv c s := by
      unfold Strip.Hsy
      rw [hc.deriv_eq, show normal g.J (s,0) = c s from h2,
        show g.across s = c s from h3, sub_self, zero_mul, add_zero]
    exact ⟨h4,ha,hb,h5⟩
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun s h => (hj s h).2.2.2.1
  · exact congrArg abs (hj 0 ⟨le_rfl, zero_le_one⟩).2.2.1

theorem realize {L c U k : ℝ → ℝ} {e : ℝ} (he : 0 < e)
    (hs : ∀ s ∈ Icc (0:ℝ) 1, ∀ᶠ x in 𝓝 s, Profiles L c U k x)
    (h0 : deriv L 0 = 0)
    (hu : ∀ s ∈ Icc (0:ℝ) 1, deriv (deriv L) s + deriv L s ^ 2 + c s ^ 2 = U s)
    (hk : ∀ s ∈ Icc (0:ℝ) 1, e < k s ∧ U s ^ 2 + deriv c s ^ 2 < (k s - e) ^ 2) :
    ∃ g : Strip, g.Ray ∧ g.RicPos ∧ g.total = (∫ s in (0:ℝ)..1, k s) ∧
      g.acceleration = |c 0| := by
  obtain ⟨g,hg,hval,hk',ha⟩ := make_strip e hs h0 hu
  refine ⟨g,hg,?_,hk',ha⟩
  intro s h
  obtain ⟨h1,h2,h3,h4⟩ := hval s h
  rw [h1,h2,h3,h4]
  exact positive_block he (hk s h).1 (hk s h).2

theorem realize_zero {L : ℝ → ℝ} {c : ℝ}
    (hs : ∀ s ∈ Icc (0:ℝ) 1, ∀ᶠ x in 𝓝 s, ContDiffAt ℝ ∞ L x)
    (h0 : deriv L 0 = 0)
    (hu : ∀ s ∈ Icc (0:ℝ) 1, deriv (deriv L) s + deriv L s ^ 2 + c ^ 2 = 0) :
    ∃ g : Strip, g.Ray ∧ g.RicNonneg ∧ g.total = 0 ∧ g.acceleration = |c| := by
  have hp : ∀ s ∈ Icc (0:ℝ) 1, ∀ᶠ x in 𝓝 s,
      Profiles L (fun _ => c) (fun _ => 0) (fun _ => 0) x :=
    fun s h => (hs s h).mono fun _ h' =>
      ⟨h',contDiffAt_const,contDiffAt_const,contDiffAt_const⟩
  obtain ⟨g,hg,hval,hk,ha⟩ := make_strip 0 hp h0 hu
  refine ⟨g,hg,?_,by simpa using hk,ha⟩
  intro s h
  obtain ⟨h1,h2,h3,h4⟩ := hval s h
  simp [h1,h2,h3,h4]

end
end TruthMines.Results.SharpOpticalEscape
