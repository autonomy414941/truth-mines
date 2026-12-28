module

public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineOpticalCovariance
public import TruthMines.Results.SubextremalKerrHorizonGluing.FixedTailGeometry

/-!
# The two exact optical terminal data at a moving affine cut

The physical neck coordinate has speed κ V. The terminal value and
its generator derivative therefore vary smoothly through V=0 with
the derivative weighted by κ times the moving affine cut.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff TruthMines.SubextremalKerrHorizonGluing.Correction

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition Collar Pulse Optics Optics.Polarization TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (b : ℝ) (hb : |b|<1) (s : ℕ) (R : X→L[ℝ] Potentials (s+8))
variable (a : Correction.State X s→ℝ)

def affineTailR (c : Bool) : Data (Correction.State X s) :=
  onCut a (fun x z=>affineRadius b hb s c R x z 0)

def affineTailP (c : Bool) : Data (Correction.State X s) :=
  fun x p=>unitKerrKappa b*a x*onCut a (fun x z=>affineRadius b hb s c R x z 1) x p

lemma affineTailCut_mem (c : Bool) (h₀ : a 0=0) :
    a 0∈Ioo (affinePatch b c).lo (affinePatch b c).hi := by
  rw [h₀]
  exact ⟨by norm_num [affinePatch,affinePulsePatch],Real.exp_pos _⟩

lemma affineTailR_rep {a} (ha : ContDiff ℝ ∞ a) (h₀ : a 0=0) (c : Bool) :
    CutRep c (s+1) (affineTailR b hb s R a c) :=
  (affineRadius_rep b hb s c R 0).cut ha (affineTailCut_mem b s a c h₀)

lemma affineTailP_rep {a} (ha : ContDiff ℝ ∞ a) (h₀ : a 0=0) (c : Bool) :
    CutRep c (s+1) (affineTailP b hb s R a c) := by
  have h : Rep (affinePatch b c) (s+1) (fun (x:Correction.State X s) _=>unitKerrKappa b*a x) :=
    Rep.scalar (a:=fun q:Correction.State X s×ℝ=>unitKerrKappa b*a q.1)
      (contDiff_const.mul (ha.comp contDiff_fst))
  exact (h.mul (affineRadius_rep b hb s c R 1)).cut ha (affineTailCut_mem b s a c h₀)

lemma affineTailR_base (h₀ : a 0=0) (c : Bool) (p : Pt2) (hp : normSq2 p<4) :
    affineTailR b hb s R a c 0 p=1 := by
  unfold affineTailR onCut
  rw [h₀]
  change affineRadius b hb s c R 0 (mkVec4 0 0 p.1 p.2) 0=1
  rw [affineRadius_zero b hb s c R (by
    exact ⟨by simpa [h₀] using affineTailCut_mem b s a c h₀,by simpa [normSq2] using hp⟩)]
  rfl

lemma affineTailP_base (h₀ : a 0=0) (c : Bool) (p : Pt2) :
    affineTailP b hb s R a c 0 p=0 := by simp [affineTailP,h₀]

theorem affineTail_compatible {a} (ha : ContDiff ℝ ∞ a) (h₀ : a 0=0) :
    ∀ᶠ x in 𝓝 0,∀ c p,1/4<normSq2 p→normSq2 p<4→
      affineTailR b hb s R a c x p=affineTailR b hb s R a (!c) x (stereoTransition2 p) ∧
      affineTailP b hb s R a c x p=affineTailP b hb s R a (!c) x (stereoTransition2 p) := by
  filter_upwards [affineRadius_stereo b hb s R,
    ha.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds (affineTailCut_mem b s a true h₀))] with x hx ht
  have H (p : Pt2) (hp : 1/4<normSq2 p) (hq : normSq2 p<4) :
      affineRadius b hb s true R x (mkVec4 0 (a x) p.1 p.2)=
        affineRadius b hb s false R x (mkVec4 0 (a x) (stereoTransition2 p).1 (stereoTransition2 p).2) := by
    let z:=mkVec4 0 (a x) p.1 p.2
    have hz : z∈annulusCylH4 (affinePatch b true).lo (affinePatch b true).hi (1/4) :=
      ⟨⟨by simpa [z] using ht,by simpa [z,normSq2] using hq⟩,by simpa [z,normSq2] using hp⟩
    have hT : stereoTransition4 z=mkVec4 0 (a x) (stereoTransition2 p).1 (stereoTransition2 p).2 := by
      ext i; fin_cases i <;> simp [z,stereoTransition4,stereoTransition2,normSq2]
    simpa [z,hT] using hx z hz
  intro c p hp hq
  have eq (c : Bool) : affineRadius b hb s c R x (mkVec4 0 (a x) p.1 p.2)=
      affineRadius b hb s (!c) R x (mkVec4 0 (a x) (stereoTransition2 p).1 (stereoTransition2 p).2) := by
    cases c
    · have hn : normSq2 p≠0 := by linarith
      have hp' : 1/4<normSq2 (stereoTransition2 p) := by
        rw [normSq2_stereoTransition2 hn,lt_div_iff₀ (by linarith : 0<normSq2 p)]
        linarith
      have hq' : normSq2 (stereoTransition2 p)<4 := by
        rw [normSq2_stereoTransition2 hn,div_lt_iff₀ (by linarith : 0<normSq2 p)]
        linarith
      have h := H (stereoTransition2 p) hp' hq'
      rw [stereoTransition2_involutive hn] at h
      exact h.symm
    · exact H p hp hq
  exact ⟨congrFun (eq c) 0,by simp only [affineTailP,onCut]; rw [eq c]⟩

theorem affineTail_even {a} (ha : ContDiff ℝ ∞ a) (h₀ : a 0=0) :
    ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→
      affineTailR b hb s R a c x (halfTurn2 p)=affineTailR b hb s R a c x p ∧
      affineTailP b hb s R a c x (halfTurn2 p)=affineTailP b hb s R a c x p := by
  have h (c : Bool) := affineRadius_turn b hb s R c
  filter_upwards [eventually_all.mpr h,
    ha.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds (affineTailCut_mem b s a true h₀))] with x hx ht
  intro c p hp
  let z:=mkVec4 0 (a x) p.1 p.2
  have hz : z∈cylH4 (affinePatch b c).lo (affinePatch b c).hi :=
    ⟨by simpa [z,affinePatch,affinePulsePatch] using ht,by simpa [z,normSq2] using hp⟩
  have hT : halfTurnPolar4 z=mkVec4 0 (a x) (halfTurn2 p).1 (halfTurn2 p).2 := by
    ext i; fin_cases i <;> simp [z,halfTurnPolar4,halfTurn2]
  have he := hx c z hz
  rw [hT] at he
  exact ⟨congrFun he 0,by simp only [affineTailP,onCut]; rw [he]⟩

theorem affineTail_exists {a} (ha : ContDiff ℝ ∞ a) (h₀ : a 0=0) :
    ∃ (pack : WindowPack ℝ (s+1) 2) (ε : ℝ),0<ε ∧
      (∀ i,(pack.W i).EvenAmplitudes) ∧ (∀ i,(pack.W i).center=18 ∨ (pack.W i).center=19) ∧
      FixedTail pack b (unitKerrKappa b) ε (affineTailR b hb s R a) (affineTailP b hb s R a) :=
  exists_fixedTail b (unitKerrKappa_pos hb).le (fun c=>affineTailR_rep b hb s R ha h₀ c)
    (fun c=>affineTailP_rep b hb s R ha h₀ c) (affineTailR_base b hb s R a h₀)
    (fun c p _=>affineTailP_base b hb s R a h₀ c p)

end TruthMines.SubextremalKerrHorizonGluing.Correction
