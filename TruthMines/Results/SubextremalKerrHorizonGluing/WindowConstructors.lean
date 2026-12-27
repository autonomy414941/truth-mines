module

public import TruthMines.Results.SubextremalKerrHorizonGluing.WindowTransition
public import TruthMines.Results.SubextremalKerrHorizonGluing.SpinProjection

/-!
# Construction of compact symmetric window data

A supported even local scalar family is extended by a regular
cutoff and averaged under the actual half-turn. This produces a
single intrinsic sphere representative and exact source-chart
amplitudes, while excluding any parity or pole assumption about
the ambient extension.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition TruthMines.BlackHoleUniqueness Correction Optics.Rotation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : Bool} {s : ℕ} {f : Data X}

def halfAverage (s : ℕ) (u : SphereH s) :=
  (1/2:ℝ)•(u+halfTurnCLM s u)

lemma halfAverage_eval (hs : 2≤s) (u : SphereH s) (c : Bool) (p : Pt2) :
    eval hs c p (halfAverage s u)=
      (eval hs c p u+eval hs c (halfTurn2 p) u)/2 := by
  unfold halfAverage
  rw [map_smul,map_add,eval_half]
  simp [smul_eq_mul]
  ring

lemma halfAverage_even (hs : 2≤s) (u : SphereH s) (c : Bool) (p : Pt2) :
    eval hs c (halfTurn2 p) (halfAverage s u)=eval hs c p (halfAverage s u) := by
  rw [halfAverage_eval,halfAverage_eval]
  have he : halfTurn2 (halfTurn2 p)=p := by cases p; simp [halfTurn2]
  rw [he]
  ring

theorem CutRep.compactEven (hf : CutRep b s f)
    (hzero : ∀ x p,7/2≤normSq2 p→f x p=0)
    (heven : ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→f x (halfTurn2 p)=f x p) :
    ∃ U : X→H s,ContDiff ℝ ∞ U ∧
      (∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→eval (by omega) b p (U x)=f x p) ∧
      (∀ x p,normSq2 p<1/4→eval (by omega) (!b) p (U x)=0) ∧
      (∀ c x p,eval (by omega) c (halfTurn2 p) (U x)=eval (by omega) c p (U x)) := by
  let χ := poleCut (7/2) 4
  obtain ⟨V,hV,hv,_,hq⟩ := hf.compact (χ:=χ) (poleCut_smooth (7/2) 4)
    (fun p hp=>poleCut_zero (by norm_num) hp)
  let U (x : X) := halfAverage (s+5) (V x)
  have hU : ContDiff ℝ ∞ U := by
    unfold U halfAverage
    exact (contDiff_const (c:=(1/2:ℝ))).smul (hV.add ((halfTurnCLM (s+5)).contDiff.comp hV))
  refine ⟨U,hU,?_,?_,?_⟩
  · filter_upwards [hv,heven] with x hx he p hp
    have ht : normSq2 (halfTurn2 p)=normSq2 p := Disk.norm_turn p
    have hp' : normSq2 (halfTurn2 p)<4 := by simpa [Disk.norm_turn] using hp
    rw [show U x=halfAverage (s+5) (V x) from rfl,halfAverage_eval,hx p hp,hx _ hp',he p hp]
    have hχ : χ (halfTurn2 p)=χ p := by
      have he : halfTurn2 p= -p := rfl
      rw [he]; exact poleCut_even (7/2) 4 p
    rw [hχ]
    by_cases hh : normSq2 p≤7/2
    · rw [show χ p=1 from poleCut_one (by norm_num) hh]
      ring
    · rw [hzero x p (le_of_lt (lt_of_not_ge hh))]
      ring
  · intro x p hp
    rw [show U x=halfAverage (s+5) (V x) from rfl,halfAverage_eval,hq x p hp,
      hq x (halfTurn2 p) (by simpa [Disk.norm_turn] using hp)]
    norm_num
  · intro c x p
    exact halfAverage_even (by omega) (V x) c p

end TruthMines.SubextremalKerrHorizonGluing.Collar

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ} {b : Bool}
    {A B : Data X}

theorem SphereWindow.ofData (E : Polarization) (o : ℝ) (f g : Waveform)
    (hA : CutRep b s A) (hB : CutRep b s B)
    (hAquiet : ∀ x p,7/2≤normSq2 p→A x p=0)
    (hBquiet : ∀ x p,7/2≤normSq2 p→B x p=0)
    (hAeven : ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→A x (halfTurn2 p)=A x p)
    (hBeven : ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→B x (halfTurn2 p)=B x p) :
    ∃ W : SphereWindow X s,W.source=b ∧ W.pol=E ∧ W.center=o ∧ W.f=f ∧ W.g=g ∧
      W.EvenAmplitudes ∧
      ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→W.amplitude b x p=A x p ∧ W.quadrature b x p=B x p := by
  obtain ⟨U,hU,hu,hq,he⟩ := hA.compactEven hAquiet hAeven
  obtain ⟨V,hV,hv,hq',he'⟩ := hB.compactEven hBquiet hBeven
  let W : SphereWindow X s := ⟨b,E,o,f,g,U,V,hU,hV,hq,hq'⟩
  refine ⟨W,rfl,rfl,rfl,rfl,rfl,fun c x p=>⟨he c x p,he' c x p⟩,?_⟩
  filter_upwards [hu,hv] with x hx hy p hp
  exact ⟨hx p hp,hy p hp⟩

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
