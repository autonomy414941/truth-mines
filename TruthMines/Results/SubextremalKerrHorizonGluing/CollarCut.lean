module

public import TruthMines.Results.SubextremalKerrHorizonGluing.DiskPasting
public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarFields

/-!
# Fixed and moving cuts of a family on a null patch
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar


open Superposition TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


abbrev Data (X : Type) := X → Pt2 → ℝ

def onCut {X : Type} (a : X → ℝ) (f : Field X) : Data X :=
  fun x p => f x (mkVec4 0 (a x) p.1 p.2)

def CutRep {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : Bool) (s : ℕ) (f : Data X) : Prop :=
  ∃ U : X → H s, ContDiff ℝ ∞ U ∧ ∀ᶠ x in 𝓝 0, ∀ p, normSq2 p < 4 →
    eval (by omega) b p (U x) = f x p

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P Q : Patch}
    {b : Bool} {s : ℕ} {a : X → ℝ}

lemma Rep.cut {f : Field X} (h : Rep P s f) (ha : ContDiff ℝ ∞ a)
    (h₀ : a 0 ∈ Ioo P.lo P.hi) : CutRep P.chart s (onCut a f) := by
  obtain ⟨U,hU,he⟩ := h
  refine ⟨fun x => U (x,a x),hU.comp (contDiff_id.prodMk ha),?_⟩
  filter_upwards [near_iff.mp he,ha.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds h₀)]
    with x hx ha'
  intro p hp
  have hz : mkVec4 0 (a x) p.1 p.2 ∈ P.face := ⟨⟨by simpa using ha',by simpa [normSq2] using hp⟩,
    mkVec4_zero _ _ _ _⟩
  simpa only [onCut,read,angle,mkVec4_one,mkVec4_two,mkVec4_three] using (hx _ hz).symm

lemma CutRep.slab {f : Data X} (h : CutRep b s f) (Q : Patch) (hb : Q.chart = b) :
    Rep Q s (fun x z => f x (angle z)) := by
  obtain ⟨U,hU,he⟩ := h
  refine ⟨fun y => U y.1,hU.comp contDiff_fst,near_iff.mpr ?_⟩
  filter_upwards [he] with x hx
  intro z hz
  simpa only [read,hb] using (hx (angle z) hz.1.2).symm

lemma Rep.freeze {f : Field X} (h : Rep P s f) (ha : ContDiff ℝ ∞ a)
    (h₀ : a 0 ∈ Ioo P.lo P.hi) (Q : Patch) (hb : Q.chart = P.chart) :
    Rep Q s (fun x z => f x (initSlice4 (a x) z)) := by
  simp only [initSlice4_eq_mkVec4]
  exact (h.cut ha h₀).slab Q hb

namespace CutRep

variable {f g : Data X}
lemma add (h : CutRep b s f) (hg : CutRep b s g) : CutRep b s (fun x p => f x p + g x p) := by
  obtain ⟨U,hU,he⟩ := h
  obtain ⟨V,hV,hf⟩ := hg
  refine ⟨U+V,hU.add hV,?_⟩
  filter_upwards [he,hf] with x hx hy
  intro p hp
  rw [Pi.add_apply,map_add,hx p hp,hy p hp]

lemma sub (h : CutRep b s f) (hg : CutRep b s g) : CutRep b s (fun x p => f x p - g x p) := by
  obtain ⟨U,hU,he⟩ := h
  obtain ⟨V,hV,hf⟩ := hg
  refine ⟨U-V,hU.sub hV,?_⟩
  filter_upwards [he,hf] with x hx hy
  intro p hp
  rw [Pi.sub_apply,map_sub,hx p hp,hy p hp]

lemma coeff (h : CutRep b s f) {g : Pt2 → ℝ} (hg : ContDiff ℝ smoothOrder g) :
    CutRep b s (fun x p => g p * f x p) := by
  obtain ⟨U,hU,he⟩ := h
  let A := mulSmoothCLM (Disk.extend b hg) (s+5)
  refine ⟨fun x => A (U x),A.contDiff.comp hU,?_⟩
  filter_upwards [he] with x hx
  intro p hp
  unfold A
  rw [eval_apply,evalChartH_mulSmoothCLM,Disk.extend_same b hg hp,← eval_apply,hx p hp]

end CutRep

end TruthMines.SubextremalKerrHorizonGluing.Collar
