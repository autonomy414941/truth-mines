module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereNonlinear
public import TruthMines.Results.SubextremalKerrHorizonGluing.VacuumTransport

/-!
# Local Sobolev representatives along a null cylinder
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar


open Superposition TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


/-- A single polar chart and its open generator interval. -/
structure Patch where
  chart : Bool
  lo : ℝ
  hi : ℝ

def Patch.face (P : Patch) : Set Vec4 := {z ∈ cylH4 P.lo P.hi | z 0 = 0}

abbrev H (s : ℕ) := SphereH (s+5)

abbrev Field (X : Type) := X → Vec4 → ℝ

def angle (z : Vec4) : Pt2 := (z 2,z 3)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch}
    {s r : ℕ} {f g : Field X}

def Patch.near (P : Patch) (X : Type) [NormedAddCommGroup X] : Filter (X × Vec4) :=
  𝓝 (0 : X) ×ˢ 𝓟 P.face

omit [NormedSpace ℝ X] in
lemma near_iff {A : X × Vec4 → Prop} :
    (∀ᶠ q in P.near X, A q) ↔ ∀ᶠ x in 𝓝 (0 : X), ∀ z ∈ P.face, A (x,z) := by
  unfold Patch.near
  exact eventually_prod_principal_iff

omit [NormedSpace ℝ X] in
lemma near_face : ∀ᶠ q in P.near X, q.2 ∈ P.face :=
  near_iff.mpr (Eventually.of_forall fun _ _ h => h)

def read (P : Patch) (U : X × ℝ → H s) (x : X) (z : Vec4) :=
  eval (by omega) P.chart (angle z) (U (x,z 1))

/-- The representative is smooth in the external parameters and in time, with
values in one fixed angular space. Only the restriction to the null face matters. -/
def Rep (P : Patch) (s : ℕ) (f : Field X) : Prop :=
  ∃ U : X × ℝ → H s, ContDiff ℝ ∞ U ∧
    ∀ᶠ q in P.near X, f q.1 q.2 = read P U q.1 q.2

namespace Rep

lemma of_read {U : X × ℝ → H s} (hU : ContDiff ℝ ∞ U) : Rep P s (read P U) :=
  ⟨U,hU,Eventually.of_forall fun _ => rfl⟩

lemma congr (hf : Rep P s f) (he : ∀ᶠ q in P.near X, f q.1 q.2 = g q.1 q.2) :
    Rep P s g := by
  obtain ⟨U,hU,hu⟩ := hf
  exact ⟨U,hU,by filter_upwards [he,hu] with q h h' using h.symm.trans h'⟩

lemma proj (hf : Rep P s f) : Rep P s (fun x z => f x (projH4 z)) := by
  apply hf.congr
  filter_upwards [near_face] with q h
  rw [projH4_eq_self h.2]

lemma scalar {a : X × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    Rep P s (fun x z => a (x,z 1)) := by
  refine ⟨fun q => a q • sphereOneH (s+5),ha.smul contDiff_const,?_⟩
  exact Eventually.of_forall fun q => by
    simp [read, map_smul, eval_apply, evalChartH_sphereOneH]

lemma const (a : ℝ) : Rep P s (fun (_ : X) _ => a) :=
  scalar (a := fun _ => a) contDiff_const

lemma add (hf : Rep P s f) (hg : Rep P s g) : Rep P s (fun x z => f x z + g x z) := by
  obtain ⟨U,hU,hu⟩ := hf
  obtain ⟨V,hV,hv⟩ := hg
  refine ⟨_,hU.add hV,?_⟩
  filter_upwards [hu,hv] with q h k
  simp [h,k,read]

lemma neg (hf : Rep P s f) : Rep P s (fun x z => -f x z) := by
  obtain ⟨U,hU,hu⟩ := hf
  refine ⟨_,hU.neg,?_⟩
  filter_upwards [hu] with q h
  simp [h,read]

lemma sub (hf : Rep P s f) (hg : Rep P s g) : Rep P s (fun x z => f x z - g x z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma mul (hf : Rep P s f) (hg : Rep P s g) : Rep P s (fun x z => f x z * g x z) := by
  obtain ⟨U,hU,hu⟩ := hf
  obtain ⟨V,hV,hv⟩ := hg
  refine ⟨_,((sphereMulCLM (s+5) (by omega)).contDiff.comp hU).clm_apply hV,?_⟩
  filter_upwards [hu,hv] with q h k
  simp only [h,k,read,Function.comp_apply,eval_apply,evalChartH_sphereMulCLM]

lemma pow (hf : Rep P s f) (n : ℕ) : Rep P s (fun x z => (f x z)^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

lemma map (hf : Rep P s f) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    Rep P s (fun x z => a (f x z)) := by
  obtain ⟨U,hU,hu⟩ := hf
  have hh : ContDiff ℝ ∞ (fun q : Unit → ℝ => a (q ())) := ha.comp (contDiff_apply ℝ (fun _ : Unit => ℝ) ())
  have h : ContDiff ℝ ∞ (fun q _ => U q : X × ℝ → Unit → H s) :=
    contDiff_pi.mpr fun _ => hU
  refine ⟨_,(smooth_lift (s := s+5) (by omega) hh).comp h,?_⟩
  filter_upwards [hu] with q e
  simp only [e,read,Function.comp_apply,eval_lift]

lemma exp (hf : Rep P s f) : Rep P s (fun x z => Real.exp (f x z)) := hf.map Real.contDiff_exp

end Rep

end TruthMines.SubextremalKerrHorizonGluing.Collar
