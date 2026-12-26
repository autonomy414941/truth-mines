module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarRead

/-!
# Tangential differentiation and the sharp angular cost
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar


open Superposition TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch}
    {s r : ℕ} {f g : Field X}

def partialField (i : Fin 4) (f : Field X) : Field X := fun x => pderiv4 i (f x)

def dt (U : X × ℝ → H s) (q : X × ℝ) := fderiv ℝ U q (0,1)

lemma dt_smooth {U : X × ℝ → H s} (hU : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (dt U) :=
  (hU.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma dt_spec {U : X × ℝ → H s} (hU : ContDiff ℝ ∞ U) (x : X) (t : ℝ) :
    HasDerivAt (fun r : ℝ => U (x,r)) (dt U (x,t)) t := by
  have hd : HasDerivAt (fun r : ℝ => (x,r)) (0,1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  exact ((hU.differentiable (by simp) (x,t)).hasFDerivAt).comp_hasDerivAt t hd

lemma read_time {U : X × ℝ → H s} (hU : ContDiff ℝ ∞ U) (x : X)
    {z : Vec4} (hz : z ∈ P.face) :
    pderiv4 1 (read P U x) z = read P (dt U) x z := by
  apply pderiv4_eq_of_hasDerivAt (read_differentiable hU x hz)
  have hd : HasDerivAt (fun t : ℝ => z 1 + t) 1 0 := (hasDerivAt_id' 0).const_add _
  have hu := (dt_spec hU x (z 1 + 0)).scomp 0 hd
  have he := (eval (s := s+5) (by omega) P.chart (angle z)).hasFDerivAt.comp_hasDerivAt 0 hu
  simpa [read,angle,basisVec4_apply,Function.comp_def] using! he

def dir (d : Bool) : Pt2 := if d then (1,0) else (0,1)

def index (d : Bool) : Fin 4 := if d then 2 else 3

lemma shift_angle (d : Bool) (z : Vec4) (t : ℝ) :
    angle (z + t • basisVec4 (index d)) = angle z + t • dir d ∧
      (z + t • basisVec4 (index d)) 1 = z 1 := by
  cases d <;> simp [angle,basisVec4_apply,index,dir,Prod.mk_add_mk]

lemma read_angle {U : X × ℝ → H (s+1)} (hU : ContDiff ℝ ∞ U)
    (x : X) {z : Vec4} (hz : z ∈ P.face) (d : Bool) :
    pderiv4 (index d) (read P U x) z =
      read P (Disk.angular (s+5) P.chart d ∘ U) x z := by
  apply pderiv4_eq_of_hasDerivAt (read_differentiable hU x hz)
  let u := U (x,z 1)
  have ha : normSq2 (angle z) < 4 := hz.1.2
  have hf := (contDiffOn_evalChartH_stereoDisk2_four (k := 1) (s := s+5+1)
    (by omega) u P.chart).contDiffAt ((Disk.isOpen 4).mem_nhds ha)
  have hl : HasDerivAt (fun t : ℝ => angle z + t • dir d) (dir d) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (dir d)).const_add (angle z)
  have he := (hf.differentiableAt (by simp)).hasFDerivAt
  rw [show angle z = angle z + (0:ℝ) • dir d by simp] at he
  have h := he.comp_hasDerivAt 0 hl
  simp only [Function.comp_def, zero_smul, add_zero] at h
  have h1 := fun t => (shift_angle d z t).1
  have h2 := fun t => (shift_angle d z t).2
  simp only [read, Function.comp_apply, h1, h2]
  rw [Disk.eval_angular _ _ _ _ ha]
  simp only [eval_apply]
  cases d <;> exact h

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma tangential_eq {i : Fin 4} (hi : i ≠ 0)
    {U : X × ℝ → H s} {x : X} {z : Vec4} (hz : z ∈ P.face)
    (h : ∀ w ∈ P.face, f x w = read P U x w) (hd : DifferentiableAt ℝ (f x) z) :
    pderiv4 i (f x) z = pderiv4 i (read P U x) z := by
  have he : (fun w => f x (projH4 w)) =ᶠ[𝓝 z] read P U x := by
    filter_upwards [(isOpen_cylH4 _ _).mem_nhds hz.1] with w hw
    exact (h _ (Patch.project hw)).trans (read_proj P U x w)
  have hp := pderiv4_comp_projH4_ne_zero (z := z) (f := f x)
    (by rwa [projH4_eq_self hz.2]) hi
  rw [projH4_eq_self hz.2] at hp
  rw [← hp]
  unfold pderiv4
  rw [he.fderiv_eq]

def Diff (P : Patch) (f : Field X) :=
  ∀ᶠ q in P.near X, DifferentiableAt ℝ (f q.1) q.2

theorem Rep.time (hf : Rep P s f) (hd : Diff P f) :
    Rep P s (partialField 1 f) := by
  obtain ⟨U,hU,hu⟩ := hf
  refine ⟨_,dt_smooth hU,near_iff.mpr ?_⟩
  filter_upwards [near_iff.mp hu,near_iff.mp hd] with x hx hx'
  intro z hz
  exact (tangential_eq (i := 1) (by decide) hz hx (hx' z hz)).trans (read_time hU x hz)

theorem Rep.angular (hf : Rep P (s+1) f) (hd : Diff P f) (d : Bool) :
    Rep P s (partialField (index d) f) := by
  obtain ⟨U,hU,hu⟩ := hf
  refine ⟨_,(Disk.angular (s+5) P.chart d).contDiff.comp hU,near_iff.mpr ?_⟩
  filter_upwards [near_iff.mp hu,near_iff.mp hd] with x hx hx'
  intro z hz
  have hi : index d ≠ 0 := by cases d <;> decide
  exact (tangential_eq hi hz hx (hx' z hz)).trans (read_angle hU x hz d)

end TruthMines.SubextremalKerrHorizonGluing.Collar
