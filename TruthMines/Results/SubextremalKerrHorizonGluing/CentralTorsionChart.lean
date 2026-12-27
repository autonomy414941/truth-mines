module

public import TruthMines.Results.SubextremalKerrHorizonGluing.WindowBudgets
public import TruthMines.Results.SubextremalKerrHorizonGluing.TorsionCovariance

/-!
# The genuine central null chart and its area expansion

The integrated lapse and positive angular metric give an actual
chart for the torsion transport equation. Its area expansion is
identically one; its logarithmic lapse derivative is the computed
window expense.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s n : ℕ}

namespace WindowPack

variable (pack : WindowPack X s n)

def centralBase (a : X→ℝ) (C : Bool→Data X) (c : Bool) (x : X) : Base :=
  ⟨pack.lapse a C c x,fun z=>pack.metricField c x z 0,
    fun z=>pack.metricField c x z 1,fun z=>pack.metricField c x z 2⟩

lemma centralBase_det (a : X→ℝ) (C : Bool→Data X) (c : Bool) (x : X) (z : Vec4) :
    (pack.centralBase a C c x).det z=(density z*roundAreaWeight2 (angle z))^2 :=
  pack.metricField_det c x z

lemma centralBase_trace (a : X→ℝ) (C : Bool→Data X) (c : Bool) (x : X) (z : Vec4)
    (h : ∀ i,DifferentiableAt ℝ (fun w=>pack.metricField c x w i) z) :
    (pack.centralBase a C c x).tr 1 z=1 := by
  let B := pack.centralBase a C c x
  have hp : 0<B.det z := by
    rw [centralBase_det]
    exact sq_pos_of_pos (mul_pos (Real.exp_pos _) (roundAreaWeight2_pos _))
  have h₀ : DifferentiableAt ℝ B.l z := h 0
  have h₁ : DifferentiableAt ℝ B.m z := h 1
  have h₂ : DifferentiableAt ℝ B.n z := h 2
  have hd : pderiv4 1 B.det z=2*B.det z := by
    have he : B.det=(fun w=>windowArea w^2) := by
      funext w
      exact pack.centralBase_det a C c x w
    rw [he]
    have hd := (windowArea_time z).mul (windowArea_time z)
    have hh := hd.eq
    simp only [← pow_two] at hh
    rw [hh]
    ring
  have hd' := (((PD.of_diff 1 h₀).mul (PD.of_diff 1 h₂)).sub
    ((PD.of_diff 1 h₁).mul (PD.of_diff 1 h₁))).eq
  have hdet : (fun w=>B.l w*B.n w-B.m w*B.m w)=B.det := by funext w; simp [Base.det,pow_two]
  rw [hdet,hd] at hd'
  change B.tr 1 z=1
  unfold Base.tr Base.xx Base.yy Base.x Base.y Base.w
  field_simp [hp.ne']
  linear_combination -hd'

theorem central_chart (P : Patch) {a : X→ℝ} (ha : ContDiff ℝ ∞ a) (ha₀ : a 0∈Ioo P.lo P.hi)
    {C : Bool→Data X} (hC : CutRep P.chart s (C P.chart)) (hp : CutLower P.chart (C P.chart)) :
    ∀ᶠ x in 𝓝 (0:X),
      (pack.centralBase a C P.chart x).Chart (cylH4 P.lo P.hi) ∧
      ∀ z∈cylH4 P.lo P.hi,
        (pack.centralBase a C P.chart x).logD 1 z=pack.expense P.chart x z ∧
        (pack.centralBase a C P.chart x).tr 1 z=1 := by
  have hO := (pack.lapse_rep P ha ha₀ hC).smooth (k:=2) (by omega)
  have hI := ((pack.expense_rep P).rayIntegral ha ha₀).smooth (k:=2) (by omega)
  have hE := (pack.expense_rep P).smooth (k:=2) (by omega)
  have hA := (hC.slab P rfl).smooth (k:=2) (by omega)
  have hM (i : Fin 3) := (pack.metricField_rep P i).smooth (k:=2) (by omega)
  have hpos := near_iff.mp (pack.lapse_lower P ha ha₀ hp).pos
  filter_upwards [hO,hI,hE,hA,eventually_all.mpr hM,hpos,
    ha.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds ha₀)] with x hO hI hE hA hM hpos hax
  have hΩ : ContDiffOn ℝ 2 (pack.lapse a C P.chart x) (cylH4 P.lo P.hi) := by
    simpa only [pack.lapse_proj] using hO.of_le (by norm_num : (2:WithTop ℕ∞)≤((2:ℕ):WithTop ℕ∞))
  have hE' : ContDiffOn ℝ 2 (pack.expense P.chart x) (cylH4 P.lo P.hi) := by
    simpa only [pack.expense_proj] using hE.of_le (by norm_num : (2:WithTop ℕ∞)≤((2:ℕ):WithTop ℕ∞))
  have hI' : ContDiffOn ℝ 2 (rayIntegral a (pack.expense P.chart) x) (cylH4 P.lo P.hi) := by
    simpa only [pack.rayIntegral_proj] using hI.of_le (by norm_num : (2:WithTop ℕ∞)≤((2:ℕ):WithTop ℕ∞))
  have hA' : ContDiffOn ℝ 2 (fun w=>C P.chart x (angle w)) (cylH4 P.lo P.hi) := by
    simpa only [angle,projH4_two,projH4_three] using hA.of_le (by norm_num : (2:WithTop ℕ∞)≤((2:ℕ):WithTop ℕ∞))
  have hf (z : Vec4) : pack.metricField P.chart x (projH4 z)=pack.metricField P.chart x z := by
    simp [metricField,density,pack.shape_proj]
  have hM' (i : Fin 3) : ContDiffOn ℝ 2 (fun w=>pack.metricField P.chart x w i) (cylH4 P.lo P.hi) := by
    simpa only [hf] using (hM i).of_le (by norm_num : (2:WithTop ℕ∞)≤((2:ℕ):WithTop ℕ∞))
  have hp' (w : Vec4) (hw : w∈cylH4 P.lo P.hi) : 0<pack.lapse a C P.chart x w :=
    by simpa only [pack.lapse_proj] using hpos _ (Patch.project hw)
  let B := pack.centralBase a C P.chart x
  have hB : B.Chart (cylH4 P.lo P.hi) :=
    ⟨isOpen_cylH4 _ _,hΩ,hM' 0,hM' 1,hM' 2,hp',fun w _=>by
      rw [centralBase_det]
      exact sq_pos_of_pos (mul_pos (Real.exp_pos _) (roundAreaWeight2_pos _)),
      fun w _=>by exact ⟨pack.lapse_proj _ _ _ _ _,congrFun (hf w) 0,
        congrFun (hf w) 1,congrFun (hf w) 2⟩⟩
  refine ⟨hB,fun z hz=>⟨?_,?_⟩⟩
  · have hΩt := pack.lapse_time P.chart x hax hE'.continuousOn hz
      ((hI'.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz)).differentiableAt (by norm_num))
      ((hA'.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz)).differentiableAt (by norm_num))
    rw [hB.logD_eq hz]
    change pderiv4 1 (pack.lapse a C P.chart x) z/pack.lapse a C P.chart x z=_
    rw [hΩt,pack.expense_proj]
    field_simp [(hp' z hz).ne']
  · exact pack.centralBase_trace a C P.chart x z (fun i=>
      ((hM' i).contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz)).differentiableAt (by norm_num))

end WindowPack

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
