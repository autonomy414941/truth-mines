module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralLapse
public import TruthMines.Results.SubextremalKerrHorizonGluing.ClassicalFlow

/-!
# The actual vacuum Raychaudhuri equation on the central interval

The exponential area radius, the finite global window shape, and
the integrated positive lapse have the exact geometric relation.
This constructs the stage-zero optical seed in smooth Sobolev
families without introducing an assumed constraint.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s n : ℕ}

def expRadius (z : Vec4) := Real.exp (z 1/2)

lemma expRadius_smooth : ContDiff ℝ smoothOrder expRadius :=
  Real.contDiff_exp.comp ((coordCLM4 1).contDiff.div_const (2:ℝ))

lemma expRadius_PD (z : Vec4) : PD 1 z expRadius (expRadius z/2) := by
  have h := (PD.time z).div (PD.const (2:ℝ)) (by norm_num)
  exact h.exp.value (by unfold expRadius; ring)

lemma expRadius_second (z : Vec4) :
    pderiv4 1 (pderiv4 1 expRadius) z=expRadius z/4 := by
  rw [show pderiv4 1 expRadius=(fun w=>expRadius w/2) from funext fun w=>(expRadius_PD w).eq]
  exact ((expRadius_PD z).div (PD.const (2:ℝ)) (by norm_num)).value (by ring) |>.eq

lemma expRadius_sq (z : Vec4) : expRadius z^2=density z := by
  unfold expRadius density
  rw [← Real.exp_nat_mul]
  congr 1
  ring

namespace WindowPack

variable (pack : WindowPack X s n)

lemma shape_proj (c : Bool) (x : X) (z : Vec4) :
    pack.shape c x (projH4 z)=pack.shape c x z := by
  simp [shape,SphereWindow.shape,SphereWindow.rho,angle]

lemma expense_proj (c : Bool) (x : X) (z : Vec4) :
    pack.expense c x (projH4 z)=pack.expense c x z := by
  simp [expense,SphereWindow.rhoV,angle]

lemma rayIntegral_proj (a : X→ℝ) (c : Bool) (x : X) (z : Vec4) :
    rayIntegral a (pack.expense c) x (projH4 z)=rayIntegral a (pack.expense c) x z := by
  simp [rayIntegral]

theorem seed (P : Patch) {a : X→ℝ} (ha : ContDiff ℝ ∞ a) (ha₀ : a 0∈Ioo P.lo P.hi)
    {C : Bool→Data X} (hC : CutRep P.chart s (C P.chart)) (hp : CutLower P.chart (C P.chart)) :
    Seed P s (pack.lapse a C P.chart)
      (fun x z=>pack.metricField P.chart x z 0)
      (fun x z=>pack.metricField P.chart x z 1)
      (fun x z=>pack.metricField P.chart x z 2) := by
  refine ⟨Order.of_rep (pack.lapse_rep P ha ha₀ hC) (by omega) (by omega),
    Order.of_rep (pack.metricField_rep P 0) (by omega) (by omega),
    Order.of_rep (pack.metricField_rep P 1) (by omega) (by omega),
    Order.of_rep (pack.metricField_rep P 2) (by omega) (by omega),
    pack.lapse_lower P ha ha₀ hp,pack.metricXX_lower P (ha₀.1.trans ha₀.2),pack.metricDet_lower P⟩

theorem ray (P : Patch) {a : X→ℝ} (ha : ContDiff ℝ ∞ a) (ha₀ : a 0∈Ioo P.lo P.hi)
    {C : Bool→Data X} (hC : CutRep P.chart s (C P.chart)) (hp : CutLower P.chart (C P.chart)) :
    ∀ᶠ x in 𝓝 (0:X),∀ z∈P.face,
      ricci4 (jetDoubleNullMetric4 (stage0JetData4 (pack.lapse a C P.chart x)
        (fun w=>pack.metricField P.chart x w 0)
        (fun w=>pack.metricField P.chart x w 1)
        (fun w=>pack.metricField P.chart x w 2))) z 1 1=0 := by
  have hO := (pack.lapse_rep P ha ha₀ hC).smooth (k:=2) (by omega)
  have hI := ((pack.expense_rep P).rayIntegral ha ha₀).smooth (k:=2) (by omega)
  have hE := (pack.expense_rep P).smooth (k:=2) (by omega)
  have hA := (hC.slab P rfl).smooth (k:=2) (by omega)
  have hM (i : Fin 3) := (pack.shape_rep P i).smooth (k:=2) (by omega)
  have hpos := near_iff.mp (pack.lapse_lower P ha ha₀ hp).pos
  filter_upwards [hO,hI,hE,hA,eventually_all.mpr hM,hpos,
    ha.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds ha₀)] with x hO hI hE hA hM hpos hax z hz
  have hΩ : ContDiffOn ℝ 2 (pack.lapse a C P.chart x) (cylH4 P.lo P.hi) := by
    simpa only [pack.lapse_proj] using hO.of_le (by norm_num : (2:WithTop ℕ∞)≤((2:ℕ):WithTop ℕ∞))
  have hE' : ContDiffOn ℝ 2 (pack.expense P.chart x) (cylH4 P.lo P.hi) := by
    simpa only [pack.expense_proj] using hE.of_le (by norm_num : (2:WithTop ℕ∞)≤((2:ℕ):WithTop ℕ∞))
  have hI' : ContDiffOn ℝ 2 (rayIntegral a (pack.expense P.chart) x) (cylH4 P.lo P.hi) := by
    simpa only [pack.rayIntegral_proj] using hI.of_le (by norm_num : (2:WithTop ℕ∞)≤((2:ℕ):WithTop ℕ∞))
  have hA' : ContDiffOn ℝ 2 (fun w=>C P.chart x (angle w)) (cylH4 P.lo P.hi) := by
    simpa only [angle,projH4_two,projH4_three] using hA.of_le (by norm_num : (2:WithTop ℕ∞)≤((2:ℕ):WithTop ℕ∞))
  have hM' (i : Fin 3) : ContDiffOn ℝ 2 (fun w=>pack.shape P.chart x w i) (cylH4 P.lo P.hi) := by
    simpa only [pack.shape_proj] using (hM i).of_le (by norm_num : (2:WithTop ℕ∞)≤((2:ℕ):WithTop ℕ∞))
  have hp' (w : Vec4) (hw : w∈cylH4 P.lo P.hi) : 0<pack.lapse a C P.chart x w :=
    by simpa only [pack.lapse_proj] using hpos _ (Patch.project hw)
  have hdet (w : Vec4) (hw : w∈cylH4 P.lo P.hi) :
      0<pack.shape P.chart x w 0*pack.shape P.chart x w 2-(pack.shape P.chart x w 1)^2 := by
    change 0<angularDet (pack.shape P.chart x w)
    rw [pack.shape_det]
    exact sq_pos_of_pos (roundAreaWeight2_pos _)
  have hdiff (w : Vec4) (hw : w∈cylH4 P.lo P.hi) (i : Fin 3) :=
    ((hM' i).contDiffAt ((isOpen_cylH4 _ _).mem_nhds hw)).differentiableAt (by norm_num)
  have hdetV (w : Vec4) (hw : w∈cylH4 P.lo P.hi) (_ : w 0=0) :=
    pack.determinant_time P.chart x w (hdiff w hw)
  have hphi : ContDiffOn ℝ 2 expRadius (cylH4 P.lo P.hi) :=
    (expRadius_smooth.of_le (by simp [smoothOrder])).contDiffOn
  have hΩt := pack.lapse_time P.chart x hax hE'.continuousOn hz.1
    ((hI'.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz.1)).differentiableAt (by norm_num))
    ((hA'.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz.1)).differentiableAt (by norm_num))
  have hΩpos := hp' z hz.1
  have hEnerg := pack.shape_energy P.chart x z hz.1.2
  simp only [metricField,Pi.smul_apply,smul_eq_mul,← expRadius_sq]
  rw [ricci4_stage0_one_one hΩ hphi (hM' 0) (hM' 1) (hM' 2) hp'
    (fun w _=>Real.exp_pos _) (fun w _=>pack.shape_pos P.chart x w) hdet hdetV hz.1 hz.2,
    expRadius_second,(expRadius_PD z).eq,hΩt,expense_proj,hEnerg]
  field_simp [hΩpos.ne']
  ring

end WindowPack

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
