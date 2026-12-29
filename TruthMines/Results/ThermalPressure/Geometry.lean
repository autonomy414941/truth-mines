module

public import TruthMines.Results.ThermalPressure.Data
public import TruthMines.Results.ThermalPressure.Rotation
public import TruthMines.Results.ThermalPressure.Smoothing

/-!
# Spatial Wilson action, support and commutator bounds
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

/-!
## Spatial half weights on arbitrary collections of faces
-/

section

variable {L : ℕ} [NeZero L]

abbrev Obs (L : ℕ) [NeZero L] := SliceObs (cube L) 2

theorem observable_apply (F : Obs L) (v : State L) :
    ⇑(F.M v).1 =ᵐ[law L] (fun U => F.1 U * v.1 U) :=
  physicalSliceMultiplier_apply_ae F.1 F.2 v

theorem observable_bound (F : Obs L) {B : ℝ} (hb : 0 ≤ B) (hf : ∀ U, ‖F.1 U‖ ≤ B) :
    ‖F.M‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun v => ?_
  rw [← Real.norm_of_nonneg hb, ← norm_smul]
  change ‖(F.M v).1‖ ≤ ‖B • v.1‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [observable_apply F v, Lp.coeFn_smul B v.1] with U hu hv
  rw [hu, hv, Pi.smul_apply, norm_smul, norm_mul, Real.norm_of_nonneg hb]
  exact mul_le_mul_of_nonneg_right (hf U) (norm_nonneg _)

theorem observable_commute (F G : Obs L) : Commute F.M G.M := by
  have he : F * G = G * F := by
    apply Subtype.ext
    exact mul_comm F.1 G.1
  rw [Commute, SemiconjBy, ← SliceObs.M_mul, ← SliceObs.M_mul, he]

theorem loop_bound (f : Face L) : ‖(loop f).M‖ ≤ 1 := by
  apply observable_bound _ zero_le_one
  intro U
  let a := plaquetteHolonomy (sliceLift U) f.1
  change ‖(halfTrace a : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h := chord_sq a 1
  rw [inv_one, mul_one] at h
  constructor
  · nlinarith [chord_nonneg a 1, chord_le_two a 1]
  nlinarith [sq_nonneg (chord a 1)]

theorem loop_star (f : Face L) : star (loop f).M = (loop f).M := by
  rw [← SliceObs.M_star]
  congr 1
  apply Subtype.ext
  ext U : 1
  exact Complex.conj_ofReal _

theorem face_gauge (f : Face L) (g : Gauge L) (U : Slice L) :
    faceDefect (sliceGauge g U) f = faceDefect U f := by
  exact congrArg (fun z : ℂ => 1 - z.re) ((loop f).2 g U)

/-- The diagonal weight on any chosen collection of spatial plaquettes. -/
def wall (s : Finset (Face L)) (β : ℝ) : Obs L := by
  refine ⟨⟨fun U => (Real.exp (-(β * (∑ f ∈ s, faceDefect U f) / 2)) : ℂ), ?_⟩, ?_⟩
  · refine Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (((continuous_const.mul (continuous_finsetSum _ fun f _ => ?_)).div_const _).neg))
    exact continuous_const.sub (continuous_halfTrace.comp
      ((continuous_plaquetteHolonomy f.1).comp continuous_sliceLift))
  · intro g U
    simp only [ContinuousMap.coe_mk, face_gauge]

theorem wall_eq (β : ℝ) : (wall (L := L) Finset.univ β).1 = sliceWeight β := by
  ext U : 1
  simp only [wall, ContinuousMap.coe_mk, sliceWeight_apply, spatial_sum]

theorem wall_add (s : Finset (Face L)) (β γ : ℝ) :
    (wall s β).M * (wall s γ).M = (wall s (β+γ)).M := by
  rw [← SliceObs.M_mul]
  congr 1
  apply Subtype.ext
  ext U : 1
  change (wall s β).1 U * (wall s γ).1 U = _
  simp only [wall, ContinuousMap.coe_mk, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

@[simp] theorem wall_zero (s : Finset (Face L)) : (wall s 0).M = 1 := by
  rw [← SliceObs.M_one (S := cube L) (N := 2)]
  congr 1
  apply Subtype.ext
  ext U : 1
  change (wall s 0).1 U = 1
  simp [wall]

theorem wall_union {s t : Finset (Face L)} (h : Disjoint s t) (β : ℝ) :
    (wall (s ∪ t) β).M = (wall s β).M * (wall t β).M := by
  rw [← SliceObs.M_mul]
  congr 1
  apply Subtype.ext
  ext U : 1
  change _ = (wall s β).1 U * (wall t β).1 U
  simp only [wall, ContinuousMap.coe_mk, ← Complex.ofReal_mul, ← Real.exp_add,
    Finset.sum_union h]
  congr 2
  ring

end

/-!
## Incidence bounds on all spatial periods
-/

section

variable {L : ℕ} [NeZero L]

abbrev Point (L : ℕ) := Site4D (sliceLengths (cube L))

omit [NeZero L] in
section

def first (f : Face L) : Edge L := ⟨(f.1.1.1, f.1.1.2.1), f.2⟩

def second (f : Face L) : Edge L :=
  ⟨(shiftSite f.1.1.1 f.1.1.2.1, f.1.1.2.2), both_ne L f⟩

def third (f : Face L) : Edge L :=
  ⟨(shiftSite f.1.1.1 f.1.1.2.2, f.1.1.2.1), f.2⟩

def fourth (f : Face L) : Edge L := ⟨(f.1.1.1, f.1.1.2.2), both_ne L f⟩

/-- The four plaquette edges as a set. Degeneracies at spatial period
one are allowed in the upper estimates. -/
def sides (f : Face L) : Finset (Edge L) := {first f, second f, third f, fourth f}

theorem sides_card (f : Face L) : (sides f).card ≤ 4 := by
  unfold sides
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem linkLift (U : Slice L) (e : Edge L) : sliceLift U e.1 = U e := by
  simp only [sliceLift, dite_eq_left e.2]

theorem face_formula (U : Slice L) (f : Face L) :
    plaquetteHolonomy (sliceLift U) f.1 =
      U (first f) * U (second f) * (U (third f))⁻¹ * (U (fourth f))⁻¹ := by
  rw [← linkLift U (first f), ← linkLift U (second f), ← linkLift U (third f), ← linkLift U (fourth f)]
  rfl

end

/-- The bounded incidence lists of the periodic lattice. -/
def incident (e : Edge L) : Finset (Face L) := Finset.univ.filter fun f => e ∈ sides f

theorem mem_incident (e : Edge L) (f : Face L) : f ∈ incident e ↔ e ∈ sides f := by
  simp [incident]

omit [NeZero L] in
private theorem unshift (a : Point L) (i : Fin 4) :
    Function.update (shiftSite a i) i (shiftSite a i i - 1) = a := by
  simp [shiftSite]

theorem incident_card (e : Edge L) : (incident e).card ≤ 80 := by
  let S := insert e.1.1 (Finset.univ.image (fun i : Fin 4 =>
    Function.update e.1.1 i (e.1.1 i - 1)))
  have hs : S.card ≤ 5 := by
    apply (Finset.card_insert_le _ _).trans
    exact Nat.succ_le_succ (Finset.card_image_le.trans (by simp))
  have he (f : Face L) (h : f ∈ incident e) : f.1.1.1 ∈ S := by
    rw [mem_incident] at h
    simp only [sides, Finset.mem_insert, Finset.mem_singleton] at h
    unfold S
    rcases h with h|h|h|h
    · rw [h]
      exact Finset.mem_insert_self ..
    · rw [h]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨f.1.1.2.1, Finset.mem_univ _, unshift f.1.1.1 _⟩)
    · rw [h]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨f.1.1.2.2, Finset.mem_univ _, unshift f.1.1.1 _⟩)
    · rw [h]
      exact Finset.mem_insert_self ..
  have hm : (incident e).card ≤ (S ×ˢ (Finset.univ : Finset (Fin 4 × Fin 4))).card := by
    apply Finset.card_le_card_of_injOn (fun f : Face L => f.1.1)
    · exact fun f hf => Finset.mem_product.mpr ⟨he f hf, Finset.mem_univ _⟩
    exact fun _ _ _ _ h => Subtype.ext (Subtype.ext h)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hm
  omega

def touched (s : Finset (Edge L)) : Finset (Face L) := s.biUnion incident

def shell (s : Finset (Edge L)) : Finset (Edge L) := s ∪ (touched s).biUnion sides

theorem mem_touched (s : Finset (Edge L)) (f : Face L) :
    f ∈ touched s ↔ ∃ e ∈ s, e ∈ sides f := by
  simp only [touched, Finset.mem_biUnion, mem_incident]

theorem touched_card (s : Finset (Edge L)) : (touched s).card ≤ s.card * 80 := by
  refine Finset.card_biUnion_le.trans ?_
  exact (Finset.sum_le_sum (fun e _ => incident_card e)).trans (by simp)

theorem shell_card (s : Finset (Edge L)) : (shell s).card ≤ s.card * 321 := by
  apply (Finset.card_union_le _ _).trans
  have he : ((touched s).biUnion sides).card ≤ (touched s).card * 4 := by
    refine Finset.card_biUnion_le.trans ?_
    exact (Finset.sum_le_sum (fun f _ => sides_card f)).trans (by simp)
  have ht := touched_card s
  omega

end

/-!
## Uniform one-link oscillation of plaquettes and spatial action
-/

section

variable {L : ℕ} [NeZero L]

/-- Change of variables for a rotation at one spatial link. -/
def move (e : Edge L) (x : Spin) (U : Slice L) : Slice L := U * Pi.mulSingle e x

omit [NeZero L] in
section

theorem moved (e : Edge L) (x : Spin) (U : Slice L) :
    move e x U e = U e * x := by simp [move]

theorem fixed {e i : Edge L} (h : i ≠ e) (x : Spin) (U : Slice L) :
    move e x U i = U i := by simp [move, h]

theorem chord_move (e i : Edge L) (x : Spin) (U : Slice L) :
    chord (move e x U i) (U i) ≤ chord x 1 := by
  by_cases h : i = e
  · subst i
    rw [moved, ← chord_left (U e) x 1, mul_one]
  rw [fixed h, chord_self]
  exact chord_nonneg _ _

theorem trace_lip (a b : Spin) :
    |halfTrace a - halfTrace b| ≤ 2 * chord a b := by
  have h := chord_sq a 1
  have k := chord_sq b 1
  rw [inv_one, mul_one] at h k
  have h1 : |chord a 1 - chord b 1| ≤ chord a b := by
    rw [abs_le]
    constructor <;> linarith [chord_tri a b 1, chord_tri b a 1, chord_comm a b]
  have h2 : |chord a 1 + chord b 1| ≤ 4 := by
    rw [abs_of_nonneg (add_nonneg (chord_nonneg _ _) (chord_nonneg _ _))]
    linarith [chord_le_two a 1, chord_le_two b 1]
  have hp := mul_le_mul h1 h2 (abs_nonneg _) (chord_nonneg _ _)
  rw [← abs_mul, mul_comm (_ - _), ← sq_sub_sq, h, k,
    show 2 * (1 - halfTrace a) - 2 * (1 - halfTrace b) =
      -2 * (halfTrace a - halfTrace b) by ring, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
    at hp
  linarith

theorem face_move (e : Edge L) (x : Spin) (U : Slice L) (f : Face L) :
    |faceDefect (move e x U) f - faceDefect U f| ≤ 8 * chord x 1 := by
  rw [faceDefect, faceDefect, sub_sub_sub_cancel_left, abs_sub_comm]
  refine (trace_lip _ _).trans ?_
  rw [face_formula, face_formula]
  have he := chord_mul (move e x U (first f)) (U (first f))
    (move e x U (second f)) (U (second f))
  have h1 := chord_mul (move e x U (first f) * move e x U (second f))
    (U (first f) * U (second f)) (move e x U (third f))⁻¹ (U (third f))⁻¹
  rw [chord_inverse] at h1
  apply le_trans (mul_le_mul_of_nonneg_left (chord_mul _ _ _ _) (by norm_num : (0:ℝ) ≤ 2))
  rw [chord_inverse]
  linarith [chord_move e (first f) x U, chord_move e (second f) x U,
    chord_move e (third f) x U, chord_move e (fourth f) x U]

theorem face_unchanged (e : Edge L) (x : Spin) (U : Slice L) (f : Face L) (h : e ∉ sides f) :
    faceDefect (move e x U) f = faceDefect U f := by
  simp only [sides, Finset.mem_insert, Finset.mem_singleton, not_or] at h
  simp only [faceDefect, face_formula, fixed (Ne.symm h.1), fixed (Ne.symm h.2.1),
    fixed (Ne.symm h.2.2.1), fixed (Ne.symm h.2.2.2)]

end

theorem action_move (e : Edge L) (x : Spin) (U : Slice L) (β : ℝ) :
    |spatialActionOnSlice β (sliceLift (move e x U)) - spatialActionOnSlice β (sliceLift U)| ≤
      |β| * (640 * chord x 1) := by
  rw [spatial_sum, spatial_sum, ← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← Finset.sum_subset (Finset.subset_univ (incident e)) (by
    intro f _ hf
    rw [face_unchanged e x U f (mt (mem_incident e f).mpr hf), sub_self])]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (fun f _ => face_move e x U f)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hn : ((incident e).card : ℝ) ≤ 80 := by exact_mod_cast incident_card e
  nlinarith [mul_le_mul_of_nonneg_right hn (chord_nonneg x 1)]

end

/-!
## Operator commutators from one-link variations of a multiplier
-/

section

variable {L : ℕ} [NeZero L]

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

theorem turn_ae (e : Edge L) (x : Spin) (v : All L) :
    ⇑(turn e x v) =ᵐ[law L] (fun U => v (move e x U)) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_mul_right (law L) (Pi.mulSingle e x))

theorem full_multiplier (F : Obs L) (v : State L) :
    (F.M v).1 = continuousL2Multiplier (law L) F.1 v.1 := by
  apply Lp.ext
  exact (observable_apply _ _).trans (continuousL2Multiplier_ae _ _ _).symm

private theorem turn_error (e : Edge L) (x : Spin) (F : Obs L)
    {b : ℝ} (hb : 0 ≤ b) (hf : ∀ U, ‖F.1 (move e x U) - F.1 U‖ ≤ b) (v : State L) :
    ‖turn e x (F.M v).1 - continuousL2Multiplier (law L) F.1 (turn e x v.1)‖ ≤ b * ‖v‖ := by
  have hn : ‖b • turn e x v.1‖ = b * ‖v‖ := by
    rw [norm_smul, turn_norm, Real.norm_of_nonneg hb]; rfl
  rw [← hn]
  apply Lp.norm_le_norm_of_ae_le
  have hm : MeasurePreserving (move e x) (law L) (law L) :=
    measurePreserving_mul_right (law L) (Pi.mulSingle e x)
  have hu := hm.quasiMeasurePreserving.ae_eq_comp (observable_apply F v)
  filter_upwards [Lp.coeFn_sub (turn e x (F.M v).1)
    (continuousL2Multiplier (law L) F.1 (turn e x v.1)), turn_ae e x (F.M v).1,
    hu, turn_ae e x v.1, continuousL2Multiplier_ae (law L) F.1 (turn e x v.1),
    Lp.coeFn_smul b (turn e x v.1)] with U hs h1 h2 h3 h4 h5
  simp only [Function.comp_apply] at h2
  rw [hs, Pi.sub_apply, h1, h2, h4, h5, Pi.smul_apply, h3, ← sub_mul, norm_mul,
    norm_smul, Real.norm_of_nonneg hb]
  exact mul_le_mul_of_nonneg_right (hf U) (norm_nonneg _)

theorem link_commutator (e : Edge L) {q : LinkFn} (hq : Central q)
    (F : Obs L) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ x U, ‖F.1 (move e x U) - F.1 U‖ ≤ b * chord x 1) :
    ‖linkOp e hq * F.M - F.M * linkOp e hq‖ ≤ b * moment q := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hb (moment_nonneg q)) fun v => ?_
  let B := continuousL2Multiplier (law L) F.1
  change ‖(linkOp e hq (F.M v)).1 - (F.M (linkOp e hq v)).1‖ ≤ _
  rw [linkOp_apply, full_multiplier F (linkOp e hq v), linkOp_apply,
    convolve_apply, convolve_apply, ← B.integral_comp_comm (turn_integrable e q v.1)]
  have hi : Integrable (fun x => B (q x • turn e x v.1)) linkHaar :=
    compact_int (B.continuous.comp (q.continuous.smul (turn_continuous e v.1)))
  rw [← integral_sub (turn_integrable e q (F.M v).1) hi]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hj : Integrable (fun x => b * (‖q x‖ * chord x 1) * ‖v‖) linkHaar :=
    compact_int ((continuous_const.mul (q.continuous.norm.mul chord_continuous)).mul
      continuous_const)
  rw [moment, ← integral_const_mul, ← integral_mul_const]
  apply integral_mono ((turn_integrable e q (F.M v).1).sub hi).norm hj
  intro x
  dsimp only [Pi.sub_apply]
  rw [map_smul, ← smul_sub, norm_smul]
  apply (mul_le_mul_of_nonneg_left (turn_error e x F (mul_nonneg hb (chord_nonneg _ _))
    (hf x) v) (norm_nonneg _)).trans_eq
  ring

theorem link_commute_of_fixed (e : Edge L) {q : LinkFn} (hq : Central q)
    (F : Obs L) (hf : ∀ x U, F.1 (move e x U) = F.1 U) :
    Commute (linkOp e hq) F.M := by
  have h := link_commutator e hq F (le_refl 0) (fun x U => by rw [hf]; simp)
  rw [zero_mul] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

end

end TruthMines.ThermalPressure
