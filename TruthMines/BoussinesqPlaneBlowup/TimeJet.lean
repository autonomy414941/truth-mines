import TruthMines.BoussinesqPlaneBlowup.FieldAlgebra

/-!
# Time jets of time-dependent fields

A jet consists of a field and its first two time derivatives. Such jets are closed under sums,
products, bounded linear maps and limits. A field that vanishes at both time endpoints is recovered
from its second derivative.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff Topology

namespace TruthMines.BoussinesqPlaneBlowup

section Deriv

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {τ : ℝ} {hτ : 0 < τ}

theorem IsTimeDeriv.smul (c : ℝ) {u u' : C(Time τ, E)} (hu : IsTimeDeriv hτ u u') :
    IsTimeDeriv hτ (c • u) (c • u') := fun t ht => (hu t ht).const_smul c

theorem IsTimeDeriv.map (L : E →L[ℝ] F) {u u' : C(Time τ, E)} (hu : IsTimeDeriv hτ u u') :
    IsTimeDeriv hτ (mapTime τ L u) (mapTime τ L u') := fun t ht =>
  L.hasFDerivAt.comp_hasDerivWithinAt t (hu t ht)

theorem IsTimeDeriv.map₂ (L : E →L[ℝ] F →L[ℝ] G) {u u' : C(Time τ, E)} {v v' : C(Time τ, F)}
    (hu : IsTimeDeriv hτ u u') (hv : IsTimeDeriv hτ v v') :
    IsTimeDeriv hτ (BoussinesqPlaneBlowup.applyTime τ (mapTime τ L u) v)
      (BoussinesqPlaneBlowup.applyTime τ (mapTime τ L u') v +
        BoussinesqPlaneBlowup.applyTime τ (mapTime τ L u) v') :=
  (hu.map L).applyTime hv

/-- A function is the primitive of its time derivative. -/
theorem IsTimeDeriv.eq_primitive [CompleteSpace E] {u u' : C(Time τ, E)}
    (hu : IsTimeDeriv hτ u u') (t : Time τ) :
    u t = u (initialTime hτ) + primitive hτ u' t := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2.1
    ((continuous_lift hτ u).continuousOn) (fun s hs => (hu s ⟨hs.1.le, hs.2.le.trans t.2.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le t.2.2)))
    ((continuous_lift hτ u').intervalIntegrable _ _)
  rw [primitive_apply, h, lift_coe, lift_of_mem hτ u ⟨le_rfl, hτ.le⟩]
  change _ = u (initialTime hτ) + (u t - u (initialTime hτ))
  abel

/-- The time derivative is a closed relation. -/
theorem isTimeDeriv_of_tendsto [CompleteSpace E] {u u' : ℕ → C(Time τ, E)} {v v' : C(Time τ, E)}
    (h : ∀ n, IsTimeDeriv hτ (u n) (u' n)) (hu : Tendsto u atTop (𝓝 v))
    (hu' : Tendsto u' atTop (𝓝 v')) : IsTimeDeriv hτ v v' := by
  have h1 : v = constTime τ (v (initialTime hτ)) + primitive hτ v' := by
    have h2 : ∀ n, u n = constTime τ (u n (initialTime hτ)) + primitive hτ (u' n) := fun n =>
      ContinuousMap.ext fun t => (h n).eq_primitive t
    have h3 : Tendsto (fun n => constTime τ (u n (initialTime hτ)) + primitive hτ (u' n)) atTop
        (𝓝 (constTime τ (v (initialTime hτ)) + primitive hτ v')) :=
      (((constTime τ).continuous.tendsto _).comp
        (((ContinuousMap.evalCLM ℝ (initialTime hτ)).continuous.tendsto v).comp hu)).add
        (((primitive hτ).continuous.tendsto _).comp hu')
    exact tendsto_nhds_unique hu (h3.congr fun n => (h2 n).symm)
  rw [h1]
  have h4 := (isTimeDeriv_constTime hτ (v (initialTime hτ))).add (isTimeDeriv_primitive hτ v')
  rwa [zero_add] at h4

end Deriv

/-- A closed subspace that is invariant under translations is invariant under derivatives. -/
theorem dir_mem {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [Shift B]
    {S : Submodule ℝ B} (hS : IsClosed (S : Set B)) (hinv : ∀ v, ∀ x ∈ S, shift v x ∈ S) {x : B}
    (hx : IsSmooth x) (hxS : x ∈ S) (e : Shifts) : dir e x ∈ S := by
  have h1 : HasDerivAt (fun s : ℝ => orb x (s • e)) (dir e x) 0 := by
    have h2 := (hx.hasFDerivAt ((0 : ℝ) • e)).comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).smul_const e)
    rw [one_smul, zero_smul] at h2
    exact h2
  refine hS.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp h1) (Eventually.of_forall fun s => ?_)
  rw [slope_def_module]
  exact S.smul_mem _ (S.sub_mem (hinv _ x hxS) (hinv _ x hxS))

variable {τ : ℝ} (hτ : 0 < τ)

/-- A time-dependent field as a continuous function of time. -/
def TF.toC (f : TF τ) : C(Time τ, WaveField) := f

/-- Jets whose entries are the successive time derivatives of the first one. -/
def realJets : Submodule ℝ (Jet τ) where
  carrier := {a | IsTimeDeriv hτ (d0 a).toC (d1 a).toC ∧ IsTimeDeriv hτ (d1 a).toC (d2 a).toC}
  zero_mem' := by
    have h := isTimeDeriv_constTime hτ (0 : WaveField)
    rw [map_zero] at h
    exact ⟨h, h⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  smul_mem' c _ ha := ⟨ha.1.smul c, ha.2.smul c⟩

/-- Jets that vanish at both time endpoints. -/
def nullJets : Submodule ℝ (Jet τ) where
  carrier := {a | a ∈ realJets hτ ∧ atTime (initialTime hτ) (d0 a) = 0 ∧
    atTime (finalTime hτ) (d0 a) = 0}
  zero_mem' := ⟨(realJets hτ).zero_mem, by simp, by simp⟩
  add_mem' ha hb := ⟨(realJets hτ).add_mem ha.1 hb.1, by
    rw [map_add, map_add, ha.2.1, hb.2.1, add_zero], by
    rw [map_add, map_add, ha.2.2, hb.2.2, add_zero]⟩
  smul_mem' c _ ha := ⟨(realJets hτ).smul_mem c ha.1, by
    rw [map_smul, map_smul, ha.2.1, smul_zero], by rw [map_smul, map_smul, ha.2.2, smul_zero]⟩

theorem isClosed_realJets : IsClosed (realJets hτ : Set (Jet τ)) := by
  refine IsSeqClosed.isClosed fun a b ha hab => ?_
  have h0 : Tendsto (fun n => (d0 (a n)).toC) atTop (𝓝 (d0 b).toC) :=
    (d0.continuous.tendsto b).comp hab
  have h1 : Tendsto (fun n => (d1 (a n)).toC) atTop (𝓝 (d1 b).toC) :=
    (d1.continuous.tendsto b).comp hab
  have h2 : Tendsto (fun n => (d2 (a n)).toC) atTop (𝓝 (d2 b).toC) :=
    (d2.continuous.tendsto b).comp hab
  exact ⟨isTimeDeriv_of_tendsto (fun n => (ha n).1) h0 h1,
    isTimeDeriv_of_tendsto (fun n => (ha n).2) h1 h2⟩

theorem isClosed_nullJets : IsClosed (nullJets hτ : Set (Jet τ)) := by
  have h : (nullJets hτ : Set (Jet τ)) = (realJets hτ : Set (Jet τ)) ∩
      ({a | atTime (initialTime hτ) (d0 a) = 0} ∩ {a | atTime (finalTime hτ) (d0 a) = 0}) := rfl
  rw [h]
  refine (isClosed_realJets hτ).inter (IsClosed.inter ?_ ?_)
  · exact isClosed_eq ((atTime _).continuous.comp d0.continuous) continuous_const
  · exact isClosed_eq ((atTime _).continuous.comp d0.continuous) continuous_const

theorem shift_mem_realJets (v : Shifts) (a : Jet τ) (ha : a ∈ realJets hτ) :
    shift v a ∈ realJets hτ :=
  ⟨ha.1.map (shift v).toContinuousLinearMap, ha.2.map (shift v).toContinuousLinearMap⟩

theorem shift_mem_nullJets (v : Shifts) (a : Jet τ) (ha : a ∈ nullJets hτ) :
    shift v a ∈ nullJets hτ :=
  ⟨shift_mem_realJets hτ v a ha.1, by rw [d0_shift, atTime_shift, ha.2.1, map_zero], by
    rw [d0_shift, atTime_shift, ha.2.2, map_zero]⟩

variable {hτ}

theorem dir_mem_realJets {a : Jet τ} (hs : IsSmooth a) (ha : a ∈ realJets hτ) (e : Shifts) :
    dir e a ∈ realJets hτ :=
  dir_mem (isClosed_realJets hτ) (shift_mem_realJets hτ) hs ha e

theorem dir_mem_nullJets {a : Jet τ} (hs : IsSmooth a) (ha : a ∈ nullJets hτ) (e : Shifts) :
    dir e a ∈ nullJets hτ :=
  dir_mem (isClosed_nullJets hτ) (shift_mem_nullJets hτ) hs ha e

theorem jmul_mem_realJets {a b : Jet τ} (ha : a ∈ realJets hτ) (hb : b ∈ realJets hτ) :
    jmul τ a b ∈ realJets hτ := by
  refine ⟨ha.1.map₂ fmul hb.1, ?_⟩
  have h := (ha.2.map₂ fmul hb.1).add (ha.1.map₂ fmul hb.2)
  refine (congrArg (IsTimeDeriv hτ _) ?_).mp h
  change (d2 a ⋆ d0 b + d1 a ⋆ d1 b) + (d1 a ⋆ d1 b + d0 a ⋆ d2 b) =
    d2 a ⋆ d0 b + (2 : ℝ) • (d1 a ⋆ d1 b) + d0 a ⋆ d2 b
  rw [two_smul]; abel

theorem jmul_mem_nullJets {a b : Jet τ} (ha : a ∈ realJets hτ) (hb : b ∈ nullJets hτ) :
    jmul τ a b ∈ nullJets hτ := by
  refine ⟨jmul_mem_realJets ha hb.1, ?_, ?_⟩
  · rw [d0_jmul, atTime_tmul, hb.2.1, map_zero]
  · rw [d0_jmul, atTime_tmul, hb.2.2, map_zero]

variable (hτ)

/-- The jet that vanishes at both endpoints and has a given second derivative. -/
noncomputable def greenJet : TF τ →L[ℝ] Jet τ :=
  show C(Time τ, WaveField) →L[ℝ] C(Time τ, WaveField) × C(Time τ, WaveField) ×
      C(Time τ, WaveField) from
    (green hτ).prod ((greenDeriv hτ).prod (ContinuousLinearMap.id ℝ _))

theorem d2_greenJet (y : TF τ) : d2 (greenJet hτ y) = y := rfl

theorem greenJet_mem (y : TF τ) : greenJet hτ y ∈ nullJets hτ :=
  ⟨⟨isTimeDeriv_green hτ y, isTimeDeriv_greenDeriv hτ y⟩, green_initial hτ y, green_final hτ y⟩

theorem greenJet_shift (v : Shifts) (y : TF τ) :
    greenJet hτ (shift v y) = shift v (greenJet hτ y) := by
  refine Jet.ext ?_ ?_ rfl
  · exact (mapTime_green hτ (shift v).toContinuousLinearMap y.toC).symm
  · exact (mapTime_greenDeriv hτ (shift v).toContinuousLinearMap y.toC).symm

theorem norm_greenJet_le (h1 : τ ≤ 1) (y : TF τ) : ‖greenJet hτ y‖ ≤ 2 * ‖y‖ := by
  have hy := norm_nonneg y
  refine Jet.norm_le ?_ ?_ ?_
  · refine (norm_green_apply_le hτ y.toC).trans ?_
    change 2 * τ ^ 2 * ‖y‖ ≤ _
    have : τ ^ 2 ≤ 1 := pow_le_one₀ hτ.le h1
    nlinarith
  · refine (norm_greenDeriv_apply_le hτ y.toC).trans ?_
    change 2 * τ * ‖y‖ ≤ _
    nlinarith
  · rw [d2_greenJet]; linarith

end TruthMines.BoussinesqPlaneBlowup
