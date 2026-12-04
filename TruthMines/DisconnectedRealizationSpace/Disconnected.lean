import Mathlib.Topology.Order.IntermediateValue
import TruthMines.DisconnectedRealizationSpace.Normalization

/-!
# Disconnectedness of the 12-Point Realization Space

This module proves that the continuous separating invariant `g ∘ σ : RealizationSpace chi12 → ℝ`
takes values `1/2` at `[X1]` and `-1/2` at `[X2]` while never vanishing, establishing that:
* Tsukamoto's quotient realization space `RealizationSpace chi12 = {X : χ_X = ±χ} / GL(3, ℝ)` is
  neither preconnected nor connected, and admits no continuous path joining `[X1]` and `[X2]`;
* `RealizationSpace chi12` is homeomorphic to `PosRealizationSpace chi12 = {X : χ_X = χ} / GL⁺(3, ℝ)`,
  so `PosRealizationSpace chi12` is likewise disconnected with no path between the classes of `X1`
  and `X2`;
* the unquotiented realization sets `RealizationSet chi12` and `PosRealizationSet chi12` are also
  disconnected and admit no continuous path joining `X1` and `X2`.
-/

namespace TruthMines.DisconnectedRealizationSpace

/-- The quotient class of `matX1` in `RealizationSpace chi12`. -/
def classX1 : RealizationSpace chi12 :=
  Quotient.mk (glSetoid chi12) ⟨matX1, matX1_mem_realizationSet⟩

/-- The quotient class of `matX2` in `RealizationSpace chi12`. -/
def classX2 : RealizationSpace chi12 :=
  Quotient.mk (glSetoid chi12) ⟨matX2, matX2_mem_realizationSet⟩

/-- The positive quotient class of `matX1` in `PosRealizationSpace chi12`. -/
def posClassX1 : PosRealizationSpace chi12 :=
  Quotient.mk (glPosSetoid chi12) ⟨matX1, matX1_mem_posRealizationSet⟩

/-- The positive quotient class of `matX2` in `PosRealizationSpace chi12`. -/
def posClassX2 : PosRealizationSpace chi12 :=
  Quotient.mk (glPosSetoid chi12) ⟨matX2, matX2_mem_posRealizationSet⟩

/-- Continuous real-valued separating function `g ∘ σ` on `RealizationSpace chi12`. -/
noncomputable def sepOnSpace : RealizationSpace chi12 → ℝ :=
  fun x ↦ sepPoly (paramMap x)

lemma continuous_sepPoly : Continuous sepPoly := by
  unfold sepPoly; fun_prop

theorem continuous_sepOnSpace : Continuous sepOnSpace :=
  continuous_sepPoly.comp continuous_paramMap

theorem sepOnSpace_ne_zero (x : RealizationSpace chi12) : sepOnSpace x ≠ 0 :=
  sepPoly_paramMap_ne_zero x

theorem sepOnSpace_classX1 : sepOnSpace classX1 = 1 / 2 := by
  change sepPoly (paramOfMatrix matX1) = 1 / 2
  rw [paramOfMatrix_matX1, sepPoly_at_X1]

theorem sepOnSpace_classX2 : sepOnSpace classX2 = -1 / 2 := by
  change sepPoly (paramOfMatrix matX2) = -1 / 2
  rw [paramOfMatrix_matX2, sepPoly_at_X2]

/-- General topological separation lemma: a continuous nowhere-zero real-valued function taking
opposite signs at two points `a, b` proves that the space is neither preconnected nor connected,
that `a` and `b` lie in distinct connected components, and that no continuous path connects `a`
to `b`. -/
theorem disconnected_of_sep {α : Type*} [TopologicalSpace α]
    (f : α → ℝ) (hf : Continuous f) (h0 : ∀ x : α, f x ≠ 0)
    {a b : α} (ha : 0 < f a) (hb : f b < 0) :
    ¬ IsPreconnected (Set.univ : Set α) ∧
    ¬ IsConnected (Set.univ : Set α) ∧
    ¬ ConnectedSpace α ∧
    connectedComponent a ≠ connectedComponent b ∧
    ¬ Joined a b ∧
    IsEmpty (Path a b) := by
  let U : Set α := {x | 0 < f x}
  let V : Set α := {x | f x < 0}
  have hU_open : IsOpen U := isOpen_lt continuous_const hf
  have hV_open : IsOpen V := isOpen_lt hf continuous_const
  have hcov_all : ∀ x : α, x ∈ U ∪ V := fun x ↦ by
    rcases lt_or_gt_of_ne (h0 x) with hlt | hgt
    · exact Or.inr hlt
    · exact Or.inl hgt
  have hnot_pre : ¬ IsPreconnected (Set.univ : Set α) := by
    intro hpre
    have hcov : (Set.univ : Set α) ⊆ U ∪ V := fun x _ ↦ hcov_all x
    have hneU : (Set.univ ∩ U).Nonempty := ⟨a, trivial, ha⟩
    have hneV : (Set.univ ∩ V).Nonempty := ⟨b, trivial, hb⟩
    obtain ⟨x, _, hxU, hxV⟩ := hpre U V hU_open hV_open hcov hneU hneV
    exact lt_asymm (show 0 < f x from hxU) (show f x < 0 from hxV)
  have hnot_conn : ¬ IsConnected (Set.univ : Set α) := fun h ↦ hnot_pre h.2
  have hnot_cspace : ¬ ConnectedSpace α := fun _ ↦ hnot_pre isPreconnected_univ
  have hcomp_ne : connectedComponent a ≠ connectedComponent b := by
    intro heq
    have hb_mem : b ∈ connectedComponent a := by
      rw [heq]; exact mem_connectedComponent
    have hpre : IsPreconnected (connectedComponent a) := isPreconnected_connectedComponent
    have hcov : connectedComponent a ⊆ U ∪ V := fun x _ ↦ hcov_all x
    have hneU : (connectedComponent a ∩ U).Nonempty := ⟨a, mem_connectedComponent, ha⟩
    have hneV : (connectedComponent a ∩ V).Nonempty := ⟨b, hb_mem, hb⟩
    obtain ⟨x, _, hxU, hxV⟩ := hpre U V hU_open hV_open hcov hneU hneV
    exact lt_asymm (show 0 < f x from hxU) (show f x < 0 from hxV)
  have hempty : IsEmpty (Path a b) := by
    refine ⟨fun γ ↦ ?_⟩
    let φ : ℝ → ℝ := fun t ↦ f (γ (Set.projIcc 0 1 zero_le_one t))
    have hφ_cont : Continuous φ :=
      hf.comp (γ.continuous.comp continuous_projIcc)
    have hφ0 : φ 0 = f a := by
      change f (γ (Set.projIcc 0 1 zero_le_one 0)) = f a
      have hp0 : Set.projIcc 0 1 zero_le_one (0 : ℝ) = (0 : unitInterval) := by
        ext; simp [Set.projIcc_left]
      rw [hp0, γ.source]
    have hφ1 : φ 1 = f b := by
      change f (γ (Set.projIcc 0 1 zero_le_one 1)) = f b
      have hp1 : Set.projIcc 0 1 zero_le_one (1 : ℝ) = (1 : unitInterval) := by
        ext; simp [Set.projIcc_right]
      rw [hp1, γ.target]
    have h0_mem : (0 : ℝ) ∈ Set.Icc (φ 1) (φ 0) := by
      rw [hφ0, hφ1]; exact ⟨hb.le, ha.le⟩
    have hivt := intermediate_value_Icc' zero_le_one hφ_cont.continuousOn h0_mem
    obtain ⟨t, _, ht0⟩ := hivt
    exact h0 (γ (Set.projIcc 0 1 zero_le_one t)) ht0
  have hnot_joined : ¬ Joined a b := fun h ↦ hempty.false h.some
  exact ⟨hnot_pre, hnot_conn, hnot_cspace, hcomp_ne, hnot_joined, hempty⟩

/-- Main disconnection theorem for Tsukamoto's quotient realization space
`RealizationSpace chi12 = {X : χ_X = ±χ} / GL(3, ℝ)`. -/
theorem realizationSpace_disconnected :
    ¬ IsPreconnected (Set.univ : Set (RealizationSpace chi12)) ∧
    ¬ IsConnected (Set.univ : Set (RealizationSpace chi12)) ∧
    ¬ ConnectedSpace (RealizationSpace chi12) ∧
    connectedComponent classX1 ≠ connectedComponent classX2 ∧
    ¬ Joined classX1 classX2 ∧
    IsEmpty (Path classX1 classX2) :=
  disconnected_of_sep sepOnSpace continuous_sepOnSpace sepOnSpace_ne_zero
    (by rw [sepOnSpace_classX1]; norm_num)
    (by rw [sepOnSpace_classX2]; norm_num)

/-- Homeomorphism `RealizationSpace chi12 ≃ₜ PosRealizationSpace chi12` induced by projective
frame normalization `X ↦ N_X * X` and inclusion `PosRealizationSet chi12 ↪ RealizationSet chi12`. -/
noncomputable def realizationSpaceHomeomorphPos :
    RealizationSpace chi12 ≃ₜ PosRealizationSpace chi12 where
  toFun :=
    Quotient.lift
      (fun X : RealizationSet chi12 ↦
        Quotient.mk (glPosSetoid chi12)
          ⟨normRealization X.1, normRealization_mem_posRealizationSet X.2⟩)
      (by
        intro X Y h
        rcases h with ⟨A, hA, hAX⟩
        apply Quotient.sound
        change ∃ B : Matrix (Fin 3) (Fin 3) ℝ, 0 < B.det ∧ B * normRealization X.1 = normRealization Y.1
        refine ⟨1, by simp, ?_⟩
        rw [Matrix.one_mul, ← hAX, normRealization_mul_left X.2 hA])
  invFun :=
    Quotient.lift
      (fun X : PosRealizationSet chi12 ↦
        Quotient.mk (glSetoid chi12) ⟨X.1, Or.inl X.2⟩)
      (by
        intro X Y h
        rcases h with ⟨A, hA, hAX⟩
        apply Quotient.sound
        exact ⟨A, hA.ne', hAX⟩)
  left_inv x := by
    refine Quotient.inductionOn x fun X ↦ ?_
    apply Quotient.sound
    change ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.det ≠ 0 ∧ A * normRealization X.1 = X.1
    have hdet := normMatrix_det_ne_zero X.2
    have hu : IsUnit (normMatrix X.1).det := isUnit_iff_ne_zero.mpr hdet
    have hinv_det : (normMatrix X.1)⁻¹.det ≠ 0 := by
      intro h0
      have h1 : (normMatrix X.1 * (normMatrix X.1)⁻¹).det = 1 := by
        rw [Matrix.mul_nonsing_inv _ hu, Matrix.det_one]
      rw [Matrix.det_mul, h0, mul_zero] at h1
      exact zero_ne_one h1
    refine ⟨(normMatrix X.1)⁻¹, hinv_det, ?_⟩
    unfold normRealization
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  right_inv x := by
    refine Quotient.inductionOn x fun X ↦ ?_
    apply Quotient.sound
    change ∃ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det ∧ A * normRealization X.1 = X.1
    have hpos := normMatrix_det_pos_of_pos X.2
    have hu : IsUnit (normMatrix X.1).det := isUnit_iff_ne_zero.mpr hpos.ne'
    have hinv_pos : 0 < (normMatrix X.1)⁻¹.det := by
      have h1 : (normMatrix X.1).det * (normMatrix X.1)⁻¹.det = 1 := by
        rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ hu, Matrix.det_one]
      nlinarith
    refine ⟨(normMatrix X.1)⁻¹, hinv_pos, ?_⟩
    unfold normRealization
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  continuous_toFun := by
    refine Continuous.quotient_lift ?_ _
    exact continuous_quotient_mk'.comp (continuous_normRealization_on.subtype_mk _)
  continuous_invFun := by
    refine Continuous.quotient_lift ?_ _
    exact continuous_quotient_mk'.comp (continuous_subtype_val.subtype_mk _)

/-- Disconnectedness of the positive quotient realization space `PosRealizationSpace chi12`. -/
theorem posRealizationSpace_disconnected :
    ¬ IsPreconnected (Set.univ : Set (PosRealizationSpace chi12)) ∧
    ¬ IsConnected (Set.univ : Set (PosRealizationSpace chi12)) ∧
    ¬ ConnectedSpace (PosRealizationSpace chi12) ∧
    connectedComponent posClassX1 ≠ connectedComponent posClassX2 ∧
    ¬ Joined posClassX1 posClassX2 ∧
    IsEmpty (Path posClassX1 posClassX2) := by
  let f : PosRealizationSpace chi12 → ℝ := fun x ↦ sepOnSpace (realizationSpaceHomeomorphPos.symm x)
  have hf : Continuous f := continuous_sepOnSpace.comp realizationSpaceHomeomorphPos.symm.continuous
  have h0 : ∀ x, f x ≠ 0 := fun x ↦ sepOnSpace_ne_zero _
  have h1 : f posClassX1 = 1 / 2 := sepOnSpace_classX1
  have h2 : f posClassX2 = -1 / 2 := sepOnSpace_classX2
  exact disconnected_of_sep f hf h0 (by rw [h1]; norm_num) (by rw [h2]; norm_num)

/-- Disconnectedness of the unquotiented realization set `RealizationSet chi12` (both as a subset
of `Matrix (Fin 3) (Fin 12) ℝ` and as a subspace subtype, including distinct connected components
and non-existence of paths between `matX1` and `matX2`). -/
theorem realizationSet_disconnected :
    ¬ IsPreconnected (RealizationSet chi12) ∧
    ¬ IsConnected (RealizationSet chi12) ∧
    ¬ ConnectedSpace (RealizationSet chi12) ∧
    connectedComponent (⟨matX1, matX1_mem_realizationSet⟩ : RealizationSet chi12) ≠
      connectedComponent (⟨matX2, matX2_mem_realizationSet⟩ : RealizationSet chi12) ∧
    ¬ Joined (⟨matX1, matX1_mem_realizationSet⟩ : RealizationSet chi12)
             (⟨matX2, matX2_mem_realizationSet⟩ : RealizationSet chi12) ∧
    IsEmpty (Path (⟨matX1, matX1_mem_realizationSet⟩ : RealizationSet chi12)
                  (⟨matX2, matX2_mem_realizationSet⟩ : RealizationSet chi12)) := by
  let f : RealizationSet chi12 → ℝ := fun X ↦ sepPoly (paramOfMatrix X.1)
  have hf : Continuous f := continuous_sepPoly.comp continuous_paramOfMatrix_on
  have h0 : ∀ X, f X ≠ 0 := fun X ↦ sepPoly_paramOfMatrix_ne_zero X.2
  have ha : 0 < f ⟨matX1, matX1_mem_realizationSet⟩ := by
    change 0 < sepPoly (paramOfMatrix matX1)
    rw [paramOfMatrix_matX1, sepPoly_at_X1]; norm_num
  have hb : f ⟨matX2, matX2_mem_realizationSet⟩ < 0 := by
    change sepPoly (paramOfMatrix matX2) < 0
    rw [paramOfMatrix_matX2, sepPoly_at_X2]; norm_num
  obtain ⟨hnot_pre_sub, _, hnot_cspace, hcomp_ne, hnot_joined, hempty⟩ :=
    disconnected_of_sep f hf h0 ha hb
  have hnot_pre : ¬ IsPreconnected (RealizationSet chi12) := fun h ↦
    hnot_pre_sub (isPreconnected_iff_preconnectedSpace.mp h).isPreconnected_univ
  exact ⟨hnot_pre, fun h ↦ hnot_pre h.2, hnot_cspace, hcomp_ne, hnot_joined, hempty⟩

/-- Disconnectedness of the unquotiented positive realization set `PosRealizationSet chi12` (both as
a subset of `Matrix (Fin 3) (Fin 12) ℝ` and as a subspace subtype, including distinct connected
components and non-existence of paths between `matX1` and `matX2`). -/
theorem posRealizationSet_disconnected :
    ¬ IsPreconnected (PosRealizationSet chi12) ∧
    ¬ IsConnected (PosRealizationSet chi12) ∧
    ¬ ConnectedSpace (PosRealizationSet chi12) ∧
    connectedComponent (⟨matX1, matX1_mem_posRealizationSet⟩ : PosRealizationSet chi12) ≠
      connectedComponent (⟨matX2, matX2_mem_posRealizationSet⟩ : PosRealizationSet chi12) ∧
    ¬ Joined (⟨matX1, matX1_mem_posRealizationSet⟩ : PosRealizationSet chi12)
             (⟨matX2, matX2_mem_posRealizationSet⟩ : PosRealizationSet chi12) ∧
    IsEmpty (Path (⟨matX1, matX1_mem_posRealizationSet⟩ : PosRealizationSet chi12)
                  (⟨matX2, matX2_mem_posRealizationSet⟩ : PosRealizationSet chi12)) := by
  let incl : PosRealizationSet chi12 → RealizationSet chi12 := fun X ↦ ⟨X.1, Or.inl X.2⟩
  have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
  let f : PosRealizationSet chi12 → ℝ :=
    (fun X : RealizationSet chi12 ↦ sepPoly (paramOfMatrix X.1)) ∘ incl
  have hf : Continuous f := (continuous_sepPoly.comp continuous_paramOfMatrix_on).comp hincl
  have h0 : ∀ X, f X ≠ 0 := fun X ↦ sepPoly_paramOfMatrix_ne_zero (Or.inl X.2)
  have ha : 0 < f ⟨matX1, matX1_mem_posRealizationSet⟩ := by
    change 0 < sepPoly (paramOfMatrix matX1)
    rw [paramOfMatrix_matX1, sepPoly_at_X1]; norm_num
  have hb : f ⟨matX2, matX2_mem_posRealizationSet⟩ < 0 := by
    change sepPoly (paramOfMatrix matX2) < 0
    rw [paramOfMatrix_matX2, sepPoly_at_X2]; norm_num
  obtain ⟨hnot_pre_sub, _, hnot_cspace, hcomp_ne, hnot_joined, hempty⟩ :=
    disconnected_of_sep f hf h0 ha hb
  have hnot_pre : ¬ IsPreconnected (PosRealizationSet chi12) := fun h ↦
    hnot_pre_sub (isPreconnected_iff_preconnectedSpace.mp h).isPreconnected_univ
  exact ⟨hnot_pre, fun h ↦ hnot_pre h.2, hnot_cspace, hcomp_ne, hnot_joined, hempty⟩

end TruthMines.DisconnectedRealizationSpace
