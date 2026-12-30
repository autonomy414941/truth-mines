/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.TransverseSliceFields
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.RealLinkReflectionGeometry
import Mathlib.Tactic.NormNum

/-!
# Actual positive, reflected, and crossing slice labels

For the genuine axial torus of length 2M, site slices have two
reflected halves. Axial-link slices have two strict reflected
halves and two separately indexed crossing slices. The equalities
below include the actual wraparound in ZMod.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open TruthMines.Core.MeasureTheory.GaugeTheory

abbrev PosSliceTime (N M : ℕ) := {t : ZMod N // 1 ≤ t.val ∧ t.val ≤ M}
abbrev PosInternalTime (N M : ℕ) := {t : ZMod N // 1 ≤ t.val ∧ t.val < M}

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

theorem timeReflect_pos_iff (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M)
    (t : ZMod (L α)) :
    (1 ≤ (1-t).val ∧ (1-t).val ≤ M) ↔ ¬(1 ≤ t.val ∧ t.val ≤ M) := by
  let x := (axisSliceEquiv α).symm (t,0)
  have hx : x α = t := axisSliceEquiv_axis α _
  have h := axisReflectSite_pos_iff α M hL hM x
  have hr : axisReflectSite α x α = 1-t := by simp [axisReflectSite,hx]
  simpa only [AxisPosSite,hx,hr] using h

/-- The actual positive site slice labels are equivariant by the
time reflection with the negative site labels. -/
def posSliceTimeNegEquiv (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M) :
    PosSliceTime (L α) M ≃ {t : ZMod (L α) // ¬(1 ≤ t.val ∧ t.val ≤ M)} where
  toFun t := ⟨1-t.val, fun h ↦ (timeReflect_pos_iff α M hL hM t.val).mp h t.property⟩
  invFun t := ⟨1-t.val,(timeReflect_pos_iff α M hL hM t.val).mpr t.property⟩
  left_inv t := by ext; simp
  right_inv t := by ext; simp

/-- Two reflected site halves give exactly all axial site slices. -/
def halfSliceTimeEquiv (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M) :
    PosSliceTime (L α) M ⊕ PosSliceTime (L α) M ≃ ZMod (L α) :=
  (Equiv.sumCongr (Equiv.refl _) (posSliceTimeNegEquiv α M hL hM)).trans
    (Equiv.sumCompl (fun t : ZMod (L α) ↦ 1 ≤ t.val ∧ t.val ≤ M))

theorem halfSliceTimeEquiv_inl (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M)
    (t : PosSliceTime (L α) M) :
    halfSliceTimeEquiv α M hL hM (Sum.inl t) = t.val := rfl

theorem halfSliceTimeEquiv_inr (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M)
    (t : PosSliceTime (L α) M) :
    halfSliceTimeEquiv α M hL hM (Sum.inr t) = 1-t.val := rfl

/-- Two strict axial-link halves and two crossing links at 0 and
M, with the negative half reflected by t ↦ -t. -/
def axialSliceTimeMap (α : Fin 4) (M : ℕ) :
    (PosInternalTime (L α) M ⊕ PosInternalTime (L α) M) ⊕ Bool → ZMod (L α) :=
  Sum.elim (Sum.elim Subtype.val (fun t ↦ -t.val)) (fun b ↦ if b then (M : ZMod (L α)) else 0)

private theorem negTime_val (α : Fin 4) (t : ZMod (L α)) (h : 0 < t.val) :
    (-t).val = L α - t.val := by
  let _ : NeZero t := ⟨fun he ↦ by simp [he] at h⟩
  exact ZMod.val_neg_of_ne_zero t

theorem axialSliceTimeMap_bijective (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M) :
    Function.Bijective (axialSliceTimeMap (L := L) α M) := by
  have hvalM : (M : ZMod (L α)).val = M := ZMod.val_natCast_of_lt (by omega)
  have hneg (t : PosInternalTime (L α) M) : (-t.val).val = L α-t.val.val :=
    negTime_val α t.val (by have := t.property; omega)
  constructor
  · intro x y he
    rcases x with (x|x) | x <;> rcases y with (y|y) | y
    · have hxy : x.val = y.val := he
      exact congrArg Sum.inl (congrArg Sum.inl (Subtype.ext hxy))
    · have he' := congrArg ZMod.val he
      change x.val.val = (-y.val).val at he'
      rw [hneg] at he'
      have := x.property
      have := y.property
      omega
    · cases y
      · have he' := congrArg ZMod.val he
        change x.val.val=(0 : ZMod (L α)).val at he'
        rw [ZMod.val_zero] at he'
        have hx := x.property
        omega
      · have he' := congrArg ZMod.val he
        change x.val.val=(M : ZMod (L α)).val at he'
        rw [hvalM] at he'
        have hx := x.property
        omega
    · have he' := congrArg ZMod.val he
      change (-x.val).val = y.val.val at he'
      rw [hneg] at he'
      have := x.property
      have := y.property
      omega
    · have hxy : -x.val = -y.val := he
      exact congrArg Sum.inl (congrArg Sum.inr (Subtype.ext (neg_injective hxy)))
    · cases y
      · have he' := congrArg ZMod.val he
        change (-x.val).val=(0 : ZMod (L α)).val at he'
        rw [hneg,ZMod.val_zero] at he'
        have hx := x.property
        omega
      · have he' := congrArg ZMod.val he
        change (-x.val).val=(M : ZMod (L α)).val at he'
        rw [hneg,hvalM] at he'
        have hx := x.property
        omega
    · cases x
      · have he' := congrArg ZMod.val he
        change (0 : ZMod (L α)).val=y.val.val at he'
        rw [ZMod.val_zero] at he'
        have hy := y.property
        omega
      · have he' := congrArg ZMod.val he
        change (M : ZMod (L α)).val=y.val.val at he'
        rw [hvalM] at he'
        have hy := y.property
        omega
    · cases x
      · have he' := congrArg ZMod.val he
        change (0 : ZMod (L α)).val=(-y.val).val at he'
        rw [ZMod.val_zero,hneg] at he'
        have hy := y.property
        omega
      · have he' := congrArg ZMod.val he
        change (M : ZMod (L α)).val=(-y.val).val at he'
        rw [hvalM,hneg] at he'
        have hy := y.property
        omega
    · cases x <;> cases y
      · rfl
      · have he' := congrArg ZMod.val he
        simp [axialSliceTimeMap,hvalM] at he'
        omega
      · have he' := congrArg ZMod.val he
        simp [axialSliceTimeMap,hvalM] at he'
        omega
      · rfl
  · intro t
    by_cases h0 : t.val = 0
    · refine ⟨Sum.inr false,?_⟩
      exact ((ZMod.val_eq_zero _).mp h0).symm
    · by_cases hMt : t.val = M
      · refine ⟨Sum.inr true,?_⟩
        change (M : ZMod (L α)) = t
        rw [← hMt,ZMod.natCast_zmod_val]
      · by_cases hp : t.val < M
        · exact ⟨Sum.inl (Sum.inl ⟨t,by omega⟩),rfl⟩
        · have ht := ZMod.val_lt t
          have hn := negTime_val α t (by omega)
          have hpn : 1 ≤ (-t).val ∧ (-t).val < M := by rw [hn]; omega
          exact ⟨Sum.inl (Sum.inr ⟨-t,hpn⟩),by change -(-t) = t; simp⟩

/-- Exact full axial-link slice enumeration. -/
def axialSliceTimeEquiv (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M) :
    (PosInternalTime (L α) M ⊕ PosInternalTime (L α) M) ⊕ Bool ≃ ZMod (L α) :=
  Equiv.ofBijective (axialSliceTimeMap α M) (axialSliceTimeMap_bijective α M hL hM)

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
