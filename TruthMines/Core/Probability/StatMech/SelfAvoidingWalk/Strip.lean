module

public import TruthMines.Core.Probability.StatMech.SelfAvoidingWalk.Observable

/-!
# Walks in strips of the honeycomb lattice

`strip T` is a strip with `T` columns of edges, and `box T L` is a finite trapezoid in it. A walk in
the strip can leave it on the right, after a bridge (`IsBridge`), or on the left, after an arch
(`IsArch`). The winding of a walk that leaves a box is at most `3` in absolute value
(`Leaves.abs_winding_le`), so the real part of its weight is not negative. It is
`x ^ |m|` on the right side and `cos (3 π / 8) x ^ |m|` on the left side.

Reference: H. Duminil-Copin and S. Smirnov, *The connective constant of the honeycomb lattice equals
√(2+√2)*, Ann. of Math. 175 (2012) 1653–1665, Section 3.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Real HoneycombVertex Finset

/-- The strip with the columns `1, …, T`. -/
def strip (T : ℕ) : Set HoneycombVertex := {v | 1 ≤ v.x ∧ v.x ≤ T}

/-- The part of the strip where the other two coordinates are at most `L`. -/
def box (T L : ℕ) : Set HoneycombVertex := {v | 1 ≤ v.x ∧ v.x ≤ T ∧ v.y ≤ L ∧ v.z ≤ L}

theorem isRightDomain_strip (T : ℕ) : IsRightDomain (strip T) := fun _ h ↦ h.1

theorem isRightDomain_box (T L : ℕ) : IsRightDomain (box T L) := fun _ h ↦ h.1

theorem walkOrigin_mem_strip {T : ℕ} (hT : 1 ≤ T) : walkOrigin ∈ strip T :=
  ⟨le_rfl, by simp only [walkOrigin]; omega⟩

theorem walkOrigin_mem_box {T : ℕ} (hT : 1 ≤ T) (L : ℕ) : walkOrigin ∈ box T L := by
  simp only [box, Set.mem_ofPred_eq, walkOrigin]; omega

theorem box_finite (T L : ℕ) : (box T L).Finite := by
  refine Set.Finite.of_finite_image (f := fun v ↦ (v.x, v.y, v.z)) ?_ ?_
  · refine ((Set.finite_Icc (1 : ℤ) T).prod ((Set.finite_Icc (-(T + L) : ℤ) L).prod
      (Set.finite_Icc (-(T + L) : ℤ) L))).subset ?_
    rintro _ ⟨v, hv, rfl⟩
    have := v.sum_eq
    simp only [box, Set.mem_ofPred_eq] at hv
    simp only [Set.mem_prod, Set.mem_Icc]
    omega
  · intro v _ w _ h
    simp only [Prod.mk.injEq] at h
    exact HoneycombVertex.ext h.1 h.2.1 h.2.2

/-- One step changes each coordinate by at most `1`. -/
theorem abs_walkEnd_sub_le (v : HoneycombVertex) (l : List (Fin 3)) :
    |(walkEnd v l).x - v.x| ≤ l.length ∧ |(walkEnd v l).y - v.y| ≤ l.length ∧
      |(walkEnd v l).z - v.z| ≤ l.length := by
  induction l with
  | nil => simp [walkEnd]
  | cons i l ih =>
    have := (walkEnd v l).sum_eq
    simp only [abs_le, List.length_cons, walkEnd] at ih ⊢
    push_cast
    fin_cases i <;> simp only [step] <;> omega

theorem StaysIn.box_of_strip {T L : ℕ} {l : List (Fin 3)} (h : StaysIn (strip T) l)
    (hl : l.length ≤ L) : StaysIn (box T L) l := by
  refine ⟨h.1, fun v hv ↦ ?_⟩
  have h₁ := h.2 v hv
  obtain ⟨l₁, l₂, rfl, rfl⟩ := mem_trail_iff.1 hv
  have h₂ := abs_walkEnd_sub_le walkOrigin l₂
  rw [List.length_append] at hl
  simp only [strip, box, Set.mem_ofPred_eq, walkOrigin, abs_le] at h₁ h₂ ⊢
  omega

theorem StaysIn.mono {D E : Set HoneycombVertex} (hDE : D ⊆ E) {l : List (Fin 3)}
    (h : StaysIn D l) : StaysIn E l := ⟨h.1, fun v hv ↦ hDE (h.2 v hv)⟩

theorem box_subset_strip (T L : ℕ) : box T L ⊆ strip T := fun _ h ↦ ⟨h.1, h.2.1⟩

/-- The winding of a walk that leaves a box is at most half a turn. -/
theorem Leaves.abs_winding_le {T L : ℕ} (hT : 1 ≤ T) {m : List (Fin 3)}
    (h : Leaves (box T L) m) : |winding (m ++ [0])| ≤ 3 := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  cases m with
  | nil => exact absurd (walkOrigin_mem_box hT L) h₃
  | cons i l =>
    obtain ⟨w, hw⟩ : ∃ w, w = walkEnd walkOrigin (i :: l) := ⟨_, rfl⟩
    have hs : step i w = walkEnd walkOrigin l := by rw [hw, walkEnd, step_step]
    have hsD : step i w ∈ box T L := hs ▸ h₁.2 _ (walkEnd_mem_trail _ _)
    rw [← hw] at h₃
    have hwt := w.sum_eq
    -- the edge `i` is orthogonal to the side of the box
    have hside : ∀ v : HoneycombVertex, v ∈ box T L ∨ v = walkSource →
        (0 : ℤ) ≤ (1 - 2 * (w.x + w.y + w.z)) * (3 * coord (v.x - w.x) (v.y - w.y) (v.z - w.z) i -
          (v.x + v.y + v.z - (w.x + w.y + w.z))) ∧ (v ∈ box T L →
        (0 : ℤ) < (1 - 2 * (w.x + w.y + w.z)) * (3 * coord (v.x - w.x) (v.y - w.y) (v.z - w.z) i -
          (v.x + v.y + v.z - (w.x + w.y + w.z)))) := by
      intro v hv
      have hv' : (1 ≤ v.x ∧ v.x ≤ T ∧ v.y ≤ L ∧ v.z ≤ L) ∨ (v.x = 0 ∧ v.y = 0 ∧ v.z = 0) := by
        rcases hv with hv | rfl
        · exact .inl hv
        · exact .inr ⟨rfl, rfl, rfl⟩
      have hvt := v.sum_eq
      simp only [box, Set.mem_ofPred_eq] at h₃ hsD ⊢
      rcases hwt with hwt | hwt <;> rw [hwt] <;> fin_cases i <;>
        simp only [step, hwt, coord] at hsD ⊢ <;> constructor <;> (try intro hv'') <;> omega
    have hpos {v : HoneycombVertex} (hv : v ∈ box T L) :
        0 < planeDot ((step i w).toPlane - w.toPlane) (v.toPlane - w.toPlane) := by
      have h₄ := planeDot_step i w v
      have h₅ : (0 : ℝ) < _ := Int.cast_pos.2 ((hside v (.inl hv)).2 hv)
      rw [← h₄] at h₅
      linarith
    have hnonneg : 0 ≤ planeDot ((step i w).toPlane - w.toPlane)
        (walkSource.toPlane - w.toPlane) := by
      have h₄ := planeDot_step i w walkSource
      have h₅ : (0 : ℝ) ≤ _ := Int.cast_nonneg (hside walkSource (.inr rfl)).1
      rw [← h₄] at h₅
      linarith
    have hnonneg' : 0 ≤ planeDot ((step 0 walkSource).toPlane - walkSource.toPlane)
        (w.toPlane - walkSource.toPlane) := by
      have h₄ := planeDot_step 0 walkSource w
      have h₅ : (0 : ℤ) ≤ (1 - 2 * (walkSource.x + walkSource.y + walkSource.z)) *
          (3 * coord (w.x - walkSource.x) (w.y - walkSource.y) (w.z - walkSource.z) 0 -
            (w.x + w.y + w.z - (walkSource.x + walkSource.y + walkSource.z))) := by
        simp only [box, Set.mem_ofPred_eq] at h₃ hsD
        simp only [walkSource, coord]
        rcases hwt with hwt | hwt <;> fin_cases i <;> simp only [step, hwt] at hsD <;> omega
      have h₆ : (0 : ℝ) ≤ _ := Int.cast_nonneg h₅
      rw [← h₄] at h₆
      linarith
    have hne : w ≠ walkSource := by
      rintro rfl
      have hi : i = 0 := by
        by_contra hi
        have := hsD.1
        fin_cases i <;> simp [step, walkSource] at hi this
      subst hi
      rw [step_walkSource] at hs
      rw [eq_nil_of_walkEnd_eq (q := l) h₁.1 hs.symm] at h₂
      simp at h₂
    have hnodup : (trail walkSource (i :: (l ++ [0]))).Nodup := by
      rw [trail, List.nodup_cons]
      refine ⟨?_, h₁.nodup (isRightDomain_box T L)⟩
      rw [walkEnd_walkSource, trail_walkSource, List.mem_append, not_or, List.mem_singleton]
      exact ⟨fun h ↦ h₃ (hw ▸ h₁.2 _ h), fun h ↦ hne (hw.trans h)⟩
    refine abs_winding_le_three (s := walkSource) (w := w) hnodup ?_
      (fun x hx ↦ (isRightDomain_box T L).planeDot_pos (h₁.2 x hx)) hnonneg'
      (fun x hx ↦ hpos (h₁.2 x hx)) hnonneg
    rw [hw, ← List.cons_append, walkEnd_walkSource]

/-- A bridge of width `T`: a self-avoiding walk in the strip from the left to the right side. -/
def IsBridge (T : ℕ) (l : List (Fin 3)) : Prop :=
  StaysIn (strip T) l ∧ (walkEnd walkOrigin l).x = T ∧
    (walkEnd walkOrigin l).x + (walkEnd walkOrigin l).y + (walkEnd walkOrigin l).z = 0

/-- An arch: a self-avoiding walk in the strip that starts and ends on the left side. -/
def IsArch (T : ℕ) (l : List (Fin 3)) : Prop :=
  StaysIn (strip T) l ∧ l ≠ [] ∧ (walkEnd walkOrigin l).x = 1 ∧
    (walkEnd walkOrigin l).x + (walkEnd walkOrigin l).y + (walkEnd walkOrigin l).z = 1

theorem step_zero_notMem_strip_iff {T : ℕ} {v : HoneycombVertex} (hv : v ∈ strip T) (i : Fin 3) :
    step i v ∉ strip T ↔
      i = 0 ∧ (v.x = T ∧ v.x + v.y + v.z = 0 ∨ v.x = 1 ∧ v.x + v.y + v.z = 1) := by
  have := v.sum_eq
  simp only [strip, Set.mem_ofPred_eq] at hv ⊢
  fin_cases i <;> simp [step] <;> omega

/-- A walk can leave the strip only after a bridge or an arch. -/
theorem leaves_strip_iff {T : ℕ} {i : Fin 3} {l : List (Fin 3)} :
    Leaves (strip T) (i :: l) ↔ i = 0 ∧ (IsBridge T l ∨ IsArch T l) := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    simp only [List.tail_cons] at h₁
    obtain ⟨rfl, h₄⟩ := (step_zero_notMem_strip_iff (h₁.2 _ (walkEnd_mem_trail _ _)) i).1 h₃
    refine ⟨rfl, h₄.imp (fun h ↦ ⟨h₁, h⟩) fun h ↦ ⟨h₁, ?_, h⟩⟩
    rintro rfl
    simp at h₂
  · rintro ⟨rfl, h⟩
    have h₁ : StaysIn (strip T) l := h.elim (·.1) (·.1)
    have h₂ : step 0 (walkEnd walkOrigin l) ∉ strip T :=
      (step_zero_notMem_strip_iff (h₁.2 _ (walkEnd_mem_trail _ _)) 0).2
        ⟨rfl, h.imp (·.2) (·.2.2)⟩
    refine ⟨h₁, ?_, h₂⟩
    have h₃ := h₁.isChain (isRightDomain_strip T)
    cases l with
    | nil =>
      rcases h with h | h
      · exact absurd h.2.2 (by simp [walkEnd, walkOrigin])
      · exact absurd rfl h.2.1
    | cons j l =>
      refine List.isChain_cons_cons.2 ⟨?_, h₃⟩
      rintro rfl
      rw [walkEnd, step_step] at h₂
      exact h₂ (h₁.2 _ (.tail _ (walkEnd_mem_trail _ _)))

theorem Leaves.box_of_strip {T L : ℕ} {m : List (Fin 3)} (h : Leaves (strip T) m)
    (hL : m.length ≤ L) : Leaves (box T L) m :=
  ⟨h.1.box_of_strip (by simp; omega), h.2.1, fun h' ↦ h.2.2 (box_subset_strip T L h')⟩

theorem re_weight (l : List (Fin 3)) : (weight l).re =
    criticalFugacity ^ l.length * Real.cos (winding (l ++ [0]) * (π / 8)) := by
  rw [weight, ← Complex.ofReal_pow, Complex.re_ofReal_mul, re_phase]

theorem Leaves.re_weight_nonneg {T L : ℕ} (hT : 1 ≤ T) {m : List (Fin 3)}
    (h : Leaves (box T L) m) : 0 ≤ (weight m).re := by
  have h₁ := abs_le.1 (h.abs_winding_le hT)
  have h₂ : (-3 : ℝ) ≤ winding (m ++ [0]) := by exact_mod_cast h₁.1
  have h₃ : (winding (m ++ [0]) : ℝ) ≤ 3 := by exact_mod_cast h₁.2
  have hπ := Real.pi_pos
  rw [re_weight]
  exact mul_nonneg (pow_nonneg criticalFugacity_pos.le _)
    (Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩)

/-- The winding of a walk that leaves the strip: `0` on the right side and `±3` on the left. -/
theorem winding_of_leaves_strip {T : ℕ} (hT : 1 ≤ T) {l : List (Fin 3)}
    (h : Leaves (strip T) (0 :: l)) : ∃ k : ℤ,
      winding (0 :: l ++ [0]) = 3 * ((walkEnd walkOrigin l).x + (walkEnd walkOrigin l).y +
        (walkEnd walkOrigin l).z) + 6 * k ∧
      |winding (0 :: l ++ [0])| ≤ 3 := by
  obtain ⟨i, l', k, h₁, h₂⟩ := exists_winding_eq walkSource rfl (0 :: l) h.2.1
  obtain rfl : 0 = i := (List.cons.inj h₁).1
  rw [walkEnd_walkSource, walkEnd, sum_step] at h₂
  refine ⟨k, ?_, (h.box_of_strip le_rfl).abs_winding_le hT⟩
  rw [h₂, Fin.val_zero]
  push_cast
  ring

theorem IsBridge.re_weight {T : ℕ} (hT : 1 ≤ T) {l : List (Fin 3)} (h : IsBridge T l) :
    (weight (0 :: l)).re = criticalFugacity ^ (l.length + 1) := by
  obtain ⟨k, h₁, h₂⟩ := winding_of_leaves_strip hT (leaves_strip_iff.2 ⟨rfl, .inl h⟩)
  rw [h.2.2] at h₁
  rw [abs_le] at h₂
  have h₃ : winding (0 :: l ++ [0]) = 0 := by omega
  rw [StatMech.re_weight, h₃]
  simp

theorem IsArch.re_weight {T : ℕ} (hT : 1 ≤ T) {l : List (Fin 3)} (h : IsArch T l) :
    (weight (0 :: l)).re = Real.cos (3 * (π / 8)) * criticalFugacity ^ (l.length + 1) := by
  obtain ⟨k, h₁, h₂⟩ := winding_of_leaves_strip hT (leaves_strip_iff.2 ⟨rfl, .inr h⟩)
  rw [h.2.2.2] at h₁
  rw [abs_le] at h₂
  have h₃ : winding (0 :: l ++ [0]) = 3 ∨ winding (0 :: l ++ [0]) = -3 := by omega
  rw [StatMech.re_weight, mul_comm]
  rcases h₃ with h₃ | h₃ <;> rw [h₃]
  · norm_num
  · rw [← Real.cos_neg (3 * (π / 8))]
    norm_num

theorem IsBridge.not_isArch {T : ℕ} {l : List (Fin 3)} (h : IsBridge T l) : ¬ IsArch T l :=
  fun h' ↦ by have := h.2.2.symm.trans h'.2.2.2; omega

end TruthMines.Core.Probability.StatMech
