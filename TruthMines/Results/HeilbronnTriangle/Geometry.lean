module

public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TruthMines.Results.HeilbronnTriangle.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Minimum triangle area in the closed unit square -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.HeilbronnTriangle

local instance planeRankTwo : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp [Plane]⟩

theorem triangleArea_eq_det (p q r : Plane) :
    triangleArea p q r =
      |(q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1)| / 2 := by
  rw [triangleArea, Orientation.areaForm_to_volumeForm,
    Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 2) ℝ) rfl, Module.Basis.det_apply]
  simp [Matrix.det_fin_two, Module.Basis.toMatrix, mul_comm]

private theorem area_le_one {p q r : Plane} (hp : p ∈ unitSquare)
    (hq : q ∈ unitSquare) (hr : r ∈ unitSquare) : triangleArea p q r ≤ 1 := by
  have coord {u v : Plane} (hu : u ∈ unitSquare) (hv : v ∈ unitSquare) (i : Fin 2) :
      |u i - v i| ≤ 1 := abs_le.mpr ⟨by linarith [(hu i).1, (hv i).2],
        by linarith [(hu i).2, (hv i).1]⟩
  rw [triangleArea_eq_det]
  have h₁ := mul_le_mul (coord hq hp 0) (coord hr hp 1) (abs_nonneg _) zero_le_one
  have h₂ := mul_le_mul (coord hr hp 0) (coord hq hp 1) (abs_nonneg _) zero_le_one
  rw [← abs_mul] at h₁ h₂
  linarith [abs_sub ((q 0 - p 0) * (r 1 - p 1)) ((r 0 - p 0) * (q 1 - p 1))]

theorem minimum_le_heilbronnNumber {S : Finset Plane} {v : ℝ} (hs : ↑S ⊆ unitSquare)
    (hv : IsLeast (triangleAreas S) v) : v ≤ heilbronnNumber S.card := by
  unfold heilbronnNumber
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro t ⟨T, _, hT, hmin⟩
    obtain ⟨p, hp, q, hq, r, hr, _, _, _, rfl⟩ := hmin.1
    exact area_le_one (hT hp) (hT hq) (hT hr)
  · exact ⟨S, rfl, hs, hv⟩

private theorem area_swap (p q r : Plane) : triangleArea p q r = triangleArea q p r := by
  simp only [triangleArea_eq_det]
  congr 1
  rw [abs_eq_abs]
  right
  ring

private theorem area_cycle (p q r : Plane) : triangleArea p q r = triangleArea q r p := by
  simp only [triangleArea_eq_det]
  congr 2
  ring

/-- Turn an ordered index certificate with a positive attained bound into an exact minimum on
a finite set of distinct Euclidean points. Positivity also forces injectivity. -/
theorem realizes_minimum_of_ordered_triples {n : ℕ} (hn : 2 < n) (f : Fin n → Plane)
    (hf : ∀ i, f i ∈ unitSquare) {v : ℝ} (hv : 0 < v)
    (hl : ∀ i j k, i < j → j < k → v ≤ triangleArea (f i) (f j) (f k))
    (he : ∃ i j k, i < j ∧ j < k ∧ triangleArea (f i) (f j) (f k) = v) :
    ∃ S : Finset Plane, S.card = n ∧ ↑S ⊆ unitSquare ∧ IsLeast (triangleAreas S) v := by
  classical
  have lower (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
      v ≤ triangleArea (f i) (f j) (f k) := by
    rcases lt_or_gt_of_ne hij with hij | hji
    · rcases lt_or_gt_of_ne hjk with hjk | hkj
      · exact hl i j k hij hjk
      · rcases lt_or_gt_of_ne hik with hik | hki
        · rw [area_swap, area_cycle]
          exact hl i k j hik hkj
        · rw [← area_cycle]
          exact hl k i j hki hij
    · rcases lt_or_gt_of_ne hik with hik | hki
      · rw [area_swap]
        exact hl j i k hji hik
      · rcases lt_or_gt_of_ne hjk with hjk | hkj
        · rw [area_cycle]
          exact hl j k i hjk hki
        · rw [area_cycle, area_swap]
          exact hl k j i hkj hji
  have inj : Function.Injective f := by
    intro i j h
    by_contra hne
    obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hn
    have harea := lower i j k hne hkj.symm hki.symm
    simp [h, triangleArea_eq_det] at harea
    exact hv.not_ge harea
  let S := Finset.univ.image f
  have mem (i : Fin n) : f i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  refine ⟨S, (Finset.card_image_of_injective _ inj).trans (Finset.card_fin n), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hf i
  · obtain ⟨i, j, k, hij, hjk, heq⟩ := he
    exact ⟨_, mem i, _, mem j, _, mem k, inj.ne hij.ne, inj.ne hjk.ne,
      inj.ne (hij.trans hjk).ne, heq⟩
  · rintro z ⟨p, hp, q, hq, r, hr, hpq, hqr, hpr, rfl⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
    exact lower _ _ _ (fun h => hpq (congrArg f h)) (fun h => hqr (congrArg f h))
      (fun h => hpr (congrArg f h))

end TruthMines.Results.HeilbronnTriangle
