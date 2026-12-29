module

public import TruthMines.Results.WilsonSlabOverlap.ChessTail

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open Set

abbrev FaceIndex (N : ℕ) := Fin (6*N+1) × Fin 7

variable {n N : ℕ} {z : Site n} {r : ℝ} {U : Field n}

def cellFaces (o : Plane) (x : Site n) : Fin 7 → Face n :=
  ![face x o.a o.c o.hac, face (shiftSite x 0) o.a o.c o.hac,
    timeFace x o.a o.ha, timeFace (shiftSite x o.a) o.c o.hc,
    timeFace x o.c o.hc, timeFace (shiftSite x o.c) o.a o.ha, timeFace x o.d o.hd]

def testedFace (o : Plane) (z : Site n) (i : FaceIndex N) :=
  cellFaces o (reach z o.d i.1) i.2

def spoiled (o : Plane) (N : ℕ) (r : ℝ) (z : Site n) : Set (Field n) :=
  ⋃ i : FaceIndex N, {U | ¬ clear U (testedFace o z i) r}

variable {o : Plane}

theorem clean_each (h : U ∉ spoiled o N r z) {k : ℕ} (hk : k ≤ 6*N) (i : Fin 7) :
    clear U (cellFaces o (reach z o.d k) i) r :=
  by_contra fun he => h (mem_iUnion.mpr ⟨(⟨k,by omega⟩,i),he⟩)

theorem clean_cell (h : U ∉ spoiled o N r z) {k : ℕ} (hk : k ≤ 6*N) :
    ClearCell U (reach z o.d k) o.a o.c r := by
  constructor
  · rw [square_face _ _ o.hac]
    exact clean_each h hk 0
  · rw [square_face _ _ o.hac]
    exact clean_each h hk 1
  · rw [chord_ribbon _ _ o.ha]
    exact clean_each h hk 2
  · rw [chord_ribbon _ _ o.hc]
    exact clean_each h hk 3
  · rw [chord_ribbon _ _ o.hc]
    exact clean_each h hk 4
  · rw [chord_ribbon _ _ o.ha]
    exact clean_each h hk 5

theorem clean_line (h : U ∉ spoiled o N r z) {k : ℕ} (hk : k ≤ 6*N) :
    chord (line U (shiftSite z 0) o.d k * (timeLink U (reach z o.d k))⁻¹)
      ((timeLink U z)⁻¹ * line U z o.d k) ≤ k * r := by
  refine line_transport U z o.d k fun j hj => ?_
  rw [chord_ribbon _ _ o.hd]
  exact clean_each h (hj.le.trans hk) 6

variable [NeZero n]

theorem tested_width (o : Plane) (z : Site n) (i : FaceIndex N) :
    width o z (testedFace o z i).1.1 ≤ 1 := by
  rcases i with ⟨k,j⟩
  have h (a : Fin 4) : width o z (shiftSite (reach z o.d k) a) ≤ 1 :=
    (width_shift o z _ _).trans (by simp [width_column])
  fin_cases j <;> simp [testedFace,cellFaces,timeFace,face,width_upper,width_column,h]

theorem distinct_tests {s : Finset (Site n)} (hs : (s : Set (Site n)).Pairwise (separate o))
    (f : Site n → FaceIndex N) : InjOn (fun z => testedFace o z (f z)) s := by
  intro x hx y hy hxy
  by_contra h
  have h₁ : 5 ≤ width o x y := hs hx hy h
  have h₂ := width_tri o x (testedFace o x (f x)).1.1 y
  have h₃ := tested_width o x (f x)
  change testedFace o x (f x) = testedFace o y (f y) at hxy
  rw [hxy,width_symm _ (testedFace o y (f y)).1.1 y] at h₂
  rw [hxy] at h₃
  have h₄ := tested_width o y (f y)
  omega

theorem spoiled_joint (o : Plane) (N : ℕ) {t q : ℝ}
    (heven : Even n) (hn : 4 ≤ n) (ht : 2 ≤ t) (hr : 0 ≤ r)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hc : chessCost t r ≤ q^6) :
    Joint (law n (t^2)) (separate o) (spoiled o N r) (Fintype.card (FaceIndex N) * q) := by
  classical
  intro s hs
  refine selection s (fun z (i : FaceIndex N) => {U | ¬clear U (testedFace o z i) r}) fun f => ?_
  have hp := chess_faces heven hn ht hr hq hq' hc (s.image fun z => testedFace o z (f z))
  rw [Finset.card_image_of_injOn (distinct_tests hs f)] at hp
  refine (measureReal_mono ?_).trans hp
  intro W hw p h
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
  exact mem_iInter₂.mp hw z hz

end TruthMines.Results.WilsonSlabOverlap
