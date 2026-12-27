module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.SourceMeasure

/-!
# Local dual tests for individual 4D plaquettes, geometry

Two outgoing links at the lower corner belong together to a unique
plaquette on any torus of minimum side two. The neighborhoods swept
out by their incident faces have uniformly bounded overlap.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonCorner

open WilsonGradient WilsonPolymer

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

def left (p : Plaquette4D L) : Link4D L := (p.1.1,p.1.2.1)
def right (p : Plaquette4D L) : Link4D L := (p.1.1,p.1.2.2)

def tips (p : Plaquette4D L) := ({left p,right p} : Finset (Link4D L))

def starFaces (p : Plaquette4D L) := sourceFaces (tips p)

def neighbors (p : Plaquette4D L) := sourceFaces (occupiedLinks (starFaces p))

omit [∀ i, NeZero (L i)] in
theorem left_mem (p : Plaquette4D L) : left p ∈ tips p := by simp [tips]
omit [∀ i, NeZero (L i)] in
theorem right_mem (p : Plaquette4D L) : right p ∈ tips p := by simp [tips]

theorem self_mem (p : Plaquette4D L) : p ∈ starFaces p :=
  (mem_sourceFaces _ _).mpr ⟨0, left_mem p⟩

theorem starFaces_card (p : Plaquette4D L) : (starFaces p).card ≤ 12 := by
  have hu : (tips p).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  exact (card_sourceFaces_le _).trans (by omega)

theorem neighbors_card (p : Plaquette4D L) : (neighbors p).card ≤ 288 := by
  have hl : (occupiedLinks (starFaces p)).card ≤ 48 := by
    calc
      _ ≤ ∑ q ∈ starFaces p, (Finset.univ.image (plaquetteEdge q)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ starFaces p, 4 := Finset.sum_le_sum fun _q _ =>
        Finset.card_image_le.trans (by simp)
      _ ≤ 48 := by simp; have := starFaces_card p; omega
  exact (card_sourceFaces_le _).trans (by omega)

theorem shift_ne (hL : ∀ i, 2 ≤ L i) (x : Site4D L) (i : Fin 4) :
    shiftSite x i ≠ x := by
  have : NeZero (L i) := inferInstance
  let : Fact (1 < L i) := ⟨hL i⟩
  intro h
  have he := congrFun h i
  simp [shiftSite] at he

theorem shifts_ne (hL : ∀ i, 2 ≤ L i) (x : Site4D L) {i j : Fin 4} (hj : i < j) :
    shiftSite x i ≠ shiftSite x j := by
  intro h
  apply shift_ne hL x i
  funext k
  by_cases hk : k = i
  · subst k
    rw [h]
    simp [shiftSite,Function.update_of_ne hj.ne]
  · simp [shiftSite,Function.update_of_ne hk]

theorem tips_unique (hL : ∀ i, 2 ≤ L i) (p q : Plaquette4D L)
    (hl : ∃ i, plaquetteEdge q i = left p)
    (hr : ∃ i, plaquetteEdge q i = right p) : q = p := by
  obtain ⟨i,hi⟩ := hl
  obtain ⟨j,hj⟩ := hr
  have h := p.2
  have h' := q.2
  have hu := shift_ne hL q.1.1 q.1.2.1
  have hv := shift_ne hL q.1.1 q.1.2.2
  have hw := shifts_ne hL q.1.1 h'
  apply Subtype.ext
  change q.1 = p.1
  rw [Prod.ext_iff,Prod.ext_iff]
  fin_cases i <;> fin_cases j <;>
    simp [left,right,plaquetteEdge] at hi hj <;>
    obtain ⟨h₁,h₂⟩ := hi <;> obtain ⟨h₃,h₄⟩ := hj <;>
    first
    | exact ⟨h₁,h₂,h₄⟩
    | exact (hu (h₁.trans h₃.symm)).elim
    | exact (hv (h₁.trans h₃.symm)).elim
    | exact (hu (h₃.trans h₁.symm)).elim
    | exact (hv (h₃.trans h₁.symm)).elim
    | exact (hw (h₁.trans h₃.symm)).elim
    | exact (hw (h₃.trans h₁.symm)).elim
    | omega

theorem outside_tip (hL : ∀ i, 2 ≤ L i) {p q : Plaquette4D L} (h : q ≠ p) :
    ∃ e ∈ tips p, ∀ i, plaquetteEdge q i ≠ e := by
  by_contra! hx
  exact h (tips_unique hL p q (hx (left p) (left_mem p)) (hx (right p) (right_mem p)))

theorem outside_neighbor {p q : Plaquette4D L} (h : p ∉ neighbors q) :
    left p ∉ occupiedLinks (starFaces q) :=
  fun he => h ((mem_sourceFaces _ _).mpr ⟨0,he⟩)

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonCorner
