module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.PathIncidenceModes
public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.RectangularModeTensor
public import TruthMines.YangMills4DPlaquetteCorrelationLength.BoxHodgeCoordinates

/-!
# Factorized directional derivatives on open Wilson cells
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.MeasureTheory.GaugeTheory
open Matrix
open scoped Matrix BigOperators

/-- The lower point of an extra directional edge of a rectangular cell. -/
def boxCellLower {m : Fin 4 → ℕ} {s : Finset (Fin 4)} {a : Fin 4}
    (x : BoxSite (boxCellSide m (insert a s))) : BoxSite (boxCellSide m s) :=
  fun i => ⟨(x i).1, by
    by_cases hi : i = a
    · subst i
      have hx : (x a).1 < m a - 1 := by simpa [boxCellSide] using (x a).isLt
      by_cases ha : a ∈ s
      · simpa [boxCellSide, ha] using hx
      · simp [boxCellSide, ha]
        omega
    · simpa [boxCellSide, hi] using (x i).isLt⟩

/-- The upper point of an extra directional edge: the established box shift
in the rectangle of the lower point. -/
def boxCellUpper {m : Fin 4 → ℕ} {s : Finset (Fin 4)} {a : Fin 4}
    (ha : a ∉ s) (x : BoxSite (boxCellSide m (insert a s))) : BoxSite (boxCellSide m s) :=
  boxShift (boxCellLower x) a (by
    have hx : (x a).1 < m a - 1 := by simpa [boxCellSide] using (x a).isLt
    change (x a).1 + 1 < boxCellSide m s a
    simp [boxCellSide, ha]
    omega)

theorem boxCellUpper_apply_val {m : Fin 4 → ℕ} {s : Finset (Fin 4)} {a : Fin 4}
    (ha : a ∉ s) (x : BoxSite (boxCellSide m (insert a s))) :
    (boxCellUpper ha x a).1 = (x a).1 + 1 := by
  unfold boxCellUpper
  exact boxShift_apply_eq _ _ _

theorem boxCellUpper_apply_ne_val {m : Fin 4 → ℕ} {s : Finset (Fin 4)} {a i : Fin 4}
    (ha : a ∉ s) (x : BoxSite (boxCellSide m (insert a s))) (hi : i ≠ a) :
    (boxCellUpper ha x i).1 = (x i).1 := by
  unfold boxCellUpper
  rw [boxShift_apply_ne _ _ hi]
  rfl

/-- Along the new direction the factor is forward incidence; every other
coordinate supplies an identity factor. -/
def boxDirectionalFactor (m : Fin 4 → ℕ) (s : Finset (Fin 4)) (a i : Fin 4) :
    Matrix (Fin (boxCellSide m (insert a s) i)) (Fin (boxCellSide m s i)) ℝ :=
  fun x y => if i = a then
    (if y.1 = x.1 + 1 then 1 else 0) - (if y.1 = x.1 then 1 else 0)
  else if y.1 = x.1 then 1 else 0

theorem boxDirectionalTensor_apply {m : Fin 4 → ℕ} {s : Finset (Fin 4)} {a : Fin 4}
    (ha : a ∉ s) (x : BoxSite (boxCellSide m (insert a s))) (y : BoxSite (boxCellSide m s)) :
    rectangleTensor (boxDirectionalFactor m s a) x y =
      (if y = boxCellUpper ha x then 1 else 0) - (if y = boxCellLower x then 1 else 0) := by
  classical
  by_cases h : ∀ i, i ≠ a → (y i).1 = (x i).1
  · have hLower : y = boxCellLower x ↔ (y a).1 = (x a).1 := by
      constructor
      · intro hy
        exact congrArg (fun z : BoxSite (boxCellSide m s) => (z a).1) hy
      · intro hy
        funext i
        apply Fin.ext
        by_cases hi : i = a
        · subst i
          exact hy
        · exact h i hi
    have hUpper : y = boxCellUpper ha x ↔ (y a).1 = (x a).1 + 1 := by
      constructor
      · intro hy
        rw [hy, boxCellUpper_apply_val]
      · intro hy
        funext i
        apply Fin.ext
        by_cases hi : i = a
        · subst i
          rwa [boxCellUpper_apply_val]
        · rw [boxCellUpper_apply_ne_val ha x hi]
          exact h i hi
    have hprod :
        (∏ i ∈ Finset.univ.erase a, boxDirectionalFactor m s a i (x i) (y i)) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hia := (Finset.mem_erase.mp hi).1
      simp [boxDirectionalFactor, hia, h i hia]
    unfold rectangleTensor
    rw [← Finset.mul_prod_erase Finset.univ (fun i => boxDirectionalFactor m s a i (x i) (y i))
      (Finset.mem_univ a), hprod, mul_one]
    simp [boxDirectionalFactor, hLower, hUpper]
  · push Not at h
    obtain ⟨i, hi, hxy⟩ := h
    have hprod : rectangleTensor (boxDirectionalFactor m s a) x y = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [boxDirectionalFactor, hi, hxy])
    have hLower : y ≠ boxCellLower x := by
      intro hy
      apply hxy
      exact congrArg (fun z : BoxSite (boxCellSide m s) => (z i).1) hy
    have hUpper : y ≠ boxCellUpper ha x := by
      intro hy
      apply hxy
      rw [hy, boxCellUpper_apply_ne_val ha x hi]
    simp [hprod, hUpper, hLower]

theorem boxDirectionalTensor_mulVec {m : Fin 4 → ℕ} {s : Finset (Fin 4)} {a : Fin 4}
    (ha : a ∉ s) (f : BoxSite (boxCellSide m s) → ℝ)
    (x : BoxSite (boxCellSide m (insert a s))) :
    (rectangleTensor (boxDirectionalFactor m s a) *ᵥ f) x =
      f (boxCellUpper ha x) - f (boxCellLower x) := by
  classical
  simp only [Matrix.mulVec, dotProduct, boxDirectionalTensor_apply ha, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  simp


theorem boxDirectionalFactor_incidence {m : Fin 4 → ℕ} {s : Finset (Fin 4)} {a : Fin 4}
    (hm : 0 < m a) (ha : a ∉ s) :
    boxDirectionalFactor m s a a =
      Matrix.reindex
        (finCongr (show m a - 1 = boxCellSide m (insert a s) a by simp [boxCellSide]))
        (finCongr (show m a - 1 + 1 = boxCellSide m s a by simp [boxCellSide, ha]; omega))
        (pathIncidence (m a - 1)) := by
  ext x y
  simp [boxDirectionalFactor, Matrix.reindex_apply, pathIncidence, Fin.ext_iff]

theorem boxDirectionalFactor_identity {m : Fin 4 → ℕ} {s : Finset (Fin 4)} {a i : Fin 4}
    (hi : i ≠ a) :
    boxDirectionalFactor m s a i =
      Matrix.reindex (finCongr (show boxCellSide m s i = boxCellSide m (insert a s) i by
          simp [boxCellSide, hi]))
        (Equiv.refl _) (1 : Matrix (Fin (boxCellSide m s i)) (Fin (boxCellSide m s i)) ℝ) := by
  ext x y
  simp [boxDirectionalFactor, Matrix.reindex_apply, Matrix.one_apply, hi, Fin.ext_iff, eq_comm]

/-- Forget the empty cell orientation, leaving precisely the native box vertex. -/
def boxEmptyCellSite {m : Fin 4 → ℕ} (x : BoxSite (boxCellSide m ∅)) : BoxSite m :=
  fun i => ⟨(x i).1, by simpa [boxCellSide] using (x i).isLt⟩

/-- In the native oriented-edge coordinates, the vertex differential is a tensor
of a path incidence in the edge direction with identities on the transverse directions. -/
theorem boxVertexDifferential_eq_tensor {m : Fin 4 → ℕ} (f : BoxSite m → ℝ)
    (e : BoxLink m) :
    boxVertexDifferential m f e =
      (rectangleTensor (boxDirectionalFactor m ∅ e.1.2) *ᵥ (f ∘ boxEmptyCellSite))
        (boxLinkCoordinates m e).2 := by
  let a := e.1.2
  let x : BoxSite (boxCellSide m (insert a ∅)) := (boxLinkCoordinates m e).2
  have hx (i : Fin 4) : (x i).1 = (e.1.1 i).1 := rfl
  have ha : a ∉ (∅ : Finset (Fin 4)) := by simp
  have hl : boxEmptyCellSite (boxCellLower x) = e.1.1 :=
    funext fun i => Fin.ext (hx i)
  have hu : boxEmptyCellSite (boxCellUpper ha x) = boxShift e.1.1 a e.2 := by
    funext i
    apply Fin.ext
    change (boxCellUpper ha x i).1 = (boxShift e.1.1 a e.2 i).1
    by_cases hi : i = a
    · subst i
      rw [boxCellUpper_apply_val, boxShift_apply_eq, hx]
    · rw [boxCellUpper_apply_ne_val ha x hi, boxShift_apply_ne _ _ hi, hx]
  change boxVertexDifferential m f e =
    (rectangleTensor (boxDirectionalFactor m ∅ a) *ᵥ (f ∘ boxEmptyCellSite)) x
  rw [boxDirectionalTensor_mulVec ha]
  change f (boxShift e.1.1 a e.2) - f e.1.1 =
    f (boxEmptyCellSite (boxCellUpper ha x)) - f (boxEmptyCellSite (boxCellLower x))
  rw [hu, hl]


/-- An oriented component of a native box link field. -/
def boxLinkComponent {m : Fin 4 → ℕ} (f : BoxLink m → ℝ) (a : Fin 4)
    (x : BoxSite (boxCellSide m {a})) : ℝ :=
  f ((boxLinkCoordinates m).symm ⟨a, x⟩)

/-- Express the same plaquette coordinates with the two active axes inserted
in the opposite order, for the opposite derivative in its curl. -/
def boxPlaquetteCoordinatesSwap {m : Fin 4 → ℕ} (p : BoxPlaquette m) :
    BoxSite (boxCellSide m {p.1.2.2, p.1.2.1}) :=
  fun i => Fin.cast (by
    have h : ({p.1.2.1, p.1.2.2} : Finset (Fin 4)) = {p.1.2.2, p.1.2.1} := by
      ext j
      simp [or_comm]
    exact congrArg (fun s => boxCellSide m s i) h) ((boxPlaquetteCoordinates m p).2 i)

/-- The actual oriented box plaquette coboundary is the difference of the
two coordinate tensor derivatives, with the original plaquette sign convention. -/
theorem boxPlaquetteDifferential_eq_tensor {m : Fin 4 → ℕ} (f : BoxLink m → ℝ)
    (p : BoxPlaquette m) :
    let a := p.1.2.1
    let b := p.1.2.2
    boxPlaquetteDifferential m f p =
      (rectangleTensor (boxDirectionalFactor m {b} a) *ᵥ boxLinkComponent f b)
          (boxPlaquetteCoordinates m p).2 -
        (rectangleTensor (boxDirectionalFactor m {a} b) *ᵥ boxLinkComponent f a)
          (boxPlaquetteCoordinatesSwap p) := by
  let a := p.1.2.1
  let b := p.1.2.2
  let x : BoxSite (boxCellSide m (insert a {b})) := (boxPlaquetteCoordinates m p).2
  let y : BoxSite (boxCellSide m (insert b {a})) := boxPlaquetteCoordinatesSwap p
  have hab : a ≠ b := ne_of_lt p.2.1
  have ha : a ∉ ({b} : Finset (Fin 4)) := by simpa using hab
  have hb : b ∉ ({a} : Finset (Fin 4)) := by simpa using hab.symm
  have hx (i : Fin 4) : (x i).1 = (p.1.1 i).1 := rfl
  have hy (i : Fin 4) : (y i).1 = (p.1.1 i).1 := hx i
  have h₁ : (boxLinkCoordinates m).symm ⟨a, boxCellLower y⟩ = boxPlaquetteLink1 p :=
    Subtype.ext (Prod.ext (funext fun i => Fin.ext (hy i)) rfl)
  have h₄ : (boxLinkCoordinates m).symm ⟨b, boxCellLower x⟩ = boxPlaquetteLink4 p :=
    Subtype.ext (Prod.ext (funext fun i => Fin.ext (hx i)) rfl)
  have h₂ : (boxLinkCoordinates m).symm ⟨b, boxCellUpper ha x⟩ = boxPlaquetteLink2 p := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      apply Fin.ext
      change (boxCellUpper ha x i).1 = (boxShift p.1.1 a p.2.2.1 i).1
      by_cases hi : i = a
      · subst i
        rw [boxCellUpper_apply_val, boxShift_apply_eq, hx]
      · rw [boxCellUpper_apply_ne_val ha x hi, boxShift_apply_ne _ _ hi, hx]
    · rfl
  have h₃ : (boxLinkCoordinates m).symm ⟨a, boxCellUpper hb y⟩ = boxPlaquetteLink3 p := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      apply Fin.ext
      change (boxCellUpper hb y i).1 = (boxShift p.1.1 b p.2.2.2 i).1
      by_cases hi : i = b
      · subst i
        rw [boxCellUpper_apply_val, boxShift_apply_eq, hy]
      · rw [boxCellUpper_apply_ne_val hb y hi, boxShift_apply_ne _ _ hi, hy]
    · rfl
  change boxCoboundary m f p =
    (rectangleTensor (boxDirectionalFactor m {b} a) *ᵥ boxLinkComponent f b) x -
      (rectangleTensor (boxDirectionalFactor m {a} b) *ᵥ boxLinkComponent f a) y
  rw [boxDirectionalTensor_mulVec ha, boxDirectionalTensor_mulVec hb]
  unfold boxLinkComponent boxCoboundary
  rw [h₂, h₄, h₃, h₁]
  ring

end TruthMines.YangMills4DPlaquetteCorrelationLength
