module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.TileMaxwellComparison

/-!
# Coordinates of the open-box cochain complex

Uses the existing oriented links and plaquettes of the open Wilson tiles.
The vertex differential feeds the existing plaquette coboundary without
any replacement of its link conventions.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

/-- Vertex-to-link differential on the actual oriented open-box edges. -/
def boxVertexDifferential (m : Fin 4 → ℕ) :
    (BoxSite m → ℝ) →ₗ[ℝ] (BoxLink m → ℝ) where
  toFun f e := f (boxShift e.1.1 e.1.2 e.2) - f e.1.1
  map_add' f g := by
    funext e
    simp only [Pi.add_apply]
    ring
  map_smul' r f := by
    funext e
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sub]

/-- Linear map of the existing box plaquette coboundary. -/
def boxPlaquetteDifferential (m : Fin 4 → ℕ) :
    (BoxLink m → ℝ) →ₗ[ℝ] (BoxPlaquette m → ℝ) where
  toFun := boxCoboundary m
  map_add' f g := by
    funext p
    simp only [boxCoboundary, Pi.add_apply]
    ring
  map_smul' r f := by
    funext p
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, boxCoboundary, mul_sub, mul_add]

theorem boxPlaquetteDifferential_comp_vertex (m : Fin 4 → ℕ) :
    (boxPlaquetteDifferential m).comp (boxVertexDifferential m) = 0 := by
  apply LinearMap.ext
  intro f
  funext p
  change boxCoboundary m (boxVertexDifferential m f) p = 0
  dsimp only [boxCoboundary, boxVertexDifferential, LinearMap.coe_mk, AddHom.coe_mk,
    boxPlaquetteLink1, boxPlaquetteLink2, boxPlaquetteLink3, boxPlaquetteLink4]
  rw [boxShift_comm p.1.1 (ne_of_lt p.2.1) p.2.2.1 p.2.2.2]
  ring


/-- The open-cell coordinates omit the last point in each active direction. -/
def boxCellSide (m : Fin 4 → ℕ) (s : Finset (Fin 4)) (i : Fin 4) : ℕ :=
  if i ∈ s then m i - 1 else m i

/-- Reindex a site with room for its active directions into the smaller rectangle. -/
def boxCellCoordinates (m : Fin 4 → ℕ) (s : Finset (Fin 4)) :
    {x : BoxSite m // ∀ i ∈ s, (x i).1 + 1 < m i} ≃ BoxSite (boxCellSide m s) where
  toFun x i := ⟨(x.1 i).1, by
    by_cases hi : i ∈ s
    · have h := x.2 i hi
      simp [boxCellSide, hi]
      omega
    · simp [boxCellSide, hi]⟩
  invFun z :=
    let y : BoxSite m := fun i => ⟨(z i).1, by
      have hi := (z i).isLt
      unfold boxCellSide at hi
      split at hi <;> omega⟩
    ⟨y, by
      intro i hi
      have hj := (z i).isLt
      simp [boxCellSide, hi] at hj
      change (z i).1 + 1 < m i
      omega⟩
  left_inv x := Subtype.ext (funext fun _ => Fin.ext rfl)
  right_inv z := funext fun _ => Fin.ext rfl

/-- Index the native oriented links by direction and starting site. -/
def boxLinkIndexedByDirection (m : Fin 4 → ℕ) :
    BoxLink m ≃ (Σ a : Fin 4, {x : BoxSite m // ∀ i ∈ ({a} : Finset (Fin 4)), (x i).1 + 1 < m i}) where
  toFun e := ⟨e.1.2, ⟨e.1.1, by
    intro i hi
    have h : i = e.1.2 := Finset.mem_singleton.mp hi
    subst i
    exact e.2⟩⟩
  invFun z := ⟨(z.2.1, z.1), z.2.2 z.1 (by simp)⟩
  left_inv _ := Subtype.ext rfl
  right_inv z := Sigma.ext rfl (heq_of_eq (Subtype.ext rfl))

/-- Separate the direction and the rectangular coordinates of a native box link. -/
def boxLinkCoordinates (m : Fin 4 → ℕ) :
    BoxLink m ≃ (Σ a : Fin 4, BoxSite (boxCellSide m {a})) :=
  (boxLinkIndexedByDirection m).trans (Equiv.sigmaCongrRight fun a => boxCellCoordinates m {a})

/-- Index native plaquettes by their ordered coordinate plane and starting site. -/
def boxPlaquetteIndexedByPlane (m : Fin 4 → ℕ) :
    BoxPlaquette m ≃
      (Σ a : {ij : Fin 4 × Fin 4 // ij.1 < ij.2},
        {x : BoxSite m // ∀ i ∈ ({a.1.1, a.1.2} : Finset (Fin 4)), (x i).1 + 1 < m i}) where
  toFun p := ⟨⟨p.1.2, p.2.1⟩, ⟨p.1.1, by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with hi | hi
    · subst i
      exact p.2.2.1
    · subst i
      exact p.2.2.2⟩⟩
  invFun z := ⟨(z.2.1, z.1.1), z.1.2, z.2.2 z.1.1.1 (by simp), z.2.2 z.1.1.2 (by simp)⟩
  left_inv _ := Subtype.ext rfl
  right_inv z := Sigma.ext rfl (heq_of_eq (Subtype.ext rfl))

/-- Separate the coordinate plane and rectangular coordinates of a native box plaquette. -/
def boxPlaquetteCoordinates (m : Fin 4 → ℕ) :
    BoxPlaquette m ≃
      (Σ a : {ij : Fin 4 × Fin 4 // ij.1 < ij.2}, BoxSite (boxCellSide m {a.1.1, a.1.2})) :=
  (boxPlaquetteIndexedByPlane m).trans
    (Equiv.sigmaCongrRight fun a => boxCellCoordinates m {a.1.1, a.1.2})

end TruthMines.YangMills4DPlaquetteCorrelationLength
