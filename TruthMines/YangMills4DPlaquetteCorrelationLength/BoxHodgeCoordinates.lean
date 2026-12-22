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

/-- In orientation `a`, the open edge coordinates omit the last point of
the interval in that orientation alone. -/
def boxLinkFiberSide (m : Fin 4 → ℕ) (a i : Fin 4) : ℕ :=
  if i = a then m i - 1 else m i

/-- Separate the direction and the rectangular coordinates of a native box link. -/
def boxLinkCoordinates (m : Fin 4 → ℕ) :
    BoxLink m ≃ (Σ a : Fin 4, BoxSite (boxLinkFiberSide m a)) where
  toFun e := ⟨e.1.2, fun i => ⟨(e.1.1 i).1, by
    have he := e.2
    unfold boxLinkFiberSide
    split
    · rename_i h
      subst i
      exact Nat.lt_sub_of_add_lt he
    · exact (e.1.1 i).isLt⟩⟩
  invFun z :=
    let y : BoxSite m := fun i => ⟨(z.2 i).1, by
      have hi := (z.2 i).isLt
      unfold boxLinkFiberSide at hi
      split at hi <;> omega⟩
    ⟨(y, z.1), by
      have hi := (z.2 z.1).isLt
      simp [boxLinkFiberSide] at hi
      change (z.2 z.1).1 + 1 < m z.1
      omega⟩
  left_inv e := Subtype.ext (Prod.ext (funext fun i => Fin.ext rfl) rfl)
  right_inv z := Sigma.ext rfl (heq_of_eq (funext fun i => Fin.ext rfl))

end TruthMines.YangMills4DPlaquetteCorrelationLength
