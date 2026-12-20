module

public import Mathlib.Algebra.Group.Commute.Units
public import Mathlib.Tactic.Group

/-!
# Translation algebra for the hexagonal dart action

The argument uses only the relations of a cubic six-face oriented map. It
provides commuting translations without constructing a metric surface.
-/

@[expose] public section

namespace TruthMines.ErdosGyarfasPowerTwoCycles.TriangleFreeSurface

variable {Γ : Type*} [Group Γ]

/-- A half-turn at an edge composed with the opposite-face half-turn. -/
def hexVertical (r s : Γ) : Γ := s * r ^ (3 : ℕ)

/-- The first conjugate of the vertical translation about the face. -/
def hexHorizontal (r s : Γ) : Γ := r * hexVertical r s * r⁻¹

/-- The second conjugate of the vertical translation about the face. -/
def hexDiagonal (r s : Γ) : Γ := r * hexHorizontal r s * r⁻¹

private theorem hex_half_inv (r : Γ) (hr : r ^ (6 : ℕ) = 1) :
    (r ^ (3 : ℕ))⁻¹ = r ^ (3 : ℕ) := by
  calc
    (r ^ (3 : ℕ))⁻¹ = (r ^ (3 : ℕ))⁻¹ * r ^ (6 : ℕ) := by rw [hr, mul_one]
    _ = r ^ (3 : ℕ) := by group

private theorem hex_reverse_inv (s : Γ) (hs : s ^ (2 : ℕ) = 1) : s⁻¹ = s := by
  calc
    s⁻¹ = s⁻¹ * s ^ (2 : ℕ) := by rw [hs, mul_one]
    _ = s := by group

theorem hex_diagonal_conjugate (r s : Γ) (hr : r ^ (6 : ℕ) = 1) (hs : s ^ (2 : ℕ) = 1) :
    r * hexDiagonal r s * r⁻¹ = (hexVertical r s)⁻¹ := by
  calc
    r * hexDiagonal r s * r⁻¹ = r ^ (3 : ℕ) * s := by
      dsimp [hexDiagonal, hexHorizontal, hexVertical]
      simp only [pow_succ, pow_zero, one_mul]
      group
    _ = (r ^ (3 : ℕ))⁻¹ * s⁻¹ := by rw [hex_half_inv r hr, hex_reverse_inv s hs]
    _ = (hexVertical r s)⁻¹ := by dsimp [hexVertical]; group

private theorem hex_axis_relation (r s : Γ) (hr : r ^ (6 : ℕ) = 1) (hs : s ^ (2 : ℕ) = 1)
    (hn : (s * r) ^ (3 : ℕ) = 1) :
    hexVertical r s * (hexHorizontal r s)⁻¹ * hexDiagonal r s = 1 := by
  have hinv : (hexVertical r s)⁻¹ = r ^ (3 : ℕ) * s := by
    rw [hexVertical, mul_inv_rev, hex_half_inv r hr, hex_reverse_inv s hs]
  have hui : (hexHorizontal r s)⁻¹ = r * (r ^ (3 : ℕ) * s) * r⁻¹ := by
    rw [hexHorizontal, mul_inv_rev, mul_inv_rev, inv_inv, hinv]
    group
  calc
    hexVertical r s * (hexHorizontal r s)⁻¹ * hexDiagonal r s =
        s * (r ^ (6 : ℕ) * r) * s * r * s * r := by
      rw [hui]
      dsimp [hexDiagonal, hexHorizontal, hexVertical]
      group
    _ = (s * r) ^ (3 : ℕ) := by
      rw [hr, one_mul]
      simp only [pow_succ, pow_zero, one_mul]
      group
    _ = 1 := hn

theorem hex_axes_relation (r s : Γ) (hr : r ^ (6 : ℕ) = 1) (hs : s ^ (2 : ℕ) = 1)
    (hn : (s * r) ^ (3 : ℕ) = 1) :
    hexDiagonal r s * hexVertical r s = hexHorizontal r s ∧
    hexVertical r s * hexDiagonal r s = hexHorizontal r s := by
  let t := hexVertical r s
  let u := hexHorizontal r s
  let w := hexDiagonal r s
  have htu : r * t * r⁻¹ = u := rfl
  have huw : r * u * r⁻¹ = w := rfl
  have hwt : r * w * r⁻¹ = t⁻¹ := hex_diagonal_conjugate r s hr hs
  have hrel : t * u⁻¹ * w = 1 := hex_axis_relation r s hr hs hn
  have hrel' : u * w⁻¹ * t⁻¹ = 1 := by
    calc
      u * w⁻¹ * t⁻¹ = (r * t * r⁻¹) * (r * u * r⁻¹)⁻¹ * (r * w * r⁻¹) := by
        rw [htu, huw, hwt]
      _ = r * (t * u⁻¹ * w) * r⁻¹ := by group
      _ = 1 := by rw [hrel]; group
  constructor
  · calc
      w * t = u * t⁻¹ * (t * u⁻¹ * w) * t := by group
      _ = u := by rw [hrel]; group
  · calc
      t * w = (u * w⁻¹ * t⁻¹)⁻¹ * u := by group
      _ = u := by rw [hrel']; group

theorem hex_axes_commute (r s : Γ) (hr : r ^ (6 : ℕ) = 1) (hs : s ^ (2 : ℕ) = 1)
    (hn : (s * r) ^ (3 : ℕ) = 1) :
    Commute (hexVertical r s) (hexHorizontal r s) := by
  obtain ⟨hle, hre⟩ := hex_axes_relation r s hr hs hn
  change hexVertical r s * hexHorizontal r s = hexHorizontal r s * hexVertical r s
  calc
    hexVertical r s * hexHorizontal r s =
        hexVertical r s * (hexDiagonal r s * hexVertical r s) := congrArg _ hle.symm
    _ = (hexVertical r s * hexDiagonal r s) * hexVertical r s := (mul_assoc _ _ _).symm
    _ = hexHorizontal r s * hexVertical r s := congrArg (fun z => z * _) hre

end TruthMines.ErdosGyarfasPowerTwoCycles.TriangleFreeSurface
