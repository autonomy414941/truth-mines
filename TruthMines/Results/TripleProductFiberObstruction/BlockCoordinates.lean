/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.TensorSpectrum

/-!
# Full two-by-two Hom coordinates on the triple tensor

Changing a ratio by a sign can be accounted for by changing sign on one
inertial line. We work on the entire Weil representation to retain all
multiplicities, including in the dual polynomial.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open Module

public abbrev Block (k : ℕ) := Fin 2 × Fin 2 × Fin k
public abbrev Entry := Plane →ₗ[ℂ] Plane

variable {k : ℕ}

private def split : (Fin k → PairSpace) →ₗ[ℂ] (Block k → Entry) where
  toFun v t := (LinearMap.proj t.1).comp
    ((v t.2.2).comp (LinearMap.single ℂ (fun _ : Fin 2 => Plane) t.2.1))
  map_add' v w := by
    funext t
    exact LinearMap.ext fun _ => rfl
  map_smul' c v := by
    funext t
    exact LinearMap.ext fun _ => rfl

private lemma split_injective : Function.Injective (split (k := k)) := by
  intro v w h
  funext l
  apply LinearMap.pi_ext
  intro j x
  funext i
  exact LinearMap.congr_fun (congrFun h (i,j,l)) x

public def entries : (Fin k → PairSpace) ≃ₗ[ℂ] (Block k → Entry) := by
  have hd : finrank ℂ (Fin k → PairSpace) = finrank ℂ (Block k → Entry) := by
    simp only [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_prod, smul_eq_mul, PairSpace, Entry, Block, Four, finrank_linearMap]
    ring
  exact LinearEquiv.ofBijective split
    ⟨split_injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
      split_injective⟩

/-- Ratio at one matrix entry. -/
@[expose] public def weight (z w : Twists) (β : Fin k → Circle) (t : Block k) : Circle :=
  ratio z w β t.1 t.2.1 t.2.2

private lemma first_single (ζ : Fifth) (w : Twists) (g : Tame) (j : Fin 2) (u : Plane) :
    (first ζ w).ρ g⁻¹ (Pi.single j u) =
      ((w j : ℂ)^degree g)⁻¹ •
        (Pi.single j (dihedral ζ (g⁻¹).val.1 u) : Four) := by
  funext i
  rw [first_apply, plane_apply, Pi.smul_apply]
  by_cases hi : i = j
  · subst i
    rw [Pi.single_eq_same,Pi.single_eq_same,degree_inv,zpow_neg]
  · simp [Pi.single_eq_of_ne hi]

public lemma action_entry (ζ : Fifth) (z w : Twists) (β : Fin k → Circle)
    (v : Fin k → PairSpace) (t : Block k) (g : Tame) (u : Plane) :
    entries ((triple ζ z w β).ρ g v) t u =
      (weight z w β t : ℂ) ^ degree g • dihedral ζ g.val.1
        (entries v t (dihedral ζ (g⁻¹).val.1 u)) := by
  obtain ⟨i,j,l⟩ := t
  change (triple ζ z w β).ρ g v l (Pi.single j u) i =
    (ratio z w β i j l : ℂ)^degree g • dihedral ζ g.val.1
      (v l (Pi.single j (dihedral ζ (g⁻¹).val.1 u)) i)
  rw [block_apply,first_single,map_smul,Pi.smul_apply,plane_apply,map_smul]
  simp only [ratio, div_eq_mul_inv, Circle.coe_inv, Circle.coe_mul, mul_zpow, inv_zpow,smul_smul]
  congr 1
  ring

end TruthMines.Results.TripleProductFiberObstruction
