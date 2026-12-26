/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Invariants

/-!
# The moving divisor of the triple tensor

The identity between any two copies of the induced plane is fixed by inertia.
The full action of Frobenius squared is diagonal in the two block indices and
the third eigenvalue index, which also controls the reflected Euler roots.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Core.NumberTheory Module

variable {k : ℕ} {ζ : Fifth} {z w : Twists} {β : Fin k → Circle}

/-- Scalar in the action on one identity block. -/
@[expose] public def ratio (z w : Twists) (β : Fin k → Circle)
    (i j : Fin 2) (l : Fin k) : Circle := z i * β l / w j

private def unitBlock (i j : Fin 2) (l : Fin k) : Fin k → PairSpace :=
  Pi.single l ((LinearMap.single ℂ (fun _ : Fin 2 => Plane) i).comp (LinearMap.proj j))

private lemma unitBlock_apply (i j : Fin 2) (l : Fin k) (u : Four) :
    unitBlock i j l l u i = u j := by
  simp [unitBlock]

private lemma unitBlock_ne (i j : Fin 2) (l : Fin k) : unitBlock i j l ≠ 0 := by
  intro h
  have hv := unitBlock_apply i j l (fun _ => (1,0))
  rw [h] at hv
  exact zero_ne_one (α := ℂ) (congrArg Prod.fst hv)

/-- The action on an identity block is itself an unramified character. -/
private lemma rho_block (ζ : Fifth) (z w : Twists) (β : Fin k → Circle)
    (i j : Fin 2) (l : Fin k) (g : Tame) :
    (triple ζ z w β).ρ g (unitBlock i j l) =
      (ratio z w β i j l : ℂ) ^ degree g • unitBlock i j l := by
  change _ = (_ • unitBlock i j l : Fin k → PairSpace)
  funext l'
  apply LinearMap.ext
  intro u
  funext i'
  rw [block_apply, Pi.smul_apply, LinearMap.smul_apply, Pi.smul_apply]
  generalize hwu : (first ζ w).ρ g⁻¹ u = a
  change Four at a
  by_cases hl : l' = l
  · subst l'
    by_cases hi : i' = i
    · subst i'
      rw [unitBlock_apply, unitBlock_apply, ← hwu, first_apply, plane_apply, plane_apply,
        map_smul, ← End.mul_apply, ← map_mul, show g.val.1 * (g⁻¹).val.1 = 1 from
          mul_inv_cancel _, map_one, End.one_apply, degree_inv]
      simp only [ratio, Circle.coe_inv, Circle.coe_mul, inv_zpow, mul_zpow, zpow_neg,
        smul_smul, div_eq_mul_inv]
      congr 1
      ring
    · simp [unitBlock, Function.comp_apply, Pi.single_eq_of_ne hi]
  · simp [unitBlock, Pi.single_eq_of_ne hl]

public lemma tensor_root (ζ : Fifth) (z w : Twists) (β : Fin k → Circle)
    (i j : Fin 2) (l : Fin k) :
    (euler (triple ζ z w β)).eval (ratio z w β i j l : ℂ)⁻¹ = 0 := by
  apply (euler_root_iff _ (inv_ne_zero (ratio z w β i j l).coe_ne_zero)).mpr
  refine ⟨unitBlock i j l, unitBlock_ne i j l, ?_, ?_⟩
  · apply (Artin.mem_invariants _ _).mpr
    intro g hg
    rw [rho_block, degree_inertia g hg, zpow_zero, one_smul]
  · rw [rho_block, degree_frob, zpow_one, inv_inv]
    rfl

private lemma square_plane (ζ : Fifth) (u : Circle) (v : Plane) :
    plane ζ u (frob ^ 2) v = (u : ℂ) ^ 2 • v := by
  rw [plane_apply, show degree (frob ^ 2) = 2 from rfl,
    show (frob ^ 2).val.1 = 1 from DihedralGroup.sr_mul_self _, map_one, End.one_apply]
  norm_num

private lemma square_inv_plane (ζ : Fifth) (u : Circle) (v : Plane) :
    plane ζ u (frob ^ 2)⁻¹ v = ((u : ℂ) ^ 2)⁻¹ • v := by
  rw [plane_apply, degree_inv, show degree (frob ^ 2) = 2 from rfl,
    show ((frob ^ 2)⁻¹).val.1 = 1 from
      (congrArg Inv.inv (DihedralGroup.sr_mul_self _)).trans inv_one, map_one, End.one_apply]
  norm_num

private lemma square_inv_single (ζ : Fifth) (w : Twists) (j : Fin 2) (u : Plane) :
    (first ζ w).ρ (frob ^ 2)⁻¹ (Pi.single j u) =
      ((w j : ℂ) ^ 2)⁻¹ • (Pi.single j u : Four) := by
  funext i
  rw [first_apply, square_inv_plane, Pi.smul_apply]
  by_cases h : i = j
  · subst i
    rfl
  · simp [Pi.single_eq_of_ne h]

private lemma rho_square (ζ : Fifth) (z w : Twists) (β : Fin k → Circle)
    (v : Fin k → PairSpace) (i j : Fin 2) (l : Fin k) (u : Plane) :
    (triple ζ z w β).ρ (frob ^ 2) v l (Pi.single j u) i =
      (ratio z w β i j l : ℂ)^2 • v l (Pi.single j u) i := by
  rw [block_apply, square_inv_single, map_smul, square_plane, Pi.smul_apply,
    show degree (frob ^ 2) = 2 from rfl]
  rw [show ((β l : ℂ) ^ (2 : ℤ)) = (β l : ℂ)^2 by norm_num]
  simp only [ratio, Circle.coe_inv, Circle.coe_mul, mul_pow,
    smul_smul, div_eq_mul_inv, inv_pow]
  congr 1
  ring

private lemma component_ne {v : Fin k → PairSpace} (hv : v ≠ 0) :
    ∃ (l : Fin k) (i j : Fin 2) (u : Plane), v l (Pi.single j u) i ≠ 0 := by
  by_contra! h
  apply hv
  funext l
  apply LinearMap.pi_ext
  intro j u
  funext i
  exact h l i j u

public lemma eigen_square {t : ℂ} {v : (triple ζ z w β).V}
    (hv : v ≠ 0) (he : (triple ζ z w β).ρ frob v = t • v) :
    ∃ (l : Fin k) (i j : Fin 2), t^2 = (ratio z w β i j l : ℂ)^2 := by
  have hh : (triple ζ z w β).ρ (frob ^ 2) v = (t^2) • v := by
    rw [sq, map_mul, End.mul_apply, he, map_smul, he, smul_smul, sq]
  obtain ⟨l,i,j,u,hu⟩ := component_ne hv
  refine ⟨l,i,j,?_⟩
  have h := rho_square ζ z w β v i j l u
  rw [hh] at h
  exact (smul_left_injective ℂ hu) h

public theorem tensor_reflected_ne (ζ : Fifth) (z w : Twists) (β : Fin k → Circle)
    (c : Circle) : (euler (triple ζ z w β).dual).eval ((c : ℂ) / 19) ≠ 0 := by
  intro h
  obtain ⟨v,hv,he⟩ := dual_root_eigenvalue _ (div_ne_zero c.coe_ne_zero (by norm_num)) h
  obtain ⟨l,i,j,hij⟩ := eigen_square hv he
  have hu := congrArg norm hij
  norm_num [norm_pow, norm_div] at hu

end TruthMines.Results.TripleProductFiberObstruction
