/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.BlockCoordinates
import TruthMines.Results.TripleProductFiberObstruction.EulerTransport

/-!
# Signed permutations of the two-by-two blocks

The quadratic unramified character is a self-twist of the inducing
plane. Intertwine an arbitrary signed permutation, not just the Weyl
group of either rank-four input separately.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

private def flip (b : Bool) : Plane ≃ₗ[ℂ] Plane :=
  (LinearEquiv.refl ℂ ℂ).prodCongr (if b then LinearEquiv.neg ℂ else LinearEquiv.refl ℂ ℂ)

private lemma flip_inertia (ζ : Fifth) (b : Bool) (v : Plane) :
    flip b (dihedral ζ tau.val.1 v) = dihedral ζ tau.val.1 (flip b v) := by
  cases b
  · rfl
  · change (_, -(phase ζ (-(1 : ZMod 5)) * v.2)) = (_, phase ζ (-(1 : ZMod 5)) * (-v.2))
    rw [mul_neg]
    rfl

private lemma flip_frob (ζ : Fifth) (b : Bool) (v : Plane) (c : ℂ) :
    flip b (c • dihedral ζ frob.val.1 v) =
      (if b then -c else c) • dihedral ζ frob.val.1 (flip b v) := by
  cases b
  · rfl
  · apply Prod.ext
    · change c * (phase ζ (-(0 : ZMod 5)) * v.2) = -c * (phase ζ (-(0 : ZMod 5)) * (-v.2))
      ring
    · change -(c * (phase ζ 0 * v.1)) = -c * (phase ζ 0 * v.1)
      ring

variable {k : ℕ}

private def permute (e : Equiv.Perm (Block k)) (b : Block k → Bool) :
    (Fin k → PairSpace) ≃ₗ[ℂ] (Fin k → PairSpace) :=
  let p : (Block k → Entry) ≃ₗ[ℂ] (Block k → Entry) :=
    LinearEquiv.piCongrLeft' ℂ (fun _ => Entry) e.symm
  let d : (Block k → Entry) ≃ₗ[ℂ] (Block k → Entry) :=
    LinearEquiv.piCongrRight fun t => (LinearEquiv.refl ℂ Plane).arrowCongr (flip (b t))
  entries.trans ((p.trans d).trans entries.symm)

private lemma permute_entry (e : Equiv.Perm (Block k)) (b : Block k → Bool)
    (v : Fin k → PairSpace) (t : Block k) (u : Plane) :
    entries (permute e b v) t u = flip (b t) (entries v (e t) u) := by
  unfold permute
  dsimp only [LinearEquiv.trans_apply]
  rw [LinearEquiv.apply_symm_apply]
  rfl

public theorem same_eulers (ζ : Fifth) (z z' w : Twists) (β : Fin k → Circle)
    (e : Equiv.Perm (Block k))
    (he : ∀ t, (weight z' w β t : ℂ)^2 = (weight z w β (e t) : ℂ)^2) :
    euler (triple ζ z w β) = euler (triple ζ z' w β) ∧
    euler (triple ζ z w β).dual = euler (triple ζ z' w β).dual := by
  have hs (t : Block k) : ∃ b : Bool, (weight z' w β t : ℂ) =
      if b then -(weight z w β (e t) : ℂ) else (weight z w β (e t) : ℂ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he t) with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  choose b hb using hs
  apply transport_both (permute e b)
  · intro v
    apply entries.injective
    funext t
    apply LinearMap.ext
    intro u
    erw [permute_entry,action_entry,action_entry,permute_entry, show degree tau = 0 from rfl,
      zpow_zero,one_smul,one_smul,flip_inertia]
  · intro v
    apply entries.injective
    funext t
    apply LinearMap.ext
    intro u
    erw [permute_entry,action_entry,action_entry,permute_entry,degree_frob,
      zpow_one,zpow_one,hb,flip_frob]

end TruthMines.Results.TripleProductFiberObstruction
