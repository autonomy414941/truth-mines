/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Spectrum
import TruthMines.Core.NumberTheory.Arith.Artin.EulerPolynomial

/-!
# Detecting Euler roots by eigenvectors

Use the reverse characteristic polynomial on inertia invariants. On the dual
side a nonzero eigenfunctional at Frobenius implies a reciprocal eigenvalue
on the entire original space. This needs no finite-image hypothesis.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Core.NumberTheory
open Polynomial Module

public theorem euler_root_iff (A : Artin ℂ Tame) {t : ℂ} (ht : t ≠ 0) :
    (euler A).eval t = 0 ↔
      ∃ x : A.V, x ≠ 0 ∧ x ∈ A.invariants inertia ∧ A.ρ frob x = t⁻¹ • x := by
  let f := A.onInvariants inertia frob frob_normalizes
  have hp := f.charpoly_monic.ne_zero
  change f.charpoly.reverse.IsRoot t ↔ _
  rw [← rootMultiplicity_pos (reverse_eq_zero.not.mpr hp),
    Artin.Euler.rootMultiplicity_reverse _ hp _ ht, rootMultiplicity_pos hp,
    ← End.hasEigenvalue_iff_isRoot_charpoly]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    have he := End.mem_eigenspace_iff.mp hv.1
    exact ⟨v.val, fun e => hv.2 (Subtype.ext e), v.property, congrArg Subtype.val he⟩
  · rintro ⟨x, hx, hxI, hxF⟩
    let v : A.invariants inertia := ⟨x, hxI⟩
    refine End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, ?_⟩
    · exact End.mem_eigenspace_iff.mpr (Subtype.ext hxF)
    · exact fun h => hx (congrArg Subtype.val h)

/-- If the inverse transpose has eigenvalue t⁻¹, then F - t acts
nonsurjectively. Hence t is an eigenvalue of F. -/
public theorem dual_root_eigenvalue (A : Artin ℂ Tame) {t : ℂ} (ht : t ≠ 0)
    (h : (euler A.dual).eval t = 0) :
    ∃ v : A.V, v ≠ 0 ∧ A.ρ frob v = t • v := by
  obtain ⟨f,hf,_,he⟩ := (euler_root_iff A.dual ht).mp h
  change Module.Dual ℂ A.V at f
  change A.ρ.dual frob f = t⁻¹ • f at he
  rw [Representation.dual_apply] at he
  have ha (v : A.V) : f (A.ρ frob v) = t * f v := by
    have hfv := LinearMap.congr_fun he (A.ρ frob v)
    change f (A.ρ frob⁻¹ (A.ρ frob v)) = t⁻¹ * f (A.ρ frob v) at hfv
    rw [← End.mul_apply, ← map_mul, inv_mul_cancel, map_one, End.one_apply] at hfv
    rw [hfv, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]
  let T := A.ρ frob - t • (LinearMap.id : Module.End ℂ A.V)
  have hn : ¬Function.Surjective T := by
    intro hs
    apply hf
    apply LinearMap.ext
    intro v
    obtain ⟨u,rfl⟩ := hs v
    change f (A.ρ frob u - t • u) = 0
    rw [map_sub, map_smul, ha, smul_eq_mul, sub_self]
  rw [← LinearMap.injective_iff_surjective] at hn
  obtain ⟨v,w,hvw,hne⟩ := Function.not_injective_iff.mp hn
  refine ⟨v-w, sub_ne_zero.mpr hne, ?_⟩
  have hz : T (v-w) = 0 := by rw [map_sub, hvw, sub_self]
  exact sub_eq_zero.mp hz

/-- A single Frobenius step on each block. -/
public theorem block_apply {k : ℕ} {ζ : Fifth} {z w : Twists} {β : Fin k → Circle}
    (g : Tame) (v : Fin k → PairSpace) (l : Fin k) (x : Four) (i : Fin 2) :
    ((triple ζ z w β).ρ g v l) x i =
      ((β l : ℂ) ^ degree g) • plane ζ (z i) g ((v l) ((first ζ w).ρ g⁻¹ x) i) := by
  rfl

/-- Every unramified twist acts through the indicated scalar and the same
dihedral representation. -/
public lemma plane_apply (ζ : Fifth) (c : Circle) (g : Tame) (v : Plane) :
    plane ζ c g v = (c : ℂ) ^ degree g • (dihedral ζ g.val.1 v) := rfl

public lemma first_apply (ζ : Fifth) (z : Twists) (g : Tame) (v : Four) (i : Fin 2) :
    (first ζ z).ρ g v i = plane ζ (z i) g (v i) := rfl

public lemma degree_frob : degree frob = 1 := rfl

public lemma degree_inv (g : Tame) : degree g⁻¹ = -degree g := rfl

public lemma degree_inertia (g : Tame) (hg : g ∈ inertia) : degree g = 0 := by
  obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  let p : Tame →* Multiplicative ℤ := (MonoidHom.snd _ _).comp tameGroup.subtype
  change (p (tau ^ n)).toAdd = 0
  rw [map_zpow, show p tau = 1 from rfl, one_zpow]
  rfl

end TruthMines.Results.TripleProductFiberObstruction
