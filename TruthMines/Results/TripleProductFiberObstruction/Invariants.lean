/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Characters
import TruthMines.Core.NumberTheory.Arith.Artin.EulerPolynomial

/-! # The opposite behavior of the intrinsic tensor factors at one -/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Core.NumberTheory
open Polynomial Module

private abbrev action (A : Artin ℂ Tame) :=
  A.onInvariants inertia frob frob_normalizes

private theorem action_order (A : Artin ℂ Tame) : IsOfFinOrder (action A) := by
  have h (n : ℕ) (v : A.invariants inertia) :
      (((action A ^ n) v : A.invariants inertia) : A.V) = A.ρ (frob ^ n) v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', map_mul, Module.End.mul_apply, Module.End.mul_apply]
      exact congrArg (A.ρ frob) ih
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨4, by decide, LinearMap.ext fun v => Subtype.ext ?_⟩
  simpa only [show frob ^ 4 = 1 from QuaternionGroup.xa_pow_four _, map_one, End.one_apply] using h 4 v

private theorem euler_root_iff (A : Artin ℂ Tame) :
    (euler A).eval 1 = 0 ↔
      ∃ x : A.V, x ≠ 0 ∧ x ∈ A.invariants inertia ∧ A.ρ frob x = x := by
  have h := action_order A
  change ((action A).charpoly.reverse).IsRoot 1 ↔ _
  rw [← rootMultiplicity_pos (Artin.Euler.good_reverse_charpoly _ h).ne,
    Artin.Euler.mult_reverse_charpoly _ h _ one_ne_zero, inv_one, finrank_pos_iff]
  constructor
  · intro hV
    obtain ⟨v,hv⟩ := exists_ne (0 : (action A).eigenspace 1)
    have he := End.mem_eigenspace_iff.mp v.property
    rw [one_smul] at he
    exact ⟨v.val.val, fun e => hv (Subtype.ext (Subtype.ext e)), v.val.property,
      congrArg Subtype.val he⟩
  · rintro ⟨x, hx, hxI, hxF⟩
    let v : A.invariants inertia := ⟨x, hxI⟩
    have hv : v ∈ (action A).eigenspace 1 := by
      rw [End.mem_eigenspace_iff, one_smul]
      exact Subtype.ext hxF
    exact ⟨⟨v,hv⟩, 0, fun e => hx (congrArg (fun a => a.val.val) e)⟩

public theorem reflected_ne (A : Artin ℂ Tame) :
    (euler A.dual).eval ((1 : ℂ) / 19) ≠ 0 := by
  intro h
  have hu := ((Artin.Euler.good_reverse_charpoly _ (action_order A.dual)).finite _ h).norm_eq_one
  norm_num [norm_div] at hu

private def ident : (pair untwisted).V := LinearMap.id

private lemma fix_ident (g : Tame) : (pair untwisted).ρ g ident = ident := by
  change (((first untwisted).ρ.linHom (first untwisted).ρ) g)
    (LinearMap.id : Module.End ℂ (first untwisted).V) = LinearMap.id
  rw [Representation.linHom_apply, LinearMap.id_comp]
  change (first untwisted).ρ g * (first untwisted).ρ g⁻¹ = 1
  rw [← map_mul, mul_inv_cancel, map_one]

public theorem root_untwisted : (euler (triple untwisted)).eval 1 = 0 := by
  rw [euler_root_iff]
  let v : (triple untwisted).V := (ident, 0, 0)
  have h (g : Tame) : (triple untwisted).ρ g v = v := by
    change ((pair untwisted).ρ g ident, (pair untwisted).ρ g 0,
      (pair untwisted).ρ g 0) = (ident, 0, 0)
    rw [fix_ident, map_zero]
  refine ⟨v, ?_, (Artin.mem_invariants _ _).mpr (fun g _ => h g), h frob⟩
  intro hv
  have hi : (LinearMap.id : Module.End ℂ (Plane × Plane)) = 0 :=
    congrArg Prod.fst hv
  have he := LinearMap.congr_fun hi ((1, 0), (0, 0))
  simp at he

private lemma central_square (z : Quartic) (v : (first z).V) :
    (first z).ρ (frob ^ 2) v = z.val ^ 2 • v := by
  change LinearMap.prodMap (planeAction z (frob ^ 2)) (planeAction z (frob ^ 2)) v = _
  rw [show frob ^ 2 = QuaternionGroup.a 5 by decide]
  have hn : -(5 : ZMod (2 * 5)) = 5 := by decide
  simp only [planeAction, hn, radial_five]
  rfl

private lemma pair_square (v : (pair quarticTwist).V) :
    (pair quarticTwist).ρ (frob ^ 2) v = -v := by
  change (first untwisted).V →ₗ[ℂ] (first quarticTwist).V at v
  change ((first untwisted).ρ.linHom (first quarticTwist).ρ) (frob ^ 2) v = -v
  rw [Representation.linHom_apply, show (frob ^ 2)⁻¹ = frob ^ 2 by decide]
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, central_square,
    central_square, LinearMap.neg_apply]
  rw [show quarticTwist.val = Complex.I from rfl, show untwisted.val = 1 from rfl,
    Complex.I_sq, one_pow, one_smul, neg_one_smul]

public theorem nonroot_twisted : (euler (triple quarticTwist)).eval 1 ≠ 0 := by
  intro he
  obtain ⟨x,hx,_,hf⟩ := (euler_root_iff _).mp he
  have hn : (triple quarticTwist).ρ (frob ^ 2) x = -x := by
    change ((pair quarticTwist).ρ (frob ^ 2) x.1, (pair quarticTwist).ρ (frob ^ 2) x.2.1,
      (pair quarticTwist).ρ (frob ^ 2) x.2.2) = _
    rw [pair_square, pair_square, pair_square]
    rfl
  rw [sq, map_mul, Module.End.mul_apply, hf, hf] at hn
  have hzero : (2 : ℂ) • x = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero, ← hn]
  exact hx ((smul_eq_zero.mp hzero).resolve_left (by norm_num))

end TruthMines.Results.TripleProductFiberObstruction
