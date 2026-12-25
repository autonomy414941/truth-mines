module

public import TruthMines.Core.NumberTheory.Arith.Place.Log
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.Invariants
public import Mathlib.GroupTheory.IndexNSmul

/-!
# The index of `n W(K)` in the Mordell–Weil group

For an elliptic curve `W` over a number field `K` and `n ≠ 0`,
`[W(K) : n W(K)] = n ^ r · #W(K)[n]` with `r = rank W(K)` (`index_nsmul_eq`).

The proof applies the Core lemma `Arith.nsmul_index_of_finite_coker` to the free subgroup `ℤ^r`
of `W(K) ≃ ℤ^r × W(K)_tors`, which has finite index. The case `n = 2` is `index_two_nsmul_eq` in
`MordellWeil/Invariants.lean`. This file is separate from `Invariants.lean` because that lemma
lives in `Arith/Place/Log.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open Module

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]
variable (W : WeierstrassCurve K) [W.IsElliptic]

/-- `[W(K) : n W(K)] = n ^ r · #W(K)[n]` for every `n ≠ 0`, with `r = rank W(K)`. -/
theorem index_nsmul_eq {n : ℕ} (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := W.toAffine.Point) n).range.index =
      n ^ finrank ℤ W.toAffine.Point *
        Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) n).ker := by
  obtain ⟨e⟩ := nonempty_addEquiv_prod_torsion W
  have : Finite (AddCommGroup.torsion W.toAffine.Point) := WeierstrassCurve.Affine.finite_torsion
  set r := finrank ℤ W.toAffine.Point
  set T := AddCommGroup.torsion W.toAffine.Point
  let i : (Fin r → ℤ) →+ W.toAffine.Point :=
    (e.symm : (Fin r → ℤ) × T →+ W.toAffine.Point).comp (AddMonoidHom.inl (Fin r → ℤ) T)
  have hi : Function.Injective i := fun a b h ↦ by
    have h' : ((a, 0) : (Fin r → ℤ) × T) = (b, 0) := e.symm.injective h
    exact (Prod.mk.inj h').1
  have hrange : i.range = ((⊤ : AddSubgroup (Fin r → ℤ)).prod (⊥ : AddSubgroup T)).map
      (e.symm : (Fin r → ℤ) × T →+ W.toAffine.Point) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨(a, 0), AddSubgroup.mem_prod.mpr ⟨AddSubgroup.mem_top a, AddSubgroup.mem_bot.mpr rfl⟩,
        rfl⟩
    · rintro ⟨⟨a, t⟩, hat, rfl⟩
      obtain rfl : t = 0 := AddSubgroup.mem_bot.mp (AddSubgroup.mem_prod.mp hat).2
      exact ⟨a, rfl⟩
  have hfin : i.range.FiniteIndex := by
    refine ⟨?_⟩
    rw [hrange, AddSubgroup.index_map_equiv, AddSubgroup.index_prod, AddSubgroup.index_top,
      one_mul, AddSubgroup.index_bot]
    exact Nat.card_pos.ne'
  have ha : Function.Injective (fun a : Fin r → ℤ ↦ n • a) := fun a b h ↦ funext fun j ↦ by
    have hj := congrFun h j
    simp only [Pi.smul_apply, nsmul_eq_mul] at hj
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) hj
  have h := Arith.nsmul_index_of_finite_coker n ha i hi hfin
  rw [AddSubgroup.index_range_nsmul (M := Fin r → ℤ) n, Module.finrank_fin_fun] at h
  exact h

end TruthMines.Core.NumberTheory.EllipticArithmetic
