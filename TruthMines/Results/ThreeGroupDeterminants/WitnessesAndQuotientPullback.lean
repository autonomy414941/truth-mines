module

public import TruthMines.Results.ThreeGroupDeterminants.Cyclotomic9Fourier

/-!
# Augmentation-Matched Base Witnesses and Quotient-Pullback Family for `3`-Groups

This module constructs and verifies in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`) the three
explicit base witnesses driving our improvements over Michael J. Mossinghoff and Christopher
Pinner (*The integer group determinants for `ℤ_p^n`*, `arXiv:2609.21224v1`, September 2026):

1. **Rank-3 elementary abelian `3`-group witness** `witnessZ3Cube : C_3^3 → ℤ`:
   satisfies `∑ g, witnessZ3Cube g = 27 = |C_3^3|` and `groupDet witnessZ3Cube = 3 ^ 21`
   (realizing the `m = 1` instance of `1 + 2x - x Φ_3(y) + Φ_3(x)(z - 1) + m Φ_3(x)Φ_3(y)Φ_3(z)`
   from `arXiv:2609.21224v1`, Section 9, with exact augmentation matching to `|C_3^3| = 27`).
2. **Mixed rank-2 `3`-group witness** `witnessZ9Z3 : ZMod 9 × ZMod 3 → ℤ`:
   satisfies `∑ g, witnessZ9Z3 g = 27 = |ℤ_9 × ℤ_3|` and `groupDet witnessZ9Z3 = 3 ^ 12`
   (realizing the `m = 1` instance of `Σ_9(x)Φ_3(y) - (1 + x + x^8) + y(x^2 - 1) + y^2(x^3+x^2+x)`
   from `arXiv:2609.21224v1`, Section 7, with exact augmentation matching to `|ℤ_9 × ℤ_3| = 27`).
3. **New quotient-pullback parametric family on `ℤ_9 × ℤ_9`** `witnessZ9Sq (k : ℤ)`:
   defined via the `y ↦ 3y` quotient pullback
   `A_2(x, y^3) + Σ_9(x) Φ_9(y) (1 - y + k Φ_3(y))` in `ℤ[ℤ_9 × ℤ_9]`, satisfying
   `groupDet (witnessZ9Sq k) = 3 ^ 38 * k` for **all** `k : ℤ` (`3^{38} ℤ ⊆ S(ℤ_9 × ℤ_9)`,
   strictly improving Mossinghoff–Pinner Equation (14)'s `3^{40} ℤ ⊆ S_0(ℤ_9 × ℤ_9)`) and
   `∑ g, witnessZ9Sq 1 g = 81 = |ℤ_9 × ℤ_9|` at `k = 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ThreeGroupDeterminants

open scoped BigOperators
open TruthMines.Core.GroupTheory (circulant_row_sum mul_det_add_const_of_row_sum)
open Finset Matrix TruthMines.VandiverBernoulliGroupDeterminants

/-! ## Fast unrolled `Cyc9` Fourier evaluation over `ZMod 3` and `ZMod 9` -/

private def cyc9SmulInt (z : ℤ) (a : Cyc9) : Cyc9 :=
  ⟨z * a.c0, z * a.c1, z * a.c2, z * a.c3, z * a.c4, z * a.c5⟩

private theorem ofInt_mul_eq_cyc9SmulInt (z : ℤ) (a : Cyc9) :
    ({ c0 := z, c1 := 0, c2 := 0, c3 := 0, c4 := 0, c5 := 0 } : Cyc9) * a = cyc9SmulInt z a := by
  refine Cyc9.ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [Cyc9.mul, cyc9SmulInt]

private def finEquivZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := (i.val : ZMod n)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv i := by
    ext
    dsimp
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
  right_inv x := ZMod.natCast_zmod_val x

private def sumZMod3 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) : M :=
  f 0 + f 1 + f 2

private theorem sum_univ_zmod3 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    (∑ x : ZMod 3, f x) = sumZMod3 f := by
  rw [← Fintype.sum_equiv (finEquivZMod 3) (fun i => f (finEquivZMod 3 i)) f (fun _ => rfl),
    Fin.sum_univ_three]
  rfl

private def prodZMod3 {M : Type*} [CommMonoid M] (f : ZMod 3 → M) : M :=
  f 0 * f 1 * f 2

private theorem prod_univ_zmod3 {M : Type*} [CommMonoid M] (f : ZMod 3 → M) :
    (∏ x : ZMod 3, f x) = prodZMod3 f := by
  rw [← Fintype.prod_equiv (finEquivZMod 3) (fun i => f (finEquivZMod 3 i)) f (fun _ => rfl),
    Fin.prod_univ_three]
  rfl

private def sumZMod9 {M : Type*} [AddCommMonoid M] (f : ZMod 9 → M) : M :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8

private theorem sum_univ_zmod9 {M : Type*} [AddCommMonoid M] (f : ZMod 9 → M) :
    (∑ x : ZMod 9, f x) = sumZMod9 f := by
  rw [← Fintype.sum_equiv (finEquivZMod 9) (fun i => f (finEquivZMod 9 i)) f (fun _ => rfl),
    Fin.sum_univ_succ, Fin.sum_univ_eight]
  dsimp [finEquivZMod, sumZMod9]
  norm_num
  abel

private def prodZMod9 {M : Type*} [CommMonoid M] (f : ZMod 9 → M) : M :=
  f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8

private theorem prod_univ_zmod9 {M : Type*} [CommMonoid M] (f : ZMod 9 → M) :
    (∏ x : ZMod 9, f x) = prodZMod9 f := by
  rw [← Fintype.prod_equiv (finEquivZMod 9) (fun i => f (finEquivZMod 9 i)) f (fun _ => rfl),
    Fin.prod_univ_succ, Fin.prod_univ_eight]
  dsimp [finEquivZMod, prodZMod9]
  norm_num
  ac_rfl

private def mkVec3 (a b c : ZMod 3) : ElemAbelianGroup 3 3
  | 0 => a
  | 1 => b
  | 2 => c

private def cubeEquiv : (ZMod 3 × ZMod 3) × ZMod 3 ≃ ElemAbelianGroup 3 3 where
  toFun := fun ⟨⟨a, b⟩, c⟩ => mkVec3 a b c
  invFun := fun g => ((g 0, g 1), g 2)
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv := fun g => by ext i; fin_cases i <;> rfl

/-! ## 1. Augmentation-matched witness on `C_3^3` (`∑ v = 27`, `Θ(v) = 3^{21}`) -/

/-- Explicit augmentation-matched witness on `C_3^3 = ElemAbelianGroup 3 3` representing
`1 + 2x - x Φ_3(y) + Φ_3(x)(z - 1) + Φ_3(x)Φ_3(y)Φ_3(z)`. -/
def witnessZ3Cube (g : ElemAbelianGroup 3 3) : ℤ :=
  1 + (if g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0 then 1 else 0)
    + (if g 0 = 1 ∧ g 1 = 0 ∧ g 2 = 0 then 2 else 0)
    - (if g 0 = 1 ∧ g 2 = 0 then 1 else 0)
    + (if g 1 = 0 ∧ g 2 = 1 then 1 else 0)
    - (if g 1 = 0 ∧ g 2 = 0 then 1 else 0)

theorem sum_witnessZ3Cube :
    ∑ g : ElemAbelianGroup 3 3, witnessZ3Cube g = 27 := by
  decide

theorem sum_witnessZ3Cube_eq_card :
    ∑ g : ElemAbelianGroup 3 3, witnessZ3Cube g =
      (Fintype.card (ElemAbelianGroup 3 3) : ℤ) := by
  have hc : Fintype.card (ElemAbelianGroup 3 3) = 27 := by decide
  rw [sum_witnessZ3Cube, hc]
  rfl

private def fourierZ3CubeFast (c0 c1 c2 : ZMod 3) : Cyc9 :=
  sumZMod3 (fun a => sumZMod3 (fun b => sumZMod3 (fun c =>
    cyc9SmulInt (witnessZ3Cube (mkVec3 a b c))
      (zeta9Pow (pairZ3Cube (mkVec3 a b c) (mkVec3 c0 c1 c2))))))

private theorem cyc9Fourier_witnessZ3Cube_eq (c0 c1 c2 : ZMod 3) :
    cyc9Fourier pairZ3Cube witnessZ3Cube (mkVec3 c0 c1 c2) = fourierZ3CubeFast c0 c1 c2 := by
  dsimp [cyc9Fourier, fourierZ3CubeFast]
  rw [← Fintype.sum_equiv cubeEquiv _ _ (fun _ => rfl),
    Fintype.sum_prod_type, Fintype.sum_prod_type, sum_univ_zmod3]
  refine congrArg sumZMod3 (funext fun a => ?_)
  rw [sum_univ_zmod3]
  refine congrArg sumZMod3 (funext fun b => ?_)
  rw [sum_univ_zmod3]
  refine congrArg sumZMod3 (funext fun c => ?_)
  dsimp [cubeEquiv]
  exact ofInt_mul_eq_cyc9SmulInt _ _

theorem groupDet_witnessZ3Cube :
    groupDet witnessZ3Cube = (3 : ℤ) ^ 21 := by
  rw [groupDet_z3Cube_eq_prod_fourier]
  have hprod : (∏ χ : ElemAbelianGroup 3 3, cyc9Fourier pairZ3Cube witnessZ3Cube χ) =
      prodZMod3 (fun c0 => prodZMod3 (fun c1 => prodZMod3 (fun c2 =>
        fourierZ3CubeFast c0 c1 c2))) := by
    rw [← Fintype.prod_equiv cubeEquiv _ _ (fun _ => rfl),
      Fintype.prod_prod_type, Fintype.prod_prod_type, prod_univ_zmod3]
    refine congrArg prodZMod3 (funext fun c0 => ?_)
    rw [prod_univ_zmod3]
    refine congrArg prodZMod3 (funext fun c1 => ?_)
    rw [prod_univ_zmod3]
    refine congrArg prodZMod3 (funext fun c2 => ?_)
    exact cyc9Fourier_witnessZ3Cube_eq c0 c1 c2
  rw [hprod]
  decide

/-! ## 2. Augmentation-matched witness on `ℤ_9 × ℤ_3` (`∑ v = 27`, `Θ(v) = 3^{12}`) -/

/-- Explicit augmentation-matched witness on `ZMod 9 × ZMod 3` representing
`Σ_9(x)Φ_3(y) - (1 + x + x^8) + y(x^2 - 1) + y^2(x^3 + x^2 + x)`. -/
def witnessZ9Z3 (g : ZMod 9 × ZMod 3) : ℤ :=
  1 - (if g.2 = 0 ∧ (g.1 = 0 ∨ g.1 = 1 ∨ g.1 = 8) then 1 else 0)
    + (if g.2 = 1 ∧ g.1 = 2 then 1 else 0)
    - (if g.2 = 1 ∧ g.1 = 0 then 1 else 0)
    + (if g.2 = 2 ∧ (g.1 = 1 ∨ g.1 = 2 ∨ g.1 = 3) then 1 else 0)

theorem sum_witnessZ9Z3 :
    ∑ g : ZMod 9 × ZMod 3, witnessZ9Z3 g = 27 := by
  decide

theorem sum_witnessZ9Z3_eq_card :
    ∑ g : ZMod 9 × ZMod 3, witnessZ9Z3 g =
      (Fintype.card (ZMod 9 × ZMod 3) : ℤ) := by
  have hc : Fintype.card (ZMod 9 × ZMod 3) = 27 := by decide
  rw [sum_witnessZ9Z3, hc]
  rfl

private def fourierZ9Z3Fast (c1 : ZMod 9) (c2 : ZMod 3) : Cyc9 :=
  sumZMod9 (fun a => sumZMod3 (fun b =>
    cyc9SmulInt (witnessZ9Z3 (a, b)) (zeta9Pow (pairZ9Z3 (a, b) (c1, c2)))))

private theorem cyc9Fourier_witnessZ9Z3_eq (c1 : ZMod 9) (c2 : ZMod 3) :
    cyc9Fourier pairZ9Z3 witnessZ9Z3 (c1, c2) = fourierZ9Z3Fast c1 c2 := by
  dsimp [cyc9Fourier, fourierZ9Z3Fast]
  rw [Fintype.sum_prod_type, sum_univ_zmod9]
  refine congrArg sumZMod9 (funext fun a => ?_)
  rw [sum_univ_zmod3]
  refine congrArg sumZMod3 (funext fun b => ?_)
  exact ofInt_mul_eq_cyc9SmulInt _ _

theorem groupDet_witnessZ9Z3 :
    groupDet witnessZ9Z3 = (3 : ℤ) ^ 12 := by
  rw [groupDet_z9Z3_eq_prod_fourier]
  have hprod : (∏ χ : ZMod 9 × ZMod 3, cyc9Fourier pairZ9Z3 witnessZ9Z3 χ) =
      prodZMod9 (fun c1 => prodZMod3 (fun c2 => fourierZ9Z3Fast c1 c2)) := by
    rw [Fintype.prod_prod_type, prod_univ_zmod9]
    refine congrArg prodZMod9 (funext fun c1 => ?_)
    rw [prod_univ_zmod3]
    refine congrArg prodZMod3 (funext fun c2 => ?_)
    exact cyc9Fourier_witnessZ9Z3_eq c1 c2
  rw [hprod]
  decide

/-! ## 3. Quotient-pullback parametric family on `ℤ_9 × ℤ_9` (`Θ(v_k) = 3^{38} * k`) -/

/-- Zero-augmentation base vector on `ZMod 9 × ZMod 9` representing
`A_2(x, y^3) + Σ_9(x) Φ_9(y) (1 - y)`. -/
def witnessZ9SqBase (g : ZMod 9 × ZMod 9) : ℤ :=
  (if g.2.val % 3 = 0 then (1 : ℤ) else if g.2.val % 3 = 1 then -1 else 0)
    - (if g.2 = 0 ∧ (g.1 = 0 ∨ g.1 = 1 ∨ g.1 = 8) then 1 else 0)
    + (if g.2 = 3 ∧ g.1 = 2 then 1 else 0)
    - (if g.2 = 3 ∧ g.1 = 0 then 1 else 0)
    + (if g.2 = 6 ∧ (g.1 = 1 ∨ g.1 = 2 ∨ g.1 = 3) then 1 else 0)

/-- Quotient-pullback family `F_k(x, y) = A_2(x, y^3) + Σ_9(x) Φ_9(y) (1 - y + k Φ_3(y))`
on `ZMod 9 × ZMod 9` (note `Φ_9(y) Φ_3(y) = Σ_9(y)`, so `k Σ_9(x) Σ_9(y)` shifts every
coefficient uniformly by `k`). -/
def witnessZ9Sq (k : ℤ) (g : ZMod 9 × ZMod 9) : ℤ :=
  witnessZ9SqBase g + k

theorem sum_witnessZ9Sq_one :
    ∑ g : ZMod 9 × ZMod 9, witnessZ9Sq 1 g = 81 := by
  rw [Fintype.sum_prod_type]
  decide

theorem sum_witnessZ9Sq_one_eq_card :
    ∑ g : ZMod 9 × ZMod 9, witnessZ9Sq 1 g =
      (Fintype.card (ZMod 9 × ZMod 9) : ℤ) := by
  have hc : Fintype.card (ZMod 9 × ZMod 9) = 81 := by decide
  rw [sum_witnessZ9Sq_one, hc]
  rfl

private def fourierZ9SqFast (c1 c2 : ZMod 9) : Cyc9 :=
  sumZMod9 (fun a => sumZMod9 (fun b =>
    cyc9SmulInt (witnessZ9Sq 1 (a, b)) (zeta9Pow (pairZ9Sq (a, b) (c1, c2)))))

private theorem cyc9Fourier_witnessZ9Sq_eq (c1 c2 : ZMod 9) :
    cyc9Fourier pairZ9Sq (witnessZ9Sq 1) (c1, c2) = fourierZ9SqFast c1 c2 := by
  dsimp [cyc9Fourier, fourierZ9SqFast]
  rw [Fintype.sum_prod_type, sum_univ_zmod9]
  refine congrArg sumZMod9 (funext fun a => ?_)
  rw [sum_univ_zmod9]
  refine congrArg sumZMod9 (funext fun b => ?_)
  exact ofInt_mul_eq_cyc9SmulInt _ _

theorem groupDet_witnessZ9Sq_one :
    groupDet (witnessZ9Sq 1) = (3 : ℤ) ^ 38 := by
  rw [groupDet_z9Sq_eq_prod_fourier]
  have hprod : (∏ χ : ZMod 9 × ZMod 9, cyc9Fourier pairZ9Sq (witnessZ9Sq 1) χ) =
      prodZMod9 (fun c1 => prodZMod9 (fun c2 => fourierZ9SqFast c1 c2)) := by
    rw [Fintype.prod_prod_type, prod_univ_zmod9]
    refine congrArg prodZMod9 (funext fun c1 => ?_)
    rw [prod_univ_zmod9]
    refine congrArg prodZMod9 (funext fun c2 => ?_)
    exact cyc9Fourier_witnessZ9Sq_eq c1 c2
  rw [hprod]
  decide

/-- For every `k : ℤ`, the quotient-pullback witness `witnessZ9Sq k` on `ℤ_9 × ℤ_9` has integer
group determinant `3 ^ 38 * k`. -/
theorem groupDet_witnessZ9Sq (k : ℤ) :
    groupDet (witnessZ9Sq k) = (3 : ℤ) ^ 38 * k := by
  have hcard : (Fintype.card (ZMod 9 × ZMod 9) : ℤ) = 81 := by
    have hc : Fintype.card (ZMod 9 × ZMod 9) = 81 := by decide
    rw [hc]; rfl
  have hrow : ∀ g : ZMod 9 × ZMod 9, ∑ h : ZMod 9 × ZMod 9, groupMatrix (witnessZ9Sq 1) g h = 81 := by
    intro g
    rw [(show (∑ h : ZMod 9 × ZMod 9, groupMatrix (witnessZ9Sq 1) g h) =
        ∑ h : ZMod 9 × ZMod 9, witnessZ9Sq 1 h from circulant_row_sum (witnessZ9Sq 1) g),
      sum_witnessZ9Sq_one]
  have hmat : groupMatrix (witnessZ9Sq k) =
      Matrix.of (fun g h : ZMod 9 × ZMod 9 => groupMatrix (witnessZ9Sq 1) g h + (k - 1)) := by
    ext g h
    dsimp [groupMatrix, witnessZ9Sq]
    ring
  have hshift := mul_det_add_const_of_row_sum (groupMatrix (witnessZ9Sq 1)) (81 : ℤ) (k - 1) hrow
  have hdet_eq : (81 : ℤ) * groupDet (witnessZ9Sq k) = (81 : ℤ) * ((3 : ℤ) ^ 38 * k) := by
    unfold groupDet
    rw [hmat, hshift, hcard, show (groupMatrix (witnessZ9Sq 1)).det = (3 : ℤ) ^ 38 from
      groupDet_witnessZ9Sq_one]
    ring
  exact mul_left_cancel₀ (by norm_num : (81 : ℤ) ≠ 0) hdet_eq

end TruthMines.ThreeGroupDeterminants
