import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TruthMines.ArcMatrixKernelRigidity.ArcAndNrc
import TruthMines.ArcMatrixKernelRigidity.ChowdhuryMatrix
import TruthMines.FanSubfieldObstruction.SubfieldArcKernel
import TruthMines.FanSubfieldObstruction.CharThreeMatchingCollapse

/-!
# Unconditional Refutation of `D_3^{(2)}(9)` Rigidity via the Projected Glynn 9-Arc

This module constructs an explicit, computable model `F9` of the field `GF(9) = GF(3)[i]/(i^2 + 1)`
and proves that the projected Glynn 9-arc
`v(t) = (1, t, t^2 + η t^6, t^3)` (`t ∈ F9`, `η = 1 + i`, `η^4 = -1`) in `PG(3, F9)`
simultaneously satisfies:
1. `IsArc v` (it is a genuine 9-arc in `PG(3)`),
2. `¬ LiesOnNRC v` (it does NOT lie on any twisted cubic / normal rational curve),
3. `InChowdhuryLeftKernel v 2 y` for the explicit all-nonzero vector
   `y C = ((∏ u ∉ C, detRow v u C)⁻¹)^2` (via `subfield_arc_chowdhury_kernel_sq`),
4. `InFanKernelD v 2 y` (via `char_three_matching_zero_of_one` + one 3-matching per 2-subset `U`),
5. `fiveSetWeight A f_U ≠ 0` for `U = {0, 1}`, `A = {2, 3, 4, 5, 6}`, proving that `f_U` is NOT
   a 2-coboundary on `A` (exhibiting the exact char-3 7-point coboundary obstruction).

Pushing forward along `embedF9 : F9 →+* K` yields the unconditional refutation
`glynn_refutes_fan_D32_rigidity` over EVERY characteristic-3 field `K` containing a square root
of `-1`, and in particular `glynn_refutes_fan_D32_rigidity_galoisField` over `GaloisField 3 (2 * m)`
for every `m ≥ 1` (including `GF(9)` and `GF(81)`).
-/

namespace TruthMines.FanSubfieldObstruction

open Finset Matrix TruthMines.ArcMatrixKernelRigidity

section ExplicitF9

/-- Explicit computable model of `GF(9) = ZMod 3[i] / (i^2 + 1)`. -/
@[ext]
structure F9 where
  re : ZMod 3
  im : ZMod 3
  deriving DecidableEq

namespace F9

/-- Norm `a^2 + b^2` in `ZMod 3`. For every nonzero element of `F9`, the norm is `1` or `2`,
which equals its own inverse in `ZMod 3`. -/
def norm (x : F9) : ZMod 3 :=
  x.re * x.re + x.im * x.im

def zero : F9 := ⟨0, 0⟩
def one : F9 := ⟨1, 0⟩
def add (x y : F9) : F9 := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : F9) : F9 := ⟨-x.re, -x.im⟩
def sub (x y : F9) : F9 := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : F9) : F9 := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def inv (x : F9) : F9 :=
  let n := x.norm
  ⟨n * x.re, -(n * x.im)⟩

instance : Zero F9 := ⟨zero⟩
instance : One F9 := ⟨one⟩
instance : Add F9 := ⟨add⟩
instance : Neg F9 := ⟨neg⟩
instance : Sub F9 := ⟨sub⟩
instance : Mul F9 := ⟨mul⟩
instance : Inv F9 := ⟨inv⟩

@[simp] theorem zero_re : (0 : F9).re = 0 := rfl
@[simp] theorem zero_im : (0 : F9).im = 0 := rfl
@[simp] theorem one_re : (1 : F9).re = 1 := rfl
@[simp] theorem one_im : (1 : F9).im = 0 := rfl
@[simp] theorem add_re (x y : F9) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : F9) : (x + y).im = x.im + y.im := rfl
@[simp] theorem neg_re (x : F9) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : F9) : (-x).im = -x.im := rfl
@[simp] theorem sub_re (x y : F9) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : F9) : (x - y).im = x.im - y.im := rfl
@[simp] theorem mul_re (x y : F9) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] theorem mul_im (x y : F9) : (x * y).im = x.re * y.im + x.im * y.re := rfl

instance : Fintype F9 :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.re, x.im)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

theorem card_F9 : Fintype.card F9 = 9 := by
  decide

private theorem zmod3_sq_add_sq_ne_zero :
    ∀ a b : ZMod 3, a ≠ 0 ∨ b ≠ 0 → (a * a + b * b) * (a * a + b * b) = 1 := by
  decide

instance : NatCast F9 := ⟨fun n => ⟨(n : ZMod 3), 0⟩⟩
instance : IntCast F9 := ⟨fun n => ⟨(n : ZMod 3), 0⟩⟩

@[simp] theorem natCast_re (n : ℕ) : ((n : F9)).re = (n : ZMod 3) := rfl
@[simp] theorem natCast_im (n : ℕ) : ((n : F9)).im = 0 := rfl
@[simp] theorem intCast_re (n : ℤ) : ((n : F9)).re = (n : ZMod 3) := rfl
@[simp] theorem intCast_im (n : ℤ) : ((n : F9)).im = 0 := rfl

instance : CommRing F9 where
  add := (· + ·)
  add_assoc := fun a b c => by ext <;> simp [add_assoc]
  zero := 0
  zero_add := fun a => by ext <;> simp
  add_zero := fun a => by ext <;> simp
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg := fun a b => by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel := fun a => by ext <;> simp
  add_comm := fun a b => by ext <;> simp [add_comm]
  mul := (· * ·)
  left_distrib := fun a b c => by ext <;> simp <;> ring
  right_distrib := fun a b c => by ext <;> simp <;> ring
  zero_mul := fun a => by ext <;> simp
  mul_zero := fun a => by ext <;> simp
  mul_assoc := fun a b c => by ext <;> simp <;> ring
  one := 1
  one_mul := fun a => by ext <;> simp
  mul_one := fun a => by ext <;> simp
  npow := npowRec
  mul_comm := fun a b => by ext <;> simp <;> ring
  natCast := Nat.cast
  natCast_zero := by ext <;> simp
  natCast_succ := fun n => by ext <;> simp
  intCast := Int.cast
  intCast_ofNat := fun n => by ext <;> simp
  intCast_negSucc := fun n => by ext <;> simp

instance : Field F9 where
  inv := F9.inv
  div := fun x y => x * F9.inv y
  div_eq_mul_inv := fun _ _ => rfl
  zpow := zpowRec
  nnqsmul := _
  qsmul := _
  exists_pair_ne := ⟨0, 1, by decide⟩
  inv_zero := by ext <;> simp [F9.inv, F9.norm]
  mul_inv_cancel := fun x hx => by
    have hne : x.re ≠ 0 ∨ x.im ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (F9.ext h.1 h.2)
    have hnn : (x.re * x.re + x.im * x.im) * (x.re * x.re + x.im * x.im) = 1 :=
      zmod3_sq_add_sq_ne_zero x.re x.im hne
    ext
    · simp only [mul_re, one_re, F9.inv, F9.norm]
      calc x.re * ((x.re * x.re + x.im * x.im) * x.re) -
              x.im * -((x.re * x.re + x.im * x.im) * x.im)
          = (x.re * x.re + x.im * x.im) * (x.re * x.re + x.im * x.im) := by ring
        _ = 1 := hnn
    · simp only [mul_im, one_im, F9.inv, F9.norm]
      ring

instance : CharP F9 3 where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      have hre : ((n : F9)).re = (0 : F9).re := congrArg F9.re h
      simp only [natCast_re, zero_re] at hre
      exact (ZMod.natCast_eq_zero_iff n 3).mp hre
    · intro h
      ext
      · simp only [natCast_re, zero_re]
        exact (ZMod.natCast_eq_zero_iff n 3).mpr h
      · rfl

/-- Ring homomorphism embedding `F9` into any characteristic-3 field `K` containing a square root
`i` of `-1`. -/
def embedF9 {K : Type*} [Field K] [CharP K 3] (i : K) (hi : i ^ 2 + 1 = 0) : F9 →+* K where
  toFun x := ZMod.castHom (dvd_refl 3) K x.re + ZMod.castHom (dvd_refl 3) K x.im * i
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_re, mul_im, map_sub, map_add, map_mul]
    linear_combination -(ZMod.castHom (dvd_refl 3) K x.im * ZMod.castHom (dvd_refl 3) K y.im) * hi
  map_zero' := by simp
  map_add' x y := by
    simp only [add_re, add_im, map_add]
    ring

end F9

/-- Every even-degree finite field `GaloisField 3 (2 * m)` (`m ≥ 1`) contains an element `i`
satisfying `i ^ 2 + 1 = 0`. -/
theorem exists_sqrt_neg_one_galoisField_three_two_mul (m : ℕ) (hm : 0 < m) :
    ∃ i : GaloisField 3 (2 * m), i ^ 2 + 1 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let K := GaloisField 3 (2 * m)
  classical
  let : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 3 ^ (2 * m) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 (2 * m) (by omega)
  have hcardU : Fintype.card Kˣ = 3 ^ (2 * m) - 1 := by
    rw [Fintype.card_units, hcardK]
  have hpow_ge : 9 ≤ 3 ^ (2 * m) := by
    calc 9 = 3 ^ (2 * 1) := by norm_num
      _ ≤ 3 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
  have hdvd4 : 4 ∣ 3 ^ (2 * m) - 1 := by
    have h9 : 3 ^ (2 * m) = 9 ^ m := by rw [pow_mul]; norm_num
    rw [h9]
    clear h9 hpow_ge hcardU hcardK hm
    induction m with
    | zero => simp
    | succ k ih =>
      rcases ih with ⟨t, ht⟩
      have hpos : 1 ≤ 9 ^ k := Nat.one_le_pow k 9 (by omega)
      refine ⟨9 * t + 2, ?_⟩
      rw [pow_succ']
      omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = 3 ^ (2 * m) - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardU]
  let d : ℕ := (3 ^ (2 * m) - 1) / 4
  have h4d : 4 * d = 3 ^ (2 * m) - 1 := Nat.mul_div_cancel' hdvd4
  have h2d_pos : 0 < 2 * d := by omega
  have h2d_lt : 2 * d < orderOf g := by omega
  let u : Kˣ := g ^ d
  have hu4 : u ^ 4 = 1 := by
    change (g ^ d) ^ 4 = 1
    rw [← pow_mul, mul_comm d 4, h4d, ← hord, pow_orderOf_eq_one]
  have hu2_ne : u ^ 2 ≠ 1 := by
    intro h1
    have hgd : g ^ (2 * d) = 1 := by
      calc g ^ (2 * d) = (g ^ d) ^ 2 := by rw [← pow_mul, mul_comm d 2]
        _ = u ^ 2 := rfl
        _ = 1 := h1
    have hdvd := orderOf_dvd_of_pow_eq_one hgd
    have hle := Nat.le_of_dvd h2d_pos hdvd
    omega
  refine ⟨(u : K), ?_⟩
  have hval4 : (u : K) ^ 4 = 1 := by
    have := congrArg Units.val hu4
    simpa using this
  have hval2_ne : (u : K) ^ 2 ≠ 1 := by
    intro h1
    apply hu2_ne
    apply Units.ext
    simpa using h1
  have hfac : ((u : K) ^ 2 - 1) * ((u : K) ^ 2 + 1) = 0 := by
    linear_combination hval4
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hval2_ne)

end ExplicitF9

section FastDet4

variable {K : Type*} [CommRing K]

/-- Explicit 3×3 determinant of three vectors in `K^3`. -/
def det3Vec (u v w : Fin 3 → K) : K :=
  u 0 * (v 1 * w 2 - v 2 * w 1)
  - u 1 * (v 0 * w 2 - v 2 * w 0)
  + u 2 * (v 0 * w 1 - v 1 * w 0)

/-- Explicit 4×4 determinant of four row vectors in `K^4`, expanded along column `0`. -/
def det4Vec (a b c d : Fin 4 → K) : K :=
  a 0 * det3Vec (fun j => b j.succ) (fun j => c j.succ) (fun j => d j.succ)
  - b 0 * det3Vec (fun j => a j.succ) (fun j => c j.succ) (fun j => d j.succ)
  + c 0 * det3Vec (fun j => a j.succ) (fun j => b j.succ) (fun j => d j.succ)
  - d 0 * det3Vec (fun j => a j.succ) (fun j => b j.succ) (fun j => c j.succ)

/-- Fast 4×4 determinant for four row vectors whose `0`-th coordinate equals `1`. -/
def det4Unit (a b c d : Fin 4 → K) : K :=
  let b1 := b 1 - a 1
  let b2 := b 2 - a 2
  let b3 := b 3 - a 3
  let c1 := c 1 - a 1
  let c2 := c 2 - a 2
  let c3 := c 3 - a 3
  let d1 := d 1 - a 1
  let d2 := d 2 - a 2
  let d3 := d 3 - a 3
  b1 * (c2 * d3 - c3 * d2) - b2 * (c1 * d3 - c3 * d1) + b3 * (c1 * d2 - c2 * d1)

theorem matrix_det_fin4_eq_det4Vec (M : Matrix (Fin 4) (Fin 4) K) :
    M.det = det4Vec (M 0) (M 1) (M 2) (M 3) := by
  have h12 : (1 : Fin 4).succAbove 2 = 3 := by decide
  have h21 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have h22 : (2 : Fin 4).succAbove 2 = 3 := by decide
  have h31 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have h32 : (3 : Fin 4).succAbove 2 = 2 := by decide
  have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := by decide
  rw [Matrix.det_succ_column_zero M, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h12, h21, h22, h31, h32, hs2, det4Vec, det3Vec]
  norm_num
  ring

theorem matrix_det_fin4_of_eq_det4Vec (a b c d : Fin 4 → K) :
    (Matrix.of ![a, b, c, d]).det = det4Vec a b c d := by
  rw [matrix_det_fin4_eq_det4Vec]
  rfl

theorem det4Vec_eq_det4Unit {a b c d : Fin 4 → K}
    (ha : a 0 = 1) (hb : b 0 = 1) (hc : c 0 = 1) (hd : d 0 = 1) :
    det4Vec a b c d = det4Unit a b c d := by
  have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := by decide
  simp only [det4Vec, det3Vec, det4Unit, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs2,
    ha, hb, hc, hd]
  ring

theorem matrix_det_fin4_of_eq_det4Unit {a b c d : Fin 4 → K}
    (ha : a 0 = 1) (hb : b 0 = 1) (hc : c 0 = 1) (hd : d 0 = 1) :
    (Matrix.of ![a, b, c, d]).det = det4Unit a b c d := by
  rw [matrix_det_fin4_of_eq_det4Vec, det4Vec_eq_det4Unit ha hb hc hd]

end FastDet4

section ProjectedGlynnArc

/-- Enumeration of the 9 elements of `F9`. -/
def fin9ToF9 (k : Fin 9) : F9 :=
  ⟨((k.val % 3 : ℕ) : ZMod 3), ((k.val / 3 : ℕ) : ZMod 3)⟩

/-- Primitive 8th root of unity `η = 1 + i ∈ F9` (`η^4 = -1`). -/
def glynnEta : F9 := ⟨1, 1⟩

/-- The projected Glynn 9-arc `v(t) = (1, t, t^2 + η t^6, t^3)` in `PG(3, F9)`, stored as an
explicit lookup table for fast kernel reduction and proved equal to the algebraic formula below. -/
def glynnProjArcF9 : Fin 9 → Fin 4 → F9
  | ⟨0, _⟩ => ![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  | ⟨1, _⟩ => ![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 1⟩, ⟨1, 0⟩]
  | ⟨2, _⟩ => ![⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 0⟩]
  | ⟨3, _⟩ => ![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 2⟩]
  | ⟨4, _⟩ => ![⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨1, 2⟩]
  | ⟨5, _⟩ => ![⟨1, 0⟩, ⟨2, 1⟩, ⟨1, 0⟩, ⟨2, 2⟩]
  | ⟨6, _⟩ => ![⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 2⟩, ⟨0, 1⟩]
  | ⟨7, _⟩ => ![⟨1, 0⟩, ⟨1, 2⟩, ⟨1, 0⟩, ⟨1, 1⟩]
  | ⟨8, _⟩ => ![⟨1, 0⟩, ⟨2, 2⟩, ⟨2, 0⟩, ⟨2, 1⟩]

theorem glynnProjArcF9_coord0 (k : Fin 9) : glynnProjArcF9 k 0 = 1 := by
  fin_cases k <;> rfl

theorem glynnProjArcF9_formula (k : Fin 9) :
    glynnProjArcF9 k =
      ![1, fin9ToF9 k, (fin9ToF9 k) ^ 2 + glynnEta * (fin9ToF9 k) ^ 6, (fin9ToF9 k) ^ 3] := by
  funext j
  revert k j
  decide

/-- All 126 strictly increasing quadruples of `glynnProjArcF9` have nonzero determinant. -/
private theorem glynnProjArcF9_det4Unit_ne_zero :
    ∀ a b c d : Fin 9, a < b → b < c → c < d →
      det4Unit (glynnProjArcF9 a) (glynnProjArcF9 b)
        (glynnProjArcF9 c) (glynnProjArcF9 d) ≠ 0 := by
  decide

/-- The projected Glynn 9-arc is a genuine 9-arc in `PG(3, F9)`. -/
theorem glynnProjArcF9_isArc : IsArc glynnProjArcF9 := by
  intro idx hidx
  let S : Finset (Fin 9) := Finset.univ.image idx
  have hScard : S.card = 4 := by
    rw [Finset.card_image_of_injective _ hidx, Finset.card_fin]
  let e := S.orderEmbOfFin hScard
  -- Build the permutation `π : Equiv.Perm (Fin 4)` sorting `idx` into `e`.
  have hmem : ∀ r : Fin 4, idx r ∈ Set.range e := fun r => by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem idx (Finset.mem_univ r)
  let σfun : Fin 4 → Fin 4 := fun r => Classical.choose (hmem r)
  have hσ_eq : ∀ r : Fin 4, e (σfun r) = idx r := fun r => Classical.choose_spec (hmem r)
  have hσ_inj : Function.Injective σfun := by
    intro a b hab
    apply hidx
    rw [← hσ_eq a, ← hσ_eq b, hab]
  let π : Equiv.Perm (Fin 4) := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
  have hmat : (Matrix.of fun r : Fin 4 => glynnProjArcF9 (idx r)) =
      (Matrix.of ![glynnProjArcF9 (e 0), glynnProjArcF9 (e 1),
        glynnProjArcF9 (e 2), glynnProjArcF9 (e 3)]).submatrix π id := by
    apply Matrix.ext
    intro r c
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq]
    have hr : idx r = e (π r) := (hσ_eq r).symm
    rw [hr]
    generalize π r = q
    fin_cases q <;> rfl
  rw [hmat, Matrix.det_permute,
    matrix_det_fin4_of_eq_det4Unit (glynnProjArcF9_coord0 _) (glynnProjArcF9_coord0 _)
      (glynnProjArcF9_coord0 _) (glynnProjArcF9_coord0 _)]
  have hdet_ne : det4Unit (glynnProjArcF9 (e 0)) (glynnProjArcF9 (e 1))
      (glynnProjArcF9 (e 2)) (glynnProjArcF9 (e 3)) ≠ 0 :=
    glynnProjArcF9_det4Unit_ne_zero (e 0) (e 1) (e 2) (e 3)
      (e.strictMono (by decide)) (e.strictMono (by decide)) (e.strictMono (by decide))
  have hsign_ne : ((Equiv.Perm.sign π : ℤ) : F9) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h] <;> decide
  exact mul_ne_zero hsign_ne hdet_ne

/-- Explicit framing matrix putting points `0, 1, 2, 3, 4` of `glynnProjArcF9` into standard frame. -/
private def glynnFrameMat : Matrix (Fin 4) (Fin 4) F9 :=
  ![![⟨0, 2⟩, ⟨1, 0⟩, ⟨2, 1⟩, ⟨2, 0⟩],
    ![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩],
    ![⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩],
    ![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩]]

/-- Explicit nonzero point scalings for putting `glynnProjArcF9` into standard frame. -/
private def glynnFrameScale : Fin 9 → F9 :=
  ![⟨0, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩]

private theorem glynnFrameMat_det_ne_zero : glynnFrameMat.det ≠ 0 := by
  rw [matrix_det_fin4_eq_det4Vec]
  decide

private theorem glynnFrameScale_ne_zero : ∀ i : Fin 9, glynnFrameScale i ≠ 0 := by
  decide

/-- The projected Glynn 9-arc does NOT lie on any normal rational curve (twisted cubic) in
`PG(3, F9)`. -/
theorem glynnProjArcF9_not_liesOnNRC : ¬ LiesOnNRC glynnProjArcF9 := by
  let w : Fin 9 → Fin 4 → F9 := fun i => glynnFrameScale i • glynnFrameMat.mulVec (glynnProjArcF9 i)
  have hw_arc : IsArc w := isArc_transform glynnFrameMat_det_ne_zero glynnFrameScale_ne_zero glynnProjArcF9_isArc
  have hw_fr : IsFramed (by omega : 4 + 1 ≤ 9) w := by
    refine ⟨fun j => funext fun c => ?_, funext fun c => ?_⟩
    · revert j c
      decide
    · revert c
      decide
  intro hNRC
  have hw_nrc : LiesOnNRC w :=
    (liesOnNRC_transform_iff glynnFrameMat_det_ne_zero glynnFrameScale_ne_zero).mpr hNRC
  have hcoll := (framed_liesOnNRC_iff_cremona_collinear (by omega) (by omega) hw_arc hw_fr).mp hw_nrc
  obtain ⟨α, β, hαβ⟩ := hcoll ⟨6, by omega⟩ (by decide)
  have hno : ¬ ∃ a b : F9,
      (w 6 0)⁻¹ = a + b * (w 5 0)⁻¹ ∧
      (w 6 1)⁻¹ = a + b * (w 5 1)⁻¹ ∧
      (w 6 2)⁻¹ = a + b * (w 5 2)⁻¹ := by
    decide
  exact hno ⟨α, β, hαβ 0, hαβ 1, hαβ 2⟩

/-- Explicit left-kernel vector `y C = ((∏ u ∉ C, detRow v u C)⁻¹)^2` for `glynnProjArcF9`. -/
noncomputable def glynnY (C : Finset (Fin 9)) : F9 :=
  ((∏ u ∈ Finset.univ \ C, detRow glynnProjArcF9 u C)⁻¹) ^ 2

theorem glynnY_ne_zero (C : Finset (Fin 9)) (hC : C.card = 3) : glynnY C ≠ 0 := by
  unfold glynnY
  refine pow_ne_zero 2 (inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun u hu => ?_))
  exact detRow_ne_zero_of_isArc glynnProjArcF9_isArc hC (Finset.mem_sdiff.mp hu).2

/-- `glynnY` lies in the left kernel of Chowdhury's matrix `M_v^{↑2}` by the Universal
Subfield-Arc Left Kernel Theorem (`subfield_arc_chowdhury_kernel_sq`). -/
theorem glynnProjArcF9_inChowdhury :
    InChowdhuryLeftKernel glynnProjArcF9 2 glynnY := by
  have h := (subfield_arc_chowdhury_kernel_sq (F := F9) (K := F9) (r := 2) (m := 9) (e := 2)
    (hodd := by rw [F9.card_F9]; exact ⟨4, by norm_num⟩)
    (φ := RingHom.id F9)
    (hmr := by omega)
    (hdeg := by rw [F9.card_F9])
    glynnProjArcF9_isArc).2
  exact h

/-- Computable `detRow` on a sorted triple `c₀ < c₁ < c₂`. -/
private theorem detRow_glynnProjArcF9_triple (u : Fin 9) {c₀ c₁ c₂ : Fin 9}
    (h01 : c₀ < c₁) (h12 : c₁ < c₂) :
    detRow glynnProjArcF9 u ({c₀, c₁, c₂} : Finset (Fin 9)) =
      det4Unit (glynnProjArcF9 u) (glynnProjArcF9 c₀) (glynnProjArcF9 c₁) (glynnProjArcF9 c₂) := by
  have h02 : c₀ < c₂ := lt_trans h01 h12
  have hcard : ({c₀, c₁, c₂} : Finset (Fin 9)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [ne_of_lt h12]
    · simp [ne_of_lt h01, ne_of_lt h02]
  have hemb : (({c₀, c₁, c₂} : Finset (Fin 9)).orderEmbOfFin hcard : Fin 3 → Fin 9) = ![c₀, c₁, c₂] := by
    apply strictMono_eq_of_range_eq (Finset.orderEmbOfFin _ hcard).strictMono
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢
      · exact h01
      · exact h02
      · exact h12
    · intro x
      constructor
      · rintro ⟨j, rfl⟩
        have hx := Finset.orderEmbOfFin_mem ({c₀, c₁, c₂} : Finset (Fin 9)) hcard j
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx | hx
        · exact ⟨0, hx.symm⟩
        · exact ⟨1, hx.symm⟩
        · exact ⟨2, hx.symm⟩
      · rintro ⟨j, rfl⟩
        have hx : (![c₀, c₁, c₂] : Fin 3 → Fin 9) j ∈ ({c₀, c₁, c₂} : Finset (Fin 9)) := by
          fin_cases j <;> simp
        have hrange : (![c₀, c₁, c₂] : Fin 3 → Fin 9) j ∈
            Set.range (({c₀, c₁, c₂} : Finset (Fin 9)).orderEmbOfFin hcard) := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        exact hrange
  simp only [detRow, hcard, ↓reduceDIte]
  have hmat : Matrix.of (Fin.cons (glynnProjArcF9 u)
        (fun j : Fin 3 => glynnProjArcF9 (({c₀, c₁, c₂} : Finset (Fin 9)).orderEmbOfFin hcard j))) =
      Matrix.of ![glynnProjArcF9 u, glynnProjArcF9 c₀, glynnProjArcF9 c₁, glynnProjArcF9 c₂] := by
    apply Matrix.ext
    intro r c
    simp only [Matrix.of_apply, hemb]
    fin_cases r <;> rfl
  rw [hmat, matrix_det_fin4_of_eq_det4Unit (glynnProjArcF9_coord0 _) (glynnProjArcF9_coord0 _)
    (glynnProjArcF9_coord0 _) (glynnProjArcF9_coord0 _)]

/-- Fast computable formula for `glynnY {c₀, c₁, c₂}` when `c₀ < c₁ < c₂`. -/
private def glynnYTriple (c₀ c₁ c₂ : Fin 9) : F9 :=
  let term := fun u : Fin 9 =>
    if u = c₀ ∨ u = c₁ ∨ u = c₂ then (1 : F9)
    else det4Unit (glynnProjArcF9 u) (glynnProjArcF9 c₀) (glynnProjArcF9 c₁) (glynnProjArcF9 c₂)
  let prod := term 0 * term 1 * term 2 * term 3 * term 4 * term 5 * term 6 * term 7 * term 8
  let ip := prod⁻¹
  ip * ip

private theorem glynnY_triple {c₀ c₁ c₂ : Fin 9} (h01 : c₀ < c₁) (h12 : c₁ < c₂) :
    glynnY ({c₀, c₁, c₂} : Finset (Fin 9)) = glynnYTriple c₀ c₁ c₂ := by
  let term : Fin 9 → F9 := fun u =>
    if u = c₀ ∨ u = c₁ ∨ u = c₂ then (1 : F9)
    else det4Unit (glynnProjArcF9 u) (glynnProjArcF9 c₀) (glynnProjArcF9 c₁) (glynnProjArcF9 c₂)
  have hprod_eq : ∏ u ∈ Finset.univ \ ({c₀, c₁, c₂} : Finset (Fin 9)),
        detRow glynnProjArcF9 u {c₀, c₁, c₂} =
      ∏ u : Fin 9, term u := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun u : Fin 9 => u ∈ ({c₀, c₁, c₂} : Finset (Fin 9)))]
    have h1 : ∏ u ∈ Finset.univ.filter (fun u : Fin 9 => u ∈ ({c₀, c₁, c₂} : Finset (Fin 9))),
        term u = 1 := by
      refine Finset.prod_eq_one fun u hu => ?_
      have hmem : u = c₀ ∨ u = c₁ ∨ u = c₂ := by simpa using (Finset.mem_filter.mp hu).2
      simp [term, hmem]
    rw [h1, one_mul]
    have hset : Finset.univ.filter (fun u : Fin 9 => u ∉ ({c₀, c₁, c₂} : Finset (Fin 9))) =
        Finset.univ \ ({c₀, c₁, c₂} : Finset (Fin 9)) := by
      ext u; simp
    rw [hset]
    refine Finset.prod_congr rfl fun u hu => ?_
    have hnot : ¬ (u = c₀ ∨ u = c₁ ∨ u = c₂) := by simpa using (Finset.mem_sdiff.mp hu).2
    simp [term, hnot, detRow_glynnProjArcF9_triple u h01 h12]
  have hprod_expand : ∏ u : Fin 9, term u =
      term 0 * term 1 * term 2 * term 3 * term 4 * term 5 * term 6 * term 7 * term 8 := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    change term 0 * (term 1 * (term 2 * (term 3 * (term 4 * (term 5 * (term 6 * (term 7 * term 8))))))) = _
    ring
  dsimp only [glynnY, glynnYTriple]
  rw [sq, hprod_eq, hprod_expand]

/-- Fast computable evaluation of `f_U {c₀, c₁, c₂} = y {c₀, c₁, c₂} * det(u₀, C) * det(u₁, C)`. -/
private def glynnFUTriple (u₀ u₁ c₀ c₁ c₂ : Fin 9) : F9 :=
  glynnYTriple c₀ c₁ c₂ *
    det4Unit (glynnProjArcF9 u₀) (glynnProjArcF9 c₀) (glynnProjArcF9 c₁) (glynnProjArcF9 c₂) *
    det4Unit (glynnProjArcF9 u₁) (glynnProjArcF9 c₀) (glynnProjArcF9 c₁) (glynnProjArcF9 c₂)

/-- Explicit 8-term alternating sum of `f_{u₀, u₁}` on the canonical 3-matching
`((e 0, e 1), (e 2, e 3), (e 4, e 5))`. -/
private def glynnCanonMatchSum (u₀ u₁ : Fin 9) (e : Fin 7 → Fin 9) : F9 :=
    glynnFUTriple u₀ u₁ (e 0) (e 2) (e 4)
  - glynnFUTriple u₀ u₁ (e 0) (e 2) (e 5)
  - glynnFUTriple u₀ u₁ (e 0) (e 3) (e 4)
  + glynnFUTriple u₀ u₁ (e 0) (e 3) (e 5)
  - glynnFUTriple u₀ u₁ (e 1) (e 2) (e 4)
  + glynnFUTriple u₀ u₁ (e 1) (e 2) (e 5)
  + glynnFUTriple u₀ u₁ (e 1) (e 3) (e 4)
  - glynnFUTriple u₀ u₁ (e 1) (e 3) (e 5)

private theorem glynnCanonMatchSum_eq_zero (u₀ : Fin 9) (k : Fin 8) (h : u₀.val ≤ k.val) :
    glynnCanonMatchSum u₀ (u₀.succAbove k) (fun i : Fin 7 => u₀.succAbove (k.succAbove i)) = 0 := by
  fin_cases u₀ <;> fin_cases k <;> simp at h <;> decide

/-- `glynnY` lies in Fan's matching kernel `InFanKernelD glynnProjArcF9 2 glynnY`!
Proved by combining the Universal Char-3 Matching Collapse Theorem (`char_three_matching_zero_of_one`)
with the single canonical 3-matching check `glynnCanonMatchSum_eq_zero`. -/
theorem glynnProjArcF9_inFanKernelD :
    InFanKernelD glynnProjArcF9 2 glynnY := by
  intro U p hU hp
  let Y : Finset (Fin 9) := Finset.univ \ U
  have hYcard : Y.card = 2 * 3 + 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin, hU]
  let fU : Finset (Fin 9) → F9 := fun C => glynnY C * ∏ u ∈ U, detRow glynnProjArcF9 u C
  have hbdry : ∀ S ⊆ Y, S.card = 3 - 1 → ∑ i ∈ Y \ S, fU (insert i S) = 0 := by
    intro S hSY hSc
    have hdisj : Disjoint S U := by
      rw [Finset.disjoint_left]
      intro x hxS hxU
      exact (Finset.mem_sdiff.mp (hSY hxS)).2 hxU
    have hchk := glynnProjArcF9_inChowdhury S U hSc hU hdisj
    -- Terms with `i ∈ U` vanish because `i ∈ insert i S` makes `detRow _ i (insert i S) = 0`.
    have hsplit : Finset.univ \ S = (Y \ S) ∪ U := by
      ext x
      simp only [Y, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hxS
        by_cases hxU : x ∈ U
        · exact Or.inr hxU
        · exact Or.inl ⟨hxU, hxS⟩
      · rintro (⟨_, hxS⟩ | hxU)
        · exact hxS
        · exact Finset.disjoint_right.mp hdisj hxU
    have hdisjYU : Disjoint (Y \ S) U := by
      rw [Finset.disjoint_left]
      intro x hx
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2
    rw [hsplit, Finset.sum_union hdisjYU] at hchk
    have hUzero : ∑ i ∈ U, glynnY (insert i S) * ∏ u ∈ U, detRow glynnProjArcF9 u (insert i S) = 0 := by
      refine Finset.sum_eq_zero fun i hiU => ?_
      have hprod0 : ∏ u ∈ U, detRow glynnProjArcF9 u (insert i S) = 0 := by
        refine Finset.prod_eq_zero hiU ?_
        exact detRow_of_mem glynnProjArcF9 (Finset.mem_insert_self i S)
      rw [hprod0, mul_zero]
    rw [hUzero, add_zero] at hchk
    exact hchk
  -- Extract the two distinct elements `u₀ < u₁` of `U`, write `u₁ = u₀.succAbove k`.
  let u₀ : Fin 9 := U.orderEmbOfFin hU 0
  let u₁ : Fin 9 := U.orderEmbOfFin hU 1
  have hu01 : u₀ < u₁ := (U.orderEmbOfFin hU).strictMono (by decide)
  have hU_eq : U = {u₀, u₁} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      have hrange : x ∈ Set.range (U.orderEmbOfFin hU) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨j, rfl⟩ := hrange
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Finset.orderEmbOfFin_mem U hU 0
      · exact Finset.orderEmbOfFin_mem U hU 1
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (ne_of_gt hu01)
  have hu0k : u₀.val ≤ k.val := by
    by_contra hlt
    have hlt' : k.castSucc < u₀ := Fin.lt_def.mpr (by simp only [Fin.val_castSucc]; omega)
    have heq : u₀.succAbove k = k.castSucc := Fin.succAbove_of_castSucc_lt u₀ k hlt'
    rw [hk] at heq
    exact absurd (heq ▸ hlt') (not_lt.mpr (le_of_lt hu01))
  let e : Fin 7 → Fin 9 := fun i => u₀.succAbove (k.succAbove i)
  have he_mono : StrictMono e :=
    (Fin.strictMono_succAbove u₀).comp (Fin.strictMono_succAbove k)
  have he_mem : ∀ i : Fin 7, e i ∈ Y := by
    intro i
    simp only [Y, hU_eq, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    refine ⟨Fin.succAbove_ne u₀ _, ?_⟩
    rw [← hk]
    exact fun h => Fin.succAbove_ne k i (Fin.succAbove_right_injective h)
  let p₀ : Fin 3 → Fin 9 × Fin 9 := ![(e 0, e 1), (e 2, e 3), (e 4, e 5)]
  have hp₀ : IsMatchingIn Y p₀ := by
    refine ⟨fun t => ?_, fun t₁ t₂ ht => ?_⟩
    · fin_cases t
      · exact ⟨he_mem 0, he_mem 1, ne_of_lt (he_mono (by decide))⟩
      · exact ⟨he_mem 2, he_mem 3, ne_of_lt (he_mono (by decide))⟩
      · exact ⟨he_mem 4, he_mem 5, ne_of_lt (he_mono (by decide))⟩
    · fin_cases t₁ <;> fin_cases t₂ <;> simp at ht ⊢
      all_goals
        refine ⟨he_mono.injective.ne (by decide), he_mono.injective.ne (by decide),
          he_mono.injective.ne (by decide), he_mono.injective.ne (by decide)⟩
  have hmatch0 : matchingSum fU p₀ = 0 := by
    -- Express `fU {c₀, c₁, c₂}` for `c₀ < c₁ < c₂` as `glynnFUTriple u₀ u₁ c₀ c₁ c₂`.
    have hfU_triple : ∀ {c₀ c₁ c₂ : Fin 9}, c₀ < c₁ → c₁ < c₂ →
        fU ({c₀, c₁, c₂} : Finset (Fin 9)) = glynnFUTriple u₀ u₁ c₀ c₁ c₂ := by
      intro c₀ c₁ c₂ h01 h12
      simp only [fU, hU_eq, Finset.prod_pair (ne_of_lt hu01), glynnY_triple h01 h12,
        detRow_glynnProjArcF9_triple u₀ h01 h12, detRow_glynnProjArcF9_triple u₁ h01 h12,
        glynnFUTriple, mul_assoc]
    -- Expand the sum over `σ : Fin 3 → Bool` into the 8 Boolean triples.
    let eBool : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
      { toFun := fun b => ![b.1, b.2.1, b.2.2]
        invFun := fun σ => (σ 0, σ 1, σ 2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun σ => by funext t; fin_cases t <;> rfl }
    unfold matchingSum
    rw [← Equiv.sum_comp eBool]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have htr : ∀ (b0 b1 b2 : Bool),
        matchingTransversal p₀ (eBool (b0, b1, b2)) =
          {if b0 then e 1 else e 0, if b1 then e 3 else e 2, if b2 then e 5 else e 4} := by
      intro b0 b1 b2
      ext x
      simp only [matchingTransversal, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨t, rfl⟩
        fin_cases t
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    have hsign : ∀ (b0 b1 b2 : Bool),
        matchingSign (K := F9) (eBool (b0, b1, b2)) =
          (if b0 then (-1 : F9) else 1) * (if b1 then (-1 : F9) else 1) *
            (if b2 then (-1 : F9) else 1) := by
      intro b0 b1 b2
      cases b0 <;> cases b1 <;> cases b2 <;> decide
    simp only [htr, hsign, ↓reduceIte, Bool.false_eq_true]
    rw [hfU_triple (he_mono (by decide)) (he_mono (by decide)),
      hfU_triple (he_mono (by decide)) (he_mono (by decide)),
      hfU_triple (he_mono (by decide)) (he_mono (by decide)),
      hfU_triple (he_mono (by decide)) (he_mono (by decide)),
      hfU_triple (he_mono (by decide)) (he_mono (by decide)),
      hfU_triple (he_mono (by decide)) (he_mono (by decide)),
      hfU_triple (he_mono (by decide)) (he_mono (by decide)),
      hfU_triple (he_mono (by decide)) (he_mono (by decide))]
    have hcanon : glynnCanonMatchSum u₀ u₁ e = 0 := by
      simpa [e, hk] using glynnCanonMatchSum_eq_zero u₀ k hu0k
    unfold glynnCanonMatchSum at hcanon
    linear_combination hcanon
  have hall := char_three_matching_zero_of_one hYcard hbdry hp₀ hmatch0 p hp
  simpa [matchingSum, fU, mul_assoc] using hall

/-- Explicit 2-subset `U₀ = {0, 1}` and 5-subset `A₀ = {2, 3, 4, 5, 6}` witnessing that
`f_{U₀}` for `glynnProjArcF9` has nonzero 5-set weight and is NOT a 2-coboundary. -/
def glynnWitnessU : Finset (Fin 9) := {0, 1}
def glynnWitnessA : Finset (Fin 9) := {2, 3, 4, 5, 6}

theorem glynnWitnessU_card : glynnWitnessU.card = 2 := by decide
theorem glynnWitnessA_card : glynnWitnessA.card = 5 := by decide
theorem glynnWitness_disjoint : Disjoint glynnWitnessA glynnWitnessU := by decide

/-- On `U₀ = {0, 1}` and `A₀ = {2, 3, 4, 5, 6}`, `fiveSetWeight A₀ f_{U₀} = ⟨1, 2⟩ ≠ 0`. -/
theorem glynnProjArcF9_fiveSetWeight_ne_zero :
    fiveSetWeight glynnWitnessA
      (fun C => glynnY C * ∏ u ∈ glynnWitnessU, detRow glynnProjArcF9 u C) ≠ 0 := by
  let L : Fin 10 → Finset (Fin 9) :=
    ![{2, 3, 4}, {2, 3, 5}, {2, 3, 6}, {2, 4, 5}, {2, 4, 6},
      {2, 5, 6}, {3, 4, 5}, {3, 4, 6}, {3, 5, 6}, {4, 5, 6}]
  have hpow3 : glynnWitnessA.powersetCard 3 = Finset.univ.image L := by
    decide
  have hLinj : ∀ a ∈ (Finset.univ : Finset (Fin 10)), ∀ b ∈ (Finset.univ : Finset (Fin 10)),
      L a = L b → a = b := by
    decide
  have hpair : ∀ C : Finset (Fin 9),
      ∏ u ∈ glynnWitnessU, detRow glynnProjArcF9 u C =
        detRow glynnProjArcF9 0 C * detRow glynnProjArcF9 1 C := fun C =>
    Finset.prod_pair (by decide : (0 : Fin 9) ≠ 1)
  have hval : ∀ {c₀ c₁ c₂ : Fin 9}, c₀ < c₁ → c₁ < c₂ →
      glynnY ({c₀, c₁, c₂} : Finset (Fin 9)) *
        ∏ u ∈ glynnWitnessU, detRow glynnProjArcF9 u {c₀, c₁, c₂} =
      glynnFUTriple 0 1 c₀ c₁ c₂ := by
    intro c₀ c₁ c₂ h01 h12
    rw [hpair, glynnY_triple h01 h12, detRow_glynnProjArcF9_triple 0 h01 h12,
      detRow_glynnProjArcF9_triple 1 h01 h12, glynnFUTriple, mul_assoc]
  unfold fiveSetWeight
  rw [hpow3, Finset.sum_image hLinj]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, L,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [hval (by decide) (by decide), hval (by decide) (by decide),
    hval (by decide) (by decide), hval (by decide) (by decide),
    hval (by decide) (by decide), hval (by decide) (by decide),
    hval (by decide) (by decide), hval (by decide) (by decide),
    hval (by decide) (by decide), hval (by decide) (by decide)]
  decide

end ProjectedGlynnArc

section MainRefutationTheorems

/-- **Unconditional Refutation of `D_3^{(2)}(9)` Rigidity over Characteristic-3 Fields Containing
`√(-1)`**:
for EVERY field `K` of characteristic `3` with `∃ i : K, i ^ 2 + 1 = 0`, there exist a 9-arc
`v : Fin 9 → Fin 4 → K` in `PG(3, K)` and an all-nonzero vector `y : Finset (Fin 9) → K` such that:
1. `IsArc v`,
2. `¬ LiesOnNRC v` (not on any twisted cubic / NRC),
3. `∀ C, C.card = 3 → y C ≠ 0`,
4. `InChowdhuryLeftKernel v 2 y` (`y ∈ ker M_v^{↑2}`),
5. `InFanKernelD v 2 y` (`y ∈ ker D_3^{(2)}(v)`),
6. `∃ U A`, `U.card = 2 ∧ A.card = 5 ∧ Disjoint A U` such that
   `fiveSetWeight A f_U ≠ 0` and hence `f_U` is NOT a 2-coboundary on `A`. -/
theorem glynn_refutes_fan_D32_rigidity {K : Type*} [Field K] [CharP K 3]
    (hsqrt : ∃ i : K, i ^ 2 + 1 = 0) :
    ∃ (v : Fin 9 → Fin 4 → K) (y : Finset (Fin 9) → K),
      IsArc v ∧
      ¬ LiesOnNRC v ∧
      (∀ C : Finset (Fin 9), C.card = 3 → y C ≠ 0) ∧
      InChowdhuryLeftKernel v 2 y ∧
      InFanKernelD v 2 y ∧
      ∃ (U A : Finset (Fin 9)), U.card = 2 ∧ A.card = 5 ∧ Disjoint A U ∧
        fiveSetWeight A (fun C => y C * ∏ u ∈ U, detRow v u C) ≠ 0 ∧
        ¬ ∃ g : Finset (Fin 9) → K,
          ∀ T ∈ A.powersetCard 3, coboundary2 g T = y T * ∏ u ∈ U, detRow v u T := by
  obtain ⟨i, hi⟩ := hsqrt
  let φ : F9 →+* K := F9.embedF9 i hi
  let v : Fin 9 → Fin 4 → K := fun t c => φ (glynnProjArcF9 t c)
  let y : Finset (Fin 9) → K := fun C => φ (glynnY C)
  have hw_ne : fiveSetWeight glynnWitnessA (fun C => y C * ∏ u ∈ glynnWitnessU, detRow v u C) ≠ 0 := by
    have hfun : (fun C => y C * ∏ u ∈ glynnWitnessU, detRow v u C) =
        fun C => φ (glynnY C * ∏ u ∈ glynnWitnessU, detRow glynnProjArcF9 u C) := by
      funext C
      simp only [y, v, map_mul, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun u _ => detRow_map φ glynnProjArcF9 u C
    rw [hfun, fiveSetWeight_map]
    exact (map_ne_zero φ).mpr glynnProjArcF9_fiveSetWeight_ne_zero
  refine ⟨v, y,
    isArc_map φ glynnProjArcF9_isArc,
    (liesOnNRC_map_iff (by omega) (by omega) φ glynnProjArcF9_isArc).not.mpr
      glynnProjArcF9_not_liesOnNRC,
    fun C hC => (map_ne_zero φ).mpr (glynnY_ne_zero C hC),
    inChowdhuryLeftKernel_map φ glynnProjArcF9_inChowdhury,
    inFanKernelD_map φ glynnProjArcF9_inFanKernelD,
    glynnWitnessU, glynnWitnessA, glynnWitnessU_card, glynnWitnessA_card, glynnWitness_disjoint,
    hw_ne, ?_⟩
  rintro ⟨g, hg⟩
  have h0 : fiveSetWeight glynnWitnessA (coboundary2 g) = 0 :=
    fiveSetWeight_coboundary2_eq_zero glynnWitnessA_card g
  have heq : fiveSetWeight glynnWitnessA (coboundary2 g) =
      fiveSetWeight glynnWitnessA (fun C => y C * ∏ u ∈ glynnWitnessU, detRow v u C) :=
    Finset.sum_congr rfl fun T hT => hg T hT
  rw [heq] at h0
  exact hw_ne h0

/-- **Unconditional Refutation over Every Even-Degree Characteristic-3 Finite Field
`GF(3^{2m})` (`m ≥ 1`)**, including `GF(9)` and the first open odd-characteristic MDS field
`GF(81)`. -/
theorem glynn_refutes_fan_D32_rigidity_galoisField (m : ℕ) (hm : 0 < m) :
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ (v : Fin 9 → Fin 4 → GaloisField 3 (2 * m))
      (y : Finset (Fin 9) → GaloisField 3 (2 * m)),
      IsArc v ∧
      ¬ LiesOnNRC v ∧
      (∀ C : Finset (Fin 9), C.card = 3 → y C ≠ 0) ∧
      InChowdhuryLeftKernel v 2 y ∧
      InFanKernelD v 2 y ∧
      ∃ (U A : Finset (Fin 9)), U.card = 2 ∧ A.card = 5 ∧ Disjoint A U ∧
        fiveSetWeight A (fun C => y C * ∏ u ∈ U, detRow v u C) ≠ 0 ∧
        ¬ ∃ g : Finset (Fin 9) → GaloisField 3 (2 * m),
          ∀ T ∈ A.powersetCard 3, coboundary2 g T = y T * ∏ u ∈ U, detRow v u T := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact glynn_refutes_fan_D32_rigidity (exists_sqrt_neg_one_galoisField_three_two_mul m hm)

/-- Explicit corollary over `GF(9) = GaloisField 3 2`. -/
theorem glynn_refutes_fan_D32_rigidity_GF9 :
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ (v : Fin 9 → Fin 4 → GaloisField 3 2) (y : Finset (Fin 9) → GaloisField 3 2),
      IsArc v ∧ ¬ LiesOnNRC v ∧ (∀ C : Finset (Fin 9), C.card = 3 → y C ≠ 0) ∧
      InChowdhuryLeftKernel v 2 y ∧ InFanKernelD v 2 y := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨v, y, h1, h2, h3, h4, h5, _⟩ := glynn_refutes_fan_D32_rigidity_galoisField 1 (by omega)
  exact ⟨v, y, h1, h2, h3, h4, h5⟩

/-- Explicit corollary over `GF(81) = GaloisField 3 4` (the smallest open odd-characteristic
MDS field in characteristic 3). -/
theorem glynn_refutes_fan_D32_rigidity_GF81 :
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ (v : Fin 9 → Fin 4 → GaloisField 3 4) (y : Finset (Fin 9) → GaloisField 3 4),
      IsArc v ∧ ¬ LiesOnNRC v ∧ (∀ C : Finset (Fin 9), C.card = 3 → y C ≠ 0) ∧
      InChowdhuryLeftKernel v 2 y ∧ InFanKernelD v 2 y := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨v, y, h1, h2, h3, h4, h5, _⟩ := glynn_refutes_fan_D32_rigidity_galoisField 2 (by omega)
  exact ⟨v, y, h1, h2, h3, h4, h5⟩

end MainRefutationTheorems

end TruthMines.FanSubfieldObstruction
