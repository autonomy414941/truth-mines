import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Definitions for the Metacyclic Group `C_{p^2} ⋊ C_p` and Its Integer Group Determinants

For a prime `p`, we construct the nonabelian metacyclic group `MetacyclicGroup p` of order `p^3`
and exponent `p^2`, presented by `⟨x, y | x^(p^2) = y^p = 1, y x y⁻¹ = x^(1 + p)⟩`, together with
its integral group matrix, integer group determinant, abelianization coefficients, augmentation,
and the constant term `thetaVal` of the `p`-th power in `ℤ[C_p × C_p]`.
-/

set_option autoImplicit false

namespace MetacyclicGroupDeterminants

open scoped BigOperators

/-- The nonabelian metacyclic group `C_{p^2} ⋊ C_p` of order `p^3` and exponent `p^2`,
represented by pairs `(a, b) ∈ ZMod (p^2) × ZMod p` with twisted multiplication
`(a, b) * (c, d) = (a + (1 + p)^b * c, b + d)`. -/
@[ext]
structure MetacyclicGroup (p : ℕ) where
  fst : ZMod (p ^ 2)
  snd : ZMod p
  deriving DecidableEq

namespace MetacyclicGroup

/-- Underlying equivalence with the product `ZMod (p^2) × ZMod p`. -/
def toProdEquiv (p : ℕ) : MetacyclicGroup p ≃ ZMod (p ^ 2) × ZMod p where
  toFun g := (g.fst, g.snd)
  invFun pair := ⟨pair.1, pair.2⟩
  left_inv g := by cases g; rfl
  right_inv pair := by cases pair; rfl

instance instFintype (p : ℕ) [NeZero p] : Fintype (MetacyclicGroup p) :=
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
  Fintype.ofEquiv (ZMod (p ^ 2) × ZMod p) (toProdEquiv p).symm

theorem card_eq (p : ℕ) [NeZero p] : Fintype.card (MetacyclicGroup p) = p ^ 3 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
  rw [Fintype.card_congr (toProdEquiv p), Fintype.card_prod, ZMod.card, ZMod.card]
  ring

/-- The twisting factor `(1 + p)^n` in `ZMod (p^2)` simplifies to `1 + n * p`. -/
theorem one_add_p_pow (p n : ℕ) :
    (1 + (p : ZMod (p ^ 2))) ^ n = 1 + (n : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
  induction n with
  | zero => simp
  | succ k ih =>
      have hpSq : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
        have hcast : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
        simpa [pow_two, Nat.cast_mul] using hcast
      rw [pow_succ (1 + (p : ZMod (p ^ 2))) k, ih]
      push_cast
      calc
        (1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (1 + (p : ZMod (p ^ 2)))
            = 1 + ((k : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2)) +
              (k : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by ring
        _ = 1 + ((k : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2)) := by rw [hpSq, mul_zero, add_zero]

/-- `(1 + p)^p = 1` in `ZMod (p^2)`. -/
theorem one_add_p_pow_prime (p : ℕ) :
    (1 + (p : ZMod (p ^ 2))) ^ p = 1 := by
  rw [one_add_p_pow]
  have hpSq : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    have hcast : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
    simpa [pow_two, Nat.cast_mul] using hcast
  rw [hpSq, add_zero]

/-- The automorphism factor `twist p b = (1 + p)^(b.val)` in `ZMod (p^2)`. -/
def twist (p : ℕ) (b : ZMod p) : ZMod (p ^ 2) :=
  (1 + (p : ZMod (p ^ 2))) ^ b.val

theorem twist_eq (p : ℕ) (b : ZMod p) :
    twist p b = 1 + (b.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) :=
  one_add_p_pow p b.val

theorem twist_zero (p : ℕ) : twist p 0 = 1 := by
  simp [twist]

theorem twist_add (p : ℕ) [NeZero p] (b d : ZMod p) :
    twist p (b + d) = twist p b * twist p d := by
  unfold twist
  rw [← pow_add, ZMod.val_add]
  have hmod : (b.val + d.val) % p + p * ((b.val + d.val) / p) = b.val + d.val :=
    Nat.mod_add_div (b.val + d.val) p
  conv_rhs => rw [← hmod, pow_add, pow_mul, one_add_p_pow_prime, one_pow, mul_one]

theorem twist_neg_mul (p : ℕ) [NeZero p] (b : ZMod p) :
    twist p (-b) * twist p b = 1 := by
  rw [← twist_add, neg_add_cancel, twist_zero]

theorem twist_mul_neg (p : ℕ) [NeZero p] (b : ZMod p) :
    twist p b * twist p (-b) = 1 := by
  rw [← twist_add, add_neg_cancel, twist_zero]

instance instOne (p : ℕ) : One (MetacyclicGroup p) := ⟨⟨0, 0⟩⟩

instance instMul (p : ℕ) : Mul (MetacyclicGroup p) :=
  ⟨fun left right => ⟨left.fst + twist p left.snd * right.fst, left.snd + right.snd⟩⟩

instance instInv (p : ℕ) : Inv (MetacyclicGroup p) :=
  ⟨fun elem => ⟨-(twist p (-elem.snd) * elem.fst), -elem.snd⟩⟩

@[simp] theorem one_fst (p : ℕ) : (1 : MetacyclicGroup p).fst = 0 := rfl
@[simp] theorem one_snd (p : ℕ) : (1 : MetacyclicGroup p).snd = 0 := rfl

@[simp] theorem mul_fst (p : ℕ) (left right : MetacyclicGroup p) :
    (left * right).fst = left.fst + twist p left.snd * right.fst := rfl

@[simp] theorem mul_snd (p : ℕ) (left right : MetacyclicGroup p) :
    (left * right).snd = left.snd + right.snd := rfl

@[simp] theorem inv_fst (p : ℕ) (elem : MetacyclicGroup p) :
    elem⁻¹.fst = -(twist p (-elem.snd) * elem.fst) := rfl

@[simp] theorem inv_snd (p : ℕ) (elem : MetacyclicGroup p) :
    elem⁻¹.snd = -elem.snd := rfl

instance instGroup (p : ℕ) [NeZero p] : Group (MetacyclicGroup p) where
  mul_assoc left mid right := by
    ext
    · simp only [mul_fst, mul_snd, twist_add]
      ring
    · simp [add_assoc]
  one_mul elem := by
    ext
    · simp [twist_zero]
    · simp
  mul_one elem := by
    ext
    · simp
    · simp
  inv_mul_cancel elem := by
    ext
    · simp
    · simp

/-- Explicit formula for `left * right⁻¹`. -/
theorem mul_inv_eq (p : ℕ) [NeZero p] (left right : MetacyclicGroup p) :
    left * right⁻¹ =
      ⟨left.fst - twist p (left.snd - right.snd) * right.fst, left.snd - right.snd⟩ := by
  ext
  · simp only [mul_fst, inv_fst, sub_eq_add_neg, twist_add]
    ring
  · simp [sub_eq_add_neg]

/-- The generator `x = (1, 0)` of order `p^2`. -/
def genX (p : ℕ) : MetacyclicGroup p := ⟨1, 0⟩

/-- The generator `y = (0, 1)` of order `p`. -/
def genY (p : ℕ) : MetacyclicGroup p := ⟨0, 1⟩

theorem genX_pow (p : ℕ) [NeZero p] (n : ℕ) :
    (genX p) ^ n = ⟨(n : ZMod (p ^ 2)), 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ k ih =>
      rw [pow_succ, ih]
      ext
      · simp [genX, twist_zero]
      · simp [genX]

theorem genY_pow (p : ℕ) [NeZero p] (n : ℕ) :
    (genY p) ^ n = ⟨0, (n : ZMod p)⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ k ih =>
      rw [pow_succ, ih]
      ext
      · simp [genY]
      · simp [genY]

theorem genX_pow_mul_genY_pow (p : ℕ) [NeZero p] (a b : ℕ) :
    (genX p) ^ a * (genY p) ^ b = ⟨(a : ZMod (p ^ 2)), (b : ZMod p)⟩ := by
  rw [genX_pow, genY_pow]
  ext
  · simp [twist_zero]
  · simp

theorem genY_mul_genX_mul_genY_inv (p : ℕ) [Fact p.Prime] :
    genY p * genX p * (genY p)⁻¹ = (genX p) ^ (1 + p) := by
  have hgt : 1 < p := (Fact.out : p.Prime).one_lt
  have hval : (1 : ZMod p).val = 1 := by
    have : Fact (1 < p) := ⟨hgt⟩
    exact ZMod.val_one p
  rw [genX_pow]
  ext
  · simp only [mul_fst, inv_fst, mul_snd, genX, genY, twist, hval, pow_one]
    push_cast
    ring
  · simp [genX, genY]

theorem orderOf_genX (p : ℕ) [Fact p.Prime] : orderOf (genX p) = p ^ 2 := by
  have hpPos : 0 < p ^ 2 := pow_pos (Fact.out : p.Prime).pos 2
  rw [orderOf_eq_iff hpPos]
  refine ⟨?_, fun m hmLt hmPos => ?_⟩
  · rw [genX_pow]
    ext
    · exact ZMod.natCast_self (p ^ 2)
    · rfl
  · intro heq
    have hfst : (m : ZMod (p ^ 2)) = 0 := by
      have := congrArg MetacyclicGroup.fst heq
      simpa [genX_pow] using this
    have hdvd : p ^ 2 ∣ m := (ZMod.natCast_eq_zero_iff m (p ^ 2)).1 hfst
    exact absurd (Nat.le_of_dvd hmPos hdvd) (not_le_of_gt hmLt)

theorem orderOf_genY (p : ℕ) [Fact p.Prime] : orderOf (genY p) = p := by
  have hpPos : 0 < p := (Fact.out : p.Prime).pos
  rw [orderOf_eq_iff hpPos]
  refine ⟨?_, fun m hmLt hmPos => ?_⟩
  · rw [genY_pow]
    ext
    · rfl
    · exact ZMod.natCast_self p
  · intro heq
    have hsnd : (m : ZMod p) = 0 := by
      have := congrArg MetacyclicGroup.snd heq
      simpa [genY_pow] using this
    have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).1 hsnd
    exact absurd (Nat.le_of_dvd hmPos hdvd) (not_le_of_gt hmLt)

/-- Decomposition of `ZMod (p^2)` into digits `i + p * t` with `i, t : ZMod p`. -/
def zmodSqEquiv (p : ℕ) [NeZero p] : ZMod p × ZMod p ≃ ZMod (p ^ 2) where
  toFun pair := (pair.1.val : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (pair.2.val : ZMod (p ^ 2))
  invFun a := ((a.val % p : ℕ), (a.val / p : ℕ))
  left_inv pair := by
    have hpPos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    have hfstLt : pair.1.val < p := pair.1.val_lt
    have hsndLt : pair.2.val < p := pair.2.val_lt
    have hbound : pair.1.val + p * pair.2.val < p ^ 2 := by
      calc
        pair.1.val + p * pair.2.val < p + p * pair.2.val := Nat.add_lt_add_right hfstLt _
        _ = p * (pair.2.val + 1) := by ring
        _ ≤ p * p := Nat.mul_le_mul_left p hsndLt
        _ = p ^ 2 := (pow_two p).symm
    have hval :
        ((pair.1.val : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (pair.2.val : ZMod (p ^ 2))).val =
          pair.1.val + p * pair.2.val := by
      have hcast :
          (pair.1.val : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (pair.2.val : ZMod (p ^ 2)) =
            ((pair.1.val + p * pair.2.val : ℕ) : ZMod (p ^ 2)) := by
        push_cast; rfl
      rw [hcast, ZMod.val_natCast_of_lt hbound]
    ext
    · simp only [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hfstLt, ZMod.natCast_zmod_val]
    · simp only [hval, Nat.add_mul_div_left _ _ hpPos, Nat.div_eq_of_lt hfstLt, zero_add,
        ZMod.natCast_zmod_val]
  right_inv a := by
    have hpPos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    have hdivLt : a.val / p < p := by
      have haLt : a.val < p * p := by simpa [pow_two] using a.val_lt
      exact Nat.div_lt_of_lt_mul haLt
    have hmodVal : ((a.val % p : ℕ) : ZMod p).val = a.val % p :=
      ZMod.val_natCast_of_lt (Nat.mod_lt a.val hpPos)
    have hdivVal : ((a.val / p : ℕ) : ZMod p).val = a.val / p :=
      ZMod.val_natCast_of_lt hdivLt
    dsimp only
    rw [hmodVal, hdivVal]
    have hrecomp : ((a.val % p + p * (a.val / p) : ℕ) : ZMod (p ^ 2)) = a := by
      rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
    simpa [Nat.cast_add, Nat.cast_mul] using hrecomp

theorem zmodSqEquiv_val (p : ℕ) [NeZero p] (i t : ZMod p) :
    (zmodSqEquiv p (i, t)).val = i.val + p * t.val := by
  have hfstLt : i.val < p := i.val_lt
  have hsndLt : t.val < p := t.val_lt
  have hbound : i.val + p * t.val < p ^ 2 := by
    calc
      i.val + p * t.val < p + p * t.val := Nat.add_lt_add_right hfstLt _
      _ = p * (t.val + 1) := by ring
      _ ≤ p * p := Nat.mul_le_mul_left p hsndLt
      _ = p ^ 2 := (pow_two p).symm
  change ((i.val : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (t.val : ZMod (p ^ 2))).val = _
  have hcast :
      (i.val : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (t.val : ZMod (p ^ 2)) =
        ((i.val + p * t.val : ℕ) : ZMod (p ^ 2)) := by
    push_cast; rfl
  rw [hcast, ZMod.val_natCast_of_lt hbound]

end MetacyclicGroup

/-- The integral group matrix `(F (g * h⁻¹))_{g, h}` of `F : MetacyclicGroup p → ℤ`. -/
def groupMatrix {p : ℕ} [NeZero p] (F : MetacyclicGroup p → ℤ) :
    Matrix (MetacyclicGroup p) (MetacyclicGroup p) ℤ :=
  fun row col => F (row * col⁻¹)

/-- The integer group determinant `D_{G_p}(F) = det (F (g * h⁻¹))`. -/
def groupDet {p : ℕ} [NeZero p] (F : MetacyclicGroup p → ℤ) : ℤ :=
  Matrix.det (groupMatrix F)

/-- Predicate asserting that `m ∈ ℤ` occurs as an integer group determinant of `G_p`. -/
def IsGroupDeterminant (p : ℕ) [Fact p.Prime] (m : ℤ) : Prop :=
  ∃ F : MetacyclicGroup p → ℤ, groupDet F = m

/-- Coefficient of `X^i Y^j` in the abelianized group ring element `f ∈ ℤ[C_p × C_p]`. -/
def abelianSum {p : ℕ} [NeZero p] (F : MetacyclicGroup p → ℤ) (i j : ZMod p) : ℤ :=
  ∑ t : ZMod p, F ⟨MetacyclicGroup.zmodSqEquiv p (i, t), j⟩

/-- Augmentation `∑ g, F g` of `F ∈ ℤ[G_p]`. -/
def aug {p : ℕ} [NeZero p] (F : MetacyclicGroup p → ℤ) : ℤ :=
  ∑ g : MetacyclicGroup p, F g

theorem aug_eq_sum_abelianSum {p : ℕ} [NeZero p] (F : MetacyclicGroup p → ℤ) :
    aug F = ∑ i : ZMod p, ∑ j : ZMod p, abelianSum F i j := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
  unfold aug abelianSum
  rw [← (MetacyclicGroup.toProdEquiv p).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  rw [← (MetacyclicGroup.zmodSqEquiv p).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [MetacyclicGroup.toProdEquiv, Equiv.coe_fn_symm_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

/-- Constant term `[1](f^p)` of the `p`-th power of the abelianized element `f ∈ ℤ[C_p × C_p]`. -/
def thetaVal {p : ℕ} [NeZero p] (F : MetacyclicGroup p → ℤ) : ℤ :=
  ∑ seq : ZMod p → ZMod p × ZMod p,
    if (∑ idx : ZMod p, (seq idx).1 = 0 ∧ ∑ idx : ZMod p, (seq idx).2 = 0) then
      ∏ idx : ZMod p, abelianSum F (seq idx).1 (seq idx).2
    else
      0

end MetacyclicGroupDeterminants
