module

public import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Explicit Group Models for the Group-Theoretical Gauss Function

Defines the explicit group structures appearing in the classification statements for the
group-theoretical Gauss function `f(G) = (1 / |G|) ∑_{H ≤ G} |Aut(H)|`:
* `ModularPGroup p n` (`M_{p^n}`),
* `SemidihedralGroup n` (`SD_{2^n}`),
* `CoprimeMetacyclic u v r` (`ℤ/uℤ ⋊_r ℤ/vℤ`) and the canonical order-`4` unit
  `zmodFiveUnitTwo : (ZMod 5)ˣ`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.GaussGroupFunction

private theorem pow_mul_pred_pred {p n : ℕ} (hn : 2 ≤ n) : p * p ^ (n - 2) = p ^ (n - 1) := by
  rw [← pow_succ']
  congr 1
  omega

/-- The modular `p`-group `M_{p^n}` of order `p^n` (`p` prime, `n ≥ 3`, with `n ≥ 4` if `p = 2`),
represented on `ZMod (p^(n-1)) × ZMod p` with `y x y⁻¹ = x^(1 + p^(n-2))`.
For degenerate parameters (`n < 3` or `p = 0`), the twist defaults to `1` so the `Group` instance
holds unconditionally. -/
@[ext]
structure ModularPGroup (p n : ℕ) where
  fst : ZMod (p ^ (n - 1))
  snd : ZMod p
  deriving DecidableEq

/-- The twisting multiplier `1 + b * p^(n-2)` in `ZMod (p^(n-1))`. -/
def modTwist (p n : ℕ) (b : ZMod p) : ZMod (p ^ (n - 1)) :=
  if 3 ≤ n ∧ 0 < p then
    1 + (b.val : ZMod (p ^ (n - 1))) * ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))
  else 1

private theorem modTwist_zero (p n : ℕ) : modTwist p n 0 = 1 := by
  unfold modTwist
  split_ifs <;> simp

private theorem pow_pred_pred_sq_eq_zero {p n : ℕ} (hn : 3 ≤ n) :
    (((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) * ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) = 0 := by
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← pow_add]
  exact Nat.pow_dvd_pow p (by omega)

private theorem zmod_val_mul_pow_pred_pred {p n : ℕ} (hn : 3 ≤ n) (hp : 0 < p) (b₁ b₂ : ZMod p) :
    (((b₁ + b₂).val : ZMod (p ^ (n - 1))) * ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) =
      ((b₁.val : ZMod (p ^ (n - 1))) + (b₂.val : ZMod (p ^ (n - 1)))) *
        ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) := by
  have : NeZero p := ⟨hp.ne'⟩
  rw [ZMod.val_add, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  have hdiv : (b₁.val + b₂.val) % p + p * ((b₁.val + b₂.val) / p) = b₁.val + b₂.val :=
    Nat.mod_add_div _ p
  have hmul : p * p ^ (n - 2) = p ^ (n - 1) := pow_mul_pred_pred (by omega)
  rw [Nat.ModEq]
  calc
    ((b₁.val + b₂.val) % p * p ^ (n - 2)) % p ^ (n - 1)
      = ((b₁.val + b₂.val) % p * p ^ (n - 2) +
          p ^ (n - 1) * ((b₁.val + b₂.val) / p)) % p ^ (n - 1) := by
        rw [Nat.add_mul_mod_self_left]
    _ = (((b₁.val + b₂.val) % p + p * ((b₁.val + b₂.val) / p)) * p ^ (n - 2)) % p ^ (n - 1) := by
        congr 1; rw [← hmul]; ring
    _ = ((b₁.val + b₂.val) * p ^ (n - 2)) % p ^ (n - 1) := by rw [hdiv]

private theorem modTwist_add (p n : ℕ) (b₁ b₂ : ZMod p) :
    modTwist p n (b₁ + b₂) = modTwist p n b₁ * modTwist p n b₂ := by
  unfold modTwist
  split_ifs with h
  · have hsq := pow_pred_pred_sq_eq_zero (p := p) h.1
    have hval := zmod_val_mul_pow_pred_pred h.1 h.2 b₁ b₂
    rw [hval]
    have hcalc : (1 + (b₁.val : ZMod (p ^ (n - 1))) * ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) *
        (1 + (b₂.val : ZMod (p ^ (n - 1))) * ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) =
        1 + ((b₁.val : ZMod (p ^ (n - 1))) + (b₂.val : ZMod (p ^ (n - 1)))) *
          ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) +
        (b₁.val : ZMod (p ^ (n - 1))) * (b₂.val : ZMod (p ^ (n - 1))) *
          (((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) *
            ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) := by ring
    rw [hcalc, hsq, mul_zero, add_zero]
  · simp

instance (p n : ℕ) : Group (ModularPGroup p n) where
  one := ⟨0, 0⟩
  mul g₁ g₂ := ⟨g₁.fst + g₂.fst * modTwist p n g₁.snd, g₁.snd + g₂.snd⟩
  inv g := ⟨-(g.fst * modTwist p n (-g.snd)), -g.snd⟩
  mul_assoc g₁ g₂ g₃ := by
    apply ModularPGroup.ext
    · change (g₁.fst + g₂.fst * modTwist p n g₁.snd) +
          g₃.fst * modTwist p n (g₁.snd + g₂.snd) =
        g₁.fst + (g₂.fst + g₃.fst * modTwist p n g₂.snd) * modTwist p n g₁.snd
      rw [modTwist_add]
      ring
    · exact add_assoc g₁.snd g₂.snd g₃.snd
  one_mul g := by
    apply ModularPGroup.ext
    · change 0 + g.fst * modTwist p n 0 = g.fst
      rw [modTwist_zero]; ring
    · exact zero_add g.snd
  mul_one g := by
    apply ModularPGroup.ext
    · change g.fst + 0 * modTwist p n g.snd = g.fst
      ring
    · exact add_zero g.snd
  inv_mul_cancel g := by
    apply ModularPGroup.ext
    · change -(g.fst * modTwist p n (-g.snd)) + g.fst * modTwist p n (-g.snd) = 0
      ring
    · exact neg_add_cancel g.snd

/-- The semidihedral `2`-group `SD_{2^n}` of order `2^n` (`n ≥ 4`), represented on
`ZMod (2^(n-1)) × ZMod 2` with `y x y⁻¹ = x^(2^(n-2) - 1)`.
For `n < 4`, the twist defaults to `1` so the `Group` instance holds unconditionally. -/
@[ext]
structure SemidihedralGroup (n : ℕ) where
  fst : ZMod (2 ^ (n - 1))
  snd : ZMod 2
  deriving DecidableEq

/-- The twisting multiplier `sdTwist n b ∈ ZMod (2^(n-1))`: `1` if `b = 0`, and
`2^(n-2) - 1` if `b = 1` and `n ≥ 4`. -/
def sdTwist (n : ℕ) (b : ZMod 2) : ZMod (2 ^ (n - 1)) :=
  if b = 0 then 1
  else if 4 ≤ n then ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) - 1
  else 1

private theorem sdTwist_zero (n : ℕ) : sdTwist n 0 = 1 := by
  simp [sdTwist]

private theorem sdTwist_sq {n : ℕ} (hn : 4 ≤ n) :
    (((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) - 1) *
      (((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) - 1) = 1 := by
  have hsq : ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) *
      ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← pow_add]
    exact Nat.pow_dvd_pow 2 (by omega)
  have h2 : (2 : ZMod (2 ^ (n - 1))) * ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) = 0 := by
    have h : 2 * 2 ^ (n - 2) = 2 ^ (n - 1) := pow_mul_pred_pred (by omega)
    have hcast : (2 : ZMod (2 ^ (n - 1))) * ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) =
        ((2 * 2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) := by push_cast; rfl
    rw [hcast, h, ZMod.natCast_self]
  calc (((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) - 1) *
        (((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) - 1)
      = ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) * ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) -
        (2 : ZMod (2 ^ (n - 1))) * ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) + 1 := by ring
    _ = 1 := by rw [hsq, h2]; ring

private theorem sdTwist_add (n : ℕ) (b₁ b₂ : ZMod 2) :
    sdTwist n (b₁ + b₂) = sdTwist n b₁ * sdTwist n b₂ := by
  fin_cases b₁ <;> fin_cases b₂
  · change sdTwist n 0 = sdTwist n 0 * sdTwist n 0
    rw [sdTwist_zero, mul_one]
  · change sdTwist n 1 = sdTwist n 0 * sdTwist n 1
    rw [sdTwist_zero, one_mul]
  · change sdTwist n 1 = sdTwist n 1 * sdTwist n 0
    rw [sdTwist_zero, mul_one]
  · change sdTwist n 0 = sdTwist n 1 * sdTwist n 1
    simp only [sdTwist, ↓reduceIte, one_ne_zero]
    split_ifs with hn
    · exact (sdTwist_sq hn).symm
    · simp

instance (n : ℕ) : Group (SemidihedralGroup n) where
  one := ⟨0, 0⟩
  mul g₁ g₂ := ⟨g₁.fst + g₂.fst * sdTwist n g₁.snd, g₁.snd + g₂.snd⟩
  inv g := ⟨-(g.fst * sdTwist n g.snd), g.snd⟩
  mul_assoc g₁ g₂ g₃ := by
    apply SemidihedralGroup.ext
    · change (g₁.fst + g₂.fst * sdTwist n g₁.snd) + g₃.fst * sdTwist n (g₁.snd + g₂.snd) =
        g₁.fst + (g₂.fst + g₃.fst * sdTwist n g₂.snd) * sdTwist n g₁.snd
      rw [sdTwist_add]
      ring
    · exact add_assoc g₁.snd g₂.snd g₃.snd
  one_mul g := by
    apply SemidihedralGroup.ext
    · change 0 + g.fst * sdTwist n 0 = g.fst
      rw [sdTwist_zero]; ring
    · exact zero_add g.snd
  mul_one g := by
    apply SemidihedralGroup.ext
    · change g.fst + 0 * sdTwist n g.snd = g.fst
      ring
    · exact add_zero g.snd
  inv_mul_cancel g := by
    apply SemidihedralGroup.ext
    · change -(g.fst * sdTwist n g.snd) + g.fst * sdTwist n g.snd = 0
      ring
    · change g.snd + g.snd = 0
      generalize g.snd = b
      fin_cases b <;> decide

/-- Explicit split metacyclic group model `ℤ/uℤ ⋊_r ℤ/vℤ` with conjugation action
`b · a = r ^ b · a` when `r ^ v = 1` and `0 < v`, and trivial action otherwise so that the
`Group` instance holds unconditionally. -/
@[ext]
structure CoprimeMetacyclic (u v : ℕ) (r : (ZMod u)ˣ) where
  fst : ZMod u
  snd : ZMod v
  deriving DecidableEq

/-- The twisting multiplier `r ^ b.val` in `(ZMod u)ˣ` when `r ^ v = 1` and `0 < v`, else `1`. -/
def metacyclicTwist (u v : ℕ) (r : (ZMod u)ˣ) (b : ZMod v) : (ZMod u)ˣ :=
  if r ^ v = 1 ∧ 0 < v then r ^ b.val else 1

private theorem pow_mod_of_pow_eq_one {G : Type*} [Group G] {x : G} {m : ℕ}
    (hxm : x ^ m = 1) (k : ℕ) : x ^ (k % m) = x ^ k := by
  have hdiv : k = k % m + m * (k / m) := by
    have := Nat.mod_add_div k m
    omega
  conv_rhs => rw [hdiv, pow_add, pow_mul, hxm, one_pow, mul_one]

private theorem metacyclicTwist_zero (u v : ℕ) (r : (ZMod u)ˣ) :
    metacyclicTwist u v r 0 = 1 := by
  unfold metacyclicTwist
  split_ifs <;> simp

private theorem metacyclicTwist_add (u v : ℕ) (r : (ZMod u)ˣ) (b₁ b₂ : ZMod v) :
    metacyclicTwist u v r (b₁ + b₂) =
      metacyclicTwist u v r b₁ * metacyclicTwist u v r b₂ := by
  unfold metacyclicTwist
  split_ifs with h
  · have : NeZero v := ⟨h.2.ne'⟩
    rw [ZMod.val_add, pow_mod_of_pow_eq_one h.1, pow_add]
  · simp

instance (u v : ℕ) (r : (ZMod u)ˣ) : Group (CoprimeMetacyclic u v r) where
  one := ⟨0, 0⟩
  mul g₁ g₂ := ⟨g₁.fst + (metacyclicTwist u v r g₁.snd : ZMod u) * g₂.fst, g₁.snd + g₂.snd⟩
  inv g := ⟨-((metacyclicTwist u v r (-g.snd) : ZMod u) * g.fst), -g.snd⟩
  mul_assoc g₁ g₂ g₃ := by
    apply CoprimeMetacyclic.ext
    · change (g₁.fst + (metacyclicTwist u v r g₁.snd : ZMod u) * g₂.fst) +
          (metacyclicTwist u v r (g₁.snd + g₂.snd) : ZMod u) * g₃.fst =
        g₁.fst + (metacyclicTwist u v r g₁.snd : ZMod u) *
          (g₂.fst + (metacyclicTwist u v r g₂.snd : ZMod u) * g₃.fst)
      rw [metacyclicTwist_add, Units.val_mul]
      ring
    · exact add_assoc g₁.snd g₂.snd g₃.snd
  one_mul g := by
    apply CoprimeMetacyclic.ext
    · change 0 + (metacyclicTwist u v r 0 : ZMod u) * g.fst = g.fst
      rw [metacyclicTwist_zero, Units.val_one]
      ring
    · exact zero_add g.snd
  mul_one g := by
    apply CoprimeMetacyclic.ext
    · change g.fst + (metacyclicTwist u v r g.snd : ZMod u) * 0 = g.fst
      ring
    · exact add_zero g.snd
  inv_mul_cancel g := by
    apply CoprimeMetacyclic.ext
    · change -((metacyclicTwist u v r (-g.snd) : ZMod u) * g.fst) +
          (metacyclicTwist u v r (-g.snd) : ZMod u) * g.fst = 0
      ring
    · exact neg_add_cancel g.snd

/-- Canonical unit `2 ∈ (ZMod 5)ˣ` of multiplicative order `4`. -/
def zmodFiveUnitTwo : (ZMod 5)ˣ :=
  Units.mkOfMulEqOne 2 3 (by decide)

end TruthMines.Results.GaussGroupFunction

end
