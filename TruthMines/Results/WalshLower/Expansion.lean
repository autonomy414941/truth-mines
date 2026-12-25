module

public import TruthMines.Results.WalshLower.Cycle

/-!
# Expansion and normalization of the cycle blocks
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.WalshLower

open Finset Real
open scoped Classical BigOperators

variable {r : ℕ}

def tip (J : Word r) (x : Site r → Bool) (i : Fin r) (t : Bool) : ℝ :=
  if J i then
    if t then sgn (x ((finRotate r).symm i, .inl ())) else sgn (x (i, .inl ()))
  else sgn (x (i, .inr t))

@[simp] theorem abs_tip (J : Word r) (x : Site r → Bool) (i : Fin r) (t : Bool) :
    |tip J x i t| = 1 := by unfold tip; split_ifs <;> simp

private theorem bit_xor (u v x : Bool) : bit (u ^^ v) x = bit u x * bit v x := by
  cases u <;> cases v <;> cases x <;> norm_num [bit, sgn]

private theorem at_site (u b z y w v : Bool) :
    bit (u && !b) z *
        (bit (!u && (b == true)) y * bit (!u && (b == false)) w) *
        bit (u && b) v =
    (if u then if b then sgn v else sgn z else sgn (if b then y else w)) := by
  cases u <;> cases b <;> simp [bit]

theorem tip_product (J b : Word r) (x : Site r → Bool) :
    ∏ i, tip J x i (b i) = chi (siteMask J b) x := by
  let f (i : Fin r) := bit (J i && b i) (x ((finRotate r).symm i, .inl ()))
  let g (i : Fin r) := bit (J i && !b i) (x (i, .inl ())) *
    (bit (!J i && (b i == true)) (x (i, .inr true)) *
      bit (!J i && (b i == false)) (x (i, .inr false)))
  calc
    _ = ∏ i, g i * f i := by
      refine prod_congr rfl fun i _ => ?_
      unfold g f tip
      rw [at_site]
      cases b i <;> rfl
    _ = ∏ i, g i * f (finRotate r i) := by
      rw [prod_mul_distrib, prod_mul_distrib (f := g) (g := fun i => f (finRotate r i)),
        Equiv.prod_comp]
    _ = _ := by
      unfold chi
      rw [Fintype.prod_prod_type]
      refine prod_congr rfl fun i _ => ?_
      rw [Fintype.prod_sum_type, Fintype.prod_bool, Fintype.prod_unique]
      simp only [g, f, Equiv.symm_apply_apply, siteMask, bit_xor]
      ring

variable [NeZero r]

/-- A twist of negative total sign around the cycle. -/
def twist (i : Fin r) : ℝ := if (0 : Fin r) = i then -1 else 1

def polarity (J : Word r) (i : Fin r) := twist i * sgn (!J (finRotate r i))

@[simp] theorem abs_polarity (J : Word r) (i : Fin r) : |polarity J i| = 1 := by
  unfold polarity twist
  split <;> simp

def phase (J b : Word r) := ∏ i, if b i then polarity J i else 1

@[simp] theorem abs_phase (J b : Word r) : |phase J b| = 1 := by
  unfold phase
  rw [Finset.abs_prod]
  exact prod_eq_one fun i _ => by split <;> simp

def edge (J : Word r) (x : Site r → Bool) (i : Fin r) :=
  (tip J x i false + polarity J i * tip J x i true) / 2

def block (J : Word r) (x : Site r → Bool) := ∏ i, edge J x i

/-- Koshta's ternary polynomial, written as a product expansion on each
proper subgraph of a cycle. -/
def cycleSum (r : ℕ) [NeZero r] (x : Site r → Bool) := ∑ J ∈ proper r, block J x

theorem block_expand (J : Word r) (x : Site r → Bool) :
    block J x = ∑ b : Word r, (phase J b / 2^r) * chi (siteMask J b) x := by
  let f (i : Fin r) (t : Bool) := (if t then polarity J i else 1) * tip J x i t
  have he (i : Fin r) : edge J x i = 𝔼 t, f i t := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
    norm_num [edge, f]
    ring
  unfold block
  simp only [he]
  rw [← expect_pi, Fintype.expect_eq_sum_div_card, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun b _ => ?_
  simp only [f, prod_mul_distrib, tip_product, phase, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  ring

end TruthMines.Results.WalshLower
