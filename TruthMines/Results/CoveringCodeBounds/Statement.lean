module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

/-!
# Statements for Composite `q`-ary Covering Codes `K_q(n, R)`

Declares the covering-code and split-radix vocabulary (`Word`, `hammingDist`, `IsCoveringCode`,
`HasCoveringBound`, `SplitSpace`, `symbolEquivSplit`, `wordEquivSplit`) and the nine settled
claims.
-/

@[expose] public section

namespace TruthMines.Results.CoveringCodeBounds

/-- Words of length `n` over an alphabet of size `q`. -/
abbrev Word (q n : ℕ) : Type := Fin n → Fin q

/-- Hamming distance between two `q`-ary words of length `n`. -/
def hammingDist {q n : ℕ} (x y : Word q n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i ≠ y i).card

/-- A finite code `C ⊆ [q]^n` covers `[q]^n` within Hamming radius `R`. -/
def IsCoveringCode {q n : ℕ} (R : ℕ) (C : Finset (Word q n)) : Prop :=
  ∀ x : Word q n, ∃ c ∈ C, hammingDist x c ≤ R

/-- Constructive upper-bound proposition `K_q(n, R) ≤ M`. -/
def HasCoveringBound (q n R M : ℕ) : Prop :=
  ∃ C : Finset (Word q n), C.card ≤ M ∧ IsCoveringCode R C

/-- Split-radix ambient group `(ZMod pL × ZMod pR)^n` for composite alphabet `q = pL * pR`. -/
abbrev SplitSpace (pL pR n : ℕ) : Type := Fin n → ZMod pL × ZMod pR

theorem mul_add_div_of_lt {u v p : ℕ} (hv : v < p) : (u * p + v) / p = u := by
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le v) hv
  have hdv : v / p = 0 := Nat.div_eq_of_lt hv
  rw [Nat.add_comm, Nat.add_mul_div_right v u hp, hdv, Nat.zero_add]

theorem mul_add_mod_of_lt {u v p : ℕ} (hv : v < p) : (u * p + v) % p = v := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

theorem mul_add_lt_mul {u v pL pR : ℕ} (hu : u < pL) (hv : v < pR) :
    u * pR + v < pL * pR := by
  have hstep : (u + 1) * pR ≤ pL * pR := Nat.mul_le_mul_right pR (Nat.succ_le_of_lt hu)
  calc
    u * pR + v < u * pR + pR := Nat.add_lt_add_left hv (u * pR)
    _ = (u + 1) * pR := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ pL * pR := hstep

/-- Explicit bijection `Fin (pL * pR) ≃ ZMod pL × ZMod pR`. -/
def symbolEquivSplit (pL pR : ℕ) [NeZero pL] [NeZero pR] :
    Fin (pL * pR) ≃ ZMod pL × ZMod pR where
  toFun a := (((a.val / pR : ℕ) : ZMod pL), ((a.val % pR : ℕ) : ZMod pR))
  invFun uv := ⟨uv.1.val * pR + uv.2.val, mul_add_lt_mul (ZMod.val_lt uv.1) (ZMod.val_lt uv.2)⟩
  left_inv := by
    intro a
    have hpR : 0 < pR := Nat.pos_of_ne_zero (NeZero.ne pR)
    have hq : a.val / pR < pL := (Nat.div_lt_iff_lt_mul hpR).2 a.isLt
    have hr : a.val % pR < pR := Nat.mod_lt a.val hpR
    ext
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hr]
    rw [Nat.mul_comm, Nat.div_add_mod]
  right_inv := by
    rintro ⟨u, v⟩
    have hv : v.val < pR := ZMod.val_lt v
    ext
    · simp only [mul_add_div_of_lt hv, ZMod.natCast_zmod_val]
    · simp only [mul_add_mod_of_lt hv, ZMod.natCast_zmod_val]

/-- Coordinatewise equivalence `Word (pL * pR) n ≃ SplitSpace pL pR n`. -/
def wordEquivSplit (pL pR n : ℕ) [NeZero pL] [NeZero pR] :
    Word (pL * pR) n ≃ SplitSpace pL pR n :=
  Equiv.piCongrRight fun _ => symbolEquivSplit pL pR

/-- **Covering Bound (`K_6(6, 2) ≤ 216`)**:
there exists a `6`-ary code of length `6`, covering radius `2`, and size `≤ 216`
(formalizing via a `ℤ_2^3 × ℤ_3^3` split-radix quotient the `216`-word bound of
`AlexOnGidhup/improved-code-bounds`, 25 November 2026, over Rivas Soriano's Kéri-table bound `274`). -/
def CoveringBound6_6_2 : Prop :=
  HasCoveringBound 6 6 2 216

/-- Claim asserting `CoveringBound6_6_2`. -/
def Claim.coveringBound6_6_2_proved : Prop :=
  CoveringBound6_6_2

/-- **Covering Bound (`K_6(7, 3) ≤ 216`)**:
there exists a `6`-ary code of length `7`, covering radius `3`, and size `≤ 216`
(direct `ℤ_2^4 × ℤ_3^4` split-radix certificate matching the `216`-word extension bound of
`AlexOnGidhup/improved-code-bounds`, 25 November 2026, over Marosi's September 2026 bound `227`). -/
def CoveringBound6_7_3 : Prop :=
  HasCoveringBound 6 7 3 216

/-- Claim asserting `CoveringBound6_7_3`. -/
def Claim.coveringBound6_7_3_proved : Prop :=
  CoveringBound6_7_3

/-- **Split-Radix Covering Bound (`K_6(8, 3) ≤ 864`)**:
there exists a `6`-ary code of length `8`, covering radius `3`, and size `≤ 864`
(candidate new improvement over Marosi's September 2026 bound `1,005`). -/
def CoveringBound6_8_3 : Prop :=
  HasCoveringBound 6 8 3 864

/-- Claim asserting `CoveringBound6_8_3`. -/
def Claim.coveringBound6_8_3_proved : Prop :=
  CoveringBound6_8_3

/-- **Covering Bound (`K_6(9, 3) ≤ 3,888`)**:
there exists a `6`-ary code of length `9`, covering radius `3`, and size `≤ 3,888`
(direct-sum formalization `216 * 18` of the bound reported by Quantavane, 15 November 2026, and
`AlexOnGidhup/improved-code-bounds`, 25 November 2026, over Kéri's table bound `4,752`). -/
def CoveringBound6_9_3 : Prop :=
  HasCoveringBound 6 9 3 3888

/-- Claim asserting `CoveringBound6_9_3`. -/
def Claim.coveringBound6_9_3_proved : Prop :=
  CoveringBound6_9_3

/-- **Covering Bound (`K_6(10, 3) ≤ 15,552`)**:
there exists a `6`-ary code of length `10`, covering radius `3`, and size `≤ 15,552`
(direct-sum formalization `216 * 72` of the bound reported by Quantavane, 15 November 2026, and
`AlexOnGidhup/improved-code-bounds`, 25 November 2026, over Kéri's table bound `19,347`). -/
def CoveringBound6_10_3 : Prop :=
  HasCoveringBound 6 10 3 15552

/-- Claim asserting `CoveringBound6_10_3`. -/
def Claim.coveringBound6_10_3_proved : Prop :=
  CoveringBound6_10_3

/-- **Split-Radix Covering Bound (`K_{14}(7, 2) ≤ 76,832`)**:
there exists a `14`-ary code of length `7`, covering radius `2`, and size `≤ 76,832`
(formalizing via a `ℤ_2^2 × ℤ_7^3` split-radix quotient the `76,832` bound reported by
Arhan Canli / Quantavane, November 2026, over Rivas Soriano's 2008 bound `78,934`). -/
def CoveringBound14_7_2 : Prop :=
  HasCoveringBound 14 7 2 76832

/-- Claim asserting `CoveringBound14_7_2`. -/
def Claim.coveringBound14_7_2_proved : Prop :=
  CoveringBound14_7_2

/-- **Split-Radix Covering Bound (`K_{15}(6, 2) ≤ 10,125`)**:
there exists a `15`-ary code of length `6`, covering radius `2`, and size `≤ 10,125`
(candidate new improvement over Kéri's table bound `10,625`). -/
def CoveringBound15_6_2 : Prop :=
  HasCoveringBound 15 6 2 10125

/-- Claim asserting `CoveringBound15_6_2`. -/
def Claim.coveringBound15_6_2_proved : Prop :=
  CoveringBound15_6_2

/-- **Split-Radix Covering Bound (`K_{15}(6, 3) ≤ 675`)**:
there exists a `15`-ary code of length `6`, covering radius `3`, and size `≤ 675`
(candidate new improvement over Kéri's table bound `730`). -/
def CoveringBound15_6_3 : Prop :=
  HasCoveringBound 15 6 3 675

/-- Claim asserting `CoveringBound15_6_3`. -/
def Claim.coveringBound15_6_3_proved : Prop :=
  CoveringBound15_6_3

/-- **Binary-Rank-Five Split-Radix Kernel Ansatz for `K_6(7, 2)`** (refuted via the primary-component
projection obstruction, despite naive `6`-ary sphere-covering slack `2^5 * 3^2 = 288 < 561 = V_6(7, 2)`
and code size `972 > 534`): asks whether there exist a surjective additive homomorphism
`πL : (Fin 7 → ZMod 2) →+ (Fin 5 → ZMod 2)` and a radius-`2` covering code `C ⊆ Word 6 7`
contained in the binary kernel of `πL`. -/
def KernelAnsatz6_7_2BinaryRank5 : Prop :=
  ∃ (πL : (Fin 7 → ZMod 2) →+ (Fin 5 → ZMod 2)),
    Function.Surjective πL ∧
    ∃ C : Finset (Word 6 7),
      (∀ c ∈ C, πL (fun j => (wordEquivSplit 2 3 7 c j).1) = 0) ∧
      IsCoveringCode 2 C

/-- Claim asserting `¬ KernelAnsatz6_7_2BinaryRank5`. -/
def Claim.kernelAnsatz6_7_2BinaryRank5_refuted : Prop :=
  ¬ KernelAnsatz6_7_2BinaryRank5

end TruthMines.Results.CoveringCodeBounds
