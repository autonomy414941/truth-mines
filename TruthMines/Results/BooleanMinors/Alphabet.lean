module

public import TruthMines.Results.BooleanMinors.Run
public import TruthMines.Results.BooleanMinors.Translation
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace TruthMines.Results.BooleanMinors

variable {G : Type} [Group G]

/-- Words with only positive letters. In the application the letters need
not commute, even though each comes from a limit of translations. -/
inductive Word (a b : G) : G → Prop
  | one : Word a b 1
  | a : Word a b a
  | b : Word a b b
  | mul {x y : G} : Word a b x → Word a b y → Word a b (x*y)

structure Alphabet (G : Type) [Group G] where
  a : G
  b : G
  depth : ℕ
  period : ∀ g, Word a b g → g ^ (2^(depth+1) : ℕ) = 1

namespace Alphabet

variable (E : Alphabet G)

abbrev N := 2^(E.depth+1)
abbrev c := E.a⁻¹ * E.b
abbrev W := Word E.a E.b

theorem wpow {g : G} (h : E.W g) (m : ℕ) : E.W (g^m) := by
  induction m with
  | zero => rw [pow_zero]; exact .one
  | succ m ih => rw [pow_succ]; exact ih.mul h

theorem inverse {g : G} (h : E.W g) : g⁻¹ = g^(E.N-1) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ',Nat.sub_add_cancel (Nat.one_le_two_pow)]
  exact E.period _ h

theorem winv {g : G} (h : E.W g) : E.W g⁻¹ := by
  rw [E.inverse h]; exact E.wpow h _

theorem wc : E.W E.c := (E.winv .a).mul .b

theorem wzpow {g : G} (h : E.W g) (m : ℤ) : E.W (g^m) := by
  cases m with
  | ofNat m => change E.W (g ^ (m : ℤ)); rw [zpow_natCast]; exact E.wpow h m
  | negSucc m =>
    rw [zpow_negSucc]; exact E.winv (E.wpow h _)

def scale (k : ℕ) := k.gcdA E.N

theorem scale_eq {g : G} (hg : E.W g) {k : ℕ} (hk : Odd k) :
    g ^ (E.scale k * (k : ℤ)) = g := by
  have hc : k.Coprime E.N := (Nat.coprime_two_right.mpr hk).pow_right _
  have hh := Nat.gcd_eq_gcd_ab k E.N
  rw [hc.gcd_eq_one, Nat.cast_one, mul_comm (k : ℤ)] at hh
  have hu : g ^ (E.N : ℤ) = 1 := by rw [zpow_natCast]; exact E.period _ hg
  have he := congrArg (fun z : ℤ => g^z) hh
  simp only [zpow_one,zpow_add,zpow_mul g (E.N : ℤ),hu,one_zpow,mul_one] at he
  exact he.symm

end Alphabet

end TruthMines.Results.BooleanMinors
