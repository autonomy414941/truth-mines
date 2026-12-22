module

public import TruthMines.Core.Complexity.ArithmeticCircuit.WallaceProduct.FinalAdder
import Mathlib.Tactic.Ring

/-!
# A physical Wallace multiplier for the ordinary full product

One scalar-free graph of XOR/AND gates works for every given pair
of unsigned words of a fixed width. All intermediate gates count.
The last two carry-save rows feed the existing parallel adder; all
2n low outputs of that adder are the complete unsigned product.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.WallaceProduct
open Brent BinaryAddition

/-- Wallace, *A Suggestion for a Fast Multiplier* (1964), on the
existing arithmetic DAG. The outputs are the given words' ordinary
unsigned product, not an input to a recovery or conversion problem. -/
theorem suppliedWallaceProduct : SuppliedWallaceProduct := by
  intro n hn
  let W := 2*n
  let d := Nat.clog 2 W
  have hW : 0<W := by dsimp [W]; omega
  have Wle : W≤2^d :=
    (Nat.clog_le_iff_le_pow (by decide : 1<2)).mp (le_rfl : Nat.clog 2 W≤d)
  obtain ⟨E,z,rs,hLen,hVal⟩ := initial n hn
  have fit (x y : BitVec n) : total rs x y<2^W := by
    rw [hVal]
    exact product_fits x y
  obtain ⟨P,ys,hy,heq⟩ := rounds hW z rs fit d
  have mLen : afterPairs d rs.length=2 := by
    apply enough_pairs
    · rw [hLen]; exact le_max_left _ _
    · apply le_trans _ Wle
      rw [hLen]
      dsimp [W]
      omega
  have two : ys.length=2 := hy.trans mLen
  obtain ⟨A,B,shape⟩ : ∃ A B : Row P.dag W (1+6*d), ys=[A,B] := by
    rcases ys with _ | ⟨a,_ | ⟨b,tail⟩⟩
    · simp at two
    · simp at two
    · have t0 : tail.length=0 := by simp only [List.length_cons] at two; omega
      exact ⟨a,b,by rw [List.eq_nil_of_length_eq_zero t0]⟩
  have saved (x y : BitVec n) : A.value x y+B.value x y=x.toNat*y.toNat := by
    have hc := (heq x y).trans (hVal x y)
    rw [shape] at hc
    simpa only [total_cons,total_nil,Nat.add_zero] using hc
  have hp : P.dag.AddMulOnly := P.permitted (E.permitted trivial)
  have ha : atomicGates P.dag := P.atoms (E.atoms trivial)
  obtain ⟨c,cp,ca,co,cost,time,eval⟩ := finishAdd hW hp ha A B
  refine ⟨c,cp,ca,co,?_,?_,?_⟩
  · have removed : rs.length-afterPairs d rs.length≤n := by rw [mLen,hLen]; omega
    have pWork : 5*W*(rs.length-afterPairs d rs.length)≤10*n*n := calc
      _ ≤ 5*W*n := Nat.mul_le_mul_left _ removed
      _ = _ := by dsimp [W]; ring
    have eCost : E.size≤1+2*n*n := by simpa using E.cost
    have pCost : P.size≤E.size+5*W*(rs.length-afterPairs d rs.length) := P.cost
    calc
      c.size ≤ P.size+14*W := cost
      _ ≤ (E.size+5*W*(rs.length-afterPairs d rs.length))+14*W :=
        Nat.add_le_add_right pCost _
      _ ≤ (1+2*n*n+10*n*n)+14*W :=
        Nat.add_le_add_right (Nat.add_le_add eCost pWork) _
      _ = _ := by dsimp [W]; ring
  · have eSpan := E.span
    have pSpan := P.span
    change horizon E.dag≤max 0 1 at eSpan
    change horizon P.dag≤max (horizon E.dag) (1+6*d) at pSpan
    change horizon c.dag≤max (horizon P.dag) ((1+6*d)+(2*d+2)) at time
    change horizon c.dag≤8*d+3
    omega
  · intro x y i
    have full :
        (A.readWord x y+ B.readWord x y).toNat=(fullProduct x y).toNat := by
      rw [BitVec.toNat_add,A.readWord_value,B.readWord_value,saved,fullProduct_value,
        Nat.mod_eq_of_lt (product_fits x y)]
    have sumWord : A.readWord x y+B.readWord x y=fullProduct x y := BitVec.eq_of_toNat_eq full
    simpa only [sumWord] using eval x y i

end TruthMines.Core.Complexity.DivisionFree.WallaceProduct
