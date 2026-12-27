module

public import TruthMines.Results.RingSpinMoments.Statement.Rotations
public import TruthMines.Results.RingSpinMoments.Half
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Choose a null pair adapted to an arbitrary limiting half-spinor. -/
@[expose] public noncomputable section
open Matrix Complex
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


structure NullFrame (u z n m : Vec) : Prop where
  first : Dual u n
  second : Dual z m
  uz : u ⬝ᵥ z = 0
  um : u ⬝ᵥ m = 0
  nz : n ⬝ᵥ z = 0
  nm : n ⬝ᵥ m = 0

lemma NullFrame.complete {u z n : Vec} (h : Dual u n) (huz : u ⬝ᵥ z = 0)
    (hnz : n ⬝ᵥ z = 0) (hzz : z ⬝ᵥ z = 0)
    (l : Vec) (hnl : n ⬝ᵥ l = 0) (hll : l ⬝ᵥ l = 0) (hzl : z ⬝ᵥ l ≠ 0) :
    ∃ m, NullFrame u z n m := by
  let y := (z ⬝ᵥ l)⁻¹ • l
  have hny : n ⬝ᵥ y = 0 := by simp [y,dotProduct_smul,hnl]
  have hyy : y ⬝ᵥ y = 0 := by simp [y,dotProduct_smul,smul_dotProduct,hll]
  have hzy : z ⬝ᵥ y = 1 := by simp [y,dotProduct_smul,hzl]
  refine ⟨y - (u ⬝ᵥ y) • n, h, ⟨hzz,?_,?_⟩,huz,?_,hnz,?_⟩
  · simp [dotProduct_sub,sub_dotProduct,smul_dotProduct,dotProduct_smul,hny,hyy,
      dotProduct_comm y n,h.yy]
  · simp [dotProduct_sub,dotProduct_smul,hzy,dotProduct_comm z n,hnz]
  · simp [dotProduct_sub,dotProduct_smul,h.xy]
  · simp [dotProduct_sub,dotProduct_smul,hny,h.yy]

lemma adapt_basis {P Q n : Vec} (hP : P ⬝ᵥ P = 0) (hQ : Q ⬝ᵥ Q = 0)
    (hPQ : P ⬝ᵥ Q = 0) (hn : n ⬝ᵥ n = 0) (ha : n ⬝ᵥ P ≠ 0) :
    let z := (n ⬝ᵥ P) • Q - (n ⬝ᵥ Q) • P
    let u := (n ⬝ᵥ P)⁻¹ • P
    Dual u n ∧ u ⬝ᵥ z = 0 ∧ n ⬝ᵥ z = 0 ∧ z ⬝ᵥ z = 0 ∧
      alternating P Q = alternating u z := by
  dsimp only
  refine ⟨⟨?_,hn,?_⟩,?_,?_,?_,?_⟩
  · simp [smul_dotProduct,dotProduct_smul,hP]
  · rw [smul_dotProduct,dotProduct_comm P n,smul_eq_mul,inv_mul_cancel₀ ha]
  · simp [smul_dotProduct,dotProduct_sub,dotProduct_smul,hP,hPQ]
  · simp [dotProduct_sub,dotProduct_smul,mul_comm]
  · simp [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      hP,hQ,hPQ,dotProduct_comm Q P]
  · funext i j
    simp only [alternating,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring

end Kelvin

end TruthMines.Results.RingSpinMoments
