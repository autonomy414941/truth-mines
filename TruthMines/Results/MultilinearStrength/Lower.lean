module

public import TruthMines.Results.MultilinearStrength.Measure

/-! The two estimates force partition cost at least 25/4 per block. -/

@[expose] public section

namespace TruthMines.Results.MultilinearStrength
open Module LinearMap Finset
noncomputable section

variable {K I : Type} [Field K]

def Pairs.transpose (P : Pairs I K) : Pairs I K where
  e := P.e
  f := P.f
  g := P.g
  xy := P.zw
  zw := P.xy
  xz i := (P.xz i).flip
  yw i := (P.yw i).flip
  xw i := (P.yz i).flip
  yz i := (P.xw i).flip

theorem Pairs.transpose_val (P : Pairs I K) (x y z w : Space I K) :
    P.transpose.val x y z w = P.val z w x y := by
  unfold transpose val
  dsimp only
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) ?_
  · exact sum_congr rfl fun _ _ => mul_comm _ _
  exact sum_congr rfl fun _ _ => mul_comm _ _

variable [Fintype I]

def Cover.turn (C : Cover I K) : Cover I K where
  toPairs := C.toPairs.transpose
  X := C.Z
  Y := C.U
  Z := C.X
  U := C.Y
  eqn x hx y hy z hz w hw := by
    rw [Pairs.transpose_val,← C.eqn z hz w hw x hx y hy,transpose x y]

theorem Cover.turn_cost (C : Cover I K) : C.turn.cost = C.cost := by
  simp only [cost,turn,Pairs.transpose]
  omega

variable [Infinite K]

theorem Cover.four_bounds (C : Cover I K) :
    96 * Fintype.card I ≤ 12 * C.cost + 4 * C.e +
      (codim C.X + codim C.Y + codim C.Z + codim C.U) := by
  have ha := C.forced
  have hb := C.swap.forced
  have hc := C.turn.forced
  have hd := C.turn.swap.forced
  rw [swap_cost] at hb
  rw [turn_cost] at hc
  rw [swap_cost,turn_cost] at hd
  simp only [swap,turn,Pairs.swap,Pairs.transpose] at hb hc hd
  omega

theorem Cover.two_bounds [NeZero (2 : K)] (C : Cover I K) :
    48 * Fintype.card I ≤ 12 * (codim C.X + codim C.Y + codim C.Z + codim C.U) +
      4 * C.e + 27 * (C.f + C.g) := by
  have h := C.flatten
  have h' := C.swap.flatten
  simp only [swap,Pairs.swap] at h'
  omega

theorem Cover.bound [NeZero (2 : K)] (C : Cover I K) :
    25 * Fintype.card I ≤ 4 * C.cost := by
  have h₁ := C.four_bounds
  have h₂ := C.two_bounds
  unfold cost at *
  omega

end
end TruthMines.Results.MultilinearStrength
