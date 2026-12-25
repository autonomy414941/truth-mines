module

public import TruthMines.Results.MultilinearStrength.Contraction

/-! Intersecting the kernels of the singleton factors leaves three
balanced cuts. Record the four remaining spaces and the products. -/

@[expose] public section

namespace TruthMines.Results.MultilinearStrength
open Module LinearMap Finset
noncomputable section

abbrev Bil (I K : Type) [Field K] := LinearMap.BilinForm K (Space I K)

structure Pairs (I K : Type) [Field K] where
  e : ℕ
  f : ℕ
  g : ℕ
  xy : Fin e → Bil I K
  zw : Fin e → Bil I K
  xz : Fin f → Bil I K
  yw : Fin f → Bil I K
  xw : Fin g → Bil I K
  yz : Fin g → Bil I K

variable {K I : Type} [Field K] [Fintype I]

def Pairs.val (P : Pairs I K) (x y z w : Space I K) :=
  (∑ i, P.xy i x y * P.zw i z w) + (∑ i, P.xz i x z * P.yw i y w) +
    ∑ i, P.xw i x w * P.yz i y z

def Pairs.swap (P : Pairs I K) : Pairs I K where
  e := P.e
  f := P.g
  g := P.f
  xy i := -(P.xy i).flip
  zw := P.zw
  xz i := -P.yz i
  yw := P.xw
  xw i := -P.yw i
  yz := P.xz

omit [Fintype I] in
theorem Pairs.swap_val (P : Pairs I K) (x y z w : Space I K) :
    P.swap.val x y z w = - P.val y x z w := by
  unfold swap val
  dsimp only
  simp only [LinearMap.neg_apply,neg_mul,sum_neg_distrib]
  rw [show (∑ i, P.yz i x z * P.xw i y w) = ∑ i, P.xw i y w * P.yz i x z from
    sum_congr rfl fun _ _ => mul_comm _ _]
  rw [show (∑ i, P.yw i x w * P.xz i y z) = ∑ i, P.xz i y z * P.yw i x w from
    sum_congr rfl fun _ _ => mul_comm _ _]
  simp only [show ∀ i, (P.xy i).flip x y = P.xy i y x from fun _ => rfl]
  abel

structure Cover (I K : Type) [Fintype I] [Field K] extends Pairs I K where
  X : Submodule K (Space I K)
  Y : Submodule K (Space I K)
  Z : Submodule K (Space I K)
  U : Submodule K (Space I K)
  eqn : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, ∀ w ∈ U, tensor x y z w = toPairs.val x y z w

def codim (X : Submodule K (Space I K)) := 8 * Fintype.card I - finrank K X

theorem size (X : Submodule K (Space I K)) :
    codim X + finrank K X = 8 * Fintype.card I := by
  have hh := X.finrank_le
  rw [space_dim] at hh
  exact Nat.sub_add_cancel hh

def Cover.cost (C : Cover I K) :=
  codim C.X + codim C.Y + codim C.Z + codim C.U + C.e + C.f + C.g

def Cover.swap (C : Cover I K) : Cover I K where
  toPairs := C.toPairs.swap
  X := C.Y
  Y := C.X
  Z := C.Z
  U := C.U
  eqn x hx y hy z hz w hw := by
    rw [Pairs.swap_val,← C.eqn y hy x hx z hz w hw,tensor_alt x y,neg_neg]

theorem Cover.swap_cost (C : Cover I K) : C.swap.cost = C.cost := by
  simp only [cost,swap,Pairs.swap]
  omega

end
end TruthMines.Results.MultilinearStrength
