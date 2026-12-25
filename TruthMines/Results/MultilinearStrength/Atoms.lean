module

public import TruthMines.Results.MultilinearStrength.Lower

/-! Orient the seven bipartitions of four slots. For a singleton cut
only the vanishing on a hyperplane will be needed. -/

@[expose] public section

namespace TruthMines.Results.MultilinearStrength
open Module LinearMap Finset
noncomputable section

abbrev Quad (I K : Type) := Space I K → Space I K → Space I K → Space I K → K

variable {K I : Type} [Field K]

inductive Atom (F : Quad I K) : Prop
  | x (l : Space I K →ₗ[K] K) (h : ∀ x y z w, l x = 0 → F x y z w = 0)
  | y (l : Space I K →ₗ[K] K) (h : ∀ x y z w, l y = 0 → F x y z w = 0)
  | z (l : Space I K →ₗ[K] K) (h : ∀ x y z w, l z = 0 → F x y z w = 0)
  | w (l : Space I K →ₗ[K] K) (h : ∀ x y z w, l w = 0 → F x y z w = 0)
  | xy (a b : Bil I K) (h : ∀ x y z w, F x y z w = a x y * b z w)
  | xz (a b : Bil I K) (h : ∀ x y z w, F x y z w = a x z * b y w)
  | xw (a b : Bil I K) (h : ∀ x y z w, F x y z w = a x w * b y z)

def Pairs.count (P : Pairs I K) := P.e + P.f + P.g

theorem Pairs.append (P : Pairs I K) (a b : Bil I K) (F : Quad I K)
    (h : (∀ x y z w, F x y z w = a x y * b z w) ∨
      (∀ x y z w, F x y z w = a x z * b y w) ∨
      (∀ x y z w, F x y z w = a x w * b y z)) :
    ∃ Q : Pairs I K, Q.count = P.count + 1 ∧
      ∀ x y z w, Q.val x y z w = P.val x y z w + F x y z w := by
  rcases h with h | h | h
  · refine ⟨{P with e := P.e+1,xy := Fin.cons a P.xy,zw := Fin.cons b P.zw},?_,?_⟩
    · simp [count]; omega
    intro x y z w
    simp [val,Fin.sum_univ_succ,h]
    abel
  · refine ⟨{P with f := P.f+1,xz := Fin.cons a P.xz,yw := Fin.cons b P.yw},?_,?_⟩
    · simp [count]; omega
    intro x y z w
    simp [val,Fin.sum_univ_succ,h]
    abel
  refine ⟨{P with g := P.g+1,xw := Fin.cons a P.xw,yz := Fin.cons b P.yz},rfl,?_⟩
  intro x y z w
  simp [val,Fin.sum_univ_succ,h]
  abel

variable [Fintype I]

structure Budget (I K : Type) [Field K] where
  X : Submodule K (Space I K)
  Y : Submodule K (Space I K)
  Z : Submodule K (Space I K)
  U : Submodule K (Space I K)
  P : Pairs I K

def Budget.cost (B : Budget I K) :=
  codim B.X + codim B.Y + codim B.Z + codim B.U + B.P.count

def Budget.Covers (B : Budget I K) (F : Quad I K) : Prop :=
  ∀ x ∈ B.X, ∀ y ∈ B.Y, ∀ z ∈ B.Z, ∀ w ∈ B.U, F x y z w = B.P.val x y z w

theorem cut (X : Submodule K (Space I K)) (l : Space I K →ₗ[K] K) :
    ∃ Y : Submodule K (Space I K), Y ≤ X ∧ (∀ y ∈ Y, l y = 0) ∧ codim Y ≤ codim X + 1 := by
  obtain ⟨Y,hy,hl,hc⟩ := eqns X (fun _ : Unit => l)
  rw [Fintype.card_unit] at hc
  exact ⟨Y,hy,fun y h => hl y h (),by unfold codim; omega⟩

end
end TruthMines.Results.MultilinearStrength
