import TruthMines.SharpBias.Sharp

/-! A fixed integral 4 by 4 by 4 tensor. In Gaussian pairs its
contraction is (a times the conjugate of c, ad + bc). -/

namespace TruthMines.PrimeRank
open SharpBias
noncomputable section

abbrev D := Fin 4

def coeff : D → D → D → ℤ :=
  ![![![1,0,0,0], ![0,1,0,0], ![0,0,0,0], ![0,0,0,0]],
    ![![0,-1,0,0], ![1,0,0,0], ![0,0,0,0], ![0,0,0,0]],
    ![![0,0,1,0], ![0,0,0,-1], ![1,0,0,0], ![0,-1,0,0]],
    ![![0,0,0,1], ![0,0,1,0], ![0,1,0,0], ![1,0,0,0]]]

def tensor (F : Type) [Field F] (o i j : D) : F := (coeff o i j : F)

variable {F : Type} [Field F]

abbrev G (F : Type) := F × F

def mul (u v : G F) : G F := (u.1*v.1 - u.2*v.2, u.1*v.2 + u.2*v.1)
def bar (u : G F) : G F := (u.1,-u.2)

def ZeroPair (a b c d : G F) : Prop := mul a (bar c) = 0 ∧ mul a d + mul b c = 0

def quad (a b : G F) : D → F := ![a.1,a.2,b.1,b.2]

theorem contraction (a b c d : G F) :
    (∀ o, pair (tensor F o) (quad a b) (quad c d) = 0) ↔ ZeroPair a b c d := by
  simp [D, Fin.forall_fin_succ,pair,tensor,coeff,quad,Fin.sum_univ_four,
    ZeroPair,mul,bar,Prod.ext_iff,and_assoc]
  ring_nf
  simp

abbrev Data (F : Type) := G F × G F × G F × G F

def pack (F : Type) : Data F ≃ (D → F) × (D → F) where
  toFun p := (quad p.1 p.2.1,quad p.2.2.1 p.2.2.2)
  invFun p := ((p.1 0,p.1 1),(p.1 2,p.1 3),(p.2 0,p.2 1),(p.2 2,p.2 3))
  left_inv _ := rfl
  right_inv p := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

end
end TruthMines.PrimeRank
