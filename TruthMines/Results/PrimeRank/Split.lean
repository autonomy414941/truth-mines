module

public import TruthMines.Results.PrimeRank.Counts

/-! When -1 is a square in odd characteristic, the change to the two
Gaussian evaluations splits the zero condition into two independent
tests once both coordinates of a are fixed. -/

@[expose] public section

namespace TruthMines.Results.PrimeRank
noncomputable section

variable {F : Type} [Field F] {t : F}

def split (ht : t^2 = -1) (h₂ : (2 : F) ≠ 0) : G F ≃ G F where
  toFun a := (a.1 + t*a.2, a.1 - t*a.2)
  invFun a := ((a.1+a.2)/2,(a.1-a.2)/(2*t))
  left_inv a := by
    have h : t ≠ 0 := by intro h; simp [h] at ht
    apply Prod.ext <;> dsimp <;> field_simp <;> ring
  right_inv a := by
    have h : t ≠ 0 := by intro h; simp [h] at ht
    apply Prod.ext <;> dsimp <;> field_simp <;> ring

def reorder (e : G F ≃ G F) : Data F ≃ Data F where
  toFun p := (e.symm p.1,e.symm (p.2.1.1,p.2.2.1.1),e.symm (p.2.1.2,p.2.2.1.2),e.symm p.2.2.2)
  invFun p := (e p.1,((e p.2.1).1,(e p.2.2.1).1),((e p.2.1).2,(e p.2.2.1).2),e p.2.2.2)
  left_inv p := by simp
  right_inv p := by simp

def Axis (a a' : F) (z : G F) (d : F) := a' * z.2 = 0 ∧ a*d + z.1*z.2 = 0

variable (ht : t^2 = -1) (h₂ : (2 : F) ≠ 0)

private theorem split_mul (a b : G F) :
    split ht h₂ (mul a b) = split ht h₂ a * split ht h₂ b := by
  apply Prod.ext <;> simp [split,mul] <;> linear_combination -a.2*b.2*ht

theorem criterion (u v w z : G F) :
    (let p := reorder (split ht h₂) (u,v,w,z)
     ZeroPair p.1 p.2.1 p.2.2.1 p.2.2.2) ↔
      Axis u.1 u.2 v z.1 ∧ Axis u.2 u.1 w z.2 := by
  let e := split ht h₂
  have he (a : G F) : a = 0 ↔ e a = 0 := by
    have h : e 0 = 0 := by simp [e,split]
    exact ⟨fun h' => h' ▸ h,fun h' => e.injective (h'.trans h.symm)⟩
  have hb (a : G F) : e (bar a) = (e a).swap := by
    simp [e,split,bar,sub_eq_add_neg]
  have ha (a b : G F) : e (a+b) = e a + e b := by
    apply Prod.ext <;> simp [e,split] <;> ring
  have hm (a b : G F) : e (mul a b) = e a * e b := split_mul ht h₂ a b
  change ZeroPair (e.symm u) (e.symm (v.1,w.1)) (e.symm (v.2,w.2)) (e.symm z) ↔ _
  rw [ZeroPair,he,he (mul _ _ + _),ha,hm,hm,hm,hb]
  simp only [Equiv.apply_symm_apply,Prod.ext_iff,Prod.fst_mul,Prod.snd_mul,Prod.fst_add,
    Prod.snd_add,Prod.fst_zero,Prod.snd_zero,Prod.fst_swap,Prod.snd_swap,Axis]
  tauto

end
end TruthMines.Results.PrimeRank
