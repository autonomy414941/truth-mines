module

public import TruthMines.Results.JacobianDegreeColumn.Central
public import TruthMines.Results.JacobianF11.Shear


/-!
# An integral change of exponents with constant Jacobian
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeColumn

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11

noncomputable section

variable {K : Type*} [Field K]

variable {r s d : ℤ} {m n : ℕ} {P Q : LaurentPolyY K}

def stretch (r : ℤ) : ℤ × ℕ →+ ℤ × ℕ where
  toFun p := (r*p.1+(1-r)*p.2, p.2)
  map_zero' := by simp
  map_add' p q := by simp; ring

/-- Substitute x = X^r and y = X^(1-r) Y. The translation is applied separately. -/
def ramify (r : ℤ) : LaurentPolyY K →+* LaurentPolyY K :=
  AddMonoidAlgebra.mapDomainRingHom K (stretch r)

theorem ramify_monom (r i : ℤ) (j : ℕ) (a : K) :
    ramify r (monom i j a) = monom (r*i+(1-r)*j) j a := by
  rw [ramify,AddMonoidAlgebra.mapDomainRingHom_apply,monom,
    AddMonoidAlgebra.mapDomain_single]
  rfl

private theorem ramify_C (r : ℤ) (a : K) : ramify r (C a) = C a := by
  simp only [C_eq_monom,ramify_monom,Nat.cast_zero,mul_zero,add_zero]

theorem Pair.ramify [CharZero K] (h : Pair m n P Q) (hr : 0 < r) :
    Pair m n (ramify r P) (ramify r Q) := by
  obtain ⟨a,ha,hj⟩ := h.unit
  refine ⟨h.idx,a*r,mul_ne_zero ha (by exact_mod_cast hr.ne'),?_⟩
  rw [laurentBracket_comp_ringHom _ (ramify_C r),hj,ramify_C,C_mul]
  congr 1
  simp only [X,Y,ramify_monom,Nat.cast_zero,Nat.cast_one,mul_one,mul_zero,add_zero,zero_add,
    laurentBracket_monom,C_eq_monom]
  simp

theorem Pair.shear (h : Pair m n P Q) (k : ℤ) (z : K) :
    Pair m n (shearAut k z P) (shearAut k z Q) := by
  obtain ⟨a,ha,hj⟩ := h.unit
  exact ⟨h.idx,a,ha,laurentBracket_shearAut_eq_C k z a hj⟩

private theorem ramify_weight (r s i : ℤ) (j : ℕ) :
    1*(r*i+(1-r)*j)+(r+s-1)*j = r*i+s*j := by ring

private theorem bound_sum {ι : Type*} {f : ι → LaurentPolyY K} (U : Finset ι)
    (hf : ∀ p ∈ U, Bound r s d (f p)) : Bound r s d (∑ p ∈ U, f p) := by
  induction U using Finset.cons_induction with
  | empty => rw [Finset.sum_empty]; exact bound_zero _ _ _
  | cons a U ha ih =>
    rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self _ _)).add
      (ih fun p hp => hf p (Finset.mem_cons_of_mem hp))

theorem ramify_bound (h : Bound r s d P) : Bound 1 (r+s-1) d (ramify r P) := by
  rw [eq_sum_support P,map_sum]
  apply bound_sum
  intro p hp
  rw [ramify_monom]
  apply (bound_monom _ _ _ _ _).weaken
  rw [ramify_weight]
  exact h _ hp

theorem ramify_face (h : Bound r s d P) :
    face 1 (r+s-1) d (ramify r P) = face r s d P := by
  rw [eq_sum_support P,map_sum,face_sum,face_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hw : r*p.1+s*p.2 ≤ d := h _ hp
  rw [ramify_monom]
  rcases hw.eq_or_lt with he|hl
  · rw [← he,face_monom,← ramify_weight r s p.1 p.2,face_monom]
  rw [(bound_monom _ _ _ _ _).face_zero (by rw [ramify_weight]; exact hl),
    (bound_monom _ _ _ _ _).face_zero hl]

end
end TruthMines.JacobianDegreeColumn
