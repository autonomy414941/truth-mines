module

public import TruthMines.Results.JacobianElliptic.Differential

/-!
# Constants, quotients and the generator test
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}

theorem diff_div (P : MvPolynomial (Fin 2) K) (x : Plane K) (hy : y≠0) :
    y*diff P (x/y)=diff P x-(x/y)*diff P y := by
  have h := diff_mul P (x/y) y
  rw [div_mul_cancel₀ _ hy] at h
  linear_combination -h

theorem diff_base (hx : x∈ground P) : diff P x=0 := by
  by_cases he : x=0
  · rw [he,diff_zero]
  obtain ⟨A,B,_,_,e⟩ := base_fraction he hx
  have hb := (div_ne_zero_iff.mp (e ▸ he : inc (Polynomial.aeval P A)/inc (Polynomial.aeval P B) ≠ 0)).2
  rw [e]
  apply mul_left_cancel₀ hb
  rw [diff_div _ _ hb,diff_inc,diff_inc,bracket_base,bracket_base,map_zero,mul_zero,
    sub_zero,mul_zero]

theorem diff_sq (P : MvPolynomial (Fin 2) K) (x : Plane K) :
    diff P (x^2)=2*x*diff P x := by
  rw [sq,diff_mul]
  ring

theorem diff_cube (P : MvPolynomial (Fin 2) K) (x : Plane K) :
    diff P (x^3)=3*x^2*diff P x := by
  rw [pow_succ,diff_mul,diff_sq]
  ring

/-- A presentation of the full field over K(P) by two elements. -/
def Spans (P : MvPolynomial (Fin 2) K) (x y : Plane K) : Prop :=
  IntermediateField.adjoin K ({inc P,x,y} : Set (Plane K)) = ⊤

theorem Spans.test (hg : Spans P x y) (hx : diff P x=0) (hy : diff P y=0)
    (u : Plane K) : diff P u=0 := by
  have h : u∈IntermediateField.adjoin K ({inc P,x,y} : Set (Plane K)) := by
    rw [show _ = ⊤ from hg]
    exact IntermediateField.mem_top
  induction h using IntermediateField.adjoin_induction with
  | mem t ht =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl|rfl
    · rw [diff_inc,jacobianBracket_self,map_zero]
    · exact hx
    exact hy
  | algebraMap c => exact diff_con P c
  | add r s _ _ hr hs => rw [diff_add,hr,hs,add_zero]
  | mul r s _ _ hr hs => rw [diff_mul,hr,hs,zero_mul,mul_zero,add_zero]
  | inv r _ hr =>
    by_cases e : r=0
    · rw [e,inv_zero,diff_zero]
    apply mul_left_cancel₀ e
    rw [← one_div,diff_div _ _ e,hr,diff_one,mul_zero,sub_zero,mul_zero]

theorem keller_diff (h : IsPlanarKellerPair P Q) : diff P (inc Q) ≠ 0 := by
  obtain ⟨c,hc⟩ := h
  rw [diff_inc,hc]
  exact inc_ne ((map_ne_zero_iff _ (MvPolynomial.C_injective _ _)).mpr c.ne_zero)

end
end TruthMines.JacobianElliptic
