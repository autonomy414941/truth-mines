module

public import TruthMines.Results.JacobianIntermediate.Fraction

/-!
# Linear pairs generate the whole plane
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianIntermediate

open JacobianConjecture

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {B : Polynomial K} {z c : K} {A : ℕ → Polynomial K}
variable {x y t u v : Plane K}

open MvPolynomial

private theorem affine_shape (h : P.totalDegree≤1) :
    ∃ a b c : K, P=C a*X 0+C b*X 1+C c := by
  let u : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let v : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hu : u≠0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hv : v≠0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have huv : u≠v := by
    intro e
    have := DFunLike.congr_fun e 0
    simp [u,v] at this
  refine ⟨P.coeff u,P.coeff v,P.coeff 0,?_⟩
  ext m
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  rw [coeff_C_mul,coeff_C_mul,coeff_X,coeff_X,coeff_C]
  change P.coeff m=P.coeff u*(if u=m then 1 else 0)+P.coeff v*(if v=m then 1 else 0)+
    (if 0=m then P.coeff 0 else 0)
  by_cases e : u=m
  · subst m;simp [huv.symm,hu.symm]
  by_cases f : v=m
  · subst m;simp [huv,hv.symm]
  by_cases g : 0=m
  · subst m;simp [hu,hv]
  simp only [ite_eq_right e,ite_eq_right f,ite_eq_right g,mul_zero,add_zero]
  by_contra he
  have ht := (le_totalDegree (mem_support_iff.mpr he)).trans h
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at ht
  rcases (show (m 0=1 ∧ m 1=0) ∨ (m 0=0 ∧ m 1=1) ∨ (m 0=0 ∧ m 1=0) by omega) with a|a|a
  · apply e
    ext i
    fin_cases i <;> simp [u,a.1,a.2]
  · apply f
    ext i
    fin_cases i <;> simp [v,a.1,a.2]
  apply g
  ext i
  fin_cases i <;> simp [a.1,a.2]

private theorem contains_vars (h : IsPlanarKellerPair P Q)
    (hp : P.totalDegree≤1) (hq : Q.totalDegree≤1) (i : Fin 2) :
    inc (X i) ∈ generated P (inc Q) := by
  obtain ⟨a,b,c,he⟩ := affine_shape hp
  obtain ⟨d,e,f,hf⟩ := affine_shape hq
  have hj : jacobianBracket P Q=C (a*e-b*d) := by
    rw [he,hf,jacobianBracket]
    simp [pderiv_X]
  have hn : a*e-b*d≠0 := by
    obtain ⟨u,hu⟩ := h
    have h' := C_injective (Fin 2) K (hj.symm.trans hu)
    exact h'.trans_ne u.ne_zero
  let D := generated P (inc Q)
  have hc (c : K) : inc (C c) ∈ D := ground_le _
    ((ground P).algebraMap_mem c)
  have hP : inc (P-C c)∈D := by
    rw [map_sub]
    exact D.sub_mem (ground_le _ (IntermediateField.mem_adjoin_simple_self K (inc P))) (hc c)
  have hQ : inc (Q-C f)∈D := by
    rw [map_sub]
    exact D.sub_mem (gen_var P (inc Q)) (hc f)
  have hd := inc_ne (show C (σ:=Fin 2) (a*e-b*d)≠0 from
    (map_ne_zero_iff C (C_injective _ _)).mpr hn)
  have hh : inc (X i)=inc (X i*C (a*e-b*d))/inc (C (a*e-b*d)) := by
    rw [map_mul,mul_div_cancel_right₀ _ hd]
  rw [hh]
  apply D.div_mem _ (hc _)
  fin_cases i
  · have he' : X (0:Fin 2)*C (a*e-b*d)=C e*(P-C c)-C b*(Q-C f) := by
      rw [he,hf,map_sub,map_mul,map_mul]
      ring
    change inc (X (0:Fin 2)*C (a*e-b*d))∈D
    rw [he',map_sub,map_mul,map_mul]
    exact D.sub_mem (D.mul_mem (hc _) hP) (D.mul_mem (hc _) hQ)
  have he' : X (1:Fin 2)*C (a*e-b*d)=C a*(Q-C f)-C d*(P-C c) := by
    rw [he,hf,map_sub,map_mul,map_mul]
    ring
  change inc (X (1:Fin 2)*C (a*e-b*d))∈D
  rw [he',map_sub,map_mul,map_mul]
  exact D.sub_mem (D.mul_mem (hc _) hQ) (D.mul_mem (hc _) hP)

theorem affine_case (h : IsPlanarKellerPair P Q)
    (hp : P.totalDegree≤1) (hq : Q.totalDegree≤1) (hx : Larger P Q x) : False := by
  let D := generated P (inc Q)
  have hall (R : MvPolynomial (Fin 2) K) : inc R ∈ D := by
    induction R using MvPolynomial.induction_on with
    | C a => exact ground_le _ ((ground P).algebraMap_mem a)
    | add p q h₁ h₂ => rw [map_add];exact D.add_mem h₁ h₂
    | mul_X p i h₁ => rw [map_mul];exact D.mul_mem h₁ (contains_vars h hp hq i)
  obtain ⟨F,G,_,_,_,e⟩ := fraction hx.ne
  exact hx.outside (e.symm ▸ D.div_mem (hall F) (hall G))

end
end TruthMines.JacobianIntermediate
