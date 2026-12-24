module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Zariski

/-!
# Homogeneous components of a system with parameters

A coefficient on a line is a sum over ordered words. There is no
uniqueness requirement on the polynomial coefficients of the words.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Graph

open Finset MvPolynomial

variable {I J K : Type}

def linePoly (x : Points I) (y : Points K) : Equation (I ⊕ K) →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (Sum.elim (fun i => Polynomial.C (x i))
    (fun j => Polynomial.C (y j) * Polynomial.X))

theorem eval_linePoly (x : Points I) (y : Points K) (p : Equation (I ⊕ K)) (t : ℂ) :
    (linePoly x y p).eval t = eval (join x (t • y)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [linePoly]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul, eval_X]
    congr 1
    cases i <;> simp [linePoly,eval₂Hom_X',join]
    exact mul_comm _ _

variable [Fintype K]

def word {D : ℕ} (y : Points K) (w : Fin D → K) := ∏ i, y (w i)

theorem word_succ {D : ℕ} (a : (Fin D → K) → ℂ) (y : Points K) (k : K)
    [DecidableEq K] :
    (∑ w : Fin (D+1) → K, (if w 0 = k then a (fun i => w i.succ) else 0) * word y w) =
      (∑ w : Fin D → K, a w * word y w) * y k := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (D+1) => K)), Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,word,Fin.prod_univ_succ,ite_mul,zero_mul]
  rw [sum_comm, sum_mul]
  apply sum_congr rfl
  intro w _
  simp
  ring

theorem expansion (p : Equation (I ⊕ K)) (D : ℕ) :
    ∃ a : (Fin D → K) → Equation I, ∀ x y,
      (linePoly x y p).coeff D = ∑ w, eval x (a w) * word y w := by
  classical
  induction p using MvPolynomial.induction_on generalizing D with
  | C c =>
    cases D with
    | zero =>
      refine ⟨fun _ => C c,fun x y => ?_⟩
      simp [linePoly,word]
    | succ D =>
      exact ⟨fun _ => 0,fun x y => by simp [linePoly]⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp D
    obtain ⟨b,hb⟩ := hq D
    exact ⟨fun w => a w + b w,fun x y => by simp [ha,hb,add_mul,sum_add_distrib]⟩
  | mul_X p i hp =>
    cases i with
    | inl i =>
      obtain ⟨a,ha⟩ := hp D
      refine ⟨fun w => a w * X i,fun x y => ?_⟩
      rw [map_mul,show linePoly x y (X (.inl i)) = Polynomial.C (x i) from
        eval₂Hom_X' _ _ _,Polynomial.coeff_mul_C,ha,sum_mul]
      exact sum_congr rfl fun w _ => by rw [map_mul,eval_X,mul_right_comm]
    | inr k =>
      have e (x : Points I) (y : Points K) :
          linePoly x y (X (.inr k)) = Polynomial.C (y k) * Polynomial.X := eval₂Hom_X' _ _ _
      cases D with
      | zero =>
        refine ⟨fun _ => 0,fun x y => ?_⟩
        rw [map_mul,e,← mul_assoc,Polynomial.coeff_mul_X_zero]
        simp
      | succ D =>
        obtain ⟨a,ha⟩ := hp D
        refine ⟨fun w => if w 0 = k then a (fun i => w i.succ) else 0,fun x y => ?_⟩
        rw [map_mul,e,← mul_assoc,Polynomial.coeff_mul_X,Polynomial.coeff_mul_C,ha]
        simp only [apply_ite (eval x),map_zero]
        exact (word_succ (fun w => eval x (a w)) y k).symm

end Graph

end

end TruthMines.MixedRamification
