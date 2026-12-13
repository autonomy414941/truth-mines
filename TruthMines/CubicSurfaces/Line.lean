import TruthMines.CubicSurfaces.Forms
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative

/-! # Cubic restrictions and their first derivatives -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {R : Type} [Field R]

def value (F : Form) (u : Vec R) := eval u (MvPolynomial.map (Int.castRingHom R) F)

def along (u v : Vec R) (t : R) : Vec R := fun i => u i + t * v i

def restrictLine (u v : Vec R) : Form →+* Polynomial R :=
  eval₂Hom (Polynomial.C.comp (Int.castRingHom R))
    (fun i => Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i))

@[simp] lemma line_X (u v : Vec R) (i : Fin 4) :
    restrictLine u v (X i) = Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i) := by
  simp [restrictLine]

@[simp] lemma line_C (u v : Vec R) (z : ℤ) :
    restrictLine u v (C z) = Polynomial.C (z : R) := by
  simp [restrictLine]

lemma line_value (F : Form) (u v : Vec R) (t : R) :
    (restrictLine u v F).eval t = value F (along u v t) := by
  unfold value
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    simp [hp,along]
    exact Or.inl (mul_comm _ _)

lemma line_derivative (F : Form) (u v : Vec R) :
    Polynomial.derivative (restrictLine u v F) =
      ∑ i, restrictLine u v (pderiv i F) * Polynomial.C (v i) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq,add_mul,sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, Polynomial.derivative_mul,hp,sum_mul]
    simp only [pderiv_mul,map_add,map_mul,add_mul,sum_add_distrib]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => mul_right_comm _ _ _) ?_
    rw [sum_eq_single j]
    · simp
    · intro i _ h
      simp [pderiv_X,Ne.symm h]
    · simp

lemma line_degree (F : Form) (u v : Vec R) :
    (restrictLine u v F).natDegree ≤ F.totalDegree := by
  let g (i : Fin 4) := Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i)
  have hg (i : Fin 4) : (g i).natDegree ≤ 1 := by
    refine Polynomial.natDegree_add_le_of_degree_le (by simp) ?_
    exact Polynomial.natDegree_mul_le.trans (by simp)
  conv_lhs => rw [F.as_sum,map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [restrictLine,eval₂Hom_monomial]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [RingHom.comp_apply,Polynomial.natDegree_C,zero_add]
  refine (Polynomial.natDegree_prod_le m.support (fun i => g i ^ m i)).trans ?_
  refine le_trans (b := ∑ i ∈ m.support, m i) ?_ (le_totalDegree hm)
  refine sum_le_sum fun i hi => Polynomial.natDegree_pow_le.trans ?_
  simpa using Nat.mul_le_mul_left (m i) (hg i)

lemma line_card {F : Form} (h : F.IsHomogeneous 3) {u v : Vec R}
    (hne : restrictLine u v F ≠ 0) {s : Finset R}
    (hs : ∀ t ∈ s, value F (along u v t) = 0) : #s ≤ 3 := by
  refine le_trans ?_ ((line_degree F u v).trans h.totalDegree_le)
  refine Polynomial.card_le_degree_of_subset_roots fun t ht =>
    (Polynomial.mem_roots hne).mpr ?_
  rw [Polynomial.IsRoot,line_value]
  exact hs t ht

end CubicSurfaces
