module

public import TruthMines.Results.DegreeTrace.Distinct

/-!
# Matching mixed binomial moments without replacement
-/

@[expose] public section

namespace TruthMines.Results.DegreeTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real AverageTrace
open scoped Nat

variable {p : Parameter} {i j k l m n N R M r s d t u a b L B : ℕ}
variable {c δ ε E X Y : ℝ} {S T : Finset ℕ} {x y : List ℕ}

open Polynomial

lemma collisions_equal (f : Poly) (pre gs : Factors)
    (ih : ∀ fs : Factors, fs.length ≤ m → cost fs ≤ d → injections S fs = injections T fs)
    (hl : pre.length + gs.length ≤ m) (hc : cost pre + f.natDegree + cost gs ≤ d) :
    collisions S f pre gs = collisions T f pre gs := by
  induction gs generalizing pre with
  | nil => rfl
  | cons g gs h =>
    simp only [collisions]
    rw [ih, h]
    · simp only [List.length_append,List.length_cons,List.length_nil] at *
      omega
    · simp only [cost_append,cost_cons] at *
      have : cost [] = 0 := rfl
      omega
    · simp only [List.length_append,List.length_cons] at *
      omega
    simp only [cost_append,cost_cons] at *
    have hu : (f*g).natDegree ≤ f.natDegree + g.natDegree := natDegree_mul_le
    omega

lemma Match.injections_eq (h : Match S T d) (fs : Factors) (hc : cost fs ≤ d) :
    injections S fs = injections T fs := by
  suffices ∀ m, ∀ gs : Factors, gs.length ≤ m → cost gs ≤ d →
      injections S gs = injections T gs from this _ fs le_rfl hc
  intro m
  induction m with
  | zero =>
    intro gs hl _
    rw [List.eq_nil_of_length_eq_zero (by omega : gs.length = 0)]
    rfl
  | succ m ih =>
    rintro (_|⟨f,gs⟩) hl he
    · rfl
    rw [List.length_cons] at hl
    have hg : gs.length ≤ m := by omega
    have h₀ : cost [] = 0 := rfl
    rw [cost_cons] at he
    have hu := separate_first S f gs
    rw [h.poly f (by omega),ih gs hg (by omega),separate_first T,
      collisions_equal f [] gs ih (by simpa) (by omega)] at hu
    exact (add_right_cancel hu).symm

def choosePoly (j : ℕ) : Poly :=
  C (j.factorial:ℝ)⁻¹ * descPochhammer ℝ j

lemma choosePoly_eval (j a : ℕ) : (choosePoly j).eval (a:ℝ) = a.choose j := by
  rw [choosePoly,eval_mul,eval_C,Nat.cast_choose_eq_descPochhammer_div,
    div_eq_mul_inv,mul_comm]

/-- Orders of the differences assigned to the successive slots. -/
def order (w : Word k) := (w.map Fin.val).sum

def weight (S : Finset ℕ) (w : Word k) :=
  injections S (w.map fun j => choosePoly j.val)

lemma weight_cons (S : Finset ℕ) (j : Fin k) (w : Word k) :
    weight S (j::w) = ∑ a ∈ S, (a.choose j.val:ℝ)*weight (S.erase a) w := by
  simp only [weight,List.map_cons,injections,choosePoly_eval]

lemma order_cons (j : Fin k) (w : Word k) : order (j::w) = j.val + order w := by
  simp [order]

lemma Match.weight_eq (h : Match S T d) (w : Word k) (hw : order w ≤ d) :
    weight S w = weight T w := by
  refine h.injections_eq _ (le_trans ?_ hw)
  clear hw
  induction w with
  | nil => exact le_rfl
  | cons j w ih =>
    rw [List.map_cons,cost_cons,order_cons]
    exact Nat.add_le_add ((natDegree_C_mul_le _ _).trans (descPochhammer_natDegree ℝ _).le) ih

end

end TruthMines.Results.DegreeTrace
