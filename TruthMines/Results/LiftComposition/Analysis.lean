module

public import TruthMines.Results.LiftComposition.Frame
public import TruthMines.Results.LiftComposition.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Norm preservation in the product Pauli frame. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

namespace Frame
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S] [DecidableEq S]
  [DecidableEq A] {m : ℕ}

def analysis (W : B → A → ℂ) : (A → ℂ) →ₗ[ℂ] (B → ℂ) where
  toFun v o := ∑ x, W o x * v x
  map_add' x y := by
    funext b
    simp [mul_add,sum_add_distrib]
  map_smul' c x := by
    funext b
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

def columns (W : B → A → ℂ) : Prop :=
  ∀ i j, ∑ o, star (W o i) * W o j = if i = j then 1 else 0

omit [Fintype B] [DecidableEq A] in
theorem analysis_at (W : B → A → ℂ) (ψ : A → ℂ) (o : B) :
    analysis W ψ o = ∑ i, W o i * ψ i := rfl

omit [Fintype S] [DecidableEq S] [DecidableEq A] in
theorem expectation (W : B → A → ℂ) (ψ : A → ℂ) (f : B → ℝ) :
    (↑(∑ o, ‖analysis W ψ o‖^2 * f o : ℝ) : ℂ) =
    ∑ i, ∑ j, star (ψ i) * (∑ o, (star (W o i) * W o j) * ↑(f o)) * ψ j := by
  have h (z : ℂ) : ((↑(‖z‖^2 : ℝ)) : ℂ) = star z * z := by
    rw [Complex.star_def,Complex.conj_mul',Complex.ofReal_pow]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,h,analysis_at,star_sum,
    star_mul',sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun o _ => by ring

theorem preserve_norm {W : B → A → ℂ} (h : columns W) (ψ : A → ℂ) :
    (∑ o, ‖analysis W ψ o‖^2) = ∑ i, ‖ψ i‖^2 := by
  apply Complex.ofReal_injective
  unfold columns at h
  have eq := expectation W ψ (fun _ => 1)
  simp only [Complex.ofReal_one,mul_one,h] at eq
  rw [eq,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [mul_ite,ite_mul,Complex.conj_mul']

def block (W : B → A → ℂ) (o : S → B) (i : S → A) : ℂ :=
  ∏ s, W (o s) (i s)

omit [Fintype A] in
theorem tensor_columns {W : B → A → ℂ} (h : columns W) :
    columns (block (S := S) W) := by
  intro i j
  unfold columns at h
  simp only [block,star_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun s x => star (W x (i s)) * W x (j s))]
  simp only [h,prod_boole,mem_univ,true_implies]
  simp [funext_iff]

omit [Fintype B] [DecidableEq A] in
theorem lift_tensor (W : B → A → ℂ) (d : S → A → ℂ) :
    analysis (block W) (tensor d) = tensor (fun s => analysis W (d s)) := by
  funext o
  simp only [analysis_at,tensor,block,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun s x => W (o s) x * d s x)).symm

omit [Fintype B] [DecidableEq A] in
theorem lift_slice (W : B → A → ℂ) (ψ : (S → A) → ℂ)
    (s : S) (o : S → B) :
    (fun x => analysis (block W) ψ (Function.update o s x)) ∈
      LinearMap.range (analysis W) := by
  let c := fun i : S → A => (∏ a ∈ univ.erase s, W (o a) (i a)) * ψ i
  refine ⟨fun x => ∑ i : S → A, if i s = x then c i else 0,?_⟩
  funext x
  rw [analysis_at]
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm,analysis_at]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_ite_eq]
  unfold block c
  rw [← mul_prod_erase _ _ (mem_univ s),Function.update_self,mul_assoc]
  congr 2
  exact prod_congr rfl fun a ha => by rw [Function.update_of_ne (mem_erase.mp ha).1]

def read (m : ℕ) : Record m → Bits m → ℂ := block row
theorem read_columns (m : ℕ) : columns (read m) := tensor_columns iso

end Frame

end TruthMines.Results.LiftComposition
