module

public import TruthMines.Results.SevenQuadratics.ArcCount
public import TruthMines.Results.SevenQuadratics.Power

/-!
Grouping the weighted sum on a rectangular subbox by its seven residues
gives exactly the complete sum of the seven vectors of residue sums.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {X q : ℕ}

def weight {R : Type} (f : I → R → ℂ) (g h : R → ℂ) (p : Pts R) : ℂ :=
  (∏ i, f i (p.1 i)) * g p.2.1 * h p.2.2

lemma mem_box {s : Finset ℤ} {p : Pts ℤ} :
    p ∈ box s ↔ (∀ i, p.1 i ∈ s) ∧ p.2.1 ∈ s ∧ p.2.2 ∈ s := by
  simp only [box,mem_product,Fintype.mem_piFinset]

lemma sum_weight (A : Finset ℤ) (f : I → ℤ → ℂ) (g h : ℤ → ℂ) :
    ∑ p ∈ box A, weight f g h p =
    (∏ i, ∑ x ∈ A, f i x) * (∑ x ∈ A, g x) * (∑ x ∈ A, h x) := by
  rw [prod_univ_sum (fun _ : I ↦ A) f, box,sum_product, mul_assoc,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [sum_product, sum_mul, mul_sum]
  apply sum_congr rfl
  intro y _
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun z _ ↦ (mul_assoc _ _ _)

def reducePt (q : ℕ) (p : Pts ℤ) : Pts (ZMod q) :=
  (fun i ↦ (p.1 i : ZMod q), p.2.1, p.2.2)

lemma reduce_eval (Q : Form) (p : Pts ℤ) :
    Q.eval (reducePt q p) = ((Q.eval p : ℤ) : ZMod q) := by
  simp only [Form.eval,row,reducePt,Int.cast_add,Int.cast_mul,Int.cast_sum,Int.cast_id]

def residue (X : ℕ) (f : ℤ → ℂ) (t : ℤ) (v : ZMod q) :=
  ∑ x ∈ interval X, if t ≤ x ∧ (x:ZMod q) = v then f x else 0

def rect (X : ℕ) (t : Pts ℤ) (W : Pts ℤ → ℂ) :=
  ∑ p ∈ box (interval X) with t ≤ p, W p

lemma weight_filter (f : I → ℤ → ℂ) (g h : ℤ → ℂ) (t p : Pts ℤ) (z : Pts (ZMod q)) :
    weight (fun i x ↦ if t.1 i ≤ x ∧ (x:ZMod q) = z.1 i then f i x else 0)
      (fun x ↦ if t.2.1 ≤ x ∧ (x:ZMod q) = z.2.1 then g x else 0)
      (fun x ↦ if t.2.2 ≤ x ∧ (x:ZMod q) = z.2.2 then h x else 0) p =
    if t ≤ p ∧ reducePt q p = z then weight f g h p else 0 := by
  have he : (t ≤ p ∧ reducePt q p = z) ↔
      (∀ i, t.1 i ≤ p.1 i ∧ (p.1 i:ZMod q) = z.1 i) ∧
        (t.2.1 ≤ p.2.1 ∧ (p.2.1:ZMod q) = z.2.1) ∧
        (t.2.2 ≤ p.2.2 ∧ (p.2.2:ZMod q) = z.2.2) := by
    change ((t.1 ≤ p.1 ∧ t.2.1 ≤ p.2.1 ∧ t.2.2 ≤ p.2.2) ∧ _) ↔ _
    simp only [Pi.le_def,reducePt,Prod.ext_iff,funext_iff,forall_and]
    tauto
  rw [weight,prod_ite_zero,if_congr he rfl rfl]
  simp only [mem_univ,forall_const,ite_mul,mul_ite,zero_mul,mul_zero,weight]
  split_ifs <;> first | rfl | tauto

lemma rational_rect [NeZero q] (Q : Form) (f : I → ℤ → ℂ) (g h : ℤ → ℂ)
    (t : Pts ℤ) (v : ZMod q) :
    rect X t (fun p ↦ wave v (Q.eval p) * weight f g h p) =
      complete Q (fun i ↦ residue X (f i) (t.1 i)) (residue X g t.2.1)
        (residue X h t.2.2) v := by
  rw [rect,← sum_fiberwise _ (reducePt q),complete]
  refine sum_congr rfl fun z _ ↦ ?_
  simp only [residue]
  rw [← sum_weight (interval X)
    (fun i (x : ℤ) ↦ if t.1 i ≤ x ∧ (x:ZMod q) = z.1 i then f i x else 0)
    (fun x : ℤ ↦ if t.2.1 ≤ x ∧ (x:ZMod q) = z.2.1 then g x else 0)
    (fun x : ℤ ↦ if t.2.2 ≤ x ∧ (x:ZMod q) = z.2.2 then h x else 0)]
  simp only [mul_sum,weight_filter,filter_filter,sum_filter,mul_ite,mul_zero]
  refine sum_congr rfl fun p _ ↦ ?_
  split_ifs with he
  · rw [← he.2,reduce_eval,wave_apply]
  · rfl

lemma residue_bound [NeZero q] (hq : q ≤ X) {f : ℤ → ℂ}
    (hf : ∀ x ∈ interval X, ‖f x‖ ≤ 1) (t : ℤ) (v : ZMod q) :
    ‖residue X f t v‖ ≤ 2*(X:ℝ)/q := by
  let s := (interval X).filter fun x : ℤ ↦ t ≤ x ∧ (x:ZMod q) = v
  have h := interval_count hq (s := s) (filter_subset _ _)
    (fun _ hx _ hy ↦ (mem_filter.mp hx).2.2.trans (mem_filter.mp hy).2.2.symm)
  rw [residue, ← sum_filter]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ s, (1:ℝ) := sum_le_sum fun _ hx ↦ hf _ (mem_filter.mp hx).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one,le_div_iff₀ (qpos _),mul_comm]
      exact_mod_cast h

end TruthMines.Results.SevenQuadratics
