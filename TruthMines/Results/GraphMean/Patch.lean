module

public import TruthMines.Results.GraphMean.Taylor
public import TruthMines.Results.GraphMean.Edges

/-!
# Embedding a square into the triangular array of ordered edges
-/

@[expose] public section

namespace TruthMines.Results.GraphMean

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {G F : Graph n} {x y : Vertices} {f g : Vertices → ℂ}

/-- The row index and gap both start at b. In applications the final
gap is at least b as well. -/
def patch (n b : ℕ) (P : Pattern k) : Graph n where
  edge i j :=
    if h : i+j+1 < n ∧ i ∈ Ico b (b+k) ∧ j ∈ Ico b (b+k) then
      P (⟨i-b,by have := mem_Ico.mp h.2.1; omega⟩,⟨j-b,by have := mem_Ico.mp h.2.2; omega⟩)
    else false
  outside i j h := by simp [not_lt.mpr h]

lemma read_patch (H : 3*b+2*k ≤ n) (P : Pattern k) (x y : Fin k) :
    (patch n b P).edge (b+x.val) (b+y.val) = P (x,y) := by
  have hh : b+x.val+(b+y.val)+1 < n := by omega
  simp [patch,hh,x.isLt,y.isLt]

lemma patch_ne (H : 3*b+2*k ≤ n) {P Q : Pattern k} (hne : P ≠ Q) :
    patch n b P ≠ patch n b Q := by
  intro he
  apply hne
  funext x
  rw [← Prod.mk.eta (p := x),← read_patch H P x.1 x.2,he,read_patch H]

lemma interval_sum (h : b+k ≤ n) (D : ℕ → ℂ) (hD : ∀ i, i ∉ Ico b (b+k) → D i = 0) :
    ∑ i ∈ range n, D i = ∑ x : Fin k, D (b+x.val) := by
  have hh : Ico b (b+k) ⊆ range n := by
    intro i hi
    exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hi).2 h)
  rw [← sum_subset hh (fun i _ => hD i),sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,
    Fin.sum_univ_eq_sum_range (fun i => D (b+i))]

def tailGap (n b : ℕ) (x : Square k) := n-(b+x.1.val+(b+x.2.val)+2)

lemma expand_patch (H : 3*b+2*k ≤ n) (P : Pattern k) (z v w : ℂ) :
    surface (patch n b P) z v w =
      ∑ x : Square k, (bit (P x):ℂ)*z^(b+x.1.val)*v^(b+x.2.val)*w^(tailGap n b x) := by
  have hh : b+k ≤ n := by omega
  rw [surface,interval_sum hh,Fintype.sum_prod_type]
  · refine sum_congr rfl fun x _ => ?_
    rw [interval_sum hh]
    · refine sum_congr rfl fun y _ => ?_
      rw [read_patch H]
      rfl
    intro j hj
    simp [patch,hj,bit,-mem_Ico]
  intro i hi
  simp [patch,hi,bit,-mem_Ico]

lemma factor_patch (H : 3*b+2*k ≤ n) (P : Pattern k) (z v : ℂ) (hw : w ≠ 0) :
    surface (patch n b P) z v w =
      z^b*v^b*w^(n-(2*b+2)) * block P (z/w) (v/w) := by
  rw [expand_patch H,block,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have he : n-(2*b+2) = tailGap n b x + x.1.val + x.2.val := by
    unfold tailGap
    omega
  rw [he,pow_add,pow_add,pow_add,pow_add,div_pow,div_pow]
  field_simp

end

end TruthMines.Results.GraphMean
