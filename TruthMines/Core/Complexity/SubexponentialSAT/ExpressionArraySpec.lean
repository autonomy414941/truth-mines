module

public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionForRange

/-! Exact finite indexed data represented by delimiter arrays. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression

structure ArraySpec {n : ℕ} (f : Fin n→ℕ) (xs : List ℕ) : Prop where
  length : xs.length=n
  value : ∀ i : Fin n,xs[i.val]?.getD 0=f i

theorem ArraySpec.ofFn {n : ℕ} (f : Fin n→ℕ) : ArraySpec f (List.ofFn f) := by
  refine ⟨by simp,?_⟩
  intro i
  rw [List.getElem?_eq_getElem (by simp : i.val < (List.ofFn f).length),Option.getD_some,List.getElem_ofFn]

theorem ArraySpec.replicate (n v : ℕ) : ArraySpec (fun _ : Fin n => v) (List.replicate n v) := by
  refine ⟨by simp,?_⟩
  intro i
  rw [List.getElem?_eq_getElem (by simp : i.val < (List.replicate n v).length),Option.getD_some,List.getElem_replicate]

theorem ArraySpec.set {n : ℕ} {f : Fin n→ℕ} {xs : List ℕ} (h : ArraySpec f xs) (i : Fin n) (v : ℕ) :
    ArraySpec (fun j => if j=i then v else f j) (xs.set i.val v) := by
  refine ⟨by simp [h.length],?_⟩
  intro j
  have hj : j.val < xs.length := by rw [h.length]; exact j.isLt
  have hj' : j.val < (xs.set i.val v).length := by simpa using hj
  rw [List.getElem?_eq_getElem hj',Option.getD_some,List.getElem_set]
  by_cases he : j=i
  · subst j; simp
  · have hne : i.val≠j.val := fun he' => he (Fin.ext he'.symm)
    simp only [hne,he,ite_false]
    simpa [List.getElem?_eq_getElem hj] using h.value j

theorem ArraySpec.congr {n : ℕ} {f g : Fin n→ℕ} {xs : List ℕ} (h : ArraySpec f xs)
    (he : ∀ i,f i=g i) : ArraySpec g xs := ⟨h.length,fun i => (h.value i).trans (he i)⟩

open FiniteStackTM2.Structured

variable {S A : Type}

theorem lookup_index {n : ℕ} {f : Fin n→ℕ} (M : Registers S A) (B : ℕ) (a : A) (r : S)
    (hM : BoundedLanguage.Bounded B M) (h : ArraySpec f (M.array a)) (i : Fin n) (hi : M.scalar r=i.val) :
    (Expr.lookup a (.reg r)).Good B M ∧ (Expr.lookup a (.reg r)).eval M=f i := by
  have hidx : M.scalar r < (M.array a).length := by rw [hi,h.length]; exact i.isLt
  have hv : (Expr.lookup a (.reg r)).eval M=f i := by
    change (M.array a)[M.scalar r]?.getD 0=f i
    rw [hi]
    exact h.value i
  have hb : (Expr.lookup a (.reg r)).eval M≤B := by
    change (M.array a)[M.scalar r]?.getD 0≤B
    rw [List.getElem?_eq_getElem hidx,Option.getD_some]
    exact hM.cell a _ (List.getElem_mem _)
  exact ⟨⟨hM.scalar _,hidx,hb⟩,hv⟩

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression
