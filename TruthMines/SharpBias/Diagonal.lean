import TruthMines.SharpBias.Count

/-! The diagonal tensor attains the upper bound in every dimension
over every finite field. -/

namespace TruthMines.SharpBias
open AlgebraicIndependent Set
noncomputable section

variable {F : Type} [Field F]

def diag (F : Type) [Field F] (r : ℕ) (o i j : Fin r) : F :=
  if i = o then if j = o then 1 else 0 else 0

@[simp] theorem eval_diag {r : ℕ} (x y : Fin r → F) (o : Fin r) :
    pair (diag F r o) x y = x o * y o := by
  simp [pair, diag]

theorem diag_rank (F : Type) [Field F] (r : ℕ) : GeomAtLeast (diag F r) r := by
  intro E _ _ x y hz
  have he : liftTensor E (diag F r) = diag E r := by
    funext o i j
    simp [liftTensor, diag, apply_ite (algebraMap F E)]
  rw [he] at hz
  simp only [eval_diag, mul_eq_zero] at hz
  let z := fun i => x i + y i
  have h0 : (0 : E) ∈ (matroid F E).closure (range z) := by
    rw [matroid_closure_eq]
    exact zero_mem _
  have h1 : range z ⊆ (matroid F E).closure (range z) := (matroid F E).subset_closure _
  have hs : range x ∪ range y ⊆ (matroid F E).closure (range z) := by
    rintro a (⟨i,rfl⟩|⟨i,rfl⟩) <;> rcases hz i with h|h
    · rwa [h]
    · exact h1 ⟨i, by simp [z,h]⟩
    · exact h1 ⟨i, by simp [z,h]⟩
    · rwa [h]
  have hi := (matroid F E).eRk_mono hs
  rw [Matroid.eRk_closure_eq] at hi
  have hu := hi.trans (((matroid F E).eRk_le_encard _).trans (range_size z))
  simpa using add_le_add_left hu (r : ℕ∞)

private def axes (F : Type) [Field F] [DecidableEq F] :
    {p : F × F // p.1 * p.2 = 0} ≃ F ⊕ {x : F // x ≠ 0} where
  toFun p := if h : p.val.1 = 0 then .inl p.val.2 else .inr ⟨p.val.1,h⟩
  invFun := Sum.elim (fun y => ⟨(0,y),zero_mul _⟩) fun x => ⟨(x,0),mul_zero _⟩
  left_inv := by
    rintro ⟨⟨x,y⟩,h⟩
    change x * y = 0 at h
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx, (mul_eq_zero.mp h).resolve_left hx]
  right_inv := by
    rintro (y|⟨x,hx⟩)
    · simp
    · simp [hx]

private def by_index (F : Type) [Field F] (r : ℕ) :
    {p : (Fin r → F) × (Fin r → F) // ∀ o, pair (diag F r o) p.1 p.2 = 0} ≃
      (Fin r → {p : F × F // p.1 * p.2 = 0}) where
  toFun p i := ⟨(p.val.1 i,p.val.2 i), by simpa using p.property i⟩
  invFun f := ⟨(fun i => (f i).val.1,fun i => (f i).val.2), fun o => by
    simp only [eval_diag]; exact (f o).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem diag_count (F : Type) [Field F] [Fintype F] (r : ℕ) :
    zeroCount (diag F r) = (2 * Fintype.card F - 1)^r := by
  classical
  rw [zeroCount, Nat.card_congr (by_index F r), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_congr (axes F), Fintype.card_sum,
    Fintype.card_subtype_compl (· = 0), Fintype.card_subtype_eq]
  have : 0 < Fintype.card F := Fintype.card_pos
  congr 1
  omega

end
end TruthMines.SharpBias
