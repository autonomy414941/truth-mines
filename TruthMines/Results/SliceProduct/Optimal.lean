module

public import TruthMines.Results.SliceProduct.Exchange

/-! Among minimum cost products, minimize the dimension of one chosen slot.
An exchange at any other slot cannot shrink that distinguished space. -/

@[expose] public section

namespace TruthMines.Results.SliceProduct
open Finset Module
open scoped Classical
noncomputable section

variable {K L S I : Type} [Field K] [Field L] [Algebra K L] [Fintype I] [Fintype S]
  [DecidableEq S] {D : L →ₗ[K] K} {B : (S → I) → L}

structure Best (D : L →ₗ[K] K) (B : (S → I) → L) (j : S) (U : Family S I K L) : Prop where
  vanish : Zero D B U
  cheap : ∀ V, Zero D B V → expense U ≤ expense V
  small : ∀ V, Zero D B V → expense V = expense U → finrank K (U j) ≤ finrank K (V j)

theorem best (j : S) (U : Family S I K L) (h : Zero D B U) :
    ∃ V, Best D B j V ∧ expense V ≤ expense U := by
  let P (r : ℕ) := ∃ V, Zero D B V ∧ expense V = r
  have hp : ∃ r, P r := ⟨_,U,h,rfl⟩
  let Q (n : ℕ) := ∃ V, Zero D B V ∧ expense V = Nat.find hp ∧ finrank K (V j) = n
  have hq : ∃ n, Q n := by
    obtain ⟨V,hv,he⟩ := Nat.find_spec hp
    exact ⟨_,V,hv,he,rfl⟩
  obtain ⟨V,hv,he,hd⟩ := Nat.find_spec hq
  have hm (W) (hw : Zero D B W) : expense V ≤ expense W :=
    he.le.trans (Nat.find_min' hp ⟨W,hw,rfl⟩)
  exact ⟨V,⟨hv,hm,fun W hw hc =>
    hd.le.trans (Nat.find_min' hq ⟨W,hw,hc.trans he,rfl⟩)⟩,hm _ h⟩

variable [FiniteDimensional K L]

theorem Best.rigid {U V : Family S I K L} {i j : S} (h : Best D B j U) (hne : i ≠ j)
    (hv : Zero D B V) (hd : ∀ k, finrank K (V k) = finrank K (U k))
    (he : ∀ k, k ≠ i → k ≠ j → V k = U k) :
    V i ≤ U i ∧ V j = U j := by
  have ha := exchange i h.vanish hv
  have hb := exchange j h.vanish hv
  have hv' : expense V = expense U := sum_congr rfl fun k _ => by rw [hd k]
  have hc : expense (join i U V) = expense U := by
    have := balance hne U V he
    have := h.cheap _ ha
    have := h.cheap _ hb
    omega
  have h₁ := h.small _ ha hc
  rw [join_ne hne.symm] at h₁
  have h₂ : U j ⊓ V j = U j := Submodule.eq_of_le_of_finrank_le inf_le_left h₁
  have hj : V j = U j := (Submodule.eq_of_le_of_finrank_le
    (inf_eq_left.mp h₂) (hd j).le).symm
  refine ⟨?_,hj⟩
  have he' (k : S) (hk : k ≠ i) : join i U V k = U k := by
    rw [join_ne hk]
    by_cases hkj : k = j
    · rw [hkj,h₂]
    rw [he k hk hkj,inf_idem]
  have hh : ∑ k, finrank K (join i U V k) = ∑ k, finrank K (U k) := by
    have := expense_dim U
    have := expense_dim (join i U V)
    omega
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun k => finrank K (U k))
    (mem_univ i)] at hh
  have hd' : ∑ k ∈ univ.erase i, finrank K (join i U V k) =
      ∑ k ∈ univ.erase i, finrank K (U k) :=
    sum_congr rfl fun k hk => by rw [he' k (mem_erase.mp hk).1]
  rw [hd',join_self] at hh
  have hs : U i = U i ⊔ V i := Submodule.eq_of_le_of_finrank_le le_sup_left
    (Nat.le_of_add_le_add_right hh.le)
  exact sup_eq_left.mp hs.symm

end
end TruthMines.Results.SliceProduct
