module

public import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrdersArithmetic
import Mathlib.Tactic.FinCases

/-! Compress an arbitrary permutation on four core and q equal spectator
coordinates to four letters. Missing core columns and spectator multiplicity
are determined by these letters; no surjectivity assumption on codes is used. -/

@[expose] public section

open BigOperators

namespace TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrders

abbrev Ix (q : ℕ) := Fin 4 ⊕ Fin q

def encode {q : ℕ} : Ix q → Fin 5 := Sum.elim Fin.castSucc (fun _ => 4)
def matchCode {q : ℕ} (σ : Equiv.Perm (Ix q)) : Code := fun i => encode (σ (.inl i))

private lemma encode_eq_col {q : ℕ} (x : Ix q) (j : Fin 4) :
    encode x = j.castSucc ↔ x = .inl j := by
  cases x with
  | inl i => simp [encode]
  | inr h =>
    have hn : (4 : Fin 5) ≠ j.castSucc := by intro he; have := congrArg Fin.val he; simp at this; omega
    simp [encode,hn]

lemma match_star {q : ℕ} (σ : Equiv.Perm (Ix q)) (i : Fin 4) :
    starAt (matchCode σ) i = (σ (.inl i)).isRight := by
  unfold starAt matchCode
  cases h : σ (.inl i) with
  | inl j => fin_cases j <;> rfl
  | inr j => rfl

private lemma rows_mem (i : Fin 4) : i ∈ rows := by fin_cases i <;> decide

private lemma code_valid (p : Code) (h : ∀ i j, p i = p j → p i ≠ 4 → i = j) :
    valid p = true := by
  have hc : ∀ a b c d : Fin 5, let s : Code := ![a,b,c,d];
      (∀ i j, s i = s j → s i ≠ 4 → i = j) → valid s = true := by decide
  rw [code_eta p] at h ⊢
  exact hc _ _ _ _ h

theorem match_valid {q : ℕ} (σ : Equiv.Perm (Ix q)) : valid (matchCode σ) = true := by
  apply code_valid
  intro i j hij hi
  cases he : σ (.inl i) with
  | inr k => simp [matchCode,he,encode] at hi
  | inl k =>
    have hj : σ (.inl j) = .inl k := (encode_eq_col _ _).mp (by simpa [matchCode,he,encode] using hij.symm)
    exact Sum.inl.inj (σ.injective (he.trans hj.symm))

theorem match_hasCol {q : ℕ} (σ : Equiv.Perm (Ix q)) (j : Fin 4) :
    hasCol (matchCode σ) j = (σ.symm (.inl j)).isLeft := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasCol,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨i,_,hi⟩
    have hh := (encode_eq_col (σ (.inl i)) j).mp hi
    rw [← hh,σ.symm_apply_apply]
    rfl
  · intro h
    cases hh : σ.symm (.inl j) with
    | inr k => simp [hh] at h
    | inl i =>
      refine ⟨i,rows_mem i, (encode_eq_col _ _).mpr ?_⟩
      exact σ.eq_symm_apply.mp hh.symm

private lemma count_eq (p : Code) :
    countStar p = ∑ i, if starAt p i then 1 else 0 := by
  have hn : (rows.filter (starAt p)).Nodup := List.Nodup.filter _ (by decide : rows.Nodup)
  have hv : rows.toFinset = Finset.univ := by decide
  rw [countStar, ← List.toFinset_card_of_nodup hn, List.toFinset_filter,hv,Finset.card_filter]

/-- Number of extra columns reached by extra rows. -/
def extraCount {q : ℕ} (σ : Equiv.Perm (Ix q)) : ℕ :=
  ∑ j : Fin q, if (σ.symm (.inr j)).isRight then 1 else 0

theorem count_partition {q : ℕ} (σ : Equiv.Perm (Ix q)) :
    countStar (matchCode σ) + extraCount σ = q := by
  let blocked (y : Ix q) : ℕ :=
    if (σ.symm y).isLeft && y.isRight then 1 else 0
  have h₁ (i : Fin 4) : blocked (σ (.inl i)) =
      (if (σ (.inl i)).isRight then 1 else 0) := by simp [blocked]
  have h₂ (j : Fin q) : blocked (σ (.inr j)) = 0 := by simp [blocked]
  have h₃ (i : Fin 4) : blocked (.inl i) = 0 := by simp [blocked]
  have h₄ (j : Fin q) : blocked (.inr j) =
      (if (σ.symm (.inr j)).isLeft then 1 else 0) := by simp [blocked]
  have hh := Equiv.sum_comp σ blocked
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at hh
  have hcount : (∑ i : Fin 4, if (σ (.inl i)).isRight then 1 else 0) =
      ∑ j : Fin q, if (σ.symm (.inr j)).isLeft then (1 : ℕ) else 0 := by
    simpa only [h₁,h₂,h₃,h₄,Finset.sum_const_zero,add_zero,zero_add] using hh
  have part (j : Fin q) :
      (if (σ.symm (.inr j)).isLeft then 1 else 0) +
      (if (σ.symm (.inr j)).isRight then 1 else 0) = (1 : ℕ) := by
    cases σ.symm (.inr j) <;> rfl
  rw [count_eq]
  simp only [match_star]
  rw [hcount, extraCount, ← Finset.sum_add_distrib]
  simp only [part, Finset.sum_const, Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]

theorem match_fits {q : ℕ} (σ : Equiv.Perm (Ix q)) : countStar (matchCode σ) ≤ q := by
  have := count_partition σ
  omega

theorem y_length (p : Code) (hv : valid p = true) :
    (rows.filter (fun i => !(starAt p i))).length +
      (rows.filter (fun j => !(hasCol p j))).length = 4 := by
  have hc : ∀ a b c d : Fin 5, let p : Code := ![a,b,c,d];
      valid p = true → (rows.filter (fun i => !(starAt p i))).length +
        (rows.filter (fun j => !(hasCol p j))).length = 4 := by decide
  rw [code_eta p] at hv ⊢
  exact hc _ _ _ _ hv

end TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrders
