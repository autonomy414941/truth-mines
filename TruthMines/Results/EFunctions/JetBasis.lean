module

public import TruthMines.Results.EFunctions.JetRank

/-! # A rational basis chosen among derivative values -/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Module Finset PowerSeries

variable {d s : ℕ} {F : Fin d → Series}

def derivativeValues (F : Fin d → Series) (i : Fin d × ℕ) :=
  value (derivative^[i.2] (F i.1))

structure JetBasis (F : Fin d → Series) (s : ℕ) where
  index : Fin s → Fin d × ℕ
  independent : LinearIndependent ℚ (derivativeValues F ∘ index)
  spans : ∀ i, derivativeValues F i ∈ Submodule.span ℚ (Set.range (derivativeValues F ∘ index))

lemma select_basis (F : Fin d → Series) :
    (∃ i : Fin d → Fin d × ℕ, LinearIndependent ℚ (derivativeValues F ∘ i)) ∨
      ∃ s < d, Nonempty (JetBasis F s) := by
  classical
  let P (n : ℕ) := ∃ i : Fin n → Fin d × ℕ, LinearIndependent ℚ (derivativeValues F ∘ i)
  have h0 : P 0 := ⟨Fin.elim0,linearIndependent_empty_type⟩
  let s := Nat.findGreatest P d
  have hs : P s := Nat.findGreatest_spec (Nat.zero_le _) h0
  rcases (Nat.findGreatest_le (P := P) d).eq_or_lt with he|hl
  · exact Or.inl (show P d from he ▸ hs)
  obtain ⟨i,hi⟩ := hs
  refine Or.inr ⟨s,hl,⟨⟨i,hi,fun j => ?_⟩⟩⟩
  by_contra hn
  apply Nat.findGreatest_is_greatest (P := P) (n := d) (Nat.lt_succ_self s) hl
  refine ⟨Fin.cons j i,?_⟩
  have he : derivativeValues F ∘ (Fin.cons j i : Fin (s+1) → Fin d × ℕ) =
      Fin.cons (derivativeValues F j) (derivativeValues F ∘ i) := by
    funext k
    cases k using Fin.cases <;> simp
  rw [he]
  exact hi.finCons hn

variable {V : Submodule ℚ ℂ}

private lemma values_add {x y : Series} (hx : Arithmetic x) (hy : Arithmetic y) (n : ℕ) :
    value (derivative^[n] (x+y)) =
      value (derivative^[n] x) + value (derivative^[n] y) := by
  induction n generalizing x y with
  | zero => exact value_add hx hy
  | succ n ih =>
    simp only [Function.iterate_succ_apply, map_add]
    exact ih hx.deriv hy.deriv

private lemma values_smul {x : Series} (hx : Arithmetic x)
    (h : ∀ m, value (derivative^[m] x) ∈ V) (p : Poly) (k : ℕ) :
    value (derivative^[k] (p • x)) ∈ V := by
  induction k generalizing x p with
  | zero =>
    rw [Function.iterate_zero_apply,value_smul p hx,← Rat.smul_def]
    exact V.smul_mem _ (h 0)
  | succ k ih =>
    rw [Function.iterate_succ_apply,deriv_smul,values_add (hx.smul _) (hx.deriv.smul _)]
    exact V.add_mem (ih hx h _) (ih hx.deriv (fun m => h (m+1)) _)

lemma values_span (hf : ∀ i, Arithmetic (F i))
    (h : ∀ i, derivativeValues F i ∈ V) (p : Fin d → Poly) (k : ℕ) :
    value (derivative^[k] (testRow F p)) ∈ V := by
  have he : testRow F p ∈ Submodule.span Poly (Set.range F) :=
    (Submodule.mem_span_range_iff_exists_fun Poly).mpr ⟨p,rfl⟩
  suffices hh : ∀ x ∈ Submodule.span Poly (Set.range F), Arithmetic x ∧
      ∀ n, value (derivative^[n] x) ∈ V from (hh _ he).2 k
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact ⟨hf i,fun n => h (i,n)⟩
  | zero =>
    refine ⟨arithmetic_zero,fun n => ?_⟩
    have hz : derivative^[n] (0 : Series) = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',ih,map_zero]
    simp [hz,value]
  | add x y _ _ ih ih' =>
    exact ⟨ih.1.add ih'.1,fun n => by
      rw [values_add ih.1 ih'.1]
      exact V.add_mem (ih.2 n) (ih'.2 n)⟩
  | smul p x _ ih => exact ⟨ih.1.smul p,values_smul ih.1 ih.2 p⟩

namespace JetBasis

variable (b : JetBasis F s)

def vector := derivativeValues F ∘ b.index

def form (j : Fin s) : ℂ →ₗ[ℚ] ℚ :=
  ((Basis.span b.independent).coord j).exists_extend.choose

lemma form_self (i j : Fin s) : b.form i (b.vector j) = if j = i then 1 else 0 := by
  have h := LinearMap.congr_fun ((Basis.span b.independent).coord i).exists_extend.choose_spec
    ((Basis.span b.independent) j)
  rw [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply] at h
  rw [LinearMap.comp_apply, Basis.span_apply] at h
  exact h

lemma expand {x : ℂ} (hx : x ∈ Submodule.span ℚ (Set.range b.vector)) :
    ∑ i, (↑(b.form i x) : ℂ) * b.vector i = x := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hx
  exact sum_congr rfl fun i _ => by
    simp only [map_sum,map_smul,smul_eq_mul,b.form_self]
    simp [mul_ite,Rat.smul_def]

end JetBasis
end TruthMines.EFunctions
