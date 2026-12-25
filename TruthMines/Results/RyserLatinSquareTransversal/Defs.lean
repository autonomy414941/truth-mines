module

public import TruthMines.Results.RyserLatinSquareTransversal.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Function.Basic

/-!
# Definitions for Integer Weights, Block Patterns, and Symmetric Transversals of Latin Squares

This module defines Latin squares on `Fin n`, isotopisms and reduction to standard reduced form,
integer cell weights and row/column/symbol margin maps, `k`-weights, odd integer weights,
near `1`-weights with prescribed missing row and column, Pula's cyclic block patterns
(`q`-step type over `ZMod m`), unsigned transversals, Latin subsquares, and autotopisms.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.RyserLatinSquareTransversal

open scoped BigOperators

/-- Isotopic relabeling of a Latin square by row, column, and symbol permutations `ρ, γ, σ`. -/
def relabel {n : ℕ} (L : Fin n → Fin n → Fin n) (ρ γ σ : Equiv.Perm (Fin n))
    (i j : Fin n) : Fin n :=
  σ (L (ρ.symm i) (γ.symm j))

theorem isLatinSquare_relabel {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsLatinSquare L) (ρ γ σ : Equiv.Perm (Fin n)) :
    IsLatinSquare (relabel L ρ γ σ) := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · exact σ.bijective.comp ((hL.1 (ρ.symm i)).comp γ.symm.bijective)
  · change Function.Bijective (fun i => σ (L (ρ.symm i) (γ.symm j)))
    exact σ.bijective.comp ((hL.2 (γ.symm j)).comp ρ.symm.bijective)

theorem relabel_symm {n : ℕ} (L : Fin n → Fin n → Fin n) (ρ γ σ : Equiv.Perm (Fin n)) :
    relabel (relabel L ρ γ σ) ρ.symm γ.symm σ.symm = L := by
  funext i j
  simp [relabel]

/-- Every Latin square of positive order `n` is isotopic to a reduced Latin square. -/
theorem exists_reduced_relabel {n : ℕ} [NeZero n] {L : Fin n → Fin n → Fin n}
    (hL : IsLatinSquare L) :
    ∃ ρ γ σ : Equiv.Perm (Fin n),
      IsLatinSquare (relabel L ρ γ σ) ∧ IsReduced (relabel L ρ γ σ) := by
  classical
  let σ : Equiv.Perm (Fin n) := Equiv.swap (L 0 0) 0
  let L₁ : Fin n → Fin n → Fin n := fun i j => σ (L i j)
  have hL₁_row : ∀ i, Function.Bijective (L₁ i) := fun i => σ.bijective.comp (hL.1 i)
  have hL₁_col : ∀ j, Function.Bijective (fun i => L₁ i j) :=
    fun j => σ.bijective.comp (hL.2 j)
  have hL₁_00 : L₁ 0 0 = 0 := by simp [L₁, σ]
  let γ : Equiv.Perm (Fin n) := Equiv.ofBijective (L₁ 0) (hL₁_row 0)
  let ρ : Equiv.Perm (Fin n) := Equiv.ofBijective (fun i => L₁ i 0) (hL₁_col 0)
  have hγ0 : γ.symm 0 = 0 := by
    apply γ.injective
    simp [γ, hL₁_00]
  have hρ0 : ρ.symm 0 = 0 := by
    apply ρ.injective
    simp [ρ, hL₁_00]
  refine ⟨ρ, γ, σ, isLatinSquare_relabel hL ρ γ σ, ?_, ?_⟩
  · intro i
    change L₁ (ρ.symm i) (γ.symm 0) = i
    rw [hγ0]
    exact Equiv.apply_symm_apply ρ i
  · intro j
    change L₁ (ρ.symm 0) (γ.symm j) = j
    rw [hρ0]
    exact Equiv.apply_symm_apply γ j

/-! ## Cell weights, margins, `k`-weights, and near `1`-weights -/

/-- Transport an integer cell-weight assignment along row and column permutations `ρ, γ`. -/
def relabelWeight {n : ℕ} (w : Fin n → Fin n → ℤ) (ρ γ : Equiv.Perm (Fin n))
    (i j : Fin n) : ℤ :=
  w (ρ.symm i) (γ.symm j)

theorem rowMargin_relabelWeight {n : ℕ} (w : Fin n → Fin n → ℤ)
    (ρ γ : Equiv.Perm (Fin n)) (i : Fin n) :
    rowMargin (relabelWeight w ρ γ) i = rowMargin w (ρ.symm i) := by
  unfold rowMargin relabelWeight
  exact Equiv.sum_comp γ.symm (fun j => w (ρ.symm i) j)

theorem colMargin_relabelWeight {n : ℕ} (w : Fin n → Fin n → ℤ)
    (ρ γ : Equiv.Perm (Fin n)) (j : Fin n) :
    colMargin (relabelWeight w ρ γ) j = colMargin w (γ.symm j) := by
  unfold colMargin relabelWeight
  exact Equiv.sum_comp ρ.symm (fun i => w i (γ.symm j))

theorem symMargin_relabelWeight {n : ℕ} (L : Fin n → Fin n → Fin n)
    (w : Fin n → Fin n → ℤ) (ρ γ σ : Equiv.Perm (Fin n)) (k : Fin n) :
    symMargin (relabel L ρ γ σ) (relabelWeight w ρ γ) k = symMargin L w (σ.symm k) := by
  unfold symMargin relabel relabelWeight
  have h1 : ∀ i : Fin n,
      (∑ j : Fin n, if σ (L (ρ.symm i) (γ.symm j)) = k then w (ρ.symm i) (γ.symm j) else 0) =
      (∑ j : Fin n, if L (ρ.symm i) j = σ.symm k then w (ρ.symm i) j else 0) := by
    intro i
    rw [Equiv.sum_comp γ.symm (fun j => if σ (L (ρ.symm i) j) = k then w (ρ.symm i) j else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq : (σ (L (ρ.symm i) j) = k) ↔ (L (ρ.symm i) j = σ.symm k) :=
      (Equiv.eq_symm_apply σ).symm
    by_cases h : L (ρ.symm i) j = σ.symm k
    · simp [h]
    · simp [h, mt heq.mp h]
  simp_rw [h1]
  exact Equiv.sum_comp ρ.symm (fun i => ∑ j : Fin n, if L i j = σ.symm k then w i j else 0)

theorem attainableMargins_relabel_iff {n : ℕ} (L : Fin n → Fin n → Fin n)
    (ρ γ σ : Equiv.Perm (Fin n)) (u v s : Fin n → ℤ) :
    AttainableMargins (relabel L ρ γ σ) u v s ↔
      AttainableMargins L (u ∘ ρ) (v ∘ γ) (s ∘ σ) := by
  constructor
  · rintro ⟨w, hu, hv, hs⟩
    refine ⟨relabelWeight w ρ.symm γ.symm, ?_, ?_, ?_⟩
    · funext i
      rw [rowMargin_relabelWeight]
      simpa using congrFun hu (ρ i)
    · funext j
      rw [colMargin_relabelWeight]
      simpa using congrFun hv (γ j)
    · funext k
      have hsym := symMargin_relabelWeight (relabel L ρ γ σ) w ρ.symm γ.symm σ.symm k
      rw [relabel_symm] at hsym
      rw [hsym]
      simpa using congrFun hs (σ k)
  · rintro ⟨w, hu, hv, hs⟩
    refine ⟨relabelWeight w ρ γ, ?_, ?_, ?_⟩
    · funext i
      rw [rowMargin_relabelWeight, hu]
      simp
    · funext j
      rw [colMargin_relabelWeight, hv]
      simp
    · funext k
      rw [symMargin_relabelWeight, hs]
      simp

theorem hasKWeight_relabel_iff {n : ℕ} (L : Fin n → Fin n → Fin n)
    (ρ γ σ : Equiv.Perm (Fin n)) (k : ℤ) :
    HasKWeight (relabel L ρ γ σ) k ↔ HasKWeight L k :=
  attainableMargins_relabel_iff L ρ γ σ (fun _ => k) (fun _ => k) (fun _ => k)

theorem hasOddWeight_relabel_iff {n : ℕ} (L : Fin n → Fin n → Fin n)
    (ρ γ σ : Equiv.Perm (Fin n)) :
    HasOddWeight (relabel L ρ γ σ) ↔ HasOddWeight L := by
  unfold HasOddWeight
  exact exists_congr fun k => and_congr_right fun _ => hasKWeight_relabel_iff L ρ γ σ k

theorem nearOneVec_comp_equiv {n : ℕ} (x₀ : Fin n) (τ : Equiv.Perm (Fin n)) :
    nearOneVec x₀ ∘ τ = nearOneVec (τ.symm x₀) := by
  funext x
  simp only [Function.comp_apply, nearOneVec, (Equiv.eq_symm_apply τ).symm]

theorem hasNearOneWeight_relabel_iff {n : ℕ} (L : Fin n → Fin n → Fin n)
    (ρ γ σ : Equiv.Perm (Fin n)) (i₀ j₀ : Fin n) :
    HasNearOneWeight (relabel L ρ γ σ) i₀ j₀ ↔
      HasNearOneWeight L (ρ.symm i₀) (γ.symm j₀) := by
  constructor
  · rintro ⟨k₀, hatt⟩
    refine ⟨σ.symm k₀, ?_⟩
    rw [attainableMargins_relabel_iff, nearOneVec_comp_equiv, nearOneVec_comp_equiv,
      nearOneVec_comp_equiv] at hatt
    exact hatt
  · rintro ⟨k₀, hatt⟩
    refine ⟨σ k₀, ?_⟩
    rw [attainableMargins_relabel_iff, nearOneVec_comp_equiv, nearOneVec_comp_equiv,
      nearOneVec_comp_equiv, Equiv.symm_apply_apply]
    exact hatt

/-! ## Cyclic block patterns (`q`-step type over `ZMod m`) -/

/-- Once `L` is a Latin square and `(σ (L i j)).1 = (ρ i).1 + (γ j).1`, every `q × q` block is
automatically a Latin square on its symbol fiber. -/
theorem hasCyclicBlockPattern_of_equivs {n m q : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsLatinSquare L) (hm : 1 ≤ m) (hq : 1 ≤ q) (hn : n = m * q)
    (ρ γ σ : Fin n ≃ ZMod m × Fin q)
    (hadd : ∀ i j : Fin n, (σ (L i j)).1 = (ρ i).1 + (γ j).1) :
    HasCyclicBlockPattern L m q := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨hm, hq, hn, ρ, γ, σ, hadd, fun x y => ⟨fun r => ?_, fun c => ?_⟩⟩
  · refine Finite.injective_iff_bijective.mp fun c₁ c₂ heq => ?_
    have hfst₁ : (σ (L (ρ.symm (x, r)) (γ.symm (y, c₁)))).1 = x + y := by
      simpa using hadd (ρ.symm (x, r)) (γ.symm (y, c₁))
    have hfst₂ : (σ (L (ρ.symm (x, r)) (γ.symm (y, c₂)))).1 = x + y := by
      simpa using hadd (ρ.symm (x, r)) (γ.symm (y, c₂))
    have hpair : σ (L (ρ.symm (x, r)) (γ.symm (y, c₁))) =
        σ (L (ρ.symm (x, r)) (γ.symm (y, c₂))) :=
      Prod.ext (hfst₁.trans hfst₂.symm) heq
    have hinj := (hL.1 (ρ.symm (x, r))).1 (σ.injective hpair)
    exact (Prod.mk.inj (γ.symm.injective hinj)).2
  · refine Finite.injective_iff_bijective.mp fun r₁ r₂ heq => ?_
    have hfst₁ : (σ (L (ρ.symm (x, r₁)) (γ.symm (y, c)))).1 = x + y := by
      simpa using hadd (ρ.symm (x, r₁)) (γ.symm (y, c))
    have hfst₂ : (σ (L (ρ.symm (x, r₂)) (γ.symm (y, c)))).1 = x + y := by
      simpa using hadd (ρ.symm (x, r₂)) (γ.symm (y, c))
    have hpair : σ (L (ρ.symm (x, r₁)) (γ.symm (y, c))) =
        σ (L (ρ.symm (x, r₂)) (γ.symm (y, c))) :=
      Prod.ext (hfst₁.trans hfst₂.symm) heq
    have hinj := (hL.2 (γ.symm (y, c))).1 (σ.injective hpair)
    exact (Prod.mk.inj (ρ.symm.injective hinj)).2

theorem hasCyclicBlockPattern_relabel_iff {n m q : ℕ} (L : Fin n → Fin n → Fin n)
    (ρ₀ γ₀ σ₀ : Equiv.Perm (Fin n)) :
    HasCyclicBlockPattern (relabel L ρ₀ γ₀ σ₀) m q ↔ HasCyclicBlockPattern L m q := by
  constructor
  · rintro ⟨hm, hq, hn, ρ, γ, σ, hadd, hsub⟩
    refine ⟨hm, hq, hn, ρ₀.trans ρ, γ₀.trans γ, σ₀.trans σ, ?_, ?_⟩
    · intro i j
      simpa [relabel] using hadd (ρ₀ i) (γ₀ j)
    · intro x y
      simpa [relabel] using hsub x y
  · rintro ⟨hm, hq, hn, ρ, γ, σ, hadd, hsub⟩
    refine ⟨hm, hq, hn, ρ₀.symm.trans ρ, γ₀.symm.trans γ, σ₀.symm.trans σ, ?_, ?_⟩
    · intro i j
      simpa [relabel] using hadd (ρ₀.symm i) (γ₀.symm j)
    · intro x y
      simpa [relabel] using hsub x y

/-! ## Transversals, Latin subsquares, and autotopisms -/

end TruthMines.Results.RyserLatinSquareTransversal
