module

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

namespace TruthMines.RyserLatinSquareTransversal

open scoped BigOperators

/-- A Latin square of order `n` is an `n × n` array over `Fin n` in which every row and every
column is a permutation of `Fin n`. -/
def IsLatinSquare {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ i : Fin n, Function.Bijective (L i)) ∧
  (∀ j : Fin n, Function.Bijective (fun i => L i j))

/-- A Latin square of positive order `n` is reduced if its `0`-th column and `0`-th row are the
identity on `Fin n`. -/
def IsReduced {n : ℕ} [NeZero n] (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ i : Fin n, L i 0 = i) ∧ (∀ j : Fin n, L 0 j = j)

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

/-- Row margin `u_i = ∑_j w_{i,j}` of an integer cell-weight assignment `w`. -/
def rowMargin {n : ℕ} (w : Fin n → Fin n → ℤ) (i : Fin n) : ℤ :=
  ∑ j : Fin n, w i j

/-- Column margin `v_j = ∑_i w_{i,j}` of an integer cell-weight assignment `w`. -/
def colMargin {n : ℕ} (w : Fin n → Fin n → ℤ) (j : Fin n) : ℤ :=
  ∑ i : Fin n, w i j

/-- Symbol margin `s_k = ∑_{L(i,j)=k} w_{i,j}` of an integer cell-weight assignment `w`. -/
def symMargin {n : ℕ} (L : Fin n → Fin n → Fin n) (w : Fin n → Fin n → ℤ) (k : Fin n) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, if L i j = k then w i j else 0

/-- `HasMargins L w u v s` asserts that `w` has row sums `u`, column sums `v`, and symbol sums `s`. -/
def HasMargins {n : ℕ} (L : Fin n → Fin n → Fin n) (w : Fin n → Fin n → ℤ)
    (u v s : Fin n → ℤ) : Prop :=
  rowMargin w = u ∧ colMargin w = v ∧ symMargin L w = s

/-- `AttainableMargins L u v s` asserts the existence of an integer cell-weight assignment realizing
prescribed row, column, and symbol margins `(u, v, s)`. -/
def AttainableMargins {n : ℕ} (L : Fin n → Fin n → Fin n) (u v s : Fin n → ℤ) : Prop :=
  ∃ w : Fin n → Fin n → ℤ, HasMargins L w u v s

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

/-- An integer `k`-weight on `L` (Pula, 2010) is an integer cell-weight assignment whose row,
column, and symbol margins are all equal to `k`. -/
def IsKWeight {n : ℕ} (L : Fin n → Fin n → Fin n) (w : Fin n → Fin n → ℤ) (k : ℤ) : Prop :=
  HasMargins L w (fun _ => k) (fun _ => k) (fun _ => k)

/-- `HasKWeight L k` asserts that `L` admits an integer `k`-weight. -/
def HasKWeight {n : ℕ} (L : Fin n → Fin n → Fin n) (k : ℤ) : Prop :=
  AttainableMargins L (fun _ => k) (fun _ => k) (fun _ => k)

/-- `HasOddWeight L` asserts that `L` admits an integer `k`-weight for some odd integer `k`. -/
def HasOddWeight {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  ∃ k : ℤ, Odd k ∧ HasKWeight L k

theorem hasKWeight_relabel_iff {n : ℕ} (L : Fin n → Fin n → Fin n)
    (ρ γ σ : Equiv.Perm (Fin n)) (k : ℤ) :
    HasKWeight (relabel L ρ γ σ) k ↔ HasKWeight L k :=
  attainableMargins_relabel_iff L ρ γ σ (fun _ => k) (fun _ => k) (fun _ => k)

theorem hasOddWeight_relabel_iff {n : ℕ} (L : Fin n → Fin n → Fin n)
    (ρ γ σ : Equiv.Perm (Fin n)) :
    HasOddWeight (relabel L ρ γ σ) ↔ HasOddWeight L := by
  unfold HasOddWeight
  exact exists_congr fun k => and_congr_right fun _ => hasKWeight_relabel_iff L ρ γ σ k

/-- Margin vector equal to `1` everywhere except `0` at the missing coordinate `x₀`. -/
def nearOneVec {n : ℕ} (x₀ : Fin n) (x : Fin n) : ℤ :=
  if x = x₀ then 0 else 1

/-- `IsNearOneWeightAt L w i₀ j₀ k₀` asserts that `w` is an integer near `1`-weight on `L`
missing row `i₀`, column `j₀`, and symbol `k₀`. -/
def IsNearOneWeightAt {n : ℕ} (L : Fin n → Fin n → Fin n) (w : Fin n → Fin n → ℤ)
    (i₀ j₀ k₀ : Fin n) : Prop :=
  HasMargins L w (nearOneVec i₀) (nearOneVec j₀) (nearOneVec k₀)

/-- `HasNearOneWeight L i₀ j₀` asserts that `L` admits an integer near `1`-weight missing
prescribed row `i₀`, prescribed column `j₀`, and some symbol `k₀`. -/
def HasNearOneWeight {n : ℕ} (L : Fin n → Fin n → Fin n) (i₀ j₀ : Fin n) : Prop :=
  ∃ k₀ : Fin n, AttainableMargins L (nearOneVec i₀) (nearOneVec j₀) (nearOneVec k₀)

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

/-- `HasCyclicBlockPattern L m q` formalizes Pula's `q`-block pattern of `(ℤ_m, +)` (`q`-step type):
`n = m * q` with `m, q ≥ 1`, and rows, columns, and symbols admit `ZMod m × Fin q` block
coordinates `ρ, γ, σ` such that every cell `(i, j)` in block `(x, y)` carries a symbol in block
`x + y` and every `q × q` block `A_{x,y}` is itself a Latin square on its symbol fiber. -/
def HasCyclicBlockPattern {n : ℕ} (L : Fin n → Fin n → Fin n) (m q : ℕ) : Prop :=
  1 ≤ m ∧ 1 ≤ q ∧ n = m * q ∧
    ∃ (ρ γ σ : Fin n ≃ ZMod m × Fin q),
      (∀ i j : Fin n, (σ (L i j)).1 = (ρ i).1 + (γ j).1) ∧
      (∀ x y : ZMod m,
        IsLatinSquare (fun r c : Fin q => (σ (L (ρ.symm (x, r)) (γ.symm (y, c)))).2))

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

/-- A transversal of `L` is given by a column-selection permutation `c : Fin n → Fin n` whose
selected symbols `i ↦ L i (c i)` also form a permutation of `Fin n`. -/
def IsTransversal {n : ℕ} (L : Fin n → Fin n → Fin n) (c : Fin n → Fin n) : Prop :=
  Function.Bijective c ∧ Function.Bijective (fun i => L i (c i))

/-- `HasTransversal L` asserts that `L` possesses a full transversal (`1`-plex). -/
def HasTransversal {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  ∃ c : Fin n → Fin n, IsTransversal L c

/-- `(R, C, S)` is a Latin subsquare of `L` if `|R| = |C| = |S|` and `L` maps `R × C` into `S`. -/
def IsLatinSubsquare {n : ℕ} (L : Fin n → Fin n → Fin n)
    (R C S : Finset (Fin n)) : Prop :=
  R.card = C.card ∧ C.card = S.card ∧ ∀ i ∈ R, ∀ j ∈ C, L i j ∈ S

/-- A Latin subsquare `(R, C, S)` has a transversal if there is a map `c : Fin n → Fin n` sending
`R` bijectively onto `C` such that `i ↦ L i (c i)` sends `R` bijectively onto `S`. -/
def SubsquareHasTransversal {n : ℕ} (L : Fin n → Fin n → Fin n)
    (R C S : Finset (Fin n)) : Prop :=
  ∃ c : Fin n → Fin n,
    Set.BijOn c (R : Set (Fin n)) (C : Set (Fin n)) ∧
    Set.BijOn (fun i => L i (c i)) (R : Set (Fin n)) (S : Set (Fin n))

/-- `(α, β, γ)` is an autotopism of `L` if `L (α i) (β j) = γ (L i j)` for all `i, j`. -/
def IsAutotopism {n : ℕ} (L : Fin n → Fin n → Fin n)
    (α β γ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, L (α i) (β j) = γ (L i j)

end TruthMines.RyserLatinSquareTransversal
