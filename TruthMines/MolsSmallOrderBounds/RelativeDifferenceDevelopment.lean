import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel
import TruthMines.MolsSmallOrderBounds.Defs

/-!
# Relative Difference Matrix Development, Hole Filling, and Row-Quotient Width Barriers

This module develops two complementary components for small-order MOLS bounds:

1. **Row-Quotient Width Barriers**:
   - Any pure index-1 `(G, K)`-relative difference matrix `RDM(w, 1; G, K)` satisfies
     `w ≤ [G : K] = Fintype.card (G ⧸ K)` (hence at most `[G : K] - 2` MOLS).
   - Any single-infinity `(G, K)`-relative difference matrix `RDM*(w, 1; G, K)` (at most one
     `∞` symbol per row) satisfies `w ≤ Fintype.card (G ⧸ K) + 1` (hence at most `[G : K] - 1`
     MOLS), proving unconditionally that single-infinity `K`-hole RDMs over groups of order
     `h * q` with `|K| = h` cannot surpass `q - 1` MOLS (for instance blocking `n = 57` at
     `(h, q) = (8, 7)` from reaching `7` MOLS and `n = 145, 177, 209` at `h = 16, q ∈ {9, 11, 13}`
     from surpassing `8, 10, 12` MOLS).
2. **Direct-Product RDM + Punctured Hole-Filling Engine**:
   - Develops any `(K × F, K × {0})`-relative difference matrix together with a punctured
     `OrthogonalArray β (h + 1) (k + 2)` into an `OrthogonalArray` of order `h * q + 1` and width
     `k + 2`, yielding `k ≤ maxMOLS (h * q + 1)`.
   - Provides a fast pure-kernel `checkQuadSeed` criterion for quadratic-character RDM seeds
     `(H, Y)` of size `2h × (k + 2)` and a linear-slope projective OA builder `linearSlopeOA`
     for finite-field hole arrays (`GF(8)`, `GF(9)`, `GF(p)`).
-/

set_option autoImplicit false

namespace TruthMines.MolsSmallOrderBounds

/-! ## Section 1: Row-Quotient Width Barriers for Pure and Single-Infinity RDMs -/

/-- A pure index-1 relative difference matrix `RDM(w, 1; G, K)` over an additive abelian group `G`
relative to an additive subgroup `K`: for every pair of distinct columns `i ≠ j`, the column
differences `D_{r,j} - D_{r,i}` avoid `K` and are pairwise distinct across rows `r : ρ`. -/
structure RelativeDifferenceMatrix (ρ : Type*) [Fintype ρ] (G : Type*) [AddCommGroup G]
    (K : AddSubgroup G) (w : ℕ) where
  entry : ρ → Fin w → G
  diff_not_mem : ∀ r : ρ, ∀ i j : Fin w, i ≠ j → entry r j - entry r i ∉ K
  diff_injective : ∀ i j : Fin w, i ≠ j →
    Function.Injective (fun r : ρ => entry r j - entry r i)

/-- **Pure RDM Row-Quotient Width Barrier**: In any nonempty `(G, K)`-relative difference matrix,
projecting any row modulo `K` injects `Fin w` into `G ⧸ K`, forcing `w ≤ |G ⧸ K|`. -/
theorem RelativeDifferenceMatrix.width_le_quotient_card
    {ρ : Type*} [Fintype ρ] [Nonempty ρ] {G : Type*} [AddCommGroup G]
    (K : AddSubgroup G) [Fintype (G ⧸ K)] {w : ℕ}
    (D : RelativeDifferenceMatrix ρ G K w) :
    w ≤ Fintype.card (G ⧸ K) := by
  classical
  obtain ⟨r⟩ := ‹Nonempty ρ›
  have hinj : Function.Injective (fun j : Fin w => (D.entry r j : G ⧸ K)) := by
    intro i j hij
    by_contra hne
    have hmem : D.entry r j - D.entry r i ∈ K :=
      QuotientAddGroup.eq_iff_sub_mem.mp hij.symm
    exact D.diff_not_mem r i j hne hmem
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj

/-- Corollary for MOLS count `k` (`w = k + 2`) extracted from a pure `(G, K)`-RDM. -/
theorem RelativeDifferenceMatrix.mols_le_quotient_sub_two
    {ρ : Type*} [Fintype ρ] [Nonempty ρ] {G : Type*} [AddCommGroup G]
    (K : AddSubgroup G) [Fintype (G ⧸ K)] {k : ℕ}
    (D : RelativeDifferenceMatrix ρ G K (k + 2)) :
    k ≤ Fintype.card (G ⧸ K) - 2 := by
  have hw := D.width_le_quotient_card K
  omega

/-- A single-infinity relative difference matrix `RDM*(w, 1; G, K)` with entries in `Option G`
(`none` denoting `∞`), where no row contains two `∞` entries (as translating by `|G| > 1` would
repeat `(∞, ∞)`) and every pair of finite entries in the same row has difference outside `K`. -/
structure SingleInfinityRDM (ρ : Type*) [Fintype ρ] (G : Type*) [AddCommGroup G]
    (K : AddSubgroup G) (w : ℕ) where
  entry : ρ → Fin w → Option G
  no_double_infinity : ∀ r : ρ, ∀ i j : Fin w, i ≠ j → entry r i = none → entry r j ≠ none
  finite_diff_not_mem : ∀ r : ρ, ∀ i j : Fin w, i ≠ j → ∀ x y : G,
    entry r i = some x → entry r j = some y → y - x ∉ K

/-- **Single-Infinity RDM Row-Quotient Width Barrier**: Projecting any row of a nonempty
single-infinity `(G, K)`-RDM to `Option (G ⧸ K)` is injective, forcing
`w ≤ |G ⧸ K| + 1`. -/
theorem SingleInfinityRDM.width_le_quotient_card_succ
    {ρ : Type*} [Fintype ρ] [Nonempty ρ] {G : Type*} [AddCommGroup G]
    (K : AddSubgroup G) [Fintype (G ⧸ K)] {w : ℕ}
    (D : SingleInfinityRDM ρ G K w) :
    w ≤ Fintype.card (G ⧸ K) + 1 := by
  classical
  obtain ⟨r⟩ := ‹Nonempty ρ›
  let proj : Fin w → Option (G ⧸ K) := fun j => (D.entry r j).map QuotientAddGroup.mk
  have hinj : Function.Injective proj := by
    intro i j hij
    by_contra hne
    cases hi : D.entry r i with
    | none =>
      cases hj : D.entry r j with
      | none => exact D.no_double_infinity r i j hne hi hj
      | some y =>
        simp [proj, hi, hj] at hij
    | some x =>
      cases hj : D.entry r j with
      | none =>
        simp [proj, hi, hj] at hij
      | some y =>
        have hq : (x : G ⧸ K) = (y : G ⧸ K) := by
          simpa [proj, hi, hj] using hij
        have hmem : y - x ∈ K := QuotientAddGroup.eq_iff_sub_mem.mp hq.symm
        exact D.finite_diff_not_mem r i j hne x y hi hj hmem
  have hcard := Fintype.card_le_of_injective proj hinj
  simpa [Fintype.card_fin, Fintype.card_option] using hcard

/-- Any single-infinity `(G, K)`-RDM of width `k + 2` satisfies `k ≤ |G ⧸ K| - 1`. -/
theorem SingleInfinityRDM.mols_le_quotient_sub_one
    {ρ : Type*} [Fintype ρ] [Nonempty ρ] {G : Type*} [AddCommGroup G]
    (K : AddSubgroup G) [Fintype (G ⧸ K)] {k : ℕ}
    (D : SingleInfinityRDM ρ G K (k + 2)) :
    k ≤ Fintype.card (G ⧸ K) - 1 := by
  have hw := D.width_le_quotient_card_succ K
  omega

/-! ## Section 2: Linear-Slope Projective Orthogonal Arrays for Finite-Field Holes -/

/-- Entry of a projective linear-slope array on `E × E` with width `k + 2`: column `0` is `x`,
column `1` is `y`, and column `s + 2` is `x + L s y`. -/
def linearSlopeEntry {E : Type*} [AddCommGroup E] {k : ℕ}
    (L : Fin k → E → E) (p : E × E) (c : Fin (k + 2)) : E :=
  if h0 : c.1 = 0 then p.1
  else if h1 : c.1 = 1 then p.2
  else L ⟨c.1 - 2, by omega⟩ p.2 + p.1

/-- Decidable check that `L : Fin k → E → E` is a family of pairwise difference-anisotropic
additive endomorphisms on a finite additive abelian group `E`. -/
def checkLinearSlopes {E : Type*} [AddCommGroup E] [Fintype E] [DecidableEq E]
    {m k : ℕ} (eE : E ≃ Fin m) (L : Fin k → E → E) : Bool :=
  ((List.finRange k).all fun s =>
    decide (L s 0 = 0) &&
    ((List.finRange m).all fun u =>
      (List.finRange m).all fun v =>
        decide (L s (eE.symm u) - L s (eE.symm v) = L s (eE.symm u - eE.symm v))) &&
    ((List.finRange m).all fun u =>
      decide (L s (eE.symm u) = 0 → eE.symm u = 0))) &&
  ((List.finRange k).all fun a =>
    (List.finRange k).all fun b =>
      if a ≠ b then
        (List.finRange m).all fun u =>
          decide (L a (eE.symm u) = L b (eE.symm u) → eE.symm u = 0)
      else true)

/-- Constructing an `OrthogonalArray (E × E) m (k + 2)` from pairwise difference-anisotropic
additive endomorphisms `L : Fin k → E → E`. Moreover, if `eE 0 = 0`, the base row `(0, 0)` maps
every column to `0`. -/
noncomputable def linearSlopeOA {E : Type*} [AddCommGroup E] [Fintype E]
    {m k : ℕ} (eE : E ≃ Fin m) (L : Fin k → E → E)
    (hsub : ∀ s : Fin k, ∀ y₁ y₂ : E, L s y₁ - L s y₂ = L s (y₁ - y₂))
    (hinj : ∀ s : Fin k, ∀ y : E, L s y = 0 → y = 0)
    (hdiff : ∀ a b : Fin k, a ≠ b → ∀ y : E, L a y = L b y → y = 0) :
    OrthogonalArray (E × E) m (k + 2) where
  entry := fun p c => eE (linearSlopeEntry L p c)
  pair_bijective := by
    intro i j hij
    let rawPair : E × E → E × E := fun p => (linearSlopeEntry L p i, linearSlopeEntry L p j)
    have hraw_inj : Function.Injective rawPair := by
      rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hEq
      have hiEq : linearSlopeEntry L (x₁, y₁) i = linearSlopeEntry L (x₂, y₂) i :=
        congrArg Prod.fst hEq
      have hjEq : linearSlopeEntry L (x₁, y₁) j = linearSlopeEntry L (x₂, y₂) j :=
        congrArg Prod.snd hEq
      by_cases hi0 : i.1 = 0
      · have hx : x₁ = x₂ := by simpa [linearSlopeEntry, hi0] using hiEq
        subst hx
        by_cases hj0 : j.1 = 0
        · exfalso; exact hij (Fin.ext (hi0.trans hj0.symm))
        · by_cases hj1 : j.1 = 1
          · have hy : y₁ = y₂ := by simpa [linearSlopeEntry, hj0, hj1] using hjEq
            subst hy; rfl
          · have hL : L ⟨j.1 - 2, by omega⟩ y₁ + x₁ = L ⟨j.1 - 2, by omega⟩ y₂ + x₁ := by
              simpa [linearSlopeEntry, hj0, hj1] using hjEq
            have hL' : L ⟨j.1 - 2, by omega⟩ y₁ = L ⟨j.1 - 2, by omega⟩ y₂ :=
              add_right_cancel hL
            have hsub0 : L ⟨j.1 - 2, by omega⟩ (y₁ - y₂) = 0 := by
              rw [← hsub]; exact sub_eq_zero.mpr hL'
            have hy : y₁ = y₂ := sub_eq_zero.mp (hinj _ _ hsub0)
            subst hy; rfl
      · by_cases hi1 : i.1 = 1
        · have hy : y₁ = y₂ := by simpa [linearSlopeEntry, hi0, hi1] using hiEq
          subst hy
          by_cases hj0 : j.1 = 0
          · have hx : x₁ = x₂ := by simpa [linearSlopeEntry, hj0] using hjEq
            subst hx; rfl
          · by_cases hj1 : j.1 = 1
            · exfalso; exact hij (Fin.ext (hi1.trans hj1.symm))
            · have hL : L ⟨j.1 - 2, by omega⟩ y₁ + x₁ = L ⟨j.1 - 2, by omega⟩ y₁ + x₂ := by
                simpa [linearSlopeEntry, hj0, hj1] using hjEq
              have hx : x₁ = x₂ := add_left_cancel hL
              subst hx; rfl
        · have hiL : L ⟨i.1 - 2, by omega⟩ y₁ + x₁ = L ⟨i.1 - 2, by omega⟩ y₂ + x₂ := by
            simpa [linearSlopeEntry, hi0, hi1] using hiEq
          by_cases hj0 : j.1 = 0
          · have hx : x₁ = x₂ := by simpa [linearSlopeEntry, hj0] using hjEq
            subst hx
            have hL' : L ⟨i.1 - 2, by omega⟩ y₁ = L ⟨i.1 - 2, by omega⟩ y₂ :=
              add_right_cancel hiL
            have hsub0 : L ⟨i.1 - 2, by omega⟩ (y₁ - y₂) = 0 := by
              rw [← hsub]; exact sub_eq_zero.mpr hL'
            have hy : y₁ = y₂ := sub_eq_zero.mp (hinj _ _ hsub0)
            subst hy; rfl
          · by_cases hj1 : j.1 = 1
            · have hy : y₁ = y₂ := by simpa [linearSlopeEntry, hj0, hj1] using hjEq
              subst hy
              have hx : x₁ = x₂ := add_left_cancel hiL
              subst hx; rfl
            · let a : Fin k := ⟨i.1 - 2, by omega⟩
              let b : Fin k := ⟨j.1 - 2, by omega⟩
              change L a y₁ + x₁ = L a y₂ + x₂ at hiL
              have hjL : L b y₁ + x₁ = L b y₂ + x₂ := by
                simpa [linearSlopeEntry, hj0, hj1, b] using hjEq
              have hab : a ≠ b := by
                intro h
                have hv : i.1 - 2 = j.1 - 2 := congrArg Fin.val h
                exact hij (Fin.ext (by omega))
              have hdiffEq : L a (y₁ - y₂) = L b (y₁ - y₂) := by
                rw [← hsub, ← hsub]
                have ha0 : (L a y₁ - L a y₂) + (x₁ - x₂) = 0 := by
                  calc (L a y₁ - L a y₂) + (x₁ - x₂) = (L a y₁ + x₁) - (L a y₂ + x₂) := by abel
                    _ = 0 := sub_eq_zero.mpr hiL
                have hb0 : (L b y₁ - L b y₂) + (x₁ - x₂) = 0 := by
                  calc (L b y₁ - L b y₂) + (x₁ - x₂) = (L b y₁ + x₁) - (L b y₂ + x₂) := by abel
                    _ = 0 := sub_eq_zero.mpr hjL
                exact add_right_cancel (ha0.trans hb0.symm)
              have hy : y₁ = y₂ := sub_eq_zero.mp (hdiff a b hab (y₁ - y₂) hdiffEq)
              subst hy
              have hx : x₁ = x₂ := add_left_cancel hiL
              subst hx; rfl
    have hraw_bij : Function.Bijective rawPair := Finite.injective_iff_bijective.mp hraw_inj
    exact (eE.prodCongr eE).bijective.comp hraw_bij

/-- Soundness wrapper building `linearSlopeOA` directly from `checkLinearSlopes eE L = true`. -/
noncomputable def linearSlopeOAOfCheck {E : Type*} [AddCommGroup E] [Fintype E] [DecidableEq E]
    {m k : ℕ} (eE : E ≃ Fin m) (L : Fin k → E → E)
    (hchk : checkLinearSlopes eE L = true) :
    OrthogonalArray (E × E) m (k + 2) := by
  unfold checkLinearSlopes at hchk
  rcases Bool.and_eq_true_iff.mp hchk with ⟨h1, h2⟩
  refine linearSlopeOA eE L ?_ ?_ ?_
  · intro s y₁ y₂
    have hs := List.all_eq_true.mp h1 s (List.mem_finRange s)
    rcases Bool.and_eq_true_iff.mp hs with ⟨hs12, _⟩
    rcases Bool.and_eq_true_iff.mp hs12 with ⟨_, hs2⟩
    have hu := List.all_eq_true.mp hs2 (eE y₁) (List.mem_finRange (eE y₁))
    have hv := List.all_eq_true.mp hu (eE y₂) (List.mem_finRange (eE y₂))
    simpa using of_decide_eq_true hv
  · intro s y
    have hs := List.all_eq_true.mp h1 s (List.mem_finRange s)
    rcases Bool.and_eq_true_iff.mp hs with ⟨_, hs3⟩
    have hu := List.all_eq_true.mp hs3 (eE y) (List.mem_finRange (eE y))
    simpa using of_decide_eq_true hu
  · intro a b hab y
    have ha := List.all_eq_true.mp h2 a (List.mem_finRange a)
    have hb := List.all_eq_true.mp ha b (List.mem_finRange b)
    split_ifs at hb
    have hu := List.all_eq_true.mp hb (eE y) (List.mem_finRange (eE y))
    simpa using of_decide_eq_true hu

theorem linearSlopeOAOfCheck_zero_row {E : Type*} [AddCommGroup E] [Fintype E] [DecidableEq E]
    {m k : ℕ} (eE : E ≃ Fin (m + 1)) (L : Fin k → E → E)
    (hchk : checkLinearSlopes eE L = true) (he0 : eE 0 = 0) (c : Fin (k + 2)) :
    (linearSlopeOAOfCheck eE L hchk).entry (0, 0) c = 0 := by
  have hL0 : ∀ s : Fin k, L s 0 = 0 := by
    intro s
    unfold checkLinearSlopes at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨h1, _⟩
    have hs := List.all_eq_true.mp h1 s (List.mem_finRange s)
    rcases Bool.and_eq_true_iff.mp hs with ⟨hs12, _⟩
    rcases Bool.and_eq_true_iff.mp hs12 with ⟨hs1, _⟩
    exact of_decide_eq_true hs1
  change eE (linearSlopeEntry L (0, 0) c) = 0
  have hentry0 : linearSlopeEntry L (0, 0) c = 0 := by
    unfold linearSlopeEntry
    split_ifs with h0 h1
    · rfl
    · rfl
    · simp [hL0]
  rw [hentry0, he0]

/-- Field specialization of `linearSlopeOA`: for any finite field `E` of cardinality `m ≥ k + 1`
and `k` pairwise distinct nonzero slopes `slopes : Fin k → E`, we obtain an
`OrthogonalArray (E × E) m (k + 2)`. -/
noncomputable def fieldProjectiveOA {E : Type*} [Field E] [Fintype E]
    {m k : ℕ} (eE : E ≃ Fin m) (slopes : Fin k → E)
    (hnz : ∀ s : Fin k, slopes s ≠ 0)
    (hinj : Function.Injective slopes) :
    OrthogonalArray (E × E) m (k + 2) :=
  linearSlopeOA eE (fun s y => slopes s * y)
    (fun s y₁ y₂ => (mul_sub (slopes s) y₁ y₂).symm)
    (fun s _ hy => (mul_eq_zero.mp hy).resolve_left (hnz s))
    (fun a b hab y hy => by
      have hsub : (slopes a - slopes b) * y = 0 := by
        rw [sub_mul, hy, sub_self]
      have hne : slopes a - slopes b ≠ 0 := sub_ne_zero.mpr (fun h => hab (hinj h))
      exact (mul_eq_zero.mp hsub).resolve_left hne)

/-! ## Section 3: Direct-Product RDM + Punctured Hole-Filling Theorem -/

/-- Embedding `Fin (h + 1)` into `(K × F) ⊕ Unit` on the `b`-th coset `K × {b}`: `0` maps to
`∞ = Sum.inr ()`, and `a.succ` maps to `(eK.symm a, b)`. -/
def holeSymbol {K F : Type*} {h : ℕ} (eK : K ≃ Fin h) (b : F) (z : Fin (h + 1)) :
    (K × F) ⊕ Unit :=
  Fin.cases (Sum.inr ()) (fun a : Fin h => Sum.inl (eK.symm a, b)) z

lemma holeSymbol_injective {K F : Type*} {h : ℕ} (eK : K ≃ Fin h) (b : F) :
    Function.Injective (holeSymbol eK b) := by
  intro z₁ z₂ hEq
  revert hEq
  refine Fin.cases ?_ ?_ z₁
  · refine Fin.cases ?_ ?_ z₂
    · intro _; rfl
    · intro a₂ h; simp [holeSymbol] at h
  · intro a₁
    refine Fin.cases ?_ ?_ z₂
    · intro h; simp [holeSymbol] at h
    · intro a₂ h
      simp only [holeSymbol, Fin.cases_succ, Sum.inl.injEq, Prod.mk.injEq, and_true] at h
      exact congrArg Fin.succ (eK.symm.injective h)

lemma holeSymbol_eq_of_ne_zero {K F : Type*} {h : ℕ} (eK : K ≃ Fin h)
    {b₁ b₂ : F} {z₁ z₂ : Fin (h + 1)} (hz₁ : z₁ ≠ 0)
    (hEq : holeSymbol eK b₁ z₁ = holeSymbol eK b₂ z₂) : b₁ = b₂ := by
  revert hz₁ hEq
  refine Fin.cases (fun h => (h rfl).elim) ?_ z₁
  intro a₁ _
  refine Fin.cases ?_ ?_ z₂
  · intro h; simp [holeSymbol] at h
  · intro a₂ h
    simp only [holeSymbol, Fin.cases_succ, Sum.inl.injEq, Prod.mk.injEq] at h
    exact h.2

/-- **Direct-Product RDM + Punctured Hole-Filling Theorem**: Given an index-1 relative difference
matrix `D : ρ → Fin (k + 2) → K × F` relative to `K × {0}` (`|ρ| = h * (q - 1)`) and an
`OrthogonalArray β (h + 1) (k + 2)` fixing a constant-zero base row `r₀`, developing `D` over
`K × F` and filling the `q` punctured holes `(K × {b}) ∪ {∞}` yields an
`OrthogonalArray` of order `h * q + 1` and width `k + 2`. -/
noncomputable def rdmPuncturedHoleOA
    {ρ β K F : Type*} [Fintype ρ] [Fintype β] [DecidableEq β] [AddCommGroup K] [Fintype K]
    [AddCommGroup F] [Fintype F]
    {h q k : ℕ} (hq : 1 ≤ q) (eK : K ≃ Fin h) (eF : F ≃ Fin q)
    (hρ : Fintype.card ρ = h * (q - 1))
    (D : ρ → Fin (k + 2) → K × F)
    (hD_nz : ∀ i j : Fin (k + 2), i ≠ j → ∀ r : ρ, (D r j).2 - (D r i).2 ≠ 0)
    (hD_inj : ∀ i j : Fin (k + 2), i ≠ j →
      Function.Injective (fun r : ρ => ((D r j).1 - (D r i).1, (D r j).2 - (D r i).2)))
    (Hole : OrthogonalArray β (h + 1) (k + 2)) (r₀ : β)
    (hHole₀ : ∀ c : Fin (k + 2), Hole.entry r₀ c = 0) :
    OrthogonalArray ((ρ × K × F) ⊕ (F × {r : β // r ≠ r₀}) ⊕ Unit) (h * q + 1) (k + 2) := by
  classical
  have hcardK : Fintype.card K = h := (Fintype.card_congr eK).trans (Fintype.card_fin h)
  have hcardF : Fintype.card F = q := (Fintype.card_congr eF).trans (Fintype.card_fin q)
  have hcardSym : Fintype.card ((K × F) ⊕ Unit) = h * q + 1 := by
    rw [Fintype.card_sum, Fintype.card_prod, hcardK, hcardF, Fintype.card_unit]
  let symEquiv : ((K × F) ⊕ Unit) ≃ Fin (h * q + 1) := Fintype.equivFinOfCardEq hcardSym
  let α := (ρ × K × F) ⊕ (F × {r : β // r ≠ r₀}) ⊕ Unit
  let rawEntry : α → Fin (k + 2) → (K × F) ⊕ Unit
    | Sum.inl (r, gK, gF), c => Sum.inl ((D r c).1 + gK, (D r c).2 + gF)
    | Sum.inr (Sum.inl (b, s)), c => holeSymbol eK b (Hole.entry s.1 c)
    | Sum.inr (Sum.inr ()), _ => Sum.inr ()
  have h01 : (⟨0, by omega⟩ : Fin (k + 2)) ≠ ⟨1, by omega⟩ := by
    intro hEq; have hv : (0 : ℕ) = 1 := congrArg Fin.val hEq; omega
  have hcardβ : Fintype.card β = (h + 1) * (h + 1) := by
    have hbij := Hole.pair_bijective ⟨0, by omega⟩ ⟨1, by omega⟩ h01
    simpa [Fintype.card_prod, Fintype.card_fin] using Fintype.card_of_bijective hbij
  have hcardSub : Fintype.card {r : β // r ≠ r₀} = (h + 1) * (h + 1) - 1 := by
    rw [Fintype.card_subtype_compl, hcardβ, Fintype.card_unique]
  have hcardα : Fintype.card α = Fintype.card (((K × F) ⊕ Unit) × ((K × F) ⊕ Unit)) := by
    rw [Fintype.card_prod, hcardSym]
    dsimp [α]
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, hρ, hcardK, hcardF, hcardSub, Fintype.card_unit]
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have hsub_simp : (h + 1) * (h + 1) - 1 = h * h + 2 * h := by
      have : (h + 1) * (h + 1) = h * h + 2 * h + 1 := by ring
      omega
    rw [Nat.add_sub_cancel, hsub_simp]
    try ring
  refine
    { entry := fun x c => symEquiv (rawEntry x c)
      pair_bijective := ?_ }
  intro i j hij
  let rawPair : α → ((K × F) ⊕ Unit) × ((K × F) ⊕ Unit) :=
    fun x => (rawEntry x i, rawEntry x j)
  have hnot_both_zero : ∀ s : {r : β // r ≠ r₀},
      ¬ (Hole.entry s.1 i = 0 ∧ Hole.entry s.1 j = 0) := by
    intro s ⟨hi0, hj0⟩
    apply s.2
    apply (Hole.pair_bijective i j hij).1
    exact Prod.ext (hi0.trans (hHole₀ i).symm) (hj0.trans (hHole₀ j).symm)
  have hno_cross_inl_hole : ∀ (r : ρ) (gK : K) (gF b : F) (s : {r : β // r ≠ r₀}),
      ¬ (rawEntry (Sum.inl (r, gK, gF)) i = rawEntry (Sum.inr (Sum.inl (b, s))) i ∧
         rawEntry (Sum.inl (r, gK, gF)) j = rawEntry (Sum.inr (Sum.inl (b, s))) j) := by
    intro r gK gF b s ⟨hi, hj⟩
    dsimp [rawEntry] at hi hj
    revert hi
    refine Fin.cases ?_ ?_ (Hole.entry s.1 i)
    · intro hi; simp [holeSymbol] at hi
    · intro ai hi
      simp only [holeSymbol, Fin.cases_succ, Sum.inl.injEq, Prod.mk.injEq] at hi
      revert hj
      refine Fin.cases ?_ ?_ (Hole.entry s.1 j)
      · intro hj; simp [holeSymbol] at hj
      · intro aj hj
        simp only [holeSymbol, Fin.cases_succ, Sum.inl.injEq, Prod.mk.injEq] at hj
        have hdiff0 : (D r j).2 - (D r i).2 = 0 := by
          have h1 : ((D r j).2 + gF) - ((D r i).2 + gF) = b - b := by rw [hi.2, hj.2]
          have h2 : ((D r j).2 + gF) - ((D r i).2 + gF) = (D r j).2 - (D r i).2 := by abel
          rw [← h2, h1, sub_self]
        exact hD_nz i j hij r hdiff0
  have hno_cross_hole_inf : ∀ (b : F) (s : {r : β // r ≠ r₀}),
      ¬ (rawEntry (Sum.inr (Sum.inl (b, s))) i = Sum.inr () ∧
         rawEntry (Sum.inr (Sum.inl (b, s))) j = Sum.inr ()) := by
    intro b s ⟨hi, hj⟩
    dsimp [rawEntry] at hi hj
    have hi0 : Hole.entry s.1 i = 0 := by
      revert hi
      refine Fin.cases (fun _ => rfl) ?_ (Hole.entry s.1 i)
      intro a hi; simp [holeSymbol] at hi
    have hj0 : Hole.entry s.1 j = 0 := by
      revert hj
      refine Fin.cases (fun _ => rfl) ?_ (Hole.entry s.1 j)
      intro a hj; simp [holeSymbol] at hj
    exact hnot_both_zero s ⟨hi0, hj0⟩
  have hraw_inj : Function.Injective rawPair := by
    intro x₁ x₂ hEq
    have hi : rawEntry x₁ i = rawEntry x₂ i := congrArg Prod.fst hEq
    have hj : rawEntry x₁ j = rawEntry x₂ j := congrArg Prod.snd hEq
    rcases x₁ with ⟨r₁, gK₁, gF₁⟩ | (⟨b₁, s₁⟩ | ⟨⟨⟩⟩) <;>
      rcases x₂ with ⟨r₂, gK₂, gF₂⟩ | (⟨b₂, s₂⟩ | ⟨⟨⟩⟩)
    · dsimp [rawEntry] at hi hj
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hi hj
      have hdK : (D r₁ j).1 - (D r₁ i).1 = (D r₂ j).1 - (D r₂ i).1 := by
        have h1 : ((D r₁ j).1 + gK₁) - ((D r₁ i).1 + gK₁) =
            ((D r₂ j).1 + gK₂) - ((D r₂ i).1 + gK₂) := by rw [hi.1, hj.1]
        have ha : ((D r₁ j).1 + gK₁) - ((D r₁ i).1 + gK₁) = (D r₁ j).1 - (D r₁ i).1 := by abel
        have hb : ((D r₂ j).1 + gK₂) - ((D r₂ i).1 + gK₂) = (D r₂ j).1 - (D r₂ i).1 := by abel
        rw [← ha, ← hb, h1]
      have hdF : (D r₁ j).2 - (D r₁ i).2 = (D r₂ j).2 - (D r₂ i).2 := by
        have h1 : ((D r₁ j).2 + gF₁) - ((D r₁ i).2 + gF₁) =
            ((D r₂ j).2 + gF₂) - ((D r₂ i).2 + gF₂) := by rw [hi.2, hj.2]
        have ha : ((D r₁ j).2 + gF₁) - ((D r₁ i).2 + gF₁) = (D r₁ j).2 - (D r₁ i).2 := by abel
        have hb : ((D r₂ j).2 + gF₂) - ((D r₂ i).2 + gF₂) = (D r₂ j).2 - (D r₂ i).2 := by abel
        rw [← ha, ← hb, h1]
      have hr : r₁ = r₂ := hD_inj i j hij (Prod.ext hdK hdF)
      subst hr
      have hgK : gK₁ = gK₂ := add_left_cancel hi.1
      have hgF : gF₁ = gF₂ := add_left_cancel hi.2
      subst hgK; subst hgF; rfl
    · exfalso; exact hno_cross_inl_hole r₁ gK₁ gF₁ b₂ s₂ ⟨hi, hj⟩
    · simp [rawEntry] at hi
    · exfalso; exact hno_cross_inl_hole r₂ gK₂ gF₂ b₁ s₁ ⟨hi.symm, hj.symm⟩
    · dsimp [rawEntry] at hi hj
      have hb : b₁ = b₂ := by
        by_cases hzi : Hole.entry s₁.1 i = 0
        · exact holeSymbol_eq_of_ne_zero eK (fun h => hnot_both_zero s₁ ⟨hzi, h⟩) hj
        · exact holeSymbol_eq_of_ne_zero eK hzi hi
      subst hb
      have hsi : Hole.entry s₁.1 i = Hole.entry s₂.1 i := holeSymbol_injective eK b₁ hi
      have hsj : Hole.entry s₁.1 j = Hole.entry s₂.1 j := holeSymbol_injective eK b₁ hj
      have hs : s₁.1 = s₂.1 := (Hole.pair_bijective i j hij).1 (Prod.ext hsi hsj)
      exact congrArg (fun t => Sum.inr (Sum.inl (b₁, t))) (Subtype.ext hs)
    · exfalso; exact hno_cross_hole_inf b₁ s₁ ⟨hi, hj⟩
    · simp [rawEntry] at hi
    · exfalso; exact hno_cross_hole_inf b₂ s₂ ⟨hi.symm, hj.symm⟩
    · rfl
  have hraw_bij : Function.Bijective rawPair :=
    (Fintype.bijective_iff_injective_and_card rawPair).mpr ⟨hraw_inj, hcardα⟩
  exact (symEquiv.prodCongr symEquiv).bijective.comp hraw_bij

/-! ## Section 4: Quadratic-Character Seed Checker and Soundness -/

/-- Decidable check on a `2h × w` seed `(H, Y)` over `K` and `F` with quadratic character
`chi : F → Int`: for every ordered pair of distinct columns `(i, j)`, every row difference
`Y r j - Y r i` has character `±1` and the `2h` pairs `(H r j - H r i, chi (Y r j - Y r i))` are
pairwise distinct. -/
def checkQuadSeed {K F : Type*} [AddCommGroup K] [DecidableEq K]
    [AddCommGroup F] {R w : ℕ}
    (H : Fin R → Fin w → K) (Y : Fin R → Fin w → F) (chi : F → Int) : Bool :=
  (List.finRange w).all fun i =>
    (List.finRange w).all fun j =>
      if i ≠ j then
        ((List.finRange R).all fun r =>
          let c := chi (Y r j - Y r i)
          decide (c = 1 ∨ c = -1)) &&
        ((List.finRange R).all fun r₁ =>
          (List.finRange R).all fun r₂ =>
            if r₁.1 < r₂.1 then
              decide ¬ (H r₁ j - H r₁ i = H r₂ j - H r₂ i ∧
                chi (Y r₁ j - Y r₁ i) = chi (Y r₂ j - Y r₂ i))
            else true)
      else true

/-- Decidable check that `scale : Fin s → F → F` and `chi : F → Int` form a valid index-2
multiplier system on `F` (`2 * s = q - 1`). -/
def checkScaleSystem {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F]
    {q s : ℕ} (eF : F ≃ Fin q) (scale : Fin s → F → F) (chi : F → Int) : Bool :=
  decide (chi 0 = 0) &&
  ((List.finRange s).all fun m =>
    ((List.finRange q).all fun u =>
      (List.finRange q).all fun v =>
        decide (scale m (eF.symm u) - scale m (eF.symm v) = scale m (eF.symm u - eF.symm v))) &&
    ((List.finRange q).all fun u =>
      decide (eF.symm u ≠ 0 → scale m (eF.symm u) ≠ 0) &&
      decide (chi (scale m (eF.symm u)) = chi (eF.symm u)))) &&
  ((List.finRange q).all fun u =>
    if eF.symm u ≠ 0 then
      (List.finRange s).all fun m₁ =>
        (List.finRange s).all fun m₂ =>
          if m₁.1 < m₂.1 then
            decide (scale m₁ (eF.symm u) ≠ scale m₂ (eF.symm u))
          else true
    else true)

/-- **Master Quadratic-Character RDM Lower-Bound Theorem**: If `(H, Y)` passes `checkQuadSeed`,
`(scale, chi)` satisfies the index-2 multiplier axioms, and `Hole` is an
`OrthogonalArray β (h + 1) (k + 2)` with a constant-zero row, then `k ≤ maxMOLS (h * q + 1)`. -/
theorem le_maxMOLS_of_quadSeed
    {β K F : Type*} [Fintype β] [DecidableEq β] [AddCommGroup K] [Fintype K] [DecidableEq K]
    [AddCommGroup F] [Fintype F]
    {h q s k : ℕ} (hh : 1 ≤ h) (hq : 2 ≤ q) (hs : 2 * s = q - 1)
    (eK : K ≃ Fin h) (eF : F ≃ Fin q)
    (scale : Fin s → F → F) (chi : F → Int)
    (hchi0 : chi 0 = 0)
    (hscale_sub : ∀ m : Fin s, ∀ y₁ y₂ : F, scale m y₂ - scale m y₁ = scale m (y₂ - y₁))
    (hscale_nz : ∀ m : Fin s, ∀ d : F, d ≠ 0 → scale m d ≠ 0)
    (hscale_chi : ∀ m : Fin s, ∀ d : F, chi (scale m d) = chi d)
    (hscale_inj : ∀ d : F, d ≠ 0 → Function.Injective (fun m : Fin s => scale m d))
    (H : Fin (2 * h) → Fin (k + 2) → K) (Y : Fin (2 * h) → Fin (k + 2) → F)
    (hseed : checkQuadSeed H Y chi = true)
    (Hole : OrthogonalArray β (h + 1) (k + 2)) (r₀ : β)
    (hHole₀ : ∀ c : Fin (k + 2), Hole.entry r₀ c = 0) :
    k ≤ maxMOLS (h * q + 1) := by
  let D : (Fin (2 * h) × Fin s) → Fin (k + 2) → K × F :=
    fun ⟨r, m⟩ c => (H r c, scale m (Y r c))
  have hρ : Fintype.card (Fin (2 * h) × Fin s) = h * (q - 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    calc (2 * h) * s = h * (2 * s) := by ring
      _ = h * (q - 1) := by rw [hs]
  have hpair_props : ∀ i j : Fin (k + 2), i ≠ j →
      (∀ r : Fin (2 * h), Y r j - Y r i ≠ 0) ∧
      Function.Injective (fun r : Fin (2 * h) => (H r j - H r i, chi (Y r j - Y r i))) := by
    intro i j hij
    unfold checkQuadSeed at hseed
    have hi := List.all_eq_true.mp hseed i (List.mem_finRange i)
    have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
    split_ifs at hj
    rcases Bool.and_eq_true_iff.mp hj with ⟨hnz_all, hinj_all⟩
    refine ⟨?_, ?_⟩
    · intro r h0
      have hr := List.all_eq_true.mp hnz_all r (List.mem_finRange r)
      have hc : chi (Y r j - Y r i) = 1 ∨ chi (Y r j - Y r i) = -1 := of_decide_eq_true hr
      rw [h0, hchi0] at hc
      omega
    · intro r₁ r₂ hEq
      by_contra hne
      have hlt : r₁.1 < r₂.1 ∨ r₂.1 < r₁.1 :=
        Nat.lt_or_gt_of_ne (fun hv => hne (Fin.ext hv))
      rcases hlt with h12 | h21
      · have hr₁ := List.all_eq_true.mp hinj_all r₁ (List.mem_finRange r₁)
        have hr₂ := List.all_eq_true.mp hr₁ r₂ (List.mem_finRange r₂)
        simp only [h12, ↓reduceIte] at hr₂
        have hnot := of_decide_eq_true hr₂
        exact hnot ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
      · have hr₂ := List.all_eq_true.mp hinj_all r₂ (List.mem_finRange r₂)
        have hr₁ := List.all_eq_true.mp hr₂ r₁ (List.mem_finRange r₁)
        simp only [h21, ↓reduceIte] at hr₁
        have hnot := of_decide_eq_true hr₁
        exact hnot ⟨(congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm⟩
  have hD_nz : ∀ i j : Fin (k + 2), i ≠ j → ∀ rm : Fin (2 * h) × Fin s,
      (D rm j).2 - (D rm i).2 ≠ 0 := by
    rintro i j hij ⟨r, m⟩
    dsimp [D]
    rw [hscale_sub]
    exact hscale_nz m _ ((hpair_props i j hij).1 r)
  have hD_inj : ∀ i j : Fin (k + 2), i ≠ j →
      Function.Injective (fun rm : Fin (2 * h) × Fin s =>
        ((D rm j).1 - (D rm i).1, (D rm j).2 - (D rm i).2)) := by
    rintro i j hij ⟨r₁, m₁⟩ ⟨r₂, m₂⟩ hEq
    dsimp [D] at hEq
    have hdK : H r₁ j - H r₁ i = H r₂ j - H r₂ i := congrArg Prod.fst hEq
    have hdF : scale m₁ (Y r₁ j - Y r₁ i) = scale m₂ (Y r₂ j - Y r₂ i) := by
      have h2 := congrArg Prod.snd hEq
      rwa [hscale_sub, hscale_sub] at h2
    have hchiEq : chi (Y r₁ j - Y r₁ i) = chi (Y r₂ j - Y r₂ i) := by
      rw [← hscale_chi m₁ (Y r₁ j - Y r₁ i), ← hscale_chi m₂ (Y r₂ j - Y r₂ i), hdF]
    have hr : r₁ = r₂ := (hpair_props i j hij).2 (Prod.ext hdK hchiEq)
    subst hr
    have hm : m₁ = m₂ := hscale_inj (Y r₁ j - Y r₁ i) ((hpair_props i j hij).1 r₁) hdF
    subst hm
    rfl
  let OA := rdmPuncturedHoleOA (by omega : 1 ≤ q) eK eF hρ D hD_nz hD_inj Hole r₀ hHole₀
  have hn2 : 2 ≤ h * q + 1 := by
    have hmul : 1 * 2 ≤ h * q := Nat.mul_le_mul hh hq
    omega
  exact OA.le_maxMOLS hn2

/-- Prime-field (`ZMod q`) specialization of `le_maxMOLS_of_quadSeed`, reducing the multiplier
verification to `(sq : Fin s → ZMod q)` being injective, nonzero, and character-preserving. -/
theorem le_maxMOLS_of_primeQuadSeed
    {β K : Type*} [Fintype β] [DecidableEq β] [AddCommGroup K] [Fintype K] [DecidableEq K]
    {h q s k : ℕ} [Fact (Nat.Prime q)]
    (hh : 1 ≤ h) (hq : 2 ≤ q) (hs : 2 * s = q - 1)
    (eK : K ≃ Fin h)
    (sq : Fin s → ZMod q) (chi : ZMod q → Int)
    (hchi0 : chi 0 = 0)
    (hsq_nz : ∀ m : Fin s, sq m ≠ 0)
    (hsq_inj : Function.Injective sq)
    (hsq_chi : ∀ m : Fin s, ∀ d : ZMod q, chi (sq m * d) = chi d)
    (H : Fin (2 * h) → Fin (k + 2) → K) (Y : Fin (2 * h) → Fin (k + 2) → ZMod q)
    (hseed : checkQuadSeed H Y chi = true)
    (Hole : OrthogonalArray β (h + 1) (k + 2)) (r₀ : β)
    (hHole₀ : ∀ c : Fin (k + 2), Hole.entry r₀ c = 0) :
    k ≤ maxMOLS (h * q + 1) := by
  have : NeZero q := ⟨by omega⟩
  let eF : ZMod q ≃ Fin q := Fintype.equivFinOfCardEq (ZMod.card q)
  exact le_maxMOLS_of_quadSeed hh hq hs eK eF (fun m y => sq m * y) chi hchi0
    (fun m y₁ y₂ => (mul_sub (sq m) y₂ y₁).symm)
    (fun m d hd => mul_ne_zero (hsq_nz m) hd)
    hsq_chi
    (fun d hd _ _ hEq => hsq_inj (mul_right_cancel₀ hd hEq))
    H Y hseed Hole r₀ hHole₀

/-- General `checkScaleSystem` specialization of `le_maxMOLS_of_quadSeed` (used for prime-power
fields such as `GF(27) = ZMod 3 × ZMod 3 × ZMod 3` at `n = 190`). -/
theorem le_maxMOLS_of_checkedScaleQuadSeed
    {β K F : Type*} [Fintype β] [DecidableEq β] [AddCommGroup K] [Fintype K] [DecidableEq K]
    [AddCommGroup F] [Fintype F] [DecidableEq F]
    {h q s k : ℕ} (hh : 1 ≤ h) (hq : 2 ≤ q) (hs : 2 * s = q - 1)
    (eK : K ≃ Fin h) (eF : F ≃ Fin q)
    (scale : Fin s → F → F) (chi : F → Int)
    (hsys : checkScaleSystem eF scale chi = true)
    (H : Fin (2 * h) → Fin (k + 2) → K) (Y : Fin (2 * h) → Fin (k + 2) → F)
    (hseed : checkQuadSeed H Y chi = true)
    (Hole : OrthogonalArray β (h + 1) (k + 2)) (r₀ : β)
    (hHole₀ : ∀ c : Fin (k + 2), Hole.entry r₀ c = 0) :
    k ≤ maxMOLS (h * q + 1) := by
  unfold checkScaleSystem at hsys
  rcases Bool.and_eq_true_iff.mp hsys with ⟨hsys12, hsys3⟩
  rcases Bool.and_eq_true_iff.mp hsys12 with ⟨hchi0_b, hsys2⟩
  refine le_maxMOLS_of_quadSeed hh hq hs eK eF scale chi
    (of_decide_eq_true hchi0_b) ?_ ?_ ?_ ?_ H Y hseed Hole r₀ hHole₀
  · intro m y₁ y₂
    have hm := List.all_eq_true.mp hsys2 m (List.mem_finRange m)
    rcases Bool.and_eq_true_iff.mp hm with ⟨hm1, _⟩
    have hu := List.all_eq_true.mp hm1 (eF y₂) (List.mem_finRange (eF y₂))
    have hv := List.all_eq_true.mp hu (eF y₁) (List.mem_finRange (eF y₁))
    simpa using of_decide_eq_true hv
  · intro m d
    have hm := List.all_eq_true.mp hsys2 m (List.mem_finRange m)
    rcases Bool.and_eq_true_iff.mp hm with ⟨_, hm2⟩
    have hu := List.all_eq_true.mp hm2 (eF d) (List.mem_finRange (eF d))
    rcases Bool.and_eq_true_iff.mp hu with ⟨hnz_b, _⟩
    simpa using of_decide_eq_true hnz_b
  · intro m d
    have hm := List.all_eq_true.mp hsys2 m (List.mem_finRange m)
    rcases Bool.and_eq_true_iff.mp hm with ⟨_, hm2⟩
    have hu := List.all_eq_true.mp hm2 (eF d) (List.mem_finRange (eF d))
    rcases Bool.and_eq_true_iff.mp hu with ⟨_, hchi_b⟩
    simpa using of_decide_eq_true hchi_b
  · intro d hd m₁ m₂ hEq
    by_contra hne
    have hu := List.all_eq_true.mp hsys3 (eF d) (List.mem_finRange (eF d))
    have hd' : eF.symm (eF d) ≠ 0 := by simpa using hd
    split_ifs at hu
    rcases Nat.lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with h12 | h21
    · have hm₁ := List.all_eq_true.mp hu m₁ (List.mem_finRange m₁)
      have hm₂ := List.all_eq_true.mp hm₁ m₂ (List.mem_finRange m₂)
      simp only [h12, ↓reduceIte] at hm₂
      have hne_s : scale m₁ d ≠ scale m₂ d := by simpa using of_decide_eq_true hm₂
      exact hne_s hEq
    · have hm₂ := List.all_eq_true.mp hu m₂ (List.mem_finRange m₂)
      have hm₁ := List.all_eq_true.mp hm₂ m₁ (List.mem_finRange m₁)
      simp only [h21, ↓reduceIte] at hm₁
      have hne_s : scale m₂ d ≠ scale m₁ d := by simpa using of_decide_eq_true hm₁
      exact hne_s hEq.symm

end TruthMines.MolsSmallOrderBounds
