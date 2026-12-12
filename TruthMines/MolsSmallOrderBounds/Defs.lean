import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Mutually Orthogonal Latin Squares and Strength-Two Orthogonal Arrays

Core definitions for Latin squares of order `n`, pairwise orthogonality, the maximum number
`maxMOLS n` of mutually orthogonal Latin squares of order `n` (OEIS `A001438` / Erdős Problem
`#724`), the classical upper bound `maxMOLS n ≤ n - 1` (`n ≥ 2`), and the extraction of pairwise
orthogonal Latin squares from strength-two orthogonal arrays.
-/

set_option autoImplicit false

namespace TruthMines.MolsSmallOrderBounds

/-- A Latin square of order `n` is an `n × n` matrix over `Fin n` in which every row and every
column is injective (hence a permutation of `Fin n`). -/
structure LatinSquare (n : ℕ) where
  mat : Matrix (Fin n) (Fin n) (Fin n)
  row_injective : ∀ i, Function.Injective (mat i)
  col_injective : ∀ j, Function.Injective (mat.transpose j)

noncomputable instance latinSquareFintype (n : ℕ) : Fintype (LatinSquare n) := by
  classical
  exact Fintype.ofEquiv
    {mat : Matrix (Fin n) (Fin n) (Fin n) //
      (∀ i, Function.Injective (mat i)) ∧ (∀ j, Function.Injective (mat.transpose j))}
    { toFun := fun ⟨mat, h⟩ => ⟨mat, h.1, h.2⟩
      invFun := fun L => ⟨L.mat, L.row_injective, L.col_injective⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Two Latin squares `L` and `M` of order `n` are orthogonal if their cellwise superposition
`(i, j) ↦ (L_{i,j}, M_{i,j})` is injective on `Fin n × Fin n`. -/
def IsOrthogonal {n : ℕ} (L M : LatinSquare n) : Prop :=
  Function.Injective fun p : Fin n × Fin n => (L.mat p.1 p.2, M.mat p.1 p.2)

/-- `maxMOLS n` is `N(n)` (OEIS `A001438` / Erdős Problem `#724`), the maximum cardinality of a
pairwise orthogonal family of Latin squares of order `n`. -/
noncomputable def maxMOLS (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (LatinSquare n), S.card = k ∧
    (S : Set (LatinSquare n)).Pairwise IsOrthogonal}

theorem not_isOrthogonal_self {n : ℕ} (hn : 2 ≤ n) (L : LatinSquare n) :
    ¬ IsOrthogonal L L := by
  intro horth
  obtain ⟨j₀, hj₀⟩ := Finite.injective_iff_surjective.mp
    (L.row_injective ⟨0, by omega⟩) ⟨0, by omega⟩
  obtain ⟨j₁, hj₁⟩ := Finite.injective_iff_surjective.mp
    (L.row_injective ⟨1, by omega⟩) ⟨0, by omega⟩
  have heq : ((⟨0, by omega⟩, j₀) : Fin n × Fin n) = (⟨1, by omega⟩, j₁) := by
    apply horth
    simp only [hj₀, hj₁]
  have hval : (0 : ℕ) = 1 := congrArg (fun p : Fin n × Fin n => p.1.1) heq
  omega

theorem le_maxMOLS_of_family {n k : ℕ} (hn : 2 ≤ n) (f : Fin k → LatinSquare n)
    (horth : ∀ a b : Fin k, a ≠ b → IsOrthogonal (f a) (f b)) :
    k ≤ maxMOLS n := by
  classical
  have hfinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hself : IsOrthogonal (f a) (f a) := by
      simpa [hab] using horth a b hne
    exact not_isOrthogonal_self hn (f a) hself
  let S : Finset (LatinSquare n) := Finset.univ.image f
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hpair : (S : Set (LatinSquare n)).Pairwise IsOrthogonal := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
    exact horth a b (fun hab => hxy (congrArg f hab))
  have hbdd : BddAbove {m : ℕ | ∃ T : Finset (LatinSquare n), T.card = m ∧
      (T : Set (LatinSquare n)).Pairwise IsOrthogonal} := by
    refine ⟨Fintype.card (LatinSquare n), ?_⟩
    rintro m ⟨T, rfl, _⟩
    exact Finset.card_le_univ T
  exact le_csSup hbdd ⟨S, hcard, hpair⟩

/-- Classical upper bound: any pairwise orthogonal family of Latin squares of order `n ≥ 2` has
cardinality at most `n - 1`. -/
theorem card_mols_le_pred {n : ℕ} (hn : 2 ≤ n) (S : Finset (LatinSquare n))
    (hS : (S : Set (LatinSquare n)).Pairwise IsOrthogonal) :
    S.card ≤ n - 1 := by
  classical
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := by
    intro h; have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  let rowEquiv (L : LatinSquare n) : Fin n ≃ Fin n :=
    Equiv.ofBijective (L.mat z0) (Finite.injective_iff_bijective.mp (L.row_injective z0))
  let tag : {L // L ∈ S} → {x : Fin n // x ≠ z0} := fun ⟨L, _⟩ =>
    ⟨(rowEquiv L).symm (L.mat z1 z0), by
      intro h
      have heq : L.mat z1 z0 = L.mat z0 z0 := by
        have happ := congrArg (rowEquiv L) h
        simpa [rowEquiv] using happ
      exact hz01.symm (L.col_injective z0 heq)⟩
  have htag_inj : Function.Injective tag := by
    rintro ⟨L, hL⟩ ⟨M, hM⟩ hEq
    by_contra hne
    have hLM : L ≠ M := fun h => hne (Subtype.ext h)
    have horth : IsOrthogonal L M := hS hL hM hLM
    let j : Fin n := (tag ⟨L, hL⟩).1
    have hjL : L.mat z0 j = L.mat z1 z0 := (rowEquiv L).apply_symm_apply (L.mat z1 z0)
    have hjEq : (rowEquiv M).symm (M.mat z1 z0) = j := congrArg Subtype.val hEq.symm
    have hjM : M.mat z0 j = M.mat z1 z0 := by
      change (rowEquiv M) j = M.mat z1 z0
      rw [← hjEq]
      exact (rowEquiv M).apply_symm_apply (M.mat z1 z0)
    have hcell : ((z0, j) : Fin n × Fin n) = (z1, z0) :=
      horth (Prod.ext hjL hjM)
    exact hz01 (congrArg Prod.fst hcell)
  have hcard_le : Fintype.card {L // L ∈ S} ≤ Fintype.card {x : Fin n // x ≠ z0} :=
    Fintype.card_le_of_injective tag htag_inj
  rw [Fintype.card_coe] at hcard_le
  have hsub : Fintype.card {x : Fin n // x ≠ z0} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  omega

theorem maxMOLS_le_pred {n : ℕ} (hn : 2 ≤ n) : maxMOLS n ≤ n - 1 := by
  classical
  refine csSup_le ⟨0, ⟨∅, rfl, by simp⟩⟩ ?_
  rintro k ⟨S, rfl, hS⟩
  exact card_mols_le_pred hn S hS

/-- A strength-two orthogonal array of index `1`, width `w`, and alphabet `Fin n` indexed by a
finite row type `α`. -/
structure OrthogonalArray (α : Type*) [Fintype α] (n w : ℕ) where
  entry : α → Fin w → Fin n
  pair_bijective : ∀ i j : Fin w, i ≠ j →
    Function.Bijective (fun r : α => (entry r i, entry r j))

/-- Extracting `k` pairwise orthogonal Latin squares of order `n` from an orthogonal array of
width `k + 2` by using the first two coordinates as `(row, column)` addresses. -/
noncomputable def OrthogonalArray.toLatinSquare {α : Type*} [Fintype α] {n k : ℕ}
    (A : OrthogonalArray α n (k + 2)) (s : Fin k) : LatinSquare n :=
  let h01 : (⟨0, by omega⟩ : Fin (k + 2)) ≠ ⟨1, by omega⟩ := by
    intro h; have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  let addr : α ≃ Fin n × Fin n :=
    Equiv.ofBijective _ (A.pair_bijective ⟨0, by omega⟩ ⟨1, by omega⟩ h01)
  { mat := fun u v => A.entry (addr.symm (u, v)) ⟨s.1 + 2, by omega⟩
    row_injective := by
      intro u v₁ v₂ hv
      have h0s : (⟨0, by omega⟩ : Fin (k + 2)) ≠ ⟨s.1 + 2, by omega⟩ := by
        intro h
        have hv0 : 0 = s.1 + 2 := congrArg Fin.val h
        omega
      have hr : addr.symm (u, v₁) = addr.symm (u, v₂) := by
        apply (A.pair_bijective ⟨0, by omega⟩ ⟨s.1 + 2, by omega⟩ h0s).1
        have hu₁ : A.entry (addr.symm (u, v₁)) ⟨0, by omega⟩ = u :=
          congrArg Prod.fst (addr.apply_symm_apply (u, v₁))
        have hu₂ : A.entry (addr.symm (u, v₂)) ⟨0, by omega⟩ = u :=
          congrArg Prod.fst (addr.apply_symm_apply (u, v₂))
        exact Prod.ext (hu₁.trans hu₂.symm) hv
      exact congrArg Prod.snd (addr.symm.injective hr)
    col_injective := by
      intro v u₁ u₂ hu
      have h1s : (⟨1, by omega⟩ : Fin (k + 2)) ≠ ⟨s.1 + 2, by omega⟩ := by
        intro h
        have hv1 : 1 = s.1 + 2 := congrArg Fin.val h
        omega
      have hr : addr.symm (u₁, v) = addr.symm (u₂, v) := by
        apply (A.pair_bijective ⟨1, by omega⟩ ⟨s.1 + 2, by omega⟩ h1s).1
        have hv₁ : A.entry (addr.symm (u₁, v)) ⟨1, by omega⟩ = v :=
          congrArg Prod.snd (addr.apply_symm_apply (u₁, v))
        have hv₂ : A.entry (addr.symm (u₂, v)) ⟨1, by omega⟩ = v :=
          congrArg Prod.snd (addr.apply_symm_apply (u₂, v))
        exact Prod.ext (hv₁.trans hv₂.symm) hu
      exact congrArg Prod.fst (addr.symm.injective hr) }

theorem OrthogonalArray.le_maxMOLS {α : Type*} [Fintype α] {n k : ℕ} (hn : 2 ≤ n)
    (A : OrthogonalArray α n (k + 2)) :
    k ≤ maxMOLS n := by
  refine le_maxMOLS_of_family hn A.toLatinSquare ?_
  intro a b hab p₁ p₂ hp
  let h01 : (⟨0, by omega⟩ : Fin (k + 2)) ≠ ⟨1, by omega⟩ := by
    intro h; have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  let addr : α ≃ Fin n × Fin n :=
    Equiv.ofBijective _ (A.pair_bijective ⟨0, by omega⟩ ⟨1, by omega⟩ h01)
  have hcab : (⟨a.1 + 2, by omega⟩ : Fin (k + 2)) ≠ ⟨b.1 + 2, by omega⟩ := by
    intro h
    apply hab
    apply Fin.ext
    have hv : a.1 + 2 = b.1 + 2 := congrArg Fin.val h
    omega
  have hr : addr.symm p₁ = addr.symm p₂ :=
    (A.pair_bijective ⟨a.1 + 2, by omega⟩ ⟨b.1 + 2, by omega⟩ hcab).1 hp
  exact addr.symm.injective hr

end TruthMines.MolsSmallOrderBounds
