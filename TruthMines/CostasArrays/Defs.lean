import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Costas Arrays: Difference-Triangle, Auto-Ambiguity, Dihedral Symmetries, and Half-Triangle Reduction

A **Costas array** of order `n` (Costas 1965; Golomb and Taylor 1984) is an `n × n` permutation
matrix whose `n (n - 1) / 2` inter-dot displacement vectors are pairwise distinct, equivalently
whose two-dimensional discrete radar/sonar auto-ambiguity sidelobes have height at most `1` at
every non-zero shift `(u, v) ≠ (0, 0)`.

This module formalizes:
1. `IsCostasPermutation`, `HasDistinctDisplacementVectors`, `crossAmbiguity`, and
   `HasIdealThumbtackAutoAmbiguity`, together with their non-weakening three-way equivalence.
2. Dihedral symmetries (vertical flip, horizontal flip, and matrix transpose / inverse permutation)
   and the general corner-removal reduction lemma (`isCostasPermutation_dropTopLeftCorner`).
3. **Chang's Half-Triangle Reduction Theorem** (`isCostasPermutation_iff_halfDifferenceTriangle`,
   Chang 1987): for any bijection `f : Fin n → Fin n`, distinctness of row-`k` differences for all
   `1 ≤ k ≤ n - 1` is equivalent without weakening to distinctness on the first `⌊(n - 1) / 2⌋`
   rows (`2 * k ≤ n - 1`).
4. A pure-kernel Boolean list certificate checker `checkCostasList` and its soundness theorem
   `exists_costasPermutation_of_checkCostasList`.
-/

namespace TruthMines.CostasArrays

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- A bijection `f : Fin n → Fin n` has the **Costas property** if for every horizontal step `k > 0`
the signed vertical differences `f(i + k) - f(i)` are pairwise distinct across `i`. -/
def IsCostasPermutation {n : ℕ} (f : Fin n → Fin n) : Prop :=
  Function.Bijective f ∧
    ∀ (i j k : ℕ) (hik : i + k < n) (hjk : j + k < n),
      0 < k →
      (f ⟨i + k, hik⟩ : ℤ) - (f ⟨i, lt_of_le_of_lt (Nat.le_add_right i k) hik⟩ : ℤ) =
        (f ⟨j + k, hjk⟩ : ℤ) - (f ⟨j, lt_of_le_of_lt (Nat.le_add_right j k) hjk⟩ : ℤ) →
      i = j

/-- Geometric displacement-vector formulation of a Costas permutation: all ordered pairs of dots
`i₁ < j₁` determine pairwise distinct displacement vectors `(j₁ - i₁, f(j₁) - f(i₁))` in `ℤ × ℤ`. -/
def HasDistinctDisplacementVectors {n : ℕ} (f : Fin n → Fin n) : Prop :=
  Function.Bijective f ∧
    ∀ i₁ j₁ i₂ j₂ : Fin n, i₁ < j₁ → i₂ < j₂ →
      (j₁.val : ℤ) - (i₁.val : ℤ) = (j₂.val : ℤ) - (i₂.val : ℤ) →
      (f j₁ : ℤ) - (f i₁ : ℤ) = (f j₂ : ℤ) - (f i₂ : ℤ) →
      i₁ = i₂ ∧ j₁ = j₂

/-- Two-dimensional discrete radar/sonar cross-ambiguity (cross-correlation) between `f` and `g` at
integer time-frequency shift `(u, v) ∈ ℤ × ℤ`. -/
def crossAmbiguity {n : ℕ} (f g : Fin n → Fin n) (u v : ℤ) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n =>
    (p.1.val : ℤ) + u = (p.2.val : ℤ) ∧ ((f p.1).val : ℤ) + v = ((g p.2).val : ℤ))).card

/-- Ideal thumbtack auto-ambiguity property (Costas 1965): main lobe `crossAmbiguity f f 0 0 = n`
and all sidelobes `crossAmbiguity f f u v ≤ 1` for `(u, v) ≠ (0, 0)`. -/
def HasIdealThumbtackAutoAmbiguity {n : ℕ} (f : Fin n → Fin n) : Prop :=
  Function.Bijective f ∧
    crossAmbiguity f f 0 0 = n ∧
    ∀ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) → crossAmbiguity f f u v ≤ 1

/-- The 18 open orders `1 ≤ n ≤ 100` for which no Costas array is currently known
(Golomb and Taylor 1984; Beard et al. 2007; Drakakis 2011). -/
def OpenOrdersBelowOneHundred : Finset ℕ :=
  {32, 33, 43, 48, 49, 54, 63, 73, 74, 83, 84, 85, 89, 90, 91, 92, 93, 97}

/-- Golomb and Taylor's universal existence question (1984): does a Costas array of order `n` exist
for every positive integer `n ≥ 1`? -/
def GolombAllOrdersCostasConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ f : Fin n → Fin n, IsCostasPermutation f

/-- Exact cardinality and minimal open-order verification for `OpenOrdersBelowOneHundred`. -/
theorem openOrdersBelowOneHundred_card_and_min :
    OpenOrdersBelowOneHundred.card = 18 ∧
      32 ∈ OpenOrdersBelowOneHundred ∧
      33 ∈ OpenOrdersBelowOneHundred ∧
      ∀ n ∈ OpenOrdersBelowOneHundred, 32 ≤ n ∧ n ≤ 100 := by
  decide

/-- Non-weakening equivalence between the difference-triangle Costas property and pairwise
distinctness of all inter-dot displacement vectors. -/
theorem isCostasPermutation_iff_hasDistinctDisplacementVectors
    {n : ℕ} (f : Fin n → Fin n) :
    IsCostasPermutation f ↔ HasDistinctDisplacementVectors f := by
  constructor
  · rintro ⟨hbij, hdiff⟩
    refine ⟨hbij, fun i₁ j₁ i₂ j₂ h1 h2 hdx hdy => ?_⟩
    have hk_pos : 0 < j₁.val - i₁.val := Nat.sub_pos_of_lt h1
    set k := j₁.val - i₁.val
    have hj₁_eq : i₁.val + k = j₁.val := Nat.add_sub_of_le (le_of_lt h1)
    have hj₂_eq : i₂.val + k = j₂.val := by
      have hlt2 : i₂.val < j₂.val := h2
      omega
    have hik : i₁.val + k < n := by rw [hj₁_eq]; exact j₁.isLt
    have hjk : i₂.val + k < n := by rw [hj₂_eq]; exact j₂.isLt
    have hi_eq : i₁.val = i₂.val := by
      apply hdiff i₁.val i₂.val k hik hjk hk_pos
      have ha1 : (⟨i₁.val + k, hik⟩ : Fin n) = j₁ := Fin.ext hj₁_eq
      have ha2 : (⟨i₂.val + k, hjk⟩ : Fin n) = j₂ := Fin.ext hj₂_eq
      have hb1 : (⟨i₁.val, lt_of_le_of_lt (Nat.le_add_right _ _) hik⟩ : Fin n) = i₁ :=
        Fin.ext rfl
      have hb2 : (⟨i₂.val, lt_of_le_of_lt (Nat.le_add_right _ _) hjk⟩ : Fin n) = i₂ :=
        Fin.ext rfl
      rw [ha1, ha2, hb1, hb2]
      exact hdy
    have hj_eq : j₁.val = j₂.val := by omega
    exact ⟨Fin.ext hi_eq, Fin.ext hj_eq⟩
  · rintro ⟨hbij, hvec⟩
    refine ⟨hbij, fun i j k hik hjk hk hdy => ?_⟩
    let i₁ : Fin n := ⟨i, lt_of_le_of_lt (Nat.le_add_right i k) hik⟩
    let j₁ : Fin n := ⟨i + k, hik⟩
    let i₂ : Fin n := ⟨j, lt_of_le_of_lt (Nat.le_add_right j k) hjk⟩
    let j₂ : Fin n := ⟨j + k, hjk⟩
    have h1 : i₁ < j₁ := Nat.lt_add_of_pos_right hk
    have h2 : i₂ < j₂ := Nat.lt_add_of_pos_right hk
    have hdx : (j₁.val : ℤ) - (i₁.val : ℤ) = (j₂.val : ℤ) - (i₂.val : ℤ) := by
      dsimp [i₁, j₁, i₂, j₂]
      omega
    have hres := hvec i₁ j₁ i₂ j₂ h1 h2 hdx hdy
    exact congrArg Fin.val hres.1

/-- Non-weakening equivalence between the Costas property and Costas's 1965 ideal thumbtack
radar/sonar auto-ambiguity specification (`crossAmbiguity f f 0 0 = n` and sidelobes `≤ 1`). -/
theorem isCostasPermutation_iff_hasIdealThumbtackAutoAmbiguity
    {n : ℕ} (f : Fin n → Fin n) :
    IsCostasPermutation f ↔ HasIdealThumbtackAutoAmbiguity f := by
  constructor
  · rintro ⟨hbij, hdiff⟩
    refine ⟨hbij, ?_, ?_⟩
    · unfold crossAmbiguity
      have hdiag :
          Finset.univ.filter (fun p : Fin n × Fin n =>
            (p.1.val : ℤ) + 0 = (p.2.val : ℤ) ∧
              ((f p.1).val : ℤ) + 0 = ((f p.2).val : ℤ)) =
          Finset.univ.image (fun i : Fin n => (i, i)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero, Nat.cast_inj,
          Finset.mem_image]
        constructor
        · rintro ⟨hab, _⟩
          exact ⟨a, by ext <;> simp [hab]⟩
        · rintro ⟨c, hcab⟩
          cases hcab
          exact ⟨rfl, rfl⟩
      rw [hdiag, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    · intro u v huv
      unfold crossAmbiguity
      rw [Finset.card_le_one]
      intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      rcases lt_trichotomy u 0 with hu_neg | hu_zero | hu_pos
      · set k : ℕ := (-u).toNat
        have hk_eq : (k : ℤ) = -u := Int.toNat_of_nonneg (by linarith)
        have hk_pos : 0 < k := by omega
        have ha₁ : b₁.val + k = a₁.val := by omega
        have ha₂ : b₂.val + k = a₂.val := by omega
        have hb₁k : b₁.val + k < n := by rw [ha₁]; exact a₁.isLt
        have hb₂k : b₂.val + k < n := by rw [ha₂]; exact a₂.isLt
        have hbeq : b₁.val = b₂.val := by
          apply hdiff b₁.val b₂.val k hb₁k hb₂k hk_pos
          have hx1 : (⟨b₁.val + k, hb₁k⟩ : Fin n) = a₁ := Fin.ext ha₁
          have hx2 : (⟨b₂.val + k, hb₂k⟩ : Fin n) = a₂ := Fin.ext ha₂
          have hy1 : (⟨b₁.val, lt_of_le_of_lt (Nat.le_add_right _ _) hb₁k⟩ : Fin n) = b₁ :=
            Fin.ext rfl
          have hy2 : (⟨b₂.val, lt_of_le_of_lt (Nat.le_add_right _ _) hb₂k⟩ : Fin n) = b₂ :=
            Fin.ext rfl
          rw [hx1, hx2, hy1, hy2]
          linarith [hp₁.2, hp₂.2]
        have haeq : a₁.val = a₂.val := by omega
        exact Prod.ext (Fin.ext haeq) (Fin.ext hbeq)
      · subst hu_zero
        have hv : v ≠ 0 := huv.resolve_left (by decide)
        have hab₁ : a₁ = b₁ := Fin.ext (by omega)
        subst hab₁
        exfalso
        apply hv
        linarith [hp₁.2]
      · set k : ℕ := u.toNat
        have hk_eq : (k : ℤ) = u := Int.toNat_of_nonneg (le_of_lt hu_pos)
        have hk_pos : 0 < k := by omega
        have hb₁ : a₁.val + k = b₁.val := by omega
        have hb₂ : a₂.val + k = b₂.val := by omega
        have ha₁k : a₁.val + k < n := by rw [hb₁]; exact b₁.isLt
        have ha₂k : a₂.val + k < n := by rw [hb₂]; exact b₂.isLt
        have haeq : a₁.val = a₂.val := by
          apply hdiff a₁.val a₂.val k ha₁k ha₂k hk_pos
          have hx1 : (⟨a₁.val + k, ha₁k⟩ : Fin n) = b₁ := Fin.ext hb₁
          have hx2 : (⟨a₂.val + k, ha₂k⟩ : Fin n) = b₂ := Fin.ext hb₂
          have hy1 : (⟨a₁.val, lt_of_le_of_lt (Nat.le_add_right _ _) ha₁k⟩ : Fin n) = a₁ :=
            Fin.ext rfl
          have hy2 : (⟨a₂.val, lt_of_le_of_lt (Nat.le_add_right _ _) ha₂k⟩ : Fin n) = a₂ :=
            Fin.ext rfl
          rw [hx1, hx2, hy1, hy2]
          linarith [hp₁.2, hp₂.2]
        have hbeq : b₁.val = b₂.val := by omega
        exact Prod.ext (Fin.ext haeq) (Fin.ext hbeq)
  · rintro ⟨hbij, _, hside⟩
    refine ⟨hbij, fun i j k hik hjk hk hdy => ?_⟩
    set v : ℤ := (f ⟨i + k, hik⟩ : ℤ) - (f ⟨i, lt_of_le_of_lt (Nat.le_add_right i k) hik⟩ : ℤ)
    have hcard := hside (k : ℤ) v (Or.inl (by omega))
    unfold crossAmbiguity at hcard
    rw [Finset.card_le_one] at hcard
    let p₁ : Fin n × Fin n := (⟨i, lt_of_le_of_lt (Nat.le_add_right i k) hik⟩, ⟨i + k, hik⟩)
    let p₂ : Fin n × Fin n := (⟨j, lt_of_le_of_lt (Nat.le_add_right j k) hjk⟩, ⟨j + k, hjk⟩)
    have hp₁ : p₁ ∈ Finset.univ.filter (fun p : Fin n × Fin n =>
        (p.1.val : ℤ) + (k : ℤ) = (p.2.val : ℤ) ∧
          ((f p.1).val : ℤ) + v = ((f p.2).val : ℤ)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, p₁, v]
      constructor <;> omega
    have hp₂ : p₂ ∈ Finset.univ.filter (fun p : Fin n × Fin n =>
        (p.1.val : ℤ) + (k : ℤ) = (p.2.val : ℤ) ∧
          ((f p.1).val : ℤ) + v = ((f p.2).val : ℤ)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, p₂, v]
      constructor
      · omega
      · linarith
    have heq := hcard p₁ hp₁ p₂ hp₂
    exact congrArg (fun p => p.1.val) heq

/-- Vertical reflection `i ↦ n - 1 - f(i)` preserves the Costas property. -/
theorem isCostasPermutation_verticalFlip {n : ℕ} {f : Fin n → Fin n}
    (hf : IsCostasPermutation f) :
    IsCostasPermutation (fun i : Fin n => ⟨n - 1 - (f i).val, by omega⟩) := by
  rcases hf with ⟨hbij, hdiff⟩
  have hinj : Function.Injective (fun i : Fin n => (⟨n - 1 - (f i).val, by omega⟩ : Fin n)) := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp at hval
    have hfa : (f a).val < n := (f a).isLt
    have hfb : (f b).val < n := (f b).isLt
    have hfeq : f a = f b := Fin.ext (by omega)
    exact hbij.1 hfeq
  refine ⟨(Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩, fun i j k hik hjk hk hdy => ?_⟩
  apply hdiff i j k hik hjk hk
  dsimp at hdy
  have h1 : (f ⟨i + k, hik⟩).val < n := (f _).isLt
  have h2 : (f ⟨i, lt_of_le_of_lt (Nat.le_add_right i k) hik⟩).val < n := (f _).isLt
  have h3 : (f ⟨j + k, hjk⟩).val < n := (f _).isLt
  have h4 : (f ⟨j, lt_of_le_of_lt (Nat.le_add_right j k) hjk⟩).val < n := (f _).isLt
  omega

/-- Horizontal reflection `i ↦ f(n - 1 - i)` preserves the Costas property. -/
theorem isCostasPermutation_horizontalFlip {n : ℕ} {f : Fin n → Fin n}
    (hf : IsCostasPermutation f) :
    IsCostasPermutation (fun i : Fin n => f ⟨n - 1 - i.val, by omega⟩) := by
  rcases hf with ⟨hbij, hdiff⟩
  have hinj : Function.Injective (fun i : Fin n => f ⟨n - 1 - i.val, by omega⟩) := by
    intro a b hab
    have harg := congrArg Fin.val (hbij.1 hab)
    dsimp at harg
    have ha : a.val < n := a.isLt
    have hb : b.val < n := b.isLt
    exact Fin.ext (by omega)
  refine ⟨(Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩, fun i j k hik hjk hk hdy => ?_⟩
  dsimp at hdy
  have hi' : (n - 1 - (i + k)) + k < n := by omega
  have hj' : (n - 1 - (j + k)) + k < n := by omega
  have heq := hdiff (n - 1 - (i + k)) (n - 1 - (j + k)) k hi' hj' hk (by
    have ha1 : (⟨n - 1 - (i + k) + k, hi'⟩ : Fin n) = ⟨n - 1 - i, by omega⟩ :=
      Fin.ext (by simp only; omega)
    have ha2 : (⟨n - 1 - (j + k) + k, hj'⟩ : Fin n) = ⟨n - 1 - j, by omega⟩ :=
      Fin.ext (by simp only; omega)
    have hb1 : (⟨n - 1 - (i + k), lt_of_le_of_lt (Nat.le_add_right _ _) hi'⟩ : Fin n) =
        ⟨n - 1 - (i + k), by omega⟩ := Fin.ext rfl
    have hb2 : (⟨n - 1 - (j + k), lt_of_le_of_lt (Nat.le_add_right _ _) hj'⟩ : Fin n) =
        ⟨n - 1 - (j + k), by omega⟩ := Fin.ext rfl
    rw [ha1, ha2, hb1, hb2]
    linarith)
  omega

/-- Matrix transpose / inverse bijection `e.symm` preserves the Costas property. -/
theorem isCostasPermutation_symm {n : ℕ} (e : Fin n ≃ Fin n)
    (he : IsCostasPermutation e) :
    IsCostasPermutation e.symm := by
  rw [isCostasPermutation_iff_hasDistinctDisplacementVectors] at he ⊢
  rcases he with ⟨_, hvec⟩
  refine ⟨e.symm.bijective, fun i₁ j₁ i₂ j₂ h1 h2 hdx hdy => ?_⟩
  let a₁ := e.symm i₁
  let b₁ := e.symm j₁
  let a₂ := e.symm i₂
  let b₂ := e.symm j₂
  have hne₁ : a₁ ≠ b₁ := fun h => ne_of_lt h1 (by simpa [a₁, b₁] using congrArg e h)
  rcases lt_or_gt_of_ne hne₁ with hab₁ | hba₁
  · have hpos₁ : 0 < (b₁.val : ℤ) - (a₁.val : ℤ) := by
      have : a₁.val < b₁.val := hab₁
      omega
    have hab₂ : a₂ < b₂ := by
      have : (a₂.val : ℤ) < (b₂.val : ℤ) := by linarith
      exact Nat.cast_lt.mp this
    have hres := hvec a₁ b₁ a₂ b₂ hab₁ hab₂ hdy (by
      simp only [a₁, b₁, a₂, b₂, Equiv.apply_symm_apply]
      exact hdx)
    exact ⟨by simpa [a₁, a₂] using congrArg e hres.1,
           by simpa [b₁, b₂] using congrArg e hres.2⟩
  · have hneg₁ : (b₁.val : ℤ) - (a₁.val : ℤ) < 0 := by
      have : b₁.val < a₁.val := hba₁
      omega
    have hba₂ : b₂ < a₂ := by
      have : (b₂.val : ℤ) < (a₂.val : ℤ) := by linarith
      exact Nat.cast_lt.mp this
    have hres := hvec b₁ a₁ b₂ a₂ hba₁ hba₂ (by linarith) (by
      simp only [a₁, b₁, a₂, b₂, Equiv.apply_symm_apply]
      linarith)
    exact ⟨by simpa [a₁, a₂] using congrArg e hres.2,
           by simpa [b₁, b₂] using congrArg e hres.1⟩

/-- **Corner-Removal Reduction Lemma**: deleting a top-left corner dot `f(0) = 0` from a Costas
permutation of order `n + 1` yields a Costas permutation of order `n`. -/
theorem isCostasPermutation_dropTopLeftCorner {n : ℕ} {f : Fin (n + 1) → Fin (n + 1)}
    (hf : IsCostasPermutation f) (hcorner : (f 0).val = 0) :
    IsCostasPermutation (fun i : Fin n =>
      ⟨(f i.succ).val - 1, by
        have hlt : (f i.succ).val < n + 1 := (f i.succ).isLt
        have hne : f i.succ ≠ f 0 := fun h => Fin.succ_ne_zero i (hf.1.1 h)
        have hval_ne : (f i.succ).val ≠ 0 := fun h => hne (Fin.ext (by omega))
        omega⟩) := by
  rcases hf with ⟨hbij, hdiff⟩
  have hpos_succ : ∀ i : Fin n, 1 ≤ (f i.succ).val := by
    intro i
    have hne : f i.succ ≠ f 0 := fun h => Fin.succ_ne_zero i (hbij.1 h)
    have hval_ne : (f i.succ).val ≠ 0 := fun h => hne (Fin.ext (by omega))
    omega
  let g : Fin n → Fin n := fun i => ⟨(f i.succ).val - 1, by
    have hlt := (f i.succ).isLt
    have hp := hpos_succ i
    omega⟩
  have hinj : Function.Injective g := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp [g] at hval
    have ha := hpos_succ a
    have hb := hpos_succ b
    have hfeq : f a.succ = f b.succ := Fin.ext (by omega)
    exact Fin.succ_inj.mp (hbij.1 hfeq)
  refine ⟨(Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩, fun i j k hik hjk hk hdy => ?_⟩
  have hik' : (i + 1) + k < n + 1 := by omega
  have hjk' : (j + 1) + k < n + 1 := by omega
  have heq := hdiff (i + 1) (j + 1) k hik' hjk' hk (by
    have p1 := hpos_succ ⟨i + k, hik⟩
    have p2 := hpos_succ ⟨i, lt_of_le_of_lt (Nat.le_add_right i k) hik⟩
    have p3 := hpos_succ ⟨j + k, hjk⟩
    have p4 := hpos_succ ⟨j, lt_of_le_of_lt (Nat.le_add_right j k) hjk⟩
    dsimp [g, Fin.succ] at hdy p1 p2 p3 p4
    have e1 : (⟨i + 1 + k, hik'⟩ : Fin (n + 1)) = ⟨i + k + 1, by omega⟩ := Fin.ext (by simp only; omega)
    have e2 : (⟨j + 1 + k, hjk'⟩ : Fin (n + 1)) = ⟨j + k + 1, by omega⟩ := Fin.ext (by simp only; omega)
    rw [e1, e2]
    omega)
  omega

/-- **Chang's Half-Triangle Theorem (1987)**: for any bijection `f : Fin n → Fin n`, `f` is a
Costas permutation if and only if its difference-triangle rows are duplicate-free for horizontal
steps `1 ≤ k` satisfying `2 * k ≤ n - 1`. -/
theorem isCostasPermutation_iff_halfDifferenceTriangle
    {n : ℕ} (f : Fin n → Fin n) :
    IsCostasPermutation f ↔
      (Function.Bijective f ∧
        ∀ (i j k : ℕ) (hik : i + k < n) (hjk : j + k < n),
          0 < k → 2 * k ≤ n - 1 →
          (f ⟨i + k, hik⟩ : ℤ) - (f ⟨i, lt_of_le_of_lt (Nat.le_add_right i k) hik⟩ : ℤ) =
            (f ⟨j + k, hjk⟩ : ℤ) - (f ⟨j, lt_of_le_of_lt (Nat.le_add_right j k) hjk⟩ : ℤ) →
          i = j) := by
  constructor
  · rintro ⟨hbij, hdiff⟩
    exact ⟨hbij, fun i j k hik hjk hk _ hdy => hdiff i j k hik hjk hk hdy⟩
  · rintro ⟨hbij, hhalf⟩
    refine ⟨hbij, fun i j k hik hjk hk hdy => ?_⟩
    by_cases h2k : 2 * k ≤ n - 1
    · exact hhalf i j k hik hjk hk h2k hdy
    · rcases lt_trichotomy i j with hij | hij | hji
      · exfalso
        set d := j - i
        have hd_pos : 0 < d := Nat.sub_pos_of_lt hij
        have h2d : 2 * d ≤ n - 1 := by omega
        have hid : i + d < n := by omega
        have hikd : (i + k) + d < n := by omega
        have hswap :
            (f ⟨i + d, hid⟩ : ℤ) -
                (f ⟨i, lt_of_le_of_lt (Nat.le_add_right i d) hid⟩ : ℤ) =
              (f ⟨(i + k) + d, hikd⟩ : ℤ) -
                (f ⟨i + k, lt_of_le_of_lt (Nat.le_add_right (i + k) d) hikd⟩ : ℤ) := by
          have e1 : (⟨i + d, hid⟩ : Fin n) = ⟨j, lt_of_le_of_lt (Nat.le_add_right j k) hjk⟩ :=
            Fin.ext (by simp only [d]; omega)
          have e2 : (⟨(i + k) + d, hikd⟩ : Fin n) = ⟨j + k, hjk⟩ :=
            Fin.ext (by simp only [d]; omega)
          have e3 : (⟨i, lt_of_le_of_lt (Nat.le_add_right i d) hid⟩ : Fin n) =
              ⟨i, lt_of_le_of_lt (Nat.le_add_right i k) hik⟩ := Fin.ext rfl
          have e4 : (⟨i + k, lt_of_le_of_lt (Nat.le_add_right (i + k) d) hikd⟩ : Fin n) =
              ⟨i + k, hik⟩ := Fin.ext rfl
          rw [e1, e2, e3, e4]
          linarith
        have heq := hhalf i (i + k) d hid hikd hd_pos h2d hswap
        omega
      · exact hij
      · exfalso
        set d := i - j
        have hd_pos : 0 < d := Nat.sub_pos_of_lt hji
        have h2d : 2 * d ≤ n - 1 := by omega
        have hjd : j + d < n := by omega
        have hjkd : (j + k) + d < n := by omega
        have hswap :
            (f ⟨j + d, hjd⟩ : ℤ) -
                (f ⟨j, lt_of_le_of_lt (Nat.le_add_right j d) hjd⟩ : ℤ) =
              (f ⟨(j + k) + d, hjkd⟩ : ℤ) -
                (f ⟨j + k, lt_of_le_of_lt (Nat.le_add_right (j + k) d) hjkd⟩ : ℤ) := by
          have e1 : (⟨j + d, hjd⟩ : Fin n) = ⟨i, lt_of_le_of_lt (Nat.le_add_right i k) hik⟩ :=
            Fin.ext (by simp only [d]; omega)
          have e2 : (⟨(j + k) + d, hjkd⟩ : Fin n) = ⟨i + k, hik⟩ :=
            Fin.ext (by simp only [d]; omega)
          have e3 : (⟨j, lt_of_le_of_lt (Nat.le_add_right j d) hjd⟩ : Fin n) =
              ⟨j, lt_of_le_of_lt (Nat.le_add_right j k) hjk⟩ := Fin.ext rfl
          have e4 : (⟨j + k, lt_of_le_of_lt (Nat.le_add_right (j + k) d) hjkd⟩ : Fin n) =
              ⟨j + k, hjk⟩ := Fin.ext rfl
          rw [e1, e2, e3, e4]
          linarith
        have heq := hhalf j (j + k) d hjd hjkd hd_pos h2d hswap
        omega

/-- Pure-kernel Boolean check that all entries of a list of natural numbers are pairwise distinct
(using Lean's kernel-primitive `Nat` equality). -/
def listContainsNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => Nat.beq x y || listContainsNat x ys

private theorem not_mem_of_listContainsNat_false {x : ℕ} :
    ∀ {ys : List ℕ}, listContainsNat x ys = false → x ∉ ys
  | [], _ => List.not_mem_nil
  | y :: ys, h => by
    simp only [listContainsNat, Bool.or_eq_false_iff] at h
    have hxy : x ≠ y := fun heq => by
      subst heq
      have ht : Nat.beq x x = true := Nat.beq_refl x
      rw [ht] at h
      exact Bool.noConfusion h.1
    exact List.not_mem_cons_of_ne_of_not_mem hxy (not_mem_of_listContainsNat_false h.2)

def allDistinctNat : List ℕ → Bool
  | [] => true
  | x :: xs => (!listContainsNat x xs) && allDistinctNat xs

private theorem nodup_of_allDistinctNat :
    ∀ {xs : List ℕ}, allDistinctNat xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, h => by
    simp only [allDistinctNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨not_mem_of_listContainsNat_false h.1, nodup_of_allDistinctNat h.2⟩

/-- Linear-time shifted row-difference builder `(n + y) - x : ℕ` for aligned suffixes `xs` and
`ys = xs.drop k`, avoiding `O(n²)` indexed lookups and avoiding non-primitive `Int` unfolding in
kernel reduction. -/
def zipShiftedDiffs (n : ℕ) : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys => ((n + y) - x) :: zipShiftedDiffs n xs ys
  | _, _ => []

private theorem zipShiftedDiffs_length (n : ℕ) :
    ∀ (xs ys : List ℕ), (zipShiftedDiffs n xs ys).length = min xs.length ys.length
  | [], _ => by simp [zipShiftedDiffs]
  | _ :: _, [] => by simp [zipShiftedDiffs]
  | _ :: xs, _ :: ys => by
    simp [zipShiftedDiffs, zipShiftedDiffs_length n xs ys, Nat.succ_min_succ]

private theorem zipShiftedDiffs_getElem (n : ℕ) :
    ∀ (xs ys : List ℕ) (i : ℕ) (hi : i < (zipShiftedDiffs n xs ys).length),
      (zipShiftedDiffs n xs ys)[i]'hi =
        (n + ys[i]'(by
          rw [zipShiftedDiffs_length] at hi
          exact lt_of_lt_of_le hi (Nat.min_le_right _ _))) -
        xs[i]'(by
          rw [zipShiftedDiffs_length] at hi
          exact lt_of_lt_of_le hi (Nat.min_le_left _ _))
  | [], _, _, hi => by simp [zipShiftedDiffs] at hi
  | _ :: _, [], _, hi => by simp [zipShiftedDiffs] at hi
  | x :: xs, y :: ys, 0, _ => by simp [zipShiftedDiffs]
  | _ :: xs, _ :: ys, i + 1, hi => by
    simp only [zipShiftedDiffs, List.getElem_cons_succ]
    exact zipShiftedDiffs_getElem n xs ys i (by simpa [zipShiftedDiffs] using hi)

/-- Tail-recursive loop checking Chang's half difference triangle for steps `k`, `k + 1`, … -/
def checkHalfRowsAux (n : ℕ) (xs : List ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | rem + 1, k, ys =>
    match ys with
    | [] => true
    | _ :: ysTail =>
      allDistinctNat (zipShiftedDiffs n xs ys) && checkHalfRowsAux n xs rem (k + 1) ysTail

private theorem checkHalfRowsAux_sound (n : ℕ) (xs : List ℕ) :
    ∀ (rem k : ℕ) (ys : List ℕ),
      ys = xs.drop k →
      checkHalfRowsAux n xs rem k ys = true →
      ∀ m : ℕ, k ≤ m → m < k + rem →
        (zipShiftedDiffs n xs (xs.drop m)).Nodup
  | 0, k, _, _, _, m, hkm, hlt => by omega
  | rem + 1, k, ys, hys, hok, m, hkm, hlt => by
    unfold checkHalfRowsAux at hok
    cases hcase : ys with
    | nil =>
      have hdrop_nil : xs.drop m = [] := by
        have hlen_le : xs.length ≤ k := List.drop_eq_nil_iff.mp (hys.symm.trans hcase)
        exact List.drop_eq_nil_iff.mpr (le_trans hlen_le hkm)
      rw [hdrop_nil]
      cases xs <;> simp [zipShiftedDiffs]
    | cons y ysTail =>
      rw [hcase] at hok
      simp only [Bool.and_eq_true] at hok
      rcases eq_or_lt_of_le hkm with rfl | hgt
      · rw [← hys, hcase]
        exact nodup_of_allDistinctNat hok.1
      · have htail_eq : ysTail = xs.drop (k + 1) := by
          have h1 : y :: ysTail = xs.drop k := hcase.symm.trans hys
          rw [← List.drop_drop, ← h1]
          rfl
        exact checkHalfRowsAux_sound n xs rem (k + 1) ysTail htail_eq hok.2 m hgt (by omega)

/-- Fast pure-kernel Boolean certificate verifier for a Costas permutation given as a 0-indexed list
`xs : List ℕ` of length `n`, checking Chang's half difference triangle `1 ≤ k ≤ (n - 1) / 2` using
only kernel-primitive `Nat` arithmetic. -/
def checkCostasList (n : ℕ) (xs : List ℕ) : Bool :=
  Nat.beq xs.length n &&
    (xs.all (fun v => Nat.ble (v + 1) n)) &&
    (allDistinctNat xs) &&
    checkHalfRowsAux n xs ((n - 1) / 2) 1 (xs.drop 1)

/-- Soundness of `checkCostasList`: any list passing `checkCostasList n xs = true` defines a valid
pure-kernel `IsCostasPermutation` of order `n`. -/
theorem exists_costasPermutation_of_checkCostasList {n : ℕ} {xs : List ℕ}
    (h : checkCostasList n xs = true) :
    ∃ f : Fin n → Fin n, IsCostasPermutation f := by
  unfold checkCostasList at h
  simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨hlen, hbound⟩, hnodup_xs⟩, hrows⟩
  have hlt : ∀ idx : Fin n, xs[idx.val]'(by rw [hlen]; exact idx.isLt) < n := by
    intro idx
    exact Nat.le_of_ble_eq_true (hbound _ (List.getElem_mem _))
  let f : Fin n → Fin n := fun idx => ⟨xs[idx.val]'(by rw [hlen]; exact idx.isLt), hlt idx⟩
  have hnodup : xs.Nodup := nodup_of_allDistinctNat hnodup_xs
  have hinj : Function.Injective f := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp [f] at hval
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hval)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩
  refine ⟨f, (isCostasPermutation_iff_halfDifferenceTriangle f).mpr ⟨hbij, ?_⟩⟩
  intro i j k hik hjk hk h2k hdy
  have hrow_nodup : (zipShiftedDiffs n xs (xs.drop k)).Nodup :=
    checkHalfRowsAux_sound n xs ((n - 1) / 2) 1 (xs.drop 1) rfl hrows k hk (by omega)
  have hlen_zip : (zipShiftedDiffs n xs (xs.drop k)).length = n - k := by
    rw [zipShiftedDiffs_length, List.length_drop, hlen]
    omega
  have hi_z : i < (zipShiftedDiffs n xs (xs.drop k)).length := by rw [hlen_zip]; omega
  have hj_z : j < (zipShiftedDiffs n xs (xs.drop k)).length := by rw [hlen_zip]; omega
  have hzi := zipShiftedDiffs_getElem n xs (xs.drop k) i hi_z
  have hzj := zipShiftedDiffs_getElem n xs (xs.drop k) j hj_z
  simp only [List.getElem_drop] at hzi hzj
  have hfi : (f ⟨i, lt_of_le_of_lt (Nat.le_add_right i k) hik⟩).val < n := (f _).isLt
  have hfik : (f ⟨i + k, hik⟩).val < n := (f _).isLt
  have hfj : (f ⟨j, lt_of_le_of_lt (Nat.le_add_right j k) hjk⟩).val < n := (f _).isLt
  have hfjk : (f ⟨j + k, hjk⟩).val < n := (f _).isLt
  dsimp [f] at hdy hfi hfik hfj hfjk
  have hki : k + i = i + k := Nat.add_comm k i
  have hkj : k + j = j + k := Nat.add_comm k j
  have hnat_eq :
      (zipShiftedDiffs n xs (xs.drop k))[i]'hi_z =
        (zipShiftedDiffs n xs (xs.drop k))[j]'hj_z := by
    rw [hzi, hzj]
    have e1 : xs[k + i]'(by rw [hlen]; omega) = xs[i + k]'(by rw [hlen]; exact hik) := by
      simp [hki]
    have e2 : xs[k + j]'(by rw [hlen]; omega) = xs[j + k]'(by rw [hlen]; exact hjk) := by
      simp [hkj]
    rw [e1, e2]
    omega
  exact (List.Nodup.getElem_inj_iff hrow_nodup).mp hnat_eq

end TruthMines.CostasArrays
