module

public import TruthMines.CyclicPhaseMomentMatching.FirstReturnBounds
public import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

/-!
# Acyclic Subset-Mixture Reduction, Sharp Compact-Strip Upper Bound, and `(n + 1)`-Phase Obstruction

Every `n`-state acyclic phase-type representation `P : PHRep n` (`IsAcyclic P.T`) reduces by
conditioning on embedded-chain sample paths to a finite mixture `SubsetMixture n` over subsets of
`n` fixed positive exponential holding means (with `∅` representing any initial atom at zero).

From this representation we prove:
1. Fastest-exponential extraction (`subsetMixture_extract_min`), splitting any unit-mean atom-free
   `SubsetMixture (n + 1)` into an independent exponential of mean `b ∈ (0, 1]` plus a residual
   `SubsetMixture n`.
2. The centered cubic inequality for sums of `n` independent exponentials (`sum_cubes_cap`).
3. The sharp Bobbio–Horváth–Telek compact-strip `APH(n)` upper bound (`aph_compact_strip_upper_bound`)
   for all `n ≥ 2`, with or without an atom at zero, together with its concrete `n = 3` evaluation
   `m₃ ≤ 1792 / 9` at `(m₁, m₂) = (4, 24)`.
4. The `(n + 1)`-phase atom-free lower bound and exact boundary obstruction
   (`atomFree_aph_succ_boundary_obstruction`) for `x ≥ (n + 5) / (n + 2)`, `x > (n + 1) / n`.
-/

@[expose] public section

namespace TruthMines.CyclicPhaseMomentMatching

open scoped BigOperators
open Matrix Equiv

/-! ### Subset Power Sums, Cumulant-to-Moment Polynomials, and `SubsetMixture` -/

/-- `k`-th power sum `∑_{i ∈ S} (a i)^k` of holding means on a subset `S`. -/
def subsetPowSum {n : ℕ} (k : ℕ) (a : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, (a i) ^ k

/-- Raw first moment `E[X_S]` of a sum of independent exponentials with means `{a i : i ∈ S}`. -/
def subsetM1 {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  subsetPowSum 1 a S

/-- Raw second moment `E[X_S^2] = s₁^2 + s₂` of `X_S`. -/
def subsetM2 {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (subsetPowSum 1 a S) ^ 2 + subsetPowSum 2 a S

/-- Raw third moment `E[X_S^3] = s₁^3 + 3 s₁ s₂ + 2 s₃` of `X_S`. -/
def subsetM3 {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (subsetPowSum 1 a S) ^ 3 + 3 * (subsetPowSum 1 a S) * (subsetPowSum 2 a S) +
    2 * (subsetPowSum 3 a S)

@[simp]
lemma subsetPowSum_empty {n : ℕ} (k : ℕ) (a : Fin n → ℝ) :
    subsetPowSum k a ∅ = 0 := by
  simp [subsetPowSum]

@[simp]
lemma subsetM1_empty {n : ℕ} (a : Fin n → ℝ) : subsetM1 a ∅ = 0 := by
  simp [subsetM1]

@[simp]
lemma subsetM2_empty {n : ℕ} (a : Fin n → ℝ) : subsetM2 a ∅ = 0 := by
  simp [subsetM2]

@[simp]
lemma subsetM3_empty {n : ℕ} (a : Fin n → ℝ) : subsetM3 a ∅ = 0 := by
  simp [subsetM3]

lemma subsetM1_nonneg {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (S : Finset (Fin n)) :
    0 ≤ subsetM1 a S := by
  unfold subsetM1 subsetPowSum
  exact Finset.sum_nonneg (fun i _ => by simpa using ha i)

lemma subsetM2_nonneg {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) :
    0 ≤ subsetM2 a S := by
  unfold subsetM2 subsetPowSum
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

lemma subsetM3_nonneg {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (S : Finset (Fin n)) :
    0 ≤ subsetM3 a S := by
  unfold subsetM3 subsetPowSum
  have hs1 : 0 ≤ ∑ i ∈ S, (a i) ^ 1 := Finset.sum_nonneg (fun i _ => by simpa using ha i)
  have hs2 : 0 ≤ ∑ i ∈ S, (a i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hs3 : 0 ≤ ∑ i ∈ S, (a i) ^ 3 :=
    Finset.sum_nonneg (fun i _ => pow_nonneg (ha i) 3)
  positivity

/-- Finite mixture over subsets of `n` fixed positive exponential holding means `a : Fin n → ℝ`.
Weight `w ∅` represents the atom at zero. -/
structure SubsetMixture (n : ℕ) where
  a : Fin n → ℝ
  w : Finset (Fin n) → ℝ
  a_pos : ∀ i, 0 < a i
  w_nonneg : ∀ S, 0 ≤ w S
  w_sum_one : ∑ S : Finset (Fin n), w S = 1

namespace SubsetMixture

/-- Atom-free predicate: zero probability on the empty subset. -/
def IsAtomFree {n : ℕ} (M : SubsetMixture n) : Prop :=
  M.w ∅ = 0

/-- First raw moment of `M`. -/
def m1 {n : ℕ} (M : SubsetMixture n) : ℝ :=
  ∑ S : Finset (Fin n), M.w S * subsetM1 M.a S

/-- Second raw moment of `M`. -/
def m2 {n : ℕ} (M : SubsetMixture n) : ℝ :=
  ∑ S : Finset (Fin n), M.w S * subsetM2 M.a S

/-- Third raw moment of `M`. -/
def m3 {n : ℕ} (M : SubsetMixture n) : ℝ :=
  ∑ S : Finset (Fin n), M.w S * subsetM3 M.a S

lemma m1_nonneg {n : ℕ} (M : SubsetMixture n) : 0 ≤ M.m1 :=
  Finset.sum_nonneg (fun S _ =>
    mul_nonneg (M.w_nonneg S) (subsetM1_nonneg (fun i => le_of_lt (M.a_pos i)) S))

lemma m2_nonneg {n : ℕ} (M : SubsetMixture n) : 0 ≤ M.m2 :=
  Finset.sum_nonneg (fun S _ => mul_nonneg (M.w_nonneg S) (subsetM2_nonneg M.a S))

lemma m3_nonneg {n : ℕ} (M : SubsetMixture n) : 0 ≤ M.m3 :=
  Finset.sum_nonneg (fun S _ =>
    mul_nonneg (M.w_nonneg S) (subsetM3_nonneg (fun i => le_of_lt (M.a_pos i)) S))

/-- Positive time-rescaling of a `SubsetMixture n` by `c > 0`. -/
def scale {n : ℕ} (M : SubsetMixture n) (c : ℝ) (hc : 0 < c) : SubsetMixture n where
  a := fun i => c * M.a i
  w := M.w
  a_pos := fun i => mul_pos hc (M.a_pos i)
  w_nonneg := M.w_nonneg
  w_sum_one := M.w_sum_one

lemma scale_w_empty {n : ℕ} (M : SubsetMixture n) (c : ℝ) (hc : 0 < c) :
    (M.scale c hc).w ∅ = M.w ∅ := rfl

lemma scale_moments {n : ℕ} (M : SubsetMixture n) (c : ℝ) (hc : 0 < c) :
    (M.scale c hc).m1 = c * M.m1 ∧
    (M.scale c hc).m2 = c ^ 2 * M.m2 ∧
    (M.scale c hc).m3 = c ^ 3 * M.m3 := by
  have hp1 : ∀ S, subsetPowSum 1 (fun i => c * M.a i) S = c * subsetPowSum 1 M.a S := by
    intro S; simp only [subsetPowSum, pow_one, Finset.mul_sum]
  have hp2 : ∀ S, subsetPowSum 2 (fun i => c * M.a i) S = c ^ 2 * subsetPowSum 2 M.a S := by
    intro S; simp only [subsetPowSum, mul_pow, Finset.mul_sum]
  have hp3 : ∀ S, subsetPowSum 3 (fun i => c * M.a i) S = c ^ 3 * subsetPowSum 3 M.a S := by
    intro S; simp only [subsetPowSum, mul_pow, Finset.mul_sum]
  refine ⟨?_, ?_, ?_⟩
  · simp only [m1, scale, subsetM1, hp1, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro S _; ring
  · simp only [m2, scale, subsetM2, hp1, hp2, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro S _; ring
  · simp only [m3, scale, subsetM3, hp1, hp2, hp3, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro S _; ring

/-- Reindexing stages of a `SubsetMixture n` along `σ : Equiv.Perm (Fin n)` (`a' i = M.a (σ i)`). -/
noncomputable def reindex {n : ℕ} (M : SubsetMixture n) (σ : Equiv.Perm (Fin n)) :
    SubsetMixture n := by
  let f : Finset (Fin n) ≃ Finset (Fin n) :=
    { toFun := fun S => S.map σ.toEmbedding
      invFun := fun S => S.map σ.symm.toEmbedding
      left_inv := fun S => by ext x; simp
      right_inv := fun S => by ext x; simp }
  refine
    { a := fun i => M.a (σ i)
      w := fun S => M.w (f S)
      a_pos := fun i => M.a_pos (σ i)
      w_nonneg := fun S => M.w_nonneg (f S)
      w_sum_one := ?_ }
  rw [Equiv.sum_comp f M.w]
  exact M.w_sum_one

lemma reindex_w_empty {n : ℕ} (M : SubsetMixture n) (σ : Equiv.Perm (Fin n)) :
    (M.reindex σ).w ∅ = M.w ∅ := by
  simp [reindex]

lemma reindex_moments {n : ℕ} (M : SubsetMixture n) (σ : Equiv.Perm (Fin n)) :
    (M.reindex σ).m1 = M.m1 ∧ (M.reindex σ).m2 = M.m2 ∧ (M.reindex σ).m3 = M.m3 := by
  let f : Finset (Fin n) ≃ Finset (Fin n) :=
    { toFun := fun S => S.map σ.toEmbedding
      invFun := fun S => S.map σ.symm.toEmbedding
      left_inv := fun S => by ext x; simp
      right_inv := fun S => by ext x; simp }
  have hpow : ∀ (k : ℕ) (S : Finset (Fin n)),
      subsetPowSum k (fun i => M.a (σ i)) S = subsetPowSum k M.a (f S) := by
    intro k S
    simp [subsetPowSum, f, Finset.sum_map]
  refine ⟨?_, ?_, ?_⟩
  · change ∑ S, M.w (f S) * subsetM1 (fun i => M.a (σ i)) S = ∑ S, M.w S * subsetM1 M.a S
    have h1 : ∀ S, subsetM1 (fun i => M.a (σ i)) S = subsetM1 M.a (f S) := fun S => hpow 1 S
    simp_rw [h1]
    exact Equiv.sum_comp f (fun T => M.w T * subsetM1 M.a T)
  · change ∑ S, M.w (f S) * subsetM2 (fun i => M.a (σ i)) S = ∑ S, M.w S * subsetM2 M.a S
    have h2 : ∀ S, subsetM2 (fun i => M.a (σ i)) S = subsetM2 M.a (f S) := by
      intro S; simp only [subsetM2, hpow]
    simp_rw [h2]
    exact Equiv.sum_comp f (fun T => M.w T * subsetM2 M.a T)
  · change ∑ S, M.w (f S) * subsetM3 (fun i => M.a (σ i)) S = ∑ S, M.w S * subsetM3 M.a S
    have h3 : ∀ S, subsetM3 (fun i => M.a (σ i)) S = subsetM3 M.a (f S) := by
      intro S; simp only [subsetM3, hpow]
    simp_rw [h3]
    exact Equiv.sum_comp f (fun T => M.w T * subsetM3 M.a T)

/-- Conditioning `M : SubsetMixture n` on positivity `{S ≠ ∅}` when `0 < 1 - M.w ∅`. -/
noncomputable def conditionOnPos {n : ℕ} (M : SubsetMixture n) (hs : 0 < 1 - M.w ∅) :
    SubsetMixture n := by
  classical
  refine
    { a := M.a
      w := fun S => if S = ∅ then 0 else M.w S / (1 - M.w ∅)
      a_pos := M.a_pos
      w_nonneg := fun S => by
        split_ifs
        · norm_num
        · exact div_nonneg (M.w_nonneg S) (le_of_lt hs)
      w_sum_one := ?_ }
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  simp only [ite_true, zero_add]
  have hcongr : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
      (if S = ∅ then (0 : ℝ) else M.w S / (1 - M.w ∅)) =
      (∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), M.w S) / (1 - M.w ∅) := by
    calc
      ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
          (if S = ∅ then (0 : ℝ) else M.w S / (1 - M.w ∅))
          = ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), M.w S / (1 - M.w ∅) := by
            apply Finset.sum_congr rfl
            intro S hS
            simp [(Finset.mem_erase.mp hS).1]
      _ = (∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), M.w S) / (1 - M.w ∅) := by
            simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hcongr]
  have hsum : M.w ∅ + ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), M.w S = 1 := by
    rw [Finset.add_sum_erase Finset.univ M.w (Finset.mem_univ ∅)]
    exact M.w_sum_one
  have hnum : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), M.w S = 1 - M.w ∅ := by linarith
  rw [hnum]
  exact div_self (ne_of_gt hs)

lemma conditionOnPos_isAtomFree {n : ℕ} (M : SubsetMixture n) (hs : 0 < 1 - M.w ∅) :
    (M.conditionOnPos hs).IsAtomFree := by
  simp [IsAtomFree, conditionOnPos]

lemma conditionOnPos_moments {n : ℕ} (M : SubsetMixture n) (hs : 0 < 1 - M.w ∅) :
    (M.conditionOnPos hs).m1 = M.m1 / (1 - M.w ∅) ∧
    (M.conditionOnPos hs).m2 = M.m2 / (1 - M.w ∅) ∧
    (M.conditionOnPos hs).m3 = M.m3 / (1 - M.w ∅) := by
  classical
  have hgen : ∀ (F : Finset (Fin n) → ℝ), F ∅ = 0 →
      (∑ S : Finset (Fin n), (M.conditionOnPos hs).w S * F S) =
        (∑ S : Finset (Fin n), M.w S * F S) / (1 - M.w ∅) := by
    intro F hF0
    calc
      ∑ S : Finset (Fin n), (M.conditionOnPos hs).w S * F S
          = ∑ S : Finset (Fin n), (M.w S * F S) / (1 - M.w ∅) := by
            apply Finset.sum_congr rfl
            intro S _
            dsimp [conditionOnPos]
            by_cases hS : S = ∅
            · subst hS; simp [hF0]
            · simp [hS, div_mul_eq_mul_div]
      _ = (∑ S : Finset (Fin n), M.w S * F S) / (1 - M.w ∅) := by
            simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact ⟨hgen _ (subsetM1_empty M.a), hgen _ (subsetM2_empty M.a), hgen _ (subsetM3_empty M.a)⟩

end SubsetMixture

/-! ### Splitting `Finset (Fin (n + 1))` at Phase `0` and `aph_to_subsetMixture` -/

/-- Lift a subset of `Fin n` to `{1, …, n} ⊆ Fin (n + 1)` via `Fin.succ`. -/
def liftSucc {n : ℕ} (S' : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  S'.map ⟨Fin.succ, Fin.succ_injective n⟩

/-- Project a subset of `Fin (n + 1)` onto `Fin n` by dropping `0`. -/
def tailSet {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.succ ∈ S)

@[simp]
lemma zero_notMem_liftSucc {n : ℕ} (S' : Finset (Fin n)) :
    (0 : Fin (n + 1)) ∉ liftSucc S' := by
  simp [liftSucc]

@[simp]
lemma tailSet_liftSucc {n : ℕ} (S' : Finset (Fin n)) :
    tailSet (liftSucc S') = S' := by
  ext i
  simp [tailSet, liftSucc]

@[simp]
lemma tailSet_insert_zero_liftSucc {n : ℕ} (S' : Finset (Fin n)) :
    tailSet (insert 0 (liftSucc S')) = S' := by
  ext i
  simp [tailSet, liftSucc, Fin.succ_ne_zero]

@[simp]
lemma tailSet_empty {n : ℕ} : tailSet (∅ : Finset (Fin (n + 1))) = ∅ := by
  ext i; simp [tailSet]

lemma liftSucc_tailSet_of_zero_notMem {n : ℕ} {S : Finset (Fin (n + 1))} (h0 : (0 : Fin (n + 1)) ∉ S) :
    liftSucc (tailSet S) = S := by
  ext x
  refine Fin.cases ?_ ?_ x
  · simp [h0]
  · intro i
    simp [liftSucc, tailSet]

lemma insert_zero_liftSucc_tailSet_of_zero_mem {n : ℕ} {S : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∈ S) :
    insert 0 (liftSucc (tailSet S)) = S := by
  ext x
  refine Fin.cases ?_ ?_ x
  · simp [h0]
  · intro i
    simp [liftSucc, tailSet, Fin.succ_ne_zero]

/-- Canonical bijection `Bool × Finset (Fin n) ≃ Finset (Fin (n + 1))` recording whether `0 ∈ S`. -/
def finsetSuccEquiv (n : ℕ) : Bool × Finset (Fin n) ≃ Finset (Fin (n + 1)) where
  toFun p := if p.1 then insert 0 (liftSucc p.2) else liftSucc p.2
  invFun S := (decide ((0 : Fin (n + 1)) ∈ S), tailSet S)
  left_inv := by
    rintro ⟨b, S'⟩
    cases b <;> simp
  right_inv := by
    intro S
    by_cases h0 : (0 : Fin (n + 1)) ∈ S
    · simp [h0, insert_zero_liftSucc_tailSet_of_zero_mem h0]
    · simp [h0, liftSucc_tailSet_of_zero_notMem h0]

lemma sum_finset_succ {n : ℕ} (F : Finset (Fin (n + 1)) → ℝ) :
    ∑ S : Finset (Fin (n + 1)), F S =
      ∑ S' : Finset (Fin n), (F (insert 0 (liftSucc S')) + F (liftSucc S')) := by
  rw [← Equiv.sum_comp (finsetSuccEquiv n) F, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [finsetSuccEquiv, Finset.sum_add_distrib]

lemma subsetPowSum_liftSucc {n : ℕ} (k : ℕ) (a : Fin (n + 1) → ℝ) (S' : Finset (Fin n)) :
    subsetPowSum k a (liftSucc S') = subsetPowSum k (fun i => a i.succ) S' := by
  simp [subsetPowSum, liftSucc, Finset.sum_map]

lemma subsetM1_liftSucc {n : ℕ} (a : Fin (n + 1) → ℝ) (S' : Finset (Fin n)) :
    subsetM1 a (liftSucc S') = subsetM1 (fun i => a i.succ) S' :=
  subsetPowSum_liftSucc 1 a S'

lemma subsetM2_liftSucc {n : ℕ} (a : Fin (n + 1) → ℝ) (S' : Finset (Fin n)) :
    subsetM2 a (liftSucc S') = subsetM2 (fun i => a i.succ) S' := by
  simp only [subsetM2, subsetPowSum_liftSucc]

lemma subsetM3_liftSucc {n : ℕ} (a : Fin (n + 1) → ℝ) (S' : Finset (Fin n)) :
    subsetM3 a (liftSucc S') = subsetM3 (fun i => a i.succ) S' := by
  simp only [subsetM3, subsetPowSum_liftSucc]

lemma subsetPowSum_insert_zero_liftSucc {n : ℕ} (k : ℕ) (a : Fin (n + 1) → ℝ)
    (S' : Finset (Fin n)) :
    subsetPowSum k a (insert 0 (liftSucc S')) =
      (a 0) ^ k + subsetPowSum k (fun i => a i.succ) S' := by
  unfold subsetPowSum
  rw [Finset.sum_insert (zero_notMem_liftSucc S')]
  congr 1
  exact subsetPowSum_liftSucc k a S'

lemma subsetM1_insert_zero_liftSucc {n : ℕ} (a : Fin (n + 1) → ℝ) (S' : Finset (Fin n)) :
    subsetM1 a (insert 0 (liftSucc S')) = a 0 + subsetM1 (fun i => a i.succ) S' := by
  simp only [subsetM1, subsetPowSum_insert_zero_liftSucc, pow_one]

lemma subsetM2_insert_zero_liftSucc {n : ℕ} (a : Fin (n + 1) → ℝ) (S' : Finset (Fin n)) :
    subsetM2 a (insert 0 (liftSucc S')) =
      2 * (a 0) ^ 2 + 2 * a 0 * subsetM1 (fun i => a i.succ) S' +
        subsetM2 (fun i => a i.succ) S' := by
  simp only [subsetM2, subsetM1, subsetPowSum_insert_zero_liftSucc, pow_one]
  ring

lemma subsetM3_insert_zero_liftSucc {n : ℕ} (a : Fin (n + 1) → ℝ) (S' : Finset (Fin n)) :
    subsetM3 a (insert 0 (liftSucc S')) =
      6 * (a 0) ^ 3 + 6 * (a 0) ^ 2 * subsetM1 (fun i => a i.succ) S' +
        3 * a 0 * subsetM2 (fun i => a i.succ) S' +
        subsetM3 (fun i => a i.succ) S' := by
  simp only [subsetM3, subsetM2, subsetM1, subsetPowSum_insert_zero_liftSucc, pow_one]
  ring

private lemma upperTriangular_tail_momentVec {n : ℕ}
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hU : IsSubgenerator U)
    (hupper : ∀ i j : Fin (n + 1), j < i → U i j = 0) :
    ∀ (k : ℕ) (i : Fin n),
      PHRep.momentVec U k i.succ = PHRep.momentVec (fun a b : Fin n => U a.succ b.succ) k i := by
  let U' : Matrix (Fin n) (Fin n) ℝ := fun a b => U a.succ b.succ
  have hU' : IsSubgenerator U' := hU.tailSubgenerator
  intro k
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
      have hfun : (fun i : Fin n => PHRep.momentVec U (k + 1) i.succ) =
          PHRep.momentVec U' (k + 1) := by
        apply sub_eq_zero.mp
        apply hU'.eq_zero_of_neg_mulVec_eq_zero
        rw [Matrix.mulVec_sub, PHRep.neg_mulVec_momentVec hU' k]
        ext i
        have hrow := congrFun (PHRep.neg_mulVec_momentVec hU k) i.succ
        simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Pi.smul_apply, smul_eq_mul,
          Pi.sub_apply, Pi.zero_apply] at hrow ⊢
        simp only [U']
        rw [Fin.sum_univ_succ] at hrow
        have h0 : U i.succ 0 = 0 := hupper i.succ 0 (Fin.succ_pos i)
        rw [h0, neg_zero, zero_mul, zero_add] at hrow
        rw [hrow, ih i, sub_self]
      exact congrFun hfun

private lemma upperTriangular_state_weights :
    ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℝ) (_hU : IsSubgenerator U),
      (∀ i j : Fin n, j < i → U i j = 0) →
      let a : Fin n → ℝ := fun i => (-U i i)⁻¹
      ∃ W : Fin n → Finset (Fin n) → ℝ,
        (∀ i S, 0 ≤ W i S) ∧
        (∀ i, ∑ S : Finset (Fin n), W i S = 1) ∧
        (∀ i, W i ∅ = 0) ∧
        (∀ i, ∑ S, W i S * subsetM1 a S = PHRep.momentVec U 1 i) ∧
        (∀ i, ∑ S, W i S * subsetM2 a S = PHRep.momentVec U 2 i) ∧
        (∀ i, ∑ S, W i S * subsetM3 a S = PHRep.momentVec U 3 i) := by
  intro n
  induction n with
  | zero =>
      intro U _ _
      refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
      intro U hU hupper
      classical
      let a : Fin (n + 1) → ℝ := fun i => (-U i i)⁻¹
      let U' : Matrix (Fin n) (Fin n) ℝ := fun i j => U i.succ j.succ
      have hU' : IsSubgenerator U' := hU.tailSubgenerator
      have hupper' : ∀ i j : Fin n, j < i → U' i j = 0 := fun i j hlt =>
        hupper i.succ j.succ (Fin.succ_lt_succ_iff.mpr hlt)
      obtain ⟨W', hW'_nonneg, hW'_sum, hW'_empty, hW'_m1, hW'_m2, hW'_m3⟩ :=
        ih U' hU' hupper'
      have htail_mv := upperTriangular_tail_momentVec U hU hupper
      let a0 : ℝ := a 0
      have hlam0_pos : 0 < -U 0 0 := neg_pos.mpr (hU.diag_neg 0)
      have ha0_pos : 0 < a0 := inv_pos.mpr hlam0_pos
      have hlam_a0 : (-U 0 0) * a0 = 1 := mul_inv_cancel₀ (ne_of_gt hlam0_pos)
      let p : Fin n → ℝ := fun j => a0 * U 0 j.succ
      have hp_nonneg : ∀ j, 0 ≤ p j := fun j =>
        mul_nonneg (le_of_lt ha0_pos) (hU.offDiag_nonneg 0 j.succ (Fin.succ_ne_zero j).symm)
      let p_abs : ℝ := 1 - ∑ j : Fin n, p j
      have hp_abs_nonneg : 0 ≤ p_abs := by
        have hrow := hU.rowSum_nonpos 0
        rw [Fin.sum_univ_succ] at hrow
        have hle : ∑ j : Fin n, U 0 j.succ ≤ -U 0 0 := by linarith
        have hsum_p : ∑ j : Fin n, p j = a0 * ∑ j : Fin n, U 0 j.succ := by
          simp [p, Finset.mul_sum]
        have : ∑ j : Fin n, p j ≤ 1 := by
          rw [hsum_p]
          calc
            a0 * ∑ j : Fin n, U 0 j.succ ≤ a0 * (-U 0 0) :=
              mul_le_mul_of_nonneg_left hle (le_of_lt ha0_pos)
            _ = 1 := by rw [mul_comm, hlam_a0]
        dsimp [p_abs]
        linarith
      have hp_total : p_abs + ∑ j : Fin n, p j = 1 := by dsimp [p_abs]; ring
      let W0 : Finset (Fin (n + 1)) → ℝ := fun S =>
        if (0 : Fin (n + 1)) ∈ S then
          (if tailSet S = ∅ then p_abs else 0) + ∑ j : Fin n, p j * W' j (tailSet S)
        else 0
      let W : Fin (n + 1) → Finset (Fin (n + 1)) → ℝ :=
        Fin.cases W0 (fun j S => if (0 : Fin (n + 1)) ∈ S then 0 else W' j (tailSet S))
      -- Row-0 moment recurrence equations for `U`
      have hrow0_rec : ∀ k : ℕ,
          PHRep.momentVec U (k + 1) 0 =
            ((k + 1 : ℝ)) * a0 * PHRep.momentVec U k 0 +
              ∑ j : Fin n, p j * PHRep.momentVec U' (k + 1) j := by
        intro k
        have hr := congrFun (PHRep.neg_mulVec_momentVec hU k) 0
        simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Pi.smul_apply, smul_eq_mul] at hr
        rw [Fin.sum_univ_succ] at hr
        have hmul := congrArg (fun z => a0 * z) hr
        have hhead : a0 * (-U 0 0 * PHRep.momentVec U (k + 1) 0) = PHRep.momentVec U (k + 1) 0 := by
          calc
            a0 * (-U 0 0 * PHRep.momentVec U (k + 1) 0) =
                ((-U 0 0) * a0) * PHRep.momentVec U (k + 1) 0 := by ring
            _ = PHRep.momentVec U (k + 1) 0 := by rw [hlam_a0, one_mul]
        have htail_sum : a0 * ∑ j : Fin n, -U 0 j.succ * PHRep.momentVec U (k + 1) j.succ =
            -(∑ j : Fin n, p j * PHRep.momentVec U' (k + 1) j) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro j _
          rw [htail_mv (k + 1) j]
          dsimp [p]
          ring
        linarith
      -- Helper evaluating `∑ S, W 0 S * F S`
      have hW0_eval : ∀ F : Finset (Fin (n + 1)) → ℝ,
          ∑ S : Finset (Fin (n + 1)), W0 S * F S =
            p_abs * F (insert 0 (liftSucc ∅)) +
              ∑ j : Fin n, p j * (∑ S' : Finset (Fin n), W' j S' * F (insert 0 (liftSucc S'))) := by
        intro F
        rw [sum_finset_succ]
        have hsimp : ∀ S' : Finset (Fin n),
            W0 (insert 0 (liftSucc S')) * F (insert 0 (liftSucc S')) +
              W0 (liftSucc S') * F (liftSucc S') =
            (if S' = ∅ then p_abs * F (insert 0 (liftSucc ∅)) else 0) +
              ∑ j : Fin n, p j * (W' j S' * F (insert 0 (liftSucc S'))) := by
          intro S'
          dsimp [W0]
          simp only [Finset.mem_insert_self, ite_true, tailSet_insert_zero_liftSucc,
            zero_notMem_liftSucc, ite_false, zero_mul, add_zero, add_mul, Finset.sum_mul]
          congr 1
          · by_cases hS' : S' = ∅ <;> simp [hS']
          · apply Finset.sum_congr rfl; intro j _; ring
        simp_rw [hsimp, Finset.sum_add_distrib]
        congr 1
        · simp
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.mul_sum]
      refine ⟨W, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i S
        refine Fin.cases ?_ ?_ i
        · dsimp [W, W0]
          by_cases h0 : (0 : Fin (n + 1)) ∈ S
          · simp only [h0, ite_true]
            apply add_nonneg
            · split_ifs <;> linarith
            · exact Finset.sum_nonneg (fun j _ => mul_nonneg (hp_nonneg j) (hW'_nonneg j _))
          · simp [h0]
        · intro j
          dsimp [W]
          split_ifs
          · norm_num
          · exact hW'_nonneg j _
      · intro i
        refine Fin.cases ?_ ?_ i
        · change ∑ S, W0 S = 1
          have h := hW0_eval (fun _ => 1)
          simp only [mul_one] at h
          rw [h]
          simp_rw [hW'_sum, mul_one]
          exact hp_total
        · intro j
          dsimp [W]
          rw [sum_finset_succ]
          simp [hW'_sum j]
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp [W, W0]
        · intro j; simp [W, hW'_empty j]
      · -- First moment `m1`
        intro i
        refine Fin.cases ?_ ?_ i
        · change ∑ S, W0 S * subsetM1 a S = PHRep.momentVec U 1 0
          rw [hW0_eval]
          simp only [subsetM1_insert_zero_liftSucc, subsetM1_empty, add_zero]
          have hinner : ∀ j : Fin n,
              ∑ S' : Finset (Fin n), W' j S' * (a 0 + subsetM1 (fun k => a k.succ) S') =
                a0 + PHRep.momentVec U' 1 j := by
            intro j
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hW'_sum j, one_mul]
            change a0 + ∑ S', W' j S' * subsetM1 (fun k => (-U' k k)⁻¹) S' = _
            rw [hW'_m1 j]
          simp_rw [hinner]
          have hr0 := hrow0_rec 0
          have hm0 : PHRep.momentVec U 0 0 = 1 := rfl
          rw [hm0] at hr0
          simp only [Nat.cast_zero, zero_add, one_mul, mul_one] at hr0
          rw [hr0]
          calc
            p_abs * a0 + ∑ j : Fin n, p j * (a0 + PHRep.momentVec U' 1 j) =
                (p_abs + ∑ j : Fin n, p j) * a0 + ∑ j : Fin n, p j * PHRep.momentVec U' 1 j := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; ring
            _ = a0 + ∑ j : Fin n, p j * PHRep.momentVec U' 1 j := by rw [hp_total, one_mul]
        · intro j
          dsimp [W]
          rw [sum_finset_succ]
          simp only [Finset.mem_insert_self, ite_true, zero_mul, zero_add,
            zero_notMem_liftSucc, ite_false, tailSet_liftSucc, subsetM1_liftSucc]
          rw [htail_mv 1 j]
          exact hW'_m1 j
      · -- Second moment `m2`
        intro i
        refine Fin.cases ?_ ?_ i
        · change ∑ S, W0 S * subsetM2 a S = PHRep.momentVec U 2 0
          rw [hW0_eval]
          simp only [subsetM2_insert_zero_liftSucc, subsetM1_empty, subsetM2_empty,
            mul_zero, add_zero]
          have hinner : ∀ j : Fin n,
              ∑ S' : Finset (Fin n),
                W' j S' * (2 * (a 0) ^ 2 + 2 * a 0 * subsetM1 (fun k => a k.succ) S' +
                  subsetM2 (fun k => a k.succ) S') =
                2 * a0 ^ 2 + 2 * a0 * PHRep.momentVec U' 1 j + PHRep.momentVec U' 2 j := by
            intro j
            have hexp : ∀ S', W' j S' *
                (2 * (a 0) ^ 2 + 2 * a 0 * subsetM1 (fun k => a k.succ) S' +
                  subsetM2 (fun k => a k.succ) S') =
                W' j S' * (2 * a0 ^ 2) + (2 * a0) * (W' j S' * subsetM1 (fun k => (-U' k k)⁻¹) S') +
                  W' j S' * subsetM2 (fun k => (-U' k k)⁻¹) S' := fun S' => by dsimp [a0, a, U']; ring
            simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
              hW'_sum j, hW'_m1 j, hW'_m2 j]
            ring
          simp_rw [hinner]
          have hr1 := hrow0_rec 1
          have hr0 := hrow0_rec 0
          have hm0 : PHRep.momentVec U 0 0 = 1 := rfl
          rw [hm0] at hr0
          simp only [Nat.cast_one, Nat.cast_zero, zero_add, one_mul, mul_one] at hr0 hr1
          change PHRep.momentVec U 2 0 = (1 + 1) * a0 * PHRep.momentVec U 1 0 + _ at hr1
          change PHRep.momentVec U 1 0 = a0 + _ at hr0
          rw [hr1, hr0]
          have hsplit : ∑ j : Fin n,
              p j * (2 * a0 ^ 2 + 2 * a0 * PHRep.momentVec U' 1 j + PHRep.momentVec U' 2 j) =
              (∑ j : Fin n, p j) * (2 * a0 ^ 2) +
                2 * a0 * (∑ j : Fin n, p j * PHRep.momentVec U' 1 j) +
                ∑ j : Fin n, p j * PHRep.momentVec U' 2 j := by
            have : ∀ j, p j * (2 * a0 ^ 2 + 2 * a0 * PHRep.momentVec U' 1 j + PHRep.momentVec U' 2 j) =
                p j * (2 * a0 ^ 2) + 2 * a0 * (p j * PHRep.momentVec U' 1 j) +
                  p j * PHRep.momentVec U' 2 j := fun j => by ring
            simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          rw [hsplit]
          change p_abs * (2 * a0 ^ 2) + _ = _
          have : p_abs * (2 * a0 ^ 2) + (∑ j : Fin n, p j) * (2 * a0 ^ 2) =
              (p_abs + ∑ j : Fin n, p j) * (2 * a0 ^ 2) := by ring
          linarith [hp_total]
        · intro j
          dsimp [W]
          rw [sum_finset_succ]
          simp only [Finset.mem_insert_self, ite_true, zero_mul, zero_add,
            zero_notMem_liftSucc, ite_false, tailSet_liftSucc, subsetM2_liftSucc]
          rw [htail_mv 2 j]
          exact hW'_m2 j
      · -- Third moment `m3`
        intro i
        refine Fin.cases ?_ ?_ i
        · change ∑ S, W0 S * subsetM3 a S = PHRep.momentVec U 3 0
          rw [hW0_eval]
          simp only [subsetM3_insert_zero_liftSucc, subsetM1_empty, subsetM2_empty,
            subsetM3_empty, mul_zero, add_zero]
          have hinner : ∀ j : Fin n,
              ∑ S' : Finset (Fin n),
                W' j S' * (6 * (a 0) ^ 3 + 6 * (a 0) ^ 2 * subsetM1 (fun k => a k.succ) S' +
                  3 * a 0 * subsetM2 (fun k => a k.succ) S' +
                  subsetM3 (fun k => a k.succ) S') =
                6 * a0 ^ 3 + 6 * a0 ^ 2 * PHRep.momentVec U' 1 j +
                  3 * a0 * PHRep.momentVec U' 2 j + PHRep.momentVec U' 3 j := by
            intro j
            have hexp : ∀ S', W' j S' *
                (6 * (a 0) ^ 3 + 6 * (a 0) ^ 2 * subsetM1 (fun k => a k.succ) S' +
                  3 * a 0 * subsetM2 (fun k => a k.succ) S' +
                  subsetM3 (fun k => a k.succ) S') =
                W' j S' * (6 * a0 ^ 3) +
                  (6 * a0 ^ 2) * (W' j S' * subsetM1 (fun k => (-U' k k)⁻¹) S') +
                  (3 * a0) * (W' j S' * subsetM2 (fun k => (-U' k k)⁻¹) S') +
                  W' j S' * subsetM3 (fun k => (-U' k k)⁻¹) S' := fun S' => by
              dsimp [a0, a, U']; ring
            simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
              hW'_sum j, hW'_m1 j, hW'_m2 j, hW'_m3 j]
            ring
          simp_rw [hinner]
          have hr2 := hrow0_rec 2
          have hr1 := hrow0_rec 1
          have hr0 := hrow0_rec 0
          have hm0 : PHRep.momentVec U 0 0 = 1 := rfl
          rw [hm0] at hr0
          simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, zero_add, one_mul, mul_one]
            at hr0 hr1 hr2
          change PHRep.momentVec U 3 0 = (2 + 1) * a0 * PHRep.momentVec U 2 0 + _ at hr2
          change PHRep.momentVec U 2 0 = (1 + 1) * a0 * PHRep.momentVec U 1 0 + _ at hr1
          change PHRep.momentVec U 1 0 = a0 + _ at hr0
          rw [hr2, hr1, hr0]
          have hsplit : ∑ j : Fin n,
              p j * (6 * a0 ^ 3 + 6 * a0 ^ 2 * PHRep.momentVec U' 1 j +
                3 * a0 * PHRep.momentVec U' 2 j + PHRep.momentVec U' 3 j) =
              (∑ j : Fin n, p j) * (6 * a0 ^ 3) +
                6 * a0 ^ 2 * (∑ j : Fin n, p j * PHRep.momentVec U' 1 j) +
                3 * a0 * (∑ j : Fin n, p j * PHRep.momentVec U' 2 j) +
                ∑ j : Fin n, p j * PHRep.momentVec U' 3 j := by
            have : ∀ j, p j * (6 * a0 ^ 3 + 6 * a0 ^ 2 * PHRep.momentVec U' 1 j +
                3 * a0 * PHRep.momentVec U' 2 j + PHRep.momentVec U' 3 j) =
                p j * (6 * a0 ^ 3) + 6 * a0 ^ 2 * (p j * PHRep.momentVec U' 1 j) +
                  3 * a0 * (p j * PHRep.momentVec U' 2 j) +
                  p j * PHRep.momentVec U' 3 j := fun j => by ring
            simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          rw [hsplit]
          change p_abs * (6 * a0 ^ 3) + _ = _
          have htot : (p_abs + ∑ j : Fin n, p j) * (6 * a0 ^ 3) = 6 * a0 ^ 3 := by
            rw [hp_total, one_mul]
          linarith
        · intro j
          dsimp [W]
          rw [sum_finset_succ]
          simp only [Finset.mem_insert_self, ite_true, zero_mul, zero_add,
            zero_notMem_liftSucc, ite_false, tailSet_liftSucc, subsetM3_liftSucc]
          rw [htail_mv 3 j]
          exact hW'_m3 j

/-- Every acyclic `n`-state phase-type representation `P : PHRep n` (`IsAcyclic P.T`) reduces to
a `SubsetMixture n` with identical initial atom `1 - ∑ i, P.α i` and identical first three raw
moments `(P.m1, P.m2, P.m3)`. -/
theorem aph_to_subsetMixture {n : ℕ} (P : PHRep n) (hacyc : IsAcyclic P.T) :
    ∃ M : SubsetMixture n,
      M.w ∅ = 1 - ∑ i : Fin n, P.α i ∧
      M.m1 = P.m1 ∧ M.m2 = P.m2 ∧ M.m3 = P.m3 := by
  classical
  rcases hacyc with ⟨σ, hσ⟩
  let P' : PHRep n := P.reindex σ.symm
  have hupper : ∀ i j : Fin n, j < i → P'.T i j = 0 := by
    intro i j hlt
    apply le_antisymm
    · dsimp [P', PHRep.reindex]
      exact hσ (σ.symm i) (σ.symm j) (by simpa using hlt)
    · exact P'.subgen.offDiag_nonneg i j (ne_of_gt hlt)
  obtain ⟨W, hW_nonneg, hW_sum, hW_empty, hW_m1, hW_m2, hW_m3⟩ :=
    upperTriangular_state_weights n P'.T P'.subgen hupper
  let α_abs : ℝ := 1 - ∑ i : Fin n, P'.α i
  have hα_abs_nonneg : 0 ≤ α_abs := sub_nonneg.mpr P'.α_sum_le_one
  let M : SubsetMixture n :=
    { a := fun i => (-P'.T i i)⁻¹
      w := fun S => (if S = ∅ then α_abs else 0) + ∑ i : Fin n, P'.α i * W i S
      a_pos := fun i => inv_pos.mpr (neg_pos.mpr (P'.subgen.diag_neg i))
      w_nonneg := fun S => by
        apply add_nonneg
        · split_ifs <;> linarith
        · exact Finset.sum_nonneg (fun i _ => mul_nonneg (P'.α_nonneg i) (hW_nonneg i S))
      w_sum_one := by
        simp_rw [Finset.sum_add_distrib]
        have h1 : (∑ S : Finset (Fin n), if S = ∅ then α_abs else 0) = α_abs := by simp
        have h2 : ∑ S : Finset (Fin n), ∑ i : Fin n, P'.α i * W i S = ∑ i : Fin n, P'.α i := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.mul_sum, hW_sum i, mul_one]
        rw [h1, h2]
        dsimp [α_abs]
        ring }
  have hsum_α : ∑ i : Fin n, P'.α i = ∑ i : Fin n, P.α i :=
    Equiv.sum_comp σ.symm P.α
  have hM_eval : ∀ (F : Finset (Fin n) → ℝ), F ∅ = 0 →
      ∑ S : Finset (Fin n), M.w S * F S =
        ∑ i : Fin n, P'.α i * (∑ S : Finset (Fin n), W i S * F S) := by
    intro F hF0
    dsimp [M]
    simp_rw [add_mul, Finset.sum_add_distrib]
    have h0 : (∑ S : Finset (Fin n), (if S = ∅ then α_abs else 0) * F S) = 0 := by
      apply Finset.sum_eq_zero
      intro S _
      by_cases hS : S = ∅
      · subst hS; simp [hF0]
      · simp [hS]
    rw [h0, zero_add]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _; ring
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · dsimp [M, α_abs]
    simp [hW_empty, hsum_α]
  · change ∑ S, M.w S * subsetM1 M.a S = P.m1
    rw [hM_eval _ (subsetM1_empty M.a)]
    have ha_eq : M.a = fun i => (-P'.T i i)⁻¹ := rfl
    simp_rw [ha_eq, hW_m1]
    exact PHRep.reindex_rawMoment P σ.symm 1
  · change ∑ S, M.w S * subsetM2 M.a S = P.m2
    rw [hM_eval _ (subsetM2_empty M.a)]
    have ha_eq : M.a = fun i => (-P'.T i i)⁻¹ := rfl
    simp_rw [ha_eq, hW_m2]
    exact PHRep.reindex_rawMoment P σ.symm 2
  · change ∑ S, M.w S * subsetM3 M.a S = P.m3
    rw [hM_eval _ (subsetM3_empty M.a)]
    have ha_eq : M.a = fun i => (-P'.T i i)⁻¹ := rfl
    simp_rw [ha_eq, hW_m3]
    exact PHRep.reindex_rawMoment P σ.symm 3

/-! ### Variance Inequality, Third-Moment Ratio Inequality, and Fastest-Exponential Extraction -/

lemma subsetM2_ge_b {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) (S : Finset (Fin n)) :
    ((n + 1 : ℝ) / n) * (subsetM1 a S) ^ 2 ≤ subsetM2 a S := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcs := Core.weighted_sum_sq_le S (fun _ => (1 : ℝ)) a (fun _ _ => by norm_num)
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hcard : (S.card : ℝ) ≤ n := by
    have : S.card ≤ n := by
      calc
        S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ S)
        _ = n := Fintype.card_fin n
    exact Nat.cast_le.mpr this
  have hs2_nonneg : 0 ≤ ∑ i ∈ S, (a i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hs1_le : (subsetPowSum 1 a S) ^ 2 ≤ (n : ℝ) * subsetPowSum 2 a S := by
    unfold subsetPowSum
    simp only [pow_one]
    exact le_trans hcs (mul_le_mul_of_nonneg_right hcard hs2_nonneg)
  unfold subsetM1 subsetM2
  rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]
  linarith

lemma subsetM3_ratio_ge_c {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (S : Finset (Fin n)) :
    ((n + 2 : ℝ) / (n + 1)) * (subsetM2 a S) ^ 2 ≤ (subsetM1 a S) * (subsetM3 a S) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcs1 := Core.weighted_sum_sq_le S (fun _ => (1 : ℝ)) a (fun _ _ => by norm_num)
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs1
  have hcard : (S.card : ℝ) ≤ n := by
    have : S.card ≤ n := by
      calc
        S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ S)
        _ = n := Fintype.card_fin n
    exact Nat.cast_le.mpr this
  have hs2_nonneg : 0 ≤ subsetPowSum 2 a S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hs1_sq_le : (subsetPowSum 1 a S) ^ 2 ≤ (n : ℝ) * subsetPowSum 2 a S := by
    unfold subsetPowSum at hs2_nonneg ⊢
    simp only [pow_one]
    exact le_trans hcs1 (mul_le_mul_of_nonneg_right hcard hs2_nonneg)
  have hcs2 := Core.weighted_sum_sq_le S a a (fun i _ => ha i)
  have hs2_sq_le : (subsetPowSum 2 a S) ^ 2 ≤ (subsetPowSum 1 a S) * (subsetPowSum 3 a S) := by
    unfold subsetPowSum
    have h2 : ∑ i ∈ S, a i * a i = ∑ i ∈ S, (a i) ^ 2 :=
      Finset.sum_congr rfl (fun i _ => by ring)
    have h3 : ∑ i ∈ S, a i * (a i) ^ 2 = ∑ i ∈ S, (a i) ^ 3 :=
      Finset.sum_congr rfl (fun i _ => by ring)
    have h1 : ∑ i ∈ S, (a i) ^ 1 = ∑ i ∈ S, a i :=
      Finset.sum_congr rfl (fun i _ => pow_one _)
    rw [h1, ← h2, ← h3]
    exact hcs2
  unfold subsetM1 subsetM2 subsetM3
  rw [div_mul_eq_mul_div, div_le_iff₀ hn1_pos]
  set s1 := subsetPowSum 1 a S
  set s2 := subsetPowSum 2 a S
  set s3 := subsetPowSum 3 a S
  have hid : (s1 * (s1 ^ 3 + 3 * s1 * s2 + 2 * s3)) * ((n : ℝ) + 1) -
      ((n : ℝ) + 2) * (s1 ^ 2 + s2) ^ 2 =
      2 * ((n : ℝ) + 1) * (s1 * s3 - s2 ^ 2) + ((n : ℝ) * s2 - s1 ^ 2) * (s2 + s1 ^ 2) := by
    ring
  have hterm1 : 0 ≤ 2 * ((n : ℝ) + 1) * (s1 * s3 - s2 ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  have hterm2 : 0 ≤ ((n : ℝ) * s2 - s1 ^ 2) * (s2 + s1 ^ 2) :=
    mul_nonneg (by linarith) (add_nonneg hs2_nonneg (sq_nonneg s1))
  linarith

/-- Aldous–Shepp variance inequality for arbitrary `M : SubsetMixture n` (`n ≥ 1`). -/
theorem subsetMixture_variance_bound {n : ℕ} (hn : 1 ≤ n) (M : SubsetMixture n) :
    ((n + 1 : ℝ) / n) * M.m1 ^ 2 ≤ M.m2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hb_nonneg : 0 ≤ (n + 1 : ℝ) / n := div_nonneg (by positivity) (le_of_lt hn_pos)
  have hcs := Core.weighted_sum_sq_le Finset.univ M.w (subsetM1 M.a) (fun S _ => M.w_nonneg S)
  rw [M.w_sum_one, one_mul] at hcs
  have hsum : ((n + 1 : ℝ) / n) * (∑ S : Finset (Fin n), M.w S * (subsetM1 M.a S) ^ 2) ≤ M.m2 := by
    unfold SubsetMixture.m2
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S _
    calc
      ((n + 1 : ℝ) / n) * (M.w S * (subsetM1 M.a S) ^ 2) =
          M.w S * (((n + 1 : ℝ) / n) * (subsetM1 M.a S) ^ 2) := by ring
      _ ≤ M.w S * subsetM2 M.a S :=
          mul_le_mul_of_nonneg_left (subsetM2_ge_b hn M.a S) (M.w_nonneg S)
  exact le_trans (mul_le_mul_of_nonneg_left hcs hb_nonneg) hsum

/-- Third-moment ratio inequality for arbitrary `M : SubsetMixture n`. -/
theorem subsetMixture_ratio_bound {n : ℕ} (M : SubsetMixture n) :
    ((n + 2 : ℝ) / (n + 1)) * M.m2 ^ 2 ≤ M.m1 * M.m3 := by
  classical
  have hc_nonneg : 0 ≤ (n + 2 : ℝ) / (n + 1) := by positivity
  let U : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => S.Nonempty)
  have hM1_U : M.m1 = ∑ S ∈ U, M.w S * subsetM1 M.a S := by
    unfold SubsetMixture.m1
    symm
    apply Finset.sum_subset (Finset.subset_univ U)
    intro S _ hSU
    have hSe : S = ∅ := by
      simpa [U, Finset.not_nonempty_iff_eq_empty] using hSU
    subst hSe
    simp
  have hM2_U : M.m2 = ∑ S ∈ U, M.w S * subsetM2 M.a S := by
    unfold SubsetMixture.m2
    symm
    apply Finset.sum_subset (Finset.subset_univ U)
    intro S _ hSU
    have hSe : S = ∅ := by simpa [U, Finset.not_nonempty_iff_eq_empty] using hSU
    subst hSe; simp
  have hM3_U : M.m3 = ∑ S ∈ U, M.w S * subsetM3 M.a S := by
    unfold SubsetMixture.m3
    symm
    apply Finset.sum_subset (Finset.subset_univ U)
    intro S _ hSU
    have hSe : S = ∅ := by simpa [U, Finset.not_nonempty_iff_eq_empty] using hSU
    subst hSe; simp
  have hpos_m1 : ∀ S ∈ U, 0 < subsetM1 M.a S := by
    intro S hSU
    have hne : S.Nonempty := (Finset.mem_filter.mp hSU).2
    rcases hne with ⟨i₀, hi₀⟩
    unfold subsetM1 subsetPowSum
    rw [← Finset.add_sum_erase S _ hi₀]
    have hrest : 0 ≤ ∑ j ∈ S.erase i₀, (M.a j) ^ 1 :=
      Finset.sum_nonneg (fun j _ => by simpa using le_of_lt (M.a_pos j))
    have hi : 0 < (M.a i₀) ^ 1 := by simpa using M.a_pos i₀
    linarith
  let wt : Finset (Fin n) → ℝ := fun S => M.w S * subsetM1 M.a S
  let rt : Finset (Fin n) → ℝ := fun S => subsetM2 M.a S / subsetM1 M.a S
  have hcs := Core.weighted_sum_sq_le U wt rt (fun S hSU =>
    mul_nonneg (M.w_nonneg S) (le_of_lt (hpos_m1 S hSU)))
  have hwt_rt : ∑ S ∈ U, wt S * rt S = M.m2 := by
    rw [hM2_U]
    apply Finset.sum_congr rfl
    intro S hSU
    dsimp [wt, rt]
    have hne : subsetM1 M.a S ≠ 0 := ne_of_gt (hpos_m1 S hSU)
    field_simp
  have hwt_sum : ∑ S ∈ U, wt S = M.m1 := hM1_U.symm
  rw [hwt_rt, hwt_sum] at hcs
  have hsum3 : ((n + 2 : ℝ) / (n + 1)) * (∑ S ∈ U, wt S * (rt S) ^ 2) ≤ M.m3 := by
    rw [hM3_U, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S hSU
    have hm1_pos := hpos_m1 S hSU
    have hm1_ne := ne_of_gt hm1_pos
    have hterm_eq : wt S * (rt S) ^ 2 = M.w S * ((subsetM2 M.a S) ^ 2 / subsetM1 M.a S) := by
      dsimp [wt, rt]; field_simp
    rw [hterm_eq]
    have hrat_S := subsetM3_ratio_ge_c (fun i => le_of_lt (M.a_pos i)) S
    have hdiv : ((n + 2 : ℝ) / (n + 1)) * ((subsetM2 M.a S) ^ 2 / subsetM1 M.a S) ≤
        subsetM3 M.a S := by
      rw [mul_div_assoc', div_le_iff₀ hm1_pos, mul_comm (subsetM3 M.a S)]
      exact hrat_S
    calc
      ((n + 2 : ℝ) / (n + 1)) * (M.w S * ((subsetM2 M.a S) ^ 2 / subsetM1 M.a S)) =
          M.w S * (((n + 2 : ℝ) / (n + 1)) * ((subsetM2 M.a S) ^ 2 / subsetM1 M.a S)) := by ring
      _ ≤ M.w S * subsetM3 M.a S := mul_le_mul_of_nonneg_left hdiv (M.w_nonneg S)
  have h1 := mul_le_mul_of_nonneg_left hcs hc_nonneg
  have h2 := mul_le_mul_of_nonneg_left hsum3 M.m1_nonneg
  linarith

/-- For `n = 1`, every `Z : SubsetMixture 1` is a zero-modified single exponential and satisfies
`Z.m1 * Z.m3 = (3 / 2) * Z.m2 ^ 2` with equality. -/
lemma subsetMixture_one_ratio_eq (Z : SubsetMixture 1) :
    Z.m1 * Z.m3 = (3 / 2 : ℝ) * Z.m2 ^ 2 := by
  have huniv0 : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext i; exact Fin.elim0 i
  have hexpand : ∀ F : Finset (Fin 1) → ℝ,
      ∑ S : Finset (Fin 1), F S = F (insert 0 (liftSucc ∅)) + F (liftSucc ∅) := by
    intro F
    rw [sum_finset_succ, huniv0, Finset.sum_singleton]
  have hempty : liftSucc (∅ : Finset (Fin 0)) = ∅ := by simp [liftSucc]
  have hm1 : Z.m1 = Z.w (insert 0 ∅) * Z.a 0 := by
    unfold SubsetMixture.m1
    rw [hexpand, subsetM1_insert_zero_liftSucc, hempty]
    simp only [subsetM1_empty]
    ring
  have hm2 : Z.m2 = Z.w (insert 0 ∅) * (2 * (Z.a 0) ^ 2) := by
    unfold SubsetMixture.m2
    rw [hexpand, subsetM2_insert_zero_liftSucc, hempty]
    simp only [subsetM1_empty, subsetM2_empty]
    ring
  have hm3 : Z.m3 = Z.w (insert 0 ∅) * (6 * (Z.a 0) ^ 3) := by
    unfold SubsetMixture.m3
    rw [hexpand, subsetM3_insert_zero_liftSucc, hempty]
    simp only [subsetM1_empty, subsetM2_empty, subsetM3_empty]
    ring
  rw [hm1, hm2, hm3]
  ring

private lemma subsetMixture_zero_m1_vanish {n : ℕ} (Z : SubsetMixture n) (h0 : Z.m1 = 0) :
    Z.m2 = 0 ∧ Z.m3 = 0 := by
  have hw0 : ∀ S : Finset (Fin n), S.Nonempty → Z.w S = 0 := by
    intro S hSne
    have hterm : Z.w S * subsetM1 Z.a S = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun T _ =>
        mul_nonneg (Z.w_nonneg T) (subsetM1_nonneg (fun i => le_of_lt (Z.a_pos i)) T))).mp
        h0 S (Finset.mem_univ S)
    rcases hSne with ⟨i₀, hi₀⟩
    have hm1_pos : 0 < subsetM1 Z.a S := by
      unfold subsetM1 subsetPowSum
      rw [← Finset.add_sum_erase S _ hi₀]
      have hrest : 0 ≤ ∑ j ∈ S.erase i₀, (Z.a j) ^ 1 :=
        Finset.sum_nonneg (fun j _ => by simpa using le_of_lt (Z.a_pos j))
      have hi : 0 < (Z.a i₀) ^ 1 := by simpa using Z.a_pos i₀
      linarith
    exact (mul_eq_zero.mp hterm).resolve_right (ne_of_gt hm1_pos)
  constructor
  · unfold SubsetMixture.m2
    apply Finset.sum_eq_zero
    intro S _
    by_cases hS : S = ∅
    · subst hS; simp
    · rw [hw0 S (Finset.nonempty_iff_ne_empty.mpr hS), zero_mul]
  · unfold SubsetMixture.m3
    apply Finset.sum_eq_zero
    intro S _
    by_cases hS : S = ∅
    · subst hS; simp
    · rw [hw0 S (Finset.nonempty_iff_ne_empty.mpr hS), zero_mul]

/-- Fastest-exponential extraction from any unit-mean atom-free `SubsetMixture (n + 1)`:
either `(M.m2, M.m3) = (2, 6)` (when the minimum holding mean is `b = 1`), or there exist
`b ∈ (0, 1)` and a residual `Z : SubsetMixture n` on `n` stages with `Z.m1 = 1 - b`,
`Z.m2 = M.m2 - 2 b`, and `M.m3 = 3 b M.m2 + Z.m3`. -/
theorem subsetMixture_extract_min {n : ℕ} (M : SubsetMixture (n + 1))
    (haf : M.IsAtomFree) (hm1 : M.m1 = 1) :
    (M.m2 = 2 ∧ M.m3 = 6) ∨
      ∃ (b : ℝ) (Z : SubsetMixture n),
        0 < b ∧ b < 1 ∧
        Z.m1 = 1 - b ∧
        Z.m2 = M.m2 - 2 * b ∧
        M.m3 = 3 * b * M.m2 + Z.m3 := by
  classical
  obtain ⟨i_min, _, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin (n + 1))) M.a Finset.univ_nonempty
  let M' : SubsetMixture (n + 1) := M.reindex (Equiv.swap 0 i_min)
  have hM'_af : M'.w ∅ = 0 := by rw [M.reindex_w_empty]; exact haf
  obtain ⟨hM'1, hM'2, hM'3⟩ := M.reindex_moments (Equiv.swap 0 i_min)
  rw [hm1] at hM'1
  let b : ℝ := M'.a 0
  have hb_pos : 0 < b := M'.a_pos 0
  have hb_le : ∀ i : Fin (n + 1), b ≤ M'.a i := by
    intro i
    dsimp [b, M', SubsetMixture.reindex]
    rw [Equiv.swap_apply_left]
    exact hmin (Equiv.swap 0 i_min i) (Finset.mem_univ _)
  let a' : Fin n → ℝ := fun k => M'.a k.succ
  have ha'_pos : ∀ k, 0 < a' k := fun k => M'.a_pos k.succ
  have hb_le_a' : ∀ k, b ≤ a' k := fun k => hb_le k.succ
  let kernel : Finset (Fin (n + 1)) → Finset (Fin n) → ℝ := fun S T =>
    if (0 : Fin (n + 1)) ∈ S then
      if T = tailSet S then 1 else 0
    else if h : (tailSet S).Nonempty then
      let k0 := (tailSet S).min' h
      let p := b / a' k0
      p * (if T = (tailSet S).erase k0 then 1 else 0) +
        (1 - p) * (if T = tailSet S then 1 else 0)
    else
      if T = ∅ then 1 else 0
  have hker_nonneg : ∀ S T, 0 ≤ kernel S T := by
    intro S T
    dsimp [kernel]
    by_cases h0 : (0 : Fin (n + 1)) ∈ S
    · simp only [h0, ite_true]; split_ifs <;> norm_num
    · simp only [h0, ite_false]
      by_cases hne : (tailSet S).Nonempty
      · simp only [hne, dite_true]
        let k0 := (tailSet S).min' hne
        have hp0 : 0 ≤ b / a' k0 := div_nonneg (le_of_lt hb_pos) (le_of_lt (ha'_pos k0))
        have hp1 : b / a' k0 ≤ 1 := (div_le_one (ha'_pos k0)).mpr (hb_le_a' k0)
        apply add_nonneg
        · apply mul_nonneg hp0; split_ifs <;> norm_num
        · apply mul_nonneg (by linarith); split_ifs <;> norm_num
      · simp only [hne, dite_false]; split_ifs <;> norm_num
  have hker_sum : ∀ S, ∑ T : Finset (Fin n), kernel S T = 1 := by
    intro S
    dsimp [kernel]
    by_cases h0 : (0 : Fin (n + 1)) ∈ S
    · simp [h0]
    · simp only [h0, ite_false]
      by_cases hne : (tailSet S).Nonempty
      · simp only [hne, dite_true, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one]
        ring
      · simp [hne]
  let Z : SubsetMixture n :=
    { a := a'
      w := fun T => ∑ S : Finset (Fin (n + 1)), M'.w S * kernel S T
      a_pos := ha'_pos
      w_nonneg := fun T =>
        Finset.sum_nonneg (fun S _ => mul_nonneg (M'.w_nonneg S) (hker_nonneg S T))
      w_sum_one := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hker_sum, mul_one]
        exact M'.w_sum_one }
  have hZ_eval : ∀ F : Finset (Fin n) → ℝ,
      ∑ T : Finset (Fin n), Z.w T * F T =
        ∑ S : Finset (Fin (n + 1)), M'.w S * (∑ T : Finset (Fin n), kernel S T * F T) := by
    intro F
    dsimp [Z]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro T _; ring
  -- Pointwise convolution identity for every nonempty subset `S`!
  have hker_moments : ∀ S : Finset (Fin (n + 1)), S ≠ ∅ →
      let z1 := ∑ T : Finset (Fin n), kernel S T * subsetM1 a' T
      let z2 := ∑ T : Finset (Fin n), kernel S T * subsetM2 a' T
      let z3 := ∑ T : Finset (Fin n), kernel S T * subsetM3 a' T
      b + z1 = subsetM1 M'.a S ∧
      2 * b ^ 2 + 2 * b * z1 + z2 = subsetM2 M'.a S ∧
      6 * b ^ 3 + 6 * b ^ 2 * z1 + 3 * b * z2 + z3 = subsetM3 M'.a S := by
    intro S hSne
    by_cases h0 : (0 : Fin (n + 1)) ∈ S
    · have hS_eq := insert_zero_liftSucc_tailSet_of_zero_mem h0
      have hz : ∀ F : Finset (Fin n) → ℝ,
          ∑ T : Finset (Fin n), kernel S T * F T = F (tailSet S) := by
        intro F
        dsimp [kernel]
        simp [h0]
      dsimp only
      rw [hz (subsetM1 a'), hz (subsetM2 a'), hz (subsetM3 a')]
      refine ⟨?_, ?_, ?_⟩
      · calc
          b + subsetM1 a' (tailSet S) = subsetM1 M'.a (insert 0 (liftSucc (tailSet S))) :=
            (subsetM1_insert_zero_liftSucc M'.a (tailSet S)).symm
          _ = subsetM1 M'.a S := by rw [hS_eq]
      · calc
          2 * b ^ 2 + 2 * b * subsetM1 a' (tailSet S) + subsetM2 a' (tailSet S) =
              subsetM2 M'.a (insert 0 (liftSucc (tailSet S))) :=
            (subsetM2_insert_zero_liftSucc M'.a (tailSet S)).symm
          _ = subsetM2 M'.a S := by rw [hS_eq]
      · calc
          6 * b ^ 3 + 6 * b ^ 2 * subsetM1 a' (tailSet S) + 3 * b * subsetM2 a' (tailSet S) +
              subsetM3 a' (tailSet S) =
              subsetM3 M'.a (insert 0 (liftSucc (tailSet S))) :=
            (subsetM3_insert_zero_liftSucc M'.a (tailSet S)).symm
          _ = subsetM3 M'.a S := by rw [hS_eq]
    · have hS_eq := liftSucc_tailSet_of_zero_notMem h0
      have hne : (tailSet S).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hSne
        rw [← hS_eq, hempty]
        simp [liftSucc]
      let S' := tailSet S
      let k0 := S'.min' hne
      have hk0_mem : k0 ∈ S' := Finset.min'_mem S' hne
      let T0 := S'.erase k0
      have hk0_not : k0 ∉ T0 := Finset.notMem_erase k0 S'
      have hS'_ins : insert k0 T0 = S' := Finset.insert_erase hk0_mem
      have hz : ∀ F : Finset (Fin n) → ℝ,
          ∑ T : Finset (Fin n), kernel S T * F T =
            (b / a' k0) * F T0 + (1 - b / a' k0) * F S' := by
        intro F
        dsimp [kernel]
        simp only [h0, ite_false, hne, dite_true, add_mul, Finset.sum_add_distrib]
        have h1 : ∀ c x₀, ∑ T : Finset (Fin n), (c * if T = x₀ then (1 : ℝ) else 0) * F T =
            c * F x₀ := by
          intro c x₀
          have : ∀ T, (c * if T = x₀ then (1 : ℝ) else 0) * F T =
              if T = x₀ then c * F T else 0 := fun T => by split_ifs <;> ring
          simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [h1, h1]
      -- Power sums of `S' = insert k0 T0` in terms of `T0` and `a0 = a' k0`:
      have hp1 : subsetPowSum 1 a' S' = a' k0 + subsetPowSum 1 a' T0 := by
        rw [← hS'_ins]; unfold subsetPowSum; rw [Finset.sum_insert hk0_not, pow_one]
      have hp2 : subsetPowSum 2 a' S' = (a' k0) ^ 2 + subsetPowSum 2 a' T0 := by
        rw [← hS'_ins]; unfold subsetPowSum; rw [Finset.sum_insert hk0_not]
      have hp3 : subsetPowSum 3 a' S' = (a' k0) ^ 3 + subsetPowSum 3 a' T0 := by
        rw [← hS'_ins]; unfold subsetPowSum; rw [Finset.sum_insert hk0_not]
      have hak0_ne : a' k0 ≠ 0 := ne_of_gt (ha'_pos k0)
      dsimp only
      rw [hz (subsetM1 a'), hz (subsetM2 a'), hz (subsetM3 a'), ← hS_eq,
        subsetM1_liftSucc, subsetM2_liftSucc, subsetM3_liftSucc]
      change _ ∧ _ ∧ _
      unfold subsetM1 subsetM2 subsetM3
      change (b + ((b / a' k0) * subsetPowSum 1 a' T0 +
          (1 - b / a' k0) * subsetPowSum 1 a' S') = subsetPowSum 1 a' S') ∧
        (2 * b ^ 2 + 2 * b * ((b / a' k0) * subsetPowSum 1 a' T0 +
          (1 - b / a' k0) * subsetPowSum 1 a' S') +
          ((b / a' k0) * ((subsetPowSum 1 a' T0) ^ 2 + subsetPowSum 2 a' T0) +
            (1 - b / a' k0) * ((subsetPowSum 1 a' S') ^ 2 + subsetPowSum 2 a' S')) =
          (subsetPowSum 1 a' S') ^ 2 + subsetPowSum 2 a' S') ∧
        (6 * b ^ 3 + 6 * b ^ 2 * ((b / a' k0) * subsetPowSum 1 a' T0 +
          (1 - b / a' k0) * subsetPowSum 1 a' S') +
          3 * b * ((b / a' k0) * ((subsetPowSum 1 a' T0) ^ 2 + subsetPowSum 2 a' T0) +
            (1 - b / a' k0) * ((subsetPowSum 1 a' S') ^ 2 + subsetPowSum 2 a' S')) +
          ((b / a' k0) * ((subsetPowSum 1 a' T0) ^ 3 +
              3 * subsetPowSum 1 a' T0 * subsetPowSum 2 a' T0 + 2 * subsetPowSum 3 a' T0) +
            (1 - b / a' k0) * ((subsetPowSum 1 a' S') ^ 3 +
              3 * subsetPowSum 1 a' S' * subsetPowSum 2 a' S' + 2 * subsetPowSum 3 a' S')) =
          (subsetPowSum 1 a' S') ^ 3 + 3 * subsetPowSum 1 a' S' * subsetPowSum 2 a' S' +
            2 * subsetPowSum 3 a' S')
      rw [hp1, hp2, hp3]
      refine ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩
  -- Integrate `hker_moments` against `M'.w` (using `M'.w ∅ = 0` and `∑ M'.w = 1`):
  have hsum_w_ne : ∀ (G H : Finset (Fin (n + 1)) → ℝ),
      (∀ S, S ≠ ∅ → G S = H S) →
      ∑ S : Finset (Fin (n + 1)), M'.w S * G S = ∑ S : Finset (Fin (n + 1)), M'.w S * H S := by
    intro G H hGH
    apply Finset.sum_congr rfl
    intro S _
    by_cases hS : S = ∅
    · subst hS; simp [hM'_af]
    · rw [hGH S hS]
  have hZm1 : b + Z.m1 = 1 := by
    unfold SubsetMixture.m1
    rw [hZ_eval]
    have h1 : b + ∑ S, M'.w S * (∑ T, kernel S T * subsetM1 a' T) =
        ∑ S, M'.w S * (b + ∑ T, kernel S T * subsetM1 a' T) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, M'.w_sum_one, one_mul]
    rw [h1, hsum_w_ne _ _ (fun S hS => (hker_moments S hS).1)]
    exact hM'1
  have hZm1_val : Z.m1 = 1 - b := by linarith
  have hb_le1 : b ≤ 1 := by linarith [Z.m1_nonneg]
  have hZm2_full : 2 * b ^ 2 + 2 * b * Z.m1 + Z.m2 = M.m2 := by
    rw [← hM'2]
    unfold SubsetMixture.m1 SubsetMixture.m2
    rw [hZ_eval (subsetM1 a'), hZ_eval (subsetM2 a')]
    have h1 : 2 * b ^ 2 + 2 * b * ∑ S, M'.w S * (∑ T, kernel S T * subsetM1 a' T) +
        ∑ S, M'.w S * (∑ T, kernel S T * subsetM2 a' T) =
        ∑ S, M'.w S * (2 * b ^ 2 + 2 * b * (∑ T, kernel S T * subsetM1 a' T) +
          (∑ T, kernel S T * subsetM2 a' T)) := by
      have : ∀ S, M'.w S * (2 * b ^ 2 + 2 * b * (∑ T, kernel S T * subsetM1 a' T) +
          (∑ T, kernel S T * subsetM2 a' T)) =
          M'.w S * (2 * b ^ 2) + (2 * b) * (M'.w S * ∑ T, kernel S T * subsetM1 a' T) +
          M'.w S * ∑ T, kernel S T * subsetM2 a' T := fun S => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        M'.w_sum_one, one_mul]
    rw [h1, hsum_w_ne _ _ (fun S hS => (hker_moments S hS).2.1)]
  have hZm2_val : Z.m2 = M.m2 - 2 * b := by
    rw [hZm1_val] at hZm2_full; linarith
  have hZm3_full : 6 * b ^ 3 + 6 * b ^ 2 * Z.m1 + 3 * b * Z.m2 + Z.m3 = M.m3 := by
    rw [← hM'3]
    unfold SubsetMixture.m1 SubsetMixture.m2 SubsetMixture.m3
    rw [hZ_eval (subsetM1 a'), hZ_eval (subsetM2 a'), hZ_eval (subsetM3 a')]
    have h1 : 6 * b ^ 3 + 6 * b ^ 2 * ∑ S, M'.w S * (∑ T, kernel S T * subsetM1 a' T) +
        3 * b * ∑ S, M'.w S * (∑ T, kernel S T * subsetM2 a' T) +
        ∑ S, M'.w S * (∑ T, kernel S T * subsetM3 a' T) =
        ∑ S, M'.w S * (6 * b ^ 3 + 6 * b ^ 2 * (∑ T, kernel S T * subsetM1 a' T) +
          3 * b * (∑ T, kernel S T * subsetM2 a' T) +
          (∑ T, kernel S T * subsetM3 a' T)) := by
      have : ∀ S, M'.w S * (6 * b ^ 3 + 6 * b ^ 2 * (∑ T, kernel S T * subsetM1 a' T) +
          3 * b * (∑ T, kernel S T * subsetM2 a' T) +
          (∑ T, kernel S T * subsetM3 a' T)) =
          M'.w S * (6 * b ^ 3) + (6 * b ^ 2) * (M'.w S * ∑ T, kernel S T * subsetM1 a' T) +
          (3 * b) * (M'.w S * ∑ T, kernel S T * subsetM2 a' T) +
          M'.w S * ∑ T, kernel S T * subsetM3 a' T := fun S => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        M'.w_sum_one, one_mul]
    rw [h1, hsum_w_ne _ _ (fun S hS => (hker_moments S hS).2.2)]
  have hZm3_val : M.m3 = 3 * b * M.m2 + Z.m3 := by
    rw [hZm1_val, hZm2_val] at hZm3_full; linarith
  rcases lt_or_eq_of_le hb_le1 with hb_lt1 | hb_eq1
  · right
    exact ⟨b, Z, hb_pos, hb_lt1, hZm1_val, hZm2_val, hZm3_val⟩
  · left
    have hZ0 : Z.m1 = 0 := by linarith
    obtain ⟨hZ2_0, hZ3_0⟩ := subsetMixture_zero_m1_vanish Z hZ0
    rw [hb_eq1, hZ2_0] at hZm2_val
    have hm2_2 : M.m2 = 2 := by linarith
    rw [hb_eq1, hm2_2, hZ3_0] at hZm3_val
    exact ⟨hm2_2, by linarith⟩

/-! ### Centered Cubic Inequality and Sharp Compact-Strip `APH(n)` Upper Bound -/

/-- Radical parameter `t = √(1 + n (x - 2) / (n - 1))` on the compact strip
`(n + 1) / n ≤ x ≤ n / (n - 1)` (`n ≥ 2`). -/
noncomputable def aphStripT (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (1 + (n : ℝ) * (x - 2) / ((n : ℝ) - 1))

/-- Numerator polynomial `N_n(t) = (n+1)(n+2) + 3(n-1)(n+2) t^2 + 2(n-1)(n-2) t^3` of the
sharp Bobbio–Horváth–Telek `APH(n)` third-moment upper envelope `m₃ / m₁^3 ≤ N_n(t) / n^2`. -/
def aphCapNum (n : ℕ) (t : ℝ) : ℝ :=
  ((n : ℝ) + 1) * ((n : ℝ) + 2) +
    3 * ((n : ℝ) - 1) * ((n : ℝ) + 2) * t ^ 2 +
    2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * t ^ 3

lemma aphStripT_nonneg (n : ℕ) (x : ℝ) : 0 ≤ aphStripT n x :=
  Real.sqrt_nonneg _

lemma aphStripT_sq {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx_lo : ((n + 1 : ℝ) / n) ≤ x) :
    (aphStripT n x) ^ 2 = ((n : ℝ) * x - ((n : ℝ) + 1)) / ((n : ℝ) - 1) := by
  have hn_ge2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnx : (n : ℝ) + 1 ≤ (n : ℝ) * x := by
    have := (div_le_iff₀ hn_pos).mp hx_lo
    linarith
  have hrad_eq : 1 + (n : ℝ) * (x - 2) / ((n : ℝ) - 1) =
      ((n : ℝ) * x - ((n : ℝ) + 1)) / ((n : ℝ) - 1) := by
    have hne : (n : ℝ) - 1 ≠ 0 := ne_of_gt hn1_pos
    field_simp
    ring
  unfold aphStripT
  rw [hrad_eq]
  exact Real.sq_sqrt (div_nonneg (by linarith) (le_of_lt hn1_pos))

lemma aphStripT_nx_eq {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx_lo : ((n + 1 : ℝ) / n) ≤ x) :
    (n : ℝ) * x = ((n : ℝ) + 1) + ((n : ℝ) - 1) * (aphStripT n x) ^ 2 := by
  have hn_ge2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [aphStripT_sq hn hx_lo]
  field_simp
  ring

lemma aphStripT_le_inv {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx_lo : ((n + 1 : ℝ) / n) ≤ x) (hx_hi : x ≤ (n : ℝ) / ((n : ℝ) - 1)) :
    aphStripT n x ≤ 1 / ((n : ℝ) - 1) := by
  have hn_ge2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsq : (aphStripT n x) ^ 2 ≤ (1 / ((n : ℝ) - 1)) ^ 2 := by
    rw [aphStripT_sq hn hx_lo]
    have hmul : (n : ℝ) * x ≤ (n : ℝ) ^ 2 / ((n : ℝ) - 1) := by
      have := mul_le_mul_of_nonneg_left hx_hi (by linarith : (0 : ℝ) ≤ n)
      simpa [sq, mul_div_assoc] using this
    have hnum : (n : ℝ) * x - ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) - 1) := by
      have hid : (n : ℝ) ^ 2 / ((n : ℝ) - 1) - ((n : ℝ) + 1) = 1 / ((n : ℝ) - 1) := by
        have hne : (n : ℝ) - 1 ≠ 0 := ne_of_gt hn1_pos
        field_simp; ring
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hn1_pos)
    have hrhs : (1 / ((n : ℝ) - 1)) / ((n : ℝ) - 1) = (1 / ((n : ℝ) - 1)) ^ 2 := by ring
    rwa [hrhs] at hdiv
  have hinv_nonneg : 0 ≤ 1 / ((n : ℝ) - 1) := div_nonneg zero_le_one (le_of_lt hn1_pos)
  nlinarith [aphStripT_nonneg n x]

lemma aphStripT_mono {n : ℕ} (hn : 2 ≤ n) {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) :
    aphStripT n x₁ ≤ aphStripT n x₂ := by
  have hn_ge2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  unfold aphStripT
  apply Real.sqrt_le_sqrt
  have hmul : (n : ℝ) * (x₁ - 2) ≤ (n : ℝ) * (x₂ - 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith [div_le_div_of_nonneg_right hmul (le_of_lt hn1_pos)]

/-- Algebraic monotonicity of `R_n(t) = N_n(t) / (n + 1 + (n - 1) t^2)^2` on
`0 ≤ u ≤ v ≤ 1 / (n - 1)` for all `n ≥ 2`. -/
lemma aph_ratio_cap_mono {n : ℕ} (hn : 2 ≤ n) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1 / ((n : ℝ) - 1)) :
    aphCapNum n u / (((n : ℝ) + 1) + ((n : ℝ) - 1) * u ^ 2) ^ 2 ≤
      aphCapNum n v / (((n : ℝ) + 1) + ((n : ℝ) - 1) * v ^ 2) ^ 2 := by
  have hn_ge2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  let A : ℝ := (n : ℝ) + 1
  let B : ℝ := (n : ℝ) - 1
  let C : ℝ := (n : ℝ) + 2
  let γ : ℝ := 2 * ((n : ℝ) - 1) * ((n : ℝ) - 2)
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hB_ge1 : 1 ≤ B := by dsimp [B]; linarith
  have hB_pos : 0 < B := by linarith
  have hC_pos : 0 < C := by dsimp [C]; linarith
  have hγ_nonneg : 0 ≤ γ :=
    mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hB_pos)) (by linarith)
  have hv_nonneg : 0 ≤ v := le_trans hu huv
  have hBv_le1 : B * v ≤ 1 := by
    have := (le_div_iff₀ hB_pos).mp hv
    linarith
  have hBu_le1 : B * u ≤ 1 := le_trans (mul_le_mul_of_nonneg_left huv (le_of_lt hB_pos)) hBv_le1
  have hv_le1 : v ≤ 1 := by nlinarith
  have hu_le1 : u ≤ 1 := le_trans huv hv_le1
  have hBu2_nonneg : 0 ≤ B * u ^ 2 := mul_nonneg (le_of_lt hB_pos) (sq_nonneg u)
  have hBv2_nonneg : 0 ≤ B * v ^ 2 := mul_nonneg (le_of_lt hB_pos) (sq_nonneg v)
  have hBu2_le1 : B * u ^ 2 ≤ 1 := by
    calc
      B * u ^ 2 = (B * u) * u := by ring
      _ ≤ 1 * 1 := mul_le_mul hBu_le1 hu_le1 hu zero_le_one
      _ = 1 := one_mul 1
  have hBv2_le1 : B * v ^ 2 ≤ 1 := by
    calc
      B * v ^ 2 = (B * v) * v := by ring
      _ ≤ 1 * 1 := mul_le_mul hBv_le1 hv_le1 hv_nonneg zero_le_one
      _ = 1 := one_mul 1
  have hprod_le1 : (B * u ^ 2) * (B * v ^ 2) ≤ 1 := by
    calc
      (B * u ^ 2) * (B * v ^ 2) ≤ 1 * 1 :=
        mul_le_mul hBu2_le1 hBv2_le1 hBv2_nonneg zero_le_one
      _ = 1 := one_mul 1
  have hDu_pos : 0 < (A + B * u ^ 2) ^ 2 := sq_pos_of_pos (by linarith)
  have hDv_pos : 0 < (A + B * v ^ 2) ^ 2 := sq_pos_of_pos (by linarith)
  change aphCapNum n u / (A + B * u ^ 2) ^ 2 ≤ aphCapNum n v / (A + B * v ^ 2) ^ 2
  rw [div_le_div_iff₀ hDu_pos hDv_pos]
  have hdiff : aphCapNum n v * (A + B * u ^ 2) ^ 2 - aphCapNum n u * (A + B * v ^ 2) ^ 2 =
      (v - u) * (B * C * (v + u) * (A ^ 2 - A * (B * u ^ 2 + B * v ^ 2) - 3 * ((B * u ^ 2) * (B * v ^ 2))) +
        γ * (A ^ 2 * (v ^ 2 + u * v + u ^ 2) + B * u ^ 2 * v ^ 2 * (2 * A - B * u * v))) := by
    unfold aphCapNum
    dsimp [A, B, C, γ]
    ring
  have hbr1 : 0 ≤ A ^ 2 - A * (B * u ^ 2 + B * v ^ 2) - 3 * ((B * u ^ 2) * (B * v ^ 2)) := by
    have hA_sum : A * (B * u ^ 2 + B * v ^ 2) ≤ 2 * A := by
      have : B * u ^ 2 + B * v ^ 2 ≤ 2 := by linarith
      nlinarith
    have hA2 : 0 ≤ A ^ 2 - 2 * A - 3 := by
      have : A ^ 2 - 2 * A - 3 = ((n : ℝ) - 2) * ((n : ℝ) + 2) := by dsimp [A]; ring
      rw [this]
      exact mul_nonneg (by linarith) (by linarith)
    linarith
  have hBuv_le1 : B * u * v ≤ 1 := by
    calc
      B * u * v = (B * u) * v := by ring
      _ ≤ 1 * 1 := mul_le_mul hBu_le1 hv_le1 hv_nonneg zero_le_one
      _ = 1 := one_mul 1
  have hbr2 : 0 ≤ A ^ 2 * (v ^ 2 + u * v + u ^ 2) + B * u ^ 2 * v ^ 2 * (2 * A - B * u * v) := by
    have hp1 : 0 ≤ A ^ 2 * (v ^ 2 + u * v + u ^ 2) :=
      mul_nonneg (sq_nonneg A) (add_nonneg (add_nonneg (sq_nonneg v) (mul_nonneg hu hv_nonneg)) (sq_nonneg u))
    have hp2 : 0 ≤ B * u ^ 2 * v ^ 2 * (2 * A - B * u * v) :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hB_pos) (sq_nonneg u)) (sq_nonneg v))
        (by dsimp [A] at *; linarith)
    linarith
  have hterm1 : 0 ≤ B * C * (v + u) *
      (A ^ 2 - A * (B * u ^ 2 + B * v ^ 2) - 3 * ((B * u ^ 2) * (B * v ^ 2))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hB_pos) (le_of_lt hC_pos)) (by linarith)) hbr1
  have hterm2 : 0 ≤ γ * (A ^ 2 * (v ^ 2 + u * v + u ^ 2) + B * u ^ 2 * v ^ 2 * (2 * A - B * u * v)) :=
    mul_nonneg hγ_nonneg hbr2
  have hrhs_nonneg : 0 ≤ (v - u) *
      (B * C * (v + u) * (A ^ 2 - A * (B * u ^ 2 + B * v ^ 2) - 3 * ((B * u ^ 2) * (B * v ^ 2))) +
        γ * (A ^ 2 * (v ^ 2 + u * v + u ^ 2) + B * u ^ 2 * v ^ 2 * (2 * A - B * u * v))) :=
    mul_nonneg (by linarith) (add_nonneg hterm1 hterm2)
  linarith

/-- Centered cubic inequality for `N ≥ 2` real numbers `u : Fin N → ℝ` with `∑ u = 1` and
`∑ u^2 = x - 1` (`x ≥ (N + 1) / N`):
`3 x - 2 + 2 ∑ u^3 ≤ N_N(t) / N^2`. -/
lemma sum_cubes_cap {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx_lo : ((N + 1 : ℝ) / N) ≤ x)
    (u : Fin N → ℝ) (hsum1 : ∑ i : Fin N, u i = 1)
    (hsum2 : ∑ i : Fin N, (u i) ^ 2 = x - 1) :
    3 * x - 2 + 2 * (∑ i : Fin N, (u i) ^ 3) ≤ aphCapNum N (aphStripT N x) / (N : ℝ) ^ 2 := by
  have hN_ge2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  let t : ℝ := aphStripT N x
  have ht_nonneg : 0 ≤ t := aphStripT_nonneg N x
  have ht_sq : t ^ 2 = ((N : ℝ) * x - ((N : ℝ) + 1)) / ((N : ℝ) - 1) := aphStripT_sq hN hx_lo
  have hNx : (N : ℝ) * x = ((N : ℝ) + 1) + ((N : ℝ) - 1) * t ^ 2 := aphStripT_nx_eq hN hx_lo
  let z : Fin N → ℝ := fun i => u i - 1 / (N : ℝ)
  have hz_sum1 : ∑ i : Fin N, z i = 0 := by
    dsimp [z]
    rw [Finset.sum_sub_distrib, hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  have hz_sum2 : ∑ i : Fin N, (z i) ^ 2 = (((N : ℝ) - 1) / (N : ℝ)) * t ^ 2 := by
    have hexp : ∀ i : Fin N, (z i) ^ 2 = (u i) ^ 2 - (2 / (N : ℝ)) * u i + 1 / (N : ℝ) ^ 2 :=
      fun i => by dsimp [z]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum2, hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hx_eq : x = (((N : ℝ) + 1) + ((N : ℝ) - 1) * t ^ 2) / (N : ℝ) := by
      rw [← hNx]; field_simp
    rw [hx_eq]
    field_simp
    ring
  let c : ℝ := t / (N : ℝ)
  let M : ℝ := ((N : ℝ) - 1) * c
  have hM_nonneg : 0 ≤ M := mul_nonneg (le_of_lt hN1_pos) (div_nonneg ht_nonneg (le_of_lt hN_pos))
  -- Cauchy-Schwarz on the other `N - 1` centered variables gives `z i ≤ M`:
  have hzi_le_M : ∀ i : Fin N, z i ≤ M := by
    intro i
    have hcs := Core.weighted_sum_sq_le (Finset.univ.erase i) (fun _ => (1 : ℝ)) z
      (fun _ _ => by norm_num)
    simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hcard : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have herase1 : ∑ j ∈ Finset.univ.erase i, z j = -z i := by
      have := Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)
      rw [hz_sum1] at this
      linarith
    have herase2 : ∑ j ∈ Finset.univ.erase i, (z j) ^ 2 =
        (((N : ℝ) - 1) / (N : ℝ)) * t ^ 2 - (z i) ^ 2 := by
      have := Finset.add_sum_erase Finset.univ (fun j => (z j) ^ 2) (Finset.mem_univ i)
      rw [hz_sum2] at this
      linarith
    rw [hcard, herase1, herase2] at hcs
    have hN_zi2 : (N : ℝ) * (z i) ^ 2 ≤ (N : ℝ) * M ^ 2 := by
      have h1 : (z i) ^ 2 + ((N : ℝ) - 1) * (z i) ^ 2 ≤
          ((N : ℝ) - 1) * ((((N : ℝ) - 1) / (N : ℝ)) * t ^ 2) := by linarith
      have h2 : (z i) ^ 2 + ((N : ℝ) - 1) * (z i) ^ 2 = (N : ℝ) * (z i) ^ 2 := by ring
      have h3 : ((N : ℝ) - 1) * ((((N : ℝ) - 1) / (N : ℝ)) * t ^ 2) = (N : ℝ) * M ^ 2 := by
        dsimp [M, c]; field_simp
      linarith
    have hzi_sq : (z i) ^ 2 ≤ M ^ 2 := le_of_mul_le_mul_left hN_zi2 hN_pos
    nlinarith
  have hcubic_nonneg : 0 ≤ ∑ i : Fin N, (M - z i) * (z i + c) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (sub_nonneg.mpr (hzi_le_M i)) (sq_nonneg _))
  have hcubic_expand : ∑ i : Fin N, (M - z i) * (z i + c) ^ 2 =
      (((N : ℝ) - 1) * ((N : ℝ) - 2) / (N : ℝ) ^ 2) * t ^ 3 - ∑ i : Fin N, (z i) ^ 3 := by
    have hterm : ∀ i : Fin N, (M - z i) * (z i + c) ^ 2 =
        M * c ^ 2 + (2 * M * c - c ^ 2) * z i + (M - 2 * c) * (z i) ^ 2 - (z i) ^ 3 :=
      fun i => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hz_sum1, hz_sum2]
    dsimp [M, c]
    field_simp
    ring
  have hz3_le : ∑ i : Fin N, (z i) ^ 3 ≤
      (((N : ℝ) - 1) * ((N : ℝ) - 2) / (N : ℝ) ^ 2) * t ^ 3 := by
    linarith
  have hu3_eq : ∑ i : Fin N, (u i) ^ 3 =
      ∑ i : Fin N, (z i) ^ 3 + (3 / (N : ℝ)) * ((((N : ℝ) - 1) / (N : ℝ)) * t ^ 2) +
        1 / (N : ℝ) ^ 2 := by
    have hu_z : ∀ i : Fin N, (u i) ^ 3 =
        (z i) ^ 3 + (3 / (N : ℝ)) * (z i) ^ 2 + (3 / (N : ℝ) ^ 2) * z i + 1 / (N : ℝ) ^ 3 :=
      fun i => by
        have : u i = z i + 1 / (N : ℝ) := by dsimp [z]; ring
        rw [this]; ring
    simp_rw [hu_z, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hz_sum1, hz_sum2]
    field_simp
    ring
  have hx_eq : x = (((N : ℝ) + 1) + ((N : ℝ) - 1) * t ^ 2) / (N : ℝ) := by
    rw [← hNx]; field_simp
  rw [hu3_eq]
  have hid : 3 * x - 2 + 2 * ((((N : ℝ) - 1) * ((N : ℝ) - 2) / (N : ℝ) ^ 2) * t ^ 3 +
      (3 / (N : ℝ)) * ((((N : ℝ) - 1) / (N : ℝ)) * t ^ 2) + 1 / (N : ℝ) ^ 2) =
      aphCapNum N t / (N : ℝ) ^ 2 := by
    rw [hx_eq]
    unfold aphCapNum
    field_simp
    ring
  change 3 * x - 2 + 2 * (∑ i : Fin N, (z i) ^ 3 +
      (3 / (N : ℝ)) * ((((N : ℝ) - 1) / (N : ℝ)) * t ^ 2) + 1 / (N : ℝ) ^ 2) ≤
      aphCapNum N t / (N : ℝ) ^ 2
  linarith

/-- Empty-subset conditioning lift: if the compact-strip upper bound holds for all unit-mean
atom-free `SubsetMixture N` (`N ≥ 2`), then it holds for ALL `M : SubsetMixture N` with `0 < M.m1`
(including initial atoms at zero). -/
private lemma lift_atomFree_strip_cap {N : ℕ} (hN : 2 ≤ N)
    (haf_unit : ∀ (M₀ : SubsetMixture N), M₀.IsAtomFree → M₀.m1 = 1 →
      M₀.m2 ≤ (N : ℝ) / ((N : ℝ) - 1) →
      M₀.m3 ≤ aphCapNum N (aphStripT N M₀.m2) / (N : ℝ) ^ 2) :
    ∀ (M : SubsetMixture N), 0 < M.m1 →
      M.m2 / M.m1 ^ 2 ≤ (N : ℝ) / ((N : ℝ) - 1) →
      M.m3 / M.m1 ^ 3 ≤ aphCapNum N (aphStripT N (M.m2 / M.m1 ^ 2)) / (N : ℝ) ^ 2 := by
  intro M hm1_pos hx_hi
  have hN_ge2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hN1 : 1 ≤ N := by omega
  let s : ℝ := 1 - M.w ∅
  have hs_le1 : s ≤ 1 := by dsimp [s]; linarith [M.w_nonneg ∅]
  have hs_pos : 0 < s := by
    by_contra hnot
    push Not at hnot
    have hw_empty_ge : 1 ≤ M.w ∅ := by dsimp [s] at hnot; linarith
    have hsum_rest : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin N)), M.w S ≤ 0 := by
      have := Finset.add_sum_erase Finset.univ M.w (Finset.mem_univ ∅)
      rw [M.w_sum_one] at this
      linarith
    have hrest0 : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin N)), M.w S = 0 :=
      le_antisymm hsum_rest (Finset.sum_nonneg (fun S _ => M.w_nonneg S))
    have hw_other0 : ∀ S ≠ (∅ : Finset (Fin N)), M.w S = 0 := fun S hS =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun T _ => M.w_nonneg T)).mp hrest0 S
        (Finset.mem_erase.mpr ⟨hS, Finset.mem_univ S⟩)
    have hm1_0 : M.m1 = 0 := by
      unfold SubsetMixture.m1
      apply Finset.sum_eq_zero
      intro S _
      by_cases hS : S = ∅
      · subst hS; simp
      · simp [hw_other0 S hS]
    linarith
  let Mpos : SubsetMixture N := M.conditionOnPos hs_pos
  have hMpos_af : Mpos.IsAtomFree := M.conditionOnPos_isAtomFree hs_pos
  obtain ⟨hpos1, hpos2, hpos3⟩ := M.conditionOnPos_moments hs_pos
  change Mpos.m1 = M.m1 / s at hpos1
  change Mpos.m2 = M.m2 / s at hpos2
  change Mpos.m3 = M.m3 / s at hpos3
  have hMpos1_pos : 0 < Mpos.m1 := by rw [hpos1]; exact div_pos hm1_pos hs_pos
  let M₀ : SubsetMixture N := Mpos.scale (Mpos.m1)⁻¹ (inv_pos.mpr hMpos1_pos)
  have hM₀_af : M₀.IsAtomFree := by
    unfold SubsetMixture.IsAtomFree
    rw [Mpos.scale_w_empty]
    exact hMpos_af
  obtain ⟨h01, h02, h03⟩ := Mpos.scale_moments (Mpos.m1)⁻¹ (inv_pos.mpr hMpos1_pos)
  have hM₀_m1 : M₀.m1 = 1 := by
    rw [h01]; exact inv_mul_cancel₀ (ne_of_gt hMpos1_pos)
  let x : ℝ := M.m2 / M.m1 ^ 2
  have hx_lo : ((N + 1 : ℝ) / N) ≤ x := by
    dsimp [x]
    rw [le_div_iff₀ (sq_pos_of_pos hm1_pos)]
    exact subsetMixture_variance_bound hN1 M
  have hx_pos : 0 < x := lt_of_lt_of_le (div_pos (by linarith) hN_pos) hx_lo
  have hm1_ne : M.m1 ≠ 0 := ne_of_gt hm1_pos
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hM₀_m2 : M₀.m2 = s * x := by
    rw [h02, hpos1, hpos2]
    dsimp [x]
    field_simp
  have hM₀_m3 : M₀.m3 = s ^ 2 * (M.m3 / M.m1 ^ 3) := by
    rw [h03, hpos1, hpos3]
    field_simp
  have hx₀_lo : ((N + 1 : ℝ) / N) ≤ M₀.m2 := by
    have h := subsetMixture_variance_bound hN1 M₀
    rw [hM₀_m1, one_pow, mul_one] at h
    exact h
  have hx₀_le_x : M₀.m2 ≤ x := by
    rw [hM₀_m2]
    calc
      s * x ≤ 1 * x := mul_le_mul_of_nonneg_right hs_le1 (le_of_lt hx_pos)
      _ = x := one_mul x
  have hx₀_hi : M₀.m2 ≤ (N : ℝ) / ((N : ℝ) - 1) := le_trans hx₀_le_x hx_hi
  have hcap₀ := haf_unit M₀ hM₀_af hM₀_m1 hx₀_hi
  -- Express both caps in ratio coordinates `R_N(t) = N_N(t) / (N * x)^2`:
  let t₀ := aphStripT N M₀.m2
  let t := aphStripT N x
  have ht₀_nonneg : 0 ≤ t₀ := aphStripT_nonneg N M₀.m2
  have ht₀_le_t : t₀ ≤ t := aphStripT_mono hN hx₀_le_x
  have ht_le_inv : t ≤ 1 / ((N : ℝ) - 1) := aphStripT_le_inv hN hx_lo hx_hi
  have hmono := aph_ratio_cap_mono hN ht₀_nonneg ht₀_le_t ht_le_inv
  have hD₀ : ((N : ℝ) + 1) + ((N : ℝ) - 1) * t₀ ^ 2 = (N : ℝ) * (s * x) := by
    rw [← hM₀_m2]
    exact (aphStripT_nx_eq hN hx₀_lo).symm
  have hD : ((N : ℝ) + 1) + ((N : ℝ) - 1) * t ^ 2 = (N : ℝ) * x :=
    (aphStripT_nx_eq hN hx_lo).symm
  rw [hD₀, hD] at hmono
  have hr₀ : M₀.m3 / (s * x) ^ 2 ≤ aphCapNum N t₀ / ((N : ℝ) * (s * x)) ^ 2 := by
    have h1 := div_le_div_of_nonneg_right hcap₀ (sq_nonneg (s * x))
    have hrhs : (aphCapNum N t₀ / (N : ℝ) ^ 2) / (s * x) ^ 2 =
        aphCapNum N t₀ / ((N : ℝ) * (s * x)) ^ 2 := by
      rw [div_div, ← mul_pow]
    rwa [hrhs] at h1
  have hr_eq : M₀.m3 / (s * x) ^ 2 = (M.m3 / M.m1 ^ 3) / x ^ 2 := by
    rw [hM₀_m3]
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    field_simp
  rw [hr_eq] at hr₀
  have hrat_le : (M.m3 / M.m1 ^ 3) / x ^ 2 ≤ aphCapNum N t / ((N : ℝ) * x) ^ 2 :=
    le_trans hr₀ hmono
  have hmul := mul_le_mul_of_nonneg_right hrat_le (sq_nonneg x)
  have hx_ne : x ≠ 0 := ne_of_gt hx_pos
  have hcl : ((M.m3 / M.m1 ^ 3) / x ^ 2) * x ^ 2 = M.m3 / M.m1 ^ 3 := by field_simp
  have hcr : (aphCapNum N t / ((N : ℝ) * x) ^ 2) * x ^ 2 = aphCapNum N t / (N : ℝ) ^ 2 := by
    field_simp
  rw [hcl, hcr] at hmul
  exact hmul

/-- Sharp compact-strip upper bound for all `M : SubsetMixture N` (`N ≥ 2`, with or without atom). -/
theorem subsetMixture_compact_strip_bound :
    ∀ (N : ℕ), 2 ≤ N → ∀ (M : SubsetMixture N), 0 < M.m1 →
      M.m2 / M.m1 ^ 2 ≤ (N : ℝ) / ((N : ℝ) - 1) →
      M.m3 / M.m1 ^ 3 ≤ aphCapNum N (aphStripT N (M.m2 / M.m1 ^ 2)) / (N : ℝ) ^ 2 := by
  suffices hshift : ∀ k : ℕ,
      ∀ (M : SubsetMixture (k + 2)), 0 < M.m1 →
        M.m2 / M.m1 ^ 2 ≤ ((k + 2 : ℕ) : ℝ) / (((k + 2 : ℕ) : ℝ) - 1) →
        M.m3 / M.m1 ^ 3 ≤
          aphCapNum (k + 2) (aphStripT (k + 2) (M.m2 / M.m1 ^ 2)) / ((k + 2 : ℕ) : ℝ) ^ 2 by
    intro N hN
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = k + 2 := ⟨N - 2, by omega⟩
    exact hshift k
  intro k
  induction k with
  | zero =>
      -- Base case `N = 2`: `aphCapNum 2 (aphStripT 2 x) / 4 = 6 * x - 6`!
      apply lift_atomFree_strip_cap (by decide : 2 ≤ 2)
      intro M₀ haf hm1 hx_hi
      have hx_lo : (3 / 2 : ℝ) ≤ M₀.m2 := by
        have h := subsetMixture_variance_bound (by decide : 1 ≤ 2) M₀
        rw [hm1] at h
        norm_num at h
        exact h
      have hx_hi2 : M₀.m2 ≤ 2 := by norm_num at hx_hi; exact hx_hi
      have hcap2 : aphCapNum 2 (aphStripT 2 M₀.m2) / ((2 : ℕ) : ℝ) ^ 2 = 6 * M₀.m2 - 6 := by
        have ht2 := aphStripT_sq (by decide : 2 ≤ 2) (x := M₀.m2) (by norm_num; exact hx_lo)
        unfold aphCapNum
        push_cast at ht2 ⊢
        rw [ht2]
        ring
      rw [hcap2]
      rcases subsetMixture_extract_min M₀ haf hm1 with ⟨hm2_2, hm3_6⟩ |
          ⟨b, Z, hb_pos, hb_lt1, hZ1, hZ2, hM3⟩
      · rw [hm2_2, hm3_6]; norm_num
      · have hZ_var := subsetMixture_variance_bound (by decide : 1 ≤ 1) Z
        rw [hZ1, hZ2] at hZ_var
        norm_num at hZ_var
        have hZ_rat := subsetMixture_one_ratio_eq Z
        rw [hZ1, hZ2] at hZ_rat
        have h1b_pos : 0 < 1 - b := by linarith
        have hdiff : (1 - b) * (M₀.m3 - (6 * M₀.m2 - 6)) =
            (3 / 2 : ℝ) * (M₀.m2 - 2) * (M₀.m2 - 2 * b - 2 * (1 - b) ^ 2) := by
          have : (1 - b) * M₀.m3 = (1 - b) * (3 * b * M₀.m2) + (1 - b) * Z.m3 := by
            rw [hM3]; ring
          rw [hZ_rat] at this
          linarith
        have hprod_nonpos : (3 / 2 : ℝ) * (M₀.m2 - 2) * (M₀.m2 - 2 * b - 2 * (1 - b) ^ 2) ≤ 0 := by
          have h1 : (3 / 2 : ℝ) * (M₀.m2 - 2) ≤ 0 := by linarith
          have h2 : 0 ≤ M₀.m2 - 2 * b - 2 * (1 - b) ^ 2 := by linarith
          exact mul_nonpos_of_nonpos_of_nonneg h1 h2
        have hle0 : (1 - b) * (M₀.m3 - (6 * M₀.m2 - 6)) ≤ 0 := by linarith
        have : M₀.m3 - (6 * M₀.m2 - 6) ≤ 0 :=
          nonpos_of_mul_nonpos_right hle0 h1b_pos
        linarith
  | succ k ih =>
      -- Inductive step `N = n + 1` where `n = k + 2 ≥ 2`!
      let n : ℕ := k + 2
      have hn : 2 ≤ n := by omega
      have hN : 2 ≤ n + 1 := by omega
      change ∀ (M : SubsetMixture (n + 1)), 0 < M.m1 →
        M.m2 / M.m1 ^ 2 ≤ ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) →
        M.m3 / M.m1 ^ 3 ≤
          aphCapNum (n + 1) (aphStripT (n + 1) (M.m2 / M.m1 ^ 2)) / ((n + 1 : ℕ) : ℝ) ^ 2
      apply lift_atomFree_strip_cap hN
      intro M₀ haf hm1 hx_hi
      set x : ℝ := M₀.m2
      have hn_ge2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      have hn_pos : (0 : ℝ) < n := by linarith
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hx_lo : (((n + 1 : ℕ) + 1 : ℝ) / (n + 1 : ℕ)) ≤ x := by
        have h := subsetMixture_variance_bound (by omega : 1 ≤ n + 1) M₀
        rw [hm1, one_pow, mul_one] at h
        exact h
      have hx_hi_nice : x ≤ ((n : ℝ) + 1) / (n : ℝ) := by
        push_cast at hx_hi
        have : ((n : ℝ) + 1 - 1) = (n : ℝ) := by ring
        rwa [this] at hx_hi
      rcases subsetMixture_extract_min M₀ haf hm1 with ⟨hm2_2, _⟩ |
          ⟨b, Z, hb_pos, hb_lt1, hZ1, hZ2, hM3⟩
      · -- `x = 2` is impossible on `x ≤ (n + 1) / n` for `n ≥ 2`!
        exfalso
        have hlt2 : ((n : ℝ) + 1) / (n : ℝ) < 2 := by
          rw [div_lt_iff₀ hn_pos]; linarith
        linarith
      · have h1b_pos : 0 < 1 - b := by linarith
        have h1b_ne : 1 - b ≠ 0 := ne_of_gt h1b_pos
        have hZ1_pos : 0 < Z.m1 := by rw [hZ1]; exact h1b_pos
        let xZ : ℝ := Z.m2 / Z.m1 ^ 2
        have hxZ_lo : ((n + 1 : ℝ) / n) ≤ xZ := by
          dsimp [xZ]
          rw [le_div_iff₀ (sq_pos_of_pos hZ1_pos)]
          exact subsetMixture_variance_bound (by omega : 1 ≤ n) Z
        have hxZ_hi : xZ ≤ (n : ℝ) / ((n : ℝ) - 1) := by
          dsimp [xZ]
          rw [hZ1, hZ2, div_le_div_iff₀ (sq_pos_of_pos h1b_pos) hn1_pos]
          have h2x_ge : ((n : ℝ) - 1) / (n : ℝ) ≤ 2 - x := by
            have h1 : x ≤ ((n : ℝ) + 1) / (n : ℝ) := hx_hi_nice
            have h2 : 2 - ((n : ℝ) + 1) / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by
              field_simp; ring
            linarith
          have hxb_nonneg : 0 ≤ x - 2 * b := by rw [← hZ2]; exact Z.m2_nonneg
          have hstep1 : (((n : ℝ) - 1) / (n : ℝ)) * (x - 2 * b) ≤ (2 - x) * (x - 2 * b) :=
            mul_le_mul_of_nonneg_right h2x_ge hxb_nonneg
          have hstep2 : (2 - x) * (x - 2 * b) ≤ (1 - b) ^ 2 := by
            have : (1 - b) ^ 2 - (2 - x) * (x - 2 * b) = (x - 1 - b) ^ 2 := by ring
            have hsq : 0 ≤ (x - 1 - b) ^ 2 := sq_nonneg _
            linarith
          have hstep3 := le_trans hstep1 hstep2
          have hmul := mul_le_mul_of_nonneg_left hstep3 (le_of_lt hn_pos)
          have hcl : (n : ℝ) * ((((n : ℝ) - 1) / (n : ℝ)) * (x - 2 * b)) =
              (x - 2 * b) * ((n : ℝ) - 1) := by field_simp
          rw [hcl, mul_comm (n : ℝ)] at hmul
          dsimp [x] at hmul
          linarith
        -- Apply IH at order `n = k + 2` to `Z`!
        have hZ3_bound := ih Z hZ1_pos hxZ_hi
        change Z.m3 / Z.m1 ^ 3 ≤ aphCapNum n (aphStripT n xZ) / (n : ℝ) ^ 2 at hZ3_bound
        let tZ : ℝ := aphStripT n xZ
        have htZ_nx : (n : ℝ) * xZ = ((n : ℝ) + 1) + ((n : ℝ) - 1) * tZ ^ 2 :=
          aphStripT_nx_eq hn hxZ_lo
        have hZ3_le : Z.m3 ≤ (1 - b) ^ 3 * (aphCapNum n tZ / (n : ℝ) ^ 2) := by
          have := (div_le_iff₀ (pow_pos hZ1_pos 3)).mp hZ3_bound
          rw [hZ1] at this
          linarith
        -- Replace `Z` by the `n` deterministic holding means `(A_Z, B_Z, ..., B_Z)` plus `b`:
        let AZ : ℝ := (1 - b) * (1 + ((n : ℝ) - 1) * tZ) / (n : ℝ)
        let BZ : ℝ := (1 - b) * (1 - tZ) / (n : ℝ)
        let u : Fin (n + 1) → ℝ :=
          Fin.cases b (fun j : Fin n => if j.1 = 0 then AZ else BZ)
        have htail_const : ∀ (p q : ℝ),
            ∑ j : Fin n, (if j.1 = 0 then p else q) = p + ((n : ℝ) - 1) * q := by
          intro p q
          have h0 : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
          rw [← Finset.add_sum_erase Finset.univ _ h0]
          simp only [ite_true]
          have hrest : ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
              (if j.1 = 0 then p else q) = ∑ _j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), q := by
            apply Finset.sum_congr rfl
            intro j hj
            have hne : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
            have hv : j.1 ≠ 0 := fun h => hne (Fin.ext h)
            simp [hv]
          rw [hrest, Finset.sum_const, Finset.card_erase_of_mem h0, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
        have hx_from_tZ : x = 2 * b + (1 - b) ^ 2 * (((n : ℝ) + 1 + ((n : ℝ) - 1) * tZ ^ 2) / (n : ℝ)) := by
          have hxZ_eq : xZ = ((n : ℝ) + 1 + ((n : ℝ) - 1) * tZ ^ 2) / (n : ℝ) := by
            rw [← htZ_nx]; field_simp
          have hxZ_def : x - 2 * b = (1 - b) ^ 2 * xZ := by
            dsimp [xZ, x]; rw [hZ1, hZ2]; field_simp
          rw [hxZ_eq] at hxZ_def
          linarith
        have hu_sum1 : ∑ i : Fin (n + 1), u i = 1 := by
          rw [Fin.sum_univ_succ]
          dsimp [u]
          rw [htail_const, show AZ = (1 - b) * (1 + ((n : ℝ) - 1) * tZ) / (n : ℝ) from rfl,
            show BZ = (1 - b) * (1 - tZ) / (n : ℝ) from rfl]
          field_simp
          ring
        have hu_sum2 : ∑ i : Fin (n + 1), (u i) ^ 2 = x - 1 := by
          rw [Fin.sum_univ_succ]
          have hsq_ite : ∀ j : Fin n, (u j.succ) ^ 2 = if j.1 = 0 then AZ ^ 2 else BZ ^ 2 := by
            intro j; dsimp [u]; split_ifs <;> rfl
          simp_rw [hsq_ite]
          change b ^ 2 + ∑ j : Fin n, (if j.1 = 0 then AZ ^ 2 else BZ ^ 2) = x - 1
          rw [htail_const, hx_from_tZ]
          dsimp [AZ, BZ]
          field_simp
          ring
        have hu_sum3_ident : 3 * b * x + (1 - b) ^ 3 * (aphCapNum n tZ / (n : ℝ) ^ 2) =
            3 * x - 2 + 2 * (∑ i : Fin (n + 1), (u i) ^ 3) := by
          rw [Fin.sum_univ_succ]
          have hcube_ite : ∀ j : Fin n, (u j.succ) ^ 3 = if j.1 = 0 then AZ ^ 3 else BZ ^ 3 := by
            intro j; dsimp [u]; split_ifs <;> rfl
          simp_rw [hcube_ite]
          change 3 * b * x + (1 - b) ^ 3 * (aphCapNum n tZ / (n : ℝ) ^ 2) =
            3 * x - 2 + 2 * (b ^ 3 + ∑ j : Fin n, (if j.1 = 0 then AZ ^ 3 else BZ ^ 3))
          rw [htail_const, hx_from_tZ]
          unfold aphCapNum
          dsimp [AZ, BZ]
          field_simp
          ring
        calc
          M₀.m3 = 3 * b * x + Z.m3 := hM3
          _ ≤ 3 * b * x + (1 - b) ^ 3 * (aphCapNum n tZ / (n : ℝ) ^ 2) := by linarith
          _ = 3 * x - 2 + 2 * (∑ i : Fin (n + 1), (u i) ^ 3) := hu_sum3_ident
          _ ≤ aphCapNum (n + 1) (aphStripT (n + 1) x) / ((n + 1 : ℕ) : ℝ) ^ 2 :=
                sum_cubes_cap hN hx_lo u hu_sum1 hu_sum2

/-- Sharp Bobbio–Horváth–Telek compact-strip `APH(n)` third-moment upper bound (`n ≥ 2`,
with or without an initial atom at zero): for every `P : PHRep n` with `IsAcyclic P.T`,
`0 < P.m1`, and `P.m2 / P.m1 ^ 2 ≤ n / (n - 1)`,
`P.m3 / P.m1 ^ 3 ≤ N_n(t) / n^2` where `t = √(1 + n (P.m2 / P.m1 ^ 2 - 2) / (n - 1))`. -/
theorem aph_compact_strip_upper_bound {n : ℕ} (hn : 2 ≤ n) (P : PHRep n)
    (hacyc : IsAcyclic P.T) (hm1 : 0 < P.m1)
    (hx_upper : P.m2 / P.m1 ^ 2 ≤ (n : ℝ) / ((n : ℝ) - 1)) :
    P.m3 / P.m1 ^ 3 ≤ aphCapNum n (aphStripT n (P.m2 / P.m1 ^ 2)) / (n : ℝ) ^ 2 := by
  obtain ⟨M, _, hM1, hM2, hM3⟩ := aph_to_subsetMixture P hacyc
  rw [← hM1, ← hM2, ← hM3]
  rw [← hM1] at hm1
  rw [← hM1, ← hM2] at hx_upper
  exact subsetMixture_compact_strip_bound n hn M hm1 hx_upper

/-- Concrete `APH(3)` raw third-moment cap at `(m₁, m₂) = (4, 24)` (with or without atom at zero):
every 3-phase acyclic PH representation matching `(4, 24)` satisfies `m₃ ≤ 1792 / 9`. -/
theorem aph3_cap_at_4_24 (P : PHRep 3) (hacyc : IsAcyclic P.T)
    (hm1 : P.m1 = 4) (hm2 : P.m2 = 24) :
    P.m3 ≤ 1792 / 9 := by
  have hm1_pos : 0 < P.m1 := by rw [hm1]; norm_num
  have hx_eq : P.m2 / P.m1 ^ 2 = (3 / 2 : ℝ) := by rw [hm1, hm2]; norm_num
  have hx_upper : P.m2 / P.m1 ^ 2 ≤ ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) := by
    rw [hx_eq]; norm_num
  have hbound := aph_compact_strip_upper_bound (by decide : 2 ≤ 3) P hacyc hm1_pos hx_upper
  rw [hx_eq, hm1] at hbound
  have ht_half : aphStripT 3 (3 / 2 : ℝ) = 1 / 2 := by
    unfold aphStripT
    have : (1 + ((3 : ℕ) : ℝ) * ((3 / 2 : ℝ) - 2) / (((3 : ℕ) : ℝ) - 1)) = (1 / 2 : ℝ) ^ 2 := by
      norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  rw [ht_half] at hbound
  unfold aphCapNum at hbound
  norm_num at hbound
  linarith

/-! ### `(n + 1)`-Phase Atom-Free Boundary Obstruction (`r = c_n`, `x ≥ (n + 5) / (n + 2)`) -/

/-- Exact `(n + 1)`-phase atom-free lower bound on the `r = c_n` boundary above the crossover
`x_* = (n + 5) / (n + 2)`: for every `n ≥ 1` and every atom-free acyclic `P : PHRep (n + 1)`
whose normalized second moment `x = P.m2 / P.m1 ^ 2` satisfies `x > (n + 1) / n` and
`x ≥ (n + 5) / (n + 2)`, we have strictly `P.m1 * P.m3 > ((n + 2) / (n + 1)) * P.m2 ^ 2`. -/
theorem atomFree_aph_succ_boundary_obstruction {n : ℕ} (hn : 1 ≤ n)
    (P : PHRep (n + 1)) (haf : P.IsAtomFree) (hacyc : IsAcyclic P.T)
    (hx_gt_b : ((n + 1 : ℝ) / n) < P.m2 / P.m1 ^ 2)
    (hx_ge_star : ((n + 5 : ℝ) / (n + 2)) ≤ P.m2 / P.m1 ^ 2) :
    ((n + 2 : ℝ) / (n + 1)) * P.m2 ^ 2 < P.m1 * P.m3 := by
  have hm1_pos : 0 < P.m1 := P.atomFree_m1_pos haf
  have hm1_ne : P.m1 ≠ 0 := ne_of_gt hm1_pos
  obtain ⟨Mraw, hMraw_w0, hMraw1, hMraw2, hMraw3⟩ := aph_to_subsetMixture P hacyc
  have hMraw_af : Mraw.IsAtomFree := by
    unfold SubsetMixture.IsAtomFree
    rw [hMraw_w0, haf, sub_self]
  have hMraw1_pos : 0 < Mraw.m1 := by rwa [hMraw1]
  let M : SubsetMixture (n + 1) := Mraw.scale (P.m1)⁻¹ (inv_pos.mpr hm1_pos)
  have hM_af : M.IsAtomFree := by
    unfold SubsetMixture.IsAtomFree
    rw [Mraw.scale_w_empty]
    exact hMraw_af
  obtain ⟨hs1, hs2, hs3⟩ := Mraw.scale_moments (P.m1)⁻¹ (inv_pos.mpr hm1_pos)
  have hM1 : M.m1 = 1 := by rw [hs1, hMraw1]; exact inv_mul_cancel₀ hm1_ne
  let x : ℝ := P.m2 / P.m1 ^ 2
  have hM2 : M.m2 = x := by rw [hs2, hMraw2]; dsimp [x]; field_simp
  have hM3 : M.m3 = P.m3 / P.m1 ^ 3 := by rw [hs3, hMraw3]; field_simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  let cn : ℝ := ((n : ℝ) + 2) / ((n : ℝ) + 1)
  have hcn_pos : 0 < cn := div_pos hn2_pos hn1_pos
  have hx_pos : 0 < x := lt_of_lt_of_le (div_pos hn1_pos hn_pos) (le_of_lt hx_gt_b)
  suffices hstrict : cn * x ^ 2 < M.m3 by
    rw [hM3] at hstrict
    dsimp [x, cn] at hstrict
    have hpow4 : 0 < P.m1 ^ 4 := pow_pos hm1_pos 4
    have hmul := mul_lt_mul_of_pos_left hstrict hpow4
    have hcl : P.m1 ^ 4 * ((((n : ℝ) + 2) / ((n : ℝ) + 1)) * (P.m2 / P.m1 ^ 2) ^ 2) =
        (((n : ℝ) + 2) / ((n : ℝ) + 1)) * P.m2 ^ 2 := by field_simp
    have hcr : P.m1 ^ 4 * (P.m3 / P.m1 ^ 3) = P.m1 * P.m3 := by field_simp
    rwa [hcl, hcr] at hmul
  rcases subsetMixture_extract_min M hM_af hM1 with ⟨hm2_2, hm3_6⟩ |
      ⟨b, Z, hb_pos, hb_lt1, hZ1, hZ2, hM3_Z⟩
  · have hx2 : x = 2 := hM2.symm.trans hm2_2
    have hn_gt1 : (1 : ℝ) < n := by
      apply Nat.one_lt_cast.mpr
      by_contra hle1
      have hn_eq1 : n = 1 := by omega
      subst hn_eq1
      have hgt2 : (2 : ℝ) < x := by dsimp [x]; norm_num at hx_gt_b; exact hx_gt_b
      linarith
    rw [hx2, hm3_6]
    dsimp [cn]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hn1_pos]
    linarith
  · rw [hM2] at hZ2 hM3_Z
    have h1b_pos : 0 < 1 - b := by linarith
    have hZ_rat := subsetMixture_ratio_bound Z
    rw [hZ1, hZ2] at hZ_rat
    change cn * (x - 2 * b) ^ 2 ≤ (1 - b) * Z.m3 at hZ_rat
    let xstar : ℝ := ((n : ℝ) + 5) / ((n : ℝ) + 2)
    have hx_ge : xstar ≤ x := hx_ge_star
    have hid : (1 - b) * (3 * b * x - cn * x ^ 2) + cn * (x - 2 * b) ^ 2 =
        b * ((1 - b) * x * cn * (x - xstar) + b * cn * (x - 2) ^ 2) := by
      dsimp [cn, xstar]
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := ne_of_gt hn1_pos
      have hn2_ne : (n : ℝ) + 2 ≠ 0 := ne_of_gt hn2_pos
      field_simp
      ring
    have hlb : b * ((1 - b) * x * cn * (x - xstar) + b * cn * (x - 2) ^ 2) ≤
        (1 - b) * (M.m3 - cn * x ^ 2) := by
      have : (1 - b) * (M.m3 - cn * x ^ 2) =
          (1 - b) * (3 * b * x - cn * x ^ 2) + (1 - b) * Z.m3 := by
        rw [hM3_Z]; ring
      linarith
    have hterm1_nonneg : 0 ≤ (1 - b) * x * cn * (x - xstar) :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt h1b_pos) (le_of_lt hx_pos)) (le_of_lt hcn_pos))
        (sub_nonneg.mpr hx_ge)
    have hterm2_nonneg : 0 ≤ b * cn * (x - 2) ^ 2 :=
      mul_nonneg (mul_nonneg (le_of_lt hb_pos) (le_of_lt hcn_pos)) (sq_nonneg _)
    have hsum_pos : 0 < (1 - b) * x * cn * (x - xstar) + b * cn * (x - 2) ^ 2 := by
      by_cases hx2 : x = 2
      · -- At `x = 2`, `n = 1` is excluded by `x > (n + 1) / n`, so `n ≥ 2` and `xstar < 2`!
        have hn_gt1 : (1 : ℝ) < n := by
          apply Nat.one_lt_cast.mpr
          by_contra hle1
          have hn_eq1 : n = 1 := by omega
          subst hn_eq1
          have hgt2 : (2 : ℝ) < x := by dsimp [x]; norm_num at hx_gt_b; exact hx_gt_b
          linarith
        have hx_gt_star : xstar < x := by
          rw [hx2]
          dsimp [xstar]
          rw [div_lt_iff₀ hn2_pos]
          linarith
        have ht1_pos : 0 < (1 - b) * x * cn * (x - xstar) :=
          mul_pos (mul_pos (mul_pos h1b_pos hx_pos) hcn_pos) (sub_pos.mpr hx_gt_star)
        linarith
      · have hsq_pos : 0 < (x - 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx2)
        have ht2_pos : 0 < b * cn * (x - 2) ^ 2 := mul_pos (mul_pos hb_pos hcn_pos) hsq_pos
        linarith
    have hprod_pos : 0 < (1 - b) * (M.m3 - cn * x ^ 2) :=
      lt_of_lt_of_le (mul_pos hb_pos hsum_pos) hlb
    have hdiff_pos : 0 < M.m3 - cn * x ^ 2 := pos_of_mul_pos_right hprod_pos (le_of_lt h1b_pos)
    linarith

end TruthMines.CyclicPhaseMomentMatching
