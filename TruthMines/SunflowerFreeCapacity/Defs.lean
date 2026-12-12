import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset

/-!
# Erdős–Szemerédi 3-Sunflower-Free Capacity: Core Definitions

Formalizes 3-sunflowers (3-petal `Δ`-systems), 3-sunflower-free set families,
Sperner antichains, the finite extremal function `maxSunflowerFreeSize n` (`f(n)`),
its uniform layer counterpart `maxUniformSunflowerFreeSize n` (`g(n)`), and the
asymptotic Erdős–Szemerédi 3-sunflower-free capacity `sunflowerFreeCapacity3`.
-/

set_option autoImplicit false

namespace TruthMines.SunflowerFreeCapacity

/-- Three finite sets `A, B, C` form a 3-sunflower (3-petal `Δ`-system) when they are
pairwise distinct and all three pairwise intersections coincide. -/
def Is3Sunflower {α : Type*} [DecidableEq α] (A B C : Finset α) : Prop :=
  A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ A ∩ B = A ∩ C ∧ A ∩ C = B ∩ C

instance {α : Type*} [DecidableEq α] (A B C : Finset α) : Decidable (Is3Sunflower A B C) := by
  unfold Is3Sunflower; infer_instance

/-- A finite family of finite sets is 3-sunflower-free if no three members form a 3-sunflower. -/
def Is3SunflowerFree {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, ∀ C ∈ ℱ, ¬ Is3Sunflower A B C

instance {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) : Decidable (Is3SunflowerFree ℱ) := by
  unfold Is3SunflowerFree; infer_instance

/-- A finite family of sets is Sperner (an antichain under `⊆`) if no distinct members
are comparable by inclusion. -/
def IsSperner {α : Type*} (ℱ : Finset (Finset α)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ⊆ B → A = B

instance {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) : Decidable (IsSperner ℱ) := by
  unfold IsSperner; infer_instance

/-- Following Deuber–Erdős–Gunderson–Kostochka–Meyer (1997), a set family is valid
when it is both Sperner and 3-sunflower-free. -/
def IsValidFamily {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) : Prop :=
  IsSperner ℱ ∧ Is3SunflowerFree ℱ

instance {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) : Decidable (IsValidFamily ℱ) := by
  unfold IsValidFamily; infer_instance

/-- A set family is `r`-uniform if every member has cardinality `r`. -/
def IsUniform (r : ℕ) {α : Type*} (ℱ : Finset (Finset α)) : Prop :=
  ∀ ⦃A : Finset α⦄, A ∈ ℱ → A.card = r

lemma is3SunflowerFree_subset {α : Type*} [DecidableEq α] {ℱ 𝒢 : Finset (Finset α)}
    (hsub : ℱ ⊆ 𝒢) (h : Is3SunflowerFree 𝒢) : Is3SunflowerFree ℱ :=
  fun A hA B hB C hC => h A (hsub hA) B (hsub hB) C (hsub hC)

/-- Pushforward of a set family along an injection `e : α ↪ β`. -/
def mapFamily {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (ℱ : Finset (Finset α)) : Finset (Finset β) :=
  ℱ.image (fun A => A.map e)

lemma mapFamily_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (ℱ : Finset (Finset α)) :
    (mapFamily e ℱ).card = ℱ.card := by
  apply Finset.card_image_of_injective
  intro A B hAB
  dsimp at hAB
  ext x
  have h1 : e x ∈ A.map e ↔ e x ∈ B.map e := by rw [hAB]
  simpa using h1

lemma mapFamily_is3SunflowerFree {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) {ℱ : Finset (Finset α)} (h : Is3SunflowerFree ℱ) :
    Is3SunflowerFree (mapFamily e ℱ) := by
  intro A' hA' B' hB' C' hC' hSF
  rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
  rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
  rcases Finset.mem_image.mp hC' with ⟨C, hC, rfl⟩
  rcases hSF with ⟨hab, hac, hbc, hi1, hi2⟩
  apply h A hA B hB C hC
  refine ⟨fun h0 => hab (by rw [h0]), fun h0 => hac (by rw [h0]), fun h0 => hbc (by rw [h0]), ?_, ?_⟩
  · ext x
    have hx : e x ∈ A.map e ∩ B.map e ↔ e x ∈ A.map e ∩ C.map e := by rw [hi1]
    simpa [Finset.mem_inter] using hx
  · ext x
    have hx : e x ∈ A.map e ∩ C.map e ↔ e x ∈ B.map e ∩ C.map e := by rw [hi2]
    simpa [Finset.mem_inter] using hx

lemma mapFamily_isUniform {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) {r : ℕ} {ℱ : Finset (Finset α)} (h : IsUniform r ℱ) :
    IsUniform r (mapFamily e ℱ) := by
  intro A' hA'
  rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
  simpa using h hA

/-- Maximum size `f(n)` of a 3-sunflower-free family of subsets of `Fin n`. -/
def maxSunflowerFreeSize (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Finset (Fin n)))).filter Is3SunflowerFree).sup Finset.card

/-- Maximum size `g(n) = max_{0 ≤ r ≤ n} f_r(n)` of a uniform 3-sunflower-free family on `Fin n`. -/
def maxUniformSunflowerFreeSize (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).sup fun r =>
    ((Finset.univ : Finset (Finset (Finset (Fin n)))).filter
      (fun ℱ => Is3SunflowerFree ℱ ∧ ∀ A ∈ ℱ, A.card = r)).sup Finset.card)

lemma le_maxSunflowerFreeSize {n : ℕ} (ℱ : Finset (Finset (Fin n)))
    (h : Is3SunflowerFree ℱ) : ℱ.card ≤ maxSunflowerFreeSize n := by
  apply Finset.le_sup (f := Finset.card)
  simp [h]

lemma le_maxUniformSunflowerFreeSize {n r : ℕ} (hr : r ≤ n)
    (ℱ : Finset (Finset (Fin n))) (hSF : Is3SunflowerFree ℱ) (hU : IsUniform r ℱ) :
    ℱ.card ≤ maxUniformSunflowerFreeSize n := by
  unfold maxUniformSunflowerFreeSize
  refine le_trans ?_ (Finset.le_sup (f := fun r =>
    ((Finset.univ : Finset (Finset (Finset (Fin n)))).filter
      (fun ℱ => Is3SunflowerFree ℱ ∧ ∀ A ∈ ℱ, A.card = r)).sup Finset.card)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
  apply Finset.le_sup (f := Finset.card)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSF, fun A hA => hU hA⟩

lemma empty_singleton_is3SunflowerFree (n : ℕ) :
    Is3SunflowerFree ({(∅ : Finset (Fin n))} : Finset (Finset (Fin n))) := by
  intro A hA B hB C hC hSF
  simp only [Finset.mem_singleton] at hA hB hC
  exact hSF.1 (hA.trans hB.symm)

lemma maxUniformSunflowerFreeSize_pos (n : ℕ) : 1 ≤ maxUniformSunflowerFreeSize n := by
  have h := le_maxUniformSunflowerFreeSize (Nat.zero_le n)
    ({(∅ : Finset (Fin n))} : Finset (Finset (Fin n)))
    (empty_singleton_is3SunflowerFree n)
    (by intro A hA; simp only [Finset.mem_singleton] at hA; simp [hA])
  simpa using h

lemma maxSunflowerFreeSize_pos (n : ℕ) : 1 ≤ maxSunflowerFreeSize n := by
  have h := le_maxSunflowerFreeSize ({(∅ : Finset (Fin n))} : Finset (Finset (Fin n)))
    (empty_singleton_is3SunflowerFree n)
  simpa using h

lemma maxSunflowerFreeSize_le_two_pow (n : ℕ) : maxSunflowerFreeSize n ≤ 2 ^ n := by
  unfold maxSunflowerFreeSize
  apply Finset.sup_le
  intro ℱ _
  calc ℱ.card ≤ (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_le_univ ℱ
    _ = 2 ^ n := by simp

lemma maxUniform_le_maxSunflowerFreeSize (n : ℕ) :
    maxUniformSunflowerFreeSize n ≤ maxSunflowerFreeSize n := by
  unfold maxUniformSunflowerFreeSize
  apply Finset.sup_le
  intro r _
  apply Finset.sup_le
  intro ℱ hℱ
  exact le_maxSunflowerFreeSize ℱ (Finset.mem_filter.mp hℱ).2.1

lemma maxSunflowerFreeSize_le_mul_uniform (n : ℕ) :
    maxSunflowerFreeSize n ≤ (n + 1) * maxUniformSunflowerFreeSize n := by
  unfold maxSunflowerFreeSize
  apply Finset.sup_le
  intro ℱ hℱ
  have hSF : Is3SunflowerFree ℱ := (Finset.mem_filter.mp hℱ).2
  have hcov : ℱ = (Finset.range (n + 1)).biUnion (fun r => ℱ.filter (fun A => A.card = r)) := by
    ext A
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hA
      refine ⟨A.card, Nat.lt_succ_of_le ?_, hA, rfl⟩
      simpa using Finset.card_le_univ A
    · rintro ⟨_, _, hA, _⟩
      exact hA
  calc ℱ.card
      = ((Finset.range (n + 1)).biUnion (fun r => ℱ.filter (fun A => A.card = r))).card := by
          rw [← hcov]
    _ ≤ ∑ r ∈ Finset.range (n + 1), (ℱ.filter (fun A => A.card = r)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ Finset.range (n + 1), maxUniformSunflowerFreeSize n := by
          apply Finset.sum_le_sum
          intro r hr
          apply le_maxUniformSunflowerFreeSize (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
          · exact is3SunflowerFree_subset (Finset.filter_subset _ _) hSF
          · intro A hA
            exact (Finset.mem_filter.mp hA).2
    _ = (n + 1) * maxUniformSunflowerFreeSize n := by simp

lemma maxUniformSunflowerFreeSize_mono {m n : ℕ} (hmn : m ≤ n) :
    maxUniformSunflowerFreeSize m ≤ maxUniformSunflowerFreeSize n := by
  unfold maxUniformSunflowerFreeSize
  apply Finset.sup_le
  intro r hr
  apply Finset.sup_le
  intro ℱ hℱ
  rcases Finset.mem_filter.mp hℱ with ⟨_, hSF, hU⟩
  have hr_m : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hcard := mapFamily_card (Fin.castLEEmb hmn) ℱ
  rw [← hcard]
  exact le_maxUniformSunflowerFreeSize (le_trans hr_m hmn)
    (mapFamily (Fin.castLEEmb hmn) ℱ)
    (mapFamily_is3SunflowerFree (Fin.castLEEmb hmn) hSF)
    (mapFamily_isUniform (Fin.castLEEmb hmn) (fun A hA => hU A hA))

/-- Finite-`n` exponential growth rate `f(n)^{1/n}` of 3-sunflower-free families. -/
noncomputable def sunflowerFreeRate (n : ℕ) : ℝ :=
  (maxSunflowerFreeSize n : ℝ) ^ ((1 : ℝ) / (n : ℝ))

/-- The Erdős–Szemerédi 3-sunflower-free capacity `μ₃^S = lim_{n → ∞} f(n)^{1/n}`,
defined unconditionally via `Filter.limsup` and proved in `ChainTransferBound.lean`
to be the true limit (`Tendsto sunflowerFreeRate atTop (nhds sunflowerFreeCapacity3)`). -/
noncomputable def sunflowerFreeCapacity3 : ℝ :=
  Filter.limsup sunflowerFreeRate Filter.atTop

end TruthMines.SunflowerFreeCapacity
