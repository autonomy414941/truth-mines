import TruthMines.SunflowerFreeCapacity.Defs
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Disjoint Tensor Products and DEGKM Opposite-Port Gluing

Proves supermultiplicativity of uniform 3-sunflower-free families via disjoint
sum-products and formalizes Lemma 4.4 of Deuber–Erdős–Gunderson–Kostochka–Meyer
(*J. Combin. Theory Ser. A* 79 (1997), 118–132): opposite-port gluing of any two
valid (Sperner, 3-sunflower-free) families preserves validity and has exact
port-stratified cardinality.
-/

set_option autoImplicit false

namespace TruthMines.SunflowerFreeCapacity

lemma isUniform_isSperner {α : Type*} {r : ℕ} {ℱ : Finset (Finset α)}
    (hU : IsUniform r ℱ) : IsSperner ℱ := by
  intro A hA B hB hsub
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hU hA, hU hB])

lemma mapFamily_isSperner {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) {ℱ : Finset (Finset α)} (h : IsSperner ℱ) :
    IsSperner (mapFamily e ℱ) := by
  intro A' hA' B' hB' hsub
  rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
  rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
  congr 1
  apply h A hA B hB
  intro x hx
  have hx' : e x ∈ B.map e := hsub (Finset.mem_map_of_mem e hx)
  simpa using hx'

lemma mapFamily_isValid {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) {ℱ : Finset (Finset α)} (h : IsValidFamily ℱ) :
    IsValidFamily (mapFamily e ℱ) :=
  ⟨mapFamily_isSperner e h.1, mapFamily_is3SunflowerFree e h.2⟩

/-- Disjoint union of `A : Finset α` and `B : Finset β` inside `α ⊕ β`. -/
def sumLift {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) : Finset (α ⊕ β) :=
  A.map Function.Embedding.inl ∪ B.map Function.Embedding.inr

@[simp]
lemma inl_mem_sumLift {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (x : α) :
    Sum.inl x ∈ sumLift A B ↔ x ∈ A := by
  simp [sumLift]

@[simp]
lemma inr_mem_sumLift {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (y : β) :
    Sum.inr y ∈ sumLift A B ↔ y ∈ B := by
  simp [sumLift]

lemma sumLift_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A₁ A₂ : Finset α} {B₁ B₂ : Finset β} :
    sumLift A₁ B₁ = sumLift A₂ B₂ ↔ A₁ = A₂ ∧ B₁ = B₂ := by
  constructor
  · intro h
    constructor
    · ext x
      have hx : Sum.inl x ∈ sumLift A₁ B₁ ↔ Sum.inl x ∈ sumLift A₂ B₂ := by rw [h]
      simpa using hx
    · ext y
      have hy : Sum.inr y ∈ sumLift A₁ B₁ ↔ Sum.inr y ∈ sumLift A₂ B₂ := by rw [h]
      simpa using hy
  · rintro ⟨rfl, rfl⟩; rfl

lemma sumLift_subset {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A₁ A₂ : Finset α} {B₁ B₂ : Finset β} :
    sumLift A₁ B₁ ⊆ sumLift A₂ B₂ ↔ A₁ ⊆ A₂ ∧ B₁ ⊆ B₂ := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · exact (inl_mem_sumLift A₂ B₂ x).mp (h ((inl_mem_sumLift A₁ B₁ x).mpr hx))
    · exact (inr_mem_sumLift A₂ B₂ y).mp (h ((inr_mem_sumLift A₁ B₁ y).mpr hy))
  · rintro ⟨hA, hB⟩ z hz
    cases z with
    | inl x => exact (inl_mem_sumLift A₂ B₂ x).mpr (hA ((inl_mem_sumLift A₁ B₁ x).mp hz))
    | inr y => exact (inr_mem_sumLift A₂ B₂ y).mpr (hB ((inr_mem_sumLift A₁ B₁ y).mp hz))

lemma sumLift_inter {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A₁ A₂ : Finset α) (B₁ B₂ : Finset β) :
    sumLift A₁ B₁ ∩ sumLift A₂ B₂ = sumLift (A₁ ∩ A₂) (B₁ ∩ B₂) := by
  ext z
  cases z <;> simp

lemma sumLift_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) :
    (sumLift A B).card = A.card + B.card := by
  unfold sumLift
  rw [Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_map.mp hz1 with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hz2 with ⟨b, _, hb⟩
    cases hb

/-- Product family `{A ⊔ B : A ∈ ℱ, B ∈ 𝒢}` on the disjoint sum `α ⊕ β`. -/
def prodSum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (ℱ : Finset (Finset α)) (𝒢 : Finset (Finset β)) : Finset (Finset (α ⊕ β)) :=
  (ℱ ×ˢ 𝒢).image (fun p => sumLift p.1 p.2)

lemma mem_prodSum {α β : Type*} [DecidableEq α] [DecidableEq β]
    {ℱ : Finset (Finset α)} {𝒢 : Finset (Finset β)} {S : Finset (α ⊕ β)} :
    S ∈ prodSum ℱ 𝒢 ↔ ∃ A ∈ ℱ, ∃ B ∈ 𝒢, sumLift A B = S := by
  simp only [prodSum, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨A, B, ⟨hA, hB⟩, hS⟩; exact ⟨A, hA, B, hB, hS⟩
  · rintro ⟨A, hA, B, hB, hS⟩; exact ⟨A, B, ⟨hA, hB⟩, hS⟩

lemma prodSum_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (ℱ : Finset (Finset α)) (𝒢 : Finset (Finset β)) :
    (prodSum ℱ 𝒢).card = ℱ.card * 𝒢.card := by
  unfold prodSum
  rw [Finset.card_image_of_injective, Finset.card_product]
  intro p₁ p₂ hp
  dsimp at hp
  rcases sumLift_inj.mp hp with ⟨h1, h2⟩
  exact Prod.ext h1 h2

lemma prodSum_isUniform {α β : Type*} [DecidableEq α] [DecidableEq β]
    {r s : ℕ} {ℱ : Finset (Finset α)} {𝒢 : Finset (Finset β)}
    (hℱ : IsUniform r ℱ) (h𝒢 : IsUniform s 𝒢) :
    IsUniform (r + s) (prodSum ℱ 𝒢) := by
  intro S hS
  rcases mem_prodSum.mp hS with ⟨A, hA, B, hB, rfl⟩
  rw [sumLift_card, hℱ hA, h𝒢 hB]

lemma sperner_eq_of_inter_eq {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hSp : IsSperner ℱ)
    {A₁ A₂ A₃ : Finset α} (h₁ : A₁ ∈ ℱ) (h₂ : A₂ ∈ ℱ) (h₃ : A₃ ∈ ℱ)
    (hi12 : A₁ ∩ A₂ = A₁ ∩ A₃) (heq12 : A₁ = A₂) :
    A₁ = A₃ := by
  subst heq12
  have hsub : A₁ ⊆ A₃ := by
    have hself : A₁ ∩ A₁ = A₁ := Finset.inter_self A₁
    rw [hself] at hi12
    intro x hx
    rw [hi12] at hx
    exact (Finset.mem_inter.mp hx).2
  exact hSp A₁ h₁ A₃ h₃ hsub

lemma prodSum_isValid {α β : Type*} [DecidableEq α] [DecidableEq β]
    {ℱ : Finset (Finset α)} {𝒢 : Finset (Finset β)}
    (hℱ : IsValidFamily ℱ) (h𝒢 : IsValidFamily 𝒢) :
    IsValidFamily (prodSum ℱ 𝒢) := by
  constructor
  · intro S₁ hS₁ S₂ hS₂ hsub
    rcases mem_prodSum.mp hS₁ with ⟨A₁, hA₁, B₁, hB₁, rfl⟩
    rcases mem_prodSum.mp hS₂ with ⟨A₂, hA₂, B₂, hB₂, rfl⟩
    rcases sumLift_subset.mp hsub with ⟨hsubA, hsubB⟩
    rw [hℱ.1 A₁ hA₁ A₂ hA₂ hsubA, h𝒢.1 B₁ hB₁ B₂ hB₂ hsubB]
  · intro S₁ hS₁ S₂ hS₂ S₃ hS₃ hSF
    rcases mem_prodSum.mp hS₁ with ⟨A₁, hA₁, B₁, hB₁, rfl⟩
    rcases mem_prodSum.mp hS₂ with ⟨A₂, hA₂, B₂, hB₂, rfl⟩
    rcases mem_prodSum.mp hS₃ with ⟨A₃, hA₃, B₃, hB₃, rfl⟩
    rcases hSF with ⟨h12, h13, h23, hi1, hi2⟩
    simp only [sumLift_inter] at hi1 hi2
    rcases sumLift_inj.mp hi1 with ⟨hAi1, hBi1⟩
    rcases sumLift_inj.mp hi2 with ⟨hAi2, hBi2⟩
    by_cases hA_dist : A₁ ≠ A₂ ∧ A₁ ≠ A₃ ∧ A₂ ≠ A₃
    · exact hℱ.2 A₁ hA₁ A₂ hA₂ A₃ hA₃ ⟨hA_dist.1, hA_dist.2.1, hA_dist.2.2, hAi1, hAi2⟩
    · have hA_all : A₁ = A₂ ∧ A₂ = A₃ := by
        by_cases h1 : A₁ = A₂
        · have h2 : A₁ = A₃ := sperner_eq_of_inter_eq hℱ.1 hA₁ hA₂ hA₃ hAi1 h1
          exact ⟨h1, h1.symm.trans h2⟩
        · by_cases h2 : A₁ = A₃
          · have h1' : A₁ = A₂ :=
              sperner_eq_of_inter_eq hℱ.1 hA₁ hA₃ hA₂ hAi1.symm h2
            exact absurd h1' h1
          · have h3 : A₂ = A₃ := by
              by_contra h3
              exact hA_dist ⟨h1, h2, h3⟩
            have h23_1 : A₂ ∩ A₃ = A₂ ∩ A₁ := by
              rw [← hAi2, Finset.inter_comm A₁ A₃, Finset.inter_comm A₂ A₁, hAi1,
                Finset.inter_comm A₁ A₃]
            have h21 : A₂ = A₁ := sperner_eq_of_inter_eq hℱ.1 hA₂ hA₃ hA₁ h23_1 h3
            exact absurd h21.symm h1
      have hB_dist : B₁ ≠ B₂ ∧ B₁ ≠ B₃ ∧ B₂ ≠ B₃ := by
        refine ⟨fun h => h12 (by rw [hA_all.1, h]),
          fun h => h13 (by rw [hA_all.1.trans hA_all.2, h]),
          fun h => h23 (by rw [hA_all.2, h])⟩
      exact h𝒢.2 B₁ hB₁ B₂ hB₂ B₃ hB₃ ⟨hB_dist.1, hB_dist.2.1, hB_dist.2.2, hBi1, hBi2⟩

private lemma sup_mul_le_of_forall {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) (c k : ℕ) (h : ∀ x ∈ s, f x * c ≤ k) :
    s.sup f * c ≤ k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    simp only [Finset.sup_insert]
    rcases le_total (f a) (s.sup f) with hle | hle
    · rw [sup_eq_right.mpr hle]
      exact ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    · rw [sup_eq_left.mpr hle]
      exact h a (Finset.mem_insert_self a s)

private lemma mul_sup_le_of_forall {α : Type*} [DecidableEq α]
    (c : ℕ) (s : Finset α) (f : α → ℕ) (k : ℕ) (h : ∀ x ∈ s, c * f x ≤ k) :
    c * s.sup f ≤ k := by
  rw [Nat.mul_comm]
  exact sup_mul_le_of_forall s f c k (fun x hx => by rw [Nat.mul_comm]; exact h x hx)

theorem maxUniformSunflowerFreeSize_supermul (m n : ℕ) :
    maxUniformSunflowerFreeSize m * maxUniformSunflowerFreeSize n ≤
      maxUniformSunflowerFreeSize (m + n) := by
  unfold maxUniformSunflowerFreeSize
  apply sup_mul_le_of_forall
  intro r hr
  apply sup_mul_le_of_forall
  intro ℱ hℱ
  apply mul_sup_le_of_forall
  intro s hs
  apply mul_sup_le_of_forall
  intro 𝒢 h𝒢
  rcases Finset.mem_filter.mp hℱ with ⟨_, hSF₁, hU₁⟩
  rcases Finset.mem_filter.mp h𝒢 with ⟨_, hSF₂, hU₂⟩
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  let e : Fin m ⊕ Fin n ↪ Fin (m + n) := finSumFinEquiv.toEmbedding
  let ℋ := mapFamily e (prodSum ℱ 𝒢)
  have hcard : ℋ.card = ℱ.card * 𝒢.card := by
    rw [mapFamily_card, prodSum_card]
  rw [← hcard]
  have hUℱ : IsUniform r ℱ := fun A hA => hU₁ A hA
  have hU𝒢 : IsUniform s 𝒢 := fun B hB => hU₂ B hB
  have hValid := prodSum_isValid ⟨isUniform_isSperner hUℱ, hSF₁⟩ ⟨isUniform_isSperner hU𝒢, hSF₂⟩
  exact le_maxUniformSunflowerFreeSize (Nat.add_le_add hrm hsn) ℋ
    (mapFamily_is3SunflowerFree e hValid.2)
    (mapFamily_isUniform e (prodSum_isUniform hUℱ hU𝒢))

/-! ## DEGKM Opposite-Port Gluing (Deuber–Erdős–Gunderson–Kostochka–Meyer 1997, Lemma 4.4) -/

/-- Restriction of `A : Finset α` to `{x : α // x ≠ a}`. -/
def restrictNe {α : Type*} [Fintype α] [DecidableEq α] (a : α) (A : Finset α) :
    Finset {x : α // x ≠ a} :=
  Finset.univ.filter (fun x => x.1 ∈ A)

@[simp]
lemma mem_restrictNe {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (A : Finset α) (x : {x : α // x ≠ a}) :
    x ∈ restrictNe a A ↔ x.1 ∈ A := by
  simp [restrictNe]

lemma restrictNe_inter {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (A B : Finset α) :
    restrictNe a (A ∩ B) = restrictNe a A ∩ restrictNe a B := by
  ext x; simp

lemma restrictNe_inj_of_iff {α : Type*} [Fintype α] [DecidableEq α]
    {a : α} {A B : Finset α} (ha : a ∈ A ↔ a ∈ B)
    (h : restrictNe a A = restrictNe a B) : A = B := by
  ext x
  by_cases hx : x = a
  · subst hx; exact ha
  · have hmem : (⟨x, hx⟩ : {y : α // y ≠ a}) ∈ restrictNe a A ↔
        (⟨x, hx⟩ : {y : α // y ≠ a}) ∈ restrictNe a B := by rw [h]
    simpa using hmem

/-- Members of `𝒜` avoiding port `a`, restricted to `{x : α // x ≠ a}`. -/
def port0 {α : Type*} [Fintype α] [DecidableEq α]
    (𝒜 : Finset (Finset α)) (a : α) : Finset (Finset {x : α // x ≠ a}) :=
  (𝒜.filter (fun A => a ∉ A)).image (restrictNe a)

/-- Members of `𝒜` containing port `a`, with `a` deleted. -/
def port1 {α : Type*} [Fintype α] [DecidableEq α]
    (𝒜 : Finset (Finset α)) (a : α) : Finset (Finset {x : α // x ≠ a}) :=
  (𝒜.filter (fun A => a ∈ A)).image (restrictNe a)

lemma port0_card {α : Type*} [Fintype α] [DecidableEq α]
    (𝒜 : Finset (Finset α)) (a : α) :
    (port0 𝒜 a).card = (𝒜.filter (fun A => a ∉ A)).card := by
  unfold port0
  apply Finset.card_image_of_injOn
  intro A hA B hB hEq
  have haA : a ∉ A := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
  have haB : a ∉ B := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
  exact restrictNe_inj_of_iff ⟨fun h => absurd h haA, fun h => absurd h haB⟩ hEq

lemma port1_card {α : Type*} [Fintype α] [DecidableEq α]
    (𝒜 : Finset (Finset α)) (a : α) :
    (port1 𝒜 a).card = (𝒜.filter (fun A => a ∈ A)).card := by
  unfold port1
  apply Finset.card_image_of_injOn
  intro A hA B hB hEq
  have haA : a ∈ A := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
  have haB : a ∈ B := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
  exact restrictNe_inj_of_iff ⟨fun _ => haB, fun _ => haA⟩ hEq

lemma port0_isValid {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 : Finset (Finset α)} (a : α) (h𝒜 : IsValidFamily 𝒜) :
    IsValidFamily (port0 𝒜 a) := by
  constructor
  · intro A' hA' B' hB' hsub
    rcases Finset.mem_image.mp hA' with ⟨A, hAf, rfl⟩
    rcases Finset.mem_image.mp hB' with ⟨B, hBf, rfl⟩
    rcases Finset.mem_filter.mp hAf with ⟨hA, haA⟩
    rcases Finset.mem_filter.mp hBf with ⟨hB, _⟩
    congr 1
    apply h𝒜.1 A hA B hB
    intro x hx
    have hne : x ≠ a := fun h0 => haA (h0 ▸ hx)
    exact (mem_restrictNe a B ⟨x, hne⟩).mp (hsub ((mem_restrictNe a A ⟨x, hne⟩).mpr hx))
  · intro A' hA' B' hB' C' hC' hSF
    rcases Finset.mem_image.mp hA' with ⟨A, hAf, rfl⟩
    rcases Finset.mem_image.mp hB' with ⟨B, hBf, rfl⟩
    rcases Finset.mem_image.mp hC' with ⟨C, hCf, rfl⟩
    rcases Finset.mem_filter.mp hAf with ⟨hA, haA⟩
    rcases Finset.mem_filter.mp hBf with ⟨hB, haB⟩
    rcases Finset.mem_filter.mp hCf with ⟨hC, haC⟩
    rcases hSF with ⟨h12, h13, h23, hi1, hi2⟩
    apply h𝒜.2 A hA B hB C hC
    refine ⟨fun h => h12 (by rw [h]), fun h => h13 (by rw [h]), fun h => h23 (by rw [h]), ?_, ?_⟩
    · apply restrictNe_inj_of_iff (a := a)
      · simp [haA]
      · simpa [restrictNe_inter] using hi1
    · apply restrictNe_inj_of_iff (a := a)
      · simp [haA, haB]
      · simpa [restrictNe_inter] using hi2

lemma port1_isValid {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 : Finset (Finset α)} (a : α) (h𝒜 : IsValidFamily 𝒜) :
    IsValidFamily (port1 𝒜 a) := by
  constructor
  · intro A' hA' B' hB' hsub
    rcases Finset.mem_image.mp hA' with ⟨A, hAf, rfl⟩
    rcases Finset.mem_image.mp hB' with ⟨B, hBf, rfl⟩
    rcases Finset.mem_filter.mp hAf with ⟨hA, haA⟩
    rcases Finset.mem_filter.mp hBf with ⟨hB, haB⟩
    congr 1
    apply h𝒜.1 A hA B hB
    intro x hx
    by_cases hxa : x = a
    · exact hxa ▸ haB
    · exact (mem_restrictNe a B ⟨x, hxa⟩).mp (hsub ((mem_restrictNe a A ⟨x, hxa⟩).mpr hx))
  · intro A' hA' B' hB' C' hC' hSF
    rcases Finset.mem_image.mp hA' with ⟨A, hAf, rfl⟩
    rcases Finset.mem_image.mp hB' with ⟨B, hBf, rfl⟩
    rcases Finset.mem_image.mp hC' with ⟨C, hCf, rfl⟩
    rcases Finset.mem_filter.mp hAf with ⟨hA, haA⟩
    rcases Finset.mem_filter.mp hBf with ⟨hB, haB⟩
    rcases Finset.mem_filter.mp hCf with ⟨hC, haC⟩
    rcases hSF with ⟨h12, h13, h23, hi1, hi2⟩
    apply h𝒜.2 A hA B hB C hC
    refine ⟨fun h => h12 (by rw [h]), fun h => h13 (by rw [h]), fun h => h23 (by rw [h]), ?_, ?_⟩
    · apply restrictNe_inj_of_iff (a := a)
      · simp [haA, haB, haC]
      · simpa [restrictNe_inter] using hi1
    · apply restrictNe_inj_of_iff (a := a)
      · simp [haA, haB, haC]
      · simpa [restrictNe_inter] using hi2

lemma port0_not_subset_port1 {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 : Finset (Finset α)} {a : α} (hSp : IsSperner 𝒜)
    {A₀ A₁ : Finset {x : α // x ≠ a}}
    (h₀ : A₀ ∈ port0 𝒜 a) (h₁ : A₁ ∈ port1 𝒜 a) : ¬ (A₀ ⊆ A₁) := by
  intro hsub
  rcases Finset.mem_image.mp h₀ with ⟨A, hAf, rfl⟩
  rcases Finset.mem_image.mp h₁ with ⟨B, hBf, rfl⟩
  rcases Finset.mem_filter.mp hAf with ⟨hA, haA⟩
  rcases Finset.mem_filter.mp hBf with ⟨hB, haB⟩
  have hAB : A ⊆ B := by
    intro x hx
    have hne : x ≠ a := fun h => haA (h ▸ hx)
    exact (mem_restrictNe a B ⟨x, hne⟩).mp (hsub ((mem_restrictNe a A ⟨x, hne⟩).mpr hx))
  have heq := hSp A hA B hB hAB
  exact haA (heq ▸ haB)

lemma port_two0_one1_false {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 : Finset (Finset α)} {a : α} (h𝒜 : IsValidFamily 𝒜)
    {A₁' A₂' A₃' : Finset {x : α // x ≠ a}}
    (h₁ : A₁' ∈ port0 𝒜 a) (h₂ : A₂' ∈ port0 𝒜 a) (h₃ : A₃' ∈ port1 𝒜 a)
    (hi1 : A₁' ∩ A₂' = A₁' ∩ A₃') (hi2 : A₁' ∩ A₃' = A₂' ∩ A₃') : False := by
  rcases Finset.mem_image.mp h₁ with ⟨A₁, hA₁f, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨A₂, hA₂f, rfl⟩
  rcases Finset.mem_image.mp h₃ with ⟨A₃, hA₃f, rfl⟩
  rcases Finset.mem_filter.mp hA₁f with ⟨hA₁, ha₁⟩
  rcases Finset.mem_filter.mp hA₂f with ⟨hA₂, ha₂⟩
  rcases Finset.mem_filter.mp hA₃f with ⟨hA₃, ha₃⟩
  have hInt1 : A₁ ∩ A₂ = A₁ ∩ A₃ := by
    apply restrictNe_inj_of_iff (a := a)
    · simp [ha₁]
    · simpa [restrictNe_inter] using hi1
  have hInt2 : A₁ ∩ A₃ = A₂ ∩ A₃ := by
    apply restrictNe_inj_of_iff (a := a)
    · simp [ha₁, ha₂]
    · simpa [restrictNe_inter] using hi2
  have h13 : A₁ ≠ A₃ := fun h => ha₁ (h ▸ ha₃)
  have h23 : A₂ ≠ A₃ := fun h => ha₂ (h ▸ ha₃)
  by_cases h12 : A₁ = A₂
  · exact h13 (sperner_eq_of_inter_eq h𝒜.1 hA₁ hA₂ hA₃ hInt1 h12)
  · exact h𝒜.2 A₁ hA₁ A₂ hA₂ A₃ hA₃ ⟨h12, h13, h23, hInt1, hInt2⟩

/-- DEGKM opposite-port gluing `glue(𝒜, a; 𝒞, b)` on `{x : α // x ≠ a} ⊕ {y : β // y ≠ b}`:
pairs sets in `𝒜` containing `a` with sets in `𝒞` avoiding `b`, and sets in `𝒜`
avoiding `a` with sets in `𝒞` containing `b`. -/
def degkmGlue {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (𝒜 : Finset (Finset α)) (a : α) (𝒞 : Finset (Finset β)) (b : β) :
    Finset (Finset ({x : α // x ≠ a} ⊕ {y : β // y ≠ b})) :=
  prodSum (port1 𝒜 a) (port0 𝒞 b) ∪ prodSum (port0 𝒜 a) (port1 𝒞 b)

lemma is3Sunflower_symm12 {α : Type*} [DecidableEq α] {A B C : Finset α}
    (h : Is3Sunflower A B C) : Is3Sunflower B A C := by
  rcases h with ⟨hAB, hAC, hBC, hi1, hi2⟩
  refine ⟨hAB.symm, hBC, hAC, ?_, ?_⟩
  · rw [Finset.inter_comm B A, hi1, hi2]
  · rw [hi2, Finset.inter_comm]

lemma is3Sunflower_symm23 {α : Type*} [DecidableEq α] {A B C : Finset α}
    (h : Is3Sunflower A B C) : Is3Sunflower A C B := by
  rcases h with ⟨hAB, hAC, hBC, hi1, hi2⟩
  refine ⟨hAC, hAB, hBC.symm, hi1.symm, ?_⟩
  rw [hi1, hi2, Finset.inter_comm B C]

lemma degkmGlue_disjoint {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {𝒜 : Finset (Finset α)} (a : α) (𝒞 : Finset (Finset β)) (b : β)
    (hSp : IsSperner 𝒜) :
    Disjoint (prodSum (port1 𝒜 a) (port0 𝒞 b)) (prodSum (port0 𝒜 a) (port1 𝒞 b)) := by
  rw [Finset.disjoint_left]
  intro S h10 h01
  rcases mem_prodSum.mp h10 with ⟨A₁, hA₁, B₀, _, rfl⟩
  rcases mem_prodSum.mp h01 with ⟨A₀, hA₀, B₁, _, hEq⟩
  rcases sumLift_inj.mp hEq with ⟨rfl, _⟩
  exact port0_not_subset_port1 hSp hA₀ hA₁ (Finset.Subset.refl _)

/-- **Deuber–Erdős–Gunderson–Kostochka–Meyer Gluing Theorem (1997, Lemma 4.4)**:
opposite-port gluing of two valid (Sperner, 3-sunflower-free) set families is valid. -/
theorem degkmGlue_isValid {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {𝒜 : Finset (Finset α)} {a : α} {𝒞 : Finset (Finset β)} {b : β}
    (h𝒜 : IsValidFamily 𝒜) (h𝒞 : IsValidFamily 𝒞) :
    IsValidFamily (degkmGlue 𝒜 a 𝒞 b) := by
  have h10V := prodSum_isValid (port1_isValid a h𝒜) (port0_isValid b h𝒞)
  have h01V := prodSum_isValid (port0_isValid a h𝒜) (port1_isValid b h𝒞)
  have hMixed10_10_01 : ∀ {S₁ S₂ S₃},
      S₁ ∈ prodSum (port1 𝒜 a) (port0 𝒞 b) →
      S₂ ∈ prodSum (port1 𝒜 a) (port0 𝒞 b) →
      S₃ ∈ prodSum (port0 𝒜 a) (port1 𝒞 b) →
      ¬ Is3Sunflower S₁ S₂ S₃ := by
    intro S₁ S₂ S₃ h1 h2 h3 hSF
    rcases mem_prodSum.mp h1 with ⟨A₁, _, B₁, hB₁, rfl⟩
    rcases mem_prodSum.mp h2 with ⟨A₂, _, B₂, hB₂, rfl⟩
    rcases mem_prodSum.mp h3 with ⟨A₃, _, B₃, hB₃, rfl⟩
    rcases hSF with ⟨_, _, _, hi1, hi2⟩
    simp only [sumLift_inter] at hi1 hi2
    exact port_two0_one1_false h𝒞 hB₁ hB₂ hB₃ (sumLift_inj.mp hi1).2 (sumLift_inj.mp hi2).2
  have hMixed01_01_10 : ∀ {S₁ S₂ S₃},
      S₁ ∈ prodSum (port0 𝒜 a) (port1 𝒞 b) →
      S₂ ∈ prodSum (port0 𝒜 a) (port1 𝒞 b) →
      S₃ ∈ prodSum (port1 𝒜 a) (port0 𝒞 b) →
      ¬ Is3Sunflower S₁ S₂ S₃ := by
    intro S₁ S₂ S₃ h1 h2 h3 hSF
    rcases mem_prodSum.mp h1 with ⟨A₁, hA₁, B₁, _, rfl⟩
    rcases mem_prodSum.mp h2 with ⟨A₂, hA₂, B₂, _, rfl⟩
    rcases mem_prodSum.mp h3 with ⟨A₃, hA₃, B₃, _, rfl⟩
    rcases hSF with ⟨_, _, _, hi1, hi2⟩
    simp only [sumLift_inter] at hi1 hi2
    exact port_two0_one1_false h𝒜 hA₁ hA₂ hA₃ (sumLift_inj.mp hi1).1 (sumLift_inj.mp hi2).1
  constructor
  · intro S₁ hS₁ S₂ hS₂ hsub
    rcases Finset.mem_union.mp hS₁ with h1 | h1 <;> rcases Finset.mem_union.mp hS₂ with h2 | h2
    · exact h10V.1 S₁ h1 S₂ h2 hsub
    · rcases mem_prodSum.mp h1 with ⟨_, _, B₀, hB₀, rfl⟩
      rcases mem_prodSum.mp h2 with ⟨_, _, B₁, hB₁, rfl⟩
      exact absurd (sumLift_subset.mp hsub).2 (port0_not_subset_port1 h𝒞.1 hB₀ hB₁)
    · rcases mem_prodSum.mp h1 with ⟨A₀, hA₀, _, _, rfl⟩
      rcases mem_prodSum.mp h2 with ⟨A₁, hA₁, _, _, rfl⟩
      exact absurd (sumLift_subset.mp hsub).1 (port0_not_subset_port1 h𝒜.1 hA₀ hA₁)
    · exact h01V.1 S₁ h1 S₂ h2 hsub
  · intro S₁ hS₁ S₂ hS₂ S₃ hS₃ hSF
    rcases Finset.mem_union.mp hS₁ with h1 | h1 <;>
      rcases Finset.mem_union.mp hS₂ with h2 | h2 <;>
      rcases Finset.mem_union.mp hS₃ with h3 | h3
    · exact h10V.2 S₁ h1 S₂ h2 S₃ h3 hSF
    · exact hMixed10_10_01 h1 h2 h3 hSF
    · exact hMixed10_10_01 h1 h3 h2 (is3Sunflower_symm23 hSF)
    · exact hMixed01_01_10 h2 h3 h1 (is3Sunflower_symm23 (is3Sunflower_symm12 hSF))
    · exact hMixed10_10_01 h2 h3 h1 (is3Sunflower_symm23 (is3Sunflower_symm12 hSF))
    · exact hMixed01_01_10 h1 h3 h2 (is3Sunflower_symm23 hSF)
    · exact hMixed01_01_10 h1 h2 h3 hSF
    · exact h01V.2 S₁ h1 S₂ h2 S₃ h3 hSF

lemma prodSum_filter_inr_mem_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (ℱ : Finset (Finset α)) (𝒢 : Finset (Finset β)) (y : β) :
    ((prodSum ℱ 𝒢).filter (fun S => Sum.inr y ∈ S)).card =
      ℱ.card * (𝒢.filter (fun B => y ∈ B)).card := by
  have hEq : (prodSum ℱ 𝒢).filter (fun S => Sum.inr y ∈ S) =
      prodSum ℱ (𝒢.filter (fun B => y ∈ B)) := by
    ext S
    simp only [Finset.mem_filter, mem_prodSum]
    constructor
    · rintro ⟨⟨A, hA, B, hB, rfl⟩, hy⟩
      exact ⟨A, hA, B, ⟨hB, (inr_mem_sumLift A B y).mp hy⟩, rfl⟩
    · rintro ⟨A, hA, B, ⟨hB, hy⟩, rfl⟩
      exact ⟨⟨A, hA, B, hB, rfl⟩, (inr_mem_sumLift A B y).mpr hy⟩
  rw [hEq, prodSum_card]

lemma prodSum_filter_inr_not_mem_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (ℱ : Finset (Finset α)) (𝒢 : Finset (Finset β)) (y : β) :
    ((prodSum ℱ 𝒢).filter (fun S => Sum.inr y ∉ S)).card =
      ℱ.card * (𝒢.filter (fun B => y ∉ B)).card := by
  have hEq : (prodSum ℱ 𝒢).filter (fun S => Sum.inr y ∉ S) =
      prodSum ℱ (𝒢.filter (fun B => y ∉ B)) := by
    ext S
    simp only [Finset.mem_filter, mem_prodSum]
    constructor
    · rintro ⟨⟨A, hA, B, hB, rfl⟩, hy⟩
      exact ⟨A, hA, B, ⟨hB, fun h => hy ((inr_mem_sumLift A B y).mpr h)⟩, rfl⟩
    · rintro ⟨A, hA, B, ⟨hB, hy⟩, rfl⟩
      exact ⟨⟨A, hA, B, hB, rfl⟩, fun h => hy ((inr_mem_sumLift A B y).mp h)⟩
  rw [hEq, prodSum_card]

lemma port0_filter_mem_card {α : Type*} [Fintype α] [DecidableEq α]
    (𝒜 : Finset (Finset α)) (a : α) (q : {x : α // x ≠ a}) :
    ((port0 𝒜 a).filter (fun A' => q ∈ A')).card =
      (𝒜.filter (fun A => a ∉ A ∧ q.1 ∈ A)).card := by
  have hEq : (port0 𝒜 a).filter (fun A' => q ∈ A') =
      (𝒜.filter (fun A => a ∉ A ∧ q.1 ∈ A)).image (restrictNe a) := by
    ext A'
    simp only [port0, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨A, ⟨hA, ha⟩, rfl⟩, hq⟩
      exact ⟨A, ⟨hA, ha, (mem_restrictNe a A q).mp hq⟩, rfl⟩
    · rintro ⟨A, ⟨hA, ha, hq⟩, rfl⟩
      exact ⟨⟨A, ⟨hA, ha⟩, rfl⟩, (mem_restrictNe a A q).mpr hq⟩
  rw [hEq]
  apply Finset.card_image_of_injOn
  intro A hA B hB hEq'
  have haA : a ∉ A := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2.1
  have haB : a ∉ B := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2.1
  exact restrictNe_inj_of_iff ⟨fun h => absurd h haA, fun h => absurd h haB⟩ hEq'

lemma port0_filter_not_mem_card {α : Type*} [Fintype α] [DecidableEq α]
    (𝒜 : Finset (Finset α)) (a : α) (q : {x : α // x ≠ a}) :
    ((port0 𝒜 a).filter (fun A' => q ∉ A')).card =
      (𝒜.filter (fun A => a ∉ A ∧ q.1 ∉ A)).card := by
  have hEq : (port0 𝒜 a).filter (fun A' => q ∉ A') =
      (𝒜.filter (fun A => a ∉ A ∧ q.1 ∉ A)).image (restrictNe a) := by
    ext A'
    simp only [port0, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨A, ⟨hA, ha⟩, rfl⟩, hq⟩
      exact ⟨A, ⟨hA, ha, fun h => hq ((mem_restrictNe a A q).mpr h)⟩, rfl⟩
    · rintro ⟨A, ⟨hA, ha, hq⟩, rfl⟩
      exact ⟨⟨A, ⟨hA, ha⟩, rfl⟩, fun h => hq ((mem_restrictNe a A q).mp h)⟩
  rw [hEq]
  apply Finset.card_image_of_injOn
  intro A hA B hB hEq'
  have haA : a ∉ A := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2.1
  have haB : a ∉ B := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2.1
  exact restrictNe_inj_of_iff ⟨fun h => absurd h haA, fun h => absurd h haB⟩ hEq'

lemma port1_filter_mem_card {α : Type*} [Fintype α] [DecidableEq α]
    (𝒜 : Finset (Finset α)) (a : α) (q : {x : α // x ≠ a}) :
    ((port1 𝒜 a).filter (fun A' => q ∈ A')).card =
      (𝒜.filter (fun A => a ∈ A ∧ q.1 ∈ A)).card := by
  have hEq : (port1 𝒜 a).filter (fun A' => q ∈ A') =
      (𝒜.filter (fun A => a ∈ A ∧ q.1 ∈ A)).image (restrictNe a) := by
    ext A'
    simp only [port1, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨A, ⟨hA, ha⟩, rfl⟩, hq⟩
      exact ⟨A, ⟨hA, ha, (mem_restrictNe a A q).mp hq⟩, rfl⟩
    · rintro ⟨A, ⟨hA, ha, hq⟩, rfl⟩
      exact ⟨⟨A, ⟨hA, ha⟩, rfl⟩, (mem_restrictNe a A q).mpr hq⟩
  rw [hEq]
  apply Finset.card_image_of_injOn
  intro A hA B hB hEq'
  have haA : a ∈ A := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2.1
  have haB : a ∈ B := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2.1
  exact restrictNe_inj_of_iff ⟨fun _ => haB, fun _ => haA⟩ hEq'

lemma port1_filter_not_mem_card {α : Type*} [Fintype α] [DecidableEq α]
    (𝒜 : Finset (Finset α)) (a : α) (q : {x : α // x ≠ a}) :
    ((port1 𝒜 a).filter (fun A' => q ∉ A')).card =
      (𝒜.filter (fun A => a ∈ A ∧ q.1 ∉ A)).card := by
  have hEq : (port1 𝒜 a).filter (fun A' => q ∉ A') =
      (𝒜.filter (fun A => a ∈ A ∧ q.1 ∉ A)).image (restrictNe a) := by
    ext A'
    simp only [port1, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨A, ⟨hA, ha⟩, rfl⟩, hq⟩
      exact ⟨A, ⟨hA, ha, fun h => hq ((mem_restrictNe a A q).mpr h)⟩, rfl⟩
    · rintro ⟨A, ⟨hA, ha, hq⟩, rfl⟩
      exact ⟨⟨A, ⟨hA, ha⟩, rfl⟩, fun h => hq ((mem_restrictNe a A q).mp h)⟩
  rw [hEq]
  apply Finset.card_image_of_injOn
  intro A hA B hB hEq'
  have haA : a ∈ A := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2.1
  have haB : a ∈ B := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2.1
  exact restrictNe_inj_of_iff ⟨fun _ => haB, fun _ => haA⟩ hEq'

theorem degkmGlue_right_port_mem_card
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {𝒜 : Finset (Finset α)} (a : α) (𝒞 : Finset (Finset β)) (b : β)
    (q : {y : β // y ≠ b}) (hSp : IsSperner 𝒜) :
    ((degkmGlue 𝒜 a 𝒞 b).filter (fun S => Sum.inr q ∈ S)).card =
      (𝒜.filter (fun A => a ∈ A)).card * (𝒞.filter (fun B => b ∉ B ∧ q.1 ∈ B)).card +
      (𝒜.filter (fun A => a ∉ A)).card * (𝒞.filter (fun B => b ∈ B ∧ q.1 ∈ B)).card := by
  unfold degkmGlue
  rw [Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (degkmGlue_disjoint a 𝒞 b hSp)),
    prodSum_filter_inr_mem_card, prodSum_filter_inr_mem_card,
    port1_card, port0_card, port0_filter_mem_card, port1_filter_mem_card]

theorem degkmGlue_right_port_not_mem_card
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {𝒜 : Finset (Finset α)} (a : α) (𝒞 : Finset (Finset β)) (b : β)
    (q : {y : β // y ≠ b}) (hSp : IsSperner 𝒜) :
    ((degkmGlue 𝒜 a 𝒞 b).filter (fun S => Sum.inr q ∉ S)).card =
      (𝒜.filter (fun A => a ∈ A)).card * (𝒞.filter (fun B => b ∉ B ∧ q.1 ∉ B)).card +
      (𝒜.filter (fun A => a ∉ A)).card * (𝒞.filter (fun B => b ∈ B ∧ q.1 ∉ B)).card := by
  unfold degkmGlue
  rw [Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (degkmGlue_disjoint a 𝒞 b hSp)),
    prodSum_filter_inr_not_mem_card, prodSum_filter_inr_not_mem_card,
    port1_card, port0_card, port0_filter_not_mem_card, port1_filter_not_mem_card]

end TruthMines.SunflowerFreeCapacity
