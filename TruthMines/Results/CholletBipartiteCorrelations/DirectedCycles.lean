module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.GroupTheory.OrderOfElement
public import TruthMines.Results.CholletBipartiteCorrelations.Defs

/-!
# Directed-Cycle Upper Bound for Bipartite Hadamard Permanents (Lemma 2)

For a positive semidefinite bipartite block correlation matrix `B = bipartiteBlock X`, we prove
that for every real `t` with `0 < t`, `2 ≤ t ^ 2`, and `t ≤ 2`,
```
(B ⊙ B.map star).permanent.re ≤ ∏ i, (1 + (t - 1) * rowWeightSum X i + (2 - t) * rowWeightSqSum X i).
```

The proof interprets `(B ⊙ B.map star).permanent.re` as the expected number of permutations
compatible with independent random neighbor choices `(f, g) : (α → Option β) × (β → Option α)`.
An inductive cycle-charge bound on the number of active left vertices bounds the compatible
permutation count by `t ^ N * (2 / t) ^ M`, where `N` is the number of active left vertices and
`M` is the number of mutual pairs. Expanding `(2 / t) ^ M` over subsets of mutual pairs yields a
sum over partial matchings with nonnegative terms; dropping right-endpoint injectivity factors the
sum into the desired row product.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.CholletBipartiteCorrelations

section RandomMapModel

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Left vertex choice distribution: picks neighbor `j` with probability `‖X i j‖²` and stays
unmatched (`none`) with probability `1 - rowWeightSum X i`. -/
noncomputable def choiceProbL (X : Matrix α β ℂ) (i : α) : Option β → ℝ
  | none => 1 - rowWeightSum X i
  | some j => ‖X i j‖ ^ 2

/-- Right vertex choice distribution: picks neighbor `i` with probability `‖X i j‖²` and stays
unmatched (`none`) with probability `1 - colWeightSum X j`. -/
noncomputable def choiceProbR (X : Matrix α β ℂ) (j : β) : Option α → ℝ
  | none => 1 - colWeightSum X j
  | some i => ‖X i j‖ ^ 2

/-- Product probability weight of a partial-map pair `(f, g)`. -/
noncomputable def choicePMF (X : Matrix α β ℂ) (f : α → Option β) (g : β → Option α) : ℝ :=
  (∏ i : α, choiceProbL X i (f i)) * (∏ j : β, choiceProbR X j (g j))

/-- The directed step induced by `(f, g)` on `α ⊕ β`. -/
def partialStep (f : α → Option β) (g : β → Option α) : α ⊕ β → Option (α ⊕ β)
  | Sum.inl i => (f i).map Sum.inr
  | Sum.inr j => (g j).map Sum.inl

/-- A permutation `σ` is compatible with `(f, g)` if every non-fixed vertex follows the directed
edge chosen by `(f, g)`. -/
def Compatible (f : α → Option β) (g : β → Option α) (σ : Equiv.Perm (α ⊕ β)) : Prop :=
  ∀ x : α ⊕ β, σ x = x ∨ partialStep f g x = some (σ x)

instance decidableCompatible (f : α → Option β) (g : β → Option α) (σ : Equiv.Perm (α ⊕ β)) :
    Decidable (Compatible f g σ) := by
  unfold Compatible
  infer_instance

/-- The finite set of permutations compatible with `(f, g)`. -/
def compatiblePerms (f : α → Option β) (g : β → Option α) : Finset (Equiv.Perm (α ⊕ β)) :=
  Finset.univ.filter (Compatible f g)

/-- Left vertices that chose a right neighbor under `f`. -/
def activeLeft (f : α → Option β) : Finset α :=
  Finset.univ.filter fun i => (f i).isSome

/-- Left vertices forming a mutual pair with their chosen right neighbor under `(f, g)`. -/
def mutualLeft (f : α → Option β) (g : β → Option α) : Finset α :=
  Finset.univ.filter fun i => ∃ j : β, f i = some j ∧ g j = some i

/-- A partial map `h : α → Option β` is a matching if distinct left vertices do not share a
chosen right neighbor. -/
def IsMatching (h : α → Option β) : Prop :=
  ∀ i₁ i₂ : α, ∀ j : β, h i₁ = some j → h i₂ = some j → i₁ = i₂

instance decidableIsMatching (h : α → Option β) : Decidable (IsMatching h) := by
  unfold IsMatching
  infer_instance

private lemma choiceProbL_nonneg {X : Matrix α β ℂ} (hB : (bipartiteBlock X).PosSemidef)
    (i : α) (o : Option β) : 0 ≤ choiceProbL X i o := by
  cases o with
  | none =>
    simp only [choiceProbL, sub_nonneg]
    exact rowWeightSum_le_one hB i
  | some j =>
    simp only [choiceProbL]
    exact sq_nonneg _

private lemma choiceProbR_nonneg {X : Matrix α β ℂ} (hB : (bipartiteBlock X).PosSemidef)
    (j : β) (o : Option α) : 0 ≤ choiceProbR X j o := by
  cases o with
  | none =>
    simp only [choiceProbR, sub_nonneg]
    exact colWeightSum_le_one hB j
  | some i =>
    simp only [choiceProbR]
    exact sq_nonneg _

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
private lemma sum_choiceProbL (X : Matrix α β ℂ) (i : α) :
    ∑ o : Option β, choiceProbL X i o = 1 := by
  rw [Fintype.sum_option]
  simp [choiceProbL, rowWeightSum]

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma sum_choiceProbR (X : Matrix α β ℂ) (j : β) :
    ∑ o : Option α, choiceProbR X j o = 1 := by
  rw [Fintype.sum_option]
  simp [choiceProbR, colWeightSum]

private lemma choicePMF_nonneg {X : Matrix α β ℂ} (hB : (bipartiteBlock X).PosSemidef)
    (f : α → Option β) (g : β → Option α) : 0 ≤ choicePMF X f g :=
  mul_nonneg (Finset.prod_nonneg fun i _ => choiceProbL_nonneg hB i (f i))
    (Finset.prod_nonneg fun j _ => choiceProbR_nonneg hB j (g j))

/-- A permutation `σ` on `α ⊕ β` crosses sides at every non-fixed point. -/
private def IsCrossPerm (σ : Equiv.Perm (α ⊕ β)) : Prop :=
  (∀ i : α, σ (Sum.inl i) = Sum.inl i ∨ ∃ j : β, σ (Sum.inl i) = Sum.inr j) ∧
  (∀ j : β, σ (Sum.inr j) = Sum.inr j ∨ ∃ i : α, σ (Sum.inr j) = Sum.inl i)

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma compatible_implies_isCrossPerm {f : α → Option β} {g : β → Option α}
    {σ : Equiv.Perm (α ⊕ β)} (h : Compatible f g σ) : IsCrossPerm σ := by
  constructor
  · intro i
    rcases h (Sum.inl i) with hfix | hstep
    · exact Or.inl hfix
    · right
      cases hfi : f i with
      | none => simp [partialStep, hfi] at hstep
      | some j =>
        simp only [partialStep, hfi, Option.map_some, Option.some.injEq] at hstep
        exact ⟨j, hstep.symm⟩
  · intro j
    rcases h (Sum.inr j) with hfix | hstep
    · exact Or.inl hfix
    · right
      cases hgj : g j with
      | none => simp [partialStep, hgj] at hstep
      | some i =>
        simp only [partialStep, hgj, Option.map_some, Option.some.injEq] at hstep
        exact ⟨i, hstep.symm⟩

private lemma prod_weight_eq_zero_of_not_isCrossPerm (X : Matrix α β ℂ)
    {σ : Equiv.Perm (α ⊕ β)} (h : ¬ IsCrossPerm σ) :
    ∏ x : α ⊕ β, ‖bipartiteBlock X (σ x) x‖ ^ 2 = 0 := by
  unfold IsCrossPerm at h
  rw [not_and_or] at h
  push Not at h
  rcases h with ⟨i, hne, hall⟩ | ⟨j, hne, hall⟩
  · refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inl i)) ?_
    cases hσ : σ (Sum.inl i) with
    | inl i' =>
      have hii' : i' ≠ i := fun heq => hne (by rw [hσ, heq])
      simp [bipartiteBlock, hii']
    | inr j => exact False.elim (hall j hσ)
  · refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inr j)) ?_
    cases hσ : σ (Sum.inr j) with
    | inr j' =>
      have hjj' : j' ≠ j := fun heq => hne (by rw [hσ, heq])
      simp [bipartiteBlock, hjj']
    | inl i => exact False.elim (hall i hσ)

/-- Fubini identity (Eq. (6)): the Hadamard permanent of `bipartiteBlock X` equals the expected
number of permutations compatible with the independent random partial map `(f, g)`. -/
theorem hadamard_star_permanent_eq_expected_compatible (X : Matrix α β ℂ) :
    ((bipartiteBlock X ⊙ (bipartiteBlock X).map star).permanent).re =
      ∑ f : α → Option β, ∑ g : β → Option α,
        choicePMF X f g * ((compatiblePerms f g).card : ℝ) := by
  rw [hadamard_star_permanent_re]
  unfold Matrix.permanent
  have hrhs :
      ∑ f : α → Option β, ∑ g : β → Option α,
        choicePMF X f g * ((compatiblePerms f g).card : ℝ) =
      ∑ σ : Equiv.Perm (α ⊕ β),
        ∑ f : α → Option β, ∑ g : β → Option α,
          if Compatible f g σ then choicePMF X f g else 0 := by
    calc
      ∑ f : α → Option β, ∑ g : β → Option α,
          choicePMF X f g * ((compatiblePerms f g).card : ℝ)
          = ∑ f : α → Option β, ∑ g : β → Option α,
              ∑ σ : Equiv.Perm (α ⊕ β),
                if Compatible f g σ then choicePMF X f g else 0 := by
            refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
            simp [compatiblePerms, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ f : α → Option β, ∑ σ : Equiv.Perm (α ⊕ β), ∑ g : β → Option α,
              if Compatible f g σ then choicePMF X f g else 0 := by
            refine Finset.sum_congr rfl fun f _ => Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (α ⊕ β), ∑ f : α → Option β, ∑ g : β → Option α,
              if Compatible f g σ then choicePMF X f g else 0 := Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hcross : IsCrossPerm σ
  · let condL : α → Option β → Prop := fun i o =>
      match σ (Sum.inl i) with
      | Sum.inl _ => True
      | Sum.inr j => o = some j
    let condR : β → Option α → Prop := fun j o =>
      match σ (Sum.inr j) with
      | Sum.inr _ => True
      | Sum.inl i => o = some i
    have hiff : ∀ f g, Compatible f g σ ↔ (∀ i, condL i (f i)) ∧ (∀ j, condR j (g j)) := by
      intro f g
      constructor
      · intro hcomp
        constructor
        · intro i
          dsimp only [condL]
          cases hσ : σ (Sum.inl i) with
          | inl i' => trivial
          | inr j =>
            rcases hcomp (Sum.inl i) with hfix | hstep
            · rw [hσ] at hfix; cases hfix
            · rw [hσ] at hstep
              cases hfi : f i with
              | none => simp [partialStep, hfi] at hstep
              | some j' =>
                simp only [partialStep, hfi, Option.map_some, Option.some.injEq, Sum.inr.injEq]
                  at hstep
                simp [hstep]
        · intro j
          dsimp only [condR]
          cases hσ : σ (Sum.inr j) with
          | inr j' => trivial
          | inl i =>
            rcases hcomp (Sum.inr j) with hfix | hstep
            · rw [hσ] at hfix; cases hfix
            · rw [hσ] at hstep
              cases hgj : g j with
              | none => simp [partialStep, hgj] at hstep
              | some i' =>
                simp only [partialStep, hgj, Option.map_some, Option.some.injEq, Sum.inl.injEq]
                  at hstep
                simp [hstep]
      · rintro ⟨hL, hR⟩ (i | j)
        · rcases hcross.1 i with hfix | ⟨j, hσ⟩
          · exact Or.inl hfix
          · right
            have hi := hL i
            dsimp only [condL] at hi
            rw [hσ] at hi
            simp [partialStep, hi, hσ]
        · rcases hcross.2 j with hfix | ⟨i, hσ⟩
          · exact Or.inl hfix
          · right
            have hj := hR j
            dsimp only [condR] at hj
            rw [hσ] at hj
            simp [partialStep, hj, hσ]
    classical
    have hsplit :
        (∑ f : α → Option β, ∑ g : β → Option α,
          if Compatible f g σ then choicePMF X f g else 0) =
        (∑ f : α → Option β, ∏ i : α, if condL i (f i) then choiceProbL X i (f i) else 0) *
        (∑ g : β → Option α, ∏ j : β, if condR j (g j) then choiceProbR X j (g j) else 0) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
      by_cases hL : ∀ i, condL i (f i)
      · by_cases hR : ∀ j, condR j (g j)
        · have hc : Compatible f g σ := (hiff f g).mpr ⟨hL, hR⟩
          simp only [hc, ↓reduceIte, choicePMF]
          congr 1
          · exact Finset.prod_congr rfl fun i _ => by simp [hL i]
          · exact Finset.prod_congr rfl fun j _ => by simp [hR j]
        · have hnc : ¬ Compatible f g σ := fun hc => hR ((hiff f g).mp hc).2
          push Not at hR
          obtain ⟨j, hj⟩ := hR
          simp only [hnc, ↓reduceIte]
          have h0 : ∏ k : β, (if condR k (g k) then choiceProbR X k (g k) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
          rw [h0, mul_zero]
      · have hnc : ¬ Compatible f g σ := fun hc => hL ((hiff f g).mp hc).1
        push Not at hL
        obtain ⟨i, hi⟩ := hL
        simp only [hnc, ↓reduceIte]
        have h0 : ∏ k : α, (if condL k (f k) then choiceProbL X k (f k) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        rw [h0, zero_mul]
    have hLprod :
        (∑ f : α → Option β, ∏ i : α, if condL i (f i) then choiceProbL X i (f i) else 0) =
        ∏ i : α, ∑ o : Option β, if condL i o then choiceProbL X i o else 0 :=
      (Fintype.prod_sum (fun i o => if condL i o then choiceProbL X i o else 0)).symm
    have hRprod :
        (∑ g : β → Option α, ∏ j : β, if condR j (g j) then choiceProbR X j (g j) else 0) =
        ∏ j : β, ∑ o : Option α, if condR j o then choiceProbR X j o else 0 :=
      (Fintype.prod_sum (fun j o => if condR j o then choiceProbR X j o else 0)).symm
    rw [hsplit, hLprod, hRprod, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rcases hcross.1 i with hfix | ⟨j, hσ⟩
      · have hcond : ∀ o, condL i o := fun o => by simp [condL, hfix]
        simp only [Matrix.of_apply, hfix, bipartiteBlock, Matrix.fromBlocks_apply₁₁,
          Matrix.one_apply_eq, norm_one, one_pow, hcond, ↓reduceIte]
        exact (sum_choiceProbL X i).symm
      · have hcond : ∀ o, condL i o ↔ o = some j := fun o => by simp [condL, hσ]
        simp only [Matrix.of_apply, hσ, bipartiteBlock, Matrix.fromBlocks_apply₂₁,
          Matrix.conjTranspose_apply, norm_star, hcond]
        rw [Finset.sum_ite_eq' Finset.univ (some j)]
        simp [choiceProbL]
    · refine Finset.prod_congr rfl fun j _ => ?_
      rcases hcross.2 j with hfix | ⟨i, hσ⟩
      · have hcond : ∀ o, condR j o := fun o => by simp [condR, hfix]
        simp only [Matrix.of_apply, hfix, bipartiteBlock, Matrix.fromBlocks_apply₂₂,
          Matrix.one_apply_eq, norm_one, one_pow, hcond, ↓reduceIte]
        exact (sum_choiceProbR X j).symm
      · have hcond : ∀ o, condR j o ↔ o = some i := fun o => by simp [condR, hσ]
        simp only [Matrix.of_apply, hσ, bipartiteBlock, Matrix.fromBlocks_apply₁₂, hcond]
        rw [Finset.sum_ite_eq' Finset.univ (some i)]
        simp [choiceProbR]
  · have hzero : ∀ f g, ¬ Compatible f g σ := fun f g hc => hcross (compatible_implies_isCrossPerm hc)
    simp only [Matrix.of_apply]
    rw [prod_weight_eq_zero_of_not_isCrossPerm X hcross]
    symm
    refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun g _ => ?_
    simp [hzero f g]

end RandomMapModel

section CycleChargeBound

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

private lemma card_compatiblePerms_le_aux (t : ℝ) (ht0 : 0 < t) (ht2 : 2 ≤ t ^ 2) (ht_le : t ≤ 2) :
    ∀ n : ℕ, ∀ (f : α → Option β) (g : β → Option α), (activeLeft f).card = n →
      ((compatiblePerms f g).card : ℝ) ≤
        t ^ (activeLeft f).card * (2 / t) ^ (mutualLeft f g).card := by
  have ht1 : 1 ≤ t := by nlinarith
  have h2t_nonneg : 0 ≤ 2 / t := div_nonneg (by norm_num) (le_of_lt ht0)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f g hn
    by_cases hne : (activeLeft f).Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      have hi₀_some : (f i₀).isSome := (Finset.mem_filter.mp hi₀).2
      obtain ⟨j₀, hj₀⟩ : ∃ j₀, f i₀ = some j₀ := Option.isSome_iff_exists.mp hi₀_some
      by_cases hmoved : ∃ σ₀ ∈ compatiblePerms f g, σ₀ (Sum.inl i₀) ≠ Sum.inl i₀
      · -- Case B: some compatible permutation moves `Sum.inl i₀`.
        obtain ⟨σ₀, hσ₀_mem, hσ₀_ne⟩ := hmoved
        have hσ₀ : Compatible f g σ₀ := (Finset.mem_filter.mp hσ₀_mem).2
        let x₀ : α ⊕ β := Sum.inl i₀
        let Z : α ⊕ β → Prop := fun x => ∃ k : ℕ, (σ₀ ^ k) x₀ = x
        have : DecidablePred Z := Classical.decPred Z
        have hord_pos : 0 < orderOf σ₀ := orderOf_pos σ₀
        have hord_pow : σ₀ ^ orderOf σ₀ = 1 := pow_orderOf_eq_one σ₀
        have hZ_step : ∀ x, Z x → Z (σ₀ x) := by
          rintro x ⟨k, rfl⟩
          exact ⟨k + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
        have hZ_symm : ∀ x, Z x → Z (σ₀.symm x) := by
          rintro x ⟨k, rfl⟩
          refine ⟨k + (orderOf σ₀ - 1), ?_⟩
          have hinv : σ₀.symm = σ₀ ^ (orderOf σ₀ - 1) := by
            apply mul_left_cancel (a := σ₀)
            rw [Equiv.Perm.mul_def]
            ext y
            have h1 : σ₀ * σ₀ ^ (orderOf σ₀ - 1) = 1 := by
              rw [← pow_succ', Nat.sub_add_cancel hord_pos, hord_pow]
            have h2 := congrArg (fun π : Equiv.Perm (α ⊕ β) => π y) h1
            simpa [Equiv.Perm.mul_apply] using h2.symm
          rw [hinv, add_comm, pow_add, Equiv.Perm.mul_apply]
        have hZ_iff_step : ∀ x, Z (σ₀ x) ↔ Z x := fun x =>
          ⟨fun h => by simpa using hZ_symm (σ₀ x) h, hZ_step x⟩
        have hZ_iff_symm : ∀ x, Z (σ₀.symm x) ↔ Z x := fun x =>
          ⟨fun h => by simpa using hZ_step (σ₀.symm x) h, hZ_symm x⟩
        have hZ_moved : ∀ x, Z x → σ₀ x ≠ x := by
          rintro x ⟨k, rfl⟩ hfix
          have hcomm : (σ₀ ^ k) (σ₀ x₀) = (σ₀ ^ k) x₀ := by
            calc
              (σ₀ ^ k) (σ₀ x₀) = (σ₀ ^ k * σ₀) x₀ := rfl
              _ = (σ₀ * σ₀ ^ k) x₀ := by rw [pow_mul_comm']
              _ = σ₀ ((σ₀ ^ k) x₀) := rfl
              _ = (σ₀ ^ k) x₀ := hfix
          exact hσ₀_ne ((σ₀ ^ k).injective hcomm)
        have hZ_next : ∀ x, Z x → partialStep f g x = some (σ₀ x) := by
          intro x hx
          rcases hσ₀ x with hfix | hstep
          · exact False.elim (hZ_moved x hx hfix)
          · exact hstep
        have hZ_reach : ∀ x y, Z x → Z y → ∃ m : ℕ, (σ₀ ^ m) x = y := by
          rintro x y ⟨k, rfl⟩ ⟨l, rfl⟩
          let q := k * orderOf σ₀
          have hqk : k ≤ q := Nat.le_mul_of_pos_right k hord_pos
          refine ⟨l + (q - k), ?_⟩
          have hadd : l + (q - k) + k = l + q := by omega
          calc
            (σ₀ ^ (l + (q - k))) ((σ₀ ^ k) x₀) = (σ₀ ^ (l + (q - k)) * σ₀ ^ k) x₀ := rfl
            _ = (σ₀ ^ (l + (q - k) + k)) x₀ := by rw [← pow_add]
            _ = (σ₀ ^ (l + q)) x₀ := by rw [hadd]
            _ = (σ₀ ^ l * (σ₀ ^ orderOf σ₀) ^ k) x₀ := by
              dsimp only [q]
              rw [pow_add, mul_comm k, pow_mul]
            _ = (σ₀ ^ l) x₀ := by rw [hord_pow, one_pow, mul_one]
        -- Dichotomy: every compatible permutation either fixes all of `Z` or agrees with `σ₀` on `Z`.
        have hdichotomy : ∀ σ ∈ compatiblePerms f g,
            (∀ x, Z x → σ x = x) ∨ (∀ x, Z x → σ x = σ₀ x) := by
          intro σ hσ_mem
          have hσ : Compatible f g σ := (Finset.mem_filter.mp hσ_mem).2
          by_cases hall : ∀ x, Z x → σ x = x
          · exact Or.inl hall
          · right
            push Not at hall
            obtain ⟨x, hxZ, hσx_ne⟩ := hall
            have hstep_eq : ∀ u, Z u → σ u ≠ u → σ u = σ₀ u := by
              intro u hu hne_u
              rcases hσ u with hfix | hst
              · exact False.elim (hne_u hfix)
              · have h1 := hZ_next u hu
                rw [h1] at hst
                exact (Option.some.inj hst).symm
            have hprop : ∀ m : ℕ, σ ((σ₀ ^ m) x) = σ₀ ((σ₀ ^ m) x) := by
              intro m
              induction m with
              | zero =>
                simpa using hstep_eq x hxZ hσx_ne
              | succ m ihm =>
                have huZ : Z ((σ₀ ^ m) x) := by
                  obtain ⟨k, rfl⟩ := hxZ
                  exact ⟨m + k, by rw [pow_add]; rfl⟩
                have hvZ : Z (σ₀ ((σ₀ ^ m) x)) := hZ_step _ huZ
                have hne_v : σ (σ₀ ((σ₀ ^ m) x)) ≠ σ₀ ((σ₀ ^ m) x) := by
                  intro heq
                  have hinj : σ₀ ((σ₀ ^ m) x) = (σ₀ ^ m) x := σ.injective (heq.trans ihm.symm)
                  exact hZ_moved _ huZ hinj
                simpa [pow_succ', Equiv.Perm.mul_apply] using hstep_eq _ hvZ hne_v
            intro y hyZ
            obtain ⟨m, rfl⟩ := hZ_reach x y hxZ hyZ
            exact hprop m
        -- Define the restricted cycle `γ` and cleared left map `f'`.
        let γ : Equiv.Perm (α ⊕ β) :=
          { toFun := fun x => if Z x then σ₀ x else x
            invFun := fun x => if Z x then σ₀.symm x else x
            left_inv := fun x => by
              by_cases hx : Z x
              · simp [hx, hZ_step x hx]
              · simp [hx]
            right_inv := fun x => by
              by_cases hx : Z x
              · simp [hx, hZ_symm x hx]
              · simp [hx] }
        let LZ : Finset α := Finset.univ.filter fun i => Z (Sum.inl i)
        let f' : α → Option β := fun i => if Z (Sum.inl i) then none else f i
        have hcard_le : (compatiblePerms f g).card ≤ 2 * (compatiblePerms f' g).card := by
          let A := (compatiblePerms f g).filter (fun σ => ∀ x, Z x → σ x = x)
          let B := (compatiblePerms f g).filter (fun σ => ∀ x, Z x → σ x = σ₀ x)
          have hsub_union : compatiblePerms f g ⊆ A ∪ B := by
            intro σ hσ
            rcases hdichotomy σ hσ with hA | hB
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hσ, hA⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hσ, hB⟩)
          have hA_sub : A ⊆ compatiblePerms f' g := by
            intro σ hσ
            have hσ_mem : σ ∈ compatiblePerms f g := (Finset.mem_filter.mp hσ).1
            have hσ_fix : ∀ x, Z x → σ x = x := (Finset.mem_filter.mp hσ).2
            have hσ_comp : Compatible f g σ := (Finset.mem_filter.mp hσ_mem).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ σ, fun x => ?_⟩
            cases x with
            | inl i =>
              by_cases hi : Z (Sum.inl i)
              · exact Or.inl (hσ_fix _ hi)
              · simpa [partialStep, f', hi] using hσ_comp (Sum.inl i)
            | inr j => exact hσ_comp (Sum.inr j)
          have hB_img : B.image (fun σ => γ⁻¹ * σ) ⊆ compatiblePerms f' g := by
            intro τ hτ
            rcases Finset.mem_image.mp hτ with ⟨σ, hσ, rfl⟩
            have hσ_mem : σ ∈ compatiblePerms f g := (Finset.mem_filter.mp hσ).1
            have hσ_eq : ∀ x, Z x → σ x = σ₀ x := (Finset.mem_filter.mp hσ).2
            have hσ_comp : Compatible f g σ := (Finset.mem_filter.mp hσ_mem).2
            have hσ_notZ : ∀ x, ¬ Z x → ¬ Z (σ x) := by
              intro x hnx hZx
              have hyZ : Z (σ₀.symm (σ x)) := hZ_symm _ hZx
              have hsame : σ (σ₀.symm (σ x)) = σ x := by
                rw [hσ_eq _ hyZ, Equiv.apply_symm_apply]
              have hx_eq : σ₀.symm (σ x) = x := σ.injective hsame
              exact hnx (hx_eq ▸ hyZ)
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ?_⟩
            by_cases hx : Z x
            · left
              change γ.symm (σ x) = x
              rw [hσ_eq x hx]
              simp [γ, hZ_step x hx]
            · have hns : ¬ Z (σ x) := hσ_notZ x hx
              have hval : (γ⁻¹ * σ) x = σ x := by
                change γ.symm (σ x) = σ x
                simp [γ, hns]
              rw [hval]
              cases x with
              | inl i => simpa [partialStep, f', hx] using hσ_comp (Sum.inl i)
              | inr j => exact hσ_comp (Sum.inr j)
          have hinj : Set.InjOn (fun σ : Equiv.Perm (α ⊕ β) => γ⁻¹ * σ) B := fun _ _ _ _ heq =>
            mul_left_cancel heq
          have hcardA : A.card ≤ (compatiblePerms f' g).card := Finset.card_le_card hA_sub
          have hcardB : B.card ≤ (compatiblePerms f' g).card := by
            rw [← Finset.card_image_of_injOn hinj]
            exact Finset.card_le_card hB_img
          calc
            (compatiblePerms f g).card ≤ (A ∪ B).card := Finset.card_le_card hsub_union
            _ ≤ A.card + B.card := Finset.card_union_le A B
            _ ≤ 2 * (compatiblePerms f' g).card := by omega
        -- Relate `activeLeft f'` and `mutualLeft f' g` to `activeLeft f` and `mutualLeft f g`.
        have hLZ_sub : LZ ⊆ activeLeft f := by
          intro i hi
          have hiZ : Z (Sum.inl i) := (Finset.mem_filter.mp hi).2
          have hst := hZ_next (Sum.inl i) hiZ
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
          cases hfi : f i with
          | none => simp [partialStep, hfi] at hst
          | some j => simp
        have hi₀_mem_LZ : i₀ ∈ LZ := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ⟨0, rfl⟩⟩
        have hLZ_pos : 1 ≤ LZ.card := Finset.one_le_card.mpr ⟨i₀, hi₀_mem_LZ⟩
        have hact' : activeLeft f' = activeLeft f \ LZ := by
          ext i
          simp only [activeLeft, LZ, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
            f']
          by_cases hi : Z (Sum.inl i) <;> simp [hi]
        have hcard_act' : (activeLeft f').card = (activeLeft f).card - LZ.card := by
          rw [hact', Finset.card_sdiff_of_subset hLZ_sub]
        have hlt_n : (activeLeft f').card < n := by
          have hle : LZ.card ≤ (activeLeft f).card := Finset.card_le_card hLZ_sub
          omega
        have hih := ih (activeLeft f').card hlt_n f' g rfl
        have hcast_le : ((compatiblePerms f g).card : ℝ) ≤
            2 * (t ^ (activeLeft f').card * (2 / t) ^ (mutualLeft f' g).card) := by
          have hc : ((compatiblePerms f g).card : ℝ) ≤ 2 * ((compatiblePerms f' g).card : ℝ) := by
            exact_mod_cast hcard_le
          linarith
        -- Split on whether the cycle uses 1 left vertex (a mutual pair) or ≥ 2 left vertices.
        by_cases hLZ1 : LZ.card = 1
        · have hLZ_eq : LZ = {i₀} :=
            (Finset.card_eq_one.mp hLZ1).elim fun a ha => by
              have hia : i₀ = a := Finset.mem_singleton.mp (ha ▸ hi₀_mem_LZ)
              rw [ha, hia]
          have hσ₀_i₀ : σ₀ (Sum.inl i₀) = Sum.inr j₀ := by
            have hst := hZ_next (Sum.inl i₀) ⟨0, rfl⟩
            simp only [partialStep, hj₀, Option.map_some, Option.some.injEq] at hst
            exact hst.symm
          have hj₀Z : Z (Sum.inr j₀) := hσ₀_i₀ ▸ hZ_step (Sum.inl i₀) ⟨0, rfl⟩
          have hj₀_next := hZ_next (Sum.inr j₀) hj₀Z
          have hi₀_mut : i₀ ∈ mutualLeft f g := by
            cases hgj : g j₀ with
            | none => simp [partialStep, hgj] at hj₀_next
            | some i₁ =>
              simp only [partialStep, hgj, Option.map_some, Option.some.injEq] at hj₀_next
              have hi₁Z : Z (Sum.inl i₁) := hj₀_next ▸ hZ_step (Sum.inr j₀) hj₀Z
              have hi₁_mem : i₁ ∈ LZ := Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁Z⟩
              rw [hLZ_eq, Finset.mem_singleton] at hi₁_mem
              rw [hi₁_mem] at hgj
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ⟨j₀, hj₀, hgj⟩⟩
          have hmut' : mutualLeft f' g = (mutualLeft f g).erase i₀ := by
            ext i
            simp only [mutualLeft, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
              f']
            by_cases hi : i = i₀
            · subst hi
              have hZ0 : Z (Sum.inl i) := ⟨0, rfl⟩
              simp [hZ0]
            · have hnZ : ¬ Z (Sum.inl i) := fun hZi =>
                hi (Finset.mem_singleton.mp (hLZ_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hZi⟩))
              simp [hi, hnZ]
          have hcard_mut' : (mutualLeft f' g).card = (mutualLeft f g).card - 1 := by
            rw [hmut', Finset.card_erase_of_mem hi₀_mut]
          have hM_pos : 1 ≤ (mutualLeft f g).card := Finset.one_le_card.mpr ⟨i₀, hi₀_mut⟩
          have hN_pos : 1 ≤ (activeLeft f).card := Finset.one_le_card.mpr ⟨i₀, hi₀⟩
          have hmul_eq :
              2 * (t ^ ((activeLeft f).card - 1) * (2 / t) ^ ((mutualLeft f g).card - 1)) =
                t ^ (activeLeft f).card * (2 / t) ^ (mutualLeft f g).card := by
            have hN_eq : t ^ (activeLeft f).card = t ^ ((activeLeft f).card - 1) * t := by
              conv_lhs => rw [← Nat.sub_add_cancel hN_pos, pow_succ]
            have hM_eq : (2 / t) ^ (mutualLeft f g).card =
                (2 / t) ^ ((mutualLeft f g).card - 1) * (2 / t) := by
              conv_lhs => rw [← Nat.sub_add_cancel hM_pos, pow_succ]
            rw [hN_eq, hM_eq]
            field_simp [ht0.ne']
          rw [hcard_act', hLZ1, hcard_mut', hmul_eq] at hcast_le
          exact hcast_le
        · have hLZ_ge2 : 2 ≤ LZ.card := by omega
          -- No vertex of a cycle with `≥ 2` left vertices can be a mutual pair.
          have hdisj : Disjoint LZ (mutualLeft f g) := by
            rw [Finset.disjoint_left]
            intro i hi_LZ hi_mut
            have hiZ : Z (Sum.inl i) := (Finset.mem_filter.mp hi_LZ).2
            obtain ⟨j, hfi, hgj⟩ := (Finset.mem_filter.mp hi_mut).2
            have h1 : σ₀ (Sum.inl i) = Sum.inr j := by
              have hst := hZ_next (Sum.inl i) hiZ
              simp only [partialStep, hfi, Option.map_some, Option.some.injEq] at hst
              exact hst.symm
            have hjZ : Z (Sum.inr j) := h1 ▸ hZ_step (Sum.inl i) hiZ
            have h2 : σ₀ (Sum.inr j) = Sum.inl i := by
              have hst := hZ_next (Sum.inr j) hjZ
              simp only [partialStep, hgj, Option.map_some, Option.some.injEq] at hst
              exact hst.symm
            have hpow_two : ∀ m : ℕ, (σ₀ ^ m) (Sum.inl i) = Sum.inl i ∨
                (σ₀ ^ m) (Sum.inl i) = Sum.inr j := by
              intro m
              induction m with
              | zero => exact Or.inl rfl
              | succ m ihm =>
                rcases ihm with hL | hR
                · right; simp [pow_succ', Equiv.Perm.mul_apply, hL, h1]
                · left; simp [pow_succ', Equiv.Perm.mul_apply, hR, h2]
            have hsub_sing : LZ ⊆ {i} := by
              intro i' hi'
              have hi'Z : Z (Sum.inl i') := (Finset.mem_filter.mp hi').2
              obtain ⟨m, hm⟩ := hZ_reach (Sum.inl i) (Sum.inl i') hiZ hi'Z
              rcases hpow_two m with hL | hR
              · rw [hL] at hm
                exact Finset.mem_singleton.mpr (Sum.inl.inj hm).symm
              · rw [hR] at hm
                cases hm
            have hle1 : LZ.card ≤ 1 := by
              simpa using Finset.card_le_card hsub_sing
            omega
          have hmut' : mutualLeft f' g = mutualLeft f g := by
            ext i
            simp only [mutualLeft, Finset.mem_filter, Finset.mem_univ, true_and, f']
            by_cases hi : Z (Sum.inl i)
            · have hni : i ∉ mutualLeft f g :=
                Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
              simp only [mutualLeft, Finset.mem_filter, Finset.mem_univ, true_and] at hni
              simp [hi, hni]
            · simp [hi]
          have hN_ge2 : 2 ≤ (activeLeft f).card :=
            le_trans hLZ_ge2 (Finset.card_le_card hLZ_sub)
          have hpow_le : 2 * t ^ ((activeLeft f).card - LZ.card) ≤ t ^ (activeLeft f).card := by
            have hstep1 : t ^ ((activeLeft f).card - LZ.card) ≤ t ^ ((activeLeft f).card - 2) :=
              pow_le_pow_right₀ ht1 (by omega)
            have hstep2 : 2 * t ^ ((activeLeft f).card - 2) ≤
                t ^ 2 * t ^ ((activeLeft f).card - 2) :=
              mul_le_mul_of_nonneg_right ht2 (pow_nonneg (le_of_lt ht0) _)
            have hstep3 : t ^ 2 * t ^ ((activeLeft f).card - 2) = t ^ (activeLeft f).card := by
              rw [← pow_add, add_comm, Nat.sub_add_cancel hN_ge2]
            nlinarith
          rw [hcard_act', hmut'] at hcast_le
          calc
            ((compatiblePerms f g).card : ℝ)
                ≤ (2 * t ^ ((activeLeft f).card - LZ.card)) * (2 / t) ^ (mutualLeft f g).card := by
                  linarith
            _ ≤ t ^ (activeLeft f).card * (2 / t) ^ (mutualLeft f g).card :=
                  mul_le_mul_of_nonneg_right hpow_le (pow_nonneg h2t_nonneg _)
      · -- Case A: every compatible permutation fixes `Sum.inl i₀`.
        push Not at hmoved
        let f' : α → Option β := Function.update f i₀ none
        have hsub : compatiblePerms f g ⊆ compatiblePerms f' g := by
          intro σ hσ
          have hcomp : Compatible f g σ := (Finset.mem_filter.mp hσ).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ σ, fun x => ?_⟩
          cases x with
          | inl i =>
            by_cases hi : i = i₀
            · subst hi
              exact Or.inl (hmoved σ hσ)
            · simpa [partialStep, f', Function.update_of_ne hi] using hcomp (Sum.inl i)
          | inr j => exact hcomp (Sum.inr j)
        have hi₀_not_mut : i₀ ∉ mutualLeft f g := by
          intro hmem
          obtain ⟨j, hfj, hgj⟩ := (Finset.mem_filter.mp hmem).2
          let τ : Equiv.Perm (α ⊕ β) := Equiv.swap (Sum.inl i₀) (Sum.inr j)
          have hτ_comp : Compatible f g τ := by
            intro x
            cases x with
            | inl i =>
              by_cases hi : i = i₀
              · subst hi; right; simp [τ, partialStep, hfj]
              · left
                exact Equiv.swap_apply_of_ne_of_ne (fun h => hi (Sum.inl.inj h)) Sum.inl_ne_inr
            | inr j' =>
              by_cases hj : j' = j
              · subst hj; right; simp [τ, partialStep, hgj]
              · left
                exact Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun h => hj (Sum.inr.inj h))
          have hfix := hmoved τ (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ_comp⟩)
          simp [τ] at hfix
        have hmut' : mutualLeft f' g = mutualLeft f g := by
          ext i
          simp only [mutualLeft, Finset.mem_filter, Finset.mem_univ, true_and, f']
          by_cases hi : i = i₀
          · subst hi
            simp only [mutualLeft, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀_not_mut
            simp [hi₀_not_mut]
          · simp [Function.update_of_ne hi]
        have hact' : activeLeft f' = (activeLeft f).erase i₀ := by
          ext i
          simp only [activeLeft, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, f']
          by_cases hi : i = i₀
          · subst hi; simp
          · simp [hi]
        have hcard_act' : (activeLeft f').card = (activeLeft f).card - 1 := by
          rw [hact', Finset.card_erase_of_mem hi₀]
        have hN_pos : 1 ≤ (activeLeft f).card := Finset.one_le_card.mpr ⟨i₀, hi₀⟩
        have hlt_n : (activeLeft f').card < n := by omega
        have hih := ih (activeLeft f').card hlt_n f' g rfl
        have hcard_cast : ((compatiblePerms f g).card : ℝ) ≤ ((compatiblePerms f' g).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        rw [hcard_act', hmut'] at hih
        have hpow_le : t ^ ((activeLeft f).card - 1) ≤ t ^ (activeLeft f).card :=
          pow_le_pow_right₀ ht1 (Nat.sub_le _ _)
        calc
          ((compatiblePerms f g).card : ℝ) ≤ ((compatiblePerms f' g).card : ℝ) := hcard_cast
          _ ≤ t ^ ((activeLeft f).card - 1) * (2 / t) ^ (mutualLeft f g).card := hih
          _ ≤ t ^ (activeLeft f).card * (2 / t) ^ (mutualLeft f g).card :=
                mul_le_mul_of_nonneg_right hpow_le (pow_nonneg h2t_nonneg _)
    · -- Base case: `activeLeft f = ∅`, so only the identity permutation is compatible.
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hf_none : ∀ i : α, f i = none := by
        intro i
        have hi : i ∉ activeLeft f := by simp [hne]
        simp only [activeLeft, Finset.mem_filter, Finset.mem_univ, true_and,
          Option.isSome_iff_ne_none, not_not] at hi
        exact hi
      have hmut_empty : mutualLeft f g = ∅ := by
        ext i
        simp [mutualLeft, hf_none]
      have hsub_one : compatiblePerms f g ⊆ {1} := by
        intro σ hσ
        have hcomp : Compatible f g σ := (Finset.mem_filter.mp hσ).2
        have hfixL : ∀ i : α, σ (Sum.inl i) = Sum.inl i := by
          intro i
          rcases hcomp (Sum.inl i) with hfix | hstep
          · exact hfix
          · simp [partialStep, hf_none] at hstep
        have hfixR : ∀ j : β, σ (Sum.inr j) = Sum.inr j := by
          intro j
          rcases hcomp (Sum.inr j) with hfix | hstep
          · exact hfix
          · cases hgj : g j with
            | none => simp [partialStep, hgj] at hstep
            | some i =>
              simp only [partialStep, hgj, Option.map_some, Option.some.injEq] at hstep
              have heq : σ (Sum.inr j) = σ (Sum.inl i) := by rw [← hstep, hfixL i]
              exact False.elim (Sum.inr_ne_inl (σ.injective heq))
        rw [Finset.mem_singleton]
        ext (i | j)
        · exact hfixL i
        · exact hfixR j
      have hcard_le1 : (compatiblePerms f g).card ≤ 1 := by
        simpa using Finset.card_le_card hsub_one
      rw [hne, hmut_empty]
      simp only [Finset.card_empty, pow_zero, mul_one]
      exact_mod_cast hcard_le1

/-- Pointwise cycle-charge bound `|compatiblePerms f g| ≤ t ^ N * (2 / t) ^ M`. -/
theorem card_compatiblePerms_le {t : ℝ} (ht0 : 0 < t) (ht2 : 2 ≤ t ^ 2) (ht_le : t ≤ 2)
    (f : α → Option β) (g : β → Option α) :
    ((compatiblePerms f g).card : ℝ) ≤
      t ^ (activeLeft f).card * (2 / t) ^ (mutualLeft f g).card :=
  card_compatiblePerms_le_aux t ht0 ht2 ht_le (activeLeft f).card f g rfl

end CycleChargeBound

section MatchingExpansion

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Predicate that `(f, g)` agrees with every matched edge in `h`. -/
private def ExtendsMatching (h : α → Option β) (f : α → Option β) (g : β → Option α) : Prop :=
  ∀ i : α, ∀ j : β, h i = some j → f i = some j ∧ g j = some i

private instance decidableExtendsMatching (h f : α → Option β) (g : β → Option α) :
    Decidable (ExtendsMatching h f g) := by
  unfold ExtendsMatching
  infer_instance

private lemma expand_mutual_factor (c : ℝ) (f : α → Option β) (g : β → Option α) :
    (1 + c) ^ (mutualLeft f g).card =
      ∑ h ∈ Finset.univ.filter (fun h : α → Option β => IsMatching h ∧ ExtendsMatching h f g),
        c ^ (activeLeft h).card := by
  have hpow : (1 + c) ^ (mutualLeft f g).card =
      ∑ S ∈ (mutualLeft f g).powerset, c ^ S.card := by
    have h1 : (1 + c) ^ (mutualLeft f g).card = ∏ _i ∈ mutualLeft f g, (1 + c) := by
      simp
    rw [h1, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ => by simp
  rw [hpow]
  let restrict : Finset α → (α → Option β) := fun S i => if i ∈ S then f i else none
  refine Finset.sum_nbij restrict ?_ ?_ ?_ ?_
  · intro S hS
    have hS_sub : S ⊆ mutualLeft f g := Finset.mem_powerset.mp hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro i₁ i₂ j h1 h2
      have hi₁ : i₁ ∈ S := by
        by_contra hnot
        simp [restrict, hnot] at h1
      have hi₂ : i₂ ∈ S := by
        by_contra hnot
        simp [restrict, hnot] at h2
      have hf₁ : f i₁ = some j := by simpa [restrict, hi₁] using h1
      have hf₂ : f i₂ = some j := by simpa [restrict, hi₂] using h2
      obtain ⟨j₁, hf₁', hg₁⟩ := (Finset.mem_filter.mp (hS_sub hi₁)).2
      obtain ⟨j₂, hf₂', hg₂⟩ := (Finset.mem_filter.mp (hS_sub hi₂)).2
      have hj₁ : j₁ = j := Option.some.inj (hf₁'.symm.trans hf₁)
      have hj₂ : j₂ = j := Option.some.inj (hf₂'.symm.trans hf₂)
      subst hj₁ hj₂
      exact Option.some.inj (hg₁.symm.trans hg₂)
    · intro i j hij
      have hi : i ∈ S := by
        by_contra hnot
        simp [restrict, hnot] at hij
      have hfi : f i = some j := by simpa [restrict, hi] using hij
      obtain ⟨j', hfj', hgj'⟩ := (Finset.mem_filter.mp (hS_sub hi)).2
      have hjj' : j' = j := Option.some.inj (hfj'.symm.trans hfi)
      subst hjj'
      exact ⟨hfi, hgj'⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have hS₁_sub : S₁ ⊆ mutualLeft f g := Finset.mem_powerset.mp hS₁
    have hS₂_sub : S₂ ⊆ mutualLeft f g := Finset.mem_powerset.mp hS₂
    ext i
    have hi := congrFun heq i
    dsimp only [restrict] at hi
    constructor
    · intro h1
      by_contra h2
      simp only [h1, ↓reduceIte, h2] at hi
      obtain ⟨j, hfj, -⟩ := (Finset.mem_filter.mp (hS₁_sub h1)).2
      rw [hfj] at hi
      cases hi
    · intro h2
      by_contra h1
      simp only [h1, ↓reduceIte, h2] at hi
      obtain ⟨j, hfj, -⟩ := (Finset.mem_filter.mp (hS₂_sub h2)).2
      rw [hfj] at hi
      cases hi
  · intro h hh
    obtain ⟨_, hmatch, hext⟩ := Finset.mem_filter.mp hh
    refine ⟨activeLeft h, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_powerset]
      intro i hi
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨j, hext i j hj⟩⟩
    · funext i
      dsimp only [restrict]
      cases hhi : h i with
      | none =>
        have hnot : i ∉ activeLeft h := by simp [activeLeft, hhi]
        simp [hnot]
      | some j =>
        have hmem : i ∈ activeLeft h := by simp [activeLeft, hhi]
        simp [hmem, (hext i j hhi).1]
  · intro S hS
    have hS_sub : S ⊆ mutualLeft f g := Finset.mem_powerset.mp hS
    have hact : activeLeft (restrict S) = S := by
      ext i
      simp only [activeLeft, Finset.mem_filter, Finset.mem_univ, true_and, restrict]
      by_cases hi : i ∈ S
      · obtain ⟨j, hfj, -⟩ := (Finset.mem_filter.mp (hS_sub hi)).2
        simp [hi, hfj]
      · simp [hi]
    rw [hact]

/-- **Lemma 2 (Directed-cycle upper bound)**: for every `t` with `0 < t`, `2 ≤ t²`, and `t ≤ 2`,
the real part of `per (B ⊙ B̄)` for `B = bipartiteBlock X` is bounded above by the row product
`∏ i, (1 + (t - 1) r_i + (2 - t) s_i)`. -/
theorem hadamard_star_bipartiteBlock_permanent_le
    {X : Matrix α β ℂ} (hB : (bipartiteBlock X).PosSemidef)
    {t : ℝ} (ht0 : 0 < t) (ht2 : 2 ≤ t ^ 2) (ht_le : t ≤ 2) :
    ((bipartiteBlock X ⊙ (bipartiteBlock X).map star).permanent).re ≤
      ∏ i : α, (1 + (t - 1) * rowWeightSum X i + (2 - t) * rowWeightSqSum X i) := by
  have ht1 : 1 ≤ t := by nlinarith
  let c : ℝ := (2 - t) / t
  have h2t_eq : 2 / t = 1 + c := by
    dsimp only [c]
    field_simp [ht0.ne']
    ring
  rw [hadamard_star_permanent_eq_expected_compatible]
  -- Step 1: apply the pointwise cycle-charge bound inside the expectation.
  have hstep1 :
      (∑ f : α → Option β, ∑ g : β → Option α,
        choicePMF X f g * ((compatiblePerms f g).card : ℝ)) ≤
      ∑ f : α → Option β, ∑ g : β → Option α,
        choicePMF X f g * (t ^ (activeLeft f).card * (1 + c) ^ (mutualLeft f g).card) := by
    refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun g _ => ?_
    rw [← h2t_eq]
    exact mul_le_mul_of_nonneg_left (card_compatiblePerms_le ht0 ht2 ht_le f g)
      (choicePMF_nonneg hB f g)
  -- Step 2: expand `(1 + c) ^ M` over matchings `h` and swap the summation order.
  let term : α → Option β → ℝ := fun i o =>
    match o with
    | none => 1 + (t - 1) * rowWeightSum X i
    | some j => (2 - t) * (‖X i j‖ ^ 2) ^ 2
  have hstep2 :
      (∑ f : α → Option β, ∑ g : β → Option α,
        choicePMF X f g * (t ^ (activeLeft f).card * (1 + c) ^ (mutualLeft f g).card)) =
      ∑ h ∈ Finset.univ.filter (IsMatching (α := α) (β := β)), ∏ i : α, term i (h i) := by
    have hexpand :
        (∑ f : α → Option β, ∑ g : β → Option α,
          choicePMF X f g * (t ^ (activeLeft f).card * (1 + c) ^ (mutualLeft f g).card)) =
        ∑ h ∈ Finset.univ.filter (IsMatching (α := α) (β := β)),
          c ^ (activeLeft h).card *
          ∑ f : α → Option β, ∑ g : β → Option α,
            if ExtendsMatching h f g then
              choicePMF X f g * t ^ (activeLeft f).card
            else 0 := by
      calc
        (∑ f : α → Option β, ∑ g : β → Option α,
            choicePMF X f g * (t ^ (activeLeft f).card * (1 + c) ^ (mutualLeft f g).card))
            = ∑ f : α → Option β, ∑ g : β → Option α,
                ∑ h ∈ Finset.univ.filter (IsMatching (α := α) (β := β)),
                  if ExtendsMatching h f g then
                    c ^ (activeLeft h).card * (choicePMF X f g * t ^ (activeLeft f).card)
                  else 0 := by
              refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
              rw [expand_mutual_factor c f g, Finset.mul_sum, Finset.mul_sum]
              rw [← Finset.sum_filter]
              have hfilt :
                  (Finset.univ.filter (IsMatching (α := α) (β := β))).filter
                      (fun h => ExtendsMatching h f g) =
                    Finset.univ.filter (fun h => IsMatching h ∧ ExtendsMatching h f g) := by
                ext h; simp
              rw [hfilt]
              refine Finset.sum_congr rfl fun h _ => by ring
        _ = ∑ f : α → Option β, ∑ h ∈ Finset.univ.filter (IsMatching (α := α) (β := β)),
                ∑ g : β → Option α,
                  if ExtendsMatching h f g then
                    c ^ (activeLeft h).card * (choicePMF X f g * t ^ (activeLeft f).card)
                  else 0 := by
              refine Finset.sum_congr rfl fun f _ => Finset.sum_comm
        _ = ∑ h ∈ Finset.univ.filter (IsMatching (α := α) (β := β)),
                ∑ f : α → Option β, ∑ g : β → Option α,
                  if ExtendsMatching h f g then
                    c ^ (activeLeft h).card * (choicePMF X f g * t ^ (activeLeft f).card)
                  else 0 := Finset.sum_comm
        _ = ∑ h ∈ Finset.univ.filter (IsMatching (α := α) (β := β)),
                c ^ (activeLeft h).card *
                ∑ f : α → Option β, ∑ g : β → Option α,
                  if ExtendsMatching h f g then
                    choicePMF X f g * t ^ (activeLeft f).card
                  else 0 := by
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun f _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun g _ => ?_
              split_ifs <;> ring
    rw [hexpand]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hmatch : IsMatching h := (Finset.mem_filter.mp hh).2
    -- Factor the `(f, g)`-sum for a fixed matching `h`.
    let condL : α → Option β → Prop := fun i o =>
      match h i with
      | none => True
      | some j => o = some j
    let condR : β → Option α → Prop := fun j o =>
      ∀ i : α, h i = some j → o = some i
    have hiff : ∀ f g, ExtendsMatching h f g ↔ (∀ i, condL i (f i)) ∧ (∀ j, condR j (g j)) := by
      intro f g
      constructor
      · intro hext
        constructor
        · intro i
          dsimp only [condL]
          cases hhi : h i with
          | none => trivial
          | some j => exact (hext i j hhi).1
        · intro j i hhi
          exact (hext i j hhi).2
      · rintro ⟨hL, hR⟩ i j hhi
        have hi := hL i
        dsimp only [condL] at hi
        rw [hhi] at hi
        exact ⟨hi, hR j i hhi⟩
    have hpow_f : ∀ f : α → Option β,
        (∏ i : α, choiceProbL X i (f i)) * t ^ (activeLeft f).card =
          ∏ i : α, choiceProbL X i (f i) * (if (f i).isSome then t else 1) := by
      intro f
      rw [Finset.prod_mul_distrib]
      congr 1
      simp [activeLeft, Finset.prod_ite]
    classical
    have hfact :
        (∑ f : α → Option β, ∑ g : β → Option α,
          if ExtendsMatching h f g then choicePMF X f g * t ^ (activeLeft f).card else 0) =
        (∏ i : α, ∑ o : Option β,
            if condL i o then choiceProbL X i o * (if o.isSome then t else 1) else 0) *
        (∏ j : β, ∑ o : Option α, if condR j o then choiceProbR X j o else 0) := by
      rw [Fintype.prod_sum, Fintype.prod_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
      by_cases hL : ∀ i, condL i (f i)
      · by_cases hR : ∀ j, condR j (g j)
        · have hext : ExtendsMatching h f g := (hiff f g).mpr ⟨hL, hR⟩
          simp only [hext, ↓reduceIte, choicePMF]
          have h1 : (∏ i : α, choiceProbL X i (f i)) * (∏ j : β, choiceProbR X j (g j)) *
              t ^ (activeLeft f).card =
              ((∏ i : α, choiceProbL X i (f i)) * t ^ (activeLeft f).card) *
                (∏ j : β, choiceProbR X j (g j)) := by ring
          rw [h1, hpow_f]
          congr 1
          · exact Finset.prod_congr rfl fun i _ => by simp [hL i]
          · exact Finset.prod_congr rfl fun j _ => by simp [hR j]
        · have hne : ¬ ExtendsMatching h f g := fun he => hR ((hiff f g).mp he).2
          push Not at hR
          obtain ⟨j, hj⟩ := hR
          simp only [hne, ↓reduceIte]
          have h0 : ∏ k : β, (if condR k (g k) then choiceProbR X k (g k) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
          rw [h0, mul_zero]
      · have hne : ¬ ExtendsMatching h f g := fun he => hL ((hiff f g).mp he).1
        push Not at hL
        obtain ⟨i, hi⟩ := hL
        simp only [hne, ↓reduceIte]
        have h0 : ∏ k : α,
            (if condL k (f k) then choiceProbL X k (f k) * (if (f k).isSome then t else 1) else 0)
            = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        rw [h0, zero_mul]
    rw [hfact]
    -- Evaluate the right-hand product over `β` by transferring matched vertices back to `activeLeft h`.
    have hR_prod :
        (∏ j : β, ∑ o : Option α, if condR j o then choiceProbR X j o else 0) =
          ∏ i : α, match h i with | none => 1 | some j => ‖X i j‖ ^ 2 := by
      classical
      let matchedR : Finset β := Finset.univ.filter fun j => ∃ i : α, h i = some j
      have hfactorR : ∀ j : β,
          (∑ o : Option α, if condR j o then choiceProbR X j o else 0) =
            if j ∈ matchedR then
              ∑ o : Option α, if condR j o then choiceProbR X j o else 0
            else 1 := by
        intro j
        by_cases hj : j ∈ matchedR
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          have hnone : ∀ i : α, h i ≠ some j := by
            intro i hi
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i, hi⟩⟩)
          have hcond : ∀ o : Option α, condR j o := fun o i hi => False.elim (hnone i hi)
          simp only [hcond, ↓reduceIte]
          exact sum_choiceProbR X j
      rw [Finset.prod_congr rfl fun j _ => hfactorR j, Finset.prod_ite, Finset.prod_const_one,
        mul_one]
      have hfilt_eq : Finset.univ.filter (fun j => j ∈ matchedR) = matchedR := by
        ext j; simp
      rw [hfilt_eq]
      have hL_restrict :
          (∏ i : α, match h i with | none => (1 : ℝ) | some j => ‖X i j‖ ^ 2) =
            ∏ i ∈ activeLeft h, match h i with | none => (1 : ℝ) | some j => ‖X i j‖ ^ 2 := by
        symm
        refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
        have hnone : h i = none := by
          simpa [activeLeft, Option.isSome_iff_ne_none] using hi
        simp [hnone]
      rw [hL_restrict]
      symm
      refine Finset.prod_bij (fun i hi => (h i).get (Finset.mem_filter.mp hi).2) ?_ ?_ ?_ ?_
      · intro i hi
        obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
        have hget : (h i).get (Finset.mem_filter.mp hi).2 = j := by simp [hj]
        rw [hget]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i, hj⟩⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        obtain ⟨j₁, hj₁⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi₁).2
        obtain ⟨j₂, hj₂⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi₂).2
        have hget₁ : (h i₁).get (Finset.mem_filter.mp hi₁).2 = j₁ := by simp [hj₁]
        have hget₂ : (h i₂).get (Finset.mem_filter.mp hi₂).2 = j₂ := by simp [hj₂]
        rw [hget₁, hget₂] at heq
        subst heq
        exact hmatch i₁ i₂ j₁ hj₁ hj₂
      · intro j hj
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hj).2
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hi]⟩, ?_⟩
        simp [hi]
      · intro i hi
        obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
        have hget : (h i).get (Finset.mem_filter.mp hi).2 = j := by simp [hj]
        rw [hget]
        simp only [hj]
        have hcond : ∀ o : Option α, condR j o ↔ o = some i := by
          intro o
          constructor
          · intro hc; exact hc i hj
          · rintro rfl i' hi'
            rw [hmatch i' i j hi' hj]
        simp only [hcond]
        rw [Finset.sum_ite_eq' Finset.univ (some i)]
        simp [choiceProbR]
    -- Evaluate each factor of the left-hand product over `α`.
    have hL_eval : ∀ i : α,
        (∑ o : Option β,
          if condL i o then choiceProbL X i o * (if o.isSome then t else 1) else 0) =
        match h i with
        | none => 1 + (t - 1) * rowWeightSum X i
        | some j => ‖X i j‖ ^ 2 * t := by
      intro i
      cases hhi : h i with
      | none =>
        have hcond : ∀ o, condL i o := fun o => by simp [condL, hhi]
        simp only [hcond, ↓reduceIte]
        rw [Fintype.sum_option]
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, mul_one, Option.isSome_some,
          choiceProbL, ← Finset.sum_mul]
        change (1 - rowWeightSum X i) + rowWeightSum X i * t = 1 + (t - 1) * rowWeightSum X i
        ring
      | some j =>
        have hcond : ∀ o, condL i o ↔ o = some j := fun o => by simp [condL, hhi]
        simp only [hcond]
        rw [Finset.sum_ite_eq' Finset.univ (some j)]
        simp [choiceProbL]
    -- Combine `c ^ |activeLeft h|`, the `L`-product, and the `R`-product entry by entry over `α`.
    have hc_prod : c ^ (activeLeft h).card =
        ∏ i : α, match h i with | none => (1 : ℝ) | some _ => c := by
      have h1 : c ^ (activeLeft h).card = ∏ i : α, if (h i).isSome then c else 1 := by
        simp [activeLeft, Finset.prod_ite]
      rw [h1]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases h i <;> simp
    rw [hR_prod, hc_prod, Finset.prod_congr rfl (fun i _ => hL_eval i),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases h i with
    | none => simp [term]
    | some j =>
      simp only [term, c]
      field_simp [ht0.ne']
  -- Step 3: drop the matching restriction (all terms are nonnegative) and factor via `Fintype.prod_sum`.
  have hstep3 :
      (∑ h ∈ Finset.univ.filter (IsMatching (α := α) (β := β)), ∏ i : α, term i (h i)) ≤
      ∏ i : α, (1 + (t - 1) * rowWeightSum X i + (2 - t) * rowWeightSqSum X i) := by
    have hterm_nonneg : ∀ i o, 0 ≤ term i o := by
      intro i o
      cases o with
      | none =>
        dsimp only [term]
        have hr := rowWeightSum_nonneg X i
        nlinarith
      | some j =>
        dsimp only [term]
        exact mul_nonneg (sub_nonneg.mpr ht_le) (sq_nonneg _)
    have hdrop :
        (∑ h ∈ Finset.univ.filter (IsMatching (α := α) (β := β)), ∏ i : α, term i (h i)) ≤
        ∑ h : α → Option β, ∏ i : α, term i (h i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun h _ _ =>
        Finset.prod_nonneg fun i _ => hterm_nonneg i (h i)
    calc
      (∑ h ∈ Finset.univ.filter (IsMatching (α := α) (β := β)), ∏ i : α, term i (h i))
          ≤ ∑ h : α → Option β, ∏ i : α, term i (h i) := hdrop
      _ = ∏ i : α, ∑ o : Option β, term i o := (Fintype.prod_sum term).symm
      _ = ∏ i : α, (1 + (t - 1) * rowWeightSum X i + (2 - t) * rowWeightSqSum X i) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [Fintype.sum_option]
            simp only [term, ← Finset.mul_sum, rowWeightSqSum]
  linarith [hstep1, hstep2, hstep3]

end MatchingExpansion

end TruthMines.Results.CholletBipartiteCorrelations
