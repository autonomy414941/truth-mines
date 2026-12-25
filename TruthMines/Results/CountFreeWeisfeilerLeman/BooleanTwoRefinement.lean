module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Log
public import TruthMines.Results.CountFreeWeisfeilerLeman.AuxTriangleBound

/-!
# Upper Bound `15 n² / log₂ n` on Boolean-Multiplicative `2`-Refinement Sequences

Establishes a direct, game-free, non-asymptotic upper bound `m ≤ 15 * n ^ 2 / Nat.log 2 n`
(`n = |V| ≥ 2`) on the length `m` of every strictly refining sequence `ψ 0, ψ 1, ..., ψ m` of
equality-compatible, converse-equivalent, Boolean-multiplicative pair colorings over `V × V`.

As an observation noted in this formalization, the interactive 2-player game of Sandra Kiefer &
Pascal Schweitzer (*Logical Methods in Computer Science* **15**(2):19, 2019, Sections 3–4) can also
be adapted to yield an asymptotic `O(n² / log n)` bound for such sequences by monotonicity of
clean-up responses. Here we avoid formalizing the two-player game and clean-up strategy altogether:
non-quiet steps—comprising the two endpoint steps (`t = 0` and `t = m - 1`) together with at most
`3 (n - 1)` steps near diagonal vertex splits (`2 + 3 (n - 1) ≤ 3 n` in total for `n ≥ 2`)—are
bounded directly, quiet large splits (`≥ τ`) increase row/column diversity potential by at least
`τ`, and quiet small splits (`< τ`) drive two-step auxiliary-graph triangle closure
`triComplete (auxGraphOf 𝒯 ψ₀) ≤ auxGraphOf 𝒯 ψ₂`, bounded via `2`-spaced subsequence extraction
and `AuxTriangleBound`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.CountFreeWeisfeilerLeman

/-! ## Laminar Family Cardinality Bound `≤ 2 |S| - 1` (Nonempty Finite `S`, Nonempty Members) -/

section Laminar

variable {V : Type} [DecidableEq V]

/-- A finite family `ℱ` of subsets of `V` is laminar if any two intersecting members are
comparable under inclusion. -/
def IsLaminarFamily (ℱ : Finset (Finset V)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A

private lemma laminar_card_le_aux :
    ∀ (k : ℕ) {S : Finset V} {ℱ : Finset (Finset V)},
      S.card = k → S.Nonempty →
      (∀ A ∈ ℱ, A.Nonempty ∧ A ⊆ S) →
      IsLaminarFamily ℱ →
      ℱ.card ≤ 2 * S.card - 1
  | 0, S, _, hk, hSne, _, _ => by
    exact False.elim (Nat.ne_of_gt hSne.card_pos hk)
  | k + 1, S, ℱ, hk, hSne, hsub, hlam => by
    let ℱ' := ℱ.erase S
    have hcard_erase : ℱ.card ≤ ℱ'.card + 1 := by
      by_cases hS : S ∈ ℱ
      · have h1 : (ℱ.erase S).card + 1 = ℱ.card := Finset.card_erase_add_one hS
        dsimp [ℱ']
        omega
      · simp [ℱ', Finset.erase_eq_of_notMem hS]
    by_cases hℱ' : ℱ'.Nonempty
    · rcases Finset.exists_max_image ℱ' Finset.card hℱ' with ⟨M₁, hM₁_mem, hM₁_max⟩
      have hM₁_in : M₁ ∈ ℱ := Finset.mem_of_mem_erase hM₁_mem
      have hM₁_ne : M₁.Nonempty := (hsub M₁ hM₁_in).1
      have hM₁_sub : M₁ ⊆ S := (hsub M₁ hM₁_in).2
      have hM₁_ne_S : M₁ ≠ S := (Finset.mem_erase.mp hM₁_mem).1
      have hM₁_lt : M₁.card < S.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hM₁_sub, hM₁_ne_S⟩)
      -- Every `A ∈ ℱ'` either lies in `M₁` or is disjoint from `M₁` (hence lies in `S \ M₁`)
      let ℱ₁ := ℱ'.filter (fun A => A ⊆ M₁)
      let ℱ₂ := ℱ'.filter (fun A => A ⊆ S \ M₁)
      have hsplit : ℱ' ⊆ ℱ₁ ∪ ℱ₂ := by
        intro A hA
        rw [Finset.mem_union]
        by_cases hinter : (A ∩ M₁).Nonempty
        · refine Or.inl (Finset.mem_filter.mpr ⟨hA, ?_⟩)
          rcases hlam A (Finset.mem_of_mem_erase hA) M₁ hM₁_in hinter with hAM | hMA
          · exact hAM
          · have hle : A.card ≤ M₁.card := hM₁_max A hA
            exact (Finset.eq_of_subset_of_card_le hMA hle).symm.subset
        · refine Or.inr (Finset.mem_filter.mpr ⟨hA, ?_⟩)
          rw [Finset.not_nonempty_iff_eq_empty] at hinter
          intro x hx
          rw [Finset.mem_sdiff]
          refine ⟨(hsub A (Finset.mem_of_mem_erase hA)).2 hx, fun hxM => ?_⟩
          have : x ∈ A ∩ M₁ := Finset.mem_inter.mpr ⟨hx, hxM⟩
          rw [hinter] at this
          exact Finset.notMem_empty x this
      have hℱ'_le : ℱ'.card ≤ ℱ₁.card + ℱ₂.card :=
        le_trans (Finset.card_le_card hsplit) (Finset.card_union_le ℱ₁ ℱ₂)
      have hlam₁ : IsLaminarFamily ℱ₁ := fun A hA B hB =>
        hlam A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1)
             B (Finset.mem_of_mem_erase (Finset.mem_filter.mp hB).1)
      have hsub₁ : ∀ A ∈ ℱ₁, A.Nonempty ∧ A ⊆ M₁ := fun A hA =>
        ⟨(hsub A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1)).1,
          (Finset.mem_filter.mp hA).2⟩
      have hbound₁ : ℱ₁.card ≤ 2 * M₁.card - 1 :=
        laminar_card_le_aux M₁.card rfl hM₁_ne hsub₁ hlam₁
      by_cases hℱ₂ : ℱ₂.Nonempty
      · rcases hℱ₂ with ⟨A₂, hA₂⟩
        have hSdiff_ne : (S \ M₁).Nonempty :=
          (hsub A₂ (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA₂).1)).1.mono
            (Finset.mem_filter.mp hA₂).2
        have hSdiff_card : (S \ M₁).card + M₁.card = S.card :=
          Finset.card_sdiff_add_card_eq_card hM₁_sub
        have hM₁_pos : 1 ≤ M₁.card := hM₁_ne.card_pos
        have hSdiff_pos : 1 ≤ (S \ M₁).card := hSdiff_ne.card_pos
        have hlam₂ : IsLaminarFamily ℱ₂ := fun A hA B hB =>
          hlam A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1)
               B (Finset.mem_of_mem_erase (Finset.mem_filter.mp hB).1)
        have hsub₂ : ∀ A ∈ ℱ₂, A.Nonempty ∧ A ⊆ S \ M₁ := fun A hA =>
          ⟨(hsub A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1)).1,
            (Finset.mem_filter.mp hA).2⟩
        have hbound₂ : ℱ₂.card ≤ 2 * (S \ M₁).card - 1 :=
          laminar_card_le_aux (S \ M₁).card rfl hSdiff_ne hsub₂ hlam₂
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hℱ₂
        have hℱ₂_zero : ℱ₂.card = 0 := by simp [hℱ₂]
        have hM₁_pos : 1 ≤ M₁.card := hM₁_ne.card_pos
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hℱ'
      have h0 : ℱ'.card = 0 := by simp [hℱ']
      have hSpos : 1 ≤ S.card := hSne.card_pos
      omega
termination_by k => k

lemma laminarFamily_card_le [Fintype V] [Nonempty V] (ℱ : Finset (Finset V))
    (hne : ∀ A ∈ ℱ, A.Nonempty) (hlam : IsLaminarFamily ℱ) :
    ℱ.card ≤ 2 * Fintype.card V - 1 := by
  have hUnivNe : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  have h := laminar_card_le_aux (Fintype.card V) (S := Finset.univ) (ℱ := ℱ)
    Finset.card_univ hUnivNe (fun A hA => ⟨hne A hA, Finset.subset_univ A⟩) hlam
  simpa only [Finset.card_univ] using h

end Laminar

/-! ## Boolean-Multiplicative `2`-Refinement Sequences and Color-Unions -/

/-- `ψ'` refines `ψ` on `V × V`. -/
def PairRefines {V C C' : Type} (ψ' : V × V → C') (ψ : V × V → C) : Prop :=
  ∀ p q : V × V, ψ' p = ψ' q → ψ p = ψ q

/-- `ψ'` strictly refines `ψ` on `V × V`. -/
def PairStrictlyRefines {V C C' : Type} (ψ' : V × V → C') (ψ : V × V → C) : Prop :=
  PairRefines ψ' ψ ∧ ∃ p q : V × V, ψ p = ψ q ∧ ψ' p ≠ ψ' q

/-- Pair coloring compatibility with equality: diagonal colors never occur off the diagonal. -/
def IsEqualityCompatible2 {V C : Type} (ψ : V × V → C) : Prop :=
  ∀ u x y : V, ψ (u, u) = ψ (x, y) → x = y

/-- Pair coloring converse equivalence (2D shufflability under swapping coordinates). -/
def IsConverseEquiv2 {V C : Type} (ψ : V × V → C) : Prop :=
  ∀ u v x y : V, ψ (u, v) = ψ (x, y) → ψ (v, u) = ψ (y, x)

/-- One Boolean-multiplicative (count-free `2`-WL) refinement step `ψ → ψ'`. -/
def IsBooleanMultStep {V C C' : Type} (ψ : V × V → C) (ψ' : V × V → C') : Prop :=
  PairRefines ψ' ψ ∧
  ∀ u v u' v' w : V,
    ψ' (u, v) = ψ' (u', v') →
      ∃ w' : V, ψ (u, w) = ψ (u', w') ∧ ψ (w, v) = ψ (w', v')

/-- A strictly refining sequence `ψ 0, ..., ψ m` of equality-compatible, converse-equivalent,
Boolean-multiplicative pair colorings over `V`. -/
structure IsBooleanTwoRefinementSeq {V : Type} {m : ℕ} {C : Fin (m + 1) → Type}
    (ψ : (s : Fin (m + 1)) → V × V → C s) : Prop where
  eqCompat : ∀ s : Fin (m + 1), IsEqualityCompatible2 (ψ s)
  converse : ∀ s : Fin (m + 1), IsConverseEquiv2 (ψ s)
  strictStep : ∀ t : ℕ, (ht : t + 1 ≤ m) →
    PairStrictlyRefines (ψ ⟨t + 1, by omega⟩) (ψ ⟨t, by omega⟩)
  boolStep : ∀ t : ℕ, (ht : t + 1 ≤ m) →
    IsBooleanMultStep (ψ ⟨t, by omega⟩) (ψ ⟨t + 1, by omega⟩)

/-- Binary predicate `R : V → V → Prop` is a union of color classes of `ψ`. -/
def IsColorUnion {V C : Type} (ψ : V × V → C) (R : V → V → Prop) : Prop :=
  ∀ u v u' v' : V, ψ (u, v) = ψ (u', v') → R u v → R u' v'

/-- Boolean matrix product `(R₁ ⊙ R₂) u v ↔ ∃ w, R₁ u w ∧ R₂ w v`. -/
def boolMulRel {V : Type} (R₁ R₂ : V → V → Prop) (u v : V) : Prop :=
  ∃ w : V, R₁ u w ∧ R₂ w v

lemma isColorUnion_mono {V C C' : Type} {ψ : V × V → C} {ψ' : V × V → C'}
    (href : PairRefines ψ' ψ) {R : V → V → Prop} (hR : IsColorUnion ψ R) :
    IsColorUnion ψ' R :=
  fun u v u' v' heq h => hR u v u' v' (href (u, v) (u', v') heq) h

lemma isColorUnion_true {V C : Type} (ψ : V × V → C) :
    IsColorUnion ψ (fun _ _ => True) :=
  fun _ _ _ _ _ _ => trivial

lemma isColorUnion_not {V C : Type} {ψ : V × V → C} {R : V → V → Prop} (hR : IsColorUnion ψ R) :
    IsColorUnion ψ (fun u v => ¬ R u v) :=
  fun u v u' v' heq hnot hu' => hnot (hR u' v' u v heq.symm hu')

lemma isColorUnion_and {V C : Type} {ψ : V × V → C} {R₁ R₂ : V → V → Prop}
    (h₁ : IsColorUnion ψ R₁) (h₂ : IsColorUnion ψ R₂) :
    IsColorUnion ψ (fun u v => R₁ u v ∧ R₂ u v) :=
  fun u v u' v' heq h => ⟨h₁ u v u' v' heq h.1, h₂ u v u' v' heq h.2⟩

lemma isColorUnion_transpose {V C : Type} {ψ : V × V → C} (hconv : IsConverseEquiv2 ψ)
    {R : V → V → Prop} (hR : IsColorUnion ψ R) :
    IsColorUnion ψ (fun u v => R v u) :=
  fun u v u' v' heq h => hR v u v' u' (hconv u v u' v' heq) h

lemma isColorUnion_boolMul {V C C' : Type} {ψ : V × V → C} {ψ' : V × V → C'}
    (hstep : IsBooleanMultStep ψ ψ') {R₁ R₂ : V → V → Prop}
    (h₁ : IsColorUnion ψ R₁) (h₂ : IsColorUnion ψ R₂) :
    IsColorUnion ψ' (boolMulRel R₁ R₂) := by
  intro u v u' v' heq ⟨w, hw1, hw2⟩
  rcases hstep.2 u v u' v' w heq with ⟨w', heq1, heq2⟩
  exact ⟨w', h₁ u w u' w' heq1 hw1, h₂ w v w' v' heq2 hw2⟩

/-! ## Diagonal Vertex Partitions, Quiet Steps, and Row/Column Potentials -/

section SequenceAnalysis

variable {V : Type} [Fintype V]

/-- Diagonal vertex class of `x : V` under `ψ`. -/
def diagClass {C : Type} [DecidableEq C] (ψ : V × V → C) (x : V) : Finset V :=
  Finset.univ.filter (fun y => ψ (y, y) = ψ (x, x))

/-- Family of all diagonal vertex classes induced by `ψ`. -/
def diagPartition [DecidableEq V] {C : Type} [DecidableEq C] (ψ : V × V → C) :
    Finset (Finset V) :=
  Finset.univ.image (diagClass ψ)

lemma self_mem_diagClass {C : Type} [DecidableEq C] (ψ : V × V → C) (x : V) :
    x ∈ diagClass ψ x := by
  simp [diagClass]

lemma diagClass_eq_iff {C : Type} [DecidableEq C] (ψ : V × V → C) (x y : V) :
    diagClass ψ x = diagClass ψ y ↔ ψ (x, x) = ψ (y, y) := by
  constructor
  · intro h
    have hx : x ∈ diagClass ψ y := h ▸ self_mem_diagClass ψ x
    simpa [diagClass] using hx
  · intro h
    ext z
    simp [diagClass, h]

lemma diagClass_subset_of_refines {C C' : Type} [DecidableEq C] [DecidableEq C']
    {ψ : V × V → C} {ψ' : V × V → C'} (href : PairRefines ψ' ψ) (x : V) :
    diagClass ψ' x ⊆ diagClass ψ x := by
  intro y hy
  simp only [diagClass, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  exact href (y, y) (x, x) hy

private lemma card_image_le_of_factor {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : V → α} {g : V → β} (hfg : ∀ x y : V, g x = g y → f x = f y) :
    (Finset.univ.image f).card ≤ (Finset.univ.image g).card := by
  classical
  by_cases hV : Nonempty V
  · rcases hV with ⟨v₀⟩
    let π : β → α := fun b => if h : ∃ x : V, g x = b then f h.choose else f v₀
    have hsub : Finset.univ.image f ⊆ (Finset.univ.image g).image π := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
      refine Finset.mem_image.mpr ⟨g x, Finset.mem_image_of_mem _ (Finset.mem_univ x), ?_⟩
      have hex : ∃ y : V, g y = g x := ⟨x, rfl⟩
      dsimp [π]; rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact hfg hex.choose x hex.choose_spec
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  · have : IsEmpty V := not_nonempty_iff.mp hV
    simp

private lemma card_image_lt_of_factor_split {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : V → α} {g : V → β} (hfg : ∀ x y : V, g x = g y → f x = f y)
    {x₁ x₂ : V} (heq : f x₁ = f x₂) (hne : g x₁ ≠ g x₂) :
    (Finset.univ.image f).card < (Finset.univ.image g).card := by
  classical
  let π : β → α := fun b => if h : ∃ x : V, g x = b then f h.choose else f x₁
  let S := (Finset.univ.image g).erase (g x₂)
  have hsub : Finset.univ.image f ⊆ S.image π := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
    by_cases hx2 : g x = g x₂
    · refine Finset.mem_image.mpr ⟨g x₁, Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ (Finset.mem_univ x₁)⟩, ?_⟩
      have hex : ∃ y : V, g y = g x₁ := ⟨x₁, rfl⟩
      dsimp [π]; rw [dite_eq_left_of_eq_true (eq_true hex)]
      rw [hfg hex.choose x₁ hex.choose_spec, heq, ← hfg x x₂ hx2]
    · refine Finset.mem_image.mpr ⟨g x, Finset.mem_erase.mpr ⟨hx2, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩, ?_⟩
      have hex : ∃ y : V, g y = g x := ⟨x, rfl⟩
      dsimp [π]; rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact hfg hex.choose x hex.choose_spec
  have hgx2_mem : g x₂ ∈ Finset.univ.image g := Finset.mem_image_of_mem _ (Finset.mem_univ x₂)
  have hS_lt : S.card < (Finset.univ.image g).card := Finset.card_erase_lt_of_mem hgx2_mem
  exact lt_of_le_of_lt (le_trans (Finset.card_le_card hsub) Finset.card_image_le) hS_lt

lemma diagPartition_card_le_of_refines [DecidableEq V] {C C' : Type} [DecidableEq C] [DecidableEq C']
    {ψ : V × V → C} {ψ' : V × V → C'} (href : PairRefines ψ' ψ) :
    (diagPartition ψ).card ≤ (diagPartition ψ').card := by
  refine card_image_le_of_factor (fun x y hxy => ?_)
  rw [diagClass_eq_iff] at hxy ⊢
  exact href (x, x) (y, y) hxy

lemma diagClass_eq_of_diagPartition_card_eq [DecidableEq V]
    {C C' : Type} [DecidableEq C] [DecidableEq C']
    {ψ : V × V → C} {ψ' : V × V → C'} (href : PairRefines ψ' ψ)
    (hcard : (diagPartition ψ).card = (diagPartition ψ').card) (x : V) :
    diagClass ψ' x = diagClass ψ x := by
  by_contra hne
  have hssub : diagClass ψ' x ⊂ diagClass ψ x :=
    Finset.ssubset_iff_subset_ne.mpr ⟨diagClass_subset_of_refines href x, hne⟩
  rcases Finset.exists_of_ssubset hssub with ⟨y, hy_in, hy_out⟩
  have h_eq_old : diagClass ψ x = diagClass ψ y :=
    ((diagClass_eq_iff ψ y x).mpr (by simpa [diagClass] using hy_in)).symm
  have h_ne_new : diagClass ψ' x ≠ diagClass ψ' y := fun h =>
    hy_out (h ▸ self_mem_diagClass ψ' y)
  have hlt : (diagPartition ψ).card < (diagPartition ψ').card :=
    card_image_lt_of_factor_split
      (fun a b hab => (diagClass_eq_iff ψ a b).mpr (href (a, a) (b, b) ((diagClass_eq_iff ψ' a b).mp hab)))
      h_eq_old h_ne_new
  omega

/-- Row + column color-diversity potential `f(ψ) ≤ 2 |V|²`. -/
def rowColPotential {C : Type} [DecidableEq C] (ψ : V × V → C) : ℕ :=
  Finset.univ.sum (fun u : V => (Finset.univ.image (fun w : V => ψ (u, w))).card) +
  Finset.univ.sum (fun v : V => (Finset.univ.image (fun w : V => ψ (w, v))).card)

lemma rowColPotential_le {C : Type} [DecidableEq C] (ψ : V × V → C) :
    rowColPotential ψ ≤ 2 * (Fintype.card V) ^ 2 := by
  have hrow : Finset.univ.sum (fun u : V => (Finset.univ.image (fun w : V => ψ (u, w))).card) ≤
      (Fintype.card V) ^ 2 := by
    calc Finset.univ.sum (fun u : V => (Finset.univ.image (fun w : V => ψ (u, w))).card)
      _ ≤ Finset.univ.sum (fun _ : V => (Finset.univ : Finset V).card) :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = (Fintype.card V) ^ 2 := by simp [sq]
  have hcol : Finset.univ.sum (fun v : V => (Finset.univ.image (fun w : V => ψ (w, v))).card) ≤
      (Fintype.card V) ^ 2 := by
    calc Finset.univ.sum (fun v : V => (Finset.univ.image (fun w : V => ψ (w, v))).card)
      _ ≤ Finset.univ.sum (fun _ : V => (Finset.univ : Finset V).card) :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = (Fintype.card V) ^ 2 := by simp [sq]
  dsimp [rowColPotential]
  omega

lemma rowColPotential_mono {C C' : Type} [DecidableEq C] [DecidableEq C']
    {ψ : V × V → C} {ψ' : V × V → C'} (href : PairRefines ψ' ψ) :
    rowColPotential ψ ≤ rowColPotential ψ' := by
  have hrow : ∀ u : V,
      (Finset.univ.image (fun w : V => ψ (u, w))).card ≤
        (Finset.univ.image (fun w : V => ψ' (u, w))).card :=
    fun u => card_image_le_of_factor (fun w₁ w₂ h => href (u, w₁) (u, w₂) h)
  have hcol : ∀ v : V,
      (Finset.univ.image (fun w : V => ψ (w, v))).card ≤
        (Finset.univ.image (fun w : V => ψ' (w, v))).card :=
    fun v => card_image_le_of_factor (fun w₁ w₂ h => href (w₁, v) (w₂, v) h)
  exact Nat.add_le_add (Finset.sum_le_sum fun u _ => hrow u) (Finset.sum_le_sum fun v _ => hcol v)

/-! ### Quiet-Step Regularity (Conditions C1 and Count-Free C2) -/

/-- One Boolean-multiplicative step from an equality-compatible coloring ensures that the color of
`(u, v)` determines the previous-step diagonal classes of `u` and `v` (Condition C1). -/
lemma step_determines_prev_diag {C C' : Type} [DecidableEq C]
    {ψ : V × V → C} {ψ' : V × V → C'}
    (heqC : IsEqualityCompatible2 ψ) (hstep : IsBooleanMultStep ψ ψ')
    {u v u' v' : V} (hc : ψ' (u, v) = ψ' (u', v')) :
    diagClass ψ u = diagClass ψ u' ∧ diagClass ψ v = diagClass ψ v' := by
  constructor
  · rcases hstep.2 u v u' v' u hc with ⟨w', huw, _⟩
    have huw_eq : u' = w' := heqC u u' w' huw
    rw [← huw_eq] at huw
    exact (diagClass_eq_iff ψ u u').mpr huw
  · rcases hstep.2 u v u' v' v hc with ⟨w', _, hvw⟩
    have hvw_eq : w' = v' := heqC v w' v' hvw
    rw [hvw_eq] at hvw
    exact (diagClass_eq_iff ψ v v').mpr hvw

/-- If the next Boolean-multiplicative step `ψ → ψ'` does not split the diagonal class of `u` and
`u'`, then `u` and `u'` see the exact same set of row colors and column colors in `ψ`
(Count-Free Condition C2). -/
lemma step_row_col_regular_of_same_next_diag {C C' : Type} [DecidableEq C] [DecidableEq C']
    {ψ : V × V → C} {ψ' : V × V → C'} (hstep : IsBooleanMultStep ψ ψ')
    {u u' : V} (hdiag : diagClass ψ' u = diagClass ψ' u') :
    (∀ w : V, ∃ w' : V, ψ (u, w) = ψ (u', w')) ∧
    (∀ w : V, ∃ w' : V, ψ (w, u) = ψ (w', u')) := by
  have huu' : ψ' (u, u) = ψ' (u', u') := (diagClass_eq_iff ψ' u u').mp hdiag
  refine ⟨fun w => ?_, fun w => ?_⟩
  · rcases hstep.2 u u u' u' w huu' with ⟨w', h1, _⟩
    exact ⟨w', h1⟩
  · rcases hstep.2 u u u' u' w huu' with ⟨w', _, h2⟩
    exact ⟨w', h2⟩

/-- At a quiet step where `diagClass` is unchanged across `ψ₀ → ψ₁ → ψ₂ → ψ₃`, if a color class
incident to a vertex class of cardinality `≥ τ` splits in `ψ₁ → ψ₂`, then `rowColPotential`
increases by at least `τ`. -/
lemma rowColPotential_jump_of_large_split [DecidableEq V] {C₀ C₁ C₂ C₃ : Type}
    [DecidableEq C₀] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq C₃]
    {ψ₀ : V × V → C₀} {ψ₁ : V × V → C₁} {ψ₂ : V × V → C₂} {ψ₃ : V × V → C₃}
    (heq₀ : IsEqualityCompatible2 ψ₀)
    (h01 : IsBooleanMultStep ψ₀ ψ₁) (h12 : IsBooleanMultStep ψ₁ ψ₂) (h23 : IsBooleanMultStep ψ₂ ψ₃)
    (hdiag01 : ∀ x : V, diagClass ψ₁ x = diagClass ψ₀ x)
    (hdiag12 : ∀ x : V, diagClass ψ₂ x = diagClass ψ₁ x)
    (hdiag23 : ∀ x : V, diagClass ψ₃ x = diagClass ψ₂ x)
    {τ : ℕ} {u₁ v₁ u₂ v₂ : V}
    (h_same1 : ψ₁ (u₁, v₁) = ψ₁ (u₂, v₂)) (h_diff2 : ψ₂ (u₁, v₁) ≠ ψ₂ (u₂, v₂))
    (hlarge : τ ≤ (diagClass ψ₁ u₁).card ∨ τ ≤ (diagClass ψ₁ v₁).card) :
    rowColPotential ψ₁ + τ ≤ rowColPotential ψ₂ := by
  have hc1 := step_determines_prev_diag heq₀ h01 h_same1
  have hu12_diag1 : diagClass ψ₁ u₁ = diagClass ψ₁ u₂ := by
    rw [hdiag01 u₁, hdiag01 u₂]; exact hc1.1
  have hv12_diag1 : diagClass ψ₁ v₁ = diagClass ψ₁ v₂ := by
    rw [hdiag01 v₁, hdiag01 v₂]; exact hc1.2
  have hrow_mono : ∀ u : V,
      (Finset.univ.image (fun w : V => ψ₁ (u, w))).card ≤
        (Finset.univ.image (fun w : V => ψ₂ (u, w))).card :=
    fun u => card_image_le_of_factor (fun w₁ w₂ h => h12.1 (u, w₁) (u, w₂) h)
  have hcol_mono : ∀ v : V,
      (Finset.univ.image (fun w : V => ψ₁ (w, v))).card ≤
        (Finset.univ.image (fun w : V => ψ₂ (w, v))).card :=
    fun v => card_image_le_of_factor (fun w₁ w₂ h => h12.1 (w₁, v) (w₂, v) h)
  rcases hlarge with hlarge_u | hlarge_v
  · -- Every `u ∈ diagClass ψ₁ u₁` gains at least `+ 1` distinct row color in `ψ₂`
    have hrow_jump : ∀ u ∈ diagClass ψ₁ u₁,
        (Finset.univ.image (fun w : V => ψ₁ (u, w))).card + 1 ≤
          (Finset.univ.image (fun w : V => ψ₂ (u, w))).card := by
      intro u hu
      have hu_eq1 : diagClass ψ₁ u = diagClass ψ₁ u₁ :=
        (diagClass_eq_iff ψ₁ u u₁).mpr (by simpa [diagClass] using hu)
      have hu_diag3_u1 : diagClass ψ₃ u₁ = diagClass ψ₃ u := by
        rw [hdiag23 u₁, hdiag12 u₁, hdiag23 u, hdiag12 u, hu_eq1]
      have hu_diag3_u2 : diagClass ψ₃ u₂ = diagClass ψ₃ u := by
        rw [hdiag23 u₂, hdiag12 u₂, ← hu12_diag1, hdiag23 u, hdiag12 u, hu_eq1]
      rcases (step_row_col_regular_of_same_next_diag h23 hu_diag3_u1).1 v₁ with ⟨w₁, hw₁⟩
      rcases (step_row_col_regular_of_same_next_diag h23 hu_diag3_u2).1 v₂ with ⟨w₂, hw₂⟩
      have h_old_eq : ψ₁ (u, w₁) = ψ₁ (u, w₂) := by
        have h1 : ψ₁ (u₁, v₁) = ψ₁ (u, w₁) := h12.1 (u₁, v₁) (u, w₁) hw₁
        have h2 : ψ₁ (u₂, v₂) = ψ₁ (u, w₂) := h12.1 (u₂, v₂) (u, w₂) hw₂
        rw [← h1, ← h2, h_same1]
      have h_new_ne : ψ₂ (u, w₁) ≠ ψ₂ (u, w₂) := by
        rw [← hw₁, ← hw₂]; exact h_diff2
      exact card_image_lt_of_factor_split (fun a b h => h12.1 (u, a) (u, b) h) h_old_eq h_new_ne
    let B := diagClass ψ₁ u₁
    have hsum_row :
        Finset.univ.sum (fun u : V => (Finset.univ.image (fun w : V => ψ₁ (u, w))).card) + B.card ≤
          Finset.univ.sum (fun u : V => (Finset.univ.image (fun w : V => ψ₂ (u, w))).card) := by
      have hadd1 :
          B.sum (fun u => (Finset.univ.image (fun w : V => ψ₁ (u, w))).card) + B.card ≤
            B.sum (fun u => (Finset.univ.image (fun w : V => ψ₂ (u, w))).card) := by
        calc B.sum (fun u => (Finset.univ.image (fun w : V => ψ₁ (u, w))).card) + B.card
          _ = B.sum (fun u => (Finset.univ.image (fun w : V => ψ₁ (u, w))).card + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ B.sum (fun u => (Finset.univ.image (fun w : V => ψ₂ (u, w))).card) :=
              Finset.sum_le_sum hrow_jump
      have hadd2 :
          (Finset.univ \ B).sum (fun u => (Finset.univ.image (fun w : V => ψ₁ (u, w))).card) ≤
            (Finset.univ \ B).sum (fun u => (Finset.univ.image (fun w : V => ψ₂ (u, w))).card) :=
        Finset.sum_le_sum (fun u _ => hrow_mono u)
      have hsplit1 := (Finset.sum_sdiff (Finset.subset_univ B)
        (f := fun u : V => (Finset.univ.image (fun w : V => ψ₁ (u, w))).card)).symm
      have hsplit2 := (Finset.sum_sdiff (Finset.subset_univ B)
        (f := fun u : V => (Finset.univ.image (fun w : V => ψ₂ (u, w))).card)).symm
      omega
    have hsum_col :
        Finset.univ.sum (fun v : V => (Finset.univ.image (fun w : V => ψ₁ (w, v))).card) ≤
          Finset.univ.sum (fun v : V => (Finset.univ.image (fun w : V => ψ₂ (w, v))).card) :=
      Finset.sum_le_sum (fun v _ => hcol_mono v)
    dsimp [rowColPotential, B] at hsum_row hsum_col ⊢
    omega
  · -- Symmetric column case: every `v ∈ diagClass ψ₁ v₁` gains `+ 1` distinct column color in `ψ₂`
    have hcol_jump : ∀ v ∈ diagClass ψ₁ v₁,
        (Finset.univ.image (fun w : V => ψ₁ (w, v))).card + 1 ≤
          (Finset.univ.image (fun w : V => ψ₂ (w, v))).card := by
      intro v hv
      have hv_eq1 : diagClass ψ₁ v = diagClass ψ₁ v₁ :=
        (diagClass_eq_iff ψ₁ v v₁).mpr (by simpa [diagClass] using hv)
      have hv_diag3_v1 : diagClass ψ₃ v₁ = diagClass ψ₃ v := by
        rw [hdiag23 v₁, hdiag12 v₁, hdiag23 v, hdiag12 v, hv_eq1]
      have hv_diag3_v2 : diagClass ψ₃ v₂ = diagClass ψ₃ v := by
        rw [hdiag23 v₂, hdiag12 v₂, ← hv12_diag1, hdiag23 v, hdiag12 v, hv_eq1]
      rcases (step_row_col_regular_of_same_next_diag h23 hv_diag3_v1).2 u₁ with ⟨w₁, hw₁⟩
      rcases (step_row_col_regular_of_same_next_diag h23 hv_diag3_v2).2 u₂ with ⟨w₂, hw₂⟩
      have h_old_eq : ψ₁ (w₁, v) = ψ₁ (w₂, v) := by
        have h1 : ψ₁ (u₁, v₁) = ψ₁ (w₁, v) := h12.1 (u₁, v₁) (w₁, v) hw₁
        have h2 : ψ₁ (u₂, v₂) = ψ₁ (w₂, v) := h12.1 (u₂, v₂) (w₂, v) hw₂
        rw [← h1, ← h2, h_same1]
      have h_new_ne : ψ₂ (w₁, v) ≠ ψ₂ (w₂, v) := by
        rw [← hw₁, ← hw₂]; exact h_diff2
      exact card_image_lt_of_factor_split (fun a b h => h12.1 (a, v) (b, v) h) h_old_eq h_new_ne
    let B := diagClass ψ₁ v₁
    have hsum_col :
        Finset.univ.sum (fun v : V => (Finset.univ.image (fun w : V => ψ₁ (w, v))).card) + B.card ≤
          Finset.univ.sum (fun v : V => (Finset.univ.image (fun w : V => ψ₂ (w, v))).card) := by
      have hadd1 :
          B.sum (fun v => (Finset.univ.image (fun w : V => ψ₁ (w, v))).card) + B.card ≤
            B.sum (fun v => (Finset.univ.image (fun w : V => ψ₂ (w, v))).card) := by
        calc B.sum (fun v => (Finset.univ.image (fun w : V => ψ₁ (w, v))).card) + B.card
          _ = B.sum (fun v => (Finset.univ.image (fun w : V => ψ₁ (w, v))).card + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ B.sum (fun v => (Finset.univ.image (fun w : V => ψ₂ (w, v))).card) :=
              Finset.sum_le_sum hcol_jump
      have hadd2 :
          (Finset.univ \ B).sum (fun v => (Finset.univ.image (fun w : V => ψ₁ (w, v))).card) ≤
            (Finset.univ \ B).sum (fun v => (Finset.univ.image (fun w : V => ψ₂ (w, v))).card) :=
        Finset.sum_le_sum (fun v _ => hcol_mono v)
      have hsplit1 := (Finset.sum_sdiff (Finset.subset_univ B)
        (f := fun v : V => (Finset.univ.image (fun w : V => ψ₁ (w, v))).card)).symm
      have hsplit2 := (Finset.sum_sdiff (Finset.subset_univ B)
        (f := fun v : V => (Finset.univ.image (fun w : V => ψ₂ (w, v))).card)).symm
      omega
    have hsum_row :
        Finset.univ.sum (fun u : V => (Finset.univ.image (fun w : V => ψ₁ (u, w))).card) ≤
          Finset.univ.sum (fun u : V => (Finset.univ.image (fun w : V => ψ₂ (u, w))).card) :=
      Finset.sum_le_sum (fun u _ => hrow_mono u)
    dsimp [rowColPotential, B] at hsum_row hsum_col ⊢
    omega
    -- Small-class auxiliary graph and main length bound follow below.

/-! ### Small-Class Auxiliary Graph and Unconditional Two-Step Triangle Closure -/

/-- Diagonal indicator relation `{(u, u) | u ∈ C}` is a color-union of `ψ`. -/
def IsActiveDiagSet {C_col : Type} (ψ : V × V → C_col) (C : Finset V) : Prop :=
  IsColorUnion ψ (fun u v => u = v ∧ u ∈ C)

omit [Fintype V] in
lemma isActiveDiagSet_mono {C₁ C₂ : Type} {ψ : V × V → C₁} {ψ' : V × V → C₂}
    (href : PairRefines ψ' ψ) {C : Finset V} (h : IsActiveDiagSet ψ C) :
    IsActiveDiagSet ψ' C :=
  isColorUnion_mono href h

lemma isActiveDiagSet_diagClass {C_col : Type} [DecidableEq C_col]
    {ψ : V × V → C_col} (heq : IsEqualityCompatible2 ψ) (x : V) :
    IsActiveDiagSet ψ (diagClass ψ x) := by
  intro u v u' v' hcol ⟨huv, hu⟩
  subst huv
  have hu'v' : u' = v' := heq u u' v' hcol
  subst hu'v'
  refine ⟨rfl, ?_⟩
  simp only [diagClass, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact hcol.symm.trans hu

omit [Fintype V] in
lemma isColorUnion_blockProd_next {C₁ C₂ : Type} {ψ : V × V → C₁} {ψ' : V × V → C₂}
    (hstep : IsBooleanMultStep ψ ψ') {A B : Finset V}
    (hA : IsActiveDiagSet ψ A) (hB : IsActiveDiagSet ψ B) :
    IsColorUnion ψ' (fun u v => u ∈ A ∧ v ∈ B) := by
  have hL : IsColorUnion ψ' (boolMulRel (fun u w => u = w ∧ u ∈ A) (fun _ _ => True)) :=
    isColorUnion_boolMul hstep hA (isColorUnion_true ψ)
  have hR : IsColorUnion ψ' (boolMulRel (fun _ _ => True) (fun w v => w = v ∧ w ∈ B)) :=
    isColorUnion_boolMul hstep (isColorUnion_true ψ) hB
  have hAnd := isColorUnion_and hL hR
  intro u v u' v' heq ⟨hu, hv⟩
  have h1 : boolMulRel (fun a w => a = w ∧ a ∈ A) (fun _ _ => True) u v := ⟨u, ⟨rfl, hu⟩, trivial⟩
  have h2 : boolMulRel (fun _ _ => True) (fun w b => w = b ∧ w ∈ B) u v := ⟨v, trivial, ⟨rfl, hv⟩⟩
  rcases hAnd u v u' v' heq ⟨h1, h2⟩ with ⟨⟨w₁, ⟨hw₁, hu'⟩, _⟩, ⟨w₂, _, ⟨hw₂, hv'⟩⟩⟩
  subst hw₁; subst hw₂
  exact ⟨hu', hv'⟩

/-- `R : V → V → Prop` witnesses an auxiliary edge from `(C₁, M₁)` to `(C₂, M₂)` at coloring `ψ`. -/
def WitnessesAuxEdge {C_col : Type} (ψ : V × V → C_col)
    (C₁ M₁ C₂ M₂ : Finset V) (R : V → V → Prop) : Prop :=
  IsColorUnion ψ R ∧
  (∀ u v : V, R u v → u ∈ C₁ ∧ v ∈ C₂) ∧
  (∀ u ∈ C₁, (u ∈ M₁ ↔ ∀ v : V, (R u v ↔ v ∈ M₂)))

omit [Fintype V] in
lemma witnessesAuxEdge_mono {C₁_col C₂_col : Type} {ψ : V × V → C₁_col} {ψ' : V × V → C₂_col}
    (href : PairRefines ψ' ψ) {C₁ M₁ C₂ M₂ : Finset V} {R : V → V → Prop}
    (h : WitnessesAuxEdge ψ C₁ M₁ C₂ M₂ R) :
    WitnessesAuxEdge ψ' C₁ M₁ C₂ M₂ R :=
  ⟨isColorUnion_mono href h.1, h.2.1, h.2.2⟩

omit [Fintype V] in
/-- Common-target triangle closure in one Boolean-multiplicative step: if `(C₁, M₁)` and `(C₂, M₂)`
both have witnessed edges to `(D, N)` (with `M₂` nonempty), then `(C₁, M₁)` has a witnessed edge to
`(C₂, M₂)` after one step. -/
lemma witnessesAuxEdge_of_common_target {C_col C'_col : Type}
    {ψ : V × V → C_col} {ψ' : V × V → C'_col}
    (hconv : IsConverseEquiv2 ψ) (hstep : IsBooleanMultStep ψ ψ')
    {C₁ M₁ C₂ M₂ D N : Finset V}
    (hAct₁ : IsActiveDiagSet ψ C₁) (hAct₂ : IsActiveDiagSet ψ C₂)
    (hM₂_ne : M₂.Nonempty) (hM₂_sub : M₂ ⊆ C₂)
    {R₁ R₂ : V → V → Prop}
    (hR₁ : WitnessesAuxEdge ψ C₁ M₁ D N R₁)
    (hR₂ : WitnessesAuxEdge ψ C₂ M₂ D N R₂) :
    ∃ Q : V → V → Prop, WitnessesAuxEdge ψ' C₁ M₁ C₂ M₂ Q := by
  have hBlock : IsColorUnion ψ' (fun u v => u ∈ C₁ ∧ v ∈ C₂) :=
    isColorUnion_blockProd_next hstep hAct₁ hAct₂
  have hR₂T : IsColorUnion ψ (fun w v => R₂ v w) := isColorUnion_transpose hconv hR₂.1
  have hDiff₁ : IsColorUnion ψ' (boolMulRel R₁ (fun w v => ¬ R₂ v w)) :=
    isColorUnion_boolMul hstep hR₁.1 (isColorUnion_not hR₂T)
  have hDiff₂ : IsColorUnion ψ' (boolMulRel (fun u w => ¬ R₁ u w) (fun w v => R₂ v w)) :=
    isColorUnion_boolMul hstep (isColorUnion_not hR₁.1) hR₂T
  let Q : V → V → Prop := fun u v =>
    (u ∈ C₁ ∧ v ∈ C₂) ∧
    ¬ boolMulRel R₁ (fun w v' => ¬ R₂ v' w) u v ∧
    ¬ boolMulRel (fun u' w => ¬ R₁ u' w) (fun w v' => R₂ v' w) u v
  have hQ_col : IsColorUnion ψ' Q :=
    isColorUnion_and hBlock (isColorUnion_and (isColorUnion_not hDiff₁) (isColorUnion_not hDiff₂))
  have hQ_iff : ∀ u v : V, Q u v ↔ (u ∈ C₁ ∧ v ∈ C₂ ∧ ∀ w : V, (R₁ u w ↔ R₂ v w)) := by
    intro u v
    dsimp [Q, boolMulRel]
    constructor
    · rintro ⟨⟨hu, hv⟩, hn1, hn2⟩
      refine ⟨hu, hv, fun w => ⟨fun h1 => ?_, fun h2 => ?_⟩⟩
      · exact Classical.not_not.mp fun hnot2 => hn1 ⟨w, h1, hnot2⟩
      · exact Classical.not_not.mp fun hnot1 => hn2 ⟨w, hnot1, h2⟩
    · rintro ⟨hu, hv, hall⟩
      refine ⟨⟨hu, hv⟩, ?_, ?_⟩
      · rintro ⟨w, h1, hn2⟩; exact hn2 ((hall w).mp h1)
      · rintro ⟨w, hn1, h2⟩; exact hn1 ((hall w).mpr h2)
  refine ⟨Q, hQ_col, fun u v h => ⟨((hQ_iff u v).mp h).1, ((hQ_iff u v).mp h).2.1⟩, fun u hu => ?_⟩
  constructor
  · intro huM₁ v
    have huN : ∀ w : V, R₁ u w ↔ w ∈ N := (hR₁.2.2 u hu).mp huM₁
    rw [hQ_iff]
    constructor
    · rintro ⟨_, hvC₂, hall⟩
      exact (hR₂.2.2 v hvC₂).mpr (fun w => (hall w).symm.trans (huN w))
    · intro hvM₂
      have hvC₂ : v ∈ C₂ := hM₂_sub hvM₂
      have hvN : ∀ w : V, R₂ v w ↔ w ∈ N := (hR₂.2.2 v hvC₂).mp hvM₂
      exact ⟨hu, hvC₂, fun w => (huN w).trans (hvN w).symm⟩
  · intro hQu
    rcases hM₂_ne with ⟨v₀, hv₀⟩
    have hQv₀ : Q u v₀ := (hQu v₀).mpr hv₀
    have hall : ∀ w : V, R₁ u w ↔ R₂ v₀ w := ((hQ_iff u v₀).mp hQv₀).2.2
    have hv₀N : ∀ w : V, R₂ v₀ w ↔ w ∈ N := (hR₂.2.2 v₀ (hM₂_sub hv₀)).mp hv₀
    exact (hR₁.2.2 u hu).mpr (fun w => (hall w).trans (hv₀N w))

omit [Fintype V] in
/-- Upper-hub two-step triangle closure: if `(C₁, M₁)` and `(C₂, M₂)` are mutually witnessed at
step `ψ₀`, and `(C₁, M₁)` has a witnessed edge to `(D, N)` at step `ψ₀` (with `M₁, N` nonempty),
then `(C₂, M₂)` has a witnessed edge to `(D, N)` after two Boolean-multiplicative steps
`ψ₀ → ψ₁ → ψ₂`. -/
lemma witnessesAuxEdge_two_step_hub {C₀ C₁_col C₂_col : Type}
    {ψ₀ : V × V → C₀} {ψ₁ : V × V → C₁_col} {ψ₂ : V × V → C₂_col}
    (hconv₀ : IsConverseEquiv2 ψ₀)
    (h01 : IsBooleanMultStep ψ₀ ψ₁) (h12 : IsBooleanMultStep ψ₁ ψ₂)
    {C₁ M₁ C₂ M₂ D N : Finset V}
    (hAct₂ : IsActiveDiagSet ψ₀ C₂) (hActD : IsActiveDiagSet ψ₀ D)
    (hM₁_ne : M₁.Nonempty) (hM₁_sub : M₁ ⊆ C₁)
    (hN_ne : N.Nonempty) (hN_sub : N ⊆ D)
    {R₂₁ R₁₂ R₁D : V → V → Prop}
    (hR₂₁ : WitnessesAuxEdge ψ₀ C₂ M₂ C₁ M₁ R₂₁)
    (hR₁₂ : WitnessesAuxEdge ψ₀ C₁ M₁ C₂ M₂ R₁₂)
    (hR₁D : WitnessesAuxEdge ψ₀ C₁ M₁ D N R₁D) :
    ∃ Q : V → V → Prop, WitnessesAuxEdge ψ₂ C₂ M₂ D N Q := by
  let Rstar : V → V → Prop := fun v u => R₂₁ v u ∧ R₁₂ u v
  have hRstar_col : IsColorUnion ψ₀ Rstar :=
    isColorUnion_and hR₂₁.1 (isColorUnion_transpose hconv₀ hR₁₂.1)
  have hBlock₂D : IsColorUnion ψ₁ (fun v w => v ∈ C₂ ∧ w ∈ D) :=
    isColorUnion_blockProd_next h01 hAct₂ hActD
  have hBlockDD : IsColorUnion ψ₁ (fun w' w => w' ∈ D ∧ w ∈ D) :=
    isColorUnion_blockProd_next h01 hActD hActD
  let Qcup : V → V → Prop := fun v w => (v ∈ C₂ ∧ w ∈ D) ∧ boolMulRel Rstar R₁D v w
  have hQcup_col : IsColorUnion ψ₁ Qcup :=
    isColorUnion_and hBlock₂D (isColorUnion_boolMul h01 hRstar_col hR₁D.1)
  let Qcap : V → V → Prop := fun v w => Qcup v w ∧ ¬ boolMulRel Rstar (fun u w' => ¬ R₁D u w') v w
  have hQcap_col : IsColorUnion ψ₁ Qcap :=
    isColorUnion_and hQcup_col
      (isColorUnion_not (isColorUnion_boolMul h01 hRstar_col (isColorUnion_not hR₁D.1)))
  let Ddiff : V → V → Prop := fun v w => Qcup v w ∧ ¬ Qcap v w
  have hDdiff_col : IsColorUnion ψ₁ Ddiff :=
    isColorUnion_and hQcup_col (isColorUnion_not hQcap_col)
  let Q : V → V → Prop := fun v w => Qcap v w ∧ ¬ boolMulRel Ddiff (fun w' w'' => w' ∈ D ∧ w'' ∈ D) v w
  have hQ_col : IsColorUnion ψ₂ Q :=
    isColorUnion_and (isColorUnion_mono h12.1 hQcap_col)
      (isColorUnion_not (isColorUnion_boolMul h12 hDdiff_col hBlockDD))
  refine ⟨Q, hQ_col, fun v w hQvw => hQvw.1.1.1, fun v hvC₂ => ?_⟩
  have hRstar_M₂ : v ∈ M₂ → ∀ u : V, (Rstar v u ↔ u ∈ M₁) := by
    intro hvM₂ u
    have h1 : R₂₁ v u ↔ u ∈ M₁ := (hR₂₁.2.2 v hvC₂).mp hvM₂ u
    constructor
    · exact fun h => h1.mp h.1
    · intro huM₁
      exact ⟨h1.mpr huM₁, ((hR₁₂.2.2 u (hM₁_sub huM₁)).mp huM₁ v).mpr hvM₂⟩
  have hRstar_notM₂ : v ∉ M₂ → ∀ u : V, Rstar v u → u ∉ M₁ := by
    intro hvnot u ⟨h21, h12_uv⟩ huM₁
    have huC₁ : u ∈ C₁ := (hR₂₁.2.1 v u h21).2
    have hvM₂ : v ∈ M₂ := ((hR₁₂.2.2 u huC₁).mp huM₁ v).mp h12_uv
    exact hvnot hvM₂
  constructor
  · intro hvM₂ w
    have hRs := hRstar_M₂ hvM₂
    have hQcup_N : ∀ w' : V, Qcup v w' ↔ w' ∈ N := by
      intro w'
      constructor
      · rintro ⟨_, ⟨u, hvu, huw'⟩⟩
        have huM₁ : u ∈ M₁ := (hRs u).mp hvu
        exact ((hR₁D.2.2 u (hM₁_sub huM₁)).mp huM₁ w').mp huw'
      · intro hw'N
        rcases hM₁_ne with ⟨u₀, hu₀⟩
        refine ⟨⟨hvC₂, hN_sub hw'N⟩, ⟨u₀, (hRs u₀).mpr hu₀, ?_⟩⟩
        exact ((hR₁D.2.2 u₀ (hM₁_sub hu₀)).mp hu₀ w').mpr hw'N
    have hQcap_N : ∀ w' : V, Qcap v w' ↔ w' ∈ N := by
      intro w'
      constructor
      · exact fun h => (hQcup_N w').mp h.1
      · intro hw'N
        refine ⟨(hQcup_N w').mpr hw'N, ?_⟩
        rintro ⟨u, hvu, hnot⟩
        have huM₁ : u ∈ M₁ := (hRs u).mp hvu
        exact hnot (((hR₁D.2.2 u (hM₁_sub huM₁)).mp huM₁ w').mpr hw'N)
    constructor
    · exact fun h => (hQcap_N w).mp h.1
    · intro hwN
      refine ⟨(hQcap_N w).mpr hwN, ?_⟩
      rintro ⟨w', ⟨hcup, hnotcap⟩, _⟩
      exact hnotcap ((hQcap_N w').mpr ((hQcup_N w').mp hcup))
  · intro hQv
    by_contra hvnot
    rcases hN_ne with ⟨w₀, hw₀⟩
    have hQw₀ : Q v w₀ := (hQv w₀).mpr hw₀
    rcases hQw₀.1.1.2 with ⟨u₁, hRs_u₁, _⟩
    have hu₁C₁ : u₁ ∈ C₁ := (hR₂₁.2.1 v u₁ hRs_u₁.1).2
    have hu₁_notM₁ : u₁ ∉ M₁ := hRstar_notM₂ hvnot u₁ hRs_u₁
    have hnodiff : ∀ w' : V, ¬ Ddiff v w' := by
      intro w' hdiff
      have hw'D : w' ∈ D := hdiff.1.1.2
      exact hQw₀.2 ⟨w', hdiff, ⟨hw'D, hN_sub hw₀⟩⟩
    have hu₁_eq_N : ∀ w : V, R₁D u₁ w ↔ w ∈ N := by
      intro w
      constructor
      · intro hu₁w
        have hwD : w ∈ D := (hR₁D.2.1 u₁ w hu₁w).2
        have hcup : Qcup v w := ⟨⟨hvC₂, hwD⟩, ⟨u₁, hRs_u₁, hu₁w⟩⟩
        have hcap : Qcap v w := Classical.not_not.mp fun hnc => hnodiff w ⟨hcup, hnc⟩
        have hQw : Q v w := ⟨hcap, fun ⟨w', hd, _⟩ => hnodiff w' hd⟩
        exact (hQv w).mp hQw
      · intro hwN
        have hQw : Q v w := (hQv w).mpr hwN
        exact Classical.not_not.mp fun hn => hQw.1.2 ⟨u₁, hRs_u₁, hn⟩
    exact hu₁_notM₁ ((hR₁D.2.2 u₁ hu₁C₁).mpr hu₁_eq_N)


/-- Valid pair `(C, M)` in the small-class auxiliary graph over a family `𝒯` of small vertex
classes: `C ∈ 𝒯`, `M` nonempty, and `M ⊆ C`. -/
abbrev AuxNode {V : Type} (𝒯 : Finset (Finset V)) : Type :=
  { p : Finset V × Finset V // p.1 ∈ 𝒯 ∧ p.2.Nonempty ∧ p.2 ⊆ p.1 }

/-- Auxiliary graph `Aux(ψ)` on `AuxNode 𝒯 ⊕ AuxNode 𝒯` induced by a pair coloring `ψ`. -/
def auxGraphOf {C_col : Type} [DecidableEq V] (𝒯 : Finset (Finset V)) (ψ : V × V → C_col) :
    SimpleGraph (AuxNode 𝒯 ⊕ AuxNode 𝒯) where
  Adj x y :=
    match x, y with
    | .inl p, .inr q =>
        IsActiveDiagSet ψ p.1.1 ∧ IsActiveDiagSet ψ q.1.1 ∧
        ∃ R, WitnessesAuxEdge ψ p.1.1 p.1.2 q.1.1 q.1.2 R
    | .inr q, .inl p =>
        IsActiveDiagSet ψ p.1.1 ∧ IsActiveDiagSet ψ q.1.1 ∧
        ∃ R, WitnessesAuxEdge ψ p.1.1 p.1.2 q.1.1 q.1.2 R
    | .inl p, .inl q =>
        p ≠ q ∧ IsActiveDiagSet ψ p.1.1 ∧ IsActiveDiagSet ψ q.1.1 ∧
        (∃ R₁, WitnessesAuxEdge ψ p.1.1 p.1.2 q.1.1 q.1.2 R₁) ∧
        (∃ R₂, WitnessesAuxEdge ψ q.1.1 q.1.2 p.1.1 p.1.2 R₂)
    | .inr _, .inr _ => False
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x h => by
    cases x
    · exact h.1 rfl
    · exact h⟩

omit [Fintype V] in
lemma auxGraphOf_noLowerEdges [DecidableEq V] {C_col : Type} (𝒯 : Finset (Finset V))
    (ψ : V × V → C_col) :
    NoLowerEdges (auxGraphOf 𝒯 ψ) :=
  fun _ _ h => h

omit [Fintype V] in
lemma auxGraphOf_mono [DecidableEq V] {C₁_col C₂_col : Type}
    {ψ : V × V → C₁_col} {ψ' : V × V → C₂_col} (href : PairRefines ψ' ψ)
    (𝒯 : Finset (Finset V)) :
    auxGraphOf 𝒯 ψ ≤ auxGraphOf 𝒯 ψ' := by
  intro x y h
  cases x <;> cases y
  · rcases h with ⟨hne, ha, hb, ⟨R₁, hR₁⟩, ⟨R₂, hR₂⟩⟩
    exact ⟨hne, isActiveDiagSet_mono href ha, isActiveDiagSet_mono href hb,
      ⟨R₁, witnessesAuxEdge_mono href hR₁⟩, ⟨R₂, witnessesAuxEdge_mono href hR₂⟩⟩
  · rcases h with ⟨ha, hb, ⟨R, hR⟩⟩
    exact ⟨isActiveDiagSet_mono href ha, isActiveDiagSet_mono href hb,
      ⟨R, witnessesAuxEdge_mono href hR⟩⟩
  · rcases h with ⟨ha, hb, ⟨R, hR⟩⟩
    exact ⟨isActiveDiagSet_mono href ha, isActiveDiagSet_mono href hb,
      ⟨R, witnessesAuxEdge_mono href hR⟩⟩
  · exact h

omit [Fintype V] in
lemma triComplete_auxGraphOf_le_two_step [DecidableEq V] {C₀ C₁_col C₂_col : Type}
    {ψ₀ : V × V → C₀} {ψ₁ : V × V → C₁_col} {ψ₂ : V × V → C₂_col}
    (hconv₀ : IsConverseEquiv2 ψ₀)
    (h01 : IsBooleanMultStep ψ₀ ψ₁) (h12 : IsBooleanMultStep ψ₁ ψ₂)
    (𝒯 : Finset (Finset V)) :
    triComplete (auxGraphOf 𝒯 ψ₀) ≤ auxGraphOf 𝒯 ψ₂ := by
  have href02 : PairRefines ψ₂ ψ₀ := fun p q h => h01.1 p q (h12.1 p q h)
  intro x y hxy
  rcases hxy with hadj | ⟨hne, htri⟩
  · exact auxGraphOf_mono href02 𝒯 hadj
  · cases x with
    | inl p₁ =>
      cases y with
      | inl p₂ =>
        have hp_ne : p₁ ≠ p₂ := fun h => hne (congrArg Sum.inl h)
        rcases htri with ⟨z, hz1, hz2⟩
        cases z with
        | inr d =>
          rcases hz1 with ⟨hAct₁, _, ⟨R₁, hR₁⟩⟩
          rcases hz2 with ⟨hAct₂, _, ⟨R₂, hR₂⟩⟩
          rcases witnessesAuxEdge_of_common_target hconv₀ h01 hAct₁ hAct₂ p₂.2.2.1 p₂.2.2.2 hR₁ hR₂
            with ⟨Q₁, hQ₁⟩
          rcases witnessesAuxEdge_of_common_target hconv₀ h01 hAct₂ hAct₁ p₁.2.2.1 p₁.2.2.2 hR₂ hR₁
            with ⟨Q₂, hQ₂⟩
          exact ⟨hp_ne, isActiveDiagSet_mono href02 hAct₁, isActiveDiagSet_mono href02 hAct₂,
            ⟨Q₁, witnessesAuxEdge_mono h12.1 hQ₁⟩, ⟨Q₂, witnessesAuxEdge_mono h12.1 hQ₂⟩⟩
        | inl p₃ =>
          rcases hz1 with ⟨_, hAct₁, _, ⟨R₁, hR₁⟩, _⟩
          rcases hz2 with ⟨_, _, hAct₂, _, ⟨R₂, hR₂⟩⟩
          rcases witnessesAuxEdge_of_common_target hconv₀ h01 hAct₁ hAct₂ p₂.2.2.1 p₂.2.2.2 hR₁ hR₂
            with ⟨Q₁, hQ₁⟩
          rcases witnessesAuxEdge_of_common_target hconv₀ h01 hAct₂ hAct₁ p₁.2.2.1 p₁.2.2.2 hR₂ hR₁
            with ⟨Q₂, hQ₂⟩
          exact ⟨hp_ne, isActiveDiagSet_mono href02 hAct₁, isActiveDiagSet_mono href02 hAct₂,
            ⟨Q₁, witnessesAuxEdge_mono h12.1 hQ₁⟩, ⟨Q₂, witnessesAuxEdge_mono h12.1 hQ₂⟩⟩
      | inr d =>
        rcases htri with ⟨p_mid, h1, h2⟩
        rcases h1 with ⟨_, hAct₂, _, ⟨R₂₁, hR₂₁⟩, ⟨R₁₂, hR₁₂⟩⟩
        rcases h2 with ⟨_, hActD, ⟨R₁D, hR₁D⟩⟩
        rcases witnessesAuxEdge_two_step_hub hconv₀ h01 h12 hAct₂ hActD
          p_mid.2.2.1 p_mid.2.2.2 d.2.2.1 d.2.2.2 hR₂₁ hR₁₂ hR₁D with ⟨Q, hQ⟩
        exact ⟨isActiveDiagSet_mono href02 hAct₂, isActiveDiagSet_mono href02 hActD, ⟨Q, hQ⟩⟩
    | inr d =>
      cases y with
      | inl p₂ =>
        rcases htri with ⟨p_mid, h1, h2⟩
        rcases h1 with ⟨_, hAct₂, _, ⟨R₂₁, hR₂₁⟩, ⟨R₁₂, hR₁₂⟩⟩
        rcases h2 with ⟨_, hActD, ⟨R₁D, hR₁D⟩⟩
        rcases witnessesAuxEdge_two_step_hub hconv₀ h01 h12 hAct₂ hActD
          p_mid.2.2.1 p_mid.2.2.2 d.2.2.1 d.2.2.2 hR₂₁ hR₁₂ hR₁D with ⟨Q, hQ⟩
        exact ⟨isActiveDiagSet_mono href02 hAct₂, isActiveDiagSet_mono href02 hActD, ⟨Q, hQ⟩⟩
      | inr _ =>
        exact False.elim htri

/-- At a quiet step `ψ₀ → ψ₁ → ψ₂ → ψ₃` (where `diagClass` is unchanged across all four colorings),
if `ψ₁ → ψ₂` splits a color class between two small vertex classes `diagClass ψ₁ u₁ ∈ 𝒯` and
`diagClass ψ₁ v₁ ∈ 𝒯`, then `auxGraphOf 𝒯 ψ₁ < auxGraphOf 𝒯 ψ₂`. -/
lemma auxGraphOf_lt_of_quiet_small_split [DecidableEq V] {C₀ C₁_col C₂_col C₃_col : Type}
    [DecidableEq C₀] [DecidableEq C₁_col] [DecidableEq C₂_col] [DecidableEq C₃_col]
    {ψ₀ : V × V → C₀} {ψ₁ : V × V → C₁_col} {ψ₂ : V × V → C₂_col} {ψ₃ : V × V → C₃_col}
    (heq₀ : IsEqualityCompatible2 ψ₀) (heq₁ : IsEqualityCompatible2 ψ₁)
    (heq₂ : IsEqualityCompatible2 ψ₂)
    (h01 : IsBooleanMultStep ψ₀ ψ₁) (h12 : IsBooleanMultStep ψ₁ ψ₂) (h23 : IsBooleanMultStep ψ₂ ψ₃)
    (hdiag01 : ∀ x : V, diagClass ψ₁ x = diagClass ψ₀ x)
    (hdiag12 : ∀ x : V, diagClass ψ₂ x = diagClass ψ₁ x)
    (hdiag23 : ∀ x : V, diagClass ψ₃ x = diagClass ψ₂ x)
    {𝒯 : Finset (Finset V)} {u₁ v₁ u₂ v₂ : V}
    (h_same1 : ψ₁ (u₁, v₁) = ψ₁ (u₂, v₂)) (h_diff2 : ψ₂ (u₁, v₁) ≠ ψ₂ (u₂, v₂))
    (hC₁_mem : diagClass ψ₁ u₁ ∈ 𝒯) (hC₂_mem : diagClass ψ₁ v₁ ∈ 𝒯) :
    auxGraphOf 𝒯 ψ₁ < auxGraphOf 𝒯 ψ₂ := by
  refine lt_of_le_of_ne (auxGraphOf_mono h12.1 𝒯) (fun heq_graph => ?_)
  let C₁ := diagClass ψ₁ u₁
  let C₂ := diagClass ψ₁ v₁
  let c₁ := ψ₂ (u₁, v₁)
  let N : Finset V := C₂.filter (fun w => ψ₂ (u₁, w) = c₁)
  let M : Finset V := C₁.filter (fun u => ∀ w : V, (ψ₂ (u, w) = c₁ ↔ w ∈ N))
  have hv₁_in_N : v₁ ∈ N :=
    Finset.mem_filter.mpr ⟨self_mem_diagClass ψ₁ v₁, rfl⟩
  have hN_ne : N.Nonempty := ⟨v₁, hv₁_in_N⟩
  have hN_sub : N ⊆ C₂ := Finset.filter_subset _ C₂
  -- Every pair `(u, w)` with `ψ₂ (u, w) = c₁` lies in `C₁ × C₂`
  have hc₁_block : ∀ u w : V, ψ₂ (u, w) = c₁ → u ∈ C₁ ∧ w ∈ C₂ := by
    intro u w huw
    have hdiag := step_determines_prev_diag heq₁ h12 huw
    refine ⟨?_, ?_⟩
    · dsimp [C₁]; rw [← hdiag.1]; exact self_mem_diagClass ψ₁ u
    · dsimp [C₂]; rw [← hdiag.2]; exact self_mem_diagClass ψ₁ w
  have hu₁_in_M : u₁ ∈ M := by
    refine Finset.mem_filter.mpr ⟨self_mem_diagClass ψ₁ u₁, fun w => ?_⟩
    constructor
    · intro h
      exact Finset.mem_filter.mpr ⟨(hc₁_block u₁ w h).2, h⟩
    · intro hwN
      exact (Finset.mem_filter.mp hwN).2
  have hM_ne : M.Nonempty := ⟨u₁, hu₁_in_M⟩
  have hM_sub : M ⊆ C₁ := Finset.filter_subset _ C₁
  let pM : AuxNode 𝒯 := ⟨(C₁, M), hC₁_mem, hM_ne, hM_sub⟩
  let pN : AuxNode 𝒯 := ⟨(C₂, N), hC₂_mem, hN_ne, hN_sub⟩
  -- `(pM, pN)` is an edge in `auxGraphOf 𝒯 ψ₂`
  have hadj₂ : (auxGraphOf 𝒯 ψ₂).Adj (.inl pM) (.inr pN) := by
    have hAct₁ : IsActiveDiagSet ψ₂ C₁ := by
      have : C₁ = diagClass ψ₂ u₁ := (hdiag12 u₁).symm
      rw [this]; exact isActiveDiagSet_diagClass heq₂ u₁
    have hAct₂ : IsActiveDiagSet ψ₂ C₂ := by
      have : C₂ = diagClass ψ₂ v₁ := (hdiag12 v₁).symm
      rw [this]; exact isActiveDiagSet_diagClass heq₂ v₁
    refine ⟨hAct₁, hAct₂, ⟨fun u w => ψ₂ (u, w) = c₁, ?_⟩⟩
    refine ⟨fun u w u' w' heq h => heq.symm.trans h, hc₁_block, fun u huC₁ => ?_⟩
    dsimp [pM, pN] at huC₁ ⊢
    simp [M, huC₁]
  -- By `heq_graph`, `(pM, pN)` would already be an edge in `auxGraphOf 𝒯 ψ₁`
  have hadj₁ : (auxGraphOf 𝒯 ψ₁).Adj (.inl pM) (.inr pN) := heq_graph ▸ hadj₂
  rcases hadj₁ with ⟨_, _, ⟨R, hR_col, _, hR_char⟩⟩
  have hRu₁ : ∀ w : V, R u₁ w ↔ w ∈ N := (hR_char u₁ (self_mem_diagClass ψ₁ u₁)).mp hu₁_in_M
  have hR_v₁ : R u₁ v₁ := (hRu₁ v₁).mpr hv₁_in_N
  -- Find `w₂` in row `u₁` with `ψ₁ (u₁, w₂) = ψ₁ (u₁, v₁)` but `ψ₂ (u₁, w₂) ≠ c₁`
  have hc1_prev := step_determines_prev_diag heq₀ h01 h_same1
  have hu12_diag3 : diagClass ψ₃ u₂ = diagClass ψ₃ u₁ := by
    rw [hdiag23 u₂, hdiag12 u₂, hdiag01 u₂, ← hc1_prev.1, ← hdiag01 u₁, ← hdiag12 u₁, ← hdiag23 u₁]
  rcases (step_row_col_regular_of_same_next_diag h23 hu12_diag3).1 v₂ with ⟨w₂, hw₂⟩
  have h_same_w₂ : ψ₁ (u₁, v₁) = ψ₁ (u₁, w₂) := by
    rw [h_same1]; exact h12.1 (u₂, v₂) (u₁, w₂) hw₂
  have hR_w₂ : R u₁ w₂ := hR_col u₁ v₁ u₁ w₂ h_same_w₂ hR_v₁
  have hw₂_in_N : w₂ ∈ N := (hRu₁ w₂).mp hR_w₂
  have hw₂_c₁ : ψ₂ (u₁, w₂) = c₁ := (Finset.mem_filter.mp hw₂_in_N).2
  exact h_diff2 (hw₂_c₁.symm.trans hw₂.symm)

/-! ### Subsequence Helpers, Arithmetic Trade-Off, and Main `2`-Refinement Theorem -/

private def extractTwoSpaced : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: _ :: rest => x :: extractTwoSpaced rest

omit [Fintype V] in
private lemma length_le_two_mul_extractTwoSpaced :
    ∀ l : List ℕ, l.length ≤ 2 * (extractTwoSpaced l).length
  | [] => by simp [extractTwoSpaced]
  | [_] => by simp [extractTwoSpaced]
  | _ :: _ :: rest => by
    have ih := length_le_two_mul_extractTwoSpaced rest
    simp only [extractTwoSpaced, List.length_cons] at ih ⊢
    omega

omit [Fintype V] in
private lemma mem_of_mem_extractTwoSpaced :
    ∀ {l : List ℕ} {a : ℕ}, a ∈ extractTwoSpaced l → a ∈ l
  | [], _, h => h
  | [_], _, h => h
  | x :: y :: rest, a, h => by
    simp only [extractTwoSpaced, List.mem_cons] at h ⊢
    rcases h with rfl | hr
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (mem_of_mem_extractTwoSpaced hr))

omit [Fintype V] in
private lemma pairwise_two_spaced_of_lt :
    ∀ {l : List ℕ}, List.Pairwise (· < ·) l →
      List.Pairwise (fun a b => a + 2 ≤ b) (extractTwoSpaced l)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: rest, hpw => by
    rcases List.pairwise_cons.mp hpw with ⟨hx, hpw1⟩
    rcases List.pairwise_cons.mp hpw1 with ⟨hy, hpw2⟩
    have hxy : x < y := hx y (List.mem_cons_self ..)
    refine List.pairwise_cons.mpr ⟨fun z hz => ?_, pairwise_two_spaced_of_lt hpw2⟩
    have hyz : y < z := hy z (mem_of_mem_extractTwoSpaced hz)
    omega

omit [Fintype V] in
private lemma ten_mul_sq_le_two_pow : ∀ k : ℕ, 11 ≤ k → 10 * k ^ 2 ≤ 2 ^ k
  | 0, hk => by omega
  | k + 1, hk => by
    by_cases hk11 : k = 10
    · subst hk11; decide
    · have hk_ge : 11 ≤ k := by omega
      have ih := ten_mul_sq_le_two_pow k hk_ge
      have hsq : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by
        have hlin : 2 * k + 1 ≤ k * k := by
          calc 2 * k + 1
            _ ≤ 11 * k := by omega
            _ ≤ k * k := Nat.mul_le_mul_right k hk_ge
        calc (k + 1) ^ 2
          _ = (k + 1) * (k + 1) := sq (k + 1)
          _ = k * k + (2 * k + 1) := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
              omega
          _ ≤ k * k + k * k := Nat.add_le_add_left hlin (k * k)
          _ = 2 * k ^ 2 := by rw [sq, Nat.two_mul]
      calc 10 * (k + 1) ^ 2
        _ ≤ 10 * (2 * k ^ 2) := Nat.mul_le_mul_left 10 hsq
        _ = 2 * (10 * k ^ 2) := by omega
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]

omit [Fintype V] in
private lemma two_mul_sq_mul_two_pow_div_three_le {L : ℕ} (hL : 16 ≤ L) :
    2 * L ^ 2 * 2 ^ (L / 3) ≤ 2 ^ L := by
  let k := L - L / 3
  have hk11 : 11 ≤ k := by dsimp [k]; omega
  have hL_le : L ≤ 2 * k := by dsimp [k]; omega
  have hsq : 2 * L ^ 2 ≤ 10 * k ^ 2 := by
    have h1 : L ^ 2 ≤ (2 * k) ^ 2 := Nat.pow_le_pow_left hL_le 2
    have h4 : (2 * k) ^ 2 = 4 * k ^ 2 := by
      calc (2 * k) ^ 2
        _ = (2 * k) * (2 * k) := sq (2 * k)
        _ = 4 * (k * k) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc k 2 k, Nat.mul_comm k 2, Nat.mul_assoc 2 k k,
              ← Nat.mul_assoc 2 2 (k * k)]
        _ = 4 * k ^ 2 := by rw [sq]
    omega
  have hpow_k : 2 * L ^ 2 ≤ 2 ^ k := le_trans hsq (ten_mul_sq_le_two_pow k hk11)
  calc 2 * L ^ 2 * 2 ^ (L / 3)
    _ ≤ 2 ^ k * 2 ^ (L / 3) := Nat.mul_le_mul_right _ hpow_k
    _ = 2 ^ (k + L / 3) := (pow_add 2 k (L / 3)).symm
    _ = 2 ^ L := by congr 1; dsimp [k]; omega

private lemma auxNode_card_le [DecidableEq V] (𝒯 : Finset (Finset V)) {τ : ℕ}
    (hτ : 1 ≤ τ) (hcard𝒯 : 𝒯.card ≤ 2 * Fintype.card V - 1)
    (hsmall : ∀ C ∈ 𝒯, C.card < τ) :
    Fintype.card (AuxNode 𝒯) ≤ Fintype.card V * 2 ^ τ := by
  classical
  let Uset : Finset (Finset V × Finset V) :=
    𝒯.biUnion (fun C => C.powerset.image (fun M => (C, M)))
  have hsub : (Finset.univ : Finset (AuxNode 𝒯)).image Subtype.val ⊆ Uset := by
    intro pm hpm
    rcases Finset.mem_image.mp hpm with ⟨⟨⟨C, M⟩, hCM⟩, _, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨C, hCM.1, ?_⟩
    exact Finset.mem_image.mpr ⟨M, Finset.mem_powerset.mpr hCM.2.2, rfl⟩
  have hinj : ∀ a ∈ (Finset.univ : Finset (AuxNode 𝒯)),
      ∀ b ∈ (Finset.univ : Finset (AuxNode 𝒯)), Subtype.val a = Subtype.val b → a = b :=
    fun _ _ _ _ h => Subtype.ext h
  have hcard1 : Fintype.card (AuxNode 𝒯) ≤ Uset.card := by
    calc Fintype.card (AuxNode 𝒯)
      _ = ((Finset.univ : Finset (AuxNode 𝒯)).image Subtype.val).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ Uset.card := Finset.card_le_card hsub
  have hcard2 : Uset.card ≤ 𝒯.card * 2 ^ (τ - 1) := by
    calc Uset.card
      _ ≤ 𝒯.sum (fun C => (C.powerset.image (fun M => (C, M))).card) := Finset.card_biUnion_le
      _ ≤ 𝒯.sum (fun _ => 2 ^ (τ - 1)) := by
          refine Finset.sum_le_sum (fun C hC => ?_)
          have hle_C : C.card ≤ τ - 1 := by have := hsmall C hC; omega
          calc (C.powerset.image (fun M => (C, M))).card
            _ ≤ C.powerset.card := Finset.card_image_le
            _ = 2 ^ C.card := Finset.card_powerset C
            _ ≤ 2 ^ (τ - 1) := Nat.pow_le_pow_right (by decide) hle_C
      _ = 𝒯.card * 2 ^ (τ - 1) := by simp
  have hpow_tau : 2 * 2 ^ (τ - 1) = 2 ^ τ := by
    cases τ with
    | zero => omega
    | succ t => simp [pow_succ, mul_comm]
  calc Fintype.card (AuxNode 𝒯)
    _ ≤ Uset.card := hcard1
    _ ≤ 𝒯.card * 2 ^ (τ - 1) := hcard2
    _ ≤ (2 * Fintype.card V) * 2 ^ (τ - 1) := Nat.mul_le_mul_right _ (by omega)
    _ = Fintype.card V * (2 * 2 ^ (τ - 1)) := by
        rw [Nat.mul_comm 2 (Fintype.card V), Nat.mul_assoc]
    _ = Fintype.card V * 2 ^ τ := by rw [hpow_tau]

/-- Trivial upper bound `m ≤ |V|² - 1` on any strictly refining pair-coloring sequence over a
nonempty finite set `V`. -/
lemma trivial_two_refinement_length_le [Nonempty V] {m : ℕ} {C : Fin (m + 1) → Type}
    (ψ : (s : Fin (m + 1)) → V × V → C s)
    (hstrict : ∀ t : ℕ, (ht : t + 1 ≤ m) →
      PairStrictlyRefines (ψ ⟨t + 1, by omega⟩) (ψ ⟨t, by omega⟩)) :
    m ≤ (Fintype.card V) ^ 2 - 1 := by
  classical
  have hstep : ∀ s : ℕ, (hs : s ≤ m) →
      ((Finset.univ : Finset (V × V)).image (ψ ⟨0, by omega⟩)).card + s ≤
        ((Finset.univ : Finset (V × V)).image (ψ ⟨s, by omega⟩)).card := by
    intro s
    induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      have hprev := ih (by omega)
      rcases hstrict s hs with ⟨href, ⟨p, q, heq, hne⟩⟩
      let s1 : Fin (m + 1) := ⟨s + 1, by omega⟩
      have hlt :
          ((Finset.univ : Finset (V × V)).image (ψ ⟨s, by omega⟩)).card <
            ((Finset.univ : Finset (V × V)).image (ψ s1)).card := by
        let π : C s1 → C ⟨s, by omega⟩ := fun b =>
          if h : ∃ x : V × V, ψ s1 x = b then ψ ⟨s, by omega⟩ h.choose else ψ ⟨s, by omega⟩ p
        let S := ((Finset.univ : Finset (V × V)).image (ψ s1)).erase (ψ s1 q)
        have hsub : (Finset.univ : Finset (V × V)).image (ψ ⟨s, by omega⟩) ⊆ S.image π := by
          intro a ha
          rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
          by_cases hxq : ψ s1 x = ψ s1 q
          · refine Finset.mem_image.mpr ⟨ψ s1 p,
              Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩, ?_⟩
            have hex : ∃ y : V × V, ψ s1 y = ψ s1 p := ⟨p, rfl⟩
            dsimp [π]; rw [dite_eq_left_of_eq_true (eq_true hex)]
            rw [href hex.choose p hex.choose_spec, heq, ← href x q hxq]
          · refine Finset.mem_image.mpr ⟨ψ s1 x,
              Finset.mem_erase.mpr ⟨hxq, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩, ?_⟩
            have hex : ∃ y : V × V, ψ s1 y = ψ s1 x := ⟨x, rfl⟩
            dsimp [π]; rw [dite_eq_left_of_eq_true (eq_true hex)]
            exact href hex.choose x hex.choose_spec
        have hS_lt : S.card < ((Finset.univ : Finset (V × V)).image (ψ s1)).card :=
          Finset.card_erase_lt_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ q))
        exact lt_of_le_of_lt (le_trans (Finset.card_le_card hsub) Finset.card_image_le) hS_lt
      dsimp [s1] at hlt
      omega
  have hm := hstep m le_rfl
  rcases ‹Nonempty V› with ⟨v₀⟩
  have h0_pos : 1 ≤ ((Finset.univ : Finset (V × V)).image (ψ ⟨0, by omega⟩)).card :=
    Finset.card_pos.mpr ⟨ψ ⟨0, by omega⟩ (v₀, v₀), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hm_le : ((Finset.univ : Finset (V × V)).image (ψ ⟨m, by omega⟩)).card ≤ (Fintype.card V) ^ 2 := by
    calc ((Finset.univ : Finset (V × V)).image (ψ ⟨m, by omega⟩)).card
      _ ≤ (Finset.univ : Finset (V × V)).card := Finset.card_image_le
      _ = (Fintype.card V) ^ 2 := by simp [Fintype.card_prod, sq]
  omega

/-- **Main Boolean-Multiplicative `2`-Refinement Length Bound**:
Every equality-compatible, converse-equivalent, Boolean-multiplicative `2`-refinement sequence
`ψ 0, ..., ψ m` over an `n`-element universe `V` (`2 ≤ n`) has length
`m ≤ 15 * n ^ 2 / Nat.log 2 n`. -/
theorem boolean_two_refinement_length_le {m : ℕ} {C : Fin (m + 1) → Type}
    (ψ : (s : Fin (m + 1)) → V × V → C s)
    (hseq : IsBooleanTwoRefinementSeq ψ)
    (hn : 2 ≤ Fintype.card V) :
    m ≤ 15 * (Fintype.card V) ^ 2 / Nat.log 2 (Fintype.card V) := by
  classical
  let n := Fintype.card V
  have hn' : 2 ≤ n := hn
  have hV_ne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let L := Nat.log 2 n
  have hL_pos : 0 < L := Nat.log_pos (by decide : 1 < 2) hn
  rw [Nat.le_div_iff_mul_le hL_pos]
  by_cases hL15 : L ≤ 15
  · have htriv : m ≤ n ^ 2 - 1 := trivial_two_refinement_length_le ψ hseq.strictStep
    calc m * L
      _ ≤ (n ^ 2 - 1) * 15 := Nat.mul_le_mul htriv hL15
      _ ≤ 15 * n ^ 2 := by omega
  · have hL16 : 16 ≤ L := by omega
    let τ := L / 3
    have hτ_pos : 1 ≤ τ := by dsimp [τ]; omega
    -- Multi-step refinement helper
    have href_le : ∀ a b : ℕ, (hb : b ≤ m) → (hab : a ≤ b) →
        PairRefines (ψ ⟨b, by omega⟩) (ψ ⟨a, by omega⟩) := by
      intro a b
      induction b with
      | zero =>
        intro hb hab
        have ha : a = 0 := by omega
        subst ha
        exact fun _ _ h => h
      | succ b ih =>
        intro hb hab
        by_cases hab' : a ≤ b
        · exact fun p q h => ih (by omega) hab' p q ((hseq.boolStep b hb).1 p q h)
        · have ha : a = b + 1 := by omega
          subst ha
          exact fun _ _ h => h
    -- Diagonal split indicator `isDiagSplit s` for `s < m`
    let isDiagSplit : ℕ → Bool := fun s =>
      if hs : s + 1 ≤ m then
        decide ((diagPartition (ψ ⟨s, by omega⟩)).card < (diagPartition (ψ ⟨s + 1, by omega⟩)).card)
      else false
    have hsplit_count : ∀ N : ℕ, (hN : N ≤ m) →
        ((List.range N).filter isDiagSplit).length + (diagPartition (ψ ⟨0, by omega⟩)).card ≤
          (diagPartition (ψ ⟨N, by omega⟩)).card := by
      intro N
      induction N with
      | zero => intro _; simp
      | succ N ih =>
        intro hN
        have hprev := ih (by omega)
        have hmono_N := diagPartition_card_le_of_refines (hseq.boolStep N hN).1
        rw [List.range_succ, List.filter_append]
        by_cases hsp : isDiagSplit N = true
        · have hlt : (diagPartition (ψ ⟨N, by omega⟩)).card <
              (diagPartition (ψ ⟨N + 1, by omega⟩)).card := by
            dsimp [isDiagSplit] at hsp
            rw [dite_eq_left_of_eq_true (eq_true hN), decide_eq_true_iff] at hsp
            exact hsp
          simp only [List.filter_cons_of_pos hsp, List.filter_nil, List.length_append,
            List.length_singleton]
          omega
        · simp only [List.filter_cons_of_neg hsp, List.filter_nil, List.append_nil]
          omega
    have hdiag0_pos : 1 ≤ (diagPartition (ψ ⟨0, by omega⟩)).card := by
      rcases hV_ne with ⟨v₀⟩
      exact Finset.card_pos.mpr ⟨diagClass (ψ ⟨0, by omega⟩) v₀,
        Finset.mem_image_of_mem _ (Finset.mem_univ v₀)⟩
    have hdiag_m_le : (diagPartition (ψ ⟨m, by omega⟩)).card ≤ n :=
      Finset.card_image_le.trans (by simp [n])
    have hsplits_le : ((List.range m).filter isDiagSplit).length ≤ n - 1 := by
      have := hsplit_count m le_rfl
      omega
    -- Non-quiet step indicator `isNonQuiet t` (`t < m`)
    let isNonQuiet : ℕ → Bool := fun t =>
      decide (t = 0) || decide (m ≤ t + 1) ||
      isDiagSplit (t - 1) || isDiagSplit t || isDiagSplit (t + 1)
    -- Bound `((List.range m).filter isNonQuiet).length ≤ 3 * n`
    have hnonquiet_le : ((List.range m).filter isNonQuiet).length ≤ 3 * n := by
      let S_sp : Finset ℕ := ((List.range m).filter isDiagSplit).toFinset
      have hS_sp_card : S_sp.card ≤ n - 1 :=
        le_trans (List.toFinset_card_le _) hsplits_le
      let Cover : Finset ℕ :=
        ({0, m - 1} : Finset ℕ) ∪ S_sp.biUnion (fun s => ({s - 1, s, s + 1} : Finset ℕ))
      have hCover_card : Cover.card ≤ 2 + 3 * (n - 1) := by
        have hc1 : ({0, m - 1} : Finset ℕ).card ≤ 2 :=
          le_trans (Finset.card_insert_le _ _) (by simp)
        have hc2 : (S_sp.biUnion (fun s => ({s - 1, s, s + 1} : Finset ℕ))).card ≤ 3 * S_sp.card := by
          calc (S_sp.biUnion (fun s => ({s - 1, s, s + 1} : Finset ℕ))).card
            _ ≤ S_sp.sum (fun s => ({s - 1, s, s + 1} : Finset ℕ).card) := Finset.card_biUnion_le
            _ ≤ S_sp.sum (fun _ => 3) := Finset.sum_le_sum (fun s _ => by
                exact le_trans (Finset.card_insert_le _ _)
                  (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp))))
            _ = 3 * S_sp.card := by simp [Nat.mul_comm]
        calc Cover.card
          _ ≤ ({0, m - 1} : Finset ℕ).card +
                (S_sp.biUnion (fun s => ({s - 1, s, s + 1} : Finset ℕ))).card :=
              Finset.card_union_le _ _
          _ ≤ 2 + 3 * S_sp.card := Nat.add_le_add hc1 hc2
          _ ≤ 2 + 3 * (n - 1) := Nat.add_le_add_left (Nat.mul_le_mul_left 3 hS_sp_card) 2
      have hsub_cov : ((List.range m).filter isNonQuiet).toFinset ⊆ Cover := by
        intro t ht
        rw [List.mem_toFinset, List.mem_filter, List.mem_range] at ht
        rcases ht with ⟨htm, hnq⟩
        dsimp [isNonQuiet] at hnq
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hnq
        have hmem_sp : ∀ u : ℕ, isDiagSplit u = true → u ∈ S_sp := by
          intro u hu
          have hum : u < m := by
            by_contra hnot
            have : ¬ (u + 1 ≤ m) := by omega
            simp [isDiagSplit, this] at hu
          exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hum, hu⟩)
        rcases hnq with (((ht0 | htm1) | hsp_prev) | hsp_cur) | hsp_next
        · exact Finset.mem_union_left _ (by simp [ht0])
        · have : t = m - 1 := by omega
          exact Finset.mem_union_left _ (by simp [this])
        · by_cases ht0 : t = 0
          · exact Finset.mem_union_left _ (by simp [ht0])
          · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t - 1, hmem_sp _ hsp_prev, ?_⟩)
            have : t - 1 + 1 = t := by omega
            simp [this]
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, hmem_sp _ hsp_cur, by simp⟩)
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t + 1, hmem_sp _ hsp_next, ?_⟩)
          simp
      have hnd_filt : ((List.range m).filter isNonQuiet).Nodup :=
        List.nodup_range.filter _
      calc ((List.range m).filter isNonQuiet).length
        _ = ((List.range m).filter isNonQuiet).toFinset.card := (List.toFinset_card_of_nodup hnd_filt).symm
        _ ≤ Cover.card := Finset.card_le_card hsub_cov
        _ ≤ 2 + 3 * (n - 1) := hCover_card
        _ ≤ 3 * n := (fun (k : ℕ) (_ : 2 ≤ k) => (by omega : 2 + 3 * (k - 1) ≤ 3 * k)) n hn
    -- Quiet-step diagonal invariance lemma
    have hquiet_diag : ∀ t : ℕ, t < m → isNonQuiet t = false →
        ∃ (ht1 : 1 ≤ t) (ht2 : t + 2 ≤ m),
          (∀ x : V, diagClass (ψ ⟨t, by omega⟩) x = diagClass (ψ ⟨t - 1, by omega⟩) x) ∧
          (∀ x : V, diagClass (ψ ⟨t + 1, by omega⟩) x = diagClass (ψ ⟨t, by omega⟩) x) ∧
          (∀ x : V, diagClass (ψ ⟨t + 2, by omega⟩) x = diagClass (ψ ⟨t + 1, by omega⟩) x) := by
      intro t htm hq
      dsimp [isNonQuiet] at hq
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hq
      rcases hq with ⟨⟨⟨⟨ht0, htm1⟩, hsp1⟩, hsp2⟩, hsp3⟩
      have ht1 : 1 ≤ t := by omega
      have ht2 : t + 2 ≤ m := by omega
      have hno_sp : ∀ u : ℕ, (hu : u + 1 ≤ m) → isDiagSplit u = false →
          ∀ x : V, diagClass (ψ ⟨u + 1, by omega⟩) x = diagClass (ψ ⟨u, by omega⟩) x := by
        intro u hu huf x
        dsimp [isDiagSplit] at huf
        rw [dite_eq_left_of_eq_true (eq_true hu), decide_eq_false_iff_not] at huf
        have hle := diagPartition_card_le_of_refines (hseq.boolStep u hu).1
        exact diagClass_eq_of_diagPartition_card_eq (hseq.boolStep u hu).1 (by omega) x
      refine ⟨ht1, ht2, ?_, hno_sp t (by omega) hsp2, hno_sp (t + 1) ht2 hsp3⟩
      cases t with
      | zero => exact False.elim (ht0 rfl)
      | succ t₀ => exact hno_sp t₀ (by omega) hsp1
    -- Large-split quiet step indicator `isLargeQuiet t`
    let isLargeQuiet : ℕ → Bool := fun t =>
      if htm : t < m then
        (!isNonQuiet t) &&
        decide (∃ p q : V × V,
          ψ ⟨t, by omega⟩ p = ψ ⟨t, by omega⟩ q ∧
          ψ ⟨t + 1, by omega⟩ p ≠ ψ ⟨t + 1, by omega⟩ q ∧
          (τ ≤ (diagClass (ψ ⟨t, by omega⟩) p.1).card ∨ τ ≤ (diagClass (ψ ⟨t, by omega⟩) p.2).card))
      else false
    have hlarge_pot : ∀ N : ℕ, (hN : N ≤ m) →
        ((List.range N).filter isLargeQuiet).length * τ + rowColPotential (ψ ⟨0, by omega⟩) ≤
          rowColPotential (ψ ⟨N, by omega⟩) := by
      intro N
      induction N with
      | zero => intro _; simp
      | succ N ih =>
        intro hN
        have hprev := ih (by omega)
        have hmono_pot := rowColPotential_mono (hseq.boolStep N hN).1
        rw [List.range_succ, List.filter_append]
        by_cases hlg : isLargeQuiet N = true
        · have hlg' := hlg
          dsimp [isLargeQuiet] at hlg'
          rw [dite_eq_left_of_eq_true (eq_true (by omega : N < m)), Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_true_iff] at hlg'
          rcases hlg' with ⟨hnq_f, ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩, hsame, hdiff, hbig⟩⟩
          rcases hquiet_diag N (by omega) hnq_f with ⟨hN1, hN2, hd01, hd12, hd23⟩
          have hjump : rowColPotential (ψ ⟨N, by omega⟩) + τ ≤
              rowColPotential (ψ ⟨N + 1, by omega⟩) := by
            cases N with
            | zero => omega
            | succ N₀ =>
              exact rowColPotential_jump_of_large_split
                (hseq.eqCompat ⟨N₀, by omega⟩) (hseq.boolStep N₀ (by omega))
                (hseq.boolStep (N₀ + 1) hN) (hseq.boolStep (N₀ + 2) hN2)
                hd01 hd12 hd23 hsame hdiff hbig
          simp only [List.filter_cons_of_pos hlg, List.filter_nil, List.length_append,
            List.length_singleton, Nat.add_one_mul]
          omega
        · simp only [List.filter_cons_of_neg hlg, List.filter_nil, List.append_nil]
          omega
    have hlarge_mul_tau : ((List.range m).filter isLargeQuiet).length * τ ≤ 2 * n ^ 2 := by
      have h1 := hlarge_pot m le_rfl
      have h2 := rowColPotential_le (ψ ⟨m, by omega⟩)
      dsimp [n] at h2 ⊢
      omega
    have hL_le_4tau : L ≤ 4 * τ := by dsimp [τ]; omega
    have hlarge_mul_L : ((List.range m).filter isLargeQuiet).length * L ≤ 8 * n ^ 2 := by
      calc ((List.range m).filter isLargeQuiet).length * L
        _ ≤ ((List.range m).filter isLargeQuiet).length * (4 * τ) := Nat.mul_le_mul_left _ hL_le_4tau
        _ = 4 * (((List.range m).filter isLargeQuiet).length * τ) := by
            rw [← Nat.mul_assoc, Nat.mul_comm _ 4, Nat.mul_assoc]
        _ ≤ 4 * (2 * n ^ 2) := Nat.mul_le_mul_left 4 hlarge_mul_tau
        _ = 8 * n ^ 2 := by rw [← Nat.mul_assoc]
    -- Small-split quiet step indicator `isSmallQuiet t`
    let isSmallQuiet : ℕ → Bool := fun t => (!isNonQuiet t) && (!isLargeQuiet t)
    -- Laminar family `𝒯` of all small diagonal vertex classes (`card < τ`) across `0..m`
    let 𝒯 : Finset (Finset V) :=
      (Finset.univ : Finset (Fin (m + 1))).biUnion
        (fun s => (diagPartition (ψ s)).filter (fun C_set => C_set.card < τ))
    have h𝒯_ne_each : ∀ A ∈ 𝒯, A.Nonempty := by
      intro A hA
      rcases Finset.mem_biUnion.mp hA with ⟨s, _, hsA⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hsA).1 with ⟨x, _, rfl⟩
      exact ⟨x, self_mem_diagClass (ψ s) x⟩
    have h𝒯_lam : IsLaminarFamily 𝒯 := by
      intro A hA B hB hinter
      rcases Finset.mem_biUnion.mp hA with ⟨sA, _, hsA⟩
      rcases Finset.mem_biUnion.mp hB with ⟨sB, _, hsB⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hsA).1 with ⟨xA, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hsB).1 with ⟨xB, _, rfl⟩
      rcases hinter with ⟨z, hz⟩
      rcases Finset.mem_inter.mp hz with ⟨hzA, hzB⟩
      have hAz : diagClass (ψ sA) xA = diagClass (ψ sA) z :=
        ((diagClass_eq_iff (ψ sA) z xA).mpr (by simpa [diagClass] using hzA)).symm
      have hBz : diagClass (ψ sB) xB = diagClass (ψ sB) z :=
        ((diagClass_eq_iff (ψ sB) z xB).mpr (by simpa [diagClass] using hzB)).symm
      rw [hAz, hBz]
      by_cases hle_s : sA.1 ≤ sB.1
      · refine Or.inr ?_
        have href_AB := href_le sA.1 sB.1 (by omega) hle_s
        have heqA : (⟨sA.1, (by omega : sA.1 < m + 1)⟩ : Fin (m + 1)) = sA := Fin.ext rfl
        have heqB : (⟨sB.1, (by omega : sB.1 < m + 1)⟩ : Fin (m + 1)) = sB := Fin.ext rfl
        rw [heqA, heqB] at href_AB
        exact diagClass_subset_of_refines href_AB z
      · refine Or.inl ?_
        have href_BA := href_le sB.1 sA.1 (by omega) (by omega)
        have heqB : (⟨sB.1, (by omega : sB.1 < m + 1)⟩ : Fin (m + 1)) = sB := Fin.ext rfl
        have heqA : (⟨sA.1, (by omega : sA.1 < m + 1)⟩ : Fin (m + 1)) = sA := Fin.ext rfl
        rw [heqB, heqA] at href_BA
        exact diagClass_subset_of_refines href_BA z
    have h𝒯_card : 𝒯.card ≤ 2 * n - 1 := laminarFamily_card_le 𝒯 h𝒯_ne_each h𝒯_lam
    have h𝒯_small : ∀ A ∈ 𝒯, A.card < τ := by
      intro A hA
      rcases Finset.mem_biUnion.mp hA with ⟨_, _, hsA⟩
      exact (Finset.mem_filter.mp hsA).2
    have hAux_card : Fintype.card (AuxNode 𝒯) ≤ n * 2 ^ τ :=
      auxNode_card_le 𝒯 hτ_pos h𝒯_card h𝒯_small
    -- Bound `l_small := (List.range m).filter isSmallQuiet`
    let l_small := (List.range m).filter isSmallQuiet
    have hsmall_mul_L : l_small.length * L ≤ 4 * n ^ 2 := by
      by_cases hsm_empty : l_small = []
      · simp [hsm_empty]
      · -- At least one small quiet step exists, so `AuxNode 𝒯` is nonempty!
        have hl_ne : l_small ≠ [] := hsm_empty
        let l_even := extractTwoSpaced l_small
        have hlen_even : l_small.length ≤ 2 * l_even.length :=
          length_le_two_mul_extractTwoSpaced l_small
        have hpw_lt : List.Pairwise (· < ·) l_small :=
          List.Pairwise.filter _ List.pairwise_lt_range
        have hpw_2 : List.Pairwise (fun a b => a + 2 ≤ b) l_even :=
          pairwise_two_spaced_of_lt hpw_lt
        -- Every `t ∈ l_small` satisfies `t < m`, quietness, and `auxGraphOf 𝒯 (ψ t) < auxGraphOf 𝒯 (ψ (t + 1))`
        have hsmall_step : ∀ t ∈ l_small, ∃ (ht1 : t + 1 ≤ m),
            auxGraphOf 𝒯 (ψ ⟨t, by omega⟩) < auxGraphOf 𝒯 (ψ ⟨t + 1, by omega⟩) ∧
            Nonempty (AuxNode 𝒯) := by
          intro t ht
          rw [List.mem_filter, List.mem_range] at ht
          rcases ht with ⟨htm, hsq⟩
          dsimp [isSmallQuiet] at hsq
          rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at hsq
          rcases hsq with ⟨hnq_f, hlg_f⟩
          rcases hquiet_diag t htm hnq_f with ⟨ht_ge1, ht_le2, hd01, hd12, hd23⟩
          rcases (hseq.strictStep t (by omega)).2 with ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩, hsame, hdiff⟩
          have hnot_large :
              ¬ (τ ≤ (diagClass (ψ ⟨t, by omega⟩) u₁).card ∨
                 τ ≤ (diagClass (ψ ⟨t, by omega⟩) v₁).card) := by
            intro hbig
            dsimp [isLargeQuiet] at hlg_f
            rw [dite_eq_left_of_eq_true (eq_true htm), hnq_f] at hlg_f
            simp only [Bool.not_false, Bool.true_and, decide_eq_false_iff_not] at hlg_f
            exact hlg_f ⟨(u₁, v₁), (u₂, v₂), hsame, hdiff, hbig⟩
          have hu₁_sm : (diagClass (ψ ⟨t, by omega⟩) u₁).card < τ := by omega
          have hv₁_sm : (diagClass (ψ ⟨t, by omega⟩) v₁).card < τ := by omega
          have hC₁_in : diagClass (ψ ⟨t, by omega⟩) u₁ ∈ 𝒯 :=
            Finset.mem_biUnion.mpr ⟨⟨t, by omega⟩, Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ u₁), hu₁_sm⟩⟩
          have hC₂_in : diagClass (ψ ⟨t, by omega⟩) v₁ ∈ 𝒯 :=
            Finset.mem_biUnion.mpr ⟨⟨t, by omega⟩, Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v₁), hv₁_sm⟩⟩
          have hlt_aux : auxGraphOf 𝒯 (ψ ⟨t, by omega⟩) < auxGraphOf 𝒯 (ψ ⟨t + 1, by omega⟩) := by
            cases t with
            | zero => omega
            | succ t₀ =>
              exact auxGraphOf_lt_of_quiet_small_split
                (hseq.eqCompat ⟨t₀, by omega⟩) (hseq.eqCompat ⟨t₀ + 1, by omega⟩)
                (hseq.eqCompat ⟨t₀ + 2, by omega⟩)
                (hseq.boolStep t₀ (by omega)) (hseq.boolStep (t₀ + 1) (by omega))
                (hseq.boolStep (t₀ + 2) ht_le2)
                hd01 hd12 hd23 hsame hdiff hC₁_in hC₂_in
          have hne_aux : Nonempty (AuxNode 𝒯) :=
            ⟨⟨(diagClass (ψ ⟨t, by omega⟩) u₁, diagClass (ψ ⟨t, by omega⟩) u₁),
              hC₁_in, ⟨u₁, self_mem_diagClass _ u₁⟩, Finset.Subset.refl _⟩⟩
          exact ⟨by omega, hlt_aux, hne_aux⟩
        have ht₀_mem : l_small.head hl_ne ∈ l_small := List.head_mem hl_ne
        have hAuxNe : Nonempty (AuxNode 𝒯) := (hsmall_step _ ht₀_mem).choose_spec.2
        let K := l_even.length
        have hs_lt_m : ∀ i : Fin K, l_even[i.1] < m := by
          intro i
          have hmem : l_even[i.1] ∈ l_small :=
            mem_of_mem_extractTwoSpaced (List.getElem_mem i.2)
          exact List.mem_range.mp (List.mem_filter.mp hmem).1
        let Hchain : Fin K → SimpleGraph (AuxNode 𝒯 ⊕ AuxNode 𝒯) :=
          fun i => auxGraphOf 𝒯 (ψ ⟨l_even[i.1], Nat.lt_succ_of_lt (hs_lt_m i)⟩)
        have hgap : ∀ j : ℕ, (hj : j + 1 < K) →
            l_even[j]'(by dsimp [K] at hj; omega) + 2 ≤ l_even[j + 1]'hj :=
          fun j hj => (List.pairwise_iff_getElem.mp hpw_2) j (j + 1)
            (by dsimp [K] at hj; omega) hj (Nat.lt_succ_self j)
        have hH_strict : ∀ j : ℕ, (hj : j + 1 < K) → Hchain ⟨j, by omega⟩ < Hchain ⟨j + 1, hj⟩ := by
          intro j hj
          have hj_lt : j < l_even.length := by dsimp [K] at hj; omega
          have hmem_j : l_even[j]'hj_lt ∈ l_small :=
            mem_of_mem_extractTwoSpaced (List.getElem_mem hj_lt)
          rcases hsmall_step _ hmem_j with ⟨ht1, hlt1, _⟩
          have h2le := hgap j hj
          have href_rest := href_le (l_even[j]'hj_lt + 1) (l_even[j + 1]'hj)
            (Nat.le_of_lt (hs_lt_m ⟨j + 1, hj⟩)) (by omega)
          exact lt_of_lt_of_le hlt1 (auxGraphOf_mono href_rest 𝒯)
        have hH_tri : ∀ j : ℕ, (hj : j + 1 < K) →
            triComplete (Hchain ⟨j, by omega⟩) ≤ Hchain ⟨j + 1, hj⟩ := by
          intro j hj
          have h2le := hgap j hj
          have hsj2_le : l_even[j]'(by dsimp [K] at hj; omega) + 2 ≤ m :=
            le_trans h2le (Nat.le_of_lt (hs_lt_m ⟨j + 1, hj⟩))
          have htri2 := triComplete_auxGraphOf_le_two_step
            (hseq.converse ⟨l_even[j]'(by dsimp [K] at hj; omega), by omega⟩)
            (hseq.boolStep (l_even[j]'(by dsimp [K] at hj; omega)) (by omega))
            (hseq.boolStep (l_even[j]'(by dsimp [K] at hj; omega) + 1) hsj2_le) 𝒯
          have href_rest := href_le (l_even[j]'(by dsimp [K] at hj; omega) + 2) (l_even[j + 1]'hj)
            (Nat.le_of_lt (hs_lt_m ⟨j + 1, hj⟩)) h2le
          exact le_trans htri2 (auxGraphOf_mono href_rest 𝒯)
        have hK_bound :
            K ≤ 2 * Fintype.card (AuxNode 𝒯) * (Nat.clog 2 (Fintype.card (AuxNode 𝒯)) + 3) :=
          @aux_triangle_chain_bound _ _ hAuxNe _ Hchain
            (fun _ => auxGraphOf_noLowerEdges 𝒯 _) hH_strict hH_tri
        -- Bound `Nat.clog 2 (Fintype.card (AuxNode 𝒯)) + 3 ≤ 2 * L`
        have hclog_le : Nat.clog 2 (Fintype.card (AuxNode 𝒯)) + 3 ≤ 2 * L := by
          have hpow_le : n * 2 ^ τ ≤ 2 ^ (L + 1 + τ) := by
            have hn_lt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
            calc n * 2 ^ τ
              _ ≤ 2 ^ (L + 1) * 2 ^ τ := Nat.mul_le_mul_right _ (Nat.le_of_lt hn_lt)
              _ = 2 ^ (L + 1 + τ) := (pow_add 2 (L + 1) τ).symm
          have hcl1 : Nat.clog 2 (Fintype.card (AuxNode 𝒯)) ≤ L + 1 + τ :=
            Nat.clog_le_iff_le_pow (by decide : 1 < 2) |>.mpr (le_trans hAux_card hpow_le)
          dsimp [τ] at hcl1
          omega
        have hsmall_le : l_small.length ≤ 8 * L * n * 2 ^ τ := by
          calc l_small.length
            _ ≤ 2 * K := hlen_even
            _ ≤ 2 * (2 * Fintype.card (AuxNode 𝒯) *
                  (Nat.clog 2 (Fintype.card (AuxNode 𝒯)) + 3)) := Nat.mul_le_mul_left 2 hK_bound
            _ ≤ 2 * (2 * (n * 2 ^ τ) * (2 * L)) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hAux_card) hclog_le)
            _ = 8 * L * n * 2 ^ τ := by
                rw [Nat.mul_assoc, Nat.mul_assoc]
                have : 2 * (2 * (n * (2 ^ τ * (2 * L)))) = 8 * L * n * 2 ^ τ := by
                  calc 2 * (2 * (n * (2 ^ τ * (2 * L))))
                    _ = 4 * (n * (2 * L * 2 ^ τ)) := by
                        rw [Nat.mul_comm (2 ^ τ) (2 * L), ← Nat.mul_assoc 2 2]
                    _ = 4 * (2 * L * n * 2 ^ τ) := by
                        rw [← Nat.mul_assoc n (2 * L) (2 ^ τ), Nat.mul_comm n (2 * L)]
                    _ = 8 * L * n * 2 ^ τ := by simp only [← Nat.mul_assoc]
                simpa [Nat.mul_assoc] using this
        have hexp_bound : 2 * L ^ 2 * 2 ^ τ ≤ n := by
          calc 2 * L ^ 2 * 2 ^ τ
            _ ≤ 2 ^ L := two_mul_sq_mul_two_pow_div_three_le hL16
            _ ≤ n := Nat.pow_log_le_self 2 (by omega)
        calc l_small.length * L
          _ ≤ (8 * L * n * 2 ^ τ) * L := Nat.mul_le_mul_right L hsmall_le
          _ = 4 * n * (2 * L ^ 2 * 2 ^ τ) := by
              rw [sq]
              calc 8 * L * n * 2 ^ τ * L
                _ = 4 * n * (2 * L) * 2 ^ τ * L := by
                    have : 8 * L * n = 4 * n * (2 * L) := by
                      calc 8 * L * n
                        _ = 4 * (2 * L) * n := by simp only [← Nat.mul_assoc]
                        _ = 4 * ((2 * L) * n) := Nat.mul_assoc 4 (2 * L) n
                        _ = 4 * (n * (2 * L)) := by rw [Nat.mul_comm (2 * L) n]
                        _ = 4 * n * (2 * L) := (Nat.mul_assoc 4 n (2 * L)).symm
                    rw [this]
                _ = 4 * n * ((2 * L) * 2 ^ τ * L) := by simp [Nat.mul_assoc]
                _ = 4 * n * (2 * (L * L) * 2 ^ τ) := by
                    congr 1
                    rw [Nat.mul_assoc (2 * L) (2 ^ τ) L, Nat.mul_comm (2 ^ τ) L]
                    simp [Nat.mul_assoc]
          _ ≤ 4 * n * n := Nat.mul_le_mul_left (4 * n) hexp_bound
          _ = 4 * n ^ 2 := by rw [sq, Nat.mul_assoc]
    -- Partition `m = (List.range m).length` across `isNonQuiet`, `isLargeQuiet`, `isSmallQuiet`
    have hpart_len : ∀ l : List ℕ,
        l.length ≤ (l.filter isNonQuiet).length + (l.filter isLargeQuiet).length +
          (l.filter isSmallQuiet).length := by
      intro l
      induction l with
      | nil => simp
      | cons x rest ih =>
        simp only [List.filter_cons, List.length_cons]
        cases h1 : isNonQuiet x <;> cases h2 : isLargeQuiet x
        · have h3 : isSmallQuiet x = true := by simp [isSmallQuiet, h1, h2]
          simp [h3]; omega
        · cases h3 : isSmallQuiet x <;> simp <;> omega
        · cases h3 : isSmallQuiet x <;> simp <;> omega
        · cases h3 : isSmallQuiet x <;> simp <;> omega
    have hm_sum : m ≤ ((List.range m).filter isNonQuiet).length +
        ((List.range m).filter isLargeQuiet).length + l_small.length := by
      simpa [l_small] using hpart_len (List.range m)
    have hnonquiet_mul_L : ((List.range m).filter isNonQuiet).length * L ≤ 3 * n ^ 2 := by
      have hL_le_n : L ≤ n :=
        le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_log_le_self 2 (by omega))
      calc ((List.range m).filter isNonQuiet).length * L
        _ ≤ (3 * n) * n := Nat.mul_le_mul hnonquiet_le hL_le_n
        _ = 3 * n ^ 2 := by rw [Nat.mul_assoc, sq]
    calc m * L
      _ ≤ (((List.range m).filter isNonQuiet).length +
            ((List.range m).filter isLargeQuiet).length + l_small.length) * L :=
          Nat.mul_le_mul_right L hm_sum
      _ = ((List.range m).filter isNonQuiet).length * L +
            ((List.range m).filter isLargeQuiet).length * L + l_small.length * L := by
          simp [Nat.add_mul]
      _ ≤ 3 * n ^ 2 + 8 * n ^ 2 + 4 * n ^ 2 :=
          Nat.add_le_add (Nat.add_le_add hnonquiet_mul_L hlarge_mul_L) hsmall_mul_L
      _ = 15 * n ^ 2 := by omega

end SequenceAnalysis
end TruthMines.Results.CountFreeWeisfeilerLeman
