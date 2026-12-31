/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Pigeonhole
public import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Data.Finset.Max

/-!
# Infinite Ramsey Theorem and Full Iterated Erdős–Rado Partition Theorem

This module formalizes the Erdős–Rado partition calculus for finite-subset colorings of infinite
cardinals:

- `PartitionRel`: the ordinary partition relation `κ → (μ)^r_γ`.
- `infinite_ramsey`, `infinite_ramsey_type`, `infinite_ramsey_sym2`: **Ramsey's Infinite Theorem**
  (Ramsey 1930) in cardinal, type-level, and unordered-pair (`Sym2`) forms.
- `iterPow` and `iterPow_aleph0`: iterated cardinal exponentiation `exp_r(κ)` and its equality
  with `ℶ_ r` at `κ = ℵ₀`.
- `erdos_rado`: the **Full Iterated Erdős–Rado Partition Theorem** (Erdős & Rado 1956; Jech,
  *Set Theory*, 3rd ed., Chapter 9):
  `Order.succ (iterPow r κ) → (Order.succ κ)^{r+1}_κ` for every infinite cardinal `κ` and `r : ℕ`,
  proved via transfinite saturation chains.
- `erdos_rado_pairs` and `erdos_rado_beth`: headline specializations for pairs
  `(2 ^ κ)⁺ → (κ⁺)^2_κ` and beth numbers `ℶ_r⁺ → (ℵ₁)^{r+1}_{ℵ₀}` (Jech, Chapter 9, Theorem 9.6).
-/

@[expose] public section

set_option autoImplicit false

universe u v

open Cardinal Order Ordinal Set

namespace TruthMines.Core.SetTheory.PartitionCalculus

/-! ### Partition Relation -/

/-- The Erdős–Rado partition relation `κ → (μ)^r_γ`: for every type `α` with `κ ≤ #α`, every
color type `C` with `#C ≤ γ`, and every coloring of `r`-element finite subsets of `α` by `C`,
there exist a homogeneous subset `H ⊆ α` with `μ ≤ #H` and a color `c : C`. Note that requiring an
explicit color witness `c : C` matches the standard infinite-cardinal setting (`κ ≥ r`, where any
coloring forces `C` nonempty); in the degenerate finite regime `κ < r` with `C` empty, the
relation is false under this convention. -/
def PartitionRel (κ μ γ : Cardinal.{u}) (r : ℕ) : Prop :=
  ∀ (α : Type u), κ ≤ #α →
    ∀ (C : Type u), #C ≤ γ →
      ∀ (f : {s : Finset α // s.card = r} → C),
        ∃ (H : Set α) (c : C), μ ≤ #H ∧
          ∀ (s : Finset α) (hs : s.card = r), (s : Set α) ⊆ H → f ⟨s, hs⟩ = c

theorem PartitionRel.mono {κ κ' μ μ' γ γ' : Cardinal.{u}} {r : ℕ}
    (h : PartitionRel κ μ γ r) (hκ : κ ≤ κ') (hμ : μ' ≤ μ) (hγ : γ' ≤ γ) :
    PartitionRel κ' μ' γ' r := by
  intro α hα C hC f
  obtain ⟨H, c, hH, hhom⟩ := h α (hκ.trans hα) C (hC.trans hγ) f
  exact ⟨H, c, hμ.trans hH, hhom⟩

theorem PartitionRel.zero (κ γ : Cardinal.{u}) : PartitionRel κ κ γ 0 := by
  intro α hα C _ f
  refine ⟨Set.univ, f ⟨∅, Finset.card_empty⟩, ?_, ?_⟩
  · simpa using hα
  · intro s hs _
    have hs0 : s = ∅ := Finset.card_eq_zero.1 hs
    subst hs0
    rfl

theorem PartitionRel.one {μ γ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hγ : γ < μ.ord.cof) :
    PartitionRel μ μ γ 1 := by
  intro α hα C hC f
  let g : α → C := fun x => f ⟨{x}, Finset.card_singleton x⟩
  obtain ⟨c, hc⟩ := Cardinal.infinite_pigeonhole_card g μ hα hμ (hC.trans_lt hγ)
  refine ⟨g ⁻¹' {c}, c, hc, ?_⟩
  intro s hs hsub
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hs
  have hx : x ∈ g ⁻¹' {c} := hsub (by simp)
  simpa [g] using hx

/-! ### Infinite Ramsey Theorem -/

/-- **Infinite Ramsey Theorem** (Ramsey 1930): for all `r k : ℕ`, `ℵ₀ → (ℵ₀)^r_k`. -/
theorem infinite_ramsey (r k : ℕ) : PartitionRel.{u} ℵ₀ ℵ₀ (k : Cardinal.{u}) r := by
  induction r with
  | zero => exact PartitionRel.zero ℵ₀ (k : Cardinal.{u})
  | succ r ih =>
    intro α hα C hC f
    classical
    have hstep : ∀ (A : Set α), ℵ₀ ≤ #A →
        ∃ (x : α) (A' : Set α) (c : C) (_ : x ∈ A) (hA'sub : A' ⊆ A \ {x}),
          ℵ₀ ≤ #A' ∧
            ∀ (s : Finset α) (hs : s.card = r) (hsub : (s : Set α) ⊆ A'),
              f ⟨insert x s, by
                have hxns : x ∉ s := fun hxs => (hA'sub (hsub hxs)).2 (Set.mem_singleton x)
                rw [Finset.card_insert_of_notMem hxns, hs]⟩ = c := by
      intro A hA
      have hAne : A.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        subst hempty
        simp [Cardinal.aleph0_pos.not_ge] at hA
      obtain ⟨x, hxA⟩ := hAne
      let B : Set α := A \ {x}
      have hB_card : ℵ₀ ≤ #B := by
        have hA_inf : A.Infinite := Set.infinite_coe_iff.1 (Cardinal.infinite_iff.2 hA)
        have hB_inf : B.Infinite := hA_inf.sdiff (Set.finite_singleton x)
        exact Cardinal.infinite_iff.1 (Set.infinite_coe_iff.2 hB_inf)
      let g : {s : Finset B // s.card = r} → C := fun ⟨s, hs⟩ =>
        let s' : Finset α := s.map ⟨Subtype.val, Subtype.val_injective⟩
        have hxns' : x ∉ s' := by
          simp only [s', Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
          intro y _ hyx
          exact y.2.2 (Set.mem_singleton_iff.2 hyx)
        f ⟨insert x s', by rw [Finset.card_insert_of_notMem hxns', Finset.card_map, hs]⟩
      obtain ⟨H, c, hH_card, hH_hom⟩ := ih B hB_card C hC g
      let A' : Set α := Subtype.val '' H
      have hA'_sub : A' ⊆ B := by
        rintro _ ⟨y, _, rfl⟩
        exact y.2
      have hA'_card : ℵ₀ ≤ #A' := by
        rwa [Cardinal.mk_image_eq Subtype.val_injective]
      refine ⟨x, A', c, hxA, hA'_sub, hA'_card, ?_⟩
      intro s hs hsub
      let t : Finset B := s.attach.map
        ⟨fun y => ⟨y.1, hA'_sub (hsub y.2)⟩,
          fun y₁ y₂ h => Subtype.ext (Subtype.mk.inj h)⟩
      have ht_card : t.card = r := by
        rw [Finset.card_map, Finset.card_attach, hs]
      have ht_sub : (t : Set B) ⊆ H := by
        intro y hy
        simp only [t, Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and,
          Subtype.exists] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        obtain ⟨z, hzH, hza⟩ := hsub ha
        have hzy : z = ⟨a, hA'_sub (hsub ha)⟩ := Subtype.ext hza
        change (⟨a, hA'_sub (hsub ha)⟩ : B) ∈ H
        exact hzy ▸ hzH
      have ht_map : t.map ⟨Subtype.val, Subtype.val_injective⟩ = s := by
        ext a
        simp only [t, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk, true_and,
          Subtype.exists]
        constructor
        · rintro ⟨_, _, ⟨b, hb, h⟩, rfl⟩
          cases h
          exact hb
        · intro ha
          exact ⟨a, hA'_sub (hsub ha), ⟨a, ha, rfl⟩, rfl⟩
      have hgt := hH_hom t ht_card ht_sub
      dsimp only [g] at hgt
      convert hgt using 2
      exact Subtype.ext (congrArg (insert x) ht_map.symm)
    let State := {A : Set α // ℵ₀ ≤ #A}
    let nextState : State → State := fun S =>
      let h := hstep S.1 S.2
      ⟨h.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1⟩
    have hUniv : ℵ₀ ≤ #(Set.univ : Set α) := by simpa using hα
    let seq : ℕ → State := Nat.rec ⟨Set.univ, hUniv⟩ fun _ S => nextState S
    let x : ℕ → α := fun n => (hstep (seq n).1 (seq n).2).choose
    let cseq : ℕ → C := fun n => (hstep (seq n).1 (seq n).2).choose_spec.choose_spec.choose
    have hx_mem : ∀ n, x n ∈ (seq n).1 := fun n =>
      (hstep (seq n).1 (seq n).2).choose_spec.choose_spec.choose_spec.choose
    have hseq_sub : ∀ n, (seq (n + 1)).1 ⊆ (seq n).1 \ {x n} := fun n =>
      (hstep (seq n).1 (seq n).2).choose_spec.choose_spec.choose_spec.choose_spec.choose
    have hseq_hom : ∀ n (s : Finset α) (hs : s.card = r) (hsub : (s : Set α) ⊆ (seq (n + 1)).1),
        f ⟨insert (x n) s, by
          have hxns : x n ∉ s := fun hxs => (hseq_sub n (hsub hxs)).2 (Set.mem_singleton (x n))
          rw [Finset.card_insert_of_notMem hxns, hs]⟩ = cseq n := fun n =>
      (hstep (seq n).1 (seq n).2).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2
    have hseq_anti : ∀ {m n : ℕ}, m ≤ n → (seq n).1 ⊆ (seq m).1 := by
      intro m n hmn
      induction hmn with
      | refl => exact Subset.rfl
      | @step k _ ih => exact ((hseq_sub k).trans Set.sdiff_subset).trans ih
    have hx_mem_of_lt : ∀ {m n : ℕ}, m < n → x n ∈ (seq (m + 1)).1 := fun hmn =>
      hseq_anti hmn (hx_mem _)
    have hx_inj : Function.Injective x := by
      intro m n hmn
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hseq_sub m (hx_mem_of_lt hlt)).2 (Set.mem_singleton_iff.2 hmn.symm)
      · exact (hseq_sub n (hx_mem_of_lt hgt)).2 (Set.mem_singleton_iff.2 hmn)
    -- Pigeonhole on the sequence of colors `cseq : ℕ → C`.
    have hC_lt : #C < (ℵ₀ : Cardinal.{u}).ord.cof := by
      rw [Cardinal.isRegular_aleph0.cof_ord]
      exact hC.trans_lt (Cardinal.natCast_lt_aleph0 (n := k))
    have hNat_card : ℵ₀ ≤ #(ULift.{u} ℕ) := by
      rw [Cardinal.mk_uLift, Cardinal.mk_denumerable, Cardinal.lift_aleph0]
    obtain ⟨c, hc⟩ :=
      Cardinal.infinite_pigeonhole_card (fun n : ULift.{u} ℕ => cseq n.down) ℵ₀
        hNat_card le_rfl hC_lt
    let N : Set ℕ := {n : ℕ | cseq n = c}
    have hN_card : ℵ₀ ≤ #(ULift.{u} N) := by
      have heq : #(ULift.{u} N) = #((fun n : ULift.{u} ℕ => cseq n.down) ⁻¹' {c}) := by
        refine Cardinal.mk_congr
          { toFun := fun n => ⟨ULift.up n.down.1, n.down.2⟩
            invFun := fun n => ULift.up ⟨n.1.down, n.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rwa [heq]
    let H : Set α := x '' N
    have hH_card : ℵ₀ ≤ #H := by
      have heq : #(ULift.{u} N) = #H := by
        refine Cardinal.mk_congr
          { toFun := fun n => ⟨x n.down.1, ⟨n.down.1, n.down.2, rfl⟩⟩
            invFun := fun y =>
              let hy : ∃ n ∈ N, x n = y.1 := y.2
              ULift.up ⟨hy.choose, hy.choose_spec.1⟩
            left_inv := fun n => by
              apply ULift.ext
              apply Subtype.ext
              exact hx_inj
                (Exists.choose_spec (⟨n.down.1, n.down.2, rfl⟩ : ∃ m ∈ N, x m = x n.down.1)).2
            right_inv := fun y => by
              apply Subtype.ext
              exact (Exists.choose_spec (y.2 : ∃ m ∈ N, x m = y.1)).2 }
      rwa [← heq]
    refine ⟨H, c, hH_card, ?_⟩
    intro s hs hsub
    have hpull : ∀ y : s, ∃ n ∈ N, x n = y.1 := fun y => hsub y.2
    let t : Finset ℕ := s.attach.image fun y => (hpull y).choose
    have ht_img : t.image x = s := by
      ext a
      simp only [t, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        have hspec := (hpull ⟨b, hb⟩).choose_spec.2
        rwa [hspec]
      · intro ha
        exact ⟨(hpull ⟨a, ha⟩).choose, ⟨a, ha, rfl⟩, (hpull ⟨a, ha⟩).choose_spec.2⟩
    have ht_card : t.card = r + 1 := by
      rw [← Finset.card_image_of_injective t hx_inj, ht_img, hs]
    have ht_sub : ∀ n ∈ t, n ∈ N := by
      intro n hn
      simp only [t, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hn
      obtain ⟨b, hb, rfl⟩ := hn
      exact (hpull ⟨b, hb⟩).choose_spec.1
    have ht_ne : t.Nonempty := Finset.card_pos.1 (by rw [ht_card]; exact Nat.succ_pos r)
    let n₀ := t.min' ht_ne
    have hn₀_mem : n₀ ∈ t := Finset.min'_mem t ht_ne
    let s₀ : Finset α := (t.erase n₀).image x
    have hs₀_card : s₀.card = r := by
      rw [Finset.card_image_of_injective _ hx_inj, Finset.card_erase_of_mem hn₀_mem, ht_card]
      exact Nat.pred_succ r
    have hs₀_sub : (s₀ : Set α) ⊆ (seq (n₀ + 1)).1 := by
      intro a ha
      simp only [s₀, Finset.mem_coe, Finset.mem_image, Finset.mem_erase] at ha
      obtain ⟨m, ⟨hm_ne, hm_t⟩, rfl⟩ := ha
      have hle : n₀ ≤ m := Finset.min'_le t m hm_t
      exact hx_mem_of_lt (lt_of_le_of_ne hle (Ne.symm hm_ne))
    have hs_eq : insert (x n₀) s₀ = s := by
      rw [← ht_img]
      simp only [s₀, ← Finset.image_insert, Finset.insert_erase hn₀_mem]
    have hfin := hseq_hom n₀ s₀ hs₀_card hs₀_sub
    have h1 : f ⟨s, hs⟩ = f ⟨insert (x n₀) s₀, hs_eq.symm ▸ hs⟩ :=
      congrArg f (Subtype.ext hs_eq.symm)
    rw [h1, hfin]
    exact ht_sub n₀ hn₀_mem

/-- **Type-level Infinite Ramsey Theorem**: every finite coloring of `r`-element subsets of an
infinite type `α` admits an infinite homogeneous subset `H ⊆ α`. -/
theorem infinite_ramsey_type {α : Type u} [Infinite α] {C : Type v} [Finite C] (r : ℕ)
    (f : {s : Finset α // s.card = r} → C) :
    ∃ (H : Set α) (c : C), H.Infinite ∧
      ∀ (s : Finset α) (hs : s.card = r), (s : Set α) ⊆ H → f ⟨s, hs⟩ = c := by
  obtain ⟨k, ⟨eC⟩⟩ := Finite.exists_equiv_fin C
  let f' : {s : Finset α // s.card = r} → ULift.{u} (Fin k) := fun s => ULift.up (eC (f s))
  have hα : ℵ₀ ≤ #α := Cardinal.aleph0_le_mk α
  have hC : #(ULift.{u} (Fin k)) ≤ (k : Cardinal.{u}) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast]
  obtain ⟨H, ⟨c'⟩, hH_card, hH_hom⟩ := infinite_ramsey.{u} r k α hα (ULift.{u} (Fin k)) hC f'
  refine ⟨H, eC.symm c', Set.infinite_coe_iff.1 (Cardinal.infinite_iff.2 hH_card), ?_⟩
  intro s hs hsub
  have h := congrArg ULift.down (hH_hom s hs hsub)
  dsimp only [f'] at h
  exact eC.injective (by simp [h])

/-- **Unordered-Pair (`Sym2`) Infinite Ramsey Theorem**: every finite coloring of unordered pairs
of an infinite type `α` admits an infinite monochromatic subset `H ⊆ α`. -/
theorem infinite_ramsey_sym2 {α : Type u} [Infinite α] {C : Type v} [Finite C]
    (f : Sym2 α → C) :
    ∃ (H : Set α) (c : C), H.Infinite ∧
      ∀ x ∈ H, ∀ y ∈ H, x ≠ y → f s(x, y) = c := by
  classical
  let g : {s : Finset α // s.card = 2} → C := fun ⟨s, hs⟩ =>
    let h := Finset.card_eq_two.1 hs
    f s(h.choose, h.choose_spec.choose)
  obtain ⟨H, c, hH_inf, hH_hom⟩ := infinite_ramsey_type 2 g
  refine ⟨H, c, hH_inf, ?_⟩
  intro x hx y hy hxy
  let s : Finset α := {x, y}
  have hs : s.card = 2 := Finset.card_pair hxy
  have hsub : (s : Set α) ⊆ H := by
    intro z hz
    simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hgs : f s((Finset.card_eq_two.1 hs).choose, (Finset.card_eq_two.1 hs).choose_spec.choose) = c :=
    hH_hom s hs hsub
  have hspec := (Finset.card_eq_two.1 hs).choose_spec.choose_spec
  let a := (Finset.card_eq_two.1 hs).choose
  let b := (Finset.card_eq_two.1 hs).choose_spec.choose
  have hpair_eq : s(a, b) = s(x, y) := by
    have ha_mem : a ∈ s := hspec.2 ▸ Finset.mem_insert_self a {b}
    have hb_mem : b ∈ s := hspec.2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have hab : a ≠ b := hspec.1
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
    rcases ha_mem with hax | hay <;> rcases hb_mem with hbx | hby
    · exact (hab (hax.trans hbx.symm)).elim
    · rw [hax, hby]
    · rw [hay, hbx]; exact Sym2.eq_swap
    · exact (hab (hay.trans hby.symm)).elim
  rw [← hpair_eq]
  exact hgs

/-! ### Iterated Cardinal Exponentiation and Beth Numbers -/

/-- Iterated base-2 cardinal exponentiation: `iterPow 0 κ = κ`,
`iterPow (r + 1) κ = 2 ^ iterPow r κ`. -/
def iterPow : ℕ → Cardinal.{u} → Cardinal.{u}
  | 0, κ => κ
  | r + 1, κ => (2 : Cardinal.{u}) ^ iterPow r κ

theorem iterPow_zero (κ : Cardinal.{u}) : iterPow 0 κ = κ := rfl

theorem iterPow_succ (r : ℕ) (κ : Cardinal.{u}) :
    iterPow (r + 1) κ = (2 : Cardinal.{u}) ^ iterPow r κ := rfl

theorem le_iterPow (r : ℕ) (κ : Cardinal.{u}) : κ ≤ iterPow r κ := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact ih.trans (Cardinal.cantor (iterPow r κ)).le

theorem iterPow_aleph0 (r : ℕ) : iterPow r ℵ₀ = ℶ_ (r : Ordinal.{u}) := by
  induction r with
  | zero => simp [iterPow, Cardinal.beth_zero]
  | succ r ih => simp [iterPow, ih, Cardinal.beth_add_one]

/-! ### Full Iterated Erdős–Rado Partition Theorem -/

private lemma mk_Iio_toType_le_of_succ {lam : Cardinal.{u}}
    (i : (Order.succ lam).ord.ToType) : #(Set.Iio i) ≤ lam := by
  have hlt : #(Set.Iio i) < Order.succ lam := by
    simpa [Cardinal.mk_ord_toType] using
      Cardinal.mk_Iio_lt i (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
  exact Order.lt_succ_iff.1 hlt

private lemma mk_subsets_le_pow {α : Type u} {U : Set α} {lam : Cardinal.{u}}
    (hlam : ℵ₀ ≤ lam) (hU : #U ≤ (2 : Cardinal.{u}) ^ lam) :
    #{S : Set α // S ⊆ U ∧ #S ≤ lam} ≤ (2 : Cardinal.{u}) ^ lam := by
  let L := lam.ord.ToType
  have hL : #L = lam := Cardinal.mk_ord_toType lam
  have h2lam_inf : ℵ₀ ≤ (2 : Cardinal.{u}) ^ lam := hlam.trans (Cardinal.cantor lam).le
  let Code := Option (L → U)
  have hex : ∀ S : {S : Set α // S ⊆ U ∧ #S ≤ lam}, ∃ c : Code,
      match c with
      | none => S.1 = ∅
      | some g => Set.range (fun l : L => (g l).1) = S.1 := by
    intro S
    by_cases hS : S.1 = ∅
    · exact ⟨none, hS⟩
    · have : Nonempty S.1 := (Set.nonempty_iff_ne_empty.2 hS).to_subtype
      have hS_le : #S.1 ≤ #L := S.2.2.trans_eq hL.symm
      obtain ⟨emb⟩ := (Cardinal.le_def _ _).1 hS_le
      obtain ⟨surj, hleft⟩ := emb.injective.hasLeftInverse
      let g : L → U := fun l => ⟨(surj l).1, S.2.1 (surj l).2⟩
      refine ⟨some g, ?_⟩
      ext x
      constructor
      · rintro ⟨l, rfl⟩
        exact (surj l).2
      · intro hx
        refine ⟨emb ⟨x, hx⟩, ?_⟩
        simp [g, hleft ⟨x, hx⟩]
  choose φ hφ using hex
  have hφ_inj : Function.Injective φ := by
    intro S₁ S₂ h12
    apply Subtype.ext
    cases h₁ : φ S₁ with
    | none =>
      have h₂ : φ S₂ = none := h12.symm.trans h₁
      have e₁ := hφ S₁; rw [h₁] at e₁
      have e₂ := hφ S₂; rw [h₂] at e₂
      exact e₁.trans e₂.symm
    | some g =>
      have h₂ : φ S₂ = some g := h12.symm.trans h₁
      have e₁ := hφ S₁; rw [h₁] at e₁
      have e₂ := hφ S₂; rw [h₂] at e₂
      exact e₁.symm.trans e₂
  calc #{S : Set α // S ⊆ U ∧ #S ≤ lam}
      ≤ #Code := Cardinal.mk_le_of_injective hφ_inj
    _ = #(L → U) + 1 := Cardinal.mk_option
    _ = (#U) ^ (#L) + 1 := by rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
    _ = (#U) ^ lam + 1 := by rw [hL]
    _ ≤ ((2 : Cardinal.{u}) ^ lam) ^ lam + 1 := by
        gcongr
        exact Cardinal.power_le_power_right hU
    _ = (2 : Cardinal.{u}) ^ (lam * lam) + 1 := by rw [← Cardinal.power_mul]
    _ = (2 : Cardinal.{u}) ^ lam + 1 := by rw [Cardinal.mul_eq_self hlam]
    _ = (2 : Cardinal.{u}) ^ lam :=
        Cardinal.add_eq_left h2lam_inf (Cardinal.one_lt_aleph0.le.trans h2lam_inf)

private lemma mk_finsets_card_le {α : Type u} {S : Set α} {lam : Cardinal.{u}}
    (hlam : ℵ₀ ≤ lam) (hS : #S ≤ lam) (k : ℕ) (hk : 1 ≤ k) :
    #{A : Finset α // A.card = k ∧ (A : Set α) ⊆ S} ≤ lam := by
  classical
  let Code := ULift.{u} (Fin k) → S
  have hex : ∀ A : {A : Finset α // A.card = k ∧ (A : Set α) ⊆ S},
      ∃ g : Code, Finset.univ.image (fun i : Fin k => (g (ULift.up i)).1) = A.1 := by
    intro A
    have hcard : Fintype.card A.1 = k := by simp [A.2.1]
    let eqv : Fin k ≃ A.1 := (Fintype.equivFinOfCardEq hcard).symm
    let g : Code := fun i => ⟨(eqv i.down).1, A.2.2 (eqv i.down).2⟩
    refine ⟨g, ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, g]
    constructor
    · rintro ⟨i, rfl⟩
      exact (eqv i).2
    · intro hx
      exact ⟨eqv.symm ⟨x, hx⟩, by simp⟩
  choose φ hφ using hex
  have hφ_inj : Function.Injective φ := by
    intro A₁ A₂ h12
    apply Subtype.ext
    rw [← hφ A₁, ← hφ A₂, h12]
  have hFin : #(ULift.{u} (Fin k)) = (k : Cardinal.{u}) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast]
  calc #{A : Finset α // A.card = k ∧ (A : Set α) ⊆ S}
      ≤ #Code := Cardinal.mk_le_of_injective hφ_inj
    _ = (#S) ^ (k : Cardinal.{u}) := by
        rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, hFin]
    _ ≤ lam ^ (k : Cardinal.{u}) := Cardinal.power_le_power_right hS
    _ = lam := Cardinal.power_nat_eq hlam hk

/-- **Full Iterated Erdős–Rado Partition Theorem** (Erdős & Rado 1956; Jech, *Set Theory*,
3rd ed., Chapter 9; the beth-number specialization `erdos_rado_beth` is Theorem 9.6): for every
infinite cardinal `κ` and every `r : ℕ`, `Order.succ (iterPow r κ) → (Order.succ κ)^{r+1}_κ`. -/
theorem erdos_rado {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (r : ℕ) :
    PartitionRel (Order.succ (iterPow r κ)) (Order.succ κ) κ (r + 1) := by
  induction r with
  | zero =>
    rw [iterPow_zero]
    have hreg : (Order.succ κ).IsRegular := Cardinal.isRegular_succ hκ
    exact PartitionRel.one hreg.aleph0_le (by rw [hreg.cof_ord]; exact Order.lt_succ κ)
  | succ r ih =>
    rw [iterPow_succ]
    set lam : Cardinal.{u} := iterPow r κ
    have hκ_le_lam : κ ≤ lam := le_iterPow r κ
    have hlam : ℵ₀ ≤ lam := hκ.trans hκ_le_lam
    have h2lam_inf : ℵ₀ ≤ (2 : Cardinal.{u}) ^ lam := hlam.trans (Cardinal.cantor lam).le
    have h2lam_ne : (2 : Cardinal.{u}) ^ lam ≠ 0 := (Cardinal.aleph0_pos.trans_le h2lam_inf).ne'
    intro α hα C hC f
    classical
    -- Saturation operator on subsets `U ⊆ α` of cardinality ≤ `2 ^ lam`.
    let SmallSub (U : Set α) := {S : Set α // S ⊆ U ∧ #S ≤ lam}
    let SubR (S : Set α) := {A : Finset α // A.card = r + 1 ∧ (A : Set α) ⊆ S}
    let Realizable (S : Set α) (φ : SubR S → C) : Prop :=
      ∃ (y : α) (hyS : y ∉ S),
        ∀ (A : Finset α) (hA : A.card = r + 1) (hAS : (A : Set α) ⊆ S),
          f ⟨insert y A, by
            have hyn : y ∉ A := fun hyA => hyS (hAS hyA)
            rw [Finset.card_insert_of_notMem hyn, hA]⟩ = φ ⟨A, hA, hAS⟩
    let Param (U : Set α) := {p : Σ S : SmallSub U, (SubR S.1 → C) // Realizable p.1.1 p.2}
    let step (U : Set α) : Set α := U ∪ Set.range (fun p : Param U => p.2.choose)
    have hstep_card : ∀ U : Set α, #U ≤ (2 : Cardinal.{u}) ^ lam →
        #(step U) ≤ (2 : Cardinal.{u}) ^ lam := by
      intro U hU
      have hParam_le : #(Param U) ≤ (2 : Cardinal.{u}) ^ lam := by
        have h1 : #(Param U) ≤ #(Σ S : SmallSub U, (SubR S.1 → C)) :=
          Cardinal.mk_subtype_le _
        have hfiber : ∀ S : SmallSub U, #(SubR S.1 → C) ≤ (2 : Cardinal.{u}) ^ lam := by
          intro S
          have hSubR : #(SubR S.1) ≤ lam :=
            mk_finsets_card_le hlam S.2.2 (r + 1) (Nat.succ_pos r)
          calc #(SubR S.1 → C)
              = (#C) ^ (#(SubR S.1)) := by
                  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
            _ ≤ ((2 : Cardinal.{u}) ^ lam) ^ (#(SubR S.1)) :=
                  Cardinal.power_le_power_right
                    (hC.trans (hκ_le_lam.trans (Cardinal.cantor lam).le))
            _ ≤ ((2 : Cardinal.{u}) ^ lam) ^ lam :=
                  Cardinal.power_le_power_left h2lam_ne hSubR
            _ = (2 : Cardinal.{u}) ^ (lam * lam) := (Cardinal.power_mul).symm
            _ = (2 : Cardinal.{u}) ^ lam := by rw [Cardinal.mul_eq_self hlam]
        have hsum : #(Σ S : SmallSub U, (SubR S.1 → C)) ≤ (2 : Cardinal.{u}) ^ lam := by
          rw [Cardinal.mk_sigma]
          calc Cardinal.sum (fun S : SmallSub U => #(SubR S.1 → C))
              ≤ Cardinal.sum (fun _ : SmallSub U => (2 : Cardinal.{u}) ^ lam) :=
                Cardinal.sum_le_sum _ _ hfiber
            _ = #(SmallSub U) * (2 : Cardinal.{u}) ^ lam := by
                rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
            _ ≤ (2 : Cardinal.{u}) ^ lam * (2 : Cardinal.{u}) ^ lam := by
                have := mk_subsets_le_pow hlam hU
                gcongr
            _ = (2 : Cardinal.{u}) ^ lam := Cardinal.mul_eq_self h2lam_inf
        exact h1.trans hsum
      calc #(step U)
          ≤ #U + #(Set.range (fun p : Param U => p.2.choose)) := Cardinal.mk_union_le _ _
        _ ≤ (2 : Cardinal.{u}) ^ lam + #(Param U) :=
            add_le_add hU Cardinal.mk_range_le
        _ ≤ (2 : Cardinal.{u}) ^ lam + (2 : Cardinal.{u}) ^ lam :=
            add_le_add le_rfl hParam_le
        _ = (2 : Cardinal.{u}) ^ lam := Cardinal.add_eq_self h2lam_inf
    -- Transfinite saturation chain `X : I → Set α` of length `Order.succ lam`.
    let I := (Order.succ lam).ord.ToType
    have hI_card : #I = Order.succ lam := Cardinal.mk_ord_toType (Order.succ lam)
    let X : I → Set α := WellFoundedLT.fix (fun ξ rec => step (⋃ η : Set.Iio ξ, rec η.1 η.2))
    have hX_eq : ∀ ξ : I, X ξ = step (⋃ η : Set.Iio ξ, X η.1) := fun ξ =>
      WellFoundedLT.fix_eq (fun ξ rec => step (⋃ η : Set.Iio ξ, rec η.1 η.2)) ξ
    have hX_card : ∀ ξ : I, #(X ξ) ≤ (2 : Cardinal.{u}) ^ lam := by
      intro ξ
      induction ξ using WellFoundedLT.induction with
      | ind ξ ih =>
        rw [hX_eq ξ]
        apply hstep_card
        calc #(⋃ η : Set.Iio ξ, X η.1)
            ≤ Cardinal.sum (fun η : Set.Iio ξ => #(X η.1)) := Cardinal.mk_iUnion_le_sum_mk
          _ ≤ Cardinal.sum (fun _ : Set.Iio ξ => (2 : Cardinal.{u}) ^ lam) :=
              Cardinal.sum_le_sum _ _ fun η => ih η.1 η.2
          _ = #(Set.Iio ξ) * (2 : Cardinal.{u}) ^ lam := by
              rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
          _ ≤ lam * (2 : Cardinal.{u}) ^ lam := by
              have := mk_Iio_toType_le_of_succ ξ
              gcongr
          _ ≤ (2 : Cardinal.{u}) ^ lam * (2 : Cardinal.{u}) ^ lam := by
              have := (Cardinal.cantor lam).le
              gcongr
          _ = (2 : Cardinal.{u}) ^ lam := Cardinal.mul_eq_self h2lam_inf
    -- The total union `U_all := ⋃ ξ : I, X ξ` has size ≤ `2 ^ lam < #α`, so pick `aStar ∉ U_all`.
    let U_all : Set α := ⋃ ξ : I, X ξ
    have hU_all_card : #U_all ≤ (2 : Cardinal.{u}) ^ lam := by
      calc #U_all
          ≤ Cardinal.sum (fun ξ : I => #(X ξ)) := Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum (fun _ : I => (2 : Cardinal.{u}) ^ lam) :=
            Cardinal.sum_le_sum _ _ hX_card
        _ = #I * (2 : Cardinal.{u}) ^ lam := by
            rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
        _ = Order.succ lam * (2 : Cardinal.{u}) ^ lam := by rw [hI_card]
        _ ≤ (2 : Cardinal.{u}) ^ lam * (2 : Cardinal.{u}) ^ lam := by
            have := Order.succ_le_of_lt (Cardinal.cantor lam)
            gcongr
        _ = (2 : Cardinal.{u}) ^ lam := Cardinal.mul_eq_self h2lam_inf
    have hU_all_ne_univ : ∃ aStar : α, aStar ∉ U_all := by
      by_contra h
      push Not at h
      have huniv : U_all = Set.univ := Set.eq_univ_of_forall h
      have hle : #α ≤ (2 : Cardinal.{u}) ^ lam := by
        simpa [huniv] using hU_all_card
      exact (Order.lt_succ ((2 : Cardinal.{u}) ^ lam)).not_ge (hα.trans hle)
    obtain ⟨aStar, haStar⟩ := hU_all_ne_univ
    -- Recursively build `a : I → α` with `a ξ ∈ X ξ`, `a ξ ∉ {a η | η < ξ}`, and
    -- `f (insert (a ξ) A) = f (insert aStar A)` for all `(r+1)`-subsets `A ⊆ {a η | η < ξ}`.
    let stepA : ∀ ξ : I, (∀ η, η < ξ → {x : α // x ∈ X η}) → {x : α // x ∈ X ξ} :=
      fun ξ rec =>
        let Sξ : Set α := Set.range (fun η : Set.Iio ξ => (rec η.1 η.2).1)
        have hSξ_sub : Sξ ⊆ ⋃ η : Set.Iio ξ, X η.1 := by
          rintro _ ⟨η, rfl⟩
          exact Set.mem_iUnion.2 ⟨η, (rec η.1 η.2).2⟩
        have hSξ_card : #Sξ ≤ lam :=
          Cardinal.mk_range_le.trans (mk_Iio_toType_le_of_succ ξ)
        have haStar_not_Sξ : aStar ∉ Sξ := by
          intro hmem
          obtain ⟨η, hη⟩ := hmem
          exact haStar (Set.mem_iUnion.2 ⟨η.1, hη ▸ (rec η.1 η.2).2⟩)
        let φξ : SubR Sξ → C := fun ⟨A, hA, hAS⟩ =>
          f ⟨insert aStar A, by
            have hnot : aStar ∉ A := fun h => haStar_not_Sξ (hAS h)
            rw [Finset.card_insert_of_notMem hnot, hA]⟩
        have hreal : Realizable Sξ φξ :=
          ⟨aStar, haStar_not_Sξ, fun _ _ _ => rfl⟩
        let p : Param (⋃ η : Set.Iio ξ, X η.1) := ⟨⟨⟨Sξ, hSξ_sub, hSξ_card⟩, φξ⟩, hreal⟩
        ⟨hreal.choose, by
          rw [hX_eq ξ]
          exact Or.inr ⟨p, rfl⟩⟩
    let aDep : ∀ ξ : I, {x : α // x ∈ X ξ} := WellFoundedLT.fix stepA
    let a : I → α := fun ξ => (aDep ξ).1
    have ha_mem : ∀ ξ : I, a ξ ∈ X ξ := fun ξ => (aDep ξ).2
    have ha_not_mem : ∀ ξ : I, a ξ ∉ Set.range (fun η : Set.Iio ξ => a η.1) := by
      intro ξ
      have hfix : aDep ξ = stepA ξ (fun η _ => aDep η) := WellFoundedLT.fix_eq stepA ξ
      have ha_eq : a ξ = (stepA ξ (fun η _ => aDep η)).1 := congrArg Subtype.val hfix
      dsimp only [stepA] at ha_eq
      set Sξ : Set α := Set.range (fun η : Set.Iio ξ => a η.1)
      have haStar_not_Sξ : aStar ∉ Sξ := by
        intro hmem
        obtain ⟨η, hη⟩ := hmem
        exact haStar (Set.mem_iUnion.2 ⟨η.1, hη ▸ ha_mem η.1⟩)
      let φξ : SubR Sξ → C := fun ⟨B, hB, hBS⟩ =>
        f ⟨insert aStar B, by
          have hnot : aStar ∉ B := fun h => haStar_not_Sξ (hBS h)
          rw [Finset.card_insert_of_notMem hnot, hB]⟩
      have hreal : Realizable Sξ φξ := ⟨aStar, haStar_not_Sξ, fun _ _ _ => rfl⟩
      rw [ha_eq]
      exact hreal.choose_spec.choose
    have ha_color : ∀ (ξ : I) (A : Finset α) (hA : A.card = r + 1)
        (hAS : (A : Set α) ⊆ Set.range (fun η : Set.Iio ξ => a η.1)),
        f ⟨insert (a ξ) A, by
          have hnot : a ξ ∉ A := fun h => ha_not_mem ξ (hAS h)
          rw [Finset.card_insert_of_notMem hnot, hA]⟩ =
        f ⟨insert aStar A, by
          have hnot : aStar ∉ A := fun h => by
            obtain ⟨η, hη⟩ := hAS h
            exact haStar (Set.mem_iUnion.2 ⟨η.1, hη ▸ ha_mem η.1⟩)
          rw [Finset.card_insert_of_notMem hnot, hA]⟩ := by
      intro ξ A hA hAS
      have hfix : aDep ξ = stepA ξ (fun η _ => aDep η) := WellFoundedLT.fix_eq stepA ξ
      have ha_eq : a ξ = (stepA ξ (fun η _ => aDep η)).1 := congrArg Subtype.val hfix
      dsimp only [stepA] at ha_eq
      set Sξ : Set α := Set.range (fun η : Set.Iio ξ => a η.1)
      have haStar_not_Sξ : aStar ∉ Sξ := by
        intro hmem
        obtain ⟨η, hη⟩ := hmem
        exact haStar (Set.mem_iUnion.2 ⟨η.1, hη ▸ ha_mem η.1⟩)
      let φξ : SubR Sξ → C := fun ⟨B, hB, hBS⟩ =>
        f ⟨insert aStar B, by
          have hnot : aStar ∉ B := fun h => haStar_not_Sξ (hBS h)
          rw [Finset.card_insert_of_notMem hnot, hB]⟩
      have hreal : Realizable Sξ φξ := ⟨aStar, haStar_not_Sξ, fun _ _ _ => rfl⟩
      have h1 := hreal.choose_spec.choose_spec A hA hAS
      convert h1 using 2
      exact Subtype.ext (congrArg (fun x => insert x A) ha_eq)
    have ha_inj : Function.Injective a := by
      intro ξ₁ ξ₂ h12
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ha_not_mem ξ₂ ⟨⟨ξ₁, hlt⟩, h12⟩
      · exact ha_not_mem ξ₁ ⟨⟨ξ₂, hgt⟩, h12.symm⟩
    -- Apply the induction hypothesis to `g t := f (insert aStar (t.image a))` on `I`.
    have haStar_not_range : ∀ ξ : I, a ξ ≠ aStar := fun ξ heq =>
      haStar (Set.mem_iUnion.2 ⟨ξ, heq ▸ ha_mem ξ⟩)
    let g : {t : Finset I // t.card = r + 1} → C := fun ⟨t, ht⟩ =>
      f ⟨insert aStar (t.image a), by
        have hnot : aStar ∉ t.image a := by
          simp only [Finset.mem_image, not_exists, not_and]
          intro ξ _
          exact haStar_not_range ξ
        rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective t ha_inj, ht]⟩
    obtain ⟨H₀, c, hH₀_card, hH₀_hom⟩ := ih I hI_card.ge C hC g
    let H : Set α := a '' H₀
    refine ⟨H, c, ?_, ?_⟩
    · rwa [Cardinal.mk_image_eq ha_inj]
    · intro s hs hsub
      have hpull : ∀ y : s, ∃ ξ ∈ H₀, a ξ = y.1 := fun y => hsub y.2
      let u : Finset I := s.attach.image fun y => (hpull y).choose
      have hu_img : u.image a = s := by
        ext x
        simp only [u, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact (hpull ⟨y, hy⟩).choose_spec.2 ▸ hy
        · intro hx
          exact ⟨(hpull ⟨x, hx⟩).choose, ⟨x, hx, rfl⟩, (hpull ⟨x, hx⟩).choose_spec.2⟩
      have hu_card : u.card = r + 2 := by
        rw [← Finset.card_image_of_injective u ha_inj, hu_img, hs]
      have hu_sub : (u : Set I) ⊆ H₀ := by
        intro ξ hξ
        simp only [u, Finset.mem_coe, Finset.mem_image, Finset.mem_attach,
          true_and, Subtype.exists] at hξ
        obtain ⟨y, hy, rfl⟩ := hξ
        exact (hpull ⟨y, hy⟩).choose_spec.1
      have hu_ne : u.Nonempty := Finset.card_pos.1 (by rw [hu_card]; exact Nat.succ_pos _)
      let ξ := u.max' hu_ne
      have hξ_mem : ξ ∈ u := Finset.max'_mem u hu_ne
      let t : Finset I := u.erase ξ
      have ht_card : t.card = r + 1 := by
        rw [Finset.card_erase_of_mem hξ_mem, hu_card]
        exact Nat.pred_succ (r + 1)
      have ht_sub_H₀ : (t : Set I) ⊆ H₀ := fun η hη => hu_sub (Finset.mem_of_mem_erase hη)
      let A : Finset α := t.image a
      have hA_card : A.card = r + 1 := by
        rw [Finset.card_image_of_injective t ha_inj, ht_card]
      have hA_sub_Sξ : (A : Set α) ⊆ Set.range (fun η : Set.Iio ξ => a η.1) := by
        intro x hx
        simp only [A, Finset.mem_coe, Finset.mem_image, t, Finset.mem_erase] at hx
        obtain ⟨η, ⟨hη_ne, hη_u⟩, rfl⟩ := hx
        have hη_lt : η < ξ := lt_of_le_of_ne (Finset.le_max' u η hη_u) hη_ne
        exact ⟨⟨η, hη_lt⟩, rfl⟩
      have hs_eq : insert (a ξ) A = s := by
        rw [← hu_img]
        simp only [A, t, ← Finset.image_insert, Finset.insert_erase hξ_mem]
      have hstep_eq := ha_color ξ A hA_card hA_sub_Sξ
      have h1 : f ⟨s, hs⟩ = f ⟨insert (a ξ) A, hs_eq.symm ▸ hs⟩ :=
        congrArg f (Subtype.ext hs_eq.symm)
      rw [h1]
      exact hstep_eq.trans (hH₀_hom t ht_card ht_sub_H₀)

/-- **Erdős–Rado Theorem for Pairs**: `(2 ^ κ)⁺ → (κ⁺)^2_κ` for every infinite cardinal `κ`. -/
theorem erdos_rado_pairs {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    PartitionRel (Order.succ ((2 : Cardinal.{u}) ^ κ)) (Order.succ κ) κ 2 := by
  simpa [iterPow] using erdos_rado hκ 1

/-- **Erdős–Rado Theorem for Beth Numbers**: `ℶ_r⁺ → (ℵ₁)^{r+1}_{ℵ₀}` for every `r : ℕ`. -/
theorem erdos_rado_beth (r : ℕ) :
    PartitionRel (Order.succ (ℶ_ (r : Ordinal.{u}))) (Cardinal.aleph 1) ℵ₀ (r + 1) := by
  have h := erdos_rado (le_rfl : ℵ₀ ≤ (ℵ₀ : Cardinal.{u})) r
  rwa [iterPow_aleph0, Cardinal.succ_aleph0] at h

end TruthMines.Core.SetTheory.PartitionCalculus
