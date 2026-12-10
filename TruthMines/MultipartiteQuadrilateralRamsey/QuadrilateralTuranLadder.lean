module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import TruthMines.MultipartiteQuadrilateralRamsey.FiniteFieldPolarity

/-!
# Quadrilateral Turán Upper Bounds through Fourteen Vertices

This module proves upper bounds on the quadrilateral Turán number `ex(N, C_4)` for `0 ≤ N ≤ 14`
purely inside Lean's kernel via vertex deletion, adjacent-pair deletion, neighborhood complement
deletion, and triangle-count divisibility mod `3` (formalizing the small-order extremal ladder of
Clapham–Flockhart–Sheehan 1989):

`ex(N, C_4) ≤ [0, 0, 1, 3, 4, 6, 7, 9, 11, 13, 16, 18, 21, 24, 27]` for `N = 0, …, 14`.

Immediate Ramsey consequences proved here include:
* `R_2(C_4) = 6` and `r_p(C_4, 2) = 1` for all `p ≥ 6` (`ex(6, C_4) ≤ 7`);
* `r_4(C_4, 2) ≤ 2` and `r_5(C_4, 2) ≤ 2` (`ex(8, C_4) ≤ 11`);
* `R_3(C_4) = 11` and `r_p(C_4, 3) = 1` for all `p ≥ 11` (`ex(11, C_4) ≤ 18` + `𝔽_3` polarity);
* `r_7(C_4, 3) = 2` (`ex(14, C_4) ≤ 27` + `𝔽_3` polarity), completing `r_p(C_4, 3) = 2` for the
  entire range `7 ≤ p ≤ 10`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.MultipartiteQuadrilateralRamsey

open scoped BigOperators

/-- `TuranQuadrilateralBound N B` asserts `ex(N, C_4) ≤ B` in degree-sum form: every `C_4`-free
simple graph on an `N`-element vertex type `V` has degree sum at most `2 * B`. -/
def TuranQuadrilateralBound (N B : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = N →
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj], ¬ HasQuadrilateral G →
      ∑ u : V, degreeOf G u ≤ 2 * B

/-- Tabulated upper bounds on `ex(N, C_4)` for `0 ≤ N ≤ 14`. -/
def exQuadrilateralTable : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 3
  | 4 => 4
  | 5 => 6
  | 6 => 7
  | 7 => 9
  | 8 => 11
  | 9 => 13
  | 10 => 16
  | 11 => 18
  | 12 => 21
  | 13 => 24
  | 14 => 27
  | _ => 0

/-- Every finite set admitting a fixed-point-free period-`3` permutation has cardinality
divisible by `3`. -/
theorem three_dvd_card_of_threeCycle {α : Type*} [DecidableEq α] :
    ∀ (S : Finset α) (ρ : α → α),
      (∀ x ∈ S, ρ x ∈ S) →
      (∀ x ∈ S, ρ (ρ (ρ x)) = x) →
      (∀ x ∈ S, ρ x ≠ x) →
      3 ∣ S.card := by
  intro S
  refine Nat.strongRecOn (motive := fun m => ∀ T : Finset α, T.card = m →
    ∀ ρ : α → α, (∀ x ∈ T, ρ x ∈ T) → (∀ x ∈ T, ρ (ρ (ρ x)) = x) → (∀ x ∈ T, ρ x ≠ x) →
      3 ∣ T.card) S.card ?_ S rfl
  intro m ih T hcard ρ hmem hcub hne
  by_cases hemp : T = ∅
  · subst hemp
    exact ⟨0, rfl⟩
  · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨x, hx⟩
    let y := ρ x
    let z := ρ y
    have hy : y ∈ T := hmem x hx
    have hz : z ∈ T := hmem y hy
    have hxy : x ≠ y := (hne x hx).symm
    have hyz : y ≠ z := (hne y hy).symm
    have hxz : x ≠ z := by
      intro h
      have h1 : ρ x = ρ z := congrArg ρ h
      rw [hcub x hx] at h1
      exact hne x hx h1
    let T₁ := T.erase z
    let T₂ := T₁.erase y
    let T₃ := T₂.erase x
    have hy₁ : y ∈ T₁ := Finset.mem_erase.mpr ⟨hyz, hy⟩
    have hx₂ : x ∈ T₂ := Finset.mem_erase.mpr ⟨hxy, Finset.mem_erase.mpr ⟨hxz, hx⟩⟩
    have hc1 : T₃.card + 1 = T₂.card := Finset.card_erase_add_one hx₂
    have hc2 : T₂.card + 1 = T₁.card := Finset.card_erase_add_one hy₁
    have hc3 : T₁.card + 1 = T.card := Finset.card_erase_add_one hz
    have hlt : T₃.card < m := by omega
    have hmem' : ∀ w ∈ T₃, ρ w ∈ T₃ := by
      intro w hw
      have hw_x := Finset.mem_erase.mp hw
      have hw_y := Finset.mem_erase.mp hw_x.2
      have hw_z := Finset.mem_erase.mp hw_y.2
      have hwT : w ∈ T := hw_z.2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem w hwT⟩⟩⟩
      · intro hrwx
        have hwz : w = z := by
          rw [← hcub w hwT, hrwx]
        exact hw_z.1 hwz
      · intro hrwy
        have hwx : w = x := by
          have h2 : ρ (ρ (ρ w)) = ρ (ρ y) := congrArg (fun a => ρ (ρ a)) hrwy
          rw [hcub w hwT, hcub x hx] at h2
          exact h2
        exact hw_x.1 hwx
      · intro hrwz
        have hwy : w = y := by
          have h2 : ρ (ρ (ρ w)) = ρ (ρ z) := congrArg (fun a => ρ (ρ a)) hrwz
          have hrz : ρ z = x := hcub x hx
          rw [hcub w hwT, hrz] at h2
          exact h2
        exact hw_y.1 hwy
    have subT : ∀ w ∈ T₃, w ∈ T := fun _ hw =>
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
    have hdvd : 3 ∣ T₃.card :=
      ih T₃.card hlt T₃ rfl ρ hmem' (fun w hw => hcub w (subT w hw)) (fun w hw => hne w (subT w hw))
    rcases hdvd with ⟨c, hc⟩
    exact ⟨c + 1, by omega⟩

/-! ## Directed-Edge Rectangle Partition and Induced Turán Reduction -/

private def dirEdgesBetween {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ((A ×ˢ B).filter (fun xy => G.Adj xy.1 xy.2)).card

private theorem dirEdgesBetween_eq_sum {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    dirEdgesBetween G A B = ∑ x ∈ A, (B.filter (G.Adj x)).card := by
  have heq : (A ×ˢ B).filter (fun xy => G.Adj xy.1 xy.2) =
      A.biUnion (fun x => (B.filter (G.Adj x)).image (fun y => (x, y))) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨⟨hx, hy⟩, hadj⟩
      exact ⟨x, hx, y, ⟨hy, hadj⟩, rfl⟩
    · rintro ⟨x', hx', y', ⟨hy', hadj⟩, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨⟨hx', hy'⟩, hadj⟩
  unfold dirEdgesBetween
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  · intro x₁ _ x₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro e h₁ h₂
    rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨_, _, hpair⟩
    exact hne (Prod.mk.inj hpair).1.symm

private theorem dirEdgesBetween_univ_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    dirEdgesBetween G A Finset.univ = ∑ x ∈ A, degreeOf G x :=
  dirEdgesBetween_eq_sum G A Finset.univ

private theorem dirEdgesBetween_symm {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    dirEdgesBetween G A B = dirEdgesBetween G B A := by
  have himg : ((A ×ˢ B).filter (fun xy => G.Adj xy.1 xy.2)).image Prod.swap =
      (B ×ˢ A).filter (fun xy => G.Adj xy.1 xy.2) := by
    ext ⟨y, x⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, hadj⟩, hsw⟩
      rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
      exact ⟨⟨hb, ha⟩, hadj.symm⟩
    · rintro ⟨⟨hy, hx⟩, hadj⟩
      exact ⟨x, y, ⟨⟨hx, hy⟩, hadj.symm⟩, rfl⟩
  unfold dirEdgesBetween
  rw [← himg]
  exact (Finset.card_image_of_injective _ Prod.swap_injective).symm

private theorem dirEdgesBetween_add_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A S : Finset V) :
    dirEdgesBetween G A S + dirEdgesBetween G A (Finset.univ \ S) =
      dirEdgesBetween G A Finset.univ := by
  rw [dirEdgesBetween_eq_sum, dirEdgesBetween_eq_sum, dirEdgesBetween_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      by_cases hy : y ∈ S
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
  · rw [Finset.disjoint_left]
    intro y h₁ h₂
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h₂).1).2 (Finset.mem_filter.mp h₁).1

private theorem dirEdgesBetween_master_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (∑ u : V, degreeOf G u) =
      dirEdgesBetween G S S + 2 * dirEdgesBetween G S (Finset.univ \ S) +
        dirEdgesBetween G (Finset.univ \ S) (Finset.univ \ S) ∧
    (∑ x ∈ S, degreeOf G x) =
      dirEdgesBetween G S S + dirEdgesBetween G S (Finset.univ \ S) := by
  let T := Finset.univ \ S
  have hS : ∑ x ∈ S, degreeOf G x = dirEdgesBetween G S S + dirEdgesBetween G S T := by
    rw [← dirEdgesBetween_univ_right, ← dirEdgesBetween_add_compl G S S]
  have hT : ∑ x ∈ T, degreeOf G x = dirEdgesBetween G T S + dirEdgesBetween G T T := by
    rw [← dirEdgesBetween_univ_right, ← dirEdgesBetween_add_compl G T S]
  have hST : dirEdgesBetween G T S = dirEdgesBetween G S T := dirEdgesBetween_symm G T S
  have huniv : (∑ u : V, degreeOf G u) = (∑ x ∈ S, degreeOf G x) + ∑ x ∈ T, degreeOf G x := by
    have hunion : S ∪ T = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
    have hdisj : Disjoint S T := Finset.disjoint_sdiff
    rw [← hunion, Finset.sum_union hdisj]
  dsimp only [T] at *
  exact ⟨by omega, hS⟩

private theorem dirEdgesBetween_le_turan {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hno : ¬ HasQuadrilateral G)
    (T : Finset V) {B : ℕ} (hB : TuranQuadrilateralBound T.card B) :
    dirEdgesBetween G T T ≤ 2 * B := by
  let indG : SimpleGraph {x : V // x ∈ T} :=
    { Adj := fun a b => G.Adj a.1 b.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => G.loopless.irrefl a.1 h⟩ }
  let instDec : DecidableRel indG.Adj :=
    fun a b => inferInstanceAs (Decidable (G.Adj a.1 b.1))
  have hno_ind : ¬ HasQuadrilateral indG :=
    fun hq => hno (hq.map Subtype.val Subtype.val_injective (fun h => h))
  have hcard_sub : Fintype.card {x : V // x ∈ T} = T.card := Fintype.card_coe T
  have hbound := @hB {x : V // x ∈ T} _ _ hcard_sub indG instDec hno_ind
  have hsum_eq : (∑ a : {x : V // x ∈ T}, @degreeOf _ _ indG instDec a) =
      dirEdgesBetween G T T := by
    rw [dirEdgesBetween_eq_sum]
    have hbij : ∑ a ∈ (Finset.univ : Finset {x : V // x ∈ T}),
        @degreeOf _ _ indG instDec a =
        ∑ x ∈ T.attach, (T.filter (G.Adj x.1)).card := by
      refine Finset.sum_congr (by ext a; simp) (fun a _ => ?_)
      have himg : (@neighborFinsetOf _ _ indG instDec a).image Subtype.val =
          T.filter (G.Adj a.1) := by
        ext y
        simp only [neighborFinsetOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, Subtype.exists]
        exact ⟨fun ⟨z, hz, hadj, hzy⟩ => ⟨hzy ▸ hz, hzy ▸ hadj⟩,
          fun ⟨hy, hadj⟩ => ⟨y, hy, hadj, rfl⟩⟩
      unfold degreeOf
      rw [← himg]
      exact (Finset.card_image_of_injective _ Subtype.val_injective).symm
    rw [hbij, Finset.sum_attach T (fun x => (T.filter (G.Adj x)).card)]
  omega

private theorem exists_spanning_subgraph_exact_degreeSum {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hno : ¬ HasQuadrilateral G)
    {e : ℕ} (hle : 2 * e ≤ ∑ u : V, degreeOf G u) :
    ∃ (H : SimpleGraph V) (inst : DecidableRel H.Adj),
      ¬ HasQuadrilateral H ∧ ∑ u : V, @degreeOf _ _ H inst u = 2 * e := by
  rcases even_sum_degreeOf G with ⟨E, hE⟩
  have heE : e ≤ E := by omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le heE
  clear hle heE
  induction k generalizing G with
  | zero =>
    exact ⟨G, inferInstance, hno, by omega⟩
  | succ k ih =>
    have hpos : 0 < ((Finset.univ : Finset (V × V)).filter (fun xy => G.Adj xy.1 xy.2)).card := by
      have hc := dirEdgesBetween_univ_right G Finset.univ
      unfold dirEdgesBetween at hc
      have hprod : (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V) = Finset.univ := by
        ext ⟨a, b⟩; simp
      rw [hprod] at hc
      omega
    rcases Finset.card_pos.mp hpos with ⟨⟨x₀, y₀⟩, hxy₀⟩
    have hadj₀ : G.Adj x₀ y₀ := (Finset.mem_filter.mp hxy₀).2
    have hne₀ : x₀ ≠ y₀ := G.ne_of_adj hadj₀
    let G' : SimpleGraph V :=
      { Adj := fun a b => G.Adj a b ∧ ¬ ((a = x₀ ∧ b = y₀) ∨ (a = y₀ ∧ b = x₀))
        symm := ⟨fun _ _ h => ⟨h.1.symm,
          fun hor => h.2 (hor.elim (fun h1 => Or.inr ⟨h1.2, h1.1⟩)
            (fun h2 => Or.inl ⟨h2.2, h2.1⟩))⟩⟩
        loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩ }
    let inst' : DecidableRel G'.Adj :=
      fun a b => inferInstanceAs
        (Decidable (G.Adj a b ∧ ¬ ((a = x₀ ∧ b = y₀) ∨ (a = y₀ ∧ b = x₀))))
    have hno' : ¬ HasQuadrilateral G' :=
      fun hq => hno (hq.map (G := G') (H := G) id Function.injective_id (fun h => h.1))
    have hsum' : ∑ u : V, @degreeOf _ _ G' inst' u = 2 * (e + k) := by
      let D := ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter
        (fun xy => G.Adj xy.1 xy.2)
      let D' := ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter
        (fun xy => G'.Adj xy.1 xy.2)
      have hD_sum : D.card = ∑ u : V, degreeOf G u := dirEdgesBetween_univ_right G Finset.univ
      have hD'_sum : D'.card = ∑ u : V, @degreeOf _ _ G' inst' u :=
        @dirEdgesBetween_univ_right _ _ _ G' inst' Finset.univ
      have hD_eq : D = insert (x₀, y₀) (insert (y₀, x₀) D') := by
        ext ⟨a, b⟩
        simp only [D, D', G', Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_insert, Prod.mk.injEq]
        constructor
        · intro hab
          by_cases h1 : a = x₀ ∧ b = y₀
          · exact Or.inl h1
          · by_cases h2 : a = y₀ ∧ b = x₀
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr ⟨hab, fun hor => hor.elim h1 h2⟩)
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hab, _⟩)
          · exact hadj₀
          · exact hadj₀.symm
          · exact hab
      have hnot1 : (x₀, y₀) ∉ insert (y₀, x₀) D' := by
        simp only [Finset.mem_insert, Prod.mk.injEq, not_or]
        refine ⟨fun h => hne₀ h.1, ?_⟩
        simp [D', G']
      have hnot2 : (y₀, x₀) ∉ D' := by simp [D', G']
      have hcard_ins : D.card = D'.card + 2 := by
        rw [hD_eq, Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2]
      omega
    exact @ih G' inst' hno' hsum'

private theorem local_quadrilateral_free_constraints {V : Type} [Fintype V] [DecidableEq V]
    {N e : ℕ} (hN : Fintype.card V = N) (hN2 : 2 ≤ N)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hno : ¬ HasQuadrilateral G)
    (hsum : ∑ u : V, degreeOf G u = 2 * e)
    (hprev : ∀ k < N, TuranQuadrilateralBound k (exQuadrilateralTable k)) :
    ∃ t : V → ℕ,
      (3 ∣ ∑ u : V, t u) ∧
      ∀ u : V,
        degreeOf G u < N ∧
        e ≤ degreeOf G u + exQuadrilateralTable (N - 1) ∧
        (∀ v ∈ neighborFinsetOf G u,
          e + 1 ≤ degreeOf G u + degreeOf G v + exQuadrilateralTable (N - 2)) ∧
        2 * t u ≤ degreeOf G u ∧
        (∑ v ∈ neighborFinsetOf G u, degreeOf G v) ≤ (N - 1) + 2 * t u ∧
        e ≤ (N - 1) + t u + exQuadrilateralTable (N - 1 - degreeOf G u) ∧
        e + t u ≤ (∑ v ∈ neighborFinsetOf G u, degreeOf G v) +
          exQuadrilateralTable (N - 1 - degreeOf G u) := by
  let Eu (u : V) : Finset (V × V) :=
    (neighborFinsetOf G u ×ˢ neighborFinsetOf G u).filter (fun vw => G.Adj vw.1 vw.2)
  have hEu_even : ∀ u : V, 2 ∣ (Eu u).card := by
    intro u
    refine even_card_of_fixedPointFreeInvolution (Eu u) Prod.swap ?_
      (fun x _ => Prod.swap_swap x) ?_
    · intro ⟨v, w⟩ hvw
      rcases Finset.mem_filter.mp hvw with ⟨hp, hadj⟩
      rcases Finset.mem_product.mp hp with ⟨hv, hw⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw, hv⟩, hadj.symm⟩
    · intro ⟨v, w⟩ hvw hsw
      exact G.ne_of_adj (Finset.mem_filter.mp hvw).2 (Prod.mk.inj hsw).2
  let t (u : V) : ℕ := (Eu u).card / 2
  have h2t : ∀ u : V, 2 * t u = (Eu u).card := by
    intro u
    rcases hEu_even u with ⟨c, hc⟩
    dsimp [t]
    omega
  have h3_dvd : 3 ∣ ∑ u : V, t u := by
    let Tri : Finset (V × V × V) :=
      ((Finset.univ : Finset V) ×ˢ ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V))).filter
        (fun a => G.Adj a.1 a.2.1 ∧ G.Adj a.2.1 a.2.2 ∧ G.Adj a.2.2 a.1)
    have hTri_3 : 3 ∣ Tri.card := by
      refine three_dvd_card_of_threeCycle Tri (fun a => (a.2.1, a.2.2, a.1)) ?_
        (fun ⟨_, _, _⟩ _ => rfl) ?_
      · intro ⟨a, b, c⟩ hm
        rcases (Finset.mem_filter.mp hm).2 with ⟨h1, h2, h3⟩
        exact Finset.mem_filter.mpr ⟨by simp, h2, h3, h1⟩
      · intro ⟨a, b, c⟩ hm heq
        exact G.ne_of_adj (Finset.mem_filter.mp hm).2.1 (Prod.mk.inj heq).1.symm
    have hTri_eq : Tri = Finset.univ.biUnion
        (fun u : V => (Eu u).image (fun vw => (u, vw.1, vw.2))) := by
      ext ⟨a, b, c⟩
      simp only [Tri, Eu, neighborFinsetOf, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, Finset.mem_biUnion, Finset.mem_image, Prod.exists]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨a, b, c, ⟨⟨h1, h3.symm⟩, h2⟩, rfl⟩
      · rintro ⟨u, v, w, ⟨⟨h1, h3⟩, h2⟩, htr⟩
        rcases Prod.mk.inj htr with ⟨rfl, hvw⟩
        rcases Prod.mk.inj hvw with ⟨rfl, rfl⟩
        exact ⟨h1, h2, h3.symm⟩
    have hTri_card : Tri.card = 2 * ∑ u : V, t u := by
      rw [hTri_eq, Finset.card_biUnion]
      · calc ∑ u : V, ((Eu u).image (fun vw => (u, vw.1, vw.2))).card
            = ∑ u : V, 2 * t u := by
                refine Finset.sum_congr rfl (fun u _ => ?_)
                rw [Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h =>
                  Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj (Prod.mk.inj h).2).2)]
                exact (h2t u).symm
          _ = 2 * ∑ u : V, t u := by rw [← Finset.mul_sum]
      · intro u₁ _ u₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro x h₁ h₂
        rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h₂ with ⟨_, _, htr⟩
        exact hne (Prod.mk.inj htr).1.symm
    rcases hTri_3 with ⟨c, hc⟩
    omega
  refine ⟨t, h3_dvd, fun u => ?_⟩
  have hu_not_N : u ∉ neighborFinsetOf G u := by
    simp only [neighborFinsetOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact G.loopless.irrefl u
  have hd_lt : degreeOf G u < N := by
    have hle : (insert u (neighborFinsetOf G u)).card ≤ (Finset.univ : Finset V).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_insert_of_notMem hu_not_N, Finset.card_univ, hN] at hle
    unfold degreeOf at *
    omega
  have hdel1 : e ≤ degreeOf G u + exQuadrilateralTable (N - 1) := by
    have hmp := dirEdgesBetween_master_partition G ({u} : Finset V)
    have h0 : dirEdgesBetween G ({u} : Finset V) ({u} : Finset V) = 0 := by
      unfold dirEdgesBetween
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨a, b⟩ hab
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
      exact G.loopless.irrefl u
    have hsum1 : ∑ x ∈ ({u} : Finset V), degreeOf G x = degreeOf G u := Finset.sum_singleton _ _
    have hT_card : (Finset.univ \ ({u} : Finset V)).card = N - 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hN, Finset.card_singleton]
    have hTB : dirEdgesBetween G (Finset.univ \ ({u} : Finset V))
        (Finset.univ \ ({u} : Finset V)) ≤ 2 * exQuadrilateralTable (N - 1) := by
      refine dirEdgesBetween_le_turan G hno _ ?_
      rw [hT_card]
      exact hprev (N - 1) (by omega)
    omega
  have hdel2 : ∀ v ∈ neighborFinsetOf G u,
      e + 1 ≤ degreeOf G u + degreeOf G v + exQuadrilateralTable (N - 2) := by
    intro v hv
    have huv : G.Adj u v := (Finset.mem_filter.mp hv).2
    have hne : u ≠ v := G.ne_of_adj huv
    let P : Finset V := {u, v}
    have hmp := dirEdgesBetween_master_partition G P
    have hP_card : P.card = 2 := Finset.card_pair hne
    have hP_sum : ∑ x ∈ P, degreeOf G x = degreeOf G u + degreeOf G v := Finset.sum_pair hne
    have hPP : dirEdgesBetween G P P = 2 := by
      have heq : (P ×ˢ P).filter (fun xy => G.Adj xy.1 xy.2) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hadj⟩
          · exact absurd hadj (G.loopless.irrefl _)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd hadj (G.loopless.irrefl _)
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, huv⟩
          · exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, huv.symm⟩
      unfold dirEdgesBetween
      rw [heq]
      exact Finset.card_pair (fun h => hne (Prod.mk.inj h).1)
    have hT_card : (Finset.univ \ P).card = N - 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hN, hP_card]
    have hTB : dirEdgesBetween G (Finset.univ \ P) (Finset.univ \ P) ≤
        2 * exQuadrilateralTable (N - 2) := by
      refine dirEdgesBetween_le_turan G hno _ ?_
      rw [hT_card]
      exact hprev (N - 2) (by omega)
    omega
  have h2t_le : 2 * t u ≤ degreeOf G u := by
    rw [h2t u]
    have hsub : (Eu u).image Prod.fst ⊆ neighborFinsetOf G u := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨v, w⟩, hvw, rfl⟩
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hvw).1).1
    have hinj : Set.InjOn Prod.fst (Eu u : Set (V × V)) := by
      intro ⟨v₁, w₁⟩ h₁ ⟨v₂, w₂⟩ h₂ hv
      dsimp at hv
      subst hv
      by_contra hne_pair
      have hne_w : w₁ ≠ w₂ := fun hw => hne_pair (Prod.ext rfl hw)
      rcases Finset.mem_filter.mp h₁ with ⟨hp₁, ha₁⟩
      rcases Finset.mem_filter.mp h₂ with ⟨hp₂, ha₂⟩
      have huv : G.Adj u v₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
      have huw₁ : G.Adj u w₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2
      have huw₂ : G.Adj u w₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2
      exact hno ((hasQuadrilateral_iff G).mpr
        ⟨u, w₁, v₁, w₂, G.ne_of_adj huv, hne_w, huw₁, ha₁.symm, ha₂, huw₂.symm⟩)
    calc (Eu u).card = ((Eu u).image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (neighborFinsetOf G u).card := Finset.card_le_card hsub
      _ = degreeOf G u := rfl
  let S : Finset V := insert u (neighborFinsetOf G u)
  let T : Finset V := Finset.univ \ S
  have hS_card : S.card = degreeOf G u + 1 := Finset.card_insert_of_notMem hu_not_N
  have hT_card : T.card = N - 1 - degreeOf G u := by
    dsimp [T]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hN, hS_card]
    omega
  have hS_sum : ∑ x ∈ S, degreeOf G x =
      degreeOf G u + ∑ v ∈ neighborFinsetOf G u, degreeOf G v :=
    Finset.sum_insert hu_not_N
  have hSS : dirEdgesBetween G S S = 2 * degreeOf G u + 2 * t u := by
    let Lu := (neighborFinsetOf G u).image (fun v => (u, v))
    let Ru := (neighborFinsetOf G u).image (fun v => (v, u))
    have heq : (S ×ˢ S).filter (fun xy => G.Adj xy.1 xy.2) = (Lu ∪ Ru) ∪ Eu u := by
      ext ⟨a, b⟩
      simp only [S, Lu, Ru, Eu, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl | ha, rfl | hb⟩, hadj⟩
        · exact absurd hadj (G.loopless.irrefl _)
        · exact Or.inl (Or.inl ⟨b, hb, rfl, rfl⟩)
        · exact Or.inl (Or.inr ⟨a, ha, rfl, rfl⟩)
        · exact Or.inr ⟨⟨ha, hb⟩, hadj⟩
      · rintro ((⟨v, hv, rfl, rfl⟩ | ⟨v, hv, rfl, rfl⟩) | ⟨⟨ha, hb⟩, hadj⟩)
        · exact ⟨⟨Or.inl rfl, Or.inr hv⟩, (Finset.mem_filter.mp hv).2⟩
        · exact ⟨⟨Or.inr hv, Or.inl rfl⟩, (Finset.mem_filter.mp hv).2.symm⟩
        · exact ⟨⟨Or.inr ha, Or.inr hb⟩, hadj⟩
    have hdisj1 : Disjoint Lu Ru := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h₁ h₂
      rcases Finset.mem_image.mp h₁ with ⟨v, hv, heq₁⟩
      rcases Finset.mem_image.mp h₂ with ⟨w, _, heq₂⟩
      rcases Prod.mk.inj heq₁ with ⟨rfl, rfl⟩
      rcases Prod.mk.inj heq₂ with ⟨rfl, hvu⟩
      exact hu_not_N (hvu ▸ hv)
    have hdisj2 : Disjoint (Lu ∪ Ru) (Eu u) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h₁ h₂
      rcases Finset.mem_product.mp (Finset.mem_filter.mp h₂).1 with ⟨ha, hb⟩
      rcases Finset.mem_union.mp h₁ with hL | hR
      · rcases Finset.mem_image.mp hL with ⟨_, _, heq₁⟩
        exact hu_not_N ((Prod.mk.inj heq₁).1 ▸ ha)
      · rcases Finset.mem_image.mp hR with ⟨_, _, heq₁⟩
        exact hu_not_N ((Prod.mk.inj heq₁).2 ▸ hb)
    have hcL : Lu.card = degreeOf G u :=
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    have hcR : Ru.card = degreeOf G u :=
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
    unfold dirEdgesBetween
    rw [heq, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      hcL, hcR, ← h2t u]
    omega
  have hST_le : dirEdgesBetween G S T ≤ N - 1 - degreeOf G u := by
    rw [dirEdgesBetween_symm G S T]
    let TS := (T ×ˢ S).filter (fun xy => G.Adj xy.1 xy.2)
    have hsub : TS.image Prod.fst ⊆ T := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
    have hinj : Set.InjOn Prod.fst (TS : Set (V × V)) := by
      intro ⟨z₁, y₁⟩ h₁ ⟨z₂, y₂⟩ h₂ hz
      dsimp at hz
      subst hz
      by_contra hne_pair
      have hne_y : y₁ ≠ y₂ := fun hy => hne_pair (Prod.ext rfl hy)
      rcases Finset.mem_filter.mp h₁ with ⟨hp₁, ha₁⟩
      rcases Finset.mem_filter.mp h₂ with ⟨hp₂, ha₂⟩
      rcases Finset.mem_product.mp hp₁ with ⟨hzT, hy₁S⟩
      rcases Finset.mem_product.mp hp₂ with ⟨_, hy₂S⟩
      have hz_not_S : z₁ ∉ S := (Finset.mem_sdiff.mp hzT).2
      have hzu : z₁ ≠ u := fun h => hz_not_S (h ▸ Finset.mem_insert_self u _)
      have hz_not_N : ¬ G.Adj u z₁ := fun h =>
        hz_not_S (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have hy₁N : y₁ ∈ neighborFinsetOf G u := by
        rcases Finset.mem_insert.mp hy₁S with rfl | hy
        · exact absurd ha₁.symm hz_not_N
        · exact hy
      have hy₂N : y₂ ∈ neighborFinsetOf G u := by
        rcases Finset.mem_insert.mp hy₂S with rfl | hy
        · exact absurd ha₂.symm hz_not_N
        · exact hy
      have huy₁ : G.Adj u y₁ := (Finset.mem_filter.mp hy₁N).2
      have huy₂ : G.Adj u y₂ := (Finset.mem_filter.mp hy₂N).2
      exact hno ((hasQuadrilateral_iff G).mpr
        ⟨u, y₁, z₁, y₂, hzu.symm, hne_y, huy₁, ha₁.symm, ha₂, huy₂.symm⟩)
    unfold dirEdgesBetween
    calc TS.card = (TS.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ T.card := Finset.card_le_card hsub
      _ = N - 1 - degreeOf G u := hT_card
  have hmpS := dirEdgesBetween_master_partition G S
  have hTT : dirEdgesBetween G T T ≤ 2 * exQuadrilateralTable (N - 1 - degreeOf G u) := by
    refine dirEdgesBetween_le_turan G hno T ?_
    rw [hT_card]
    exact hprev (N - 1 - degreeOf G u) (by omega)
  change (∑ u_1 : V, degreeOf G u_1) =
    dirEdgesBetween G S S + 2 * dirEdgesBetween G S T + dirEdgesBetween G T T ∧
    (∑ x ∈ S, degreeOf G x) = dirEdgesBetween G S S + dirEdgesBetween G S T at hmpS
  refine ⟨hd_lt, hdel1, hdel2, h2t_le, by omega, by omega, by omega⟩

/-! ## Inductive Proof of `ex(N, C_4)` for `0 ≤ N ≤ 14` -/

private def validLocalPairBool (N e d t : ℕ) : Bool :=
  decide (e ≤ d + exQuadrilateralTable (N - 1) ∧
    2 * t ≤ d ∧
    e ≤ (N - 1) + t + exQuadrilateralTable (N - 1 - d))

private theorem refute_no_valid_pair {V : Type} [Fintype V] [DecidableEq V]
    {N e : ℕ} (hN : Fintype.card V = N) (hN2 : 2 ≤ N)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hno : ¬ HasQuadrilateral G)
    (hsum : ∑ u : V, degreeOf G u = 2 * e)
    (hprev : ∀ k < N, TuranQuadrilateralBound k (exQuadrilateralTable k))
    (hcheck : ((List.range N).all fun d =>
      (List.range N).all fun t => !validLocalPairBool N e d t) = true) :
    False := by
  rcases local_quadrilateral_free_constraints hN hN2 G hno hsum hprev with ⟨t, _, hloc⟩
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let u : V := Classical.arbitrary V
  rcases hloc u with ⟨hd, h1, _, h2t, _, h6, _⟩
  have ht_lt : t u < N := by omega
  rw [List.all_eq_true] at hcheck
  have hd_chk := hcheck (degreeOf G u) (List.mem_range.mpr hd)
  rw [List.all_eq_true] at hd_chk
  have ht_chk := hd_chk (t u) (List.mem_range.mpr ht_lt)
  have hv : validLocalPairBool N e (degreeOf G u) (t u) = true :=
    decide_eq_true ⟨h1, h2t, h6⟩
  rw [hv] at ht_chk
  exact Bool.noConfusion ht_chk

private theorem refute_forced_regular_mismatch {V : Type} [Fintype V] [DecidableEq V]
    {N e d₀ : ℕ} (hN : Fintype.card V = N) (hN2 : 2 ≤ N)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hno : ¬ HasQuadrilateral G)
    (hsum : ∑ u : V, degreeOf G u = 2 * e)
    (hprev : ∀ k < N, TuranQuadrilateralBound k (exQuadrilateralTable k))
    (hcheck : ((List.range N).all fun d =>
      (List.range N).all fun t =>
        decide (validLocalPairBool N e d t = true → d = d₀)) = true)
    (hmis : N * d₀ ≠ 2 * e) :
    False := by
  rcases local_quadrilateral_free_constraints hN hN2 G hno hsum hprev with ⟨t, _, hloc⟩
  have hdeg_eq : ∀ u : V, degreeOf G u = d₀ := by
    intro u
    rcases hloc u with ⟨hd, h1, _, h2t, _, h6, _⟩
    have ht_lt : t u < N := by omega
    rw [List.all_eq_true] at hcheck
    have hd_chk := hcheck (degreeOf G u) (List.mem_range.mpr hd)
    rw [List.all_eq_true] at hd_chk
    have ht_chk := hd_chk (t u) (List.mem_range.mpr ht_lt)
    rw [decide_eq_true_eq] at ht_chk
    exact ht_chk (decide_eq_true ⟨h1, h2t, h6⟩)
  have htot : ∑ u : V, degreeOf G u = N * d₀ := by
    calc ∑ u : V, degreeOf G u = ∑ _u : V, d₀ := Finset.sum_congr rfl (fun u _ => hdeg_eq u)
      _ = (Finset.univ : Finset V).card * d₀ := by simp [Finset.sum_const, smul_eq_mul]
      _ = N * d₀ := by rw [Finset.card_univ, hN]
  exact hmis (htot.symm.trans hsum)

/-- Quadrilateral Turán upper bounds `ex(N, C_4) ≤ exQuadrilateralTable N` for all `N ≤ 14`. -/
theorem turanQuadrilateralBound_upto_fourteen :
    ∀ N : ℕ, N ≤ 14 → TuranQuadrilateralBound N (exQuadrilateralTable N) := by
  intro N
  refine Nat.strongRecOn (motive := fun m => m ≤ 14 →
    TuranQuadrilateralBound m (exQuadrilateralTable m)) N ?_
  intro m ih hm14 V _ _ hcard G _ hno
  by_cases hm0 : m = 0
  · subst hm0
    have hemp : (Finset.univ : Finset V) = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
    simp [hemp, exQuadrilateralTable]
  by_cases hm1 : m = 1
  · subst hm1
    have hdeg0 : ∀ u : V, degreeOf G u = 0 := by
      intro u
      unfold degreeOf neighborFinsetOf
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ hadj
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact G.ne_of_adj hadj (Subsingleton.elim u v)
    simp [hdeg0, exQuadrilateralTable]
  have hm2 : 2 ≤ m := by omega
  by_contra hgt
  have hle_edge : 2 * (exQuadrilateralTable m + 1) ≤ ∑ u : V, degreeOf G u := by
    rcases even_sum_degreeOf G with ⟨E, hE⟩
    omega
  rcases exists_spanning_subgraph_exact_degreeSum G hno hle_edge with ⟨H, instH, hnoH, hsumH⟩
  have hprev : ∀ k < m, TuranQuadrilateralBound k (exQuadrilateralTable k) :=
    fun k hk => ih k hk (by omega)
  have hm_cases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨
      m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact refute_no_valid_pair hcard hm2 H hnoH hsumH hprev (by decide)
  · exact refute_no_valid_pair hcard hm2 H hnoH hsumH hprev (by decide)
  · exact refute_no_valid_pair hcard hm2 H hnoH hsumH hprev (by decide)
  · exact refute_no_valid_pair hcard hm2 H hnoH hsumH hprev (by decide)
  · exact refute_forced_regular_mismatch (d₀ := 2) hcard hm2 H hnoH hsumH hprev (by decide) (by decide)
  · exact refute_forced_regular_mismatch (d₀ := 3) hcard hm2 H hnoH hsumH hprev (by decide) (by decide)
  · rcases local_quadrilateral_free_constraints hcard hm2 H hnoH hsumH hprev with ⟨t, h3, hloc⟩
    have hchk : ((List.range 8).all fun d => (List.range 8).all fun tv =>
        decide (validLocalPairBool 8 12 d tv = true → tv + 2 = d)) = true := by decide
    have hpt : ∀ u : V, t u + 2 = degreeOf H u := by
      intro u
      rcases hloc u with ⟨hd, h1, _, h2t, _, h6, _⟩
      rw [List.all_eq_true] at hchk
      have h1c := hchk (degreeOf H u) (List.mem_range.mpr hd)
      rw [List.all_eq_true] at h1c
      have h2c := h1c (t u) (List.mem_range.mpr (by omega))
      rw [decide_eq_true_eq] at h2c
      exact h2c (decide_eq_true ⟨h1, h2t, h6⟩)
    have htsum : (∑ u : V, t u) + 16 = 24 := by
      have hs : ∑ u : V, (t u + 2) = ∑ u : V, degreeOf H u :=
        Finset.sum_congr rfl (fun u _ => hpt u)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at hs
      simp only [exQuadrilateralTable] at hsumH
      omega
    rcases h3 with ⟨c, hc⟩
    omega
  · rcases local_quadrilateral_free_constraints hcard hm2 H hnoH hsumH hprev with ⟨t, h3, hloc⟩
    have hchk : ((List.range 9).all fun d => (List.range 9).all fun tv =>
        decide (validLocalPairBool 9 14 d tv = true → (d = 3 ∨ (d = 4 ∧ tv = 2)))) = true := by decide
    have hd_ge3 : ∀ v : V, 3 ≤ degreeOf H v := by
      intro v
      rcases hloc v with ⟨_, h1, _, _, _, _, _⟩
      simp only [exQuadrilateralTable] at h1
      omega
    have hpt : ∀ u : V, t u + 2 = degreeOf H u := by
      intro u
      rcases hloc u with ⟨hd, h1, _, h2t, h5, h6, _⟩
      rw [List.all_eq_true] at hchk
      have h1c := hchk (degreeOf H u) (List.mem_range.mpr hd)
      rw [List.all_eq_true] at h1c
      have h2c := h1c (t u) (List.mem_range.mpr (by omega))
      rw [decide_eq_true_eq] at h2c
      rcases h2c (decide_eq_true ⟨h1, h2t, h6⟩) with hd3 | ⟨hd4, ht2⟩
      · have hS_ge : 9 ≤ ∑ v ∈ neighborFinsetOf H u, degreeOf H v := by
          calc 9 = 3 * 3 := rfl
            _ = (neighborFinsetOf H u).card * 3 := by
                change 3 * 3 = degreeOf H u * 3
                rw [hd3]
            _ = ∑ _v ∈ neighborFinsetOf H u, 3 := by simp [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ v ∈ neighborFinsetOf H u, degreeOf H v :=
                Finset.sum_le_sum (fun v _ => hd_ge3 v)
        omega
      · omega
    have htsum : (∑ u : V, t u) + 18 = 28 := by
      have hs : ∑ u : V, (t u + 2) = ∑ u : V, degreeOf H u :=
        Finset.sum_congr rfl (fun u _ => hpt u)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at hs
      simp only [exQuadrilateralTable] at hsumH
      omega
    rcases h3 with ⟨c, hc⟩
    omega
  · exact refute_forced_regular_mismatch (d₀ := 4) hcard hm2 H hnoH hsumH hprev (by decide) (by decide)
  · rcases local_quadrilateral_free_constraints hcard hm2 H hnoH hsumH hprev with ⟨t, h3, hloc⟩
    have hchk : ((List.range 11).all fun d => (List.range 11).all fun tv =>
        decide (validLocalPairBool 11 19 d tv = true → (d = 3 ∨ (d = 4 ∧ tv = 2)))) = true := by decide
    have hpt : ∀ u : V, t u + 2 = degreeOf H u := by
      intro u
      rcases hloc u with ⟨hd, h1, hadj_del, h2t, h5, h6, _⟩
      rw [List.all_eq_true] at hchk
      have h1c := hchk (degreeOf H u) (List.mem_range.mpr hd)
      rw [List.all_eq_true] at h1c
      have h2c := h1c (t u) (List.mem_range.mpr (by omega))
      rw [decide_eq_true_eq] at h2c
      rcases h2c (decide_eq_true ⟨h1, h2t, h6⟩) with hd3 | ⟨hd4, ht2⟩
      · have hS_ge : 12 ≤ ∑ v ∈ neighborFinsetOf H u, degreeOf H v := by
          have hv4 : ∀ v ∈ neighborFinsetOf H u, 4 ≤ degreeOf H v := by
            intro v hv
            have hdv := hadj_del v hv
            simp only [exQuadrilateralTable] at hdv
            omega
          calc 12 = 3 * 4 := rfl
            _ = (neighborFinsetOf H u).card * 4 := by
                change 3 * 4 = degreeOf H u * 4
                rw [hd3]
            _ = ∑ _v ∈ neighborFinsetOf H u, 4 := by simp [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ v ∈ neighborFinsetOf H u, degreeOf H v := Finset.sum_le_sum hv4
        omega
      · omega
    have htsum : (∑ u : V, t u) + 22 = 38 := by
      have hs : ∑ u : V, (t u + 2) = ∑ u : V, degreeOf H u :=
        Finset.sum_congr rfl (fun u _ => hpt u)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at hs
      simp only [exQuadrilateralTable] at hsumH
      omega
    rcases h3 with ⟨c, hc⟩
    omega
  · exact refute_forced_regular_mismatch (d₀ := 4) hcard hm2 H hnoH hsumH hprev (by decide) (by decide)
  · exact refute_forced_regular_mismatch (d₀ := 4) hcard hm2 H hnoH hsumH hprev (by decide) (by decide)
  · rcases local_quadrilateral_free_constraints hcard hm2 H hnoH hsumH hprev with ⟨t, _, hloc⟩
    have hchk : ((List.range 14).all fun d => (List.range 14).all fun tv =>
        decide (validLocalPairBool 14 28 d tv = true → d = 4)) = true := by decide
    have hd4 : ∀ u : V, degreeOf H u = 4 := by
      intro u
      rcases hloc u with ⟨hd, h1, _, h2t, _, h6, _⟩
      rw [List.all_eq_true] at hchk
      have h1c := hchk (degreeOf H u) (List.mem_range.mpr hd)
      rw [List.all_eq_true] at h1c
      have h2c := h1c (t u) (List.mem_range.mpr (by omega))
      rw [decide_eq_true_eq] at h2c
      exact h2c (decide_eq_true ⟨h1, h2t, h6⟩)
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let u₀ : V := Classical.arbitrary V
    rcases hloc u₀ with ⟨_, _, _, _, _, h6, h7⟩
    have hSu : ∑ v ∈ neighborFinsetOf H u₀, degreeOf H v = 16 := by
      calc ∑ v ∈ neighborFinsetOf H u₀, degreeOf H v
          = ∑ _v ∈ neighborFinsetOf H u₀, 4 := Finset.sum_congr rfl (fun v _ => hd4 v)
        _ = (neighborFinsetOf H u₀).card * 4 := by simp [Finset.sum_const, smul_eq_mul]
        _ = 16 := by
            change degreeOf H u₀ * 4 = 16
            rw [hd4 u₀]
    rw [hd4 u₀] at h6 h7
    rw [hSu] at h7
    simp only [exQuadrilateralTable] at h6 h7
    omega

theorem turanQuadrilateralBound_six : TuranQuadrilateralBound 6 7 :=
  turanQuadrilateralBound_upto_fourteen 6 (by decide)

theorem turanQuadrilateralBound_eight : TuranQuadrilateralBound 8 11 :=
  turanQuadrilateralBound_upto_fourteen 8 (by decide)

theorem turanQuadrilateralBound_eleven : TuranQuadrilateralBound 11 18 :=
  turanQuadrilateralBound_upto_fourteen 11 (by decide)

theorem turanQuadrilateralBound_fourteen : TuranQuadrilateralBound 14 27 :=
  turanQuadrilateralBound_upto_fourteen 14 (by decide)

/-! ## Turán-to-Ramsey Bridge and Exact Consequences -/

/-- If `ex(p * n, C_4) ≤ B` and `2 * k * B < p * (p - 1) * n^2`, then every `k`-coloring of
`K_n^p` contains a monochromatic quadrilateral (`r_p(C_4, k) ≤ n`). -/
theorem multipartite_upper_of_turanBound {p k n B : ℕ} (hn : 0 < n)
    (hB : TuranQuadrilateralBound (p * n) B)
    (hlt : 2 * k * B < p * (p - 1) * n * n) :
    MultipartiteQuadrilateralRamseyUpper p k n := by
  refine ⟨hn, fun c => ?_⟩
  by_contra hnone
  simp only [not_exists] at hnone
  have hcard : Fintype.card (Fin p × Fin n) = p * n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hle_each : ∀ i : Fin k,
      ∑ u : Fin p × Fin n,
        degreeOf (colorGraph (completeMultipartiteGraph p n) c i) u ≤ 2 * B :=
    fun i => hB (Fin p × Fin n) hcard _ (hnone i)
  have htot_eq : ∑ i : Fin k, ∑ u : Fin p × Fin n,
      degreeOf (colorGraph (completeMultipartiteGraph p n) c i) u =
      p * (p - 1) * n * n := by
    rw [Finset.sum_comm]
    have h1 : ∀ u : Fin p × Fin n,
        ∑ i : Fin k, degreeOf (colorGraph (completeMultipartiteGraph p n) c i) u =
        (p - 1) * n := by
      intro u
      have hunion : Finset.univ.filter (fun v : Fin p × Fin n => v.1 ≠ u.1) =
          Finset.univ.biUnion (fun i : Fin k =>
            neighborFinsetOf (colorGraph (completeMultipartiteGraph p n) c i) u) := by
        ext v
        simp only [neighborFinsetOf, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion]
        exact ⟨fun h => ⟨c s(u, v), h.symm, rfl⟩, fun ⟨_, h⟩ => h.1.symm⟩
      have hsame : (Finset.univ.filter (fun v : Fin p × Fin n => ¬ v.1 ≠ u.1)).card = n := by
        have heq : Finset.univ.filter (fun v : Fin p × Fin n => ¬ v.1 ≠ u.1) =
            (Finset.univ : Finset (Fin n)).image (fun j => (u.1, j)) := by
          ext ⟨q', j⟩; simp [eq_comm]
        rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_univ, Fintype.card_fin]
      have hcompl : (Finset.univ.filter (fun v : Fin p × Fin n => v.1 ≠ u.1)).card +
          (Finset.univ.filter (fun v : Fin p × Fin n => ¬ v.1 ≠ u.1)).card = p * n := by
        rw [← Finset.card_union_of_disjoint]
        · have hu_all : Finset.univ.filter (fun v : Fin p × Fin n => v.1 ≠ u.1) ∪
              Finset.univ.filter (fun v : Fin p × Fin n => ¬ v.1 ≠ u.1) = Finset.univ := by
            ext v
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact em (v.1 ≠ u.1)
          rw [hu_all, Finset.card_univ, hcard]
        · rw [Finset.disjoint_left]
          intro v hv1 hv2
          exact (Finset.mem_filter.mp hv2).2 (Finset.mem_filter.mp hv1).2
      have hp_pos : 1 ≤ p := Nat.succ_le_of_lt (Nat.zero_lt_of_lt u.1.2)
      have hcard_diff : (Finset.univ.filter (fun v : Fin p × Fin n => v.1 ≠ u.1)).card =
          (p - 1) * n := by
        cases p with
        | zero => exact absurd hp_pos (by decide)
        | succ pm =>
          simp only [Nat.add_sub_cancel] at *
          have : (pm + 1) * n = pm * n + n := by ring
          omega
      rw [← hcard_diff, hunion, Finset.card_biUnion]
      · rfl
      · intro i₁ _ i₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro v hv₁ hv₂
        exact hne ((Finset.mem_filter.mp hv₁).2.2.symm.trans (Finset.mem_filter.mp hv₂).2.2)
    calc ∑ u : Fin p × Fin n, ∑ i : Fin k,
          degreeOf (colorGraph (completeMultipartiteGraph p n) c i) u
        = ∑ _u : Fin p × Fin n, (p - 1) * n := Finset.sum_congr rfl (fun u _ => h1 u)
      _ = (p * n) * ((p - 1) * n) := by simp [Finset.sum_const, smul_eq_mul]
      _ = p * (p - 1) * n * n := by ring
  have htot_le : p * (p - 1) * n * n ≤ 2 * k * B := by
    rw [← htot_eq]
    calc ∑ i : Fin k, ∑ u : Fin p × Fin n,
          degreeOf (colorGraph (completeMultipartiteGraph p n) c i) u
        ≤ ∑ _i : Fin k, 2 * B := Finset.sum_le_sum (fun i _ => hle_each i)
      _ = k * (2 * B) := by simp [Finset.sum_const, smul_eq_mul]
      _ = 2 * k * B := by ring
  omega

/-- Classical corollary of `multipartite_upper_of_turanBound` at part size `n = 1`. -/
theorem classical_upper_of_turanBound {k m B : ℕ} (hm : 0 < m)
    (hB : TuranQuadrilateralBound m B) (hlt : 2 * k * B < m * (m - 1)) :
    ClassicalQuadrilateralRamseyUpper k m := by
  rw [← multipartiteQuadrilateralRamseyUpper_one_iff hm]
  refine multipartite_upper_of_turanBound (by decide : 0 < 1) ?_ (by simpa using hlt)
  simpa using hB

private def pentagonColorMatrix (a b : Fin (5 * 1)) : Fin 2 :=
  if (a.1 + 1) % 5 = b.1 ∨ (b.1 + 1) % 5 = a.1 then ⟨0, by decide⟩ else ⟨1, by decide⟩

theorem not_classicalQuadrilateralRamseyUpper_two_five :
    ¬ ClassicalQuadrilateralRamseyUpper 2 5 := by
  rw [← multipartiteQuadrilateralRamseyUpper_one_iff (by decide : 0 < 5)]
  exact not_multipartiteQuadrilateralRamseyUpper_of_validMatrix
    (by decide : 0 < 1) pentagonColorMatrix (by decide)

/-- Chvátal–Harary (1972): `R_2(C_4) = 6`. -/
theorem classicalQuadrilateralRamseyExact_two_six :
    ClassicalQuadrilateralRamseyExact 2 6 :=
  classicalQuadrilateralRamseyExact_succ
    (classical_upper_of_turanBound (by decide) turanQuadrilateralBound_six (by decide))
    not_classicalQuadrilateralRamseyUpper_two_five

/-- Bialostocki–Schönheim (1984): `R_3(C_4) = 11`. -/
theorem classicalQuadrilateralRamseyExact_three_eleven :
    ClassicalQuadrilateralRamseyExact 3 11 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hlow : ¬ ClassicalQuadrilateralRamseyUpper 3 10 := by
    simpa using not_classicalQuadrilateralRamseyUpper_primePower 3 1 (by decide)
  exact classicalQuadrilateralRamseyExact_succ
    (classical_upper_of_turanBound (by decide) turanQuadrilateralBound_eleven (by decide))
    hlow

/-- Dybizbański–Rowshan Theorem 3.2 collapse range for two colors: `r_p(C_4, 2) = 1` for `p ≥ 6`. -/
theorem multipartiteExact_one_two_from_six {p : ℕ} (hp : 6 ≤ p) :
    MultipartiteQuadrilateralRamseyExact p 2 1 := by
  refine multipartiteQuadrilateralRamseyExact_of_upper_one ?_
  rw [multipartiteQuadrilateralRamseyUpper_one_iff (by omega)]
  exact classicalQuadrilateralRamseyExact_two_six.1.mono_order hp

/-- Collapse range for three colors: `r_p(C_4, 3) = 1` for all `p ≥ 11`. -/
theorem multipartiteExact_one_three_from_eleven {p : ℕ} (hp : 11 ≤ p) :
    MultipartiteQuadrilateralRamseyExact p 3 1 := by
  refine multipartiteQuadrilateralRamseyExact_of_upper_one ?_
  rw [multipartiteQuadrilateralRamseyUpper_one_iff (by omega)]
  exact classicalQuadrilateralRamseyExact_three_eleven.1.mono_order hp

/-- Exact value `r_4(C_4, 2) = 2` (from `ex(8, C_4) ≤ 11` and pentagon coloring). -/
theorem multipartiteExact_four_two_two :
    MultipartiteQuadrilateralRamseyExact 4 2 2 := by
  have hup : MultipartiteQuadrilateralRamseyUpper 4 2 2 :=
    multipartite_upper_of_turanBound (by decide) turanQuadrilateralBound_eight (by decide)
  have hlow : ¬ MultipartiteQuadrilateralRamseyUpper 4 2 1 := by
    rw [multipartiteQuadrilateralRamseyUpper_one_iff (by decide)]
    exact fun h => not_classicalQuadrilateralRamseyUpper_two_five (h.mono_order (by decide))
  exact multipartiteQuadrilateralRamseyExact_succ hup hlow

/-- Exact value `r_5(C_4, 2) = 2`. -/
theorem multipartiteExact_five_two_two :
    MultipartiteQuadrilateralRamseyExact 5 2 2 := by
  have hup : MultipartiteQuadrilateralRamseyUpper 5 2 2 :=
    multipartiteExact_four_two_two.1.mono_partCount (by decide)
  have hlow : ¬ MultipartiteQuadrilateralRamseyUpper 5 2 1 := by
    rw [multipartiteQuadrilateralRamseyUpper_one_iff (by decide)]
    exact not_classicalQuadrilateralRamseyUpper_two_five
  exact multipartiteQuadrilateralRamseyExact_succ hup hlow

/-- **Exact value** `r_7(C_4, 3) = 2` (from `ex(14, C_4) ≤ 27`, giving `3 * 27 = 81 < 84 = |E(K_2^7)|`,
paired with the `𝔽_3` parabolic polarity coloring on `K_{10}`). -/
theorem multipartiteExact_seven_three_two :
    MultipartiteQuadrilateralRamseyExact 7 3 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hup : MultipartiteQuadrilateralRamseyUpper 7 3 2 :=
    multipartite_upper_of_turanBound (by decide) turanQuadrilateralBound_fourteen (by decide)
  have hlow : ¬ MultipartiteQuadrilateralRamseyUpper 7 3 1 := by
    rw [multipartiteQuadrilateralRamseyUpper_one_iff (by decide)]
    intro h
    have h10 : ClassicalQuadrilateralRamseyUpper 3 (3 ^ 1 * 3 ^ 1 + 1) :=
      h.mono_order (by decide)
    exact not_classicalQuadrilateralRamseyUpper_primePower 3 1 (by decide) h10
  exact multipartiteQuadrilateralRamseyExact_succ hup hlow

end TruthMines.MultipartiteQuadrilateralRamsey
