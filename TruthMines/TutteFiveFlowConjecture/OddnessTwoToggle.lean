import TruthMines.TutteFiveFlowConjecture.SingleDefectFiveFlow
import TruthMines.TutteFiveFlowConjecture.PetersenTwoFactor

/-!
# `(ZMod 2)` Path-Toggling and Unconditional Huck–Kochol `ω'(G) ≤ 2` / Jaeger `ω(G) ≤ 2` `5`-Flow Theorems

Proves `hasNowhereZeroIntFlow_five_of_isBridgeless_of_weakOddness_le_two` (Huck–Kochol 1995) and
`hasNowhereZeroIntFlow_five_of_isBridgeless_of_oddness_le_two` (Jaeger 1988, completely free of any
external `2`-factor existence hypothesis via `exists_isTwoFactor_of_isBridgeless_of_isLooplessCubic`
from `PetersenTwoFactor.lean`).
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Part 2: `(ZMod 2)` Path-Toggling on `2`-Factors and Unconditional `ω(G) ≤ 2` `5`-Flow Theorem -/

private def zmod2VertexParity {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (β : E → ZMod 2) (v : V) : ZMod 2 :=
  ∑ e ∈ incidentEdges G v, β e

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod2VertexParity_zero {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (v : V) :
    zmod2VertexParity G (fun _ => 0) v = 0 := by
  simp [zmod2VertexParity]

private lemma zmod2VertexParity_add {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (β₁ β₂ : E → ZMod 2) (v : V) :
    zmod2VertexParity G (fun e => β₁ e + β₂ e) v =
      zmod2VertexParity G β₁ v + zmod2VertexParity G β₂ v := by
  simp [zmod2VertexParity, Finset.sum_add_distrib]

private lemma zmod2VertexParity_sum {V E ι : Type} [Fintype E] [DecidableEq V] [DecidableEq ι]
    (G : OrientedGraph V E) (s : Finset ι) (f : ι → E → ZMod 2) (v : V) :
    zmod2VertexParity G (fun e => ∑ i ∈ s, f i e) v =
      ∑ i ∈ s, zmod2VertexParity G (f i) v := by
  induction s using Finset.induction_on with
  | empty => simp [zmod2VertexParity]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [zmod2VertexParity_add, ih]

private lemma zmod2VertexParity_single_edge {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e) (e₀ : E) (v : V) :
    zmod2VertexParity G (fun e => if e = e₀ then 1 else 0) v =
      (if v = G.src e₀ then 1 else 0) + (if v = G.dst e₀ then 1 else 0) := by
  dsimp [zmod2VertexParity]
  have hne := hloop e₀
  by_cases hs : v = G.src e₀
  · have hmem : e₀ ∈ incidentEdges G v := by
      rw [incidentEdges, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Or.inr hs.symm⟩
    rw [Finset.sum_eq_single e₀ (fun e _ h => by simp [h]) (fun h => False.elim (h hmem))]
    simp [hs, hne]
  · by_cases hd : v = G.dst e₀
    · have hmem : e₀ ∈ incidentEdges G v := by
        rw [incidentEdges, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Or.inl hd.symm⟩
      rw [Finset.sum_eq_single e₀ (fun e _ h => by simp [h]) (fun h => False.elim (h hmem))]
      simp [hd, hne.symm]
    · have hnot : e₀ ∉ incidentEdges G v := by
        rw [incidentEdges, Finset.mem_filter]
        rintro ⟨_, h1 | h2⟩
        · exact hd h1.symm
        · exact hs h2.symm
      rw [Finset.sum_eq_zero (fun e he => by
        have h : e ≠ e₀ := fun heq => hnot (heq ▸ he)
        simp [h])]
      simp [hs, hd]

private lemma exists_path_toggle_on_factor
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    (H : Finset E) {x y : V} (hxy : Relation.ReflTransGen (AdjIn G H) x y) :
    ∃ β : E → ZMod 2, (∀ e : E, e ∉ H → β e = 0) ∧
      ∀ v : V, zmod2VertexParity G β v = (if v = x then 1 else 0) + (if v = y then 1 else 0) := by
  induction hxy with
  | refl =>
    refine ⟨fun _ => 0, fun _ _ => rfl, fun v => ?_⟩
    rw [zmod2VertexParity_zero, zmod2_add_self]
  | @tail u w _ huw ih =>
    rcases ih with ⟨β₀, hsupp₀, hpar₀⟩
    rcases huw with ⟨e₀, he₀H, ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩⟩
    · refine ⟨fun e => β₀ e + if e = e₀ then 1 else 0, fun e he => ?_, fun v => ?_⟩
      · have hne : e ≠ e₀ := fun h => he (h ▸ he₀H)
        simp [hsupp₀ e he, hne]
      · rw [zmod2VertexParity_add, hpar₀ v, zmod2VertexParity_single_edge hloop e₀ v, hsrc, hdst]
        have hmid : ∀ a b c : ZMod 2, (a + b) + (b + c) = a + c := by decide
        exact hmid _ _ _
    · refine ⟨fun e => β₀ e + if e = e₀ then 1 else 0, fun e he => ?_, fun v => ?_⟩
      · have hne : e ≠ e₀ := fun h => he (h ▸ he₀H)
        simp [hsupp₀ e he, hne]
      · rw [zmod2VertexParity_add, hpar₀ v, zmod2VertexParity_single_edge hloop e₀ v, hsrc, hdst]
        have hrgt : ∀ a b c : ZMod 2, (a + b) + (c + b) = a + c := by decide
        exact hrgt _ _ _

private lemma exists_even_subset_toggle_aux
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e) (H : Finset E) :
    ∀ (m : ℕ) (A : Finset V), A.card = 2 * m →
      (∀ x ∈ A, ∀ y ∈ A, Relation.ReflTransGen (AdjIn G H) x y) →
      ∃ β : E → ZMod 2, (∀ e : E, e ∉ H → β e = 0) ∧
        ∀ v : V, zmod2VertexParity G β v = if v ∈ A then 1 else 0
  | 0, A, hcard, _ => by
    have hemp : A = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨fun _ => 0, fun _ _ => rfl, fun v => ?_⟩
    simp [hemp, zmod2VertexParity_zero]
  | m + 1, A, hcard, hconn => by
    have hpos : 0 < A.card := by omega
    rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
    have hcard1 : (A.erase x).card = 2 * m + 1 := by
      rw [Finset.card_erase_of_mem hx]; omega
    rcases Finset.card_pos.mp (by omega : 0 < (A.erase x).card) with ⟨y, hy_er⟩
    have hy : y ∈ A := Finset.mem_of_mem_erase hy_er
    have hyx : y ≠ x := (Finset.mem_erase.mp hy_er).1
    let A' := (A.erase x).erase y
    have hcard' : A'.card = 2 * m := by
      dsimp [A']
      rw [Finset.card_erase_of_mem hy_er, hcard1]
      omega
    have hsub' : A' ⊆ A := (Finset.erase_subset y _).trans (Finset.erase_subset x A)
    rcases exists_even_subset_toggle_aux hloop H m A' hcard'
      (fun a ha b hb => hconn a (hsub' ha) b (hsub' hb)) with ⟨β', hsupp', hpar'⟩
    rcases exists_path_toggle_on_factor hloop H (hconn x hx y hy) with ⟨βxy, hsuppxy, hparxy⟩
    refine ⟨fun e => β' e + βxy e, fun e he => by simp [hsupp' e he, hsuppxy e he], fun v => ?_⟩
    rw [zmod2VertexParity_add, hpar' v, hparxy v]
    by_cases hvx : v = x
    · subst hvx
      have hnotA' : v ∉ A' := fun hm =>
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl
      simp [hx, hnotA', Ne.symm hyx]
    · by_cases hvy : v = y
      · subst hvy
        have hnotA' : v ∉ A' := fun hm => (Finset.mem_erase.mp hm).1 rfl
        simp [hy, hnotA', hvx]
      · have hmem_iff : v ∈ A' ↔ v ∈ A := by
          simp [A', hvx, hvy]
        simp [hmem_iff, hvx, hvy]

/-- **Nowhere-Zero Klein-Four Single-Defect-Pair Theorem (`HasWeakOddnessLe G 2 → r_v(G) ≤ 2`)**:
every nonempty finite loopless cubic multigraph `G` admitting an even factor with at most `2` odd
connected components admits a nowhere-zero `(ZMod 2 × ZMod 2)`-valuation `φ` (`∀ e, φ e ≠ 0`)
satisfying Kirchhoff conservation at every vertex outside at most one pair `{u₀, v₀}`. -/
theorem exists_kleinFour_defectSet_of_isEvenFactor
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (v_def : V) (hcubic : IsLooplessCubic G)
    {H : Finset E} (hH_even : IsEvenFactor G H) :
    ∃ (D_def : Finset V) (φ : E → ZMod 2 × ZMod 2),
      D_def.card ≤ oddComponentCount G H ∧
      (∀ e : E, φ e ≠ 0) ∧
      ∀ v : V, v ∉ D_def →
        (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), φ e) =
        ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), φ e := by
  classical
  if h_dummy : False then exact False.elim h_dummy else
  · have hloop : ∀ e : E, G.src e ≠ G.dst e := hcubic.1
    set Comps := factorComponents G H
    have hC_nonempty : ∀ C ∈ Comps, C.Nonempty := by
      intro C hC
      change C ∈ factorComponents G H at hC; rw [factorComponents, Finset.mem_image] at hC
      rcases hC with ⟨v, _, rfl⟩
      exact ⟨v, mem_compOf_self G H v⟩
    let rep : Finset V → V := fun C =>
      if h : C ∈ Comps then (hC_nonempty C h).choose else v_def
    have hrep_mem : ∀ C ∈ Comps, rep C ∈ C := by
      intro C hC
      simp only [rep, hC, ↓reduceDIte]
      exact (hC_nonempty C hC).choose_spec
    let targetSet : Finset V → Finset V := fun C =>
      if Odd C.card then C.erase (rep C) else C
    have htarget_exists : ∀ C ∈ Comps,
        ∃ β : E → ZMod 2, (∀ e : E, e ∉ H → β e = 0) ∧
          ∀ v : V, zmod2VertexParity G β v = if v ∈ targetSet C then 1 else 0 := by
      intro C hC
      have hsub : targetSet C ⊆ C := by
        dsimp [targetSet]
        split_ifs
        · exact Finset.erase_subset _ _
        · exact Finset.Subset.refl _
      have heven : Even (targetSet C).card := by
        dsimp [targetSet]
        by_cases ho : Odd C.card
        · simp only [ho, ↓reduceIte]
          rcases ho with ⟨m, hm⟩
          refine ⟨m, ?_⟩
          rw [Finset.card_erase_of_mem (hrep_mem C hC), hm]
          omega
        · simp only [ho, ↓reduceIte]
          exact Nat.not_odd_iff_even.mp ho
      have hconn : ∀ x ∈ targetSet C, ∀ y ∈ targetSet C, Relation.ReflTransGen (AdjIn G H) x y := by
        intro x hx y hy
        have hxC := hsub hx
        have hyC := hsub hy
        change C ∈ factorComponents G H at hC; rw [factorComponents, Finset.mem_image] at hC
        rcases hC with ⟨w, _, rfl⟩
        have hwx := (mem_compOf_iff G H w x).mp hxC
        have hwy := (mem_compOf_iff G H w y).mp hyC
        exact (reflTransGen_adjIn_symm G H hwx).trans hwy
      rcases heven with ⟨m, hm⟩
      exact exists_even_subset_toggle_aux hloop H m (targetSet C) (by omega) hconn
    let βComp : Finset V → E → ZMod 2 := fun C =>
      if h : C ∈ Comps then (htarget_exists C h).choose else fun _ => 0
    let β : E → ZMod 2 := fun e => ∑ C ∈ Comps, βComp C e
    have hβ_supp : ∀ e : E, e ∉ H → β e = 0 := by
      intro e he
      dsimp [β]
      refine Finset.sum_eq_zero fun C hC => ?_
      simp only [βComp, hC, ↓reduceDIte]
      exact (htarget_exists C hC).choose_spec.1 e he
    let OddComps := Comps.filter (fun C => Odd C.card)
    let D_def : Finset V := OddComps.image rep
    have hD_card : D_def.card ≤ oddComponentCount G H := Finset.card_image_le
    have hβ_parity : ∀ v : V, v ∉ D_def → zmod2VertexParity G β v = 1 := by
      intro v hv_notD
      dsimp [β]
      rw [zmod2VertexParity_sum]
      let Cv := compOf G H v
      have hCv_mem : Cv ∈ Comps :=
        Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
      rw [Finset.sum_eq_single Cv]
      · simp only [βComp, hCv_mem, ↓reduceDIte]
        rw [(htarget_exists Cv hCv_mem).choose_spec.2 v]
        have hv_in_Cv : v ∈ Cv := mem_compOf_self G H v
        have hv_in_target : v ∈ targetSet Cv := by
          dsimp [targetSet]
          by_cases ho : Odd Cv.card
          · simp only [ho, ↓reduceIte]
            refine Finset.mem_erase.mpr ⟨?_, hv_in_Cv⟩
            intro heq
            apply hv_notD
            exact Finset.mem_image.mpr
              ⟨Cv, Finset.mem_filter.mpr ⟨hCv_mem, ho⟩, heq.symm⟩
          · simp only [ho, ↓reduceIte]; exact hv_in_Cv
        simp [hv_in_target]
      · intro C hC hne
        simp only [βComp, hC, ↓reduceDIte]
        rw [(htarget_exists C hC).choose_spec.2 v]
        have hnotC : v ∉ C := by
          intro hvC
          change C ∈ factorComponents G H at hC; rw [factorComponents, Finset.mem_image] at hC
          rcases hC with ⟨w, _, rfl⟩
          exact hne (compOf_eq_of_mem G H hvC).symm
        have hnotT : v ∉ targetSet C := by
          dsimp [targetSet]
          split_ifs with ho
          · intro hm; exact hnotC (Finset.mem_of_mem_erase hm)
          · exact hnotC
        simp [hnotT]
      · intro hnot; exact False.elim (hnot hCv_mem)
    let φ : E → ZMod 2 × ZMod 2 := fun e =>
      if e ∈ H then (β e, 1) else (1, 0)
    have hφ_nz : ∀ e : E, φ e ≠ 0 := by
      intro e
      dsimp [φ]
      by_cases he : e ∈ H <;> simp [he]
    refine ⟨D_def, φ, hD_card, hφ_nz, ?_⟩
    intro v hv_notD
    have hdisj_ds : Disjoint
        (Finset.univ.filter (fun e : E => G.dst e = v))
        (Finset.univ.filter (fun e : E => G.src e = v)) := by
      rw [Finset.disjoint_left]
      intro e hd hs
      rw [Finset.mem_filter] at hd hs
      exact hloop e (hs.2.trans hd.2.symm)
    have hinc_union :
        (Finset.univ.filter (fun e : E => G.dst e = v)) ∪
        (Finset.univ.filter (fun e : E => G.src e = v)) = incidentEdges G v := by
      ext e; simp [incidentEdges]
    have hinc_sum_eq :
        (∑ e ∈ Finset.univ.filter (fun e : E => G.dst e = v), φ e) +
        (∑ e ∈ Finset.univ.filter (fun e : E => G.src e = v), φ e) =
        ∑ e ∈ incidentEdges G v, φ e := by
      rw [← Finset.sum_union hdisj_ds, hinc_union]
    have hpart_H :
        (incidentEdges G v \ H) ∪ (incidentEdges G v ∩ H) = incidentEdges G v :=
      Finset.sdiff_union_inter _ _
    have hdisj_H : Disjoint (incidentEdges G v \ H) (incidentEdges G v ∩ H) :=
      Finset.disjoint_sdiff_inter _ _
    have hcard_inc : (incidentEdges G v).card = 3 :=
      card_incidentEdges_of_isLooplessCubic hcubic v
    have hcard_H : (incidentEdges G v ∩ H).card = 2 := by
      rcases hH_even v with h0 | h2
      · exfalso
        have hcomp_single : compOf G H v = {v} := by
          ext w
          rw [mem_compOf_iff, Finset.mem_singleton]
          constructor
          · intro hpath
            rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨y, hstep, _⟩
            · rfl
            · rcases hstep with ⟨e, heH, ⟨hs, _⟩ | ⟨_, hd⟩⟩
              · have hm : e ∈ incidentEdges G v ∩ H :=
                  Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hs⟩, heH⟩
                have := Finset.card_pos.mpr ⟨e, hm⟩; omega
              · have hm : e ∈ incidentEdges G v ∩ H :=
                  Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hd⟩, heH⟩
                have := Finset.card_pos.mpr ⟨e, hm⟩; omega
          · rintro rfl; exact Relation.ReflTransGen.refl
        have hCv_mem : compOf G H v ∈ Comps :=
          Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
        have hCv_odd : Odd (compOf G H v).card := by
          rw [hcomp_single, Finset.card_singleton]; exact odd_one
        have hrep_v : rep (compOf G H v) = v := by
          have hm := hrep_mem (compOf G H v) hCv_mem
          rw [hcomp_single, Finset.mem_singleton] at hm
          rw [hcomp_single]
          exact hm
        exact hv_notD (Finset.mem_image.mpr
          ⟨compOf G H v, Finset.mem_filter.mpr ⟨hCv_mem, hCv_odd⟩, hrep_v⟩)
      · exact h2
    have hcard_sdiff : (incidentEdges G v \ H).card = 1 := by
      have hc := Finset.card_union_of_disjoint hdisj_H
      rw [hpart_H, hcard_inc, hcard_H] at hc
      omega
    have hsum_sdiff : ∑ e ∈ incidentEdges G v \ H, φ e = (1, 0) := by
      rcases Finset.card_eq_one.mp hcard_sdiff with ⟨e_m, he_m⟩
      have hm : e_m ∉ H := (Finset.mem_sdiff.mp (he_m ▸ Finset.mem_singleton_self e_m)).2
      rw [he_m, Finset.sum_singleton]
      simp [φ, hm]
    have hsum_inter : ∑ e ∈ incidentEdges G v ∩ H, φ e = (1, 0) := by
      have hcongr :
          ∑ e ∈ incidentEdges G v ∩ H, φ e =
          ∑ e ∈ incidentEdges G v ∩ H, ((β e, (1 : ZMod 2)) : ZMod 2 × ZMod 2) := by
        refine Finset.sum_congr rfl fun e he => ?_
        have heH : e ∈ H := (Finset.mem_inter.mp he).2
        simp [φ, heH]
      rw [hcongr]
      ext
      · rw [prod_fst_sum_zmod2]
        dsimp
        have hfull :
            ∑ e ∈ incidentEdges G v, β e =
            (∑ e ∈ incidentEdges G v \ H, β e) + (∑ e ∈ incidentEdges G v ∩ H, β e) := by
          rw [← Finset.sum_union hdisj_H, hpart_H]
        have hs0 : ∑ e ∈ incidentEdges G v \ H, β e = 0 :=
          Finset.sum_eq_zero fun e he => hβ_supp e (Finset.mem_sdiff.mp he).2
        have hpar1 := hβ_parity v hv_notD
        dsimp [zmod2VertexParity] at hpar1
        rw [hfull, hs0, zero_add] at hpar1
        exact hpar1
      · rw [prod_snd_sum_zmod2]
        dsimp
        rw [Finset.sum_const, hcard_H]
        decide
    have hinc_zero : ∑ e ∈ incidentEdges G v, φ e = 0 := by
      rw [← hpart_H, Finset.sum_union hdisj_H, hsum_sdiff, hsum_inter]
      decide
    rw [hinc_zero] at hinc_sum_eq
    have heq_neg := eq_neg_of_add_eq_zero_left hinc_sum_eq
    rwa [klein_neg_eq_self] at heq_neg

/-- **Tait–Tutte Zero-Oddness `4`-Flow Theorem (`HasWeakOddnessLe G 0 → HasNowhereZeroIntFlow G 4`)**:
every finite loopless cubic multigraph admitting an even factor with zero odd connected components
admits a nowhere-zero integer `4`-flow. -/
theorem hasNowhereZeroIntFlow_four_of_hasWeakOddnessLe_zero
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hodd0 : HasWeakOddnessLe G 0) :
    HasNowhereZeroIntFlow G 4 := by
  by_cases hVemp : (Finset.univ : Finset V) = ∅
  · refine ⟨fun _ => 0, fun v => False.elim (Finset.notMem_empty v (hVemp ▸ Finset.mem_univ v)),
      fun e => False.elim (Finset.notMem_empty (G.src e) (hVemp ▸ Finset.mem_univ _))⟩
  · rcases Finset.nonempty_iff_ne_empty.mpr hVemp with ⟨v_def, _⟩
    rcases hodd0 with ⟨H, hH_even, hle0⟩
    rcases exists_kleinFour_defectSet_of_isEvenFactor v_def hcubic hH_even with
      ⟨D_def, φ, hD_le, hφ_nz, hcons⟩
    have hD_emp : D_def = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hD_le.trans hle0))
    exact (hasNowhereZeroIntFlow_four_iff_kleinFour G).mpr
      ⟨φ, fun v => hcons v (by rw [hD_emp]; exact Finset.notMem_empty v), hφ_nz⟩

theorem exists_kleinFour_singleDefectPair_of_hasWeakOddnessLe_two
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (v_def : V) (hcubic : IsLooplessCubic G)
    (hodd : HasWeakOddnessLe G 2) :
    ∃ (u₀ v₀ : V) (φ : E → ZMod 2 × ZMod 2),
      (∀ e : E, φ e ≠ 0) ∧
      ∀ v : V, v ≠ u₀ → v ≠ v₀ →
        (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), φ e) =
        ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), φ e := by
  rcases hodd with ⟨H, hH_even, hodd_le⟩
  rcases exists_kleinFour_defectSet_of_isEvenFactor v_def hcubic hH_even with
    ⟨D_def, φ, hD_le, hφ_nz, hcons⟩
  have hD_card : D_def.card ≤ 2 := hD_le.trans hodd_le
  have hpair : ∃ u₀ v₀ : V, ∀ v ∈ D_def, v = u₀ ∨ v = v₀ := by
    by_cases h0 : D_def.card = 0
    · have hemp := Finset.card_eq_zero.mp h0
      exact ⟨v_def, v_def, fun v hv => False.elim (Finset.notMem_empty v (hemp ▸ hv))⟩
    · by_cases h1 : D_def.card = 1
      · rcases Finset.card_eq_one.mp h1 with ⟨u₀, hu₀⟩
        exact ⟨u₀, u₀, fun v hv => Or.inl (Finset.mem_singleton.mp (hu₀ ▸ hv))⟩
      · have h2 : D_def.card = 2 := by omega
        rcases Finset.card_eq_two.mp h2 with ⟨u₀, v₀, _, huv⟩
        refine ⟨u₀, v₀, fun v hv => ?_⟩
        rw [huv, Finset.mem_insert, Finset.mem_singleton] at hv
        exact hv
  rcases hpair with ⟨u₀, v₀, hD_sub⟩
  refine ⟨u₀, v₀, φ, hφ_nz, fun v hvu hvv => hcons v fun hvD => ?_⟩
  rcases hD_sub v hvD with rfl | rfl
  · exact hvu rfl
  · exact hvv rfl

/-- **`weakOddness G ≤ 2` Single-Defect-Pair Corollary (`weakOddness G ≤ 2 → r_v(G) ≤ 2`)**:
every nonempty finite loopless cubic multigraph `G` with `weakOddness G ≤ 2` admits a nowhere-zero
`(ZMod 2 × ZMod 2)`-valuation conserving at every vertex outside at most one pair `{u₀, v₀}`. -/
theorem exists_kleinFour_singleDefectPair_of_weakOddness_le_two
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (v_def : V) (hcubic : IsLooplessCubic G)
    (hodd : weakOddness G ≤ 2) :
    ∃ (u₀ v₀ : V) (φ : E → ZMod 2 × ZMod 2),
      (∀ e : E, φ e ≠ 0) ∧
      ∀ v : V, v ≠ u₀ → v ≠ v₀ →
        (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), φ e) =
        ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), φ e := by
  classical
  rcases Nat.find_spec (exists_hasWeakOddnessLe G) with ⟨F, hF, hle⟩
  exact exists_kleinFour_singleDefectPair_of_hasWeakOddnessLe_two v_def hcubic ⟨F, hF, hle.trans hodd⟩

/-- **Unconditional `HasWeakOddnessLe G 2` Nowhere-Zero `5`-Flow Theorem (Huck–Kochol 1995)**:
every finite bridgeless loopless cubic multigraph `G` admitting an even factor with at most `2`
odd connected components (`HasWeakOddnessLe G 2`) unconditionally admits a nowhere-zero integer
`5`-flow. -/
theorem hasNowhereZeroIntFlow_five_of_isBridgeless_of_hasWeakOddnessLe_two
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hodd : HasWeakOddnessLe G 2) :
    HasNowhereZeroIntFlow G 5 := by
  by_cases hVemp : (Finset.univ : Finset V) = ∅
  · refine ⟨fun _ => 0, fun v => False.elim (Finset.notMem_empty v (hVemp ▸ Finset.mem_univ v)),
      fun e => False.elim (Finset.notMem_empty (G.src e) (hVemp ▸ Finset.mem_univ _))⟩
  · rcases Finset.nonempty_iff_ne_empty.mpr hVemp with ⟨v_def, _⟩
    rcases exists_kleinFour_singleDefectPair_of_hasWeakOddnessLe_two v_def hcubic hodd with
      ⟨u₀, v₀, φ, hφ_nz, hcons⟩
    exact hasNowhereZeroIntFlow_five_of_kleinFour_singleDefectPair hbr u₀ v₀ hφ_nz hcons

/-- **Unconditional `weakOddness G ≤ 2` Nowhere-Zero `5`-Flow Theorem (Huck–Kochol 1995)**:
every finite bridgeless loopless cubic multigraph `G` with `weakOddness G ≤ 2` unconditionally
admits a nowhere-zero integer `5`-flow (requiring no external `2`-factor existence hypothesis). -/
theorem hasNowhereZeroIntFlow_five_of_isBridgeless_of_weakOddness_le_two
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hodd : weakOddness G ≤ 2) :
    HasNowhereZeroIntFlow G 5 := by
  classical
  rcases Nat.find_spec (exists_hasWeakOddnessLe G) with ⟨F, hF, hle⟩
  exact hasNowhereZeroIntFlow_five_of_isBridgeless_of_hasWeakOddnessLe_two
    hbr hcubic ⟨F, hF, hle.trans hodd⟩

/-- **Unconditional `HasOddnessLe G 2` Nowhere-Zero `5`-Flow Theorem (Jaeger)**:
every finite bridgeless loopless cubic multigraph `G` admitting a `2`-factor with at most `2` odd
connected components (`HasOddnessLe G 2`) unconditionally admits a nowhere-zero integer `5`-flow. -/
theorem hasNowhereZeroIntFlow_five_of_isBridgeless_of_hasOddnessLe_two
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hodd : HasOddnessLe G 2) :
    HasNowhereZeroIntFlow G 5 := by
  rcases hodd with ⟨F, hF, hle⟩
  exact hasNowhereZeroIntFlow_five_of_isBridgeless_of_hasWeakOddnessLe_two
    hbr hcubic ⟨F, isEvenFactor_of_isTwoFactor hF, hle⟩

/-- **Unconditional `oddness G ≤ 2` Nowhere-Zero `5`-Flow Theorem (Jaeger, via Petersen's Theorem)**:
every finite bridgeless loopless cubic multigraph `G` satisfying `oddness G ≤ 2` unconditionally
admits a nowhere-zero integer `5`-flow (with `2`-factor existence proved internally by
`exists_isTwoFactor_of_isBridgeless_of_isLooplessCubic`). -/
theorem hasNowhereZeroIntFlow_five_of_isBridgeless_of_oddness_le_two
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hodd : oddness G ≤ 2) :
    HasNowhereZeroIntFlow G 5 := by
  exact hasNowhereZeroIntFlow_five_of_isBridgeless_of_weakOddness_le_two hbr hcubic
    ((weakOddness_le_oddness_of_isBridgeless_of_isLooplessCubic hbr hcubic).trans hodd)

end TruthMines.TutteFiveFlowConjecture
