import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases
import TruthMines.TutteFiveFlowConjecture.ZModFlowEquiv

/-!
# Subset Contraction `contractOutside`, Parallel-Edge Splitting, and `2`-Edge-Cut Reduction

Defines `contractOutside G S` contracting `V \ S` into a super-vertex `none`, proves universal
bridgelessness preservation (`isBridgeless_contractOutside`), parallel-edge deletion/rerouting,
and `2`-edge-cut contraction splitting (`hasNowhereZeroIntFlow_five_of_twoEdgeCut_contractions`).
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Part 3: Cut Contraction, Parallel-Edge Splitting, and Short-Cycle Contraction -/

/-- Vertex type of `contractOutside G S`: retains `S ⊆ V` as `some ⟨v, hv⟩` and contracts `V \ S`
into the supervertex `none`. -/
abbrev ContractOutVerts {V : Type} (S : Finset V) : Type :=
  Option {v : V // v ∈ S}

/-- Edge type of `contractOutside G S`: retains all edges having at least one endpoint in `S`
(discarding edges wholly inside `V \ S`, which would become self-loops on `none`). -/
abbrev ContractOutEdges {V E : Type} [DecidableEq V]
    (G : OrientedGraph V E) (S : Finset V) : Type :=
  {e : E // G.src e ∈ S ∨ G.dst e ∈ S}

/-- Contraction multigraph obtained from `G` by contracting `V \ S` to a single vertex `none` and
deleting internal edges of `V \ S`. -/
def contractOutside {V E : Type} [DecidableEq V]
    (G : OrientedGraph V E) (S : Finset V) :
    OrientedGraph (ContractOutVerts S) (ContractOutEdges G S) where
  src e := if h : G.src e.1 ∈ S then some ⟨G.src e.1, h⟩ else none
  dst e := if h : G.dst e.1 ∈ S then some ⟨G.dst e.1, h⟩ else none

lemma card_contractOutVerts {V : Type} [Fintype V] (S : Finset V) :
    Fintype.card (ContractOutVerts S) = S.card + 1 := by
  simp [ContractOutVerts]

lemma card_contractOutVerts_lt {V : Type} [Fintype V] [DecidableEq V] {S : Finset V}
    (hcompl : 2 ≤ (Finset.univ \ S).card) :
    Fintype.card (ContractOutVerts S) < Fintype.card V := by
  rw [card_contractOutVerts]
  have hpart : S.card + (Finset.univ \ S).card = Fintype.card V := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    simpa [add_comm] using h
  omega

/-- Contracting `V \ S` in a loopless multigraph always yields a loopless multigraph. -/
lemma isLoopless_contractOutside {V E : Type} [DecidableEq V]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e) (S : Finset V) :
    ∀ e : ContractOutEdges G S, (contractOutside G S).src e ≠ (contractOutside G S).dst e := by
  intro e heq
  dsimp [contractOutside] at heq
  by_cases hs : G.src e.1 ∈ S <;> by_cases hd : G.dst e.1 ∈ S
  · simp only [hs, ↓reduceDIte, hd, Option.some.injEq, Subtype.mk.injEq] at heq
    exact hloop e.1 heq
  · simp [hs, hd] at heq
  · simp [hs, hd] at heq
  · exact False.elim (e.2.elim hs hd)

/-- **Universal Bridgelessness Preservation under Contraction**:
for *every* bridgeless multigraph `G` and *every* subset `S ⊆ V`, `contractOutside G S` is
bridgeless. -/
theorem isBridgeless_contractOutside
    {V E : Type} [Fintype V] [DecidableEq V]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (S : Finset V) :
    IsBridgeless (contractOutside G S) := by
  set G' := contractOutside G S
  suffices hnone_out :
      ∀ (S' : Finset (ContractOutVerts S)) (e₀ : ContractOutEdges G S),
        none ∉ S' → CrossesCut G' S' e₀ →
        ∃ e' : ContractOutEdges G S, e' ≠ e₀ ∧ CrossesCut G' S' e' by
    intro S' e₀ hcross
    by_cases hnone : (none : ContractOutVerts S) ∉ S'
    · exact hnone_out S' e₀ hnone hcross
    · push Not at hnone
      let S'c : Finset (ContractOutVerts S) := Finset.univ \ S'
      have hnone_c : (none : ContractOutVerts S) ∉ S'c := by simp [S'c, hnone]
      have hcross_iff : ∀ e : ContractOutEdges G S,
          CrossesCut G' S'c e ↔ CrossesCut G' S' e := by
        intro e
        simp only [CrossesCut, S'c, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
        tauto
      rcases hnone_out S'c e₀ hnone_c ((hcross_iff e₀).mpr hcross) with ⟨e', hne, hc'⟩
      exact ⟨e', hne, (hcross_iff e').mp hc'⟩
  intro S' e₀ hnone hcross₀
  let T : Finset V :=
    S.filter (fun v => ∃ hv : v ∈ S, (some ⟨v, hv⟩ : ContractOutVerts S) ∈ S')
  have hmem_iff : ∀ v : V,
      (if h : v ∈ S then (some ⟨v, h⟩ : ContractOutVerts S) else none) ∈ S' ↔ v ∈ T := by
    intro v
    by_cases hv : v ∈ S
    · simp [T, hv]
    · simp [T, hv, hnone]
  have hcross_T : ∀ e : ContractOutEdges G S,
      CrossesCut G' S' e ↔ CrossesCut G T e.1 := by
    intro e
    dsimp [CrossesCut, G', contractOutside]
    rw [hmem_iff (G.src e.1), hmem_iff (G.dst e.1)]
  rcases hbr T e₀.1 ((hcross_T e₀).mp hcross₀) with ⟨e₁, hne₁, hcross₁⟩
  have he₁_S : G.src e₁ ∈ S ∨ G.dst e₁ ∈ S := by
    rcases hcross₁ with ⟨hsT, _⟩ | ⟨_, hdT⟩
    · exact Or.inl (Finset.mem_of_mem_filter _ hsT)
    · exact Or.inr (Finset.mem_of_mem_filter _ hdT)
  refine ⟨⟨e₁, he₁_S⟩, fun h => hne₁ (congrArg Subtype.val h), ?_⟩
  exact (hcross_T ⟨e₁, he₁_S⟩).mpr hcross₁

/-- **Parallel-Edge Splitting Reduction for Nowhere-Zero `5`-Flows**:
if `e₁ ≠ e₂` are parallel edges of `G` (same unordered endpoint pair) and the edge-deleted graph
`G - e₂` admits a nowhere-zero integer `5`-flow, then `G` admits a nowhere-zero integer `5`-flow. -/
theorem hasNowhereZeroIntFlow_five_of_parallel_edge_deletion
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) {e₁ e₂ : E} (hne : e₁ ≠ e₂)
    (hpar : (G.src e₂ = G.src e₁ ∧ G.dst e₂ = G.dst e₁) ∨
            (G.src e₂ = G.dst e₁ ∧ G.dst e₂ = G.src e₁))
    (hdel : HasNowhereZeroIntFlow
      ({ src := fun e : {e : E // e ≠ e₂} => G.src e.1
         dst := fun e : {e : E // e ≠ e₂} => G.dst e.1 } :
        OrientedGraph V {e : E // e ≠ e₂}) 5) :
    HasNowhereZeroIntFlow G 5 := by
  let Gdel : OrientedGraph V {e : E // e ≠ e₂} :=
    { src := fun e => G.src e.1, dst := fun e => G.dst e.1 }
  rw [hasNowhereZeroIntFlow_iff_zmod G (by norm_num : 2 ≤ 5)]
  rw [hasNowhereZeroIntFlow_iff_zmod Gdel (by norm_num : 2 ≤ 5)] at hdel
  rcases hdel with ⟨φ₀, hφ₀_circ, hφ₀_nz⟩
  let z : ZMod 5 := φ₀ ⟨e₁, hne⟩
  have hz_nz : z ≠ 0 := hφ₀_nz ⟨e₁, hne⟩
  have h2z_nz : (2 : ZMod 5) * z ≠ 0 := by
    have haux : ∀ w : ZMod 5, w ≠ 0 → (2 : ZMod 5) * w ≠ 0 := by decide
    exact haux z hz_nz
  have hnegz_nz : -z ≠ 0 := neg_ne_zero.mpr hz_nz
  let val₂ : ZMod 5 :=
    if G.src e₂ = G.src e₁ ∧ G.dst e₂ = G.dst e₁ then -z else z
  let φ : E → ZMod 5 := fun e =>
    if h2 : e = e₂ then val₂
    else if e = e₁ then (2 : ZMod 5) * z
    else φ₀ ⟨e, h2⟩
  have hsum_sub : ∀ (P : E → Prop) [DecidablePred P],
      ∑ e ∈ Finset.univ.filter (fun e : {e : E // e ≠ e₂} => P e.1), φ₀ e =
      ∑ e ∈ (Finset.univ.filter P).erase e₂,
        (if h2 : e = e₂ then (0 : ZMod 5) else φ₀ ⟨e, h2⟩) := by
    intro P _
    refine Finset.sum_bij (fun e _ => e.1) (fun e he => ?_) (fun a _ b _ h => Subtype.ext h)
      (fun e he => ?_) (fun e _ => by simp [e.2])
    · rw [Finset.mem_filter] at he
      exact Finset.mem_erase.mpr ⟨e.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩⟩
    · rw [Finset.mem_erase, Finset.mem_filter] at he
      exact ⟨⟨e, he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2.2⟩, rfl⟩
  refine ⟨φ, fun v => ?_, fun e => ?_⟩
  · have hpoint : ∀ e : E,
        φ e = (if h2 : e = e₂ then 0 else φ₀ ⟨e, h2⟩) +
              (if e = e₁ then z else 0) +
              (if e = e₂ then val₂ else 0) := by
      intro e
      by_cases h2 : e = e₂
      · subst h2
        have h12 : e ≠ e₁ := hne.symm
        simp [φ, h12]
      · by_cases h1 : e = e₁
        · subst h1
          have h2z_eq : (2 : ZMod 5) * z = z + z := two_mul z
          simp [φ, hne, z, h2z_eq, add_comm]
        · simp [φ, h1, h2]
    have hsum_ep : ∀ (ep : E → V),
        ∑ e ∈ Finset.univ.filter (fun e => ep e = v), φ e =
        (∑ e ∈ Finset.univ.filter (fun e : {e : E // e ≠ e₂} => ep e.1 = v), φ₀ e) +
        (if ep e₁ = v then z else 0) +
        (if ep e₂ = v then val₂ else 0) := by
      intro ep
      simp_rw [hpoint, Finset.sum_add_distrib]
      congr 1; congr 1
      · rw [hsum_sub (fun e => ep e = v)]
        by_cases hm : e₂ ∈ Finset.univ.filter (fun e => ep e = v)
        · rw [← Finset.add_sum_erase _ _ hm]
          simp
        · rw [Finset.erase_eq_of_notMem hm]
      · by_cases h1 : ep e₁ = v
        · rw [Finset.sum_eq_single e₁]
          · simp [h1]
          · intro b _ hb; simp [hb]
          · intro hn; exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
        · simp only [h1, ↓reduceIte]
          refine Finset.sum_eq_zero fun e he => ?_
          rw [Finset.mem_filter] at he
          have hne' : e ≠ e₁ := fun h => h1 (h ▸ he.2)
          simp [hne']
      · by_cases h2 : ep e₂ = v
        · rw [Finset.sum_eq_single e₂]
          · simp [h2]
          · intro b _ hb; simp [hb]
          · intro hn; exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
        · simp only [h2, ↓reduceIte]
          refine Finset.sum_eq_zero fun e he => ?_
          rw [Finset.mem_filter] at he
          have hne' : e ≠ e₂ := fun h => h2 (h ▸ he.2)
          simp [hne']
    rw [hsum_ep G.dst, hsum_ep G.src]
    have h0 := hφ₀_circ v
    dsimp [Gdel] at h0
    rw [h0]
    rcases hpar with ⟨hs_eq, hd_eq⟩ | ⟨hs_eq, hd_eq⟩
    · have hv2 : val₂ = -z := by simp [val₂, hs_eq, hd_eq]
      rw [hv2, hs_eq, hd_eq]
      by_cases hd1 : G.dst e₁ = v <;> by_cases hs1 : G.src e₁ = v <;> simp [hd1, hs1]
    · by_cases hsame : G.src e₂ = G.src e₁ ∧ G.dst e₂ = G.dst e₁
      · have hv2 : val₂ = -z := by simp [val₂, hsame]
        rw [hv2, hsame.1, hsame.2]
        by_cases hd1 : G.dst e₁ = v <;> by_cases hs1 : G.src e₁ = v <;> simp [hd1, hs1]
      · have hv2 : val₂ = z := by simp [val₂, hsame]
        rw [hv2, hs_eq, hd_eq]
        by_cases hd1 : G.dst e₁ = v <;> by_cases hs1 : G.src e₁ = v <;>
          simp [hd1, hs1, add_assoc]
  · dsimp [φ]
    by_cases h2 : e = e₂
    · simp only [h2, ↓reduceDIte, val₂]
      split_ifs
      · exact hnegz_nz
      · exact hz_nz
    · simp only [h2, ↓reduceDIte]
      by_cases h1 : e = e₁
      · simp [h1, h2z_nz]
      · simp [h1, hφ₀_nz ⟨e, h2⟩]

/-! ### Shared `contractOutside` Sum Identities -/

lemma contractOutside_sum_dst_some
    {V E A : Type} [Fintype E] [DecidableEq V] [AddCommMonoid A]
    (G : OrientedGraph V E) (T : Finset V)
    (Ψ : E → A) (ψ : ContractOutEdges G T → A)
    (hagree : ∀ e : ContractOutEdges G T, Ψ e.1 = ψ e)
    {v : V} (hv : v ∈ T) :
    ∑ e ∈ Finset.univ.filter (fun e : E => G.dst e = v), Ψ e =
    ∑ e ∈ Finset.univ.filter
      (fun e : ContractOutEdges G T => (contractOutside G T).dst e = some ⟨v, hv⟩), ψ e := by
  refine (Finset.sum_bij (fun (e : ContractOutEdges G T) _ => e.1)
    (fun e he => ?_) (fun a _ b _ h => Subtype.ext h)
    (fun e he => ?_) (fun e _ => (hagree e).symm)).symm
  · rw [Finset.mem_filter] at he ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [contractOutside] at he
    by_cases hd : G.dst e.1 ∈ T
    · simp only [hd, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at he
      exact he.2
    · simp [hd] at he
  · rw [Finset.mem_filter] at he
    have hdT : G.dst e ∈ T := he.2 ▸ hv
    refine ⟨⟨e, Or.inr hdT⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [contractOutside]
    simp only [hdT, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq]
    exact he.2

lemma contractOutside_sum_src_some
    {V E A : Type} [Fintype E] [DecidableEq V] [AddCommMonoid A]
    (G : OrientedGraph V E) (T : Finset V)
    (Ψ : E → A) (ψ : ContractOutEdges G T → A)
    (hagree : ∀ e : ContractOutEdges G T, Ψ e.1 = ψ e)
    {v : V} (hv : v ∈ T) :
    ∑ e ∈ Finset.univ.filter (fun e : E => G.src e = v), Ψ e =
    ∑ e ∈ Finset.univ.filter
      (fun e : ContractOutEdges G T => (contractOutside G T).src e = some ⟨v, hv⟩), ψ e := by
  refine (Finset.sum_bij (fun (e : ContractOutEdges G T) _ => e.1)
    (fun e he => ?_) (fun a _ b _ h => Subtype.ext h)
    (fun e he => ?_) (fun e _ => (hagree e).symm)).symm
  · rw [Finset.mem_filter] at he ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [contractOutside] at he
    by_cases hs : G.src e.1 ∈ T
    · simp only [hs, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at he
      exact he.2
    · simp [hs] at he
  · rw [Finset.mem_filter] at he
    have hsT : G.src e ∈ T := he.2 ▸ hv
    refine ⟨⟨e, Or.inl hsT⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [contractOutside]
    simp only [hsT, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq]
    exact he.2

lemma contractOutside_sum_dst_none
    {V E A : Type} [Fintype E] [DecidableEq V] [AddCommMonoid A]
    (G : OrientedGraph V E) (T : Finset V)
    (Ψ : E → A) (ψ : ContractOutEdges G T → A)
    (hagree : ∀ e : ContractOutEdges G T, Ψ e.1 = ψ e) :
    ∑ e ∈ outCutEdges G T, Ψ e =
    ∑ e ∈ Finset.univ.filter
      (fun e : ContractOutEdges G T => (contractOutside G T).dst e = none), ψ e := by
  refine (Finset.sum_bij (fun (e : ContractOutEdges G T) _ => e.1)
    (fun e he => ?_) (fun a _ b _ h => Subtype.ext h)
    (fun e he => ?_) (fun e _ => (hagree e).symm)).symm
  · rw [Finset.mem_filter] at he
    rw [outCutEdges, Finset.mem_filter]
    dsimp [contractOutside] at he
    by_cases hd : G.dst e.1 ∈ T
    · simp [hd] at he
    · exact ⟨Finset.mem_univ _, e.2.resolve_right hd, hd⟩
  · rw [outCutEdges, Finset.mem_filter] at he
    refine ⟨⟨e, Or.inl he.2.1⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [contractOutside]
    simp [he.2.2]

lemma contractOutside_sum_src_none
    {V E A : Type} [Fintype E] [DecidableEq V] [AddCommMonoid A]
    (G : OrientedGraph V E) (T : Finset V)
    (Ψ : E → A) (ψ : ContractOutEdges G T → A)
    (hagree : ∀ e : ContractOutEdges G T, Ψ e.1 = ψ e) :
    ∑ e ∈ inCutEdges G T, Ψ e =
    ∑ e ∈ Finset.univ.filter
      (fun e : ContractOutEdges G T => (contractOutside G T).src e = none), ψ e := by
  refine (Finset.sum_bij (fun (e : ContractOutEdges G T) _ => e.1)
    (fun e he => ?_) (fun a _ b _ h => Subtype.ext h)
    (fun e he => ?_) (fun e _ => (hagree e).symm)).symm
  · rw [Finset.mem_filter] at he
    rw [inCutEdges, Finset.mem_filter]
    dsimp [contractOutside] at he
    by_cases hs : G.src e.1 ∈ T
    · simp [hs] at he
    · exact ⟨Finset.mem_univ _, hs, e.2.resolve_left hs⟩
  · rw [inCutEdges, Finset.mem_filter] at he
    refine ⟨⟨e, Or.inr he.2.2⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [contractOutside]
    simp [he.2.1]

/-! ### `2`-Edge-Cut Contraction Splitting Reduction -/

private lemma exists_unit_scale_zmod5 {a b : ZMod 5} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ c : ZMod 5, c ≠ 0 ∧ c * b = a := by
  revert a b ha hb
  decide

/-- **`2`-Edge-Cut Contraction Splitting for Nowhere-Zero `5`-Flows**:
if `(cutEdges G S).card = 2` and both contractions `contractOutside G S` and
`contractOutside G (Finset.univ \ S)` admit nowhere-zero integer `5`-flows, then `G` admits a
nowhere-zero integer `5`-flow. When `2 ≤ S.card` and `2 ≤ (Finset.univ \ S).card`, both
contractions are bridgeless (`isBridgeless_contractOutside`) on strictly fewer vertices
(`card_contractOutVerts_lt`). -/
theorem hasNowhereZeroIntFlow_five_of_twoEdgeCut_contractions
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V)
    (hcut2 : (cutEdges G S).card = 2)
    (hS : HasNowhereZeroIntFlow (contractOutside G S) 5)
    (hSc : HasNowhereZeroIntFlow (contractOutside G (Finset.univ \ S)) 5) :
    HasNowhereZeroIntFlow G 5 := by
  let Sc : Finset V := Finset.univ \ S
  rw [hasNowhereZeroIntFlow_iff_zmod G (by norm_num : 2 ≤ 5)]
  rw [hasNowhereZeroIntFlow_iff_zmod (contractOutside G S) (by norm_num : 2 ≤ 5)] at hS
  rw [hasNowhereZeroIntFlow_iff_zmod (contractOutside G Sc) (by norm_num : 2 ≤ 5)] at hSc
  rcases hS with ⟨φ₁, hφ₁_circ, hφ₁_nz⟩
  rcases hSc with ⟨φ₂, hφ₂_circ, hφ₂_nz⟩
  rcases Finset.card_eq_two.mp hcut2 with ⟨e₁, e₂, hne12, hcut_eq⟩
  have he₁_cut : e₁ ∈ cutEdges G S := hcut_eq ▸ Finset.mem_insert_self e₁ {e₂}
  have he₂_cut : e₂ ∈ cutEdges G S :=
    hcut_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)
  have hcut_in_S : ∀ e ∈ cutEdges G S, G.src e ∈ S ∨ G.dst e ∈ S := by
    intro e he
    rcases (mem_cutEdges_iff G S e).mp he with ⟨hs, _⟩ | ⟨_, hd⟩
    · exact Or.inl hs
    · exact Or.inr hd
  have hcut_in_Sc : ∀ e ∈ cutEdges G S, G.src e ∈ Sc ∨ G.dst e ∈ Sc := by
    intro e he
    rcases (mem_cutEdges_iff G S e).mp he with ⟨_, hd⟩ | ⟨hs, _⟩
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hd⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs⟩)
  have he₁_S := hcut_in_S e₁ he₁_cut
  have he₁_Sc := hcut_in_Sc e₁ he₁_cut
  rcases exists_unit_scale_zmod5 (hφ₁_nz ⟨e₁, he₁_S⟩) (hφ₂_nz ⟨e₁, he₁_Sc⟩) with
    ⟨c, hc_nz, hc_eq1⟩
  let Ψ₁ : E → ZMod 5 := fun e =>
    if h : G.src e ∈ S ∨ G.dst e ∈ S then φ₁ ⟨e, h⟩ else 0
  let Ψ₂ : E → ZMod 5 := fun e =>
    if h : G.src e ∈ Sc ∨ G.dst e ∈ Sc then c * φ₂ ⟨e, h⟩ else 0
  have hΨ₁_agree : ∀ e : ContractOutEdges G S, Ψ₁ e.1 = φ₁ e := by
    intro e; simp [Ψ₁, e.2]
  have hΨ₂_agree : ∀ e : ContractOutEdges G Sc, Ψ₂ e.1 = c * φ₂ e := by
    intro e; simp [Ψ₂, e.2]
  have hbal₁ : ∑ e ∈ outCutEdges G S, Ψ₁ e = ∑ e ∈ inCutEdges G S, Ψ₁ e := by
    rw [contractOutside_sum_dst_none G S Ψ₁ φ₁ hΨ₁_agree,
      contractOutside_sum_src_none G S Ψ₁ φ₁ hΨ₁_agree]
    exact hφ₁_circ none
  have hout_Sc : outCutEdges G Sc = inCutEdges G S := by
    ext e; simp [outCutEdges, inCutEdges, Sc]
  have hin_Sc : inCutEdges G Sc = outCutEdges G S := by
    ext e; simp [outCutEdges, inCutEdges, Sc]
  have hbal₂ : ∑ e ∈ outCutEdges G S, Ψ₂ e = ∑ e ∈ inCutEdges G S, Ψ₂ e := by
    rw [← hin_Sc, ← hout_Sc,
      contractOutside_sum_dst_none G Sc Ψ₂ (fun e => c * φ₂ e) hΨ₂_agree,
      contractOutside_sum_src_none G Sc Ψ₂ (fun e => c * φ₂ e) hΨ₂_agree,
      ← Finset.mul_sum, ← Finset.mul_sum, hφ₂_circ none]
  let sgn : E → ZMod 5 := fun e => if e ∈ outCutEdges G S then 1 else -1
  have hsgn_sum : ∀ Ψ : E → ZMod 5,
      ∑ e ∈ outCutEdges G S, Ψ e = ∑ e ∈ inCutEdges G S, Ψ e →
      sgn e₁ * Ψ e₁ + sgn e₂ * Ψ e₂ = 0 := by
    intro Ψ hbal
    have hdisj := disjoint_outCutEdges_inCutEdges G S
    have hout_not_in : ∀ e ∈ inCutEdges G S, e ∉ outCutEdges G S :=
      fun e he hout => Finset.disjoint_left.mp hdisj hout he
    have h1 : ∑ e ∈ cutEdges G S, sgn e * Ψ e =
        (∑ e ∈ outCutEdges G S, Ψ e) - (∑ e ∈ inCutEdges G S, Ψ e) := by
      dsimp [cutEdges]
      rw [Finset.sum_union hdisj]
      have hL : ∑ e ∈ outCutEdges G S, sgn e * Ψ e = ∑ e ∈ outCutEdges G S, Ψ e :=
        Finset.sum_congr rfl fun e he => by simp [sgn, he]
      have hR : ∑ e ∈ inCutEdges G S, sgn e * Ψ e = -∑ e ∈ inCutEdges G S, Ψ e := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun e he => by simp [sgn, hout_not_in e he]
      rw [hL, hR, sub_eq_add_neg]
    rw [hcut_eq, Finset.sum_pair hne12] at h1
    rw [h1, hbal, sub_self]
  have hΨ_e₁ : Ψ₂ e₁ = Ψ₁ e₁ := by
    simp [Ψ₁, Ψ₂, he₁_S, he₁_Sc, hc_eq1]
  have hΨ_e₂ : Ψ₂ e₂ = Ψ₁ e₂ := by
    have hs1 := hsgn_sum Ψ₁ hbal₁
    have hs2 := hsgn_sum Ψ₂ hbal₂
    rw [hΨ_e₁] at hs2
    have hmul_eq : sgn e₂ * Ψ₂ e₂ = sgn e₂ * Ψ₁ e₂ := by
      calc
        sgn e₂ * Ψ₂ e₂ = -(sgn e₁ * Ψ₁ e₁) := eq_neg_of_add_eq_zero_right hs2
        _ = sgn e₂ * Ψ₁ e₂ := (eq_neg_of_add_eq_zero_right hs1).symm
    have hsgn_sq : sgn e₂ * sgn e₂ = 1 := by
      dsimp [sgn]; split_ifs <;> decide
    calc
      Ψ₂ e₂ = (sgn e₂ * sgn e₂) * Ψ₂ e₂ := by rw [hsgn_sq, one_mul]
      _ = sgn e₂ * (sgn e₂ * Ψ₂ e₂) := by ring
      _ = sgn e₂ * (sgn e₂ * Ψ₁ e₂) := by rw [hmul_eq]
      _ = (sgn e₂ * sgn e₂) * Ψ₁ e₂ := by ring
      _ = Ψ₁ e₂ := by rw [hsgn_sq, one_mul]
  let φ : E → ZMod 5 := fun e =>
    if G.src e ∈ S ∨ G.dst e ∈ S then Ψ₁ e else Ψ₂ e
  have hφ_S : ∀ e : ContractOutEdges G S, φ e.1 = φ₁ e := by
    intro e
    simp [φ, Ψ₁, e.2]
  have hφ_Sc : ∀ e : ContractOutEdges G Sc, φ e.1 = c * φ₂ e := by
    intro e
    by_cases hS_mem : G.src e.1 ∈ S ∨ G.dst e.1 ∈ S
    · have hcross : CrossesCut G S e.1 := by
        rcases hS_mem with hs | hd <;> rcases e.2 with hs' | hd'
        · exact False.elim ((Finset.mem_sdiff.mp hs').2 hs)
        · exact Or.inl ⟨hs, (Finset.mem_sdiff.mp hd').2⟩
        · exact Or.inr ⟨(Finset.mem_sdiff.mp hs').2, hd⟩
        · exact False.elim ((Finset.mem_sdiff.mp hd').2 hd)
      have hmem_cut : e.1 ∈ ({e₁, e₂} : Finset E) :=
        hcut_eq ▸ (mem_cutEdges_iff G S e.1).mpr hcross
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_cut
      dsimp [φ]
      simp only [hS_mem, ↓reduceIte]
      rcases hmem_cut with h1 | h2
      · rw [h1, ← hΨ_e₁]; simpa [h1] using hΨ₂_agree e
      · rw [h2, ← hΨ_e₂]; simpa [h2] using hΨ₂_agree e
    · dsimp [φ]
      simp only [hS_mem, ↓reduceIte]
      exact hΨ₂_agree e
  refine ⟨φ, fun v => ?_, fun e => ?_⟩
  · by_cases hv : v ∈ S
    · rw [contractOutside_sum_dst_some G S φ φ₁ hφ_S hv,
        contractOutside_sum_src_some G S φ φ₁ hφ_S hv]
      exact hφ₁_circ (some ⟨v, hv⟩)
    · have hvSc : v ∈ Sc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      rw [contractOutside_sum_dst_some G Sc φ (fun e => c * φ₂ e) hφ_Sc hvSc,
        contractOutside_sum_src_some G Sc φ (fun e => c * φ₂ e) hφ_Sc hvSc,
        ← Finset.mul_sum, ← Finset.mul_sum, hφ₂_circ (some ⟨v, hvSc⟩)]
  · by_cases hS_mem : G.src e ∈ S ∨ G.dst e ∈ S
    · dsimp [φ, Ψ₁]
      simp [hS_mem, hφ₁_nz ⟨e, hS_mem⟩]
    · have hSc_mem : G.src e ∈ Sc ∨ G.dst e ∈ Sc := by
        push Not at hS_mem
        exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hS_mem.1⟩)
      have hmul_nz : ∀ x y : ZMod 5, x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by decide
      dsimp [φ, Ψ₂]
      simp only [hS_mem, ↓reduceIte, hSc_mem, ↓reduceDIte]
      exact hmul_nz c _ hc_nz (hφ₂_nz _)

end TruthMines.TutteFiveFlowConjecture
