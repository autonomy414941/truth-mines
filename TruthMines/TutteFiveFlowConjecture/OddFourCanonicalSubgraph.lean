import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TruthMines.TutteFiveFlowConjecture.CubicCutParity

/-!
# Canonical `(M, F₂)` Degree-`(1, 2)` Subgraph for Cubic `2`-Factors with `4` Odd Circuits

Constructs the canonical partial matching `F₂ ⊆ F` and degree-`(1, 2)` subgraph `H = M ∪ F₂`
(`M = univ \ F`) associated with any `2`-factor `F` of a loopless cubic multigraph `G` having
`oddComponentCount G F = 4` (Mazzuoccolo–Steffen 2017, §2), together with general subgraph
handshaking cut-parity and `2`-factor component cycle lemmas.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### General Subgraph Handshaking and `2`-Factor Component Cycles -/

lemma containsCycleIn_mono {V E : Type} {G : OrientedGraph V E} {S T : Finset V}
    (hST : S ⊆ T) (hS : ContainsCycleIn G S) : ContainsCycleIn G T := by
  rcases hS with ⟨m, hnz, v, cEdge, hm, hv, hinj, hep⟩
  exact ⟨m, hnz, v, cEdge, hm, fun j => hST (hv j), hinj, hep⟩

/-- **Subgraph Handshaking Cut-Degree Identity**:
for every loopless oriented multigraph `G`, every edge subset `A ⊆ E`, and every vertex subset
`S ⊆ V`,
`∑ v ∈ S, (incidentEdges G v ∩ A).card = 2 * (internalEdges G S ∩ A).card + (cutEdges G S ∩ A).card`. -/
theorem subgraph_degree_sum_eq_two_mul_internal_add_cut
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    (A : Finset E) (S : Finset V) :
    ∑ v ∈ S, (incidentEdges G v ∩ A).card =
      2 * (internalEdges G S ∩ A).card + (cutEdges G S ∩ A).card := by
  have hinc_split : ∀ v : V,
      (incidentEdges G v ∩ A).card =
        (A.filter (fun e => G.src e = v)).card + (A.filter (fun e => G.dst e = v)).card := by
    intro v
    have heq :
        incidentEdges G v ∩ A =
          A.filter (fun e => G.src e = v) ∪ A.filter (fun e => G.dst e = v) := by
      ext e
      simp only [Finset.mem_inter, incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union]
      tauto
    have hdisj : Disjoint (A.filter (fun e => G.src e = v)) (A.filter (fun e => G.dst e = v)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hloop e (h1.2.trans h2.2.symm)
    rw [heq, Finset.card_union_of_disjoint hdisj]
  have hrew_src :
      ∑ v ∈ S, (A.filter (fun e => G.src e = v)).card =
        ∑ e ∈ A, (if G.src e ∈ S then 1 else 0) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hs : G.src e ∈ S
    · rw [Finset.sum_eq_single (G.src e)]
      · simp [hs]
      · intro v _ hne; simp [Ne.symm hne]
      · intro hn; exact False.elim (hn hs)
    · rw [Finset.sum_eq_zero]
      · simp [hs]
      · intro v hv
        have hne : G.src e ≠ v := fun h => hs (h ▸ hv)
        simp [hne]
  have hrew_dst :
      ∑ v ∈ S, (A.filter (fun e => G.dst e = v)).card =
        ∑ e ∈ A, (if G.dst e ∈ S then 1 else 0) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hd : G.dst e ∈ S
    · rw [Finset.sum_eq_single (G.dst e)]
      · simp [hd]
      · intro v _ hne; simp [Ne.symm hne]
      · intro hn; exact False.elim (hn hd)
    · rw [Finset.sum_eq_zero]
      · simp [hd]
      · intro v hv
        have hne : G.dst e ≠ v := fun h => hd (h ▸ hv)
        simp [hne]
  simp_rw [hinc_split]
  rw [Finset.sum_add_distrib, hrew_src, hrew_dst, ← Finset.sum_add_distrib]
  have hrhs :
      2 * (internalEdges G S ∩ A).card + (cutEdges G S ∩ A).card =
        ∑ e ∈ A,
          ((if e ∈ internalEdges G S then 2 else 0) + (if e ∈ cutEdges G S then 1 else 0)) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    have h1 : A.filter (fun e => e ∈ internalEdges G S) = internalEdges G S ∩ A := by
      ext e; simp [and_comm]
    have h2 : A.filter (fun e => e ∈ cutEdges G S) = cutEdges G S ∩ A := by
      ext e; simp [and_comm]
    rw [h1, h2]
    simp [mul_comm]
  rw [hrhs]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hs : G.src e ∈ S <;> by_cases hd : G.dst e ∈ S <;>
    simp [internalEdges, cutEdges, outCutEdges, inCutEdges, hs, hd]

lemma cutEdges_inter_factor_eq_empty_of_mem_factorComponents
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (F : Finset E) {C : Finset V} (hC : C ∈ factorComponents G F) :
    cutEdges G C ∩ F = ∅ := by
  rw [factorComponents, Finset.mem_image] at hC
  rcases hC with ⟨w, _, rfl⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [Finset.mem_inter, mem_cutEdges_iff] at he
  rcases he with ⟨⟨hs, hd⟩ | ⟨hs, hd⟩, heF⟩
  · apply hd
    rw [mem_compOf_iff] at hs ⊢
    exact hs.tail ⟨e, heF, Or.inl ⟨rfl, rfl⟩⟩
  · apply hs
    rw [mem_compOf_iff] at hd ⊢
    exact hd.tail ⟨e, heF, Or.inr ⟨rfl, rfl⟩⟩

/-- Every connected component `C` of a `2`-factor `F` in a loopless graph satisfies
`ContainsCycleIn G C`. -/
theorem containsCycleIn_of_mem_factorComponents_twoFactor
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {F : Finset E} (hF : IsTwoFactor G F) {C : Finset V} (hC : C ∈ factorComponents G F) :
    ContainsCycleIn G C := by
  have hne : C.Nonempty := by
    rw [factorComponents, Finset.mem_image] at hC
    rcases hC with ⟨w, _, rfl⟩
    exact ⟨w, mem_compOf_self G F w⟩
  have hdeg := subgraph_degree_sum_eq_two_mul_internal_add_cut hloop F C
  have hcut0 : (cutEdges G C ∩ F).card = 0 := by
    rw [cutEdges_inter_factor_eq_empty_of_mem_factorComponents G F hC, Finset.card_empty]
  have hsum2 : ∑ v ∈ C, (incidentEdges G v ∩ F).card = 2 * C.card := by
    rw [Finset.sum_congr rfl (fun v _ => hF v), Finset.sum_const, smul_eq_mul, mul_comm]
  have hint_eq : (internalEdges G C ∩ F).card = C.card := by omega
  have hle : C.card ≤ (internalEdges G C).card := by
    rw [← hint_eq]
    exact Finset.card_le_card Finset.inter_subset_left
  exact (exists_short_closedTrailIn_of_card_le_internalEdges hloop hne hle).choose_spec.2.2.2

/-! ### Canonical `OddFourSetup` Structure and Construction -/

/-- Canonical `(M, F₂)` decomposition of a loopless cubic `2`-factor `F` with `4` odd circuits
`C 0, C 1, C 2, C 3` and missing-`F₂` representatives `z i ∈ C i` (with distinct `F`-neighbors
`x i, y i ∈ C i` along `F \ F₂`-edges `ex i, ey i`). -/
structure OddFourSetup {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) where
  F : Finset E
  F2 : Finset E
  C : Fin 4 → Finset V
  z : Fin 4 → V
  x : Fin 4 → V
  y : Fin 4 → V
  ex : Fin 4 → E
  ey : Fin 4 → E
  hF : IsTwoFactor G F
  hF2_sub : F2 ⊆ F
  hC_mem : ∀ i : Fin 4, C i ∈ factorComponents G F
  hC_odd : ∀ i : Fin 4, Odd (C i).card
  hC_inj : Function.Injective C
  hz_mem : ∀ i : Fin 4, z i ∈ C i
  hx_mem : ∀ i : Fin 4, x i ∈ C i
  hy_mem : ∀ i : Fin 4, y i ∈ C i
  hzx_ne : ∀ i : Fin 4, z i ≠ x i
  hzy_ne : ∀ i : Fin 4, z i ≠ y i
  hxy_ne : ∀ i : Fin 4, x i ≠ y i
  hex_F : ∀ i : Fin 4, ex i ∈ F \ F2
  hey_F : ∀ i : Fin 4, ey i ∈ F \ F2
  hexy_ne : ∀ i : Fin 4, ex i ≠ ey i
  hex_ep : ∀ i : Fin 4,
    (G.src (ex i) = z i ∧ G.dst (ex i) = x i) ∨ (G.src (ex i) = x i ∧ G.dst (ex i) = z i)
  hey_ep : ∀ i : Fin 4,
    (G.src (ey i) = z i ∧ G.dst (ey i) = y i) ∨ (G.src (ey i) = y i ∧ G.dst (ey i) = z i)
  hF2_deg_out : ∀ v : V, v ∉ Finset.univ.image z → (incidentEdges G v ∩ F2).card = 1
  hF2_deg_z : ∀ i : Fin 4, (incidentEdges G (z i) ∩ F2).card = 0

namespace OddFourSetup

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : OrientedGraph V E}

def M (S : OddFourSetup G) : Finset E := Finset.univ \ S.F
def H (S : OddFourSetup G) : Finset E := S.M ∪ S.F2
def Z (S : OddFourSetup G) : Finset V := Finset.univ.image S.z

lemma disjoint_C (S : OddFourSetup G) {i j : Fin 4} (hne : i ≠ j) :
    Disjoint (S.C i) (S.C j) := by
  have h1 := S.hC_mem i
  have h2 := S.hC_mem j
  rw [factorComponents, Finset.mem_image] at h1 h2
  rcases h1 with ⟨v₁, _, hC1⟩
  rcases h2 with ⟨v₂, _, hC2⟩
  rw [← hC1, ← hC2]
  exact disjoint_compOf_of_ne G S.F (fun heq => hne (S.hC_inj (hC1 ▸ hC2 ▸ heq)))

lemma z_injective (S : OddFourSetup G) : Function.Injective S.z := by
  intro i j hij
  by_contra hne
  exact Finset.disjoint_left.mp (S.disjoint_C hne) (S.hz_mem i) (hij ▸ S.hz_mem j)

lemma card_Z (S : OddFourSetup G) : S.Z.card = 4 := by
  dsimp [Z]
  rw [Finset.card_image_of_injective _ S.z_injective]
  simp

lemma isOneFactor_M (S : OddFourSetup G) (hcubic : IsLooplessCubic G) :
    IsOneFactor G S.M := by
  intro v
  have hpart :
      (incidentEdges G v ∩ S.F) ∪ (incidentEdges G v ∩ S.M) = incidentEdges G v := by
    ext e; by_cases he : e ∈ S.F <;> simp [M, he]
  have hdisj : Disjoint (incidentEdges G v ∩ S.F) (incidentEdges G v ∩ S.M) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hpart, card_incidentEdges_of_isLooplessCubic hcubic v, S.hF v] at hc
  omega

lemma disjoint_M_F2 (S : OddFourSetup G) : Disjoint S.M S.F2 := by
  rw [Finset.disjoint_left]
  intro e hm hf2
  exact (Finset.mem_sdiff.mp hm).2 (S.hF2_sub hf2)

lemma deg_H (S : OddFourSetup G) (hcubic : IsLooplessCubic G) (v : V) :
    (incidentEdges G v ∩ S.H).card = if v ∈ S.Z then 1 else 2 := by
  have heq :
      incidentEdges G v ∩ S.H =
        (incidentEdges G v ∩ S.M) ∪ (incidentEdges G v ∩ S.F2) := by
    ext e; simp [H, and_or_left]
  have hdisj : Disjoint (incidentEdges G v ∩ S.M) (incidentEdges G v ∩ S.F2) :=
    S.disjoint_M_F2.mono Finset.inter_subset_right Finset.inter_subset_right
  rw [heq, Finset.card_union_of_disjoint hdisj, S.isOneFactor_M hcubic v]
  by_cases hv : v ∈ S.Z
  · have hzv := hv
    rw [Z, Finset.mem_image] at hzv
    rcases hzv with ⟨i, _, rfl⟩
    simp [hv, S.hF2_deg_z i]
  · simp [hv, S.hF2_deg_out v hv]

/-- **Handshaking Cut-Parity in `H = M ∪ F₂`**:
for every vertex subset `U ⊆ V`, `(cutEdges G U ∩ S.H).card` is odd iff `(U ∩ S.Z).card` is odd. -/
theorem odd_cutEdges_inter_H_iff (S : OddFourSetup G) (hcubic : IsLooplessCubic G)
    (U : Finset V) :
    Odd (cutEdges G U ∩ S.H).card ↔ Odd (U ∩ S.Z).card := by
  have hdeg := subgraph_degree_sum_eq_two_mul_internal_add_cut hcubic.1 S.H U
  simp_rw [S.deg_H hcubic] at hdeg
  have hlhs :
      ∑ v ∈ U, (if v ∈ S.Z then 1 else 2) = (U ∩ S.Z).card + 2 * (U \ S.Z).card := by
    have hpart : (U \ S.Z) ∪ (U ∩ S.Z) = U := Finset.sdiff_union_inter U S.Z
    have hdisj : Disjoint (U \ S.Z) (U ∩ S.Z) := Finset.disjoint_sdiff_inter U S.Z
    have h1 : ∑ v ∈ U ∩ S.Z, (if v ∈ S.Z then 1 else 2) = (U ∩ S.Z).card := by
      have hc : ∑ v ∈ U ∩ S.Z, (if v ∈ S.Z then 1 else 2) = ∑ _v ∈ U ∩ S.Z, 1 :=
        Finset.sum_congr rfl (fun v hv => by simp [(Finset.mem_inter.mp hv).2])
      rw [hc]; simp
    have h2 : ∑ v ∈ U \ S.Z, (if v ∈ S.Z then 1 else 2) = 2 * (U \ S.Z).card := by
      have hc : ∑ v ∈ U \ S.Z, (if v ∈ S.Z then 1 else 2) = ∑ _v ∈ U \ S.Z, 2 :=
        Finset.sum_congr rfl (fun v hv => by simp [(Finset.mem_sdiff.mp hv).2])
      rw [hc]; simp [mul_comm]
    calc
      ∑ v ∈ U, (if v ∈ S.Z then 1 else 2)
        = (∑ v ∈ U \ S.Z, (if v ∈ S.Z then 1 else 2)) +
          (∑ v ∈ U ∩ S.Z, (if v ∈ S.Z then 1 else 2)) := by
            conv_lhs => rw [← hpart]
            exact Finset.sum_union hdisj
      _ = (U ∩ S.Z).card + 2 * (U \ S.Z).card := by rw [h1, h2, add_comm]
  rw [hlhs] at hdeg
  constructor
  · rintro ⟨k, hk⟩
    by_contra hnot
    rcases Nat.not_odd_iff_even.mp hnot with ⟨m, hm⟩
    omega
  · rintro ⟨k, hk⟩
    by_contra hnot
    rcases Nat.not_odd_iff_even.mp hnot with ⟨m, hm⟩
    omega

/-- Permute the index `Fin 4` of an `OddFourSetup`. -/
def reindex (S : OddFourSetup G) (σ : Equiv.Perm (Fin 4)) : OddFourSetup G where
  F := S.F
  F2 := S.F2
  C := S.C ∘ σ
  z := S.z ∘ σ
  x := S.x ∘ σ
  y := S.y ∘ σ
  ex := S.ex ∘ σ
  ey := S.ey ∘ σ
  hF := S.hF
  hF2_sub := S.hF2_sub
  hC_mem := fun i => S.hC_mem (σ i)
  hC_odd := fun i => S.hC_odd (σ i)
  hC_inj := S.hC_inj.comp σ.injective
  hz_mem := fun i => S.hz_mem (σ i)
  hx_mem := fun i => S.hx_mem (σ i)
  hy_mem := fun i => S.hy_mem (σ i)
  hzx_ne := fun i => S.hzx_ne (σ i)
  hzy_ne := fun i => S.hzy_ne (σ i)
  hxy_ne := fun i => S.hxy_ne (σ i)
  hex_F := fun i => S.hex_F (σ i)
  hey_F := fun i => S.hey_F (σ i)
  hexy_ne := fun i => S.hexy_ne (σ i)
  hex_ep := fun i => S.hex_ep (σ i)
  hey_ep := fun i => S.hey_ep (σ i)
  hF2_deg_out := by
    have himg : Finset.univ.image (S.z ∘ σ) = Finset.univ.image S.z := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩⟩
    rw [himg]
    exact S.hF2_deg_out
  hF2_deg_z := fun i => S.hF2_deg_z (σ i)

end OddFourSetup

/-! ### Existence of `OddFourSetup` when `oddComponentCount G F = 4` -/

private lemma zmod2_zero_or_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private lemma zmod2_sum_two_eq_one_card {E : Type} [DecidableEq E]
    {I : Finset E} (hI : I.card = 2) {β : E → ZMod 2} (hsum : ∑ e ∈ I, β e = 1) :
    (I.filter (fun e => β e = 1)).card = 1 := by
  rcases Finset.card_eq_two.mp hI with ⟨e₁, e₂, hne, rfl⟩
  rw [Finset.sum_pair hne] at hsum
  rcases zmod2_zero_or_one (β e₁) with h1 | h1 <;> rcases zmod2_zero_or_one (β e₂) with h2 | h2
  · exfalso; rw [h1, h2] at hsum; exact zero_ne_one hsum
  · rw [Finset.filter_insert, Finset.filter_singleton]; simp [h1, h2]
  · rw [Finset.filter_insert, Finset.filter_singleton]; simp [h1, h2]
  · exfalso; rw [h1, h2] at hsum; exact absurd hsum (by decide)

private lemma zmod2_sum_two_eq_zero_card {E : Type} [DecidableEq E]
    {I : Finset E} (hI : I.card = 2) {β : E → ZMod 2} (hsum : ∑ e ∈ I, β e = 0) :
    (I.filter (fun e => β e = 1)).card = 0 ∨ (I.filter (fun e => β e = 1)).card = 2 := by
  rcases Finset.card_eq_two.mp hI with ⟨e₁, e₂, hne, rfl⟩
  rw [Finset.sum_pair hne] at hsum
  rcases zmod2_zero_or_one (β e₁) with h1 | h1 <;> rcases zmod2_zero_or_one (β e₂) with h2 | h2
  · left; rw [Finset.filter_insert, Finset.filter_singleton]; simp [h1, h2]
  · exfalso; rw [h1, h2] at hsum; exact absurd hsum (by decide)
  · exfalso; rw [h1, h2] at hsum; exact absurd hsum (by decide)
  · right; rw [Finset.filter_insert, Finset.filter_singleton]; simp [h1, h2, hne]

private lemma exists_component_toggle_zmod2
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e) (A : Finset E) :
    ∀ (m : ℕ) (T : Finset V), T.card = 2 * m →
      (∀ u ∈ T, ∀ w ∈ T, Relation.ReflTransGen (AdjIn G A) u w) →
      ∃ β : E → ZMod 2, (∀ e : E, e ∉ A → β e = 0) ∧
        ∀ v : V, (∑ e ∈ incidentEdges G v, β e) = if v ∈ T then 1 else 0
  | 0, T, hcard, _ => by
    have hemp : T = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨fun _ => 0, fun _ _ => rfl, fun v => by simp [hemp]⟩
  | m + 1, T, hcard, hconn => by
    rcases Finset.card_pos.mp (by omega : 0 < T.card) with ⟨u, hu⟩
    have hc1 : (T.erase u).card = 2 * m + 1 := by rw [Finset.card_erase_of_mem hu]; omega
    rcases Finset.card_pos.mp (by omega : 0 < (T.erase u).card) with ⟨w, hw_er⟩
    have hw : w ∈ T := Finset.mem_of_mem_erase hw_er
    have hwu : w ≠ u := (Finset.mem_erase.mp hw_er).1
    let T' := (T.erase u).erase w
    have hc' : T'.card = 2 * m := by
      dsimp [T']; rw [Finset.card_erase_of_mem hw_er, hc1]; omega
    have hsub' : T' ⊆ T := (Finset.erase_subset w _).trans (Finset.erase_subset u T)
    rcases exists_component_toggle_zmod2 hloop A m T' hc'
      (fun a ha b hb => hconn a (hsub' ha) b (hsub' hb)) with ⟨β', hsupp', hpar'⟩
    have hpath : ∀ {p q : V}, Relation.ReflTransGen (AdjIn G A) p q →
        ∃ γ : E → ZMod 2, (∀ e : E, e ∉ A → γ e = 0) ∧
          ∀ v : V, (∑ e ∈ incidentEdges G v, γ e) =
            (if v = p then 1 else 0) + (if v = q then 1 else 0) := by
      intro p q hpq
      induction hpq with
      | refl =>
        refine ⟨fun _ => 0, fun _ _ => rfl, fun v => ?_⟩
        by_cases hv : v = p
        · simp [hv]; decide
        · simp [hv]
      | @tail a b _ hab ihp =>
        rcases ihp with ⟨γ₀, hs₀, hp₀⟩
        have hsingle : ∀ (e₀ : E) (v : V),
            (∑ e ∈ incidentEdges G v, (if e = e₀ then (1 : ZMod 2) else 0)) =
              (if v = G.src e₀ then 1 else 0) + (if v = G.dst e₀ then 1 else 0) := by
          intro e₀ v
          have hne0 := hloop e₀
          by_cases hvs : v = G.src e₀
          · have hm : e₀ ∈ incidentEdges G v :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hvs.symm⟩
            rw [Finset.sum_eq_single e₀ (fun _ _ h => by simp [h]) (fun h => False.elim (h hm))]
            simp [hvs, hne0]
          · by_cases hvd : v = G.dst e₀
            · have hm : e₀ ∈ incidentEdges G v :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hvd.symm⟩
              rw [Finset.sum_eq_single e₀ (fun _ _ h => by simp [h]) (fun h => False.elim (h hm))]
              simp [hvd, hne0.symm]
            · rw [Finset.sum_eq_zero (fun e he => by
                have h : e ≠ e₀ := by
                  rintro rfl
                  rcases (Finset.mem_filter.mp he).2 with h1 | h2
                  · exact hvd h1.symm
                  · exact hvs h2.symm
                simp [h])]
              simp [hvs, hvd]
        rcases hab with ⟨e₀, he₀A, ⟨hs, hd⟩ | ⟨hs, hd⟩⟩
        · refine ⟨fun e => γ₀ e + if e = e₀ then 1 else 0,
            fun e he => by
              have hne : e ≠ e₀ := fun h => he (h ▸ he₀A)
              simp [hs₀ e he, hne],
            fun v => ?_⟩
          rw [Finset.sum_add_distrib, hp₀ v, hsingle e₀ v, hs, hd]
          have hmid : ∀ x y z : ZMod 2, (x + y) + (y + z) = x + z := by decide
          exact hmid _ _ _
        · refine ⟨fun e => γ₀ e + if e = e₀ then 1 else 0,
            fun e he => by
              have hne : e ≠ e₀ := fun h => he (h ▸ he₀A)
              simp [hs₀ e he, hne],
            fun v => ?_⟩
          rw [Finset.sum_add_distrib, hp₀ v, hsingle e₀ v, hs, hd]
          have hrgt : ∀ x y z : ZMod 2, (x + y) + (z + y) = x + z := by decide
          exact hrgt _ _ _
    rcases hpath (hconn u hu w hw) with ⟨γ, hsuppγ, hparγ⟩
    refine ⟨fun e => β' e + γ e, fun e he => by simp [hsupp' e he, hsuppγ e he], fun v => ?_⟩
    rw [Finset.sum_add_distrib, hpar' v, hparγ v]
    by_cases hvu : v = u
    · subst hvu
      have hn : v ∉ T' := fun hm => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl
      simp [hu, hn, Ne.symm hwu]
    · by_cases hvw : v = w
      · subst hvw
        have hn : v ∉ T' := fun hm => (Finset.mem_erase.mp hm).1 rfl
        simp [hw, hn, hvu]
      · have hiff : v ∈ T' ↔ v ∈ T := by simp [T', hvu, hvw]
        simp [hiff, hvu, hvw]

lemma adjIn_internal_factor_iff
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (F : Finset E) {K : Finset V} (hK : K ∈ factorComponents G F) :
    ∀ u ∈ K, ∀ w ∈ K,
      Relation.ReflTransGen (AdjIn G (internalEdges G K ∩ F)) u w := by
  rw [factorComponents, Finset.mem_image] at hK
  rcases hK with ⟨v₀, _, rfl⟩
  have hlift : ∀ {a b : V}, Relation.ReflTransGen (AdjIn G F) a b →
      a ∈ compOf G F v₀ →
      Relation.ReflTransGen (AdjIn G (internalEdges G (compOf G F v₀) ∩ F)) a b := by
    intro a b hab ha
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | @tail p q hvap hpq ih =>
      have hp : p ∈ compOf G F v₀ := by
        rw [mem_compOf_iff] at ha ⊢
        exact ha.trans hvap
      have hq : q ∈ compOf G F v₀ := by
        rw [mem_compOf_iff] at hp ⊢
        exact hp.tail hpq
      rcases hpq with ⟨e, heF, ⟨hs, hd⟩ | ⟨hs, hd⟩⟩
      · refine ih.tail ⟨e, Finset.mem_inter.mpr ⟨?_, heF⟩, Or.inl ⟨hs, hd⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, hs ▸ hp, hd ▸ hq⟩
      · refine ih.tail ⟨e, Finset.mem_inter.mpr ⟨?_, heF⟩, Or.inr ⟨hs, hd⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, hs ▸ hq, hd ▸ hp⟩
  intro u hu w hw
  have h1 := (mem_compOf_iff G F v₀ u).mp hu
  have h2 := (mem_compOf_iff G F v₀ w).mp hw
  exact hlift ((reflTransGen_adjIn_symm G F h1).trans h2) hu

/-- Constructs a canonical `OddFourSetup G` from any `2`-factor `F` of a loopless cubic graph `G`
having `oddComponentCount G F = 4`. -/
theorem exists_oddFourSetup
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {F : Finset E} (hF : IsTwoFactor G F) (hodd4 : oddComponentCount G F = 4) :
    Nonempty (OddFourSetup G) := by
  classical
  have hloop := hcubic.1
  let OddComps := (factorComponents G F).filter (fun K => Odd K.card)
  have hOddCard : OddComps.card = 4 := hodd4
  let eqv : Fin 4 ≃ {K // K ∈ OddComps} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hOddCard])).symm
  let C : Fin 4 → Finset V := fun i => (eqv i).1
  have hC_mem : ∀ i : Fin 4, C i ∈ factorComponents G F :=
    fun i => (Finset.mem_filter.mp (eqv i).2).1
  have hC_odd : ∀ i : Fin 4, Odd (C i).card :=
    fun i => (Finset.mem_filter.mp (eqv i).2).2
  have hC_inj : Function.Injective C := fun i j hij => eqv.injective (Subtype.ext hij)
  have hC_surj : ∀ K ∈ factorComponents G F, Odd K.card → ∃ i : Fin 4, K = C i := by
    intro K hKm hKo
    let s : {K // K ∈ OddComps} := ⟨K, Finset.mem_filter.mpr ⟨hKm, hKo⟩⟩
    exact ⟨eqv.symm s, by dsimp [C]; rw [Equiv.apply_symm_apply]⟩
  have hK_ne : ∀ K ∈ factorComponents G F, K.Nonempty := by
    intro K hK
    rw [factorComponents, Finset.mem_image] at hK
    rcases hK with ⟨w, _, rfl⟩
    exact ⟨w, mem_compOf_self G F w⟩
  have hv_ex : Nonempty V := by
    rcases hK_ne (C 0) (hC_mem 0) with ⟨v₀, _⟩
    exact ⟨v₀⟩
  let v_def : V := Classical.arbitrary V
  let rep : Finset V → V := fun K =>
    if h : K ∈ factorComponents G F then (hK_ne K h).choose else v_def
  have hrep_mem : ∀ K ∈ factorComponents G F, rep K ∈ K := by
    intro K hK
    simp only [rep, hK, ↓reduceDIte]
    exact (hK_ne K hK).choose_spec
  let z : Fin 4 → V := fun i => rep (C i)
  have hz_mem : ∀ i : Fin 4, z i ∈ C i := fun i => hrep_mem (C i) (hC_mem i)
  have hZ_eq : ∀ K ∈ factorComponents G F, Odd K.card → rep K ∈ Finset.univ.image z := by
    intro K hKm hKo
    rcases hC_surj K hKm hKo with ⟨i, rfl⟩
    exact Finset.mem_image_of_mem z (Finset.mem_univ i)
  -- Per-component `F₂` subset
  have hcomp_F2 : ∀ K ∈ factorComponents G F,
      ∃ F2K : Finset E,
        F2K ⊆ internalEdges G K ∩ F ∧
        (∀ v ∈ K, (Odd K.card → v ≠ rep K) → (incidentEdges G v ∩ F2K).card = 1) ∧
        (Odd K.card → (incidentEdges G (rep K) ∩ F2K).card = 0) := by
    intro K hK
    let T : Finset V := if Odd K.card then K.erase (rep K) else K
    have hT_sub : T ⊆ K := by
      dsimp [T]; split_ifs
      · exact Finset.erase_subset _ _
      · exact Finset.Subset.refl _
    have hT_even : Even T.card := by
      dsimp [T]
      by_cases ho : Odd K.card
      · simp only [ho, ↓reduceIte]
        rcases ho with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        rw [Finset.card_erase_of_mem (hrep_mem K hK), hm]; omega
      · simp only [ho, ↓reduceIte]; exact Nat.not_odd_iff_even.mp ho
    rcases hT_even with ⟨m, hm⟩
    rcases exists_component_toggle_zmod2 hloop (internalEdges G K ∩ F) m T (by omega)
      (fun u hu w hw => adjIn_internal_factor_iff G F hK u (hT_sub hu) w (hT_sub hw))
      with ⟨β, hsupp, hpar⟩
    let AK := internalEdges G K ∩ F
    have hinc_AK : ∀ v ∈ K, incidentEdges G v ∩ AK = incidentEdges G v ∩ F := by
      intro v hv
      ext e
      simp only [AK, Finset.mem_inter, internalEdges, incidentEdges, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_, h2⟩
        have hnc := cutEdges_inter_factor_eq_empty_of_mem_factorComponents G F hK
        have hnot_cut : e ∉ cutEdges G K := fun hc =>
          Finset.notMem_empty e (hnc ▸ Finset.mem_inter.mpr ⟨hc, h2⟩)
        rw [mem_cutEdges_iff, CrossesCut] at hnot_cut
        rcases h1 with rfl | rfl
        · exact ⟨by by_contra hns; exact hnot_cut (Or.inr ⟨hns, hv⟩), hv⟩
        · exact ⟨hv, by by_contra hnd; exact hnot_cut (Or.inl ⟨hv, hnd⟩)⟩
    let raw := AK.filter (fun e => β e = 1)
    have hsum_I : ∀ v ∈ K, ∑ e ∈ incidentEdges G v ∩ AK, β e = if v ∈ T then 1 else 0 := by
      intro v _
      have hpv := hpar v
      have hpart : (incidentEdges G v \ AK) ∪ (incidentEdges G v ∩ AK) = incidentEdges G v :=
        Finset.sdiff_union_inter _ _
      have hdisj : Disjoint (incidentEdges G v \ AK) (incidentEdges G v ∩ AK) :=
        Finset.disjoint_sdiff_inter _ _
      rw [← hpart, Finset.sum_union hdisj] at hpv
      have h0 : ∑ e ∈ incidentEdges G v \ AK, β e = 0 :=
        Finset.sum_eq_zero fun e he => hsupp e (Finset.mem_sdiff.mp he).2
      rw [h0, zero_add] at hpv
      exact hpv
    have hfilt_eq : ∀ v ∈ K,
        (incidentEdges G v ∩ AK).filter (fun e => β e = 1) = incidentEdges G v ∩ raw := by
      intro v _; ext e; simp [raw, and_assoc]
    have hraw_one : ∀ v ∈ T, (incidentEdges G v ∩ raw).card = 1 := by
      intro v hvT
      have hvK := hT_sub hvT
      rw [← hfilt_eq v hvK]
      refine zmod2_sum_two_eq_one_card ?_ ?_
      · rw [hinc_AK v hvK]; exact hF v
      · rw [hsum_I v hvK]; simp [hvT]
    by_cases ho : Odd K.card
    · have hnotT : rep K ∉ T := by simp [T, ho]
      have h02 : (incidentEdges G (rep K) ∩ raw).card = 0 ∨
          (incidentEdges G (rep K) ∩ raw).card = 2 := by
        rw [← hfilt_eq (rep K) (hrep_mem K hK)]
        refine zmod2_sum_two_eq_zero_card ?_ ?_
        · rw [hinc_AK (rep K) (hrep_mem K hK)]; exact hF (rep K)
        · rw [hsum_I (rep K) (hrep_mem K hK)]; simp [hnotT]
      rcases h02 with hc0 | hc2
      · refine ⟨raw, Finset.filter_subset _ _, fun v hvK hne => ?_, fun _ => hc0⟩
        have hvT : v ∈ T := by simp [T, ho, hne ho, hvK]
        exact hraw_one v hvT
      · refine ⟨AK \ raw, Finset.sdiff_subset, fun v hvK hne => ?_, fun _ => ?_⟩
        · have hvT : v ∈ T := by simp [T, ho, hne ho, hvK]
          have hpart : (incidentEdges G v ∩ raw) ∪ (incidentEdges G v ∩ (AK \ raw)) =
              incidentEdges G v ∩ AK := by
            ext e
            have hsub : raw ⊆ AK := Finset.filter_subset _ _
            by_cases hr : e ∈ raw
            · have ha : e ∈ AK := hsub hr
              simp [hr, ha]
            · simp [hr]
          have hdisj : Disjoint (incidentEdges G v ∩ raw) (incidentEdges G v ∩ (AK \ raw)) := by
            rw [Finset.disjoint_left]
            intro e h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
          have hc := Finset.card_union_of_disjoint hdisj
          rw [hpart, hinc_AK v hvK, hF v, hraw_one v hvT] at hc
          omega
        · have hpart : (incidentEdges G (rep K) ∩ raw) ∪ (incidentEdges G (rep K) ∩ (AK \ raw)) =
              incidentEdges G (rep K) ∩ AK := by
            ext e
            have hsub : raw ⊆ AK := Finset.filter_subset _ _
            by_cases hr : e ∈ raw
            · simp [hr, hsub hr]
            · simp [hr]
          have hdisj : Disjoint (incidentEdges G (rep K) ∩ raw)
              (incidentEdges G (rep K) ∩ (AK \ raw)) := by
            rw [Finset.disjoint_left]
            intro e h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
          have hc := Finset.card_union_of_disjoint hdisj
          rw [hpart, hinc_AK (rep K) (hrep_mem K hK), hF (rep K), hc2] at hc
          omega
    · refine ⟨raw, Finset.filter_subset _ _, fun v hvK _ => ?_, fun h => False.elim (ho h)⟩
      have hvT : v ∈ T := by simp [T, ho, hvK]
      exact hraw_one v hvT
  let F2_of : Finset V → Finset E := fun K =>
    if h : K ∈ factorComponents G F then (hcomp_F2 K h).choose else ∅
  let F2 : Finset E := (factorComponents G F).biUnion F2_of
  have hF2_sub : F2 ⊆ F := by
    intro e he
    rw [Finset.mem_biUnion] at he
    rcases he with ⟨K, hK, heK⟩
    simp only [F2_of, hK, ↓reduceDIte] at heK
    exact (Finset.mem_inter.mp ((hcomp_F2 K hK).choose_spec.1 heK)).2
  have hinc_F2_eq : ∀ v : V,
      incidentEdges G v ∩ F2 = incidentEdges G v ∩ F2_of (compOf G F v) := by
    intro v
    have hKv : compOf G F v ∈ factorComponents G F :=
      Finset.mem_image_of_mem _ (Finset.mem_univ v)
    ext e
    simp only [F2, Finset.mem_inter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hinc, K, hK, heK⟩
      refine ⟨hinc, ?_⟩
      suffices hKeq : K = compOf G F v by rwa [← hKeq]
      simp only [F2_of, hK, ↓reduceDIte] at heK
      have hint : e ∈ internalEdges G K :=
        (Finset.mem_inter.mp ((hcomp_F2 K hK).choose_spec.1 heK)).1
      rw [internalEdges, Finset.mem_filter] at hint
      have hvK : v ∈ K := by
        rcases (Finset.mem_filter.mp hinc).2 with rfl | rfl
        · exact hint.2.2
        · exact hint.2.1
      rw [factorComponents, Finset.mem_image] at hK
      rcases hK with ⟨w, _, rfl⟩
      exact (compOf_eq_of_mem G F hvK).symm
    · rintro ⟨hinc, heK⟩
      exact ⟨hinc, compOf G F v, hKv, heK⟩
  have hF2_deg_out : ∀ v : V, v ∉ Finset.univ.image z → (incidentEdges G v ∩ F2).card = 1 := by
    intro v hvZ
    rw [hinc_F2_eq v]
    have hKm : compOf G F v ∈ factorComponents G F :=
      Finset.mem_image_of_mem _ (Finset.mem_univ v)
    simp only [F2_of, hKm]
    refine (hcomp_F2 (compOf G F v) hKm).choose_spec.2.1 v (mem_compOf_self G F v) fun ho heq => ?_
    exact hvZ (heq ▸ hZ_eq (compOf G F v) hKm ho)
  have hF2_deg_z : ∀ i : Fin 4, (incidentEdges G (z i) ∩ F2).card = 0 := by
    intro i
    rw [hinc_F2_eq (z i)]
    have hCeq : compOf G F (z i) = C i := by
      have hm := hC_mem i
      rw [factorComponents, Finset.mem_image] at hm
      rcases hm with ⟨w, _, hw⟩
      rw [← hw]
      exact compOf_eq_of_mem G F (hw ▸ hz_mem i)
    rw [hCeq]
    simp only [F2_of, hC_mem i, ↓reduceDIte]
    exact (hcomp_F2 (C i) (hC_mem i)).choose_spec.2.2 (hC_odd i)
  -- Extract the two distinct `F \ F₂` edges `ex i, ey i` and distinct neighbors `x i, y i ∈ C i`
  have hxy_ex : ∀ i : Fin 4,
      ∃ (xi yi : V) (exi eyi : E),
        xi ∈ C i ∧ yi ∈ C i ∧ z i ≠ xi ∧ z i ≠ yi ∧ xi ≠ yi ∧
        exi ∈ F \ F2 ∧ eyi ∈ F \ F2 ∧ exi ≠ eyi ∧
        ((G.src exi = z i ∧ G.dst exi = xi) ∨ (G.src exi = xi ∧ G.dst exi = z i)) ∧
        ((G.src eyi = z i ∧ G.dst eyi = yi) ∨ (G.src eyi = yi ∧ G.dst eyi = z i)) := by
    intro i
    rcases Finset.card_eq_two.mp (hF (z i)) with ⟨e₁, e₂, he₁₂, hinc_zi⟩
    have he₁_inc : e₁ ∈ incidentEdges G (z i) ∧ e₁ ∈ F :=
      Finset.mem_inter.mp (hinc_zi ▸ Finset.mem_insert_self e₁ _)
    have he₂_inc : e₂ ∈ incidentEdges G (z i) ∧ e₂ ∈ F :=
      Finset.mem_inter.mp (hinc_zi ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂))
    have he₁_notF2 : e₁ ∉ F2 := fun hm => by
      have := Finset.card_pos.mpr ⟨e₁, Finset.mem_inter.mpr ⟨he₁_inc.1, hm⟩⟩
      rw [hF2_deg_z i] at this; omega
    have he₂_notF2 : e₂ ∉ F2 := fun hm => by
      have := Finset.card_pos.mpr ⟨e₂, Finset.mem_inter.mpr ⟨he₂_inc.1, hm⟩⟩
      rw [hF2_deg_z i] at this; omega
    let xi : V := if G.src e₁ = z i then G.dst e₁ else G.src e₁
    let yi : V := if G.src e₂ = z i then G.dst e₂ else G.src e₂
    have hep₁ : (G.src e₁ = z i ∧ G.dst e₁ = xi) ∨ (G.src e₁ = xi ∧ G.dst e₁ = z i) := by
      dsimp [xi]
      rcases (Finset.mem_filter.mp he₁_inc.1).2 with hd | hs
      · have hns : G.src e₁ ≠ z i := fun h => hloop e₁ (h.trans hd.symm)
        simp [hns, hd]
      · simp [hs]
    have hep₂ : (G.src e₂ = z i ∧ G.dst e₂ = yi) ∨ (G.src e₂ = yi ∧ G.dst e₂ = z i) := by
      dsimp [yi]
      rcases (Finset.mem_filter.mp he₂_inc.1).2 with hd | hs
      · have hns : G.src e₂ ≠ z i := fun h => hloop e₂ (h.trans hd.symm)
        simp [hns, hd]
      · simp [hs]
    have hzx : z i ≠ xi := by
      rcases hep₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1 ▸ h2 ▸ hloop e₁
      · exact h2 ▸ h1 ▸ (hloop e₁).symm
    have hzy : z i ≠ yi := by
      rcases hep₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1 ▸ h2 ▸ hloop e₂
      · exact h2 ▸ h1 ▸ (hloop e₂).symm
    have hCeq : compOf G F (z i) = C i := by
      have hm := hC_mem i
      rw [factorComponents, Finset.mem_image] at hm
      rcases hm with ⟨w, _, hw⟩
      rw [← hw]
      exact compOf_eq_of_mem G F (hw ▸ hz_mem i)
    have hxi_C : xi ∈ C i := by
      rw [← hCeq, mem_compOf_iff]
      exact Relation.ReflTransGen.single ⟨e₁, he₁_inc.2, hep₁⟩
    have hyi_C : yi ∈ C i := by
      rw [← hCeq, mem_compOf_iff]
      exact Relation.ReflTransGen.single ⟨e₂, he₂_inc.2, hep₂⟩
    have hxy : xi ≠ yi := by
      intro heq
      -- Both `e₁` and `e₂` connect `z i` and `xi`, so `incidentEdges G xi ∩ F = {e₁, e₂}` as well!
      have hep₂' : (G.src e₂ = z i ∧ G.dst e₂ = xi) ∨ (G.src e₂ = xi ∧ G.dst e₂ = z i) :=
        heq ▸ hep₂
      have hsub_xi : ({e₁, e₂} : Finset E) ⊆ incidentEdges G xi ∩ F := by
        intro e he
        rw [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he₁_inc.2⟩
          rcases hep₁ with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inl h2
          · exact Or.inr h1
        · refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he₂_inc.2⟩
          rcases hep₂' with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inl h2
          · exact Or.inr h1
      have hinc_xi : incidentEdges G xi ∩ F = {e₁, e₂} :=
        (Finset.eq_of_subset_of_card_le hsub_xi (by rw [hF xi, Finset.card_pair he₁₂])).symm
      -- Hence `{z i, xi}` is closed under `AdjIn G F`, forcing `C i = {z i, xi}` of card `2`!
      have hC_sub : C i ⊆ {z i, xi} := by
        rw [← hCeq]
        intro w hw
        rw [mem_compOf_iff] at hw
        have hclosed : ∀ {a b : V}, Relation.ReflTransGen (AdjIn G F) a b →
            a ∈ ({z i, xi} : Finset V) → b ∈ ({z i, xi} : Finset V) := by
          intro a b hab ha
          induction hab with
          | refl => exact ha
          | @tail p q _ hpq ih =>
            have hp := ih
            rcases hpq with ⟨e, heF, ⟨hs, hd⟩ | ⟨hs, hd⟩⟩
            · rw [Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl
              · have hm : e ∈ ({e₁, e₂} : Finset E) :=
                  hinc_zi ▸ Finset.mem_inter.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hs⟩, heF⟩
                rw [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with rfl | rfl
                · rcases hep₁ with ⟨_, h2⟩ | ⟨h1, _⟩
                  · simp [← hd, h2]
                  · exact False.elim (hzx (hs.symm.trans h1))
                · rcases hep₂' with ⟨_, h2⟩ | ⟨h1, _⟩
                  · simp [← hd, h2]
                  · exact False.elim (hzx (hs.symm.trans h1))
              · have hm : e ∈ ({e₁, e₂} : Finset E) :=
                  hinc_xi ▸ Finset.mem_inter.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hs⟩, heF⟩
                rw [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with rfl | rfl
                · rcases hep₁ with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact False.elim (hzx (h1.symm.trans hs))
                  · simp [← hd, h2]
                · rcases hep₂' with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact False.elim (hzx (h1.symm.trans hs))
                  · simp [← hd, h2]
            · rw [Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl
              · have hm : e ∈ ({e₁, e₂} : Finset E) :=
                  hinc_zi ▸ Finset.mem_inter.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hd⟩, heF⟩
                rw [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with rfl | rfl
                · rcases hep₁ with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact False.elim (hloop e (h1.trans hd.symm))
                  · simp [← hs, h1]
                · rcases hep₂' with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact False.elim (hloop e (h1.trans hd.symm))
                  · simp [← hs, h1]
              · have hm : e ∈ ({e₁, e₂} : Finset E) :=
                  hinc_xi ▸ Finset.mem_inter.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hd⟩, heF⟩
                rw [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with rfl | rfl
                · rcases hep₁ with ⟨h1, _⟩ | ⟨h1, _⟩
                  · simp [← hs, h1]
                  · exact False.elim (hloop e (h1.trans hd.symm))
                · rcases hep₂' with ⟨h1, _⟩ | ⟨h1, _⟩
                  · simp [← hs, h1]
                  · exact False.elim (hloop e (h1.trans hd.symm))
        exact hclosed hw (by simp)
      have hpair_sub : ({z i, xi} : Finset V) ⊆ C i := by
        intro w hw
        rw [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hz_mem i
        · exact hxi_C
      have hC_pair : C i = {z i, xi} := Finset.Subset.antisymm hC_sub hpair_sub
      have hcard2 : (C i).card = 2 := by rw [hC_pair, Finset.card_pair hzx]
      rcases hC_odd i with ⟨k, hk⟩
      omega
    exact ⟨xi, yi, e₁, e₂, hxi_C, hyi_C, hzx, hzy, hxy,
      Finset.mem_sdiff.mpr ⟨he₁_inc.2, he₁_notF2⟩,
      Finset.mem_sdiff.mpr ⟨he₂_inc.2, he₂_notF2⟩,
      he₁₂, hep₁, hep₂⟩
  exact ⟨{
    F := F
    F2 := F2
    C := C
    z := z
    x := fun i => (hxy_ex i).choose
    y := fun i => (hxy_ex i).choose_spec.choose
    ex := fun i => (hxy_ex i).choose_spec.choose_spec.choose
    ey := fun i => (hxy_ex i).choose_spec.choose_spec.choose_spec.choose
    hF := hF
    hF2_sub := hF2_sub
    hC_mem := hC_mem
    hC_odd := hC_odd
    hC_inj := hC_inj
    hz_mem := hz_mem
    hx_mem := fun i => (hxy_ex i).choose_spec.choose_spec.choose_spec.choose_spec.1
    hy_mem := fun i => (hxy_ex i).choose_spec.choose_spec.choose_spec.choose_spec.2.1
    hzx_ne := fun i => (hxy_ex i).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
    hzy_ne := fun i => (hxy_ex i).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
    hxy_ne := fun i => (hxy_ex i).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1
    hex_F := fun i => (hxy_ex i).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
    hey_F := fun i => (hxy_ex i).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
    hexy_ne := fun i => (hxy_ex i).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1
    hex_ep := fun i =>
      (hxy_ex i).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.1
    hey_ep := fun i =>
      (hxy_ex i).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2
    hF2_deg_out := hF2_deg_out
    hF2_deg_z := hF2_deg_z
  }⟩

end TruthMines.TutteFiveFlowConjecture
