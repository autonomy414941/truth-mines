/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.PairPartition
public import TruthMines.Core.Probability.FreeProbability.KrewerasConnectivity
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Pairing graphs, cyclic trace identifications, and noncrossing equality

The vertices are the actual cycles of the trace/pairing permutation. The edge count is the number of pairs. The extremal case is characterized exactly by noncrossing pairings, using the genuine Kreweras complement and a bridge argument.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators
namespace TruthMines.Core.Probability.GaussianWick
open Equiv
variable {α : Type*} [LinearOrder α] [Fintype α]
abbrev FullPairing (α : Type*) [LinearOrder α] [Fintype α] :=
  PairPartition (univ : Finset α)

def partner (P : FullPairing α) (a : α) : α := (pairPartner P a (mem_univ a)).val

theorem partner_ne (P : FullPairing α) (a : α) : partner P a≠a :=
  (mem_erase.mp (pairPartner P a (mem_univ a)).property).1

theorem pair_part (P : FullPairing α) (a : α) : P.val.part a={a,partner P a} :=
  pairPartner_spec P a (mem_univ a)

theorem partner_samePart (P : FullPairing α) (a : α) :
    P.val.part (partner P a)=P.val.part a := by
  apply P.val.part_eq_of_mem (P.val.part_mem.mpr (mem_univ a))
  rw [pair_part]
  simp

theorem partner_involutive (P : FullPairing α) : Function.Involutive (partner P) := by
  intro a
  have h : a∈univ.erase (partner P a) ∧ P.val.part (partner P a)={partner P a,a} := by
    refine ⟨mem_erase.mpr ⟨(partner_ne P a).symm,mem_univ _⟩,?_⟩
    rw [partner_samePart,pair_part,pair_comm]
  exact ((partner_exists P (mem_univ (partner P a))).choose_spec.2 a h).symm

def pairingPerm (P : FullPairing α) : Equiv.Perm α :=
  (partner_involutive P).toPerm _

theorem pairingPerm_apply (P : FullPairing α) (a : α) : pairingPerm P a=partner P a := rfl

theorem pairingPerm_sq (P : FullPairing α) (a : α) :
    pairingPerm P (pairingPerm P a)=a := partner_involutive P a

theorem pair_count (P : FullPairing α) :
    2*P.val.parts.card=Fintype.card α := by
  have h:=P.val.sum_card_parts
  rw [show (∑ B∈P.val.parts,B.card)=∑ _∈P.val.parts,(2:ℕ) from sum_congr rfl P.property,
    sum_const,Nat.nsmul_eq_mul,card_univ] at h
  omega

theorem samePart_iff_pairingPerm (P : FullPairing α) (i j : α) :
    P.val.part i=P.val.part j ↔ j=i ∨ j=pairingPerm P i := by
  rw [← Finpartition.mem_part_iff_part_eq_part _ (mem_univ _) (mem_univ _),pair_part]
  simp only [mem_insert,mem_singleton,pairingPerm_apply]
  constructor
  · rintro (h|h)
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h,partner_involutive])
  · rintro (h|h)
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h,partner_involutive])

abbrev PairCycleVertex (P : FullPairing α) (γ : Equiv.Perm α) :=
  Quotient (Equiv.Perm.SameCycle.setoid (γ*pairingPerm P))

def cycleVertex (P : FullPairing α) (γ : Equiv.Perm α) (i : α) : PairCycleVertex P γ :=
  Quotient.mk _ i

theorem cycleVertex_step (P : FullPairing α) (γ : Equiv.Perm α) (i : α) :
    cycleVertex P γ (γ i)=cycleVertex P γ (pairingPerm P i) := by
  apply Quotient.sound
  change (γ*pairingPerm P).SameCycle (γ i) (pairingPerm P i)
  refine ⟨-1,?_⟩
  apply (γ*pairingPerm P).injective
  simp [Equiv.Perm.mul_apply,pairingPerm_sq]

def pairingEdge (P : FullPairing α) (γ : Equiv.Perm α) (i : α) : Sym2 (PairCycleVertex P γ) :=
  s(cycleVertex P γ i,cycleVertex P γ (pairingPerm P i))

theorem pairingEdge_partner (P : FullPairing α) (γ : Equiv.Perm α) (i : α) :
    pairingEdge P γ (pairingPerm P i)=pairingEdge P γ i := by
  unfold pairingEdge
  rw [pairingPerm_sq,Sym2.eq_swap]

def blockEdge (P : FullPairing α) (γ : Equiv.Perm α) (B : P.val.parts) : Sym2 (PairCycleVertex P γ) :=
  pairingEdge P γ (B.val.min' (P.val.nonempty_of_mem_parts B.property))

theorem edge_eq_blockEdge (P : FullPairing α) (γ : Equiv.Perm α) (i : α) :
    pairingEdge P γ i=blockEdge P γ ⟨P.val.part i,P.val.part_mem.mpr (mem_univ _)⟩ := by
  unfold blockEdge
  let m := (P.val.part i).min' (P.val.nonempty_of_mem_parts (P.val.part_mem.mpr (mem_univ i)))
  change pairingEdge P γ i=pairingEdge P γ m
  have hm : m∈P.val.part i := min'_mem _ _
  rw [pair_part] at hm
  rcases mem_insert.mp hm with h|h
  · rw [h]
  · rw [mem_singleton] at h
    rw [h,← pairingPerm_apply,pairingEdge_partner]

def pairingGraph (P : FullPairing α) (γ : Equiv.Perm α) : SimpleGraph (PairCycleVertex P γ) :=
  SimpleGraph.fromEdgeSet (Set.range (blockEdge P γ))

theorem pairingGraph_step (P : FullPairing α) (γ : Equiv.Perm α) (i : α) :
    (pairingGraph P γ).Reachable (cycleVertex P γ i) (cycleVertex P γ (γ i)) := by
  by_cases h : cycleVertex P γ i=cycleVertex P γ (γ i)
  · rw [h]
  · apply SimpleGraph.Adj.reachable
    apply (SimpleGraph.fromEdgeSet_adj (s:=Set.range (blockEdge P γ))).mpr
    refine ⟨?_,h⟩
    rw [cycleVertex_step]
    exact ⟨⟨P.val.part i,P.val.part_mem.mpr (mem_univ _)⟩,(edge_eq_blockEdge P γ i).symm⟩

theorem cycleVertices_card_bound (P : FullPairing α) (γ : Equiv.Perm α)
    (hc : (pairingGraph P γ).Connected) :
    Nat.card (PairCycleVertex P γ)≤P.val.parts.card+1 := by
  classical
  letI : Fintype (PairCycleVertex P γ) := Fintype.ofFinite _
  letI : Fintype (pairingGraph P γ).edgeSet := Fintype.ofFinite _
  have h := hc.card_vert_le_card_edgeSet_add_one
  have he : Fintype.card (pairingGraph P γ).edgeSet≤P.val.parts.card := by
    have hs : (pairingGraph P γ).edgeSet ⊆ Set.range (blockEdge P γ) := by
      simp [pairingGraph,SimpleGraph.edgeSet_fromEdgeSet]
    exact (Fintype.card_le_of_injective _ (Set.inclusion_injective hs)).trans
      (by simpa using Fintype.card_range_le (blockEdge P γ))
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at h
  rw [Nat.card_eq_fintype_card]
  omega

end TruthMines.Core.Probability.GaussianWick

namespace TruthMines.Core.Probability.GaussianWick
open Equiv
variable {α : Type*} [LinearOrder α] [Fintype α]

theorem pairingGraph_reachable_of_sameCycle (P : FullPairing α) (γ : Equiv.Perm α) {i j : α}
    (h : γ.SameCycle i j) :
    (pairingGraph P γ).Reachable (cycleVertex P γ i) (cycleVertex P γ j) := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact ih.trans (pairingGraph_step P γ _)

theorem pairingGraph_connected_of_cycle (P : FullPairing α) (γ : Equiv.Perm α)
    (hne : Nonempty α) (h : ∀ i j : α,γ.SameCycle i j) : (pairingGraph P γ).Connected := by
  obtain ⟨i⟩ := hne
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨cycleVertex P γ i,?_⟩
  intro v
  induction v using Quotient.inductionOn with
  | h j => exact pairingGraph_reachable_of_sameCycle P γ (h i j)

theorem pairingGraph_edge_subset (P : FullPairing α) (γ : Equiv.Perm α) :
    (pairingGraph P γ).edgeSet ⊆ Set.range (blockEdge P γ) := by
  simp [pairingGraph,SimpleGraph.edgeSet_fromEdgeSet]

theorem pairingGraph_tree_of_max (P : FullPairing α) (γ : Equiv.Perm α)
    (hc : (pairingGraph P γ).Connected)
    (hmax : Nat.card (PairCycleVertex P γ)=P.val.parts.card+1) :
    (pairingGraph P γ).IsTree ∧ Function.Injective (blockEdge P γ) ∧
      ∀ B : P.val.parts,blockEdge P γ B∈(pairingGraph P γ).edgeSet := by
  classical
  letI : Fintype (pairingGraph P γ).edgeSet := Fintype.ofFinite _
  let f : (pairingGraph P γ).edgeSet → P.val.parts :=
    fun e=>(pairingGraph_edge_subset P γ e.property).choose
  have hf (e : (pairingGraph P γ).edgeSet) : blockEdge P γ (f e)=e.val :=
    (pairingGraph_edge_subset P γ e.property).choose_spec
  have hi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    rw [← hf a,hab,hf b]
  have hle := Fintype.card_le_of_injective f hi
  have hc' := hc.card_vert_le_card_edgeSet_add_one
  rw [hmax,Nat.card_eq_fintype_card] at hc'
  have hcard : Fintype.card (pairingGraph P γ).edgeSet=Fintype.card P.val.parts := by
    simp only [Fintype.card_coe] at hle ⊢
    omega
  have hs := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hcard⟩
  refine ⟨SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hc,?_⟩,?_,?_⟩
  · rw [hmax,Nat.card_eq_fintype_card,hcard,Fintype.card_coe]
  · intro a b hab
    obtain ⟨ea,rfl⟩ := hs.surjective a
    obtain ⟨eb,rfl⟩ := hs.surjective b
    congr 1
    apply Subtype.ext
    rwa [hf,hf] at hab
  · intro B
    obtain ⟨e,rfl⟩ := hs.surjective B
    exact hf e ▸ e.property

theorem pairingGraph_step_avoid (P : FullPairing α) (γ : Equiv.Perm α) (i : α)
    (e : Sym2 (PairCycleVertex P γ)) (hne : pairingEdge P γ i≠e) :
    ((pairingGraph P γ).deleteEdges {e}).Reachable (cycleVertex P γ i) (cycleVertex P γ (γ i)) := by
  by_cases h : cycleVertex P γ i=cycleVertex P γ (γ i)
  · rw [h]
  · apply SimpleGraph.Adj.reachable
    apply SimpleGraph.deleteEdges_adj.mpr
    constructor
    · apply (SimpleGraph.fromEdgeSet_adj (s:=Set.range (blockEdge P γ))).mpr
      refine ⟨?_,h⟩
      rw [cycleVertex_step]
      exact ⟨⟨P.val.part i,P.val.part_mem.mpr (mem_univ _)⟩,(edge_eq_blockEdge P γ i).symm⟩
    · rw [cycleVertex_step]
      exact fun he=>hne (Set.mem_singleton_iff.mp he)

theorem pairingEdge_ne_of_part_ne (P : FullPairing α) (γ : Equiv.Perm α)
    (hinj : Function.Injective (blockEdge P γ)) {i j : α}
    (h : P.val.part i≠P.val.part j) : pairingEdge P γ i≠pairingEdge P γ j := by
  intro he
  rw [edge_eq_blockEdge,edge_eq_blockEdge] at he
  exact h (congrArg Subtype.val (hinj he))

theorem pairingEdge_bridge (P : FullPairing α) (γ : Equiv.Perm α)
    (hc : (pairingGraph P γ).Connected)
    (hmax : Nat.card (PairCycleVertex P γ)=P.val.parts.card+1) (i : α) :
    ¬((pairingGraph P γ).deleteEdges {pairingEdge P γ i}).Reachable
      (cycleVertex P γ i) (cycleVertex P γ (pairingPerm P i)) := by
  obtain ⟨ht,_,hall⟩ := pairingGraph_tree_of_max P γ hc hmax
  apply SimpleGraph.isBridge_iff.mp
  apply (SimpleGraph.isAcyclic_iff_forall_isBridge.mp ht.isAcyclic)
  change pairingEdge P γ i∈(pairingGraph P γ).edgeSet
  rw [edge_eq_blockEdge]
  exact hall _

end TruthMines.Core.Probability.GaussianWick

namespace TruthMines.Core.Probability.GaussianWick
open Equiv TruthMines.Core.Probability.FreeProbability

theorem gap_before_rotate {n : ℕ} (i a c : Fin n) (hac : a<c) :
    (a ≤ i ∧ i < c) ↔ (a < finRotate n i ∧ finRotate n i ≤ c) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [Fin.le_def,Fin.lt_def,Fin.lt_def,Fin.le_def,coe_finRotate]
    by_cases h : i=Fin.last n
    · simp [h]; omega
    · simp only [h,ite_false]
      omega

theorem pairing_rotate_connected {n : ℕ} (P : FullPairing (Fin n)) (hn : 0<n) :
    (pairingGraph P (finRotate n)).Connected := by
  have hn2 : 2≤n := by have h:=pair_count P; simp at h; omega
  apply pairingGraph_connected_of_cycle P (finRotate n) ⟨⟨0,hn⟩⟩
  intro i j
  have H (k : Fin n) : finRotate n k≠k := by
    have hh : k∈(finRotate n).support := by rw [support_finRotate_of_le hn2]; exact mem_univ _
    exact Equiv.Perm.mem_support.mp hh
  exact (isCycle_finRotate_of_le hn2).sameCycle (H i) (H j)

theorem nc_gap_rotation {n : ℕ} (P : FullPairing (Fin n)) (hNC : IsNoncrossing P.val) (i : Fin n) :
    gapSignature P.val i=gapSignature P.val (pairingPerm P (finRotate n i)) := by
  classical
  funext ac
  rcases ac with ⟨a,c⟩
  apply propext
  by_cases hact : a∈(univ : Finset (Fin n)) ∧ c∈univ ∧ a<c ∧ P.val.part a=P.val.part c
  · simp only [gapSignature,hact,true_and]
    obtain ⟨ha,hc,hac,hacP⟩ := hact
    rw [gap_before_rotate i a c hac]
    let j := finRotate n i
    change (a < j ∧ j ≤ c) ↔ (a ≤ pairingPerm P j ∧ pairingPerm P j < c)
    have hca : c=pairingPerm P a := ((samePart_iff_pairingPerm P a c).mp hacP).resolve_left (ne_of_gt hac)
    by_cases hsame : P.val.part a=P.val.part j
    · rcases (samePart_iff_pairingPerm P a j).mp hsame with hj|hj
      · rw [hj,← hca]
        simp
      · rw [hj,pairingPerm_sq,← hca]
        simp [hac]
    · have hneqJ : j≠a ∧ j≠c := ⟨fun h=>hsame (h ▸ rfl),fun h=>hsame (h ▸ hacP)⟩
      have hjp : P.val.part j=P.val.part (pairingPerm P j) := (partner_samePart P j).symm
      have hneqP : pairingPerm P j≠a ∧ pairingPerm P j≠c := by
        constructor
        · intro h; apply hsame; rw [h] at hjp; exact hjp.symm
        · intro h; apply hsame; rw [h] at hjp; exact hacP.trans hjp.symm
      constructor
      · rintro ⟨haj,hjc⟩
        obtain ⟨h₁,h₂⟩ := nc_interval_const P.val hNC ha hc (mem_univ j)
          (mem_univ (pairingPerm P j)) hac hacP hjp hsame ⟨haj,lt_of_le_of_ne hjc hneqJ.2⟩
        exact ⟨h₁.le,h₂⟩
      · rintro ⟨hap,hpc⟩
        have hne : P.val.part a≠P.val.part (pairingPerm P j) := fun h=>hsame (h.trans hjp.symm)
        obtain ⟨h₁,h₂⟩ := nc_interval_const P.val hNC ha hc (mem_univ (pairingPerm P j))
          (mem_univ j) hac hacP hjp.symm hne ⟨lt_of_le_of_ne hap hneqP.1.symm,hpc⟩
        exact ⟨h₁,h₂.le⟩
  · simp only [gapSignature,hact,false_and]

theorem nc_cycle_card_lower {n : ℕ} (P : FullPairing (Fin n)) (hNC : IsNoncrossing P.val) (hn : 0<n) :
    P.val.parts.card+1≤Nat.card (PairCycleVertex P (finRotate n)) := by
  classical
  let K := gapComplement P.val
  let f : Fin n→K.parts := fun i=>⟨K.part (pairingPerm P i),K.part_mem.mpr (mem_univ _)⟩
  have hfstep (i : Fin n) : f ((finRotate n*pairingPerm P) i)=f i := by
    apply Subtype.ext
    apply (gapComplement_part_eq P.val (mem_univ _) (mem_univ _)).mpr
    exact (nc_gap_rotation P hNC (pairingPerm P i)).symm
  let F : PairCycleVertex P (finRotate n)→K.parts :=
    Quotient.lift f (by
      intro i j h
      change (finRotate n*pairingPerm P).SameCycle i j at h
      obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
      clear h
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,hfstep,ih])
  have hsurj : Function.Surjective F := by
    intro B
    obtain ⟨j,hj⟩ := K.nonempty_of_mem_parts B.property
    refine ⟨cycleVertex P (finRotate n) (pairingPerm P j),?_⟩
    apply Subtype.ext
    change K.part (pairingPerm P (pairingPerm P j))=B.val
    rw [pairingPerm_sq]
    exact K.part_eq_of_mem B.property hj
  have hc := Nat.card_le_card_of_surjective F hsurj
  have hK := kreweras_card_sum (⟨P.val,hNC⟩ : NCPartition (univ : Finset (Fin n))) (univ_nonempty_iff.mpr ⟨⟨0,hn⟩⟩)
  change P.val.parts.card+K.parts.card=(univ : Finset (Fin n)).card+1 at hK
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at hc
  have hp:=pair_count P
  simp at hK hp
  omega

end TruthMines.Core.Probability.GaussianWick

namespace TruthMines.Core.Probability.GaussianWick
open Equiv TruthMines.Core.Probability.FreeProbability

private theorem forwardReach {n : ℕ} {V : Type*} (G : SimpleGraph V) (q : Fin n→V)
    (a b : Fin n) (hab : a≤b)
    (hstep : ∀ i : Fin n,a ≤ i → i < b → G.Reachable (q i) (q (finRotate n i))) :
    G.Reachable (q a) (q b) := by
  induction hb : b.val using Nat.strong_induction_on generalizing b with
  | h k ih =>
    by_cases e : a=b
    · rw [e]
    have hlt : a<b := lt_of_le_of_ne hab e
    let p : Fin n := ⟨b.val-1,by omega⟩
    have hap : a≤p := by change a.val≤b.val-1; omega
    have hpb : p<b := by change b.val-1<b.val; omega
    have hpval : p.val<k := by omega
    have he : finRotate n p=b := by
      cases n with
      | zero => exact b.elim0
      | succ n =>
        apply Fin.ext
        rw [coe_finRotate_of_ne_last]
        · change b.val-1+1=b.val; omega
        · intro h
          have := congrArg Fin.val h
          simp [p] at this
          omega
    have hp := ih p.val hpval p hap (fun i hai hip=>hstep i hai (hip.trans hpb)) rfl
    exact hp.trans (he ▸ hstep p hap hpb)

theorem maximal_cycle_card_nc {n : ℕ} (P : FullPairing (Fin n)) (hn : 0<n)
    (hmax : Nat.card (PairCycleVertex P (finRotate n))=P.val.parts.card+1) : IsNoncrossing P.val := by
  classical
  intro a b c d _ _ _ _ hab hbc hcd hac hbd
  have hc : pairingPerm P a=c := ((samePart_iff_pairingPerm P a c).mp hac).resolve_left
    (ne_of_gt (hab.trans hbc)) |>.symm
  have hd : pairingPerm P b=d := ((samePart_iff_pairingPerm P b d).mp hbd).resolve_left
    (ne_of_gt (hbc.trans hcd)) |>.symm
  have hneq : P.val.part a≠P.val.part b := by
    intro h
    rcases (samePart_iff_pairingPerm P a b).mp h with h|h
    · exact (ne_of_gt hab) h
    · rw [hc] at h
      exact (ne_of_lt hbc) h
  exfalso
  let γ := finRotate n
  let q := cycleVertex P γ
  let e := pairingEdge P γ a
  let G := (pairingGraph P γ).deleteEdges {e}
  have hG := pairing_rotate_connected P hn
  obtain ⟨_,hi,_⟩ := pairingGraph_tree_of_max P γ hG hmax
  have hstep (i : Fin n) (hia : i≠a) (hic : i≠c) :
      G.Reachable (q i) (q (γ i)) := by
    apply pairingGraph_step_avoid
    apply pairingEdge_ne_of_part_ne P γ hi
    intro h
    rcases (samePart_iff_pairingPerm P a i).mp h.symm with h|h
    · exact hia h
    · exact hic (h.trans hc)
  have hbcPath : G.Reachable (q b) (q c) :=
    forwardReach G q b c hbc.le (fun i hbi hic=>hstep i
      (ne_of_gt (hab.trans_le hbi)) (ne_of_lt hic))
  have hbdPath : G.Reachable (q b) (q d) := by
    have he := cycleVertex_step P γ b
    rw [hd] at he
    change q (γ b)=q d at he
    rw [← he]
    exact hstep b (ne_of_gt hab) (ne_of_lt hbc)
  have hdaPath : G.Reachable (q d) (q a) := by
    cases n with
    | zero => exact a.elim0
    | succ n =>
      have h₁ : G.Reachable (q d) (q (Fin.last n)) :=
        forwardReach G q d (Fin.last n) (Fin.le_last _) (fun i hdi _=>
          hstep i (ne_of_gt ((hab.trans hbc).trans hcd |>.trans_le hdi)) (ne_of_gt (hcd.trans_le hdi)))
      have h₂ : G.Reachable (q (Fin.last n)) (q (0 : Fin (n+1))) := by
        have hlast := hstep (Fin.last n)
          (ne_of_gt (((hab.trans hbc).trans hcd).trans_le (Fin.le_last d)))
          (ne_of_gt (hcd.trans_le (Fin.le_last d)))
        change G.Reachable (q (Fin.last n)) (q (finRotate (n+1) (Fin.last n))) at hlast
        rwa [finRotate_last] at hlast
      have h₃ : G.Reachable (q (0 : Fin (n+1))) (q a) :=
        forwardReach G q 0 a (Fin.zero_le _) (fun i _ hia=>
          hstep i (ne_of_lt hia) (ne_of_lt (hia.trans (hab.trans hbc))))
      exact h₁.trans (h₂.trans h₃)
  have hbridge := pairingEdge_bridge P γ hG hmax a
  rw [hc] at hbridge
  exact hbridge (hdaPath.symm.trans (hbdPath.symm.trans hbcPath))

theorem cycle_card_eq_iff_nc {n : ℕ} (P : FullPairing (Fin n)) (hn : 0<n) :
    Nat.card (PairCycleVertex P (finRotate n))=P.val.parts.card+1 ↔ IsNoncrossing P.val := by
  refine ⟨maximal_cycle_card_nc P hn,?_⟩
  intro h
  exact le_antisymm (cycleVertices_card_bound P _ (pairing_rotate_connected P hn)) (nc_cycle_card_lower P h hn)

end TruthMines.Core.Probability.GaussianWick
