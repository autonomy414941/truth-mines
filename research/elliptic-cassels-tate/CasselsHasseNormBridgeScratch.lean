import TruthMines.Core.NumberTheory.Arith.CFT.Lower
import TruthMines.Core.NumberTheory.Arith.Prime.Chebotarev
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import TruthMines.Core.NumberTheory.Arith.Adele.Global
import TruthMines.Core.NumberTheory.Arith.Place.Unramified
import TruthMines.Core.NumberTheory.Arith.CFT.LocalIndex
import TruthMines.Core.NumberTheory.Arith.Herbrand

set_option autoImplicit false

noncomputable section

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT
open Place Filter Subgroup
open scoped Classical BigOperators

namespace CasselsHasseNormScratch

theorem preimage_eq_of_indices {U P : Type} [CommGroup U] [CommGroup P]
    (j : U →* P) (V : Subgroup P) (N : Subgroup U) (n : ℕ)
    (hn : n ≠ 0) (hV : V.index ≠ 0)
    (hN : N ≤ V.comap j) (hS : N.index * n = V.index)
    (hglobal : (V ⊔ j.range).index = n) :
    V.comap j = N := by
  have hmul := Subgroup.relIndex_mul_index (show V ≤ V ⊔ j.range from le_sup_left)
  rw [Subgroup.relIndex_sup_left,hglobal,← hS] at hmul
  have heq : V.relIndex j.range = N.index := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn) hmul
  have hpre : (V.comap j).index = N.index := (Subgroup.index_comap V j).trans heq
  have hi : N.index ≠ 0 := fun h0 => hV (by rw [← hS,h0,zero_mul])
  have hrel := Subgroup.relIndex_mul_index hN
  rw [hpre] at hrel
  have h1 : N.relIndex (V.comap j) = 1 :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi) (hrel.trans (one_mul _).symm)
  exact le_antisymm (Subgroup.relIndex_eq_one.mp h1) hN

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]

local notation "i" => algebraMap K L

theorem cyclic_norm_index :
    ((Idele.diag (K := K)).range ⊔ (Idele.normMap (algebraMap K L)).range).index =
      Module.finrank K L := by
  let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have hb := NormBound.assemblyStep K L
  obtain ⟨hn,hd⟩ := hb.index
  exact (UpperNorm.assemblyStep K L hb.isOpen).antisymm
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)

/-- S-unit form of the cyclic Hasse norm criterion, with actual completion
norms at all places. The class-group clearing conditions on S are removed
in the classical statement below. -/
theorem sUnit_of_local_norms {s : Set Nat.Primes} (hs : s.Finite)
    (hc : Idele.Clears K s) (hl : Idele.Clears L s)
    (he : ∀ w : FinPlace L, w.resPrime ∉ s → w.relE (algebraMap K L) = 1)
    (a : SUnits K s)
    (ha : ∀ v w (h : (w : Place L).comap (algebraMap K L) = v),
      Idele.diag a.val v ∈ (Place.normMap h).range) :
    a ∈ (SUnits.norm (K := K) (L := L) (S := s)).range := by
  let z (v : Place K) : Above i v := Classical.ofNonempty
  let N := (Idele.normMap i).range
  let U (v : Place K) : Subgroup v.Completionˣ := (Place.normMap (z v).prop).range
  have hN (x : Idele K) : x ∈ N ↔ ∀ v, x v ∈ U v := by
    constructor
    · intro hx v
      exact (mem_norm_id x).1 hx v (z v).val (z v).prop
    · intro hx
      apply (mem_norm_id x).2
      intro v w hw
      rw [Place.range_normMap_eq hw (z v).prop]
      exact hx v
  have hUnram (v : Place K) (hv : v ∉ places K s) : v.subgroup ≤ U v := by
    cases v with
    | inf v => exact (hv (inf_mem_places v)).elim
    | fin v =>
      obtain ⟨w,hw⟩ := FinPlace.comap_surjective i v
      have hws : w.resPrime ∉ s := by
        rw [← FinPlace.resPrime_comap i w,hw]
        exact fun h => hv ((fin_mem_places v).2 h)
      have hwU := he w hws
      let := FinPlace.isCyclic_stabilizer hwU
      intro x hx
      change x ∈ (Place.normMap (z (Place.fin v)).prop).range
      rw [Place.range_normMap_eq (z (Place.fin v)).prop (FinPlace.over hw)]
      apply (norm_iff_unram_of_isCyclic (FinPlace.over hw) hwU x).2
      rw [Idele.mem_subgroup_ord.mpr hx]
      exact dvd_zero _
  let H := N ⊓ Idele.restricted K s
  have hTail : Idele.tail (places K s) ≤ H := by
    intro x hx
    refine ⟨(hN x).2 ?_,(Idele.mem_tail.mp hx).1⟩
    intro v
    by_cases hv : v ∈ places K s
    · rw [(Idele.mem_tail_iff.mp hx).2 v hv]
      exact (U v).one_mem
    · exact hUnram v hv ((Idele.mem_tail_iff.mp hx).1 v)
  have hSplit : N ⊔ Idele.diag.range = H ⊔ Idele.diag.range := by
    apply le_antisymm (sup_le ?_ le_sup_right) (sup_le_sup inf_le_left le_rfl)
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,α,rfl⟩ := hl.factor x
    rw [map_mul]
    have hyr : Idele.normMap i y ∈ H :=
      ⟨⟨y,rfl⟩,Idele.normMap_mem_restricted i hy⟩
    have hα : Idele.normMap i (Idele.diag α) ∈ Idele.diag.range :=
      ⟨Units.map (Algebra.norm K) α,(Idele.normMap_diag K α).symm⟩
    exact mul_mem (mem_sup_left hyr) (mem_sup_right hα)
  let S := places K s
  let hS : S.Finite := places_finite hs
  let : Fintype S := hS.fintype
  let V := Subgroup.pi Set.univ (fun v : S => U v.val)
  let B := (Idele.block S).comp (Idele.diag (K := K))
  let j := B.comp (SUnits K s).subtype
  let M := (SUnits.norm (K := K) (L := L) (S := s)).range
  have hV : H.comap (Idele.packs S hS) = V := by
    ext x
    change (Idele.packs S hS x ∈ N ∧ Idele.packs S hS x ∈ Idele.restricted K s) ↔
      ∀ v : S, v ∈ Set.univ → x v ∈ U v.val
    constructor
    · intro hx v _
      have h := (hN _).1 hx.1 v.val
      rwa [Idele.packs_of_mem hS x v.prop] at h
    · intro hx
      refine ⟨(hN _).2 ?_,Idele.packs_mem_level hS x⟩
      intro v
      by_cases hv : v ∈ S
      · rw [Idele.packs_of_mem hS x hv]
        exact hx ⟨v,hv⟩ (Set.mem_univ _)
      · rw [Idele.packs_of_notMem hS x hv]
        exact (U v).one_mem
  have hj : j.range = (SUnits K s).map B := by
    simp only [j,MonoidHom.range_comp, Subgroup.range_subtype]
  have hglobal : (V ⊔ j.range).index = Module.finrank K L := by
    have heq := hc.ray_index hs hTail (show H ≤ Idele.restricted K s from inf_le_right)
    rw [hV,← hj] at heq
    rw [← heq,← hSplit,sup_comm]
    exact cyclic_norm_index (K := K) (L := L)
  have hloc : V.index = ∏ v : S, (z v.val).val.relDeg i := by
    rw [index_pi_dep]
    apply Finset.prod_congr rfl
    intro v _
    exact (NormBound.assemblyStep K L).localIndex _ _ (z v.val).prop
  have hV0 : V.index ≠ 0 := by
    rw [hloc]
    exact Finset.prod_ne_zero_iff.2 (fun v _ => (Place.relDeg_pos i (z v.val).val).ne')
  have hSindex : M.index * Module.finrank K L = V.index :=
    (index_sunits hs hc he (fun v : S => z v.val)).trans hloc.symm
  have hIncl : M ≤ V.comap j := by
    rintro _ ⟨b,rfl⟩ v _
    have hb : Idele.diag (Units.map (Algebra.norm K) b.val) ∈ N :=
      ⟨Idele.diag b.val,Idele.normMap_diag K b.val⟩
    exact (hN _).1 hb v.val
  have hEq := preimage_eq_of_indices j V M (Module.finrank K L)
    Module.finrank_pos.ne' hV0 hIncl hSindex hglobal
  change a ∈ M
  rw [← hEq]
  intro v _
  exact ha v.val (z v.val).val (z v.val).prop

/-- Hasse's norm theorem for any cyclic extension of number fields, using
the actual residue-indexed completions and norm maps on units. -/
theorem cyclic_hasse_norm (a : Kˣ) :
    a ∈ (Units.map (Algebra.norm K) : Lˣ →* Kˣ).range ↔
      ∀ v w (h : (w : Place L).comap (algebraMap K L) = v),
        Idele.diag a v ∈ (Place.normMap h).range := by
  constructor
  · rintro ⟨b,rfl⟩
    exact (mem_norm_id _).1 ⟨Idele.diag b,Idele.normMap_diag K b⟩
  · intro ha
    obtain ⟨sK,hsK,hK⟩ := Idele.exists_clears K
    obtain ⟨sL,hsL,hL⟩ := Idele.exists_clears L
    let R : Set (FinPlace L) := {w | w.relE i ≠ 1}
    have hR : R.Finite := eventually_cofinite.1 (FinPlace.eventually_relE i)
    let A : Set (FinPlace K) := {v | v.abv a.val ≠ 1}
    have hA : A.Finite := eventually_cofinite.1 (Place.eventually_iff_fin.1 (Place.eventually_one a.ne_zero))
    let s := ((sK ∪ sL) ∪ FinPlace.resPrime '' R) ∪ FinPlace.resPrime '' A
    have hs : s.Finite := ((hsK.union hsL).union (hR.image _)).union (hA.image _)
    have haS : a ∈ SUnits K s := by
      intro v hv
      by_contra hv'
      exact hv (Or.inr ⟨v,hv',rfl⟩)
    have hEs (w : FinPlace L) (hw : w.resPrime ∉ s) : w.relE i = 1 := by
      by_contra hw'
      exact hw (Or.inl (Or.inr ⟨w,hw',rfl⟩))
    have h := sUnit_of_local_norms hs (hK.mono (fun _ hx => Or.inl (Or.inl (Or.inl hx))))
      (hL.mono (fun _ hx => Or.inl (Or.inl (Or.inr hx)))) hEs ⟨a,haS⟩ ha
    obtain ⟨b,hb⟩ := h
    exact ⟨b.val,congrArg Subtype.val hb⟩

omit [IsCyclic Gal(L/K)] in
/-- A principal Galois norm of an idèle descends as a principal norm.
This comparison does not use Hasse's norm theorem. -/
theorem principal_galois_norm_descends (y : Idele L)
    (h : (∏ g : Gal(L/K), g • y) ∈ (Idele.diag (K := L)).range) :
    ∃ a : Kˣ, Idele.normMap (algebraMap K L) y = Idele.diag a := by
  obtain ⟨b,hb⟩ := h
  have hb' : Idele.map i (Idele.normMap i y) = Idele.diag b :=
    (Idele.map_normMap K y).trans hb.symm
  have hbfix : b ∈ (MAction.field K L).fixed := by
    intro g
    apply Idele.diag_injective
    change Idele.diag (g • b) = Idele.diag b
    rw [← Idele.smul_diag,← hb',Idele.smul_map]
  rw [MAction.field_fixed] at hbfix
  obtain ⟨a,ha⟩ := hbfix
  refine ⟨a,Idele.map_injective i ?_⟩
  rw [hb',Idele.map_diag,ha]

/-- Every norm-one class in the actual cyclic idèle class quotient has a
norm-one idèle representative, with an explicit principal adjustment. -/
theorem norm_one_idele_lift (y : Idele L)
    (h : (∏ g : Gal(L/K), g • y) ∈ (Idele.diag (K := L)).range) :
    ∃ b : Lˣ, ∏ g : Gal(L/K), g • (y / Idele.diag b) = 1 := by
  obtain ⟨a,ha⟩ := principal_galois_norm_descends (K := K) y h
  obtain ⟨b,hb⟩ := (cyclic_hasse_norm (L := L) a).2
    ((mem_norm_id (L := L) (Idele.diag a)).1 ⟨y,ha⟩)
  refine ⟨b,?_⟩
  have hNorm : Idele.normMap i (y / Idele.diag b) = 1 := by
    rw [map_div,Idele.normMap_diag,ha,hb,div_self']
  rw [← Idele.map_normMap K (y / Idele.diag b),hNorm,map_one]

#print axioms cyclic_hasse_norm
#print axioms norm_one_idele_lift

end CasselsHasseNormScratch
