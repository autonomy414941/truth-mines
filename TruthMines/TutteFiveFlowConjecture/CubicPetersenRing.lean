import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import TruthMines.TutteFiveFlowConjecture.SubdividedPetersenGraph

/-!
# Connected Bridgeless `3`-Regular Cubic Petersen-Ring Family (`r_f = m + 1`)

Constructs an explicit infinite family `cubicPetersenRing m` (`m : ℕ`) of **connected, bridgeless,
loopless `3`-regular (cubic)** multigraphs on `10 * (m + 1)` vertices and `15 * (m + 1)` edges
(**with zero degree-`2` subdivisions**) by linking `m + 1` copies of `petersenGraph` into a cyclic
ring along edge `7 : (i, 9) → (i + 1, 6)`:

- `isLooplessCubic_cubicPetersenRing`: `cubicPetersenRing m` is loopless and strictly `3`-regular.
- `isConnected_cubicPetersenRing` & `isBridgeless_cubicPetersenRing`: `cubicPetersenRing m` is
  connected and bridgeless (`IsBridgeless`).
- `isIntFourFlow_blockProj_cubicPetersenRing`: by `2`-cut flow conservation across each block
  `{i} × Fin 10` (`f (i - 1, 7) = f (i, 7)`), restricting *any* integer `4`-flow `f` on
  `cubicPetersenRing m` to block `i` yields a valid integer `4`-flow `fun e => f (i, e)` on
  `petersenGraph`.
- `flowResistance_cubicPetersenRing_eq`: `flowResistance (cubicPetersenRing m) = m + 1` for every
  `m : ℕ` (`r_f = 3` at `m = 2`, and `r_f → ∞` as `m → ∞` without any degree-`2` vertices), and
  every minimal `4`-flow (`|Z(f)| = m + 1`) restricts to a `1`-zero `4`-flow on each block `i`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- Cyclic `3`-regular ring of `m + 1` Petersen blocks on `ZMod (m + 1) × Fin 10`, obtained by
rerouting inner edge `7` from `(i, 9) → (i, 6)` to `(i, 9) → (i + 1, 6)`. -/
def cubicPetersenRing (m : ℕ) :
    OrientedGraph (ZMod (m + 1) × Fin 10) (ZMod (m + 1) × Fin 15) where
  src p := (p.1, petersenSrc p.2)
  dst p := if p.2 = 7 then (p.1 + 1, 6) else (p.1, petersenDst p.2)

/-- Canonical `(m + 1)`-zero integer `4`-flow on `cubicPetersenRing m`, repeating
`petersenOneZeroFlow` on each block. -/
def ringMinimalFourFlow (m : ℕ) (p : ZMod (m + 1) × Fin 15) : ℤ :=
  petersenOneZeroFlow p.2

/-- Rotated `1`-zero integer `4`-flow on `petersenGraph` vanishing solely on spoke `11 : 1 → 6`
(obtained by `+1` rotational symmetry of `petersenOneZeroFlow`). -/
def petersenAltZeroFlow : Fin 15 → ℤ
  | 0 => -2 | 1 => -2 | 2 => -1 | 3 => -3 | 4 => -1
  | 5 =>  2 | 6 =>  1 | 7 => -1 | 8 => -1 | 9 =>  1
  | 10 => 1 | 11 => 0 | 12 => -1 | 13 => 2 | 14 => -2

lemma isIntFourFlow_petersenAltZeroFlow :
    IsIntFourFlow petersenGraph petersenAltZeroFlow :=
  ⟨fun v => by fin_cases v <;> decide, fun e => by revert e; decide⟩

lemma isLooplessCubic_petersenGraph : IsLooplessCubic petersenGraph :=
  ⟨isLoopless_petersenGraph, fun v => by
    fin_cases v
    · exact ⟨0, 4, 10, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, 11, by decide, by decide, by decide, by decide⟩
    · exact ⟨1, 2, 12, by decide, by decide, by decide, by decide⟩
    · exact ⟨2, 3, 13, by decide, by decide, by decide, by decide⟩
    · exact ⟨3, 4, 14, by decide, by decide, by decide, by decide⟩
    · exact ⟨5, 9, 10, by decide, by decide, by decide, by decide⟩
    · exact ⟨7, 8, 11, by decide, by decide, by decide, by decide⟩
    · exact ⟨5, 6, 12, by decide, by decide, by decide, by decide⟩
    · exact ⟨8, 9, 13, by decide, by decide, by decide, by decide⟩
    · exact ⟨6, 7, 14, by decide, by decide, by decide, by decide⟩⟩

private def ringIncMap (m : ℕ) (i : ZMod (m + 1)) (v : Fin 10) (e : Fin 15) :
    ZMod (m + 1) × Fin 15 :=
  if v = 6 ∧ e = 7 then (i - 1, 7) else (i, e)

private lemma ringIncMap_snd (m : ℕ) (i : ZMod (m + 1)) (v : Fin 10) (e : Fin 15) :
    (ringIncMap m i v e).2 = e := by
  dsimp [ringIncMap]
  split_ifs with h
  · exact h.2.symm
  · rfl

private lemma ringIncMap_injective (m : ℕ) (i : ZMod (m + 1)) (v : Fin 10) :
    Function.Injective (ringIncMap m i v) := by
  intro e₁ e₂ h
  have hs := congrArg Prod.snd h
  rwa [ringIncMap_snd, ringIncMap_snd] at hs

private lemma filter_dst_cubicPetersenRing (m : ℕ) (i : ZMod (m + 1)) (v : Fin 10) :
    Finset.univ.filter (fun p : ZMod (m + 1) × Fin 15 => (cubicPetersenRing m).dst p = (i, v)) =
      (Finset.univ.filter (fun e : Fin 15 => petersenGraph.dst e = v)).image (ringIncMap m i v) := by
  ext ⟨j, e⟩
  rw [Finset.mem_filter, Finset.mem_image]
  simp only [Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · intro h
    dsimp [cubicPetersenRing] at h
    by_cases he7 : e = 7
    · subst he7
      simp only [↓reduceIte, Prod.mk.injEq] at h
      rcases h with ⟨hj, rfl⟩
      refine ⟨7, rfl, ?_⟩
      dsimp [ringIncMap]
      have hji : i - 1 = j := by rw [← hj]; ring
      simp [hji]
    · simp only [he7, ↓reduceIte, Prod.mk.injEq] at h
      rcases h with ⟨rfl, hd⟩
      refine ⟨e, hd, ?_⟩
      dsimp [ringIncMap]
      have hnot : ¬ (v = 6 ∧ e = 7) := fun hc => he7 hc.2
      simp [hnot]
  · rintro ⟨e', hd', heq⟩
    have he' : e = e' := by
      have hs := congrArg Prod.snd heq
      rw [ringIncMap_snd] at hs
      exact hs.symm
    subst he'
    dsimp [ringIncMap] at heq
    by_cases hc : v = 6 ∧ e = 7
    · rcases hc with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, _⟩
      dsimp [cubicPetersenRing]
      simp only [Prod.mk.injEq]
      exact ⟨by ring, trivial⟩
    · simp only [hc, ↓reduceIte, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, _⟩
      by_cases he7 : e = 7
      · subst he7
        dsimp [petersenGraph, petersenDst] at hd'
        exact False.elim (hc ⟨hd'.symm, rfl⟩)
      · dsimp [cubicPetersenRing]
        simp only [he7, ↓reduceIte, Prod.mk.injEq]
        exact ⟨trivial, hd'⟩

private lemma filter_src_cubicPetersenRing (m : ℕ) (i : ZMod (m + 1)) (v : Fin 10) :
    Finset.univ.filter (fun p : ZMod (m + 1) × Fin 15 => (cubicPetersenRing m).src p = (i, v)) =
      (Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = v)).image (fun e => (i, e)) := by
  ext ⟨j, e⟩
  rw [Finset.mem_filter, Finset.mem_image]
  simp only [Finset.mem_univ, true_and, Finset.mem_filter]
  dsimp [cubicPetersenRing, petersenGraph]
  constructor
  · rintro h
    rcases Prod.mk.inj h with ⟨rfl, hs⟩
    exact ⟨e, hs, rfl⟩
  · rintro ⟨e', hs', heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact congrArg (Prod.mk i) hs'

private lemma incidentEdges_cubicPetersenRing_eq (m : ℕ) (i : ZMod (m + 1)) (v : Fin 10) :
    Finset.univ.filter (fun p : ZMod (m + 1) × Fin 15 =>
        (cubicPetersenRing m).dst p = (i, v) ∨ (cubicPetersenRing m).src p = (i, v)) =
      (Finset.univ.filter (fun e : Fin 15 =>
        petersenGraph.dst e = v ∨ petersenGraph.src e = v)).image (ringIncMap m i v) := by
  have hun1 :
      Finset.univ.filter (fun p : ZMod (m + 1) × Fin 15 =>
        (cubicPetersenRing m).dst p = (i, v) ∨ (cubicPetersenRing m).src p = (i, v)) =
      Finset.univ.filter (fun p => (cubicPetersenRing m).dst p = (i, v)) ∪
      Finset.univ.filter (fun p => (cubicPetersenRing m).src p = (i, v)) :=
    Finset.filter_or _ _ _
  have hun2 :
      Finset.univ.filter (fun e : Fin 15 =>
        petersenGraph.dst e = v ∨ petersenGraph.src e = v) =
      Finset.univ.filter (fun e => petersenGraph.dst e = v) ∪
      Finset.univ.filter (fun e => petersenGraph.src e = v) :=
    Finset.filter_or _ _ _
  have hs_img :
      (Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = v)).image (ringIncMap m i v) =
      (Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = v)).image (fun e => (i, e)) := by
    refine Finset.image_congr fun e he => ?_
    have hs : petersenGraph.src e = v := (Finset.mem_filter.mp he).2
    dsimp [ringIncMap]
    split_ifs with hc
    · rcases hc with ⟨rfl, rfl⟩
      exact absurd hs (by decide)
    · rfl
  rw [hun1, hun2, Finset.image_union, hs_img,
    filter_dst_cubicPetersenRing, filter_src_cubicPetersenRing]

/-- `cubicPetersenRing m` is loopless and strictly `3`-regular (`IsLooplessCubic`), with zero
degree-`2` vertices. -/
theorem isLooplessCubic_cubicPetersenRing (m : ℕ) :
    IsLooplessCubic (cubicPetersenRing m) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, e⟩
    dsimp [cubicPetersenRing]
    by_cases he7 : e = 7
    · subst he7
      simp only [↓reduceIte, Prod.mk.injEq, not_and]
      intro _; decide
    · simp only [he7, ↓reduceIte, Prod.mk.injEq, not_and]
      intro _; exact isLoopless_petersenGraph e
  · rintro ⟨i, v⟩
    rcases isLooplessCubic_petersenGraph.2 v with ⟨e₁, e₂, e₃, h12, h13, h23, heq⟩
    have hinj := ringIncMap_injective m i v
    refine ⟨ringIncMap m i v e₁, ringIncMap m i v e₂, ringIncMap m i v e₃,
      fun h => h12 (hinj h), fun h => h13 (hinj h), fun h => h23 (hinj h), ?_⟩
    rw [incidentEdges_cubicPetersenRing_eq, heq]
    simp

private lemma isCirculation_ringLift (m : ℕ) {g : Fin 15 → ℤ}
    (hg : IsCirculation petersenGraph g) :
    IsCirculation (cubicPetersenRing m) (fun p => g p.2) := by
  rintro ⟨i, v⟩
  rw [filter_dst_cubicPetersenRing, filter_src_cubicPetersenRing,
    Finset.sum_image (fun a _ b _ h => ringIncMap_injective m i v h),
    Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h)]
  simp only [ringIncMap_snd]
  exact hg v

lemma isIntFourFlow_ringMinimalFourFlow (m : ℕ) :
    IsIntFourFlow (cubicPetersenRing m) (ringMinimalFourFlow m) :=
  ⟨isCirculation_ringLift m isIntFourFlow_petersenOneZeroFlow.1,
   fun p => isIntFourFlow_petersenOneZeroFlow.2 p.2⟩

/-- `cubicPetersenRing m` is bridgeless (`IsBridgeless`) for every `m : ℕ`. -/
theorem isBridgeless_cubicPetersenRing (m : ℕ) :
    IsBridgeless (cubicPetersenRing m) := by
  intro S p₀ hcross
  by_contra hno
  have hp₀_cut : cutEdges (cubicPetersenRing m) S = {p₀} := by
    ext p
    rw [mem_cutEdges_iff, Finset.mem_singleton]
    exact ⟨fun hc => by_contra fun hne => hno ⟨p, hne, hc⟩, fun h => h ▸ hcross⟩
  have hzero_of_circ : ∀ g : Fin 15 → ℤ, IsCirculation petersenGraph g → g p₀.2 = 0 := by
    intro g hg
    have hcirc := isCirculation_ringLift m hg
    have hnet := sum_vertex_netFlow_eq_cut_diff (cubicPetersenRing m) S (fun p => g p.2)
    have hzero_sum : (∑ x ∈ S,
        ((∑ p ∈ Finset.univ.filter (fun p => (cubicPetersenRing m).dst p = x), g p.2) -
         (∑ p ∈ Finset.univ.filter (fun p => (cubicPetersenRing m).src p = x), g p.2))) = 0 :=
      Finset.sum_eq_zero fun x _ => sub_eq_zero.mpr (hcirc x)
    rw [hzero_sum] at hnet
    have hun : outCutEdges (cubicPetersenRing m) S ∪ inCutEdges (cubicPetersenRing m) S = {p₀} :=
      hp₀_cut
    have hmem : p₀ ∈ outCutEdges (cubicPetersenRing m) S ∪ inCutEdges (cubicPetersenRing m) S := by
      rw [hun]; exact Finset.mem_singleton_self p₀
    have hdisj := disjoint_outCutEdges_inCutEdges (cubicPetersenRing m) S
    rcases Finset.mem_union.mp hmem with hout | hin
    · have ho_eq : outCutEdges (cubicPetersenRing m) S = {p₀} :=
        Finset.Subset.antisymm (fun x hx => hun ▸ Finset.mem_union_left _ hx)
          (Finset.singleton_subset_iff.mpr hout)
      have hi_eq : inCutEdges (cubicPetersenRing m) S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hxp : x = p₀ := Finset.mem_singleton.mp (hun ▸ Finset.mem_union_right _ hx)
        subst hxp
        exact Finset.disjoint_left.mp hdisj hout hx
      rw [ho_eq, hi_eq, Finset.sum_singleton, Finset.sum_empty] at hnet
      omega
    · have hi_eq : inCutEdges (cubicPetersenRing m) S = {p₀} :=
        Finset.Subset.antisymm (fun x hx => hun ▸ Finset.mem_union_right _ hx)
          (Finset.singleton_subset_iff.mpr hin)
      have ho_eq : outCutEdges (cubicPetersenRing m) S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hxp : x = p₀ := Finset.mem_singleton.mp (hun ▸ Finset.mem_union_left _ hx)
        subst hxp
        exact Finset.disjoint_left.mp hdisj hx hin
      rw [ho_eq, hi_eq, Finset.sum_empty, Finset.sum_singleton] at hnet
      omega
  have hz1 := hzero_of_circ petersenOneZeroFlow isIntFourFlow_petersenOneZeroFlow.1
  have hz2 := hzero_of_circ petersenAltZeroFlow isIntFourFlow_petersenAltZeroFlow.1
  have hne : ∀ e : Fin 15, ¬ (petersenOneZeroFlow e = 0 ∧ petersenAltZeroFlow e = 0) := by
    decide
  exact hne p₀.2 ⟨hz1, hz2⟩

/-- `cubicPetersenRing m` is connected for every `m : ℕ`. -/
theorem isConnected_cubicPetersenRing (m : ℕ) :
    ∀ u w : ZMod (m + 1) × Fin 10, w ∈ compOf (cubicPetersenRing m) Finset.univ u := by
  have hadj_symm : ∀ a b : ZMod (m + 1) × Fin 10,
      Relation.ReflTransGen (AdjIn (cubicPetersenRing m) Finset.univ) a b →
      Relation.ReflTransGen (AdjIn (cubicPetersenRing m) Finset.univ) b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hadj ih =>
      refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single ?_) ih
      rcases hadj with ⟨e, he, hdir⟩
      exact ⟨e, he, hdir.symm⟩
  have hstep_in : ∀ (i : ZMod (m + 1)) (e : Fin 15), e ≠ 7 →
      Relation.ReflTransGen (AdjIn (cubicPetersenRing m) Finset.univ)
        (i, petersenSrc e) (i, petersenDst e) := by
    intro i e he7
    refine Relation.ReflTransGen.single ⟨(i, e), Finset.mem_univ _, Or.inl ⟨rfl, ?_⟩⟩
    dsimp [cubicPetersenRing]; simp [he7]
  have hto0 : ∀ (i : ZMod (m + 1)) (v : Fin 10),
      Relation.ReflTransGen (AdjIn (cubicPetersenRing m) Finset.univ) (i, 0) (i, v) := by
    intro i v
    have h01 := hstep_in i 0 (by decide)
    have h12 := Relation.ReflTransGen.trans h01 (hstep_in i 1 (by decide))
    have h23 := Relation.ReflTransGen.trans h12 (hstep_in i 2 (by decide))
    have h34 := Relation.ReflTransGen.trans h23 (hstep_in i 3 (by decide))
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact hstep_in i 10 (by decide)
    · exact Relation.ReflTransGen.trans h01 (hstep_in i 11 (by decide))
    · exact Relation.ReflTransGen.trans h12 (hstep_in i 12 (by decide))
    · exact Relation.ReflTransGen.trans h23 (hstep_in i 13 (by decide))
    · exact Relation.ReflTransGen.trans h34 (hstep_in i 14 (by decide))
  have hblock_step : ∀ i : ZMod (m + 1),
      Relation.ReflTransGen (AdjIn (cubicPetersenRing m) Finset.univ) (i, 0) (i + 1, 0) := by
    intro i
    have h96 : Relation.ReflTransGen (AdjIn (cubicPetersenRing m) Finset.univ) (i, 9) (i + 1, 6) :=
      Relation.ReflTransGen.single ⟨(i, 7), Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
    exact Relation.ReflTransGen.trans (hto0 i 9)
      (Relation.ReflTransGen.trans h96 (hadj_symm _ _ (hto0 (i + 1) 6)))
  have hnat_block : ∀ n : ℕ,
      Relation.ReflTransGen (AdjIn (cubicPetersenRing m) Finset.univ) (0, 0) ((n : ZMod (m + 1)), 0) := by
    intro n
    induction n with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ n ih =>
      rw [Nat.cast_succ]
      exact Relation.ReflTransGen.trans ih (hblock_step n)
  have hfrom00 : ∀ x : ZMod (m + 1) × Fin 10,
      Relation.ReflTransGen (AdjIn (cubicPetersenRing m) Finset.univ) (0, 0) x := by
    rintro ⟨i, v⟩
    have hi : ((i.val : ZMod (m + 1))) = i := ZMod.natCast_zmod_val i
    exact Relation.ReflTransGen.trans (hi ▸ hnat_block i.val) (hto0 i v)
  intro u w
  rw [mem_compOf_iff]
  exact Relation.ReflTransGen.trans (hadj_symm _ _ (hfrom00 u)) (hfrom00 w)

/-! ### Block `2`-Cut Conservation and Exact Flow Resistance `m + 1` -/

/-- By `2`-cut flow conservation on block `{i} × Fin 10`, every circulation `f` on
`cubicPetersenRing m` takes equal values on incoming edge `(i - 1, 7)` and outgoing edge `(i, 7)`. -/
lemma blockEdgeSeven_eq_of_isCirculation (m : ℕ)
    {f : ZMod (m + 1) × Fin 15 → ℤ} (hf : IsCirculation (cubicPetersenRing m) f)
    (i : ZMod (m + 1)) :
    f (i - 1, 7) = f (i, 7) := by
  by_cases hsame : i + 1 = i
  · have h10 : (1 : ZMod (m + 1)) = 0 := by
      have := congrArg (fun x => x - i) hsame; simpa using this
    have him : i - 1 = i := by rw [h10, sub_zero]
    rw [him]
  · let B : Finset (ZMod (m + 1) × Fin 10) := Finset.univ.filter (fun v => v.1 = i)
    have hout : outCutEdges (cubicPetersenRing m) B = {(i, 7)} := by
      ext ⟨j, e⟩
      rw [outCutEdges, Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
      simp only [Finset.mem_univ, true_and, B, Finset.mem_filter]
      dsimp [cubicPetersenRing]
      constructor
      · rintro ⟨hsrc, hnot⟩
        rcases hsrc with rfl
        by_cases he7 : e = 7
        · exact ⟨rfl, he7⟩
        · simp only [he7, ↓reduceIte] at hnot
          exact False.elim (hnot trivial)
      · rintro ⟨rfl, rfl⟩
        simp [hsame]
    have hin : inCutEdges (cubicPetersenRing m) B = {(i - 1, 7)} := by
      ext ⟨j, e⟩
      rw [inCutEdges, Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
      simp only [Finset.mem_univ, true_and, B, Finset.mem_filter]
      dsimp [cubicPetersenRing]
      constructor
      · rintro ⟨hjn, hdst⟩
        by_cases he7 : e = 7
        · subst he7
          simp only [↓reduceIte] at hdst
          refine ⟨?_, rfl⟩
          rw [← hdst]; ring
        · simp only [he7, ↓reduceIte] at hdst
          exact False.elim (hjn hdst)
      · rintro ⟨rfl, rfl⟩
        refine ⟨?_, by simp⟩
        intro heq
        apply hsame
        calc
          i + 1 = (i - 1) + 1 := by rw [heq]
          _ = i := by ring
    have hnet := sum_vertex_netFlow_eq_cut_diff (cubicPetersenRing m) B f
    have hzero : (∑ x ∈ B,
        ((∑ p ∈ Finset.univ.filter (fun p => (cubicPetersenRing m).dst p = x), f p) -
         (∑ p ∈ Finset.univ.filter (fun p => (cubicPetersenRing m).src p = x), f p))) = 0 :=
      Finset.sum_eq_zero fun x _ => sub_eq_zero.mpr (hf x)
    rw [hzero, hin, hout, Finset.sum_singleton, Finset.sum_singleton] at hnet
    omega

/-- Restricting any integer `4`-flow `f` on `cubicPetersenRing m` to block `i : ZMod (m + 1)` yields
a valid integer `4`-flow `fun e => f (i, e)` on `petersenGraph`. -/
theorem isIntFourFlow_blockProj_cubicPetersenRing (m : ℕ)
    {f : ZMod (m + 1) × Fin 15 → ℤ} (hf : IsIntFourFlow (cubicPetersenRing m) f)
    (i : ZMod (m + 1)) :
    IsIntFourFlow petersenGraph (fun e => f (i, e)) := by
  refine ⟨fun v => ?_, fun e => hf.2 (i, e)⟩
  have hv := hf.1 (i, v)
  rw [filter_dst_cubicPetersenRing, filter_src_cubicPetersenRing,
    Finset.sum_image (fun a _ b _ h => ringIncMap_injective m i v h),
    Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h)] at hv
  have hval : ∀ e : Fin 15, f (ringIncMap m i v e) = f (i, e) := by
    intro e
    dsimp [ringIncMap]
    split_ifs with hc
    · rw [hc.2]; exact blockEdgeSeven_eq_of_isCirculation m hf.1 i
    · rfl
  simpa only [hval] using hv

lemma card_zeroEdges_eq_sum_blocks (m : ℕ) (f : ZMod (m + 1) × Fin 15 → ℤ) :
    (zeroEdges f).card =
      ∑ i : ZMod (m + 1), (zeroEdges (fun e : Fin 15 => f (i, e))).card := by
  have heq : zeroEdges f =
      Finset.univ.biUnion (fun i : ZMod (m + 1) =>
        (zeroEdges (fun e : Fin 15 => f (i, e))).image (fun e => (i, e))) := by
    ext ⟨i, e⟩
    simp [zeroEdges, eq_comm]
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ =>
      Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)
  · intro i _ j _ hij
    change Disjoint
      ((zeroEdges (fun e : Fin 15 => f (i, e))).image (fun e => (i, e)))
      ((zeroEdges (fun e : Fin 15 => f (j, e))).image (fun e => (j, e)))
    rw [Finset.disjoint_left]
    intro p hpi hpj
    rcases Finset.mem_image.mp hpi with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hpj with ⟨_, _, heq'⟩
    exact hij (congrArg Prod.fst heq').symm

lemma one_le_card_zeroEdges_petersenGraph {g : Fin 15 → ℤ}
    (hg : IsIntFourFlow petersenGraph g) :
    1 ≤ (zeroEdges g).card := by
  by_contra hlt
  have h0 : (zeroEdges g).card = 0 := by omega
  have hemp : zeroEdges g = ∅ := Finset.card_eq_zero.mp h0
  refine not_hasNowhereZeroIntFlow_four_petersenGraph ⟨g, hg.1, fun e => ⟨?_, hg.2 e⟩⟩
  intro hz
  exact Finset.notMem_empty e (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ e, hz⟩)

/-- **Exact Flow Resistance of `cubicPetersenRing m`**:
for every `m : ℕ`, the connected bridgeless `3`-regular cubic graph `cubicPetersenRing m` has exact
flow resistance `flowResistance (cubicPetersenRing m) = m + 1`. -/
theorem flowResistance_cubicPetersenRing_eq (m : ℕ) :
    flowResistance (cubicPetersenRing m) = m + 1 := by
  have hcard_zmod : Fintype.card (ZMod (m + 1)) = m + 1 := ZMod.card (m + 1)
  apply le_antisymm
  · rw [flowResistance_le_iff]
    refine ⟨ringMinimalFourFlow m, isIntFourFlow_ringMinimalFourFlow m, ?_⟩
    rw [card_zeroEdges_eq_sum_blocks]
    have h1 : ∀ i : ZMod (m + 1),
        (zeroEdges (fun e : Fin 15 => ringMinimalFourFlow m (i, e))).card = 1 := by
      intro i
      change (zeroEdges petersenOneZeroFlow).card = 1
      rw [zeroEdges_petersenOneZeroFlow, Finset.card_singleton]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_const, Finset.card_univ,
      hcard_zmod, smul_eq_mul, mul_one]
  · by_contra hlt
    have hle_m : flowResistance (cubicPetersenRing m) ≤ m := by omega
    rcases (flowResistance_le_iff (cubicPetersenRing m) m).mp hle_m with ⟨f, hf, hcard⟩
    rw [card_zeroEdges_eq_sum_blocks] at hcard
    have hge : m + 1 ≤ ∑ i : ZMod (m + 1), (zeroEdges (fun e : Fin 15 => f (i, e))).card := by
      calc
        m + 1 = ∑ _i : ZMod (m + 1), 1 := by
          rw [Finset.sum_const, Finset.card_univ, hcard_zmod, smul_eq_mul, mul_one]
        _ ≤ ∑ i : ZMod (m + 1), (zeroEdges (fun e : Fin 15 => f (i, e))).card :=
          Finset.sum_le_sum fun i _ =>
            one_le_card_zeroEdges_petersenGraph (isIntFourFlow_blockProj_cubicPetersenRing m hf i)
    omega

/-- Every minimal integer `4`-flow `f` on `cubicPetersenRing m` (`(zeroEdges f).card = m + 1`)
restricts to a `1`-zero integer `4`-flow `fun e => f (i, e)` on each block `i : ZMod (m + 1)`. -/
lemma card_zeroEdges_blockProj_eq_one_of_minimal (m : ℕ)
    {f : ZMod (m + 1) × Fin 15 → ℤ} (hf : IsIntFourFlow (cubicPetersenRing m) f)
    (hmin : (zeroEdges f).card = m + 1) (i : ZMod (m + 1)) :
    (zeroEdges (fun e : Fin 15 => f (i, e))).card = 1 := by
  have hcard_zmod : Fintype.card (ZMod (m + 1)) = m + 1 := ZMod.card (m + 1)
  have h1 : ∀ j : ZMod (m + 1), 1 ≤ (zeroEdges (fun e : Fin 15 => f (j, e))).card :=
    fun j => one_le_card_zeroEdges_petersenGraph (isIntFourFlow_blockProj_cubicPetersenRing m hf j)
  rw [card_zeroEdges_eq_sum_blocks] at hmin
  by_contra hne
  have hgt : 2 ≤ (zeroEdges (fun e : Fin 15 => f (i, e))).card := by
    have := h1 i; omega
  have hsum_gt : m + 2 ≤ ∑ j : ZMod (m + 1), (zeroEdges (fun e : Fin 15 => f (j, e))).card := by
    have her : ∑ j : ZMod (m + 1), (zeroEdges (fun e : Fin 15 => f (j, e))).card =
        (zeroEdges (fun e : Fin 15 => f (i, e))).card +
          ∑ j ∈ Finset.univ.erase i, (zeroEdges (fun e : Fin 15 => f (j, e))).card :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hrest : m ≤ ∑ j ∈ Finset.univ.erase i, (zeroEdges (fun e : Fin 15 => f (j, e))).card := by
      have hcard_er : (Finset.univ.erase i).card = m := by
        have := Finset.card_erase_add_one (Finset.mem_univ i)
        rw [Finset.card_univ, hcard_zmod] at this
        omega
      calc
        m = ∑ _j ∈ Finset.univ.erase i, 1 := by
          rw [Finset.sum_const, hcard_er, smul_eq_mul, mul_one]
        _ ≤ ∑ j ∈ Finset.univ.erase i, (zeroEdges (fun e : Fin 15 => f (j, e))).card :=
          Finset.sum_le_sum fun j _ => h1 j
    omega
  omega

end TruthMines.TutteFiveFlowConjecture
