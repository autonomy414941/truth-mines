/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.UnitInterval
public import TruthMines.Core.AlgebraicTopology.SeifertVanKampen.Subdivision

/-!
# Line Integrals of Locally Exact Data, Homotopy Invariance, and Period Homomorphism

This module develops the general topological integration theory for locally exact real-valued
differential data (such as closed `1`-forms on smooth manifolds or open subsets of normed spaces)
along arbitrary continuous paths `γ : Path a b`, via Lebesgue-number path and homotopy subdivisions
(W. Fulton, *Algebraic Topology: A First Course*, GTM 153, Springer, 1995, Ch. 3–4; J. M. Lee,
*Introduction to Smooth Manifolds*, 2nd ed., GTM 218, Springer, 2013, Ch. 11).

## Main Definitions and Results

* `LocallyExactSystem X`: an open-cover family of local primitives on `X` whose pairwise
  differences are locally constant on overlaps.
* `AdaptedPartition` and `exists_adaptedPartition`: finite monotone subdivisions of `[0, 1]`
  whose subintervals each map into the domain of a local primitive (using Mathlib's
  `exists_monotone_Icc_subset_open_cover_unitInterval`).
* `LocallyExactSystem.pathIntegral`: the line integral along any continuous path `γ : Path a b`,
  independent of subdivision and local primitive choices (`pathIntegral_eq_sum`,
  `pathIntegral_of_isLocalPrimitive`), vanishing on `Path.refl`, additive under `Path.trans`, and
  sign-reversing under `Path.symm`.
* `LocallyExactSystem.pathIntegral_square_boundary`: 2D Lebesgue-number grid boundary identity
  `I(top) - I(bottom) = I(left) - I(right)` for any continuous square `H : C(I × I, X)`, yielding
  both fixed-endpoint homotopy invariance (`pathIntegral_eq_of_homotopic`) and free-homotopy
  invariance for loops (`pathIntegral_eq_of_freeLoopHomotopy`).
* `LocallyExactSystem.period`, `LocallyExactSystem.periodHom`, and `LocallyExactSystem.periodHomAb`:
  the induced period homomorphism `FundamentalGroup X x₀ →* Multiplicative ℝ`, its canonical
  factorization through `Abelianization (FundamentalGroup X x₀)`, and its basepoint-change
  invariance (`periodHom_comp_fundamentalGroupMulEquivOfPath`).
* `LocallyExactSystem.pathIndependent_iff_periodHom_eq_one`, `LocallyExactSystem.globalPrimitive`,
  and `LocallyExactSystem.globalPrimitive_eq_local_add_const`: construction of a global primitive
  from vanishing periods on any path-connected space, agreeing locally with `f + const` on every
  path-connected subset of any local primitive domain.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.AlgebraicTopology.ClosedOneForm

open Set
open scoped unitInterval

private lemma sum_fin_sub {n : ℕ} (V : Fin (n + 1) → ℝ) :
    ∑ j : Fin n, (V j.succ - V j.castSucc) = V (Fin.last n) - V 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hidx : ∀ i : Fin n, i.castSucc.succ = i.succ.castSucc := fun _ => Fin.ext rfl
    simp only [hidx]
    rw [ih (fun k => V k.castSucc)]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    ring

private lemma sum_Ico_telescope (g : ℕ → ℝ) :
    ∀ {m k : ℕ}, m ≤ k → ∑ j ∈ Finset.Ico m k, (g (j + 1) - g j) = g k - g m := by
  intro m k hmk
  induction k, hmk using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    have hset : Finset.Ico m (k + 1) = insert k (Finset.Ico m k) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hset, Finset.sum_insert (by simp), ih]
    ring

section LocallyExactDefs

variable {X : Type*} [TopologicalSpace X]

/-- A system of compatible local primitives on a topological space `X`: an open cover of `X`
by domains carrying local real-valued primitives whose pairwise differences are locally constant
on overlaps. -/
structure LocallyExactSystem (X : Type*) [TopologicalSpace X] where
  /-- Predicate picking out admissible local primitives `(U, f)`. -/
  IsLocalPrimitive : Set X → (X → ℝ) → Prop
  /-- Every admissible local primitive domain is open. -/
  isOpen_of_isLocalPrimitive : ∀ {U f}, IsLocalPrimitive U f → IsOpen U
  /-- Every point lies in the domain of some local primitive. -/
  exists_local : ∀ x : X, ∃ U f, x ∈ U ∧ IsLocalPrimitive U f
  /-- Any two local primitives differ by a locally constant function on their overlap. -/
  locallyConstant_sub : ∀ {U V f g}, IsLocalPrimitive U f → IsLocalPrimitive V g →
    IsLocallyConstant (fun p : ↥(U ∩ V) => f p.1 - g p.1)

namespace LocallyExactSystem

/-- On any continuous curve segment `γ '' Icc s t` covered by two local primitives `(U, f)` and
`(V, g)`, the endpoint increments `f (γ t) - f (γ s)` and `g (γ t) - g (γ s)` coincide. -/
theorem increment_eq_of_isLocalPrimitive (S : LocallyExactSystem X) {a b : X} (γ : Path a b)
    {s t : I} (hst : s ≤ t) {U V : Set X} {f g : X → ℝ}
    (hU : S.IsLocalPrimitive U f) (hV : S.IsLocalPrimitive V g)
    (hγU : γ '' Set.Icc s t ⊆ U) (hγV : γ '' Set.Icc s t ⊆ V) :
    f (γ t) - f (γ s) = g (γ t) - g (γ s) := by
  let φ : Set.Icc s t → ↥(U ∩ V) := fun u =>
    ⟨γ u.1, ⟨hγU ⟨u.1, u.2, rfl⟩, hγV ⟨u.1, u.2, rfl⟩⟩⟩
  have hφ_cont : Continuous φ :=
    (γ.continuous.comp continuous_subtype_val).subtype_mk fun u =>
      ⟨hγU ⟨u.1, u.2, rfl⟩, hγV ⟨u.1, u.2, rfl⟩⟩
  have hlc : IsLocallyConstant (fun u : Set.Icc s t => f (γ u.1) - g (γ u.1)) :=
    (S.locallyConstant_sub hU hV).comp_continuous hφ_cont
  have hconn : IsPreconnected (Set.univ : Set (Set.Icc s t)) := by
    have hIcc : IsPreconnected (Set.Icc (s : ℝ) (t : ℝ)) := isPreconnected_Icc
    have hpre : IsPreconnected (Set.Icc s t) := by
      have hmap : Subtype.val ⁻¹' Set.Icc (s : ℝ) (t : ℝ) = Set.Icc s t := by
        ext u; simp [Set.mem_Icc]
      rw [← hmap]
      exact (Topology.IsInducing.subtypeVal.isPreconnected_image (s := Subtype.val ⁻¹' Set.Icc (s : ℝ) (t : ℝ))).mp
        (by
          have : Subtype.val '' (Subtype.val ⁻¹' Set.Icc (s : ℝ) (t : ℝ) : Set I) =
              Set.Icc (s : ℝ) (t : ℝ) := by
            ext x
            constructor
            · rintro ⟨u, hu, rfl⟩; exact hu
            · intro hx
              refine ⟨⟨x, le_trans s.2.1 hx.1, le_trans hx.2 t.2.2⟩, hx, rfl⟩
          rw [this]
          exact hIcc)
    exact (isPreconnected_iff_preconnectedSpace.mp hpre).isPreconnected_univ
  have heq : f (γ t) - g (γ t) = f (γ s) - g (γ s) :=
    hlc.apply_eq_of_isPreconnected hconn
      (Set.mem_univ ⟨t, right_mem_Icc.mpr hst⟩)
      (Set.mem_univ ⟨s, left_mem_Icc.mpr hst⟩)
  linarith

end LocallyExactSystem

/-- A monotone finite partition `0 = t 0 ≤ t 1 ≤ … ≤ t n = 1` of `[0, 1]` adapted to a
`LocallyExactSystem S` along a path `γ`: each subinterval `[t k, t (k + 1)]` maps into the
domain `U k` of an admissible local primitive `f k`. -/
structure AdaptedPartition (S : LocallyExactSystem X) {a b : X} (γ : Path a b) where
  /-- Number of subintervals. -/
  n : ℕ
  /-- Partition nodes in `I`. -/
  t : Fin (n + 1) → I
  /-- Nodes are weakly increasing. -/
  monotone : Monotone t
  /-- Partition starts at `0`. -/
  start_eq : t 0 = 0
  /-- Partition ends at `1`. -/
  end_eq : t (Fin.last n) = 1
  /-- Open primitive domain covering the `k`-th subinterval. -/
  U : Fin n → Set X
  /-- Local primitive on `U k`. -/
  f : Fin n → X → ℝ
  /-- Each `(U k, f k)` is an admissible local primitive in `S`. -/
  isLocalPrimitive : ∀ k : Fin n, S.IsLocalPrimitive (U k) (f k)
  /-- Each subinterval `[t k, t (k + 1)]` maps into `U k`. -/
  subset_cover : ∀ k : Fin n, γ '' Set.Icc (t k.castSucc) (t k.succ) ⊆ U k

namespace AdaptedPartition

variable {S : LocallyExactSystem X} {a b : X} {γ : Path a b}

/-- The Riemann-type telescoping increment sum associated to an `AdaptedPartition`. -/
def sum (P : AdaptedPartition S γ) : ℝ :=
  ∑ k : Fin P.n, (P.f k (γ (P.t k.succ)) - P.f k (γ (P.t k.castSucc)))

/-- Single-interval partition for a path whose range lies in one local primitive domain. -/
def single {U : Set X} {f : X → ℝ} (hU : S.IsLocalPrimitive U f)
    (hγ : Set.range γ ⊆ U) : AdaptedPartition S γ where
  n := 1
  t := ![0, 1]
  monotone := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  start_eq := rfl
  end_eq := rfl
  U := fun _ => U
  f := fun _ => f
  isLocalPrimitive := fun _ => hU
  subset_cover := fun _ _ hx => by
    rcases hx with ⟨s, _, rfl⟩
    exact hγ ⟨s, rfl⟩

@[simp]
lemma sum_single {U : Set X} {f : X → ℝ} (hU : S.IsLocalPrimitive U f)
    (hγ : Set.range γ ⊆ U) :
    (single hU hγ).sum = f b - f a := by
  unfold sum single
  simp

/-- A refinement witness showing that every node of `P` appears among the nodes of `Q` in
monotone order. -/
structure Refinement (P Q : AdaptedPartition S γ) where
  /-- Inclusion of node indices of `P` into node indices of `Q`. -/
  idx : Fin (P.n + 1) → Fin (Q.n + 1)
  /-- `idx` is monotone. -/
  monotone : Monotone idx
  /-- `idx` preserves `0`. -/
  map_zero : idx 0 = 0
  /-- `idx` preserves the last node. -/
  map_last : idx (Fin.last P.n) = Fin.last Q.n
  /-- Node values match: `Q.t (idx k) = P.t k`. -/
  t_eq : ∀ k, Q.t (idx k) = P.t k

/-- Refining an `AdaptedPartition` leaves its increment sum unchanged. -/
theorem sum_eq_of_refinement {P Q : AdaptedPartition S γ} (R : Refinement P Q) :
    P.sum = Q.sum := by
  let qTerm : ℕ → ℝ := fun j =>
    if hj : j < Q.n then
      Q.f ⟨j, hj⟩ (γ (Q.t ⟨j + 1, Nat.succ_lt_succ hj⟩)) -
      Q.f ⟨j, hj⟩ (γ (Q.t ⟨j, Nat.lt_succ_of_lt hj⟩))
    else 0
  let pTerm : ℕ → ℝ := fun k =>
    if hk : k < P.n then
      P.f ⟨k, hk⟩ (γ (P.t ⟨k + 1, Nat.succ_lt_succ hk⟩)) -
      P.f ⟨k, hk⟩ (γ (P.t ⟨k, Nat.lt_succ_of_lt hk⟩))
    else 0
  have hQ_sum : Q.sum = ∑ j ∈ Finset.Ico 0 Q.n, qTerm j := by
    rw [← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range qTerm Q.n]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [qTerm, j.isLt, dite_true]
    rfl
  have hP_sum : P.sum = ∑ k ∈ Finset.range P.n, pTerm k := by
    rw [← Fin.sum_univ_eq_sum_range pTerm P.n]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [pTerm, k.isLt, dite_true]
    rfl
  have hsplit : ∀ (m : ℕ) (hm : m ≤ P.n),
      ∑ k ∈ Finset.range m, pTerm k =
      ∑ j ∈ Finset.Ico 0 (R.idx ⟨m, Nat.lt_succ_of_le hm⟩).val, qTerm j := by
    intro m hm
    induction m with
    | zero =>
      have h0 : (R.idx ⟨0, Nat.lt_succ_of_le hm⟩).val = 0 := by
        change (R.idx 0).val = 0
        rw [R.map_zero]
        rfl
      rw [h0]
      simp
    | succ m ih =>
      have hm_lt : m < P.n := hm
      have hm_le : m ≤ P.n := Nat.le_of_lt hm_lt
      rw [Finset.sum_range_succ, ih hm_le]
      let kFin : Fin P.n := ⟨m, hm_lt⟩
      have hp : pTerm m = P.f kFin (γ (P.t kFin.succ)) - P.f kFin (γ (P.t kFin.castSucc)) := by
        simp [pTerm, hm_lt, kFin]
      rw [hp]
      have hle_idx : (R.idx kFin.castSucc).val ≤ (R.idx kFin.succ).val :=
        R.monotone (Fin.castSucc_le_succ kFin)
      have hIco_split : Finset.Ico 0 (R.idx kFin.succ).val =
          Finset.Ico 0 (R.idx kFin.castSucc).val ∪
          Finset.Ico (R.idx kFin.castSucc).val (R.idx kFin.succ).val :=
        (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) hle_idx).symm
      have hdisj : Disjoint (Finset.Ico 0 (R.idx kFin.castSucc).val)
          (Finset.Ico (R.idx kFin.castSucc).val (R.idx kFin.succ).val) :=
        Finset.Ico_disjoint_Ico_consecutive 0 (R.idx kFin.castSucc).val (R.idx kFin.succ).val
      change _ + _ = ∑ j ∈ Finset.Ico 0 (R.idx kFin.succ).val, qTerm j
      rw [hIco_split, Finset.sum_union hdisj]
      congr 1
      let g : ℕ → ℝ := fun j =>
        if hj : j < Q.n + 1 then P.f kFin (γ (Q.t ⟨j, hj⟩)) else 0
      have hterm : ∀ j ∈ Finset.Ico (R.idx kFin.castSucc).val (R.idx kFin.succ).val,
          qTerm j = g (j + 1) - g j := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have hj_lt : j < Q.n := by
          have := (R.idx kFin.succ).isLt
          omega
        simp only [qTerm, g, hj_lt, Nat.succ_lt_succ hj_lt, Nat.lt_succ_of_lt hj_lt, dite_true]
        let jFin : Fin Q.n := ⟨j, hj_lt⟩
        have hsub : γ '' Set.Icc (Q.t jFin.castSucc) (Q.t jFin.succ) ⊆ P.U kFin := by
          have hIcc_sub : Set.Icc (Q.t jFin.castSucc) (Q.t jFin.succ) ⊆
              Set.Icc (P.t kFin.castSucc) (P.t kFin.succ) := by
            intro u hu
            have h1 : P.t kFin.castSucc ≤ Q.t jFin.castSucc := by
              rw [← R.t_eq kFin.castSucc]
              exact Q.monotone hj.1
            have h2 : Q.t jFin.succ ≤ P.t kFin.succ := by
              rw [← R.t_eq kFin.succ]
              exact Q.monotone (Nat.succ_le_of_lt hj.2)
            exact ⟨le_trans h1 hu.1, le_trans hu.2 h2⟩
          exact (Set.image_mono hIcc_sub).trans (P.subset_cover kFin)
        exact S.increment_eq_of_isLocalPrimitive γ
          (Q.monotone (Fin.castSucc_le_succ jFin))
          (Q.isLocalPrimitive jFin) (P.isLocalPrimitive kFin)
          (Q.subset_cover jFin) hsub
      rw [Finset.sum_congr rfl hterm, sum_Ico_telescope g hle_idx]
      simp only [g, (R.idx kFin.succ).isLt, (R.idx kFin.castSucc).isLt, dite_true]
      have h1 : Q.t ⟨(R.idx kFin.succ).val, (R.idx kFin.succ).isLt⟩ = P.t kFin.succ := by
        simpa using R.t_eq kFin.succ
      have h2 : Q.t ⟨(R.idx kFin.castSucc).val, (R.idx kFin.castSucc).isLt⟩ = P.t kFin.castSucc := by
        simpa using R.t_eq kFin.castSucc
      rw [h1, h2]
  rw [hP_sum, hsplit P.n le_rfl, hQ_sum]
  have hlast : (R.idx ⟨P.n, Nat.lt_succ_self P.n⟩).val = Q.n := by
    change (R.idx (Fin.last P.n)).val = Q.n
    rw [R.map_last]
    rfl
  rw [hlast]

/-- Any two `AdaptedPartition`s of the same path `γ` admit a common refinement. -/
theorem exists_commonRefinement (P₁ P₂ : AdaptedPartition S γ) :
    ∃ Q : AdaptedPartition S γ, Nonempty (Refinement P₁ Q) ∧ Nonempty (Refinement P₂ Q) := by
  classical
  let A : Finset I := Finset.univ.image P₁.t ∪ Finset.univ.image P₂.t
  have h0A : (0 : I) ∈ A :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, P₁.start_eq⟩)
  have h1A : (1 : I) ∈ A :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last P₁.n, Finset.mem_univ _, P₁.end_eq⟩)
  have hcard : 2 ≤ A.card := by
    have hsub : ({0, 1} : Finset I) ⊆ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0A
      · exact h1A
    have h01 : (0 : I) ≠ 1 := fun h => zero_ne_one (congrArg Subtype.val h)
    calc 2 = ({0, 1} : Finset I).card := by simp [h01]
      _ ≤ A.card := Finset.card_le_card hsub
  let m : ℕ := A.card - 1
  have hm : A.card = m + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ A.card)).symm
  let e : Fin (m + 1) ↪o I := A.orderEmbOfFin hm
  have he_range : Set.range e = (A : Set I) := A.range_orderEmbOfFin hm
  have he_zero : e 0 = 0 := by
    have ⟨j, hj⟩ : ∃ j, e j = 0 := by rw [← Set.mem_range, he_range]; exact h0A
    have hle : e 0 ≤ e j := e.monotone (Fin.zero_le j)
    simpa [hj] using hle
  have he_last : e (Fin.last m) = 1 := by
    have ⟨j, hj⟩ : ∃ j, e j = 1 := by rw [← Set.mem_range, he_range]; exact h1A
    have hle : e j ≤ e (Fin.last m) := e.monotone (Fin.le_last j)
    exact Subtype.ext (le_antisymm (unitInterval.le_one (e (Fin.last m))) (hj ▸ hle))
  have hP1A : ∀ k, P₁.t k ∈ A := fun k =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have hP2A : ∀ k, P₂.t k ∈ A := fun k =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have hcover : ∀ j : Fin m, ∃ k : Fin P₁.n,
      Set.Icc (e j.castSucc) (e j.succ) ⊆ Set.Icc (P₁.t k.castSucc) (P₁.t k.succ) := by
    intro j
    let B : Finset (Fin (P₁.n + 1)) := Finset.univ.filter (fun k => P₁.t k ≤ e j.castSucc)
    have h0B : (0 : Fin (P₁.n + 1)) ∈ B := by simp [B, P₁.start_eq]
    let kmax : Fin (P₁.n + 1) := B.max' ⟨0, h0B⟩
    have hkmax_le : P₁.t kmax ≤ e j.castSucc := (Finset.mem_filter.mp (B.max'_mem ⟨0, h0B⟩)).2
    have hkmax_lt_last : kmax < Fin.last P₁.n := by
      by_contra h
      have hkeq : kmax = Fin.last P₁.n := le_antisymm (Fin.le_last _) (not_lt.mp h)
      rw [hkeq, P₁.end_eq] at hkmax_le
      have hlt : e j.castSucc < e j.succ := e.strictMono Fin.castSucc_lt_succ
      have h1lt : (1 : ℝ) < (e j.succ : ℝ) := lt_of_le_of_lt hkmax_le hlt
      exact not_lt_of_ge (unitInterval.le_one (e j.succ)) h1lt
    let k : Fin P₁.n := ⟨kmax.val, hkmax_lt_last⟩
    have hk_cast : k.castSucc = kmax := Fin.ext rfl
    have hk_succ_gt : e j.castSucc < P₁.t k.succ := by
      by_contra hle
      have hmem : k.succ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩
      have hle_max : k.succ ≤ kmax := B.le_max' k.succ hmem
      have : kmax.val + 1 ≤ kmax.val := hle_max
      omega
    have ⟨r, hr⟩ : ∃ r, e r = P₁.t k.succ := by rw [← Set.mem_range, he_range]; exact hP1A k.succ
    have hj_lt_r : j.castSucc < r := e.lt_iff_lt.mp (hr.symm ▸ hk_succ_gt)
    have hjsucc_le_r : j.succ ≤ r := Nat.succ_le_of_lt hj_lt_r
    have he_succ_le : e j.succ ≤ P₁.t k.succ := hr ▸ e.monotone hjsucc_le_r
    exact ⟨k, fun x hx => ⟨le_trans (hk_cast ▸ hkmax_le) hx.1, le_trans hx.2 he_succ_le⟩⟩
  let Q : AdaptedPartition S γ := {
    n := m
    t := e
    monotone := e.monotone
    start_eq := he_zero
    end_eq := he_last
    U := fun j => P₁.U (Classical.choose (hcover j))
    f := fun j => P₁.f (Classical.choose (hcover j))
    isLocalPrimitive := fun j => P₁.isLocalPrimitive (Classical.choose (hcover j))
    subset_cover := fun j =>
      (Set.image_mono (Classical.choose_spec (hcover j))).trans
        (P₁.subset_cover (Classical.choose (hcover j)))
  }
  have mkRef : ∀ (P : AdaptedPartition S γ), (∀ k, P.t k ∈ A) → Nonempty (Refinement P Q) := by
    intro P hPA
    have hex : ∀ k, ∃ j : Fin (m + 1), e j = P.t k := fun k => by
      rw [← Set.mem_range, he_range]; exact hPA k
    let idx : Fin (P.n + 1) → Fin (m + 1) := fun k => Classical.choose (hex k)
    have hidx : ∀ k, e (idx k) = P.t k := fun k => Classical.choose_spec (hex k)
    exact ⟨{
      idx := idx
      monotone := fun k₁ k₂ hle => e.le_iff_le.mp (by rw [hidx, hidx]; exact P.monotone hle)
      map_zero := e.injective (by rw [hidx, P.start_eq, he_zero])
      map_last := e.injective (by rw [hidx, P.end_eq, he_last])
      t_eq := hidx
    }⟩
  exact ⟨Q, mkRef P₁ hP1A, mkRef P₂ hP2A⟩

/-- Any two `AdaptedPartition`s of the same path `γ` yield the same increment sum. -/
theorem sum_eq (P₁ P₂ : AdaptedPartition S γ) : P₁.sum = P₂.sum := by
  obtain ⟨Q, ⟨R₁⟩, ⟨R₂⟩⟩ := exists_commonRefinement P₁ P₂
  exact (sum_eq_of_refinement R₁).trans (sum_eq_of_refinement R₂).symm

end AdaptedPartition

/-- Lebesgue-number existence of an `AdaptedPartition` for any continuous path `γ : Path a b`. -/
theorem exists_adaptedPartition (S : LocallyExactSystem X) {a b : X} (γ : Path a b) :
    Nonempty (AdaptedPartition S γ) := by
  let ι := {p : Set X × (X → ℝ) // S.IsLocalPrimitive p.1 p.2}
  let c : ι → Set I := fun p => γ ⁻¹' p.1.1
  have hc₁ : ∀ i : ι, IsOpen (c i) := fun i =>
    (S.isOpen_of_isLocalPrimitive i.2).preimage γ.continuous
  have hc₂ : (Set.univ : Set I) ⊆ ⋃ i : ι, c i := by
    intro s _
    obtain ⟨U, f, hsU, hUf⟩ := S.exists_local (γ s)
    exact Set.mem_iUnion.mpr ⟨⟨(U, f), hUf⟩, hsU⟩
  obtain ⟨t, ht0, hmono, ⟨n, hn⟩, hcov⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hc₁ hc₂
  refine ⟨{
    n := n
    t := fun k => t k.val
    monotone := fun i j hij => hmono hij
    start_eq := ht0
    end_eq := hn n le_rfl
    U := fun k => (Classical.choose (hcov k.val)).1.1
    f := fun k => (Classical.choose (hcov k.val)).1.2
    isLocalPrimitive := fun k => (Classical.choose (hcov k.val)).2
    subset_cover := fun k => by
      rw [Set.image_subset_iff]
      exact Classical.choose_spec (hcov k.val)
  }⟩

end LocallyExactDefs

section PathIntegral

variable {X : Type*} [TopologicalSpace X]

namespace LocallyExactSystem

/-- The line integral of a `LocallyExactSystem S` along an arbitrary continuous path `γ : Path a b`,
defined via any Lebesgue-number adapted partition and independent of all choices. -/
noncomputable def pathIntegral (S : LocallyExactSystem X) {a b : X} (γ : Path a b) : ℝ :=
  (Classical.choice (exists_adaptedPartition S γ)).sum

/-- The line integral equals the increment sum of any `AdaptedPartition`. -/
theorem pathIntegral_eq_sum (S : LocallyExactSystem X) {a b : X} {γ : Path a b}
    (P : AdaptedPartition S γ) : S.pathIntegral γ = P.sum :=
  AdaptedPartition.sum_eq _ P

/-- If `γ` lies in the domain `U` of a single local primitive `f`, then `S.pathIntegral γ = f b - f a`. -/
theorem pathIntegral_of_isLocalPrimitive (S : LocallyExactSystem X) {a b : X} (γ : Path a b)
    {U : Set X} {f : X → ℝ} (hU : S.IsLocalPrimitive U f) (hγ : Set.range γ ⊆ U) :
    S.pathIntegral γ = f b - f a := by
  rw [S.pathIntegral_eq_sum (AdaptedPartition.single hU hγ), AdaptedPartition.sum_single]

@[simp]
theorem pathIntegral_refl (S : LocallyExactSystem X) (a : X) :
    S.pathIntegral (Path.refl a) = 0 := by
  obtain ⟨U, f, haU, hUf⟩ := S.exists_local a
  have hrange : Set.range (Path.refl a) ⊆ U := by
    rintro _ ⟨_, rfl⟩; exact haU
  rw [S.pathIntegral_of_isLocalPrimitive (Path.refl a) hUf hrange, sub_self]

@[simp]
theorem pathIntegral_cast (S : LocallyExactSystem X) {a b a' b' : X} (γ : Path a b)
    (ha : a' = a) (hb : b' = b) :
    S.pathIntegral (γ.cast ha hb) = S.pathIntegral γ := by
  subst ha; subst hb; rfl

/-- Additivity of the line integral under path concatenation `Path.trans`. -/
theorem pathIntegral_trans (S : LocallyExactSystem X) {a b c : X}
    (γ₁ : Path a b) (γ₂ : Path b c) :
    S.pathIntegral (γ₁.trans γ₂) = S.pathIntegral γ₁ + S.pathIntegral γ₂ := by
  obtain ⟨P₁⟩ := exists_adaptedPartition S γ₁
  obtain ⟨P₂⟩ := exists_adaptedPartition S γ₂
  let halfLeft : I → I := fun s => ⟨(s : ℝ) / 2, by
    have := s.2.1; have := s.2.2; constructor <;> linarith⟩
  let halfRight : I → I := fun s => ⟨((s : ℝ) + 1) / 2, by
    have := s.2.1; have := s.2.2; constructor <;> linarith⟩
  let tComb : Fin (P₁.n + P₂.n + 1) → I := fun k =>
    if hk : k.val ≤ P₁.n then
      halfLeft (P₁.t ⟨k.val, Nat.lt_succ_of_le hk⟩)
    else
      halfRight (P₂.t ⟨k.val - P₁.n, by omega⟩)
  have htComb_mono : Monotone tComb := by
    intro i j hij
    dsimp only [tComb]
    split_ifs with hi hj hj
    · change ((P₁.t ⟨i.val, _⟩ : ℝ) / 2) ≤ ((P₁.t ⟨j.val, _⟩ : ℝ) / 2)
      have h : (P₁.t ⟨i.val, Nat.lt_succ_of_le hi⟩ : ℝ) ≤ P₁.t ⟨j.val, Nat.lt_succ_of_le hj⟩ :=
        P₁.monotone hij
      linarith
    · change ((P₁.t ⟨i.val, _⟩ : ℝ) / 2) ≤ (((P₂.t ⟨j.val - P₁.n, _⟩ : ℝ) + 1) / 2)
      have h1 : (P₁.t ⟨i.val, Nat.lt_succ_of_le hi⟩ : ℝ) ≤ 1 := unitInterval.le_one _
      have h2 : (0 : ℝ) ≤ P₂.t ⟨j.val - P₁.n, by omega⟩ := unitInterval.nonneg _
      linarith
    · omega
    · change (((P₂.t ⟨i.val - P₁.n, _⟩ : ℝ) + 1) / 2) ≤ (((P₂.t ⟨j.val - P₁.n, _⟩ : ℝ) + 1) / 2)
      have h : (P₂.t ⟨i.val - P₁.n, by omega⟩ : ℝ) ≤ P₂.t ⟨j.val - P₁.n, by omega⟩ :=
        P₂.monotone (Nat.sub_le_sub_right hij P₁.n)
      linarith
  have htComb_start : tComb 0 = 0 := by
    simp only [tComb, Fin.val_zero, Nat.zero_le]
    apply Subtype.ext
    change (P₁.t 0 : ℝ) / 2 = 0
    simp [P₁.start_eq]
  have htComb_end : tComb (Fin.last (P₁.n + P₂.n)) = 1 := by
    dsimp only [tComb, Fin.val_last]
    split_ifs with h
    · have hP2 : P₂.n = 0 := by omega
      have h01 : (0 : I) = 1 := by
        rw [← P₂.start_eq, ← P₂.end_eq]
        congr 1; ext; simp [hP2]
      exact (zero_ne_one (congrArg Subtype.val h01)).elim
    · apply Subtype.ext
      have hsub : P₁.n + P₂.n - P₁.n = P₂.n := Nat.add_sub_cancel_left P₁.n P₂.n
      change ((P₂.t ⟨P₁.n + P₂.n - P₁.n, _⟩ : ℝ) + 1) / 2 = 1
      have hlast : (⟨P₁.n + P₂.n - P₁.n, by omega⟩ : Fin (P₂.n + 1)) = Fin.last P₂.n :=
        Fin.ext hsub
      rw [hlast, P₂.end_eq]
      norm_num
  have htrans_left : ∀ s : I, (γ₁.trans γ₂) (halfLeft s) = γ₁ s := by
    intro s
    rw [Path.trans_apply]
    split_ifs with hle
    · congr 1
      apply Subtype.ext
      change 2 * ((s : ℝ) / 2) = s
      ring
    · exfalso
      apply hle
      change (s : ℝ) / 2 ≤ 1 / 2
      linarith [s.2.2]
  have htrans_right : ∀ s : I, (γ₁.trans γ₂) (halfRight s) = γ₂ s := by
    intro s
    rw [Path.trans_apply]
    split_ifs with hle
    · have hs0_real : (s : ℝ) = 0 := by
        have : ((s : ℝ) + 1) / 2 ≤ 1 / 2 := hle
        linarith [s.2.1]
      have hhr : (halfRight s : ℝ) = ((s : ℝ) + 1) / 2 := rfl
      have h1 : (⟨2 * (halfRight s : ℝ), by constructor <;> linarith [s.2.1, s.2.2, hhr]⟩ : I) = 1 := by
        apply Subtype.ext; change 2 * (((s : ℝ) + 1) / 2) = 1; linarith
      have hs0 : s = 0 := Subtype.ext hs0_real
      rw [h1, hs0, γ₁.target, γ₂.source]
    · congr 1
      apply Subtype.ext
      change 2 * (((s : ℝ) + 1) / 2) - 1 = s
      ring
  let PComb : AdaptedPartition S (γ₁.trans γ₂) := {
    n := P₁.n + P₂.n
    t := tComb
    monotone := htComb_mono
    start_eq := htComb_start
    end_eq := htComb_end
    U := fun k => if hk : k.val < P₁.n then P₁.U ⟨k.val, hk⟩ else P₂.U ⟨k.val - P₁.n, by omega⟩
    f := fun k => if hk : k.val < P₁.n then P₁.f ⟨k.val, hk⟩ else P₂.f ⟨k.val - P₁.n, by omega⟩
    isLocalPrimitive := fun k => by
      split_ifs with hk
      · exact P₁.isLocalPrimitive ⟨k.val, hk⟩
      · exact P₂.isLocalPrimitive ⟨k.val - P₁.n, by omega⟩
    subset_cover := fun k => by
      split_ifs with hk
      · rintro x ⟨u, hu, rfl⟩
        have h0 : tComb k.castSucc = halfLeft (P₁.t ⟨k.val, Nat.lt_succ_of_lt hk⟩) := by
          simp [tComb, Nat.le_of_lt hk]
        have h1 : tComb k.succ = halfLeft (P₁.t ⟨k.val + 1, Nat.succ_lt_succ hk⟩) := by
          simp [tComb, Nat.succ_le_of_lt hk]
        rw [h0, h1] at hu
        have hu1 : (u : ℝ) ≤ 1 / 2 := le_trans hu.2 (by
          change (P₁.t _ : ℝ) / 2 ≤ 1 / 2
          linarith [unitInterval.le_one (P₁.t ⟨k.val + 1, Nat.succ_lt_succ hk⟩)])
        let v : I := ⟨2 * (u : ℝ), by constructor <;> linarith [u.2.1, hu1]⟩
        have huv : halfLeft v = u := by apply Subtype.ext; change 2 * (u : ℝ) / 2 = u; ring
        have hv_mem : v ∈ Set.Icc (P₁.t ⟨k.val, Nat.lt_succ_of_lt hk⟩) (P₁.t ⟨k.val + 1, Nat.succ_lt_succ hk⟩) := by
          have ha : (P₁.t ⟨k.val, Nat.lt_succ_of_lt hk⟩ : ℝ) / 2 ≤ u := hu.1
          have hb : (u : ℝ) ≤ (P₁.t ⟨k.val + 1, Nat.succ_lt_succ hk⟩ : ℝ) / 2 := hu.2
          exact ⟨by change _ ≤ 2 * (u : ℝ); linarith, by change 2 * (u : ℝ) ≤ _; linarith⟩
        rw [← huv, htrans_left v]
        exact P₁.subset_cover ⟨k.val, hk⟩ ⟨v, hv_mem, rfl⟩
      · rintro x ⟨u, hu, rfl⟩
        have hk_ge : P₁.n ≤ k.val := not_lt.mp hk
        have h0 : tComb k.castSucc = halfRight (P₂.t ⟨k.val - P₁.n, by omega⟩) := by
          dsimp only [tComb, Fin.val_castSucc]
          split_ifs with hle
          · have hkeq : k.val = P₁.n := le_antisymm hle hk_ge
            apply Subtype.ext
            have hlast : (⟨k.val, Nat.lt_succ_of_le hle⟩ : Fin (P₁.n + 1)) = Fin.last P₁.n := Fin.ext hkeq
            have hzero : (⟨k.val - P₁.n, by omega⟩ : Fin (P₂.n + 1)) = 0 := Fin.ext (by simp [hkeq])
            change (P₁.t ⟨k.val, Nat.lt_succ_of_le hle⟩ : ℝ) / 2 = ((P₂.t ⟨k.val - P₁.n, by omega⟩ : ℝ) + 1) / 2
            rw [hlast, hzero, P₁.end_eq, P₂.start_eq]
            norm_num
          · rfl
        have h1 : tComb k.succ = halfRight (P₂.t ⟨k.val - P₁.n + 1, by omega⟩) := by
          dsimp only [tComb, Fin.val_succ]
          split_ifs with hle
          · omega
          · congr 2; exact Fin.ext (by simp; omega)
        rw [h0, h1] at hu
        have hu1 : (1 / 2 : ℝ) ≤ u := le_trans (by
          change 1 / 2 ≤ ((P₂.t _ : ℝ) + 1) / 2
          linarith [unitInterval.nonneg (P₂.t ⟨k.val - P₁.n, by omega⟩)]) hu.1
        let v : I := ⟨2 * (u : ℝ) - 1, by constructor <;> linarith [hu1, u.2.2]⟩
        have huv : halfRight v = u := by apply Subtype.ext; change (2 * (u : ℝ) - 1 + 1) / 2 = u; ring
        have hv_mem : v ∈ Set.Icc (P₂.t ⟨k.val - P₁.n, by omega⟩) (P₂.t ⟨k.val - P₁.n + 1, by omega⟩) := by
          have ha : ((P₂.t ⟨k.val - P₁.n, by omega⟩ : ℝ) + 1) / 2 ≤ u := hu.1
          have hb : (u : ℝ) ≤ ((P₂.t ⟨k.val - P₁.n + 1, by omega⟩ : ℝ) + 1) / 2 := hu.2
          exact ⟨by change _ ≤ 2 * (u : ℝ) - 1; linarith, by change 2 * (u : ℝ) - 1 ≤ _; linarith⟩
        rw [← huv, htrans_right v]
        exact P₂.subset_cover ⟨k.val - P₁.n, by omega⟩ ⟨v, hv_mem, rfl⟩
  }
  rw [S.pathIntegral_eq_sum PComb, S.pathIntegral_eq_sum P₁, S.pathIntegral_eq_sum P₂]
  unfold AdaptedPartition.sum
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (Fin.castAdd P₂.n k).val < P₁.n := k.isLt
    have h0 : tComb (Fin.castAdd P₂.n k).castSucc = halfLeft (P₁.t k.castSucc) := by
      simp only [tComb, Fin.val_castSucc, Fin.val_castAdd, Nat.le_of_lt k.isLt, dite_true]
      rfl
    have h1 : tComb (Fin.castAdd P₂.n k).succ = halfLeft (P₁.t k.succ) := by
      simp only [tComb, Fin.val_succ, Fin.val_castAdd, Nat.succ_le_of_lt k.isLt, dite_true]
      rfl
    simp only [PComb, hk, dite_true, h0, h1, htrans_left]
    rfl
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hk : ¬ (Fin.natAdd P₁.n k).val < P₁.n := by simp
    have h0 : tComb (Fin.natAdd P₁.n k).castSucc = halfRight (P₂.t k.castSucc) := by
      dsimp only [tComb, Fin.val_castSucc, Fin.val_natAdd]
      split_ifs with hle
      · have hk0 : k.val = 0 := by omega
        apply Subtype.ext
        have hlast : (⟨P₁.n + k.val, Nat.lt_succ_of_le hle⟩ : Fin (P₁.n + 1)) = Fin.last P₁.n :=
          Fin.ext (by simp [hk0])
        have hzero : k.castSucc = 0 := Fin.ext hk0
        change (P₁.t ⟨P₁.n + k.val, Nat.lt_succ_of_le hle⟩ : ℝ) / 2 = ((P₂.t k.castSucc : ℝ) + 1) / 2
        rw [hlast, hzero, P₁.end_eq, P₂.start_eq]
        norm_num
      · congr 2; exact Fin.ext (by simp)
    have h1 : tComb (Fin.natAdd P₁.n k).succ = halfRight (P₂.t k.succ) := by
      dsimp only [tComb, Fin.val_succ, Fin.val_natAdd]
      split_ifs with hle
      · omega
      · congr 2; exact Fin.ext (by simp [Nat.add_assoc])
    simp only [PComb, hk, dite_false, h0, h1, htrans_right]
    simp

/-- Sign reversal of the line integral under path reversal `Path.symm`. -/
theorem pathIntegral_symm (S : LocallyExactSystem X) {a b : X} (γ : Path a b) :
    S.pathIntegral γ.symm = - S.pathIntegral γ := by
  obtain ⟨P⟩ := exists_adaptedPartition S γ
  let tRev : Fin (P.n + 1) → I := fun k => unitInterval.symm (P.t k.rev)
  have htRev_mono : Monotone tRev := by
    intro i j hij
    change (1 - (P.t i.rev : ℝ)) ≤ (1 - (P.t j.rev : ℝ))
    have hrev : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
    have hmono : (P.t j.rev : ℝ) ≤ P.t i.rev := P.monotone hrev
    linarith
  have htRev_start : tRev 0 = 0 := by
    change unitInterval.symm (P.t (Fin.rev 0)) = 0
    rw [Fin.rev_zero, P.end_eq]
    exact unitInterval.symm_one
  have htRev_end : tRev (Fin.last P.n) = 1 := by
    change unitInterval.symm (P.t (Fin.rev (Fin.last P.n))) = 1
    rw [Fin.rev_last, P.start_eq]
    exact unitInterval.symm_zero
  let PRev : AdaptedPartition S γ.symm := {
    n := P.n
    t := tRev
    monotone := htRev_mono
    start_eq := htRev_start
    end_eq := htRev_end
    U := fun k => P.U k.rev
    f := fun k => P.f k.rev
    isLocalPrimitive := fun k => P.isLocalPrimitive k.rev
    subset_cover := fun k => by
      rintro x ⟨u, hu, rfl⟩
      rw [Path.symm_apply]
      refine P.subset_cover k.rev ⟨unitInterval.symm u, ?_, rfl⟩
      have h1 : (1 - (P.t k.castSucc.rev : ℝ)) ≤ u := hu.1
      have h2 : (u : ℝ) ≤ 1 - (P.t k.succ.rev : ℝ) := hu.2
      have hrev1 : k.castSucc.rev = k.rev.succ := Fin.rev_castSucc k
      have hrev2 : k.succ.rev = k.rev.castSucc := Fin.rev_succ k
      rw [hrev1] at h1
      rw [hrev2] at h2
      exact ⟨by change (P.t k.rev.castSucc : ℝ) ≤ 1 - u; linarith,
        by change (1 - (u : ℝ)) ≤ P.t k.rev.succ; linarith⟩
  }
  rw [S.pathIntegral_eq_sum PRev, S.pathIntegral_eq_sum P]
  unfold AdaptedPartition.sum
  rw [← Finset.sum_neg_distrib,
    ← Equiv.sum_comp Fin.revPerm (fun k => -(P.f k (γ (P.t k.succ)) - P.f k (γ (P.t k.castSucc))))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [PRev, tRev, Fin.revPerm_apply, Path.symm_apply, Function.comp_apply,
    unitInterval.symm_symm, Fin.rev_castSucc, Fin.rev_succ]
  ring

end LocallyExactSystem

end PathIntegral

section HomotopyInvariance

variable {X : Type*} [TopologicalSpace X]

namespace LocallyExactSystem

/-- **Boundary Identity for Continuous Squares**: for any continuous square `H : C(I × I, X)`,
the line integrals of a `LocallyExactSystem S` around the four edges satisfy
`I(top) - I(bottom) = I(left) - I(right)`. -/
theorem pathIntegral_square_boundary (S : LocallyExactSystem X) (H : C(I × I, X)) :
    S.pathIntegral (SeifertVanKampen.squareTop H) - S.pathIntegral (SeifertVanKampen.squareBottom H) =
      S.pathIntegral (SeifertVanKampen.squareLeft H) - S.pathIntegral (SeifertVanKampen.squareRight H) := by
  let ι := {p : Set X × (X → ℝ) // S.IsLocalPrimitive p.1 p.2}
  let c : ι → Set (I × I) := fun p => H ⁻¹' p.1.1
  have hc₁ : ∀ i : ι, IsOpen (c i) := fun i =>
    (S.isOpen_of_isLocalPrimitive i.2).preimage H.continuous
  have hc₂ : (Set.univ : Set (I × I)) ⊆ ⋃ i : ι, c i := by
    intro p _
    obtain ⟨U, f, hpU, hUf⟩ := S.exists_local (H p)
    exact Set.mem_iUnion.mpr ⟨⟨(U, f), hUf⟩, hpU⟩
  obtain ⟨t, ht0, hmono, ⟨n, hn⟩, hcov⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self hc₁ hc₂
  let tFin : Fin (n + 1) → I := fun k => t k.val
  have htFin_mono : Monotone tFin := fun _ _ hij => hmono hij
  have htFin_start : tFin 0 = 0 := ht0
  have htFin_end : tFin (Fin.last n) = 1 := hn n le_rfl
  have hn_pos : 0 < n := by
    by_contra h
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
    have h01 : (0 : I) = 1 := by
      rw [← htFin_start, ← htFin_end]
      congr 1; ext; simp [hn0]
    exact zero_ne_one (congrArg Subtype.val h01)
  let cellU : Fin n → Fin n → Set X := fun i j => (Classical.choose (hcov i.val j.val)).1.1
  let cellf : Fin n → Fin n → X → ℝ := fun i j => (Classical.choose (hcov i.val j.val)).1.2
  have hcell_prim : ∀ i j : Fin n, S.IsLocalPrimitive (cellU i j) (cellf i j) :=
    fun i j => (Classical.choose (hcov i.val j.val)).2
  have hcell_sub : ∀ i j : Fin n,
      H '' (Set.Icc (tFin i.castSucc) (tFin i.succ) ×ˢ Set.Icc (tFin j.castSucc) (tFin j.succ)) ⊆
        cellU i j := by
    intro i j
    rw [Set.image_subset_iff]
    exact Classical.choose_spec (hcov i.val j.val)
  let horiz : ∀ i : Fin (n + 1), Path (H (tFin i, 0)) (H (tFin i, 1)) := fun i => {
    toFun := fun u => H (tFin i, u)
    continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
    source' := rfl
    target' := rfl
  }
  let vert : ∀ j : Fin (n + 1), Path (H (0, tFin j)) (H (1, tFin j)) := fun j => {
    toFun := fun s => H (s, tFin j)
    continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
    source' := rfl
    target' := rfl
  }
  have hrow_sum : ∀ (i : Fin n),
      S.pathIntegral (horiz i.castSucc) =
        ∑ j : Fin n, (cellf i j (H (tFin i.castSucc, tFin j.succ)) -
          cellf i j (H (tFin i.castSucc, tFin j.castSucc))) ∧
      S.pathIntegral (horiz i.succ) =
        ∑ j : Fin n, (cellf i j (H (tFin i.succ, tFin j.succ)) -
          cellf i j (H (tFin i.succ, tFin j.castSucc))) := by
    intro i
    let Ptop : AdaptedPartition S (horiz i.castSucc) := {
      n := n
      t := tFin
      monotone := htFin_mono
      start_eq := htFin_start
      end_eq := htFin_end
      U := fun j => cellU i j
      f := fun j => cellf i j
      isLocalPrimitive := fun j => hcell_prim i j
      subset_cover := fun j => by
        rintro x ⟨u, hu, rfl⟩
        exact hcell_sub i j ⟨(tFin i.castSucc, u),
          ⟨left_mem_Icc.mpr (htFin_mono (Fin.castSucc_le_succ i)), hu⟩, rfl⟩
    }
    let Pbot : AdaptedPartition S (horiz i.succ) := {
      n := n
      t := tFin
      monotone := htFin_mono
      start_eq := htFin_start
      end_eq := htFin_end
      U := fun j => cellU i j
      f := fun j => cellf i j
      isLocalPrimitive := fun j => hcell_prim i j
      subset_cover := fun j => by
        rintro x ⟨u, hu, rfl⟩
        exact hcell_sub i j ⟨(tFin i.succ, u),
          ⟨right_mem_Icc.mpr (htFin_mono (Fin.castSucc_le_succ i)), hu⟩, rfl⟩
    }
    exact ⟨S.pathIntegral_eq_sum Ptop, S.pathIntegral_eq_sum Pbot⟩
  let col0 : Fin n := ⟨0, hn_pos⟩
  let colLast : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩
  have hcol0_cast : col0.castSucc = 0 := rfl
  have hcolLast_succ : colLast.succ = Fin.last n := Fin.ext (by simp [colLast, Nat.sub_add_cancel hn_pos])
  have hleft_sum : S.pathIntegral (vert 0) =
      ∑ i : Fin n, (cellf i col0 (H (tFin i.succ, tFin 0)) -
        cellf i col0 (H (tFin i.castSucc, tFin 0))) := by
    let Pleft : AdaptedPartition S (vert 0) := {
      n := n
      t := tFin
      monotone := htFin_mono
      start_eq := htFin_start
      end_eq := htFin_end
      U := fun i => cellU i col0
      f := fun i => cellf i col0
      isLocalPrimitive := fun i => hcell_prim i col0
      subset_cover := fun i => by
        rintro x ⟨s, hs, rfl⟩
        exact hcell_sub i col0 ⟨(s, tFin 0),
          ⟨hs, by rw [hcol0_cast]; exact left_mem_Icc.mpr (htFin_mono (Fin.castSucc_le_succ col0))⟩,
          rfl⟩
    }
    exact S.pathIntegral_eq_sum Pleft
  have hright_sum : S.pathIntegral (vert (Fin.last n)) =
      ∑ i : Fin n, (cellf i colLast (H (tFin i.succ, tFin (Fin.last n))) -
        cellf i colLast (H (tFin i.castSucc, tFin (Fin.last n)))) := by
    let Pright : AdaptedPartition S (vert (Fin.last n)) := {
      n := n
      t := tFin
      monotone := htFin_mono
      start_eq := htFin_start
      end_eq := htFin_end
      U := fun i => cellU i colLast
      f := fun i => cellf i colLast
      isLocalPrimitive := fun i => hcell_prim i colLast
      subset_cover := fun i => by
        rintro x ⟨s, hs, rfl⟩
        exact hcell_sub i colLast ⟨(s, tFin (Fin.last n)),
          ⟨hs, by rw [← hcolLast_succ]; exact right_mem_Icc.mpr (htFin_mono (Fin.castSucc_le_succ colLast))⟩,
          rfl⟩
    }
    exact S.pathIntegral_eq_sum Pright
  have hvert_compat : ∀ (i : Fin n) (j : Fin n),
      (h : j.val + 1 < n) →
      cellf i j (H (tFin i.succ, tFin j.succ)) - cellf i j (H (tFin i.castSucc, tFin j.succ)) =
      cellf i ⟨j.val + 1, h⟩ (H (tFin i.succ, tFin j.succ)) -
        cellf i ⟨j.val + 1, h⟩ (H (tFin i.castSucc, tFin j.succ)) := by
    intro i j hj
    let j' : Fin n := ⟨j.val + 1, hj⟩
    have hj_eq : j'.castSucc = j.succ := Fin.ext rfl
    have hsub1 : (vert j.succ) '' Set.Icc (tFin i.castSucc) (tFin i.succ) ⊆ cellU i j := by
      rintro x ⟨s, hs, rfl⟩
      exact hcell_sub i j ⟨(s, tFin j.succ),
        ⟨hs, right_mem_Icc.mpr (htFin_mono (Fin.castSucc_le_succ j))⟩, rfl⟩
    have hsub2 : (vert j.succ) '' Set.Icc (tFin i.castSucc) (tFin i.succ) ⊆ cellU i j' := by
      rintro x ⟨s, hs, rfl⟩
      exact hcell_sub i j' ⟨(s, tFin j.succ),
        ⟨hs, by rw [← hj_eq]; exact left_mem_Icc.mpr (htFin_mono (Fin.castSucc_le_succ j'))⟩, rfl⟩
    exact S.increment_eq_of_isLocalPrimitive (vert j.succ)
      (htFin_mono (Fin.castSucc_le_succ i)) (hcell_prim i j) (hcell_prim i j') hsub1 hsub2
  have hrow_step : ∀ i : Fin n,
      S.pathIntegral (horiz i.castSucc) - S.pathIntegral (horiz i.succ) =
      (cellf i col0 (H (tFin i.succ, tFin 0)) - cellf i col0 (H (tFin i.castSucc, tFin 0))) -
      (cellf i colLast (H (tFin i.succ, tFin (Fin.last n))) -
        cellf i colLast (H (tFin i.castSucc, tFin (Fin.last n)))) := by
    intro i
    rw [(hrow_sum i).1, (hrow_sum i).2, ← Finset.sum_sub_distrib]
    let V : Fin (n + 1) → ℝ := fun k =>
      if hk : k.val < n then
        cellf i ⟨k.val, hk⟩ (H (tFin i.succ, tFin k)) -
          cellf i ⟨k.val, hk⟩ (H (tFin i.castSucc, tFin k))
      else
        cellf i colLast (H (tFin i.succ, tFin k)) -
          cellf i colLast (H (tFin i.castSucc, tFin k))
    have hcell_eq : ∀ j : Fin n,
        (cellf i j (H (tFin i.castSucc, tFin j.succ)) - cellf i j (H (tFin i.castSucc, tFin j.castSucc))) -
        (cellf i j (H (tFin i.succ, tFin j.succ)) - cellf i j (H (tFin i.succ, tFin j.castSucc))) =
        V j.castSucc - V j.succ := by
      intro j
      have hL : V j.castSucc =
          cellf i j (H (tFin i.succ, tFin j.castSucc)) -
            cellf i j (H (tFin i.castSucc, tFin j.castSucc)) := by
        simp [V, j.isLt]
      have hR : V j.succ =
          cellf i j (H (tFin i.succ, tFin j.succ)) -
            cellf i j (H (tFin i.castSucc, tFin j.succ)) := by
        dsimp only [V, Fin.val_succ]
        split_ifs with hj
        · exact (hvert_compat i j hj).symm
        · have hj_eq : j = colLast := Fin.ext (by have := j.isLt; simp [colLast]; omega)
          subst hj_eq
          rfl
      rw [hL, hR]
      ring
    rw [Finset.sum_congr rfl fun j _ => hcell_eq j]
    have htel : ∑ j : Fin n, (V j.castSucc - V j.succ) = V 0 - V (Fin.last n) := by
      have hneg : ∑ j : Fin n, (V j.castSucc - V j.succ) = - ∑ j : Fin n, (V j.succ - V j.castSucc) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hneg, sum_fin_sub]
      ring
    rw [htel]
    have hV0 : V 0 = cellf i col0 (H (tFin i.succ, tFin 0)) - cellf i col0 (H (tFin i.castSucc, tFin 0)) := by
      simp [V, hn_pos, col0]
    have hVlast : V (Fin.last n) =
        cellf i colLast (H (tFin i.succ, tFin (Fin.last n))) -
          cellf i colLast (H (tFin i.castSucc, tFin (Fin.last n))) := by
      simp [V]
    rw [hV0, hVlast]
  have hsum_rows : ∑ i : Fin n, (S.pathIntegral (horiz i.castSucc) - S.pathIntegral (horiz i.succ)) =
      S.pathIntegral (horiz 0) - S.pathIntegral (horiz (Fin.last n)) := by
    have hneg : ∑ i : Fin n, (S.pathIntegral (horiz i.castSucc) - S.pathIntegral (horiz i.succ)) =
        - ∑ i : Fin n, (S.pathIntegral (horiz i.succ) - S.pathIntegral (horiz i.castSucc)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hneg, sum_fin_sub (fun k => S.pathIntegral (horiz k))]
    ring
  have hmain : S.pathIntegral (horiz 0) - S.pathIntegral (horiz (Fin.last n)) =
      S.pathIntegral (vert 0) - S.pathIntegral (vert (Fin.last n)) := by
    rw [← hsum_rows, Finset.sum_congr rfl fun i _ => hrow_step i, Finset.sum_sub_distrib,
      hleft_sum, hright_sum]
  have htop_eq : S.pathIntegral (horiz 0) = S.pathIntegral (SeifertVanKampen.squareTop H) := by
    have hcast : horiz 0 = (SeifertVanKampen.squareTop H).cast (by simp [htFin_start]) (by simp [htFin_start]) := by
      ext u; simp [horiz, SeifertVanKampen.squareTop, htFin_start]
    rw [hcast, S.pathIntegral_cast]
  have hbot_eq : S.pathIntegral (horiz (Fin.last n)) = S.pathIntegral (SeifertVanKampen.squareBottom H) := by
    have hcast : horiz (Fin.last n) = (SeifertVanKampen.squareBottom H).cast (by simp [htFin_end]) (by simp [htFin_end]) := by
      ext u; simp [horiz, SeifertVanKampen.squareBottom, htFin_end]
    rw [hcast, S.pathIntegral_cast]
  have hleft_eq : S.pathIntegral (vert 0) = S.pathIntegral (SeifertVanKampen.squareLeft H) := by
    have hcast : vert 0 = (SeifertVanKampen.squareLeft H).cast (by simp [htFin_start]) (by simp [htFin_start]) := by
      ext s; simp [vert, SeifertVanKampen.squareLeft, htFin_start]
    rw [hcast, S.pathIntegral_cast]
  have hright_eq : S.pathIntegral (vert (Fin.last n)) = S.pathIntegral (SeifertVanKampen.squareRight H) := by
    have hcast : vert (Fin.last n) = (SeifertVanKampen.squareRight H).cast (by simp [htFin_end]) (by simp [htFin_end]) := by
      ext s; simp [vert, SeifertVanKampen.squareRight, htFin_end]
    rw [hcast, S.pathIntegral_cast]
  linarith [hmain, htop_eq, hbot_eq, hleft_eq, hright_eq]

/-- **Homotopy Invariance (Explicit Homotopy)**: if `H : Path.Homotopy γ₀ γ₁` is a path homotopy
fixing endpoints, then `S.pathIntegral γ₀ = S.pathIntegral γ₁`. -/
theorem pathIntegral_eq_of_homotopy (S : LocallyExactSystem X) {a b : X}
    {γ₀ γ₁ : Path a b} (H : Path.Homotopy γ₀ γ₁) :
    S.pathIntegral γ₀ = S.pathIntegral γ₁ := by
  let Hc : C(I × I, X) := H.toContinuousMap
  have hbd := S.pathIntegral_square_boundary Hc
  have htop : SeifertVanKampen.squareTop Hc = γ₀.cast (by simp [Hc]) (by simp [Hc]) := by
    ext t; simp [SeifertVanKampen.squareTop, Hc]
  have hbot : SeifertVanKampen.squareBottom Hc = γ₁.cast (by simp [Hc]) (by simp [Hc]) := by
    ext t; simp [SeifertVanKampen.squareBottom, Hc]
  have hleft : SeifertVanKampen.squareLeft Hc = (Path.refl a).cast (by simp [Hc]) (by simp [Hc]) := by
    ext s; simp [SeifertVanKampen.squareLeft, Hc]
  have hright : SeifertVanKampen.squareRight Hc = (Path.refl b).cast (by simp [Hc]) (by simp [Hc]) := by
    ext s; simp [SeifertVanKampen.squareRight, Hc]
  rw [htop, hbot, hleft, hright, S.pathIntegral_cast, S.pathIntegral_cast,
    S.pathIntegral_cast, S.pathIntegral_cast, S.pathIntegral_refl, S.pathIntegral_refl] at hbd
  linarith

/-- **Homotopy Invariance**: homotopic paths have the same line integral. -/
theorem pathIntegral_eq_of_homotopic (S : LocallyExactSystem X) {a b : X}
    {γ₀ γ₁ : Path a b} (h : Path.Homotopic γ₀ γ₁) :
    S.pathIntegral γ₀ = S.pathIntegral γ₁ :=
  Nonempty.elim h fun H => S.pathIntegral_eq_of_homotopy H

/-- **Free Homotopy Invariance for Loops**: freely homotopic loops have the same period. -/
theorem pathIntegral_eq_of_freeLoopHomotopy (S : LocallyExactSystem X) {a₀ a₁ : X}
    {γ₀ : Path a₀ a₀} {γ₁ : Path a₁ a₁} (H : C(I × I, X))
    (h0 : ∀ t, H (0, t) = γ₀ t) (h1 : ∀ t, H (1, t) = γ₁ t)
    (hloop : ∀ s, H (s, 0) = H (s, 1)) :
    S.pathIntegral γ₀ = S.pathIntegral γ₁ := by
  have hbd := S.pathIntegral_square_boundary H
  have htop : SeifertVanKampen.squareTop H = γ₀.cast (by simpa using h0 0) (by simpa using h0 1) := by
    ext t; exact h0 t
  have hbot : SeifertVanKampen.squareBottom H = γ₁.cast (by simpa using h1 0) (by simpa using h1 1) := by
    ext t; exact h1 t
  have hlr : SeifertVanKampen.squareLeft H = (SeifertVanKampen.squareRight H).cast (hloop 0) (hloop 1) := by
    ext s; exact hloop s
  rw [htop, hbot, hlr, S.pathIntegral_cast, S.pathIntegral_cast, S.pathIntegral_cast] at hbd
  linarith

/-- Descent of `S.pathIntegral` to homotopy classes `Path.Homotopic.Quotient a b`. -/
noncomputable def pathIntegralQuot (S : LocallyExactSystem X) {a b : X} :
    Path.Homotopic.Quotient a b → ℝ :=
  Quotient.lift (S.pathIntegral) (fun _ _ h => S.pathIntegral_eq_of_homotopic h)

@[simp]
theorem pathIntegralQuot_mk (S : LocallyExactSystem X) {a b : X} (γ : Path a b) :
    S.pathIntegralQuot ⟦γ⟧ = S.pathIntegral γ :=
  rfl

@[simp]
theorem pathIntegralQuot_refl (S : LocallyExactSystem X) (a : X) :
    S.pathIntegralQuot (Path.Homotopic.Quotient.refl a) = 0 :=
  S.pathIntegral_refl a

theorem pathIntegralQuot_trans (S : LocallyExactSystem X) {a b c : X}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    S.pathIntegralQuot (p.trans q) = S.pathIntegralQuot p + S.pathIntegralQuot q :=
  Quotient.inductionOn₂ p q fun γ₁ γ₂ => S.pathIntegral_trans γ₁ γ₂

theorem pathIntegralQuot_symm (S : LocallyExactSystem X) {a b : X}
    (p : Path.Homotopic.Quotient a b) :
    S.pathIntegralQuot p.symm = - S.pathIntegralQuot p :=
  Quotient.inductionOn p fun γ => S.pathIntegral_symm γ

end LocallyExactSystem

end HomotopyInvariance

section PeriodHomomorphism

variable {X : Type*} [TopologicalSpace X]

namespace LocallyExactSystem

/-- The real-valued period of a `LocallyExactSystem S` on an element `g ∈ π₁(X, x₀)`. -/
noncomputable def period (S : LocallyExactSystem X) (x₀ : X) (g : FundamentalGroup X x₀) : ℝ :=
  S.pathIntegralQuot g.toPath

@[simp]
theorem period_one (S : LocallyExactSystem X) (x₀ : X) :
    S.period x₀ 1 = 0 :=
  S.pathIntegralQuot_refl x₀

@[simp]
theorem period_mul (S : LocallyExactSystem X) (x₀ : X) (p q : FundamentalGroup X x₀) :
    S.period x₀ (p * q) = S.period x₀ p + S.period x₀ q := by
  rw [FundamentalGroup.mul_def, period]
  change S.pathIntegralQuot (q.toPath.trans p.toPath) = _
  rw [S.pathIntegralQuot_trans, add_comm]
  rfl

@[simp]
theorem period_inv (S : LocallyExactSystem X) (x₀ : X) (p : FundamentalGroup X x₀) :
    S.period x₀ p⁻¹ = - S.period x₀ p := by
  rw [FundamentalGroup.inv_def, period]
  exact S.pathIntegralQuot_symm p.toPath

/-- The **Period Homomorphism** `π₁(X, x₀) →* Multiplicative ℝ` induced by a locally exact
system `S`. -/
noncomputable def periodHom (S : LocallyExactSystem X) (x₀ : X) :
    FundamentalGroup X x₀ →* Multiplicative ℝ where
  toFun g := Multiplicative.ofAdd (S.period x₀ g)
  map_one' := by simp
  map_mul' p q := by simp [ofAdd_add]

@[simp]
theorem periodHom_apply (S : LocallyExactSystem X) (x₀ : X) (g : FundamentalGroup X x₀) :
    S.periodHom x₀ g = Multiplicative.ofAdd (S.period x₀ g) :=
  rfl

theorem periodHom_eq_one_iff (S : LocallyExactSystem X) (x₀ : X) :
    S.periodHom x₀ = 1 ↔ ∀ g : FundamentalGroup X x₀, S.period x₀ g = 0 := by
  constructor
  · intro h g
    have hg : S.periodHom x₀ g = 1 := congrFun (congrArg DFunLike.coe h) g
    simpa [periodHom_apply] using congrArg Multiplicative.toAdd hg
  · intro h
    ext g
    simp [periodHom_apply, h g]

/-- The period homomorphism factors uniquely through the abelianization
`Abelianization (FundamentalGroup X x₀)` (the first homology group `H₁(C; ℤ)` of the path component `C` of `x₀`, agreeing with `H₁(X; ℤ)` when `X` is path-connected). -/
noncomputable def periodHomAb (S : LocallyExactSystem X) (x₀ : X) :
    Abelianization (FundamentalGroup X x₀) →* Multiplicative ℝ :=
  Abelianization.lift (S.periodHom x₀)

@[simp]
theorem periodHomAb_of (S : LocallyExactSystem X) (x₀ : X) (g : FundamentalGroup X x₀) :
    S.periodHomAb x₀ (Abelianization.of g) = S.periodHom x₀ g :=
  rfl

theorem periodHomAb_comp_of (S : LocallyExactSystem X) (x₀ : X) :
    (S.periodHomAb x₀).comp Abelianization.of = S.periodHom x₀ := by
  ext g; rfl

theorem periodHomAb_unique (S : LocallyExactSystem X) (x₀ : X)
    (φ : Abelianization (FundamentalGroup X x₀) →* Multiplicative ℝ)
    (hφ : φ.comp Abelianization.of = S.periodHom x₀) :
    φ = S.periodHomAb x₀ := by
  ext x
  exact Abelianization.lift_unique (S.periodHom x₀) φ (fun g => congrFun (congrArg DFunLike.coe hφ) g)

/-- Basepoint independence: changing basepoint along a path `p : Path x₀ x₁` preserves the
period homomorphism. -/
theorem periodHom_comp_fundamentalGroupMulEquivOfPath (S : LocallyExactSystem X) {x₀ x₁ : X}
    (p : Path x₀ x₁) :
    (S.periodHom x₁).comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom =
      S.periodHom x₀ := by
  ext g
  simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    periodHom_apply]
  congr 1
  let q : Path.Homotopic.Quotient x₀ x₁ := ⟦p⟧
  change S.pathIntegralQuot (q.symm.trans (g.toPath.trans q)) = S.pathIntegralQuot g.toPath
  rw [S.pathIntegralQuot_trans, S.pathIntegralQuot_trans, S.pathIntegralQuot_symm]
  ring

/-- On a simply connected space, the period homomorphism vanishes identically. -/
theorem periodHom_eq_one_of_simplyConnected (S : LocallyExactSystem X) [SimplyConnectedSpace X]
    (x₀ : X) : S.periodHom x₀ = 1 := by
  rw [S.periodHom_eq_one_iff]
  intro g
  have hg : g = 1 := Subsingleton.elim g 1
  rw [hg, S.period_one]

/-- On a path-connected space, line integrals of `S` are path-independent if and only if the
period homomorphism at a basepoint `x₀` vanishes. -/
theorem pathIndependent_iff_periodHom_eq_one (S : LocallyExactSystem X) [PathConnectedSpace X]
    (x₀ : X) :
    (∀ {a b : X} (γ₁ γ₂ : Path a b), S.pathIntegral γ₁ = S.pathIntegral γ₂) ↔
      S.periodHom x₀ = 1 := by
  constructor
  · intro hpi
    rw [S.periodHom_eq_one_iff]
    intro g
    change S.pathIntegralQuot g.toPath = 0
    refine Quotient.inductionOn g.toPath fun γ => ?_
    rw [S.pathIntegralQuot_mk, hpi γ (Path.refl x₀), S.pathIntegral_refl]
  · intro hper a b γ₁ γ₂
    rw [S.periodHom_eq_one_iff] at hper
    let p : Path x₀ a := PathConnectedSpace.somePath x₀ a
    let loop : Path x₀ x₀ := (p.trans γ₁).trans (γ₂.symm.trans p.symm)
    have h0 : S.pathIntegral loop = 0 := hper (FundamentalGroup.fromPath ⟦loop⟧)
    have hexp : S.pathIntegral loop =
        (S.pathIntegral p + S.pathIntegral γ₁) + (-S.pathIntegral γ₂ + -S.pathIntegral p) := by
      simp [loop, S.pathIntegral_trans, S.pathIntegral_symm]
    linarith

/-- Global primitive constructed by integrating `S` along a path from basepoint `x₀`. -/
noncomputable def globalPrimitive (S : LocallyExactSystem X) [PathConnectedSpace X]
    (x₀ x : X) : ℝ :=
  S.pathIntegral (PathConnectedSpace.somePath x₀ x)

/-- When all periods vanish, `globalPrimitive S x₀` vanishes at `x₀`. -/
theorem globalPrimitive_self (S : LocallyExactSystem X) [PathConnectedSpace X]
    {x₀ : X} (hper : S.periodHom x₀ = 1) :
    S.globalPrimitive x₀ x₀ = 0 := by
  have hpi : ∀ {a b : X} (γ₁ γ₂ : Path a b), S.pathIntegral γ₁ = S.pathIntegral γ₂ :=
    (S.pathIndependent_iff_periodHom_eq_one x₀).mpr hper
  rw [globalPrimitive, hpi _ (Path.refl x₀), S.pathIntegral_refl]

/-- When all periods vanish, the increment of `globalPrimitive S x₀` along any path `γ : Path a b`
equals `S.pathIntegral γ`. -/
theorem globalPrimitive_sub_eq_pathIntegral (S : LocallyExactSystem X) [PathConnectedSpace X]
    {x₀ : X} (hper : S.periodHom x₀ = 1) {a b : X} (γ : Path a b) :
    S.globalPrimitive x₀ b - S.globalPrimitive x₀ a = S.pathIntegral γ := by
  have hpi : ∀ {a b : X} (γ₁ γ₂ : Path a b), S.pathIntegral γ₁ = S.pathIntegral γ₂ :=
    (S.pathIndependent_iff_periodHom_eq_one x₀).mpr hper
  have heq : S.pathIntegral (PathConnectedSpace.somePath x₀ b) =
      S.pathIntegral ((PathConnectedSpace.somePath x₀ a).trans γ) :=
    hpi _ _
  rw [globalPrimitive, globalPrimitive, heq, S.pathIntegral_trans]
  ring

/-- Local representation of `globalPrimitive`: when all periods vanish, on any path-connected
subset `W` of a local primitive domain `(U, f)`, `globalPrimitive S x₀` agrees with `f` up to
an additive constant. -/
theorem globalPrimitive_eq_local_add_const (S : LocallyExactSystem X) [PathConnectedSpace X]
    {x₀ : X} (hper : S.periodHom x₀ = 1)
    {U W : Set X} {f : X → ℝ} (hU : S.IsLocalPrimitive U f)
    (hWU : W ⊆ U) (hWconn : IsPathConnected W) {x : X} (hx : x ∈ W) :
    ∀ y ∈ W, S.globalPrimitive x₀ y = f y + (S.globalPrimitive x₀ x - f x) := by
  intro y hy
  obtain ⟨η, hηW⟩ := hWconn.joinedIn x hx y hy
  have hηU : Set.range η ⊆ U := by
    rintro _ ⟨t, rfl⟩
    exact hWU (hηW t)
  have hsub := S.globalPrimitive_sub_eq_pathIntegral hper η
  rw [S.pathIntegral_of_isLocalPrimitive η hU hηU] at hsub
  linarith

end LocallyExactSystem

end PeriodHomomorphism

end TruthMines.Core.AlgebraicTopology.ClosedOneForm
