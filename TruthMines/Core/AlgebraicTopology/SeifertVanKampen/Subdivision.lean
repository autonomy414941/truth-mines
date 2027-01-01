/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.UnitInterval

/-!
# Lebesgue-Number Path and Homotopy Subdivision

This module develops the topological subdivision machinery underlying the Seifert–van Kampen
theorem (Hatcher, *Algebraic Topology*, §1.2, Thm. 1.20; Munkres, *Topology*, §70, Thm. 70.1;
Brown, *Topology and Groupoids*, §6.7).

We reuse Mathlib's Lebesgue-number partition theorems on `unitInterval` and `unitInterval × unitInterval`
(`exists_monotone_Icc_subset_open_cover_unitInterval` and
`exists_monotone_Icc_subset_open_cover_unitInterval_prod_self`) together with `Path.subpath` and
`Path.concat`.

## Main Definitions and Results

* `liftPath`: lifts a path in `X` whose values lie in a subset `W : Set X` to a path in `W`.
* `PathPartition`: a monotone partition `0 = t 0 ≤ … ≤ t n = 1` of `[0, 1]` whose subpaths
  `γ.subpath (t k) (t (k + 1))` each map into `U` or `V`.
* `exists_pathPartition`: every path in a space covered by open sets `U ∪ V = Set.univ` admits a
  `PathPartition`.
* `PathPartition.homotopic_concat`: the concatenation of the subpaths of a `PathPartition` is
  homotopic to `γ` (hence represents the same morphism in `FundamentalGroupoid X`).
* `PathPartition.exists_commonRefinement`: any two `PathPartition`s of the same path admit a common
  refinement.
* `square_boundary_homotopic` and `square_boundary_eq`: for any continuous square `F : C(I × I, W)`,
  the boundary paths satisfy `(top.trans right).Homotopic (left.trans bottom)` in `W`.
* `HomotopyGrid`, `exists_homotopyGrid`, and `HomotopyGrid.cell_boundary_homotopic`: every path
  homotopy `H : Path.Homotopy γ₀ γ₁` admits a square grid partition of `I × I` where each cell maps
  into `U` or `V`, inducing the elementary square relation in `U` or `V` on every cell.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.AlgebraicTopology.SeifertVanKampen

open CategoryTheory Set
open scoped unitInterval

section SubspacePaths

variable {X : Type*} [TopologicalSpace X]

/-- Lift a path in `X` whose values lie in a subset `W : Set X` to a path in the subtype `W`. -/
def liftPath {W : Set X} {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ W) :
    Path (⟨a, p.source ▸ hp 0⟩ : W) ⟨b, p.target ▸ hp 1⟩ where
  toFun t := ⟨p t, hp t⟩
  continuous_toFun := p.continuous.subtype_mk hp
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

@[simp]
lemma liftPath_apply {W : Set X} {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ W) (t : I) :
    (liftPath p hp t : X) = p t :=
  rfl

@[simp]
lemma liftPath_map_val {W : Set X} {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ W) :
    (liftPath p hp).map continuous_subtype_val = p := by
  ext t
  rfl

/-- Lifting a subpath commutes with taking subpaths. -/
lemma liftPath_subpath {W : Set X} {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ W)
    (t₀ t₁ : I) :
    (liftPath p hp).subpath t₀ t₁ = liftPath (p.subpath t₀ t₁) (fun _ => hp _) := by
  ext _
  rfl

/-- Lifting a constant path produces a constant path. -/
lemma liftPath_refl {W : Set X} {a : X} (ha : a ∈ W) :
    liftPath (Path.refl a) (fun _ => ha) = Path.refl (⟨a, ha⟩ : W) := by
  ext _
  rfl

/-- Lifting a path concatenation produces the concatenation of lifted paths. -/
lemma liftPath_trans {W : Set X} {a b c : X} (p : Path a b) (q : Path b c)
    (hp : ∀ t, p t ∈ W) (hq : ∀ t, q t ∈ W) :
    liftPath (p.trans q) (fun t => by
      rw [Path.trans_apply]
      split_ifs
      · exact hp _
      · exact hq _) = (liftPath p hp).trans (liftPath q hq) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  simp only [liftPath_apply, Path.trans_apply]
  split_ifs <;> rfl

end SubspacePaths

section PathSubdivision

variable {X : Type*} [TopologicalSpace X]

/-- A monotone finite partition `0 = t 0 ≤ t 1 ≤ … ≤ t n = 1` of `[0, 1]` adapted to a binary
cover `U, V` along a path `γ`: each subpath `γ.subpath (t k) (t (k + 1))` lies in `U` or in `V`. -/
structure PathPartition {a b : X} (U V : Set X) (γ : Path a b) where
  /-- Number of subintervals in the partition. -/
  n : ℕ
  /-- Partition endpoints in `I`. -/
  t : Fin (n + 1) → I
  /-- The partition points are weakly increasing. -/
  monotone : Monotone t
  /-- The partition starts at `0`. -/
  start_eq : t 0 = 0
  /-- The partition ends at `1`. -/
  end_eq : t (Fin.last n) = 1
  /-- Each subpath maps entirely into `U` or entirely into `V`. -/
  mem_cover : ∀ k : Fin n,
    Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ U ∨
    Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ V

namespace PathPartition

variable {a b : X} {U V : Set X} {γ : Path a b}

/-- Any `PathPartition` has at least one subinterval (`0 < P.n`). -/
lemma n_pos (P : PathPartition U V γ) : 0 < P.n := by
  by_contra h
  have hn : P.n = 0 := Nat.eq_zero_of_not_pos h
  have h01 : (0 : I) = 1 := by
    rw [← P.start_eq, ← P.end_eq]
    congr 1
    ext
    simp [hn]
  exact zero_ne_one (congrArg Subtype.val h01)

/-- The `k`-th subpath of a `PathPartition`. -/
def seg (P : PathPartition U V γ) (k : Fin P.n) :
    Path (γ (P.t k.castSucc)) (γ (P.t k.succ)) :=
  γ.subpath (P.t k.castSucc) (P.t k.succ)

/-- Concatenating the subpaths of `P` is homotopic to `γ` (with endpoints cast along `P.start_eq`
and `P.end_eq`). -/
theorem homotopic_concat (P : PathPartition U V γ) :
    Path.Homotopic
      (Path.concat (γ ∘ P.t) (fun k => P.seg k))
      (γ.cast (by simp [P.start_eq]) (by simp [P.end_eq])) := by
  have h1 := Path.Homotopic.concat_subpath γ P.t
  have h2 : γ.subpath (P.t 0) (P.t (Fin.last P.n)) =
      γ.cast (by simp [P.start_eq]) (by simp [P.end_eq]) := by
    ext s
    simp [P.start_eq, P.end_eq, Path.subpath]
  simpa [seg, h2] using h1

/-- Single-interval partition for a path whose range lies in `U` or `V`. -/
def single (hγ : Set.range γ ⊆ U ∨ Set.range γ ⊆ V) : PathPartition U V γ where
  n := 1
  t := ![0, 1]
  monotone := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  start_eq := rfl
  end_eq := rfl
  mem_cover k := by
    fin_cases k
    change Set.range (γ.subpath 0 1) ⊆ U ∨ Set.range (γ.subpath 0 1) ⊆ V
    rw [Path.subpath_zero_one]
    exact hγ

/-- A refinement witness showing that `Q` refines `P`: every node of `P` appears as a node of `Q`
in monotone order, preserving endpoints. -/
structure Refinement (P Q : PathPartition U V γ) where
  /-- Inclusion of node indices of `P` into node indices of `Q`. -/
  idx : Fin (P.n + 1) → Fin (Q.n + 1)
  /-- `idx` is monotone. -/
  monotone : Monotone idx
  /-- `idx` maps `0` to `0`. -/
  map_zero : idx 0 = 0
  /-- `idx` maps `Fin.last P.n` to `Fin.last Q.n`. -/
  map_last : idx (Fin.last P.n) = Fin.last Q.n
  /-- Node values agree: `Q.t (idx k) = P.t k`. -/
  t_eq : ∀ k, Q.t (idx k) = P.t k

/-- Every pair of `PathPartition`s of the same path `γ` admits a common refinement. -/
theorem exists_commonRefinement (P₁ P₂ : PathPartition U V γ) :
    ∃ Q : PathPartition U V γ, Nonempty (Refinement P₁ Q) ∧ Nonempty (Refinement P₂ Q) := by
  classical
  let S : Finset I := Finset.univ.image P₁.t ∪ Finset.univ.image P₂.t
  have h0S : (0 : I) ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, P₁.start_eq⟩)
  have h1S : (1 : I) ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last P₁.n, Finset.mem_univ _, P₁.end_eq⟩)
  have hcard : 2 ≤ S.card := by
    have hsub : ({0, 1} : Finset I) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0S
      · exact h1S
    have h01 : (0 : I) ≠ 1 := fun h => zero_ne_one (congrArg Subtype.val h)
    calc 2 = ({0, 1} : Finset I).card := by simp [h01]
      _ ≤ S.card := Finset.card_le_card hsub
  let m : ℕ := S.card - 1
  have hm : S.card = m + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ S.card)).symm
  let e : Fin (m + 1) ↪o I := S.orderEmbOfFin hm
  have he_range : Set.range e = (S : Set I) := S.range_orderEmbOfFin hm
  have he_zero : e 0 = 0 := by
    have ⟨j, hj⟩ : ∃ j, e j = 0 := by
      have : (0 : I) ∈ Set.range e := by rw [he_range]; exact h0S
      exact this
    have hle : e 0 ≤ e j := e.monotone (Fin.zero_le j)
    simpa [hj] using hle
  have he_last : e (Fin.last m) = 1 := by
    have ⟨j, hj⟩ : ∃ j, e j = 1 := by
      have : (1 : I) ∈ Set.range e := by rw [he_range]; exact h1S
      exact this
    have hle : e j ≤ e (Fin.last m) := e.monotone (Fin.le_last j)
    exact Subtype.ext (le_antisymm (unitInterval.le_one (e (Fin.last m))) (hj ▸ hle))
  have hcover_of : ∀ (P : PathPartition U V γ),
      (∀ k, P.t k ∈ S) →
      ∀ j : Fin m, ∃ k : Fin P.n,
        Set.Icc (e j.castSucc) (e j.succ) ⊆ Set.Icc (P.t k.castSucc) (P.t k.succ) := by
    intro P hPS j
    let A : Finset (Fin (P.n + 1)) := Finset.univ.filter (fun k => P.t k ≤ e j.castSucc)
    have h0A : (0 : Fin (P.n + 1)) ∈ A := by
      simp [A, P.start_eq]
    let kmax : Fin (P.n + 1) := A.max' ⟨0, h0A⟩
    have hkmax_le : P.t kmax ≤ e j.castSucc := (Finset.mem_filter.mp (A.max'_mem ⟨0, h0A⟩)).2
    have hkmax_lt_last : kmax < Fin.last P.n := by
      by_contra h
      have hkeq : kmax = Fin.last P.n := le_antisymm (Fin.le_last _) (not_lt.mp h)
      rw [hkeq, P.end_eq] at hkmax_le
      have hlt : e j.castSucc < e j.succ := e.strictMono Fin.castSucc_lt_succ
      have h1lt : (1 : ℝ) < (e j.succ : ℝ) := lt_of_le_of_lt hkmax_le hlt
      exact not_lt_of_ge (unitInterval.le_one (e j.succ)) h1lt
    let k : Fin P.n := ⟨kmax.val, hkmax_lt_last⟩
    have hk_cast : k.castSucc = kmax := Fin.ext rfl
    have hk_succ_gt : e j.castSucc < P.t k.succ := by
      by_contra hle
      have hmem : k.succ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩
      have hle_max : k.succ ≤ kmax := A.le_max' k.succ hmem
      have : kmax.val + 1 ≤ kmax.val := hle_max
      omega
    have ⟨r, hr⟩ : ∃ r, e r = P.t k.succ := by
      have : P.t k.succ ∈ Set.range e := by rw [he_range]; exact hPS k.succ
      exact this
    have hj_lt_r : j.castSucc < r := e.lt_iff_lt.mp (hr.symm ▸ hk_succ_gt)
    have hjsucc_le_r : j.succ ≤ r := Nat.succ_le_of_lt hj_lt_r
    have he_succ_le : e j.succ ≤ P.t k.succ := hr ▸ e.monotone hjsucc_le_r
    refine ⟨k, fun x hx => ⟨le_trans (hk_cast ▸ hkmax_le) hx.1, le_trans hx.2 he_succ_le⟩⟩
  have hP1S : ∀ k, P₁.t k ∈ S := fun k =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have hP2S : ∀ k, P₂.t k ∈ S := fun k =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  let Q : PathPartition U V γ := {
    n := m
    t := e
    monotone := e.monotone
    start_eq := he_zero
    end_eq := he_last
    mem_cover := fun j => by
      obtain ⟨k, hk⟩ := hcover_of P₁ hP1S j
      have hsub : Set.range (γ.subpath (e j.castSucc) (e j.succ)) ⊆
          Set.range (γ.subpath (P₁.t k.castSucc) (P₁.t k.succ)) := by
        rw [Path.range_subpath_of_le γ _ _ (e.monotone (Fin.castSucc_le_succ j)),
            Path.range_subpath_of_le γ _ _ (P₁.monotone (Fin.castSucc_le_succ k))]
        exact Set.image_mono hk
      rcases P₁.mem_cover k with hU | hV
      · exact Or.inl (hsub.trans hU)
      · exact Or.inr (hsub.trans hV)
  }
  have mkRef : ∀ (P : PathPartition U V γ), (∀ k, P.t k ∈ S) → Nonempty (Refinement P Q) := by
    intro P hPS
    have hex : ∀ k, ∃ j : Fin (m + 1), e j = P.t k := fun k => by
      have : P.t k ∈ Set.range e := by rw [he_range]; exact hPS k
      exact this
    let f : Fin (P.n + 1) → Fin (m + 1) := fun k => Classical.choose (hex k)
    have hf : ∀ k, e (f k) = P.t k := fun k => Classical.choose_spec (hex k)
    refine ⟨{
      idx := f
      monotone := fun k₁ k₂ hle => e.le_iff_le.mp (by rw [hf, hf]; exact P.monotone hle)
      map_zero := e.injective (by rw [hf, P.start_eq, he_zero])
      map_last := e.injective (by rw [hf, P.end_eq, he_last])
      t_eq := hf
    }⟩
  exact ⟨Q, mkRef P₁ hP1S, mkRef P₂ hP2S⟩

end PathPartition

/-- Lebesgue-number path subdivision: given an open cover `U ∪ V = Set.univ` of `X`, every path
`γ : Path a b` admits a `PathPartition U V γ`. -/
theorem exists_pathPartition {a b : X} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (γ : Path a b) :
    Nonempty (PathPartition U V γ) := by
  let c : Bool → Set I := fun
    | false => γ ⁻¹' U
    | true => γ ⁻¹' V
  have hc₁ : ∀ i, IsOpen (c i) := by
    rintro (_ | _)
    · exact hU.preimage γ.continuous
    · exact hV.preimage γ.continuous
  have hc₂ : (Set.univ : Set I) ⊆ ⋃ i, c i := by
    intro t _
    have hmem : γ t ∈ U ∪ V := by rw [hUV]; trivial
    rcases hmem with h | h
    · exact Set.mem_iUnion.mpr ⟨false, h⟩
    · exact Set.mem_iUnion.mpr ⟨true, h⟩
  obtain ⟨t, ht0, hmono, ⟨n, hn⟩, hcov⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hc₁ hc₂
  refine ⟨{
    n := n
    t := fun k => t k.val
    monotone := fun i j hij => hmono hij
    start_eq := ht0
    end_eq := hn n le_rfl
    mem_cover := fun k => by
      obtain ⟨b, hb⟩ := hcov k.val
      dsimp only [Fin.val_castSucc, Fin.val_succ]
      have hrange : Set.range (γ.subpath (t k.val) (t (k.val + 1))) =
          γ '' Set.Icc (t k.val) (t (k.val + 1)) :=
        Path.range_subpath_of_le γ _ _ (hmono (Nat.le_succ _))
      cases b with
      | false =>
        left
        rw [hrange, Set.image_subset_iff]
        exact hb
      | true =>
        right
        rw [hrange, Set.image_subset_iff]
        exact hb
  }⟩

end PathSubdivision

section SquareHomotopy

variable {W : Type*} [TopologicalSpace W]

/-- Top edge `t ↦ F (0, t)` of a continuous square `F : C(I × I, W)`. -/
def squareTop (F : C(I × I, W)) : Path (F (0, 0)) (F (0, 1)) where
  toFun t := F (0, t)
  continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id)
  source' := rfl
  target' := rfl

/-- Bottom edge `t ↦ F (1, t)` of a continuous square `F : C(I × I, W)`. -/
def squareBottom (F : C(I × I, W)) : Path (F (1, 0)) (F (1, 1)) where
  toFun t := F (1, t)
  continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id)
  source' := rfl
  target' := rfl

/-- Left edge `s ↦ F (s, 0)` of a continuous square `F : C(I × I, W)`. -/
def squareLeft (F : C(I × I, W)) : Path (F (0, 0)) (F (1, 0)) where
  toFun s := F (s, 0)
  continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
  source' := rfl
  target' := rfl

/-- Right edge `s ↦ F (s, 1)` of a continuous square `F : C(I × I, W)`. -/
def squareRight (F : C(I × I, W)) : Path (F (0, 1)) (F (1, 1)) where
  toFun s := F (s, 1)
  continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
  source' := rfl
  target' := rfl

/-- Elementary square relation: for any continuous map `F : C(I × I, W)`, traversing the top edge
then the right edge is path-homotopic in `W` to traversing the left edge then the bottom edge. -/
theorem square_boundary_homotopic (F : C(I × I, W)) :
    Path.Homotopic ((squareTop F).trans (squareRight F)) ((squareLeft F).trans (squareBottom F)) := by
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have : SimplyConnectedSpace (I × I) := SimplyConnectedSpace.ofContractible (I × I)
  let idSquare : C(I × I, I × I) := ContinuousMap.id (I × I)
  have hI : Path.Homotopic
      ((squareTop idSquare).trans (squareRight idSquare))
      ((squareLeft idSquare).trans (squareBottom idSquare)) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have hmap := hI.map F
  rwa [Path.map_trans, Path.map_trans] at hmap

/-- Groupoid form of `square_boundary_homotopic` in `FundamentalGroupoid W`. -/
theorem square_boundary_eq (F : C(I × I, W)) :
    FundamentalGroupoid.fromPath ⟦squareTop F⟧ ≫ FundamentalGroupoid.fromPath ⟦squareRight F⟧ =
      FundamentalGroupoid.fromPath ⟦squareLeft F⟧ ≫ FundamentalGroupoid.fromPath ⟦squareBottom F⟧ :=
  Quotient.sound (square_boundary_homotopic F)

end SquareHomotopy

section HomotopySubdivision

variable {X : Type*} [TopologicalSpace X]

/-- A monotone square grid partition of `I × I` adapted to a binary cover `U, V` along a path
homotopy `H : Path.Homotopy γ₀ γ₁`: every grid cell maps entirely into `U` or entirely into `V`. -/
structure HomotopyGrid {a b : X} {γ₀ γ₁ : Path a b} (U V : Set X) (H : Path.Homotopy γ₀ γ₁) where
  /-- Number of subdivisions in each coordinate. -/
  n : ℕ
  /-- Grid node coordinates `0 = t 0 ≤ t 1 ≤ … ≤ t n = 1`. -/
  t : Fin (n + 1) → I
  /-- Grid points are weakly increasing. -/
  monotone : Monotone t
  /-- Grid starts at `0`. -/
  start_eq : t 0 = 0
  /-- Grid ends at `1`. -/
  end_eq : t (Fin.last n) = 1
  /-- Every grid cell `[t i, t (i+1)] × [t j, t (j+1)]` maps into `U` or into `V`. -/
  mem_cover : ∀ i j : Fin n,
    H '' (Set.Icc (t i.castSucc) (t i.succ) ×ˢ Set.Icc (t j.castSucc) (t j.succ)) ⊆ U ∨
    H '' (Set.Icc (t i.castSucc) (t i.succ) ×ˢ Set.Icc (t j.castSucc) (t j.succ)) ⊆ V

namespace HomotopyGrid

variable {a b : X} {γ₀ γ₁ : Path a b} {U V : Set X} {H : Path.Homotopy γ₀ γ₁}

/-- Any `HomotopyGrid` has at least one subdivision (`0 < G.n`). -/
lemma n_pos (G : HomotopyGrid U V H) : 0 < G.n := by
  by_contra h
  have hn : G.n = 0 := Nat.eq_zero_of_not_pos h
  have h01 : (0 : I) = 1 := by
    rw [← G.start_eq, ← G.end_eq]
    congr 1
    ext
    simp [hn]
  exact zero_ne_one (congrArg Subtype.val h01)

/-- The continuous square map associated to cell `(i, j)` of `G`. -/
def cellMap (G : HomotopyGrid U V H) (i j : Fin G.n) : C(I × I, X) where
  toFun p := H (Set.Icc.convexComb (G.t i.castSucc) (G.t i.succ) p.1,
    Set.Icc.convexComb (G.t j.castSucc) (G.t j.succ) p.2)
  continuous_toFun :=
    H.continuous.comp
      ((Set.Icc.continuous_convexComb_prod.comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_fst))).prodMk
       (Set.Icc.continuous_convexComb_prod.comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_snd))))

private lemma convexComb_mem_Icc {x y : I} (hxy : x ≤ y) (u : I) :
    Set.Icc.convexComb x y u ∈ Set.Icc x y := by
  have hx : (x : ℝ) ≤ y := hxy
  have hu0 : (0 : ℝ) ≤ u := unitInterval.nonneg u
  have hu1 : (u : ℝ) ≤ 1 := unitInterval.le_one u
  constructor
  · change (x : ℝ) ≤ (1 - (u : ℝ)) * x + (u : ℝ) * y
    nlinarith
  · change (1 - (u : ℝ)) * x + (u : ℝ) * y ≤ y
    nlinarith

lemma cellMap_mem_image (G : HomotopyGrid U V H) (i j : Fin G.n) (p : I × I) :
    G.cellMap i j p ∈
      H '' (Set.Icc (G.t i.castSucc) (G.t i.succ) ×ˢ Set.Icc (G.t j.castSucc) (G.t j.succ)) :=
  ⟨(Set.Icc.convexComb (G.t i.castSucc) (G.t i.succ) p.1,
    Set.Icc.convexComb (G.t j.castSucc) (G.t j.succ) p.2),
    ⟨convexComb_mem_Icc (G.monotone (Fin.castSucc_le_succ i)) p.1,
     convexComb_mem_Icc (G.monotone (Fin.castSucc_le_succ j)) p.2⟩, rfl⟩

/-- Every cell map of `G` has range contained in `U` or in `V`. -/
lemma cellMap_mem_cover (G : HomotopyGrid U V H) (i j : Fin G.n) :
    (∀ p, G.cellMap i j p ∈ U) ∨ (∀ p, G.cellMap i j p ∈ V) := by
  rcases G.mem_cover i j with hU | hV
  · exact Or.inl fun p => hU (G.cellMap_mem_image i j p)
  · exact Or.inr fun p => hV (G.cellMap_mem_image i j p)

/-- The vertical edge path `s ↦ H (convexComb (t i) (t (i+1)) s, t j)`. -/
def vertPath (G : HomotopyGrid U V H) (i : Fin G.n) (j : Fin (G.n + 1)) :
    Path (H (G.t i.castSucc, G.t j)) (H (G.t i.succ, G.t j)) where
  toFun s := H (Set.Icc.convexComb (G.t i.castSucc) (G.t i.succ) s, G.t j)
  continuous_toFun :=
    H.continuous.comp
      ((Set.Icc.continuous_convexComb_prod.comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))).prodMk continuous_const)
  source' := by simp
  target' := by simp

lemma cellMap_top_mem {W : Set X} (G : HomotopyGrid U V H) (i j : Fin G.n)
    (hW : ∀ p, G.cellMap i j p ∈ W) (s : I) :
    ((H.eval (G.t i.castSucc)).subpath (G.t j.castSucc) (G.t j.succ)) s ∈ W := by
  change H (G.t i.castSucc, Set.Icc.convexComb (G.t j.castSucc) (G.t j.succ) s) ∈ W
  simpa [cellMap] using hW (0, s)

lemma cellMap_bottom_mem {W : Set X} (G : HomotopyGrid U V H) (i j : Fin G.n)
    (hW : ∀ p, G.cellMap i j p ∈ W) (s : I) :
    ((H.eval (G.t i.succ)).subpath (G.t j.castSucc) (G.t j.succ)) s ∈ W := by
  change H (G.t i.succ, Set.Icc.convexComb (G.t j.castSucc) (G.t j.succ) s) ∈ W
  simpa [cellMap] using hW (1, s)

lemma cellMap_left_mem {W : Set X} (G : HomotopyGrid U V H) (i j : Fin G.n)
    (hW : ∀ p, G.cellMap i j p ∈ W) (s : I) :
    G.vertPath i j.castSucc s ∈ W := by
  have h := hW (s, 0)
  simpa [cellMap, vertPath] using h

lemma cellMap_right_mem {W : Set X} (G : HomotopyGrid U V H) (i j : Fin G.n)
    (hW : ∀ p, G.cellMap i j p ∈ W) (s : I) :
    G.vertPath i j.succ s ∈ W := by
  have h := hW (s, 1)
  simpa [cellMap, vertPath] using h

/-- Elementary square homotopy relation in a subspace `W` containing cell `(i, j)` of `G`. -/
theorem cell_boundary_homotopic {W : Set X} (G : HomotopyGrid U V H) (i j : Fin G.n)
    (hW : ∀ p, G.cellMap i j p ∈ W) :
    Path.Homotopic
      ((liftPath ((H.eval (G.t i.castSucc)).subpath (G.t j.castSucc) (G.t j.succ))
          (G.cellMap_top_mem i j hW)).trans
        (liftPath (G.vertPath i j.succ) (G.cellMap_right_mem i j hW)))
      ((liftPath (G.vertPath i j.castSucc) (G.cellMap_left_mem i j hW)).trans
        (liftPath ((H.eval (G.t i.succ)).subpath (G.t j.castSucc) (G.t j.succ))
          (G.cellMap_bottom_mem i j hW))) := by
  let F : C(I × I, W) := ⟨fun p => ⟨G.cellMap i j p, hW p⟩, (G.cellMap i j).continuous.subtype_mk hW⟩
  have hsq := square_boundary_homotopic F
  have h00 : F (0, 0) =
      ⟨H (G.t i.castSucc, G.t j.castSucc), by simpa [cellMap] using hW (0, 0)⟩ := by
    apply Subtype.ext; simp [F, cellMap]
  have h11 : F (1, 1) =
      ⟨H (G.t i.succ, G.t j.succ), by simpa [cellMap] using hW (1, 1)⟩ := by
    apply Subtype.ext; simp [F, cellMap]
  have hsq' := hsq.pathCast h00.symm h11.symm
  let pTop := liftPath ((H.eval (G.t i.castSucc)).subpath (G.t j.castSucc) (G.t j.succ))
    (G.cellMap_top_mem i j hW)
  let pBot := liftPath ((H.eval (G.t i.succ)).subpath (G.t j.castSucc) (G.t j.succ))
    (G.cellMap_bottom_mem i j hW)
  let pLeft := liftPath (G.vertPath i j.castSucc) (G.cellMap_left_mem i j hW)
  let pRight := liftPath (G.vertPath i j.succ) (G.cellMap_right_mem i j hW)
  have hLHS : ((squareTop F).trans (squareRight F)).cast h00.symm h11.symm =
      pTop.trans pRight := by
    apply Path.ext
    funext t
    apply Subtype.ext
    change (((squareTop F).trans (squareRight F)) t).1 = ((pTop.trans pRight) t).1
    rw [Path.trans_apply (squareTop F) (squareRight F) t, Path.trans_apply pTop pRight t]
    split_ifs
    · change H (Set.Icc.convexComb (G.t i.castSucc) (G.t i.succ) 0, _) = H (G.t i.castSucc, _)
      simp
    · change H (_, Set.Icc.convexComb (G.t j.castSucc) (G.t j.succ) 1) = H (_, G.t j.succ)
      simp
  have hRHS : ((squareLeft F).trans (squareBottom F)).cast h00.symm h11.symm =
      pLeft.trans pBot := by
    apply Path.ext
    funext t
    apply Subtype.ext
    change (((squareLeft F).trans (squareBottom F)) t).1 = ((pLeft.trans pBot) t).1
    rw [Path.trans_apply (squareLeft F) (squareBottom F) t, Path.trans_apply pLeft pBot t]
    split_ifs
    · change H (_, Set.Icc.convexComb (G.t j.castSucc) (G.t j.succ) 0) = H (_, G.t j.castSucc)
      simp
    · change H (Set.Icc.convexComb (G.t i.castSucc) (G.t i.succ) 1, _) = H (G.t i.succ, _)
      simp
  rwa [hLHS, hRHS] at hsq'

/-- At the left boundary `j = 0`, `G.vertPath i 0` is constant at `a`. -/
lemma vertPath_zero_apply (G : HomotopyGrid U V H) (i : Fin G.n) (s : I) :
    G.vertPath i 0 s = a := by
  simp [vertPath, G.start_eq, H.source]

/-- At the right boundary `j = Fin.last G.n`, `G.vertPath i (Fin.last G.n)` is constant at `b`. -/
lemma vertPath_last_apply (G : HomotopyGrid U V H) (i : Fin G.n) (s : I) :
    G.vertPath i (Fin.last G.n) s = b := by
  simp [vertPath, G.end_eq, H.target]

/-- The `PathPartition` induced by `G` on the horizontal slice `H.eval (G.t i)`. -/
def rowPartition (G : HomotopyGrid U V H) (i : Fin (G.n + 1)) :
    PathPartition U V (H.eval (G.t i)) where
  n := G.n
  t := G.t
  monotone := G.monotone
  start_eq := G.start_eq
  end_eq := G.end_eq
  mem_cover j := by
    have hpos := G.n_pos
    have hex : ∃ r : Fin G.n, G.t i ∈ Set.Icc (G.t r.castSucc) (G.t r.succ) := by
      by_cases hi : i.val < G.n
      · exact ⟨⟨i.val, hi⟩, left_mem_Icc.mpr (G.monotone (Fin.castSucc_le_succ ⟨i.val, hi⟩))⟩
      · have hieq : i = Fin.last G.n :=
          Fin.ext (le_antisymm (Nat.le_of_lt_succ i.isLt) (not_lt.mp hi))
        let r : Fin G.n := ⟨G.n - 1, Nat.sub_lt hpos Nat.one_pos⟩
        have hrsucc : r.succ = Fin.last G.n := Fin.ext (by simp [r, Nat.sub_add_cancel hpos])
        exact ⟨r, by rw [hieq, ← hrsucc]; exact right_mem_Icc.mpr (G.monotone (Fin.castSucc_le_succ r))⟩
    obtain ⟨r, hr⟩ := hex
    have hsub : Set.range ((H.eval (G.t i)).subpath (G.t j.castSucc) (G.t j.succ)) ⊆
        H '' (Set.Icc (G.t r.castSucc) (G.t r.succ) ×ˢ Set.Icc (G.t j.castSucc) (G.t j.succ)) := by
      rw [Path.range_subpath_of_le _ _ _ (G.monotone (Fin.castSucc_le_succ j))]
      rintro x ⟨s, hs, rfl⟩
      exact ⟨(G.t i, s), ⟨hr, hs⟩, rfl⟩
    rcases G.mem_cover r j with hU | hV
    · exact Or.inl (hsub.trans hU)
    · exact Or.inr (hsub.trans hV)

end HomotopyGrid

/-- Lebesgue-number 2D homotopy subdivision: given an open cover `U ∪ V = Set.univ` of `X`, every
path homotopy `H : Path.Homotopy γ₀ γ₁` admits a `HomotopyGrid U V H`. -/
theorem exists_homotopyGrid {a b : X} {γ₀ γ₁ : Path a b} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (H : Path.Homotopy γ₀ γ₁) :
    Nonempty (HomotopyGrid U V H) := by
  let c : Bool → Set (I × I) := fun
    | false => H ⁻¹' U
    | true => H ⁻¹' V
  have hc₁ : ∀ i, IsOpen (c i) := by
    rintro (_ | _)
    · exact hU.preimage H.continuous
    · exact hV.preimage H.continuous
  have hc₂ : (Set.univ : Set (I × I)) ⊆ ⋃ i, c i := by
    intro p _
    have hmem : H p ∈ U ∪ V := by rw [hUV]; trivial
    rcases hmem with h | h
    · exact Set.mem_iUnion.mpr ⟨false, h⟩
    · exact Set.mem_iUnion.mpr ⟨true, h⟩
  obtain ⟨t, ht0, hmono, ⟨n, hn⟩, hcov⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self hc₁ hc₂
  refine ⟨{
    n := n
    t := fun k => t k.val
    monotone := fun i j hij => hmono hij
    start_eq := ht0
    end_eq := hn n le_rfl
    mem_cover := fun i j => by
      obtain ⟨b, hb⟩ := hcov i.val j.val
      cases b with
      | false =>
        left
        rw [Set.image_subset_iff]
        exact hb
      | true =>
        right
        rw [Set.image_subset_iff]
        exact hb
  }⟩

end HomotopySubdivision

end TruthMines.Core.AlgebraicTopology.SeifertVanKampen
