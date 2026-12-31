/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TruthMines.Core.AlgebraicTopology.SeifertVanKampen.Subdivision

/-!
# Seifert–van Kampen Theorem for Fundamental Groups

This module proves the Seifert–van Kampen theorem for fundamental groups as a universal pushout
property, together with its principal structural corollaries (Hatcher, *Algebraic Topology*,
§1.2, Thm. 1.20; Munkres, *Topology*, §70, Thms. 70.1–70.2; Brown, *Topology and
Groupoids*, §6.7).

## Main Definitions and Results

* `incSubspace`, `incInterLeft`, `incInterRight`: canonical homomorphisms on fundamental groups
  induced by subspace inclusions `W ↪ X`, `U ∩ V ↪ U`, and `U ∩ V ↪ V`.
* `sup_range_eq_top`: for open sets `U, V` covering `X` with `x₀ ∈ U ∩ V` and
  `IsPathConnected (U ∩ V)`, the images of `π₁(U, x₀)` and `π₁(V, x₀)` generate `π₁(X, x₀)`:
  `(incSubspace U hx₀.1).range ⊔ (incSubspace V hx₀.2).range = ⊤`.
* `seifertVanKampen_existsUnique` (**Seifert–van Kampen Theorem**, Hatcher Thm. 1.20 / Munkres
  Thm. 70.1): universe-polymorphic universal pushout property of `π₁(X, x₀)` for any group `G`
  and compatible homomorphisms `φU : π₁(U, x₀) →* G`, `φV : π₁(V, x₀) →* G`.
* `seifertVanKampen_lift`: the unique pushout homomorphism `π₁(X, x₀) →* G` with simp lemmas.
* `equivQuotientNormalClosure`: when `SimplyConnectedSpace V`,
  `π₁(X, x₀) ≃* π₁(U, x₀) ⧸ Subgroup.normalClosure (incInterLeft U V hx₀).range`.
* `equivFreeProduct`: when `SimplyConnectedSpace (U ∩ V : Set X)`,
  `π₁(X, x₀) ≃* Monoid.Coprod (π₁(U, x₀)) (π₁(V, x₀))`.
* `simplyConnectedSpace_of_open_cover`: if `U, V` are open, `U ∪ V = Set.univ`,
  `SimplyConnectedSpace U`, `SimplyConnectedSpace V`, and `IsPathConnected (U ∩ V)`, then
  `SimplyConnectedSpace X`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.AlgebraicTopology.SeifertVanKampen

open CategoryTheory Set
open scoped unitInterval

section InclusionMaps

variable {X : Type*} [TopologicalSpace X]

/-- Canonical homomorphism `π₁(W, x₀) →* π₁(X, x₀)` induced by `ContinuousMap.subtypeVal W`. -/
noncomputable def incSubspace (W : Set X) {x₀ : X} (hx₀ : x₀ ∈ W) :
    FundamentalGroup W ⟨x₀, hx₀⟩ →* FundamentalGroup X x₀ :=
  FundamentalGroup.map (ContinuousMap.subtypeVal W) ⟨x₀, hx₀⟩

/-- Canonical homomorphism `π₁(U ∩ V, x₀) →* π₁(U, x₀)` induced by
`ContinuousMap.inclusion Set.inter_subset_left`. -/
noncomputable def incInterLeft (U V : Set X) {x₀ : X} (hx₀ : x₀ ∈ U ∩ V) :
    FundamentalGroup (U ∩ V : Set X) ⟨x₀, hx₀⟩ →* FundamentalGroup U ⟨x₀, hx₀.1⟩ :=
  FundamentalGroup.map (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V))) ⟨x₀, hx₀⟩

/-- Canonical homomorphism `π₁(U ∩ V, x₀) →* π₁(V, x₀)` induced by
`ContinuousMap.inclusion Set.inter_subset_right`. -/
noncomputable def incInterRight (U V : Set X) {x₀ : X} (hx₀ : x₀ ∈ U ∩ V) :
    FundamentalGroup (U ∩ V : Set X) ⟨x₀, hx₀⟩ →* FundamentalGroup V ⟨x₀, hx₀.2⟩ :=
  FundamentalGroup.map (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V))) ⟨x₀, hx₀⟩

lemma incSubspace_apply (W : Set X) {x₀ : X} (hx₀ : x₀ ∈ W)
    (p : Path (⟨x₀, hx₀⟩ : W) ⟨x₀, hx₀⟩) :
    incSubspace W hx₀ (FundamentalGroup.fromPath ⟦p⟧) =
      FundamentalGroup.fromPath ⟦p.map continuous_subtype_val⟧ :=
  rfl

lemma incInterLeft_apply (U V : Set X) {x₀ : X} (hx₀ : x₀ ∈ U ∩ V)
    (p : Path (⟨x₀, hx₀⟩ : (U ∩ V : Set X)) ⟨x₀, hx₀⟩) :
    incInterLeft U V hx₀ (FundamentalGroup.fromPath ⟦p⟧) =
      FundamentalGroup.fromPath ⟦p.map (continuous_inclusion (Set.inter_subset_left (s := U) (t := V)))⟧ :=
  rfl

lemma incInterRight_apply (U V : Set X) {x₀ : X} (hx₀ : x₀ ∈ U ∩ V)
    (p : Path (⟨x₀, hx₀⟩ : (U ∩ V : Set X)) ⟨x₀, hx₀⟩) :
    incInterRight U V hx₀ (FundamentalGroup.fromPath ⟦p⟧) =
      FundamentalGroup.fromPath ⟦p.map (continuous_inclusion (Set.inter_subset_right (s := U) (t := V)))⟧ :=
  rfl

/-- The pushout square of fundamental-group inclusion homomorphisms commutes. -/
theorem incSubspace_comp_incInterLeft (U V : Set X) {x₀ : X} (hx₀ : x₀ ∈ U ∩ V) :
    (incSubspace U hx₀.1).comp (incInterLeft U V hx₀) =
      (incSubspace V hx₀.2).comp (incInterRight U V hx₀) := by
  ext ⟨p⟩
  induction p using Quotient.inductionOn with
  | h q =>
    change (⟦(q.map (continuous_inclusion (Set.inter_subset_left (s := U) (t := V)))).map
        continuous_subtype_val⟧ : Path.Homotopic.Quotient x₀ x₀) =
      ⟦(q.map (continuous_inclusion (Set.inter_subset_right (s := U) (t := V)))).map
        continuous_subtype_val⟧
    congr 1

end InclusionMaps

section ConnectedComponentInCover

variable {X : Type*} [TopologicalSpace X]

/-- If `U, V` are open covering `X`, `x₀ ∈ U ∩ V`, and `U ∩ V` is path-connected, then every point
`y ∈ U` that lies in the path component of `x₀` in `X` is joined to `x₀` by a path inside `U`. -/
private lemma joined_in_left_of_joined {U V : Set X} {x₀ y : X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hx₀ : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (hy : y ∈ U) (hj : Joined x₀ y) :
    Joined (⟨x₀, hx₀.1⟩ : U) ⟨y, hy⟩ := by
  have : PathConnectedSpace (U ∩ V : Set X) := isPathConnected_iff_pathConnectedSpace.mp hconn
  by_cases hyV : y ∈ V
  · let q := PathConnectedSpace.somePath (⟨x₀, hx₀⟩ : (U ∩ V : Set X)) ⟨y, hy, hyV⟩
    exact ⟨q.map (continuous_inclusion (Set.inter_subset_left (s := U) (t := V)))⟩
  · let p : Path y x₀ := hj.symm.somePath
    let S : Set ℝ := {r : ℝ | ∃ hr : r ∈ I, p ⟨r, hr⟩ ∈ V}
    have h1S : (1 : ℝ) ∈ S := ⟨right_mem_Icc.mpr zero_le_one, by simpa [p.target] using hx₀.2⟩
    have hSne : S.Nonempty := ⟨1, h1S⟩
    have hSbdd : BddBelow S := ⟨0, fun r ⟨hr, _⟩ => hr.1⟩
    let r₀ : ℝ := sInf S
    have hr₀_nonneg : 0 ≤ r₀ := le_csInf hSne (fun r ⟨hr, _⟩ => hr.1)
    have hr₀_le_one : r₀ ≤ 1 := csInf_le hSbdd h1S
    let t₀ : I := ⟨r₀, hr₀_nonneg, hr₀_le_one⟩
    have hpt₀_notV : p t₀ ∉ V := by
      intro hpV
      have hr₀_ne0 : r₀ ≠ 0 := by
        intro h0
        have ht0 : t₀ = 0 := Subtype.ext h0
        rw [ht0, p.source] at hpV
        exact hyV hpV
      have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀_nonneg hr₀_ne0.symm
      have hopen : IsOpen (p ⁻¹' V) := hV.preimage p.continuous
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t₀ hpV
      let r' : ℝ := max 0 (r₀ - ε / 2)
      have hr'_memI : r' ∈ I := by
        constructor
        · exact le_max_left _ _
        · exact max_le zero_le_one (by linarith)
      have hr'_lt : r' < r₀ := max_lt hr₀_pos (by linarith)
      have hr'_ball : (⟨r', hr'_memI⟩ : I) ∈ Metric.ball t₀ ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        constructor
        · have : r₀ - ε / 2 ≤ r' := le_max_right _ _
          linarith
        · linarith
      have hr'_S : r' ∈ S := ⟨hr'_memI, hball hr'_ball⟩
      exact not_lt_of_ge (csInf_le hSbdd hr'_S) hr'_lt
    have hpt₀_U : p t₀ ∈ U := by
      have hmem : p t₀ ∈ U ∪ V := by rw [hUV]; trivial
      exact hmem.resolve_right hpt₀_notV
    have hopenU : IsOpen (p ⁻¹' U) := hU.preimage p.continuous
    obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.mp hopenU t₀ hpt₀_U
    obtain ⟨r₁, hr₁S, hr₁_lt⟩ := exists_lt_of_csInf_lt hSne (lt_add_of_pos_right r₀ hε)
    obtain ⟨hr₁I, hpt₁V⟩ := hr₁S
    have hr₀_le_r₁ : r₀ ≤ r₁ := csInf_le hSbdd ⟨hr₁I, hpt₁V⟩
    let t₁ : I := ⟨r₁, hr₁I⟩
    have hp_sub_U : ∀ s : I, p.subpath 0 t₁ s ∈ U := by
      intro s
      have hmem : p.subpath 0 t₁ s ∈ Set.range (p.subpath 0 t₁) := ⟨s, rfl⟩
      rw [Path.range_subpath_of_le p 0 t₁ (Subtype.coe_le_coe.mp (by simpa using hr₁I.1))] at hmem
      obtain ⟨t, ht, hpt⟩ := hmem
      rw [← hpt]
      by_cases htr : (t : ℝ) < r₀
      · have hnotV : p t ∉ V := fun hV' =>
          not_lt_of_ge (csInf_le hSbdd ⟨t.property, hV'⟩) htr
        have hmem' : p t ∈ U ∪ V := by rw [hUV]; trivial
        exact hmem'.resolve_right hnotV
      · have hr₀_le_t : r₀ ≤ (t : ℝ) := not_lt.mp htr
        have ht_le_r₁ : (t : ℝ) ≤ r₁ := ht.2
        have ht_ball : t ∈ Metric.ball t₀ ε := by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
          constructor <;> linarith
        exact hballU ht_ball
    have hpt₁U : p t₁ ∈ U := by
      have := hp_sub_U 1
      simpa using this
    let q₁ : Path (⟨y, hy⟩ : U) ⟨p t₁, hpt₁U⟩ :=
      (liftPath (p.subpath 0 t₁) hp_sub_U).cast
        (Subtype.ext (by simp)) (Subtype.ext (by simp))
    let q₂ : Path (⟨p t₁, hpt₁U⟩ : U) ⟨x₀, hx₀.1⟩ :=
      (PathConnectedSpace.somePath (⟨p t₁, hpt₁U, hpt₁V⟩ : (U ∩ V : Set X)) ⟨x₀, hx₀⟩).map
        (continuous_inclusion (Set.inter_subset_left (s := U) (t := V)))
    exact ⟨(q₁.trans q₂).symm⟩

private lemma joined_in_right_of_joined {U V : Set X} {x₀ y : X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hx₀ : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (hy : y ∈ V) (hj : Joined x₀ y) :
    Joined (⟨x₀, hx₀.2⟩ : V) ⟨y, hy⟩ :=
  joined_in_left_of_joined hV hU (by rw [Set.union_comm, hUV])
    ⟨hx₀.2, hx₀.1⟩ (by rwa [Set.inter_comm]) hy hj

end ConnectedComponentInCover

section WhiskersAndPushout

universe u v

variable {X : Type u} [TopologicalSpace X]
variable {U V : Set X} {x₀ : X}

/-- Internal whiskering structure associating a basepoint-connecting path to every point in the
path component of `x₀`, consistently across `U`, `V`, and `U ∩ V`, with the constant path at `x₀`. -/
private structure WhiskerData (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) where
  pathUV : ∀ (x : X) (hx : x ∈ U ∩ V), Path (⟨x₀, hx₀⟩ : (U ∩ V : Set X)) ⟨x, hx⟩
  pathU : ∀ (x : X) (hx : x ∈ U), Joined x₀ x → Path (⟨x₀, hx₀.1⟩ : U) ⟨x, hx⟩
  pathV : ∀ (x : X) (hx : x ∈ V), Joined x₀ x → Path (⟨x₀, hx₀.2⟩ : V) ⟨x, hx⟩
  pathUV_base : pathUV x₀ hx₀ = Path.refl (⟨x₀, hx₀⟩ : (U ∩ V : Set X))
  pathU_of_inter : ∀ (x : X) (hx : x ∈ U ∩ V) (hj : Joined x₀ x),
    pathU x hx.1 hj = (pathUV x hx).map (continuous_inclusion (Set.inter_subset_left (s := U) (t := V)))
  pathV_of_inter : ∀ (x : X) (hx : x ∈ U ∩ V) (hj : Joined x₀ x),
    pathV x hx.2 hj = (pathUV x hx).map (continuous_inclusion (Set.inter_subset_right (s := U) (t := V)))

private noncomputable def mkWhiskerData
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hx₀ : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V)) :
    WhiskerData U V x₀ hx₀ := by
  classical
  have : PathConnectedSpace (U ∩ V : Set X) := isPathConnected_iff_pathConnectedSpace.mp hconn
  let pUV : ∀ (x : X) (hx : x ∈ U ∩ V), Path (⟨x₀, hx₀⟩ : (U ∩ V : Set X)) ⟨x, hx⟩ :=
    fun x hx =>
      if h : x = x₀ then
        (Path.refl (⟨x₀, hx₀⟩ : (U ∩ V : Set X))).cast rfl (Subtype.ext h)
      else
        PathConnectedSpace.somePath (⟨x₀, hx₀⟩ : (U ∩ V : Set X)) ⟨x, hx⟩
  refine {
    pathUV := pUV
    pathU := fun x hx hj =>
      if hV' : x ∈ V then
        (pUV x ⟨hx, hV'⟩).map (continuous_inclusion (Set.inter_subset_left (s := U) (t := V)))
      else
        (joined_in_left_of_joined hU hV hUV hx₀ hconn hx hj).somePath
    pathV := fun x hx hj =>
      if hU' : x ∈ U then
        (pUV x ⟨hU', hx⟩).map (continuous_inclusion (Set.inter_subset_right (s := U) (t := V)))
      else
        (joined_in_right_of_joined hU hV hUV hx₀ hconn hx hj).somePath
    pathUV_base := by simp [pUV]
    pathU_of_inter := fun x hx hj => by simp [hx.2]
    pathV_of_inter := fun x hx hj => by simp [hx.1]
  }

namespace WhiskerData

variable {hx₀ : x₀ ∈ U ∩ V}

private lemma pathU_base (W : WhiskerData U V x₀ hx₀) (hj : Joined x₀ x₀) :
    W.pathU x₀ hx₀.1 hj = Path.refl (⟨x₀, hx₀.1⟩ : U) := by
  rw [W.pathU_of_inter x₀ hx₀ hj, W.pathUV_base]
  ext _
  rfl

private lemma pathV_base (W : WhiskerData U V x₀ hx₀) (hj : Joined x₀ x₀) :
    W.pathV x₀ hx₀.2 hj = Path.refl (⟨x₀, hx₀.2⟩ : V) := by
  rw [W.pathV_of_inter x₀ hx₀ hj, W.pathUV_base]
  ext _
  rfl

/-- Ambient whiskering path in `X` from `x₀` to `x`, agreeing with both `W.pathU` and `W.pathV`. -/
private noncomputable def pathX (W : WhiskerData U V x₀ hx₀) (hUV : U ∪ V = Set.univ)
    (x : X) (hj : Joined x₀ x) : Path x₀ x := by
  classical
  exact if hU : x ∈ U then
    (W.pathU x hU hj).map continuous_subtype_val
  else
    have hV : x ∈ V := (by rw [hUV]; trivial : x ∈ U ∪ V).resolve_left hU
    (W.pathV x hV hj).map continuous_subtype_val

private lemma pathX_of_mem_U (W : WhiskerData U V x₀ hx₀) (hUV : U ∪ V = Set.univ)
    {x : X} (hx : x ∈ U) (hj : Joined x₀ x) :
    W.pathX hUV x hj = (W.pathU x hx hj).map continuous_subtype_val := by
  classical
  simp [pathX, hx]

private lemma pathX_of_mem_V (W : WhiskerData U V x₀ hx₀) (hUV : U ∪ V = Set.univ)
    {x : X} (hx : x ∈ V) (hj : Joined x₀ x) :
    W.pathX hUV x hj = (W.pathV x hx hj).map continuous_subtype_val := by
  classical
  by_cases hU : x ∈ U
  · simp only [pathX, hU, ↓reduceDIte,
      W.pathU_of_inter x ⟨hU, hx⟩ hj, W.pathV_of_inter x ⟨hU, hx⟩ hj]
    ext _
    rfl
  · simp [pathX, hU]

private lemma pathX_base (W : WhiskerData U V x₀ hx₀) (hUV : U ∪ V = Set.univ)
    (hj : Joined x₀ x₀) :
    W.pathX hUV x₀ hj = Path.refl x₀ := by
  rw [W.pathX_of_mem_U hUV hx₀.1 hj, W.pathU_base]
  ext _
  rfl

private lemma pathX_eq_refl_of_eq (W : WhiskerData U V x₀ hx₀) (hUV : U ∪ V = Set.univ)
    {y : X} (hy : y = x₀) (hj : Joined x₀ y) :
    W.pathX hUV y hj = (Path.refl x₀).cast rfl hy := by
  subst hy
  exact W.pathX_base hUV hj

/-- Loop in `U` obtained by whiskering a path `p` in `U` at both endpoints. -/
private noncomputable def loopU (W : WhiskerData U V x₀ hx₀)
    {a b : X} {ha : a ∈ U} {hb : b ∈ U}
    (p : Path (⟨a, ha⟩ : U) ⟨b, hb⟩) (hja : Joined x₀ a) (hjb : Joined x₀ b) :
    Path (⟨x₀, hx₀.1⟩ : U) ⟨x₀, hx₀.1⟩ :=
  ((W.pathU a ha hja).trans p).trans (W.pathU b hb hjb).symm

/-- Loop in `V` obtained by whiskering a path `p` in `V` at both endpoints. -/
private noncomputable def loopV (W : WhiskerData U V x₀ hx₀)
    {a b : X} {ha : a ∈ V} {hb : b ∈ V}
    (p : Path (⟨a, ha⟩ : V) ⟨b, hb⟩) (hja : Joined x₀ a) (hjb : Joined x₀ b) :
    Path (⟨x₀, hx₀.2⟩ : V) ⟨x₀, hx₀.2⟩ :=
  ((W.pathV a ha hja).trans p).trans (W.pathV b hb hjb).symm

/-- Loop in `U ∩ V` obtained by whiskering a path `p` in `U ∩ V` at both endpoints. -/
private noncomputable def loopUV (W : WhiskerData U V x₀ hx₀)
    {a b : X} {ha : a ∈ U ∩ V} {hb : b ∈ U ∩ V}
    (p : Path (⟨a, ha⟩ : (U ∩ V : Set X)) ⟨b, hb⟩) :
    Path (⟨x₀, hx₀⟩ : (U ∩ V : Set X)) ⟨x₀, hx₀⟩ :=
  ((W.pathUV a ha).trans p).trans (W.pathUV b hb).symm

private lemma loopU_homotopic_of_homotopic (W : WhiskerData U V x₀ hx₀)
    {a b : X} {ha : a ∈ U} {hb : b ∈ U}
    {p q : Path (⟨a, ha⟩ : U) ⟨b, hb⟩} (h : p.Homotopic q)
    (hja : Joined x₀ a) (hjb : Joined x₀ b) :
    (W.loopU p hja hjb).Homotopic (W.loopU q hja hjb) :=
  ((Path.Homotopic.refl _).hcomp h).hcomp (Path.Homotopic.refl _)

private lemma loopV_homotopic_of_homotopic (W : WhiskerData U V x₀ hx₀)
    {a b : X} {ha : a ∈ V} {hb : b ∈ V}
    {p q : Path (⟨a, ha⟩ : V) ⟨b, hb⟩} (h : p.Homotopic q)
    (hja : Joined x₀ a) (hjb : Joined x₀ b) :
    (W.loopV p hja hjb).Homotopic (W.loopV q hja hjb) :=
  ((Path.Homotopic.refl _).hcomp h).hcomp (Path.Homotopic.refl _)

private lemma groupoid_whisker_mul {Y : Type*} [TopologicalSpace Y] {w a b c : Y}
    (α : FundamentalGroupoid.mk w ⟶ FundamentalGroupoid.mk a)
    (β : FundamentalGroupoid.mk w ⟶ FundamentalGroupoid.mk b)
    (γ : FundamentalGroupoid.mk w ⟶ FundamentalGroupoid.mk c)
    (p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b)
    (q : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk c) :
    (α ≫ (p ≫ q)) ≫ Groupoid.inv γ =
      ((α ≫ p) ≫ Groupoid.inv β) ≫ ((β ≫ q) ≫ Groupoid.inv γ) := by
  simp only [Category.assoc]
  rw [← Category.assoc (Groupoid.inv β) β, Groupoid.inv_comp, Category.id_comp]

private lemma loopU_trans (W : WhiskerData U V x₀ hx₀)
    {a b c : X} {ha : a ∈ U} {hb : b ∈ U} {hc : c ∈ U}
    (p : Path (⟨a, ha⟩ : U) ⟨b, hb⟩) (q : Path (⟨b, hb⟩ : U) ⟨c, hc⟩)
    (hja : Joined x₀ a) (hjb : Joined x₀ b) (hjc : Joined x₀ c) :
    FundamentalGroup.fromPath ⟦W.loopU (p.trans q) hja hjc⟧ =
      FundamentalGroup.fromPath ⟦W.loopU q hjb hjc⟧ *
        FundamentalGroup.fromPath ⟦W.loopU p hja hjb⟧ := by
  rw [FundamentalGroup.mul_def]
  change FundamentalGroup.fromPath (FundamentalGroupoid.fromPath ⟦W.loopU (p.trans q) hja hjc⟧) =
    FundamentalGroup.fromPath (FundamentalGroupoid.fromPath ⟦W.loopU p hja hjb⟧ ≫
      FundamentalGroupoid.fromPath ⟦W.loopU q hjb hjc⟧)
  congr 1
  exact groupoid_whisker_mul
    (FundamentalGroupoid.fromPath ⟦W.pathU a ha hja⟧)
    (FundamentalGroupoid.fromPath ⟦W.pathU b hb hjb⟧)
    (FundamentalGroupoid.fromPath ⟦W.pathU c hc hjc⟧)
    (FundamentalGroupoid.fromPath ⟦p⟧)
    (FundamentalGroupoid.fromPath ⟦q⟧)

private lemma loopV_trans (W : WhiskerData U V x₀ hx₀)
    {a b c : X} {ha : a ∈ V} {hb : b ∈ V} {hc : c ∈ V}
    (p : Path (⟨a, ha⟩ : V) ⟨b, hb⟩) (q : Path (⟨b, hb⟩ : V) ⟨c, hc⟩)
    (hja : Joined x₀ a) (hjb : Joined x₀ b) (hjc : Joined x₀ c) :
    FundamentalGroup.fromPath ⟦W.loopV (p.trans q) hja hjc⟧ =
      FundamentalGroup.fromPath ⟦W.loopV q hjb hjc⟧ *
        FundamentalGroup.fromPath ⟦W.loopV p hja hjb⟧ := by
  rw [FundamentalGroup.mul_def]
  change FundamentalGroup.fromPath (FundamentalGroupoid.fromPath ⟦W.loopV (p.trans q) hja hjc⟧) =
    FundamentalGroup.fromPath (FundamentalGroupoid.fromPath ⟦W.loopV p hja hjb⟧ ≫
      FundamentalGroupoid.fromPath ⟦W.loopV q hjb hjc⟧)
  congr 1
  exact groupoid_whisker_mul
    (FundamentalGroupoid.fromPath ⟦W.pathV a ha hja⟧)
    (FundamentalGroupoid.fromPath ⟦W.pathV b hb hjb⟧)
    (FundamentalGroupoid.fromPath ⟦W.pathV c hc hjc⟧)
    (FundamentalGroupoid.fromPath ⟦p⟧)
    (FundamentalGroupoid.fromPath ⟦q⟧)

private lemma loopU_refl (W : WhiskerData U V x₀ hx₀) {a : X} (ha : a ∈ U) (hja : Joined x₀ a) :
    FundamentalGroup.fromPath ⟦W.loopU (Path.refl (⟨a, ha⟩ : U)) hja hja⟧ = 1 := by
  change FundamentalGroup.fromPath
      (FundamentalGroupoid.fromPath ⟦W.loopU (Path.refl (⟨a, ha⟩ : U)) hja hja⟧) =
    FundamentalGroup.fromPath (𝟙 (FundamentalGroupoid.mk (⟨x₀, hx₀.1⟩ : U)))
  congr 1
  change (FundamentalGroupoid.fromPath ⟦W.pathU a ha hja⟧ ≫ 𝟙 _) ≫
      Groupoid.inv (FundamentalGroupoid.fromPath ⟦W.pathU a ha hja⟧) = 𝟙 _
  simp only [Category.comp_id, Groupoid.comp_inv]

private lemma loopV_refl (W : WhiskerData U V x₀ hx₀) {a : X} (ha : a ∈ V) (hja : Joined x₀ a) :
    FundamentalGroup.fromPath ⟦W.loopV (Path.refl (⟨a, ha⟩ : V)) hja hja⟧ = 1 := by
  change FundamentalGroup.fromPath
      (FundamentalGroupoid.fromPath ⟦W.loopV (Path.refl (⟨a, ha⟩ : V)) hja hja⟧) =
    FundamentalGroup.fromPath (𝟙 (FundamentalGroupoid.mk (⟨x₀, hx₀.2⟩ : V)))
  congr 1
  change (FundamentalGroupoid.fromPath ⟦W.pathV a ha hja⟧ ≫ 𝟙 _) ≫
      Groupoid.inv (FundamentalGroupoid.fromPath ⟦W.pathV a ha hja⟧) = 𝟙 _
  simp only [Category.comp_id, Groupoid.comp_inv]

private lemma loopU_base (W : WhiskerData U V x₀ hx₀)
    (p : Path (⟨x₀, hx₀.1⟩ : U) ⟨x₀, hx₀.1⟩) (hj : Joined x₀ x₀) :
    FundamentalGroup.fromPath ⟦W.loopU p hj hj⟧ = FundamentalGroup.fromPath ⟦p⟧ := by
  change FundamentalGroup.fromPath (FundamentalGroupoid.fromPath ⟦W.loopU p hj hj⟧) =
    FundamentalGroup.fromPath (FundamentalGroupoid.fromPath ⟦p⟧)
  congr 1
  simp only [loopU, W.pathU_base hj]
  change (𝟙 _ ≫ FundamentalGroupoid.fromPath ⟦p⟧) ≫ Groupoid.inv (𝟙 _) =
    FundamentalGroupoid.fromPath ⟦p⟧
  simp

private lemma loopV_base (W : WhiskerData U V x₀ hx₀)
    (p : Path (⟨x₀, hx₀.2⟩ : V) ⟨x₀, hx₀.2⟩) (hj : Joined x₀ x₀) :
    FundamentalGroup.fromPath ⟦W.loopV p hj hj⟧ = FundamentalGroup.fromPath ⟦p⟧ := by
  change FundamentalGroup.fromPath (FundamentalGroupoid.fromPath ⟦W.loopV p hj hj⟧) =
    FundamentalGroup.fromPath (FundamentalGroupoid.fromPath ⟦p⟧)
  congr 1
  simp only [loopV, W.pathV_base hj]
  change (𝟙 _ ≫ FundamentalGroupoid.fromPath ⟦p⟧) ≫ Groupoid.inv (𝟙 _) =
    FundamentalGroupoid.fromPath ⟦p⟧
  simp

end WhiskerData

/-- **Generation theorem (Seifert–van Kampen, surjectivity part):**
For an open cover `U ∪ V = Set.univ` with `x₀ ∈ U ∩ V` and `IsPathConnected (U ∩ V)`, the images
of `π₁(U, x₀)` and `π₁(V, x₀)` generate `π₁(X, x₀)`. -/
theorem sup_range_eq_top (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hx₀ : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V)) :
    (incSubspace U hx₀.1).range ⊔ (incSubspace V hx₀.2).range = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨γ, rfl⟩ : ∃ γ : Path x₀ x₀, FundamentalGroup.fromPath ⟦γ⟧ = g := by
    rcases g with ⟨q⟩
    induction q using Quotient.inductionOn with
    | h γ => exact ⟨γ, rfl⟩
  let W := mkWhiskerData hU hV hUV hx₀ hconn
  obtain ⟨P⟩ := exists_pathPartition hU hV hUV γ
  let S : Subgroup (FundamentalGroup X x₀) :=
    (incSubspace U hx₀.1).range ⊔ (incSubspace V hx₀.2).range
  have hjoined : ∀ k : Fin (P.n + 1), Joined x₀ (γ (P.t k)) := fun k =>
    ⟨(γ.subpath 0 (P.t k)).cast γ.source.symm rfl⟩
  have hind : ∀ (k : ℕ) (hk : k ≤ P.n),
      let idx : Fin (P.n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
      let pref : Path x₀ (γ (P.t idx)) := (γ.subpath 0 (P.t idx)).cast γ.source.symm rfl
      FundamentalGroup.fromPath ⟦pref.trans (W.pathX hUV (γ (P.t idx)) (hjoined idx)).symm⟧ ∈ S := by
    intro k
    induction k with
    | zero =>
      intro hk
      dsimp only
      have hgx : γ (P.t 0) = x₀ := by rw [P.start_eq, γ.source]
      have h1 : ((γ.subpath 0 (P.t 0)).cast γ.source.symm rfl :
          Path x₀ (γ (P.t 0))) = (Path.refl x₀).cast rfl hgx := by
        ext s; simp [P.start_eq, Path.subpath]
      have h2 : W.pathX hUV (γ (P.t 0)) (hjoined 0) = (Path.refl x₀).cast rfl hgx :=
        W.pathX_eq_refl_of_eq hUV hgx _
      change FundamentalGroup.fromPath
          ⟦((γ.subpath 0 (P.t 0)).cast γ.source.symm rfl).trans
            (W.pathX hUV (γ (P.t 0)) (hjoined 0)).symm⟧ ∈ S
      have heq : FundamentalGroup.fromPath
          ⟦((γ.subpath 0 (P.t 0)).cast γ.source.symm rfl).trans
            (W.pathX hUV (γ (P.t 0)) (hjoined 0)).symm⟧ = 1 := by
        rw [h1, h2]
        congr 1
        exact Groupoid.comp_inv (FundamentalGroupoid.fromPath ⟦(Path.refl x₀).cast rfl hgx⟧)
      rw [heq]
      exact S.one_mem
    | succ k ih =>
      intro hk
      dsimp only
      let fk : Fin P.n := ⟨k, hk⟩
      have hprev := ih (Nat.le_of_succ_le hk)
      dsimp only at hprev
      let segLoop : Path x₀ x₀ :=
        ((W.pathX hUV (γ (P.t fk.castSucc)) (hjoined fk.castSucc)).trans (P.seg fk)).trans
          (W.pathX hUV (γ (P.t fk.succ)) (hjoined fk.succ)).symm
      have hseg_mem : FundamentalGroup.fromPath ⟦segLoop⟧ ∈ S := by
        rcases P.mem_cover fk with hsegU | hsegV
        · have hmemU : ∀ s, P.seg fk s ∈ U := fun s => hsegU ⟨s, rfl⟩
          have hloop_eq : (W.loopU (liftPath (P.seg fk) hmemU) (hjoined fk.castSucc) (hjoined fk.succ)).map
              continuous_subtype_val = segLoop := by
            rw [WhiskerData.loopU, Path.map_trans, Path.map_trans, ← Path.map_symm, liftPath_map_val,
              ← W.pathX_of_mem_U hUV _ (hjoined fk.castSucc),
              ← W.pathX_of_mem_U hUV _ (hjoined fk.succ)]
          have : FundamentalGroup.fromPath ⟦segLoop⟧ =
              incSubspace U hx₀.1 (FundamentalGroup.fromPath
                ⟦W.loopU (liftPath (P.seg fk) hmemU) (hjoined fk.castSucc) (hjoined fk.succ)⟧) := by
            rw [incSubspace_apply, hloop_eq]
          rw [this]
          exact Subgroup.mem_sup_left ⟨_, rfl⟩
        · have hmemV : ∀ s, P.seg fk s ∈ V := fun s => hsegV ⟨s, rfl⟩
          have hloop_eq : (W.loopV (liftPath (P.seg fk) hmemV) (hjoined fk.castSucc) (hjoined fk.succ)).map
              continuous_subtype_val = segLoop := by
            rw [WhiskerData.loopV, Path.map_trans, Path.map_trans, ← Path.map_symm, liftPath_map_val,
              ← W.pathX_of_mem_V hUV _ (hjoined fk.castSucc),
              ← W.pathX_of_mem_V hUV _ (hjoined fk.succ)]
          have : FundamentalGroup.fromPath ⟦segLoop⟧ =
              incSubspace V hx₀.2 (FundamentalGroup.fromPath
                ⟦W.loopV (liftPath (P.seg fk) hmemV) (hjoined fk.castSucc) (hjoined fk.succ)⟧) := by
            rw [incSubspace_apply, hloop_eq]
          rw [this]
          exact Subgroup.mem_sup_right ⟨_, rfl⟩
      have hmul : FundamentalGroup.fromPath
          ⟦((γ.subpath 0 (P.t fk.succ)).cast γ.source.symm rfl).trans
            (W.pathX hUV (γ (P.t fk.succ)) (hjoined fk.succ)).symm⟧ =
          FundamentalGroup.fromPath ⟦segLoop⟧ *
            FundamentalGroup.fromPath
              ⟦((γ.subpath 0 (P.t fk.castSucc)).cast γ.source.symm rfl).trans
                (W.pathX hUV (γ (P.t fk.castSucc)) (hjoined fk.castSucc)).symm⟧ := by
        rw [FundamentalGroup.mul_def]
        congr 1
        have hsub : FundamentalGroupoid.fromPath
            ⟦(γ.subpath 0 (P.t fk.succ)).cast γ.source.symm rfl⟧ =
            FundamentalGroupoid.fromPath
              ⟦(γ.subpath 0 (P.t fk.castSucc)).cast γ.source.symm rfl⟧ ≫
            FundamentalGroupoid.fromPath ⟦P.seg fk⟧ := by
          have h1 := Path.Homotopic.subpath_trans_subpath γ 0 (P.t fk.castSucc) (P.t fk.succ)
          have hsrc : x₀ = γ 0 := γ.source.symm
          have h2 := h1.symm.pathCast hsrc rfl
          have h3 : ((γ.subpath 0 (P.t fk.castSucc)).trans (γ.subpath (P.t fk.castSucc) (P.t fk.succ))).cast
              hsrc rfl =
              ((γ.subpath 0 (P.t fk.castSucc)).cast hsrc rfl).trans (P.seg fk) := by
            apply Path.ext; funext s
            change (((γ.subpath 0 (P.t fk.castSucc)).trans (P.seg fk)) s) =
              ((((γ.subpath 0 (P.t fk.castSucc)).cast hsrc rfl).trans (P.seg fk)) s)
            rw [Path.trans_apply (γ.subpath 0 (P.t fk.castSucc)) (P.seg fk) s,
                Path.trans_apply ((γ.subpath 0 (P.t fk.castSucc)).cast hsrc rfl) (P.seg fk) s]
            split_ifs <;> rfl
          rw [h3] at h2
          exact Quotient.sound h2
        change FundamentalGroupoid.fromPath ⟦(γ.subpath 0 (P.t fk.succ)).cast γ.source.symm rfl⟧ ≫
            Groupoid.inv (FundamentalGroupoid.fromPath ⟦W.pathX hUV (γ (P.t fk.succ)) (hjoined fk.succ)⟧) =
          (FundamentalGroupoid.fromPath ⟦(γ.subpath 0 (P.t fk.castSucc)).cast γ.source.symm rfl⟧ ≫
            Groupoid.inv (FundamentalGroupoid.fromPath ⟦W.pathX hUV (γ (P.t fk.castSucc)) (hjoined fk.castSucc)⟧)) ≫
          ((FundamentalGroupoid.fromPath ⟦W.pathX hUV (γ (P.t fk.castSucc)) (hjoined fk.castSucc)⟧ ≫
            FundamentalGroupoid.fromPath ⟦P.seg fk⟧) ≫
            Groupoid.inv (FundamentalGroupoid.fromPath ⟦W.pathX hUV (γ (P.t fk.succ)) (hjoined fk.succ)⟧))
        rw [hsub]
        simp only [Category.assoc]
        rw [← Category.assoc (Groupoid.inv (FundamentalGroupoid.fromPath ⟦W.pathX hUV (γ (P.t fk.castSucc)) (hjoined fk.castSucc)⟧)),
            Groupoid.inv_comp, Category.id_comp]
      change FundamentalGroup.fromPath
          ⟦((γ.subpath 0 (P.t fk.succ)).cast γ.source.symm rfl).trans
            (W.pathX hUV (γ (P.t fk.succ)) (hjoined fk.succ)).symm⟧ ∈ S
      rw [hmul]
      exact S.mul_mem hseg_mem hprev
  have hlast : FundamentalGroup.fromPath
      ⟦((γ.subpath 0 (P.t (Fin.last P.n))).cast γ.source.symm rfl).trans
        (W.pathX hUV (γ (P.t (Fin.last P.n))) (hjoined (Fin.last P.n))).symm⟧ ∈ S :=
    hind P.n le_rfl
  have hlast_eq : FundamentalGroup.fromPath
      ⟦((γ.subpath 0 (P.t (Fin.last P.n))).cast γ.source.symm rfl).trans
        (W.pathX hUV (γ (P.t (Fin.last P.n))) (hjoined (Fin.last P.n))).symm⟧ =
      FundamentalGroup.fromPath ⟦γ⟧ := by
    have h1 : P.t (Fin.last P.n) = 1 := P.end_eq
    have hgx : γ (P.t (Fin.last P.n)) = x₀ := by simp [h1, γ.target]
    have hsub : (γ.subpath 0 (P.t (Fin.last P.n))).cast γ.source.symm rfl =
        γ.cast rfl hgx := by
      ext s; simp [h1, Path.subpath]
    have hwx : W.pathX hUV (γ (P.t (Fin.last P.n))) (hjoined (Fin.last P.n)) =
        (Path.refl x₀).cast rfl hgx :=
      W.pathX_eq_refl_of_eq hUV hgx _
    congr 1
    rw [hsub, hwx]
    have hcast : ∀ {y : X} (h : y = x₀),
        (⟦(γ.cast rfl h).trans ((Path.refl x₀).cast rfl h).symm⟧ :
          Path.Homotopic.Quotient x₀ x₀) = ⟦γ⟧ := by
      rintro y rfl
      change FundamentalGroupoid.fromPath ⟦γ⟧ ≫ Groupoid.inv (𝟙 _) =
        FundamentalGroupoid.fromPath ⟦γ⟧
      simp
    exact hcast hgx
  rwa [hlast_eq] at hlast

section PushoutConstruction

variable {G : Type v} [Group G]
variable {hx₀ : x₀ ∈ U ∩ V}

/-- Elementary evaluation of a path in `U` via `φU` and whiskering `W`. -/
private noncomputable def evalU (W : WhiskerData U V x₀ hx₀)
    (φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G)
    {a b : X} {ha : a ∈ U} {hb : b ∈ U}
    (p : Path (⟨a, ha⟩ : U) ⟨b, hb⟩) (hja : Joined x₀ a) (hjb : Joined x₀ b) : G :=
  φU (FundamentalGroup.fromPath ⟦W.loopU p hja hjb⟧)

/-- Elementary evaluation of a path in `V` via `φV` and whiskering `W`. -/
private noncomputable def evalV (W : WhiskerData U V x₀ hx₀)
    (φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G)
    {a b : X} {ha : a ∈ V} {hb : b ∈ V}
    (p : Path (⟨a, ha⟩ : V) ⟨b, hb⟩) (hja : Joined x₀ a) (hjb : Joined x₀ b) : G :=
  φV (FundamentalGroup.fromPath ⟦W.loopV p hja hjb⟧)

/-- Agreement of `evalU` and `evalV` on paths lying in `U ∩ V`. -/
private lemma evalU_eq_evalV (W : WhiskerData U V x₀ hx₀)
    (φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G)
    (φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G)
    (hcompat : φU.comp (incInterLeft U V hx₀) = φV.comp (incInterRight U V hx₀))
    {a b : X} (p : Path a b) (hpU : ∀ s, p s ∈ U) (hpV : ∀ s, p s ∈ V)
    (hja : Joined x₀ a) (hjb : Joined x₀ b) :
    evalU W φU (liftPath p hpU) hja hjb = evalV W φV (liftPath p hpV) hja hjb := by
  let pUV := liftPath (W := U ∩ V) p (fun s => ⟨hpU s, hpV s⟩)
  have h1 : W.loopU (liftPath p hpU) hja hjb =
      (W.loopUV pUV).map (continuous_inclusion (Set.inter_subset_left (s := U) (t := V))) := by
    rw [WhiskerData.loopU, WhiskerData.loopUV, Path.map_trans, Path.map_trans, ← Path.map_symm,
      W.pathU_of_inter a ⟨p.source ▸ hpU 0, p.source ▸ hpV 0⟩ hja,
      W.pathU_of_inter b ⟨p.target ▸ hpU 1, p.target ▸ hpV 1⟩ hjb]
    rfl
  have h2 : W.loopV (liftPath p hpV) hja hjb =
      (W.loopUV pUV).map (continuous_inclusion (Set.inter_subset_right (s := U) (t := V))) := by
    rw [WhiskerData.loopV, WhiskerData.loopUV, Path.map_trans, Path.map_trans, ← Path.map_symm,
      W.pathV_of_inter a ⟨p.source ▸ hpU 0, p.source ▸ hpV 0⟩ hja,
      W.pathV_of_inter b ⟨p.target ▸ hpU 1, p.target ▸ hpV 1⟩ hjb]
    rfl
  simp only [evalU, evalV, h1, h2]
  exact DFunLike.congr_fun hcompat (FundamentalGroup.fromPath ⟦W.loopUV pUV⟧)

/-- Unambiguous evaluation of a path whose range lies in `U` or in `V`. -/
private noncomputable def evalElem (W : WhiskerData U V x₀ hx₀)
    (φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G)
    (φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G)
    {a b : X} (p : Path a b) (hp : Set.range p ⊆ U ∨ Set.range p ⊆ V)
    (hja : Joined x₀ a) (hjb : Joined x₀ b) : G := by
  classical
  exact if hU : Set.range p ⊆ U then
    evalU W φU (liftPath p (fun s => hU ⟨s, rfl⟩)) hja hjb
  else
    have hV : Set.range p ⊆ V := hp.resolve_left hU
    evalV W φV (liftPath p (fun s => hV ⟨s, rfl⟩)) hja hjb

private lemma evalElem_of_subset_U (W : WhiskerData U V x₀ hx₀)
    (φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G)
    (φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G)
    {a b : X} {p : Path a b} {hp : Set.range p ⊆ U ∨ Set.range p ⊆ V}
    (hpU : Set.range p ⊆ U) (hja : Joined x₀ a) (hjb : Joined x₀ b) :
    evalElem W φU φV p hp hja hjb = evalU W φU (liftPath p (fun s => hpU ⟨s, rfl⟩)) hja hjb := by
  classical
  simp [evalElem, hpU]

private lemma evalElem_of_subset_V (W : WhiskerData U V x₀ hx₀)
    (φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G)
    (φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G)
    (hcompat : φU.comp (incInterLeft U V hx₀) = φV.comp (incInterRight U V hx₀))
    {a b : X} {p : Path a b} {hp : Set.range p ⊆ U ∨ Set.range p ⊆ V}
    (hpV : Set.range p ⊆ V) (hja : Joined x₀ a) (hjb : Joined x₀ b) :
    evalElem W φU φV p hp hja hjb = evalV W φV (liftPath p (fun s => hpV ⟨s, rfl⟩)) hja hjb := by
  classical
  by_cases hU : Set.range p ⊆ U
  · rw [evalElem_of_subset_U W φU φV hU]
    exact evalU_eq_evalV W φU φV hcompat p (fun s => hU ⟨s, rfl⟩) (fun s => hpV ⟨s, rfl⟩) hja hjb
  · simp [evalElem, hU]

private lemma evalElem_eq_of_eq (W : WhiskerData U V x₀ hx₀)
    (φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G)
    (φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G)
    {a b : X} {p q : Path a b} (heq : p = q)
    (hp : Set.range p ⊆ U ∨ Set.range p ⊆ V)
    (hq : Set.range q ⊆ U ∨ Set.range q ⊆ V)
    (hja : Joined x₀ a) (hjb : Joined x₀ b) :
    evalElem W φU φV p hp hja hjb = evalElem W φU φV q hq hja hjb := by
  subst heq
  rfl

private lemma evalElem_cast (W : WhiskerData U V x₀ hx₀)
    (φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G)
    (φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G)
    {a b a' b' : X} (p : Path a b) (ha : a' = a) (hb : b' = b)
    (hp : Set.range p ⊆ U ∨ Set.range p ⊆ V)
    (hp' : Set.range (p.cast ha hb) ⊆ U ∨ Set.range (p.cast ha hb) ⊆ V)
    (hja : Joined x₀ a) (hjb : Joined x₀ b)
    (hja' : Joined x₀ a') (hjb' : Joined x₀ b') :
    evalElem W φU φV (p.cast ha hb) hp' hja' hjb' = evalElem W φU φV p hp hja hjb := by
  subst ha hb
  rfl

private lemma evalElem_refl (W : WhiskerData U V x₀ hx₀)
    (φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G)
    (φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G)
    {a : X} (hp : Set.range (Path.refl a) ⊆ U ∨ Set.range (Path.refl a) ⊆ V)
    (hja : Joined x₀ a) :
    evalElem W φU φV (Path.refl a) hp hja hja = 1 := by
  classical
  by_cases hU : Set.range (Path.refl a) ⊆ U
  · rw [evalElem_of_subset_U W φU φV hU]
    have ha : a ∈ U := hU ⟨0, rfl⟩
    simp only [evalU, liftPath_refl ha, W.loopU_refl ha hja, map_one]
  · have hV : Set.range (Path.refl a) ⊆ V := hp.resolve_left hU
    simp only [evalElem, hU, ↓reduceDIte]
    have ha : a ∈ V := hV ⟨0, rfl⟩
    simp only [evalV, liftPath_refl ha, W.loopV_refl ha hja, map_one]

private lemma evalElem_const (W : WhiskerData U V x₀ hx₀)
    (φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G)
    (φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G)
    {a b : X} (p : Path a b) (c : X) (hc : ∀ s, p s = c)
    (hp : Set.range p ⊆ U ∨ Set.range p ⊆ V)
    (hja : Joined x₀ a) (hjb : Joined x₀ b) :
    evalElem W φU φV p hp hja hjb = 1 := by
  have ha : a = c := by rw [← p.source]; exact hc 0
  have hb : b = c := by rw [← p.target]; exact hc 1
  subst ha hb
  have hpeq : p = Path.refl _ := by ext s; exact hc s
  rw [evalElem_eq_of_eq W φU φV hpeq hp (hpeq ▸ hp)]
  exact evalElem_refl W φU φV _ hja

/-- Reparameterized subpath splitting inside a subspace `W`. -/
private lemma liftPath_subpath_trans_homotopic {S : Set X} {a b : X} (γ : Path a b)
    {t₀ t₁ t₂ : I} (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂)
    (hS : Set.range (γ.subpath t₀ t₂) ⊆ S) :
    have hsub01 : Set.range (γ.subpath t₀ t₁) ⊆ S := by
      refine Subset.trans ?_ hS
      rw [Path.range_subpath_of_le γ t₀ t₁ h01, Path.range_subpath_of_le γ t₀ t₂ (le_trans h01 h12)]
      exact Set.image_mono (Set.Icc_subset_Icc_right h12)
    have hsub12 : Set.range (γ.subpath t₁ t₂) ⊆ S := by
      refine Subset.trans ?_ hS
      rw [Path.range_subpath_of_le γ t₁ t₂ h12, Path.range_subpath_of_le γ t₀ t₂ (le_trans h01 h12)]
      exact Set.image_mono (Set.Icc_subset_Icc_left h01)
    ((liftPath (γ.subpath t₀ t₁) (fun s => hsub01 ⟨s, rfl⟩)).trans
      (liftPath (γ.subpath t₁ t₂) (fun s => hsub12 ⟨s, rfl⟩))).Homotopic
      (liftPath (γ.subpath t₀ t₂) (fun s => hS ⟨s, rfl⟩)) := by
  intro hsub01 hsub12
  have h01' : (t₀ : ℝ) ≤ t₁ := h01
  have h12' : (t₁ : ℝ) ≤ t₂ := h12
  have h02' : (t₀ : ℝ) ≤ t₂ := le_trans h01' h12'
  let γS := liftPath (γ.subpath t₀ t₂) (fun s => hS ⟨s, rfl⟩)
  let r : I := if h : (t₂ : ℝ) = t₀ then 0 else
    ⟨((t₁ : ℝ) - t₀) / ((t₂ : ℝ) - t₀),
      div_nonneg (sub_nonneg.mpr h01') (sub_nonneg.mpr h02'),
      (div_le_one (lt_of_le_of_ne (sub_nonneg.mpr h02')
        (Ne.symm (sub_ne_zero.mpr h)))).mpr (sub_le_sub_right h12' _)⟩
  have hsub_hom := Path.Homotopic.subpath_trans_subpath γS 0 r 1
  have h0 : γS 0 = ⟨γ t₀, hS ⟨0, by simp [Path.subpath]⟩⟩ := by
    apply Subtype.ext; simp [γS, Path.subpath]
  have h1 : γS 1 = ⟨γ t₂, hS ⟨1, by simp [Path.subpath]⟩⟩ := by
    apply Subtype.ext; simp [γS, Path.subpath]
  have hcast := hsub_hom.pathCast h0.symm h1.symm
  have hL : ((γS.subpath 0 r).trans (γS.subpath r 1)).cast h0.symm h1.symm =
      (liftPath (γ.subpath t₀ t₁) (fun s => hsub01 ⟨s, rfl⟩)).trans
        (liftPath (γ.subpath t₁ t₂) (fun s => hsub12 ⟨s, rfl⟩)) := by
    apply Path.ext; funext s; apply Subtype.ext
    change (((γS.subpath 0 r).trans (γS.subpath r 1)) s).1 =
      (((liftPath (γ.subpath t₀ t₁) _).trans (liftPath (γ.subpath t₁ t₂) _)) s).1
    rw [Path.trans_apply (γS.subpath 0 r) (γS.subpath r 1) s,
        Path.trans_apply (liftPath (γ.subpath t₀ t₁) _) (liftPath (γ.subpath t₁ t₂) _) s]
    split_ifs
    · change γ (Set.Icc.convexComb t₀ t₂ (Set.Icc.convexComb 0 r _)) =
        γ (Set.Icc.convexComb t₀ t₁ _)
      congr 1; apply Subtype.ext
      simp only [Set.Icc.coe_convexComb, r]
      split_ifs with h
      · have ht01 : (t₁ : ℝ) = t₀ := le_antisymm (h ▸ h12') h01'
        simp [ht01, h]; ring
      · have hne : (t₂ : ℝ) - t₀ ≠ 0 := sub_ne_zero.mpr h
        simp only [Set.Icc.coe_zero, mul_zero, zero_add]
        field_simp [hne]; ring
    · change γ (Set.Icc.convexComb t₀ t₂ (Set.Icc.convexComb r 1 _)) =
        γ (Set.Icc.convexComb t₁ t₂ _)
      congr 1; apply Subtype.ext
      simp only [Set.Icc.coe_convexComb, r]
      split_ifs with h
      · have ht01 : (t₁ : ℝ) = t₀ := le_antisymm (h ▸ h12') h01'
        simp [ht01, h]
      · have hne : (t₂ : ℝ) - t₀ ≠ 0 := sub_ne_zero.mpr h
        simp only [Set.Icc.coe_one, mul_one]
        field_simp [hne]; ring
  have hR : (γS.subpath 0 1).cast h0.symm h1.symm = γS := by
    ext s; simp [Path.subpath]
  rwa [hL, hR] at hcast

private lemma evalElem_subpath_trans (W : WhiskerData U V x₀ hx₀)
    (φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G)
    (φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G)
    (hcompat : φU.comp (incInterLeft U V hx₀) = φV.comp (incInterRight U V hx₀))
    {a b : X} (γ : Path a b) {t₀ t₁ t₂ : I} (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂)
    (hcov : Set.range (γ.subpath t₀ t₂) ⊆ U ∨ Set.range (γ.subpath t₀ t₂) ⊆ V)
    (h01cov : Set.range (γ.subpath t₀ t₁) ⊆ U ∨ Set.range (γ.subpath t₀ t₁) ⊆ V)
    (h12cov : Set.range (γ.subpath t₁ t₂) ⊆ U ∨ Set.range (γ.subpath t₁ t₂) ⊆ V)
    (hj0 : Joined x₀ (γ t₀)) (hj1 : Joined x₀ (γ t₁)) (hj2 : Joined x₀ (γ t₂)) :
    evalElem W φU φV (γ.subpath t₁ t₂) h12cov hj1 hj2 *
      evalElem W φU φV (γ.subpath t₀ t₁) h01cov hj0 hj1 =
    evalElem W φU φV (γ.subpath t₀ t₂) hcov hj0 hj2 := by
  have hsub01 : Set.range (γ.subpath t₀ t₁) ⊆ Set.range (γ.subpath t₀ t₂) := by
    rw [Path.range_subpath_of_le γ t₀ t₁ h01, Path.range_subpath_of_le γ t₀ t₂ (le_trans h01 h12)]
    exact Set.image_mono (Set.Icc_subset_Icc_right h12)
  have hsub12 : Set.range (γ.subpath t₁ t₂) ⊆ Set.range (γ.subpath t₀ t₂) := by
    rw [Path.range_subpath_of_le γ t₁ t₂ h12, Path.range_subpath_of_le γ t₀ t₂ (le_trans h01 h12)]
    exact Set.image_mono (Set.Icc_subset_Icc_left h01)
  rcases hcov with hU | hV
  · rw [evalElem_of_subset_U W φU φV (hsub12.trans hU),
        evalElem_of_subset_U W φU φV (hsub01.trans hU),
        evalElem_of_subset_U W φU φV hU]
    simp only [evalU, ← map_mul, ← W.loopU_trans]
    congr 2
    apply Quotient.sound
    exact W.loopU_homotopic_of_homotopic (liftPath_subpath_trans_homotopic γ h01 h12 hU) hj0 hj2
  · rw [evalElem_of_subset_V W φU φV hcompat (hsub12.trans hV),
        evalElem_of_subset_V W φU φV hcompat (hsub01.trans hV),
        evalElem_of_subset_V W φU φV hcompat hV]
    simp only [evalV, ← map_mul, ← W.loopV_trans]
    congr 2
    apply Quotient.sound
    exact W.loopV_homotopic_of_homotopic (liftPath_subpath_trans_homotopic γ h01 h12 hV) hj0 hj2

private lemma joined_of_path {a b : X} (ha : Joined x₀ a) (γ : Path a b) (t : I) :
    Joined x₀ (γ t) :=
  ha.trans ⟨(γ.subpath 0 t).cast (by simp [γ.source]) rfl⟩

/-- Prefix product of `evalElem` along the first `k` segments of a `PathPartition`. -/
private noncomputable def evalPrefix (W : WhiskerData U V x₀ hx₀)
    (φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G)
    (φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G)
    {a b : X} (γ : Path a b) (ha : Joined x₀ a) (P : PathPartition U V γ) :
    (k : ℕ) → k ≤ P.n → G
  | 0, _ => 1
  | k + 1, hk =>
    let fk : Fin P.n := ⟨k, hk⟩
    evalElem W φU φV (P.seg fk) (P.mem_cover fk)
      (joined_of_path ha γ (P.t fk.castSucc))
      (joined_of_path ha γ (P.t fk.succ)) *
      evalPrefix W φU φV γ ha P k (Nat.le_of_succ_le hk)

/-- Full product of `evalElem` across a `PathPartition`. -/
private noncomputable def evalPartition (W : WhiskerData U V x₀ hx₀)
    (φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G)
    (φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G)
    {a b : X} (γ : Path a b) (ha : Joined x₀ a) (P : PathPartition U V γ) : G :=
  evalPrefix W φU φV γ ha P P.n le_rfl

/-- Refinement invariance of `evalPartition`. -/
private lemma evalPartition_refinement (W : WhiskerData U V x₀ hx₀)
    (φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G)
    (φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G)
    (hcompat : φU.comp (incInterLeft U V hx₀) = φV.comp (incInterRight U V hx₀))
    {a b : X} {γ : Path a b} (ha : Joined x₀ a)
    {P Q : PathPartition U V γ} (R : PathPartition.Refinement P Q) :
    evalPartition W φU φV γ ha Q = evalPartition W φU φV γ ha P := by
  have hmain : ∀ (k : ℕ) (hk : k ≤ P.n),
      evalPrefix W φU φV γ ha Q (R.idx ⟨k, Nat.lt_succ_of_le hk⟩).val
        (Nat.le_of_lt_succ (R.idx ⟨k, Nat.lt_succ_of_le hk⟩).isLt) =
      evalPrefix W φU φV γ ha P k hk := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0eq : ∀ (m : ℕ) (hm : m ≤ Q.n), m = 0 →
          evalPrefix W φU φV γ ha Q m hm = 1 := by
        rintro _ _ rfl; rfl
      exact h0eq _ _ (congrArg Fin.val R.map_zero)
    | succ k ih =>
      intro hk
      let fk : Fin P.n := ⟨k, hk⟩
      let i₀ : Fin (Q.n + 1) := R.idx fk.castSucc
      let i₁ : Fin (Q.n + 1) := R.idx fk.succ
      have hi_le : i₀.val ≤ i₁.val := R.monotone (Fin.castSucc_le_succ fk)
      have hsub : ∀ (r : ℕ) (hr0 : i₀.val ≤ r) (hr1 : r ≤ i₁.val),
          let rFin : Fin (Q.n + 1) := ⟨r, Nat.lt_succ_of_le (le_trans hr1 (Nat.le_of_lt_succ i₁.isLt))⟩
          have hsub_cov : Set.range (γ.subpath (P.t fk.castSucc) (Q.t rFin)) ⊆ U ∨
              Set.range (γ.subpath (P.t fk.castSucc) (Q.t rFin)) ⊆ V := by
            have hle1 : P.t fk.castSucc ≤ Q.t rFin := by
              rw [← R.t_eq fk.castSucc]; exact Q.monotone hr0
            have hle2 : Q.t rFin ≤ P.t fk.succ := by
              rw [← R.t_eq fk.succ]; exact Q.monotone hr1
            have hsubI : Set.range (γ.subpath (P.t fk.castSucc) (Q.t rFin)) ⊆
                Set.range (P.seg fk) := by
              change Set.range (γ.subpath (P.t fk.castSucc) (Q.t rFin)) ⊆
                Set.range (γ.subpath (P.t fk.castSucc) (P.t fk.succ))
              rw [Path.range_subpath_of_le γ _ _ hle1,
                  Path.range_subpath_of_le γ _ _ (P.monotone (Fin.castSucc_le_succ fk))]
              exact Set.image_mono (Set.Icc_subset_Icc_right hle2)
            rcases P.mem_cover fk with hU | hV
            · exact Or.inl (hsubI.trans hU)
            · exact Or.inr (hsubI.trans hV)
          evalPrefix W φU φV γ ha Q r (le_trans hr1 (Nat.le_of_lt_succ i₁.isLt)) =
            evalElem W φU φV (γ.subpath (P.t fk.castSucc) (Q.t rFin)) hsub_cov
              (joined_of_path ha γ (P.t fk.castSucc)) (joined_of_path ha γ (Q.t rFin)) *
            evalPrefix W φU φV γ ha Q i₀.val (Nat.le_of_lt_succ i₀.isLt) := by
        intro r hr0
        induction r with
        | zero =>
          intro hr1
          dsimp only
          have hi0 : i₀.val = 0 := Nat.eq_zero_of_le_zero hr0
          have hteq : Q.t 0 = P.t fk.castSucc := by
            rw [← R.t_eq fk.castSucc]; congr 1; exact Fin.ext hi0.symm
          have hconst : ∀ s, (γ.subpath (P.t fk.castSucc) (Q.t 0)) s = γ (P.t fk.castSucc) := by
            intro s; simp [hteq, Path.subpath]
          change evalPrefix W φU φV γ ha Q 0 _ =
            evalElem W φU φV (γ.subpath (P.t fk.castSucc) (Q.t 0)) _ _ _ *
              evalPrefix W φU φV γ ha Q i₀.val _
          have h1 := evalElem_const W φU φV (γ.subpath (P.t fk.castSucc) (Q.t 0))
            (γ (P.t fk.castSucc)) hconst
            (by rcases P.mem_cover fk with hU | hV
                · left; rintro _ ⟨s, rfl⟩; rw [hconst]; exact hU ⟨0, by simp [Path.subpath]⟩
                · right; rintro _ ⟨s, rfl⟩; rw [hconst]; exact hV ⟨0, by simp [Path.subpath]⟩)
            (joined_of_path ha γ (P.t fk.castSucc)) (joined_of_path ha γ (Q.t 0))
          rw [h1, one_mul]
          have hzero : ∀ (m : ℕ) (hm : m ≤ Q.n), m = 0 →
              evalPrefix W φU φV γ ha Q 0 (Nat.zero_le Q.n) = evalPrefix W φU φV γ ha Q m hm := by
            rintro _ _ rfl; rfl
          exact hzero _ _ hi0
        | succ r ihr =>
          intro hr1
          by_cases hreq : i₀.val = r + 1
          · dsimp only
            let r1Fin : Fin (Q.n + 1) := ⟨r + 1, Nat.lt_succ_of_le (le_trans hr1 (Nat.le_of_lt_succ i₁.isLt))⟩
            have hteq : Q.t r1Fin = P.t fk.castSucc := by
              rw [← R.t_eq fk.castSucc]; congr 1; exact Fin.ext hreq.symm
            have hconst : ∀ s, (γ.subpath (P.t fk.castSucc) (Q.t r1Fin)) s =
                γ (P.t fk.castSucc) := by
              intro s; simp [hteq, Path.subpath]
            change evalPrefix W φU φV γ ha Q (r + 1) _ =
              evalElem W φU φV (γ.subpath (P.t fk.castSucc) (Q.t r1Fin)) _ _ _ *
                evalPrefix W φU φV γ ha Q i₀.val _
            have h1 := evalElem_const W φU φV (γ.subpath (P.t fk.castSucc) (Q.t r1Fin))
              (γ (P.t fk.castSucc)) hconst
              (by rcases P.mem_cover fk with hU | hV
                  · left; rintro _ ⟨s, rfl⟩; rw [hconst]; exact hU ⟨0, by simp [Path.subpath]⟩
                  · right; rintro _ ⟨s, rfl⟩; rw [hconst]; exact hV ⟨0, by simp [Path.subpath]⟩)
              (joined_of_path ha γ (P.t fk.castSucc)) (joined_of_path ha γ (Q.t r1Fin))
            rw [h1, one_mul]
            have hsame : ∀ (m₁ m₂ : ℕ) (hm₁ : m₁ ≤ Q.n) (hm₂ : m₂ ≤ Q.n), m₁ = m₂ →
                evalPrefix W φU φV γ ha Q m₁ hm₁ = evalPrefix W φU φV γ ha Q m₂ hm₂ := by
              rintro _ _ _ _ rfl; rfl
            exact hsame _ _ _ _ hreq.symm
          · have hr0' : i₀.val ≤ r := Nat.le_of_lt_succ (lt_of_le_of_ne hr0 hreq)
            have hr1' : r ≤ i₁.val := Nat.le_of_succ_le hr1
            have hstep := ihr hr0' hr1'
            let fr : Fin Q.n := ⟨r, lt_of_lt_of_le (Nat.lt_succ_self r) (le_trans hr1 (Nat.le_of_lt_succ i₁.isLt))⟩
            change evalElem W φU φV (Q.seg fr) (Q.mem_cover fr) _ _ *
                evalPrefix W φU φV γ ha Q r _ = _
            rw [hstep, ← mul_assoc]
            congr 1
            have hle01 : P.t fk.castSucc ≤ Q.t fr.castSucc := by
              rw [← R.t_eq fk.castSucc]; exact Q.monotone hr0'
            have hle12 : Q.t fr.castSucc ≤ Q.t fr.succ := Q.monotone (Fin.castSucc_le_succ fr)
            exact evalElem_subpath_trans W φU φV hcompat γ hle01 hle12 _ _ _ _ _ _
      have hres := hsub i₁.val hi_le le_rfl
      have hteq : Q.t ⟨i₁.val, Nat.lt_succ_of_le (Nat.le_of_lt_succ i₁.isLt)⟩ = P.t fk.succ :=
        R.t_eq fk.succ
      have hseg_eq : ∀ (hcov1 : Set.range (γ.subpath (P.t fk.castSucc)
            (Q.t ⟨i₁.val, Nat.lt_succ_of_le (Nat.le_of_lt_succ i₁.isLt)⟩)) ⊆ U ∨
            Set.range (γ.subpath (P.t fk.castSucc)
            (Q.t ⟨i₁.val, Nat.lt_succ_of_le (Nat.le_of_lt_succ i₁.isLt)⟩)) ⊆ V)
          (hj1 : Joined x₀ (γ (Q.t ⟨i₁.val, Nat.lt_succ_of_le (Nat.le_of_lt_succ i₁.isLt)⟩))),
          evalElem W φU φV
            (γ.subpath (P.t fk.castSucc) (Q.t ⟨i₁.val, Nat.lt_succ_of_le (Nat.le_of_lt_succ i₁.isLt)⟩))
            hcov1 (joined_of_path ha γ (P.t fk.castSucc)) hj1 =
          evalElem W φU φV (P.seg fk) (P.mem_cover fk)
            (joined_of_path ha γ (P.t fk.castSucc)) (joined_of_path ha γ (P.t fk.succ)) := by
        rw [hteq]
        intro _ _
        rfl
      change evalPrefix W φU φV γ ha Q i₁.val _ =
        evalElem W φU φV (P.seg fk) (P.mem_cover fk) _ _ * evalPrefix W φU φV γ ha P k _
      rw [hres, hseg_eq]
      congr 1
      exact ih (Nat.le_of_succ_le hk)
  have hlast := hmain P.n le_rfl
  change evalPrefix W φU φV γ ha Q (R.idx (Fin.last P.n)).val _ =
    evalPartition W φU φV γ ha P at hlast
  have hlast_val : (R.idx (Fin.last P.n)).val = Q.n := congrArg Fin.val R.map_last
  generalize_proofs hle at hlast
  revert hle hlast
  rw [hlast_val]
  intro _ hlast
  exact hlast

/-- Partition independence: any two `PathPartition`s of the same path give the same group element. -/
private lemma evalPartition_eq (W : WhiskerData U V x₀ hx₀)
    (φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G)
    (φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G)
    (hcompat : φU.comp (incInterLeft U V hx₀) = φV.comp (incInterRight U V hx₀))
    {a b : X} {γ : Path a b} (ha : Joined x₀ a) (P₁ P₂ : PathPartition U V γ) :
    evalPartition W φU φV γ ha P₁ = evalPartition W φU φV γ ha P₂ := by
  obtain ⟨Q, ⟨R₁⟩, ⟨R₂⟩⟩ := PathPartition.exists_commonRefinement P₁ P₂
  rw [← evalPartition_refinement W φU φV hcompat ha R₁,
      evalPartition_refinement W φU φV hcompat ha R₂]

private lemma evalPartition_eq_of_path_eq (W : WhiskerData U V x₀ hx₀)
    (φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G)
    (φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G)
    (hcompat : φU.comp (incInterLeft U V hx₀) = φV.comp (incInterRight U V hx₀))
    {a b : X} {γ γ' : Path a b} (h : γ = γ') (ha : Joined x₀ a)
    (P : PathPartition U V γ) (P' : PathPartition U V γ') :
    evalPartition W φU φV γ ha P = evalPartition W φU φV γ' ha P' := by
  subst h
  exact evalPartition_eq W φU φV hcompat ha P P'

/-- Row invariance across a single row of a `HomotopyGrid`. -/
private lemma evalPartition_grid_row_eq (W : WhiskerData U V x₀ hx₀)
    (φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G)
    (φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G)
    (hcompat : φU.comp (incInterLeft U V hx₀) = φV.comp (incInterRight U V hx₀))
    {a b : X} {γ₀ γ₁ : Path a b} {H : Path.Homotopy γ₀ γ₁}
    (ha : Joined x₀ a) (Ggrid : HomotopyGrid U V H) (i : Fin Ggrid.n) :
    evalPartition W φU φV (H.eval (Ggrid.t i.castSucc)) ha (Ggrid.rowPartition i.castSucc) =
      evalPartition W φU φV (H.eval (Ggrid.t i.succ)) ha (Ggrid.rowPartition i.succ) := by
  have hvert_cov : ∀ j : Fin (Ggrid.n + 1),
      Set.range (Ggrid.vertPath i j) ⊆ U ∨ Set.range (Ggrid.vertPath i j) ⊆ V := by
    intro j
    by_cases hj : j.val < Ggrid.n
    · let fj : Fin Ggrid.n := ⟨j.val, hj⟩
      rcases Ggrid.cellMap_mem_cover i fj with hU | hV
      · left; rintro _ ⟨s, rfl⟩; exact Ggrid.cellMap_left_mem i fj hU s
      · right; rintro _ ⟨s, rfl⟩; exact Ggrid.cellMap_left_mem i fj hV s
    · have hjeq : j = Fin.last Ggrid.n :=
        Fin.ext (le_antisymm (Nat.le_of_lt_succ j.isLt) (not_lt.mp hj))
      let fj : Fin Ggrid.n := ⟨Ggrid.n - 1, Nat.sub_lt Ggrid.n_pos Nat.one_pos⟩
      have hjsucc : fj.succ = Fin.last Ggrid.n := Fin.ext (by simp [fj, Nat.sub_add_cancel Ggrid.n_pos])
      rw [hjeq, ← hjsucc]
      rcases Ggrid.cellMap_mem_cover i fj with hU | hV
      · left; rintro _ ⟨s, rfl⟩; exact Ggrid.cellMap_right_mem i fj hU s
      · right; rintro _ ⟨s, rfl⟩; exact Ggrid.cellMap_right_mem i fj hV s
  let v : Fin (Ggrid.n + 1) → G := fun j =>
    evalElem W φU φV (Ggrid.vertPath i j) (hvert_cov j)
      (joined_of_path ha (H.eval (Ggrid.t i.castSucc)) (Ggrid.t j))
      (joined_of_path ha (H.eval (Ggrid.t i.succ)) (Ggrid.t j))
  have hcell : ∀ j : Fin Ggrid.n,
      v j.succ * evalElem W φU φV ((Ggrid.rowPartition i.castSucc).seg j)
        ((Ggrid.rowPartition i.castSucc).mem_cover j)
        (joined_of_path ha (H.eval (Ggrid.t i.castSucc)) (Ggrid.t j.castSucc))
        (joined_of_path ha (H.eval (Ggrid.t i.castSucc)) (Ggrid.t j.succ)) =
      evalElem W φU φV ((Ggrid.rowPartition i.succ).seg j)
        ((Ggrid.rowPartition i.succ).mem_cover j)
        (joined_of_path ha (H.eval (Ggrid.t i.succ)) (Ggrid.t j.castSucc))
        (joined_of_path ha (H.eval (Ggrid.t i.succ)) (Ggrid.t j.succ)) * v j.castSucc := by
    intro j
    rcases Ggrid.cellMap_mem_cover i j with hU | hV
    · have htopU : Set.range ((Ggrid.rowPartition i.castSucc).seg j) ⊆ U := by
        rintro _ ⟨s, rfl⟩; exact Ggrid.cellMap_top_mem i j hU s
      have hbotU : Set.range ((Ggrid.rowPartition i.succ).seg j) ⊆ U := by
        rintro _ ⟨s, rfl⟩; exact Ggrid.cellMap_bottom_mem i j hU s
      have hleftU : Set.range (Ggrid.vertPath i j.castSucc) ⊆ U := by
        rintro _ ⟨s, rfl⟩; exact Ggrid.cellMap_left_mem i j hU s
      have hrightU : Set.range (Ggrid.vertPath i j.succ) ⊆ U := by
        rintro _ ⟨s, rfl⟩; exact Ggrid.cellMap_right_mem i j hU s
      dsimp only [v]
      erw [evalElem_of_subset_U W φU φV hrightU,
           evalElem_of_subset_U W φU φV htopU,
           evalElem_of_subset_U W φU φV hbotU,
           evalElem_of_subset_U W φU φV hleftU]
      simp only [evalU, ← map_mul]
      erw [← W.loopU_trans, ← W.loopU_trans]
      congr 2
      apply Quotient.sound
      apply W.loopU_homotopic_of_homotopic
      exact Ggrid.cell_boundary_homotopic i j hU
    · have htopV : Set.range ((Ggrid.rowPartition i.castSucc).seg j) ⊆ V := by
        rintro _ ⟨s, rfl⟩; exact Ggrid.cellMap_top_mem i j hV s
      have hbotV : Set.range ((Ggrid.rowPartition i.succ).seg j) ⊆ V := by
        rintro _ ⟨s, rfl⟩; exact Ggrid.cellMap_bottom_mem i j hV s
      have hleftV : Set.range (Ggrid.vertPath i j.castSucc) ⊆ V := by
        rintro _ ⟨s, rfl⟩; exact Ggrid.cellMap_left_mem i j hV s
      have hrightV : Set.range (Ggrid.vertPath i j.succ) ⊆ V := by
        rintro _ ⟨s, rfl⟩; exact Ggrid.cellMap_right_mem i j hV s
      dsimp only [v]
      erw [evalElem_of_subset_V W φU φV hcompat hrightV,
           evalElem_of_subset_V W φU φV hcompat htopV,
           evalElem_of_subset_V W φU φV hcompat hbotV,
           evalElem_of_subset_V W φU φV hcompat hleftV]
      simp only [evalV, ← map_mul]
      erw [← W.loopV_trans, ← W.loopV_trans]
      congr 2
      apply Quotient.sound
      apply W.loopV_homotopic_of_homotopic
      exact Ggrid.cell_boundary_homotopic i j hV
  have htel : ∀ (k : ℕ) (hk : k ≤ Ggrid.n),
      v ⟨k, Nat.lt_succ_of_le hk⟩ *
        evalPrefix W φU φV (H.eval (Ggrid.t i.castSucc)) ha (Ggrid.rowPartition i.castSucc) k hk =
      evalPrefix W φU φV (H.eval (Ggrid.t i.succ)) ha (Ggrid.rowPartition i.succ) k hk * v 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      change v 0 * 1 = 1 * v 0
      simp
    | succ k ih =>
      intro hk
      let fk : Fin Ggrid.n := ⟨k, hk⟩
      have hih : v fk.castSucc *
          evalPrefix W φU φV (H.eval (Ggrid.t i.castSucc)) ha (Ggrid.rowPartition i.castSucc) k
            (Nat.le_of_succ_le hk) =
          evalPrefix W φU φV (H.eval (Ggrid.t i.succ)) ha (Ggrid.rowPartition i.succ) k
            (Nat.le_of_succ_le hk) * v 0 := ih (Nat.le_of_succ_le hk)
      change v fk.succ * (evalElem W φU φV ((Ggrid.rowPartition i.castSucc).seg fk) _ _ _ *
          evalPrefix W φU φV (H.eval (Ggrid.t i.castSucc)) ha (Ggrid.rowPartition i.castSucc) k _) =
        (evalElem W φU φV ((Ggrid.rowPartition i.succ).seg fk) _ _ _ *
          evalPrefix W φU φV (H.eval (Ggrid.t i.succ)) ha (Ggrid.rowPartition i.succ) k _) * v 0
      rw [← mul_assoc, hcell fk, mul_assoc, hih, mul_assoc]
  have hfull := htel Ggrid.n le_rfl
  have hv0 : v 0 = 1 :=
    evalElem_const W φU φV (Ggrid.vertPath i 0) a (Ggrid.vertPath_zero_apply i) _ _ _
  have hvlast : v (Fin.last Ggrid.n) = 1 :=
    evalElem_const W φU φV (Ggrid.vertPath i (Fin.last Ggrid.n)) b (Ggrid.vertPath_last_apply i) _ _ _
  change v (Fin.last Ggrid.n) *
      evalPartition W φU φV (H.eval (Ggrid.t i.castSucc)) ha (Ggrid.rowPartition i.castSucc) =
    evalPartition W φU φV (H.eval (Ggrid.t i.succ)) ha (Ggrid.rowPartition i.succ) * v 0 at hfull
  simpa [hv0, hvlast] using hfull

/-- Homotopy invariance of `evalPartition`. -/
private lemma evalPartition_homotopy (W : WhiskerData U V x₀ hx₀)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G)
    (φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G)
    (hcompat : φU.comp (incInterLeft U V hx₀) = φV.comp (incInterRight U V hx₀))
    {a b : X} {γ₀ γ₁ : Path a b} (ha : Joined x₀ a)
    (H : Path.Homotopy γ₀ γ₁) (P₀ : PathPartition U V γ₀) (P₁ : PathPartition U V γ₁) :
    evalPartition W φU φV γ₀ ha P₀ = evalPartition W φU φV γ₁ ha P₁ := by
  obtain ⟨Ggrid⟩ := exists_homotopyGrid hU hV hUV H
  have hrows : ∀ (i : ℕ) (hi : i ≤ Ggrid.n),
      evalPartition W φU φV (H.eval (Ggrid.t 0)) ha (Ggrid.rowPartition 0) =
        evalPartition W φU φV (H.eval (Ggrid.t ⟨i, Nat.lt_succ_of_le hi⟩)) ha
          (Ggrid.rowPartition ⟨i, Nat.lt_succ_of_le hi⟩) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      exact (ih (Nat.le_of_succ_le hi)).trans
        (evalPartition_grid_row_eq W φU φV hcompat ha Ggrid ⟨i, hi⟩)
  have h01 := hrows Ggrid.n le_rfl
  have hev0 : γ₀ = H.eval (Ggrid.t 0) := by rw [Ggrid.start_eq, H.eval_zero]
  have hev1 : H.eval (Ggrid.t (Fin.last Ggrid.n)) = γ₁ := by rw [Ggrid.end_eq, H.eval_one]
  exact (evalPartition_eq_of_path_eq W φU φV hcompat hev0 ha P₀ (Ggrid.rowPartition 0)).trans
    (h01.trans (evalPartition_eq_of_path_eq W φU φV hcompat hev1 ha
      (Ggrid.rowPartition (Fin.last Ggrid.n)) P₁))

/-- Helper: map `[0, 1]` into `[0, 1/2]`. -/
private noncomputable def halfLeft (t : I) : I :=
  ⟨(t : ℝ) / 2, by constructor <;> linarith [unitInterval.nonneg t, unitInterval.le_one t]⟩

/-- Helper: map `[0, 1]` into `[1/2, 1]`. -/
private noncomputable def halfRight (t : I) : I :=
  ⟨(1 + (t : ℝ)) / 2, by constructor <;> linarith [unitInterval.nonneg t, unitInterval.le_one t]⟩

private lemma trans_subpath_halfLeft {a b c : X} (γ₁ : Path a b) (γ₂ : Path b c)
    (t₀ t₁ s : I) :
    ((γ₁.trans γ₂).subpath (halfLeft t₀) (halfLeft t₁)) s = (γ₁.subpath t₀ t₁) s := by
  change (γ₁.trans γ₂) (Set.Icc.convexComb (halfLeft t₀) (halfLeft t₁) s) =
    γ₁ (Set.Icc.convexComb t₀ t₁ s)
  rw [Path.trans_apply]
  have hle : (Set.Icc.convexComb (halfLeft t₀) (halfLeft t₁) s : ℝ) ≤ 1 / 2 := by
    simp only [Set.Icc.coe_convexComb, halfLeft]
    nlinarith [unitInterval.nonneg s, unitInterval.le_one s,
      unitInterval.le_one t₀, unitInterval.le_one t₁]
  simp only [hle, ↓reduceDIte]
  congr 1; apply Subtype.ext
  simp only [Set.Icc.coe_convexComb, halfLeft]
  ring

private lemma trans_subpath_halfRight {a b c : X} (γ₁ : Path a b) (γ₂ : Path b c)
    (t₀ t₁ s : I) :
    ((γ₁.trans γ₂).subpath (halfRight t₀) (halfRight t₁)) s = (γ₂.subpath t₀ t₁) s := by
  change (γ₁.trans γ₂) (Set.Icc.convexComb (halfRight t₀) (halfRight t₁) s) =
    γ₂ (Set.Icc.convexComb t₀ t₁ s)
  rw [Path.trans_apply]
  have hge : (1 / 2 : ℝ) ≤ Set.Icc.convexComb (halfRight t₀) (halfRight t₁) s := by
    simp only [Set.Icc.coe_convexComb, halfRight]
    nlinarith [unitInterval.nonneg s, unitInterval.le_one s,
      unitInterval.nonneg t₀, unitInterval.nonneg t₁]
  split_ifs with hle
  · have heq : (Set.Icc.convexComb (halfRight t₀) (halfRight t₁) s : ℝ) = 1 / 2 :=
      le_antisymm hle hge
    have hcc0 : Set.Icc.convexComb t₀ t₁ s = 0 := by
      apply Subtype.ext
      simp only [Set.Icc.coe_convexComb, halfRight] at heq ⊢
      change (1 - (s : ℝ)) * (t₀ : ℝ) + (s : ℝ) * (t₁ : ℝ) = 0
      linarith
    have h2eq1 : (⟨2 * (Set.Icc.convexComb (halfRight t₀) (halfRight t₁) s : ℝ),
        by constructor <;> linarith [unitInterval.nonneg (Set.Icc.convexComb (halfRight t₀) (halfRight t₁) s)]⟩ : I) = 1 := by
      apply Subtype.ext
      change 2 * (Set.Icc.convexComb (halfRight t₀) (halfRight t₁) s : ℝ) = 1
      linarith
    rw [h2eq1, γ₁.target, hcc0, γ₂.source]
  · congr 1; apply Subtype.ext
    simp only [Set.Icc.coe_convexComb, halfRight]
    ring

/-- Partition node function for `transPartition`. -/
private noncomputable def transNodes {a b c : X} {γ₁ : Path a b} {γ₂ : Path b c}
    (P₁ : PathPartition U V γ₁) (P₂ : PathPartition U V γ₂) (k : Fin (P₁.n + P₂.n + 1)) : I :=
  if h : k.val ≤ P₁.n then
    halfLeft (P₁.t ⟨k.val, Nat.lt_succ_of_le h⟩)
  else
    halfRight (P₂.t ⟨k.val - P₁.n, by omega⟩)

private lemma transNodes_of_le {a b c : X} {γ₁ : Path a b} {γ₂ : Path b c}
    (P₁ : PathPartition U V γ₁) (P₂ : PathPartition U V γ₂)
    (k : Fin (P₁.n + P₂.n + 1)) (hk : k.val ≤ P₁.n) :
    transNodes P₁ P₂ k = halfLeft (P₁.t ⟨k.val, Nat.lt_succ_of_le hk⟩) := by
  simp [transNodes, hk]

private lemma transNodes_of_ge {a b c : X} {γ₁ : Path a b} {γ₂ : Path b c}
    (P₁ : PathPartition U V γ₁) (P₂ : PathPartition U V γ₂)
    (k : Fin (P₁.n + P₂.n + 1)) (hk : P₁.n ≤ k.val) :
    transNodes P₁ P₂ k = halfRight (P₂.t ⟨k.val - P₁.n, by omega⟩) := by
  by_cases hle : k.val ≤ P₁.n
  · have heq : k.val = P₁.n := le_antisymm hle hk
    simp only [transNodes, hle, ↓reduceDIte]
    apply Subtype.ext
    have h1 : (⟨k.val, Nat.lt_succ_of_le hle⟩ : Fin (P₁.n + 1)) = Fin.last P₁.n := Fin.ext heq
    have h2 : (⟨k.val - P₁.n, by omega⟩ : Fin (P₂.n + 1)) = 0 := Fin.ext (by dsimp; omega)
    rw [h1, P₁.end_eq, h2, P₂.start_eq]
    simp [halfLeft, halfRight]
  · simp [transNodes, hle]

/-- Combined `PathPartition` for `γ₁.trans γ₂` obtained by scaling `P₁` onto `[0, 1/2]` and `P₂`
onto `[1/2, 1]`. -/
private noncomputable def transPartition {a b c : X} {γ₁ : Path a b} {γ₂ : Path b c}
    (P₁ : PathPartition U V γ₁) (P₂ : PathPartition U V γ₂) :
    PathPartition U V (γ₁.trans γ₂) where
  n := P₁.n + P₂.n
  t := transNodes P₁ P₂
  monotone := by
    intro i j hij
    change (transNodes P₁ P₂ i : ℝ) ≤ (transNodes P₁ P₂ j : ℝ)
    by_cases hi : i.val ≤ P₁.n
    · rw [transNodes_of_le P₁ P₂ i hi]
      by_cases hj : j.val ≤ P₁.n
      · rw [transNodes_of_le P₁ P₂ j hj]
        have hle := P₁.monotone (show (⟨i.val, Nat.lt_succ_of_le hi⟩ : Fin (P₁.n + 1)) ≤
          ⟨j.val, Nat.lt_succ_of_le hj⟩ from hij)
        have hle' : (P₁.t ⟨i.val, Nat.lt_succ_of_le hi⟩ : ℝ) ≤ P₁.t ⟨j.val, Nat.lt_succ_of_le hj⟩ := hle
        simp only [halfLeft]; linarith
      · rw [transNodes_of_ge P₁ P₂ j (Nat.le_of_not_le hj)]
        simp only [halfLeft, halfRight]
        linarith [unitInterval.le_one (P₁.t ⟨i.val, Nat.lt_succ_of_le hi⟩),
          unitInterval.nonneg (P₂.t ⟨j.val - P₁.n, by omega⟩)]
    · have hi' : P₁.n ≤ i.val := Nat.le_of_not_le hi
      have hj' : P₁.n ≤ j.val := le_trans hi' hij
      rw [transNodes_of_ge P₁ P₂ i hi', transNodes_of_ge P₁ P₂ j hj']
      have hle := P₂.monotone (show (⟨i.val - P₁.n, by omega⟩ : Fin (P₂.n + 1)) ≤
        ⟨j.val - P₁.n, by omega⟩ from Nat.sub_le_sub_right hij P₁.n)
      have hle' : (P₂.t ⟨i.val - P₁.n, by omega⟩ : ℝ) ≤ P₂.t ⟨j.val - P₁.n, by omega⟩ := hle
      simp only [halfRight]; linarith
  start_eq := by
    rw [transNodes_of_le P₁ P₂ 0 (Nat.zero_le _)]
    apply Subtype.ext
    have h0 : (⟨(0 : Fin (P₁.n + P₂.n + 1)).val, Nat.lt_succ_of_le (Nat.zero_le _)⟩ : Fin (P₁.n + 1)) = 0 := rfl
    rw [h0, P₁.start_eq]
    simp [halfLeft]
  end_eq := by
    rw [transNodes_of_ge P₁ P₂ (Fin.last (P₁.n + P₂.n)) (by simp)]
    apply Subtype.ext
    have hl : (⟨(Fin.last (P₁.n + P₂.n)).val - P₁.n, by omega⟩ : Fin (P₂.n + 1)) = Fin.last P₂.n := by
      ext; simp
    rw [hl, P₂.end_eq]
    simp [halfRight]
  mem_cover := fun k => by
    by_cases hk : k.val < P₁.n
    · let fk : Fin P₁.n := ⟨k.val, hk⟩
      have h1 : k.castSucc.val ≤ P₁.n := Nat.le_of_lt hk
      have h2 : k.succ.val ≤ P₁.n := hk
      have hrange : Set.range ((γ₁.trans γ₂).subpath (transNodes P₁ P₂ k.castSucc) (transNodes P₁ P₂ k.succ)) =
          Set.range (P₁.seg fk) := by
        rw [transNodes_of_le P₁ P₂ k.castSucc h1, transNodes_of_le P₁ P₂ k.succ h2]
        ext x; simp only [Set.mem_range, PathPartition.seg]
        exact ⟨fun ⟨s, hs⟩ => ⟨s, by rwa [← trans_subpath_halfLeft γ₁ γ₂]⟩,
               fun ⟨s, hs⟩ => ⟨s, by rwa [trans_subpath_halfLeft γ₁ γ₂]⟩⟩
      rw [hrange]
      exact P₁.mem_cover fk
    · let fj : Fin P₂.n := ⟨k.val - P₁.n, by omega⟩
      have h1 : P₁.n ≤ k.castSucc.val := Nat.le_of_not_lt hk
      have h2 : P₁.n ≤ k.succ.val := by simp [Fin.val_succ]; omega
      have hrange : Set.range ((γ₁.trans γ₂).subpath (transNodes P₁ P₂ k.castSucc) (transNodes P₁ P₂ k.succ)) =
          Set.range (P₂.seg fj) := by
        rw [transNodes_of_ge P₁ P₂ k.castSucc h1, transNodes_of_ge P₁ P₂ k.succ h2]
        have hi1 : (⟨k.castSucc.val - P₁.n, by omega⟩ : Fin (P₂.n + 1)) = fj.castSucc :=
          Fin.ext (by simp [fj])
        have hi2 : (⟨k.succ.val - P₁.n, by omega⟩ : Fin (P₂.n + 1)) = fj.succ :=
          Fin.ext (by simp [fj]; omega)
        rw [hi1, hi2]
        ext x; simp only [Set.mem_range, PathPartition.seg]
        exact ⟨fun ⟨s, hs⟩ => ⟨s, by rwa [← trans_subpath_halfRight γ₁ γ₂]⟩,
               fun ⟨s, hs⟩ => ⟨s, by rwa [trans_subpath_halfRight γ₁ γ₂]⟩⟩
      rw [hrange]
      exact P₂.mem_cover fj

/-- Multiplicativity of `evalPartition` on concatenated loops `γ₁.trans γ₂`. -/
private lemma evalPartition_trans (W : WhiskerData U V x₀ hx₀)
    (φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G)
    (φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G)
    (γ₁ γ₂ : Path x₀ x₀) (P₁ : PathPartition U V γ₁) (P₂ : PathPartition U V γ₂) :
    evalPartition W φU φV (γ₁.trans γ₂) (Joined.refl x₀) (transPartition P₁ P₂) =
      evalPartition W φU φV γ₂ (Joined.refl x₀) P₂ * evalPartition W φU φV γ₁ (Joined.refl x₀) P₁ := by
  let P := transPartition P₁ P₂
  have hfirst : ∀ (k : ℕ) (hk : k ≤ P₁.n),
      evalPrefix W φU φV (γ₁.trans γ₂) (Joined.refl x₀) P k (Nat.le_trans hk (Nat.le_add_right _ _)) =
        evalPrefix W φU φV γ₁ (Joined.refl x₀) P₁ k hk := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      let fk1 : Fin P₁.n := ⟨k, hk⟩
      let fk : Fin P.n := ⟨k, Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)⟩
      change evalElem W φU φV (P.seg fk) (P.mem_cover fk) _ _ *
          evalPrefix W φU φV (γ₁.trans γ₂) (Joined.refl x₀) P k _ =
        evalElem W φU φV (P₁.seg fk1) (P₁.mem_cover fk1) _ _ *
          evalPrefix W φU φV γ₁ (Joined.refl x₀) P₁ k _
      rw [ih (Nat.le_of_succ_le hk)]
      congr 1
      have hseg_val : ∀ s : I, P.seg fk s = P₁.seg fk1 s := by
        intro s
        have h1 : fk.castSucc.val ≤ P₁.n := Nat.le_of_lt hk
        have h2 : fk.succ.val ≤ P₁.n := hk
        change ((γ₁.trans γ₂).subpath (transNodes P₁ P₂ fk.castSucc) (transNodes P₁ P₂ fk.succ)) s =
          (γ₁.subpath (P₁.t fk1.castSucc) (P₁.t fk1.succ)) s
        rw [transNodes_of_le P₁ P₂ fk.castSucc h1, transNodes_of_le P₁ P₂ fk.succ h2]
        exact trans_subpath_halfLeft γ₁ γ₂ (P₁.t fk1.castSucc) (P₁.t fk1.succ) s
      have ha : (γ₁.trans γ₂) (P.t fk.castSucc) = γ₁ (P₁.t fk1.castSucc) := by
        simpa [PathPartition.seg, Path.subpath] using hseg_val 0
      have hb : (γ₁.trans γ₂) (P.t fk.succ) = γ₁ (P₁.t fk1.succ) := by
        simpa [PathPartition.seg, Path.subpath] using hseg_val 1
      have hcast : P.seg fk = (P₁.seg fk1).cast ha hb := by
        ext s; exact hseg_val s
      rw [evalElem_eq_of_eq W φU φV hcast (P.mem_cover fk) (hcast ▸ P.mem_cover fk),
          evalElem_cast W φU φV (P₁.seg fk1) ha hb (P₁.mem_cover fk1)]
  have hsecond : ∀ (j : ℕ) (hj : j ≤ P₂.n),
      evalPrefix W φU φV (γ₁.trans γ₂) (Joined.refl x₀) P (P₁.n + j) (Nat.add_le_add_left hj P₁.n) =
        evalPrefix W φU φV γ₂ (Joined.refl x₀) P₂ j hj * evalPartition W φU φV γ₁ (Joined.refl x₀) P₁ := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.add_zero]
      change evalPrefix W φU φV (γ₁.trans γ₂) (Joined.refl x₀) P P₁.n _ =
        1 * evalPartition W φU φV γ₁ (Joined.refl x₀) P₁
      rw [one_mul]
      exact hfirst P₁.n le_rfl
    | succ j ih =>
      intro hj
      let fj2 : Fin P₂.n := ⟨j, hj⟩
      let fk : Fin P.n := ⟨P₁.n + j, Nat.add_lt_add_left hj P₁.n⟩
      change evalElem W φU φV (P.seg fk) (P.mem_cover fk) _ _ *
          evalPrefix W φU φV (γ₁.trans γ₂) (Joined.refl x₀) P (P₁.n + j) _ =
        (evalElem W φU φV (P₂.seg fj2) (P₂.mem_cover fj2) _ _ *
          evalPrefix W φU φV γ₂ (Joined.refl x₀) P₂ j _) * evalPartition W φU φV γ₁ (Joined.refl x₀) P₁
      rw [ih (Nat.le_of_succ_le hj), ← mul_assoc]
      congr 1
      have hseg_val : ∀ s : I, P.seg fk s = P₂.seg fj2 s := by
        intro s
        have h1 : P₁.n ≤ fk.castSucc.val := by simp [fk]
        have h2 : P₁.n ≤ fk.succ.val := by simp [fk]; omega
        change ((γ₁.trans γ₂).subpath (transNodes P₁ P₂ fk.castSucc) (transNodes P₁ P₂ fk.succ)) s =
          (γ₂.subpath (P₂.t fj2.castSucc) (P₂.t fj2.succ)) s
        rw [transNodes_of_ge P₁ P₂ fk.castSucc h1, transNodes_of_ge P₁ P₂ fk.succ h2]
        have hlt1 : fk.castSucc.val - P₁.n < P₂.n + 1 := by
          change (P₁.n + j) - P₁.n < P₂.n + 1; omega
        have hlt2 : fk.succ.val - P₁.n < P₂.n + 1 := by
          change (P₁.n + j + 1) - P₁.n < P₂.n + 1; omega
        have hi1 : (⟨fk.castSucc.val - P₁.n, hlt1⟩ : Fin (P₂.n + 1)) = fj2.castSucc :=
          Fin.ext (by simp [fk, fj2])
        have hi2 : (⟨fk.succ.val - P₁.n, hlt2⟩ : Fin (P₂.n + 1)) = fj2.succ :=
          Fin.ext (by change P₁.n + j + 1 - P₁.n = j + 1; omega)
        rw [hi1, hi2]
        exact trans_subpath_halfRight γ₁ γ₂ (P₂.t fj2.castSucc) (P₂.t fj2.succ) s
      have ha : (γ₁.trans γ₂) (P.t fk.castSucc) = γ₂ (P₂.t fj2.castSucc) := by
        simpa [PathPartition.seg, Path.subpath] using hseg_val 0
      have hb : (γ₁.trans γ₂) (P.t fk.succ) = γ₂ (P₂.t fj2.succ) := by
        simpa [PathPartition.seg, Path.subpath] using hseg_val 1
      have hcast : P.seg fk = (P₂.seg fj2).cast ha hb := by
        ext s; exact hseg_val s
      rw [evalElem_eq_of_eq W φU φV hcast (P.mem_cover fk) (hcast ▸ P.mem_cover fk),
          evalElem_cast W φU φV (P₂.seg fj2) ha hb (P₂.mem_cover fj2)]
  exact hsecond P₂.n le_rfl

private lemma evalElem_single_U (W : WhiskerData U V x₀ hx₀)
    (φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G)
    (φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G)
    (γ : Path (⟨x₀, hx₀.1⟩ : U) ⟨x₀, hx₀.1⟩)
    (hp : Set.range ((γ.map continuous_subtype_val).subpath 0 1) ⊆ U ∨
          Set.range ((γ.map continuous_subtype_val).subpath 0 1) ⊆ V)
    (hj0 : Joined x₀ ((γ.map continuous_subtype_val) 0))
    (hj1 : Joined x₀ ((γ.map continuous_subtype_val) 1)) :
    evalElem W φU φV ((γ.map continuous_subtype_val).subpath 0 1) hp hj0 hj1 =
      φU (FundamentalGroup.fromPath ⟦γ⟧) := by
  have hcovU : Set.range (γ.map continuous_subtype_val) ⊆ U := by
    rintro _ ⟨s, rfl⟩; exact (γ s).2
  have h1 := evalElem_eq_of_eq W φU φV (Path.subpath_zero_one (γ.map continuous_subtype_val))
    hp (Or.inl hcovU) hj0 hj1
  have h2 := evalElem_cast W φU φV (γ.map continuous_subtype_val)
    (γ.map continuous_subtype_val).source (γ.map continuous_subtype_val).target
    (Or.inl hcovU) (Or.inl hcovU) (Joined.refl x₀) (Joined.refl x₀) hj0 hj1
  rw [h1, h2, evalElem_of_subset_U W φU φV hcovU]
  have hlift : liftPath (γ.map continuous_subtype_val) (fun s => hcovU ⟨s, rfl⟩) = γ := by
    ext s; rfl
  simp only [evalU, hlift, W.loopU_base γ (Joined.refl x₀)]

private lemma evalElem_single_V (W : WhiskerData U V x₀ hx₀)
    (φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G)
    (φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G)
    (hcompat : φU.comp (incInterLeft U V hx₀) = φV.comp (incInterRight U V hx₀))
    (γ : Path (⟨x₀, hx₀.2⟩ : V) ⟨x₀, hx₀.2⟩)
    (hp : Set.range ((γ.map continuous_subtype_val).subpath 0 1) ⊆ U ∨
          Set.range ((γ.map continuous_subtype_val).subpath 0 1) ⊆ V)
    (hj0 : Joined x₀ ((γ.map continuous_subtype_val) 0))
    (hj1 : Joined x₀ ((γ.map continuous_subtype_val) 1)) :
    evalElem W φU φV ((γ.map continuous_subtype_val).subpath 0 1) hp hj0 hj1 =
      φV (FundamentalGroup.fromPath ⟦γ⟧) := by
  have hcovV : Set.range (γ.map continuous_subtype_val) ⊆ V := by
    rintro _ ⟨s, rfl⟩; exact (γ s).2
  have h1 := evalElem_eq_of_eq W φU φV (Path.subpath_zero_one (γ.map continuous_subtype_val))
    hp (Or.inr hcovV) hj0 hj1
  have h2 := evalElem_cast W φU φV (γ.map continuous_subtype_val)
    (γ.map continuous_subtype_val).source (γ.map continuous_subtype_val).target
    (Or.inr hcovV) (Or.inr hcovV) (Joined.refl x₀) (Joined.refl x₀) hj0 hj1
  rw [h1, h2, evalElem_of_subset_V W φU φV hcompat hcovV]
  have hlift : liftPath (γ.map continuous_subtype_val) (fun s => hcovV ⟨s, rfl⟩) = γ := by
    ext s; rfl
  simp only [evalV, hlift, W.loopV_base γ (Joined.refl x₀)]

/-- **Seifert–van Kampen Theorem (Universal Pushout Property)**
(Hatcher, *Algebraic Topology*, Thm. 1.20; Munkres, *Topology*, Thm. 70.1; Brown, *Topology and
Groupoids*, §6.7).

Given open sets `U, V : Set X` with `U ∪ V = Set.univ`, `x₀ ∈ U ∩ V`, and `IsPathConnected (U ∩ V)`,
for any group `G` and homomorphisms `φU : π₁(U, x₀) →* G`, `φV : π₁(V, x₀) →* G` agreeing on
`π₁(U ∩ V, x₀)`, there exists a unique homomorphism `Φ : π₁(X, x₀) →* G` satisfying
`Φ.comp (incSubspace U hx₀.1) = φU` and `Φ.comp (incSubspace V hx₀.2) = φV`. -/
theorem seifertVanKampen_existsUnique
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hx₀ : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G)
    (φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G)
    (hcompat : φU.comp (incInterLeft U V hx₀) = φV.comp (incInterRight U V hx₀)) :
    ∃! Φ : FundamentalGroup X x₀ →* G,
      Φ.comp (incSubspace U hx₀.1) = φU ∧ Φ.comp (incSubspace V hx₀.2) = φV := by
  let W := mkWhiskerData hU hV hUV hx₀ hconn
  let evalLoop : Path x₀ x₀ → G := fun γ =>
    evalPartition W φU φV γ (Joined.refl x₀) (Classical.choice (exists_pathPartition hU hV hUV γ))
  have heval_eq : ∀ (γ : Path x₀ x₀) (P : PathPartition U V γ),
      evalLoop γ = evalPartition W φU φV γ (Joined.refl x₀) P := fun γ P =>
    evalPartition_eq W φU φV hcompat (Joined.refl x₀) _ P
  have heval_hom : ∀ {γ₀ γ₁ : Path x₀ x₀}, γ₀.Homotopic γ₁ → evalLoop γ₀ = evalLoop γ₁ := by
    rintro γ₀ γ₁ ⟨H⟩
    exact evalPartition_homotopy W hU hV hUV φU φV hcompat (Joined.refl x₀) H _ _
  let Φfun : FundamentalGroup X x₀ → G := fun g =>
    Quotient.liftOn g.asHom evalLoop (fun _ _ h => heval_hom h)
  let Φ : FundamentalGroup X x₀ →* G := {
    toFun := Φfun
    map_one' := by
      change evalLoop (Path.refl x₀) = 1
      have hcov : Set.range (Path.refl x₀) ⊆ U ∨ Set.range (Path.refl x₀) ⊆ V :=
        Or.inl (by rintro _ ⟨_, rfl⟩; exact hx₀.1)
      rw [heval_eq (Path.refl x₀) (PathPartition.single hcov)]
      change evalElem W φU φV ((Path.refl x₀).subpath 0 1) _ _ _ * 1 = 1
      rw [mul_one]
      exact evalElem_const W φU φV _ x₀ (fun _ => rfl) _ _ _
    map_mul' := by
      rintro ⟨p⟩ ⟨q⟩
      induction p using Quotient.inductionOn with
      | h γ₁ =>
        induction q using Quotient.inductionOn with
        | h γ₂ =>
          change evalLoop (γ₂.trans γ₁) = evalLoop γ₁ * evalLoop γ₂
          let P₁ := Classical.choice (exists_pathPartition hU hV hUV γ₁)
          let P₂ := Classical.choice (exists_pathPartition hU hV hUV γ₂)
          rw [heval_eq (γ₂.trans γ₁) (transPartition P₂ P₁),
              evalPartition_trans W φU φV γ₂ γ₁ P₂ P₁,
              ← heval_eq γ₁ P₁, ← heval_eq γ₂ P₂]
  }
  have hcompU : Φ.comp (incSubspace U hx₀.1) = φU := by
    ext ⟨p⟩
    induction p using Quotient.inductionOn with
    | h γ =>
      change evalLoop (γ.map continuous_subtype_val) = φU (FundamentalGroup.fromPath ⟦γ⟧)
      have hcovU : Set.range (γ.map continuous_subtype_val) ⊆ U := by
        rintro _ ⟨s, rfl⟩; exact (γ s).2
      rw [heval_eq (γ.map continuous_subtype_val) (PathPartition.single (Or.inl hcovU))]
      change evalElem W φU φV ((γ.map continuous_subtype_val).subpath 0 1) _ _ _ * 1 = _
      rw [mul_one]
      exact evalElem_single_U W φU φV γ _ _ _
  have hcompV : Φ.comp (incSubspace V hx₀.2) = φV := by
    ext ⟨p⟩
    induction p using Quotient.inductionOn with
    | h γ =>
      change evalLoop (γ.map continuous_subtype_val) = φV (FundamentalGroup.fromPath ⟦γ⟧)
      have hcovV : Set.range (γ.map continuous_subtype_val) ⊆ V := by
        rintro _ ⟨s, rfl⟩; exact (γ s).2
      rw [heval_eq (γ.map continuous_subtype_val) (PathPartition.single (Or.inr hcovV))]
      change evalElem W φU φV ((γ.map continuous_subtype_val).subpath 0 1) _ _ _ * 1 = _
      rw [mul_one]
      exact evalElem_single_V W φU φV hcompat γ _ _ _
  refine ⟨Φ, ⟨hcompU, hcompV⟩, ?_⟩
  intro Ψ ⟨hΨU, hΨV⟩
  have htop := sup_range_eq_top hU hV hUV hx₀ hconn
  have hle : (incSubspace U hx₀.1).range ⊔ (incSubspace V hx₀.2).range ≤ MonoidHom.eqLocus Ψ Φ := by
    refine sup_le ?_ ?_
    · rintro _ ⟨a, rfl⟩
      exact (DFunLike.congr_fun hΨU a).trans (DFunLike.congr_fun hcompU a).symm
    · rintro _ ⟨b, rfl⟩
      exact (DFunLike.congr_fun hΨV b).trans (DFunLike.congr_fun hcompV b).symm
  rw [htop] at hle
  ext g
  exact hle (Subgroup.mem_top g)

/-- The unique pushout homomorphism `π₁(X, x₀) →* G` induced by compatible homomorphisms
`φU : π₁(U, x₀) →* G` and `φV : π₁(V, x₀) →* G`. -/
noncomputable def seifertVanKampen_lift
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hx₀ : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G)
    (φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G)
    (hcompat : φU.comp (incInterLeft U V hx₀) = φV.comp (incInterRight U V hx₀)) :
    FundamentalGroup X x₀ →* G :=
  Classical.choose (seifertVanKampen_existsUnique hU hV hUV hx₀ hconn φU φV hcompat)

@[simp]
theorem seifertVanKampen_lift_comp_left
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hx₀ : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G)
    (φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G)
    (hcompat : φU.comp (incInterLeft U V hx₀) = φV.comp (incInterRight U V hx₀)) :
    (seifertVanKampen_lift hU hV hUV hx₀ hconn φU φV hcompat).comp (incSubspace U hx₀.1) = φU :=
  (Classical.choose_spec (seifertVanKampen_existsUnique hU hV hUV hx₀ hconn φU φV hcompat)).1.1

@[simp]
theorem seifertVanKampen_lift_comp_right
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hx₀ : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    (φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G)
    (φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G)
    (hcompat : φU.comp (incInterLeft U V hx₀) = φV.comp (incInterRight U V hx₀)) :
    (seifertVanKampen_lift hU hV hUV hx₀ hconn φU φV hcompat).comp (incSubspace V hx₀.2) = φV :=
  (Classical.choose_spec (seifertVanKampen_existsUnique hU hV hUV hx₀ hconn φU φV hcompat)).1.2

theorem seifertVanKampen_lift_unique
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hx₀ : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    {φU : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* G}
    {φV : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* G}
    (hcompat : φU.comp (incInterLeft U V hx₀) = φV.comp (incInterRight U V hx₀))
    {Ψ : FundamentalGroup X x₀ →* G}
    (hΨU : Ψ.comp (incSubspace U hx₀.1) = φU)
    (hΨV : Ψ.comp (incSubspace V hx₀.2) = φV) :
    Ψ = seifertVanKampen_lift hU hV hUV hx₀ hconn φU φV hcompat :=
  (Classical.choose_spec (seifertVanKampen_existsUnique hU hV hUV hx₀ hconn φU φV hcompat)).2 Ψ
    ⟨hΨU, hΨV⟩

end PushoutConstruction

section Corollaries

variable {X : Type u} [TopologicalSpace X] {U V : Set X} {x₀ : X}

/-- **Seifert–van Kampen Corollary (One Simply-Connected Piece):**
If `U, V` are open covering `X`, `x₀ ∈ U ∩ V`, `IsPathConnected (U ∩ V)`, and `V` is simply
connected, then `π₁(X, x₀)` is canonically isomorphic to the quotient of `π₁(U, x₀)` by the normal
closure of the image of `π₁(U ∩ V, x₀)`. -/
noncomputable def equivQuotientNormalClosure
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hx₀ : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    [SimplyConnectedSpace V] :
    FundamentalGroup X x₀ ≃*
      FundamentalGroup U ⟨x₀, hx₀.1⟩ ⧸
        Subgroup.normalClosure ((incInterLeft U V hx₀).range : Set (FundamentalGroup U ⟨x₀, hx₀.1⟩)) := by
  let N : Subgroup (FundamentalGroup U ⟨x₀, hx₀.1⟩) :=
    Subgroup.normalClosure ((incInterLeft U V hx₀).range : Set (FundamentalGroup U ⟨x₀, hx₀.1⟩))
  have : N.Normal := Subgroup.normalClosure_normal
  have hcompat : (QuotientGroup.mk' N).comp (incInterLeft U V hx₀) =
      (1 : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* FundamentalGroup U ⟨x₀, hx₀.1⟩ ⧸ N).comp
        (incInterRight U V hx₀) := by
    ext g
    simp only [MonoidHom.comp_apply, MonoidHom.one_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure ⟨g, rfl⟩
  let toFun : FundamentalGroup X x₀ →* FundamentalGroup U ⟨x₀, hx₀.1⟩ ⧸ N :=
    seifertVanKampen_lift hU hV hUV hx₀ hconn (QuotientGroup.mk' N) 1 hcompat
  have hker : N ≤ (incSubspace U hx₀.1).ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    have hsq := DFunLike.congr_fun (incSubspace_comp_incInterLeft U V hx₀) g
    simp only [MonoidHom.comp_apply] at hsq
    rw [hsq, Subsingleton.elim (incInterRight U V hx₀ g) 1, map_one]
  let invFun : FundamentalGroup U ⟨x₀, hx₀.1⟩ ⧸ N →* FundamentalGroup X x₀ :=
    QuotientGroup.lift N (incSubspace U hx₀.1) hker
  have hleft : invFun.comp toFun = MonoidHom.id _ := by
    have h1 : (invFun.comp toFun).comp (incSubspace U hx₀.1) = incSubspace U hx₀.1 := by
      rw [MonoidHom.comp_assoc, seifertVanKampen_lift_comp_left]
      ext g
      rfl
    have h2 : (invFun.comp toFun).comp (incSubspace V hx₀.2) = incSubspace V hx₀.2 := by
      ext g
      rw [Subsingleton.elim g 1, map_one, map_one]
    have hsq := incSubspace_comp_incInterLeft U V hx₀
    exact (seifertVanKampen_lift_unique hU hV hUV hx₀ hconn hsq h1 h2).trans
      (seifertVanKampen_lift_unique hU hV hUV hx₀ hconn hsq
        (MonoidHom.id_comp _) (MonoidHom.id_comp _)).symm
  have hright : toFun.comp invFun = MonoidHom.id _ := by
    apply QuotientGroup.monoidHom_ext
    ext g
    exact DFunLike.congr_fun (seifertVanKampen_lift_comp_left hU hV hUV hx₀ hconn
      (QuotientGroup.mk' N) 1 hcompat) g
  exact MonoidHom.toMulEquiv toFun invFun hleft hright

@[simp]
lemma equivQuotientNormalClosure_symm_apply_mk
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hx₀ : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    [SimplyConnectedSpace V] (g : FundamentalGroup U ⟨x₀, hx₀.1⟩) :
    (equivQuotientNormalClosure hU hV hUV hx₀ hconn).symm
      (QuotientGroup.mk g) = incSubspace U hx₀.1 g :=
  rfl

@[simp]
lemma equivQuotientNormalClosure_apply_incSubspace
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hx₀ : x₀ ∈ U ∩ V) (hconn : IsPathConnected (U ∩ V))
    [SimplyConnectedSpace V] (g : FundamentalGroup U ⟨x₀, hx₀.1⟩) :
    equivQuotientNormalClosure hU hV hUV hx₀ hconn (incSubspace U hx₀.1 g) =
      QuotientGroup.mk g := by
  rw [← equivQuotientNormalClosure_symm_apply_mk hU hV hUV hx₀ hconn g]
  exact (equivQuotientNormalClosure hU hV hUV hx₀ hconn).apply_symm_apply _

/-- **Seifert–van Kampen Corollary (Simply-Connected Intersection / Free Product):**
If `U, V` are open covering `X`, `x₀ ∈ U ∩ V`, and `U ∩ V` is simply connected, then `π₁(X, x₀)`
is canonically isomorphic to the free product `Monoid.Coprod (π₁(U, x₀)) (π₁(V, x₀))`. -/
noncomputable def equivFreeProduct
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hx₀ : x₀ ∈ U ∩ V) [SimplyConnectedSpace (U ∩ V : Set X)] :
    FundamentalGroup X x₀ ≃*
      Monoid.Coprod (FundamentalGroup U ⟨x₀, hx₀.1⟩) (FundamentalGroup V ⟨x₀, hx₀.2⟩) := by
  have hconn : IsPathConnected (U ∩ V) := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hcompat : (Monoid.Coprod.inl : FundamentalGroup U ⟨x₀, hx₀.1⟩ →*
      Monoid.Coprod (FundamentalGroup U ⟨x₀, hx₀.1⟩) (FundamentalGroup V ⟨x₀, hx₀.2⟩)).comp
      (incInterLeft U V hx₀) =
      Monoid.Coprod.inr.comp (incInterRight U V hx₀) := by
    ext g
    rw [Subsingleton.elim g 1, map_one, map_one]
  let toFun : FundamentalGroup X x₀ →*
      Monoid.Coprod (FundamentalGroup U ⟨x₀, hx₀.1⟩) (FundamentalGroup V ⟨x₀, hx₀.2⟩) :=
    seifertVanKampen_lift hU hV hUV hx₀ hconn Monoid.Coprod.inl Monoid.Coprod.inr hcompat
  let invFun : Monoid.Coprod (FundamentalGroup U ⟨x₀, hx₀.1⟩) (FundamentalGroup V ⟨x₀, hx₀.2⟩) →*
      FundamentalGroup X x₀ :=
    Monoid.Coprod.lift (incSubspace U hx₀.1) (incSubspace V hx₀.2)
  have hleft : invFun.comp toFun = MonoidHom.id _ := by
    have h1 : (invFun.comp toFun).comp (incSubspace U hx₀.1) = incSubspace U hx₀.1 := by
      rw [MonoidHom.comp_assoc, seifertVanKampen_lift_comp_left]
      exact Monoid.Coprod.lift_comp_inl _ _
    have h2 : (invFun.comp toFun).comp (incSubspace V hx₀.2) = incSubspace V hx₀.2 := by
      rw [MonoidHom.comp_assoc, seifertVanKampen_lift_comp_right]
      exact Monoid.Coprod.lift_comp_inr _ _
    have hsq := incSubspace_comp_incInterLeft U V hx₀
    exact (seifertVanKampen_lift_unique hU hV hUV hx₀ hconn hsq h1 h2).trans
      (seifertVanKampen_lift_unique hU hV hUV hx₀ hconn hsq
        (MonoidHom.id_comp _) (MonoidHom.id_comp _)).symm
  have hright : toFun.comp invFun = MonoidHom.id _ := by
    apply Monoid.Coprod.hom_ext
    · rw [MonoidHom.comp_assoc, Monoid.Coprod.lift_comp_inl, MonoidHom.id_comp]
      exact seifertVanKampen_lift_comp_left hU hV hUV hx₀ hconn _ _ hcompat
    · rw [MonoidHom.comp_assoc, Monoid.Coprod.lift_comp_inr, MonoidHom.id_comp]
      exact seifertVanKampen_lift_comp_right hU hV hUV hx₀ hconn _ _ hcompat
  exact MonoidHom.toMulEquiv toFun invFun hleft hright

@[simp]
lemma equivFreeProduct_symm_apply_inl
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hx₀ : x₀ ∈ U ∩ V) [SimplyConnectedSpace (U ∩ V : Set X)]
    (g : FundamentalGroup U ⟨x₀, hx₀.1⟩) :
    (equivFreeProduct hU hV hUV hx₀).symm (Monoid.Coprod.inl g) =
      incSubspace U hx₀.1 g :=
  by
    change Monoid.Coprod.lift (incSubspace U hx₀.1) (incSubspace V hx₀.2) (Monoid.Coprod.inl g) = _
    exact Monoid.Coprod.lift_apply_inl _ _ g

@[simp]
lemma equivFreeProduct_symm_apply_inr
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hx₀ : x₀ ∈ U ∩ V) [SimplyConnectedSpace (U ∩ V : Set X)]
    (g : FundamentalGroup V ⟨x₀, hx₀.2⟩) :
    (equivFreeProduct hU hV hUV hx₀).symm (Monoid.Coprod.inr g) =
      incSubspace V hx₀.2 g :=
  by
    change Monoid.Coprod.lift (incSubspace U hx₀.1) (incSubspace V hx₀.2) (Monoid.Coprod.inr g) = _
    exact Monoid.Coprod.lift_apply_inr _ _ g

@[simp]
lemma equivFreeProduct_apply_incSubspace_left
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hx₀ : x₀ ∈ U ∩ V) [SimplyConnectedSpace (U ∩ V : Set X)]
    (g : FundamentalGroup U ⟨x₀, hx₀.1⟩) :
    equivFreeProduct hU hV hUV hx₀ (incSubspace U hx₀.1 g) =
      Monoid.Coprod.inl g := by
  rw [← equivFreeProduct_symm_apply_inl hU hV hUV hx₀ g]
  exact (equivFreeProduct hU hV hUV hx₀).apply_symm_apply _

@[simp]
lemma equivFreeProduct_apply_incSubspace_right
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hx₀ : x₀ ∈ U ∩ V) [SimplyConnectedSpace (U ∩ V : Set X)]
    (g : FundamentalGroup V ⟨x₀, hx₀.2⟩) :
    equivFreeProduct hU hV hUV hx₀ (incSubspace V hx₀.2 g) =
      Monoid.Coprod.inr g := by
  rw [← equivFreeProduct_symm_apply_inr hU hV hUV hx₀ g]
  exact (equivFreeProduct hU hV hUV hx₀).apply_symm_apply _

/-- **Seifert–van Kampen Corollary (Simply Connected from Open Cover):**
If `U, V` are open covering `X`, both `U` and `V` are simply connected, and `U ∩ V` is
path-connected (and hence nonempty), then `X` is simply connected. -/
theorem simplyConnectedSpace_of_open_cover
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [SimplyConnectedSpace U] [SimplyConnectedSpace V]
    (hconn : IsPathConnected (U ∩ V)) :
    SimplyConnectedSpace X := by
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have hpc : PathConnectedSpace X := by
    refine { nonempty := ⟨x₀⟩, joined := ?_ }
    have hjoined_x₀ : ∀ x : X, Joined x₀ x := by
      intro x
      have hmem : x ∈ U ∪ V := by rw [hUV]; trivial
      rcases hmem with hxU | hxV
      · exact ⟨(PathConnectedSpace.somePath (⟨x₀, hx₀.1⟩ : U) ⟨x, hxU⟩).map continuous_subtype_val⟩
      · exact ⟨(PathConnectedSpace.somePath (⟨x₀, hx₀.2⟩ : V) ⟨x, hxV⟩).map continuous_subtype_val⟩
    intro x y
    exact (hjoined_x₀ x).symm.trans (hjoined_x₀ y)
  have hsub_x₀ : Subsingleton (FundamentalGroup X x₀) := by
    have htop := sup_range_eq_top hU hV hUV hx₀ hconn
    have hrU : (incSubspace U hx₀.1).range = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨a, rfl⟩
      rw [Subsingleton.elim a 1, map_one]
      exact Subgroup.one_mem _
    have hrV : (incSubspace V hx₀.2).range = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨b, rfl⟩
      rw [Subsingleton.elim b 1, map_one]
      exact Subgroup.one_mem _
    rw [hrU, hrV, bot_sup_eq] at htop
    refine ⟨fun a b => ?_⟩
    have ha : a ∈ (⊥ : Subgroup (FundamentalGroup X x₀)) := by rw [htop]; trivial
    have hb : b ∈ (⊥ : Subgroup (FundamentalGroup X x₀)) := by rw [htop]; trivial
    rw [Subgroup.mem_bot] at ha hb
    rw [ha, hb]
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨hpc, fun x γ => ?_⟩
  have e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x₀ x
  have hsub_x : Subsingleton (FundamentalGroup X x) := e.symm.injective.subsingleton
  have heq : (FundamentalGroup.fromPath ⟦γ⟧ : FundamentalGroup X x) =
      FundamentalGroup.fromPath ⟦Path.refl x⟧ :=
    @Subsingleton.elim _ hsub_x _ _
  exact Quotient.exact (congrArg End.asHom heq)

end Corollaries

end WhiskersAndPushout

end TruthMines.Core.AlgebraicTopology.SeifertVanKampen
