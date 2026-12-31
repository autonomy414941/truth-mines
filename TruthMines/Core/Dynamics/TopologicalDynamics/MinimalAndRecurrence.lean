/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Dynamics.Minimal
public import Mathlib.Order.Zorn
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Separation.Regular

set_option autoImplicit false

@[expose] public section

/-!
# Birkhoff's Minimal Subsystem and Recurrence Theorems

This module establishes the foundational theory of minimal subsystems, syndetic return sets,
and uniform recurrence in topological dynamics:

* `IsMinimalSubsystem` and `IsMinimalFamilySubsystem` (reusing Mathlib's `IsInvariant` and `Set.MapsTo`)
  for a single continuous self-map `T : X → X` and for an arbitrary indexed family `F : ι → X → X`.
* Bridges (`mulAction_isMinimal_iff_isMinimalFamilySubsystem` and
  `addAction_isMinimal_iff_isMinimalFamilySubsystem`) connecting `IsMinimalFamilySubsystem` on
  `Set.univ` to Mathlib's `MulAction.IsMinimal` and `AddAction.IsMinimal`.
* **Birkhoff's Minimal Subsystem Theorem** (`exists_isMinimalFamilySubsystem`,
  `exists_isMinimalSubsystem`, and their relative `*_subset` variants) via Zorn's lemma and
  compactness.
* **Automatic surjectivity on minimal subsystems** (`image_eq_of_isMinimalFamilySubsystem` and
  `image_eq_of_isMinimalSubsystem`): for a commuting family of continuous self-maps on a compact
  Hausdorff space, every map in the family maps any minimal subsystem onto itself.
* **Birkhoff–Gottschalk Characterization** (`isUniformlyRecurrent_iff_isMinimalSubsystem_orbitClosure`):
  a point `x` in a compact Hausdorff dynamical system `(X, T)` is uniformly recurrent if and only
  if its orbit closure is minimal.
* **Birkhoff's Recurrence Theorem** (`exists_isUniformlyRecurrent`,
  `exists_isUniformlyRecurrent_mem_orbitClosure`, `birkhoff_recurrence_metric`).

## References

* G. D. Birkhoff, *Dynamical Systems*, AMS Colloquium Publications Vol. 9 (1927), Ch. VII.
* W. H. Gottschalk & G. A. Hedlund, *Topological Dynamics*, AMS Colloq. Publ. Vol. 36 (1955).
* H. Furstenberg, *Recurrence in Ergodic Theory and Combinatorial Number Theory*,
  Princeton University Press (1981), Ch. 1.
* M. Einsiedler & T. Ward, *Ergodic Theory with a view towards Number Theory*,
  Springer GTM 259 (2011), Ch. 1.
-/

namespace TruthMines.Core.Dynamics.TopologicalDynamics

open Filter Set Topology
open scoped Pointwise

section InvarianceAndMinimality

variable {X ι : Type*}

/-- A subset `M` of a topological space `X` is a minimal subsystem for a family `F : ι → X → X`
if it is nonempty, closed, `F`-invariant, and contains no proper nonempty closed `F`-invariant
subset. -/
def IsMinimalFamilySubsystem [TopologicalSpace X] (F : ι → X → X) (M : Set X) : Prop :=
  M.Nonempty ∧ IsClosed M ∧ IsInvariant F M ∧
    ∀ K : Set X, K.Nonempty → IsClosed K → IsInvariant F K → K ⊆ M → K = M

/-- A subset `M` of a topological space `X` is a minimal subsystem for a self-map `T : X → X`
if it is nonempty, closed, `T`-invariant, and contains no proper nonempty closed `T`-invariant
subset. -/
def IsMinimalSubsystem [TopologicalSpace X] (T : X → X) (M : Set X) : Prop :=
  M.Nonempty ∧ IsClosed M ∧ Set.MapsTo T M M ∧
    ∀ K : Set X, K.Nonempty → IsClosed K → Set.MapsTo T K K → K ⊆ M → K = M

theorem isMinimalSubsystem_iff_isMinimalFamilySubsystem [TopologicalSpace X]
    {T : X → X} {M : Set X} :
    IsMinimalSubsystem T M ↔ IsMinimalFamilySubsystem (fun _ : Unit => T) M := by
  constructor
  · rintro ⟨hne, hcl, hinv, hmin⟩
    exact ⟨hne, hcl, fun _ => hinv, fun K hKne hKcl hKinv hKM => hmin K hKne hKcl (hKinv ()) hKM⟩
  · rintro ⟨hne, hcl, hinv, hmin⟩
    exact ⟨hne, hcl, hinv (), fun K hKne hKcl hKinv hKM => hmin K hKne hKcl (fun _ => hKinv) hKM⟩

/-- The forward orbit `{T^[n] x | n : ℕ}` of a point `x` under `T`. -/
def orbit (T : X → X) (x : X) : Set X :=
  Set.range (fun n : ℕ => T^[n] x)

/-- The closure of the forward orbit of `x` under `T`. -/
def orbitClosure [TopologicalSpace X] (T : X → X) (x : X) : Set X :=
  closure (orbit T x)

theorem mem_orbit_self (T : X → X) (x : X) : x ∈ orbit T x :=
  ⟨0, rfl⟩

theorem iterate_mem_orbit (T : X → X) (x : X) (n : ℕ) : T^[n] x ∈ orbit T x :=
  ⟨n, rfl⟩

theorem mem_orbitClosure_self [TopologicalSpace X] (T : X → X) (x : X) : x ∈ orbitClosure T x :=
  subset_closure (mem_orbit_self T x)

theorem orbitClosure_nonempty [TopologicalSpace X] (T : X → X) (x : X) : (orbitClosure T x).Nonempty :=
  ⟨x, mem_orbitClosure_self T x⟩

theorem isClosed_orbitClosure [TopologicalSpace X] (T : X → X) (x : X) :
    IsClosed (orbitClosure T x) :=
  isClosed_closure

theorem mapsTo_orbit (T : X → X) (x : X) : Set.MapsTo T (orbit T x) (orbit T x) := by
  rintro _ ⟨n, rfl⟩
  exact ⟨n + 1, Function.iterate_succ_apply' T n x⟩

theorem mapsTo_orbitClosure [TopologicalSpace X] {T : X → X} (hT : Continuous T) (x : X) :
    Set.MapsTo T (orbitClosure T x) (orbitClosure T x) := by
  intro y hy
  have himg : T '' orbitClosure T x ⊆ orbitClosure T x := by
    calc
      T '' closure (orbit T x) ⊆ closure (T '' orbit T x) := image_closure_subset_closure_image hT
      _ ⊆ closure (orbit T x) := closure_mono (Set.mapsTo_iff_image_subset.mp (mapsTo_orbit T x))
  exact himg ⟨y, hy, rfl⟩

theorem orbit_subset_of_mapsTo {T : X → X} {M : Set X} (hM : Set.MapsTo T M M)
    {x : X} (hx : x ∈ M) : orbit T x ⊆ M := by
  rintro _ ⟨n, rfl⟩
  exact hM.iterate n hx

theorem orbitClosure_subset_of_isClosed [TopologicalSpace X] {T : X → X} {M : Set X}
    (hMcl : IsClosed M) (hMinv : Set.MapsTo T M M) {x : X} (hx : x ∈ M) :
    orbitClosure T x ⊆ M :=
  closure_minimal (orbit_subset_of_mapsTo hMinv hx) hMcl

/-- A nonempty closed subset `M` is minimal for a continuous map `T` if and only if every point
in `M` has orbit closure equal to `M`. -/
theorem isMinimalSubsystem_iff_orbitClosure_eq [TopologicalSpace X] {T : X → X}
    (hT : Continuous T) {M : Set X} :
    IsMinimalSubsystem T M ↔ M.Nonempty ∧ IsClosed M ∧ ∀ x ∈ M, orbitClosure T x = M := by
  constructor
  · rintro ⟨hne, hcl, hinv, hmin⟩
    refine ⟨hne, hcl, fun x hx => ?_⟩
    exact hmin (orbitClosure T x) (orbitClosure_nonempty T x) isClosed_closure
      (mapsTo_orbitClosure hT x) (orbitClosure_subset_of_isClosed hcl hinv hx)
  · rintro ⟨hne, hcl, horb⟩
    have hinv : Set.MapsTo T M M := by
      intro x hx
      rw [← horb x hx]
      exact subset_closure ⟨1, rfl⟩
    refine ⟨hne, hcl, hinv, fun K hKne hKcl hKinv hKM => ?_⟩
    obtain ⟨x, hxK⟩ := hKne
    refine Set.Subset.antisymm hKM ?_
    rw [← horb x (hKM hxK)]
    exact orbitClosure_subset_of_isClosed hKcl hKinv hxK

/-- Bridge to Mathlib's `MulAction.IsMinimal`: a continuous monoid action on a nonempty space `X`
is minimal in Mathlib's sense if and only if `Set.univ` is a minimal subsystem for the family of
action maps `(m • ·)`. -/
theorem mulAction_isMinimal_iff_isMinimalFamilySubsystem
    {M : Type*} [Monoid M] [TopologicalSpace X] [Nonempty X] [MulAction M X]
    [ContinuousConstSMul M X] :
    MulAction.IsMinimal M X ↔ IsMinimalFamilySubsystem (fun m : M => (m • · : X → X)) Set.univ := by
  rw [isMinimal_iff_isClosed_smul_invariant]
  constructor
  · intro h
    refine ⟨Set.univ_nonempty, isClosed_univ, (fun _ => Set.mapsTo_univ _ _), fun K hKne hKcl hKinv _ => ?_⟩
    have hsmul : ∀ m : M, m • K ⊆ K := fun m _ ⟨x, hx, hEq⟩ => hEq ▸ hKinv m hx
    exact (h K hKcl hsmul).resolve_left hKne.ne_empty
  · rintro ⟨_, _, _, hmin⟩ K hKcl hsmul
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact Or.inl rfl
    · right
      have hKinv : IsInvariant (fun m : M => (m • · : X → X)) K :=
        fun m x hx => hsmul m ⟨x, hx, rfl⟩
      exact hmin K hKne hKcl hKinv (Set.subset_univ K)

/-- Additive bridge to Mathlib's `AddAction.IsMinimal`. -/
theorem addAction_isMinimal_iff_isMinimalFamilySubsystem
    {M : Type*} [AddMonoid M] [TopologicalSpace X] [Nonempty X] [AddAction M X]
    [ContinuousConstVAdd M X] :
    AddAction.IsMinimal M X ↔ IsMinimalFamilySubsystem (fun m : M => (m +ᵥ · : X → X)) Set.univ := by
  rw [isMinimal_iff_isClosed_vadd_invariant]
  constructor
  · intro h
    refine ⟨Set.univ_nonempty, isClosed_univ, (fun _ => Set.mapsTo_univ _ _), fun K hKne hKcl hKinv _ => ?_⟩
    have hvadd : ∀ m : M, m +ᵥ K ⊆ K := fun m _ ⟨x, hx, hEq⟩ => hEq ▸ hKinv m hx
    exact (h K hKcl hvadd).resolve_left hKne.ne_empty
  · rintro ⟨_, _, _, hmin⟩ K hKcl hvadd
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact Or.inl rfl
    · right
      have hKinv : IsInvariant (fun m : M => (m +ᵥ · : X → X)) K :=
        fun m x hx => hvadd m ⟨x, hx, rfl⟩
      exact hmin K hKne hKcl hKinv (Set.subset_univ K)

end InvarianceAndMinimality

section BirkhoffMinimalTheorem

variable {X ι : Type*} [TopologicalSpace X] [CompactSpace X]

/-- **Birkhoff's Minimal Subsystem Theorem (relative family form)**: every nonempty closed
`F`-invariant subset `S` of a compact space `X` contains a minimal `F`-invariant subsystem. -/
theorem exists_isMinimalFamilySubsystem_subset (F : ι → X → X) {S : Set X}
    (hSne : S.Nonempty) (hScl : IsClosed S) (hSinv : IsInvariant F S) :
    ∃ M ⊆ S, IsMinimalFamilySubsystem F M := by
  let 𝒞 : Set (Set X) := { K | K.Nonempty ∧ IsClosed K ∧ IsInvariant F K }
  have hSmem : S ∈ 𝒞 := ⟨hSne, hScl, hSinv⟩
  obtain ⟨M, hMS, hMmin⟩ := zorn_superset_nonempty 𝒞 (fun c hc𝒞 hchain hcne => by
    refine ⟨⋂₀ c, ?_, fun s hs => Set.sInter_subset_of_mem hs⟩
    refine ⟨?_, isClosed_sInter fun t ht => (hc𝒞 ht).2.1, ?_⟩
    · have hne : Nonempty c := hcne.coe_sort
      convert IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun t : c => (t : Set X))
        (DirectedOn.directed_val (IsChain.directedOn hchain.symm))
        (fun t => (hc𝒞 t.prop).1)
        (fun t => (hc𝒞 t.prop).2.1.isCompact)
        (fun t => (hc𝒞 t.prop).2.1)
      exact Set.sInter_eq_iInter
    · intro i x hx
      rw [Set.mem_sInter] at hx ⊢
      exact fun t ht => (hc𝒞 ht).2.2 i (hx t ht)) S hSmem
  refine ⟨M, hMS, hMmin.prop.1, hMmin.prop.2.1, hMmin.prop.2.2, fun K hKne hKcl hKinv hKM => ?_⟩
  exact hMmin.eq_of_subset ⟨hKne, hKcl, hKinv⟩ hKM

/-- **Birkhoff's Minimal Subsystem Theorem (family form)**: every family of self-maps on a nonempty
compact space admits a minimal subsystem. -/
theorem exists_isMinimalFamilySubsystem [Nonempty X] (F : ι → X → X) :
    ∃ M : Set X, IsMinimalFamilySubsystem F M := by
  obtain ⟨M, _, hM⟩ := exists_isMinimalFamilySubsystem_subset F Set.univ_nonempty isClosed_univ
    (fun _ => Set.mapsTo_univ _ _)
  exact ⟨M, hM⟩

/-- **Birkhoff's Minimal Subsystem Theorem (relative single-map form)**. -/
theorem exists_isMinimalSubsystem_subset (T : X → X) {S : Set X}
    (hSne : S.Nonempty) (hScl : IsClosed S) (hSinv : Set.MapsTo T S S) :
    ∃ M ⊆ S, IsMinimalSubsystem T M := by
  obtain ⟨M, hMS, hM⟩ := exists_isMinimalFamilySubsystem_subset (fun _ : Unit => T)
    hSne hScl (fun _ => hSinv)
  exact ⟨M, hMS, isMinimalSubsystem_iff_isMinimalFamilySubsystem.mpr hM⟩

/-- **Birkhoff's Minimal Subsystem Theorem (single-map form)**: every self-map on a nonempty
compact space admits a minimal subsystem. -/
theorem exists_isMinimalSubsystem [Nonempty X] (T : X → X) :
    ∃ M : Set X, IsMinimalSubsystem T M := by
  obtain ⟨M, _, hM⟩ := exists_isMinimalSubsystem_subset T Set.univ_nonempty isClosed_univ
    (Set.mapsTo_univ T Set.univ)
  exact ⟨M, hM⟩

/-- **Automatic surjectivity on minimal subsystems**: if `F : ι → X → X` is a pairwise commuting
family of continuous self-maps on a compact Hausdorff space `X` and `M` is a minimal subsystem
for `F`, then `F i '' M = M` for every `i`. -/
theorem image_eq_of_isMinimalFamilySubsystem [T2Space X] {F : ι → X → X}
    (hF : ∀ i, Continuous (F i)) (hcomm : ∀ i j, Function.Commute (F i) (F j))
    {M : Set X} (hM : IsMinimalFamilySubsystem F M) (i : ι) :
    F i '' M = M := by
  obtain ⟨hMne, hMcl, hMinv, hMmin⟩ := hM
  refine hMmin (F i '' M) (hMne.image (F i)) (hMcl.isCompact.image (hF i)).isClosed ?_ ?_
  · intro j y hy
    rcases hy with ⟨x, hxM, rfl⟩
    exact ⟨F j x, hMinv j hxM, hcomm i j x⟩
  · exact Set.mapsTo_iff_image_subset.mp (hMinv i)

/-- Every map in a commuting continuous family that acts minimally on a compact Hausdorff space
is surjective. -/
theorem surjective_of_isMinimalFamilySubsystem_univ [T2Space X] {F : ι → X → X}
    (hF : ∀ i, Continuous (F i)) (hcomm : ∀ i j, Function.Commute (F i) (F j))
    (hM : IsMinimalFamilySubsystem F Set.univ) (i : ι) :
    Function.Surjective (F i) := by
  rw [← Set.range_eq_univ, ← Set.image_univ]
  exact image_eq_of_isMinimalFamilySubsystem hF hcomm hM i

/-- A continuous map on a compact Hausdorff space maps every minimal subsystem onto itself. -/
theorem image_eq_of_isMinimalSubsystem [T2Space X] {T : X → X} (hT : Continuous T)
    {M : Set X} (hM : IsMinimalSubsystem T M) :
    T '' M = M :=
  image_eq_of_isMinimalFamilySubsystem (F := fun _ : Unit => T) (fun _ => hT)
    (fun _ _ _ => rfl) (isMinimalSubsystem_iff_isMinimalFamilySubsystem.mp hM) ()

end BirkhoffMinimalTheorem

section RecurrenceAndSyndeticity

variable {X : Type*}

/-- A subset `S ⊆ ℕ` is *syndetic* (has bounded gaps) if there exists `L : ℕ` such that every
interval `[n, n + L]` meets `S`. -/
def IsSyndetic (S : Set ℕ) : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, ∃ k ≤ L, n + k ∈ S

theorem IsSyndetic.mono {S S' : Set ℕ} (h : IsSyndetic S) (hsub : S ⊆ S') : IsSyndetic S' := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L, fun n => let ⟨k, hk, hmem⟩ := hL n; ⟨k, hk, hsub hmem⟩⟩

/-- A point `x` is *uniformly recurrent* (or *almost periodic*) under `T` if its return times to
every neighborhood of `x` form a syndetic subset of `ℕ`. -/
def IsUniformlyRecurrent [TopologicalSpace X] (T : X → X) (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, IsSyndetic {n : ℕ | T^[n] x ∈ U}

/-- A point `x` is *recurrent* under `T` if its positive orbit returns to every neighborhood of `x`. -/
def IsRecurrent [TopologicalSpace X] (T : X → X) (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ n ≥ 1, T^[n] x ∈ U

theorem IsUniformlyRecurrent.frequently_mem [TopologicalSpace X] {T : X → X} {x : X}
    (hx : IsUniformlyRecurrent T x) {U : Set X} (hU : U ∈ 𝓝 x) (N : ℕ) :
    ∃ n ≥ N, T^[n] x ∈ U := by
  obtain ⟨L, hL⟩ := hx U hU
  obtain ⟨k, _, hk⟩ := hL N
  exact ⟨N + k, Nat.le_add_right N k, hk⟩

theorem IsUniformlyRecurrent.isRecurrent [TopologicalSpace X] {T : X → X} {x : X}
    (hx : IsUniformlyRecurrent T x) : IsRecurrent T x :=
  fun _ hU => hx.frequently_mem hU 1

/-- **Birkhoff–Gottschalk Characterization**: on a compact Hausdorff space `X` with a continuous
map `T : X → X`, a point `x` is uniformly recurrent if and only if its orbit closure is a minimal
subsystem. -/
theorem isUniformlyRecurrent_iff_isMinimalSubsystem_orbitClosure
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {T : X → X} (hT : Continuous T) (x : X) :
    IsUniformlyRecurrent T x ↔ IsMinimalSubsystem T (orbitClosure T x) := by
  constructor
  · intro hur
    refine ⟨orbitClosure_nonempty T x, isClosed_closure, mapsTo_orbitClosure hT x,
      fun K hKne hKcl hKinv hKM => ?_⟩
    suffices hxK : x ∈ K by
      exact Set.Subset.antisymm hKM (orbitClosure_subset_of_isClosed hKcl hKinv hxK)
    by_contra hxK
    have hKc : Kᶜ ∈ 𝓝 x := hKcl.isOpen_compl.mem_nhds hxK
    obtain ⟨C, ⟨hCnhds, hCcl⟩, hCKc⟩ := (closed_nhds_basis x).mem_iff.mp hKc
    obtain ⟨L, hL⟩ := hur C hCnhds
    obtain ⟨y, hyK⟩ := hKne
    let W : Set X := ⋂ k ∈ Finset.range (L + 1), (T^[k]) ⁻¹' Cᶜ
    have hWopen : IsOpen W :=
      isOpen_biInter_finset fun k _ => hCcl.isOpen_compl.preimage (hT.iterate k)
    have hyW : y ∈ W := by
      simp only [W, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
      intro k _ hmem
      exact hCKc hmem (hKinv.iterate k hyK)
    have hyM : y ∈ orbitClosure T x := hKM hyK
    obtain ⟨_, hnW, ⟨n, rfl⟩⟩ := mem_closure_iff.mp hyM W hWopen hyW
    obtain ⟨k, hkL, hnkC⟩ := hL n
    have hmemW := Set.mem_iInter₂.mp hnW k (Finset.mem_range.mpr (Nat.lt_succ_of_le hkL))
    rw [Set.mem_preimage, Set.mem_compl_iff, ← Function.iterate_add_apply, Nat.add_comm] at hmemW
    exact hmemW hnkC
  · intro hmin U hU
    obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
    have horb := (isMinimalSubsystem_iff_orbitClosure_eq hT).mp hmin
    have hcov : orbitClosure T x ⊆ ⋃ k : ℕ, (T^[k]) ⁻¹' V := by
      intro y hy
      have hxcl : x ∈ orbitClosure T y := by
        rw [horb.2.2 y hy]
        exact mem_orbitClosure_self T x
      obtain ⟨_, hkV, ⟨k, rfl⟩⟩ := mem_closure_iff.mp hxcl V hVopen hxV
      exact Set.mem_iUnion.mpr ⟨k, hkV⟩
    obtain ⟨F, hF⟩ := isClosed_closure.isCompact.elim_finite_subcover
      (fun k : ℕ => (T^[k]) ⁻¹' V) (fun k => hVopen.preimage (hT.iterate k)) hcov
    refine ⟨F.sup id, fun n => ?_⟩
    have hnM : T^[n] x ∈ orbitClosure T x := subset_closure (iterate_mem_orbit T x n)
    obtain ⟨k, hkF, hknV⟩ := Set.mem_iUnion₂.mp (hF hnM)
    refine ⟨k, Finset.le_sup (f := id) hkF, hVU ?_⟩
    rw [Set.mem_preimage, ← Function.iterate_add_apply, Nat.add_comm] at hknV
    exact hknV

/-- Every point of a minimal subsystem in a compact Hausdorff space is uniformly recurrent. -/
theorem isUniformlyRecurrent_of_mem_isMinimalSubsystem
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {T : X → X} (hT : Continuous T)
    {M : Set X} (hM : IsMinimalSubsystem T M) {x : X} (hx : x ∈ M) :
    IsUniformlyRecurrent T x := by
  rw [isUniformlyRecurrent_iff_isMinimalSubsystem_orbitClosure hT x]
  have horb : orbitClosure T x = M := ((isMinimalSubsystem_iff_orbitClosure_eq hT).mp hM).2.2 x hx
  rwa [horb]

/-- Every orbit closure in a compact Hausdorff space contains a uniformly recurrent point. -/
theorem exists_isUniformlyRecurrent_mem_orbitClosure
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {T : X → X} (hT : Continuous T) (x₀ : X) :
    ∃ x ∈ orbitClosure T x₀, IsUniformlyRecurrent T x := by
  obtain ⟨M, hMsub, hMmin⟩ := exists_isMinimalSubsystem_subset T
    (orbitClosure_nonempty T x₀) isClosed_closure (mapsTo_orbitClosure hT x₀)
  obtain ⟨x, hxM⟩ := hMmin.1
  exact ⟨x, hMsub hxM, isUniformlyRecurrent_of_mem_isMinimalSubsystem hT hMmin hxM⟩

/-- **Birkhoff's Recurrence Theorem (1912/1927)**: every continuous self-map of a nonempty compact
Hausdorff space admits a uniformly recurrent (hence recurrent) point. -/
theorem exists_isUniformlyRecurrent
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    {T : X → X} (hT : Continuous T) :
    ∃ x : X, IsUniformlyRecurrent T x := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨x, _, hx⟩ := exists_isUniformlyRecurrent_mem_orbitClosure hT x₀
  exact ⟨x, hx⟩

/-- **Birkhoff's Recurrence Theorem (metric form)**: every continuous self-map of a nonempty
compact metric space admits a point returning to every `ε`-ball with bounded gaps. -/
theorem birkhoff_recurrence_metric [MetricSpace X] [CompactSpace X] [Nonempty X]
    {T : X → X} (hT : Continuous T) :
    ∃ x : X, ∀ ε > 0, IsSyndetic {n : ℕ | dist (T^[n] x) x < ε} := by
  obtain ⟨x, hx⟩ := exists_isUniformlyRecurrent hT
  exact ⟨x, fun ε hε => hx (Metric.ball x ε) (Metric.ball_mem_nhds x hε)⟩

/-- Metric recurrence corollary: every continuous self-map of a nonempty compact metric space
admits a point `x` returning arbitrarily close to `x` at positive times `n ≥ 1`. -/
theorem birkhoff_recurrence_metric_pos [MetricSpace X] [CompactSpace X] [Nonempty X]
    {T : X → X} (hT : Continuous T) :
    ∃ x : X, ∀ ε > 0, ∃ n ≥ 1, dist (T^[n] x) x < ε := by
  obtain ⟨x, hx⟩ := exists_isUniformlyRecurrent hT
  exact ⟨x, fun ε hε => hx.isRecurrent (Metric.ball x ε) (Metric.ball_mem_nhds x hε)⟩

end RecurrenceAndSyndeticity

end TruthMines.Core.Dynamics.TopologicalDynamics
