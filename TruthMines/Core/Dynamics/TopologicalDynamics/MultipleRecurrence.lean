/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order
public import TruthMines.Core.Dynamics.TopologicalDynamics.MinimalAndRecurrence

set_option autoImplicit false

@[expose] public section

/-!
# Furstenberg–Weiss Topological Multiple Recurrence

This module proves the Furstenberg–Weiss Topological Multiple Recurrence Theorem (1978) for
arbitrary finite families of pairwise commuting continuous self-maps on compact spaces (without
assuming homeomorphisms, via the compact projective natural extension), together with its metric
`ε`-form and the Baire-category point form yielding a single multiply recurrent point.

## Main theorems

* `furstenberg_weiss_homeo` (**Furstenberg–Weiss Topological Multiple Recurrence, homeomorphism
  form**): minimal commuting homeomorphisms on a compact Hausdorff space admit simultaneous return
  times for every nonempty open set.
* `furstenberg_weiss_minimal_open` (**Furstenberg–Weiss Topological Multiple Recurrence, minimal
  open-set form**): if `T : Fin l → X → X` is a finite family of pairwise commuting continuous
  self-maps acting minimally on a nonempty compact Hausdorff space `X`, then for every nonempty
  open set `U ⊆ X` there exists `n ≥ 1` such that `(U ∩ ⋂ i, (T i)^[n] ⁻¹' U).Nonempty`.
* `exists_multiply_recurrent_point` (**Furstenberg–Weiss Topological Multiple Recurrence,
  point form**): for any finite family `T : Fin l → X → X` of pairwise commuting continuous
  self-maps on a nonempty compact metric space `X`, there exists a single multiply recurrent point
  `x : X` such that for every `ε > 0` there is `n ≥ 1` with `∀ i, dist ((T i)^[n] x) x < ε`.
* `furstenberg_weiss_multiple_recurrence` (**Furstenberg–Weiss Topological Multiple Recurrence,
  metric `ε`-form**): immediate corollary of `exists_multiply_recurrent_point` giving, for any
  `ε > 0`, `x : X` and `n ≥ 1` with `∀ i, dist ((T i)^[n] x) x < ε`.

## References

* H. Furstenberg & B. Weiss, *Topological dynamics and combinatorial number theory*,
  J. Analyse Math. 34 (1978), 61–85, Theorem 1.4 & Theorem 1.5.
* H. Furstenberg, *Recurrence in Ergodic Theory and Combinatorial Number Theory*,
  Princeton University Press (1981), Ch. 2, Theorem 2.6.
* M. Einsiedler & T. Ward, *Ergodic Theory with a view towards Number Theory*,
  Springer GTM 259 (2011), Ch. 1.
-/

namespace TruthMines.Core.Dynamics.TopologicalDynamics

open Filter Set Topology

universe u

section MultiIter

variable {X : Type*}

/-- Composed multi-index iterate `(T 0)^[m 0] ∘ ... ∘ (T (l - 1))^[m (l - 1)]` of a finite family
of self-maps `T : Fin l → X → X`. -/
def multiIter : ∀ {l : ℕ}, (Fin l → X → X) → (Fin l → ℕ) → (X → X)
  | 0, _, _ => id
  | _ + 1, T, m => (T 0)^[m 0] ∘ multiIter (fun i => T i.succ) (fun i => m i.succ)

theorem multiIter_zero : ∀ {l : ℕ} (T : Fin l → X → X), multiIter T 0 = id
  | 0, _ => rfl
  | _ + 1, T => by
    change id ∘ multiIter (fun i => T i.succ) 0 = id
    rw [multiIter_zero (fun i => T i.succ)]
    rfl

theorem continuous_multiIter [TopologicalSpace X] :
    ∀ {l : ℕ} {T : Fin l → X → X}, (∀ i, Continuous (T i)) → ∀ m : Fin l → ℕ,
      Continuous (multiIter T m)
  | 0, _, _, _ => continuous_id
  | _ + 1, _, hT, m =>
    ((hT 0).iterate (m 0)).comp (continuous_multiIter (fun i => hT i.succ) (fun i => m i.succ))

theorem commute_multiIter :
    ∀ {l : ℕ} {T : Fin l → X → X} {f : X → X}, (∀ i, Function.Commute f (T i)) →
      ∀ m : Fin l → ℕ, Function.Commute f (multiIter T m)
  | 0, _, _, _, _ => fun _ => rfl
  | _ + 1, _, _, hf, m =>
    ((hf 0).iterate_right (m 0)).comp_right
      (commute_multiIter (fun i => hf i.succ) (fun i => m i.succ))

theorem surjective_multiIter :
    ∀ {l : ℕ} {T : Fin l → X → X}, (∀ i, Function.Surjective (T i)) → ∀ m : Fin l → ℕ,
      Function.Surjective (multiIter T m)
  | 0, _, _, _ => Function.surjective_id
  | _ + 1, _, hsurj, m =>
    ((hsurj 0).iterate (m 0)).comp (surjective_multiIter (fun i => hsurj i.succ) (fun i => m i.succ))

theorem multiIter_update_succ :
    ∀ {l : ℕ} {T : Fin l → X → X}, (∀ i j, Function.Commute (T i) (T j)) →
      ∀ (m : Fin l → ℕ) (i : Fin l) (x : X),
        T i (multiIter T m x) = multiIter T (Function.update m i (m i + 1)) x
  | 0, _, _, _, i, _ => Fin.elim0 i
  | _ + 1, T, hcomm, m, i, x => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [multiIter, Function.comp_apply, Function.update_self]
      have htail : (fun k : Fin _ => Function.update m 0 (m 0 + 1) k.succ) = fun k => m k.succ := by
        funext k
        exact Function.update_of_ne (Fin.succ_ne_zero k) _ _
      rw [htail, ← Function.iterate_succ_apply' (T 0) (m 0)]
    · simp only [multiIter, Function.comp_apply]
      have h0 : Function.update m j.succ (m j.succ + 1) 0 = m 0 :=
        Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
      have htail : (fun k : Fin _ => Function.update m j.succ (m j.succ + 1) k.succ) =
          Function.update (fun k => m k.succ) j (m j.succ + 1) := by
        funext k
        by_cases hk : k = j
        · subst hk; simp
        · simp [Function.update_of_ne, hk, Fin.succ_inj]
      rw [h0, htail]
      have hc : Function.Commute (T j.succ) ((T 0)^[m 0]) := (hcomm j.succ 0).iterate_right (m 0)
      rw [hc (multiIter (fun k => T k.succ) (fun k => m k.succ) x)]
      congr 1
      exact multiIter_update_succ (fun a b => hcomm a.succ b.succ) (fun k => m k.succ) j x

/-- In a minimal commuting family subsystem on `Set.univ`, every multi-index orbit is dense. -/
theorem closure_range_multiIter_eq_univ [TopologicalSpace X] {l : ℕ} {T : Fin l → X → X}
    (hT : ∀ i, Continuous (T i)) (hcomm : ∀ i j, Function.Commute (T i) (T j))
    (hmin : IsMinimalFamilySubsystem T Set.univ) (x : X) :
    closure (Set.range (fun m : Fin l → ℕ => multiIter T m x)) = Set.univ := by
  let K : Set X := closure (Set.range (fun m : Fin l → ℕ => multiIter T m x))
  have hKne : K.Nonempty := ⟨x, subset_closure ⟨0, by simp [multiIter_zero]⟩⟩
  have hKinv : IsInvariant T K := by
    intro i y hy
    have himg : T i '' K ⊆ K := by
      calc
        T i '' closure (Set.range (fun m : Fin l → ℕ => multiIter T m x))
            ⊆ closure (T i '' Set.range (fun m : Fin l → ℕ => multiIter T m x)) :=
          image_closure_subset_closure_image (hT i)
        _ ⊆ closure (Set.range (fun m : Fin l → ℕ => multiIter T m x)) := by
          refine closure_mono ?_
          rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
          exact ⟨Function.update m i (m i + 1), (multiIter_update_succ hcomm m i x).symm⟩
    exact himg ⟨y, hy, rfl⟩
  exact hmin.2.2.2 K hKne isClosed_closure hKinv (Set.subset_univ K)

/-- Finite open cover lemma for minimal commuting families on compact spaces: for any nonempty
open set `U`, finitely many multi-index preimages `(multiIter T m) ⁻¹' U` cover `X`. -/
theorem exists_finset_multiIter_mem_open [TopologicalSpace X] [CompactSpace X]
    {l : ℕ} {T : Fin l → X → X}
    (hT : ∀ i, Continuous (T i)) (hcomm : ∀ i j, Function.Commute (T i) (T j))
    (hmin : IsMinimalFamilySubsystem T Set.univ) {U : Set X} (hUo : IsOpen U) (hUne : U.Nonempty) :
    ∃ F : Finset (Fin l → ℕ), ∀ x : X, ∃ m ∈ F, multiIter T m x ∈ U := by
  have hcov : Set.univ ⊆ ⋃ m : Fin l → ℕ, (multiIter T m) ⁻¹' U := by
    intro x _
    obtain ⟨y, hyU⟩ := hUne
    have hycl : y ∈ closure (Set.range (fun m : Fin l → ℕ => multiIter T m x)) := by
      rw [closure_range_multiIter_eq_univ hT hcomm hmin x]
      exact Set.mem_univ y
    obtain ⟨_, hzU, ⟨m, rfl⟩⟩ := mem_closure_iff.mp hycl U hUo hyU
    exact Set.mem_iUnion.mpr ⟨m, hzU⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun m : Fin l → ℕ => (multiIter T m) ⁻¹' U)
    (fun m => hUo.preimage (continuous_multiIter hT m)) hcov
  refine ⟨F, fun x => ?_⟩
  obtain ⟨m, hmF, hmx⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
  exact ⟨m, hmF, hmx⟩

end MultiIter

section NaturalExtension

private theorem update_succ_comm {l : ℕ} (m : Fin l → ℕ) (i j : Fin l) :
    Function.update (Function.update m j (m j + 1)) i
        ((Function.update m j (m j + 1)) i + 1) =
      Function.update (Function.update m i (m i + 1)) j
        ((Function.update m i (m i + 1)) j + 1) := by
  funext k
  by_cases hki : k = i <;> by_cases hkj : k = j
  · subst hki; subst hkj; simp
  · subst hki; simp [Function.update_of_ne, hkj, Ne.symm hkj]
  · subst hkj; simp [Function.update_of_ne, hki, Ne.symm hki]
  · simp [Function.update_of_ne, hki, hkj]

/-- The projective (natural extension) locus of a commuting family `T : Fin l → X → X` inside
`(Fin l → ℕ) → X`. -/
def natExtSet {X : Type*} {l : ℕ} (T : Fin l → X → X) : Set ((Fin l → ℕ) → X) :=
  { f | ∀ (m : Fin l → ℕ) (i : Fin l), T i (f (Function.update m i (m i + 1))) = f m }

/-- The natural extension space of a commuting family `T : Fin l → X → X`. -/
abbrev NatExt {X : Type*} {l : ℕ} (T : Fin l → X → X) : Type _ :=
  { f : (Fin l → ℕ) → X // f ∈ natExtSet T }

theorem isClosed_natExtSet {X : Type*} [TopologicalSpace X] [T2Space X] {l : ℕ}
    {T : Fin l → X → X} (hT : ∀ i, Continuous (T i)) :
    IsClosed (natExtSet T) := by
  have heq : natExtSet T =
      ⋂ (m : Fin l → ℕ) (i : Fin l),
        { f : (Fin l → ℕ) → X | T i (f (Function.update m i (m i + 1))) = f m } := by
    ext f
    simp [natExtSet]
  rw [heq]
  exact isClosed_iInter fun m => isClosed_iInter fun i =>
    isClosed_eq ((hT i).comp (continuous_apply (Function.update m i (m i + 1)))) (continuous_apply m)

/-- The canonical projection `NatExt T → X` evaluating at the zero multi-index. -/
def natExtProj {X : Type*} {l : ℕ} (T : Fin l → X → X) (f : NatExt T) : X :=
  f.1 0

theorem continuous_natExtProj {X : Type*} [TopologicalSpace X] {l : ℕ} (T : Fin l → X → X) :
    Continuous (natExtProj T) :=
  (continuous_apply (0 : Fin l → ℕ)).comp continuous_subtype_val

/-- For a commuting family of surjective continuous maps on a compact Hausdorff space, the
projection `natExtProj T : NatExt T → X` is surjective. -/
theorem surjective_natExtProj {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {l : ℕ} {T : Fin l → X → X} (hT : ∀ i, Continuous (T i))
    (hcomm : ∀ i j, Function.Commute (T i) (T j))
    (hsurj : ∀ i, Function.Surjective (T i)) :
    Function.Surjective (natExtProj T) := by
  intro x
  let S : ℕ → Set ((Fin l → ℕ) → X) := fun N =>
    { f | f 0 = x ∧ ∀ (m : Fin l → ℕ), (∀ j, m j < N) →
        ∀ i : Fin l, T i (f (Function.update m i (m i + 1))) = f m }
  have hScl : ∀ N, IsClosed (S N) := fun N => by
    have heq : S N = { f | f 0 = x } ∩
        ⋂ (m : Fin l → ℕ) (_ : ∀ j, m j < N) (i : Fin l),
          { f : (Fin l → ℕ) → X | T i (f (Function.update m i (m i + 1))) = f m } := by
      ext f
      simp [S]
    rw [heq]
    refine (isClosed_eq (continuous_apply 0) continuous_const).inter ?_
    exact isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_iInter fun i =>
      isClosed_eq ((hT i).comp (continuous_apply (Function.update m i (m i + 1))))
        (continuous_apply m)
  have hSanti : Antitone S := fun N₁ N₂ hle f ⟨hf0, hf⟩ =>
    ⟨hf0, fun m hm i => hf m (fun j => lt_of_lt_of_le (hm j) hle) i⟩
  have hSne : ∀ N, (S N).Nonempty := fun N => by
    obtain ⟨z, hz⟩ := surjective_multiIter hsurj (fun _ : Fin l => N) x
    refine ⟨fun m => multiIter T (fun j => N - m j) z, ?_, ?_⟩
    · simpa using hz
    · intro m hm i
      let m' : Fin l → ℕ := Function.update m i (m i + 1)
      let d : Fin l → ℕ := fun j => N - m' j
      have hupd : Function.update d i (d i + 1) = fun j => N - m j := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, d, m']
          have hlt : m j < N := hm j
          omega
        · simp [Function.update_of_ne, hj, d, m']
      rw [multiIter_update_succ hcomm d i z, hupd]
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S (fun N => hSanti (Nat.le_succ N)) hSne (hScl 0).isCompact hScl
  have hfmem : f ∈ natExtSet T := by
    intro m i
    let N : ℕ := Finset.univ.sup m + 1
    have hlt : ∀ j, m j < N := fun j =>
      Nat.lt_succ_of_le (Finset.le_sup (f := m) (Finset.mem_univ j))
    exact (Set.mem_iInter.mp hf N).2 m hlt i
  exact ⟨⟨f, hfmem⟩, (Set.mem_iInter.mp hf 0).1⟩

/-- Each map `T i` lifts to a homeomorphism `natExtHomeo T i : NatExt T ≃ₜ NatExt T` on the
natural extension space. -/
def natExtHomeo {X : Type*} [TopologicalSpace X] {l : ℕ} {T : Fin l → X → X}
    (hT : ∀ i, Continuous (T i)) (hcomm : ∀ i j, Function.Commute (T i) (T j)) (i : Fin l) :
    NatExt T ≃ₜ NatExt T where
  toFun f :=
    ⟨fun m => T i (f.1 m), fun m j => by
      rw [hcomm j i (f.1 (Function.update m j (m j + 1))), f.2 m j]⟩
  invFun f :=
    ⟨fun m => f.1 (Function.update m i (m i + 1)), fun m j => by
      dsimp only
      rw [update_succ_comm m i j]
      exact f.2 (Function.update m i (m i + 1)) j⟩
  left_inv f := Subtype.ext (funext fun m => f.2 m i)
  right_inv f := Subtype.ext (funext fun m => f.2 m i)
  continuous_toFun :=
    (continuous_pi fun m =>
      (hT i).comp ((continuous_apply m).comp (continuous_subtype_val (p := fun g => g ∈ natExtSet T)))).subtype_mk _
  continuous_invFun :=
    (continuous_pi fun m =>
      (continuous_apply (Function.update m i (m i + 1))).comp
        (continuous_subtype_val (p := fun g => g ∈ natExtSet T))).subtype_mk _

theorem natExtHomeo_commute {X : Type*} [TopologicalSpace X] {l : ℕ} {T : Fin l → X → X}
    (hT : ∀ i, Continuous (T i)) (hcomm : ∀ i j, Function.Commute (T i) (T j)) (i j : Fin l) :
    Function.Commute (natExtHomeo hT hcomm i) (natExtHomeo hT hcomm j) :=
  fun f => Subtype.ext (funext fun m => hcomm i j (f.1 m))

theorem natExtProj_iterate_natExtHomeo {X : Type*} [TopologicalSpace X] {l : ℕ} {T : Fin l → X → X}
    (hT : ∀ i, Continuous (T i)) (hcomm : ∀ i j, Function.Commute (T i) (T j))
    (i : Fin l) (n : ℕ) (f : NatExt T) :
    natExtProj T (((natExtHomeo hT hcomm i : NatExt T → NatExt T)^[n]) f) =
      (T i)^[n] (natExtProj T f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (natExtHomeo hT hcomm i f)

end NaturalExtension

section FurstenbergWeiss

private theorem commute_homeo_symm_left {X : Type*} [TopologicalSpace X]
    {e₁ e₂ : X ≃ₜ X} (h : Function.Commute e₁ e₂) :
    Function.Commute e₁.symm e₂ := by
  intro x
  apply e₁.injective
  rw [e₁.apply_symm_apply, h (e₁.symm x), e₁.apply_symm_apply]

private theorem commute_homeo_symm_right {X : Type*} [TopologicalSpace X]
    {e₁ e₂ : X ≃ₜ X} (h : Function.Commute e₁ e₂) :
    Function.Commute e₁ e₂.symm :=
  (commute_homeo_symm_left h.symm).symm

/-- Restrict a commuting family of homeomorphisms to a minimal subsystem `Y` of a compact
Hausdorff space, obtaining a minimal family of homeomorphisms on `↥Y`. -/
private def restrictHomeo {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type*} {S : ι → X ≃ₜ X}
    (hcomm : ∀ i j, Function.Commute (S i) (S j))
    {Y : Set X} (hY : IsMinimalFamilySubsystem (fun i => (S i : X → X)) Y) (i : ι) :
    ↥Y ≃ₜ ↥Y where
  toFun y := ⟨S i y.1, hY.2.2.1 i y.2⟩
  invFun y := ⟨(S i).symm y.1, by
    have himg : S i '' Y = Y :=
      image_eq_of_isMinimalFamilySubsystem (fun j => (S j).continuous) hcomm hY i
    have hy : y.1 ∈ S i '' Y := himg.symm ▸ y.2
    obtain ⟨z, hzY, hSz⟩ := hy
    rw [← hSz, (S i).symm_apply_apply]
    exact hzY⟩
  left_inv y := Subtype.ext ((S i).symm_apply_apply y.1)
  right_inv y := Subtype.ext ((S i).apply_symm_apply y.1)
  continuous_toFun := ((S i).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((S i).symm.continuous.comp continuous_subtype_val).subtype_mk _

private theorem isMinimalFamilySubsystem_restrict {X : Type*} [TopologicalSpace X]
    {ι : Type*} {F : ι → X → X} {Y : Set X}
    (hY : IsMinimalFamilySubsystem F Y) :
    IsMinimalFamilySubsystem (fun i (y : ↥Y) => (⟨F i y.1, hY.2.2.1 i y.2⟩ : ↥Y)) Set.univ := by
  have : Nonempty ↥Y := hY.1.coe_sort
  refine ⟨Set.univ_nonempty, isClosed_univ, (fun _ => Set.mapsTo_univ _ _),
    fun K hKne hKcl hKinv _ => ?_⟩
  have hval_cl : IsClosed ((Subtype.val : ↥Y → X) '' K) :=
    hY.2.1.isClosedEmbedding_subtypeVal.isClosedMap K hKcl
  have hval_inv : IsInvariant F ((Subtype.val : ↥Y → X) '' K) := by
    rintro i _ ⟨y, hyK, rfl⟩
    exact ⟨⟨F i y.1, hY.2.2.1 i y.2⟩, hKinv i hyK, rfl⟩
  have hval_eq : (Subtype.val : ↥Y → X) '' K = Y :=
    hY.2.2.2 _ (hKne.image Subtype.val) hval_cl hval_inv (Subtype.coe_image_subset Y K)
  ext y
  constructor
  · intro _; exact Set.mem_univ y
  · intro _
    have hy : y.1 ∈ (Subtype.val : ↥Y → X) '' K := hval_eq.symm ▸ y.2
    obtain ⟨z, hzK, hz⟩ := hy
    exact (Subtype.ext hz) ▸ hzK

private theorem iterate_restrict_val {X : Type*} {Y : Set X} {f : X → X} (hf : Set.MapsTo f Y Y)
    (n : ℕ) (y : ↥Y) :
    (((fun z : ↥Y => (⟨f z.1, hf z.2⟩ : ↥Y))^[n]) y).1 = f^[n] y.1 := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih ⟨f y.1, hf y.2⟩

/-- **Furstenberg–Weiss Topological Multiple Recurrence for commuting homeomorphisms** on a
nonempty compact Hausdorff space, proved by induction on the number of maps `l`. -/
theorem furstenberg_weiss_homeo :
    ∀ (l : ℕ) {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
      (T : Fin l → X ≃ₜ X),
      (∀ i j, Function.Commute (T i) (T j)) →
      IsMinimalFamilySubsystem (fun i => (T i : X → X)) Set.univ →
      ∀ {U : Set X}, IsOpen U → U.Nonempty →
      ∃ x ∈ U, ∃ n ≥ 1, ∀ i : Fin l, ((T i : X → X)^[n]) x ∈ U
  | 0, _, _, _, _, _, _, _, _, _, _, hUne => by
    obtain ⟨x, hxU⟩ := hUne
    exact ⟨x, hxU, 1, le_rfl, fun i => Fin.elim0 i⟩
  | l + 1, X, _, _, _, _, T, hcomm, hmin, U, hUo, hUne => by
    -- Step 1: From the inductive hypothesis for `l`, show that for every nonempty open set `W`,
    -- there exist `y : X` and `n ≥ 1` such that `(T i)^[n] y ∈ W` for all `i : Fin (l + 1)`.
    have hsimult : ∀ {W : Set X}, IsOpen W → W.Nonempty →
        ∃ y : X, ∃ n ≥ 1, ∀ i : Fin (l + 1), ((T i : X → X)^[n]) y ∈ W := by
      intro W hWo hWne
      let S : Fin l → X ≃ₜ X := fun j => (T 0).symm.trans (T j.succ)
      have hScomm : ∀ a b, Function.Commute (S a) (S b) := fun a b x => by
        change T a.succ ((T 0).symm (T b.succ ((T 0).symm x))) =
          T b.succ ((T 0).symm (T a.succ ((T 0).symm x)))
        rw [commute_homeo_symm_left (hcomm 0 b.succ) ((T 0).symm x),
          commute_homeo_symm_left (hcomm 0 a.succ) ((T 0).symm x),
          hcomm a.succ b.succ ((T 0).symm ((T 0).symm x))]
      obtain ⟨Y, hYmin⟩ := exists_isMinimalFamilySubsystem (fun j => (S j : X → X))
      have : CompactSpace ↥Y := isCompact_iff_compactSpace.mp hYmin.2.1.isCompact
      have : Nonempty ↥Y := hYmin.1.coe_sort
      let SY : Fin l → ↥Y ≃ₜ ↥Y := restrictHomeo hScomm hYmin
      have hSYcomm : ∀ a b, Function.Commute (SY a) (SY b) := fun a b y =>
        Subtype.ext (hScomm a b y.1)
      have hSYmin : IsMinimalFamilySubsystem (fun j => (SY j : ↥Y → ↥Y)) Set.univ :=
        isMinimalFamilySubsystem_restrict hYmin
      obtain ⟨y₀, hy₀Y⟩ := hYmin.1
      obtain ⟨w₀, hw₀W⟩ := hWne
      have hw₀cl : w₀ ∈ closure (Set.range (fun m : Fin (l + 1) → ℕ =>
          multiIter (fun i => (T i : X → X)) m y₀)) := by
        rw [closure_range_multiIter_eq_univ (fun i => (T i).continuous) hcomm hmin y₀]
        exact Set.mem_univ w₀
      obtain ⟨_, hmy₀W, ⟨m₀, rfl⟩⟩ := mem_closure_iff.mp hw₀cl W hWo hw₀W
      let φ : X → X := multiIter (fun i => (T i : X → X)) m₀
      have hφcont : Continuous φ := continuous_multiIter (fun i => (T i).continuous) m₀
      have hφcommS : ∀ j : Fin l, Function.Commute (S j : X → X) φ := fun j =>
        commute_multiIter (fun i => by
          intro z
          change T j.succ ((T 0).symm (T i z)) = T i (T j.succ ((T 0).symm z))
          rw [commute_homeo_symm_left (hcomm 0 i) z, hcomm j.succ i ((T 0).symm z)]) m₀
      let V : Set ↥Y := (fun y : ↥Y => φ y.1) ⁻¹' W
      have hVo : IsOpen V := hWo.preimage (hφcont.comp continuous_subtype_val)
      have hVne : V.Nonempty := ⟨⟨y₀, hy₀Y⟩, hmy₀W⟩
      obtain ⟨y, hyV, n, hn, hyn⟩ :=
        furstenberg_weiss_homeo l SY hSYcomm hSYmin hVo hVne
      refine ⟨(((T 0).symm : X → X)^[n]) (φ y.1), n, hn, fun i => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · have hcancel : ∀ k : ℕ, ∀ z : X, ((T 0 : X → X)^[k]) ((((T 0).symm : X → X)^[k]) z) = z := by
          intro k
          induction k with
          | zero => intro z; rfl
          | succ k ih =>
            intro z
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
            rw [ih ((T 0).symm z)]
            exact (T 0).apply_symm_apply z
        rw [hcancel n (φ y.1)]
        exact hyV
      · have hc : Function.Commute (T j.succ : X → X) ((T 0).symm : X → X) :=
          commute_homeo_symm_right (hcomm j.succ 0)
        have hcomp : ((T j.succ : X → X)^[n]) ((((T 0).symm : X → X)^[n]) (φ y.1)) =
            ((S j : X → X)^[n]) (φ y.1) := by
          have := congrFun (hc.comp_iterate n).symm (φ y.1)
          exact this
        rw [hcomp, (hφcommS j).iterate_left n y.1]
        have hyj : ((SY j : ↥Y → ↥Y)^[n] y).1 = ((S j : X → X)^[n]) y.1 :=
          iterate_restrict_val (hYmin.2.2.1 j) n y
        rw [← hyj]
        exact hyn j
    -- Step 2: Finite cover by multi-index iterates of `T`, recursive shrinking open sets,
    -- and pigeonhole principle.
    obtain ⟨F, hF⟩ := exists_finset_multiIter_mem_open (fun i => (T i).continuous) hcomm hmin hUo hUne
    let OpenNe := { W : Set X // IsOpen W ∧ W.Nonempty }
    let step : OpenNe → OpenNe × ℕ × { m : Fin (l + 1) → ℕ // m ∈ F } := fun W =>
      let h1 := hsimult W.2.1 W.2.2
      let y := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let n := Classical.choose h2
      let h3 := Classical.choose_spec h2
      let h4 := hF y
      let m := Classical.choose h4
      let h5 := Classical.choose_spec h4
      let W' : Set X :=
        (multiIter (fun i => (T i : X → X)) m) ⁻¹' U ∩
          ⋂ i : Fin (l + 1), (((T i : X → X)^[n]) ⁻¹' W.1)
      have hW'o : IsOpen W' :=
        (hUo.preimage (continuous_multiIter (fun i => (T i).continuous) m)).inter
          (isOpen_iInter_of_finite fun i => W.2.1.preimage ((T i).continuous.iterate n))
      have hW'ne : W'.Nonempty := ⟨y, h5.2, Set.mem_iInter.mpr h3.2⟩
      (⟨W', hW'o, hW'ne⟩, n, ⟨m, h5.1⟩)
    let chain : ℕ → OpenNe := Nat.rec ⟨U, hUo, hUne⟩ (fun _ W => (step W).1)
    let nSeq : ℕ → ℕ := fun k => (step (chain k)).2.1
    let mSeq : ℕ → { m : Fin (l + 1) → ℕ // m ∈ F } := fun k => (step (chain k)).2.2
    have hnSeq_pos : ∀ k : ℕ, 1 ≤ nSeq k := fun k =>
      (Classical.choose_spec (Classical.choose_spec (hsimult (chain k).2.1 (chain k).2.2))).1
    have hchain_sub_U : ∀ k : ℕ, ∀ z ∈ (chain (k + 1)).1,
        multiIter (fun i => (T i : X → X)) (mSeq k).1 z ∈ U :=
      fun _ _ hz => hz.1
    have hchain_step : ∀ k : ℕ, ∀ z ∈ (chain (k + 1)).1, ∀ i : Fin (l + 1),
        ((T i : X → X)^[nSeq k]) z ∈ (chain k).1 :=
      fun _ _ hz i => Set.mem_iInter.mp hz.2 i
    have hchain_sum : ∀ a b : ℕ, a ≤ b → ∀ z ∈ (chain b).1, ∀ i : Fin (l + 1),
        ((T i : X → X)^[∑ j ∈ Finset.Ico a b, nSeq j]) z ∈ (chain a).1 := by
      intro a b hab
      induction b with
      | zero =>
        obtain rfl : a = 0 := Nat.le_zero.mp hab
        intro z hz _
        simpa using hz
      | succ b ih =>
        intro z hz i
        rcases eq_or_lt_of_le hab with rfl | hlt
        · simpa using hz
        · have hab' : a ≤ b := Nat.le_of_lt_succ hlt
          rw [Nat.Ico_succ_right_eq_insert_Ico hab',
            Finset.sum_insert (by simp), Nat.add_comm, Function.iterate_add_apply]
          exact ih hab' _ (hchain_step b z hz i) i
    -- Pigeonhole on `k ↦ mSeq k` from `Fin (F.card + 1)` to `{ m // m ∈ F }`.
    have hcard : Fintype.card { m : Fin (l + 1) → ℕ // m ∈ F } < Fintype.card (Fin (F.card + 1)) := by
      simp [Fintype.card_coe]
    obtain ⟨p, q, hpq, hmeq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (F.card + 1) => mSeq k.1) hcard
    have hlt_or : p.1 < q.1 ∨ q.1 < p.1 := lt_or_gt_of_ne (fun h => hpq (Fin.ext h))
    obtain ⟨a, b, hab, hmab⟩ : ∃ a b : ℕ, a < b ∧ mSeq a = mSeq b := by
      rcases hlt_or with hlt | hgt
      · exact ⟨p.1, q.1, hlt, hmeq⟩
      · exact ⟨q.1, p.1, hgt, hmeq.symm⟩
    obtain ⟨z, hz⟩ := (chain (b + 1)).2.2
    let N : ℕ := ∑ j ∈ Finset.Ico (a + 1) (b + 1), nSeq j
    have hNpos : 1 ≤ N := by
      have hmem : a + 1 ∈ Finset.Ico (a + 1) (b + 1) :=
        Finset.mem_Ico.mpr ⟨le_rfl, Nat.succ_lt_succ hab⟩
      exact le_trans (hnSeq_pos (a + 1)) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
    let φa : X → X := multiIter (fun i => (T i : X → X)) (mSeq a).1
    refine ⟨φa z, ?_, N, hNpos, fun i => ?_⟩
    · have hzb := hchain_sub_U b z hz
      rw [← hmab] at hzb
      exact hzb
    · have hcomm_i : Function.Commute (T i : X → X) φa :=
        commute_multiIter (fun j => hcomm i j) (mSeq a).1
      rw [hcomm_i.iterate_left N z]
      exact hchain_sub_U a _ (hchain_sum (a + 1) (b + 1) (Nat.succ_le_succ (le_of_lt hab)) z hz i)

/-- **Furstenberg–Weiss Topological Multiple Recurrence Theorem (minimal open-set form)**:
for any finite family `T : Fin l → X → X` of pairwise commuting continuous self-maps acting
minimally on a nonempty compact Hausdorff space `X`, and any nonempty open set `U ⊆ X`,
there exists `n ≥ 1` such that `(U ∩ ⋂ i, (T i)^[n] ⁻¹' U).Nonempty`. -/
theorem furstenberg_weiss_minimal_open {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Nonempty X] {l : ℕ} {T : Fin l → X → X}
    (hT : ∀ i, Continuous (T i)) (hcomm : ∀ i j, Function.Commute (T i) (T j))
    (hmin : IsMinimalFamilySubsystem T Set.univ) {U : Set X} (hUo : IsOpen U) (hUne : U.Nonempty) :
    ∃ n ≥ 1, (U ∩ ⋂ i : Fin l, ((T i)^[n]) ⁻¹' U).Nonempty := by
  have hsurj : ∀ i, Function.Surjective (T i) :=
    surjective_of_isMinimalFamilySubsystem_univ hT hcomm hmin
  have hproj_surj : Function.Surjective (natExtProj T) :=
    surjective_natExtProj hT hcomm hsurj
  have : CompactSpace (NatExt T) :=
    isCompact_iff_compactSpace.mp (isClosed_natExtSet hT).isCompact
  have : Nonempty (NatExt T) := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨f₀, _⟩ := hproj_surj x₀
    exact ⟨f₀⟩
  let E : Fin l → NatExt T ≃ₜ NatExt T := fun i => natExtHomeo hT hcomm i
  have hEcomm : ∀ i j, Function.Commute (E i) (E j) := natExtHomeo_commute hT hcomm
  obtain ⟨Y, hYmin⟩ := exists_isMinimalFamilySubsystem (fun i => (E i : NatExt T → NatExt T))
  have : CompactSpace ↥Y := isCompact_iff_compactSpace.mp hYmin.2.1.isCompact
  have : Nonempty ↥Y := hYmin.1.coe_sort
  let EY : Fin l → ↥Y ≃ₜ ↥Y := restrictHomeo hEcomm hYmin
  have hEYcomm : ∀ i j, Function.Commute (EY i) (EY j) := fun i j y => Subtype.ext (hEcomm i j y.1)
  have hEYmin : IsMinimalFamilySubsystem (fun i => (EY i : ↥Y → ↥Y)) Set.univ :=
    isMinimalFamilySubsystem_restrict hYmin
  have hprojY : natExtProj T '' Y = Set.univ := by
    refine hmin.2.2.2 (natExtProj T '' Y) (hYmin.1.image _)
      (hYmin.2.1.isCompact.image (continuous_natExtProj T)).isClosed ?_ (Set.subset_univ _)
    rintro i _ ⟨f, hfY, rfl⟩
    exact ⟨E i f, hYmin.2.2.1 i hfY, rfl⟩
  let V : Set ↥Y := (fun y : ↥Y => natExtProj T y.1) ⁻¹' U
  have hVo : IsOpen V := hUo.preimage ((continuous_natExtProj T).comp continuous_subtype_val)
  have hVne : V.Nonempty := by
    obtain ⟨x, hxU⟩ := hUne
    have hx : x ∈ natExtProj T '' Y := hprojY.symm ▸ Set.mem_univ x
    obtain ⟨f, hfY, rfl⟩ := hx
    exact ⟨⟨f, hfY⟩, hxU⟩
  obtain ⟨y, hyV, n, hn, hyn⟩ := furstenberg_weiss_homeo l EY hEYcomm hEYmin hVo hVne
  refine ⟨n, hn, natExtProj T y.1, hyV, Set.mem_iInter.mpr fun i => ?_⟩
  have hiter : ((EY i : ↥Y → ↥Y)^[n] y).1 = ((E i : NatExt T → NatExt T)^[n]) y.1 :=
    iterate_restrict_val (hYmin.2.2.1 i) n y
  have hmem : natExtProj T (((E i : NatExt T → NatExt T)^[n]) y.1) ∈ U := by
    rw [← hiter]
    exact hyn i
  rwa [natExtProj_iterate_natExtHomeo hT hcomm i n y.1] at hmem

/-- **Furstenberg–Weiss Topological Multiple Recurrence Theorem (point form)**:
for any finite family `T : Fin l → X → X` of pairwise commuting continuous self-maps on a nonempty
compact metric space `X`, there exists a single multiply recurrent point `x : X` such that for
every `ε > 0` there is `n ≥ 1` with `dist ((T i)^[n] x) x < ε` for all `i : Fin l`. -/
theorem exists_multiply_recurrent_point {X : Type u} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {l : ℕ} {T : Fin l → X → X}
    (hT : ∀ i, Continuous (T i)) (hcomm : ∀ i j, Function.Commute (T i) (T j)) :
    ∃ x : X, ∀ ε > 0, ∃ n ≥ 1, ∀ i : Fin l, dist ((T i)^[n] x) x < ε := by
  obtain ⟨M, hMmin⟩ := exists_isMinimalFamilySubsystem T
  have : CompactSpace ↥M := isCompact_iff_compactSpace.mp hMmin.2.1.isCompact
  have : Nonempty ↥M := hMmin.1.coe_sort
  let TM : Fin l → ↥M → ↥M := fun i x => ⟨T i x.1, hMmin.2.2.1 i x.2⟩
  have hTMcont : ∀ i, Continuous (TM i) := fun i =>
    ((hT i).comp continuous_subtype_val).subtype_mk _
  have hTMcomm : ∀ i j, Function.Commute (TM i) (TM j) := fun i j x =>
    Subtype.ext (hcomm i j x.1)
  have hTMmin : IsMinimalFamilySubsystem TM Set.univ := isMinimalFamilySubsystem_restrict hMmin
  let G : ℕ → Set ↥M := fun k =>
    ⋃ (n : ℕ) (_ : 1 ≤ n), ⋂ i : Fin l, { x : ↥M | dist ((TM i)^[n] x) x < 1 / ((k : ℝ) + 1) }
  have hGopen : ∀ k, IsOpen (G k) := fun k => by
    refine isOpen_iUnion fun n => isOpen_iUnion fun _ => isOpen_iInter_of_finite fun i => ?_
    exact isOpen_lt (((hTMcont i).iterate n).dist continuous_id) continuous_const
  have hGdense : ∀ k, Dense (G k) := fun k => by
    rw [Metric.dense_iff]
    intro y r hr
    let δ : ℝ := min r (1 / (2 * ((k : ℝ) + 1)))
    have hδpos : 0 < δ := lt_min hr (by positivity)
    let U : Set ↥M := Metric.ball y δ
    obtain ⟨n, hn, x, hxU, hxn⟩ :=
      furstenberg_weiss_minimal_open hTMcont hTMcomm hTMmin Metric.isOpen_ball ⟨y, Metric.mem_ball_self hδpos⟩
    refine ⟨x, ?_, ?_⟩
    · exact Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hxU) (min_le_left _ _))
    · refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hn, Set.mem_iInter.mpr fun i => ?_⟩⟩
      have h1 : dist ((TM i)^[n] x) y < δ := Metric.mem_ball.mp (Set.mem_iInter.mp hxn i)
      have h2 : dist x y < δ := Metric.mem_ball.mp hxU
      have hδ2 : δ ≤ 1 / (2 * ((k : ℝ) + 1)) := min_le_right _ _
      calc
        dist ((TM i)^[n] x) x ≤ dist ((TM i)^[n] x) y + dist y x := dist_triangle _ _ _
        _ = dist ((TM i)^[n] x) y + dist x y := by rw [dist_comm y x]
        _ < δ + δ := add_lt_add h1 h2
        _ ≤ 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) := add_le_add hδ2 hδ2
        _ = 1 / ((k : ℝ) + 1) := by field_simp; ring
  have hInter : Dense (⋂ k : ℕ, G k) := dense_iInter_of_isOpen_nat hGopen hGdense
  obtain ⟨x, hx⟩ := hInter.nonempty
  refine ⟨x.1, fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hxk : x ∈ G k := Set.mem_iInter.mp hx k
  rcases Set.mem_iUnion.mp hxk with ⟨n, hn'⟩
  rcases Set.mem_iUnion.mp hn' with ⟨hn, hi⟩
  have hdist := Set.mem_iInter.mp hi
  refine ⟨n, hn, fun i => ?_⟩
  have hval : ((TM i)^[n] x).1 = (T i)^[n] x.1 := iterate_restrict_val (hMmin.2.2.1 i) n x
  rw [← hval]
  exact lt_trans (hdist i) hk


/-- **Furstenberg–Weiss Topological Multiple Recurrence Theorem (metric ε-form)**:
for any finite family `T : Fin l → X → X` of pairwise commuting continuous self-maps on a nonempty
compact metric space `X` and any `ε > 0`, there exist `x : X` and `n ≥ 1` such that
`∀ i, dist ((T i)^[n] x) x < ε`. -/
theorem furstenberg_weiss_multiple_recurrence {X : Type u} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {l : ℕ} {T : Fin l → X → X}
    (hT : ∀ i, Continuous (T i)) (hcomm : ∀ i j, Function.Commute (T i) (T j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : X, ∃ n ≥ 1, ∀ i : Fin l, dist ((T i)^[n] x) x < ε :=
  let ⟨x, hx⟩ := exists_multiply_recurrent_point hT hcomm
  ⟨x, hx ε hε⟩
end FurstenbergWeiss

end TruthMines.Core.Dynamics.TopologicalDynamics
