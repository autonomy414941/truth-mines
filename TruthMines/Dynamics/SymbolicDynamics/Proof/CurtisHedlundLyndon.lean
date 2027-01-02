/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Dynamics.SymbolicDynamics.Statement
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order

/-!
# Proof of the Curtis–Hedlund–Lyndon Theorem

Proves `Claim.curtis_hedlund_lyndon` (Hedlund 1969, Theorem 3.4; Lind & Marcus 2021, Theorem 6.2.9)
together with reusable shift-commutation, compactness, and cylinder-neighborhood lemmas for
downstream proof modules in this concept.
-/

set_option autoImplicit false

@[expose] public section

open SymbolicDynamics.FullShift Set Filter

namespace TruthMines.Dynamics.SymbolicDynamics

theorem isWord_of_mem {A : Type*} [TopologicalSpace A] {X : Subshift A ℤ}
    {x : ℤ → A} (hx : x ∈ X.carrier) (i : ℤ) (n : ℕ) :
    IsWord X n (fun k : Fin n => x (i + (k : ℤ))) :=
  ⟨shift i x, X.mapsTo i hx, fun _ => rfl⟩

theorem isWord_window {A : Type*} [TopologicalSpace A] {X : Subshift A ℤ}
    (x : X.carrier) (i : ℤ) (m a : ℕ) :
    IsWord X (m + a + 1) (fun k : Fin (m + a + 1) => x.1 (i - (m : ℤ) + (k : ℤ))) :=
  isWord_of_mem x.2 (i - (m : ℤ)) (m + a + 1)

theorem isShiftCommuting_int {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {X : Subshift A ℤ} {Y : Subshift B ℤ} {φ : X.carrier → Y.carrier}
    (hcomm : IsShiftCommuting X Y φ) :
    ∀ (n : ℤ) (x : X.carrier),
      (φ ⟨shift n x.1, X.mapsTo n x.2⟩).1 = shift n (φ x).1 := by
  intro n
  refine Int.induction_on n ?zero ?succ ?pred
  · intro x
    have h0 : (⟨shift (0 : ℤ) x.1, X.mapsTo 0 x.2⟩ : X.carrier) = x := by
      ext k; simp [shift]
    rw [h0]
    ext k; simp [shift]
  · intro k ih x
    have hstep : shift ((k : ℤ) + 1) x.1 = shift (1 : ℤ) (shift (k : ℤ) x.1) := by
      ext j; simp [shift]; ring_nf
    have h1 := hcomm ⟨shift (k : ℤ) x.1, X.mapsTo (k : ℤ) x.2⟩
      ⟨shift ((k : ℤ) + 1) x.1, X.mapsTo ((k : ℤ) + 1) x.2⟩ hstep
    rw [h1, ih x]
    ext j; simp [shift]; ring_nf
  · intro k ih x
    set z : X.carrier := ⟨shift (-(k : ℤ) - 1) x.1, X.mapsTo (-(k : ℤ) - 1) x.2⟩
    have hstep : shift (-(k : ℤ)) x.1 = shift (1 : ℤ) z.1 := by
      ext j; simp [z, shift]; ring_nf
    have h1 := hcomm z ⟨shift (-(k : ℤ)) x.1, X.mapsTo (-(k : ℤ)) x.2⟩ hstep
    rw [ih x] at h1
    ext j
    have hj := congrFun h1 (j - 1)
    simp only [shift] at hj ⊢
    have harg1 : (1 : ℤ) + (j - 1) = j := by omega
    have harg2 : -(k : ℤ) + (j - 1) = -(k : ℤ) - 1 + j := by omega
    rw [harg1, harg2] at hj
    exact hj.symm

theorem isShiftCommuting_symm {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {X : Subshift A ℤ} {Y : Subshift B ℤ} {e : X.carrier ≃ₜ Y.carrier}
    (hcomm : IsShiftCommuting X Y e) :
    IsShiftCommuting Y X e.symm := by
  intro y y' hy'
  let x : X.carrier := e.symm y
  let x' : X.carrier := ⟨shift (1 : ℤ) x.1, X.mapsTo 1 x.2⟩
  have hx' : (e x').1 = y'.1 := by
    have h1 := hcomm x x' rfl
    rw [h1, hy']
    simp [x]
  have heq : e x' = y' := Subtype.ext hx'
  have hsymm : e.symm y' = x' := by
    rw [← heq]
    exact e.symm_apply_apply x'
  rw [hsymm]

theorem areConjugate_symm {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {X : Subshift A ℤ} {Y : Subshift B ℤ} (h : AreConjugate X Y) :
    AreConjugate Y X := by
  rcases h with ⟨e, hcomm⟩
  exact ⟨e.symm, isShiftCommuting_symm hcomm⟩

theorem areConjugate_isFactor {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {X : Subshift A ℤ} {Y : Subshift B ℤ} (h : AreConjugate X Y) :
    IsFactor X Y := by
  rcases h with ⟨e, hcomm⟩
  exact ⟨e, e.continuous, hcomm, e.surjective⟩

theorem exists_box_cylinder_subset_open {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {X : Subshift A ℤ} {U : Set X.carrier} (hU : IsOpen U) {x : X.carrier} (hx : x ∈ U) :
    ∃ r : ℕ, ∀ z : X.carrier,
      (∀ j : ℤ, -(r : ℤ) ≤ j → j ≤ (r : ℤ) → z.1 j = x.1 j) → z ∈ U := by
  rw [isOpen_induced_iff] at hU
  rcases hU with ⟨V, hVopen, rfl⟩
  have hmem : x.1 ∈ V := hx
  rw [isOpen_pi_iff] at hVopen
  rcases hVopen x.1 hmem with ⟨I, u, hu, hIsub⟩
  let r : ℕ := I.sup Int.natAbs
  refine ⟨r, fun z hz => ?_⟩
  apply hIsub
  intro j hj
  have hle : j.natAbs ≤ r := Finset.le_sup (f := Int.natAbs) hj
  have hlo : -(r : ℤ) ≤ j := by omega
  have hhi : j ≤ (r : ℤ) := by omega
  rw [hz j hlo hhi]
  exact (hu j hj).2

theorem isOpen_box_cylinder {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (X : Subshift A ℤ) (x : X.carrier) (r : ℕ) :
    IsOpen {z : X.carrier | ∀ j : ℤ, -(r : ℤ) ≤ j → j ≤ (r : ℤ) → z.1 j = x.1 j} := by
  let S : Finset ℤ := Finset.Icc (-(r : ℤ)) (r : ℤ)
  have heq :
      {z : X.carrier | ∀ j : ℤ, -(r : ℤ) ≤ j → j ≤ (r : ℤ) → z.1 j = x.1 j} =
      Subtype.val ⁻¹' cylinder S x.1 := by
    ext z
    simp [cylinder, S, Finset.mem_Icc]
  rw [heq]
  exact (isOpen_cylinder S x.1).preimage continuous_subtype_val

theorem curtis_hedlund_lyndon_proof.{u, v} : Claim.curtis_hedlund_lyndon.{u, v} := by
  intro A B _ _ _ _ _ _ X Y φ
  constructor
  · rintro ⟨hcont, hcomm⟩
    have hcomp_carrier : IsCompact X.carrier := X.isClosed.isCompact
    have : CompactSpace X.carrier := isCompact_iff_compactSpace.mp hcomp_carrier
    let f : X.carrier → B := fun x => (φ x).1 0
    have hfcont : Continuous f := (continuous_apply (0 : ℤ)).comp (continuous_subtype_val.comp hcont)
    have hrad : ∀ x : X.carrier, ∃ r : ℕ, ∀ z : X.carrier,
        (∀ j : ℤ, -(r : ℤ) ≤ j → j ≤ (r : ℤ) → z.1 j = x.1 j) → f z = f x := by
      intro x
      have hopen : IsOpen (f ⁻¹' {f x}) := (isOpen_discrete {f x}).preimage hfcont
      exact exists_box_cylinder_subset_open hopen (Set.mem_singleton (f x))
    choose r_fn hr_fn using hrad
    let C : X.carrier → Set X.carrier := fun x =>
      {z : X.carrier | ∀ j : ℤ, -(r_fn x : ℤ) ≤ j → j ≤ (r_fn x : ℤ) → z.1 j = x.1 j}
    have hCopen : ∀ x : X.carrier, IsOpen (C x) := fun x => isOpen_box_cylinder X x (r_fn x)
    have hCcover : (Set.univ : Set X.carrier) ⊆ ⋃ x : X.carrier, C x := by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, fun _ _ _ => rfl⟩
    rcases isCompact_univ.elim_finite_subcover C hCopen hCcover with ⟨S, hScover⟩
    let r : ℕ := S.sup r_fn
    have hlocal : ∀ z₁ z₂ : X.carrier,
        (∀ j : ℤ, -(r : ℤ) ≤ j → j ≤ (r : ℤ) → z₁.1 j = z₂.1 j) → f z₁ = f z₂ := by
      intro z₁ z₂ hagree
      have hz₁_mem : z₁ ∈ ⋃ x ∈ S, C x := hScover (Set.mem_univ z₁)
      simp only [Set.mem_iUnion] at hz₁_mem
      rcases hz₁_mem with ⟨x, hxS, hz₁C⟩
      have hle : r_fn x ≤ r := Finset.le_sup (f := r_fn) hxS
      have hz₂C : z₂ ∈ C x := by
        intro j hlo hhi
        have hlo' : -(r : ℤ) ≤ j := by omega
        have hhi' : j ≤ (r : ℤ) := by omega
        rw [← hagree j hlo' hhi']
        exact hz₁C j hlo hhi
      rw [hr_fn x z₁ hz₁C, hr_fn x z₂ hz₂C]
    refine ⟨r, r, ?_, ?_⟩
    · intro w
      let x₀ : ℤ → A := Classical.choose w.2
      have hx₀_spec := Classical.choose_spec w.2
      let x₁ : X.carrier := ⟨shift (r : ℤ) x₀, X.mapsTo (r : ℤ) hx₀_spec.1⟩
      exact f x₁
    · intro x i hw
      let w : {w : Fin (r + r + 1) → A // IsWord X (r + r + 1) w} :=
        ⟨fun k : Fin (r + r + 1) => x.1 (i - (r : ℤ) + (k : ℤ)), hw⟩
      let x₀ : ℤ → A := Classical.choose w.2
      have hx₀_spec := Classical.choose_spec w.2
      let x₁ : X.carrier := ⟨shift (r : ℤ) x₀, X.mapsTo (r : ℤ) hx₀_spec.1⟩
      let z : X.carrier := ⟨shift i x.1, X.mapsTo i x.2⟩
      have hphi_i : (φ x).1 i = f z := by
        have hsh := isShiftCommuting_int hcomm i x
        have h0 := congrFun hsh 0
        simpa [f, z, shift] using h0.symm
      rw [hphi_i]
      apply hlocal z x₁
      intro j hlo hhi
      have hk_lt : (j + (r : ℤ)).toNat < r + r + 1 := by omega
      let k : Fin (r + r + 1) := ⟨(j + (r : ℤ)).toNat, hk_lt⟩
      have hk_cast : (k : ℤ) = j + (r : ℤ) := by
        change ((j + (r : ℤ)).toNat : ℤ) = j + (r : ℤ)
        omega
      have hx₁_eq : x₁.1 j = x₀ (k : ℤ) := by
        simp only [x₁, shift]
        congr 1
        omega
      have hx₀_k : x₀ (k : ℤ) = w.1 k := hx₀_spec.2 k
      rw [hx₁_eq, hx₀_k]
      simp only [z, shift, w]
      rw [hk_cast]
      exact congrArg x.1 (by ring)
  · rintro ⟨m, a, Φ, hΦ⟩
    constructor
    · rw [continuous_induced_rng]
      rw [continuous_pi_iff]
      intro i
      let g : X.carrier → {w : Fin (m + a + 1) → A // IsWord X (m + a + 1) w} :=
        fun x => ⟨fun k : Fin (m + a + 1) => x.1 (i - (m : ℤ) + (k : ℤ)), isWord_window x i m a⟩
      have hgcont : Continuous g := by
        refine Continuous.subtype_mk ?_ _
        rw [continuous_pi_iff]
        intro k
        exact (continuous_apply (i - (m : ℤ) + (k : ℤ))).comp continuous_subtype_val
      have hΦcont : Continuous Φ := continuous_of_discreteTopology
      have heq : (fun x : X.carrier => (φ x).1 i) = Φ ∘ g := by
        funext x
        exact hΦ x i (isWord_window x i m a)
      change Continuous (fun x : X.carrier => (φ x).1 i)
      rw [heq]
      exact hΦcont.comp hgcont
    · intro x y hy
      ext i
      rw [hΦ y i (isWord_window y i m a)]
      simp only [shift]
      rw [hΦ x (1 + i) (isWord_window x (1 + i) m a)]
      congr 1
      apply Subtype.ext
      funext k
      have hk := congrFun hy (i - (m : ℤ) + (k : ℤ))
      simp only [shift] at hk
      rw [hk]
      exact congrArg x.1 (by ring)

end TruthMines.Dynamics.SymbolicDynamics
