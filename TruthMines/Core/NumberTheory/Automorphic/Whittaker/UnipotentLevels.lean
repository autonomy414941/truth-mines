module

public import Mathlib.Analysis.SpecificLimits.Normed
public import TruthMines.Core.NumberTheory.Arith.Place.IntegerUniformizer
public import TruthMines.Core.NumberTheory.Arith.Thesis.Psi
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.InversionStep
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.RootMatrices
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.CompactPicture

/-!
# The genuine upper-unipotent exhaustion and generic stabilizers
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

section

open Matrix Filter Metric Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.LinearAlgebra.GeneralLinear


namespace Exhaustion

variable {F : Type*} [Field F] {n : ℕ}

theorem longestInversion_eq_upperUnipotent :
    inversionUnipotent F (Fin.revPerm (n := n)) = Gn.N n F := by
  ext g
  rw [mem_inversionUnipotent_iff,Gn.mem_N,Fin.revPerm_symm]
  have hrev (i j : Fin n) : (Fin.revPerm (n := n)) i < Fin.revPerm j ↔ j < i := by
    change Fin.rev i < Fin.rev j ↔ j < i
    simp
  constructor
  · rintro ⟨h₁,h₂,_⟩ i j h
    rcases h.lt_or_eq with h|h
    · rw [h₁ i j h,Matrix.one_apply_ne h.ne']
    · subst j
      rw [h₂,Matrix.one_apply_eq]
  · intro h
    constructor
    · intro i j hi
      rw [h hi.le,Matrix.one_apply_ne hi.ne']
    constructor
    · intro i
      rw [h le_rfl,Matrix.one_apply_eq]
    · intro i j hij
      have he := (hrev i j).mp hij
      rw [h he.le,Matrix.one_apply_ne he.ne']

theorem diagConj_mem_longest (a : Fin n → Fˣ) (g : Gn n F)
    (hg : g ∈ inversionUnipotent F (Fin.revPerm (n := n))) :
    Gn.diag a * g * (Gn.diag a)⁻¹ ∈ inversionUnipotent F (Fin.revPerm (n := n)) := by
  rw [longestInversion_eq_upperUnipotent,Gn.mem_N] at hg ⊢
  intro i j hij
  rw [Gn.diag_conj,hg hij]
  by_cases he : i = j
  · subst j
    simp
  · simp [he]

variable {K : Type*} [Field K] [NumberField K]
variable (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "U" => inversionUnipotent Fv (Fin.revPerm (n := n))
local notation "Kint" => inversionUnipotentIntegers v (Fin.revPerm (n := n))

/-- Diagonal conjugation preserves the genuine upper unipotent group. -/
def diagConjUpper (a : Fin n → Fvˣ) : U ≃* U where
  toFun g := ⟨Gn.diag a * g.val * (Gn.diag a)⁻¹,diagConj_mem_longest a g.val g.property⟩
  invFun g := ⟨Gn.diag a⁻¹ * g.val * (Gn.diag a⁻¹)⁻¹,diagConj_mem_longest a⁻¹ g.val g.property⟩
  left_inv g := by
    apply Subtype.ext
    change Gn.diag a⁻¹ * (Gn.diag a * g.val * (Gn.diag a)⁻¹) * (Gn.diag a⁻¹)⁻¹ = g.val
    rw [map_inv, inv_inv]
    group
  right_inv g := by
    apply Subtype.ext
    change Gn.diag a * (Gn.diag a⁻¹ * g.val * (Gn.diag a⁻¹)⁻¹) * (Gn.diag a)⁻¹ = g.val
    rw [map_inv, inv_inv]
    group
  map_mul' g h := by
    apply Subtype.ext
    change Gn.diag a * (g.val*h.val) * (Gn.diag a)⁻¹ =
      (Gn.diag a * g.val * (Gn.diag a)⁻¹)*(Gn.diag a * h.val * (Gn.diag a)⁻¹)
    group

def diagConjUpperHomeomorph (a : Fin n → Fvˣ) : U ≃ₜ U where
  toEquiv := (diagConjUpper v a).toEquiv
  continuous_toFun :=
    ((continuous_const.mul continuous_subtype_val).mul_const _).subtype_mk _
  continuous_invFun :=
    ((continuous_const.mul continuous_subtype_val).mul_const _).subtype_mk _

def diagonalPowers (m : ℕ) (i : Fin n) : Fvˣ :=
  v.uniformizer ^ (m*i.val)

/-- Conjugation by diag(π^(-m i)) contracts every positive upper root. -/
def contraction (m : ℕ) : U ≃* U := diagConjUpper v (diagonalPowers v m)⁻¹

def unipotentLevel (m : ℕ) : OpenSubgroup U :=
  ⟨(Kint).comap (contraction v m).toMonoidHom,
    (inversionUnipotentIntegers_isOpen v (Fin.revPerm (n := n))).preimage
      (diagConjUpperHomeomorph v (diagonalPowers v m)⁻¹).continuous⟩

theorem unipotentLevel_isCompact (m : ℕ) : IsCompact (unipotentLevel (n := n) v m : Set U) := by
  let e := diagConjUpperHomeomorph v (diagonalPowers (n := n) v m)⁻¹
  have h := e.isClosedEmbedding.isCompact_preimage
    (inversionUnipotentIntegers_isCompact v (Fin.revPerm (n := n)))
  convert h using 1
  ext g
  rfl

private theorem contraction_ratio (m : ℕ) {i j : Fin n} (h : i ≤ j) :
    ((diagonalPowers v m)⁻¹ i / (diagonalPowers v m)⁻¹ j : Fvˣ) =
      v.uniformizer^(m*(j.val-i.val)) := by
  change (v.uniformizer^(m*i.val))⁻¹/(v.uniformizer^(m*j.val))⁻¹ = _
  rw [inv_div_inv]
  have hm : m*j.val = m*(j.val-i.val)+m*i.val := by
    rw [← Nat.mul_add,Nat.sub_add_cancel h]
  rw [hm,pow_add,mul_div_cancel_right]

theorem contraction_entry (m : ℕ) (g : U) {i j : Fin n} (h : i ≤ j) :
    (contraction v m g).val.val i j = (v.uniformizer : Fv)^(m*(j.val-i.val)) * g.val.val i j := by
  change (Gn.diag (diagonalPowers v m)⁻¹ * g.val * (Gn.diag (diagonalPowers v m)⁻¹)⁻¹).val i j = _
  rw [Gn.diag_conj, contraction_ratio v m h, Units.val_pow_eq_pow_val]

@[simp] theorem contraction_zero (g : U) : contraction v 0 g = g := by
  have hd : diagonalPowers (n := n) v 0 = 1 := by
    funext i
    simp [diagonalPowers]
  apply Subtype.ext
  change (Gn.diag (diagonalPowers v 0)⁻¹) * g.val * (Gn.diag (diagonalPowers v 0)⁻¹)⁻¹ = _
  simp only [hd,inv_one,map_one,one_mul,mul_one]

theorem contraction_add (r s : ℕ) (g : U) :
    contraction v (r+s) g = contraction v r (contraction v s g) := by
  have he : diagonalPowers (n := n) v (r+s) =
      diagonalPowers v r * diagonalPowers v s := by
    funext i
    simp only [diagonalPowers,Nat.add_mul,pow_add,Pi.mul_apply]
  apply Subtype.ext
  change Gn.diag (diagonalPowers v (r+s))⁻¹ * g.val * (Gn.diag (diagonalPowers v (r+s))⁻¹)⁻¹ =
    Gn.diag (diagonalPowers v r)⁻¹ *
      (Gn.diag (diagonalPowers v s)⁻¹ * g.val * (Gn.diag (diagonalPowers v s)⁻¹)⁻¹) *
        (Gn.diag (diagonalPowers v r)⁻¹)⁻¹
  rw [he,_root_.mul_inv_rev,mul_comm ((diagonalPowers v s)⁻¹) ((diagonalPowers v r)⁻¹),map_mul]
  group

local notation "O" => Place.subring (Place.fin v)

theorem uniformizer_norm : ‖(v.uniformizer : Fv)‖ = v.step⁻¹ := by
  simpa only [v.ord_uniformizer,_root_.zpow_neg_one] using v.norm_eq v.uniformizer

private theorem below_entry (g : U) {i j : Fin n} (h : j ≤ i) :
    g.val.val i j = (1 : Matrix (Fin n) (Fin n) Fv) i j := by
  have hg := (congrArg (fun S : Subgroup Gv => g.val ∈ S)
    (longestInversion_eq_upperUnipotent (n := n) (F := Fv))).mp g.property
  exact (Gn.mem_N g.val).mp hg h

private theorem below_entry_integral (g : U) {i j : Fin n} (h : j ≤ i) :
    g.val.val i j ∈ O := by
  rw [below_entry v g h,Matrix.one_apply]
  split <;> simp

theorem uniformizer_natPow_integral (m : ℕ) : (v.uniformizer : Fv)^m ∈ O := by
  have hπ : (v.uniformizer : Fv) ∈ O := Local.mem_integers.mpr (by
    rw [uniformizer_norm v]
    exact inv_le_one_of_one_le₀ v.one_lt_step.le)
  exact (Place.fin v).subring.pow_mem hπ m

private theorem diagConjUpper_preserves_entries (a : Fin n → Fvˣ)
    (ha : ∀ i j, i < j → ((a i / a j : Fvˣ) : Fv) ∈ O) (g : U)
    (hg : ∀ i j : Fin n, g.val.val i j ∈ O) :
    ∀ i j : Fin n, (diagConjUpper v a g).val.val i j ∈ O := by
  intro i j
  by_cases h : i < j
  · change (Gn.diag a * g.val * (Gn.diag a)⁻¹).val i j ∈ O
    rw [Gn.diag_conj]
    exact (Place.fin v).subring.mul_mem (ha i j h) (hg i j)
  · exact below_entry_integral v _ (le_of_not_gt h)

theorem integral_longest_iff (g : U) :
    g ∈ Kint ↔ (∀ i j : Fin n, g.val.val i j ∈ O) ∧ ∀ i j : Fin n, (g⁻¹).val.val i j ∈ O := by
  change g.val ∈ integralSubgroup n O ↔ _
  rw [integralSubgroup_eq_matrix_units,Submonoid.mem_units_iff]
  rfl

/-- Diagonal conjugation preserves the integral unipotents whenever every
positive-root ratio is integral. -/
theorem diagConjUpper_preserves_integral (a : Fin n → Fvˣ)
    (ha : ∀ i j, i < j → ((a i / a j : Fvˣ) : Fv) ∈ O)
    (g : U) (hg : g ∈ Kint) : diagConjUpper v a g ∈ Kint := by
  obtain ⟨h,h'⟩ := (integral_longest_iff v g).mp hg
  apply (integral_longest_iff v _).mpr
  refine ⟨diagConjUpper_preserves_entries v a ha g h,?_⟩
  rw [← map_inv]
  exact diagConjUpper_preserves_entries v a ha g⁻¹ h'

theorem contraction_preserves_integral (m : ℕ) (g : U) (hg : g ∈ Kint) :
    contraction v m g ∈ Kint := by
  apply diagConjUpper_preserves_integral v _ _ g hg
  intro i j hij
  rw [contraction_ratio v m hij.le, Units.val_pow_eq_pow_val]
  exact uniformizer_natPow_integral v _

theorem unipotentLevel_monotone : Monotone (unipotentLevel (n := n) v) := by
  intro r s hrs g hg
  change contraction v s g ∈ Kint
  change contraction v r g ∈ Kint at hg
  rw [← Nat.sub_add_cancel hrs,contraction_add]
  exact contraction_preserves_integral v (s-r) (contraction v r g) hg

private theorem eventually_contraction_entry (g : U) (i j : Fin n) :
    ∀ᶠ m in atTop, (contraction v m g).val.val i j ∈ O := by
  by_cases h : i < j
  · have hn : ‖(v.uniformizer : Fv)^(j.val-i.val)‖ < 1 := by
      rw [norm_pow,uniformizer_norm v]
      exact pow_lt_one₀ (inv_nonneg.mpr v.step_pos.le) (inv_lt_one_of_one_lt₀ v.one_lt_step)
        (Nat.sub_ne_zero_of_lt h)
    have hp := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn).mul_const (g.val.val i j)
    have ht : Tendsto (fun m => (contraction v m g).val.val i j) atTop (𝓝 0) := by
      have he (m : ℕ) : (contraction v m g).val.val i j =
          ((v.uniformizer : Fv)^(j.val-i.val))^m * g.val.val i j := by
        rw [contraction_entry v m g h.le,Nat.mul_comm m (j.val-i.val),pow_mul]
      simpa only [he,zero_mul] using hp
    filter_upwards [ht.eventually (Metric.closedBall_mem_nhds (0 : Fv) zero_lt_one)] with m hm
    exact Local.mem_integers.mpr (by simpa only [Metric.mem_closedBall,dist_zero_right] using hm)
  · exact Filter.Eventually.of_forall (fun m => below_entry_integral v (contraction v m g) (le_of_not_gt h))

private theorem eventually_contraction_entries (g : U) :
    ∀ᶠ m in atTop, ∀ i j : Fin n, (contraction v m g).val.val i j ∈ O := by
  have h := (Filter.eventually_all_finite (Set.finite_univ : (Set.univ : Set (Fin n × Fin n)).Finite)).2
    (fun p _ => eventually_contraction_entry v g p.1 p.2)
  filter_upwards [h] with m hm i j
  exact hm (i,j) (Set.mem_univ _)

theorem eventually_mem_unipotentLevel (g : U) : ∀ᶠ m in atTop, g ∈ unipotentLevel v m := by
  filter_upwards [eventually_contraction_entries v g,eventually_contraction_entries v g⁻¹] with m hm hn
  change contraction v m g ∈ Kint
  apply (integral_longest_iff v _).mpr
  refine ⟨hm,?_⟩
  rw [← map_inv]
  exact hn

/-- Every compact subset of the actual upper unipotent lies in a single
compact open stage of the exhaustion. -/
theorem exists_unipotentLevel_of_compact {C : Set U} (hC : IsCompact C) :
    ∃ m : ℕ, C ⊆ ((unipotentLevel v m : OpenSubgroup U) : Set U) := by
  let V (m : ℕ) : Set U := (unipotentLevel (n := n) v m : Set U)
  have HC : C ⊆ ⋃ m, V m := by
    intro g _
    obtain ⟨m,hm⟩ := (eventually_mem_unipotentLevel v g).exists
    exact Set.mem_iUnion.mpr ⟨m,hm⟩
  have ho (m : ℕ) : IsOpen (V m) := (unipotentLevel v m).isOpen
  obtain ⟨s,hs⟩ := hC.elim_finite_subcover V ho HC
  refine ⟨s.sup id,fun g hg => ?_⟩
  obtain ⟨m,hm,hg'⟩ := Set.mem_iUnion₂.mp (hs hg)
  exact unipotentLevel_monotone v (Finset.le_sup hm) hg'

end Exhaustion

end

section

open Matrix Set
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open Exhaustion


namespace Genericity

variable {F : Type*} [Field F] {n : ℕ}
local notation "U" => inversionUnipotent F (Fin.revPerm (n := n))
local notation "B" => upperBorel (F := F) n

/-- The actual upper-root transvection in the longest inversion group. -/
def upperUnipotentRoot {i j : Fin n} (h : i < j) (x : F) : U := by
  refine ⟨GeneralLinearGroup.transvection i j h.ne x,?_⟩
  rw [longestInversion_eq_upperUnipotent,Gn.mem_N]
  intro a b hab
  change Matrix.transvection i j x a b = (1 : Matrix (Fin n) (Fin n) F) a b
  have hn : ¬ (i = a ∧ j = b) := by
    rintro ⟨rfl,rfl⟩
    exact (not_le_of_gt h) hab
  simp [Matrix.transvection,hn]

/-- Smoothness and nontriviality on every actual simple upper root,
not a choice of a global additive character. -/
def SmoothGeneric [TopologicalSpace F] (ψ : U →* ℂˣ) : Prop :=
  IsOpen (ψ.ker : Set U) ∧
  ∀ i j : Fin n, ∀ h : IsSimpleRoot i j, ∃ x : F, ψ (upperUnipotentRoot h.lt x) ≠ 1

theorem exists_simple_ascent_of_ne_longest (w : Equiv.Perm (Fin n)) (hw : w ≠ Fin.revPerm) :
    ∃ i j : Fin n, IsSimpleRoot i j ∧ w i < w j := by
  let p : Equiv.Perm (Fin n) := w.trans Fin.revPerm
  have hp : p.symm ≠ 1 := by
    intro he
    apply hw
    apply Equiv.ext
    intro x
    have hx := congrArg (fun s : Equiv.Perm (Fin n) => s.symm x) he
    change Fin.rev (w x) = x at hx
    change w x = Fin.rev x
    simpa only [Fin.rev_rev] using congrArg Fin.rev hx
  obtain ⟨i,j,hij,h⟩ := exists_simple_descent p.symm hp
  exact ⟨i,j,hij,by
    change Fin.rev (w j) < Fin.rev (w i) at h
    simpa using h⟩

private theorem conjugateRoot_mem_upperBorel (w : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i < j) (hw : w i < w j) (x : F) :
    Gn.perm F w * (upperUnipotentRoot hij x).val * (Gn.perm F w)⁻¹ ∈ B := by
  apply mem_upperBorel_of_triangular
  intro a b hab
  rw [Gn.perm_mul_mul_inv]
  change Matrix.transvection i j x (w.symm a) (w.symm b) = 0
  have hh : w.symm a ≠ w.symm b := fun he => hab.ne' (w.symm.injective he)
  have hn : ¬ (i = w.symm a ∧ j = w.symm b) := by
    rintro ⟨ha,hb⟩
    have he₁ : w i = a := by rw [ha,w.apply_symm_apply]
    have he₂ : w j = b := by rw [hb,w.apply_symm_apply]
    rw [he₁,he₂] at hw
    exact (not_lt_of_ge hab.le) hw
  simp [Matrix.transvection,Matrix.one_apply_ne hh,hn]

theorem exists_generic_stabilizer_nonlongest [TopologicalSpace F] (ψ : U →* ℂˣ)
    (hψ : SmoothGeneric ψ) (w : Equiv.Perm (Fin n)) (hw : w ≠ Fin.revPerm) :
    ∃ u : U, ψ u ≠ 1 ∧ Gn.perm F w * u.val * (Gn.perm F w)⁻¹ ∈ B := by
  obtain ⟨i,j,hij,hasc⟩ := exists_simple_ascent_of_ne_longest w hw
  obtain ⟨x,hx⟩ := hψ.2 i j hij
  exact ⟨upperUnipotentRoot hij.lt x,hx,conjugateRoot_mem_upperBorel w hij.lt hasc x⟩

theorem longest_stabilizer_trivial (u : U)
    (h : Gn.perm F Fin.revPerm * u.val * (Gn.perm F Fin.revPerm)⁻¹ ∈ B) :
    u = 1 := by
  have hu : u.val ∈ Gn.N n F := by
    rw [← longestInversion_eq_upperUnipotent (F := F)]
    exact u.prop
  apply Subtype.ext
  apply Units.ext
  ext i j
  change u.val.val i j = (1 : Matrix (Fin n) (Fin n) F) i j
  by_cases hij : j ≤ i
  · exact (Gn.mem_N u.val).mp hu hij
  · have hi : Fin.rev j < Fin.rev i := by simpa using lt_of_not_ge hij
    have hh := h.1 hi
    change (Gn.perm F Fin.revPerm * u.val * (Gn.perm F Fin.revPerm)⁻¹).val (Fin.rev i) (Fin.rev j) = 0 at hh
    rw [Gn.perm_mul_mul_inv] at hh
    change u.val.val (Fin.rev (Fin.rev i)) (Fin.rev (Fin.rev j)) = 0 at hh
    simpa [Matrix.one_apply_ne (lt_of_not_ge hij).ne] using hh

end Genericity

end

section

open Matrix Set Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Thesis
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open Exhaustion Genericity


namespace StandardCharacter

section Algebra

variable {F : Type*} [Field F] {n : ℕ}
local notation "Nv" => inversionUnipotent F (Fin.revPerm (n := n))

def simpleRootPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun a => IsSimpleRoot a.1 a.2)

/-- The abelianized coordinate used for the standard generic character. -/
def simpleRootSum (u : Nv) : F :=
  ∑ a ∈ simpleRootPairs n, u.val.val a.1 a.2

theorem simpleRootSum_one : simpleRootSum (1 : Nv) = 0 := by
  unfold simpleRootSum
  apply Finset.sum_eq_zero
  intro a ha
  have h : IsSimpleRoot a.1 a.2 := (Finset.mem_filter.mp ha).2
  exact Matrix.one_apply_ne h.lt.ne

theorem simpleRootSum_mul (u t : Nv) : simpleRootSum (u*t) = simpleRootSum u + simpleRootSum t := by
  unfold simpleRootSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have h : IsSimpleRoot a.1 a.2 := (Finset.mem_filter.mp ha).2
  let s := Equiv.swap a.1 a.2
  let w := s * (Fin.revPerm (n := n))
  have hs : s * s = 1 := by
    apply Equiv.ext
    intro i
    change s (s i) = i
    exact Equiv.swap_apply_self a.1 a.2 i
  have hw : s * w = Fin.revPerm := by
    change s * (s * Fin.revPerm) = Fin.revPerm
    rw [← mul_assoc, hs, one_mul]
  let intoStep : Nv →* inversionUnipotent F (s*w) := Subgroup.inclusion (by rw [hw])
  let coordinate := (inversionSimpleCoordinate (F := F) h w).comp intoStep
  exact congrArg Multiplicative.toAdd (map_mul coordinate u t)

theorem simpleRootSum_root {i j : Fin n} (h : IsSimpleRoot i j) (x : F) :
    simpleRootSum (upperUnipotentRoot h.lt x) = x := by
  classical
  have hi : (i,j) ∈ simpleRootPairs n := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  unfold simpleRootSum
  rw [Finset.sum_eq_single_of_mem (i,j) hi]
  · change Matrix.transvection i j x i j = x
    simp [Matrix.transvection,h.lt.ne]
  · intro a ha hne
    have hh : IsSimpleRoot a.1 a.2 := (Finset.mem_filter.mp ha).2
    have he : ¬ (i = a.1 ∧ j = a.2) := by
      rcases a with ⟨a,b⟩
      rintro ⟨rfl,rfl⟩
      exact hne rfl
    change Matrix.transvection i j x a.1 a.2 = 0
    simp [Matrix.transvection,hh.lt.ne,he]

variable [TopologicalSpace F] [IsTopologicalRing F]

theorem continuous_simpleRootSum : Continuous (simpleRootSum (F := F) (n := n)) := by
  unfold simpleRootSum
  apply continuous_finsetSum _ _
  intro a _
  have hval : Continuous (fun u : Nv => u.val.val) :=
    Units.continuous_val.comp continuous_subtype_val
  have hrow : Continuous (fun M : Matrix (Fin n) (Fin n) F => M a.1) := continuous_apply _
  exact (continuous_apply a.2).comp (hrow.comp hval)

end Algebra

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Nv" => inversionUnipotent Fv (Fin.revPerm (n := n))

/-- The adopted local additive character cannot be trivial: its dual unit
ball has a finite radius, whereas powers of an inverse uniformizer are unbounded. -/
theorem finitePlace_psi_nontrivial : ∃ x : Fv, (Place.fin v).psi x ≠ 1 := by
  by_contra! h
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (ArchPart.denomBound v) v.one_lt_step
  let x : Fv := ((v.uniformizer : Fv)⁻¹)^m
  have hnorm : ‖(v.uniformizer : Fv)‖ = v.step⁻¹ := by
    simpa only [v.ord_uniformizer,_root_.zpow_neg_one] using v.norm_eq v.uniformizer
  have hx : ‖x‖ = v.step^m := by
    rw [show x = ((v.uniformizer : Fv)⁻¹)^m from rfl,norm_pow,norm_inv,hnorm,inv_inv]
  have hdu : x ∈ (Place.fin v).dualBall := fun y _ => h (x*y)
  exact hm.not_ge (hx ▸ Place.norm_le_of_mem_dualBall v x hdu)

/-- Turn a nonvanishing additive character on the field into an
upper-unipotent character via the existing simple-root sum. -/
def genericCharacterOfAddChar (χ : AddChar Fv ℂ) (hχ : ∀ x, χ x ≠ 0) : Nv →* ℂˣ where
  toFun u := Units.mk0 (χ (simpleRootSum u)) (hχ _)
  map_one' := by
    apply Units.ext
    simp [simpleRootSum_one]
  map_mul' u t := by
    apply Units.ext
    simp [simpleRootSum_mul, AddChar.map_add_eq_mul]

theorem genericCharacterOfAddChar_openKernel (χ : AddChar Fv ℂ) (hχ : ∀ x, χ x ≠ 0)
    (ho : IsOpen {x : Fv | χ x = 1}) :
    IsOpen ((genericCharacterOfAddChar (n := n) v χ hχ).ker : Set Nv) := by
  have he : ((genericCharacterOfAddChar (n := n) v χ hχ).ker : Set Nv) =
        simpleRootSum ⁻¹' {x | χ x = 1} := by
      ext u
      change genericCharacterOfAddChar v χ hχ u = 1 ↔ χ (simpleRootSum u) = 1
      exact ⟨fun h => congrArg Units.val h,fun h => Units.ext h⟩
  rw [he]
  exact ho.preimage continuous_simpleRootSum

/-- The standard smooth principal character built from the existing
finite-place additive character, with no choice of a local model. -/
def standardGenericCharacter : Nv →* ℂˣ :=
  genericCharacterOfAddChar v (Place.fin v).psi (Place.fin v).psi_ne_zero

theorem standardGenericCharacter_smoothGeneric : SmoothGeneric (standardGenericCharacter (n := n) v) := by
  constructor
  · exact genericCharacterOfAddChar_openKernel v _ _
      ((Place.locallyConstant_psi_fin v).isClopen_fiber 1).2
  · intro i j hij
    obtain ⟨x,hx⟩ := finitePlace_psi_nontrivial v
    refine ⟨x,fun h => hx ?_⟩
    have hh := congrArg Units.val h
    change (Place.fin v).psi (simpleRootSum (upperUnipotentRoot hij.lt x)) = 1 at hh
    rwa [simpleRootSum_root hij x] at hh

end StandardCharacter

end

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
