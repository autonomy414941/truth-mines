/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Main
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.Hecke
public import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticLead
public import TruthMines.Core.NumberTheory.Arith.Artin.GaloisAPI
public import TruthMines.Core.NumberTheory.Arith.CFT.Field
public import TruthMines.Core.NumberTheory.Arith.CFT.CharPowers
public import TruthMines.Core.NumberTheory.Arith.CFT.BaseChange
public import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory

/-!
# Mackey Endomorphism Decomposition and Critical-Half-Plane Hecke Nonvanishing

This module formalizes Step 1 of the unconditional non-normal prime-degree automorphic
induction proof:

1. **Affine Metacyclic Group Theory (`C_p ⋊ H_d`)**:
   For any prime `p` and subgroup `H_d ≤ (ZMod p)ˣ` of order `d ∣ (p - 1)`, we construct the
   semidirect product `AffineMetacyclic p H_d`, its point-stabilizer subgroup
   `stabilizerSubgroup p H_d` (`≃* H_d`), prove that `stabilizerSubgroup p H_d` is
   self-normalizing (hence non-normal and never subnormal whenever `H_d ≠ ⊥`), prove
   disjointness of conjugates `H ∩ g H g⁻¹ = ⊥` for every `g ∉ H`, prove the exact Mackey
   degree identity `p² = p + ((p - 1) / d) * (p * d)`, and prove invariance of the relative
   coboundary character order across all nontrivial translations in `C_p`.

2. **Unconditional Critical-Half-Plane Nonvanishing of Finite-Order Hecke `L`-Functions and
   Mackey Endomorphism `L`-Products (`Re(s) > 1/2`)**:
   Connecting directly to `TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis`
   (`dedekindZeta_criticalLine` and `classFieldTheory`), `Thesis.assemblyStepLTheory`, and
   `Artin.Euler`, we prove unconditionally that for every number field
   `K : IntermediateField ℚ ℂ` (`[NumberField K]`), every finite set of places `S`, and every
   nontrivial finite-order Hecke character `ψ : CFT.Hecke K` (`ψ ≠ 1`), `ψ.L S` is analytic
   and nonvanishing on the entire open half-plane `Re(s) > 1/2` (including `s = 1`), and that
   any Mackey endomorphism `L`-product `(1 : CFT.Hecke E).L S_E * ∏ k, (ψ k).L S_L` (`ψ k ≠ 1`)
   has a simple pole at `s = 1` and is analytic and nonvanishing on `{s | Re(s) > 1/2 ∧ s ≠ 1}`.
-/

@[expose] public section

namespace TruthMines.NonNormalPrimeAutomorphicInduction

noncomputable section
/-! ## Part I: Affine Metacyclic Group `C_p ⋊ H_d` and Mackey Stabilizer Geometry -/

/-- The affine metacyclic group `C_p ⋊ H_d` acting on `ZMod p` by `z ↦ a * z + x` for
`x : ZMod p` and `a : H_d` (`H_d ≤ (ZMod p)ˣ`). -/
structure AffineMetacyclic (p : ℕ) (Hd : Subgroup (ZMod p)ˣ) where
  /-- Translation component in `ZMod p`. -/
  trans : ZMod p
  /-- Scaling component in `H_d ≤ (ZMod p)ˣ`. -/
  scale : Hd
  deriving DecidableEq

namespace AffineMetacyclic

variable {p : ℕ} {Hd : Subgroup (ZMod p)ˣ}

@[ext]
theorem ext {g h : AffineMetacyclic p Hd} (ht : g.trans = h.trans) (hs : g.scale = h.scale) :
    g = h := by
  cases g; cases h; simp_all

instance : One (AffineMetacyclic p Hd) where
  one := ⟨0, 1⟩

instance : Mul (AffineMetacyclic p Hd) where
  mul g h := ⟨g.trans + ((g.scale : (ZMod p)ˣ) : ZMod p) * h.trans, g.scale * h.scale⟩

instance : Inv (AffineMetacyclic p Hd) where
  inv g := ⟨-(((g.scale⁻¹ : Hd) : (ZMod p)ˣ) : ZMod p) * g.trans, g.scale⁻¹⟩

@[simp] theorem one_trans : (1 : AffineMetacyclic p Hd).trans = 0 := rfl
@[simp] theorem one_scale : (1 : AffineMetacyclic p Hd).scale = 1 := rfl
@[simp] theorem mul_trans (g h : AffineMetacyclic p Hd) :
    (g * h).trans = g.trans + ((g.scale : (ZMod p)ˣ) : ZMod p) * h.trans := rfl
@[simp] theorem mul_scale (g h : AffineMetacyclic p Hd) :
    (g * h).scale = g.scale * h.scale := rfl
@[simp] theorem inv_trans (g : AffineMetacyclic p Hd) :
    g⁻¹.trans = -(((g.scale⁻¹ : Hd) : (ZMod p)ˣ) : ZMod p) * g.trans := rfl
@[simp] theorem inv_scale (g : AffineMetacyclic p Hd) :
    g⁻¹.scale = g.scale⁻¹ := rfl

instance : Group (AffineMetacyclic p Hd) where
  mul_assoc a b c := by
    refine AffineMetacyclic.ext ?_ (mul_assoc _ _ _)
    simp only [mul_trans, mul_scale, Subgroup.coe_mul, Units.val_mul]
    ring
  one_mul a := by
    refine AffineMetacyclic.ext ?_ (one_mul _)
    simp
  mul_one a := by
    refine AffineMetacyclic.ext ?_ (mul_one _)
    simp
  inv_mul_cancel a := by
    refine AffineMetacyclic.ext ?_ (inv_mul_cancel _)
    simp only [mul_trans, inv_trans, inv_scale, one_trans, Subgroup.coe_inv]
    ring

/-- Equivalence `(ZMod p) × H_d ≃ AffineMetacyclic p H_d`. -/
def equivProd (p : ℕ) (Hd : Subgroup (ZMod p)ˣ) :
    ZMod p × Hd ≃ AffineMetacyclic p Hd where
  toFun q := ⟨q.1, q.2⟩
  invFun g := (g.trans, g.scale)
  left_inv q := by cases q; rfl
  right_inv g := by cases g; rfl

instance [NeZero p] [Fintype Hd] : Fintype (AffineMetacyclic p Hd) :=
  Fintype.ofEquiv (ZMod p × Hd) (equivProd p Hd)

theorem card_eq (p : ℕ) [NeZero p] (Hd : Subgroup (ZMod p)ˣ) [Fintype Hd] :
    Fintype.card (AffineMetacyclic p Hd) = p * Fintype.card Hd := by
  rw [← Fintype.card_congr (equivProd p Hd), Fintype.card_prod, ZMod.card]

/-- The point-stabilizer subgroup `H = {(0, a) : a ∈ H_d} ≤ C_p ⋊ H_d` fixing `E = L^H`. -/
def stabilizerSubgroup (p : ℕ) (Hd : Subgroup (ZMod p)ˣ) :
    Subgroup (AffineMetacyclic p Hd) where
  carrier := {g | g.trans = 0}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change (a * b).trans = 0
    rw [mul_trans, ha, hb, mul_zero, add_zero]
  inv_mem' {a} ha := by
    change a⁻¹.trans = 0
    rw [inv_trans, ha, mul_zero]

@[simp]
theorem mem_stabilizerSubgroup {g : AffineMetacyclic p Hd} :
    g ∈ stabilizerSubgroup p Hd ↔ g.trans = 0 := Iff.rfl

/-- Explicit conjugation formula in `C_p ⋊ H_d` for an element of `stabilizerSubgroup`. -/
theorem conj_stabilizer_trans (g : AffineMetacyclic p Hd) (a : Hd) :
    (g * ⟨0, a⟩ * g⁻¹).trans =
      (1 - ((a : (ZMod p)ˣ) : ZMod p)) * g.trans := by
  simp only [mul_trans, mul_zero, add_zero, inv_trans, mul_scale, Subgroup.coe_mul,
    Subgroup.coe_inv, Units.val_mul]
  have hg : ((g.scale : (ZMod p)ˣ) : ZMod p) *
      (((g.scale : (ZMod p)ˣ)⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 :=
    Units.mul_inv (g.scale : (ZMod p)ˣ)
  linear_combination -((a : (ZMod p)ˣ) : ZMod p) * g.trans * hg

/-- **Mackey Conjugate Disjointness (`H ∩ g H g⁻¹ = ⊥`)**:
For prime `p` and every element `g ∉ stabilizerSubgroup p H_d`, the point stabilizer intersects
its `g`-conjugate trivially (`H ∩ g H g⁻¹ = {1}`). -/
theorem stabilizer_inter_conj_eq_bot [Fact p.Prime] {g : AffineMetacyclic p Hd}
    (hg : g ∉ stabilizerSubgroup p Hd) :
    stabilizerSubgroup p Hd ⊓
      (stabilizerSubgroup p Hd).map (MulAut.conj g).toMonoidHom = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hxH, ⟨h, hhH, rfl⟩⟩
  have hh_eq : h = ⟨0, h.scale⟩ := AffineMetacyclic.ext hhH rfl
  change (g * h * g⁻¹).trans = 0 at hxH
  rw [hh_eq, conj_stabilizer_trans] at hxH
  have hg_ne : g.trans ≠ 0 := hg
  have h1 : (1 : ZMod p) - ((h.scale : (ZMod p)ˣ) : ZMod p) = 0 :=
    (mul_eq_zero.mp hxH).resolve_right hg_ne
  have ha_val : ((h.scale : (ZMod p)ˣ) : ZMod p) = 1 := (sub_eq_zero.mp h1).symm
  have ha_unit : (h.scale : (ZMod p)ˣ) = 1 := Units.ext ha_val
  have ha_hd : h.scale = 1 := Subtype.ext ha_unit
  have hh1 : h = 1 := by rw [hh_eq, ha_hd]; rfl
  simp [hh1]

/-- **Self-Normalizing Non-Normality (`N_G(H) = H`)**:
Whenever `H_d` contains a nontrivial multiplier `a ≠ 1` (`d ≥ 2`), `stabilizerSubgroup p H_d`
is equal to its own normalizer in `C_p ⋊ H_d` (hence non-normal and never subnormal). -/
theorem stabilizer_normalizer_eq_self [Fact p.Prime]
    (hnt : ∃ a : Hd, (a : (ZMod p)ˣ) ≠ 1) :
    Subgroup.normalizer (stabilizerSubgroup p Hd) = stabilizerSubgroup p Hd := by
  apply le_antisymm _ Subgroup.le_normalizer
  intro g hg
  by_contra hg_not
  obtain ⟨a, ha_ne⟩ := hnt
  have hmem : g * ⟨0, a⟩ * g⁻¹ ∈ stabilizerSubgroup p Hd :=
    (hg ⟨0, a⟩).mp rfl
  change (g * ⟨0, a⟩ * g⁻¹).trans = 0 at hmem
  rw [conj_stabilizer_trans] at hmem
  have h1 : (1 : ZMod p) - ((a : (ZMod p)ˣ) : ZMod p) = 0 :=
    (mul_eq_zero.mp hmem).resolve_right hg_not
  exact ha_ne (Units.ext (sub_eq_zero.mp h1).symm)

/-- **Mackey Tensor-Square Degree Identity**:
For `d ∣ (p - 1)` (`d > 0`), the rank-`p²` endomorphism `Ind_H^G(χ) ⊗ Ind_H^G(χ)∨` decomposes
into one trivial double-coset component of degree `p = [G : H] = [E : F]` together with
`(p - 1) / d` regular components each of degree `p * d = |G| = [L : F]`. -/
theorem mackey_degree_identity {p d : ℕ} (hp : 1 ≤ p) (hd_dvd : d ∣ p - 1) :
    p + ((p - 1) / d) * (p * d) = p ^ 2 := by
  have hmul : ((p - 1) / d) * d = p - 1 := Nat.div_mul_cancel hd_dvd
  calc p + ((p - 1) / d) * (p * d)
      = p + (((p - 1) / d) * d) * p := by ring
    _ = p + (p - 1) * p := by rw [hmul]
    _ = p * (1 + (p - 1)) := by ring
    _ = p ^ 2 := by
      have h1 : 1 + (p - 1) = p := by omega
      rw [h1, sq]

/-- **Uniform Relative Coboundary Order Across All Nontrivial `C_p`-Translations**:
For prime `p`, any commutative group `M`, any additive-to-multiplicative character
`λ : Multiplicative (ZMod p) →* M` (representing `χ_L|_{C_p}`), and any two nontrivial
shifts `u, v : (ZMod p)ˣ`, the dilated characters `z ↦ λ(u * z)` and `z ↦ λ(v * z)` have
identical group-theoretic order `orderOf`. -/
theorem coboundary_order_invariant {M : Type*} [CommGroup M] (p : ℕ)
    (lam : Multiplicative (ZMod p) →* M) (u v : (ZMod p)ˣ) :
    let dil (w : (ZMod p)ˣ) : Multiplicative (ZMod p) →* M :=
      { toFun := fun z => lam (Multiplicative.ofAdd ((w : ZMod p) * Multiplicative.toAdd z))
        map_one' := by simp
        map_mul' := fun z₁ z₂ => by
          rw [toAdd_mul, mul_add, ofAdd_add, map_mul] }
    orderOf (dil u) = orderOf (dil v) := by
  intro dil
  have hleft : ∀ x : ZMod p,
      ((v⁻¹ * u : (ZMod p)ˣ) : ZMod p) * (((u⁻¹ * v : (ZMod p)ˣ) : ZMod p) * x) = x := fun x => by
    have huv : ((v⁻¹ * u : (ZMod p)ˣ) : ZMod p) * ((u⁻¹ * v : (ZMod p)ˣ) : ZMod p) = 1 := by
      rw [← Units.val_mul]
      have hgrp : (v⁻¹ * u) * (u⁻¹ * v) = (1 : (ZMod p)ˣ) := by group
      rw [hgrp, Units.val_one]
    calc ((v⁻¹ * u : (ZMod p)ˣ) : ZMod p) * (((u⁻¹ * v : (ZMod p)ˣ) : ZMod p) * x)
        = (((v⁻¹ * u : (ZMod p)ˣ) : ZMod p) * ((u⁻¹ * v : (ZMod p)ˣ) : ZMod p)) * x := by ring
      _ = x := by rw [huv, one_mul]
  have hright : ∀ x : ZMod p,
      ((u⁻¹ * v : (ZMod p)ˣ) : ZMod p) * (((v⁻¹ * u : (ZMod p)ˣ) : ZMod p) * x) = x := fun x => by
    have huv : ((u⁻¹ * v : (ZMod p)ˣ) : ZMod p) * ((v⁻¹ * u : (ZMod p)ˣ) : ZMod p) = 1 := by
      rw [← Units.val_mul]
      have hgrp : (u⁻¹ * v) * (v⁻¹ * u) = (1 : (ZMod p)ˣ) := by group
      rw [hgrp, Units.val_one]
    calc ((u⁻¹ * v : (ZMod p)ˣ) : ZMod p) * (((v⁻¹ * u : (ZMod p)ˣ) : ZMod p) * x)
        = (((u⁻¹ * v : (ZMod p)ˣ) : ZMod p) * ((v⁻¹ * u : (ZMod p)ˣ) : ZMod p)) * x := by ring
      _ = x := by rw [huv, one_mul]
  let eAdd : ZMod p ≃+ ZMod p :=
    { toFun := fun x => ((u⁻¹ * v : (ZMod p)ˣ) : ZMod p) * x
      invFun := fun x => ((v⁻¹ * u : (ZMod p)ˣ) : ZMod p) * x
      left_inv := hleft
      right_inv := hright
      map_add' := fun x₁ x₂ => mul_add _ x₁ x₂ }
  let e : Multiplicative (ZMod p) ≃* Multiplicative (ZMod p) := AddEquiv.toMultiplicative eAdd
  let precompEquiv : (Multiplicative (ZMod p) →* M) ≃* (Multiplicative (ZMod p) →* M) :=
    { toFun := fun f => f.comp e.toMonoidHom
      invFun := fun f => f.comp e.symm.toMonoidHom
      left_inv := fun f => MonoidHom.ext fun z => by
        change f (e (e.symm z)) = f z
        exact congrArg f (e.apply_symm_apply z)
      right_inv := fun f => MonoidHom.ext fun z => by
        change f (e.symm (e z)) = f z
        exact congrArg f (e.symm_apply_apply z)
      map_mul' := fun _ _ => MonoidHom.ext fun _ => rfl }
  have hdil_eq : precompEquiv (dil u) = dil v := by
    refine MonoidHom.ext fun z => ?_
    let x : ZMod p := Multiplicative.toAdd z
    change lam (Multiplicative.ofAdd ((u : ZMod p) * (((u⁻¹ * v : (ZMod p)ˣ) : ZMod p) * x))) =
      lam (Multiplicative.ofAdd ((v : ZMod p) * x))
    congr 2
    have hu : (u : ZMod p) * ((u⁻¹ * v : (ZMod p)ˣ) : ZMod p) = (v : ZMod p) := by
      rw [← Units.val_mul]
      have hgrp : u * (u⁻¹ * v) = v := by group
      rw [hgrp]
    calc (u : ZMod p) * (((u⁻¹ * v : (ZMod p)ˣ) : ZMod p) * x)
        = ((u : ZMod p) * ((u⁻¹ * v : (ZMod p)ˣ) : ZMod p)) * x := by ring
      _ = (v : ZMod p) * x := by rw [hu]
  rw [← hdil_eq]
  exact (orderOf_injective precompEquiv.toMonoidHom precompEquiv.injective (dil u)).symm

end AffineMetacyclic
/-! ## Part II: Unconditional Critical-Half-Plane Nonvanishing of Hecke and Mackey `L`-Functions -/

section CriticalHalfPlaneHecke

open NumberField
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

attribute [local instance] Thesis.assemblyStepLTheory

/-- **Trivial Hecke `L`-Function Nonvanishing on `Re(s) > 1/2 \ {1}`**:
For every number field `K`, every finite set of places `S`, and every `s ∈ ℂ` with
`1 / 2 < s.re` and `s ≠ 1`, `(1 : CFT.Hecke K).L S` is analytic and nonzero at `s`. -/
theorem trivialHeckeL_analytic_and_ne_zero_of_re_gt_half (K : Type) [Field K] [NumberField K]
    (S : Finset (FinPlace K)) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    AnalyticAt ℂ ((1 : Hecke K).L S) s ∧ (1 : Hecke K).L S s ≠ 0 := by
  refine ⟨(1 : Hecke K).L_analyticAt S (fun _ => hs1), ?_⟩
  have hempty : (1 : Hecke K).L ∅ s ≠ 0 := by
    rcases lt_or_ge s.re 1 with hlt | hge
    · obtain ⟨g, hdiff, hg1, heqOn, hcrit⟩ := dedekindZeta_criticalLine K
      have hg : IsContinuation K g := ⟨hdiff, hg1, heqOn⟩
      intro hzero
      rw [← hg.meromorphicZeta_eq_L, meromorphicZeta_zero_iff hs1] at hzero
      have hre := hcrit s (by linarith) hlt hzero
      linarith
    · have hres := Primes.hecke_residue (1 : Hecke K) (s := s) hge
      simp only [hs1, false_and, ↓reduceIte, neg_eq_zero, Int.cast_eq_zero] at hres
      have h2_ne : (1 : Hecke K).L ∅ 2 ≠ 0 :=
        (1 : Hecke K).L_ne_zero ∅ (by norm_num)
      have h2_ord : meromorphicOrderAt ((1 : Hecke K).L ∅) 2 = 0 :=
        ((1 : Hecke K).L_meromorphicNFAt ∅ 2).meromorphicOrderAt_eq_zero_iff.mpr h2_ne
      have hne_top : meromorphicOrderAt ((1 : Hecke K).L ∅) s ≠ ⊤ :=
        ((1 : Hecke K).L_meromorphicOn ∅).meromorphicOrderAt_ne_top_of_isPreconnected
          isPreconnected_univ (Set.mem_univ 2) (Set.mem_univ s) (by simp [h2_ord])
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne_top
      have hn0 : n = 0 := by simpa [← hn] using hres
      have hord0 : meromorphicOrderAt ((1 : Hecke K).L ∅) s = 0 := by
        rw [← hn, hn0]; rfl
      exact ((1 : Hecke K).L_meromorphicNFAt ∅ s).meromorphicOrderAt_eq_zero_iff.mp hord0
  rw [(1 : Hecke K).L_excision S s]
  refine mul_ne_zero hempty (Finset.prod_ne_zero_iff.mpr fun v _ => ?_)
  exact (1 : Hecke K).eulerDen_ne_zero v (by linarith)

private lemma trivialHeckeL_ord_re_gt_half (K : IntermediateField ℚ ℂ) [NumberField K]
    {s : ℂ} (hs : 1 / 2 < s.re) :
    let _ := classFieldTheory
    let _ : Artin.ComplexTheory := Artin.Euler.theory
    ((1 : GalChar K).toArtin).ordL ∅ s = if s = 1 then -1 else 0 := by
  let _ := classFieldTheory
  let _ : Artin.ComplexTheory := Artin.Euler.theory
  have hchar : ((1 : GalChar K).toArtin).complexL ∅ = (1 : Hecke K).L ∅ :=
    Artin.Euler.complex_char ∅ Match.one
  by_cases hs1 : s = 1
  · subst hs1
    simp only [↓reduceIte, Artin.ordL, hchar, Hecke.L_order_one, ↓reduceIte]
    rfl
  · simp only [hs1, ↓reduceIte]
    apply (((1 : GalChar K).toArtin).complexL_val_ne_iff ∅ s).mp
    rw [hchar]
    exact (trivialHeckeL_analytic_and_ne_zero_of_re_gt_half K ∅ hs hs1).2

/-- **Unconditional Critical-Half-Plane Nonvanishing of Every Nontrivial Finite-Order Hecke
`L`-Function (`Re(s) > 1/2`, including `s = 1`)**:
For every number field `K : IntermediateField ℚ ℂ`, every finite set of places `S`, every
nontrivial finite-order Hecke character `ψ : CFT.Hecke K` (`ψ ≠ 1`), and every `s ∈ ℂ` with
`1 / 2 < s.re`, `ψ.L S` is analytic and nonzero at `s`. -/
theorem nontrivialHeckeL_analytic_and_ne_zero_of_re_gt_half
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (S : Finset (FinPlace K)) (ψ : Hecke K) (hψ : ψ ≠ 1)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    AnalyticAt ℂ (ψ.L S) s ∧ ψ.L S s ≠ 0 := by
  let _ := classFieldTheory
  let _ : Artin.ComplexTheory := Artin.Euler.theory
  refine ⟨ψ.L_analyticAt S (fun h1 => absurd h1 hψ), ?_⟩
  have hempty : ψ.L ∅ s ≠ 0 := by
    obtain ⟨χ, hmatch⟩ := Existence.exists_match ψ
    have hχ_ne : χ ≠ 1 := fun h1 => hψ ((h1 ▸ hmatch).unique_right Match.one)
    have hm_gt_one : 1 < orderOf χ := by
      have hpos : 0 < orderOf χ := χ.orderOf_pos
      have hne1 : orderOf χ ≠ 1 := fun ho => hχ_ne (orderOf_eq_one_iff.mp ho)
      omega
    let m := orderOf χ
    let χ_fam : Fin m → GalChar K := fun i => χ ^ (i : ℕ)
    have hbc : ∀ i : Fin m, (χ_fam i).baseChange χ.le_H = (1 : GalChar χ.H) := by
      intro i
      refine DFunLike.ext _ _ fun g => ?_
      exact (χ.GKrel_H.le.trans (χ.ker_le_pow i.1))
        (show Subgroup.inclusion (GK_antitone χ.le_H) g ∈ GKrel K χ.H from g.prop)
    have hinj : Function.Injective χ_fam := by
      intro i j hij
      exact Fin.ext (pow_injOn_Iio_orderOf i.2 j.2 hij)
    have hcard : (let _ := incAlg χ.le_H; Fintype.card (Fin m) = Module.finrank K χ.H) := by
      dsimp
      rw [Fintype.card_fin, χ.finrank_H]
    have hsum_char :
        (((1 : GalChar χ.H).toArtin).ind χ.le_H).character =
          ∑ i : Fin m, ((χ_fam i).toArtin).character := by
      simpa only [Char.toArtin_character] using
        Artin.character_ind_sum χ.le_H χ_fam (1 : GalChar χ.H) hbc hinj hcard
    have hord_sum :
        (((1 : GalChar χ.H).toArtin).ind χ.le_H).ordL ∅ s =
          ∑ i : Fin m, ((χ_fam i).toArtin).ordL ∅ s :=
      (Artin.isAdditive_ordL (K := K) ∅ s).all.of_sum Finset.univ
        (fun i : Fin m => (χ_fam i).toArtin) trivial (by simpa using hsum_char)
    have hover_empty : overPlaces (inc χ.le_H) (∅ : Finset (FinPlace K)) = ∅ := by
      ext w
      simp [mem_overPlaces]
    have hlhs : (((1 : GalChar χ.H).toArtin).ind χ.le_H).ordL ∅ s =
        if s = 1 then -1 else 0 := by
      rw [Artin.ordL_ind, hover_empty]
      exact trivialHeckeL_ord_re_gt_half χ.H hs
    let i0 : Fin m := ⟨0, χ.orderOf_pos⟩
    let i1 : Fin m := ⟨1, hm_gt_one⟩
    have hi0_ord : ((χ_fam i0).toArtin).ordL ∅ s = if s = 1 then -1 else 0 := by
      have h0 : χ_fam i0 = 1 := pow_zero χ
      rw [h0]
      exact trivialHeckeL_ord_re_gt_half K hs
    have hrest_nonneg : ∀ i ∈ Finset.univ.erase i0,
        0 ≤ ((χ_fam i).toArtin).ordL ∅ s := by
      intro i hi
      have hi_ne0 : (i : ℕ) ≠ 0 := fun h0 =>
        (Finset.ne_of_mem_erase hi) (Fin.ext h0)
      have hχi_ne1 : χ_fam i ≠ 1 := fun h1 =>
        hi_ne0 (pow_injOn_Iio_orderOf i.2 χ.orderOf_pos (h1.trans (pow_zero χ).symm))
      have hψi_ne1 : ψ ^ (i : ℕ) ≠ 1 := fun h1 => by
        have hmp : Match (χ_fam i) (1 : Hecke K) := h1 ▸ (hmatch.pow i.1)
        exact hχi_ne1 (hmp.unique_left Match.one)
      have hchar_i : ((χ_fam i).toArtin).complexL ∅ = (ψ ^ (i : ℕ)).L ∅ :=
        Artin.Euler.complex_char ∅ (hmatch.pow i.1)
      have hana_i : AnalyticAt ℂ ((ψ ^ (i : ℕ)).L ∅) s :=
        (ψ ^ (i : ℕ)).L_analyticAt ∅ (fun h1 => absurd h1 hψi_ne1)
      have hnn : (0 : WithTop ℤ) ≤ meromorphicOrderAt (((χ_fam i).toArtin).complexL ∅) s := by
        rw [hchar_i]
        exact hana_i.meromorphicOrderAt_nonneg
      rw [Artin.ordL_eq] at hnn
      exact WithTop.coe_le_coe.mp hnn
    have hsplit_sum :
        ∑ i : Fin m, ((χ_fam i).toArtin).ordL ∅ s =
          ((χ_fam i0).toArtin).ordL ∅ s +
            ∑ i ∈ Finset.univ.erase i0, ((χ_fam i).toArtin).ordL ∅ s := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    rw [hlhs, hsplit_sum, hi0_ord] at hord_sum
    have herase_zero :
        ∑ i ∈ Finset.univ.erase i0, ((χ_fam i).toArtin).ordL ∅ s = 0 := by
      linarith
    have hi1_mem : i1 ∈ Finset.univ.erase i0 := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i1⟩
      intro h10
      exact Nat.one_ne_zero (congrArg Fin.val h10)
    have hi1_ord0 : ((χ_fam i1).toArtin).ordL ∅ s = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hrest_nonneg).mp herase_zero i1 hi1_mem
    have hχ1 : χ_fam i1 = χ := pow_one χ
    rw [hχ1] at hi1_ord0
    have hcompl_ne : (χ.toArtin).complexL ∅ s ≠ 0 :=
      ((χ.toArtin).complexL_val_ne_iff ∅ s).mpr hi1_ord0
    rwa [Artin.Euler.complex_char ∅ hmatch] at hcompl_ne
  rw [ψ.L_excision S s]
  refine mul_ne_zero hempty (Finset.prod_ne_zero_iff.mpr fun v _ => ?_)
  exact ψ.eulerDen_ne_zero v (by linarith)

/-- **Mackey Endomorphism `L`-Product Regularity and Nonvanishing on `Re(s) > 1/2`**:
For any number fields `E, L : IntermediateField ℚ ℂ`, finite sets of places `S_E` and `S_L`,
and family `ψ : ι → CFT.Hecke L` of nontrivial finite-order Hecke characters (`∀ k, ψ k ≠ 1`),
the Mackey endomorphism `L`-function
`L_Mackey(s) = (1 : CFT.Hecke E).L S_E s * ∏ k, (ψ k).L S_L s`
has a simple pole (`meromorphicOrderAt = -1`) at `s = 1`, and is analytic and nonzero at every
`s ∈ ℂ` with `1 / 2 < s.re` and `s ≠ 1`. -/
theorem mackeyEndomorphism_L_analytic_and_ne_zero_of_re_gt_half
    (E L : IntermediateField ℚ ℂ) [NumberField E] [NumberField L]
    (SE : Finset (FinPlace E)) (SL : Finset (FinPlace L))
    {ι : Type*} [Fintype ι] (ψ : ι → Hecke L) (hψ : ∀ k, ψ k ≠ 1) :
    let LMackey : ℂ → ℂ := fun s => (1 : Hecke E).L SE s * ∏ k : ι, (ψ k).L SL s
    meromorphicOrderAt LMackey 1 = ((-1 : ℤ) : WithTop ℤ) ∧
      ∀ {s : ℂ}, 1 / 2 < s.re → s ≠ 1 → AnalyticAt ℂ LMackey s ∧ LMackey s ≠ 0 := by
  intro LMackey
  constructor
  · have hprod_ana1 : AnalyticAt ℂ (fun s => ∏ k : ι, (ψ k).L SL s) 1 := by
      have hfn : (fun s => ∏ k : ι, (ψ k).L SL s) = ∏ k : ι, (ψ k).L SL := by
        ext s; simp
      rw [hfn]
      exact Finset.prod_induction _ (fun f => AnalyticAt ℂ f 1)
        (fun _ _ hf hg => hf.mul hg) analyticAt_const
        (fun k _ => (nontrivialHeckeL_analytic_and_ne_zero_of_re_gt_half L SL (ψ k) (hψ k)
          (by norm_num)).1)
    have hprod_ne1 : (∏ k : ι, (ψ k).L SL 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ =>
        (nontrivialHeckeL_analytic_and_ne_zero_of_re_gt_half L SL (ψ k) (hψ k) (by norm_num)).2
    have hprod_ord1 : meromorphicOrderAt (fun s => ∏ k : ι, (ψ k).L SL s) 1 = 0 :=
      hprod_ana1.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hprod_ne1
    have hlm_eq : LMackey = ((1 : Hecke E).L SE) * (fun s => ∏ k : ι, (ψ k).L SL s) := by
      ext s; rfl
    have h1_ord : meromorphicOrderAt ((1 : Hecke E).L SE) 1 = ((-1 : ℤ) : WithTop ℤ) := by
      simpa using (1 : Hecke E).L_order_one SE
    rw [hlm_eq, meromorphicOrderAt_mul ((1 : Hecke E).L_meromorphicAt SE 1)
      hprod_ana1.meromorphicAt, h1_ord, hprod_ord1, add_zero]
  · intro s hs hs1
    have htriv := trivialHeckeL_analytic_and_ne_zero_of_re_gt_half E SE hs hs1
    have hprod_ana : AnalyticAt ℂ (fun z => ∏ k : ι, (ψ k).L SL z) s := by
      have hfn : (fun z => ∏ k : ι, (ψ k).L SL z) = ∏ k : ι, (ψ k).L SL := by
        ext z; simp
      rw [hfn]
      exact Finset.prod_induction _ (fun f => AnalyticAt ℂ f s)
        (fun _ _ hf hg => hf.mul hg) analyticAt_const
        (fun k _ => (nontrivialHeckeL_analytic_and_ne_zero_of_re_gt_half L SL (ψ k) (hψ k) hs).1)
    have hprod_ne : (∏ k : ι, (ψ k).L SL s) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ =>
        (nontrivialHeckeL_analytic_and_ne_zero_of_re_gt_half L SL (ψ k) (hψ k) hs).2
    exact ⟨htriv.1.mul hprod_ana, mul_ne_zero htriv.2 hprod_ne⟩

end CriticalHalfPlaneHecke

end

end TruthMines.NonNormalPrimeAutomorphicInduction
