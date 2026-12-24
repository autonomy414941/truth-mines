/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.CompactOpenHecke
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.NumberTheory.HeckeRing.Defs

/-!
# The compact-open Hecke algebra from the genuine coset representation

Finite support on the true quotient realizes convolution without a choice
of Haar normalization beyond assigning the subgroup volume one.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.CompactOpenHecke

open TruthMines.Core.NumberTheory.Automorphic
open scoped BigOperators

noncomputable section

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]

abbrev cosetRepresentation (R : Type*) [CommRing R] (H : Subgroup G) :=
  Representation.ofMulAction R G (G ⧸ H)

def cyclicDelta (R : Type*) [CommRing R] (H : Subgroup G) : MonoidAlgebra R (G ⧸ H) :=
  MonoidAlgebra.single (QuotientGroup.mk (s := H) (1 : G)) 1

private theorem out_smul_identity (H : Subgroup G) (c : G ⧸ H) :
    Quotient.out c • QuotientGroup.mk (s := H) (1 : G) = c := by
  change QuotientGroup.mk (Quotient.out c * 1) = c
  rw [mul_one]
  exact Quotient.out_eq c

theorem cyclicDelta_invariant (H : Subgroup G) :
    cyclicDelta R H ∈ Representation.invariants ((cosetRepresentation R H).comp H.subtype) := by
  intro k
  have hk : k.val • QuotientGroup.mk (s := H) (1 : G) = QuotientGroup.mk 1 := by
    change QuotientGroup.mk (k.val * 1) = QuotientGroup.mk 1
    exact QuotientGroup.eq.mpr (by simp [k.property])
  change cosetRepresentation R H k.val (MonoidAlgebra.single (QuotientGroup.mk 1) 1) = _
  rw [Representation.ofMulAction_single,hk]
  rfl

private def orbitLinear (H : Subgroup G) (ρ : Representation R G V)
    (w : Representation.invariants (ρ.comp H.subtype)) : MonoidAlgebra R (G ⧸ H) →ₗ[R] V :=
  (Finsupp.linearCombination R (fun (c : G ⧸ H) => ρ (Quotient.out c) w.val)).comp
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

private theorem orbitLinear_single (H : Subgroup G) (ρ : Representation R G V)
    (w : Representation.invariants (ρ.comp H.subtype)) (c : G ⧸ H) (b : R) :
    orbitLinear H ρ w (MonoidAlgebra.single c b) = b • ρ (Quotient.out c) w.val := by
  change Finsupp.linearCombination R (fun (e : G ⧸ H) => ρ (Quotient.out e) w.val)
    (MonoidAlgebra.single c b).coeff = _
  rw [MonoidAlgebra.coeff_single,Finsupp.linearCombination_single]

@[no_expose]
def orbitIntertwiner (H : Subgroup G) (ρ : Representation R G V)
    (w : Representation.invariants (ρ.comp H.subtype)) :
    Representation.IntertwiningMap (cosetRepresentation R H) ρ where
  toLinearMap := orbitLinear H ρ w
  isIntertwining' g := by
    apply MonoidAlgebra.lhom_ext'
    intro c
    apply LinearMap.ext
    intro b
    change orbitLinear H ρ w (cosetRepresentation R H g (MonoidAlgebra.single c b)) =
      ρ g (orbitLinear H ρ w (MonoidAlgebra.single c b))
    rw [Representation.ofMulAction_single,orbitLinear_single,orbitLinear_single,map_smul]
    apply congrArg (b • ·)
    rw [← Module.End.mul_apply, ← map_mul]
    apply subgroupAction_eq_of_coset_eq
    have hc : QuotientGroup.mk (Quotient.out c) = c := Quotient.out_eq c
    calc
      QuotientGroup.mk (Quotient.out (g • c)) = g • c := Quotient.out_eq _
      _ = QuotientGroup.mk (g * Quotient.out c) := by
        change g • c = g • (QuotientGroup.mk (Quotient.out c) : G ⧸ H)
        rw [hc]

def evaluateIntertwiner (H : Subgroup G) (ρ : Representation R G V)
    (φ : Representation.IntertwiningMap (cosetRepresentation R H) ρ) :
    Representation.invariants (ρ.comp H.subtype) :=
  ⟨φ (cyclicDelta R H),fun k => by
    change ρ k.val (φ (cyclicDelta R H)) = φ (cyclicDelta R H)
    rw [← φ.isIntertwining]
    exact congrArg (fun x => φ x) (cyclicDelta_invariant (R := R) H k)⟩

@[simp] theorem evaluate_orbit (H : Subgroup G) (ρ : Representation R G V)
    (w : Representation.invariants (ρ.comp H.subtype)) :
    evaluateIntertwiner H ρ (orbitIntertwiner H ρ w) = w := by
  apply Subtype.ext
  change orbitLinear H ρ w (MonoidAlgebra.single (QuotientGroup.mk 1) 1) = _
  rw [orbitLinear_single,one_smul]
  have h : ρ (Quotient.out (QuotientGroup.mk (s := H) (1 : G))) w.val = ρ (1 : G) w.val :=
    subgroupAction_eq_of_coset_eq H ρ w (Quotient.out_eq _)
  simpa using h

@[simp] theorem orbit_evaluate (H : Subgroup G) (ρ : Representation R G V)
    (φ : Representation.IntertwiningMap (cosetRepresentation R H) ρ) :
    orbitIntertwiner H ρ (evaluateIntertwiner H ρ φ) = φ := by
  apply Representation.IntertwiningMap.ext
  apply MonoidAlgebra.lhom_ext'
  intro c
  apply LinearMap.ext
  intro b
  change orbitLinear H ρ (evaluateIntertwiner H ρ φ) (MonoidAlgebra.single c b) =
    φ (MonoidAlgebra.single c b)
  rw [orbitLinear_single]
  change b • ρ (Quotient.out c) (φ (cyclicDelta R H)) = _
  rw [← φ.isIntertwining, ← map_smul]
  congr 1
  rw [show cosetRepresentation R H (Quotient.out c) (cyclicDelta R H) =
    MonoidAlgebra.single c 1 by
      rw [cyclicDelta,Representation.ofMulAction_single,out_smul_identity]]
  simp

theorem trueDoubleCoset_delta (H : Subgroup G) (a : G)
    (hF : (doubleCosetSupport H a).Finite) :
    (doubleCosetOperator H a hF (cosetRepresentation R H)
      ⟨cyclicDelta R H,cyclicDelta_invariant H⟩).val =
    ∑ c ∈ hF.toFinset, (MonoidAlgebra.single c 1 : MonoidAlgebra R (G ⧸ H)) := by
  classical
  change (∑ c ∈ hF.toFinset, cosetRepresentation R H (Quotient.out c) (cyclicDelta R H)) = _
  exact Finset.sum_congr rfl (fun c _ => by
    rw [cyclicDelta,Representation.ofMulAction_single,out_smul_identity])

/-- Frobenius reciprocity for the genuine finite-support coset module. -/
def evaluateEquiv (H : Subgroup G) (ρ : Representation R G V) :
    Representation.IntertwiningMap (cosetRepresentation R H) ρ ≃ₗ[R]
      Representation.invariants (ρ.comp H.subtype) where
  toFun := evaluateIntertwiner H ρ
  invFun := orbitIntertwiner H ρ
  left_inv := orbit_evaluate H ρ
  right_inv := evaluate_orbit H ρ
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- The opposite convention makes the represented convolution act on the left. -/
abbrev NativeHecke (R : Type*) [CommRing R] (H : Subgroup G) :=
  (Representation.IntertwiningMap (cosetRepresentation R H) (cosetRepresentation R H))ᵐᵒᵖ

private def precompose (H : Subgroup G) (ρ : Representation R G V) (t : NativeHecke R H) :
    Representation.IntertwiningMap (cosetRepresentation R H) ρ →ₗ[R]
      Representation.IntertwiningMap (cosetRepresentation R H) ρ where
  toFun f := f.comp t.unop
  map_add' a b := Representation.IntertwiningMap.add_comp (cosetRepresentation R H)
    (cosetRepresentation R H) ρ a b t.unop
  map_smul' a f := Representation.IntertwiningMap.smul_comp (cosetRepresentation R H)
    (cosetRepresentation R H) ρ a f t.unop

private def fixedLinearAction (H : Subgroup G) (ρ : Representation R G V) (t : NativeHecke R H) :
    Module.End R (Representation.invariants (ρ.comp H.subtype)) :=
  (evaluateEquiv H ρ).toLinearMap.comp
    ((precompose H ρ t).comp (evaluateEquiv H ρ).symm.toLinearMap)

@[no_expose]
def fixedAction (H : Subgroup G) (ρ : Representation R G V) :
    NativeHecke R H →ₐ[R] Module.End R (Representation.invariants (ρ.comp H.subtype)) where
  toFun := fixedLinearAction H ρ
  map_one' := by
    apply LinearMap.ext
    intro w
    exact evaluate_orbit H ρ w
  map_mul' s t := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change orbitIntertwiner H ρ w (t.unop (s.unop (cyclicDelta R H))) =
      orbitIntertwiner H ρ (evaluateIntertwiner H ρ
        ((orbitIntertwiner H ρ w).comp t.unop)) (s.unop (cyclicDelta R H))
    rw [orbit_evaluate]
    rfl
  map_zero' := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change orbitIntertwiner H ρ w (0 : MonoidAlgebra R (G ⧸ H)) = _
    exact map_zero _
  map_add' s t := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change orbitIntertwiner H ρ w (s.unop (cyclicDelta R H) + t.unop (cyclicDelta R H)) = _
    exact map_add _ _ _
  commutes' b := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change orbitIntertwiner H ρ w (b • cyclicDelta R H) = b • w.val
    rw [map_smul]
    exact congrArg (fun u : Representation.invariants (ρ.comp H.subtype) => b • u.val)
      (evaluate_orbit H ρ w)

def trueDoubleCoset (R : Type*) [CommRing R] (H : Subgroup G) (a : G)
    (hF : (doubleCosetSupport H a).Finite) : NativeHecke R H :=
  MulOpposite.op (orbitIntertwiner H (cosetRepresentation R H)
    (doubleCosetOperator H a hF (cosetRepresentation R H)
      ⟨cyclicDelta R H,cyclicDelta_invariant H⟩))

theorem trueDoubleCoset_acts (H : Subgroup G) (a : G) (hF : (doubleCosetSupport H a).Finite)
    (ρ : Representation R G V) (w : Representation.invariants (ρ.comp H.subtype)) :
    fixedAction H ρ (trueDoubleCoset R H a hF) w = doubleCosetOperator H a hF ρ w := by
  classical
  apply Subtype.ext
  let B := doubleCosetOperator H a hF (cosetRepresentation R H)
    ⟨cyclicDelta R H,cyclicDelta_invariant H⟩
  change orbitIntertwiner H ρ w
    (evaluateIntertwiner H (cosetRepresentation R H)
      (orbitIntertwiner H (cosetRepresentation R H) B)).val = _
  rw [evaluate_orbit H (cosetRepresentation R H) B]
  change orbitIntertwiner H ρ w (doubleCosetOperator H a hF (cosetRepresentation R H)
    ⟨cyclicDelta R H,cyclicDelta_invariant H⟩).val = _
  rw [trueDoubleCoset_delta, map_sum]
  exact Finset.sum_congr rfl (fun c _ => by
    change orbitLinear H ρ w (MonoidAlgebra.single c 1) = ρ (Quotient.out c) w.val
    rw [orbitLinear_single,one_smul])

/-- Interpret a Hecke operator as a finitely supported bi-invariant function. -/
def symbol (H : Subgroup G) (t : NativeHecke R H) :
    Representation.invariants ((cosetRepresentation R H).comp H.subtype) :=
  evaluateIntertwiner H (cosetRepresentation R H) t.unop

theorem symbol_injective (H : Subgroup G) : Function.Injective (symbol (R := R) H) :=
  fun _ _ h => MulOpposite.unop_injective ((evaluateEquiv H _).injective h)

theorem symbol_surjective (H : Subgroup G) : Function.Surjective (symbol (R := R) H) :=
  fun f => ⟨MulOpposite.op (orbitIntertwiner H _ f),evaluate_orbit H _ f⟩

theorem regular_coeff (H : Subgroup G) (g : G) (u : MonoidAlgebra R (G ⧸ H)) (d : G ⧸ H) :
    (cosetRepresentation R H g u).coeff d = u.coeff (g⁻¹ • d) := by
  change (Finsupp.mapDomain (g • ·) u.coeff) d = _
  exact Finsupp.mapDomain_equiv_apply (f := MulAction.toPerm g) _ _

private theorem orbit_apply_sum (H : Subgroup G) (ρ : Representation R G V)
    (w : Representation.invariants (ρ.comp H.subtype)) (u : MonoidAlgebra R (G ⧸ H)) :
    orbitIntertwiner H ρ w u = ∑ c ∈ u.coeff.support, u.coeff c • ρ (Quotient.out c) w.val :=
  rfl

/-- The represented action is the sum of genuine translates weighted by its coset symbol. -/
theorem fixedAction_apply_symbol (H : Subgroup G) (ρ : Representation R G V)
    (t : NativeHecke R H) (w : Representation.invariants (ρ.comp H.subtype)) :
    (fixedAction H ρ t w).val =
      ∑ c ∈ (symbol H t).val.coeff.support, (symbol H t).val.coeff c • ρ (Quotient.out c) w.val := by
  change orbitIntertwiner H ρ w (symbol H t).val = _
  exact orbit_apply_sum H ρ w (symbol H t).val

theorem symbol_mul_coeff (H : Subgroup G) (s t : NativeHecke R H) (d : G ⧸ H) :
    (symbol H (s*t)).val.coeff d =
      ∑ c ∈ (symbol H s).val.coeff.support,
        (symbol H s).val.coeff c * (symbol H t).val.coeff ((Quotient.out c)⁻¹ • d) := by
  let a := (symbol H s).val
  have ht : t.unop = orbitIntertwiner H (cosetRepresentation R H) (symbol H t) :=
    (orbit_evaluate H (cosetRepresentation R H) t.unop).symm
  calc
    _ = (t.unop a).coeff d := rfl
    _ = (orbitIntertwiner H (cosetRepresentation R H) (symbol H t) a).coeff d :=
      congrArg (fun f : Representation.IntertwiningMap (cosetRepresentation R H)
        (cosetRepresentation R H) => (f a).coeff d) ht
    _ = _ := by
      rw [orbit_apply_sum,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl (fun c _ => by
        rw [MonoidAlgebra.coeff_smul_apply,regular_coeff,smul_eq_mul])

theorem invariant_coeff_smul (H : Subgroup G)
    (u : Representation.invariants ((cosetRepresentation R H).comp H.subtype))
    (k : H) (d : G ⧸ H) : u.val.coeff (k.val • d) = u.val.coeff d := by
  have e := congrArg (fun f : MonoidAlgebra R (G ⧸ H) => f.coeff (k.val • d)) (u.property k)
  change (cosetRepresentation R H k.val u.val).coeff (k.val • d) = _ at e
  rw [regular_coeff,inv_smul_smul] at e
  exact e.symm

open scoped Classical in
theorem symbol_doubleCoset_coeff (H : Subgroup G) (a : G)
    (hF : (doubleCosetSupport H a).Finite) (c : G ⧸ H) :
    (symbol H (trueDoubleCoset R H a hF)).val.coeff c =
      if c ∈ doubleCosetSupport H a then 1 else 0 := by
  classical
  change (evaluateIntertwiner H (cosetRepresentation R H)
    (orbitIntertwiner H (cosetRepresentation R H)
      (doubleCosetOperator H a hF (cosetRepresentation R H)
        ⟨cyclicDelta R H,cyclicDelta_invariant H⟩))).val.coeff c = _
  rw [evaluate_orbit,trueDoubleCoset_delta,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

private theorem invariant_coeff_shift_of_coset_eq (H : Subgroup G)
    (u : Representation.invariants ((cosetRepresentation R H).comp H.subtype))
    {a b : G} (h : QuotientGroup.mk (s := H) a = QuotientGroup.mk b) (d : G ⧸ H) :
    u.val.coeff (a⁻¹ • d) = u.val.coeff (b⁻¹ • d) := by
  let k : H := ⟨a⁻¹*b,QuotientGroup.eq.mp h⟩
  have hb : b = a * k.val := by
    change b = a * (a⁻¹ * b)
    group
  rw [hb,mul_inv_rev,mul_smul]
  exact (invariant_coeff_smul H u k⁻¹ _).symm

private def switchedCoset (H : Subgroup G) (σ : G ≃* G) (z : G) (c : G ⧸ H) : G ⧸ H :=
  QuotientGroup.mk (z * σ (Quotient.out c))

private theorem switchedCoset_mk (H : Subgroup G) (σ : G ≃* G)
    (hH : ∀ x ∈ H, σ x ∈ H) (z a : G) :
    switchedCoset H σ z (QuotientGroup.mk a) = QuotientGroup.mk (z * σ a) := by
  have ha : (Quotient.out (QuotientGroup.mk (s := H) a))⁻¹ * a ∈ H :=
    QuotientGroup.eq.mp (Quotient.out_eq _)
  have hs : (σ (Quotient.out (QuotientGroup.mk (s := H) a)))⁻¹ * σ a ∈ H := by
    rw [← map_inv, ← map_mul]
    exact hH _ ha
  change z • (QuotientGroup.mk (σ (Quotient.out (QuotientGroup.mk (s := H) a))) : G ⧸ H) =
    z • QuotientGroup.mk (σ a)
  exact congrArg (z • ·) (QuotientGroup.eq.mpr hs)

private theorem switchedCoset_switch (H : Subgroup G) (σ : G ≃* G)
    (hσ : Function.Involutive σ) (hH : ∀ x ∈ H, σ x ∈ H) (z : G) (c : G ⧸ H) :
    switchedCoset H σ (σ z)⁻¹ (switchedCoset H σ z c) = c := by
  refine Quotient.inductionOn' c (fun x => ?_)
  change switchedCoset H σ (σ z)⁻¹ (switchedCoset H σ z (QuotientGroup.mk x)) =
    QuotientGroup.mk x
  rw [switchedCoset_mk H σ hH,switchedCoset_mk H σ hH,map_mul,hσ x,← mul_assoc,
    inv_mul_cancel,one_mul]

private theorem switchedCoset_coeff_left (H : Subgroup G) (σ : G ≃* G)
    (hσ : Function.Involutive σ)
    (u : Representation.invariants ((cosetRepresentation R H).comp H.subtype))
    (h : ∀ x : G, u.val.coeff (QuotientGroup.mk ((σ x)⁻¹)) =
      u.val.coeff (QuotientGroup.mk x)) (z : G) (c : G ⧸ H) :
    u.val.coeff (switchedCoset H σ z c) =
      u.val.coeff ((Quotient.out c)⁻¹ • (QuotientGroup.mk (s := H) (σ z)⁻¹)) := by
  change u.val.coeff (QuotientGroup.mk (z * σ (Quotient.out c))) =
    u.val.coeff (QuotientGroup.mk ((Quotient.out c)⁻¹ * (σ z)⁻¹))
  rw [← h ((Quotient.out c)⁻¹ * (σ z)⁻¹),map_mul,map_inv,map_inv,hσ z,mul_inv_rev,
    inv_inv,inv_inv]

private theorem switchedCoset_coeff_right (H : Subgroup G) (σ : G ≃* G)
    (u : Representation.invariants ((cosetRepresentation R H).comp H.subtype))
    (h : ∀ x : G, u.val.coeff (QuotientGroup.mk ((σ x)⁻¹)) =
      u.val.coeff (QuotientGroup.mk x)) (z : G) (c : G ⧸ H) :
    u.val.coeff ((Quotient.out (switchedCoset H σ z c))⁻¹ • QuotientGroup.mk z) =
      u.val.coeff c := by
  have he : QuotientGroup.mk (Quotient.out (switchedCoset H σ z c)) =
      QuotientGroup.mk (s := H) (z * σ (Quotient.out c)) := Quotient.out_eq _
  rw [invariant_coeff_shift_of_coset_eq H u he]
  change u.val.coeff (QuotientGroup.mk ((z * σ (Quotient.out c))⁻¹ * z)) = _
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one,h]
  exact congrArg (fun d => u.val.coeff d) (Quotient.out_eq c)

open scoped Classical in
private theorem coefficient_sum_filter (H : Subgroup G) (f g : (G ⧸ H) →₀ R) (d : G ⧸ H) :
    (∑ c ∈ f.support, f c * g ((Quotient.out c)⁻¹ • d)) =
      ∑ c ∈ f.support.filter (fun c => g ((Quotient.out c)⁻¹ • d) ≠ 0),
        f c * g ((Quotient.out c)⁻¹ • d) := by
  classical
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) (fun c hc hn => ?_)
  have hzero : g ((Quotient.out c)⁻¹ • d) = 0 := by
    by_contra hne
    exact hn (Finset.mem_filter.mpr ⟨hc,hne⟩)
  simp [hzero]

/-- Gelfand's finite-coset argument: transpose fixes double cosets for split GL. -/
theorem commutative_of_coefficient_involution (H : Subgroup G) (σ : G ≃* G)
    (hσ : Function.Involutive σ) (hH : ∀ x ∈ H, σ x ∈ H)
    (hcoeff : ∀ (u : Representation.invariants ((cosetRepresentation R H).comp H.subtype))
      (x : G), u.val.coeff (QuotientGroup.mk ((σ x)⁻¹)) = u.val.coeff (QuotientGroup.mk x))
    (s t : NativeHecke R H) : s*t = t*s := by
  classical
  have hswap (z : G) :
      (symbol H (s*t)).val.coeff (QuotientGroup.mk ((σ z)⁻¹)) =
        (symbol H (t*s)).val.coeff (QuotientGroup.mk z) := by
    rw [symbol_mul_coeff,symbol_mul_coeff,
      coefficient_sum_filter H (symbol H s).val.coeff (symbol H t).val.coeff,
      coefficient_sum_filter H (symbol H t).val.coeff (symbol H s).val.coeff]
    let sw := switchedCoset H σ z
    have h₁ (c : G ⧸ H) : (symbol H t).val.coeff (sw c) =
        (symbol H t).val.coeff ((Quotient.out c)⁻¹ • QuotientGroup.mk ((σ z)⁻¹)) :=
      switchedCoset_coeff_left H σ hσ (symbol H t) (hcoeff (symbol H t)) z c
    have h₂ (c : G ⧸ H) :
        (symbol H s).val.coeff ((Quotient.out (sw c))⁻¹ • QuotientGroup.mk z) =
          (symbol H s).val.coeff c :=
      switchedCoset_coeff_right H σ (symbol H s) (hcoeff (symbol H s)) z c
    refine Finset.sum_bij (fun c _ => sw c) (fun c hc => ?_)
      (fun c _ e _ he => ?_) (fun d hd => ?_) (fun c _ => ?_)
    · simp only [Finset.mem_filter,Finsupp.mem_support_iff] at hc ⊢
      rw [h₁,h₂]
      exact hc.symm
    · let inv := switchedCoset H σ ((σ z)⁻¹)
      calc
        c = inv (sw c) := (switchedCoset_switch H σ hσ hH z c).symm
        _ = inv (sw e) := congrArg inv he
        _ = e := switchedCoset_switch H σ hσ hH z e
    · let c := switchedCoset H σ ((σ z)⁻¹) d
      have hz : (σ ((σ z)⁻¹))⁻¹ = z := by rw [map_inv,hσ z,inv_inv]
      have hT : sw c = d := by
        simpa only [hz,sw,c] using switchedCoset_switch H σ hσ hH ((σ z)⁻¹) d
      refine ⟨c,?_,hT⟩
      simp only [Finset.mem_filter,Finsupp.mem_support_iff] at hd ⊢
      rw [← h₂,← h₁,hT]
      exact hd.symm
    · rw [← h₁,h₂,mul_comm]
  apply symbol_injective H
  apply Subtype.ext
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro d
  have hd : QuotientGroup.mk (Quotient.out d) = d := Quotient.out_eq d
  rw [← hd,← hcoeff (symbol H (s*t)) (Quotient.out d)]
  exact hswap _

abbrev DoubleIndex (H : Subgroup G) := DoubleCoset.Quotient (H : Set G) (H : Set G)

def doubleOfCoset (H : Subgroup G) : (G ⧸ H) → DoubleIndex H :=
  Quotient.lift (DoubleCoset.mk H H) (fun a b hab => DoubleCoset.eq.mpr
    ⟨1,H.one_mem,a⁻¹*b,QuotientGroup.leftRel_apply.mp hab,by group⟩)

@[simp] theorem doubleOfCoset_mk (H : Subgroup G) (a : G) :
    doubleOfCoset H (QuotientGroup.mk a) = DoubleCoset.mk H H a := rfl

theorem doubleOfCoset_eq_iff (H : Subgroup G) (c : G ⧸ H) (a : G) :
    doubleOfCoset H c = DoubleCoset.mk H H a ↔ c ∈ doubleCosetSupport H a := by
  refine Quotient.inductionOn' c (fun x => ?_)
  change DoubleCoset.mk H H x = DoubleCoset.mk H H a ↔
    QuotientGroup.mk x ∈ doubleCosetSupport H a
  constructor
  · intro h
    exact ⟨x,DoubleCoset.mem_doubleCoset.mpr (DoubleCoset.eq.mp h.symm),rfl⟩
  · rintro ⟨y,hy,he⟩
    change doubleOfCoset H (QuotientGroup.mk x) = DoubleCoset.mk H H a
    rw [← he,doubleOfCoset_mk]
    exact (DoubleCoset.eq.mpr (DoubleCoset.mem_doubleCoset.mp hy)).symm

private theorem coefficient_at_class (H : Subgroup G)
    (u : Representation.invariants ((cosetRepresentation R H).comp H.subtype)) (c : G ⧸ H) :
    u.val.coeff (QuotientGroup.mk (doubleOfCoset H c).out) = u.val.coeff c := by
  refine Quotient.inductionOn' c (fun a => ?_)
  change u.val.coeff (QuotientGroup.mk (DoubleCoset.mk H H a).out) =
    u.val.coeff (QuotientGroup.mk a)
  obtain ⟨x,hx,y,hy,h⟩ := DoubleCoset.mk_out_eq_mul H H a
  rw [h,mul_assoc]
  change u.val.coeff ((x : G) • (QuotientGroup.mk (a*y) : G ⧸ H)) = _
  have hl : (QuotientGroup.mk a : G ⧸ H) = QuotientGroup.mk (a*y) :=
    QuotientGroup.eq.mpr (by simpa [mul_assoc] using hy)
  rw [← hl]
  exact invariant_coeff_smul H u ⟨x,hx⟩ _

/-- Coefficients of an invariant coset vector are constant on true double cosets. -/
theorem invariant_coeff_of_doubleClass_eq (H : Subgroup G)
    (u : Representation.invariants ((cosetRepresentation R H).comp H.subtype))
    {a b : G} (h : DoubleCoset.mk H H a = DoubleCoset.mk H H b) :
    u.val.coeff (QuotientGroup.mk a) = u.val.coeff (QuotientGroup.mk b) := by
  rw [← coefficient_at_class H u (QuotientGroup.mk a),
    ← coefficient_at_class H u (QuotientGroup.mk b),doubleOfCoset_mk,doubleOfCoset_mk,h]

def doubleCoefficients (H : Subgroup G)
    (u : Representation.invariants ((cosetRepresentation R H).comp H.subtype)) :
    DoubleIndex H →₀ R := by
  classical
  refine Finsupp.onFinset (u.val.coeff.support.image (doubleOfCoset H))
    (fun q => u.val.coeff (QuotientGroup.mk q.out)) (fun q h => ?_)
  exact Finset.mem_image.mpr ⟨QuotientGroup.mk q.out,Finsupp.mem_support_iff.mpr h,
    DoubleCoset.out_eq' q⟩

private def doubleCoeffLinear (H : Subgroup G) :
    Representation.invariants ((cosetRepresentation R H).comp H.subtype) →ₗ[R]
      (DoubleIndex H →₀ R) where
  toFun := doubleCoefficients H
  map_add' _ _ := Finsupp.ext (fun _ => rfl)
  map_smul' _ _ := Finsupp.ext (fun _ => rfl)

def classVector (H : Subgroup G) (hF : ∀ a : G, (doubleCosetSupport H a).Finite)
    (q : DoubleIndex H) : Representation.invariants ((cosetRepresentation R H).comp H.subtype) :=
  doubleCosetOperator H q.out (hF q.out) (cosetRepresentation R H)
    ⟨cyclicDelta R H,cyclicDelta_invariant H⟩

theorem classVectorCoefficients (H : Subgroup G) (hF : ∀ a : G, (doubleCosetSupport H a).Finite)
    (q : DoubleIndex H) : doubleCoefficients H (classVector (R := R) H hF q) = Finsupp.single q 1 := by
  classical
  apply Finsupp.ext
  intro c
  change (doubleCosetOperator H q.out (hF q.out) (cosetRepresentation R H)
    ⟨cyclicDelta R H,cyclicDelta_invariant H⟩).val.coeff (QuotientGroup.mk c.out) =
    Finsupp.single q 1 c
  have he : QuotientGroup.mk c.out ∈ doubleCosetSupport H q.out ↔ c = q := by
    rw [← doubleOfCoset_eq_iff H,doubleOfCoset_mk,DoubleCoset.out_eq',DoubleCoset.out_eq']
  rw [trueDoubleCoset_delta,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply,he,eq_comm]

/-- Exactly the finite span of the actual double-coset indicators. -/
@[no_expose]
def doubleCoefficientEquiv (H : Subgroup G) (hF : ∀ a : G, (doubleCosetSupport H a).Finite) :
    Representation.invariants ((cosetRepresentation R H).comp H.subtype) ≃ₗ[R]
      (DoubleIndex H →₀ R) := by
  refine LinearEquiv.ofBijective (doubleCoeffLinear H) ⟨?_,?_⟩
  · intro u w h
    apply Subtype.ext
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro c
    exact (coefficient_at_class H u c).symm.trans
      ((congrArg (fun f : DoubleIndex H →₀ R => f (doubleOfCoset H c)) h).trans
        (coefficient_at_class H w c))
  · let L := Finsupp.linearCombination R (classVector (R := R) H hF)
    have hL : (doubleCoeffLinear H).comp L = LinearMap.id := by
      apply Finsupp.lhom_ext
      intro q a
      change doubleCoeffLinear H
        (Finsupp.linearCombination R (classVector H hF) (Finsupp.single q a)) = Finsupp.single q a
      rw [Finsupp.linearCombination_single,map_smul]
      change a • doubleCoefficients H (classVector H hF q) = _
      simp [classVectorCoefficients,Finsupp.smul_single]
    intro f
    exact ⟨L f,congrArg (fun g : (DoubleIndex H →₀ R) →ₗ[R] (DoubleIndex H →₀ R) => g f) hL⟩

theorem doubleCoefficientEquiv_apply (H : Subgroup G)
    (hF : ∀ a : G, (doubleCosetSupport H a).Finite)
    (f : Representation.invariants ((cosetRepresentation R H).comp H.subtype))
    (q : DoubleIndex H) :
    doubleCoefficientEquiv H hF f q = f.val.coeff (QuotientGroup.mk q.out) := by
  change doubleCoefficients H f q = _
  exact Finsupp.onFinset_apply

open scoped Classical in
def doubleCosetProductWitnesses (H : Subgroup G) (a b : G)
    (hA : (doubleCosetSupport H a).Finite) (d : G ⧸ H) : Finset (G ⧸ H) :=
  hA.toFinset.filter (fun c => (Quotient.out c)⁻¹ • d ∈ doubleCosetSupport H b)

theorem doubleCosetProduct_count [Nontrivial R] (H : Subgroup G) (a b : G)
    (hA : (doubleCosetSupport H a).Finite) (hB : (doubleCosetSupport H b).Finite) (d : G ⧸ H) :
    (symbol H (trueDoubleCoset R H a hA * trueDoubleCoset R H b hB)).val.coeff d =
      ((doubleCosetProductWitnesses H a b hA d).card : R) := by
  classical
  have hs : (symbol H (trueDoubleCoset R H a hA)).val.coeff.support = hA.toFinset := by
    ext c
    rw [Finsupp.mem_support_iff,Set.Finite.mem_toFinset,symbol_doubleCoset_coeff]
    by_cases hc : c ∈ doubleCosetSupport H a <;> simp [hc]
  rw [symbol_mul_coeff,hs]
  calc
    _ = ∑ c ∈ hA.toFinset, if (Quotient.out c)⁻¹ • d ∈ doubleCosetSupport H b then
        (1:R) else 0 := by
      refine Finset.sum_congr rfl (fun c hc => ?_)
      rw [symbol_doubleCoset_coeff,ite_eq_left ((hA.mem_toFinset).mp hc),one_mul,
        symbol_doubleCoset_coeff]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [doubleCosetProductWitnesses]

private theorem member_of_quotient_mem (H : Subgroup G) (a x : G)
    (h : (QuotientGroup.mk x : G ⧸ H) ∈ doubleCosetSupport H a) : x ∈ DoubleCoset.doubleCoset a H H :=
  DoubleCoset.mem_doubleCoset.mpr
    (DoubleCoset.eq.mp ((doubleOfCoset_eq_iff H (QuotientGroup.mk x) a).mpr h).symm)

theorem doubleCosetProduct_mem_of_coeff_ne_zero [Nontrivial R] (H : Subgroup G) (a b z : G)
    (hA : (doubleCosetSupport H a).Finite) (hB : (doubleCosetSupport H b).Finite)
    (hz : (symbol H (trueDoubleCoset R H a hA * trueDoubleCoset R H b hB)).val.coeff
      (QuotientGroup.mk z) ≠ 0) :
    ∃ x ∈ DoubleCoset.doubleCoset a H H, ∃ y ∈ DoubleCoset.doubleCoset b H H, x*y = z := by
  classical
  let P := doubleCosetProductWitnesses H a b hA (QuotientGroup.mk z)
  have hp : 0 < P.card := by
    by_contra h
    have h0 : P.card = 0 := Nat.eq_zero_of_not_pos h
    apply hz
    rw [doubleCosetProduct_count]
    change (P.card : R) = 0
    rw [h0,Nat.cast_zero]
  obtain ⟨c,hc⟩ := Finset.card_pos.mp hp
  have h := Finset.mem_filter.mp hc
  let x := Quotient.out c
  have hqx : QuotientGroup.mk x = c := Quotient.out_eq c
  have ha : (QuotientGroup.mk x : G ⧸ H) ∈ doubleCosetSupport H a := by
    rw [hqx]
    exact (hA.mem_toFinset).mp h.1
  exact ⟨x,member_of_quotient_mem H a x ha,x⁻¹*z,
    member_of_quotient_mem H b _ h.2,by group⟩

theorem doubleCosetProduct_count_pos [Nontrivial R] (H : Subgroup G) (a b : G)
    (hA : (doubleCosetSupport H a).Finite) (hB : (doubleCosetSupport H b).Finite) :
    ∃ m : ℕ, 0 < m ∧
      (symbol H (trueDoubleCoset R H a hA * trueDoubleCoset R H b hB)).val.coeff (QuotientGroup.mk (a*b)) =
        (m : R) := by
  classical
  let c : G ⧸ H := QuotientGroup.mk a
  let P := doubleCosetProductWitnesses H a b hA (QuotientGroup.mk (a*b))
  let u := symbol H (trueDoubleCoset R H b hB)
  have e : (QuotientGroup.mk (Quotient.out c) : G ⧸ H) = QuotientGroup.mk a := Quotient.out_eq c
  have hs : u.val.coeff ((Quotient.out c)⁻¹ • QuotientGroup.mk (a*b)) = u.val.coeff (QuotientGroup.mk b) := by
    rw [invariant_coeff_shift_of_coset_eq H u e]
    change u.val.coeff (QuotientGroup.mk (a⁻¹*(a*b))) = _
    rw [inv_mul_cancel_left]
  have hb : (QuotientGroup.mk b : G ⧸ H) ∈ doubleCosetSupport H b :=
    ⟨b,DoubleCoset.mem_doubleCoset_self H H b,rfl⟩
  have hu : u.val.coeff (QuotientGroup.mk b) = 1 := by
    simp only [u,symbol_doubleCoset_coeff,ite_eq_left hb]
  have hIdx : (Quotient.out c)⁻¹ • QuotientGroup.mk (a*b) ∈ doubleCosetSupport H b := by
    by_contra hn
    change (symbol H (trueDoubleCoset R H b hB)).val.coeff
      ((Quotient.out c)⁻¹ • QuotientGroup.mk (a*b)) = u.val.coeff (QuotientGroup.mk b) at hs
    rw [symbol_doubleCoset_coeff,ite_eq_right hn,hu] at hs
    exact zero_ne_one hs
  have hc : c ∈ P := Finset.mem_filter.mpr
    ⟨(hA.mem_toFinset).mpr ⟨a,DoubleCoset.mem_doubleCoset_self H H a,rfl⟩, hIdx⟩
  exact ⟨P.card,Finset.card_pos.mpr ⟨c,hc⟩,doubleCosetProduct_count H a b hA hB _⟩








/-- At the full group, Mathlib's Hecke cosets are the actual double cosets. -/
def topHeckeCosetEquiv (H : Subgroup G) :
    HeckeCoset (⊤ : Submonoid G) H H ≃ DoubleIndex H :=
  Quotient.congr Submonoid.topEquiv.toEquiv (fun _ _ => Iff.rfl)

/-- Use the Mathlib Hecke ring carrier, with its sanctioned Finsupp constructor. -/
def mathlibHeckeCoordinates (H : Subgroup G) (hF : ∀ a : G, (doubleCosetSupport H a).Finite) :
    NativeHecke R H ≃ HeckeRing (⊤ : Submonoid G) H R :=
  MulOpposite.opEquiv.symm.trans
    ((evaluateEquiv H (cosetRepresentation R H)).toEquiv.trans
      ((doubleCoefficientEquiv H hF).toEquiv.trans
        ((Finsupp.domLCongr (R := R) (M := R) (topHeckeCosetEquiv H).symm).toEquiv.trans
          HeckeCosetModule.of)))

/-- The convolution operation on the existing Mathlib carrier.  The pinned
Mathlib exposes the carrier but not its multiplication, so keep this
operation explicit rather than defining an incompatible global instance. -/
def mathlibConvolution (H : Subgroup G) (hF : ∀ a : G, (doubleCosetSupport H a).Finite)
    (s t : HeckeRing (⊤ : Submonoid G) H R) : HeckeRing (⊤ : Submonoid G) H R :=
  let E := mathlibHeckeCoordinates H hF
  E (E.symm s * E.symm t)

theorem mathlibConvolution_assoc (H : Subgroup G) (hF : ∀ a : G, (doubleCosetSupport H a).Finite)
    (s t u : HeckeRing (⊤ : Submonoid G) H R) :
    mathlibConvolution H hF (mathlibConvolution H hF s t) u =
      mathlibConvolution H hF s (mathlibConvolution H hF t u) := by
  simp [mathlibConvolution,mul_assoc]


end

end TruthMines.Core.NumberTheory.Automorphic.CompactOpenHecke
