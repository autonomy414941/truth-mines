import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Nat.Factorization.Basic
import TruthMines.PropertyD.Defs
import TruthMines.PropertyD.GaloisRing

/-!
# Solvable Property-D Groups Escaping Das's Four Structural Criteria

In Section 7 of Angsuman Das, *Finite groups with no two normal subgroups of the same order*,
`arXiv:2611.36043v1` (2026), Das verified computationally that all 88 non-supersolvable groups
with property `D` of order `< 200` satisfy the hypotheses of at least one of his four structural
criteria:
1. Proposition 4.1 — every Sylow subgroup is cyclic;
2. Theorem 5.1 (Case 1) / Remark 5.2 — existence of a nontrivial proper normal Hall subgroup;
3. Theorem 5.1 (Case 2) / Theorem 6.1 — existence of a unique minimal normal subgroup (which in
   particular holds for every Frobenius group with a minimal normal Frobenius kernel);
4. Theorem 5.4 — existence of a minimal normal subgroup `N` such that no normal subgroup `K`
   meeting `N` trivially has order divisible by `|N|`.

This module shows that the `< 200` coverage by those four criteria does not extend to all finite
solvable groups: it constructs a general parameterized family of finite solvable groups with
property `D` that escape all four criteria simultaneously, instantiated explicitly at `ι = Fin 3`,
`q = ![5, 17, 11]`, `h = ![2, 4, 5]` (order `2^23 * 5 * 17 * 11 = 7,843,348,480`).
-/

set_option autoImplicit false

namespace TruthMines.PropertyD

open Polynomial

/-- A subgroup `N : Subgroup G` is a minimal normal subgroup of `G` if it is normal, nontrivial,
and contains no strictly smaller nontrivial normal subgroup of `G`. -/
def IsMinimalNormal {G : Type*} [Group G] (N : Subgroup G) : Prop :=
  N.Normal ∧ N ≠ ⊥ ∧ ∀ K : Subgroup G, K.Normal → K < N → K = ⊥

section FieldData

private theorem dvd_two_pow_add_one_of_orderOf_eq_two_mul {q h : ℕ}
    (hq : q.Prime) (hh : 1 ≤ h) (hord : orderOf (2 : ZMod q) = 2 * h) :
    q ∣ 2 ^ h + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hdvd_full : q ∣ 2 ^ (2 * h) - 1 := by
    rw [← hord]
    exact dvd_pow_orderOf_sub_one Nat.prime_two
  have h1 : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by omega)
  have hfac : 2 ^ (2 * h) - 1 = (2 ^ h - 1) * (2 ^ h + 1) := by
    zify [Nat.one_le_pow (2 * h) 2 (by omega), h1]
    have hpow : ((2 : ℤ) ^ (2 * h)) = ((2 : ℤ) ^ h) ^ 2 := by
      rw [← pow_mul, mul_comm]
    rw [hpow]
    ring
  rw [hfac] at hdvd_full
  rcases hq.dvd_mul.mp hdvd_full with hsub | hadd
  · exfalso
    have hpow_zmod : ((2 : ZMod q) ^ h) = 1 := by
      have hcast : ((2 ^ h - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hsub
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hcast
      exact hcast
    have hdvd_h : orderOf (2 : ZMod q) ∣ h := orderOf_dvd_of_pow_eq_one hpow_zmod
    rw [hord] at hdvd_h
    have hle : 2 * h ≤ h := Nat.le_of_dvd (by omega) hdvd_h
    omega
  · exact hadd

private structure EscapeFieldData (q h : ℕ) where
  f_bar : (ZMod 2)[X]
  f_bar_monic : f_bar.Monic
  f_bar_irred : Irreducible f_bar
  f_bar_deg : f_bar.natDegree = 2 * h
  f_bar_dvd_cyclo : f_bar ∣ (cyclotomicPrime q).map (Int.castRingHom (ZMod 2))

private theorem exists_escapeFieldData {q h : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hord : orderOf (2 : ZMod q) = 2 * h) :
    Nonempty (EscapeFieldData q h) := by
  obtain ⟨f_bar, g_bar, hmon, hirred, hdeg, hfac, _⟩ :=
    exists_irred_factor_cyclotomicPrime Nat.prime_two hq hq2.symm
  exact ⟨{
    f_bar := f_bar
    f_bar_monic := hmon
    f_bar_irred := hirred
    f_bar_deg := hdeg.trans hord
    f_bar_dvd_cyclo := ⟨g_bar, hfac⟩ }⟩

private abbrev EscapeField {q h : ℕ} (D : EscapeFieldData q h) : Type :=
  AdjoinRoot D.f_bar

private noncomputable def escapeRoot {q h : ℕ} (D : EscapeFieldData q h) : EscapeField D :=
  AdjoinRoot.root D.f_bar

private theorem escapeField_charP {q h : ℕ} (D : EscapeFieldData q h) :
    CharP (EscapeField D) 2 := by
  have : Fact (Irreducible D.f_bar) := ⟨D.f_bar_irred⟩
  exact (RingHom.charP_iff_charP (algebraMap (ZMod 2) (EscapeField D)) 2).mp inferInstance

private theorem escapeField_card {q h : ℕ} (D : EscapeFieldData q h) :
    Nat.card (EscapeField D) = 2 ^ (2 * h) := by
  let pb := AdjoinRoot.powerBasis' D.f_bar_monic
  have h1 := Nat.card_congr pb.basis.equivFun.toEquiv
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hdim : pb.dim = 2 * h := D.f_bar_deg
  rw [hdim]

private theorem escapeField_finite {q h : ℕ} (D : EscapeFieldData q h) :
    Finite (EscapeField D) :=
  Nat.finite_of_card_ne_zero (by rw [escapeField_card D]; exact (pow_pos (by omega : 0 < 2) _).ne')

private theorem escapeRoot_sum_eq_zero {q h : ℕ} (D : EscapeFieldData q h) :
    ∑ t ∈ Finset.range q, (escapeRoot D) ^ t = 0 := by
  obtain ⟨g, hg⟩ := D.f_bar_dvd_cyclo
  have haeval : aeval (escapeRoot D) ((cyclotomicPrime q).map (Int.castRingHom (ZMod 2))) = 0 := by
    rw [hg, map_mul]
    have hroot : aeval (escapeRoot D) D.f_bar = 0 := by
      simp [escapeRoot, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [hroot, zero_mul]
  have hmap : (cyclotomicPrime q).map (Int.castRingHom (ZMod 2)) =
      ∑ t ∈ Finset.range q, (X : (ZMod 2)[X]) ^ t := by
    simp [cyclotomicPrime, Polynomial.map_sum, Polynomial.map_pow]
  rw [hmap, map_sum] at haeval
  simpa [map_pow] using haeval

private theorem escapeRoot_pow_eq_one {q h : ℕ} (D : EscapeFieldData q h) :
    (escapeRoot D) ^ q = 1 := by
  have hgeom : (∑ t ∈ Finset.range q, (escapeRoot D) ^ t) * (escapeRoot D - 1) =
      (escapeRoot D) ^ q - 1 := geom_sum_mul (escapeRoot D) q
  rw [escapeRoot_sum_eq_zero D, zero_mul] at hgeom
  exact sub_eq_zero.mp hgeom.symm

private theorem escapeRoot_ne_one {q h : ℕ} (D : EscapeFieldData q h) (hq : q.Prime) (hq2 : q ≠ 2) :
    escapeRoot D ≠ 1 := by
  intro h1
  have hsum := escapeRoot_sum_eq_zero D
  rw [h1] at hsum
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  have : CharP (EscapeField D) 2 := escapeField_charP D
  have h2dvd : 2 ∣ q := (CharP.cast_eq_zero_iff (EscapeField D) 2 q).mp hsum
  exact hq2 ((hq.eq_one_or_self_of_dvd 2 h2dvd).resolve_left (by omega)).symm

private theorem escapeRoot_pow_two_pow_h {q h : ℕ} (D : EscapeFieldData q h)
    (hq : q.Prime) (hh : 1 ≤ h) (hord : orderOf (2 : ZMod q) = 2 * h) :
    (escapeRoot D) ^ (2 ^ h) * escapeRoot D = 1 := by
  rw [← pow_succ]
  obtain ⟨k, hk⟩ := dvd_two_pow_add_one_of_orderOf_eq_two_mul hq hh hord
  rw [hk, pow_mul, escapeRoot_pow_eq_one D, one_pow]

private theorem escapeField_frobenius_iter {q h : ℕ} (D : EscapeFieldData q h) :
    ∀ (n : ℕ) (x : EscapeField D),
      haveI : CharP (EscapeField D) 2 := escapeField_charP D
      ((frobenius (EscapeField D) 2) ^ n) x = x ^ (2 ^ n) := by
  have : CharP (EscapeField D) 2 := escapeField_charP D
  intro n
  induction n with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    rw [pow_succ']
    change (frobenius (EscapeField D) 2) (((frobenius (EscapeField D) 2) ^ k) x) = x ^ (2 ^ (k + 1))
    rw [ih, frobenius_def, ← pow_mul, ← pow_succ]

private theorem escapeField_frobenius_invol {q h : ℕ} (D : EscapeFieldData q h)
    (x : EscapeField D) :
    haveI : CharP (EscapeField D) 2 := escapeField_charP D
    ((frobenius (EscapeField D) 2) ^ h) (((frobenius (EscapeField D) 2) ^ h) x) = x := by
  have : CharP (EscapeField D) 2 := escapeField_charP D
  have : Fact (Irreducible D.f_bar) := ⟨D.f_bar_irred⟩
  have : Finite (EscapeField D) := escapeField_finite D
  let _ : Fintype (EscapeField D) := Fintype.ofFinite (EscapeField D)
  rw [escapeField_frobenius_iter D h, escapeField_frobenius_iter D h, ← pow_mul, ← pow_add,
    ← two_mul]
  have hcard : Fintype.card (EscapeField D) = 2 ^ (2 * h) := by
    rw [← Nat.card_eq_fintype_card, escapeField_card D]
  rw [← hcard]
  exact FiniteField.pow_card x

private theorem escapeField_addSubgroup_eq_top_of_ne_bot {q h : ℕ} (D : EscapeFieldData q h)
    (U : AddSubgroup (EscapeField D))
    (hinv : ∀ x ∈ U, escapeRoot D * x ∈ U) (hne : U ≠ ⊥) : U = ⊤ := by
  have : Fact (Irreducible D.f_bar) := ⟨D.f_bar_irred⟩
  have hex : ∃ u ∈ U, u ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext x
    simp only [AddSubgroup.mem_bot]
    exact ⟨fun hx => hall x hx, fun hx => hx ▸ U.zero_mem⟩
  obtain ⟨u, huU, hu0⟩ := hex
  have hpow : ∀ n : ℕ, (escapeRoot D) ^ n * u ∈ U := by
    intro n
    induction n with
    | zero => simpa using huU
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact hinv _ ih
  rw [eq_top_iff]
  intro y _
  let pb := AdjoinRoot.powerBasis' D.f_bar_monic
  have hy_repr : y * u⁻¹ = ∑ j : Fin pb.dim,
      (pb.basis.repr (y * u⁻¹) j) • (escapeRoot D) ^ (j : ℕ) := by
    conv_lhs => rw [← pb.basis.sum_repr (y * u⁻¹)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pb.basis_eq_pow j]
    rfl
  have hy_eq : y = ∑ j : Fin pb.dim,
      ((pb.basis.repr (y * u⁻¹) j) • (escapeRoot D) ^ (j : ℕ)) * u := by
    rw [← Finset.sum_mul, ← hy_repr, inv_mul_cancel_right₀ hu0]
  rw [hy_eq]
  refine U.sum_mem fun j _ => ?_
  set c : ZMod 2 := pb.basis.repr (y * u⁻¹) j
  have hval : c.val = 0 ∨ c.val = 1 := by have := ZMod.val_lt c; omega
  rcases hval with h0 | h1
  · have hc0 : c = 0 := (ZMod.val_eq_zero c).mp h0
    rw [hc0, zero_smul, zero_mul]
    exact U.zero_mem
  · have hc1 : c = 1 := by
      have h1' : (1 : ZMod 2).val = 1 := by decide
      exact ZMod.val_injective 2 (h1.trans h1'.symm)
    rw [hc1, one_smul]
    exact hpow (j : ℕ)

private theorem pow_eq_pow_of_modEq' {M : Type*} [Monoid M] {ψ : M} {q : ℕ}
    (hψ : ψ ^ q = 1) {x y : ℕ} (h : x ≡ y [MOD q]) : ψ ^ x = ψ ^ y := by
  have hmod : ∀ n : ℕ, ψ ^ n = ψ ^ (n % q) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n q]
    rw [pow_add, pow_mul, hψ, one_pow, one_mul]
  rw [hmod x, hmod y, h]

private theorem nat_card_le_two_of_isCyclic_sq_eq_one {G : Type*} [Group G] [Finite G]
    (hcyc : IsCyclic G) (hsq : ∀ x : G, x ^ 2 = 1) : Nat.card G ≤ 2 := by
  obtain ⟨g, hg⟩ := hcyc
  have hmem : ∀ x : G, x = 1 ∨ x = g := by
    intro x
    obtain ⟨k, rfl⟩ := hg x
    have hz : g ^ (2 : ℤ) = 1 := by simpa using hsq g
    have hmod : g ^ k = g ^ (k % 2) := by
      have hk : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
      conv_lhs => rw [hk, zpow_add, zpow_mul, hz, one_zpow, one_mul]
    dsimp only
    rw [hmod]
    have h0 : 0 ≤ k % 2 := Int.emod_nonneg k (by omega)
    have h2 : k % 2 < 2 := Int.emod_lt_of_pos k (by omega)
    interval_cases (k % 2)
    · left; simp
    · right; simp
  let f : Bool → G := fun b => if b then g else 1
  have hsurj : Function.Surjective f := by
    intro x
    rcases hmem x with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  have hle := Nat.card_le_card_of_surjective f hsurj
  simpa using hle

end FieldData

section EscapeGroup

/-- Bundled parameters for the Frobenius–Galois semidirect product construction. -/
private structure EscapeSpec where
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  q : ι → ℕ
  h : ι → ℕ
  hq : ∀ i, (q i).Prime
  hq2 : ∀ i, q i ≠ 2
  hq_inj : Function.Injective q
  hh : ∀ i, 1 ≤ h i
  hord : ∀ i, orderOf (2 : ZMod (q i)) = 2 * h i
  D : ∀ i, EscapeFieldData (q i) (h i)

attribute [instance] EscapeSpec.fintype EscapeSpec.decEq

namespace EscapeSpec

variable (E : EscapeSpec)

private abbrev F (i : E.ι) : Type := EscapeField (E.D i)

private noncomputable instance instFieldF (i : E.ι) : Field (E.F i) :=
  haveI : Fact (Irreducible (E.D i).f_bar) := ⟨(E.D i).f_bar_irred⟩
  inferInstance

private instance instCharPF (i : E.ι) : CharP (E.F i) 2 :=
  escapeField_charP (E.D i)

private instance instFiniteF (i : E.ι) : Finite (E.F i) :=
  escapeField_finite (E.D i)

private instance instNeZeroQ (i : E.ι) : NeZero (E.q i) :=
  ⟨(E.hq i).ne_zero⟩

private noncomputable def α (i : E.ι) : E.F i := escapeRoot (E.D i)

private theorem α_ne0 (i : E.ι) : E.α i ≠ 0 := by
  intro h0
  have hp := escapeRoot_pow_eq_one (E.D i)
  change (E.α i) ^ (E.q i) = 1 at hp
  rw [h0, zero_pow (E.hq i).ne_zero] at hp
  exact zero_ne_one hp

private abbrev C2Type : Type := Multiplicative (ZMod 2)

private theorem card_C2Type : Nat.card C2Type = 2 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]

private abbrev A : Type := ∀ i : E.ι, Multiplicative (ZMod (E.q i))
private abbrev V : Type := Multiplicative (∀ i : E.ι, E.F i)

private theorem card_A : Nat.card E.A = ∏ i : E.ι, E.q i := by
  rw [Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]

private theorem card_V : Nat.card E.V = 2 ^ (∑ i : E.ι, 2 * E.h i) := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_pi]
  calc
    ∏ i : E.ι, Nat.card (E.F i) = ∏ i : E.ι, 2 ^ (2 * E.h i) :=
      Finset.prod_congr rfl fun i _ => escapeField_card (E.D i)
    _ = 2 ^ (∑ i : E.ι, 2 * E.h i) := Finset.prod_pow_eq_pow_sum _ _ _

private def invAutA : MulAut E.A where
  toFun a := a⁻¹
  invFun a := a⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' := mul_inv

private theorem invAutA_sq : E.invAutA ^ 2 = 1 := by
  apply MulEquiv.ext
  intro a
  change (a⁻¹)⁻¹ = a
  exact inv_inv a

private def invHom : C2Type →* MulAut E.A where
  toFun c := E.invAutA ^ (Multiplicative.toAdd c).val
  map_one' := by change E.invAutA ^ (0 : ZMod 2).val = 1; simp
  map_mul' c₁ c₂ := by
    change E.invAutA ^ (Multiplicative.toAdd c₁ + Multiplicative.toAdd c₂).val =
      E.invAutA ^ (Multiplicative.toAdd c₁).val * E.invAutA ^ (Multiplicative.toAdd c₂).val
    rw [← pow_add]
    refine pow_eq_pow_of_modEq' E.invAutA_sq ?_
    rw [ZMod.val_add]
    exact Nat.mod_modEq _ _

private abbrev H : Type := E.A ⋊[E.invHom] C2Type

private instance instFiniteH : Finite E.H :=
  Finite.of_equiv (E.A × C2Type)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.left, x.right)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem card_H : Nat.card E.H = (∏ i : E.ι, E.q i) * 2 := by
  let e : E.H ≃ E.A × C2Type :=
    { toFun := fun x => (x.left, x.right)
      invFun := fun y => ⟨y.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, E.card_A, card_C2Type]

private instance instSolvableH : Group.IsSolvable E.H := by
  have hker : SemidirectProduct.rightHom.ker ≤ (SemidirectProduct.inl : E.A →* E.H).range := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    refine ⟨x.left, ?_⟩
    exact SemidirectProduct.ext rfl hx.symm
  exact Group.isSolvable_of_ker_le_range SemidirectProduct.inl SemidirectProduct.rightHom hker

private noncomputable def ψA : E.A →* MulAut E.V where
  toFun a :=
    { toFun := fun v =>
        Multiplicative.ofAdd (fun i => (E.α i) ^ (Multiplicative.toAdd (a i)).val *
          Multiplicative.toAdd v i)
      invFun := fun v =>
        Multiplicative.ofAdd (fun i => ((E.α i) ^ (Multiplicative.toAdd (a i)).val)⁻¹ *
          Multiplicative.toAdd v i)
      left_inv := fun v => by
        apply Multiplicative.toAdd.injective; funext i
        change ((E.α i) ^ (Multiplicative.toAdd (a i)).val)⁻¹ *
          ((E.α i) ^ (Multiplicative.toAdd (a i)).val * Multiplicative.toAdd v i) =
          Multiplicative.toAdd v i
        rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (E.α_ne0 i)), one_mul]
      right_inv := fun v => by
        apply Multiplicative.toAdd.injective; funext i
        change (E.α i) ^ (Multiplicative.toAdd (a i)).val *
          (((E.α i) ^ (Multiplicative.toAdd (a i)).val)⁻¹ * Multiplicative.toAdd v i) =
          Multiplicative.toAdd v i
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (E.α_ne0 i)), one_mul]
      map_mul' := fun v₁ v₂ => by
        apply Multiplicative.toAdd.injective; funext i
        change (E.α i) ^ (Multiplicative.toAdd (a i)).val *
          (Multiplicative.toAdd v₁ i + Multiplicative.toAdd v₂ i) =
          (E.α i) ^ (Multiplicative.toAdd (a i)).val * Multiplicative.toAdd v₁ i +
          (E.α i) ^ (Multiplicative.toAdd (a i)).val * Multiplicative.toAdd v₂ i
        rw [mul_add] }
  map_one' := by
    apply MulEquiv.ext; intro v
    apply Multiplicative.toAdd.injective; funext i
    change (E.α i) ^ (0 : ZMod (E.q i)).val * Multiplicative.toAdd v i = Multiplicative.toAdd v i
    simp
  map_mul' a₁ a₂ := by
    apply MulEquiv.ext; intro v
    apply Multiplicative.toAdd.injective; funext i
    change (E.α i) ^ (Multiplicative.toAdd (a₁ i) + Multiplicative.toAdd (a₂ i)).val *
        Multiplicative.toAdd v i =
      (E.α i) ^ (Multiplicative.toAdd (a₁ i)).val *
        ((E.α i) ^ (Multiplicative.toAdd (a₂ i)).val * Multiplicative.toAdd v i)
    rw [← mul_assoc, ← pow_add]
    congr 1
    refine pow_eq_pow_of_modEq' (escapeRoot_pow_eq_one (E.D i)) ?_
    rw [ZMod.val_add]
    exact Nat.mod_modEq _ _

private noncomputable def frobAutV : MulAut E.V where
  toFun v := Multiplicative.ofAdd (fun i => ((frobenius (E.F i) 2) ^ (E.h i)) (Multiplicative.toAdd v i))
  invFun v := Multiplicative.ofAdd (fun i => ((frobenius (E.F i) 2) ^ (E.h i)) (Multiplicative.toAdd v i))
  left_inv v := by
    apply Multiplicative.toAdd.injective; funext i
    exact escapeField_frobenius_invol (E.D i) (Multiplicative.toAdd v i)
  right_inv v := by
    apply Multiplicative.toAdd.injective; funext i
    exact escapeField_frobenius_invol (E.D i) (Multiplicative.toAdd v i)
  map_mul' v₁ v₂ := by
    apply Multiplicative.toAdd.injective; funext i
    exact map_add ((frobenius (E.F i) 2) ^ (E.h i))
      (Multiplicative.toAdd v₁ i) (Multiplicative.toAdd v₂ i)

private theorem frobAutV_sq : E.frobAutV ^ 2 = 1 := by
  apply MulEquiv.ext; intro v
  apply Multiplicative.toAdd.injective; funext i
  exact escapeField_frobenius_invol (E.D i) (Multiplicative.toAdd v i)

private noncomputable def ψC : C2Type →* MulAut E.V where
  toFun c := E.frobAutV ^ (Multiplicative.toAdd c).val
  map_one' := by change E.frobAutV ^ (0 : ZMod 2).val = 1; simp
  map_mul' c₁ c₂ := by
    change E.frobAutV ^ (Multiplicative.toAdd c₁ + Multiplicative.toAdd c₂).val =
      E.frobAutV ^ (Multiplicative.toAdd c₁).val * E.frobAutV ^ (Multiplicative.toAdd c₂).val
    rw [← pow_add]
    refine pow_eq_pow_of_modEq' E.frobAutV_sq ?_
    rw [ZMod.val_add]
    exact Nat.mod_modEq _ _

private theorem ψ_compat (c : C2Type) (a : E.A) :
    E.ψA (E.invHom c a) = E.ψC c * E.ψA a * (E.ψC c)⁻¹ := by
  have hval := ZMod.val_lt (Multiplicative.toAdd c)
  have hc_cases : (Multiplicative.toAdd c).val = 0 ∨ (Multiplicative.toAdd c).val = 1 := by omega
  rcases hc_cases with hc0 | hc1
  · have hψC0 : E.ψC c = 1 := by change E.frobAutV ^ (Multiplicative.toAdd c).val = 1; simp [hc0]
    have hinv0 : E.invHom c = 1 := by change E.invAutA ^ (Multiplicative.toAdd c).val = 1; simp [hc0]
    simp [hψC0, hinv0]
  · have hψC1 : E.ψC c = E.frobAutV := by
      change E.frobAutV ^ (Multiplicative.toAdd c).val = E.frobAutV; simp [hc1]
    have hinv1 : E.invHom c a = a⁻¹ := by
      change (E.invAutA ^ (Multiplicative.toAdd c).val) a = a⁻¹; simp [hc1, invAutA]
    rw [hψC1, hinv1]
    have hfinv : E.frobAutV⁻¹ = E.frobAutV := by
      rw [inv_eq_iff_mul_eq_one, ← sq]
      exact E.frobAutV_sq
    rw [hfinv]
    apply MulEquiv.ext; intro v
    apply Multiplicative.toAdd.injective; funext i
    change (E.α i) ^ (Multiplicative.toAdd (a⁻¹ i)).val * Multiplicative.toAdd v i =
      ((frobenius (E.F i) 2) ^ (E.h i))
        ((E.α i) ^ (Multiplicative.toAdd (a i)).val *
          ((frobenius (E.F i) 2) ^ (E.h i)) (Multiplicative.toAdd v i))
    rw [map_mul, escapeField_frobenius_invol (E.D i), escapeField_frobenius_iter (E.D i) (E.h i)]
    congr 1
    have hα_frob := escapeRoot_pow_two_pow_h (E.D i) (E.hq i) (E.hh i) (E.hord i)
    have hα_inv_eq : (E.α i) ^ (2 ^ E.h i) = (E.α i)⁻¹ := eq_inv_of_mul_eq_one_left hα_frob
    rw [← pow_mul, mul_comm, pow_mul, hα_inv_eq, inv_pow]
    have hsum_mod : (Multiplicative.toAdd (a i)).val + (Multiplicative.toAdd (a⁻¹ i)).val ≡
        0 [MOD E.q i] := by
      change ((Multiplicative.toAdd (a i)).val + (-Multiplicative.toAdd (a i)).val) % E.q i =
        0 % E.q i
      rw [Nat.zero_mod, ← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
    have hα_pow : (E.α i) ^ (E.q i) = 1 := escapeRoot_pow_eq_one (E.D i)
    have hprod1 : (E.α i) ^ (Multiplicative.toAdd (a i)).val *
        (E.α i) ^ (Multiplicative.toAdd (a⁻¹ i)).val = 1 := by
      rw [← pow_add, pow_eq_pow_of_modEq' hα_pow hsum_mod, pow_zero]
    exact eq_inv_of_mul_eq_one_right hprod1

private noncomputable def ψ : E.H →* MulAut E.V :=
  SemidirectProduct.lift E.ψA E.ψC fun c => MonoidHom.ext fun a => E.ψ_compat c a

private abbrev G : Type := E.V ⋊[E.ψ] E.H

private instance instFiniteG : Finite E.G :=
  Finite.of_equiv (E.V × E.H)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.left, x.right)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem card_G : Nat.card E.G = 2 ^ (1 + ∑ i : E.ι, 2 * E.h i) * ∏ i : E.ι, E.q i := by
  let e : E.G ≃ E.V × E.H :=
    { toFun := fun x => (x.left, x.right)
      invFun := fun y => ⟨y.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, E.card_V, E.card_H, pow_add, pow_one]
  ring

private instance instSolvableG : Group.IsSolvable E.G := by
  have hker : SemidirectProduct.rightHom.ker ≤ (SemidirectProduct.inl : E.V →* E.G).range := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    refine ⟨x.left, ?_⟩
    exact SemidirectProduct.ext rfl hx.symm
  exact Group.isSolvable_of_ker_le_range SemidirectProduct.inl SemidirectProduct.rightHom hker

private theorem ψ_inl (a : E.A) (v : E.V) :
    E.ψ (SemidirectProduct.inl a) v = E.ψA a v := by
  change (SemidirectProduct.lift E.ψA E.ψC _ (SemidirectProduct.inl a)) v = E.ψA a v
  rw [SemidirectProduct.lift_inl]

private theorem ψ_inr (c : C2Type) (v : E.V) :
    E.ψ (SemidirectProduct.inr c) v = E.ψC c v := by
  change (SemidirectProduct.lift E.ψA E.ψC _ (SemidirectProduct.inr c)) v = E.ψC c v
  rw [SemidirectProduct.lift_inr]

private theorem ψ_coord_zero (x : E.H) (v : E.V) (i : E.ι)
    (hvi : Multiplicative.toAdd v i = 0) :
    Multiplicative.toAdd (E.ψ x v) i = 0 := by
  have hx : x = SemidirectProduct.inl x.left * SemidirectProduct.inr x.right :=
    SemidirectProduct.ext (by simp) (by simp)
  rw [hx, map_mul, MulAut.mul_apply, E.ψ_inl, E.ψ_inr]
  change (E.α i) ^ (Multiplicative.toAdd (x.left i)).val *
    Multiplicative.toAdd ((E.frobAutV ^ (Multiplicative.toAdd x.right).val) v) i = 0
  have hval := ZMod.val_lt (Multiplicative.toAdd x.right)
  have hc_cases : (Multiplicative.toAdd x.right).val = 0 ∨
      (Multiplicative.toAdd x.right).val = 1 := by omega
  rcases hc_cases with hc0 | hc1
  · rw [hc0, pow_zero, MulAut.one_apply, hvi, mul_zero]
  · rw [hc1, pow_one]
    change (E.α i) ^ (Multiplicative.toAdd (x.left i)).val *
      ((frobenius (E.F i) 2) ^ (E.h i)) (Multiplicative.toAdd v i) = 0
    rw [hvi, map_zero, mul_zero]

private def singleA (i : E.ι) : Multiplicative (ZMod (E.q i)) →* E.A where
  toFun x j := if hji : j = i then hji ▸ x else 1
  map_one' := by funext j; split_ifs with hji <;> [subst hji; skip] <;> rfl
  map_mul' x y := by
    funext j
    change (if hji : j = i then hji ▸ (x * y) else 1) =
      (if hji : j = i then hji ▸ x else 1) * (if hji : j = i then hji ▸ y else 1)
    split_ifs with hji
    · subst hji; rfl
    · simp

private noncomputable def singleV (i : E.ι) (x : E.F i) : E.V :=
  Multiplicative.ofAdd (fun j => if hji : j = i then hji ▸ x else 0)

private theorem singleV_add (i : E.ι) (x y : E.F i) :
    E.singleV i x * E.singleV i y = E.singleV i (x + y) := by
  apply Multiplicative.toAdd.injective; funext j
  change (if hji : j = i then hji ▸ x else 0) + (if hji : j = i then hji ▸ y else 0) =
    if hji : j = i then hji ▸ (x + y) else 0
  split_ifs with hji
  · subst hji; rfl
  · simp

private theorem singleV_zero (i : E.ι) : E.singleV i 0 = 1 := by
  apply Multiplicative.toAdd.injective; funext j
  change (if hji : j = i then hji ▸ (0 : E.F i) else 0) = 0
  split_ifs with hji <;> [subst hji; skip] <;> rfl

private theorem V_sq (v : E.V) : v ^ 2 = 1 := by
  rw [sq]
  apply Multiplicative.toAdd.injective; funext i
  change Multiplicative.toAdd v i + Multiplicative.toAdd v i = 0
  exact CharTwo.add_self_eq_zero (Multiplicative.toAdd v i)

/-- Helper: a homomorphic image of a finite product in a commutative monoid stays in any subgroup
of a (possibly non-commutative) group when each factor's image does. -/
private theorem hom_finset_prod_mem {M H' α : Type*} [CommMonoid M] [Group H']
    (f : M →* H') (N : Subgroup H') (s : Finset α) (g : α → M)
    (hmem : ∀ a ∈ s, f (g a) ∈ N) : f (∏ a ∈ s, g a) ∈ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [N.one_mem]
  | insert a s has ih =>
    rw [Finset.prod_insert has, map_mul]
    exact N.mul_mem (hmem a (Finset.mem_insert_self a s))
      (ih fun b hb => hmem b (Finset.mem_insert_of_mem hb))

private def genA (j : E.ι) : E.A := E.singleA j (Multiplicative.ofAdd (1 : ZMod (E.q j)))

private theorem genA_val_self (j : E.ι) : (Multiplicative.toAdd (E.genA j j)).val = 1 := by
  have hlt : 1 < E.q j := (E.hq j).one_lt
  simpa [genA, singleA] using ZMod.val_natCast_of_lt hlt

private theorem genA_ne {j k : E.ι} (hkj : k ≠ j) : E.genA j k = 1 := by
  simp [genA, singleA, hkj]

private theorem ψ_genA_pow (j : E.ι) (t : ℕ) (v : E.V) (k : E.ι) :
    Multiplicative.toAdd (((E.ψ (SemidirectProduct.inl (E.genA j))) ^ t) v) k =
      if k = j then (E.α k) ^ t * Multiplicative.toAdd v k
      else Multiplicative.toAdd v k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', MulAut.mul_apply, E.ψ_inl]
    change (E.α k) ^ (Multiplicative.toAdd (E.genA j k)).val *
      Multiplicative.toAdd (((E.ψ (SemidirectProduct.inl (E.genA j))) ^ t) v) k = _
    rw [ih]
    split_ifs with hkj
    · subst hkj
      rw [E.genA_val_self k, pow_one, ← mul_assoc, ← pow_succ']
    · rw [E.genA_ne hkj]
      change (E.α k) ^ (0 : ZMod (E.q k)).val * Multiplicative.toAdd v k = _
      simp

private theorem V_eq_prod_singleV (v : E.V) (T : Finset E.ι)
    (hv : ∀ i, i ∉ T → Multiplicative.toAdd v i = 0) :
    v = ∏ j ∈ T, E.singleV j (Multiplicative.toAdd v j) := by
  apply Multiplicative.toAdd.injective; funext k
  have hsum : ∀ U : Finset E.ι,
      Multiplicative.toAdd (∏ j ∈ U, E.singleV j (Multiplicative.toAdd v j)) k =
        ∑ j ∈ U, Multiplicative.toAdd (E.singleV j (Multiplicative.toAdd v j)) k := by
    intro U
    induction U using Finset.cons_induction with
    | empty => rfl
    | cons a s has ih =>
      rw [Finset.prod_cons, Finset.sum_cons]
      change Multiplicative.toAdd (E.singleV a (Multiplicative.toAdd v a)) k +
        Multiplicative.toAdd (∏ j ∈ s, E.singleV j (Multiplicative.toAdd v j)) k = _
      rw [ih]
  rw [hsum T]
  have hterm : ∀ j : E.ι,
      Multiplicative.toAdd (E.singleV j (Multiplicative.toAdd v j)) k =
        if k = j then Multiplicative.toAdd v k else 0 := by
    intro j
    change (if hkj : k = j then hkj ▸ Multiplicative.toAdd v j else 0) = _
    split_ifs with hkj <;> [subst hkj; skip] <;> rfl
  simp_rw [hterm]
  by_cases hkT : k ∈ T
  · simp [hkT]
  · simp [hv k hkT]

private theorem A_eq_prod_singleA (a : E.A) (S : Finset E.ι)
    (ha : ∀ i, i ∉ S → a i = 1) :
    a = ∏ j ∈ S, E.singleA j (a j) := by
  funext k
  have hprod : (∏ j ∈ S, E.singleA j (a j)) k = ∏ j ∈ S, E.singleA j (a j) k :=
    Finset.prod_apply k S (fun j => E.singleA j (a j))
  rw [hprod]
  have hterm : ∀ j : E.ι, E.singleA j (a j) k = if k = j then a k else 1 := by
    intro j
    change (if hkj : k = j then hkj ▸ a j else 1) = _
    split_ifs with hkj <;> [subst hkj; skip] <;> rfl
  simp_rw [hterm]
  by_cases hkS : k ∈ S
  · simp [hkS]
  · simp [ha k hkS]

private def canonSub (S T : Finset E.ι) : Subgroup E.G where
  carrier := {g : E.G |
    (∀ i, i ∉ T → Multiplicative.toAdd g.left i = 0) ∧
    g.right.right = 1 ∧
    (∀ i, i ∉ S → g.right.left i = 1)}
  one_mem' := ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  mul_mem' := by
    rintro ⟨v₁, ⟨a₁, c₁⟩⟩ ⟨v₂, ⟨a₂, c₂⟩⟩ ⟨hv₁, hc₁, ha₁⟩ ⟨hv₂, hc₂, ha₂⟩
    dsimp only at hv₁ hc₁ ha₁ hv₂ hc₂ ha₂
    subst hc₁; subst hc₂
    refine ⟨fun i hi => ?_, ?_, fun i hi => ?_⟩
    · change Multiplicative.toAdd v₁ i +
        Multiplicative.toAdd (E.ψ (SemidirectProduct.inl a₁) v₂) i = 0
      rw [hv₁ i hi, zero_add, E.ψ_inl]
      change (E.α i) ^ (Multiplicative.toAdd (a₁ i)).val * Multiplicative.toAdd v₂ i = 0
      rw [hv₂ i hi, mul_zero]
    · simp
    · change a₁ i * ((E.invHom 1 a₂) i) = 1
      rw [map_one, MulAut.one_apply, ha₁ i hi, ha₂ i hi, mul_one]
  inv_mem' := by
    rintro ⟨v, ⟨a, c⟩⟩ ⟨hv, hc, ha⟩
    dsimp only at hv hc ha
    subst hc
    have hinv_r : (⟨a, (1 : C2Type)⟩ : E.H)⁻¹ = ⟨a⁻¹, (1 : C2Type)⟩ := by
      apply mul_left_cancel (a := (⟨a, (1 : C2Type)⟩ : E.H))
      rw [mul_inv_cancel]
      exact SemidirectProduct.ext (by change (1 : E.A) = a * E.invHom 1 a⁻¹; simp) (by simp)
    refine ⟨fun i hi => ?_, ?_, fun i hi => ?_⟩
    · change Multiplicative.toAdd (E.ψ (⟨a, (1 : C2Type)⟩ : E.H)⁻¹ v⁻¹) i = 0
      rw [hinv_r]
      change Multiplicative.toAdd (E.ψ (SemidirectProduct.inl a⁻¹) v⁻¹) i = 0
      rw [E.ψ_inl]
      change (E.α i) ^ (Multiplicative.toAdd (a⁻¹ i)).val * (-(Multiplicative.toAdd v i)) = 0
      rw [hv i hi, neg_zero, mul_zero]
    · change ((⟨a, (1 : C2Type)⟩ : E.H)⁻¹).right = 1
      rw [hinv_r]
    · change ((⟨a, (1 : C2Type)⟩ : E.H)⁻¹).left i = 1
      rw [hinv_r]
      change (a i)⁻¹ = 1
      rw [ha i hi, inv_one]

private theorem canonSub_normal {S T : Finset E.ι} (hST : S ⊆ T) :
    (E.canonSub S T).Normal := by
  refine ⟨fun g hg x => ?_⟩
  rcases g with ⟨v, ⟨a, c⟩⟩
  rcases x with ⟨u, ⟨b, τ⟩⟩
  rcases hg with ⟨hv, hc, ha⟩
  dsimp only at hv hc ha
  subst hc
  have hconj_H : (⟨b, τ⟩ : E.H) * ⟨a, 1⟩ * (⟨b, τ⟩ : E.H)⁻¹ = ⟨E.invHom τ a, 1⟩ := by
    have h1 : (⟨b, τ⟩ : E.H) * ⟨a, 1⟩ = ⟨E.invHom τ a, 1⟩ * ⟨b, τ⟩ :=
      SemidirectProduct.ext
        (by change b * E.invHom τ a = E.invHom τ a * E.invHom 1 b; rw [map_one, MulAut.one_apply, mul_comm])
        (by simp)
    rw [h1, mul_inv_cancel_right]
  have hconj_a_outside : ∀ i, i ∉ S → (E.invHom τ a) i = 1 := by
    intro i hi
    have hval := ZMod.val_lt (Multiplicative.toAdd τ)
    have hcases : (Multiplicative.toAdd τ).val = 0 ∨ (Multiplicative.toAdd τ).val = 1 := by omega
    rcases hcases with h0 | h1
    · have : E.invHom τ = 1 := by change E.invAutA ^ (Multiplicative.toAdd τ).val = 1; simp [h0]
      rw [this, MulAut.one_apply, ha i hi]
    · have : E.invHom τ a = a⁻¹ := by
        change (E.invAutA ^ (Multiplicative.toAdd τ).val) a = a⁻¹; simp [h1, invAutA]
      rw [this]
      change (a i)⁻¹ = 1
      rw [ha i hi, inv_one]
  refine ⟨fun i hiT => ?_, ?_, fun i hiS => ?_⟩
  · have hiS : i ∉ S := fun h => hiT (hST h)
    have hleft_eq : (⟨u, ⟨b, τ⟩⟩ * ⟨v, ⟨a, 1⟩⟩ * (⟨u, ⟨b, τ⟩⟩ : E.G)⁻¹).left =
        u * E.ψ ⟨b, τ⟩ v * E.ψ ⟨E.invHom τ a, 1⟩ u⁻¹ := by
      have hmul1 : (⟨u, ⟨b, τ⟩⟩ * ⟨v, ⟨a, 1⟩⟩ : E.G) =
          ⟨u * E.ψ ⟨b, τ⟩ v, ⟨b, τ⟩ * ⟨a, 1⟩⟩ := rfl
      have hinv_x : (⟨u, ⟨b, τ⟩⟩ : E.G)⁻¹ = ⟨E.ψ (⟨b, τ⟩ : E.H)⁻¹ u⁻¹, (⟨b, τ⟩ : E.H)⁻¹⟩ := rfl
      rw [hmul1, hinv_x]
      change u * E.ψ ⟨b, τ⟩ v * E.ψ ((⟨b, τ⟩ : E.H) * ⟨a, 1⟩) (E.ψ (⟨b, τ⟩ : E.H)⁻¹ u⁻¹) = _
      rw [← MulAut.mul_apply, ← map_mul, hconj_H]
    rw [hleft_eq]
    have hterm2 : Multiplicative.toAdd (E.ψ ⟨b, τ⟩ v) i = 0 :=
      E.ψ_coord_zero ⟨b, τ⟩ v i (hv i hiT)
    have hterm3 : Multiplicative.toAdd (E.ψ ⟨E.invHom τ a, 1⟩ u⁻¹) i =
        -(Multiplicative.toAdd u i) := by
      change Multiplicative.toAdd (E.ψ (SemidirectProduct.inl (E.invHom τ a)) u⁻¹) i = _
      rw [E.ψ_inl]
      change (E.α i) ^ (Multiplicative.toAdd ((E.invHom τ a) i)).val *
        (-(Multiplicative.toAdd u i)) = -(Multiplicative.toAdd u i)
      rw [hconj_a_outside i hiS]
      change (E.α i) ^ (0 : ZMod (E.q i)).val * _ = _
      simp
    change Multiplicative.toAdd u i + Multiplicative.toAdd (E.ψ ⟨b, τ⟩ v) i +
      Multiplicative.toAdd (E.ψ ⟨E.invHom τ a, 1⟩ u⁻¹) i = 0
    rw [hterm2, hterm3, add_zero, add_neg_cancel]
  · change ((⟨b, τ⟩ : E.H) * ⟨a, 1⟩ * (⟨b, τ⟩ : E.H)⁻¹).right = 1
    rw [hconj_H]
  · change ((⟨b, τ⟩ : E.H) * ⟨a, 1⟩ * (⟨b, τ⟩ : E.H)⁻¹).left i = 1
    rw [hconj_H]
    exact hconj_a_outside i hiS

private theorem canonSub_card (S T : Finset E.ι) :
    Nat.card (E.canonSub S T) = 2 ^ (∑ i ∈ T, 2 * E.h i) * ∏ i ∈ S, E.q i := by
  let e : E.canonSub S T ≃ ((i : T) → E.F i.1) × ((i : S) → Multiplicative (ZMod (E.q i.1))) :=
    { toFun := fun g =>
        (fun i => Multiplicative.toAdd g.1.left i.1, fun i => g.1.right.left i.1)
      invFun := fun p =>
        ⟨⟨Multiplicative.ofAdd (fun i => if hi : i ∈ T then p.1 ⟨i, hi⟩ else 0),
          ⟨fun i => if hi : i ∈ S then p.2 ⟨i, hi⟩ else 1, 1⟩⟩,
         ⟨fun i hi => by simp [hi], rfl, fun i hi => by simp [hi]⟩⟩
      left_inv := by
        rintro ⟨⟨v, ⟨a, c⟩⟩, ⟨hv, hc, ha⟩⟩
        apply Subtype.ext
        change c = 1 at hc
        subst hc
        apply SemidirectProduct.ext
        · apply Multiplicative.toAdd.injective; funext i
          change (if hi : i ∈ T then Multiplicative.toAdd v i else 0) = Multiplicative.toAdd v i
          split_ifs with hi
          · rfl
          · exact (hv i hi).symm
        · apply SemidirectProduct.ext
          · funext i
            change (if hi : i ∈ S then a i else 1) = a i
            split_ifs with hi
            · rfl
            · exact (ha i hi).symm
          · rfl
      right_inv := by
        rintro ⟨p1, p2⟩
        ext i
        · change (if hi : i.1 ∈ T then p1 ⟨i.1, hi⟩ else 0) = p1 i
          simp [i.2]
        · change (if hi : i.1 ∈ S then p2 ⟨i.1, hi⟩ else 1) = p2 i
          simp [i.2] }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_pi, Nat.card_pi]
  congr 1
  · calc
      ∏ i : T, Nat.card (E.F i.1) = ∏ i : T, 2 ^ (2 * E.h i.1) :=
        Finset.prod_congr rfl fun i _ => escapeField_card (E.D i.1)
      _ = ∏ i ∈ T, 2 ^ (2 * E.h i) := Finset.prod_coe_sort T (fun i => 2 ^ (2 * E.h i))
      _ = 2 ^ (∑ i ∈ T, 2 * E.h i) := Finset.prod_pow_eq_pow_sum _ _ _
  · calc
      ∏ i : S, Nat.card (Multiplicative (ZMod (E.q i.1))) = ∏ i : S, E.q i.1 :=
        Finset.prod_congr rfl fun i _ => by
          rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
      _ = ∏ i ∈ S, E.q i := Finset.prod_coe_sort S E.q

private theorem comm_forces_Vi {N : Subgroup E.G} (hN : N.Normal) {g : E.G} (hg : g ∈ N)
    (hgc : g.right.right = 1) (i : E.ι) (hgi : g.right.left i ≠ 1) (y : E.F i) :
    SemidirectProduct.inl (E.singleV i y) ∈ N := by
  have hval_ne0 : (Multiplicative.toAdd (g.right.left i)).val ≠ 0 := by
    intro h0
    apply hgi
    apply Multiplicative.toAdd.injective
    exact (ZMod.val_eq_zero _).mp h0
  have hval_lt : (Multiplicative.toAdd (g.right.left i)).val < E.q i := ZMod.val_lt _
  have hαk_ne1 : (E.α i) ^ (Multiplicative.toAdd (g.right.left i)).val ≠ 1 := by
    intro hpow1
    have hdvd : orderOf (E.α i) ∣ (Multiplicative.toAdd (g.right.left i)).val :=
      orderOf_dvd_of_pow_eq_one hpow1
    have hord_dvd_q : orderOf (E.α i) ∣ E.q i :=
      orderOf_dvd_of_pow_eq_one (escapeRoot_pow_eq_one (E.D i))
    have hord_ne1 : orderOf (E.α i) ≠ 1 := by
      intro h1; exact escapeRoot_ne_one (E.D i) (E.hq i) (E.hq2 i) (orderOf_eq_one_iff.mp h1)
    have hord_eq : orderOf (E.α i) = E.q i :=
      ((E.hq i).eq_one_or_self_of_dvd _ hord_dvd_q).resolve_left hord_ne1
    rw [hord_eq] at hdvd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hval_ne0) hdvd
    omega
  have hcoeff_ne0 : (E.α i) ^ (Multiplicative.toAdd (g.right.left i)).val - 1 ≠ 0 :=
    sub_ne_zero.mpr hαk_ne1
  let w : E.F i := ((E.α i) ^ (Multiplicative.toAdd (g.right.left i)).val - 1)⁻¹ * y
  let u : E.G := SemidirectProduct.inl (E.singleV i w)
  have hmem : g * (u * g⁻¹ * u⁻¹) ∈ N :=
    N.mul_mem hg (hN.conj_mem _ (N.inv_mem hg) u)
  have hcomm_eq : g * (u * g⁻¹ * u⁻¹) = SemidirectProduct.inl (E.singleV i y) := by
    rcases g with ⟨v, ⟨a, c⟩⟩
    change c = 1 at hgc
    subst hgc
    have hstep : (⟨v, ⟨a, 1⟩⟩ : E.G) * (u * (⟨v, ⟨a, 1⟩⟩ : E.G)⁻¹ * u⁻¹) =
        (⟨v, ⟨a, 1⟩⟩ * u * (⟨v, ⟨a, 1⟩⟩ : E.G)⁻¹) * u⁻¹ := by group
    rw [hstep]
    have hconj_u : (⟨v, ⟨a, 1⟩⟩ : E.G) * u * (⟨v, ⟨a, 1⟩⟩ : E.G)⁻¹ =
        SemidirectProduct.inl (E.ψ (SemidirectProduct.inl a) (E.singleV i w)) := by
      apply mul_right_cancel (b := (⟨v, ⟨a, 1⟩⟩ : E.G))
      rw [inv_mul_cancel_right]
      apply SemidirectProduct.ext
      · change v * E.ψ (SemidirectProduct.inl a) (E.singleV i w) =
          E.ψ (SemidirectProduct.inl a) (E.singleV i w) * E.ψ 1 v
        rw [map_one, MulAut.one_apply, mul_comm]
      · simp [u]
    rw [hconj_u]
    change SemidirectProduct.inl (E.ψ (SemidirectProduct.inl a) (E.singleV i w)) *
      (SemidirectProduct.inl (E.singleV i w))⁻¹ = SemidirectProduct.inl (E.singleV i y)
    rw [← map_inv, ← map_mul]
    congr 1
    apply Multiplicative.toAdd.injective; funext j
    rw [E.ψ_inl]
    change (E.α j) ^ (Multiplicative.toAdd (a j)).val *
        (if hji : j = i then hji ▸ w else 0) +
      (-(if hji : j = i then hji ▸ w else 0)) =
      if hji : j = i then hji ▸ y else 0
    split_ifs with hji
    · subst hji
      have hcalc : (E.α j) ^ (Multiplicative.toAdd (a j)).val * w + -w =
          ((E.α j) ^ (Multiplicative.toAdd (a j)).val - 1) * w := by ring
      rw [hcalc]
      dsimp [w]
      rw [← mul_assoc, mul_inv_cancel₀ hcoeff_ne0, one_mul]
    · simp
  rwa [hcomm_eq] at hmem

private theorem normal_eq_top_of_proj_c2 {N : Subgroup E.G} (hN : N.Normal)
    {g : E.G} (hgN : g ∈ N) (hgc : g.right.right ≠ 1) : N = ⊤ := by
  have hgc1 : (Multiplicative.toAdd g.right.right).val = 1 := by
    have hlt := ZMod.val_lt (Multiplicative.toAdd g.right.right)
    have hne0 : (Multiplicative.toAdd g.right.right).val ≠ 0 := by
      intro h0
      apply hgc
      apply Multiplicative.toAdd.injective
      exact (ZMod.val_eq_zero _).mp h0
    omega
  have hgc_eq : g.right.right = Multiplicative.ofAdd (1 : ZMod 2) := by
    apply Multiplicative.toAdd.injective
    have h1 : (1 : ZMod 2).val = 1 := by decide
    exact ZMod.val_injective 2 (hgc1.trans h1.symm)
  have hsq_mem : ∀ b : E.A, ∃ x ∈ N, x.right = ⟨b⁻¹ * b⁻¹, 1⟩ := by
    intro b
    let y : E.G := SemidirectProduct.inr (SemidirectProduct.inl b)
    refine ⟨g * (y * g⁻¹ * y⁻¹), N.mul_mem hgN (hN.conj_mem _ (N.inv_mem hgN) y), ?_⟩
    change g.right * (SemidirectProduct.inl b * g.right⁻¹ * (SemidirectProduct.inl b)⁻¹) = _
    rcases g with ⟨v, ⟨a, c⟩⟩
    change c = Multiplicative.ofAdd (1 : ZMod 2) at hgc_eq
    subst hgc_eq
    have hinv1 : E.invHom (Multiplicative.ofAdd (1 : ZMod 2)) = E.invAutA := by
      change E.invAutA ^ (1 : ZMod 2).val = E.invAutA
      have h1 : (1 : ZMod 2).val = 1 := by decide
      rw [h1, pow_one]
    have hc_sq : (Multiplicative.ofAdd (1 : ZMod 2) : C2Type) *
        Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
      apply Multiplicative.toAdd.injective
      change (1 : ZMod 2) + 1 = 0
      decide
    have horder2 : (⟨a, Multiplicative.ofAdd (1 : ZMod 2)⟩ : E.H) *
        ⟨a, Multiplicative.ofAdd (1 : ZMod 2)⟩ = 1 := by
      apply SemidirectProduct.ext
      · change a * E.invHom (Multiplicative.ofAdd (1 : ZMod 2)) a = 1
        rw [hinv1]; exact mul_inv_cancel a
      · exact hc_sq
    have hg_inv : (⟨a, Multiplicative.ofAdd (1 : ZMod 2)⟩ : E.H)⁻¹ =
        ⟨a, Multiplicative.ofAdd (1 : ZMod 2)⟩ :=
      (eq_inv_of_mul_eq_one_right horder2).symm
    rw [hg_inv]
    have hbinv : (SemidirectProduct.inl b : E.H)⁻¹ = SemidirectProduct.inl b⁻¹ :=
      (map_inv _ _).symm
    rw [hbinv]
    apply SemidirectProduct.ext
    · change a * E.invAutA (b * E.invHom 1 a * E.invHom (1 * Multiplicative.ofAdd (1 : ZMod 2)) b⁻¹) =
        b⁻¹ * b⁻¹
      rw [one_mul, map_one, MulAut.one_apply, hinv1]
      change a * (b * a * (b⁻¹)⁻¹)⁻¹ = b⁻¹ * b⁻¹
      rw [inv_inv, mul_comm b a, mul_assoc, mul_inv_rev, mul_inv_rev,
        mul_comm a, mul_assoc, inv_mul_cancel, mul_one]
    · change Multiplicative.ofAdd (1 : ZMod 2) *
        (1 * (Multiplicative.ofAdd (1 : ZMod 2) * 1)) = 1
      rw [mul_one, one_mul, hc_sq]
  have hA_mem : ∀ c : E.A, ∃ x ∈ N, x.right = ⟨c, 1⟩ := by
    intro c
    let b : E.A := fun i =>
      haveI : Fact (E.q i).Prime := ⟨E.hq i⟩
      Multiplicative.ofAdd ((- (2 : ZMod (E.q i)))⁻¹ * Multiplicative.toAdd (c i))
    obtain ⟨x, hxN, hxr⟩ := hsq_mem b
    refine ⟨x, hxN, ?_⟩
    rw [hxr]
    congr 1
    funext i
    have : Fact (E.q i).Prime := ⟨E.hq i⟩
    have h2ne : (2 : ZMod (E.q i)) ≠ 0 := by
      intro h0
      have hd := (ZMod.natCast_eq_zero_iff 2 (E.q i)).mp h0
      exact E.hq2 i ((Nat.prime_two.eq_one_or_self_of_dvd (E.q i) hd).resolve_left (E.hq i).ne_one)
    have hm2ne : (- (2 : ZMod (E.q i))) ≠ 0 := neg_ne_zero.mpr h2ne
    apply Multiplicative.toAdd.injective
    change -(Multiplicative.toAdd (b i)) + -(Multiplicative.toAdd (b i)) =
      Multiplicative.toAdd (c i)
    have hbi : Multiplicative.toAdd (b i) =
        (- (2 : ZMod (E.q i)))⁻¹ * Multiplicative.toAdd (c i) := rfl
    rw [hbi]
    calc
      -((- (2 : ZMod (E.q i)))⁻¹ * Multiplicative.toAdd (c i)) +
          -((- (2 : ZMod (E.q i)))⁻¹ * Multiplicative.toAdd (c i))
        = (- (2 : ZMod (E.q i))) * ((- (2 : ZMod (E.q i)))⁻¹ * Multiplicative.toAdd (c i)) := by ring
      _ = Multiplicative.toAdd (c i) := mul_inv_cancel_left₀ hm2ne _
  have hV_le : ∀ v : E.V, SemidirectProduct.inl v ∈ N := by
    intro v
    rw [E.V_eq_prod_singleV v Finset.univ (fun _ hi => False.elim (hi (Finset.mem_univ _)))]
    refine hom_finset_prod_mem (SemidirectProduct.inl : E.V →* E.G) N Finset.univ _ fun i _ => ?_
    obtain ⟨x, hxN, hxr⟩ := hA_mem (E.genA i)
    have hxi_ne1 : x.right.left i ≠ 1 := by
      rw [hxr]
      change E.genA i i ≠ 1
      intro h1
      have hv1 := E.genA_val_self i
      have hv0 : (Multiplicative.toAdd (E.genA i i)).val = 0 := by rw [h1]; simp
      omega
    exact E.comm_forces_Vi hN hxN (by rw [hxr]) i hxi_ne1 (Multiplicative.toAdd v i)
  rw [eq_top_iff]
  intro z _
  have hright_mem : ∃ w ∈ N, w.right = z.right := by
    rcases z with ⟨vz, ⟨az, cz⟩⟩
    have hlt := ZMod.val_lt (Multiplicative.toAdd cz)
    have hcases : (Multiplicative.toAdd cz).val = 0 ∨ (Multiplicative.toAdd cz).val = 1 := by omega
    rcases hcases with h0 | h1
    · have hcz1 : cz = 1 := by
        apply Multiplicative.toAdd.injective
        exact (ZMod.val_eq_zero _).mp h0
      rw [hcz1]
      exact hA_mem az
    · have hcz_eq : cz = Multiplicative.ofAdd (1 : ZMod 2) := by
        apply Multiplicative.toAdd.injective
        have h1' : (1 : ZMod 2).val = 1 := by decide
        exact ZMod.val_injective 2 (h1.trans h1'.symm)
      obtain ⟨x, hxN, hxr⟩ := hA_mem (az * g.right.left⁻¹)
      refine ⟨x * g, N.mul_mem hxN hgN, ?_⟩
      change x.right * g.right = ⟨az, cz⟩
      rw [hxr, hcz_eq]
      apply SemidirectProduct.ext
      · change (az * g.right.left⁻¹) * E.invHom 1 g.right.left = az
        rw [map_one, MulAut.one_apply, inv_mul_cancel_right]
      · change 1 * g.right.right = Multiplicative.ofAdd (1 : ZMod 2)
        rw [one_mul, hgc_eq]
  obtain ⟨w, hwN, hwr⟩ := hright_mem
  have hdiff : z * w⁻¹ = SemidirectProduct.inl (z.left * (w.left)⁻¹) := by
    apply mul_right_cancel (b := w)
    rw [inv_mul_cancel_right]
    apply SemidirectProduct.ext
    · change z.left = z.left * w.left⁻¹ * E.ψ 1 w.left
      rw [map_one, MulAut.one_apply, inv_mul_cancel_right]
    · simp [hwr]
  have hzw : z * w⁻¹ ∈ N := by
    rw [hdiff]
    exact hV_le _
  simpa using N.mul_mem hzw hwN

private theorem normal_slice_full {N : Subgroup E.G} (hN : N.Normal) (i : E.ι)
    {u : E.F i} (hu0 : u ≠ 0) (huN : SemidirectProduct.inl (E.singleV i u) ∈ N) :
    ∀ y : E.F i, SemidirectProduct.inl (E.singleV i y) ∈ N := by
  let U : AddSubgroup (E.F i) :=
    { carrier := {y : E.F i | SemidirectProduct.inl (E.singleV i y) ∈ N}
      zero_mem' := by change SemidirectProduct.inl (E.singleV i 0) ∈ N; simp [E.singleV_zero]
      add_mem' := fun hx hy => by
        change SemidirectProduct.inl (E.singleV i _) ∈ N
        rw [← E.singleV_add, map_mul]
        exact N.mul_mem hx hy
      neg_mem' := fun hx => by
        change SemidirectProduct.inl (E.singleV i _) ∈ N
        rwa [CharTwo.neg_eq] }
  have hU_inv : ∀ y ∈ U, E.α i * y ∈ U := by
    intro y hyU
    let c : E.G := SemidirectProduct.inr (SemidirectProduct.inl (E.genA i))
    have hconj : c * SemidirectProduct.inl (E.singleV i y) * c⁻¹ ∈ N :=
      hN.conj_mem _ hyU c
    have heq : c * SemidirectProduct.inl (E.singleV i y) * c⁻¹ =
        SemidirectProduct.inl (E.singleV i (E.α i * y)) := by
      apply mul_right_cancel (b := c)
      rw [inv_mul_cancel_right]
      apply SemidirectProduct.ext
      · change (1 : E.V) * (E.ψ (SemidirectProduct.inl (E.genA i))) (E.singleV i y) =
          E.singleV i (E.α i * y) * E.ψ 1 1
        rw [one_mul, map_one, mul_one]
        apply Multiplicative.toAdd.injective; funext j
        have h1 := E.ψ_genA_pow i 1 (E.singleV i y) j
        rw [pow_one] at h1
        rw [h1]
        split_ifs with hji
        · subst hji; simp [singleV]
        · simp [singleV, hji]
      · simp
    rwa [heq] at hconj
  have hU_ne : U ≠ ⊥ := by
    intro hbot
    have hm : u ∈ U := huN
    rw [hbot, AddSubgroup.mem_bot] at hm
    exact hu0 hm
  have hU_top := escapeField_addSubgroup_eq_top_of_ne_bot (E.D i) U hU_inv hU_ne
  intro y
  have hy : y ∈ U := by rw [hU_top]; trivial
  exact hy

private theorem normal_class (N : Subgroup E.G) (hN : N.Normal) :
    N = ⊤ ∨ ∃ S T : Finset E.ι, S ⊆ T ∧ N = E.canonSub S T := by
  classical
  by_cases hC2 : ∃ g ∈ N, g.right.right ≠ 1
  · obtain ⟨g, hgN, hgc⟩ := hC2
    exact Or.inl (E.normal_eq_top_of_proj_c2 hN hgN hgc)
  · right
    push Not at hC2
    let T : Finset E.ι := Finset.univ.filter fun i =>
      SemidirectProduct.inl (E.singleV i 1) ∈ N
    let S : Finset E.ι := Finset.univ.filter fun i =>
      ∃ g ∈ N, g.right.left i ≠ 1
    have hST : S ⊆ T := by
      intro i hiS
      rw [Finset.mem_filter] at hiS ⊢
      refine ⟨Finset.mem_univ i, ?_⟩
      obtain ⟨g, hgN, hgi⟩ := hiS.2
      exact E.comm_forces_Vi hN hgN (hC2 g hgN) i hgi 1
    refine ⟨S, T, hST, ?_⟩
    have hT_full : ∀ i ∈ T, ∀ y : E.F i, SemidirectProduct.inl (E.singleV i y) ∈ N := by
      intro i hiT
      rw [Finset.mem_filter] at hiT
      exact E.normal_slice_full hN i one_ne_zero hiT.2
    -- Averaging split: `inl v ∈ N → ∀ i ∉ T, toAdd v i = 0`.
    have hNV_zero : ∀ {v : E.V}, SemidirectProduct.inl v ∈ N →
        ∀ i, i ∉ T → Multiplicative.toAdd v i = 0 := by
      intro v hvN i hiT
      by_contra hvi0
      let c : E.G := SemidirectProduct.inr (SemidirectProduct.inl (E.genA i))
      have hconj_pow : ∀ t : ℕ,
          SemidirectProduct.inl (((E.ψ (SemidirectProduct.inl (E.genA i))) ^ t) v) ∈ N := by
        intro t
        induction t with
        | zero => simpa using hvN
        | succ k ih =>
          have hstep := hN.conj_mem _ ih c
          have heq : c * SemidirectProduct.inl (((E.ψ (SemidirectProduct.inl (E.genA i))) ^ k) v) *
              c⁻¹ = SemidirectProduct.inl (((E.ψ (SemidirectProduct.inl (E.genA i))) ^ (k + 1)) v) := by
            apply mul_right_cancel (b := c)
            rw [inv_mul_cancel_right]
            apply SemidirectProduct.ext
            · change (1 : E.V) * (E.ψ (SemidirectProduct.inl (E.genA i)))
                (((E.ψ (SemidirectProduct.inl (E.genA i))) ^ k) v) =
                ((E.ψ (SemidirectProduct.inl (E.genA i))) ^ (k + 1)) v * E.ψ 1 1
              rw [one_mul, map_one, mul_one, pow_succ', MulAut.mul_apply]
            · simp
          rwa [heq] at hstep
      let w : E.V := ∏ t ∈ Finset.range (E.q i), ((E.ψ (SemidirectProduct.inl (E.genA i))) ^ t) v
      have hwN : SemidirectProduct.inl w ∈ N := by
        dsimp [w]
        exact hom_finset_prod_mem (SemidirectProduct.inl : E.V →* E.G) N _ _ fun t _ => hconj_pow t
      have hvw : v * w⁻¹ = E.singleV i (Multiplicative.toAdd v i) := by
        apply Multiplicative.toAdd.injective; funext k
        have hw_k : Multiplicative.toAdd w k =
            ∑ t ∈ Finset.range (E.q i),
              Multiplicative.toAdd (((E.ψ (SemidirectProduct.inl (E.genA i))) ^ t) v) k := by
          dsimp [w]
          exact Finset.sum_apply k (Finset.range (E.q i))
            (fun t => Multiplicative.toAdd (((E.ψ (SemidirectProduct.inl (E.genA i))) ^ t) v))
        change Multiplicative.toAdd v k + -(Multiplicative.toAdd w k) = _
        rw [hw_k]
        simp_rw [E.ψ_genA_pow i _ v k]
        split_ifs with hki
        · subst hki
          have hsum0 : ∑ t ∈ Finset.range (E.q k), (E.α k) ^ t = 0 :=
            escapeRoot_sum_eq_zero (E.D k)
          rw [← Finset.sum_mul, hsum0, zero_mul, neg_zero, add_zero]
          simp [singleV]
        · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hqi_odd : (E.q i : E.F k) = 1 := by
            have hnot2 : ¬ (2 ∣ E.q i) := fun h2 =>
              E.hq2 i (((E.hq i).eq_one_or_self_of_dvd 2 h2).resolve_left (by omega)).symm
            have hmod : E.q i % 2 = 1 := by omega
            have hcast : (E.q i : E.F k) = ((E.q i % 2 : ℕ) : E.F k) := by
              conv_lhs => rw [← Nat.div_add_mod (E.q i) 2]
              push_cast
              have h2zero : (2 : E.F k) = 0 := CharP.cast_eq_zero (E.F k) 2
              rw [h2zero, zero_mul, zero_add]
            rw [hcast, hmod, Nat.cast_one]
          rw [hqi_odd, one_mul, add_neg_cancel]
          simp [singleV, hki]
      have hsingN : SemidirectProduct.inl (E.singleV i (Multiplicative.toAdd v i)) ∈ N := by
        rw [← hvw, map_mul, map_inv]
        exact N.mul_mem hvN (N.inv_mem hwN)
      have h1N := E.normal_slice_full hN i hvi0 hsingN 1
      exact hiT (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1N⟩)
    -- `N ≤ canonSub S T` by raising `g ∈ N` to the odd power `M = ∏ j ∈ S, q j`.
    have hN_le : N ≤ E.canonSub S T := by
      intro g hgN
      have hgc : g.right.right = 1 := hC2 g hgN
      have hga : ∀ i, i ∉ S → g.right.left i = 1 := by
        intro i hiS
        by_contra hne1
        exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, g, hgN, hne1⟩)
      refine ⟨fun i hiT => ?_, hgc, hga⟩
      have hiS : i ∉ S := fun h => hiT (hST h)
      let M : ℕ := ∏ j ∈ S, E.q j
      have hM_odd : Odd M := by
        dsimp [M]
        refine Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one fun j _ => ?_
        have hnot2 : ¬ (2 ∣ E.q j) := fun h2 =>
          E.hq2 j (((E.hq j).eq_one_or_self_of_dvd 2 h2).resolve_left (by omega)).symm
        exact Nat.odd_iff.mpr (by omega)
      have hg_pow : ∀ m : ℕ,
          (g ^ m).right = ⟨g.right.left ^ m, 1⟩ ∧
          Multiplicative.toAdd (g ^ m).left i = m • Multiplicative.toAdd g.left i := by
        intro m
        induction m with
        | zero =>
          refine ⟨SemidirectProduct.ext (by simp) (by simp), by simp⟩
        | succ k ih =>
          rcases ih with ⟨ihr, ihl⟩
          rw [pow_succ']
          have hgr : g.right = SemidirectProduct.inl g.right.left :=
            SemidirectProduct.ext rfl hgc
          refine ⟨?_, ?_⟩
          · change g.right * (g ^ k).right = ⟨g.right.left ^ (k + 1), 1⟩
            rw [ihr, hgr]
            apply SemidirectProduct.ext
            · change g.right.left * E.invHom 1 (g.right.left ^ k) = g.right.left ^ (k + 1)
              rw [map_one, MulAut.one_apply, ← pow_succ']
            · change (1 : C2Type) * 1 = 1
              exact mul_one 1
          · change Multiplicative.toAdd g.left i +
              Multiplicative.toAdd (E.ψ g.right (g ^ k).left) i = _
            rw [hgr, E.ψ_inl]
            change Multiplicative.toAdd g.left i +
              (E.α i) ^ (Multiplicative.toAdd (g.right.left i)).val *
                Multiplicative.toAdd (g ^ k).left i = _
            rw [hga i hiS, ihl]
            change Multiplicative.toAdd g.left i +
              (E.α i) ^ (0 : ZMod (E.q i)).val * (k • Multiplicative.toAdd g.left i) = _
            rw [ZMod.val_zero, pow_zero, one_mul, succ_nsmul']
      have hM_right : (g ^ M).right = 1 := by
        rw [(hg_pow M).1]
        apply SemidirectProduct.ext
        · funext j
          change (g.right.left j) ^ M = 1
          by_cases hjS : j ∈ S
          · obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem E.q hjS
            dsimp only [M]
            rw [hr, pow_mul]
            have hqj_pow : (g.right.left j) ^ (E.q j) = 1 := by
              apply Multiplicative.toAdd.injective
              change E.q j • Multiplicative.toAdd (g.right.left j) = 0
              simp [nsmul_eq_mul]
            rw [hqj_pow, one_pow]
          · rw [hga j hjS, one_pow]
        · rfl
      have hM_eq_inl : g ^ M = SemidirectProduct.inl (g ^ M).left :=
        SemidirectProduct.ext rfl hM_right
      have hM_inl_mem : SemidirectProduct.inl (g ^ M).left ∈ N := by
        rw [← hM_eq_inl]
        exact N.pow_mem hgN M
      have hM_zero : Multiplicative.toAdd (g ^ M).left i = 0 := hNV_zero hM_inl_mem i hiT
      rw [(hg_pow M).2] at hM_zero
      obtain ⟨t, ht⟩ := hM_odd
      rw [ht, add_nsmul, one_nsmul, mul_nsmul] at hM_zero
      have h2zero : 2 • Multiplicative.toAdd g.left i = 0 := by
        rw [two_nsmul]
        exact CharTwo.add_self_eq_zero _
      rw [h2zero, smul_zero, zero_add] at hM_zero
      exact hM_zero
    -- `canonSub S T ≤ N`.
    have hle_N : E.canonSub S T ≤ N := by
      have hS_gen : ∀ i ∈ S, ∀ x : Multiplicative (ZMod (E.q i)),
          SemidirectProduct.inr (SemidirectProduct.inl (E.singleA i x)) ∈ N := by
        intro i hiS x
        rw [Finset.mem_filter] at hiS
        obtain ⟨g, hgN, hgi_ne1⟩ := hiS.2
        have hg_in_canon : g ∈ E.canonSub S T := hN_le hgN
        have hgl_mem : SemidirectProduct.inl g.left ∈ N := by
          rw [E.V_eq_prod_singleV g.left T hg_in_canon.1]
          exact hom_finset_prod_mem (SemidirectProduct.inl : E.V →* E.G) N T _
            fun j hjT => hT_full j hjT (Multiplicative.toAdd g.left j)
        have hpure_mem : SemidirectProduct.inr (SemidirectProduct.inl g.right.left) ∈ N := by
          have heq : SemidirectProduct.inl g.left⁻¹ * g =
              SemidirectProduct.inr (SemidirectProduct.inl g.right.left) := by
            apply SemidirectProduct.ext
            · change g.left⁻¹ * E.ψ 1 g.left = 1
              rw [map_one, MulAut.one_apply, inv_mul_cancel]
            · apply SemidirectProduct.ext
              · simp
              · simp [hg_in_canon.2.1]
          rw [← heq, map_inv]
          exact N.mul_mem (N.inv_mem hgl_mem) hgN
        let P : ℕ := ∏ j ∈ Finset.univ.erase i, E.q j
        have hcop : Nat.Coprime (E.q i) P := by
          dsimp [P]
          refine Nat.Coprime.prod_right fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          exact ((E.hq i).coprime_iff_not_dvd).mpr fun hdvd =>
            hji (E.hq_inj (((E.hq j).eq_one_or_self_of_dvd (E.q i) hdvd).resolve_left (E.hq i).ne_one).symm)
        have : Fact (E.q i).Prime := ⟨E.hq i⟩
        have hgi_add_ne0 : Multiplicative.toAdd (g.right.left i) ≠ 0 :=
          fun h0 => hgi_ne1 (Multiplicative.toAdd.injective h0)
        have hP_ne0 : (P : ZMod (E.q i)) ≠ 0 := by
          intro h0
          have hdvd : E.q i ∣ P := (ZMod.natCast_eq_zero_iff P (E.q i)).mp h0
          have h1 := Nat.dvd_gcd (dvd_refl (E.q i)) hdvd
          rw [hcop.gcd_eq_one] at h1
          exact (E.hq i).ne_one (Nat.dvd_one.mp h1)
        let c_zmod : ZMod (E.q i) :=
          ((P : ZMod (E.q i)) * Multiplicative.toAdd (g.right.left i))⁻¹ * Multiplicative.toAdd x
        have hpow_eq : (SemidirectProduct.inr (SemidirectProduct.inl g.right.left) : E.G) ^
            (c_zmod.val * P) =
            SemidirectProduct.inr (SemidirectProduct.inl (E.singleA i x)) := by
          rw [← map_pow, ← map_pow]
          congr 2
          funext j
          by_cases hji : j = i
          · subst hji
            apply Multiplicative.toAdd.injective
            change (c_zmod.val * P) • Multiplicative.toAdd (g.right.left j) =
              Multiplicative.toAdd (E.singleA j x j)
            have hsing : E.singleA j x j = x := by simp [singleA]
            rw [hsing, nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val]
            dsimp [c_zmod]
            rw [mul_assoc, mul_right_comm,
              inv_mul_cancel₀ (mul_ne_zero hP_ne0 hgi_add_ne0), one_mul]
          · have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
            obtain ⟨t, ht⟩ := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem E.q hj_mem) c_zmod.val
            change (g.right.left j) ^ (c_zmod.val * P) = E.singleA i x j
            have hsing : E.singleA i x j = 1 := by simp [singleA, hji]
            rw [hsing, ht, pow_mul]
            have hqj_pow : (g.right.left j) ^ (E.q j) = 1 := by
              apply Multiplicative.toAdd.injective
              change E.q j • Multiplicative.toAdd (g.right.left j) = 0
              simp [nsmul_eq_mul]
            rw [hqj_pow, one_pow]
        rw [← hpow_eq]
        exact N.pow_mem hpure_mem (c_zmod.val * P)
      rintro ⟨v, ⟨a, c⟩⟩ ⟨hv, hc, ha⟩
      change c = 1 at hc
      subst hc
      have hdecomp : (⟨v, ⟨a, 1⟩⟩ : E.G) =
          SemidirectProduct.inl v * SemidirectProduct.inr (SemidirectProduct.inl a) :=
        SemidirectProduct.ext (by simp) (by simp)
      rw [hdecomp]
      refine N.mul_mem ?_ ?_
      · rw [E.V_eq_prod_singleV v T hv]
        exact hom_finset_prod_mem (SemidirectProduct.inl : E.V →* E.G) N T _
          fun j hjT => hT_full j hjT (Multiplicative.toAdd v j)
      · rw [E.A_eq_prod_singleA a S ha]
        exact hom_finset_prod_mem
          ((SemidirectProduct.inr : E.H →* E.G).comp (SemidirectProduct.inl : E.A →* E.H))
          N S _ fun j hjS => hS_gen j hjS (a j)
    exact le_antisymm hN_le hle_N

private theorem odd_prod (S : Finset E.ι) : ¬ (2 ∣ ∏ i ∈ S, E.q i) := by
  intro h2
  obtain ⟨i, _, hi2⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp h2
  exact E.hq2 i (((E.hq i).eq_one_or_self_of_dvd 2 hi2).resolve_left (by omega)).symm

private theorem canonSub_ne_top_card (S T : Finset E.ι) :
    Nat.card (E.canonSub S T) ≠ Nat.card E.G := by
  intro hcard
  rw [E.canonSub_card S T, E.card_G] at hcard
  have hprod_ne0 : ∀ U : Finset E.ι, ∏ i ∈ U, E.q i ≠ 0 :=
    fun U => Finset.prod_ne_zero_iff.mpr fun i _ => (E.hq i).ne_zero
  have hfac := congrArg (fun n => n.factorization 2) hcard
  rw [Nat.factorization_mul (pow_ne_zero _ (by omega)) (hprod_ne0 S),
    Nat.factorization_mul (pow_ne_zero _ (by omega)) (hprod_ne0 Finset.univ),
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_two,
    Finsupp.single_eq_same, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (E.odd_prod S),
    Nat.factorization_eq_zero_of_not_dvd (E.odd_prod Finset.univ),
    add_zero, add_zero] at hfac
  have hle : ∑ i ∈ T, 2 * E.h i ≤ ∑ i : E.ι, 2 * E.h i :=
    Finset.sum_le_univ_sum_of_nonneg fun i => Nat.zero_le _
  omega

private theorem hasPropertyD_G
    (hsum_inj : Function.Injective (fun T : Finset E.ι => ∑ i ∈ T, 2 * E.h i)) :
    HasPropertyD E.G := by
  have hcard_eq_implies : ∀ {S₁ T₁ S₂ T₂ : Finset E.ι},
      2 ^ (∑ i ∈ T₁, 2 * E.h i) * ∏ i ∈ S₁, E.q i =
        2 ^ (∑ i ∈ T₂, 2 * E.h i) * ∏ i ∈ S₂, E.q i →
      S₁ = S₂ ∧ T₁ = T₂ := by
    intro S₁ T₁ S₂ T₂ hcard
    have hprod_ne0 : ∀ S : Finset E.ι, ∏ i ∈ S, E.q i ≠ 0 :=
      fun S => Finset.prod_ne_zero_iff.mpr fun i _ => (E.hq i).ne_zero
    have hv2_eq : ∑ i ∈ T₁, 2 * E.h i = ∑ i ∈ T₂, 2 * E.h i := by
      have hfac := congrArg (fun n => n.factorization 2) hcard
      rw [Nat.factorization_mul (pow_ne_zero _ (by omega)) (hprod_ne0 S₁),
        Nat.factorization_mul (pow_ne_zero _ (by omega)) (hprod_ne0 S₂),
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_two,
        Finsupp.single_eq_same, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (E.odd_prod S₁),
        Nat.factorization_eq_zero_of_not_dvd (E.odd_prod S₂),
        add_zero, add_zero] at hfac
      exact hfac
    have hT_eq : T₁ = T₂ := hsum_inj hv2_eq
    rw [hT_eq] at hcard
    have hprod_eq : ∏ i ∈ S₁, E.q i = ∏ i ∈ S₂, E.q i :=
      Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < 2) _) hcard
    have hS_eq : S₁ = S₂ := by
      ext i
      constructor
      · intro hi1
        have hdvd : E.q i ∣ ∏ j ∈ S₂, E.q j := by
          rw [← hprod_eq]; exact Finset.dvd_prod_of_mem E.q hi1
        obtain ⟨j, hj2, hqij⟩ := ((E.hq i).prime.dvd_finsetProd_iff _).mp hdvd
        have heq := ((E.hq j).eq_one_or_self_of_dvd (E.q i) hqij).resolve_left (E.hq i).ne_one
        rwa [E.hq_inj heq]
      · intro hi2
        have hdvd : E.q i ∣ ∏ j ∈ S₁, E.q j := by
          rw [hprod_eq]; exact Finset.dvd_prod_of_mem E.q hi2
        obtain ⟨j, hj1, hqij⟩ := ((E.hq i).prime.dvd_finsetProd_iff _).mp hdvd
        have heq := ((E.hq j).eq_one_or_self_of_dvd (E.q i) hqij).resolve_left (E.hq i).ne_one
        rwa [E.hq_inj heq]
    exact ⟨hS_eq, hT_eq⟩
  intro N₁ N₂ hN₁ hN₂ hcard
  rcases E.normal_class N₁ hN₁ with rfl | ⟨S₁, T₁, _, rfl⟩
  · rcases E.normal_class N₂ hN₂ with rfl | ⟨S₂, T₂, _, rfl⟩
    · rfl
    · exfalso
      rw [Subgroup.card_top] at hcard
      exact E.canonSub_ne_top_card S₂ T₂ hcard.symm
  · rcases E.normal_class N₂ hN₂ with rfl | ⟨S₂, T₂, _, rfl⟩
    · exfalso
      rw [Subgroup.card_top] at hcard
      exact E.canonSub_ne_top_card S₁ T₁ hcard
    · rw [E.canonSub_card S₁ T₁, E.canonSub_card S₂ T₂] at hcard
      obtain ⟨rfl, rfl⟩ := hcard_eq_implies hcard
      rfl

private theorem not_all_sylow_cyclic (hι : 2 ≤ Fintype.card E.ι) :
    ¬ (∀ (p : ℕ) [Fact p.Prime] (P : Sylow p E.G), IsCyclic (P : Subgroup E.G)) := by
  intro hall
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let V0 : Subgroup E.G := (SemidirectProduct.inl : E.V →* E.G).range
  have hV0_card : Nat.card V0 = 2 ^ (∑ i : E.ι, 2 * E.h i) := by
    let eV0 : E.V ≃ V0 := Equiv.ofBijective (SemidirectProduct.inl : E.V →* E.G).rangeRestrict
      ⟨fun _ _ hxy => SemidirectProduct.inl_injective (congrArg Subtype.val hxy),
        MonoidHom.rangeRestrict_surjective _⟩
    rw [← Nat.card_congr eV0, E.card_V]
  have hV0_p : IsPGroup 2 V0 := by
    rw [IsPGroup.iff_card]
    exact ⟨∑ i : E.ι, 2 * E.h i, hV0_card⟩
  obtain ⟨P, hV0P⟩ := hV0_p.exists_le_sylow
  have hP_cyc : IsCyclic (P : Subgroup E.G) := hall 2 P
  have hV0_cyc : IsCyclic V0 :=
    isCyclic_of_injective (Subgroup.inclusion hV0P) (Subgroup.inclusion_injective hV0P)
  have hV0_sq : ∀ x : V0, x ^ 2 = 1 := by
    rintro ⟨_, ⟨v, rfl⟩⟩
    apply Subtype.ext
    change (SemidirectProduct.inl v : E.G) ^ 2 = 1
    rw [← map_pow, E.V_sq v, map_one]
  have hle2 := nat_card_le_two_of_isCyclic_sq_eq_one hV0_cyc hV0_sq
  rw [hV0_card] at hle2
  have hsum_ge4 : 4 ≤ ∑ i : E.ι, 2 * E.h i := by
    have hge2 : ∀ i : E.ι, 2 ≤ 2 * E.h i := fun i => by have := E.hh i; omega
    calc
      4 = 2 * 2 := by norm_num
      _ ≤ Fintype.card E.ι * 2 := Nat.mul_le_mul_right 2 hι
      _ = ∑ _i : E.ι, 2 := by simp
      _ ≤ ∑ i : E.ι, 2 * E.h i := Finset.sum_le_sum fun i _ => hge2 i
  have hpow_ge : 2 ^ 4 ≤ 2 ^ (∑ i : E.ι, 2 * E.h i) := Nat.pow_le_pow_right (by omega) hsum_ge4
  omega

private theorem not_proper_normal_hall :
    ¬ (∃ N : Subgroup E.G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧
        (Nat.card N).Coprime (Nat.card (E.G ⧸ N))) := by
  rintro ⟨N, hN, hNbot, hNtop, hcop⟩
  rcases E.normal_class N hN with rfl | ⟨S, T, hST, rfl⟩
  · exact hNtop rfl
  · have hTne : T.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hSempty : S = ∅ := Finset.subset_empty.mp (hempty ▸ hST)
      apply hNbot
      have hcard1 : Nat.card (E.canonSub S T) = 1 := by
        rw [E.canonSub_card, hSempty, hempty]; simp
      exact Subgroup.card_eq_one.mp hcard1
    obtain ⟨i₀, hi₀T⟩ := hTne
    have h2_dvd_N : 2 ∣ Nat.card (E.canonSub S T) := by
      rw [E.canonSub_card]
      refine dvd_mul_of_dvd_left ?_ _
      have hpos : 1 ≤ ∑ i ∈ T, 2 * E.h i := by
        calc
          1 ≤ 2 * E.h i₀ := by have := E.hh i₀; omega
          _ ≤ ∑ i ∈ T, 2 * E.h i :=
            Finset.single_le_sum (f := fun i => 2 * E.h i) (fun _ _ => Nat.zero_le _) hi₀T
      exact dvd_pow_self 2 (by omega)
    have h2_dvd_Q : 2 ∣ Nat.card (E.G ⧸ E.canonSub S T) := by
      have hmul : Nat.card (E.canonSub S T) * Nat.card (E.G ⧸ E.canonSub S T) = Nat.card E.G := by
        rw [← Subgroup.index_eq_card, mul_comm]
        exact Subgroup.index_mul_card (E.canonSub S T)
      rw [E.canonSub_card, E.card_G] at hmul
      have hsum_le : ∑ i ∈ T, 2 * E.h i ≤ ∑ i : E.ι, 2 * E.h i :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hprod_ne0 : ∏ i ∈ S, E.q i ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => (E.hq i).ne_zero
      have hQne0 : Nat.card (E.G ⧸ E.canonSub S T) ≠ 0 := Nat.card_pos.ne'
      have hfac := congrArg (fun n => n.factorization 2) hmul
      rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by omega)) hprod_ne0) hQne0,
        Nat.factorization_mul (pow_ne_zero _ (by omega)) hprod_ne0,
        Nat.factorization_mul (pow_ne_zero _ (by omega))
          (Finset.prod_ne_zero_iff.mpr fun i _ => (E.hq i).ne_zero),
        Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_two,
        Finsupp.single_eq_same, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (E.odd_prod S),
        Nat.factorization_eq_zero_of_not_dvd (E.odd_prod Finset.univ),
        add_zero, add_zero] at hfac
      have hQv2 : 1 ≤ (Nat.card (E.G ⧸ E.canonSub S T)).factorization 2 := by omega
      exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hQne0).mpr hQv2
    have hdvd1 := Nat.dvd_gcd h2_dvd_N h2_dvd_Q
    rw [hcop.gcd_eq_one] at hdvd1
    omega

private theorem min_single (i : E.ι) : IsMinimalNormal (E.canonSub ∅ {i}) := by
  refine ⟨E.canonSub_normal (Finset.empty_subset _), ?_, fun K hK hKlt => ?_⟩
  · intro hbot
    have h1 : Nat.card (E.canonSub ∅ {i}) = 1 := by rw [hbot]; exact Subgroup.card_bot
    rw [E.canonSub_card] at h1
    simp only [Finset.sum_singleton, Finset.prod_empty, mul_one] at h1
    have hgt1 : 1 < 2 ^ (2 * E.h i) := one_lt_pow₀ (by omega) (by have := E.hh i; omega)
    omega
  · rcases E.normal_class K hK with rfl | ⟨S, T, hST, rfl⟩
    · exact False.elim (not_top_lt hKlt)
    · have hTsub : T ⊆ {i} := by
        intro j hjT
        by_contra hji
        have hmem : SemidirectProduct.inl (E.singleV j 1) ∈ E.canonSub S T := by
          refine ⟨fun k hk => ?_, rfl, fun _ _ => rfl⟩
          change (if hkj : k = j then hkj ▸ (1 : E.F j) else 0) = 0
          split_ifs with hkj
          · subst hkj; exact False.elim (hk hjT)
          · rfl
        have hmem' := hKlt.le hmem
        have h0 := hmem'.1 j hji
        change (if hjj : j = j then (1 : E.F j) else 0) = 0 at h0
        simp at h0
      have hSempty : S = ∅ := by
        by_contra hSne
        obtain ⟨j, hjS⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
        have hmem : SemidirectProduct.inr (SemidirectProduct.inl (E.genA j)) ∈ E.canonSub S T := by
          refine ⟨fun _ _ => rfl, rfl, fun k hk => ?_⟩
          change E.genA j k = 1
          exact E.genA_ne (fun h => hk (h ▸ hjS))
        have hmem' := hKlt.le hmem
        have h1 := hmem'.2.2 j (by simp)
        change E.genA j j = 1 at h1
        have hv1 := E.genA_val_self j
        have hv0 : (Multiplicative.toAdd (E.genA j j)).val = 0 := by rw [h1]; simp
        omega
      rw [hSempty]
      rcases Finset.subset_singleton_iff.mp hTsub with rfl | rfl
      · exact Subgroup.card_eq_one.mp (by rw [E.canonSub_card]; simp)
      · rw [hSempty] at hKlt
        exact False.elim (lt_irrefl _ hKlt)

private theorem min_class (hι : 2 ≤ Fintype.card E.ι) (N : Subgroup E.G)
    (hNmin : IsMinimalNormal N) : ∃ i : E.ι, N = E.canonSub ∅ {i} := by
  rcases hNmin with ⟨hN, hNbot, hNmin⟩
  rcases E.normal_class N hN with rfl | ⟨S, T, hST, rfl⟩
  · exfalso
    obtain ⟨i₀⟩ : Nonempty E.ι := Fintype.card_pos_iff.mp (by omega)
    have hlt : E.canonSub ∅ {i₀} < ⊤ := by
      refine lt_top_iff_ne_top.mpr fun htop => ?_
      have := congrArg (fun M : Subgroup E.G => Nat.card M) htop
      rw [Subgroup.card_top] at this
      exact E.canonSub_ne_top_card ∅ {i₀} this
    have hbot := hNmin _ (E.canonSub_normal (Finset.empty_subset _)) hlt
    exact (E.min_single i₀).2.1 hbot
  · have hTne : T.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hSempty : S = ∅ := Finset.subset_empty.mp (hempty ▸ hST)
      exact hNbot (Subgroup.card_eq_one.mp (by rw [E.canonSub_card, hSempty, hempty]; simp))
    obtain ⟨i, hiT⟩ := hTne
    have hle : E.canonSub ∅ {i} ≤ E.canonSub S T := by
      rintro g ⟨hv, hc, ha⟩
      exact ⟨fun k hk => hv k (fun h => hk (Finset.singleton_subset_iff.mpr hiT h)), hc,
        fun k _ => ha k (by simp)⟩
    refine ⟨i, ?_⟩
    by_contra hne
    have hlt : E.canonSub ∅ {i} < E.canonSub S T := lt_of_le_of_ne hle (Ne.symm hne)
    have hbot := hNmin _ (E.canonSub_normal (Finset.empty_subset _)) hlt
    exact (E.min_single i).2.1 hbot

private theorem not_unique_min (hι : 2 ≤ Fintype.card E.ι) :
    ¬ (∃ N : Subgroup E.G, IsMinimalNormal N ∧ ∀ M : Subgroup E.G, IsMinimalNormal M → M = N) := by
  rintro ⟨N, _, huniq⟩
  obtain ⟨i, j, hij⟩ : ∃ i j : E.ι, i ≠ j := Fintype.exists_pair_of_one_lt_card (by omega)
  have heq : E.canonSub ∅ {i} = E.canonSub ∅ {j} :=
    (huniq _ (E.min_single i)).trans (huniq _ (E.min_single j)).symm
  have hmem : SemidirectProduct.inl (E.singleV i 1) ∈ E.canonSub ∅ {i} := by
    refine ⟨fun k hk => ?_, rfl, fun _ _ => rfl⟩
    change (if hki : k = i then hki ▸ (1 : E.F i) else 0) = 0
    split_ifs with hki
    · subst hki; exact False.elim (hk (Finset.mem_singleton_self k))
    · rfl
  rw [heq] at hmem
  have h0 := hmem.1 i (by simp [hij])
  change (if hii : i = i then (1 : E.F i) else 0) = 0 at h0
  simp at h0

private theorem not_thm54 (hι : 2 ≤ Fintype.card E.ι)
    (hdiv_kill : ∀ i : E.ι, ∃ K_T : Finset E.ι, i ∉ K_T ∧ 2 * E.h i ≤ ∑ j ∈ K_T, 2 * E.h j) :
    ¬ (∃ N : Subgroup E.G, IsMinimalNormal N ∧
        ∀ K : Subgroup E.G, K.Normal → K ⊓ N = ⊥ → ¬ (Nat.card N ∣ Nat.card K)) := by
  rintro ⟨N, hNmin, hpeel⟩
  obtain ⟨i, rfl⟩ := E.min_class hι N hNmin
  obtain ⟨K_T, hiKT, hle_dim⟩ := hdiv_kill i
  have hKnorm : (E.canonSub ∅ K_T).Normal := E.canonSub_normal (Finset.empty_subset _)
  have hdisj : E.canonSub ∅ K_T ⊓ E.canonSub ∅ {i} = ⊥ := by
    rw [eq_bot_iff]
    rintro g ⟨⟨hvK, hcK, haK⟩, ⟨hvI, _, _⟩⟩
    change g = 1
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective; funext j
      by_cases hji : j = i
      · subst hji; exact hvK j hiKT
      · exact hvI j (by simp [hji])
    · apply SemidirectProduct.ext
      · funext j; exact haK j (by simp)
      · exact hcK
  have hdvd : Nat.card (E.canonSub ∅ {i}) ∣ Nat.card (E.canonSub ∅ K_T) := by
    rw [E.canonSub_card, E.canonSub_card]
    simp only [Finset.sum_singleton, Finset.prod_empty, mul_one]
    exact Nat.pow_dvd_pow 2 hle_dim
  exact hpeel (E.canonSub ∅ K_T) hKnorm hdisj hdvd

end EscapeSpec

/-- **General Parametric Escape Theorem**:
For any finite index type `ι` (`2 ≤ Fintype.card ι`) and pairwise distinct odd primes `q : ι → ℕ`
with even multiplicative orders `orderOf (2 : ZMod (q i)) = 2 * h i` (`h i ≥ 1`), if:
1. the subset-sum map `T ↦ ∑ i ∈ T, 2 * h i` is injective on `Finset ι`; and
2. for every `i : ι`, there exists `K_T : Finset ι` with `i ∉ K_T` and
   `2 * h i ≤ ∑ j ∈ K_T, 2 * h j`,
then there exists a finite solvable group `G` of exact order
`2 ^ (1 + ∑ i, 2 * h i) * ∏ i, q i` with property `D` that simultaneously escapes all four of
Das's structural criteria (`arXiv:2611.36043v1`, Proposition 4.1, Theorem 5.1 / Remark 5.2,
Theorem 5.4, and Theorem 6.1). -/
theorem exists_solvable_propertyD_escaping_das_criteria
    {ι : Type} [Fintype ι] [DecidableEq ι] (hι : 2 ≤ Fintype.card ι)
    (q h : ι → ℕ)
    (hq : ∀ i, (q i).Prime)
    (hq2 : ∀ i, q i ≠ 2)
    (hq_inj : Function.Injective q)
    (hh : ∀ i, 1 ≤ h i)
    (hord : ∀ i, orderOf (2 : ZMod (q i)) = 2 * h i)
    (hsum_inj : Function.Injective (fun T : Finset ι => ∑ i ∈ T, 2 * h i))
    (hdiv_kill : ∀ i : ι, ∃ K_T : Finset ι, i ∉ K_T ∧ 2 * h i ≤ ∑ j ∈ K_T, 2 * h j) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nat.card G = 2 ^ (1 + ∑ i : ι, 2 * h i) * ∏ i : ι, q i ∧
      Group.IsSolvable G ∧
      HasPropertyD G ∧
      ¬ (∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic (P : Subgroup G)) ∧
      ¬ (∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧
          (Nat.card N).Coprime (Nat.card (G ⧸ N))) ∧
      ¬ (∃ N : Subgroup G, IsMinimalNormal N ∧ ∀ M : Subgroup G, IsMinimalNormal M → M = N) ∧
      ¬ (∃ N : Subgroup G, IsMinimalNormal N ∧
          ∀ K : Subgroup G, K.Normal → K ⊓ N = ⊥ → ¬ (Nat.card N ∣ Nat.card K)) := by
  let E : EscapeSpec :=
    { ι := ι
      q := q
      h := h
      hq := hq
      hq2 := hq2
      hq_inj := hq_inj
      hh := hh
      hord := hord
      D := fun i => Classical.choice (exists_escapeFieldData (hq i) (hq2 i) (hord i)) }
  exact ⟨E.G, inferInstance, E.instFiniteG, E.card_G, E.instSolvableG,
    E.hasPropertyD_G hsum_inj, E.not_all_sylow_cyclic hι, E.not_proper_normal_hall,
    E.not_unique_min hι, E.not_thm54 hι hdiv_kill⟩

end EscapeGroup

section ConcreteInstance

private def escapePrimes : Fin 3 → ℕ
  | 0 => 5
  | 1 => 17
  | 2 => 11

private def escapeHalfDims : Fin 3 → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 5

private theorem orderOf_two_mod_5 : orderOf (2 : ZMod 5) = 4 := by
  have hpow : (2 : ZMod 5) ^ 4 = 1 := by decide
  have hdvd : orderOf (2 : ZMod 5) ∣ 4 := orderOf_dvd_of_pow_eq_one hpow
  have hpos : 0 < orderOf (2 : ZMod 5) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by omega, hpow⟩)
  have hle : orderOf (2 : ZMod 5) ≤ 4 := Nat.le_of_dvd (by omega) hdvd
  have hne1 : (2 : ZMod 5) ^ 1 ≠ 1 := by decide
  have hne2 : (2 : ZMod 5) ^ 2 ≠ 1 := by decide
  have h1 := pow_orderOf_eq_one (2 : ZMod 5)
  interval_cases orderOf (2 : ZMod 5)
  · exact False.elim (hne1 h1)
  · exact False.elim (hne2 h1)
  · omega
  · rfl

private theorem orderOf_two_mod_17 : orderOf (2 : ZMod 17) = 8 := by
  have hpow : (2 : ZMod 17) ^ 8 = 1 := by decide
  have hdvd : orderOf (2 : ZMod 17) ∣ 8 := orderOf_dvd_of_pow_eq_one hpow
  have hpos : 0 < orderOf (2 : ZMod 17) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨8, by omega, hpow⟩)
  have hle : orderOf (2 : ZMod 17) ≤ 8 := Nat.le_of_dvd (by omega) hdvd
  have hne1 : (2 : ZMod 17) ^ 1 ≠ 1 := by decide
  have hne2 : (2 : ZMod 17) ^ 2 ≠ 1 := by decide
  have hne4 : (2 : ZMod 17) ^ 4 ≠ 1 := by decide
  have h1 := pow_orderOf_eq_one (2 : ZMod 17)
  interval_cases orderOf (2 : ZMod 17)
  · exact False.elim (hne1 h1)
  · exact False.elim (hne2 h1)
  · omega
  · exact False.elim (hne4 h1)
  · omega
  · omega
  · omega
  · rfl

private theorem orderOf_two_mod_11 : orderOf (2 : ZMod 11) = 10 := by
  have hpow : (2 : ZMod 11) ^ 10 = 1 := by decide
  have hdvd : orderOf (2 : ZMod 11) ∣ 10 := orderOf_dvd_of_pow_eq_one hpow
  have hpos : 0 < orderOf (2 : ZMod 11) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨10, by omega, hpow⟩)
  have hle : orderOf (2 : ZMod 11) ≤ 10 := Nat.le_of_dvd (by omega) hdvd
  have hne1 : (2 : ZMod 11) ^ 1 ≠ 1 := by decide
  have hne2 : (2 : ZMod 11) ^ 2 ≠ 1 := by decide
  have hne5 : (2 : ZMod 11) ^ 5 ≠ 1 := by decide
  have h1 := pow_orderOf_eq_one (2 : ZMod 11)
  interval_cases orderOf (2 : ZMod 11)
  · exact False.elim (hne1 h1)
  · exact False.elim (hne2 h1)
  · omega
  · omega
  · exact False.elim (hne5 h1)
  · omega
  · omega
  · omega
  · omega
  · rfl

/-- **Solvable property-`D` group not covered by Das's four structural criteria (`arXiv:2611.36043v1`)**:
There exists a finite solvable group `G` (of exact order `2^23 * 5 * 17 * 11 = 7,843,348,480`)
with property `D` that simultaneously fails:
1. Proposition 4.1 (not all Sylow subgroups are cyclic);
2. Theorem 5.1 (Case 1) / Remark 5.2 (no nontrivial proper normal Hall subgroup);
3. Theorem 5.1 (Case 2) / Theorem 6.1 (no unique minimal normal subgroup, hence not a Frobenius
   group with minimal normal Frobenius kernel);
4. Theorem 5.4 (every minimal normal subgroup `N` has a normal subgroup `K` meeting `N` trivially
   with `|N| ∣ |K|`). -/
theorem exists_solvable_propertyD_escaping_all_das_criteria :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nat.card G = 2 ^ 23 * 5 * 17 * 11 ∧
      Group.IsSolvable G ∧
      HasPropertyD G ∧
      ¬ (∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic (P : Subgroup G)) ∧
      ¬ (∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧
          (Nat.card N).Coprime (Nat.card (G ⧸ N))) ∧
      ¬ (∃ N : Subgroup G, IsMinimalNormal N ∧ ∀ M : Subgroup G, IsMinimalNormal M → M = N) ∧
      ¬ (∃ N : Subgroup G, IsMinimalNormal N ∧
          ∀ K : Subgroup G, K.Normal → K ⊓ N = ⊥ → ¬ (Nat.card N ∣ Nat.card K)) := by
  have hq : ∀ i : Fin 3, (escapePrimes i).Prime := by intro i; fin_cases i <;> decide
  have hq2 : ∀ i : Fin 3, escapePrimes i ≠ 2 := by intro i; fin_cases i <;> decide
  have hq_inj : Function.Injective escapePrimes := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [escapePrimes]
  have hh : ∀ i : Fin 3, 1 ≤ escapeHalfDims i := by intro i; fin_cases i <;> decide
  have hord : ∀ i : Fin 3, orderOf (2 : ZMod (escapePrimes i)) = 2 * escapeHalfDims i := by
    intro i
    fin_cases i
    · exact orderOf_two_mod_5
    · exact orderOf_two_mod_17
    · exact orderOf_two_mod_11
  have hsum_inj : Function.Injective (fun T : Finset (Fin 3) => ∑ i ∈ T, 2 * escapeHalfDims i) := by
    decide
  have hdiv_kill : ∀ i : Fin 3, ∃ K_T : Finset (Fin 3),
      i ∉ K_T ∧ 2 * escapeHalfDims i ≤ ∑ j ∈ K_T, 2 * escapeHalfDims j := by
    intro i
    fin_cases i
    · exact ⟨{1}, by decide, by decide⟩
    · exact ⟨{2}, by decide, by decide⟩
    · exact ⟨{0, 1}, by decide, by decide⟩
  obtain ⟨G, hGrp, hFin, hcard, hsolv, hD, h1, h2, h3, h4⟩ :=
    exists_solvable_propertyD_escaping_das_criteria (ι := Fin 3) (by decide)
      escapePrimes escapeHalfDims hq hq2 hq_inj hh hord hsum_inj hdiv_kill
  have hcard_num : 2 ^ (1 + ∑ i : Fin 3, 2 * escapeHalfDims i) * ∏ i : Fin 3, escapePrimes i =
      2 ^ 23 * 5 * 17 * 11 := by
    decide
  rw [hcard_num] at hcard
  exact ⟨G, hGrp, hFin, hcard, hsolv, hD, h1, h2, h3, h4⟩

end ConcreteInstance

end TruthMines.PropertyD
