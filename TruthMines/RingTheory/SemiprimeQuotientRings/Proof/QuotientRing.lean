/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.RingTheory.SemiprimeQuotientRings.Statement

import TruthMines.RingTheory.SemiprimeQuotientRings.Proof.RegularElements
import Mathlib.Order.OrderIsoNat
import Mathlib.Order.Zorn
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.OreLocalization.NonZeroDivisors
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.TwoSidedIdeal.Lattice
import Mathlib.RingTheory.TwoSidedIdeal.Operations

set_option autoImplicit false

/-!
# Goldie's Semiprime and Prime Quotient Ring Theorems

This file establishes:
1. Extension/contraction properties of left ideals in the left Ore localization
   `Q = OreLocalization (nonZeroDivisors R) R`;
2. **Goldie's Semiprime Quotient Ring Theorem**
   (`goldie_semiprime_quotient_ring_theorem`): `R` is semiprime left Goldie iff
   `nonZeroDivisors R` is a left Ore set and `Q` is semisimple Artinian;
3. **Goldie's Prime Quotient Ring Theorem**
   (`goldie_prime_quotient_ring_theorem`): `R` is prime left Goldie iff
   `nonZeroDivisors R` is a left Ore set and `Q` is simple Artinian.
-/

namespace TruthMines.RingTheory.SemiprimeQuotientRings.Proof

universe u

open scoped OreLocalization nonZeroDivisors

section OreIdealCorrespondence

variable {R : Type u} [Ring R] [OreLocalization.OreSet (nonZeroDivisors R)]

private abbrev numHom : R →+* OreLocalization (nonZeroDivisors R) R :=
  OreLocalization.numeratorRingHom

private lemma numHom_apply (r : R) :
    numHom r = (r /ₒ (1 : nonZeroDivisors R) : OreLocalization (nonZeroDivisors R) R) :=
  rfl

private lemma numHom_inj : Function.Injective (numHom (R := R)) :=
  OreLocalization.numeratorHom_inj inf_le_left

private lemma oreDiv_eq_zero_iff {r : R} {s : nonZeroDivisors R} :
    (r /ₒ s : OreLocalization (nonZeroDivisors R) R) = 0 ↔ r = 0 := by
  constructor
  · intro h
    have h' : (0 : R) /ₒ (1 : nonZeroDivisors R) = r /ₒ s := by
      rw [← OreLocalization.zero_def]
      exact h.symm
    rw [OreLocalization.oreDiv_eq_iff] at h'
    rcases h' with ⟨u, v, huv, _⟩
    simp only [Submonoid.smul_def, smul_eq_mul, mul_zero] at huv
    exact u.2.1 r huv
  · rintro rfl
    exact OreLocalization.zero_oreDiv' s

/-- Extension of a left ideal `I` of `R` to the left Ore localization `R[R⁰⁻¹]`,
consisting of all left fractions `a /ₒ s` with `a ∈ I` and `s ∈ nonZeroDivisors R`. -/
private def extendIdeal (I : Ideal R) : Ideal (OreLocalization (nonZeroDivisors R) R) where
  carrier := { q | ∃ a ∈ I, ∃ s : nonZeroDivisors R, q = a /ₒ s }
  zero_mem' := ⟨0, I.zero_mem, 1, OreLocalization.zero_def (R := R) (S := nonZeroDivisors R)⟩
  add_mem' := by
    rintro _ _ ⟨a₁, ha₁, s₁, rfl⟩ ⟨a₂, ha₂, s₂, rfl⟩
    rcases OreLocalization.oreCondition (s₁ : R) s₂ with ⟨r', s', h⟩
    refine ⟨(s' : R) * a₁ + r' * a₂, I.add_mem (I.smul_mem (s' : R) ha₁) (I.smul_mem r' ha₂),
      s' * s₁, ?_⟩
    rw [OreLocalization.oreDiv_add_char' s₁ s₂ r' s' h (s' * s₁).2]
    rfl
  smul_mem' := by
    rintro q _ ⟨a, ha, s, rfl⟩
    induction q using OreLocalization.ind with
    | _ r t =>
      rcases OreLocalization.oreCondition r s with ⟨r', s', h⟩
      refine ⟨r' * a, I.smul_mem r' ha, s' * t, ?_⟩
      change (r /ₒ t) * (a /ₒ s) = (r' * a) /ₒ (s' * t)
      exact OreLocalization.oreDiv_mul_char r a t s r' s' h

private lemma numHom_mem_extendIdeal {I : Ideal R} {a : R} (ha : a ∈ I) :
    numHom a ∈ extendIdeal I :=
  ⟨a, ha, 1, numHom_apply a⟩

private lemma extendIdeal_mono {I J : Ideal R} (hIJ : I ≤ J) :
    extendIdeal I ≤ extendIdeal J := by
  rintro q ⟨a, ha, s, rfl⟩
  exact ⟨a, hIJ ha, s, rfl⟩

private lemma mul_oreDiv_eq_numHom {a : R} {s : nonZeroDivisors R} :
    numHom (s : R) * (a /ₒ s : OreLocalization (nonZeroDivisors R) R) = numHom a := by
  rw [numHom_apply, numHom_apply]
  exact OreLocalization.mul_cancel

private lemma one_div_mul_numHom {s : nonZeroDivisors R} :
    ((1 : R) /ₒ s : OreLocalization (nonZeroDivisors R) R) * numHom (s : R) = 1 := by
  rw [numHom_apply, OreLocalization.mul_div_one, one_mul]
  exact OreLocalization.div_eq_one

private lemma numHom_mul_one_div {s : nonZeroDivisors R} :
    numHom (s : R) * ((1 : R) /ₒ s : OreLocalization (nonZeroDivisors R) R) = 1 := by
  rw [numHom_apply, OreLocalization.mul_cancel]
  exact OreLocalization.one_def.symm

private lemma extendIdeal_inf_eq_bot {I : Ideal R}
    {J : Ideal (OreLocalization (nonZeroDivisors R) R)}
    (h : Ideal.comap numHom J ⊓ I = ⊥) :
    J ⊓ extendIdeal I = ⊥ := by
  rw [eq_bot_iff]
  rintro q ⟨hqJ, a, haI, s, rfl⟩
  have hnum : numHom a ∈ J := by
    rw [← mul_oreDiv_eq_numHom (a := a) (s := s)]
    exact J.smul_mem (numHom (s : R)) hqJ
  have ha0 : a = 0 := by
    have hmem : a ∈ Ideal.comap numHom J ⊓ I := ⟨hnum, haI⟩
    rw [h, Submodule.mem_bot] at hmem
    exact hmem
  rw [ha0]
  exact OreLocalization.zero_oreDiv' s

private lemma extendIdeal_iSupIndep {f : ℕ → Ideal R} (hf : iSupIndep f) :
    iSupIndep (fun n => extendIdeal (f n)) := by
  intro i
  rw [disjoint_iff, eq_bot_iff]
  intro q ⟨hq_i, hq_sup⟩
  have hsup_le : (⨆ (j : ℕ) (_ : j ≠ i), extendIdeal (f j)) ≤
      extendIdeal (⨆ (j : ℕ) (_ : j ≠ i), f j) :=
    iSup₂_le fun j hji => extendIdeal_mono (le_iSup₂ (f := fun j _ => f j) j hji)
  rcases hq_i with ⟨a, ha, s, rfl⟩
  rcases hsup_le hq_sup with ⟨b, hb, t, heq⟩
  have heq' := heq
  rw [OreLocalization.oreDiv_eq_iff] at heq
  rcases heq with ⟨u, v, huv, _⟩
  rw [Submonoid.smul_def, smul_eq_mul] at huv
  have hmem : (u : R) * b ∈ f i ⊓ ⨆ (j : ℕ) (_ : j ≠ i), f j :=
    ⟨huv ▸ (f i).smul_mem v ha, (⨆ (j : ℕ) (_ : j ≠ i), f j).smul_mem (u : R) hb⟩
  have hdisj := hf i
  rw [disjoint_iff] at hdisj
  rw [hdisj, Submodule.mem_bot] at hmem
  have hb0 : b = 0 := u.2.1 b hmem
  have ha0 : a = 0 := by
    have h0 : (a /ₒ s : OreLocalization (nonZeroDivisors R) R) = 0 := by
      rw [heq', hb0]
      exact OreLocalization.zero_oreDiv' t
    exact oreDiv_eq_zero_iff.mp h0
  rw [ha0]
  exact OreLocalization.zero_oreDiv' s

/-- When `Q = R[R⁰⁻¹]` is semisimple, every essential left ideal of `R`
contains a regular element. -/
private lemma exists_regular_of_isEssential_of_isSemisimple
    [IsSemisimpleRing (OreLocalization (nonZeroDivisors R) R)]
    {M : Ideal R} (hM : IsEssentialLeftIdeal M) :
    ∃ c ∈ M, c ∈ nonZeroDivisors R := by
  let Q := OreLocalization (nonZeroDivisors R) R
  have hcomp : ComplementedLattice (Ideal Q) :=
    (isSemisimpleModule_iff Q Q).mp inferInstance
  obtain ⟨K, hJK⟩ := hcomp.exists_isCompl (extendIdeal M)
  have hK0_bot : Ideal.comap numHom K = ⊥ := by
    by_contra hne
    have hinf : M ⊓ Ideal.comap numHom K ≠ ⊥ := hM (Ideal.comap numHom K) hne
    apply hinf
    rw [eq_bot_iff]
    intro x ⟨hxM, hxK⟩
    have hmem : numHom x ∈ extendIdeal M ⊓ K := ⟨numHom_mem_extendIdeal hxM, hxK⟩
    rw [disjoint_iff.mp hJK.disjoint, Submodule.mem_bot] at hmem
    exact numHom_inj (by simpa using hmem)
  have hK_bot : K = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    induction q using OreLocalization.ind with
    | _ r s =>
      have hnum : numHom r ∈ K := by
        rw [← mul_oreDiv_eq_numHom (a := r) (s := s)]
        exact K.smul_mem (numHom (s : R)) hq
      have hr0 : r = 0 := by
        have hmem : r ∈ Ideal.comap numHom K := hnum
        rw [hK0_bot, Submodule.mem_bot] at hmem
        exact hmem
      rw [hr0]
      exact OreLocalization.zero_oreDiv' s
  have hJ_top : extendIdeal M = ⊤ := by
    have hcod := codisjoint_iff.mp hJK.codisjoint
    rw [hK_bot, sup_bot_eq] at hcod
    exact hcod
  have h1 : (1 : Q) ∈ extendIdeal M := hJ_top ▸ Submodule.mem_top
  rcases h1 with ⟨m, hmM, s, h1eq⟩
  rw [OreLocalization.one_def, OreLocalization.oreDiv_eq_iff] at h1eq
  rcases h1eq with ⟨u, v, huv, huv_den⟩
  simp only [Submonoid.smul_def, smul_eq_mul, mul_one] at huv
  rw [OneMemClass.coe_one, mul_one] at huv_den
  have hms : m = (s : R) := sub_eq_zero.mp (u.2.1 (m - s) (by
    rw [mul_sub, huv, huv_den, sub_self]))
  exact ⟨m, hmM, hms ▸ s.2⟩

end OreIdealCorrespondence

section SemiprimeGoldie

variable {R : Type u} [Ring R]

private lemma isSemisimpleRing_of_semiprime_leftGoldie
    (hsp : IsSemiprimeRing R) (hG : IsLeftGoldieRing R)
    [OreLocalization.OreSet (nonZeroDivisors R)] :
    IsSemisimpleRing (OreLocalization (nonZeroDivisors R) R) := by
  let Q := OreLocalization (nonZeroDivisors R) R
  rw [IsSemisimpleRing, isSemisimpleModule_iff]
  refine ⟨fun J => ?_⟩
  let I : Ideal R := Ideal.comap numHom J
  let S : Set (Ideal R) := { K : Ideal R | I ⊓ K = ⊥ }
  have hbotS : (⊥ : Ideal R) ∈ S := by simp [S]
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ K ∈ c, K ≤ ub := by
    intro c hcS hc_chain y hyc
    refine ⟨sSup c, ?_, fun K hK => le_sSup hK⟩
    change I ⊓ sSup c = ⊥
    rw [eq_bot_iff]
    intro x ⟨hxI, hxSup⟩
    rcases (Submodule.mem_sSup_of_directed ⟨y, hyc⟩ hc_chain.directedOn).mp hxSup with ⟨K, hKc, hxK⟩
    have hmem : x ∈ I ⊓ K := ⟨hxI, hxK⟩
    rw [hcS hKc, Submodule.mem_bot] at hmem
    exact hmem
  obtain ⟨K₀, _, hK₀max⟩ := zorn_le_nonempty₀ S hchain ⊥ hbotS
  have hK₀S : I ⊓ K₀ = ⊥ := hK₀max.prop
  have hess : IsEssentialLeftIdeal (I ⊔ K₀) := by
    intro H hH hbot
    have hIKH : I ⊓ (K₀ ⊔ H) = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hxI, hxKH⟩
      rcases Submodule.mem_sup.mp hxKH with ⟨k, hk, h, hh, rfl⟩
      have hh0 : h = 0 := by
        have hmem : h ∈ (I ⊔ K₀) ⊓ H := by
          refine ⟨?_, hh⟩
          have heq : h = (k + h) - k := by abel
          rw [heq]
          exact (I ⊔ K₀).sub_mem (Submodule.mem_sup_left hxI) (Submodule.mem_sup_right hk)
        rw [hbot, Submodule.mem_bot] at hmem
        exact hmem
      subst hh0
      rw [add_zero] at hxI ⊢
      have hmem : k ∈ I ⊓ K₀ := ⟨hxI, hk⟩
      rw [hK₀S, Submodule.mem_bot] at hmem
      exact hmem
    have hle : K₀ ⊔ H ≤ K₀ := hK₀max.le_of_ge hIKH le_sup_left
    have hHle : H ≤ K₀ := le_trans le_sup_right hle
    apply hH
    rw [eq_bot_iff]
    intro h hh
    have hmem : h ∈ (I ⊔ K₀) ⊓ H := ⟨Submodule.mem_sup_right (hHle hh), hh⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  obtain ⟨c, hcIK, hcreg⟩ := (goldie_regular_iff_essential_ideal R hsp hG (I ⊔ K₀)).mp hess
  refine ⟨extendIdeal K₀, ?_, ?_⟩
  · rw [disjoint_iff]
    exact extendIdeal_inf_eq_bot hK₀S
  · rw [codisjoint_iff, eq_top_iff]
    intro q _
    rw [Submodule.mem_sup] at hcIK
    rcases hcIK with ⟨a, haI, k, hkK₀, rfl⟩
    have hnum_mem : numHom (a + k) ∈ J ⊔ extendIdeal K₀ := by
      rw [map_add]
      exact Submodule.add_mem _ (Submodule.mem_sup_left haI)
        (Submodule.mem_sup_right (numHom_mem_extendIdeal hkK₀))
    have h1_mem : (1 : Q) ∈ J ⊔ extendIdeal K₀ := by
      rw [← one_div_mul_numHom (s := ⟨a + k, hcreg⟩)]
      exact (J ⊔ extendIdeal K₀).smul_mem _ hnum_mem
    have hq_eq : q = q * 1 := (mul_one q).symm
    rw [hq_eq]
    exact (J ⊔ extendIdeal K₀).smul_mem q h1_mem

private lemma semiprime_leftGoldie_of_isSemisimpleRing
    [OreLocalization.OreSet (nonZeroDivisors R)]
    [IsSemisimpleRing (OreLocalization (nonZeroDivisors R) R)] :
    IsSemiprimeRing R ∧ IsLeftGoldieRing R := by
  let Q := OreLocalization (nonZeroDivisors R) R
  have hNoeth : IsNoetherianRing Q := inferInstance
  have hWFQ : WellFoundedGT (Ideal Q) := isNoetherian_iff.mp hNoeth
  -- 1. Semiprime
  have hsp : IsSemiprimeRing R := by
    intro a ha
    let M : Ideal R :=
      { carrier := { x : R | ∀ r : R, a * r * x = 0 }
        add_mem' := fun {x y} hx hy r => by rw [mul_add, hx r, hy r, add_zero]
        zero_mem' := fun r => mul_zero _
        smul_mem' := fun t {x} hx r => by
          change a * r * (t * x) = 0
          have : a * r * (t * x) = a * (r * t) * x := by simp only [mul_assoc]
          rw [this]
          exact hx (r * t) }
    have hM_ess : IsEssentialLeftIdeal M := by
      intro J hJ
      by_cases hJM : J ≤ M
      · rw [inf_eq_right.mpr hJM]; exact hJ
      · have hex : ∃ j ∈ J, ∃ r : R, a * r * j ≠ 0 := by
          by_contra h
          push Not at h
          exact hJM fun j hj r => h j hj r
        rcases hex with ⟨j, hjJ, r, harj⟩
        intro hbot
        have hmemJ : a * r * j ∈ J := J.smul_mem (a * r) hjJ
        have hmemM : a * r * j ∈ M := by
          intro r'
          have : a * r' * (a * r * j) = (a * r' * a) * (r * j) := by simp only [mul_assoc]
          rw [this, ha r', zero_mul]
        have hmem : a * r * j ∈ M ⊓ J := ⟨hmemM, hmemJ⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact harj hmem
    obtain ⟨c, hcM, hcreg⟩ := exists_regular_of_isEssential_of_isSemisimple hM_ess
    have hac : a * c = 0 := by simpa using hcM 1
    exact hcreg.2 a hac
  -- 2. ACC on left annihilators
  have hACC : HasACCOnLeftAnnihilators R := by
    let liftAnn : { I : Ideal R // IsLeftAnnihilator I } → Ideal Q := fun p =>
      { carrier := { q : Q | ∀ y : R, (∀ x ∈ p.1, x * y = 0) → q * numHom y = 0 }
        add_mem' := fun {q₁ q₂} h₁ h₂ y hy => by rw [add_mul, h₁ y hy, h₂ y hy, add_zero]
        zero_mem' := fun y _ => zero_mul _
        smul_mem' := fun r {q} hq y hy => by
          change (r * q) * numHom y = 0
          rw [mul_assoc, hq y hy, mul_zero] }
    have hcomap : ∀ p : { I : Ideal R // IsLeftAnnihilator I },
        Ideal.comap numHom (liftAnn p) = p.1 := by
      intro p
      rcases p.2 with ⟨S, hS⟩
      ext x
      constructor
      · intro hx
        change x ∈ (p.1 : Set R)
        rw [hS]
        intro s hs
        have hs_rann : ∀ z ∈ p.1, z * s = 0 := by
          intro z hz
          have hz' : z ∈ (p.1 : Set R) := hz
          rw [hS] at hz'
          exact hz' s hs
        have hq : numHom x * numHom s = 0 := hx s hs_rann
        rw [← map_mul] at hq
        exact numHom_inj (by simpa using hq)
      · intro hx y hy
        change numHom x * numHom y = 0
        rw [← map_mul, hy x hx, map_zero]
    have hstrict : StrictMono liftAnn := by
      intro p₁ p₂ hp
      have hle : liftAnn p₁ ≤ liftAnn p₂ := by
        intro q hq y hy
        exact hq y fun x hx => hy x (le_of_lt hp hx)
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hsub : p₁.1 = p₂.1 := by
        rw [← hcomap p₁, ← hcomap p₂, heq]
      exact ne_of_lt hp (Subtype.ext hsub)
    exact Subrelation.wf (r := InvImage (· > ·) liftAnn) (fun {p₁ p₂} hlt => hstrict hlt)
      (InvImage.wf liftAnn hWFQ)
  -- 3. Finite left uniform dimension
  have hDim : HasFiniteLeftUniformDim R := by
    intro f hf
    by_contra hno
    push Not at hno
    let g : ℕ → Ideal Q := fun n => extendIdeal (f n)
    have hg_ind : iSupIndep g := extendIdeal_iSupIndep hf
    have hg_ne : ∀ n : ℕ, g n ≠ ⊥ := by
      intro n hbot
      apply hno n
      rw [eq_bot_iff]
      intro x hx
      have hmem : numHom x ∈ g n := numHom_mem_extendIdeal hx
      rw [hbot, Submodule.mem_bot] at hmem
      exact numHom_inj (by simpa using hmem)
    let chain : ℕ → Ideal Q := fun n => ⨆ k ≤ n, g k
    have hstrict : StrictMono chain := by
      refine strictMono_nat_of_lt_succ fun n => ?_
      have hle : chain n ≤ chain (n + 1) :=
        iSup₂_le fun k hk => le_iSup₂ (f := fun k _ => g k) k (Nat.le_succ_of_le hk)
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hgn : g (n + 1) ≤ chain n := by
        rw [heq]
        exact le_iSup₂ (f := fun k _ => g k) (n + 1) (le_refl _)
      have hgn_sup : g (n + 1) ≤ ⨆ (k : ℕ) (_ : k ≠ n + 1), g k :=
        le_trans hgn (iSup₂_le fun k hk => le_iSup₂ (f := fun k _ => g k) k (by omega))
      have hdisj := hg_ind (n + 1)
      rw [disjoint_iff] at hdisj
      have hbot : g (n + 1) = ⊥ := by
        rw [← inf_eq_left.mpr hgn_sup, hdisj]
      exact hg_ne (n + 1) hbot
    exact not_strictMono_of_wellFoundedGT chain hstrict
  exact ⟨hsp, hACC, hDim⟩

/-- **Goldie's Theorem for Semiprime Rings** (Goldie 1960; Goodearl & Warfield
2004, Theorem 6.15; Lam 1999, Theorem 11.13). -/
public theorem goldie_semiprime_quotient_ring_theorem :
    Claim.goldie_semiprime_quotient_ring_theorem.{u} := by
  intro R _
  constructor
  · rintro ⟨hsp, hG⟩
    obtain ⟨inst⟩ := nonempty_oreSet_nonZeroDivisors hsp hG
    have hss : IsSemisimpleRing (OreLocalization (nonZeroDivisors R) R) :=
      isSemisimpleRing_of_semiprime_leftGoldie hsp hG
    exact ⟨inst, hss, inferInstance⟩
  · rintro ⟨inst, hss, _⟩
    exact semiprime_leftGoldie_of_isSemisimpleRing

end SemiprimeGoldie

section PrimeGoldie

variable {R : Type u} [Ring R]

/-- **Goldie's Theorem for Prime Rings** (Goldie 1958; Goodearl & Warfield 2004,
Theorem 6.18). -/
public theorem goldie_prime_quotient_ring_theorem :
    Claim.goldie_prime_quotient_ring_theorem.{u} := by
  intro R _
  constructor
  · rintro ⟨hpr, hG⟩
    have hsp : IsSemiprimeRing R := fun a ha => (hpr.2 a a ha).elim id id
    obtain ⟨inst⟩ := nonempty_oreSet_nonZeroDivisors hsp hG
    let Q := OreLocalization (nonZeroDivisors R) R
    have hss : IsSemisimpleRing Q := isSemisimpleRing_of_semiprime_leftGoldie hsp hG
    have hArt : IsArtinianRing Q := inferInstance
    have hNontrivQ : Nontrivial Q := by
      have : Nontrivial R := hpr.1
      exact OreLocalization.nontrivial_of_nonZeroDivisors (le_refl _)
    have hSimpleQ : IsSimpleRing Q := by
      refine ⟨⟨fun T => ?_⟩⟩
      by_cases hT : T = ⊥
      · exact Or.inl hT
      · right
        have hexT : ∃ q ∈ T, q ≠ 0 := by
          by_contra h
          push Not at h
          apply hT
          rw [eq_bot_iff]
          intro q hq
          exact h q hq
        rcases hexT with ⟨q, hqT, hqne⟩
        let J : Ideal R := Ideal.comap numHom T.asIdeal
        have hJr : ∃ r₀ ∈ J, r₀ ≠ 0 := by
          induction q using OreLocalization.ind with
          | _ r s =>
            refine ⟨r, ?_, ?_⟩
            · change numHom r ∈ T
              rw [← mul_oreDiv_eq_numHom (a := r) (s := s)]
              exact T.mul_mem_left _ _ hqT
            · intro hr0
              exact hqne (oreDiv_eq_zero_iff.mpr hr0)
        rcases hJr with ⟨r₀, hr₀J, hr₀ne⟩
        have hJ_ess : IsEssentialLeftIdeal J := by
          intro H hH hbot
          have hexH : ∃ h ∈ H, h ≠ 0 := by
            by_contra h
            push Not at h
            exact hH (eq_bot_iff.mpr fun x hx => h x hx)
          rcases hexH with ⟨h, hhH, hhne⟩
          have hex_x : ∃ x : R, r₀ * x * h ≠ 0 := by
            by_contra hall
            push Not at hall
            rcases hpr.2 r₀ h hall with h0 | h0
            · exact hr₀ne h0
            · exact hhne h0
          rcases hex_x with ⟨x, hne⟩
          have hmemJ : r₀ * x * h ∈ J := by
            change numHom (r₀ * x * h) ∈ T
            rw [map_mul, map_mul]
            exact T.mul_mem_right _ _ (T.mul_mem_right _ _ hr₀J)
          have hmemH : r₀ * x * h ∈ H := H.smul_mem (r₀ * x) hhH
          have hmem : r₀ * x * h ∈ J ⊓ H := ⟨hmemJ, hmemH⟩
          rw [hbot, Submodule.mem_bot] at hmem
          exact hne hmem
        obtain ⟨c, hcJ, hcreg⟩ := (goldie_regular_iff_essential_ideal R hsp hG J).mp hJ_ess
        have h1T : (1 : Q) ∈ T := by
          rw [← one_div_mul_numHom (s := ⟨c, hcreg⟩)]
          exact T.mul_mem_left _ _ hcJ
        rw [eq_top_iff]
        intro x _
        rw [← mul_one x]
        exact T.mul_mem_left x 1 h1T
    exact ⟨inst, hSimpleQ, hArt⟩
  · rintro ⟨inst, hSimpleQ, hArtQ⟩
    let Q := OreLocalization (nonZeroDivisors R) R
    have hss : IsSemisimpleRing Q :=
      (isSimpleRing_isArtinianRing_iff.mp ⟨hSimpleQ, hArtQ⟩).1
    have hNontrivQ : Nontrivial Q :=
      (isSimpleRing_isArtinianRing_iff.mp ⟨hSimpleQ, hArtQ⟩).2.2
    obtain ⟨hsp, hG⟩ := semiprime_leftGoldie_of_isSemisimpleRing (R := R)
    have hNontrivR : Nontrivial R := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have h0mem : (0 : R) ∈ nonZeroDivisors R := by
        rw [Subsingleton.elim (0 : R) 1]
        exact (nonZeroDivisors R).one_mem
      have hsubQ : Subsingleton Q := OreLocalization.subsingleton_iff.mpr h0mem
      exact not_subsingleton Q hsubQ
    refine ⟨⟨hNontrivR, ?_⟩, hG⟩
    intro a b hab
    let J : Ideal R :=
      { carrier := { y : R | ∀ x : R, a * x * y = 0 }
        add_mem' := fun {y₁ y₂} h₁ h₂ x => by rw [mul_add, h₁ x, h₂ x, add_zero]
        zero_mem' := fun x => mul_zero _
        smul_mem' := fun t {y} hy x => by
          change a * x * (t * y) = 0
          have : a * x * (t * y) = a * (x * t) * y := by simp only [mul_assoc]
          rw [this]
          exact hy (x * t) }
    have hJ_right : ∀ y ∈ J, ∀ t : R, y * t ∈ J := fun y hy t x => by
      rw [← mul_assoc, hy x, zero_mul]
    have hbJ : b ∈ J := hab
    let W : Ideal R :=
      { carrier := { z : R | ∀ y ∈ J, y * z = 0 }
        add_mem' := fun {z₁ z₂} h₁ h₂ y hy => by rw [mul_add, h₁ y hy, h₂ y hy, add_zero]
        zero_mem' := fun y _ => mul_zero _
        smul_mem' := fun t {z} hz y hy => by
          change y * (t * z) = 0
          rw [← mul_assoc]
          exact hz (y * t) (hJ_right y hy t) }
    have hWJ : ∀ z ∈ W, ∀ y ∈ J, z * y = 0 := by
      intro z hz y hy
      apply hsp (z * y)
      intro r
      have h3 : (y * r) * z = 0 := hz (y * r) (hJ_right y hy r)
      have h4 : (z * y) * r * (z * y) = z * ((y * r) * z) * y := by simp only [mul_assoc]
      rw [h4, h3, mul_zero, zero_mul]
    have hM_ess : IsEssentialLeftIdeal (J ⊔ W) := by
      intro H hH
      by_cases hJH : ∀ y ∈ J, ∀ h ∈ H, y * h = 0
      · have hle : H ≤ W := fun h hh y hy => hJH y hy h hh
        rw [inf_eq_right.mpr (le_trans hle le_sup_right)]
        exact hH
      · push Not at hJH
        rcases hJH with ⟨y, hyJ, h, hhH, hyh⟩
        intro hbot
        have hmemJ : y * h ∈ J := hJ_right y hyJ h
        have hmemH : y * h ∈ H := H.smul_mem y hhH
        have hmem : y * h ∈ (J ⊔ W) ⊓ H := ⟨Submodule.mem_sup_left hmemJ, hmemH⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact hyh hmem
    obtain ⟨c, hcJW, hcreg⟩ := exists_regular_of_isEssential_of_isSemisimple hM_ess
    rw [Submodule.mem_sup] at hcJW
    rcases hcJW with ⟨j, hjJ, w, hwW, hcw⟩
    have hjw : j * w = 0 := hwW j hjJ
    have hwj : w * j = 0 := hWJ w hwW j hjJ
    let cs : nonZeroDivisors R := ⟨c, hcreg⟩
    have hcs_val : (cs : R) = j + w := hcw.symm
    have hjc : j * (cs : R) = (cs : R) * j := by
      rw [hcs_val, mul_add, add_mul, hjw, hwj, add_zero]
    have hwc : w * (cs : R) = (cs : R) * w := by
      rw [hcs_val, mul_add, add_mul, hjw, hwj, zero_add]
    let e : Q := (j /ₒ cs : Q)
    have hcinv_j : ((1 : R) /ₒ cs : Q) * numHom j = e := by
      rw [numHom_apply, OreLocalization.mul_div_one, one_mul]
    have hj_cinv : numHom j * ((1 : R) /ₒ cs : Q) = e := by
      have h1 : numHom (cs : R) * (numHom j * ((1 : R) /ₒ cs : Q)) = numHom (cs : R) * e := by
        rw [← mul_assoc, ← map_mul, ← hjc, map_mul, mul_assoc, numHom_mul_one_div, mul_one,
          mul_oreDiv_eq_numHom (a := j) (s := cs)]
      calc numHom j * ((1 : R) /ₒ cs : Q)
          = ((1 : R) /ₒ cs : Q) * (numHom (cs : R) * (numHom j * ((1 : R) /ₒ cs : Q))) := by
              rw [← mul_assoc, one_div_mul_numHom, one_mul]
        _ = ((1 : R) /ₒ cs : Q) * (numHom (cs : R) * e) := by rw [h1]
        _ = e := by rw [← mul_assoc, one_div_mul_numHom, one_mul]
    have h1sube : (1 : Q) - e = ((1 : R) /ₒ cs : Q) * numHom w := by
      have hsum : e + ((1 : R) /ₒ cs : Q) * numHom w = 1 := by
        rw [← hcinv_j, ← mul_add, ← map_add, ← hcs_val, one_div_mul_numHom]
      exact (eq_sub_of_add_eq' hsum).symm
    have h1sube_r : (1 : Q) - e = numHom w * ((1 : R) /ₒ cs : Q) := by
      have h2 : numHom (cs : R) * (numHom w * ((1 : R) /ₒ cs : Q)) =
          numHom (cs : R) * (((1 : R) /ₒ cs : Q) * numHom w) := by
        rw [← mul_assoc, ← map_mul, ← hwc, map_mul, mul_assoc, numHom_mul_one_div, mul_one,
          ← mul_assoc, numHom_mul_one_div, one_mul]
      rw [h1sube]
      calc ((1 : R) /ₒ cs : Q) * numHom w
          = ((1 : R) /ₒ cs : Q) * (numHom (cs : R) * (((1 : R) /ₒ cs : Q) * numHom w)) := by
              rw [← mul_assoc, one_div_mul_numHom, one_mul]
        _ = ((1 : R) /ₒ cs : Q) * (numHom (cs : R) * (numHom w * ((1 : R) /ₒ cs : Q))) := by
              rw [← h2]
        _ = numHom w * ((1 : R) /ₒ cs : Q) := by
              rw [← mul_assoc, one_div_mul_numHom, one_mul]
    have he_idem : e * e = e := by
      calc e * e = (((1 : R) /ₒ cs : Q) * numHom j) * (numHom j * ((1 : R) /ₒ cs : Q)) := by
            rw [hcinv_j, hj_cinv]
        _ = ((1 : R) /ₒ cs : Q) * (numHom (j * j) * ((1 : R) /ₒ cs : Q)) := by
            rw [map_mul]; simp only [mul_assoc]
        _ = ((1 : R) /ₒ cs : Q) * (numHom ((cs : R) * j) * ((1 : R) /ₒ cs : Q)) := by
            have hjj : j * j = (cs : R) * j := by
              rw [hcs_val, add_mul, hwj, add_zero]
            rw [hjj]
        _ = (((1 : R) /ₒ cs : Q) * numHom (cs : R)) * (numHom j * ((1 : R) /ₒ cs : Q)) := by
            rw [map_mul]; simp only [mul_assoc]
        _ = e := by rw [one_div_mul_numHom, one_mul, hj_cinv]
    have he_comm_num : ∀ r : R, e * numHom r = numHom r * e := by
      intro r
      have h1 : e * numHom r * (1 - e) = 0 := by
        rw [h1sube_r, ← hcinv_j]
        have hmul : (j * r) * w = 0 := hwW (j * r) (hJ_right j hjJ r)
        have hcalc : ((1 : R) /ₒ cs : Q) * numHom j * numHom r * (numHom w * ((1 : R) /ₒ cs : Q)) =
            ((1 : R) /ₒ cs : Q) * numHom ((j * r) * w) * ((1 : R) /ₒ cs : Q) := by
          rw [map_mul, map_mul]; simp only [mul_assoc]
        rw [hcalc, hmul, map_zero, mul_zero, zero_mul]
      have h2 : (1 - e) * numHom r * e = 0 := by
        rw [h1sube, ← hj_cinv]
        have hmul : w * (r * j) = 0 := hWJ w hwW (r * j) (J.smul_mem r hjJ)
        have hcalc : ((1 : R) /ₒ cs : Q) * numHom w * numHom r * (numHom j * ((1 : R) /ₒ cs : Q)) =
            ((1 : R) /ₒ cs : Q) * numHom (w * (r * j)) * ((1 : R) /ₒ cs : Q) := by
          rw [map_mul, map_mul]; simp only [mul_assoc]
        rw [hcalc, hmul, map_zero, mul_zero, zero_mul]
      have he1 : e * numHom r = e * numHom r * e := by
        rw [mul_sub, mul_one] at h1
        exact sub_eq_zero.mp h1
      have he2 : numHom r * e = e * numHom r * e := by
        rw [sub_mul, one_mul, sub_mul] at h2
        exact sub_eq_zero.mp h2
      rw [he1, ← he2]
    have he_comm : ∀ q : Q, e * q = q * e := by
      intro q
      induction q using OreLocalization.ind with
      | _ r s =>
        have h1 : (r /ₒ s : Q) = ((1 : R) /ₒ s : Q) * numHom r := by
          rw [numHom_apply, OreLocalization.mul_div_one, one_mul]
        have hsinv : e * ((1 : R) /ₒ s : Q) = ((1 : R) /ₒ s : Q) * e := by
          calc e * ((1 : R) /ₒ s : Q)
              = ((1 : R) /ₒ s : Q) * (numHom (s : R) * e) * ((1 : R) /ₒ s : Q) := by
                  rw [← mul_assoc, one_div_mul_numHom, one_mul]
            _ = ((1 : R) /ₒ s : Q) * (e * numHom (s : R)) * ((1 : R) /ₒ s : Q) := by
                  rw [he_comm_num (s : R)]
            _ = ((1 : R) /ₒ s : Q) * e * (numHom (s : R) * ((1 : R) /ₒ s : Q)) := by
                  simp only [mul_assoc]
            _ = ((1 : R) /ₒ s : Q) * e := by
                  rw [numHom_mul_one_div, mul_one]
        rw [h1, ← mul_assoc, hsinv, mul_assoc, he_comm_num r, ← mul_assoc]
    let Te : TwoSidedIdeal Q := TwoSidedIdeal.mk'
      { q : Q | q * e = q }
      (zero_mul e)
      (fun {x y} hx hy => by change (x + y) * e = x + y; rw [add_mul, hx, hy])
      (fun {x} hx => by change (-x) * e = -x; rw [neg_mul, hx])
      (fun {x y} hy => by change (x * y) * e = x * y; rw [mul_assoc, hy])
      (fun {x y} hx => by change (x * y) * e = x * y; rw [mul_assoc, ← he_comm y, ← mul_assoc, hx])
    rcases hSimpleQ.simple.eq_bot_or_eq_top Te with hbot | htop
    · right
      have he0 : e = 0 := by
        have hmem : e ∈ Te := by
          change e - 0 ∈ { q : Q | q * e = q }
          simpa using he_idem
        rw [hbot] at hmem
        have hmem' : e ∈ (⊥ : TwoSidedIdeal Q).asIdeal := hmem; simpa using hmem'
      have hj0 : j = 0 := oreDiv_eq_zero_iff.mp he0
      have hcw' : (cs : R) = w := by rw [hcs_val, hj0, zero_add]
      have hbc : b * (cs : R) = 0 := by rw [hcw']; exact hwW b hbJ
      exact cs.2.2 b hbc
    · left
      have h1mem : (1 : Q) ∈ Te := by rw [htop]; trivial
      have he1 : e = 1 := by
        have : (1 : Q) - 0 ∈ { q : Q | q * e = q } := h1mem
        simpa using this
      have hw_zero : ((1 : R) /ₒ cs : Q) * numHom w = 0 := by
        rw [← h1sube, he1, sub_self]
      have hw0 : w = 0 := by
        have hnumw : numHom w = 0 := by
          calc numHom w = numHom (cs : R) * (((1 : R) /ₒ cs : Q) * numHom w) := by
                rw [← mul_assoc, numHom_mul_one_div, one_mul]
            _ = 0 := by rw [hw_zero, mul_zero]
        exact numHom_inj (by simpa using hnumw)
      have hcj : (cs : R) = j := by rw [hcs_val, hw0, add_zero]
      have hac : a * (cs : R) = 0 := by
        rw [hcj]
        simpa using hjJ 1
      exact cs.2.2 a hac

end PrimeGoldie

end TruthMines.RingTheory.SemiprimeQuotientRings.Proof
