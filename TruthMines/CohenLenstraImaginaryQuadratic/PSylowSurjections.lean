module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Surjection calculus and `p`-Sylow factorization on finite abelian groups

This module develops the group-theoretic surjection calculus underlying the moment method for the
Cohen–Lenstra heuristics:

1. Isomorphism invariance of `surjCount A H = Nat.card {f : A →* H // Function.Surjective f}`.
2. Diagonal identification `surjCount G G = Nat.card (G ≃* G)` (`|Surj(G, G)| = |Aut(G)|`) for every
   finite group `G`.
3. Strict triangularity `surjCount G H = 0` whenever `|G| ≤ |H|` and `G ≇ H`.
4. Exact subgroup-lattice decomposition `|Hom(A, H)| = ∑_{L ≤ H} |Surj(A, L)|`.
5. Canonical `p`-Sylow factorization `(C →* H) ≃ (P →* H)` and `surjCount C H = surjCount P H`
   for every finite commutative group `C`, `P : Sylow p C`, and finite commutative `p`-group `H`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.CohenLenstraImaginaryQuadratic

open Finset

/-- Number of surjective group homomorphisms `A →* H`. -/
noncomputable def surjCount (A H : Type*) [Group A] [Group H] : ℕ :=
  Nat.card {f : A →* H // Function.Surjective f}

/-- Equivalence of surjective homomorphism types induced by group isomorphisms `A₁ ≃* A₂` and
`H₁ ≃* H₂`. -/
def surjEquivOfMulEquiv {A₁ A₂ H₁ H₂ : Type*} [Group A₁] [Group A₂] [Group H₁] [Group H₂]
    (eA : A₁ ≃* A₂) (eH : H₁ ≃* H₂) :
    {f : A₁ →* H₁ // Function.Surjective f} ≃ {g : A₂ →* H₂ // Function.Surjective g} where
  toFun f :=
    ⟨eH.toMonoidHom.comp (f.1.comp eA.symm.toMonoidHom),
      eH.surjective.comp (f.2.comp eA.symm.surjective)⟩
  invFun g :=
    ⟨eH.symm.toMonoidHom.comp (g.1.comp eA.toMonoidHom),
      eH.symm.surjective.comp (g.2.comp eA.surjective)⟩
  left_inv f := by
    apply Subtype.ext
    ext x
    simp
  right_inv g := by
    apply Subtype.ext
    ext x
    simp

/-- `surjCount` is invariant under group isomorphisms in both arguments. -/
theorem surjCount_congr {A₁ A₂ H₁ H₂ : Type*} [Group A₁] [Group A₂] [Group H₁] [Group H₂]
    (eA : A₁ ≃* A₂) (eH : H₁ ≃* H₂) :
    surjCount A₁ H₁ = surjCount A₂ H₂ :=
  Nat.card_congr (surjEquivOfMulEquiv eA eH)

/-- Every surjective endomorphism of a finite group is an automorphism. -/
noncomputable def surjSelfEquivAut (G : Type*) [Group G] [Finite G] :
    {f : G →* G // Function.Surjective f} ≃ (G ≃* G) where
  toFun f := MulEquiv.ofBijective f.1 ⟨Finite.injective_iff_surjective.mpr f.2, f.2⟩
  invFun e := ⟨e.toMonoidHom, e.surjective⟩
  left_inv f := by
    apply Subtype.ext
    ext x
    rfl
  right_inv e := by
    ext x
    rfl

/-- Diagonal entry of the surjection matrix: `|Surj(G, G)| = |Aut(G)|` for every finite group `G`. -/
theorem surjCount_self_eq_aut_card (G : Type*) [Group G] [Finite G] :
    surjCount G G = Nat.card (G ≃* G) :=
  Nat.card_congr (surjSelfEquivAut G)

/-- Upper-triangular vanishing of the surjection matrix: if `|G| ≤ |H|` and `G` is not isomorphic
to `H`, then `surjCount G H = 0`. -/
theorem surjCount_eq_zero_of_card_le_of_noniso (G H : Type*) [Group G] [Group H]
    [Fintype G] [Fintype H] (hle : Fintype.card G ≤ Fintype.card H)
    (hnon : ¬ Nonempty (G ≃* H)) :
    surjCount G H = 0 := by
  have hempty : IsEmpty {f : G →* H // Function.Surjective f} :=
    ⟨fun ⟨f, hf⟩ => by
      have hge : Fintype.card H ≤ Fintype.card G := Fintype.card_le_of_surjective f hf
      have heq : Fintype.card G = Fintype.card H := le_antisymm hle hge
      have hbij : Function.Bijective f :=
        (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf, heq⟩
      exact hnon ⟨MulEquiv.ofBijective f hbij⟩⟩
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

/-- Homomorphisms `A →* H` with image equal to `L ≤ H` correspond bijectively to surjective
homomorphisms `A →* L`. -/
def rangeFiberEquivSurj (A H : Type*) [Group A] [Group H] (L : Subgroup H) :
    {f : A →* H // f.range = L} ≃ {g : A →* L // Function.Surjective g} where
  toFun
    | ⟨f, hf⟩ =>
      ⟨f.codRestrict L (fun a => by rw [← hf]; exact ⟨a, rfl⟩),
        fun ⟨y, hy⟩ => by
          rw [← hf] at hy
          obtain ⟨a, rfl⟩ := hy
          exact ⟨a, Subtype.ext rfl⟩⟩
  invFun g :=
    ⟨L.subtype.comp g.1, by
      ext y
      constructor
      · rintro ⟨a, rfl⟩
        exact (g.1 a).2
      · intro hy
        obtain ⟨a, ha⟩ := g.2 ⟨y, hy⟩
        exact ⟨a, congrArg Subtype.val ha⟩⟩
  left_inv
    | ⟨_, _⟩ => Subtype.ext (MonoidHom.ext fun _ => rfl)
  right_inv g := Subtype.ext (MonoidHom.ext fun _ => Subtype.ext rfl)

/-- Subgroup-lattice decomposition `|Hom(A, H)| = ∑_{L ≤ H} |Surj(A, L)|`. -/
theorem card_hom_eq_sum_subgroup_surjCount (A H : Type*) [Group A] [Group H]
    [Fintype A] [Fintype H] :
    Nat.card (A →* H) = ∑ L : Subgroup H, surjCount A L := by
  classical
  have _ : Finite (A →* H) := Finite.of_injective (⇑·) DFunLike.coe_injective
  let _ : Fintype (A →* H) := Fintype.ofFinite (A →* H)
  let _ : ∀ L : Subgroup H, Fintype {f : A →* H // f.range = L} := fun _ => Subtype.fintype _
  have heq1 : Nat.card (A →* H) =
      Nat.card (Σ L : Subgroup H, {f : A →* H // f.range = L}) :=
    Nat.card_congr (Equiv.sigmaFiberEquiv MonoidHom.range).symm
  rw [heq1, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (rangeFiberEquivSurj A H L)

/-- Canonical `p`-Sylow restriction equivalence `(C →* H) ≃ (P →* H)` for a finite commutative
group `C`, Sylow `p`-subgroup `P : Sylow p C`, and finite commutative `p`-group `H`. -/
noncomputable def pSylowHomEquiv {p : ℕ} [Fact p.Prime]
    (C : Type*) [CommGroup C] [Finite C] (P : Sylow p C)
    (H : Type*) [CommGroup H] [Finite H] (hH : IsPGroup p H) :
    (C →* H) ≃ (P →* H) := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype H := Fintype.ofFinite H
  let m : ℕ := P.toSubgroup.index
  have hnot_dvd : ¬ p ∣ m := P.not_dvd_index
  have hcop_p : Nat.Coprime p m := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hnot_dvd
  let kOf : H → ℕ := fun y => Classical.choose (hH y)
  let B : ℕ := ∑ y : H, kOf y
  have hy_pow : ∀ y : H, y ^ (p ^ B) = 1 := by
    intro y
    have hky : y ^ (p ^ kOf y) = 1 := Classical.choose_spec (hH y)
    have hle : kOf y ≤ B :=
      Finset.single_le_sum (f := kOf) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
    obtain ⟨t, ht⟩ := Nat.pow_dvd_pow p hle
    rw [ht, pow_mul, hky, one_pow]
  have hcop : Nat.Coprime m (p ^ B) := (hcop_p.pow_left B).symm
  let u : ℤ := Int.gcdA m (p ^ B)
  let v : ℤ := Int.gcdB m (p ^ B)
  have hbez : (m : ℤ) * u + ((p ^ B : ℕ) : ℤ) * v = 1 := by
    have h := Int.gcd_eq_gcd_ab (m : ℤ) ((p ^ B : ℕ) : ℤ)
    have hgcd : Int.gcd (m : ℤ) ((p ^ B : ℕ) : ℤ) = 1 := hcop
    rw [hgcd, Nat.cast_one] at h
    exact h.symm
  have hy_mu : ∀ y : H, (y ^ m) ^ u = y := by
    intro y
    rw [← zpow_natCast y m, ← zpow_mul]
    have hmu : (m : ℤ) * u = 1 - ((p ^ B : ℕ) : ℤ) * v := by linarith
    rw [hmu, zpow_sub, zpow_one, zpow_mul, zpow_natCast, hy_pow y, one_zpow]
    simp
  have hx_mem : ∀ x : C, x ^ m ∈ P.toSubgroup := by
    intro x
    have hcard_q : Fintype.card (C ⧸ P.toSubgroup) = m := by
      rw [← Nat.card_eq_fintype_card]
      exact P.toSubgroup.index_eq_card.symm
    have hq1 : ((x : C ⧸ P.toSubgroup)) ^ m = 1 := by
      rw [← hcard_q]
      exact pow_card_eq_one
    exact (QuotientGroup.eq_one_iff (x ^ m)).mp (by simpa using hq1)
  let powHom : C →* P.toSubgroup :=
    { toFun := fun x => ⟨x ^ m, hx_mem x⟩
      map_one' := Subtype.ext (one_pow m)
      map_mul' := fun x₁ x₂ => Subtype.ext (mul_pow x₁ x₂ m) }
  let zpowHom : H →* H :=
    { toFun := fun y => y ^ u
      map_one' := one_zpow u
      map_mul' := fun y₁ y₂ => mul_zpow y₁ y₂ u }
  refine
    { toFun := fun f => f.comp P.toSubgroup.subtype
      invFun := fun g => zpowHom.comp (g.comp powHom)
      left_inv := fun f => ?_
      right_inv := fun g => ?_ }
  · ext x
    change (f (x ^ m)) ^ u = f x
    rw [map_pow]
    exact hy_mu (f x)
  · ext z
    change (g ⟨(z : C) ^ m, hx_mem z⟩) ^ u = g z
    have hz : (⟨(z : C) ^ m, hx_mem z⟩ : P.toSubgroup) = z ^ m := rfl
    rw [hz, map_pow]
    exact hy_mu (g z)

/-- Restricting to a Sylow `p`-subgroup `P : Sylow p C` preserves surjectivity onto any finite
commutative `p`-group `H`. -/
theorem surjective_comp_pSylow_iff {p : ℕ} [Fact p.Prime]
    {C : Type*} [CommGroup C] [Finite C] (P : Sylow p C)
    {H : Type*} [CommGroup H] [Finite H] (hH : IsPGroup p H) (f : C →* H) :
    Function.Surjective (f.comp P.toSubgroup.subtype) ↔ Function.Surjective f := by
  refine ⟨fun h y => let ⟨z, hz⟩ := h y; ⟨z.1, hz⟩, fun hf => ?_⟩
  let L : Subgroup H := (f.comp P.toSubgroup.subtype).range
  have hQ : IsPGroup p (H ⧸ L) := fun q => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, hk⟩ := hH y
    exact ⟨k, by rw [← QuotientGroup.mk_pow, hk, QuotientGroup.mk_one]⟩
  let qHom : H →* H ⧸ L := QuotientGroup.mk' L
  have hEq : (pSylowHomEquiv C P (H ⧸ L) hQ) (qHom.comp f) =
      (pSylowHomEquiv C P (H ⧸ L) hQ) 1 := by
    ext z
    change QuotientGroup.mk (f z.1) = (1 : H ⧸ L)
    exact (QuotientGroup.eq_one_iff (f z.1)).mpr ⟨z, rfl⟩
  have hf0 : qHom.comp f = 1 := (pSylowHomEquiv C P (H ⧸ L) hQ).injective hEq
  intro y
  obtain ⟨x, rfl⟩ := hf y
  have h1 : QuotientGroup.mk (s := L) (f x) = 1 :=
    congrArg (fun φ : C →* H ⧸ L => φ x) hf0
  exact (QuotientGroup.eq_one_iff (f x)).mp h1

/-- Restricting to a Sylow `p`-subgroup `P : Sylow p C` preserves surjection counts onto any finite
commutative `p`-group `H`: `surjCount C H = surjCount P H`. -/
theorem pSylow_surjCount_eq {p : ℕ} [Fact p.Prime]
    (C : Type*) [CommGroup C] [Finite C] (P : Sylow p C)
    (H : Type*) [CommGroup H] [Finite H] (hH : IsPGroup p H) :
    surjCount C H = surjCount P H := by
  let e := pSylowHomEquiv C P H hH
  refine Nat.card_congr
    { toFun := fun f =>
        ⟨e f.1, (surjective_comp_pSylow_iff P hH f.1).mpr f.2⟩
      invFun := fun g =>
        ⟨e.symm g.1, (surjective_comp_pSylow_iff P hH (e.symm g.1)).mp
          (by
            have hcomp : (e.symm g.1).comp P.toSubgroup.subtype = g.1 := e.apply_symm_apply g.1
            rw [hcomp]
            exact g.2)⟩
      left_inv := fun f => Subtype.ext (e.symm_apply_apply f.1)
      right_inv := fun g => Subtype.ext (e.apply_symm_apply g.1) }

end TruthMines.CohenLenstraImaginaryQuadratic
