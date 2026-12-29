module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.GroupAction.Quotient
public import TruthMines.Results.NormFormCampanaManin.Statement.OrbitExponent

/-!
# Auxiliary Lemmas and Mackey Orbit-Sum Identity for Norm-Form Campana Points

Remaining lemmas extracted from `OrbitExponent.lean`.
-/

open Finset

@[expose] public section

namespace TruthMines.Results.NormFormCampanaManin

variable {G : Type*} [Group G] [Fintype G] {m : ℕ}

@[simp]
lemma WeightVec.smul_apply (y : G) (w : WeightVec G m) (g : G) :
    (y • w) g = w (g * y) := rfl



lemma weightVec_nonempty {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hd : 2 ≤ Fintype.card G) {m : ℕ} :
    Nonempty (WeightVec G m) := by
  have h1 : 1 < Fintype.card G := lt_of_lt_of_le Nat.one_lt_two hd
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp h1
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  exact ⟨⟨fun g => if g = 1 then m else 0,
    ⟨g₀, ite_eq_right_iff.mpr fun h => (hg₀ h).elim⟩, by simp⟩⟩

lemma orbitExponent_pos {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hd : 2 ≤ Fintype.card G) (m : ℕ) :
    0 < orbitExponent G m := by
  obtain ⟨w⟩ := weightVec_nonempty (m := m) hd
  have : Nonempty (WeightOrbit G m) := ⟨toWeightOrbit w⟩
  exact Fintype.card_pos


noncomputable section Mackey

variable {G : Type*} [Group G] [Fintype G] {m : ℕ}

/-- Chosen orbit representative `w_o ∈ Γ_{M°}(G, m)` for each orbit `o ∈ Γ_{M°}(G, m) / G`. -/
def orbitRep (o : WeightOrbit G m) : WeightVec G m :=
  Quotient.out o

/-- Stabilizer subgroup `H_o = Stab_G(w_o) ≤ G` of the chosen orbit representative. -/
def orbitStab (o : WeightOrbit G m) : Subgroup G :=
  MulAction.stabilizer G (orbitRep o)

/-- Canonical `G`-equivariant evaluation `G ⧸ H_o → Γ_{M°}(G, m)` onto the orbit `o`. -/
def orbitCosetEval (o : WeightOrbit G m) (q : G ⧸ orbitStab o) : WeightVec G m :=
  Quotient.liftOn' q (fun y => y • orbitRep o) fun a b hab => by
    have hmem : a⁻¹ * b ∈ orbitStab o := QuotientGroup.leftRel_apply.mp hab
    have hfix : (a⁻¹ * b) • orbitRep o = orbitRep o := hmem
    calc
      a • orbitRep o = a • ((a⁻¹ * b) • orbitRep o) := by rw [hfix]
      _ = b • orbitRep o := by rw [← mul_smul, mul_inv_cancel_left]

@[simp]
lemma orbitCosetEval_mk (o : WeightOrbit G m) (y : G) :
    orbitCosetEval o (y : G ⧸ orbitStab o) = y • orbitRep o := rfl

lemma orbitCosetEval_smul (o : WeightOrbit G m) (g : G) (q : G ⧸ orbitStab o) :
    orbitCosetEval o (g • q) = g • orbitCosetEval o q := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  change orbitCosetEval o ((g * y : G) : G ⧸ orbitStab o) = g • (y • orbitRep o)
  rw [orbitCosetEval_mk, mul_smul]

lemma orbitCosetEval_injective (o : WeightOrbit G m) :
    Function.Injective (orbitCosetEval o) := by
  intro q₁ q₂ h
  obtain ⟨y₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨y₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  simp only [orbitCosetEval_mk] at h
  apply QuotientGroup.eq.mpr
  change (y₁⁻¹ * y₂) • orbitRep o = orbitRep o
  rw [mul_smul, ← h, inv_smul_smul]

lemma toWeightOrbit_orbitCosetEval (o : WeightOrbit G m) (q : G ⧸ orbitStab o) :
    toWeightOrbit (orbitCosetEval o q) = o := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  rw [orbitCosetEval_mk]
  have hrel : (MulAction.orbitRel G (WeightVec G m)).r (y • orbitRep o) (orbitRep o) := ⟨y, rfl⟩
  exact (Quotient.sound hrel).trans (Quotient.out_eq o)

lemma orbitCosetEval_fixed_iff (o : WeightOrbit G m) (D : Subgroup G) (q : G ⧸ orbitStab o) :
    (∀ d : D, (d : G) • orbitCosetEval o q = orbitCosetEval o q) ↔
      (∀ d : D, (d : G) • q = q) := by
  refine forall_congr' fun d => ?_
  rw [← orbitCosetEval_smul, (orbitCosetEval_injective o).eq_iff]

/-- Mackey double-coset decomposition of `D`-invariant boundary weight vectors:
for every decomposition subgroup `D ≤ G`, summing any function `f` over `D`-fixed vectors
`w ∈ (Γ_{M°}(G, m))^D` equals the double sum over orbits `o ∈ Γ_{M°}(G, m) / G` and
`D`-fixed cosets `q ∈ (G ⧸ H_o)^D`. -/
theorem mackey_fixed_orbit_sum [DecidableEq G] {M : Type*} [AddCommMonoid M]
    (D : Subgroup G) (f : WeightVec G m → M)
    [DecidablePred (fun w : WeightVec G m => ∀ d : D, (d : G) • w = w)]
    [∀ o : WeightOrbit G m, Fintype (G ⧸ orbitStab o)]
    [∀ o : WeightOrbit G m, DecidablePred (fun q : G ⧸ orbitStab o => ∀ d : D, (d : G) • q = q)] :
    ∑ w ∈ univ.filter (fun w : WeightVec G m => ∀ d : D, (d : G) • w = w), f w =
      ∑ o : WeightOrbit G m,
        ∑ q ∈ univ.filter (fun q : G ⧸ orbitStab o => ∀ d : D, (d : G) • q = q),
          f (orbitCosetEval o q) := by
  classical
  let fixedW := univ.filter (fun w : WeightVec G m => ∀ d : D, (d : G) • w = w)
  have hfib : ∑ w ∈ fixedW, f w =
      ∑ o : WeightOrbit G m, ∑ w ∈ fixedW.filter (fun w => toWeightOrbit w = o), f w :=
    (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) f).symm
  rw [hfib]
  refine sum_congr rfl fun o _ => ?_
  symm
  refine sum_bij (fun q _ => orbitCosetEval o q) ?_ ?_ ?_ ?_
  · intro q hq
    have hqf : ∀ d : D, (d : G) • q = q := (mem_filter.mp hq).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, toWeightOrbit_orbitCosetEval o q⟩
    exact (orbitCosetEval_fixed_iff o D q).mpr hqf
  · intro q₁ _ q₂ _ h
    exact orbitCosetEval_injective o h
  · intro w hw
    obtain ⟨hwf, hwo⟩ := mem_filter.mp hw
    have hwfix : ∀ d : D, (d : G) • w = w := (mem_filter.mp hwf).2
    have hrel : (MulAction.orbitRel G (WeightVec G m)).r w (orbitRep o) :=
      Quotient.exact (hwo.trans (Quotient.out_eq o).symm)
    obtain ⟨y, rfl⟩ := hrel
    refine ⟨(y : G ⧸ orbitStab o), ?_, rfl⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact (orbitCosetEval_fixed_iff o D (y : G ⧸ orbitStab o)).mp hwfix
  · intros; rfl

end Mackey

end TruthMines.Results.NormFormCampanaManin
