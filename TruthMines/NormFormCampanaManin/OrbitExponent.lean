module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Galois Orbit Log-Manin Exponents and Mackey Decomposition for Norm-Form Orbifolds

For a Galois extension `E / K` of degree `d = |G|` with Galois group `G = Gal(E/K)` and
orbifold weight `m ≥ 2`, the log-Manin exponent governing weak Campana points (`m`-full norm
values) on `(ℙ^{d-1}_K, (1 - 1/m) Z(N_ω))` is the number of `G`-orbits

`b(G, m) = # ( { w : G → ℕ | (∃ g, w g = 0) ∧ ∑ g, w g = m } / G )`,

where `G` acts on the left by `(y • w) g = w (g * y)`.
-/

open Finset

@[expose] public section

namespace TruthMines.NormFormCampanaManin

section WeightVectors

/-- Boundary weight vectors `Γ_{M°}(G, m) = {w : G → ℕ | (∃ g, w g = 0) ∧ ∑ g, w g = m}`
parameterizing boundary strata of total multiplicity `m` not vanishing identically on `T`. -/
structure WeightVec (G : Type*) [Fintype G] (m : ℕ) where
  toFun : G → ℕ
  exists_zero : ∃ g : G, toFun g = 0
  sum_eq : ∑ g : G, toFun g = m

namespace WeightVec

variable {G : Type*} [Fintype G] {m : ℕ}

instance : FunLike (WeightVec G m) G ℕ where
  coe := WeightVec.toFun
  coe_injective a b h := by cases a; cases b; congr

@[ext]
lemma ext {w₁ w₂ : WeightVec G m} (h : ∀ g, w₁ g = w₂ g) : w₁ = w₂ :=
  DFunLike.ext w₁ w₂ h

@[simp]
lemma toFun_eq_coe (w : WeightVec G m) : w.toFun = (w : G → ℕ) := rfl

@[simp]
lemma coe_mk (f : G → ℕ) (hz : ∃ g, f g = 0) (hs : ∑ g, f g = m) (g : G) :
    (⟨f, hz, hs⟩ : WeightVec G m) g = f g := rfl

lemma sum_coe (w : WeightVec G m) : ∑ g : G, w g = m := w.sum_eq

lemma exists_coe_zero (w : WeightVec G m) : ∃ g : G, w g = 0 := w.exists_zero

lemma apply_le (w : WeightVec G m) (g : G) : w g ≤ m := by
  calc
    w g ≤ ∑ x : G, w x := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ g)
    _ = m := w.sum_coe

/-- Bounded `Fin (m + 1)` representation giving computable `Fintype` and `DecidableEq`. -/
abbrev BoundedRep (G : Type*) [Fintype G] (m : ℕ) : Type _ :=
  {v : G → Fin (m + 1) //
    (∃ g : G, (v g : ℕ) = 0) ∧ ∑ g : G, (v g : ℕ) = m}

def equivBoundedRep (G : Type*) [Fintype G] (m : ℕ) :
    BoundedRep G m ≃ WeightVec G m where
  toFun v := ⟨fun g => (v.1 g : ℕ), v.2.1, v.2.2⟩
  invFun w := ⟨fun g => ⟨w g, Nat.lt_succ_of_le (w.apply_le g)⟩, w.exists_coe_zero, w.sum_coe⟩
  left_inv _ := Subtype.ext (funext fun _ => Fin.ext rfl)
  right_inv _ := WeightVec.ext fun _ => rfl

instance : DecidableEq (WeightVec G m) :=
  fun a b => decidable_of_iff ((a : G → ℕ) = (b : G → ℕ)) DFunLike.coe_fn_eq

instance [DecidableEq G] : Fintype (WeightVec G m) :=
  Fintype.ofEquiv (BoundedRep G m) (equivBoundedRep G m)

end WeightVec

section Action

variable {G : Type*} [Group G] [Fintype G] {m : ℕ}

instance : MulAction G (WeightVec G m) where
  smul y w :=
    { toFun := fun g => w (g * y)
      exists_zero := by
        obtain ⟨g₀, hg₀⟩ := w.exists_coe_zero
        exact ⟨g₀ * y⁻¹, by simp [hg₀]⟩
      sum_eq := (Fintype.sum_equiv (Equiv.mulRight y)
        (fun g => w (g * y)) (fun g => w g) (fun _ => rfl)).trans w.sum_coe }
  one_smul w := WeightVec.ext fun g => by change w (g * 1) = w g; simp
  mul_smul y₁ y₂ w := WeightVec.ext fun g => by
    change w (g * (y₁ * y₂)) = w (g * y₁ * y₂)
    rw [mul_assoc]

@[simp]
lemma WeightVec.smul_apply (y : G) (w : WeightVec G m) (g : G) :
    (y • w) g = w (g * y) := rfl

end Action

/-- The `G`-orbit quotient `Γ_{M°}(G, m) / G`. -/
abbrev WeightOrbit (G : Type*) [Group G] [Fintype G] (m : ℕ) : Type _ :=
  MulAction.orbitRel.Quotient G (WeightVec G m)

/-- Projection `Γ_{M°}(G, m) → Γ_{M°}(G, m) / G`. -/
def toWeightOrbit {G : Type*} [Group G] [Fintype G] {m : ℕ} (w : WeightVec G m) :
    WeightOrbit G m :=
  Quotient.mk (MulAction.orbitRel G (WeightVec G m)) w

instance (G : Type*) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) :
    DecidableRel (MulAction.orbitRel G (WeightVec G m)).r :=
  fun _ _ => Fintype.decidableExistsFintype

instance (G : Type*) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) :
    Fintype (WeightOrbit G m) :=
  Quotient.fintype (MulAction.orbitRel G (WeightVec G m))

/-- The exact Galois-orbit log-Manin exponent `b(G, m) = #(Γ_{M°}(G, m) / G)`. -/
def orbitExponent (G : Type*) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) : ℕ :=
  Fintype.card (WeightOrbit G m)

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

end WeightVectors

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

end TruthMines.NormFormCampanaManin
