module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.Finite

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

/-- Streeter's cyclic/prime-degree formula `((d + m - 1).choose (d - 1) - (m - 1).choose (d - 1)) / d`. -/
def streeterExponent (d m : ℕ) : ℕ :=
  ((d + m - 1).choose (d - 1) - (m - 1).choose (d - 1)) / d

lemma weightVec_nonempty {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hd : 2 ≤ Fintype.card G) {m : ℕ} :
    Nonempty (WeightVec G m) := by
  have h1 : 1 < Fintype.card G := lt_of_lt_of_le one_lt_two hd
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

lemma stabilizer_ne_top {G : Type*} [Group G] [Fintype G]
    {m : ℕ} (hm : 1 ≤ m) (w : WeightVec G m) :
    MulAction.stabilizer G w ≠ ⊤ := by
  intro htop
  have hconst : ∀ g : G, w g = w 1 := by
    intro g
    have hg : g ∈ MulAction.stabilizer G w := htop ▸ Subgroup.mem_top g
    have hgw : g • w = w := hg
    simpa using congrArg (fun v : WeightVec G m => v 1) hgw
  obtain ⟨g₀, hg₀⟩ := w.exists_coe_zero
  have h0 : w 1 = 0 := (hconst g₀).symm.trans hg₀
  have hsum : ∑ g : G, w g = 0 := sum_eq_zero fun g _ => (hconst g).trans h0
  have hw := w.sum_coe
  omega

lemma card_stabilizer_dvd_sum {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {m : ℕ} (w : WeightVec G m) :
    Nat.card (MulAction.stabilizer G w) ∣ m := by
  classical
  let H := MulAction.stabilizer G w
  let f : G ⧸ H → ℕ := fun q => Quotient.liftOn' q (fun g => w g) (fun a b hab => by
    have hmem : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
    have hsmul : (a⁻¹ * b) • w = w := hmem
    have hval := congrArg (fun v : WeightVec G m => v a) hsmul
    simpa [mul_assoc] using hval.symm)
  have hfib : ∑ g : G, w g =
      ∑ q : G ⧸ H, ∑ g ∈ univ.filter (fun x : G => (x : G ⧸ H) = q), w g :=
    (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) (fun g => w g)).symm
  have hq : ∀ q : G ⧸ H,
      ∑ g ∈ univ.filter (fun x : G => (x : G ⧸ H) = q), w g = f q * Nat.card H := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    have hval : ∀ g ∈ univ.filter (fun x : G => (x : G ⧸ H) = (a : G ⧸ H)),
        w g = f (a : G ⧸ H) := by
      intro g hg
      have hga : (g : G ⧸ H) = (a : G ⧸ H) := (mem_filter.mp hg).2
      change f (g : G ⧸ H) = f (a : G ⧸ H)
      rw [hga]
    rw [sum_congr rfl hval, sum_const, smul_eq_mul, mul_comm]
    congr 1
    let e : H ≃ {x : G // (x : G ⧸ H) = (a : G ⧸ H)} :=
      { toFun := fun h => ⟨a * h.1, QuotientGroup.eq.mpr (by simp [h.2])⟩
        invFun := fun x => ⟨a⁻¹ * x.1, QuotientGroup.eq.mp x.2.symm⟩
        left_inv := fun h => Subtype.ext (by simp)
        right_inv := fun x => Subtype.ext (by simp) }
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    simpa [Fintype.card_subtype] using (Fintype.card_congr e).symm
  have heq : m = (∑ q : G ⧸ H, f q) * Nat.card H := by
    calc
      m = ∑ g : G, w g := w.sum_coe.symm
      _ = (∑ q : G ⧸ H, f q) * Nat.card H := by
        rw [hfib, sum_congr rfl fun q _ => hq q, ← sum_mul]
  exact ⟨∑ q : G ⧸ H, f q, heq.trans (mul_comm _ _)⟩

lemma card_stabilizer_dvd_gcd {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {m : ℕ} (w : WeightVec G m) :
    Nat.card (MulAction.stabilizer G w) ∣ Nat.gcd (Fintype.card G) m := by
  refine Nat.dvd_gcd ?_ (card_stabilizer_dvd_sum w)
  simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card (MulAction.stabilizer G w)

end WeightVectors

section StarsAndBars

private lemma sum_choose_antidiagonal (k m : ℕ) :
    ∑ i ∈ range (m + 1), (k + i).choose k = (k + m + 1).choose (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, show k + (m + 1) + 1 = (k + m + 1) + 1 by omega,
      Nat.choose_succ_succ' (k + m + 1) k, add_comm ((k + m + 1).choose (k + 1)),
      show k + (m + 1) = k + m + 1 by omega]

private structure TupleSum (d m : ℕ) where
  toFun : Fin d → ℕ
  sum_eq : ∑ i : Fin d, toFun i = m

private lemma TupleSum.ext {d m : ℕ} {a b : TupleSum d m} (h : ∀ i, a.toFun i = b.toFun i) :
    a = b := by
  cases a; cases b; simp only [mk.injEq]; exact funext h

private lemma TupleSum.apply_le {d m : ℕ} (v : TupleSum d m) (i : Fin d) :
    v.toFun i ≤ m := by
  calc
    v.toFun i ≤ ∑ j : Fin d, v.toFun j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    _ = m := v.sum_eq

private def tupleSumBoundedEquiv (d m : ℕ) :
    {v : Fin d → Fin (m + 1) // ∑ i : Fin d, (v i : ℕ) = m} ≃ TupleSum d m where
  toFun v := ⟨fun i => (v.1 i : ℕ), v.2⟩
  invFun v := ⟨fun i => ⟨v.toFun i, Nat.lt_succ_of_le (v.apply_le i)⟩, v.sum_eq⟩
  left_inv _ := Subtype.ext (funext fun _ => Fin.ext rfl)
  right_inv _ := TupleSum.ext fun _ => rfl

private instance (d m : ℕ) : Fintype (TupleSum d m) :=
  Fintype.ofEquiv _ (tupleSumBoundedEquiv d m)

private lemma card_tupleSum : ∀ (d m : ℕ), 1 ≤ d →
    Fintype.card (TupleSum d m) = (d + m - 1).choose (d - 1)
  | 0, _, hd => by omega
  | 1, m, _ => by
    have hcard : Fintype.card (TupleSum 1 m) = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ => m, by simp⟩, fun v => ?_⟩
      refine TupleSum.ext fun (i : Fin 1) => ?_
      fin_cases i
      simpa using v.sum_eq
    rw [hcard]
    simp
  | d + 2, m, _ => by
    let splitEquiv : TupleSum (d + 2) m ≃ Σ a : Fin (m + 1), TupleSum (d + 1) (m - a.1) :=
      { toFun := fun v =>
          ⟨⟨v.toFun 0, Nat.lt_succ_of_le (v.apply_le 0)⟩,
           ⟨fun i => v.toFun i.succ, by
            have h := Fin.sum_univ_succ v.toFun
            rw [v.sum_eq] at h
            exact Nat.eq_sub_of_add_eq' h.symm⟩⟩
        invFun := fun p =>
          ⟨Fin.cons p.1.1 p.2.toFun, by
            rw [Fin.sum_univ_succ, Fin.cons_zero]
            simp only [Fin.cons_succ]
            have h2 := p.2.sum_eq
            have hle : p.1.1 ≤ m := Nat.le_of_lt_succ p.1.2
            omega⟩
        left_inv := fun v => TupleSum.ext fun (i : Fin (d + 2)) =>
          Fin.cases rfl (fun _ => rfl) i
        right_inv := fun p => by
          rcases p with ⟨⟨a, ha⟩, w⟩
          refine Sigma.ext (Fin.ext (by simp)) (heq_of_eq (TupleSum.ext fun i => by simp)) }
    rw [Fintype.card_congr splitEquiv, Fintype.card_sigma]
    have hrec : ∀ a : Fin (m + 1),
        Fintype.card (TupleSum (d + 1) (m - a.1)) = (d + (m - a.1)).choose d := by
      intro a
      rw [card_tupleSum (d + 1) (m - a.1) (by omega)]
      congr 1; omega
    simp_rw [hrec]
    rw [Fin.sum_univ_eq_sum_range (fun j => (d + (m - j)).choose d) (m + 1)]
    have hrefl : ∑ j ∈ range (m + 1), (d + (m - j)).choose d =
        ∑ i ∈ range (m + 1), (d + i).choose d := by
      rw [← Finset.sum_range_reflect (fun i => (d + i).choose d) (m + 1)]
      refine sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [show m + 1 - 1 - j = m - j by omega]
    rw [hrefl, sum_choose_antidiagonal d m]
    congr 1; omega

lemma card_weightVec {G : Type*} [Fintype G] [DecidableEq G]
    (hd : 2 ≤ Fintype.card G) {m : ℕ} :
    Fintype.card (WeightVec G m) =
      (Fintype.card G + m - 1).choose (Fintype.card G - 1) -
        (m - 1).choose (Fintype.card G - 1) := by
  classical
  set d := Fintype.card G with hd_def
  let eG : Fin d ≃ G := (Fintype.equivFin G).symm
  let AllTuple : Type _ := {v : G → ℕ // ∑ g : G, v g = m}
  let eAll : TupleSum d m ≃ AllTuple :=
    { toFun := fun v => ⟨fun g => v.toFun (eG.symm g),
        (Fintype.sum_equiv eG.symm (fun g => v.toFun (eG.symm g)) v.toFun (fun _ => rfl)).trans
          v.sum_eq⟩
      invFun := fun v => ⟨fun i => v.1 (eG i),
        (Fintype.sum_equiv eG (fun i => v.1 (eG i)) v.1 (fun _ => rfl)).trans v.2⟩
      left_inv := fun v => TupleSum.ext fun i => by change v.toFun (eG.symm (eG i)) = v.toFun i; simp
      right_inv := fun v => Subtype.ext (funext fun g => by simp) }
  let _ : Fintype AllTuple := Fintype.ofEquiv _ eAll
  have hAllCard : Fintype.card AllTuple = (d + m - 1).choose (d - 1) := by
    rw [← Fintype.card_congr eAll, card_tupleSum d m (by omega)]
  let hasZeroPred : AllTuple → Prop := fun v => ∃ g : G, v.1 g = 0
  let eWV : {v : AllTuple // hasZeroPred v} ≃ WeightVec G m :=
    { toFun := fun v => ⟨v.1.1, v.2, v.1.2⟩
      invFun := fun w => ⟨⟨(w : G → ℕ), w.sum_coe⟩, w.exists_coe_zero⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => WeightVec.ext fun _ => rfl }
  have hpart : Fintype.card {v : AllTuple // hasZeroPred v} +
      Fintype.card {v : AllTuple // ¬ hasZeroPred v} = Fintype.card AllTuple :=
    (Fintype.card_subtype_or_disjoint hasZeroPred (fun v => ¬ hasZeroPred v)
      (Set.disjoint_iff.mpr fun _ h => h.2 h.1)).symm.trans
      (Fintype.card_congr (Equiv.subtypeUnivEquiv fun x : AllTuple => em (hasZeroPred x)))
  rw [← Fintype.card_congr eWV]
  suffices hPosCard : Fintype.card {v : AllTuple // ¬ hasZeroPred v} = (m - 1).choose (d - 1) by
    omega
  by_cases hmd : m < d
  · have _ : IsEmpty {v : AllTuple // ¬ hasZeroPred v} := ⟨fun v => by
      have hge : ∀ g : G, 1 ≤ v.1.1 g := by
        intro g
        by_contra h0
        exact v.2 ⟨g, by omega⟩
      have hsum : d ≤ ∑ g : G, v.1.1 g := by
        simpa [hd_def] using sum_le_sum (s := (univ : Finset G)) (fun g _ => hge g)
      rw [v.1.2] at hsum
      omega⟩
    rw [Fintype.card_eq_zero]
    rcases m with _ | m'
    · simp; exact (Nat.choose_eq_zero_of_lt (by omega)).symm
    · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  · have hdm : d ≤ m := Nat.le_of_not_lt hmd
    let ePos : {v : AllTuple // ¬ hasZeroPred v} ≃ TupleSum d (m - d) :=
      { toFun := fun v =>
          ⟨fun i => v.1.1 (eG i) - 1, by
            have hge : ∀ i : Fin d, 1 ≤ v.1.1 (eG i) := by
              intro i
              by_contra h0
              exact v.2 ⟨eG i, by omega⟩
            have h1 : ∑ i : Fin d, (v.1.1 (eG i) - 1 + 1) = ∑ i : Fin d, v.1.1 (eG i) :=
              sum_congr rfl fun i _ => Nat.sub_add_cancel (hge i)
            have h2 : ∑ i : Fin d, v.1.1 (eG i) = m :=
              (Fintype.sum_equiv eG (fun i => v.1.1 (eG i)) v.1.1 (fun _ => rfl)).trans v.1.2
            rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
              mul_one, h2] at h1
            exact Nat.eq_sub_of_add_eq h1⟩
        invFun := fun u =>
          ⟨⟨fun g => u.toFun (eG.symm g) + 1, by
            have h1 : ∑ g : G, u.toFun (eG.symm g) = m - d :=
              (Fintype.sum_equiv eG.symm (fun g => u.toFun (eG.symm g)) u.toFun
                (fun _ => rfl)).trans u.sum_eq
            rw [sum_add_distrib, h1, sum_const, card_univ, ← hd_def, smul_eq_mul, mul_one,
              Nat.sub_add_cancel hdm]⟩, fun ⟨g, hg⟩ => by
                have : u.toFun (eG.symm g) + 1 = 0 := hg
                omega⟩
        left_inv := fun v => by
          apply Subtype.ext; apply Subtype.ext; funext g
          have hg : 1 ≤ v.1.1 g := by
            by_contra h0; exact v.2 ⟨g, by omega⟩
          simp [Nat.sub_add_cancel hg]
        right_inv := fun u => TupleSum.ext fun i => by
          change (u.toFun (eG.symm (eG i)) + 1) - 1 = u.toFun i
          simp }
    rw [Fintype.card_congr ePos, card_tupleSum d (m - d) (by omega)]
    congr 1; omega

private lemma orbitExponent_mul_eq_card_of_trivial_stab
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m : ℕ}
    (hfree : ∀ w : WeightVec G m, Nat.card (MulAction.stabilizer G w) = 1) :
    orbitExponent G m * Fintype.card G = Fintype.card (WeightVec G m) := by
  classical
  have hpart : Fintype.card (WeightVec G m) =
      ∑ o : WeightOrbit G m, Fintype.card {w : WeightVec G m // toWeightOrbit w = o} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv toWeightOrbit).symm
  have horb : ∀ o : WeightOrbit G m,
      Fintype.card {w : WeightVec G m // toWeightOrbit w = o} = Fintype.card G := by
    intro o
    obtain ⟨w, rfl⟩ := Quotient.exists_rep o
    have heq : {x : WeightVec G m // toWeightOrbit x = ⟦w⟧} ≃ MulAction.orbit G w :=
      Equiv.subtypeEquivRight fun _ => Quotient.eq''
    change Fintype.card {x : WeightVec G m // toWeightOrbit x = ⟦w⟧} = Fintype.card G
    rw [Fintype.card_congr heq]
    have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G w
    have hstab : Fintype.card (MulAction.stabilizer G w) = 1 := by
      rw [← Nat.card_eq_fintype_card]; exact hfree w
    rw [hstab, mul_one] at hmul
    exact hmul
  rw [hpart, sum_congr rfl fun o _ => horb o, sum_const, card_univ, smul_eq_mul]
  rfl

/-- Unconditional agreement with Streeter's formula whenever `gcd(|G|, m) = 1`. -/
theorem orbitExponent_eq_streeter_of_coprime
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hd : 2 ≤ Fintype.card G) {m : ℕ}
    (hcop : Nat.Coprime (Fintype.card G) m) :
    orbitExponent G m = streeterExponent (Fintype.card G) m := by
  have hmul : orbitExponent G m * Fintype.card G = Fintype.card (WeightVec G m) := by
    refine orbitExponent_mul_eq_card_of_trivial_stab fun w => ?_
    have hdvd := card_stabilizer_dvd_gcd w
    rw [hcop.gcd_eq_one] at hdvd
    exact Nat.dvd_one.mp hdvd
  rw [streeterExponent, ← card_weightVec (by omega), ← hmul,
    Nat.mul_div_cancel _ (by omega)]

/-- Unconditional agreement with Streeter's formula whenever `|G|` is prime (for all `m ≥ 1`). -/
theorem orbitExponent_eq_streeter_of_prime
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hp : (Fintype.card G).Prime) {m : ℕ} (hm : 1 ≤ m) :
    orbitExponent G m = streeterExponent (Fintype.card G) m := by
  have hmul : orbitExponent G m * Fintype.card G = Fintype.card (WeightVec G m) := by
    refine orbitExponent_mul_eq_card_of_trivial_stab fun w => ?_
    have hdvd : Nat.card (MulAction.stabilizer G w) ∣ Fintype.card G := by
      simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card (MulAction.stabilizer G w)
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | htop
    · exact h1
    · exfalso
      apply stabilizer_ne_top hm w
      exact Subgroup.eq_top_of_card_eq _ (by simpa [Nat.card_eq_fintype_card] using htop)
  rw [streeterExponent, ← card_weightVec hp.two_le,
    ← hmul, Nat.mul_div_cancel _ hp.pos]

end StarsAndBars

section BifurcationAndMackey

/-- Burnside fixed-point count for `orbitExponent` via `BoundedRep`, enabling pure kernel `decide`. -/
lemma orbitExponent_mul_card_eq_burnside
    (G : Type*) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) :
    orbitExponent G m * Fintype.card G =
      ∑ g : G, ((univ : Finset (WeightVec.BoundedRep G m)).filter
        (fun v => ∀ x : G, v.1 (x * g) = v.1 x)).card := by
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (WeightVec G m)
  rw [orbitExponent, ← hburn]
  refine sum_congr rfl fun g _ => ?_
  rw [Fintype.card_of_subtype ((univ : Finset (WeightVec G m)).filter (fun w => g • w = w))
    (fun w => by simp [MulAction.mem_fixedBy])]
  refine card_bij (fun w _ => (WeightVec.equivBoundedRep G m).symm w) ?_ ?_ ?_
  · intro w hw
    have hfix : g • w = w := (mem_filter.mp hw).2
    refine mem_filter.mpr ⟨mem_univ _, fun x => Fin.ext ?_⟩
    exact congrArg (fun u : WeightVec G m => u x) hfix
  · intro a _ b _ h
    exact (WeightVec.equivBoundedRep G m).symm.injective h
  · intro v hv
    have hvfix : ∀ x : G, v.1 (x * g) = v.1 x := (mem_filter.mp hv).2
    refine ⟨WeightVec.equivBoundedRep G m v, ?_, (WeightVec.equivBoundedRep G m).symm_apply_apply v⟩
    refine mem_filter.mpr ⟨mem_univ _, WeightVec.ext fun x => ?_⟩
    exact congrArg Fin.val (hvfix x)

/-- Cyclic degree-`4` group `C_4`. -/
abbrev CyclicFour : Type := Multiplicative (ZMod 4)

/-- Klein four-group `V_4 = C_2 × C_2`. -/
abbrev KleinFour : Type := Multiplicative (ZMod 2 × ZMod 2)

instance : Fintype CyclicFour := Fintype.ofEquiv (ZMod 4) Multiplicative.ofAdd

instance : Fintype KleinFour := Fintype.ofEquiv (ZMod 2 × ZMod 2) Multiplicative.ofAdd

theorem orbitExponent_cyclicFour_two : orbitExponent CyclicFour 2 = 3 := by
  have hcard : Fintype.card CyclicFour = 4 := by decide
  have hburn : ∑ g : CyclicFour, ((univ : Finset (WeightVec.BoundedRep CyclicFour 2)).filter
      (fun v => ∀ x : CyclicFour, v.1 (x * g) = v.1 x)).card = 12 := by decide
  have hmul := orbitExponent_mul_card_eq_burnside CyclicFour 2
  rw [hcard, hburn] at hmul
  omega

theorem orbitExponent_kleinFour_two : orbitExponent KleinFour 2 = 4 := by
  have hcard : Fintype.card KleinFour = 4 := by decide
  have hburn : ∑ g : KleinFour, ((univ : Finset (WeightVec.BoundedRep KleinFour 2)).filter
      (fun v => ∀ x : KleinFour, v.1 (x * g) = v.1 x)).card = 16 := by decide
  have hmul := orbitExponent_mul_card_eq_burnside KleinFour 2
  rw [hcard, hburn] at hmul
  omega

/-- Explicit Galois-group bifurcation of the log-Manin exponent in the composite
non-coprime regime `(d, m) = (4, 2)`: two groups of the same order `4` yield distinct
strictly positive integer log-Manin exponents `3 ≠ 4`. -/
theorem orbitExponent_bifurcation_deg_four :
    Fintype.card CyclicFour = 4 ∧
    Fintype.card KleinFour = 4 ∧
    orbitExponent CyclicFour 2 = 3 ∧
    orbitExponent KleinFour 2 = 4 ∧
    orbitExponent CyclicFour 2 ≠ orbitExponent KleinFour 2 := by
  refine ⟨by decide, by decide, orbitExponent_cyclicFour_two, orbitExponent_kleinFour_two, ?_⟩
  rw [orbitExponent_cyclicFour_two, orbitExponent_kleinFour_two]
  decide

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
end BifurcationAndMackey

end TruthMines.NormFormCampanaManin
