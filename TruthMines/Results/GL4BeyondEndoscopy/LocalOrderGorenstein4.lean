-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrderProduct4
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice

/-! # The actual monogenic local Gorenstein pairing

The pairing is the top power-basis coordinate of the actual product in
the completed characteristic algebra. Its antidiagonal is one and the
entries below the antidiagonal vanish. These facts prove integral
self-duality directly, even for a split completion. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set Module
open scoped Classical Polynomial BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local

variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "F" => Place.Completion (Place.fin v)
local notation "O" => integers F
local notation "W" => Place.Above (algebraMap ℚ E₀) (Place.fin v)
local notation "B" => monogenicLocalProduct4 P v
local notation "R₀" => (RingHom.range (monogenicLocalOrderEmbed4 P v))
local notation "d" => (Polynomial.natDegree (monogenicLocalIntegralPoly4 P v))

@[reducible] local instance localAboveNormedAlgebraGor4 (w : W) : NormedAlgebra F w.val.Completion :=
  Place.Above.algebra w

@[reducible] local instance localProductAlgebraGor4 : Algebra F B :=
  inferInstanceAs (Algebra F ((w : W) → w.val.Completion))

attribute [local instance] Place.Above.finite

/-- The embedded root in the actual completed characteristic algebra. -/
def localGorensteinRoot4 : B :=
  monogenicLocalOrderEmbed4 P v (AdjoinRoot.root (monogenicLocalIntegralPoly4 P v))

theorem localGorensteinRoot4_mem_order : localGorensteinRoot4 P v ∈ R₀ :=
  ⟨_,rfl⟩

omit [NumberField E₀] in
theorem localGorensteinDegree4_pos (hP : P.Monic) : 0 < d := by
  unfold monogenicLocalIntegralPoly4
  rw [hP.natDegree_map]
  exact (hP.natDegree_map (algebraMap ℤ ℚ)) ▸
    (Fact.out : Irreducible (P.map (algebraMap ℤ ℚ))).natDegree_pos

/-- Powers use the actual transported basis, not a new basis with
independent multiplication rules. -/
theorem localGorensteinBasis4_pow (hP : P.Monic) (i : Fin d) :
    monogenicLocalPowerBasis4 P v hP i = (localGorensteinRoot4 P v)^i.val := by
  let Q₀ : (O).toSubring[X] := monogenicLocalIntegralPoly4 P v
  have hQ₀ : Q₀.Monic := hP.map (algebraMap ℤ O)
  have hb := monogenicMappedBasis4_apply (O).toSubring.subtype Q₀ hQ₀ i
  calc
    _ = monogenicIntegralPresentation4 P v
        ((AdjoinRoot.root (Q₀.map (O).toSubring.subtype)) ^ i.val) :=
      congrArg (monogenicIntegralPresentation4 P v) hb
    _ = _ := ?_
  change monogenicIntegralPresentation4 P v
    ((AdjoinRoot.root ((monogenicLocalIntegralPoly4 P v).map (O).toSubring.subtype)) ^ i.val) = _
  rw [map_pow]
  congr 1
  unfold localGorensteinRoot4
  rw [monogenicLocalOrderEmbed4_eq_comp,RingHom.comp_apply,monogenicBaseMap4,AdjoinRoot.map_root]
  rfl

def localGorensteinTop4 (hP : P.Monic) : Fin d :=
  ⟨d-1,by have := localGorensteinDegree4_pos P v hP; omega⟩

/-- The coefficient functional in the actual top power-basis coordinate. -/
def localGorensteinLinear4 (hP : P.Monic) : B →ₗ[F] F :=
  (monogenicLocalPowerBasis4 P v hP).coord (localGorensteinTop4 P v hP)

/-- The symmetric associative Gorenstein bilinear form. -/
def localGorensteinPair4 (hP : P.Monic) : LinearMap.BilinForm F B :=
  LinearMap.mk₂ F (fun x y => localGorensteinLinear4 P v hP (x*y))
    (by intros; rw [add_mul,map_add])
    (by intros; rw [smul_mul_assoc,map_smul])
    (by intros; rw [mul_add,map_add])
    (by intros; rw [mul_smul_comm,map_smul])

theorem localGorensteinPair4_apply (hP : P.Monic) (x y : B) :
    localGorensteinPair4 P v hP x y = localGorensteinLinear4 P v hP (x*y) := rfl

theorem localGorensteinPair4_comm (hP : P.Monic) (x y : B) :
    localGorensteinPair4 P v hP x y = localGorensteinPair4 P v hP y x := by
  simp only [localGorensteinPair4_apply,mul_comm x y]

theorem localGorensteinPair4_assoc (hP : P.Monic) (x y z : B) :
    localGorensteinPair4 P v hP (x*y) z = localGorensteinPair4 P v hP x (y*z) := by
  simp only [localGorensteinPair4_apply,mul_assoc]

theorem localGorensteinBasis4_mem_order (hP : P.Monic) (i : Fin d) :
    monogenicLocalPowerBasis4 P v hP i ∈ R₀ := by
  rw [localGorensteinBasis4_pow]
  exact (R₀).pow_mem (localGorensteinRoot4_mem_order P v) _

theorem localGorensteinLinear4_integral (hP : P.Monic) {x : B} (hx : x ∈ R₀) :
    localGorensteinLinear4 P v hP x ∈ O := by
  exact (monogenicLocalOrderRange4_iff P v hP x).mp hx (localGorensteinTop4 P v hP)

theorem localGorensteinPair4_integral (hP : P.Monic) {x y : B} (hx : x ∈ R₀) (hy : y ∈ R₀) :
    localGorensteinPair4 P v hP x y ∈ O :=
  localGorensteinLinear4_integral P v hP ((R₀).mul_mem hx hy)

theorem localGorensteinPair4_antidiagonal (hP : P.Monic) (i j : Fin d)
    (hij : i.val+j.val < d) :
    localGorensteinPair4 P v hP
      (monogenicLocalPowerBasis4 P v hP i) (monogenicLocalPowerBasis4 P v hP j) =
      if i.val+j.val = d-1 then 1 else 0 := by
  let b := monogenicLocalPowerBasis4 P v hP
  let t := localGorensteinTop4 P v hP
  let k : Fin d := ⟨i.val+j.val,hij⟩
  have hprod : b i * b j = b k := by
    simp only [b,localGorensteinBasis4_pow,← pow_add,k]
  rw [localGorensteinPair4_apply]
  change b.coord t (b i*b j) = _
  rw [hprod, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  by_cases h : i.val+j.val = d-1
  · have hk : k = t := Fin.ext h
    simp [h,hk]
  · have hk : k ≠ t := fun e => h (congrArg Fin.val e)
    simp [h,hk]

/-- Self-duality of the actual complete order. From the top coefficient
downwards, the antidiagonal equations solve the coordinates without
division: each new coefficient is an integral pairing minus an
integral sum of already determined coefficients. -/
theorem localGorensteinPair4_selfDual (hP : P.Monic) (x : B) :
    (∀ y ∈ R₀, localGorensteinPair4 P v hP x y ∈ O) ↔ x ∈ R₀ := by
  refine ⟨fun hx => ?_,fun hx y hy => localGorensteinPair4_integral P v hP hx hy⟩
  let b := monogenicLocalPowerBasis4 P v hP
  let L := localGorensteinPair4 P v hP
  have hd := localGorensteinDegree4_pos P v hP
  have hc (m : ℕ) : ∀ i : Fin d, d-1-i.val = m → b.repr x i ∈ O := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro i hi
      let j : Fin d := ⟨m,by omega⟩
      have hj : j.val = d-1-i.val := hi.symm
      have hsum : L x (b j) = ∑ k : Fin d, b.repr x k * L (b k) (b j) := by
        let l : B →ₗ[F] F := L.flip (b j)
        change l x = _
        conv_lhs => rw [← b.sum_repr x]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [map_smul]
        rfl
      have hdiag : L (b i) (b j) = 1 := by
        change localGorensteinPair4 P v hP
          (monogenicLocalPowerBasis4 P v hP i) (monogenicLocalPowerBasis4 P v hP j) = 1
        rw [localGorensteinPair4_antidiagonal P v hP i j (by omega),ite_eq_left (by omega)]
      have hsplit : L x (b j) = b.repr x i +
          ∑ k ∈ (Finset.univ : Finset (Fin d)).erase i, b.repr x k * L (b k) (b j) := by
        rw [hsum,← Finset.sum_erase_add _ _ (Finset.mem_univ i),hdiag,mul_one,add_comm]
      have ht (k : Fin d) (hk : k ∈ (Finset.univ : Finset (Fin d)).erase i) :
          b.repr x k * L (b k) (b j) ∈ O := by
        have hne : k ≠ i := Finset.ne_of_mem_erase hk
        by_cases hlt : k.val < i.val
        · have he : L (b k) (b j) = 0 := by
            change localGorensteinPair4 P v hP
              (monogenicLocalPowerBasis4 P v hP k) (monogenicLocalPowerBasis4 P v hP j) = 0
            rw [localGorensteinPair4_antidiagonal P v hP k j (by omega),ite_eq_right (by omega)]
          rw [he,mul_zero]
          exact zero_mem O
        · have hki : i.val < k.val := by
            have hval : k.val ≠ i.val := fun h => hne (Fin.ext h)
            omega
          exact mul_mem (ih (d-1-k.val) (by omega) k rfl)
            (localGorensteinPair4_integral P v hP
              (localGorensteinBasis4_mem_order P v hP k)
              (localGorensteinBasis4_mem_order P v hP j))
      have htail : (∑ k ∈ (Finset.univ : Finset (Fin d)).erase i,
          b.repr x k * L (b k) (b j)) ∈ O :=
        (O).toSubring.sum_mem ht
      have hpair : L x (b j) ∈ O :=
        hx _ (localGorensteinBasis4_mem_order P v hP j)
      have hh := sub_mem hpair htail
      rw [hsplit,add_sub_cancel_right] at hh
      exact hh
  apply (monogenicLocalOrderRange4_iff P v hP x).mpr
  intro i
  exact hc (d-1-i.val) i rfl

local notation "Z" => (monogenicLocalProductIntegers4 P v)

/-- The true conductor, defined by the dual of the maximal local order.
The equality with the usual multiplicative conductor is proved below. -/
def localGorensteinConductor4 (hP : P.Monic) : Ideal Z where
  carrier := {x | ∀ y : Z, localGorensteinPair4 P v hP x.val y.val ∈ O}
  zero_mem' y := by
    change localGorensteinPair4 P v hP 0 y.val ∈ O
    rw [LinearMap.BilinForm.zero_left]
    exact zero_mem O
  add_mem' {x y} hx hy z := by
    change localGorensteinPair4 P v hP (x.val+y.val) z.val ∈ O
    rw [LinearMap.BilinForm.add_left]
    exact add_mem (hx z) (hy z)
  smul_mem' r x hx y := by
    change localGorensteinPair4 P v hP (r.val*x.val) y.val ∈ O
    rw [mul_comm r.val x.val,localGorensteinPair4_assoc]
    exact hx (r*y)

theorem localGorensteinConductor4_iff (hP : P.Monic) (x : Z) :
    x ∈ localGorensteinConductor4 P v hP ↔ ∀ y : Z, (x*y).val ∈ R₀ := by
  constructor
  · intro hx y
    apply (localGorensteinPair4_selfDual P v hP _).mp
    intro z hz
    have hz' : z ∈ monogenicLocalProductIntegers4 P v := by
      obtain ⟨a,rfl⟩ := hz
      exact monogenicLocalOrderEmbed4_integral P v hP a
    change localGorensteinPair4 P v hP (x.val*y.val) z ∈ O
    rw [localGorensteinPair4_assoc]
    change ∀ t : Z, localGorensteinPair4 P v hP x.val t.val ∈ O at hx
    let t : Z := y * (⟨z,hz'⟩ : Z)
    change localGorensteinPair4 P v hP x.val t.val ∈ O
    exact hx t
  · intro hx y
    change localGorensteinLinear4 P v hP (x.val*y.val) ∈ O
    exact localGorensteinLinear4_integral P v hP (hx y)

theorem localGorensteinConductor4_le_order (hP : P.Monic) {x : Z}
    (hx : x ∈ localGorensteinConductor4 P v hP) :
    x.val ∈ R₀ := by
  simpa using (localGorensteinConductor4_iff P v hP x).mp hx 1

/-- Any nonzero scalar conductor already proved for the actual order
is contained in the exact Gorenstein conductor. -/
theorem scalarRange_le_localGorensteinConductor4 (hP : P.Monic)
    (a : F) (ha : ‖a‖ ≤ 1)
    (hc : ∀ x ∈ monogenicLocalProductIntegers4 P v, a • x ∈ R₀) :
    (scalarIntegralProduct4 P v a ha).range ≤ (localGorensteinConductor4 P v hP).toAddSubgroup := by
  rintro _ ⟨x,rfl⟩
  apply (localGorensteinConductor4_iff P v hP _).mpr
  intro y
  rw [← scalarIntegralProduct4_mul]
  exact hc (x*y).val (x*y).property


end Local

end TruthMines.Results.GL4BeyondEndoscopy
