/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ConvexMixedHodgeRiemann.CattaniCut

/-!
# From Ordinary to Mixed Hodge–Riemann on Convex Sets

Combines Cattani's elementary hyperplane-section Kähler descent on convex parameter sets
(`CattaniCut.lean`) with induction on the number of polarization factors to establish the
equivalence of ordinary and mixed Hodge–Riemann relations (and mixed Hard Lefschetz) on every
convex subset `U ⊆ A.piece 1` of an arbitrary graded Poincaré duality `ℝ`-algebra `A`, resolving
Open Problem 5.3 of Macias Marques–McDaniel–Seceleanu (*IMRN* 2025(13), `rnaf183`; earlier
`arXiv:2208.05653v4`, Problem 5.1).

The second section provides an explicit geometric non-vacuity witness on the real cohomology
algebra `ℝ[x, y]/(x², y³)` of `ℙ¹ × ℙ²` (formal socle degree `3`) over its open Kähler quadrant
`U = {a x + b y | 0 < a ∧ 0 < b}`, exhibiting distinct polarizations `L₀, L₁ ∈ U` and a nonzero
degree-`1` class `z` that is strictly mixed-primitive (`L₀ L₁ z = 0` while `L₀² z ≠ 0` and
`L₁² z ≠ 0`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ConvexMixedHodgeRiemann

open DirectSum
open scoped BigOperators

section ConvexTheorem

/-- Ordinary Hodge–Riemann on `K` implies Hard Lefschetz on `K`: any nonzero element in the kernel
of `M^{m - 2k}` on `X.piece k` would be `M`-primitive with zero Hodge–Riemann pairing. -/
theorem hardLefschetz_of_hodgeRiemann {m : ℕ} {X : GradedPoincareDualityAlgebra m}
    {K : Set (X.piece 1)} (hHR : SatisfiesHodgeRiemann X K) :
    SatisfiesHardLefschetz X K := by
  intro k hk M hM
  rw [isLefschetzMultiplier_iff_inj X hk (pow_mem_piece_one X M.2 (m - 2 * k))]
  intro x hx hzero
  by_contra hne
  have hp := hHR k hk M hM x hx hne (by rw [pow_succ', mul_assoc, hzero, mul_zero])
  rw [hzero, zero_mul, map_zero, mul_zero] at hp
  exact lt_irrefl _ hp

/-- Cattani's mixed Hodge–Riemann sign on any convex subset `K ⊆ X.piece 1`, proved by induction on
`d = m - 2k` via hyperplane-section descent `X ⧸ (0 : L₀)`. -/
theorem mixedHodgeRiemann_of_convex_hodgeRiemann {m : ℕ}
    {X : GradedPoincareDualityAlgebra m} {K : Set (X.piece 1)}
    (hK : Convex ℝ K) (hHR : SatisfiesHodgeRiemann X K) :
    SatisfiesMixedHodgeRiemann X K := by
  classical
  intro k hk
  generalize hd : m - 2 * k = d
  induction d generalizing m with
  | zero =>
    intro M L hM _ z hz hne hprim
    have ho : (∏ j : Fin 0, (L j : X.Carrier)) = 1 := by simp
    rw [ho, mul_one] at hprim
    rw [ho, one_mul]
    have hzprim : (M : X.Carrier) ^ (m - 2 * k + 1) * z = 0 := by
      rw [hd, zero_add, pow_one, hprim]
    simpa only [hd, pow_zero, one_mul] using hHR k hk M hM z hz hne hzprim
  | succ d ih =>
    intro M L hM hL z hz hne hprim
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m, rfl⟩
    let a := L 0
    have ha : a ∈ K := hL 0
    have hHL := hardLefschetz_of_hodgeRiemann hHR
    have hpos := deg_pow_pos_of_hodgeRiemann X hHR ha
    let Y := cutGPDA X a hpos
    let KY := cutCone X a K hpos
    have hKY : Convex ℝ KY := by
      dsimp only [KY]
      rw [cutCone_eq_image]
      exact hK.linear_image _
    have hHRY : SatisfiesHodgeRiemann Y KY :=
      (kahlerPackage_of_convex_hyperplaneCut hK ⟨hHL, hHR⟩ ha
        (isHyperplaneCutGPDA_cutGPDA X a K hpos)).2
    let M' := cutPieceOneMap X a hpos M
    let L' : Fin d → Y.piece 1 := fun j => cutPieceOneMap X a hpos (L j.succ)
    have hM' : M' ∈ KY := ⟨M, hM, rfl⟩
    have hL' : ∀ j, L' j ∈ KY := fun j => ⟨L j.succ, hL j.succ, rfl⟩
    let z' : Y.Carrier := cutMk X a z
    have hz' : z' ∈ Y.piece k := ⟨z, hz, rfl⟩
    have hne' : z' ≠ 0 := by
      intro he
      have haz := (cutMk_eq_zero_iff X a z).mp he
      apply hne
      apply (hHL k hk a ha).2.1 z hz
      rw [hd, pow_succ, mul_assoc, haz, mul_zero]
    let P := ∏ j : Fin d, (L j.succ : X.Carrier)
    have hprod : (∏ j : Fin (d + 1), (L j : X.Carrier)) = (a : X.Carrier) * P := by
      rw [Fin.prod_univ_succ]
    have hqprod : (∏ j : Fin d, (L' j : Y.Carrier)) = cutMk X a P := by
      change (∏ j : Fin d, cutMk X a (L j.succ : X.Carrier)) = cutMk X a P
      rw [← map_prod]
    have hprim' : (M' : Y.Carrier) * (∏ j : Fin d, (L' j : Y.Carrier)) * z' = 0 := by
      rw [hqprod]
      change cutMk X a (M : X.Carrier) * cutMk X a P * cutMk X a z = 0
      rw [← map_mul, ← map_mul, cutMk_eq_zero_iff]
      rw [hprod] at hprim
      convert hprim using 1
      ring
    have h := ih hKY hHRY (by omega) (by omega) M' L' hM' hL' z' hz' hne' hprim'
    rw [hqprod] at h
    change 0 < (-1 : ℝ) ^ k * cutDeg X a
      (cutMk X a P * cutMk X a z * cutMk X a z) at h
    rw [← map_mul, ← map_mul, cutDeg_mk] at h
    rw [hprod]
    simpa only [mul_assoc] using h

/-- Both mixed Hard Lefschetz and mixed Hodge–Riemann follow from ordinary Hodge–Riemann on any
convex subset `K ⊆ X.piece 1`. -/
theorem satisfiesMixedPackage_of_convex_hodgeRiemann {m : ℕ}
    {X : GradedPoincareDualityAlgebra m} {K : Set (X.piece 1)}
    (hK : Convex ℝ K) (hHR : SatisfiesHodgeRiemann X K) :
    SatisfiesMixedHardLefschetz X K ∧ SatisfiesMixedHodgeRiemann X K := by
  have hmix := mixedHodgeRiemann_of_convex_hodgeRiemann hK hHR
  refine ⟨?_, hmix⟩
  intro k hk L hL
  rw [isLefschetzMultiplier_iff_inj X hk (prod_mem_piece_one X L)]
  intro z hz hzero
  by_cases h : m - 2 * k = 0
  · have : IsEmpty (Fin (m - 2 * k)) := by rw [h]; infer_instance
    simpa using hzero
  let j : Fin (m - 2 * k) := ⟨0, Nat.pos_of_ne_zero h⟩
  by_contra hne
  have hp := hmix k hk (L j) L (hL j) hL z hz hne (by rw [mul_assoc, hzero, mul_zero])
  rw [hzero, zero_mul, map_zero, mul_zero] at hp
  exact lt_irrefl _ hp

/-- On any convex parameter set `K ⊆ X.piece 1`, ordinary and mixed Hodge–Riemann are equivalent. -/
theorem hodgeRiemann_iff_mixedHodgeRiemann_of_convex {m : ℕ}
    {X : GradedPoincareDualityAlgebra m} {K : Set (X.piece 1)}
    (hK : Convex ℝ K) :
    SatisfiesHodgeRiemann X K ↔ SatisfiesMixedHodgeRiemann X K := by
  refine ⟨mixedHodgeRiemann_of_convex_hodgeRiemann hK, ?_⟩
  intro hm k hk M hM z hz hne hprim
  have h := hm k hk M (fun _ => M) hM (fun _ => hM) z hz hne
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  apply h
  rwa [← pow_succ']

end ConvexTheorem

section NonVacuityWitness

/-- Explicit 6-dimensional carrier of the real cohomology algebra `ℝ[x, y]/(x², y³)` of `ℙ¹ × ℙ²`
(formal socle degree `3`), represented in the homogeneous basis `(1, x, y, x y, y², x y²)` with
orientation `deg(x y²) = 1`. -/
@[ext]
structure P1P2Alg where
  c0 : ℝ
  x1 : ℝ
  y1 : ℝ
  xy2 : ℝ
  y2 : ℝ
  w3 : ℝ

namespace P1P2Alg

instance : Zero P1P2Alg := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance : One P1P2Alg := ⟨⟨1, 0, 0, 0, 0, 0⟩⟩

instance : Add P1P2Alg where
  add u v := ⟨u.c0 + v.c0, u.x1 + v.x1, u.y1 + v.y1, u.xy2 + v.xy2, u.y2 + v.y2, u.w3 + v.w3⟩

instance : Neg P1P2Alg where
  neg u := ⟨-u.c0, -u.x1, -u.y1, -u.xy2, -u.y2, -u.w3⟩

instance : Sub P1P2Alg where
  sub u v := ⟨u.c0 - v.c0, u.x1 - v.x1, u.y1 - v.y1, u.xy2 - v.xy2, u.y2 - v.y2, u.w3 - v.w3⟩

instance : SMul ℝ P1P2Alg where
  smul r u := ⟨r * u.c0, r * u.x1, r * u.y1, r * u.xy2, r * u.y2, r * u.w3⟩

instance : Mul P1P2Alg where
  mul u v :=
    ⟨u.c0 * v.c0,
     u.c0 * v.x1 + u.x1 * v.c0,
     u.c0 * v.y1 + u.y1 * v.c0,
     u.c0 * v.xy2 + u.x1 * v.y1 + u.y1 * v.x1 + u.xy2 * v.c0,
     u.c0 * v.y2 + u.y1 * v.y1 + u.y2 * v.c0,
     u.c0 * v.w3 + u.x1 * v.y2 + u.y1 * v.xy2 + u.xy2 * v.y1 + u.y2 * v.x1 + u.w3 * v.c0⟩

instance : NatCast P1P2Alg where
  natCast n := ⟨n, 0, 0, 0, 0, 0⟩

instance : IntCast P1P2Alg where
  intCast n := ⟨n, 0, 0, 0, 0, 0⟩

@[simp] theorem zero_c0 : (0 : P1P2Alg).c0 = 0 := rfl
@[simp] theorem zero_x1 : (0 : P1P2Alg).x1 = 0 := rfl
@[simp] theorem zero_y1 : (0 : P1P2Alg).y1 = 0 := rfl
@[simp] theorem zero_xy2 : (0 : P1P2Alg).xy2 = 0 := rfl
@[simp] theorem zero_y2 : (0 : P1P2Alg).y2 = 0 := rfl
@[simp] theorem zero_w3 : (0 : P1P2Alg).w3 = 0 := rfl

@[simp] theorem one_c0 : (1 : P1P2Alg).c0 = 1 := rfl
@[simp] theorem one_x1 : (1 : P1P2Alg).x1 = 0 := rfl
@[simp] theorem one_y1 : (1 : P1P2Alg).y1 = 0 := rfl
@[simp] theorem one_xy2 : (1 : P1P2Alg).xy2 = 0 := rfl
@[simp] theorem one_y2 : (1 : P1P2Alg).y2 = 0 := rfl
@[simp] theorem one_w3 : (1 : P1P2Alg).w3 = 0 := rfl

@[simp] theorem add_c0 (u v : P1P2Alg) : (u + v).c0 = u.c0 + v.c0 := rfl
@[simp] theorem add_x1 (u v : P1P2Alg) : (u + v).x1 = u.x1 + v.x1 := rfl
@[simp] theorem add_y1 (u v : P1P2Alg) : (u + v).y1 = u.y1 + v.y1 := rfl
@[simp] theorem add_xy2 (u v : P1P2Alg) : (u + v).xy2 = u.xy2 + v.xy2 := rfl
@[simp] theorem add_y2 (u v : P1P2Alg) : (u + v).y2 = u.y2 + v.y2 := rfl
@[simp] theorem add_w3 (u v : P1P2Alg) : (u + v).w3 = u.w3 + v.w3 := rfl

@[simp] theorem neg_c0 (u : P1P2Alg) : (-u).c0 = -u.c0 := rfl
@[simp] theorem neg_x1 (u : P1P2Alg) : (-u).x1 = -u.x1 := rfl
@[simp] theorem neg_y1 (u : P1P2Alg) : (-u).y1 = -u.y1 := rfl
@[simp] theorem neg_xy2 (u : P1P2Alg) : (-u).xy2 = -u.xy2 := rfl
@[simp] theorem neg_y2 (u : P1P2Alg) : (-u).y2 = -u.y2 := rfl
@[simp] theorem neg_w3 (u : P1P2Alg) : (-u).w3 = -u.w3 := rfl

@[simp] theorem sub_c0 (u v : P1P2Alg) : (u - v).c0 = u.c0 - v.c0 := rfl
@[simp] theorem sub_x1 (u v : P1P2Alg) : (u - v).x1 = u.x1 - v.x1 := rfl
@[simp] theorem sub_y1 (u v : P1P2Alg) : (u - v).y1 = u.y1 - v.y1 := rfl
@[simp] theorem sub_xy2 (u v : P1P2Alg) : (u - v).xy2 = u.xy2 - v.xy2 := rfl
@[simp] theorem sub_y2 (u v : P1P2Alg) : (u - v).y2 = u.y2 - v.y2 := rfl
@[simp] theorem sub_w3 (u v : P1P2Alg) : (u - v).w3 = u.w3 - v.w3 := rfl

@[simp] theorem smul_c0 (r : ℝ) (u : P1P2Alg) : (r • u).c0 = r * u.c0 := rfl
@[simp] theorem smul_x1 (r : ℝ) (u : P1P2Alg) : (r • u).x1 = r * u.x1 := rfl
@[simp] theorem smul_y1 (r : ℝ) (u : P1P2Alg) : (r • u).y1 = r * u.y1 := rfl
@[simp] theorem smul_xy2 (r : ℝ) (u : P1P2Alg) : (r • u).xy2 = r * u.xy2 := rfl
@[simp] theorem smul_y2 (r : ℝ) (u : P1P2Alg) : (r • u).y2 = r * u.y2 := rfl
@[simp] theorem smul_w3 (r : ℝ) (u : P1P2Alg) : (r • u).w3 = r * u.w3 := rfl

@[simp] theorem mul_c0 (u v : P1P2Alg) : (u * v).c0 = u.c0 * v.c0 := rfl
@[simp] theorem mul_x1 (u v : P1P2Alg) : (u * v).x1 = u.c0 * v.x1 + u.x1 * v.c0 := rfl
@[simp] theorem mul_y1 (u v : P1P2Alg) : (u * v).y1 = u.c0 * v.y1 + u.y1 * v.c0 := rfl
@[simp] theorem mul_xy2 (u v : P1P2Alg) :
    (u * v).xy2 = u.c0 * v.xy2 + u.x1 * v.y1 + u.y1 * v.x1 + u.xy2 * v.c0 := rfl
@[simp] theorem mul_y2 (u v : P1P2Alg) :
    (u * v).y2 = u.c0 * v.y2 + u.y1 * v.y1 + u.y2 * v.c0 := rfl
@[simp] theorem mul_w3 (u v : P1P2Alg) :
    (u * v).w3 =
      u.c0 * v.w3 + u.x1 * v.y2 + u.y1 * v.xy2 + u.xy2 * v.y1 + u.y2 * v.x1 + u.w3 * v.c0 := rfl

@[simp] theorem natCast_c0 (n : ℕ) : (n : P1P2Alg).c0 = n := rfl
@[simp] theorem natCast_x1 (n : ℕ) : (n : P1P2Alg).x1 = 0 := rfl
@[simp] theorem natCast_y1 (n : ℕ) : (n : P1P2Alg).y1 = 0 := rfl
@[simp] theorem natCast_xy2 (n : ℕ) : (n : P1P2Alg).xy2 = 0 := rfl
@[simp] theorem natCast_y2 (n : ℕ) : (n : P1P2Alg).y2 = 0 := rfl
@[simp] theorem natCast_w3 (n : ℕ) : (n : P1P2Alg).w3 = 0 := rfl

@[simp] theorem intCast_c0 (n : ℤ) : (n : P1P2Alg).c0 = n := rfl
@[simp] theorem intCast_x1 (n : ℤ) : (n : P1P2Alg).x1 = 0 := rfl
@[simp] theorem intCast_y1 (n : ℤ) : (n : P1P2Alg).y1 = 0 := rfl
@[simp] theorem intCast_xy2 (n : ℤ) : (n : P1P2Alg).xy2 = 0 := rfl
@[simp] theorem intCast_y2 (n : ℤ) : (n : P1P2Alg).y2 = 0 := rfl
@[simp] theorem intCast_w3 (n : ℤ) : (n : P1P2Alg).w3 = 0 := rfl

instance : CommRing P1P2Alg where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  npow := npowRec
  natCast n := (n : P1P2Alg)
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast n := (n : P1P2Alg)
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

instance : Module ℝ P1P2Alg where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp <;> ring
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp <;> ring
  add_smul r s a := by ext <;> simp <;> ring
  zero_smul a := by ext <;> simp

instance : Algebra ℝ P1P2Alg where
  algebraMap :=
    { toFun r := ⟨r, 0, 0, 0, 0, 0⟩
      map_one' := by ext <;> simp
      map_mul' r s := by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' r s := by ext <;> simp }
  commutes' r a := mul_comm _ _
  smul_def' r a := by ext <;> simp

/-- Linear equivalence `P1P2Alg ≃ₗ[ℝ] (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)` witnessing finite-dimensionality. -/
def equivProd : P1P2Alg ≃ₗ[ℝ] (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) where
  toFun u := (u.c0, u.x1, u.y1, u.xy2, u.y2, u.w3)
  map_add' u v := by simp [Prod.mk_add_mk]
  map_smul' r u := by simp [Prod.smul_mk]
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv u := by cases u; rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _, _⟩; rfl

instance : FiniteDimensional ℝ P1P2Alg :=
  Module.Finite.equiv equivProd.symm

/-- Homogeneous graded pieces of `P1P2Alg = ℝ[x, y]/(x², y³)`. -/
def piece : ℕ → Submodule ℝ P1P2Alg
  | 0 =>
    { carrier := {u | u.x1 = 0 ∧ u.y1 = 0 ∧ u.xy2 = 0 ∧ u.y2 = 0 ∧ u.w3 = 0}
      add_mem' := by rintro a b ha hb; simp_all
      zero_mem' := by simp
      smul_mem' := by rintro r a ha; simp_all }
  | 1 =>
    { carrier := {u | u.c0 = 0 ∧ u.xy2 = 0 ∧ u.y2 = 0 ∧ u.w3 = 0}
      add_mem' := by rintro a b ha hb; simp_all
      zero_mem' := by simp
      smul_mem' := by rintro r a ha; simp_all }
  | 2 =>
    { carrier := {u | u.c0 = 0 ∧ u.x1 = 0 ∧ u.y1 = 0 ∧ u.w3 = 0}
      add_mem' := by rintro a b ha hb; simp_all
      zero_mem' := by simp
      smul_mem' := by rintro r a ha; simp_all }
  | 3 =>
    { carrier := {u | u.c0 = 0 ∧ u.x1 = 0 ∧ u.y1 = 0 ∧ u.xy2 = 0 ∧ u.y2 = 0}
      add_mem' := by rintro a b ha hb; simp_all
      zero_mem' := by simp
      smul_mem' := by rintro r a ha; simp_all }
  | _ + 4 => ⊥

@[simp] theorem mem_piece_zero (u : P1P2Alg) :
    u ∈ piece 0 ↔ u.x1 = 0 ∧ u.y1 = 0 ∧ u.xy2 = 0 ∧ u.y2 = 0 ∧ u.w3 = 0 := Iff.rfl
@[simp] theorem mem_piece_one (u : P1P2Alg) :
    u ∈ piece 1 ↔ u.c0 = 0 ∧ u.xy2 = 0 ∧ u.y2 = 0 ∧ u.w3 = 0 := Iff.rfl
@[simp] theorem mem_piece_two (u : P1P2Alg) :
    u ∈ piece 2 ↔ u.c0 = 0 ∧ u.x1 = 0 ∧ u.y1 = 0 ∧ u.w3 = 0 := Iff.rfl
@[simp] theorem mem_piece_three (u : P1P2Alg) :
    u ∈ piece 3 ↔ u.c0 = 0 ∧ u.x1 = 0 ∧ u.y1 = 0 ∧ u.xy2 = 0 ∧ u.y2 = 0 := Iff.rfl
@[simp] theorem mem_piece_add_four (n : ℕ) (u : P1P2Alg) :
    u ∈ piece (n + 4) ↔ u = 0 := Iff.rfl

instance : SetLike.GradedMonoid piece where
  one_mem := by simp
  mul_mem i j gi gj hgi hgj := by
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 =>
      simp_all [P1P2Alg.ext_iff]
    | 2, 3 =>
      change gi * gj ∈ piece (1 + 4)
      simp_all [P1P2Alg.ext_iff]
    | 3, 2 =>
      change gi * gj ∈ piece (1 + 4)
      simp_all [P1P2Alg.ext_iff]
    | 3, 3 =>
      change gi * gj ∈ piece (2 + 4)
      simp_all [P1P2Alg.ext_iff]
    | 0, n + 4 | 1, n + 4 | 2, n + 4 | 3, n + 4 =>
      rw [(mem_piece_add_four n gj).mp hgj, mul_zero]
      exact (piece _).zero_mem
    | n + 4, j =>
      rw [(mem_piece_add_four n gi).mp hgi, zero_mul]
      exact (piece _).zero_mem

/-- Linear projection of `P1P2Alg` onto its homogeneous components `⨁ k, piece k`. -/
noncomputable def decomp : P1P2Alg →ₗ[ℝ] ⨁ k : ℕ, piece k where
  toFun u :=
    DirectSum.lof ℝ ℕ (fun k => ↥(piece k)) 0 ⟨⟨u.c0, 0, 0, 0, 0, 0⟩, by simp⟩ +
    DirectSum.lof ℝ ℕ (fun k => ↥(piece k)) 1 ⟨⟨0, u.x1, u.y1, 0, 0, 0⟩, by simp⟩ +
    DirectSum.lof ℝ ℕ (fun k => ↥(piece k)) 2 ⟨⟨0, 0, 0, u.xy2, u.y2, 0⟩, by simp⟩ +
    DirectSum.lof ℝ ℕ (fun k => ↥(piece k)) 3 ⟨⟨0, 0, 0, 0, 0, u.w3⟩, by simp⟩
  map_add' u v := by
    have h0 : (⟨⟨(u + v).c0, 0, 0, 0, 0, 0⟩, by simp⟩ : piece 0) =
        ⟨⟨u.c0, 0, 0, 0, 0, 0⟩, by simp⟩ + ⟨⟨v.c0, 0, 0, 0, 0, 0⟩, by simp⟩ := by
      ext <;> simp
    have h1 : (⟨⟨0, (u + v).x1, (u + v).y1, 0, 0, 0⟩, by simp⟩ : piece 1) =
        ⟨⟨0, u.x1, u.y1, 0, 0, 0⟩, by simp⟩ + ⟨⟨0, v.x1, v.y1, 0, 0, 0⟩, by simp⟩ := by
      ext <;> simp
    have h2 : (⟨⟨0, 0, 0, (u + v).xy2, (u + v).y2, 0⟩, by simp⟩ : piece 2) =
        ⟨⟨0, 0, 0, u.xy2, u.y2, 0⟩, by simp⟩ + ⟨⟨0, 0, 0, v.xy2, v.y2, 0⟩, by simp⟩ := by
      ext <;> simp
    have h3 : (⟨⟨0, 0, 0, 0, 0, (u + v).w3⟩, by simp⟩ : piece 3) =
        ⟨⟨0, 0, 0, 0, 0, u.w3⟩, by simp⟩ + ⟨⟨0, 0, 0, 0, 0, v.w3⟩, by simp⟩ := by
      ext <;> simp
    rw [h0, h1, h2, h3, map_add, map_add, map_add, map_add]
    abel
  map_smul' r u := by
    have h0 : (⟨⟨(r • u).c0, 0, 0, 0, 0, 0⟩, by simp⟩ : piece 0) =
        r • ⟨⟨u.c0, 0, 0, 0, 0, 0⟩, by simp⟩ := by ext <;> simp
    have h1 : (⟨⟨0, (r • u).x1, (r • u).y1, 0, 0, 0⟩, by simp⟩ : piece 1) =
        r • ⟨⟨0, u.x1, u.y1, 0, 0, 0⟩, by simp⟩ := by ext <;> simp
    have h2 : (⟨⟨0, 0, 0, (r • u).xy2, (r • u).y2, 0⟩, by simp⟩ : piece 2) =
        r • ⟨⟨0, 0, 0, u.xy2, u.y2, 0⟩, by simp⟩ := by ext <;> simp
    have h3 : (⟨⟨0, 0, 0, 0, 0, (r • u).w3⟩, by simp⟩ : piece 3) =
        r • ⟨⟨0, 0, 0, 0, 0, u.w3⟩, by simp⟩ := by ext <;> simp
    simp only [RingHom.id_apply, h0, h1, h2, h3, map_smul, smul_add]

theorem decomp_left_inv (u : P1P2Alg) :
    DirectSum.coeLinearMap piece (decomp u) = u := by
  simp only [decomp, LinearMap.coe_mk, AddHom.coe_mk, map_add]
  ext <;> simp

theorem decomp_right_inv (d : ⨁ k : ℕ, piece k) :
    decomp (DirectSum.coeLinearMap piece d) = d := by
  have hcomp : decomp.comp (DirectSum.coeLinearMap piece) = LinearMap.id := by
    refine DirectSum.linearMap_ext ℝ fun k => ?_
    apply LinearMap.ext
    intro w
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    match k with
    | 0 =>
      rcases w with ⟨u, hu⟩
      rcases mem_piece_zero _ |>.mp hu with ⟨hx1, hy1, hxy2, hy2, hw3⟩
      have h1 : (⟨⟨0, u.x1, u.y1, 0, 0, 0⟩, by simp⟩ : piece 1) = 0 := by ext <;> simp [hx1, hy1]
      have h2 : (⟨⟨0, 0, 0, u.xy2, u.y2, 0⟩, by simp⟩ : piece 2) = 0 := by ext <;> simp [hxy2, hy2]
      have h3 : (⟨⟨0, 0, 0, 0, 0, u.w3⟩, by simp⟩ : piece 3) = 0 := by ext <;> simp [hw3]
      have h0 : (⟨⟨u.c0, 0, 0, 0, 0, 0⟩, by simp⟩ : piece 0) = ⟨u, hu⟩ := by
        ext <;> simp [hx1, hy1, hxy2, hy2, hw3]
      simp [decomp, h0, h1, h2, h3]
    | 1 =>
      rcases w with ⟨u, hu⟩
      rcases mem_piece_one _ |>.mp hu with ⟨hc0, hxy2, hy2, hw3⟩
      have h0 : (⟨⟨u.c0, 0, 0, 0, 0, 0⟩, by simp⟩ : piece 0) = 0 := by ext <;> simp [hc0]
      have h2 : (⟨⟨0, 0, 0, u.xy2, u.y2, 0⟩, by simp⟩ : piece 2) = 0 := by ext <;> simp [hxy2, hy2]
      have h3 : (⟨⟨0, 0, 0, 0, 0, u.w3⟩, by simp⟩ : piece 3) = 0 := by ext <;> simp [hw3]
      have h1 : (⟨⟨0, u.x1, u.y1, 0, 0, 0⟩, by simp⟩ : piece 1) = ⟨u, hu⟩ := by
        ext <;> simp [hc0, hxy2, hy2, hw3]
      simp [decomp, h0, h1, h2, h3]
    | 2 =>
      rcases w with ⟨u, hu⟩
      rcases mem_piece_two _ |>.mp hu with ⟨hc0, hx1, hy1, hw3⟩
      have h0 : (⟨⟨u.c0, 0, 0, 0, 0, 0⟩, by simp⟩ : piece 0) = 0 := by ext <;> simp [hc0]
      have h1 : (⟨⟨0, u.x1, u.y1, 0, 0, 0⟩, by simp⟩ : piece 1) = 0 := by ext <;> simp [hx1, hy1]
      have h3 : (⟨⟨0, 0, 0, 0, 0, u.w3⟩, by simp⟩ : piece 3) = 0 := by ext <;> simp [hw3]
      have h2 : (⟨⟨0, 0, 0, u.xy2, u.y2, 0⟩, by simp⟩ : piece 2) = ⟨u, hu⟩ := by
        ext <;> simp [hc0, hx1, hy1, hw3]
      simp [decomp, h0, h1, h2, h3]
    | 3 =>
      rcases w with ⟨u, hu⟩
      rcases mem_piece_three _ |>.mp hu with ⟨hc0, hx1, hy1, hxy2, hy2⟩
      have h0 : (⟨⟨u.c0, 0, 0, 0, 0, 0⟩, by simp⟩ : piece 0) = 0 := by ext <;> simp [hc0]
      have h1 : (⟨⟨0, u.x1, u.y1, 0, 0, 0⟩, by simp⟩ : piece 1) = 0 := by ext <;> simp [hx1, hy1]
      have h2 : (⟨⟨0, 0, 0, u.xy2, u.y2, 0⟩, by simp⟩ : piece 2) = 0 := by ext <;> simp [hxy2, hy2]
      have h3 : (⟨⟨0, 0, 0, 0, 0, u.w3⟩, by simp⟩ : piece 3) = ⟨u, hu⟩ := by
        ext <;> simp [hc0, hx1, hy1, hxy2, hy2]
      simp [decomp, h0, h1, h2, h3]
    | n + 4 =>
      rcases w with ⟨u, hu⟩
      have hu0 : u = 0 := mem_piece_add_four n u |>.mp hu
      subst hu0
      have h0 : (⟨⟨0, 0, 0, 0, 0, 0⟩, by simp⟩ : piece 0) = 0 := by ext <;> simp
      have h1 : (⟨⟨0, 0, 0, 0, 0, 0⟩, by simp⟩ : piece 1) = 0 := by ext <;> simp
      have h2 : (⟨⟨0, 0, 0, 0, 0, 0⟩, by simp⟩ : piece 2) = 0 := by ext <;> simp
      have h3 : (⟨⟨0, 0, 0, 0, 0, 0⟩, by simp⟩ : piece 3) = 0 := by ext <;> simp
      have hw0 : (⟨0, hu⟩ : piece (n + 4)) = 0 := by ext <;> simp
      simp [decomp, h0, h1, h2, h3, hw0]
  exact LinearMap.congr_fun hcomp d

noncomputable instance : DirectSum.Decomposition piece where
  decompose' := decomp
  left_inv := decomp_left_inv
  right_inv := decomp_right_inv

noncomputable instance : GradedAlgebra piece where

/-- Orientation functional `deg(u) = u.w3` supported on formal socle degree `3`. -/
def degMap : P1P2Alg →ₗ[ℝ] ℝ where
  toFun u := u.w3
  map_add' u v := by simp
  map_smul' r u := by simp

@[simp] theorem degMap_apply (u : P1P2Alg) : degMap u = u.w3 := rfl

theorem poincare_left (k : ℕ) (hk : k ≤ 3) (x : P1P2Alg) (hx : x ∈ piece k)
    (hpair : ∀ y ∈ piece (3 - k), degMap (x * y) = 0) : x = 0 := by
  match k with
  | 0 =>
    rcases mem_piece_zero x |>.mp hx with ⟨hx1, hy1, hxy2, hy2, hw3⟩
    have h0 := hpair ⟨0, 0, 0, 0, 0, 1⟩ (by simp)
    simp [hx1, hy1, hxy2, hy2, hw3] at h0
    ext <;> simp_all
  | 1 =>
    rcases mem_piece_one x |>.mp hx with ⟨hc0, hxy2, hy2, hw3⟩
    have h1 := hpair ⟨0, 0, 0, x.y1, x.x1, 0⟩ (by simp)
    simp [hc0, hxy2, hy2, hw3] at h1
    have hx10 : x.x1 = 0 := by nlinarith
    have hy10 : x.y1 = 0 := by nlinarith
    ext <;> simp_all
  | 2 =>
    rcases mem_piece_two x |>.mp hx with ⟨hc0, hx1, hy1, hw3⟩
    have h2 := hpair ⟨0, x.y2, x.xy2, 0, 0, 0⟩ (by simp)
    simp [hc0, hx1, hy1, hw3] at h2
    have hxy20 : x.xy2 = 0 := by nlinarith
    have hy20 : x.y2 = 0 := by nlinarith
    ext <;> simp_all
  | 3 =>
    rcases mem_piece_three x |>.mp hx with ⟨hc0, hx1, hy1, hxy2, hy2⟩
    have h3 := hpair 1 (by simp)
    simp at h3
    ext <;> simp_all
  | _ + 4 => omega

end P1P2Alg

/-- The 6-dimensional graded Poincaré duality `ℝ`-algebra `ℝ[x, y]/(x², y³)` (`H*(ℙ¹ × ℙ², ℝ)`)
of formal socle degree `3`. -/
noncomputable abbrev p1p2GPDA : GradedPoincareDualityAlgebra 3 where
  Carrier := P1P2Alg
  piece := P1P2Alg.piece
  connected := by
    constructor
    · ext u
      rw [Submodule.mem_span_singleton]
      constructor
      · intro hu
        rcases P1P2Alg.mem_piece_zero u |>.mp hu with ⟨hx1, hy1, hxy2, hy2, hw3⟩
        refine ⟨u.c0, ?_⟩
        ext <;> simp [hx1, hy1, hxy2, hy2, hw3]
      · rintro ⟨r, rfl⟩
        simp
    · intro h10
      have : (1 : P1P2Alg).c0 = (0 : P1P2Alg).c0 := congrArg P1P2Alg.c0 h10
      norm_num at this
  vanish_gt := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
    rfl
  deg := P1P2Alg.degMap
  deg_vanish := by
    intro k hk x hx
    match k with
    | 0 => exact (P1P2Alg.mem_piece_zero x |>.mp hx).2.2.2.2
    | 1 => exact (P1P2Alg.mem_piece_one x |>.mp hx).2.2.2
    | 2 => exact (P1P2Alg.mem_piece_two x |>.mp hx).2.2.2
    | 3 => exact absurd rfl hk
    | m + 4 =>
      rw [P1P2Alg.mem_piece_add_four m x |>.mp hx, map_zero]
  poincare_duality := by
    refine ⟨P1P2Alg.poincare_left, ?_⟩
    intro k hk y hy hpair
    have hk' : 3 - k ≤ 3 := Nat.sub_le 3 k
    refine P1P2Alg.poincare_left (3 - k) hk' y hy fun x hx => ?_
    have hkk : 3 - (3 - k) = k := by omega
    rw [hkk] at hx
    rw [mul_comm]
    exact hpair x hx

/-- Open Kähler quadrant `U = {a x + b y | 0 < a ∧ 0 < b}` in `p1p2GPDA.piece 1`. -/
def p1p2KahlerCone : Set (p1p2GPDA.piece 1) :=
  {L | 0 < L.1.x1 ∧ 0 < L.1.y1}

theorem convex_p1p2KahlerCone : Convex ℝ p1p2KahlerCone := by
  intro L₁ hL₁ L₂ hL₂ s t hs ht hst
  rcases hL₁ with ⟨h1a, h1b⟩
  rcases hL₂ with ⟨h2a, h2b⟩
  have hx1 : (s • L₁ + t • L₂).1.x1 = s * L₁.1.x1 + t * L₂.1.x1 := rfl
  have hy1 : (s • L₁ + t • L₂).1.y1 = s * L₁.1.y1 + t * L₂.1.y1 := rfl
  have hpos : 0 < s ∨ 0 < t := by
    by_contra h
    push Not at h
    linarith
  refine ⟨?_, ?_⟩
  · rw [hx1]; rcases hpos with hs' | ht' <;> nlinarith
  · rw [hy1]; rcases hpos with hs' | ht' <;> nlinarith

theorem satisfiesHodgeRiemann_p1p2KahlerCone :
    SatisfiesHodgeRiemann p1p2GPDA p1p2KahlerCone := by
  intro k hk L hL z hz hzne hprim
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hL with ⟨ha_pos, hb_pos⟩
  let a : ℝ := L.1.x1
  let b : ℝ := L.1.y1
  have hL_eq : (L : P1P2Alg) = ⟨0, a, b, 0, 0, 0⟩ := by
    rcases P1P2Alg.mem_piece_one L.1 |>.mp L.2 with ⟨hc0, hxy2, hy2, hw3⟩
    ext <;> simp [a, b, hc0, hxy2, hy2, hw3]
  rcases hk01 with rfl | rfl
  · let c : ℝ := z.c0
    have hz_eq : z = ⟨c, 0, 0, 0, 0, 0⟩ := by
      rcases P1P2Alg.mem_piece_zero z |>.mp hz with ⟨hx1, hy1, hxy2, hy2, hw3⟩
      ext <;> simp [c, hx1, hy1, hxy2, hy2, hw3]
    have hc_ne : c ≠ 0 := fun hc0 => hzne (by rw [hz_eq, hc0]; rfl)
    have heval :
        (-1 : ℝ) ^ 0 * p1p2GPDA.deg ((L : P1P2Alg) ^ (3 - 2 * 0) * z * z) =
        3 * a * b ^ 2 * c ^ 2 := by
      rw [hL_eq, hz_eq]
      simp [pow_succ, pow_zero]
      ring
    rw [heval]
    have ha3_pos : 0 < 3 * a := by dsimp [a]; linarith
    have hb2_pos : 0 < b ^ 2 := sq_pos_of_ne_zero (ne_of_gt hb_pos)
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
    exact mul_pos (mul_pos ha3_pos hb2_pos) hc2_pos
  · let p : ℝ := z.x1
    let q : ℝ := z.y1
    have hz_eq : z = ⟨0, p, q, 0, 0, 0⟩ := by
      rcases P1P2Alg.mem_piece_one z |>.mp hz with ⟨hc0, hxy2, hy2, hw3⟩
      ext <;> simp [p, q, hc0, hxy2, hy2, hw3]
    have hprim_w : b * (2 * a * q + b * p) = 0 := by
      have hw := congrArg P1P2Alg.w3 hprim
      rw [hL_eq, hz_eq] at hw
      simp [pow_succ, pow_zero] at hw
      linarith
    have hlin : 2 * a * q + b * p = 0 :=
      (mul_eq_zero.mp hprim_w).resolve_left (ne_of_gt hb_pos)
    have hq_ne : q ≠ 0 := by
      intro hq0
      have hp0 : p = 0 := by
        rw [hq0, mul_zero, zero_add] at hlin
        exact (mul_eq_zero.mp hlin).resolve_left (ne_of_gt hb_pos)
      exact hzne (by rw [hz_eq, hp0, hq0]; rfl)
    have heval :
        (-1 : ℝ) ^ 1 * p1p2GPDA.deg ((L : P1P2Alg) ^ (3 - 2 * 1) * z * z) =
        3 * a * q ^ 2 - 2 * q * (2 * a * q + b * p) := by
      rw [hL_eq, hz_eq]
      simp [pow_succ, pow_zero]
      ring
    rw [heval, hlin, mul_zero, sub_zero]
    have ha3_pos : 0 < 3 * a := by dsimp [a]; linarith
    have hq2_pos : 0 < q ^ 2 := sq_pos_of_ne_zero hq_ne
    exact mul_pos ha3_pos hq2_pos

/-- Non-vacuity witness on `H*(ℙ¹ × ℙ², ℝ) = ℝ[x, y]/(x², y³)` and its open Kähler quadrant `U`:
`U` is convex, satisfies ordinary Hodge–Riemann (and hence mixed Hard Lefschetz and mixed
Hodge–Riemann), and admits distinct polarizations `L₀ = x + y`, `L₁ = 2 x + y ∈ U` together with a
nonzero degree-`1` class `z = 3 x - y` that is strictly mixed-primitive (`L₀ L₁ z = 0` while
`L₀² z ≠ 0` and `L₁² z ≠ 0`). -/
theorem exists_nonvacuous_convex_mixedHodgeRiemann :
    ∃ (A : GradedPoincareDualityAlgebra 3) (U : Set (A.piece 1)),
      Convex ℝ U ∧
      SatisfiesHodgeRiemann A U ∧
      SatisfiesMixedHardLefschetz A U ∧
      SatisfiesMixedHodgeRiemann A U ∧
      ∃ L₀ ∈ U, ∃ L₁ ∈ U, L₀ ≠ L₁ ∧
        ∃ z ∈ A.piece 1, z ≠ 0 ∧
          (L₀ : A.Carrier) ^ 2 * z ≠ 0 ∧
          (L₁ : A.Carrier) ^ 2 * z ≠ 0 ∧
          (L₀ : A.Carrier) * (L₁ : A.Carrier) * z = 0 := by
  have hmix := satisfiesMixedPackage_of_convex_hodgeRiemann
    convex_p1p2KahlerCone satisfiesHodgeRiemann_p1p2KahlerCone
  let L₀ : p1p2GPDA.piece 1 := ⟨⟨0, 1, 1, 0, 0, 0⟩, by simp⟩
  let L₁ : p1p2GPDA.piece 1 := ⟨⟨0, 2, 1, 0, 0, 0⟩, by simp⟩
  let z : P1P2Alg := ⟨0, 3, -1, 0, 0, 0⟩
  have hL₀ : L₀ ∈ p1p2KahlerCone := ⟨by norm_num [L₀], by norm_num [L₀]⟩
  have hL₁ : L₁ ∈ p1p2KahlerCone := ⟨by norm_num [L₁], by norm_num [L₁]⟩
  refine ⟨p1p2GPDA, p1p2KahlerCone, convex_p1p2KahlerCone,
    satisfiesHodgeRiemann_p1p2KahlerCone, hmix.1, hmix.2,
    L₀, hL₀, L₁, hL₁, ?_, z, by simp [z], ?_, ?_, ?_, ?_⟩
  · intro hEq
    have : (1 : ℝ) = 2 := congrArg (fun u : p1p2GPDA.piece 1 => u.1.x1) hEq
    norm_num at this
  · intro hz0
    have : (3 : ℝ) = 0 := congrArg P1P2Alg.x1 hz0
    norm_num at this
  · intro h0
    have hw : ((L₀ : P1P2Alg) ^ 2 * z).w3 = 0 := congrArg P1P2Alg.w3 h0
    simp [L₀, z, sq] at hw
    norm_num at hw
  · intro h1
    have hw : ((L₁ : P1P2Alg) ^ 2 * z).w3 = 0 := congrArg P1P2Alg.w3 h1
    simp [L₁, z, sq] at hw
    norm_num at hw
  · ext <;> simp [L₀, L₁, z]; norm_num

end NonVacuityWitness

end TruthMines.Results.ConvexMixedHodgeRiemann
