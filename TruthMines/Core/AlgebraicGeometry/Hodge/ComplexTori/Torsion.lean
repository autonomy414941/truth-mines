module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.Periods
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.ZMod.Basic

section

/-!
# Multiplication by `n` and `n`-torsion on complex tori

For a discrete full lattice `L` in a finite-dimensional complex vector
space `V` and `0 < n`, multiplication by `n` on the actual quotient
`V ⧸ L` is surjective, every fibre has `n ^ (2 * finrank ℂ V)` points,
and its kernel `torusTorsion n L` (the `n`-torsion subgroup
`(V ⧸ L)[n]`) is identified, via the coordinates in any integral basis
of `L` scaled by `1 / n`, with `(ZMod n) ^ ι` as an additive group.
In particular `|(V ⧸ L)[n]| = n ^ (2g)` where `g = finrank ℂ V`, so
this gives the fiber-cardinality formula for the classical isogeny `[n]`.
Analyticity is not separately formalized here. The case `n = 0` is
excluded because its kernel is the entire torus.

References: Birkenhake–Lange, *Complex Abelian Varieties*, Ch. 1
(Complex Tori); Andrew Snowden, *Lecture 3: Abelian varieties (analytic theory)*,
the example following the definition of an isogeny.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open Complex

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
variable [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

@[expose] public section

/-- The native Mathlib torsion subgroup on the actual torus quotient. -/
abbrev torusTorsion (n : ℕ) (L : Submodule ℤ V) : AddSubgroup (ComplexTorus L) :=
  AddSubgroup.torsionBy (ComplexTorus L) (n : ℤ)

omit [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem nsmul_mk {L : Submodule ℤ V} (n : ℕ) (v : V) :
    n • (QuotientAddGroup.mk v : ComplexTorus L) = QuotientAddGroup.mk (n • v) := by
  have h := map_nsmul (QuotientAddGroup.mk' L.toAddSubgroup) n v
  simpa only [QuotientAddGroup.mk'_apply] using h.symm

omit [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem add_mk {L : Submodule ℤ V} (v w : V) :
    (QuotientAddGroup.mk v : ComplexTorus L) + QuotientAddGroup.mk w
      = QuotientAddGroup.mk (v + w) := by
  rw [← QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk'_apply, ← map_add,
    QuotientAddGroup.mk'_apply]

omit [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem mk_eq_mk_iff {L : Submodule ℤ V} {v w : V} :
    (QuotientAddGroup.mk v : ComplexTorus L) = QuotientAddGroup.mk w ↔ v - w ∈ L := by
  rw [QuotientAddGroup.eq_iff_sub_mem, Submodule.mem_toAddSubgroup]

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  [Fintype ι] [DecidableEq ι] in
/-- Multiplication by a positive integer `n` on a complex torus is
surjective: every point has an `n`-division point. -/
theorem torus_nsmul_surjective (L : Submodule ℤ V) {n : ℕ} (hn : 0 < n) :
    Function.Surjective (fun p : ComplexTorus L => n • p) := by
  intro p
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective p
  refine ⟨QuotientAddGroup.mk ((n : ℝ)⁻¹ • v), ?_⟩
  show n • QuotientAddGroup.mk ((n : ℝ)⁻¹ • v) = QuotientAddGroup.mk v
  have hv : n • ((n : ℝ)⁻¹ • v) = v := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0), one_smul]
  rw [nsmul_mk, hv]

noncomputable section

variable {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
variable {b : Module.Basis ι ℤ L}

private abbrev realBasis (b : Module.Basis ι ℤ L) : Module.Basis ι ℝ V :=
  b.ofZLatticeBasis ℝ L

omit [DecidableEq ι] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
/-- A vector lies in the lattice exactly when all its coordinates in
the real basis underlying an integral basis are integers. -/
private theorem mem_iff_repr_intCast {v : V} :
    v ∈ L ↔ ∀ i, ∃ z : ℤ, (z : ℝ) = (realBasis b).repr v i := by
  constructor
  · intro hv i
    exact ⟨b.repr ⟨v, hv⟩ i, (Module.Basis.ofZLatticeBasis_repr_apply ℝ L b ⟨v, hv⟩ i).symm⟩
  · intro h
    have hsum : v = ∑ i, (realBasis b).repr v i • ((b i : L) : V) := by
      conv_lhs => rw [← (realBasis b).sum_repr v]
      apply Finset.sum_congr rfl
      intro i _
      rw [Module.Basis.ofZLatticeBasis_apply]
    rw [hsum]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨z, hz⟩ := h i
    rw [← hz, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (b i).2

omit [Fintype ι] [DecidableEq ι] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
private theorem repr_nsmul (n : ℕ) (v : V) (i : ι) :
    (realBasis b).repr (n • v) i = (n : ℝ) * (realBasis b).repr v i := by
  rw [← Nat.cast_smul_eq_nsmul ℝ n v]
  simp [map_smul, Finsupp.smul_apply, smul_eq_mul]

omit [Fintype ι] [DecidableEq ι] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
/-- The coordinates of a lattice vector in the real basis are the
casts of its integral coordinates. -/
private theorem repr_coe (x : L) (i : ι) :
    (realBasis b).repr (x : V) i = (b.repr x i : ℝ) :=
  Module.Basis.ofZLatticeBasis_repr_apply ℝ L b x i

/-- The vector whose real-basis coordinates are `a i / n`. -/
private noncomputable def scaledPoint (b : Module.Basis ι ℤ L) (n : ℕ)
    (a : ι → ZMod n) : V :=
  (realBasis b).equivFun.symm (fun i => ((a i).val : ℝ) / (n : ℝ))

omit [DecidableEq ι] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
private theorem repr_scaledPoint (n : ℕ) (a : ι → ZMod n) (i : ι) :
    (realBasis b).repr (scaledPoint b n a) i = ((a i).val : ℝ) / (n : ℝ) := by
  have h := congrFun ((realBasis b).equivFun.apply_symm_apply
    (fun i => ((a i).val : ℝ) / (n : ℝ))) i
  rwa [Module.Basis.equivFun_apply] at h

omit [DecidableEq ι] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
private theorem nsmul_scaledPoint_mem {n : ℕ} (hn : 0 < n) (a : ι → ZMod n) :
    n • scaledPoint b n a ∈ L := by
  rw [(mem_iff_repr_intCast (b := b))]
  intro i
  refine ⟨((a i).val : ℤ), ?_⟩
  rw [repr_nsmul, repr_scaledPoint, Int.cast_natCast]
  field_simp

/-- A chosen lift to `V` of a torsion point. -/
private noncomputable def torsionLift {n : ℕ} (p : torusTorsion n L) : V :=
  Classical.choose (QuotientAddGroup.mk_surjective (p : ComplexTorus L))

omit [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L] in
private theorem mk_torsionLift {n : ℕ} (p : torusTorsion n L) :
    QuotientAddGroup.mk (torsionLift p) = (p : ComplexTorus L) :=
  Classical.choose_spec (QuotientAddGroup.mk_surjective (p : ComplexTorus L))

omit [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L] in
private theorem nsmul_torsionLift_mem {n : ℕ} (p : torusTorsion n L) :
    n • torsionLift p ∈ L := by
  have h : (QuotientAddGroup.mk (n • torsionLift p) : ComplexTorus L) = 0 := by
    rw [← nsmul_mk, mk_torsionLift]
    exact AddSubgroup.torsionBy.nsmul_iff.mp p.property
  exact (QuotientAddGroup.eq_zero_iff _).1 h

/-- Coordinates of `n` times a lift of a torsion point, reduced
modulo `n`; independent of the lift by `torsionCoord_of_lift`. -/
private noncomputable def torsionCoord (b : Module.Basis ι ℤ L) {n : ℕ}
    (p : torusTorsion n L) : ι → ZMod n :=
  fun i => ((b.repr ⟨n • torsionLift p, nsmul_torsionLift_mem p⟩ i : ℤ) : ZMod n)

/-- If the integral coordinates of two vectors differ, as reals, by
`n` times an integer vector coordinatewise, they agree in `ZMod n`. -/
private theorem intCast_eq_of_sub_eq {n : ℕ} {x y z : ℤ}
    (h : x - y = (n : ℤ) * z) : (x : ZMod n) = (y : ZMod n) := by
  have h0 : ((x - y : ℤ) : ZMod n) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨z, h⟩
  push_cast at h0
  exact sub_eq_zero.1 h0

omit [Fintype ι] [DecidableEq ι] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
private theorem torsionCoord_of_lift {n : ℕ} {v : V} (hv : n • v ∈ L)
    {p : torusTorsion n L} (hp : (p : ComplexTorus L) = QuotientAddGroup.mk v) :
    torsionCoord b p = fun i => ((b.repr ⟨n • v, hv⟩ i : ℤ) : ZMod n) := by
  funext i
  set u := torsionLift p with hu
  have hmem : u - v ∈ L := by
    rw [← mk_eq_mk_iff, mk_torsionLift, hp]
  -- real coordinates of `n • u` and `n • v` differ by `n * (integer)`
  have hreal : (b.repr ⟨n • u, nsmul_torsionLift_mem p⟩ i : ℝ)
      - (b.repr ⟨n • v, hv⟩ i : ℝ)
      = (n : ℝ) * (b.repr ⟨u - v, hmem⟩ i : ℝ) := by
    rw [← repr_coe, ← repr_coe, ← repr_coe]
    have h1 : ((⟨n • u, nsmul_torsionLift_mem p⟩ : L) : V) = n • u := rfl
    have h2 : ((⟨n • v, hv⟩ : L) : V) = n • v := rfl
    have h3 : ((⟨u - v, hmem⟩ : L) : V) = u - v := rfl
    rw [h1, h2, h3, repr_nsmul, repr_nsmul]
    have : (realBasis b).repr u i - (realBasis b).repr v i
        = (realBasis b).repr (u - v) i := by
      rw [map_sub]; rfl
    rw [← mul_sub, this]
  have hint : b.repr ⟨n • u, nsmul_torsionLift_mem p⟩ i - b.repr ⟨n • v, hv⟩ i
      = (n : ℤ) * b.repr ⟨u - v, hmem⟩ i := by
    exact_mod_cast hreal
  exact intCast_eq_of_sub_eq hint

omit [DecidableEq ι] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
private theorem torsionCoord_scaledPoint {n : ℕ} (hn : 0 < n) (a : ι → ZMod n)
    {p : torusTorsion n L}
    (hp : (p : ComplexTorus L) = QuotientAddGroup.mk (scaledPoint b n a)) :
    torsionCoord b p = a := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [torsionCoord_of_lift (b := b) (nsmul_scaledPoint_mem (b := b) hn a) hp]
  funext i
  have hreal : (b.repr ⟨n • scaledPoint b n a, nsmul_scaledPoint_mem (b := b) hn a⟩ i : ℝ)
      = ((a i).val : ℝ) := by
    rw [← repr_coe]
    change (realBasis b).repr (n • scaledPoint b n a) i = _
    rw [repr_nsmul, repr_scaledPoint]
    field_simp
  have hint : b.repr ⟨n • scaledPoint b n a, nsmul_scaledPoint_mem (b := b) hn a⟩ i
      = ((a i).val : ℤ) := by exact_mod_cast hreal
  rw [hint, Int.cast_natCast]
  exact ZMod.natCast_zmod_val (a i)

omit [DecidableEq ι] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
private theorem mk_scaledPoint_torsionCoord {n : ℕ} (hn : 0 < n)
    (p : torusTorsion n L) :
    QuotientAddGroup.mk (scaledPoint b n (torsionCoord b p)) = (p : ComplexTorus L) := by
  have : NeZero n := ⟨hn.ne'⟩
  set u := torsionLift p with hu
  set hv := nsmul_torsionLift_mem p
  rw [← mk_torsionLift p, mk_eq_mk_iff, (mem_iff_repr_intCast (b := b))]
  intro i
  -- coordinate of u is z / n where z is the i-th integral coordinate of n • u
  set z := b.repr ⟨n • u, hv⟩ i with hz
  have hrepru : (realBasis b).repr u i = (z : ℝ) / (n : ℝ) := by
    have h1 := repr_coe (b := b) ⟨n • u, hv⟩ i
    change (realBasis b).repr (n • u) i = (z : ℝ) at h1
    rw [repr_nsmul] at h1
    rw [eq_div_iff (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0), mul_comm]
    exact h1
  have hcoord : torsionCoord b p i = (z : ZMod n) := rfl
  -- `z - val (z : ZMod n)` is divisible by `n`
  obtain ⟨k, hk⟩ : (n : ℤ) ∣ z - (((z : ZMod n)).val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  refine ⟨-k, ?_⟩
  have hsub : (realBasis b).repr (scaledPoint b n (torsionCoord b p) - u) i
      = (realBasis b).repr (scaledPoint b n (torsionCoord b p)) i
        - (realBasis b).repr u i := by
    rw [map_sub]; rfl
  have hk' : (z : ℝ) - (((z : ZMod n)).val : ℝ) = (n : ℝ) * (k : ℝ) := by
    exact_mod_cast hk
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [hsub, repr_scaledPoint, hcoord, hrepru, Int.cast_neg, ← sub_div, eq_div_iff hnR,
    neg_mul, mul_comm ((k : ℝ)) ((n : ℝ))]
  linarith [hk']

/-- The coordinates of an integral basis, scaled by `1 / n`, give an
additive equivalence between `(ZMod n) ^ ι` and the `n`-torsion
subgroup of the complex torus. -/
private def torsionAddEquivAux (b : Module.Basis ι ℤ L) {n : ℕ} (hn : 0 < n) :
    (ι → ZMod n) ≃+ torusTorsion n L where
  toFun a := ⟨QuotientAddGroup.mk (scaledPoint b n a), by
    rw [AddSubgroup.torsionBy.nsmul_iff, nsmul_mk]
    exact (QuotientAddGroup.eq_zero_iff _).2 (nsmul_scaledPoint_mem (b := b) hn a)⟩
  invFun := torsionCoord b
  left_inv a := torsionCoord_scaledPoint (b := b) hn a rfl
  right_inv p := by
    apply Subtype.ext
    exact mk_scaledPoint_torsionCoord (b := b) hn p
  map_add' a a' := by
    have : NeZero n := ⟨hn.ne'⟩
    apply Subtype.ext
    show QuotientAddGroup.mk (scaledPoint b n (a + a'))
      = QuotientAddGroup.mk (scaledPoint b n a) + QuotientAddGroup.mk (scaledPoint b n a')
    rw [add_mk, mk_eq_mk_iff, (mem_iff_repr_intCast (b := b))]
    intro i
    obtain ⟨k, hk⟩ : (n : ℤ) ∣ (((a + a') i).val : ℤ) - (((a i).val : ℤ) + ((a' i).val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Pi.add_apply,
        sub_self]
    refine ⟨k, ?_⟩
    have hsub : (realBasis b).repr
        (scaledPoint b n (a + a') - (scaledPoint b n a + scaledPoint b n a')) i
        = (realBasis b).repr (scaledPoint b n (a + a')) i
          - ((realBasis b).repr (scaledPoint b n a) i
            + (realBasis b).repr (scaledPoint b n a') i) := by
      rw [map_sub, map_add]; rfl
    rw [hsub, repr_scaledPoint, repr_scaledPoint, repr_scaledPoint]
    have hk' : (((a + a') i).val : ℝ) - (((a i).val : ℝ) + ((a' i).val : ℝ))
        = (n : ℝ) * (k : ℝ) := by
      exact_mod_cast hk
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [← add_div, ← sub_div, eq_div_iff hnR, mul_comm ((k : ℝ)) ((n : ℝ))]
    linarith [hk']

omit [DecidableEq ι] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
/-- The coordinates of an integral basis, scaled by `1 / n`, give an
additive equivalence between `(ZMod n) ^ ι` and the `n`-torsion
subgroup of the complex torus, sending `a` to the class of the vector
with real-basis coordinates `a i / n`. -/
theorem exists_addEquiv_torusTorsion (b : Module.Basis ι ℤ L) {n : ℕ} (hn : 0 < n) :
    ∃ e : (ι → ZMod n) ≃+ torusTorsion n L, ∀ a,
      ((e a : torusTorsion n L) : ComplexTorus L)
        = QuotientAddGroup.mk
          ((b.ofZLatticeBasis ℝ L).equivFun.symm (fun i => ((a i).val : ℝ) / (n : ℝ))) :=
  ⟨torsionAddEquivAux b hn, fun _ => rfl⟩

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
/-- The `n`-torsion subgroup of a complex torus has `n ^ (card ι)`
points, for any integral basis indexed by `ι`. -/
theorem natCard_torusTorsion_eq_pow_card (b : Module.Basis ι ℤ L) {n : ℕ} (hn : 0 < n) :
    Nat.card (torusTorsion n L) = n ^ Fintype.card ι := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [Nat.card_congr (torsionAddEquivAux (L := L) b hn).toEquiv.symm]
  simp [Nat.card_eq_fintype_card]

omit [Fintype ι] [DecidableEq ι] in
/-- The `n`-torsion subgroup of a `g`-dimensional complex torus has
exactly `n ^ (2g)` points. -/
theorem natCard_torusTorsion {n : ℕ} (hn : 0 < n) :
    Nat.card (torusTorsion n L) = n ^ (2 * Module.finrank ℂ V) := by
  classical
  let b := Module.Free.chooseBasis ℤ L
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = Module.finrank ℝ V :=
    (Module.finrank_eq_card_basis (b.ofZLatticeBasis ℝ L)).symm
  have hfin : Module.finrank ℝ V = 2 * Module.finrank ℂ V := by
    rw [← Module.finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex]
  rw [natCard_torusTorsion_eq_pow_card b hn, hcard, hfin]

omit [Fintype ι] [DecidableEq ι] in
/-- Every fibre of multiplication by `n` on a `g`-dimensional complex
torus has exactly `n ^ (2g)` points: `[n]` is an isogeny of degree
`n ^ (2g)`. -/
theorem natCard_fiber_torus_nsmul {n : ℕ} (hn : 0 < n) (p : ComplexTorus L) :
    Nat.card {x : ComplexTorus L // n • x = p} = n ^ (2 * Module.finrank ℂ V) := by
  obtain ⟨x₀, hx₀⟩ := torus_nsmul_surjective L hn p
  have hx₀' : n • x₀ = p := hx₀
  have e : {x : ComplexTorus L // n • x = p} ≃ torusTorsion n L :=
    { toFun := fun x => ⟨x.1 - x₀, by
        rw [AddSubgroup.torsionBy.nsmul_iff, nsmul_sub, x.2, hx₀', sub_self]⟩
      invFun := fun t => ⟨x₀ + t.1, by
        have ht : n • (t : ComplexTorus L) = 0 := AddSubgroup.torsionBy.nsmul_iff.mp t.property
        rw [nsmul_add, hx₀', ht, add_zero]⟩
      left_inv := fun x => by
        apply Subtype.ext
        show x₀ + (x.1 - x₀) = x.1
        abel
      right_inv := fun t => by
        apply Subtype.ext
        show (x₀ + t.1) - x₀ = t.1
        abel }
  rw [Nat.card_congr e, natCard_torusTorsion hn]

end

end

end TruthMines.Core.AlgebraicGeometry.Hodge
