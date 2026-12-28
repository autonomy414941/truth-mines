module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TruthMines.Results.BinaryCubicCampana.CubicDescent
public import TruthMines.Results.SphericalPoints.AffineRadius
public import TruthMines.Results.SphericalPoints.IntegralGrowth
public import TruthMines.Results.SphericalPoints.Primitive
public import TruthMines.Results.SphericalPoints.Resultant
public import TruthMines.Results.SphericalPoints.SignCuts

/-!
# Quartic conic-parameterization charts, nonvanishing resultants, and planar regions

For a separable binary cubic form `F`, an `SL₂(ℤ)` frame `A` with `0 < (F.transform A).c3`,
an integral multiplier `α : Vec3 ℤ` with `0 < g.norm3 α` (`g = (F.transform A).cubicSpec`), and a
nonzero isotropic seed `p₀ : Vec3 ℤ` on `(g.conicMat α).quad p₀ = 0`:
1. Stereographic reflection `z(s, t)` across slot `i₀ = p₀.nzSlot` induces a basepoint-free pair
   of homogeneous degree-`4` forms `(xOrigR s t, yOrigR s t)` with
   `F(xOrigR s t, yOrigR s t) = (F'.c3)⁴ · g.norm3 α · (g.norm3 (z(s, t)))²`.
2. Over `ℂ`, `(xOrigR s t, yOrigR s t)` has no nontrivial common zero (`res1 ≠ 0`, `res2 ≠ 0`),
   and `SphericalPoints.Budget` yields uniform polynomial Bézout identities and archimedean domain
   radii in `(α.maxAbs + p₀.maxAbs)`.
3. Incorporating `0 < F(xOrigR u.1 u.2, yOrigR u.1 u.2)` into `SphericalPoints.Region.test`
   eliminates `(0, 0)` and the degenerate norm-zero lines with constant `1D` cut budget `d = 28`.
-/

@[expose] public section

open Finset Filter Polynomial Topology
open scoped Classical

noncomputable section

namespace BinaryCubicCampana

/-! ## Polymorphic binary cubic evaluation and projective square-class equivalence -/

namespace BinaryCubic

/-- Polymorphic evaluation of `F : BinaryCubic` over any commutative ring `R`. -/
def evalPoly2 {R : Type*} [CommRing R] (F : BinaryCubic) (x y : R) : R :=
  (F.c3 : R) * x ^ 3 + (F.c2 : R) * x ^ 2 * y + (F.c1 : R) * x * y ^ 2 + (F.c0 : R) * y ^ 3

lemma evalPoly2_int (F : BinaryCubic) (x y : ℤ) :
    F.evalPoly2 x y = F.eval (x, y) := rfl

lemma map_evalPoly2 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : BinaryCubic) (x y : R) :
    φ (F.evalPoly2 x y) = F.evalPoly2 (φ x) (φ y) := by
  dsimp [evalPoly2]
  simp

lemma evalPoly2_smul {R : Type*} [CommRing R] (F : BinaryCubic) (c x y : R) :
    F.evalPoly2 (c * x) (c * y) = c ^ 3 * F.evalPoly2 x y := by
  dsimp [evalPoly2]
  ring

end BinaryCubic

namespace CubicSpec

/-- Projective `(ℚ_{>0} · (K_g^×)²)` square-class equivalence on `Vec3 ℤ`. -/
def ProjSqEquiv (g : CubicSpec) (α1 α2 : Vec3 ℤ) : Prop :=
  ∃ c1 c2 : ℕ, 0 < c1 ∧ 0 < c2 ∧ g.SqEquiv (α1.smul (c1 : ℤ)) (α2.smul (c2 : ℤ))

lemma projSqEquiv_of_sqEquiv {g : CubicSpec} {α1 α2 : Vec3 ℤ} (h : g.SqEquiv α1 α2) :
    g.ProjSqEquiv α1 α2 := by
  refine ⟨1, 1, Nat.one_pos, Nat.one_pos, ?_⟩
  have h1 : α1.smul ((1 : ℕ) : ℤ) = α1 := by ext <;> simp [Vec3.smul]
  have h2 : α2.smul ((1 : ℕ) : ℤ) = α2 := by ext <;> simp [Vec3.smul]
  rwa [h1, h2]

lemma projSqEquiv_refl (g : CubicSpec) (α : Vec3 ℤ) : g.ProjSqEquiv α α :=
  g.projSqEquiv_of_sqEquiv (g.sqEquiv_refl α)

lemma projSqEquiv_symm {g : CubicSpec} {α1 α2 : Vec3 ℤ} (h : g.ProjSqEquiv α1 α2) :
    g.ProjSqEquiv α2 α1 := by
  obtain ⟨c1, c2, hc1, hc2, hsq⟩ := h
  exact ⟨c2, c1, hc2, hc1, g.sqEquiv_symm hsq⟩

lemma projSqEquiv_trans {g : CubicSpec} {α1 α2 α3 : Vec3 ℤ}
    (h12 : g.ProjSqEquiv α1 α2) (h23 : g.ProjSqEquiv α2 α3) :
    g.ProjSqEquiv α1 α3 := by
  obtain ⟨c1, c2, hc1, hc2, u1, m1, hm1, hn1, he1⟩ := h12
  obtain ⟨d1, d2, hd1, hd2, u2, m2, hm2, hn2, he2⟩ := h23
  refine ⟨c1 * d1, c2 * d2, mul_pos hc1 hd1, mul_pos hc2 hd2, ?_⟩
  have h12' : g.SqEquiv ((α1.smul (c1 : ℤ)).smul (d1 : ℤ)) ((α2.smul (c2 : ℤ)).smul (d1 : ℤ)) := by
    refine ⟨u1, m1, hm1, hn1, ?_⟩
    have hlhs : ((α2.smul (c2 : ℤ)).smul (d1 : ℤ)).smul (m1 ^ 2) =
        ((α2.smul (c2 : ℤ)).smul (m1 ^ 2)).smul (d1 : ℤ) := by
      ext <;> (dsimp [Vec3.smul]; ring)
    rw [hlhs, he1, ← g.mul3_smul_left]
  have h23' : g.SqEquiv ((α2.smul (d1 : ℤ)).smul (c2 : ℤ)) ((α3.smul (d2 : ℤ)).smul (c2 : ℤ)) := by
    refine ⟨u2, m2, hm2, hn2, ?_⟩
    have hlhs : ((α3.smul (d2 : ℤ)).smul (c2 : ℤ)).smul (m2 ^ 2) =
        ((α3.smul (d2 : ℤ)).smul (m2 ^ 2)).smul (c2 : ℤ) := by
      ext <;> (dsimp [Vec3.smul]; ring)
    rw [hlhs, he2, ← g.mul3_smul_left]
  have hmid : (α2.smul (c2 : ℤ)).smul (d1 : ℤ) = (α2.smul (d1 : ℤ)).smul (c2 : ℤ) := by
    ext <;> (dsimp [Vec3.smul]; ring)
  have hl : (α1.smul (c1 : ℤ)).smul (d1 : ℤ) = α1.smul ((c1 * d1 : ℕ) : ℤ) := by
    ext <;> (dsimp [Vec3.smul]; ring)
  have hr : (α3.smul (d2 : ℤ)).smul (c2 : ℤ) = α3.smul ((c2 * d2 : ℕ) : ℤ) := by
    ext <;> (dsimp [Vec3.smul]; ring)
  rw [hmid] at h12'
  rw [← hl, ← hr]
  exact g.sqEquiv_trans h12' h23'

lemma projSqEquiv_of_common {g : CubicSpec} {γ α1 α2 : Vec3 ℤ}
    (hγ : g.norm3 γ ≠ 0) (h1 : g.ProjSqEquiv α1 γ) (h2 : g.ProjSqEquiv α2 γ) :
    g.ProjSqEquiv α1 α2 := by
  obtain ⟨c1, d1, hc1, hd1, u1, m1, hm1, hn1, he1⟩ := h1
  obtain ⟨c2, d2, hc2, hd2, u2, m2, hm2, hn2, he2⟩ := h2
  have hγ_d : g.norm3 (γ.smul ((d1 * d2 : ℕ) : ℤ)) ≠ 0 := by
    rw [g.norm3_smul]
    exact mul_ne_zero (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (mul_pos hd1 hd2).ne')) hγ
  have he1' : (γ.smul ((d1 * d2 : ℕ) : ℤ)).smul (m1 ^ 2) =
      g.mul3 (α1.smul ((c1 * d2 : ℕ) : ℤ)) (g.mul3 u1 u1) := by
    have hl : (γ.smul ((d1 * d2 : ℕ) : ℤ)).smul (m1 ^ 2) =
        ((γ.smul (d1 : ℤ)).smul (m1 ^ 2)).smul (d2 : ℤ) := by
      ext <;> (dsimp [Vec3.smul]; ring)
    have hr : α1.smul ((c1 * d2 : ℕ) : ℤ) = (α1.smul (c1 : ℤ)).smul (d2 : ℤ) := by
      ext <;> (dsimp [Vec3.smul]; ring)
    rw [hl, he1, hr, ← g.mul3_smul_left]
  have he2' : (γ.smul ((d1 * d2 : ℕ) : ℤ)).smul (m2 ^ 2) =
      g.mul3 (α2.smul ((c2 * d1 : ℕ) : ℤ)) (g.mul3 u2 u2) := by
    have hl : (γ.smul ((d1 * d2 : ℕ) : ℤ)).smul (m2 ^ 2) =
        ((γ.smul (d2 : ℤ)).smul (m2 ^ 2)).smul (d1 : ℤ) := by
      ext <;> (dsimp [Vec3.smul]; ring)
    have hr : α2.smul ((c2 * d1 : ℕ) : ℤ) = (α2.smul (c2 : ℤ)).smul (d1 : ℤ) := by
      ext <;> (dsimp [Vec3.smul]; ring)
    rw [hl, he2, hr, ← g.mul3_smul_left]
  exact ⟨c1 * d2, c2 * d1, mul_pos hc1 hd2, mul_pos hc2 hd1,
    g.sqEquiv_of_common hγ_d hm1 hm2 he1' he2'⟩

/-- Polymorphic conic matrix `conicMatR` of `(α * z²).z` over any `CommRing R`. -/
def conicMatR {R : Type*} [CommRing R] (g : CubicSpec) (α : Vec3 R) : Sym3 R where
  m00 := α.z
  m01 := α.y - (g.a2 : R) * α.z
  m02 := α.x - (g.a2 : R) * α.y + ((g.a2 : R) ^ 2 - (g.a1 : R)) * α.z
  m11 := α.x - (g.a2 : R) * α.y + ((g.a2 : R) ^ 2 - (g.a1 : R)) * α.z
  m12 := -(g.a2 : R) * α.x + ((g.a2 : R) ^ 2 - (g.a1 : R)) * α.y +
           (-(g.a2 : R) ^ 3 + 2 * (g.a1 : R) * (g.a2 : R) - (g.a0 : R)) * α.z
  m22 := ((g.a2 : R) ^ 2 - (g.a1 : R)) * α.x +
           (-(g.a2 : R) ^ 3 + 2 * (g.a1 : R) * (g.a2 : R) - (g.a0 : R)) * α.y +
           ((g.a2 : R) ^ 4 - 3 * (g.a1 : R) * (g.a2 : R) ^ 2 + (g.a1 : R) ^ 2 +
             2 * (g.a0 : R) * (g.a2 : R)) * α.z

lemma conicMatR_int (g : CubicSpec) (α : Vec3 ℤ) :
    g.conicMatR α = g.conicMat α := by
  ext <;> simp [conicMatR, conicMat]

lemma quad_conicMatR {R : Type*} [CommRing R] (g : CubicSpec) (α z : Vec3 R) :
    (g.conicMatR α).quad z = (g.mul3 α (g.mul3 z z)).z := by
  dsimp [conicMatR, Sym3.quad, mul3]
  ring

lemma det_conicMatR {R : Type*} [CommRing R] (g : CubicSpec) (α : Vec3 R) :
    (g.conicMatR α).det = -g.norm3 α := by
  dsimp [conicMatR, Sym3.det, norm3]
  ring

end CubicSpec
/-! ## Universal polymorphic quartic conic-parameterization formulas -/

/-- Polymorphic stereographic vector `z(s, t)` on `g.conicMatR α`. -/
def chartZ {R : Type*} [CommRing R] (g : CubicSpec) (i0 : Slot)
    (α p0 : Vec3 R) (s t : R) : Vec3 R :=
  (g.conicMatR α).paramRaw i0 p0 s t

/-- Polymorphic quartic cubic-algebra product `w(s, t) = α * z(s, t)²`. -/
def chartW {R : Type*} [CommRing R] (g : CubicSpec) (i0 : Slot)
    (α p0 : Vec3 R) (s t : R) : Vec3 R :=
  g.mul3 α (g.mul3 (chartZ g i0 α p0 s t) (chartZ g i0 α p0 s t))

/-- Polymorphic transformed coordinates `(X̃, Ỹ) = (c₃ w.x, -c₃² w.y)`. -/
def chartTilde {R : Type*} [CommRing R] (F' : BinaryCubic) (i0 : Slot)
    (α p0 : Vec3 R) (s t : R) : R × R :=
  let w := chartW F'.cubicSpec i0 α p0 s t
  ((F'.c3 : R) * w.x, -((F'.c3 : R) ^ 2) * w.y)

/-- Polymorphic original coordinates `(X_orig, Y_orig) = A · (X̃, Ỹ)`. -/
def chartXY {R : Type*} [CommRing R] (F' : BinaryCubic) (A : SL2Z) (i0 : Slot)
    (α p0 : Vec3 R) (s t : R) : R × R :=
  let uv := chartTilde F' i0 α p0 s t
  ((A.a : R) * uv.1 + (A.b : R) * uv.2, (A.c : R) * uv.1 + (A.d : R) * uv.2)

lemma map_chartZ {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : CubicSpec) (i0 : Slot) (α p0 : Vec3 R) (s t : R) :
    (chartZ g i0 α p0 s t).map φ = chartZ g i0 (α.map φ) (p0.map φ) (φ s) (φ t) := by
  cases i0 <;> (ext <;> dsimp [chartZ, CubicSpec.conicMatR, Sym3.paramRaw, Sym3.planeVec,
    Sym3.reflect, Vec3.lin, Sym3.quad, Sym3.bilin, Sym3.mulVec, Vec3.map] <;> simp [map_ofNat])

lemma map_chartW {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : CubicSpec) (i0 : Slot) (α p0 : Vec3 R) (s t : R) :
    (chartW g i0 α p0 s t).map φ = chartW g i0 (α.map φ) (p0.map φ) (φ s) (φ t) := by
  dsimp [chartW]
  rw [g.map_mul3 φ, g.map_mul3 φ, map_chartZ]

lemma map_chartXY {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F' : BinaryCubic) (A : SL2Z) (i0 : Slot) (α p0 : Vec3 R) (s t : R) :
    (φ (chartXY F' A i0 α p0 s t).1, φ (chartXY F' A i0 α p0 s t).2) =
      chartXY F' A i0 (α.map φ) (p0.map φ) (φ s) (φ t) := by
  have hw := map_chartW φ F'.cubicSpec i0 α p0 s t
  have hwx : φ (chartW F'.cubicSpec i0 α p0 s t).x =
      (chartW F'.cubicSpec i0 (α.map φ) (p0.map φ) (φ s) (φ t)).x := congrArg Vec3.x hw
  have hwy : φ (chartW F'.cubicSpec i0 α p0 s t).y =
      (chartW F'.cubicSpec i0 (α.map φ) (p0.map φ) (φ s) (φ t)).y := congrArg Vec3.y hw
  ext <;> dsimp [chartXY, chartTilde] <;> simp [hwx, hwy]

lemma chartW_smul {R : Type*} [CommRing R] (g : CubicSpec) (i0 : Slot)
    (α p0 : Vec3 R) (c s t : R) :
    chartW g i0 α p0 (c * s) (c * t) = (chartW g i0 α p0 s t).smul (c ^ 4) := by
  dsimp [chartW, chartZ]
  rw [(g.conicMatR α).paramRaw_smul i0 p0 c s t,
    g.mul3_smul_left (c ^ 2), g.mul3_smul_right (c ^ 2),
    g.mul3_smul_right (c ^ 2), g.mul3_smul_right (c ^ 2)]
  ext <;> (dsimp [Vec3.smul]; ring)

lemma chartXY_smul {R : Type*} [CommRing R] (F' : BinaryCubic) (A : SL2Z) (i0 : Slot)
    (α p0 : Vec3 R) (c s t : R) :
    chartXY F' A i0 α p0 (c * s) (c * t) =
      (c ^ 4 * (chartXY F' A i0 α p0 s t).1, c ^ 4 * (chartXY F' A i0 α p0 s t).2) := by
  dsimp [chartXY, chartTilde]
  rw [chartW_smul]
  ext <;> (dsimp [Vec3.smul]; ring)

lemma chartW_z_eq_zero {R : Type*} [CommRing R] (g : CubicSpec) (i0 : Slot)
    (α p0 : Vec3 R) (hp0 : (g.conicMatR α).quad p0 = 0) (s t : R) :
    (chartW g i0 α p0 s t).z = 0 := by
  dsimp only [chartW]
  rw [← g.quad_conicMatR α (chartZ g i0 α p0 s t)]
  exact (g.conicMatR α).quad_paramRaw hp0 i0 s t

private lemma deg_add {K : Type*} [CommRing K] {f g : K[X]} {n : ℕ}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) : (f + g).natDegree ≤ n :=
  (natDegree_add_le f g).trans (max_le hf hg)

private lemma deg_sub {K : Type*} [CommRing K] {f g : K[X]} {n : ℕ}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) : (f - g).natDegree ≤ n :=
  (natDegree_sub_le f g).trans (max_le hf hg)

private lemma deg_neg {K : Type*} [CommRing K] {f : K[X]} {n : ℕ}
    (hf : f.natDegree ≤ n) : (-f).natDegree ≤ n := by
  rwa [natDegree_neg]

private lemma deg_mul {K : Type*} [CommRing K] {f g : K[X]} {m n : ℕ}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) : (f * g).natDegree ≤ m + n :=
  natDegree_mul_le.trans (Nat.add_le_add hf hg)

private lemma deg_pow {K : Type*} [CommRing K] {f : K[X]} {m : ℕ} (k : ℕ)
    (hf : f.natDegree ≤ m) : (f ^ k).natDegree ≤ k * m :=
  natDegree_pow_le.trans (Nat.mul_le_mul_left k hf)

private lemma deg_intCast {K : Type*} [CommRing K] (z : ℤ) :
    (z : K[X]).natDegree ≤ 0 := by
  rw [← C_eq_intCast]
  exact (natDegree_C _).le

private lemma deg_ofNat {K : Type*} [CommRing K] (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : K[X]).natDegree ≤ 0 := by
  rw [← Nat.cast_ofNat, ← C_eq_natCast]
  exact (natDegree_C _).le

private lemma deg_zero_mul {K : Type*} [CommRing K] {f g : K[X]} {n : ℕ}
    (hf : f.natDegree ≤ 0) (hg : g.natDegree ≤ n) : (f * g).natDegree ≤ n :=
  (deg_mul hf hg).trans (by omega)

private lemma deg_mul_zero {K : Type*} [CommRing K] {f g : K[X]} {n : ℕ}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ 0) : (f * g).natDegree ≤ n :=
  (deg_mul hf hg).trans (by omega)

private lemma deg_pow_zero {K : Type*} [CommRing K] {f : K[X]} (k : ℕ)
    (hf : f.natDegree ≤ 0) : (f ^ k).natDegree ≤ 0 :=
  (deg_pow k hf).trans (by simp)

private lemma paramRaw_natDegree_le {K : Type*} [CommRing K]
    (M : Sym3 K[X]) (i0 : Slot) (p0 : Vec3 K[X]) (s t : K[X])
    (hM : M.m00.natDegree ≤ 0 ∧ M.m01.natDegree ≤ 0 ∧ M.m02.natDegree ≤ 0 ∧
      M.m11.natDegree ≤ 0 ∧ M.m12.natDegree ≤ 0 ∧ M.m22.natDegree ≤ 0)
    (hp0x : p0.x.natDegree ≤ 0) (hp0y : p0.y.natDegree ≤ 0) (hp0z : p0.z.natDegree ≤ 0)
    (hs : s.natDegree ≤ 1) (ht : t.natDegree ≤ 1) :
    (M.paramRaw i0 p0 s t).x.natDegree ≤ 2 ∧
      (M.paramRaw i0 p0 s t).y.natDegree ≤ 2 ∧
      (M.paramRaw i0 p0 s t).z.natDegree ≤ 2 := by
  have hz1 : (0 : K[X]).natDegree ≤ 1 := natDegree_zero.le.trans (Nat.zero_le 1)
  let q := Sym3.planeVec i0 s t
  have hq : q.x.natDegree ≤ 1 ∧ q.y.natDegree ≤ 1 ∧ q.z.natDegree ≤ 1 := by
    cases i0
    · exact ⟨hz1, hs, ht⟩
    · exact ⟨hs, hz1, ht⟩
    · exact ⟨hs, ht, hz1⟩
  have hquad_q : (M.quad q).natDegree ≤ 2 := by
    dsimp only [Sym3.quad]
    refine deg_add (deg_add (deg_add (deg_add (deg_add ?_ ?_) ?_) ?_) ?_) ?_
    · exact deg_zero_mul hM.1 (deg_pow 2 hq.1)
    · exact deg_zero_mul hM.2.2.2.1 (deg_pow 2 hq.2.1)
    · exact deg_zero_mul hM.2.2.2.2.2 (deg_pow 2 hq.2.2)
    · exact deg_mul (deg_zero_mul (deg_zero_mul (deg_ofNat 2) hM.2.1) hq.1) hq.2.1
    · exact deg_mul (deg_zero_mul (deg_zero_mul (deg_ofNat 2) hM.2.2.1) hq.1) hq.2.2
    · exact deg_mul (deg_zero_mul (deg_zero_mul (deg_ofNat 2) hM.2.2.2.2.1) hq.2.1) hq.2.2
  have hbilin : (M.bilin p0 q).natDegree ≤ 1 := by
    dsimp only [Sym3.bilin, Sym3.mulVec]
    refine deg_add (deg_add (deg_zero_mul hp0x ?_) (deg_zero_mul hp0y ?_)) (deg_zero_mul hp0z ?_)
    · exact deg_add (deg_add (deg_zero_mul hM.1 hq.1) (deg_zero_mul hM.2.1 hq.2.1))
        (deg_zero_mul hM.2.2.1 hq.2.2)
    · exact deg_add (deg_add (deg_zero_mul hM.2.1 hq.1) (deg_zero_mul hM.2.2.2.1 hq.2.1))
        (deg_zero_mul hM.2.2.2.2.1 hq.2.2)
    · exact deg_add (deg_add (deg_zero_mul hM.2.2.1 hq.1) (deg_zero_mul hM.2.2.2.2.1 hq.2.1))
        (deg_zero_mul hM.2.2.2.2.2 hq.2.2)
  have hb2 : (-2 * M.bilin p0 q).natDegree ≤ 1 :=
    deg_zero_mul (deg_neg (deg_ofNat 2)) hbilin
  dsimp only [Sym3.paramRaw, Sym3.reflect, Vec3.lin]
  exact ⟨deg_add (deg_mul_zero hquad_q hp0x) (deg_mul hb2 hq.1),
    deg_add (deg_mul_zero hquad_q hp0y) (deg_mul hb2 hq.2.1),
    deg_add (deg_mul_zero hquad_q hp0z) (deg_mul hb2 hq.2.2)⟩

private lemma mul3_natDegree_le {K : Type*} [CommRing K] (g : CubicSpec)
    (u v : Vec3 K[X]) {m n : ℕ}
    (hu : u.x.natDegree ≤ m ∧ u.y.natDegree ≤ m ∧ u.z.natDegree ≤ m)
    (hv : v.x.natDegree ≤ n ∧ v.y.natDegree ≤ n ∧ v.z.natDegree ≤ n) :
    (g.mul3 u v).x.natDegree ≤ m + n ∧
      (g.mul3 u v).y.natDegree ≤ m + n ∧
      (g.mul3 u v).z.natDegree ≤ m + n := by
  have ht0 : (u.x * v.x).natDegree ≤ m + n := deg_mul hu.1 hv.1
  have ht1 : (u.x * v.y + u.y * v.x).natDegree ≤ m + n :=
    deg_add (deg_mul hu.1 hv.2.1) (deg_mul hu.2.1 hv.1)
  have ht2 : (u.x * v.z + u.y * v.y + u.z * v.x).natDegree ≤ m + n :=
    deg_add (deg_add (deg_mul hu.1 hv.2.2) (deg_mul hu.2.1 hv.2.1)) (deg_mul hu.2.2 hv.1)
  have ht3 : (u.y * v.z + u.z * v.y).natDegree ≤ m + n :=
    deg_add (deg_mul hu.2.1 hv.2.2) (deg_mul hu.2.2 hv.2.1)
  have ht4 : (u.z * v.z).natDegree ≤ m + n := deg_mul hu.2.2 hv.2.2
  dsimp only [CubicSpec.mul3]
  refine ⟨deg_add (deg_sub ht0 (deg_zero_mul ?_ ht3)) (deg_zero_mul (deg_zero_mul ?_ ?_) ht4),
    deg_add (deg_sub ht1 (deg_zero_mul ?_ ht3)) (deg_zero_mul (deg_sub (deg_zero_mul ?_ ?_) ?_) ht4),
    deg_add (deg_sub ht2 (deg_zero_mul ?_ ht3)) (deg_zero_mul (deg_sub (deg_pow_zero 2 ?_) ?_) ht4)⟩
  all_goals exact deg_intCast _

private lemma conicMatR_natDegree_le {K : Type*} [CommRing K] (g : CubicSpec) (α : Vec3 K[X])
    (hαx : α.x.natDegree ≤ 0) (hαy : α.y.natDegree ≤ 0) (hαz : α.z.natDegree ≤ 0) :
    (g.conicMatR α).m00.natDegree ≤ 0 ∧ (g.conicMatR α).m01.natDegree ≤ 0 ∧
      (g.conicMatR α).m02.natDegree ≤ 0 ∧ (g.conicMatR α).m11.natDegree ≤ 0 ∧
      (g.conicMatR α).m12.natDegree ≤ 0 ∧ (g.conicMatR α).m22.natDegree ≤ 0 := by
  dsimp only [CubicSpec.conicMatR]
  refine ⟨hαz, deg_sub hαy (deg_zero_mul (deg_intCast _) hαz), ?_, ?_, ?_, ?_⟩
  · refine deg_add (deg_sub hαx (deg_zero_mul (deg_intCast _) hαy))
      (deg_zero_mul (deg_sub (deg_pow_zero 2 (deg_intCast _)) (deg_intCast _)) hαz)
  · refine deg_add (deg_sub hαx (deg_zero_mul (deg_intCast _) hαy))
      (deg_zero_mul (deg_sub (deg_pow_zero 2 (deg_intCast _)) (deg_intCast _)) hαz)
  · refine deg_add (deg_add (deg_zero_mul (deg_neg (deg_intCast _)) hαx)
      (deg_zero_mul (deg_sub (deg_pow_zero 2 (deg_intCast _)) (deg_intCast _)) hαy))
      (deg_zero_mul (deg_sub (deg_add (deg_neg (deg_pow_zero 3 (deg_intCast _)))
        (deg_zero_mul (deg_zero_mul (deg_ofNat 2) (deg_intCast _)) (deg_intCast _)))
        (deg_intCast _)) hαz)
  · refine deg_add (deg_add (deg_zero_mul (deg_sub (deg_pow_zero 2 (deg_intCast _)) (deg_intCast _)) hαx)
      (deg_zero_mul (deg_sub (deg_add (deg_neg (deg_pow_zero 3 (deg_intCast _)))
        (deg_zero_mul (deg_zero_mul (deg_ofNat 2) (deg_intCast _)) (deg_intCast _)))
        (deg_intCast _)) hαy))
      (deg_zero_mul (deg_add (deg_add (deg_sub (deg_pow_zero 4 (deg_intCast _))
        (deg_zero_mul (deg_zero_mul (deg_ofNat 3) (deg_intCast _)) (deg_pow_zero 2 (deg_intCast _))))
        (deg_pow_zero 2 (deg_intCast _)))
        (deg_zero_mul (deg_zero_mul (deg_ofNat 2) (deg_intCast _)) (deg_intCast _))) hαz)

lemma chartXY_natDegree_le {K : Type*} [CommRing K]
    (F' : BinaryCubic) (A : SL2Z) (i0 : Slot)
    (α p0 : Vec3 K[X]) (s t : K[X])
    (hαx : α.x.natDegree ≤ 0) (hαy : α.y.natDegree ≤ 0) (hαz : α.z.natDegree ≤ 0)
    (hp0x : p0.x.natDegree ≤ 0) (hp0y : p0.y.natDegree ≤ 0) (hp0z : p0.z.natDegree ≤ 0)
    (hs : s.natDegree ≤ 1) (ht : t.natDegree ≤ 1) :
    (chartXY F' A i0 α p0 s t).1.natDegree ≤ 4 ∧
      (chartXY F' A i0 α p0 s t).2.natDegree ≤ 4 := by
  let g := F'.cubicSpec
  have hM := conicMatR_natDegree_le g α hαx hαy hαz
  have hz := paramRaw_natDegree_le (g.conicMatR α) i0 p0 s t hM hp0x hp0y hp0z hs ht
  have hzz := mul3_natDegree_le g (chartZ g i0 α p0 s t) (chartZ g i0 α p0 s t) hz hz
  have hw := mul3_natDegree_le g α (g.mul3 (chartZ g i0 α p0 s t) (chartZ g i0 α p0 s t))
    ⟨hαx, hαy, hαz⟩ hzz
  have hXtilde : (chartTilde F' i0 α p0 s t).1.natDegree ≤ 4 := by
    dsimp only [chartTilde, chartW]
    exact deg_zero_mul (deg_intCast _) hw.1
  have hYtilde : (chartTilde F' i0 α p0 s t).2.natDegree ≤ 4 := by
    dsimp only [chartTilde, chartW]
    exact deg_zero_mul (deg_neg (deg_pow_zero 2 (deg_intCast _))) hw.2.1
  dsimp only [chartXY]
  exact ⟨deg_add (deg_zero_mul (deg_intCast _) hXtilde)
      (deg_zero_mul (deg_intCast _) hYtilde),
    deg_add (deg_zero_mul (deg_intCast _) hXtilde)
      (deg_zero_mul (deg_intCast _) hYtilde)⟩
/-! ## Fixed quartic chart data, cubic norm identity, and complex coprimality -/

/-- Parameter data `(F, A, α, p₀)` for one stereographic quartic chart. -/
structure ChartData where
  F : BinaryCubic
  A : SL2Z
  α : Vec3 ℤ
  p0 : Vec3 ℤ

namespace ChartData

def F' (cd : ChartData) : BinaryCubic := cd.F.transform cd.A

def g (cd : ChartData) : CubicSpec := cd.F'.cubicSpec

def i0 (cd : ChartData) : Slot := cd.p0.nzSlot

def sizeNat (cd : ChartData) : ℕ := 2 + cd.α.maxAbs + cd.p0.maxAbs

lemma two_le_sizeNat (cd : ChartData) : 2 ≤ cd.sizeNat := by
  dsimp [sizeNat]; omega

/-- Validity predicate for a stereographic quartic chart. -/
structure Valid (cd : ChartData) : Prop where
  hF : cd.F.Separable
  hc3 : 0 < cd.F'.c3
  hα : 0 < cd.g.norm3 cd.α
  hp0_ne : cd.p0 ≠ 0
  hp0_iso : (cd.g.conicMat cd.α).quad cd.p0 = 0

lemma Valid.hF' {cd : ChartData} (h : cd.Valid) : cd.F'.Separable :=
  cd.F.separable_transform h.hF cd.A

lemma Valid.hg {cd : ChartData} (h : cd.Valid) : cd.g.discr ≠ 0 :=
  CubicSpec.cubicSpec_discr_ne h.hF' h.hc3

lemma Valid.hi0 {cd : ChartData} (h : cd.Valid) : cd.p0.coord cd.i0 ≠ 0 :=
  cd.p0.coord_nzSlot_ne_zero h.hp0_ne

def vec3IntCast (R : Type*) [CommRing R] (v : Vec3 ℤ) : Vec3 R :=
  ⟨(v.x : R), (v.y : R), (v.z : R)⟩

def zR {R : Type*} [CommRing R] (cd : ChartData) (s t : R) : Vec3 R :=
  chartZ cd.g cd.i0 (vec3IntCast R cd.α) (vec3IntCast R cd.p0) s t

def wR {R : Type*} [CommRing R] (cd : ChartData) (s t : R) : Vec3 R :=
  chartW cd.g cd.i0 (vec3IntCast R cd.α) (vec3IntCast R cd.p0) s t

def xTildeR {R : Type*} [CommRing R] (cd : ChartData) (s t : R) : R :=
  (chartTilde cd.F' cd.i0 (vec3IntCast R cd.α) (vec3IntCast R cd.p0) s t).1

def yTildeR {R : Type*} [CommRing R] (cd : ChartData) (s t : R) : R :=
  (chartTilde cd.F' cd.i0 (vec3IntCast R cd.α) (vec3IntCast R cd.p0) s t).2

def xOrigR {R : Type*} [CommRing R] (cd : ChartData) (s t : R) : R :=
  (chartXY cd.F' cd.A cd.i0 (vec3IntCast R cd.α) (vec3IntCast R cd.p0) s t).1

def yOrigR {R : Type*} [CommRing R] (cd : ChartData) (s t : R) : R :=
  (chartXY cd.F' cd.A cd.i0 (vec3IntCast R cd.α) (vec3IntCast R cd.p0) s t).2

lemma zR_int (cd : ChartData) (s t : ℤ) :
    cd.zR s t = (cd.g.conicMat cd.α).paramRaw cd.i0 cd.p0 s t := by
  dsimp [zR, chartZ]
  have hα : vec3IntCast ℤ cd.α = cd.α := by ext <;> rfl
  have hp0 : vec3IntCast ℤ cd.p0 = cd.p0 := by ext <;> rfl
  rw [hα, hp0, cd.g.conicMatR_int]

lemma wR_int (cd : ChartData) (s t : ℤ) :
    cd.wR s t = cd.g.mul3 cd.α (cd.g.mul3 (cd.zR s t) (cd.zR s t)) := by
  dsimp [wR, chartW, zR]
  have hα : vec3IntCast ℤ cd.α = cd.α := by ext <;> rfl
  rw [hα]

lemma map_xOrigR {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (cd : ChartData) (s t : R) :
    φ (cd.xOrigR s t) = cd.xOrigR (φ s) (φ t) := by
  have hm := congrArg Prod.fst (map_chartXY φ cd.F' cd.A cd.i0
    (vec3IntCast R cd.α) (vec3IntCast R cd.p0) s t)
  dsimp only [xOrigR] at hm ⊢
  have hα : (vec3IntCast R cd.α).map φ = vec3IntCast S cd.α := by
    ext <;> simp [vec3IntCast, Vec3.map]
  have hp0 : (vec3IntCast R cd.p0).map φ = vec3IntCast S cd.p0 := by
    ext <;> simp [vec3IntCast, Vec3.map]
  rwa [hα, hp0] at hm

lemma map_yOrigR {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (cd : ChartData) (s t : R) :
    φ (cd.yOrigR s t) = cd.yOrigR (φ s) (φ t) := by
  have hm := congrArg Prod.snd (map_chartXY φ cd.F' cd.A cd.i0
    (vec3IntCast R cd.α) (vec3IntCast R cd.p0) s t)
  dsimp only [yOrigR] at hm ⊢
  have hα : (vec3IntCast R cd.α).map φ = vec3IntCast S cd.α := by
    ext <;> simp [vec3IntCast, Vec3.map]
  have hp0 : (vec3IntCast R cd.p0).map φ = vec3IntCast S cd.p0 := by
    ext <;> simp [vec3IntCast, Vec3.map]
  rwa [hα, hp0] at hm

lemma xOrigR_smul {R : Type*} [CommRing R] (cd : ChartData) (c s t : R) :
    cd.xOrigR (c * s) (c * t) = c ^ 4 * cd.xOrigR s t :=
  congrArg Prod.fst (chartXY_smul cd.F' cd.A cd.i0 _ _ c s t)

lemma yOrigR_smul {R : Type*} [CommRing R] (cd : ChartData) (c s t : R) :
    cd.yOrigR (c * s) (c * t) = c ^ 4 * cd.yOrigR s t :=
  congrArg Prod.snd (chartXY_smul cd.F' cd.A cd.i0 _ _ c s t)

lemma wR_z_eq_zero {R : Type*} [CommRing R] {cd : ChartData} (h : cd.Valid) (s t : R) :
    (cd.wR s t).z = 0 := by
  apply chartW_z_eq_zero
  have hq : ((cd.g.conicMat cd.α).quad cd.p0 : R) = 0 := by
    rw [h.hp0_iso, Int.cast_zero]
  rw [← cd.g.conicMatR_int] at hq
  have hm : (cd.g.conicMatR (vec3IntCast R cd.α)).quad (vec3IntCast R cd.p0) =
      ((cd.g.conicMatR cd.α).quad cd.p0 : R) := by
    dsimp [CubicSpec.conicMatR, Sym3.quad, vec3IntCast]; push_cast; ring
  exact hm.trans hq

/-- Fundamental cubic norm identity on a quartic conic chart:
`F(X_orig(s, t), Y_orig(s, t)) = (F'.c₃)⁴ · N_{K_g/ℚ}(α) · N_{K_g/ℚ}(z(s, t))²`. -/
theorem eval_chart {cd : ChartData} (h : cd.Valid) (s t : ℤ) :
    cd.F.eval (cd.xOrigR s t, cd.yOrigR s t) =
      cd.F'.c3 ^ 4 * cd.g.norm3 cd.α * (cd.g.norm3 (cd.zR s t)) ^ 2 := by
  have hact : (cd.xOrigR s t, cd.yOrigR s t) = cd.A.act (cd.xTildeR s t, cd.yTildeR s t) := rfl
  rw [hact, ← cd.F.eval_transform cd.A]
  change cd.F'.eval (cd.xTildeR s t, cd.yTildeR s t) = _
  have hc3_sq : cd.F'.c3 ^ 2 ≠ 0 := pow_ne_zero 2 h.hc3.ne'
  apply mul_left_cancel₀ hc3_sq
  have hlin := CubicSpec.norm3_linear cd.F' (cd.xTildeR s t, cd.yTildeR s t)
  change cd.g.norm3 ⟨cd.F'.c3 * cd.xTildeR s t, -cd.yTildeR s t, 0⟩ =
      cd.F'.c3 ^ 2 * cd.F'.eval (cd.xTildeR s t, cd.yTildeR s t) at hlin
  rw [← hlin]
  have hwz : (cd.wR s t).z = 0 := cd.wR_z_eq_zero h s t
  have hvec : (⟨cd.F'.c3 * cd.xTildeR s t, -cd.yTildeR s t, 0⟩ : Vec3 ℤ) =
      (cd.wR s t).smul (cd.F'.c3 ^ 2) := by
    refine Vec3.ext ?_ ?_ ?_
    · dsimp only [xTildeR, chartTilde, wR, g, Vec3.smul]; simp only [Int.cast_id]; ring
    · dsimp only [yTildeR, chartTilde, wR, g, Vec3.smul]; simp only [Int.cast_id]; ring
    · dsimp only [Vec3.smul]; rw [hwz, mul_zero]
  rw [hvec, cd.g.norm3_smul, cd.wR_int, cd.g.norm3_mul3, cd.g.norm3_mul3]
  ring

/-! ## Univariate affine chart polynomials and `SphericalPoints.hom 4` identification -/

def xPoly (cd : ChartData) : ℤ[X] := cd.xOrigR 1 Polynomial.X
def yPoly (cd : ChartData) : ℤ[X] := cd.yOrigR 1 Polynomial.X
def xSwapPoly (cd : ChartData) : ℤ[X] := cd.xOrigR Polynomial.X 1
def ySwapPoly (cd : ChartData) : ℤ[X] := cd.yOrigR Polynomial.X 1

lemma xPoly_natDegree_le (cd : ChartData) : cd.xPoly.natDegree ≤ 4 :=
  (chartXY_natDegree_le cd.F' cd.A cd.i0
    (vec3IntCast ℤ[X] cd.α) (vec3IntCast ℤ[X] cd.p0) 1 Polynomial.X
    (deg_intCast cd.α.x) (deg_intCast cd.α.y) (deg_intCast cd.α.z)
    (deg_intCast cd.p0.x) (deg_intCast cd.p0.y) (deg_intCast cd.p0.z)
    (natDegree_one.le.trans (Nat.zero_le 1)) natDegree_X_le).1

lemma yPoly_natDegree_le (cd : ChartData) : cd.yPoly.natDegree ≤ 4 :=
  (chartXY_natDegree_le cd.F' cd.A cd.i0
    (vec3IntCast ℤ[X] cd.α) (vec3IntCast ℤ[X] cd.p0) 1 Polynomial.X
    (deg_intCast cd.α.x) (deg_intCast cd.α.y) (deg_intCast cd.α.z)
    (deg_intCast cd.p0.x) (deg_intCast cd.p0.y) (deg_intCast cd.p0.z)
    (natDegree_one.le.trans (Nat.zero_le 1)) natDegree_X_le).2

lemma xSwapPoly_natDegree_le (cd : ChartData) : cd.xSwapPoly.natDegree ≤ 4 :=
  (chartXY_natDegree_le cd.F' cd.A cd.i0
    (vec3IntCast ℤ[X] cd.α) (vec3IntCast ℤ[X] cd.p0) Polynomial.X 1
    (deg_intCast cd.α.x) (deg_intCast cd.α.y) (deg_intCast cd.α.z)
    (deg_intCast cd.p0.x) (deg_intCast cd.p0.y) (deg_intCast cd.p0.z)
    natDegree_X_le (natDegree_one.le.trans (Nat.zero_le 1))).1

lemma ySwapPoly_natDegree_le (cd : ChartData) : cd.ySwapPoly.natDegree ≤ 4 :=
  (chartXY_natDegree_le cd.F' cd.A cd.i0
    (vec3IntCast ℤ[X] cd.α) (vec3IntCast ℤ[X] cd.p0) Polynomial.X 1
    (deg_intCast cd.α.x) (deg_intCast cd.α.y) (deg_intCast cd.α.z)
    (deg_intCast cd.p0.x) (deg_intCast cd.p0.y) (deg_intCast cd.p0.z)
    natDegree_X_le (natDegree_one.le.trans (Nat.zero_le 1))).2

private lemma continuous_chartW_R (g : CubicSpec) (i0 : Slot) (α p0 : Vec3 ℝ) :
    Continuous (fun u : ℝ × ℝ => (chartW g i0 α p0 u.1 u.2).x) ∧
      Continuous (fun u : ℝ × ℝ => (chartW g i0 α p0 u.1 u.2).y) := by
  cases i0 <;> (constructor <;> dsimp [chartW, chartZ, CubicSpec.conicMatR, Sym3.paramRaw,
    Sym3.planeVec, Sym3.reflect, Vec3.lin, Sym3.quad, Sym3.bilin, Sym3.mulVec, CubicSpec.mul3] <;>
    fun_prop)

private lemma continuous_chartW_C (g : CubicSpec) (i0 : Slot) (α p0 : Vec3 ℂ) :
    Continuous (fun u : ℂ × ℂ => (chartW g i0 α p0 u.1 u.2).x) ∧
      Continuous (fun u : ℂ × ℂ => (chartW g i0 α p0 u.1 u.2).y) := by
  cases i0 <;> (constructor <;> dsimp [chartW, chartZ, CubicSpec.conicMatR, Sym3.paramRaw,
    Sym3.planeVec, Sym3.reflect, Vec3.lin, Sym3.quad, Sym3.bilin, Sym3.mulVec, CubicSpec.mul3] <;>
    fun_prop)

lemma continuous_xOrigR_real (cd : ChartData) :
    Continuous (fun u : ℝ × ℝ => cd.xOrigR u.1 u.2) := by
  have hw := continuous_chartW_R cd.g cd.i0
    (vec3IntCast ℝ cd.α) (vec3IntCast ℝ cd.p0)
  have hx := hw.1; have hy := hw.2
  dsimp [xOrigR, chartXY, chartTilde]
  fun_prop

lemma continuous_yOrigR_real (cd : ChartData) :
    Continuous (fun u : ℝ × ℝ => cd.yOrigR u.1 u.2) := by
  have hw := continuous_chartW_R cd.g cd.i0
    (vec3IntCast ℝ cd.α) (vec3IntCast ℝ cd.p0)
  have hx := hw.1; have hy := hw.2
  dsimp [yOrigR, chartXY, chartTilde]
  fun_prop

private lemma eq_zero_of_eq_nonzero_real {f1 f2 : ℝ → ℝ}
    (h1 : Continuous f1) (h2 : Continuous f2) (hne : ∀ s : ℝ, s ≠ 0 → f1 s = f2 s) :
    f1 0 = f2 0 := by
  by_contra h0
  have hε : 0 < |f1 0 - f2 0| := abs_sub_pos.mpr h0
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (h1.sub h2).continuousAt _ hε
  have hs_ne : δ / 2 ≠ 0 := by linarith
  have hdist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have hlt := hball hdist
  dsimp at hlt
  rw [Real.dist_eq, hne (δ / 2) hs_ne, sub_self, zero_sub, abs_neg] at hlt
  exact lt_irrefl _ hlt

private lemma eq_zero_of_eq_nonzero_complex {f1 f2 : ℂ → ℂ}
    (h1 : Continuous f1) (h2 : Continuous f2) (hne : ∀ s : ℂ, s ≠ 0 → f1 s = f2 s) :
    f1 0 = f2 0 := by
  by_contra h0
  have hε : 0 < ‖f1 0 - f2 0‖ := norm_sub_pos_iff.mpr h0
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (h1.sub h2).continuousAt _ hε
  let s : ℂ := ((δ / 2 : ℝ) : ℂ)
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hdist : dist s 0 < δ := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hlt := hball hdist
  dsimp at hlt
  rw [dist_eq_norm, hne s hs_ne, sub_self, zero_sub, norm_neg] at hlt
  exact lt_irrefl _ hlt

private lemma continuous_hom_left {K : Type*} [CommRing K] [TopologicalSpace K]
    [IsTopologicalRing K] (n : ℕ) (f : K[X]) (t : K) :
    Continuous (fun s : K => SphericalPoints.hom n f (s, t)) := by
  unfold SphericalPoints.hom
  exact continuous_finsetSum _ fun i _ => by fun_prop

private lemma hom4_eq_real (P : ℤ[X]) (H : ℝ → ℝ → ℝ)
    (hev : ∀ x : ℝ, eval x (P.map (Int.castRingHom ℝ)) = H 1 x)
    (hsmul : ∀ c s t : ℝ, H (c * s) (c * t) = c ^ 4 * H s t)
    (hdeg : P.natDegree ≤ 4)
    (hcont : ∀ t : ℝ, Continuous (fun s : ℝ => H s t)) (s t : ℝ) :
    SphericalPoints.hom 4 (P.map (Int.castRingHom ℝ)) (s, t) = H s t := by
  have hne : ∀ s' : ℝ, s' ≠ 0 →
      SphericalPoints.hom 4 (P.map (Int.castRingHom ℝ)) (s', t) = H s' t := fun s' hs' => by
    rw [SphericalPoints.hom_chart (natDegree_map_le.trans hdeg) hs',
      hev (t / s'), ← hsmul s' 1 (t / s'), mul_one, mul_div_cancel₀ _ hs']
  by_cases hs : s = 0
  · subst hs
    exact eq_zero_of_eq_nonzero_real (continuous_hom_left 4 _ t) (hcont t) hne
  · exact hne s hs

private lemma hom4_eq_complex (P : ℤ[X]) (H : ℂ → ℂ → ℂ)
    (hev : ∀ x : ℂ, eval x (P.map (Int.castRingHom ℂ)) = H 1 x)
    (hsmul : ∀ c s t : ℂ, H (c * s) (c * t) = c ^ 4 * H s t)
    (hdeg : P.natDegree ≤ 4)
    (hcont : ∀ t : ℂ, Continuous (fun s : ℂ => H s t)) (s t : ℂ) :
    SphericalPoints.hom 4 (P.map (Int.castRingHom ℂ)) (s, t) = H s t := by
  have hne : ∀ s' : ℂ, s' ≠ 0 →
      SphericalPoints.hom 4 (P.map (Int.castRingHom ℂ)) (s', t) = H s' t := fun s' hs' => by
    rw [SphericalPoints.hom_chart (natDegree_map_le.trans hdeg) hs',
      hev (t / s'), ← hsmul s' 1 (t / s'), mul_one, mul_div_cancel₀ _ hs']
  by_cases hs : s = 0
  · subst hs
    exact eq_zero_of_eq_nonzero_complex (continuous_hom_left 4 _ t) (hcont t) hne
  · exact hne s hs

private lemma continuous_curried_left {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {F : X → Y → Z} (hF : Continuous (fun u : X × Y => F u.1 u.2)) (y : Y) :
    Continuous (fun x : X => F x y) :=
  hF.comp (Continuous.prodMk continuous_id' continuous_const)

private lemma continuous_curried_right {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {F : X → Y → Z} (hF : Continuous (fun u : X × Y => F u.1 u.2)) (x : X) :
    Continuous (fun y : Y => F x y) :=
  hF.comp (Continuous.prodMk continuous_const continuous_id')

lemma hom_xPoly_real (cd : ChartData) (s t : ℝ) :
    SphericalPoints.hom 4 (cd.xPoly.map (Int.castRingHom ℝ)) (s, t) = cd.xOrigR s t :=
  hom4_eq_real cd.xPoly (fun u v => cd.xOrigR u v)
    (fun x => by
      unfold xPoly
      rw [eval_map, ← coe_eval₂RingHom, cd.map_xOrigR]
      simp)
    cd.xOrigR_smul cd.xPoly_natDegree_le
    (continuous_curried_left cd.continuous_xOrigR_real) s t

lemma hom_yPoly_real (cd : ChartData) (s t : ℝ) :
    SphericalPoints.hom 4 (cd.yPoly.map (Int.castRingHom ℝ)) (s, t) = cd.yOrigR s t :=
  hom4_eq_real cd.yPoly (fun u v => cd.yOrigR u v)
    (fun x => by
      unfold yPoly
      rw [eval_map, ← coe_eval₂RingHom, cd.map_yOrigR]
      simp)
    cd.yOrigR_smul cd.yPoly_natDegree_le
    (continuous_curried_left cd.continuous_yOrigR_real) s t

lemma hom_xSwapPoly_real (cd : ChartData) (s t : ℝ) :
    SphericalPoints.hom 4 (cd.xSwapPoly.map (Int.castRingHom ℝ)) (t, s) = cd.xOrigR s t :=
  hom4_eq_real cd.xSwapPoly (fun u v => cd.xOrigR v u)
    (fun x => by
      unfold xSwapPoly
      rw [eval_map, ← coe_eval₂RingHom, cd.map_xOrigR]
      simp)
    (fun c u v => cd.xOrigR_smul c v u) cd.xSwapPoly_natDegree_le
    (continuous_curried_right cd.continuous_xOrigR_real) t s

lemma hom_ySwapPoly_real (cd : ChartData) (s t : ℝ) :
    SphericalPoints.hom 4 (cd.ySwapPoly.map (Int.castRingHom ℝ)) (t, s) = cd.yOrigR s t :=
  hom4_eq_real cd.ySwapPoly (fun u v => cd.yOrigR v u)
    (fun x => by
      unfold ySwapPoly
      rw [eval_map, ← coe_eval₂RingHom, cd.map_yOrigR]
      simp)
    (fun c u v => cd.yOrigR_smul c v u) cd.ySwapPoly_natDegree_le
    (continuous_curried_right cd.continuous_yOrigR_real) t s

lemma hom_xPoly_complex (cd : ChartData) (s t : ℂ) :
    SphericalPoints.hom 4 (cd.xPoly.map (Int.castRingHom ℂ)) (s, t) = cd.xOrigR s t := by
  have hcont : Continuous (fun u : ℂ × ℂ => cd.xOrigR u.1 u.2) := by
    have hw := continuous_chartW_C cd.g cd.i0
      (vec3IntCast ℂ cd.α) (vec3IntCast ℂ cd.p0)
    have hx := hw.1; have hy := hw.2
    dsimp [xOrigR, chartXY, chartTilde]
    fun_prop
  exact hom4_eq_complex cd.xPoly (fun u v => cd.xOrigR u v)
    (fun x => by
      unfold xPoly
      rw [eval_map, ← coe_eval₂RingHom, cd.map_xOrigR]
      simp)
    cd.xOrigR_smul cd.xPoly_natDegree_le
    (continuous_curried_left hcont) s t

lemma hom_yPoly_complex (cd : ChartData) (s t : ℂ) :
    SphericalPoints.hom 4 (cd.yPoly.map (Int.castRingHom ℂ)) (s, t) = cd.yOrigR s t := by
  have hcont : Continuous (fun u : ℂ × ℂ => cd.yOrigR u.1 u.2) := by
    have hw := continuous_chartW_C cd.g cd.i0
      (vec3IntCast ℂ cd.α) (vec3IntCast ℂ cd.p0)
    have hx := hw.1; have hy := hw.2
    dsimp [yOrigR, chartXY, chartTilde]
    fun_prop
  exact hom4_eq_complex cd.yPoly (fun u v => cd.yOrigR u v)
    (fun x => by
      unfold yPoly
      rw [eval_map, ← coe_eval₂RingHom, cd.map_yOrigR]
      simp)
    cd.yOrigR_smul cd.yPoly_natDegree_le
    (continuous_curried_left hcont) s t

lemma hom_xSwapPoly_complex (cd : ChartData) (s t : ℂ) :
    SphericalPoints.hom 4 (cd.xSwapPoly.map (Int.castRingHom ℂ)) (t, s) = cd.xOrigR s t := by
  have hcont : Continuous (fun u : ℂ × ℂ => cd.xOrigR u.1 u.2) := by
    have hw := continuous_chartW_C cd.g cd.i0
      (vec3IntCast ℂ cd.α) (vec3IntCast ℂ cd.p0)
    have hx := hw.1; have hy := hw.2
    dsimp [xOrigR, chartXY, chartTilde]
    fun_prop
  exact hom4_eq_complex cd.xSwapPoly (fun u v => cd.xOrigR v u)
    (fun x => by
      unfold xSwapPoly
      rw [eval_map, ← coe_eval₂RingHom, cd.map_xOrigR]
      simp)
    (fun c u v => cd.xOrigR_smul c v u) cd.xSwapPoly_natDegree_le
    (continuous_curried_right hcont) t s

lemma hom_ySwapPoly_complex (cd : ChartData) (s t : ℂ) :
    SphericalPoints.hom 4 (cd.ySwapPoly.map (Int.castRingHom ℂ)) (t, s) = cd.yOrigR s t := by
  have hcont : Continuous (fun u : ℂ × ℂ => cd.yOrigR u.1 u.2) := by
    have hw := continuous_chartW_C cd.g cd.i0
      (vec3IntCast ℂ cd.α) (vec3IntCast ℂ cd.p0)
    have hx := hw.1; have hy := hw.2
    dsimp [yOrigR, chartXY, chartTilde]
    fun_prop
  exact hom4_eq_complex cd.ySwapPoly (fun u v => cd.yOrigR v u)
    (fun x => by
      unfold ySwapPoly
      rw [eval_map, ← coe_eval₂RingHom, cd.map_yOrigR]
      simp)
    (fun c u v => cd.yOrigR_smul c v u) cd.ySwapPoly_natDegree_le
    (continuous_curried_right hcont) t s

lemma hom_xPoly_int (cd : ChartData) (s t : ℤ) :
    SphericalPoints.hom 4 cd.xPoly (s, t) = cd.xOrigR s t := by
  apply Int.cast_injective (α := ℝ)
  have h1 := SphericalPoints.hom_map (Int.castRingHom ℝ) 4 cd.xPoly (s, t)
  simp only [Int.coe_castRingHom] at h1
  rw [← h1, cd.hom_xPoly_real]
  simpa only [Int.coe_castRingHom] using (cd.map_xOrigR (Int.castRingHom ℝ) s t).symm

lemma hom_yPoly_int (cd : ChartData) (s t : ℤ) :
    SphericalPoints.hom 4 cd.yPoly (s, t) = cd.yOrigR s t := by
  apply Int.cast_injective (α := ℝ)
  have h1 := SphericalPoints.hom_map (Int.castRingHom ℝ) 4 cd.yPoly (s, t)
  simp only [Int.coe_castRingHom] at h1
  rw [← h1, cd.hom_yPoly_real]
  simpa only [Int.coe_castRingHom] using (cd.map_yOrigR (Int.castRingHom ℝ) s t).symm

lemma hom_xSwapPoly_int (cd : ChartData) (s t : ℤ) :
    SphericalPoints.hom 4 cd.xSwapPoly (t, s) = cd.xOrigR s t := by
  apply Int.cast_injective (α := ℝ)
  have h1 := SphericalPoints.hom_map (Int.castRingHom ℝ) 4 cd.xSwapPoly (t, s)
  simp only [Int.coe_castRingHom] at h1
  rw [← h1, cd.hom_xSwapPoly_real]
  simpa only [Int.coe_castRingHom] using (cd.map_xOrigR (Int.castRingHom ℝ) s t).symm

lemma hom_ySwapPoly_int (cd : ChartData) (s t : ℤ) :
    SphericalPoints.hom 4 cd.ySwapPoly (t, s) = cd.yOrigR s t := by
  apply Int.cast_injective (α := ℝ)
  have h1 := SphericalPoints.hom_map (Int.castRingHom ℝ) 4 cd.ySwapPoly (t, s)
  simp only [Int.coe_castRingHom] at h1
  rw [← h1, cd.hom_ySwapPoly_real]
  simpa only [Int.coe_castRingHom] using (cd.map_yOrigR (Int.castRingHom ℝ) s t).symm
/-! ## Complex basepoint-freeness and nonvanishing quartic resultants -/

theorem no_common_complex_zero {cd : ChartData} (h : cd.Valid) {s t : ℂ}
    (hx : cd.xOrigR s t = 0) (hy : cd.yOrigR s t = 0) : s = 0 ∧ t = 0 := by
  have had : (cd.A.a : ℂ) * (cd.A.d : ℂ) - (cd.A.b : ℂ) * (cd.A.c : ℂ) = 1 := by
    exact_mod_cast cd.A.det_eq
  have hxt : cd.xTildeR s t = 0 := by
    dsimp only [xOrigR, yOrigR, chartXY, xTildeR, yTildeR] at hx hy ⊢
    linear_combination (cd.A.d : ℂ) * hx - (cd.A.b : ℂ) * hy -
      (chartTilde cd.F' cd.i0 (vec3IntCast ℂ cd.α) (vec3IntCast ℂ cd.p0) s t).1 * had
  have hyt : cd.yTildeR s t = 0 := by
    dsimp only [xOrigR, yOrigR, chartXY, xTildeR, yTildeR] at hx hy ⊢
    linear_combination -(cd.A.c : ℂ) * hx + (cd.A.a : ℂ) * hy -
      (chartTilde cd.F' cd.i0 (vec3IntCast ℂ cd.α) (vec3IntCast ℂ cd.p0) s t).2 * had
  have hc3_ne : (cd.F'.c3 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h.hc3.ne'
  change (cd.F'.c3 : ℂ) * (cd.wR s t).x = 0 at hxt
  change -((cd.F'.c3 : ℂ) ^ 2) * (cd.wR s t).y = 0 at hyt
  have hwx : (cd.wR s t).x = 0 := (mul_eq_zero.mp hxt).resolve_left hc3_ne
  have hwy : (cd.wR s t).y = 0 :=
    (mul_eq_zero.mp hyt).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hc3_ne))
  have hw0 : cd.wR s t = 0 := Vec3.ext hwx hwy (cd.wR_z_eq_zero h s t)
  let cr := Classical.choice cd.g.exists_roots
  let αC : Vec3 ℂ := vec3IntCast ℂ cd.α
  let zC : Vec3 ℂ := cd.zR s t
  have hα_map_eq : cd.α.map (Int.castRingHom ℂ) = αC := by ext <;> rfl
  have hα_prod : CubicSpec.eval3C αC cr.t1 * CubicSpec.eval3C αC cr.t2 *
      CubicSpec.eval3C αC cr.t3 ≠ 0 := by
    rw [← cr.norm3_eq_prod αC]
    have hmap := cd.g.map_norm3 (Int.castRingHom ℂ) cd.α
    rw [hα_map_eq] at hmap
    change ((cd.g.norm3 cd.α : ℤ) : ℂ) = cd.g.norm3 αC at hmap
    rw [← hmap]
    exact Int.cast_ne_zero.mpr h.hα.ne'
  have hα1 : CubicSpec.eval3C αC cr.t1 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hα_prod)
  have hα2 : CubicSpec.eval3C αC cr.t2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hα_prod)
  have hα3 : CubicSpec.eval3C αC cr.t3 ≠ 0 := right_ne_zero_of_mul hα_prod
  have hz_eval : ∀ {t0 : ℂ},
      t0 ^ 3 + (cd.g.a2 : ℂ) * t0 ^ 2 + (cd.g.a1 : ℂ) * t0 + (cd.g.a0 : ℂ) = 0 →
      CubicSpec.eval3C αC t0 ≠ 0 → CubicSpec.eval3C zC t0 = 0 := fun {t0} ht0 hα0 => by
    have hm : CubicSpec.eval3C (cd.wR s t) t0 =
        CubicSpec.eval3C αC t0 * (CubicSpec.eval3C zC t0) ^ 2 := by
      change CubicSpec.eval3C (cd.g.mul3 αC (cd.g.mul3 zC zC)) t0 = _
      rw [cd.g.eval3C_mul3 ht0, cd.g.eval3C_mul3 ht0, ← sq]
    rw [hw0] at hm
    have h0 : CubicSpec.eval3C (0 : Vec3 ℂ) t0 = 0 := by dsimp [CubicSpec.eval3C]; ring
    rw [h0] at hm
    exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp ((mul_eq_zero.mp hm.symm).resolve_left hα0)
  have he1 := hz_eval cr.root_eval_t1 hα1
  have he2 := hz_eval cr.root_eval_t2 hα2
  have he3 := hz_eval cr.root_eval_t3 hα3
  obtain ⟨h12, h13, h23⟩ := cr.roots_distinct h.hg
  have hzz : zC.z = 0 := by
    dsimp [CubicSpec.eval3C] at he1 he2 he3
    have hd12 : (cr.t1 - cr.t2) * (zC.y + zC.z * (cr.t1 + cr.t2)) = 0 := by
      linear_combination he1 - he2
    have hd13 : (cr.t1 - cr.t3) * (zC.y + zC.z * (cr.t1 + cr.t3)) = 0 := by
      linear_combination he1 - he3
    have hl12 := (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr h12)
    have hl13 := (mul_eq_zero.mp hd13).resolve_left (sub_ne_zero.mpr h13)
    have hd23 : (cr.t2 - cr.t3) * zC.z = 0 := by linear_combination hl12 - hl13
    exact (mul_eq_zero.mp hd23).resolve_left (sub_ne_zero.mpr h23)
  have hzy : zC.y = 0 := by
    dsimp [CubicSpec.eval3C] at he1 he2
    rw [hzz] at he1 he2
    have hd12 : (cr.t1 - cr.t2) * zC.y = 0 := by linear_combination he1 - he2
    exact (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr h12)
  have hzx : zC.x = 0 := by
    dsimp [CubicSpec.eval3C] at he1
    rw [hzz, hzy] at he1
    linear_combination he1
  have hz0 : zC = 0 := Vec3.ext hzx hzy hzz
  by_contra! hst
  have hst' : s ≠ 0 ∨ t ≠ 0 := by
    by_cases hs : s = 0
    · exact Or.inr (hst hs)
    · exact Or.inl hs
  let MC : Sym3 ℂ := cd.g.conicMatR αC
  have hdetC : MC.det ≠ 0 := by
    rw [cd.g.det_conicMatR αC]
    have hmap := cd.g.map_norm3 (Int.castRingHom ℂ) cd.α
    rw [hα_map_eq] at hmap
    change ((cd.g.norm3 cd.α : ℤ) : ℂ) = cd.g.norm3 αC at hmap
    rw [← hmap]
    exact neg_ne_zero.mpr (Int.cast_ne_zero.mpr h.hα.ne')
  have hp0C : MC.quad (vec3IntCast ℂ cd.p0) = 0 := by
    have hq : ((cd.g.conicMat cd.α).quad cd.p0 : ℂ) = 0 := by
      rw [h.hp0_iso, Int.cast_zero]
    rw [← cd.g.conicMatR_int] at hq
    have hm : MC.quad (vec3IntCast ℂ cd.p0) = ((cd.g.conicMatR cd.α).quad cd.p0 : ℂ) := by
      dsimp [MC, αC, CubicSpec.conicMatR, Sym3.quad, vec3IntCast]; push_cast; ring
    exact hm.trans hq
  have hi0C : (vec3IntCast ℂ cd.p0).coord cd.i0 ≠ 0 := by
    have hne := Int.cast_ne_zero (α := ℂ) |>.mpr h.hi0
    cases h_slot : cd.i0 <;> simp [Vec3.coord, vec3IntCast, h_slot] at hne ⊢ <;> exact hne
  exact MC.paramRaw_ne_zero hdetC hp0C hi0C hst' hz0

def res1 (cd : ChartData) : ℤ := resultant cd.xPoly cd.yPoly 4 4
def res2 (cd : ChartData) : ℤ := resultant cd.xSwapPoly cd.ySwapPoly 4 4

lemma exists_resTot_val (cd : ChartData) :
    ∃ R : ℕ, R = cd.res1.natAbs * cd.res2.natAbs :=
  ⟨cd.res1.natAbs * cd.res2.natAbs, rfl⟩

def resTot (cd : ChartData) : ℕ := (exists_resTot_val cd).choose

lemma resTot_eq (cd : ChartData) : cd.resTot = cd.res1.natAbs * cd.res2.natAbs :=
  (exists_resTot_val cd).choose_spec

lemma res1_ne_zero {cd : ChartData} (h : cd.Valid) : cd.res1 ≠ 0 := by
  intro hr0
  have hC : ((cd.res1 : ℤ) : ℂ) = 0 := by rw [hr0, Int.cast_zero]
  change Int.castRingHom ℂ (resultant cd.xPoly cd.yPoly 4 4) = 0 at hC
  rw [← resultant_map_map] at hC
  have hxdeg : (cd.xPoly.map (Int.castRingHom ℂ)).natDegree ≤ 4 :=
    natDegree_map_le.trans cd.xPoly_natDegree_le
  have hydeg : (cd.yPoly.map (Int.castRingHom ℂ)).natDegree ≤ 4 :=
    natDegree_map_le.trans cd.yPoly_natDegree_le
  refine SphericalPoints.homogeneous_resultant hxdeg hydeg ?_ ?_ hC
  · intro hc1 hc2
    rw [← SphericalPoints.hom_right 4, cd.hom_xPoly_complex] at hc1
    rw [← SphericalPoints.hom_right 4, cd.hom_yPoly_complex] at hc2
    exact one_ne_zero (cd.no_common_complex_zero h hc1 hc2).2
  · intro t he1 he2
    rw [← SphericalPoints.hom_eval hxdeg, cd.hom_xPoly_complex] at he1
    rw [← SphericalPoints.hom_eval hydeg, cd.hom_yPoly_complex] at he2
    exact one_ne_zero (cd.no_common_complex_zero h he1 he2).1

lemma res2_ne_zero {cd : ChartData} (h : cd.Valid) : cd.res2 ≠ 0 := by
  intro hr0
  have hC : ((cd.res2 : ℤ) : ℂ) = 0 := by rw [hr0, Int.cast_zero]
  change Int.castRingHom ℂ (resultant cd.xSwapPoly cd.ySwapPoly 4 4) = 0 at hC
  rw [← resultant_map_map] at hC
  have hxdeg : (cd.xSwapPoly.map (Int.castRingHom ℂ)).natDegree ≤ 4 :=
    natDegree_map_le.trans cd.xSwapPoly_natDegree_le
  have hydeg : (cd.ySwapPoly.map (Int.castRingHom ℂ)).natDegree ≤ 4 :=
    natDegree_map_le.trans cd.ySwapPoly_natDegree_le
  refine SphericalPoints.homogeneous_resultant hxdeg hydeg ?_ ?_ hC
  · intro hc1 hc2
    rw [← SphericalPoints.hom_right 4, cd.hom_xSwapPoly_complex] at hc1
    rw [← SphericalPoints.hom_right 4, cd.hom_ySwapPoly_complex] at hc2
    exact one_ne_zero (cd.no_common_complex_zero h hc1 hc2).1
  · intro t he1 he2
    rw [← SphericalPoints.hom_eval hxdeg, cd.hom_xSwapPoly_complex] at he1
    rw [← SphericalPoints.hom_eval hydeg, cd.hom_ySwapPoly_complex] at he2
    exact one_ne_zero (cd.no_common_complex_zero h he1 he2).2

lemma resTot_pos {cd : ChartData} (h : cd.Valid) : 0 < cd.resTot := by
  rw [cd.resTot_eq]
  exact mul_pos (Int.natAbs_pos.mpr (cd.res1_ne_zero h)) (Int.natAbs_pos.mpr (cd.res2_ne_zero h))

end ChartData

/-! ## Uniform polynomial Bézout identities and archimedean radius bounds via `Budget` -/

private lemma hom_zero_left {R : Type*} [CommRing R] (n : ℕ) (f : R[X]) (t : R) :
    SphericalPoints.hom n f (0, t) = f.coeff n * t ^ n := by
  have h := SphericalPoints.hom_smul n f (0, 1) t
  rw [mul_zero, mul_one, SphericalPoints.hom_right, mul_comm] at h
  exact h

private lemma hom_bezout_eval {f g p q : ℤ[X]} {R_val : ℤ}
    (hf : f.natDegree ≤ 4) (hg : g.natDegree ≤ 4)
    (hp : p.natDegree ≤ 3) (hq : q.natDegree ≤ 3)
    (hbez : f * p + g * q = C R_val) (s t : ℤ) :
    SphericalPoints.hom 4 f (s, t) * SphericalPoints.hom 3 p (s, t) +
      SphericalPoints.hom 4 g (s, t) * SphericalPoints.hom 3 q (s, t) =
      R_val * s ^ 7 := by
  by_cases hs : s = 0
  · subst hs
    rw [hom_zero_left, hom_zero_left, hom_zero_left, hom_zero_left]
    have hc7 : (f * p + g * q).coeff (4 + 3) = 0 := by
      rw [hbez, coeff_C_of_ne_zero (by decide)]
    rw [coeff_add, coeff_mul_add_eq_of_natDegree_le hf hp,
      coeff_mul_add_eq_of_natDegree_le hg hq] at hc7
    calc
      (f.coeff 4 * t ^ 4) * (p.coeff 3 * t ^ 3) + (g.coeff 4 * t ^ 4) * (q.coeff 3 * t ^ 3)
        = (f.coeff 4 * p.coeff 3 + g.coeff 4 * q.coeff 3) * t ^ 7 := by ring
      _ = 0 := by rw [hc7, zero_mul]
      _ = R_val * 0 ^ 7 := by ring
  · apply Int.cast_injective (α := ℚ)
    have hsQ : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs
    have h1 := (SphericalPoints.hom_map (Int.castRingHom ℚ) 4 f (s, t)).symm
    have h2 := (SphericalPoints.hom_map (Int.castRingHom ℚ) 3 p (s, t)).symm
    have h3 := (SphericalPoints.hom_map (Int.castRingHom ℚ) 4 g (s, t)).symm
    have h4 := (SphericalPoints.hom_map (Int.castRingHom ℚ) 3 q (s, t)).symm
    simp only [Int.coe_castRingHom] at h1 h2 h3 h4
    push_cast
    rw [h1, h2, h3, h4,
      SphericalPoints.hom_chart (natDegree_map_le.trans hf) hsQ,
      SphericalPoints.hom_chart (natDegree_map_le.trans hp) hsQ,
      SphericalPoints.hom_chart (natDegree_map_le.trans hg) hsQ,
      SphericalPoints.hom_chart (natDegree_map_le.trans hq) hsQ]
    have hev := congrArg (fun P : ℤ[X] => eval ((t : ℚ) / (s : ℚ)) (P.map (Int.castRingHom ℚ))) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      eval_add, eval_mul, eval_C, Int.coe_castRingHom] at hev
    calc
      ((s : ℚ) ^ 4 * eval ((t : ℚ) / (s : ℚ)) (f.map (Int.castRingHom ℚ))) *
          ((s : ℚ) ^ 3 * eval ((t : ℚ) / (s : ℚ)) (p.map (Int.castRingHom ℚ))) +
        ((s : ℚ) ^ 4 * eval ((t : ℚ) / (s : ℚ)) (g.map (Int.castRingHom ℚ))) *
          ((s : ℚ) ^ 3 * eval ((t : ℚ) / (s : ℚ)) (q.map (Int.castRingHom ℚ)))
        = (s : ℚ) ^ 7 * (eval ((t : ℚ) / (s : ℚ)) (f.map (Int.castRingHom ℚ)) *
            eval ((t : ℚ) / (s : ℚ)) (p.map (Int.castRingHom ℚ)) +
          eval ((t : ℚ) / (s : ℚ)) (g.map (Int.castRingHom ℚ)) *
            eval ((t : ℚ) / (s : ℚ)) (q.map (Int.castRingHom ℚ))) := by ring
      _ = (R_val : ℚ) * (s : ℚ) ^ 7 := by rw [hev]; ring

private lemma natDegree_le_three_of_degree_lt_four {R : Type*} [Semiring R] {p : R[X]}
    (hp : p.degree < (4 : ℕ)) : p.natDegree ≤ 3 := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · rw [degree_eq_natDegree hp0] at hp
    have hlt : p.natDegree < 4 := WithBot.coe_lt_coe.mp hp
    omega

private lemma map_resultant_eq {T : Type*} [CommRing T] (σ : T →+* ℤ)
    {X1 Y1 : T[X]} {R1 : T} {xP yP : ℤ[X]}
    (hR : resultant X1 Y1 4 4 = R1) (hX : X1.map σ = xP) (hY : Y1.map σ = yP) :
    σ R1 = resultant xP yP 4 4 := by
  rw [← hR, ← hX, ← hY, resultant_map_map]

private lemma map_bezout_identity {T : Type*} [CommRing T] (σ : T →+* ℤ)
    {X1 Y1 P1 Q1 : T[X]} {R1 : T} {xP yP : ℤ[X]} {r1 : ℤ}
    (hb : X1 * P1 + Y1 * Q1 = C R1)
    (hX : X1.map σ = xP) (hY : Y1.map σ = yP) (hR : σ R1 = r1) :
    xP * P1.map σ + yP * Q1.map σ = C r1 := by
  rw [← hX, ← hY, ← hR, ← Polynomial.map_C, ← Polynomial.map_mul,
    ← Polynomial.map_mul, ← Polynomial.map_add, hb]

private def ChartBezout (cd : ChartData) (W : ℝ) (k : ℕ) : Prop :=
  |(cd.res1 : ℝ)| ≤ W ^ k ∧ |(cd.res2 : ℝ)| ≤ W ^ k ∧
    (∃ p1 q1 : ℤ[X], p1.natDegree ≤ 3 ∧ q1.natDegree ≤ 3 ∧
      (∀ j, |(p1.coeff j : ℝ)| ≤ W ^ k) ∧
      (∀ j, |(q1.coeff j : ℝ)| ≤ W ^ k) ∧
      cd.xPoly * p1 + cd.yPoly * q1 = C cd.res1) ∧
    (∃ p2 q2 : ℤ[X], p2.natDegree ≤ 3 ∧ q2.natDegree ≤ 3 ∧
      (∀ j, |(p2.coeff j : ℝ)| ≤ W ^ k) ∧
      (∀ j, |(q2.coeff j : ℝ)| ≤ W ^ k) ∧
      cd.xSwapPoly * p2 + cd.ySwapPoly * q2 = C cd.res2)

private lemma ChartBezout.mono {cd : ChartData} {W : ℝ} {k0 k : ℕ}
    (hW : 1 ≤ W) (hk : k0 ≤ k) (h : ChartBezout cd W k0) :
    ChartBezout cd W k := by
  obtain ⟨hr1, hr2, ⟨p1, q1, hp1, hq1, hp1c, hq1c, hb1⟩,
    ⟨p2, q2, hp2, hq2, hp2c, hq2c, hb2⟩⟩ := h
  have hm := pow_le_pow_right₀ hW hk
  exact ⟨hr1.trans hm, hr2.trans hm,
    ⟨p1, q1, hp1, hq1, fun j => (hp1c j).trans hm, fun j => (hq1c j).trans hm, hb1⟩,
    ⟨p2, q2, hp2, hq2, fun j => (hp2c j).trans hm, fun j => (hq2c j).trans hm, hb2⟩⟩

/-- For fixed `(F, A)`, there exists a polynomial exponent `k_bez : ℕ` bounding `resTot`,
divisibility of `Int.gcd (xOrigR s t) (yOrigR s t)` on coprime `(s, t)`, and the archimedean
domain radius uniformly across all valid charts `(F, A, α, p₀)`. -/
theorem exists_uniform_chart_bezout (F : BinaryCubic) (A : SL2Z) :
    ∃ k_bez : ℕ, 1 ≤ k_bez ∧ ∀ (α p0 : Vec3 ℤ),
      let cd : ChartData := ⟨F, A, α, p0⟩
      cd.Valid →
        (cd.resTot : ℝ) ≤ (cd.sizeNat : ℝ) ^ (2 * k_bez) ∧
        (∀ {s t : ℤ}, IsCoprime s t → Int.gcd (cd.xOrigR s t) (cd.yOrigR s t) ∣ cd.resTot) ∧
        (∀ {u : ℝ × ℝ} {g0 : ℕ}, g0 ≤ cd.resTot →
          |cd.xOrigR u.1 u.2| ≤ (g0 : ℝ) → |cd.yOrigR u.1 u.2| ≤ (g0 : ℝ) →
            |u.1| ≤ 8 * (cd.sizeNat : ℝ) ^ (3 * k_bez) ∧
            |u.2| ≤ 8 * (cd.sizeNat : ℝ) ^ (3 * k_bez)) := by
  let Param := Vec3 ℤ × Vec3 ℤ
  let w : SphericalPoints.Budget Param :=
    ⟨fun pr => ((2 + pr.1.maxAbs + pr.2.maxAbs : ℕ) : ℝ),
     fun pr => by exact_mod_cast (by omega : 2 ≤ 2 + pr.1.maxAbs + pr.2.maxAbs)⟩
  have hmem_ax : (fun pr : Param => pr.1.x) ∈ w.ints :=
    (w.ints_mem _).mpr ⟨1, fun pr => by
      rw [pow_one, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have : pr.1.x.natAbs ≤ pr.1.maxAbs := le_max_left _ _
      dsimp [w]; exact_mod_cast (by omega : pr.1.x.natAbs ≤ 2 + pr.1.maxAbs + pr.2.maxAbs)⟩
  have hmem_ay : (fun pr : Param => pr.1.y) ∈ w.ints :=
    (w.ints_mem _).mpr ⟨1, fun pr => by
      rw [pow_one, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have : pr.1.y.natAbs ≤ pr.1.maxAbs := (le_max_left _ _).trans (le_max_right _ _)
      dsimp [w]; exact_mod_cast (by omega : pr.1.y.natAbs ≤ 2 + pr.1.maxAbs + pr.2.maxAbs)⟩
  have hmem_az : (fun pr : Param => pr.1.z) ∈ w.ints :=
    (w.ints_mem _).mpr ⟨1, fun pr => by
      rw [pow_one, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have : pr.1.z.natAbs ≤ pr.1.maxAbs := (le_max_right _ _).trans (le_max_right _ _)
      dsimp [w]; exact_mod_cast (by omega : pr.1.z.natAbs ≤ 2 + pr.1.maxAbs + pr.2.maxAbs)⟩
  have hmem_px : (fun pr : Param => pr.2.x) ∈ w.ints :=
    (w.ints_mem _).mpr ⟨1, fun pr => by
      rw [pow_one, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have : pr.2.x.natAbs ≤ pr.2.maxAbs := le_max_left _ _
      dsimp [w]; exact_mod_cast (by omega : pr.2.x.natAbs ≤ 2 + pr.1.maxAbs + pr.2.maxAbs)⟩
  have hmem_py : (fun pr : Param => pr.2.y) ∈ w.ints :=
    (w.ints_mem _).mpr ⟨1, fun pr => by
      rw [pow_one, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have : pr.2.y.natAbs ≤ pr.2.maxAbs := (le_max_left _ _).trans (le_max_right _ _)
      dsimp [w]; exact_mod_cast (by omega : pr.2.y.natAbs ≤ 2 + pr.1.maxAbs + pr.2.maxAbs)⟩
  have hmem_pz : (fun pr : Param => pr.2.z) ∈ w.ints :=
    (w.ints_mem _).mpr ⟨1, fun pr => by
      rw [pow_one, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have : pr.2.z.natAbs ≤ pr.2.maxAbs := (le_max_right _ _).trans (le_max_right _ _)
      dsimp [w]; exact_mod_cast (by omega : pr.2.z.natAbs ≤ 2 + pr.1.maxAbs + pr.2.maxAbs)⟩
  let c_ax : w.ints := ⟨_, hmem_ax⟩
  let c_ay : w.ints := ⟨_, hmem_ay⟩
  let c_az : w.ints := ⟨_, hmem_az⟩
  let c_px : w.ints := ⟨_, hmem_px⟩
  let c_py : w.ints := ⟨_, hmem_py⟩
  let c_pz : w.ints := ⟨_, hmem_pz⟩
  let αP : Vec3 (w.ints[X]) := ⟨C c_ax, C c_ay, C c_az⟩
  let p0P : Vec3 (w.ints[X]) := ⟨C c_px, C c_py, C c_pz⟩
  let F' := F.transform A
  let cdOf (pr : Param) : ChartData := ⟨F, A, pr.1, pr.2⟩
  have perSlot : ∀ i0 : Slot,
      ∃ k0 : ℕ, ∀ pr : Param,
        (cdOf pr).i0 = i0 → ChartBezout (cdOf pr) (w pr) k0 := fun i0 => by
    obtain ⟨X1, Y1, hXY1⟩ :
        ∃ X1 Y1 : w.ints[X], chartXY F' A i0 αP p0P 1 Polynomial.X = (X1, Y1) := ⟨_, _, rfl⟩
    obtain ⟨X2, Y2, hXY2⟩ :
        ∃ X2 Y2 : w.ints[X], chartXY F' A i0 αP p0P Polynomial.X 1 = (X2, Y2) := ⟨_, _, rfl⟩
    have hdeg1 : X1.natDegree ≤ 4 ∧ Y1.natDegree ≤ 4 := by
      have hd := chartXY_natDegree_le F' A i0 αP p0P 1 Polynomial.X
        (natDegree_C c_ax).le (natDegree_C c_ay).le (natDegree_C c_az).le
        (natDegree_C c_px).le (natDegree_C c_py).le (natDegree_C c_pz).le
        (natDegree_one.le.trans (Nat.zero_le 1)) natDegree_X_le
      rwa [hXY1] at hd
    have hdeg2 : X2.natDegree ≤ 4 ∧ Y2.natDegree ≤ 4 := by
      have hd := chartXY_natDegree_le F' A i0 αP p0P Polynomial.X 1
        (natDegree_C c_ax).le (natDegree_C c_ay).le (natDegree_C c_az).le
        (natDegree_C c_px).le (natDegree_C c_py).le (natDegree_C c_pz).le
        natDegree_X_le (natDegree_one.le.trans (Nat.zero_le 1))
      rwa [hXY2] at hd
    obtain ⟨R1, hR1_def⟩ : ∃ R1 : w.ints, resultant X1 Y1 4 4 = R1 := ⟨_, rfl⟩
    obtain ⟨R2, hR2_def⟩ : ∃ R2 : w.ints, resultant X2 Y2 4 4 = R2 := ⟨_, rfl⟩
    obtain ⟨P1, Q1, hP1, hQ1, hb1⟩ :=
      exists_mul_add_mul_eq_C_resultant X1 Y1 hdeg1.1 hdeg1.2 (Or.inl (by decide))
    obtain ⟨P2, Q2, hP2, hQ2, hb2⟩ :=
      exists_mul_add_mul_eq_C_resultant X2 Y2 hdeg2.1 hdeg2.2 (Or.inl (by decide))
    rw [hR1_def] at hb1
    rw [hR2_def] at hb2
    obtain ⟨jr1, hjr1⟩ := (w.ints_mem _).mp R1.property
    obtain ⟨jr2, hjr2⟩ := (w.ints_mem _).mp R2.property
    obtain ⟨jp1, hjp1⟩ := w.coeffs P1
    obtain ⟨jq1, hjq1⟩ := w.coeffs Q1
    obtain ⟨jp2, hjp2⟩ := w.coeffs P2
    obtain ⟨jq2, hjq2⟩ := w.coeffs Q2
    let k0 := jr1 + jr2 + jp1 + jq1 + jp2 + jq2
    refine ⟨k0, fun pr hi0_eq => ?_⟩
    let σ := SphericalPoints.specialize w.ints pr
    let ψ : w.ints[X] →+* ℤ[X] := Polynomial.mapRingHom σ
    have hα_map : αP.map ψ = ChartData.vec3IntCast ℤ[X] (cdOf pr).α := by
      ext <;> simp [αP, c_ax, c_ay, c_az, cdOf, ψ, σ, Vec3.map, ChartData.vec3IntCast,
        SphericalPoints.specialize, SphericalPoints.atPoint]
    have hp0_map : p0P.map ψ = ChartData.vec3IntCast ℤ[X] (cdOf pr).p0 := by
      ext <;> simp [p0P, c_px, c_py, c_pz, cdOf, ψ, σ, Vec3.map, ChartData.vec3IntCast,
        SphericalPoints.specialize, SphericalPoints.atPoint]
    have hψ1 : ψ 1 = 1 := map_one ψ
    have hψX : ψ Polynomial.X = Polynomial.X := Polynomial.map_X σ
    have hpair1 : (X1.map σ, Y1.map σ) =
        chartXY (cdOf pr).F' (cdOf pr).A (cdOf pr).i0 (ChartData.vec3IntCast ℤ[X] (cdOf pr).α)
          (ChartData.vec3IntCast ℤ[X] (cdOf pr).p0) 1 Polynomial.X := by
      have hm := map_chartXY ψ F' A i0 αP p0P 1 Polynomial.X
      rw [hXY1, hα_map, hp0_map, hψ1, hψX, ← hi0_eq] at hm
      exact hm
    have hpair2 : (X2.map σ, Y2.map σ) =
        chartXY (cdOf pr).F' (cdOf pr).A (cdOf pr).i0 (ChartData.vec3IntCast ℤ[X] (cdOf pr).α)
          (ChartData.vec3IntCast ℤ[X] (cdOf pr).p0) Polynomial.X 1 := by
      have hm := map_chartXY ψ F' A i0 αP p0P Polynomial.X 1
      rw [hXY2, hα_map, hp0_map, hψ1, hψX, ← hi0_eq] at hm
      exact hm
    have hXY1_1 : X1.map σ = (cdOf pr).xPoly := by
      unfold ChartData.xPoly ChartData.xOrigR
      exact congrArg Prod.fst hpair1
    have hXY1_2 : Y1.map σ = (cdOf pr).yPoly := by
      unfold ChartData.yPoly ChartData.yOrigR
      exact congrArg Prod.snd hpair1
    have hXY2_1 : X2.map σ = (cdOf pr).xSwapPoly := by
      unfold ChartData.xSwapPoly ChartData.xOrigR
      exact congrArg Prod.fst hpair2
    have hXY2_2 : Y2.map σ = (cdOf pr).ySwapPoly := by
      unfold ChartData.ySwapPoly ChartData.yOrigR
      exact congrArg Prod.snd hpair2
    have hR1_eq : σ R1 = (cdOf pr).res1 :=
      map_resultant_eq σ hR1_def hXY1_1 hXY1_2
    have hR2_eq : σ R2 = (cdOf pr).res2 :=
      map_resultant_eq σ hR2_def hXY2_1 hXY2_2
    have hw1 : 1 ≤ w pr := w.one_le pr
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hR1_eq]
      exact (hjr1 pr).trans (pow_le_pow_right₀ hw1 (by omega))
    · rw [← hR2_eq]
      exact (hjr2 pr).trans (pow_le_pow_right₀ hw1 (by omega))
    · exact ⟨P1.map σ, Q1.map σ,
        natDegree_map_le.trans (natDegree_le_three_of_degree_lt_four hP1),
        natDegree_map_le.trans (natDegree_le_three_of_degree_lt_four hQ1),
        fun j => (hjp1 pr j).trans (pow_le_pow_right₀ hw1 (by omega)),
        fun j => (hjq1 pr j).trans (pow_le_pow_right₀ hw1 (by omega)),
        map_bezout_identity σ hb1 hXY1_1 hXY1_2 hR1_eq⟩
    · exact ⟨P2.map σ, Q2.map σ,
        natDegree_map_le.trans (natDegree_le_three_of_degree_lt_four hP2),
        natDegree_map_le.trans (natDegree_le_three_of_degree_lt_four hQ2),
        fun j => (hjp2 pr j).trans (pow_le_pow_right₀ hw1 (by omega)),
        fun j => (hjq2 pr j).trans (pow_le_pow_right₀ hw1 (by omega)),
        map_bezout_identity σ hb2 hXY2_1 hXY2_2 hR2_eq⟩
  obtain ⟨kx, hkx⟩ := perSlot .x
  obtain ⟨ky, hky⟩ := perSlot .y
  obtain ⟨kz, hkz⟩ := perSlot .z
  let k_bez : ℕ := 1 + kx + ky + kz
  refine ⟨k_bez, by dsimp [k_bez]; omega, fun α p0 hval => ?_⟩
  let pr : Param := (α, p0)
  let cd : ChartData := ⟨F, A, α, p0⟩
  have hw1 : 1 ≤ (cd.sizeNat : ℝ) := by exact_mod_cast (one_le_two.trans cd.two_le_sizeNat)
  have hslot_all : ChartBezout cd (cd.sizeNat : ℝ) k_bez := by
    rcases hi : cd.i0 with _ | _ | _
    · exact ChartBezout.mono hw1 (by dsimp [k_bez]; omega) (hkx pr hi)
    · exact ChartBezout.mono hw1 (by dsimp [k_bez]; omega) (hky pr hi)
    · exact ChartBezout.mono hw1 (by dsimp [k_bez]; omega) (hkz pr hi)
  obtain ⟨hr1, hr2, ⟨p1, q1, hp1, hq1, hp1c, hq1c, hb1⟩,
    ⟨p2, q2, hp2, hq2, hp2c, hq2c, hb2⟩⟩ := hslot_all
  have hresTot_le : (cd.resTot : ℝ) ≤ (cd.sizeNat : ℝ) ^ (2 * k_bez) := by
    rw [cd.resTot_eq, Nat.cast_mul]
    have ha1 : (cd.res1.natAbs : ℝ) = |(cd.res1 : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have ha2 : (cd.res2.natAbs : ℝ) = |(cd.res2 : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [ha1, ha2, two_mul, pow_add]
    exact mul_le_mul hr1 hr2 (abs_nonneg _) (by positivity)
  refine ⟨hresTot_le, ?_, ?_⟩
  · intro s t hcop
    have hev1 := hom_bezout_eval cd.xPoly_natDegree_le cd.yPoly_natDegree_le hp1 hq1 hb1 s t
    rw [cd.hom_xPoly_int, cd.hom_yPoly_int] at hev1
    have hev2 := hom_bezout_eval cd.xSwapPoly_natDegree_le cd.ySwapPoly_natDegree_le hp2 hq2 hb2 t s
    rw [cd.hom_xSwapPoly_int, cd.hom_ySwapPoly_int] at hev2
    let g0 : ℕ := Int.gcd (cd.xOrigR s t) (cd.yOrigR s t)
    have hgx : (g0 : ℤ) ∣ cd.xOrigR s t := Int.gcd_dvd_left _ _
    have hgy : (g0 : ℤ) ∣ cd.yOrigR s t := Int.gcd_dvd_right _ _
    have hd1 : (g0 : ℤ) ∣ cd.res1 * s ^ 7 := by
      rw [← hev1]
      exact dvd_add (dvd_mul_of_dvd_left hgx _) (dvd_mul_of_dvd_left hgy _)
    have hd2 : (g0 : ℤ) ∣ cd.res2 * t ^ 7 := by
      rw [← hev2]
      exact dvd_add (dvd_mul_of_dvd_left hgx _) (dvd_mul_of_dvd_left hgy _)
    obtain ⟨u_b, v_b, huv⟩ := hcop.pow (m := 7) (n := 7)
    have hd_prod : (g0 : ℤ) ∣ cd.res1 * cd.res2 := by
      have hcomb : cd.res1 * cd.res2 =
          (cd.res1 * s ^ 7) * (cd.res2 * u_b) + (cd.res2 * t ^ 7) * (cd.res1 * v_b) := by
        linear_combination (cd.res1 * cd.res2) * huv.symm
      rw [hcomb]
      exact dvd_add (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_left hd2 _)
    have hnat : g0 ∣ (cd.res1 * cd.res2).natAbs := Int.natCast_dvd.mp hd_prod
    rw [cd.resTot_eq]
    rwa [Int.natAbs_mul] at hnat
  · intro u g0 hg0_le hux huy
    have hg0_r : (g0 : ℝ) ≤ (cd.sizeNat : ℝ) ^ (2 * k_bez) :=
      (Nat.cast_le.mpr hg0_le).trans hresTot_le
    have hpow_comb : (cd.sizeNat : ℝ) ^ (2 * k_bez) * (cd.sizeNat : ℝ) ^ k_bez =
        (cd.sizeNat : ℝ) ^ (3 * k_bez) := by
      rw [← pow_add]; congr 1; omega
    rcases le_total |u.2| |u.1| with hle | hle
    · rcases le_or_gt |u.1| 1 with hu1 | hu1
      · have h1le : (1 : ℝ) ≤ 8 * (cd.sizeNat : ℝ) ^ (3 * k_bez) := by
          have : (1 : ℝ) ≤ (cd.sizeNat : ℝ) ^ (3 * k_bez) := one_le_pow₀ hw1
          linarith
        exact ⟨hu1.trans h1le, (hle.trans hu1).trans h1le⟩
      · have hx_ne : u.1 ≠ 0 := fun h0 => by simp [h0] at hu1; linarith
        have hpos : 0 < |u.1| := zero_lt_one.trans hu1
        let τ : ℝ := u.2 / u.1
        have hτ : |τ| ≤ 1 := by dsimp [τ]; rw [abs_div, div_le_one hpos]; exact hle
        have hevX : |eval τ (cd.xPoly.map (Int.castRingHom ℝ))| ≤ (g0 : ℝ) / |u.1| ^ 4 := by
          have hh := cd.hom_xPoly_real u.1 u.2
          rw [SphericalPoints.hom_chart (natDegree_map_le.trans cd.xPoly_natDegree_le) hx_ne] at hh
          have habs := congrArg abs hh
          rw [abs_mul, abs_pow] at habs
          rw [le_div_iff₀' (pow_pos hpos 4), habs]
          exact hux
        have hevY : |eval τ (cd.yPoly.map (Int.castRingHom ℝ))| ≤ (g0 : ℝ) / |u.1| ^ 4 := by
          have hh := cd.hom_yPoly_real u.1 u.2
          rw [SphericalPoints.hom_chart (natDegree_map_le.trans cd.yPoly_natDegree_le) hx_ne] at hh
          have habs := congrArg abs hh
          rw [abs_mul, abs_pow] at habs
          rw [le_div_iff₀' (pow_pos hpos 4), habs]
          exact huy
        have hres1_ge1 : (1 : ℝ) ≤ |(cd.res1 : ℝ)| := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]
          exact_mod_cast Int.natAbs_pos.mpr (cd.res1_ne_zero hval)
        have hE := congrArg (fun P : ℤ[X] => eval τ (P.map (Int.castRingHom ℝ))) hb1
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
          eval_add, eval_mul, eval_C] at hE
        change eval τ (cd.xPoly.map (Int.castRingHom ℝ)) * eval τ (p1.map (Int.castRingHom ℝ)) +
          eval τ (cd.yPoly.map (Int.castRingHom ℝ)) * eval τ (q1.map (Int.castRingHom ℝ)) =
          (cd.res1 : ℝ) at hE
        have hp_bd := SphericalPoints.poly_bound hp1 hp1c hτ
        have hq_bd := SphericalPoints.poly_bound hq1 hq1c hτ
        have h1_le : (1 : ℝ) ≤ 8 * (cd.sizeNat : ℝ) ^ (3 * k_bez) / |u.1| ^ 4 := by
          calc (1 : ℝ)
            _ ≤ |(cd.res1 : ℝ)| := hres1_ge1
            _ = |eval τ (cd.xPoly.map (Int.castRingHom ℝ)) * eval τ (p1.map (Int.castRingHom ℝ)) +
                  eval τ (cd.yPoly.map (Int.castRingHom ℝ)) * eval τ (q1.map (Int.castRingHom ℝ))| := by
                rw [hE]
            _ ≤ |eval τ (cd.xPoly.map (Int.castRingHom ℝ))| * |eval τ (p1.map (Int.castRingHom ℝ))| +
                  |eval τ (cd.yPoly.map (Int.castRingHom ℝ))| * |eval τ (q1.map (Int.castRingHom ℝ))| := by
                simpa [abs_mul] using abs_add_le
                  (eval τ (cd.xPoly.map (Int.castRingHom ℝ)) * eval τ (p1.map (Int.castRingHom ℝ)))
                  (eval τ (cd.yPoly.map (Int.castRingHom ℝ)) * eval τ (q1.map (Int.castRingHom ℝ)))
            _ ≤ ((g0 : ℝ) / |u.1| ^ 4) * ((3 + 1 : ℝ) * (cd.sizeNat : ℝ) ^ k_bez) +
                  ((g0 : ℝ) / |u.1| ^ 4) * ((3 + 1 : ℝ) * (cd.sizeNat : ℝ) ^ k_bez) :=
                add_le_add
                  (mul_le_mul hevX hp_bd (abs_nonneg _) (by positivity))
                  (mul_le_mul hevY hq_bd (abs_nonneg _) (by positivity))
            _ = 8 * ((g0 : ℝ) * (cd.sizeNat : ℝ) ^ k_bez) / |u.1| ^ 4 := by ring
            _ ≤ 8 * ((cd.sizeNat : ℝ) ^ (2 * k_bez) * (cd.sizeNat : ℝ) ^ k_bez) / |u.1| ^ 4 := by
                gcongr
            _ = 8 * (cd.sizeNat : ℝ) ^ (3 * k_bez) / |u.1| ^ 4 := by rw [hpow_comb]
        have hu4 : |u.1| ^ 4 ≤ 8 * (cd.sizeNat : ℝ) ^ (3 * k_bez) := by
          rwa [le_div_iff₀ (pow_pos hpos 4), one_mul] at h1_le
        have hu1_le4 : |u.1| ≤ |u.1| ^ 4 := by
          simpa using pow_le_pow_right₀ hu1.le (by decide : 1 ≤ 4)
        exact ⟨hu1_le4.trans hu4, hle.trans (hu1_le4.trans hu4)⟩
    · rcases le_or_gt |u.2| 1 with hu2 | hu2
      · have h1le : (1 : ℝ) ≤ 8 * (cd.sizeNat : ℝ) ^ (3 * k_bez) := by
          have : (1 : ℝ) ≤ (cd.sizeNat : ℝ) ^ (3 * k_bez) := one_le_pow₀ hw1
          linarith
        exact ⟨(hle.trans hu2).trans h1le, hu2.trans h1le⟩
      · have hy_ne : u.2 ≠ 0 := fun h0 => by simp [h0] at hu2; linarith
        have hpos : 0 < |u.2| := zero_lt_one.trans hu2
        let τ : ℝ := u.1 / u.2
        have hτ : |τ| ≤ 1 := by dsimp [τ]; rw [abs_div, div_le_one hpos]; exact hle
        have hevX : |eval τ (cd.xSwapPoly.map (Int.castRingHom ℝ))| ≤ (g0 : ℝ) / |u.2| ^ 4 := by
          have hh := cd.hom_xSwapPoly_real u.1 u.2
          rw [SphericalPoints.hom_chart (natDegree_map_le.trans cd.xSwapPoly_natDegree_le) hy_ne] at hh
          have habs := congrArg abs hh
          rw [abs_mul, abs_pow] at habs
          rw [le_div_iff₀' (pow_pos hpos 4), habs]
          exact hux
        have hevY : |eval τ (cd.ySwapPoly.map (Int.castRingHom ℝ))| ≤ (g0 : ℝ) / |u.2| ^ 4 := by
          have hh := cd.hom_ySwapPoly_real u.1 u.2
          rw [SphericalPoints.hom_chart (natDegree_map_le.trans cd.ySwapPoly_natDegree_le) hy_ne] at hh
          have habs := congrArg abs hh
          rw [abs_mul, abs_pow] at habs
          rw [le_div_iff₀' (pow_pos hpos 4), habs]
          exact huy
        have hres2_ge1 : (1 : ℝ) ≤ |(cd.res2 : ℝ)| := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]
          exact_mod_cast Int.natAbs_pos.mpr (cd.res2_ne_zero hval)
        have hE := congrArg (fun P : ℤ[X] => eval τ (P.map (Int.castRingHom ℝ))) hb2
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
          eval_add, eval_mul, eval_C] at hE
        change eval τ (cd.xSwapPoly.map (Int.castRingHom ℝ)) * eval τ (p2.map (Int.castRingHom ℝ)) +
          eval τ (cd.ySwapPoly.map (Int.castRingHom ℝ)) * eval τ (q2.map (Int.castRingHom ℝ)) =
          (cd.res2 : ℝ) at hE
        have hp_bd := SphericalPoints.poly_bound hp2 hp2c hτ
        have hq_bd := SphericalPoints.poly_bound hq2 hq2c hτ
        have h1_le : (1 : ℝ) ≤ 8 * (cd.sizeNat : ℝ) ^ (3 * k_bez) / |u.2| ^ 4 := by
          calc (1 : ℝ)
            _ ≤ |(cd.res2 : ℝ)| := hres2_ge1
            _ = |eval τ (cd.xSwapPoly.map (Int.castRingHom ℝ)) * eval τ (p2.map (Int.castRingHom ℝ)) +
                  eval τ (cd.ySwapPoly.map (Int.castRingHom ℝ)) * eval τ (q2.map (Int.castRingHom ℝ))| := by
                rw [hE]
            _ ≤ |eval τ (cd.xSwapPoly.map (Int.castRingHom ℝ))| * |eval τ (p2.map (Int.castRingHom ℝ))| +
                  |eval τ (cd.ySwapPoly.map (Int.castRingHom ℝ))| * |eval τ (q2.map (Int.castRingHom ℝ))| := by
                simpa [abs_mul] using abs_add_le
                  (eval τ (cd.xSwapPoly.map (Int.castRingHom ℝ)) * eval τ (p2.map (Int.castRingHom ℝ)))
                  (eval τ (cd.ySwapPoly.map (Int.castRingHom ℝ)) * eval τ (q2.map (Int.castRingHom ℝ)))
            _ ≤ ((g0 : ℝ) / |u.2| ^ 4) * ((3 + 1 : ℝ) * (cd.sizeNat : ℝ) ^ k_bez) +
                  ((g0 : ℝ) / |u.2| ^ 4) * ((3 + 1 : ℝ) * (cd.sizeNat : ℝ) ^ k_bez) :=
                add_le_add
                  (mul_le_mul hevX hp_bd (abs_nonneg _) (by positivity))
                  (mul_le_mul hevY hq_bd (abs_nonneg _) (by positivity))
            _ = 8 * ((g0 : ℝ) * (cd.sizeNat : ℝ) ^ k_bez) / |u.2| ^ 4 := by ring
            _ ≤ 8 * ((cd.sizeNat : ℝ) ^ (2 * k_bez) * (cd.sizeNat : ℝ) ^ k_bez) / |u.2| ^ 4 := by
                gcongr
            _ = 8 * (cd.sizeNat : ℝ) ^ (3 * k_bez) / |u.2| ^ 4 := by rw [hpow_comb]
        have hu4 : |u.2| ^ 4 ≤ 8 * (cd.sizeNat : ℝ) ^ (3 * k_bez) := by
          rwa [le_div_iff₀ (pow_pos hpos 4), one_mul] at h1_le
        have hu2_le4 : |u.2| ≤ |u.2| ^ 4 := by
          simpa using pow_le_pow_right₀ hu2.le (by decide : 1 ≤ 4)
        exact ⟨hle.trans (hu2_le4.trans hu4), hu2_le4.trans hu4⟩
/-! ## Planar region `SphericalPoints.Region` (`Cuts 28`) for a quartic chart -/

namespace ChartData

def testReal (cd : ChartData) (g0 : ℕ) (u : ℝ × ℝ) : Prop :=
  0 < cd.F.evalPoly2 (cd.xOrigR u.1 u.2) (cd.yOrigR u.1 u.2) ∧
    |cd.xOrigR u.1 u.2| ≤ (g0 : ℝ) ∧ |cd.yOrigR u.1 u.2| ≤ (g0 : ℝ)

lemma testReal_zero_out (cd : ChartData) (g0 : ℕ) : ¬ cd.testReal g0 0 := by
  intro h
  have hx0 : cd.xOrigR (0 : ℝ) 0 = 0 := by
    have := cd.xOrigR_smul (0 : ℝ) 0 0; simpa using this
  have hy0 : cd.yOrigR (0 : ℝ) 0 = 0 := by
    have := cd.yOrigR_smul (0 : ℝ) 0 0; simpa using this
  have hf0 : cd.F.evalPoly2 (0 : ℝ) 0 = 0 := by
    dsimp [BinaryCubic.evalPoly2]; ring
  have hpos := h.1
  change 0 < cd.F.evalPoly2 (cd.xOrigR (0 : ℝ) 0) (cd.yOrigR (0 : ℝ) 0) at hpos
  rw [hx0, hy0, hf0] at hpos
  exact lt_irrefl _ hpos

private lemma evalPoly2_natDegree_le12 {X_p Y_p : ℝ[X]}
    (hX : X_p.natDegree ≤ 4) (hY : Y_p.natDegree ≤ 4) (F : BinaryCubic) :
    (F.evalPoly2 X_p Y_p).natDegree ≤ 12 := by
  dsimp [BinaryCubic.evalPoly2]
  exact deg_add (deg_add (deg_add
    (deg_mul (deg_intCast F.c3) (deg_pow 3 hX))
    (deg_mul (deg_mul (deg_intCast F.c2) (deg_pow 2 hX)) hY))
    (deg_mul (deg_mul (deg_intCast F.c1) hX) (deg_pow 2 hY)))
    (deg_mul (deg_intCast F.c0) (deg_pow 3 hY))

private lemma cuts_abs_le4 {P : ℝ[X]} (hP : P.natDegree ≤ 4) (c : ℝ) :
    SphericalPoints.Cuts 8 (fun t : ℝ => |P.eval t| ≤ c) := by
  have h1 : (C c - P).natDegree ≤ 4 := deg_sub ((natDegree_C c).le.trans (Nat.zero_le 4)) hP
  have h2 : (C c + P).natDegree ≤ 4 := deg_add ((natDegree_C c).le.trans (Nat.zero_le 4)) hP
  have hc1 := SphericalPoints.Cuts.sign (C c - P) h1 (fun w => 0 ≤ w) (fun _ hw => hw)
    (fun _ hw => hw.le)
  have hc2 := SphericalPoints.Cuts.sign (C c + P) h2 (fun w => 0 ≤ w) (fun _ hw => hw)
    (fun _ hw => hw.le)
  refine (hc1.and hc2).congr fun t => ?_
  simp only [eval_sub, eval_add, eval_C]
  rw [abs_le]
  exact ⟨fun ⟨ha, hb⟩ => ⟨by linarith, by linarith⟩,
    fun ⟨ha, hb⟩ => ⟨by linarith, by linarith⟩⟩

lemma cuts_testReal_horiz (cd : ChartData) (g0 : ℕ) (y0 : ℝ) :
    SphericalPoints.Cuts 28 (fun x : ℝ => cd.testReal g0 (x, y0)) := by
  let Xp : ℝ[X] := cd.xOrigR Polynomial.X (C y0)
  let Yp : ℝ[X] := cd.yOrigR Polynomial.X (C y0)
  let Fp : ℝ[X] := cd.F.evalPoly2 Xp Yp
  have hdeg := chartXY_natDegree_le cd.F' cd.A cd.i0
    (vec3IntCast ℝ[X] cd.α) (vec3IntCast ℝ[X] cd.p0) Polynomial.X (C y0)
    (deg_intCast cd.α.x) (deg_intCast cd.α.y) (deg_intCast cd.α.z)
    (deg_intCast cd.p0.x) (deg_intCast cd.p0.y) (deg_intCast cd.p0.z)
    natDegree_X_le ((natDegree_C y0).le.trans (Nat.zero_le 1))
  have hX : Xp.natDegree ≤ 4 := hdeg.1
  have hY : Yp.natDegree ≤ 4 := hdeg.2
  have hF : Fp.natDegree ≤ 12 := evalPoly2_natDegree_le12 hX hY cd.F
  have hcF := SphericalPoints.Cuts.sign Fp hF (fun w => 0 < w) (fun _ hw => hw.le) (fun _ hw => hw)
  have hcX := cuts_abs_le4 hX (g0 : ℝ)
  have hcY := cuts_abs_le4 hY (g0 : ℝ)
  have htot : 12 + 8 + 8 = 28 := rfl
  rw [← htot]
  refine ((hcF.and hcX).and hcY).congr fun x => ?_
  let φ : ℝ[X] →+* ℝ := eval₂RingHom (RingHom.id ℝ) x
  have heX : Xp.eval x = cd.xOrigR x y0 := by
    change φ Xp = _
    rw [cd.map_xOrigR φ Polynomial.X (C y0)]
    simp [φ]
  have heY : Yp.eval x = cd.yOrigR x y0 := by
    change φ Yp = _
    rw [cd.map_yOrigR φ Polynomial.X (C y0)]
    simp [φ]
  have heF : Fp.eval x = cd.F.evalPoly2 (cd.xOrigR x y0) (cd.yOrigR x y0) := by
    change φ Fp = _
    rw [cd.F.map_evalPoly2 φ Xp Yp]
    exact congrArg₂ cd.F.evalPoly2 heX heY
  dsimp [testReal]
  rw [heF, heX, heY, and_assoc]

lemma cuts_testReal_vert (cd : ChartData) (g0 : ℕ) (x0 : ℝ) :
    SphericalPoints.Cuts 28 (fun y : ℝ => cd.testReal g0 (x0, y)) := by
  let Xp : ℝ[X] := cd.xOrigR (C x0) Polynomial.X
  let Yp : ℝ[X] := cd.yOrigR (C x0) Polynomial.X
  let Fp : ℝ[X] := cd.F.evalPoly2 Xp Yp
  have hdeg := chartXY_natDegree_le cd.F' cd.A cd.i0
    (vec3IntCast ℝ[X] cd.α) (vec3IntCast ℝ[X] cd.p0) (C x0) Polynomial.X
    (deg_intCast cd.α.x) (deg_intCast cd.α.y) (deg_intCast cd.α.z)
    (deg_intCast cd.p0.x) (deg_intCast cd.p0.y) (deg_intCast cd.p0.z)
    ((natDegree_C x0).le.trans (Nat.zero_le 1)) natDegree_X_le
  have hX : Xp.natDegree ≤ 4 := hdeg.1
  have hY : Yp.natDegree ≤ 4 := hdeg.2
  have hF : Fp.natDegree ≤ 12 := evalPoly2_natDegree_le12 hX hY cd.F
  have hcF := SphericalPoints.Cuts.sign Fp hF (fun w => 0 < w) (fun _ hw => hw.le) (fun _ hw => hw)
  have hcX := cuts_abs_le4 hX (g0 : ℝ)
  have hcY := cuts_abs_le4 hY (g0 : ℝ)
  have htot : 12 + 8 + 8 = 28 := rfl
  rw [← htot]
  refine ((hcF.and hcX).and hcY).congr fun y => ?_
  let φ : ℝ[X] →+* ℝ := eval₂RingHom (RingHom.id ℝ) y
  have heX : Xp.eval y = cd.xOrigR x0 y := by
    change φ Xp = _
    rw [cd.map_xOrigR φ (C x0) Polynomial.X]
    simp [φ]
  have heY : Yp.eval y = cd.yOrigR x0 y := by
    change φ Yp = _
    rw [cd.map_yOrigR φ (C x0) Polynomial.X]
    simp [φ]
  have heF : Fp.eval y = cd.F.evalPoly2 (cd.xOrigR x0 y) (cd.yOrigR x0 y) := by
    change φ Fp = _
    rw [cd.F.map_evalPoly2 φ Xp Yp]
    exact congrArg₂ cd.F.evalPoly2 heX heY
  dsimp [testReal]
  rw [heF, heX, heY, and_assoc]

/-- `SphericalPoints.Region` associated to a quartic chart `cd` and divisor `g₀`. -/
def chartRegion (cd : ChartData) (R_dom : ℝ) (hR : 1 ≤ R_dom) (g0 : ℕ)
    (hinside : ∀ u : ℝ × ℝ, |cd.xOrigR u.1 u.2| ≤ (g0 : ℝ) →
      |cd.yOrigR u.1 u.2| ≤ (g0 : ℝ) → |u.1| ≤ R_dom ∧ |u.2| ≤ R_dom) :
    SphericalPoints.Region where
  R := R_dom
  ge := hR
  d := 28
  test := cd.testReal g0
  zero_out := cd.testReal_zero_out g0
  inside u h := hinside u h.2.1 h.2.2
  horizontal := cd.cuts_testReal_horiz g0
  vertical := cd.cuts_testReal_vert g0

lemma testReal_scaleDown_iff (cd : ChartData) (g0 : ℕ) {B : ℝ} (hB : 0 < B) (u : ℤ × ℤ) :
    cd.testReal g0 (SphericalPoints.scaleDown u (B ^ (1 / 4 : ℝ))) ↔
      0 < cd.F.eval (cd.xOrigR u.1 u.2, cd.yOrigR u.1 u.2) ∧
        |((cd.xOrigR u.1 u.2 : ℤ) : ℝ)| ≤ (g0 : ℝ) * B ∧
        |((cd.yOrigR u.1 u.2 : ℤ) : ℝ)| ≤ (g0 : ℝ) * B := by
  let X0 : ℝ := B ^ (1 / 4 : ℝ)
  have hX0 : 0 < X0 := Real.rpow_pos_of_pos hB _
  have hX4 : X0 ^ 4 = B := by
    dsimp [X0]
    rw [← Real.rpow_mul_natCast hB.le, show ((1 : ℝ) / 4) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hs1 : (u.1 : ℝ) / X0 = X0⁻¹ * (u.1 : ℝ) := by ring
  have hs2 : (u.2 : ℝ) / X0 = X0⁻¹ * (u.2 : ℝ) := by ring
  let xZ : ℤ := cd.xOrigR u.1 u.2
  let yZ : ℤ := cd.yOrigR u.1 u.2
  have hx_cast : cd.xOrigR (u.1 : ℝ) (u.2 : ℝ) = (xZ : ℝ) := by
    have hm := (cd.map_xOrigR (Int.castRingHom ℝ) u.1 u.2).symm
    simpa [xZ] using hm
  have hy_cast : cd.yOrigR (u.1 : ℝ) (u.2 : ℝ) = (yZ : ℝ) := by
    have hm := (cd.map_yOrigR (Int.castRingHom ℝ) u.1 u.2).symm
    simpa [yZ] using hm
  have hf_cast : cd.F.evalPoly2 (xZ : ℝ) (yZ : ℝ) = (cd.F.eval (xZ, yZ) : ℝ) := by
    have hm := (cd.F.map_evalPoly2 (Int.castRingHom ℝ) xZ yZ).symm
    rw [cd.F.evalPoly2_int] at hm
    simpa using hm
  have hx_eq : cd.xOrigR ((u.1 : ℝ) / X0) ((u.2 : ℝ) / X0) = B⁻¹ * (xZ : ℝ) := by
    rw [hs1, hs2, cd.xOrigR_smul, inv_pow, hX4, hx_cast]
  have hy_eq : cd.yOrigR ((u.1 : ℝ) / X0) ((u.2 : ℝ) / X0) = B⁻¹ * (yZ : ℝ) := by
    rw [hs1, hs2, cd.yOrigR_smul, inv_pow, hX4, hy_cast]
  have hf_eq : cd.F.evalPoly2 (B⁻¹ * (xZ : ℝ)) (B⁻¹ * (yZ : ℝ)) =
      (B⁻¹) ^ 3 * (cd.F.eval (xZ, yZ) : ℝ) := by
    rw [cd.F.evalPoly2_smul, hf_cast]
  dsimp [testReal, SphericalPoints.scaleDown]
  change (0 < cd.F.evalPoly2 (cd.xOrigR ((u.1 : ℝ) / X0) ((u.2 : ℝ) / X0))
        (cd.yOrigR ((u.1 : ℝ) / X0) ((u.2 : ℝ) / X0)) ∧
      |cd.xOrigR ((u.1 : ℝ) / X0) ((u.2 : ℝ) / X0)| ≤ (g0 : ℝ) ∧
      |cd.yOrigR ((u.1 : ℝ) / X0) ((u.2 : ℝ) / X0)| ≤ (g0 : ℝ)) ↔
    0 < cd.F.eval (xZ, yZ) ∧ |(xZ : ℝ)| ≤ (g0 : ℝ) * B ∧ |(yZ : ℝ)| ≤ (g0 : ℝ) * B
  rw [hx_eq, hy_eq, hf_eq]
  have hBinv_pos : 0 < B⁻¹ := inv_pos.mpr hB
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [mul_pos_iff_of_pos_left (pow_pos hBinv_pos 3), Int.cast_pos]
  · rw [abs_mul, abs_of_pos hBinv_pos, inv_mul_le_iff₀' hB]
  · rw [abs_mul, abs_of_pos hBinv_pos, inv_mul_le_iff₀' hB]

lemma mem_primitive_chartRegion_iff (cd : ChartData) (R_dom : ℝ) (hR : 1 ≤ R_dom) (g0 : ℕ)
    (hinside : ∀ u : ℝ × ℝ, |cd.xOrigR u.1 u.2| ≤ (g0 : ℝ) →
      |cd.yOrigR u.1 u.2| ≤ (g0 : ℝ) → |u.1| ≤ R_dom ∧ |u.2| ≤ R_dom)
    {M : ℕ} (z : ZMod M × ZMod M) {B : ℝ} (hB : 0 < B) (u : ℤ × ℤ) :
    u ∈ (cd.chartRegion R_dom hR g0 hinside).primitive z (B ^ (1 / 4 : ℝ)) ↔
      IsCoprime u.1 u.2 ∧ SphericalPoints.liftVec (ZMod M) u = z ∧
        0 < cd.F.eval (cd.xOrigR u.1 u.2, cd.yOrigR u.1 u.2) ∧
        |((cd.xOrigR u.1 u.2 : ℤ) : ℝ)| ≤ (g0 : ℝ) * B ∧
        |((cd.yOrigR u.1 u.2 : ℤ) : ℝ)| ≤ (g0 : ℝ) * B := by
  let S := cd.chartRegion R_dom hR g0 hinside
  have hX : 0 < B ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hB _
  rw [SphericalPoints.Region.primitive, mem_filter, S.mem_cell hX]
  change (SphericalPoints.liftVec (ZMod M) u = z ∧
      cd.testReal g0 (SphericalPoints.scaleDown u (B ^ (1 / 4 : ℝ)))) ∧ IsCoprime u.1 u.2 ↔ _
  rw [cd.testReal_scaleDown_iff g0 hB u]
  tauto

lemma chartRegion_area_pos (cd : ChartData) (R_dom : ℝ) (hR : 1 ≤ R_dom) {g0 : ℕ} (hg0 : 1 ≤ g0)
    (hinside : ∀ u : ℝ × ℝ, |cd.xOrigR u.1 u.2| ≤ (g0 : ℝ) →
      |cd.yOrigR u.1 u.2| ≤ (g0 : ℝ) → |u.1| ≤ R_dom ∧ |u.2| ≤ R_dom)
    {u0 : ℤ × ℤ} {B0 : ℝ} (hB0 : 0 < B0)
    (hf_pos : 0 < cd.F.eval (cd.xOrigR u0.1 u0.2, cd.yOrigR u0.1 u0.2))
    (hx_le : |((cd.xOrigR u0.1 u0.2 : ℤ) : ℝ)| ≤ (g0 : ℝ) * B0)
    (hy_le : |((cd.yOrigR u0.1 u0.2 : ℤ) : ℝ)| ≤ (g0 : ℝ) * B0) :
    0 < (cd.chartRegion R_dom hR g0 hinside).area := by
  let B1 : ℝ := 2 * B0
  have hB1 : 0 < B1 := by positivity
  let X1 : ℝ := B1 ^ (1 / 4 : ℝ)
  have hX1 : 0 < X1 := Real.rpow_pos_of_pos hB1 _
  have hX1_4 : X1 ^ 4 = B1 := by
    dsimp [X1]
    rw [← Real.rpow_mul_natCast hB1.le, show ((1 : ℝ) / 4) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
  let v0 : ℝ × ℝ := SphericalPoints.scaleDown u0 X1
  apply (cd.chartRegion R_dom hR g0 hinside).area_pos (u := v0)
  have hcontX : Continuous (fun v : ℝ × ℝ => cd.xOrigR v.1 v.2) := cd.continuous_xOrigR_real
  have hcontY : Continuous (fun v : ℝ × ℝ => cd.yOrigR v.1 v.2) := cd.continuous_yOrigR_real
  have hcontF : Continuous (fun v : ℝ × ℝ => cd.F.evalPoly2 (cd.xOrigR v.1 v.2) (cd.yOrigR v.1 v.2)) := by
    dsimp [BinaryCubic.evalPoly2]
    fun_prop
  have hs1 : (u0.1 : ℝ) / X1 = X1⁻¹ * (u0.1 : ℝ) := by ring
  have hs2 : (u0.2 : ℝ) / X1 = X1⁻¹ * (u0.2 : ℝ) := by ring
  let xZ : ℤ := cd.xOrigR u0.1 u0.2
  let yZ : ℤ := cd.yOrigR u0.1 u0.2
  have hx_cast : cd.xOrigR (u0.1 : ℝ) (u0.2 : ℝ) = (xZ : ℝ) := by
    have hm := (cd.map_xOrigR (Int.castRingHom ℝ) u0.1 u0.2).symm
    simpa [xZ] using hm
  have hy_cast : cd.yOrigR (u0.1 : ℝ) (u0.2 : ℝ) = (yZ : ℝ) := by
    have hm := (cd.map_yOrigR (Int.castRingHom ℝ) u0.1 u0.2).symm
    simpa [yZ] using hm
  have hf_cast : cd.F.evalPoly2 (xZ : ℝ) (yZ : ℝ) = (cd.F.eval (xZ, yZ) : ℝ) := by
    have hm := (cd.F.map_evalPoly2 (Int.castRingHom ℝ) xZ yZ).symm
    rw [cd.F.evalPoly2_int] at hm
    simpa using hm
  have hxv0 : cd.xOrigR v0.1 v0.2 = B1⁻¹ * (xZ : ℝ) := by
    dsimp [v0, SphericalPoints.scaleDown]
    rw [hs1, hs2, cd.xOrigR_smul, inv_pow, hX1_4, hx_cast]
  have hyv0 : cd.yOrigR v0.1 v0.2 = B1⁻¹ * (yZ : ℝ) := by
    dsimp [v0, SphericalPoints.scaleDown]
    rw [hs1, hs2, cd.yOrigR_smul, inv_pow, hX1_4, hy_cast]
  have hfv0 : 0 < cd.F.evalPoly2 (cd.xOrigR v0.1 v0.2) (cd.yOrigR v0.1 v0.2) := by
    rw [hxv0, hyv0, cd.F.evalPoly2_smul, hf_cast]
    have h1 : 0 < (B1⁻¹) ^ 3 := pow_pos (inv_pos.mpr hB1) 3
    have h2 : (0 : ℝ) < (cd.F.eval (xZ, yZ) : ℝ) := Int.cast_pos.mpr hf_pos
    exact mul_pos h1 h2
  have hg0_pos : (0 : ℝ) < (g0 : ℝ) := Nat.cast_pos.mpr hg0
  have hxv0_lt : |cd.xOrigR v0.1 v0.2| < (g0 : ℝ) := by
    rw [hxv0, abs_mul, abs_of_pos (inv_pos.mpr hB1)]
    calc B1⁻¹ * |(xZ : ℝ)|
      _ ≤ B1⁻¹ * ((g0 : ℝ) * B0) := mul_le_mul_of_nonneg_left hx_le (inv_pos.mpr hB1).le
      _ = (g0 : ℝ) / 2 := by dsimp [B1]; field_simp [hB0.ne']
      _ < (g0 : ℝ) := by linarith
  have hyv0_lt : |cd.yOrigR v0.1 v0.2| < (g0 : ℝ) := by
    rw [hyv0, abs_mul, abs_of_pos (inv_pos.mpr hB1)]
    calc B1⁻¹ * |(yZ : ℝ)|
      _ ≤ B1⁻¹ * ((g0 : ℝ) * B0) := mul_le_mul_of_nonneg_left hy_le (inv_pos.mpr hB1).le
      _ = (g0 : ℝ) / 2 := by dsimp [B1]; field_simp [hB0.ne']
      _ < (g0 : ℝ) := by linarith
  have hevF : ∀ᶠ v in 𝓝 v0, 0 < cd.F.evalPoly2 (cd.xOrigR v.1 v.2) (cd.yOrigR v.1 v.2) :=
    hcontF.continuousAt.eventually (lt_mem_nhds hfv0)
  have hevX : ∀ᶠ v in 𝓝 v0, |cd.xOrigR v.1 v.2| < (g0 : ℝ) :=
    hcontX.abs.continuousAt.eventually (gt_mem_nhds hxv0_lt)
  have hevY : ∀ᶠ v in 𝓝 v0, |cd.yOrigR v.1 v.2| < (g0 : ℝ) :=
    hcontY.abs.continuousAt.eventually (gt_mem_nhds hyv0_lt)
  filter_upwards [hevF, hevX, hevY] with v hvF hvX hvY
  exact ⟨hvF, hvX.le, hvY.le⟩

end ChartData

end BinaryCubicCampana
