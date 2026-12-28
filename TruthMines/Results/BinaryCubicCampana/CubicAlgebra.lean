module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.Topology.Order.IntermediateValue
public import TruthMines.Results.BinaryCubicCampana.TernaryConic

/-!
# Integral cubic order `ℤ[T]/(g(T))` in an étale `ℚ`-algebra, conic matrix determinant, and `μ₂(K_g)`

For a binary cubic form `F` with `0 < F.c3` and `F.Separable`, its monic associate
`g = F.cubicSpec` (`T³ + a₂ T² + a₁ T + a₀` with `a₂ = c₂`, `a₁ = c₃ c₁`, `a₀ = c₃² c₀`)
defines the rank-`3` commutative algebra on `Vec3 R` with multiplication `g.mul3`, adjugate
`g.adj3`, norm `g.norm3`, and trace `g.tr3`:
1. The `T²`-vanishing quadratic form `(g.mul3 α (g.mul3 z z)).z` has integer symmetric matrix
   `g.conicMat α : Sym3 ℤ` satisfying `(g.conicMat α).det = -g.norm3 α`.
2. Complex root factorization `g.exists_roots` provides explicit archimedean embeddings into `ℂ`
   together with an inverse-Vandermonde coefficient bound `g.exists_inv_embed_bound`.
3. Trace-integrality and Cramer's rule on `g.traceMat` (`det = g.discr`) bound all `2`-torsion
   elements `e² = (g.discr², 0, 0)` inside an explicit finite set `g.mu2Finset` (`0 < #(g.mu2Finset)`).
-/

@[expose] public section

open Finset Polynomial
open scoped Classical

noncomputable section

namespace BinaryCubicCampana

/-- Monic cubic polynomial specification `T³ + a₂ T² + a₁ T + a₀ ∈ ℤ[T]`. -/
structure CubicSpec where
  a2 : ℤ
  a1 : ℤ
  a0 : ℤ
deriving DecidableEq

namespace BinaryCubic

/-- Monic cubic associate `T³ + c₂ T² + c₃ c₁ T + c₃² c₀` of `F`. -/
def cubicSpec (F : BinaryCubic) : CubicSpec :=
  ⟨F.c2, F.c3 * F.c1, F.c3 ^ 2 * F.c0⟩

end BinaryCubic

namespace CubicSpec

/-- Discriminant of `T³ + a₂ T² + a₁ T + a₀`. -/
def discr (g : CubicSpec) : ℤ :=
  g.a2 ^ 2 * g.a1 ^ 2 - 4 * g.a1 ^ 3 - 4 * g.a2 ^ 3 * g.a0 -
    27 * g.a0 ^ 2 + 18 * g.a2 * g.a1 * g.a0

lemma cubicSpec_discr (F : BinaryCubic) :
    F.cubicSpec.discr = F.c3 ^ 2 * F.discr := by
  dsimp [BinaryCubic.cubicSpec, discr, BinaryCubic.discr]
  ring

lemma cubicSpec_discr_ne {F : BinaryCubic} (hF : F.Separable) (hc : 0 < F.c3) :
    F.cubicSpec.discr ≠ 0 := by
  rw [cubicSpec_discr]
  exact mul_ne_zero (pow_ne_zero 2 hc.ne') hF

/-- Univariate evaluation `t³ + a₂ t² + a₁ t + a₀`. -/
def evalPoly {R : Type*} [CommRing R] (g : CubicSpec) (t : R) : R :=
  t ^ 3 + (g.a2 : R) * t ^ 2 + (g.a1 : R) * t + (g.a0 : R)

/-- Multiplication in `R[T]/(T³ + a₂ T² + a₁ T + a₀)` on `Vec3 R` (`1, T, T²` basis). -/
def mul3 {R : Type*} [CommRing R] (g : CubicSpec) (u v : Vec3 R) : Vec3 R :=
  let a2 : R := g.a2
  let a1 : R := g.a1
  let a0 : R := g.a0
  let t0 := u.x * v.x
  let t1 := u.x * v.y + u.y * v.x
  let t2 := u.x * v.z + u.y * v.y + u.z * v.x
  let t3 := u.y * v.z + u.z * v.y
  let t4 := u.z * v.z
  ⟨t0 - a0 * t3 + a2 * a0 * t4,
   t1 - a1 * t3 + (a2 * a1 - a0) * t4,
   t2 - a2 * t3 + (a2 ^ 2 - a1) * t4⟩

/-- Classical adjugate in `R[T]/(T³ + a₂ T² + a₁ T + a₀)` satisfying `u * adj3 u = (norm3 u, 0, 0)`. -/
def adj3 {R : Type*} [CommRing R] (g : CubicSpec) (u : Vec3 R) : Vec3 R :=
  let a2 : R := g.a2
  let a1 : R := g.a1
  let a0 : R := g.a0
  ⟨u.x ^ 2 - a2 * u.x * u.y + (a2 ^ 2 - 2 * a1) * u.x * u.z + a1 * u.y ^ 2 +
     (a0 - a1 * a2) * u.y * u.z + (a1 ^ 2 - a0 * a2) * u.z ^ 2,
   -u.x * u.y + a2 * u.y ^ 2 - a2 ^ 2 * u.y * u.z + (a1 * a2 - a0) * u.z ^ 2,
   u.y ^ 2 - u.x * u.z - a2 * u.y * u.z + a1 * u.z ^ 2⟩

/-- Algebra norm `N_{K_g / R}(u)` on `Vec3 R`. -/
def norm3 {R : Type*} [CommRing R] (g : CubicSpec) (u : Vec3 R) : R :=
  let a2 : R := g.a2
  let a1 : R := g.a1
  let a0 : R := g.a0
  u.x ^ 3 - a2 * u.x ^ 2 * u.y + (a2 ^ 2 - 2 * a1) * u.x ^ 2 * u.z +
    a1 * u.x * u.y ^ 2 + (3 * a0 - a1 * a2) * u.x * u.y * u.z +
    (a1 ^ 2 - 2 * a0 * a2) * u.x * u.z ^ 2 - a0 * u.y ^ 3 +
    a0 * a2 * u.y ^ 2 * u.z - a0 * a1 * u.y * u.z ^ 2 + a0 ^ 2 * u.z ^ 3

/-- Algebra trace `Tr_{K_g / R}(u)` on `Vec3 R`. -/
def tr3 {R : Type*} [CommRing R] (g : CubicSpec) (u : Vec3 R) : R :=
  3 * u.x - (g.a2 : R) * u.y + ((g.a2 : R) ^ 2 - 2 * (g.a1 : R)) * u.z

lemma mul3_comm {R : Type*} [CommRing R] (g : CubicSpec) (u v : Vec3 R) :
    g.mul3 u v = g.mul3 v u := by
  ext <;> dsimp [mul3] <;> ring

lemma mul3_assoc {R : Type*} [CommRing R] (g : CubicSpec) (u v w : Vec3 R) :
    g.mul3 (g.mul3 u v) w = g.mul3 u (g.mul3 v w) := by
  ext <;> dsimp [mul3] <;> ring

lemma mul3_one_right {R : Type*} [CommRing R] (g : CubicSpec) (u : Vec3 R) :
    g.mul3 u ⟨1, 0, 0⟩ = u := by
  ext <;> dsimp [mul3] <;> ring

lemma mul3_smul_left {R : Type*} [CommRing R] (g : CubicSpec) (c : R) (u v : Vec3 R) :
    g.mul3 (u.smul c) v = (g.mul3 u v).smul c := by
  ext <;> dsimp [mul3, Vec3.smul] <;> ring

lemma mul3_smul_right {R : Type*} [CommRing R] (g : CubicSpec) (c : R) (u v : Vec3 R) :
    g.mul3 u (v.smul c) = (g.mul3 u v).smul c := by
  ext <;> dsimp [mul3, Vec3.smul] <;> ring

lemma mul3_scalar {R : Type*} [CommRing R] (g : CubicSpec) (c : R) (u : Vec3 R) :
    g.mul3 ⟨c, 0, 0⟩ u = u.smul c := by
  ext <;> dsimp [mul3, Vec3.smul] <;> ring

lemma mul3_adj3 {R : Type*} [CommRing R] (g : CubicSpec) (u : Vec3 R) :
    g.mul3 u (g.adj3 u) = ⟨g.norm3 u, 0, 0⟩ := by
  ext <;> dsimp [mul3, adj3, norm3] <;> ring

lemma norm3_mul3 {R : Type*} [CommRing R] (g : CubicSpec) (u v : Vec3 R) :
    g.norm3 (g.mul3 u v) = g.norm3 u * g.norm3 v := by
  dsimp [norm3, mul3]; ring

lemma norm3_smul {R : Type*} [CommRing R] (g : CubicSpec) (c : R) (u : Vec3 R) :
    g.norm3 (u.smul c) = c ^ 3 * g.norm3 u := by
  dsimp [norm3, Vec3.smul]; ring

lemma norm3_scalar {R : Type*} [CommRing R] (g : CubicSpec) (c : R) :
    g.norm3 ⟨c, 0, 0⟩ = c ^ 3 := by
  dsimp [norm3]; ring

lemma norm3_adj3 {R : Type*} [CommRing R] (g : CubicSpec) (u : Vec3 R) :
    g.norm3 (g.adj3 u) = (g.norm3 u) ^ 2 := by
  dsimp [norm3, adj3]; ring

lemma norm3_linear (F : BinaryCubic) (p : ℤ × ℤ) :
    F.cubicSpec.norm3 ⟨F.c3 * p.1, -p.2, 0⟩ = F.c3 ^ 2 * F.eval p := by
  dsimp [BinaryCubic.cubicSpec, norm3, BinaryCubic.eval]
  ring

lemma map_mul3 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : CubicSpec) (u v : Vec3 R) :
    (g.mul3 u v).map φ = g.mul3 (u.map φ) (v.map φ) := by
  ext <;> simp [mul3, Vec3.map]

lemma map_norm3 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : CubicSpec) (u : Vec3 R) :
    φ (g.norm3 u) = g.norm3 (u.map φ) := by
  simp [norm3, Vec3.map, map_ofNat]

/-! ## Symmetric ternary conic matrix of `(α * z²).z = 0` -/

/-- Symmetric `3 × 3` matrix of the quadratic form `z ↦ (g.mul3 α (g.mul3 z z)).z`. -/
def conicMat (g : CubicSpec) (α : Vec3 ℤ) : Sym3 ℤ where
  m00 := α.z
  m01 := α.y - g.a2 * α.z
  m02 := α.x - g.a2 * α.y + (g.a2 ^ 2 - g.a1) * α.z
  m11 := α.x - g.a2 * α.y + (g.a2 ^ 2 - g.a1) * α.z
  m12 := -g.a2 * α.x + (g.a2 ^ 2 - g.a1) * α.y +
           (-g.a2 ^ 3 + 2 * g.a1 * g.a2 - g.a0) * α.z
  m22 := (g.a2 ^ 2 - g.a1) * α.x + (-g.a2 ^ 3 + 2 * g.a1 * g.a2 - g.a0) * α.y +
           (g.a2 ^ 4 - 3 * g.a1 * g.a2 ^ 2 + g.a1 ^ 2 + 2 * g.a0 * g.a2) * α.z

lemma quad_conicMat (g : CubicSpec) (α z : Vec3 ℤ) :
    (g.conicMat α).quad z = (g.mul3 α (g.mul3 z z)).z := by
  dsimp [conicMat, Sym3.quad, mul3]
  ring

lemma det_conicMat (g : CubicSpec) (α : Vec3 ℤ) :
    (g.conicMat α).det = -g.norm3 α := by
  dsimp [conicMat, Sym3.det, norm3]
  ring

/-- Constant depending only on `g` bounding `(g.conicMat α).matL1 ≤ g.conicScale * α.maxAbs`. -/
def conicScale (g : CubicSpec) : ℕ :=
  50 * (1 + g.a2.natAbs + g.a1.natAbs + g.a0.natAbs) ^ 4

lemma matL1_conicMat_le (g : CubicSpec) (α : Vec3 ℤ) :
    (g.conicMat α).matL1 ≤ g.conicScale * α.maxAbs := by
  let S : ℕ := 1 + g.a2.natAbs + g.a1.natAbs + g.a0.natAbs
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have ha2 : g.a2.natAbs ≤ S := by dsimp [S]; omega
  have ha1 : g.a1.natAbs ≤ S := by dsimp [S]; omega
  have ha0 : g.a0.natAbs ≤ S := by dsimp [S]; omega
  let A : ℕ := α.maxAbs
  have hx : α.x.natAbs ≤ A := le_max_left _ _
  have hy : α.y.natAbs ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hz : α.z.natAbs ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hlin3 : ∀ (c1 c2 c3 : ℤ),
      (c1 * α.x + c2 * α.y + c3 * α.z).natAbs ≤
        (c1.natAbs + c2.natAbs + c3.natAbs) * A := fun c1 c2 c3 => by
    calc
      (c1 * α.x + c2 * α.y + c3 * α.z).natAbs
        ≤ (c1 * α.x + c2 * α.y).natAbs + (c3 * α.z).natAbs := Int.natAbs_add_le _ _
      _ ≤ (c1 * α.x).natAbs + (c2 * α.y).natAbs + (c3 * α.z).natAbs :=
          Nat.add_le_add_right (Int.natAbs_add_le _ _) _
      _ = c1.natAbs * α.x.natAbs + c2.natAbs * α.y.natAbs + c3.natAbs * α.z.natAbs := by
          simp [Int.natAbs_mul]
      _ ≤ c1.natAbs * A + c2.natAbs * A + c3.natAbs * A :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy))
            (Nat.mul_le_mul_left _ hz)
      _ = (c1.natAbs + c2.natAbs + c3.natAbs) * A := by ring
  have hS_pows : 1 ≤ S ^ 4 ∧ S ≤ S ^ 4 ∧ S ^ 2 ≤ S ^ 4 ∧ S ^ 3 ≤ S ^ 4 :=
    ⟨one_le_pow₀ hS1, by simpa using Nat.pow_le_pow_right hS1 (by decide : 1 ≤ 4),
     Nat.pow_le_pow_right hS1 (by decide), Nat.pow_le_pow_right hS1 (by decide)⟩
  have ha2_1 : g.a2.natAbs ≤ S ^ 4 := ha2.trans hS_pows.2.1
  have ha1_1 : g.a1.natAbs ≤ S ^ 4 := ha1.trans hS_pows.2.1
  have ha0_1 : g.a0.natAbs ≤ S ^ 4 := ha0.trans hS_pows.2.1
  have ha2_2 : g.a2.natAbs ^ 2 ≤ S ^ 4 := (Nat.pow_le_pow_left ha2 2).trans hS_pows.2.2.1
  have ha1_2 : g.a1.natAbs ^ 2 ≤ S ^ 4 := (Nat.pow_le_pow_left ha1 2).trans hS_pows.2.2.1
  have ha2_3 : g.a2.natAbs ^ 3 ≤ S ^ 4 := (Nat.pow_le_pow_left ha2 3).trans hS_pows.2.2.2
  have ha2_4 : g.a2.natAbs ^ 4 ≤ S ^ 4 := Nat.pow_le_pow_left ha2 4
  have ha1a2 : g.a1.natAbs * g.a2.natAbs ≤ S ^ 4 :=
    (Nat.mul_le_mul ha1 ha2).trans (by rw [← sq]; exact hS_pows.2.2.1)
  have ha0a2 : g.a0.natAbs * g.a2.natAbs ≤ S ^ 4 :=
    (Nat.mul_le_mul ha0 ha2).trans (by rw [← sq]; exact hS_pows.2.2.1)
  have ha1a2_2 : g.a1.natAbs * g.a2.natAbs ^ 2 ≤ S ^ 4 :=
    (Nat.mul_le_mul ha1 (Nat.pow_le_pow_left ha2 2)).trans
      (by rw [← pow_succ']; exact hS_pows.2.2.2)
  have hb_quad : (g.a2 ^ 2 - g.a1).natAbs ≤ 2 * S ^ 4 := by
    have h1 := Int.natAbs_add_le (g.a2 ^ 2) (-g.a1)
    rw [Int.natAbs_pow, Int.natAbs_neg, ← sub_eq_add_neg] at h1
    omega
  have hb_cub : (-g.a2 ^ 3 + 2 * g.a1 * g.a2 - g.a0).natAbs ≤ 4 * S ^ 4 := by
    have h1 := Int.natAbs_add_le (-g.a2 ^ 3 + 2 * g.a1 * g.a2) (-g.a0)
    have h2 := Int.natAbs_add_le (-g.a2 ^ 3) (2 * g.a1 * g.a2)
    simp only [Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_mul, ← sub_eq_add_neg] at h1 h2
    have hn2 : Int.natAbs 2 = 2 := rfl
    rw [hn2, Nat.mul_assoc] at h2
    omega
  have hb_quar :
      (g.a2 ^ 4 - 3 * g.a1 * g.a2 ^ 2 + g.a1 ^ 2 + 2 * g.a0 * g.a2).natAbs ≤ 7 * S ^ 4 := by
    have h1 := Int.natAbs_add_le (g.a2 ^ 4 - 3 * g.a1 * g.a2 ^ 2 + g.a1 ^ 2) (2 * g.a0 * g.a2)
    have h2 := Int.natAbs_add_le (g.a2 ^ 4 - 3 * g.a1 * g.a2 ^ 2) (g.a1 ^ 2)
    have h3 := Int.natAbs_add_le (g.a2 ^ 4) (-(3 * g.a1 * g.a2 ^ 2))
    simp only [Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_mul, ← sub_eq_add_neg] at h1 h2 h3
    have hn2 : Int.natAbs 2 = 2 := rfl
    have hn3 : Int.natAbs 3 = 3 := rfl
    rw [hn2, Nat.mul_assoc] at h1
    rw [hn3, Nat.mul_assoc] at h3
    omega
  have hm00 : (g.conicMat α).m00.natAbs ≤ S ^ 4 * A :=
    hz.trans (le_mul_of_one_le_left (Nat.zero_le _) hS_pows.1)
  have hm01 : (g.conicMat α).m01.natAbs ≤ 2 * S ^ 4 * A := by
    have h := hlin3 0 1 (-g.a2)
    have heq : 0 * α.x + 1 * α.y + (-g.a2) * α.z = (g.conicMat α).m01 := by
      dsimp [conicMat]; ring
    rw [heq] at h
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    have h01 : (0 : ℤ).natAbs + (1 : ℤ).natAbs + (-g.a2).natAbs = 1 + g.a2.natAbs := by
      rw [Int.natAbs_neg]; rfl
    rw [h01]; have := hS_pows.1; omega
  have hm02 : (g.conicMat α).m02.natAbs ≤ 4 * S ^ 4 * A := by
    have h := hlin3 1 (-g.a2) (g.a2 ^ 2 - g.a1)
    have heq : 1 * α.x + (-g.a2) * α.y + (g.a2 ^ 2 - g.a1) * α.z = (g.conicMat α).m02 := by
      dsimp [conicMat]; ring
    rw [heq] at h
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    have h1a : (1 : ℤ).natAbs + (-g.a2).natAbs = 1 + g.a2.natAbs := by
      rw [Int.natAbs_neg]; rfl
    rw [h1a]; have := hS_pows.1; omega
  have hm11 : (g.conicMat α).m11.natAbs ≤ 4 * S ^ 4 * A := hm02
  have hm12 : (g.conicMat α).m12.natAbs ≤ 7 * S ^ 4 * A := by
    have h := hlin3 (-g.a2) (g.a2 ^ 2 - g.a1) (-g.a2 ^ 3 + 2 * g.a1 * g.a2 - g.a0)
    have heq : (-g.a2) * α.x + (g.a2 ^ 2 - g.a1) * α.y +
        (-g.a2 ^ 3 + 2 * g.a1 * g.a2 - g.a0) * α.z = (g.conicMat α).m12 := rfl
    rw [heq] at h
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    rw [Int.natAbs_neg]; omega
  have hm22 : (g.conicMat α).m22.natAbs ≤ 13 * S ^ 4 * A := by
    have h := hlin3 (g.a2 ^ 2 - g.a1) (-g.a2 ^ 3 + 2 * g.a1 * g.a2 - g.a0)
      (g.a2 ^ 4 - 3 * g.a1 * g.a2 ^ 2 + g.a1 ^ 2 + 2 * g.a0 * g.a2)
    have heq : (g.a2 ^ 2 - g.a1) * α.x + (-g.a2 ^ 3 + 2 * g.a1 * g.a2 - g.a0) * α.y +
        (g.a2 ^ 4 - 3 * g.a1 * g.a2 ^ 2 + g.a1 ^ 2 + 2 * g.a0 * g.a2) * α.z =
        (g.conicMat α).m22 := rfl
    rw [heq] at h
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    omega
  unfold Sym3.matL1 conicScale
  rw [Nat.mul_assoc] at hm01 hm02 hm11 hm12 hm22
  have hsum :
      (g.conicMat α).m00.natAbs + 2 * (g.conicMat α).m01.natAbs +
        2 * (g.conicMat α).m02.natAbs + (g.conicMat α).m11.natAbs +
        2 * (g.conicMat α).m12.natAbs + (g.conicMat α).m22.natAbs ≤ 50 * (S ^ 4 * A) := by
    omega
  simpa [Nat.mul_assoc] using hsum
/-! ## Complex root factorization and archimedean inverse-Vandermonde bounds -/

/-- Explicit complex root factorization of `T³ + a₂ T² + a₁ T + a₀` keeping track of real vs.
complex-conjugate root structure for Minkowski linear forms. -/
structure CubicRoots (g : CubicSpec) where
  t1 : ℂ
  t2 : ℂ
  t3 : ℂ
  factor_eq : ∀ z : ℂ, (z - t1) * (z - t2) * (z - t3) =
    z ^ 3 + (g.a2 : ℂ) * z ^ 2 + (g.a1 : ℂ) * z + (g.a0 : ℂ)
  shape :
    (∃ r1 r2 r3 : ℝ, t1 = r1 ∧ t2 = r2 ∧ t3 = r3) ∨
    (∃ r1 a b : ℝ, 0 < b ∧ t1 = r1 ∧
      t2 = (a : ℂ) + Complex.I * (b : ℂ) ∧ t3 = (a : ℂ) - Complex.I * (b : ℂ))

/-- Complex evaluation `u.x + u.y * z + u.z * z²`. -/
def eval3C (u : Vec3 ℂ) (z : ℂ) : ℂ :=
  u.x + u.y * z + u.z * z ^ 2

/-- Integer vector evaluated in `ℂ`. -/
def eval3Z (u : Vec3 ℤ) (z : ℂ) : ℂ :=
  eval3C (u.map fun n : ℤ => (n : ℂ)) z

lemma eval3C_mul3 (g : CubicSpec) {t : ℂ}
    (ht : t ^ 3 + (g.a2 : ℂ) * t ^ 2 + (g.a1 : ℂ) * t + (g.a0 : ℂ) = 0)
    (u v : Vec3 ℂ) :
    eval3C (g.mul3 u v) t = eval3C u t * eval3C v t := by
  dsimp [eval3C, mul3]
  linear_combination
    -(u.y * v.z + u.z * v.y + u.z * v.z * t - (g.a2 : ℂ) * u.z * v.z) * ht

lemma exists_roots (g : CubicSpec) : Nonempty (CubicRoots g) := by
  let P : ℝ → ℝ := fun x => x ^ 3 + (g.a2 : ℝ) * x ^ 2 + (g.a1 : ℝ) * x + (g.a0 : ℝ)
  let M : ℝ := 1 + |(g.a2 : ℝ)| + |(g.a1 : ℝ)| + |(g.a0 : ℝ)|
  have hM1 : 1 ≤ M := by
    have h2 := abs_nonneg (g.a2 : ℝ)
    have h1 := abs_nonneg (g.a1 : ℝ)
    have h0 := abs_nonneg (g.a0 : ℝ)
    dsimp [M]; linarith
  have hM_nn : 0 ≤ M := zero_le_one.trans hM1
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hPM_pos : 0 ≤ P M := by
    dsimp [P]
    have ha2 : -(g.a2 : ℝ) * M ^ 2 ≤ |(g.a2 : ℝ)| * M ^ 2 :=
      mul_le_mul_of_nonneg_right (neg_le_abs _) (sq_nonneg M)
    have ha1 : -(g.a1 : ℝ) * M ≤ |(g.a1 : ℝ)| * M ^ 2 :=
      (mul_le_mul_of_nonneg_right (neg_le_abs _) hM_nn).trans
        (mul_le_mul_of_nonneg_left hM2 (abs_nonneg _))
    have ha0 : -(g.a0 : ℝ) ≤ |(g.a0 : ℝ)| * M ^ 2 :=
      (neg_le_abs _).trans (le_mul_of_one_le_right (abs_nonneg _) (by nlinarith))
    have hcube : M ^ 3 = (1 + |(g.a2 : ℝ)| + |(g.a1 : ℝ)| + |(g.a0 : ℝ)|) * M ^ 2 := by
      have hM_def : M = 1 + |(g.a2 : ℝ)| + |(g.a1 : ℝ)| + |(g.a0 : ℝ)| := rfl
      rw [← hM_def]; ring
    nlinarith
  have hPmM_neg : P (-M) ≤ 0 := by
    dsimp [P]
    have ha2 : (g.a2 : ℝ) * M ^ 2 ≤ |(g.a2 : ℝ)| * M ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg M)
    have ha1 : -(g.a1 : ℝ) * M ≤ |(g.a1 : ℝ)| * M ^ 2 :=
      (mul_le_mul_of_nonneg_right (neg_le_abs _) hM_nn).trans
        (mul_le_mul_of_nonneg_left hM2 (abs_nonneg _))
    have ha0 : (g.a0 : ℝ) ≤ |(g.a0 : ℝ)| * M ^ 2 :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by nlinarith))
    have hcube : (-M) ^ 3 = -(1 + |(g.a2 : ℝ)| + |(g.a1 : ℝ)| + |(g.a0 : ℝ)|) * M ^ 2 := by
      have : M = 1 + |(g.a2 : ℝ)| + |(g.a1 : ℝ)| + |(g.a0 : ℝ)| := rfl
      rw [← this]; ring
    nlinarith
  have hcont : ContinuousOn P (Set.Icc (-M) M) := by
    have hc : Continuous P := by dsimp [P]; continuity
    exact hc.continuousOn
  have hivt := intermediate_value_Icc (by linarith : -M ≤ M) hcont ⟨hPmM_neg, hPM_pos⟩
  obtain ⟨r1, _, hr1⟩ := hivt
  let β1 : ℝ := (g.a2 : ℝ) + r1
  let β0 : ℝ := r1 ^ 2 + (g.a2 : ℝ) * r1 + (g.a1 : ℝ)
  have hPr1_C : ((r1 : ℂ) ^ 3 + (g.a2 : ℂ) * (r1 : ℂ) ^ 2 +
      (g.a1 : ℂ) * (r1 : ℂ) + (g.a0 : ℂ)) = 0 := by
    exact_mod_cast hr1
  have hquad_split : ∀ z : ℂ,
      (z - (r1 : ℂ)) * (z ^ 2 + (β1 : ℂ) * z + (β0 : ℂ)) =
        z ^ 3 + (g.a2 : ℂ) * z ^ 2 + (g.a1 : ℂ) * z + (g.a0 : ℂ) := fun z => by
    dsimp [β1, β0]
    push_cast
    linear_combination -hPr1_C
  let Δq : ℝ := β1 ^ 2 - 4 * β0
  rcases le_or_gt 0 Δq with hΔ_nn | hΔ_neg
  · let s := Real.sqrt Δq
    let r2 : ℝ := (-β1 + s) / 2
    let r3 : ℝ := (-β1 - s) / 2
    have hs2 : ((s : ℂ)) ^ 2 = (β1 : ℂ) ^ 2 - 4 * (β0 : ℂ) := by
      have hsr : s ^ 2 = β1 ^ 2 - 4 * β0 := Real.sq_sqrt hΔ_nn
      exact_mod_cast hsr
    refine ⟨⟨(r1 : ℂ), (r2 : ℂ), (r3 : ℂ), fun z => ?_, Or.inl ⟨r1, r2, r3, rfl, rfl, rfl⟩⟩⟩
    rw [← hquad_split z]
    dsimp [r2, r3]
    push_cast
    linear_combination -(z - (r1 : ℂ)) * hs2 / 4
  · let s := Real.sqrt (-Δq)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    let a : ℝ := -β1 / 2
    let b : ℝ := s / 2
    have hb_pos : 0 < b := by dsimp [b]; positivity
    have hs2 : ((s : ℂ)) ^ 2 = -((β1 : ℂ) ^ 2 - 4 * (β0 : ℂ)) := by
      have hsr : s ^ 2 = -(β1 ^ 2 - 4 * β0) := Real.sq_sqrt (by linarith)
      exact_mod_cast hsr
    let t2 : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
    let t3 : ℂ := (a : ℂ) - Complex.I * (b : ℂ)
    refine ⟨⟨(r1 : ℂ), t2, t3, fun z => ?_, Or.inr ⟨r1, a, b, hb_pos, rfl, rfl, rfl⟩⟩⟩
    rw [← hquad_split z]
    dsimp [t2, t3, a, b]
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination
      -((z - (r1 : ℂ)) * ((s : ℂ) ^ 2 / 4)) * hI2 + ((z - (r1 : ℂ)) / 4) * hs2

namespace CubicRoots

variable {g : CubicSpec} (cr : CubicRoots g)

lemma vieta (cr : CubicRoots g) :
    (g.a2 : ℂ) = -(cr.t1 + cr.t2 + cr.t3) ∧
      (g.a1 : ℂ) = cr.t1 * cr.t2 + cr.t2 * cr.t3 + cr.t3 * cr.t1 ∧
      (g.a0 : ℂ) = -(cr.t1 * cr.t2 * cr.t3) := by
  have h0 := cr.factor_eq 0
  have h1 := cr.factor_eq 1
  have hm1 := cr.factor_eq (-1)
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -(h1 + hm1) / 2 + h0
  · linear_combination -(h1 - hm1) / 2
  · linear_combination -h0

lemma vandermonde_sq :
    ((cr.t1 - cr.t2) * (cr.t1 - cr.t3) * (cr.t2 - cr.t3)) ^ 2 = (g.discr : ℂ) := by
  obtain ⟨ha2, ha1, ha0⟩ := cr.vieta
  dsimp [discr]
  push_cast
  rw [ha2, ha1, ha0]
  ring

lemma roots_distinct (hg : g.discr ≠ 0) :
    cr.t1 ≠ cr.t2 ∧ cr.t1 ≠ cr.t3 ∧ cr.t2 ≠ cr.t3 := by
  have hne : ((cr.t1 - cr.t2) * (cr.t1 - cr.t3) * (cr.t2 - cr.t3)) ≠ 0 := by
    intro h0
    have hsq := cr.vandermonde_sq
    rw [h0, zero_pow (by decide)] at hsq
    exact (Complex.ofReal_ne_zero.mpr (Int.cast_ne_zero.mpr hg)) (by simpa using hsq.symm)
  have h12 : cr.t1 - cr.t2 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have h13 : cr.t1 - cr.t3 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have h23 : cr.t2 - cr.t3 ≠ 0 := right_ne_zero_of_mul hne
  exact ⟨sub_ne_zero.mp h12, sub_ne_zero.mp h13, sub_ne_zero.mp h23⟩

lemma root_eval_t1 :
    cr.t1 ^ 3 + (g.a2 : ℂ) * cr.t1 ^ 2 + (g.a1 : ℂ) * cr.t1 + (g.a0 : ℂ) = 0 := by
  have h := cr.factor_eq cr.t1
  simpa using h.symm

lemma root_eval_t2 :
    cr.t2 ^ 3 + (g.a2 : ℂ) * cr.t2 ^ 2 + (g.a1 : ℂ) * cr.t2 + (g.a0 : ℂ) = 0 := by
  have h := cr.factor_eq cr.t2
  simpa using h.symm

lemma root_eval_t3 :
    cr.t3 ^ 3 + (g.a2 : ℂ) * cr.t3 ^ 2 + (g.a1 : ℂ) * cr.t3 + (g.a0 : ℂ) = 0 := by
  have h := cr.factor_eq cr.t3
  simpa using h.symm

lemma eval3C_adj3 (u : Vec3 ℂ) :
    eval3C (g.adj3 u) cr.t1 = eval3C u cr.t2 * eval3C u cr.t3 ∧
      eval3C (g.adj3 u) cr.t2 = eval3C u cr.t3 * eval3C u cr.t1 ∧
      eval3C (g.adj3 u) cr.t3 = eval3C u cr.t1 * eval3C u cr.t2 := by
  obtain ⟨ha2, ha1, ha0⟩ := cr.vieta
  dsimp [eval3C, adj3]
  rw [ha2, ha1, ha0]
  exact ⟨by ring, by ring, by ring⟩

lemma norm3_eq_prod (u : Vec3 ℂ) :
    g.norm3 u = eval3C u cr.t1 * eval3C u cr.t2 * eval3C u cr.t3 := by
  obtain ⟨ha2, ha1, ha0⟩ := cr.vieta
  dsimp [eval3C, norm3]
  rw [ha2, ha1, ha0]
  ring

lemma tr3_eq_sum (u : Vec3 ℂ) :
    g.tr3 u = eval3C u cr.t1 + eval3C u cr.t2 + eval3C u cr.t3 := by
  obtain ⟨ha2, ha1, _⟩ := cr.vieta
  dsimp [eval3C, tr3]
  rw [ha2, ha1]
  ring

/-- Inverse-Vandermonde coefficient bound: `‖u‖_∞ ≤ C_inv * max_{k} ‖u(t_k)‖`. -/
lemma exists_inv_embed_bound (hg : g.discr ≠ 0) :
    ∃ C_inv : ℝ, 0 < C_inv ∧ ∀ u : Vec3 ℤ,
      (u.maxAbs : ℝ) ≤
        C_inv * max ‖eval3Z u cr.t1‖ (max ‖eval3Z u cr.t2‖ ‖eval3Z u cr.t3‖) := by
  obtain ⟨h12, h13, h23⟩ := cr.roots_distinct hg
  let d1 : ℂ := (cr.t1 - cr.t2) * (cr.t1 - cr.t3)
  let d2 : ℂ := (cr.t2 - cr.t1) * (cr.t2 - cr.t3)
  let d3 : ℂ := (cr.t3 - cr.t1) * (cr.t3 - cr.t2)
  have hd1 : d1 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h13)
  have hd2 : d2 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h12.symm) (sub_ne_zero.mpr h23)
  have hd3 : d3 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h13.symm) (sub_ne_zero.mpr h23.symm)
  let B : ℝ := 1 +
    (1 + ‖cr.t2 + cr.t3‖ + ‖cr.t2 * cr.t3‖) / ‖d1‖ +
    (1 + ‖cr.t1 + cr.t3‖ + ‖cr.t1 * cr.t3‖) / ‖d2‖ +
    (1 + ‖cr.t1 + cr.t2‖ + ‖cr.t1 * cr.t2‖) / ‖d3‖
  have hB_pos : 0 < B := by
    have : 0 < ‖d1‖ := norm_pos_iff.mpr hd1
    have : 0 < ‖d2‖ := norm_pos_iff.mpr hd2
    have : 0 < ‖d3‖ := norm_pos_iff.mpr hd3
    dsimp [B]; positivity
  refine ⟨B, hB_pos, fun u => ?_⟩
  let u1 := eval3Z u cr.t1
  let u2 := eval3Z u cr.t2
  let u3 := eval3Z u cr.t3
  let M_norm : ℝ := max ‖u1‖ (max ‖u2‖ ‖u3‖)
  have hM_nn : 0 ≤ M_norm := le_trans (norm_nonneg _) (le_max_left _ _)
  have hu1_le : ‖u1‖ ≤ M_norm := le_max_left _ _
  have hu2_le : ‖u2‖ ≤ M_norm := (le_max_left _ _).trans (le_max_right _ _)
  have hu3_le : ‖u3‖ ≤ M_norm := (le_max_right _ _).trans (le_max_right _ _)
  have hz_eq : (u.z : ℂ) = u1 / d1 + u2 / d2 + u3 / d3 := by
    dsimp [u1, u2, u3, eval3Z, eval3C, Vec3.map, d1, d2, d3]
    field_simp [sub_ne_zero.mpr h12, sub_ne_zero.mpr h13, sub_ne_zero.mpr h23,
      sub_ne_zero.mpr h12.symm, sub_ne_zero.mpr h13.symm, sub_ne_zero.mpr h23.symm]
    ring
  have hy_eq : (u.y : ℂ) =
      -(cr.t2 + cr.t3) * u1 / d1 - (cr.t1 + cr.t3) * u2 / d2 - (cr.t1 + cr.t2) * u3 / d3 := by
    dsimp [u1, u2, u3, eval3Z, eval3C, Vec3.map, d1, d2, d3]
    field_simp [sub_ne_zero.mpr h12, sub_ne_zero.mpr h13, sub_ne_zero.mpr h23,
      sub_ne_zero.mpr h12.symm, sub_ne_zero.mpr h13.symm, sub_ne_zero.mpr h23.symm]
    ring
  have hx_eq : (u.x : ℂ) =
      (cr.t2 * cr.t3) * u1 / d1 + (cr.t1 * cr.t3) * u2 / d2 + (cr.t1 * cr.t2) * u3 / d3 := by
    dsimp [u1, u2, u3, eval3Z, eval3C, Vec3.map, d1, d2, d3]
    field_simp [sub_ne_zero.mpr h12, sub_ne_zero.mpr h13, sub_ne_zero.mpr h23,
      sub_ne_zero.mpr h12.symm, sub_ne_zero.mpr h13.symm, sub_ne_zero.mpr h23.symm]
    ring
  have hnorm_int : ∀ n : ℤ, (n.natAbs : ℝ) = ‖(n : ℂ)‖ := fun n => by
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have htri3 : ∀ a b c : ℂ, ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := fun a b c => by
    linarith [norm_add_le (a + b) c, norm_add_le a b]
  have hhd1 : 0 < ‖d1‖ := norm_pos_iff.mpr hd1
  have hhd2 : 0 < ‖d2‖ := norm_pos_iff.mpr hd2
  have hhd3 : 0 < ‖d3‖ := norm_pos_iff.mpr hd3
  have hbz : (u.z.natAbs : ℝ) ≤ B * M_norm := by
    rw [hnorm_int, hz_eq]
    have h1 := htri3 (u1 / d1) (u2 / d2) (u3 / d3)
    simp only [norm_div] at h1
    have q1 : ‖u1‖ / ‖d1‖ ≤ (1 + ‖cr.t2 + cr.t3‖ + ‖cr.t2 * cr.t3‖) / ‖d1‖ * M_norm := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hhd1.le
      calc ‖u1‖ = 1 * ‖u1‖ := (one_mul _).symm
        _ ≤ (1 + ‖cr.t2 + cr.t3‖ + ‖cr.t2 * cr.t3‖) * M_norm :=
          mul_le_mul (by linarith [norm_nonneg (cr.t2 + cr.t3), norm_nonneg (cr.t2 * cr.t3)])
            hu1_le (norm_nonneg _) (by positivity)
    have q2 : ‖u2‖ / ‖d2‖ ≤ (1 + ‖cr.t1 + cr.t3‖ + ‖cr.t1 * cr.t3‖) / ‖d2‖ * M_norm := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hhd2.le
      calc ‖u2‖ = 1 * ‖u2‖ := (one_mul _).symm
        _ ≤ (1 + ‖cr.t1 + cr.t3‖ + ‖cr.t1 * cr.t3‖) * M_norm :=
          mul_le_mul (by linarith [norm_nonneg (cr.t1 + cr.t3), norm_nonneg (cr.t1 * cr.t3)])
            hu2_le (norm_nonneg _) (by positivity)
    have q3 : ‖u3‖ / ‖d3‖ ≤ (1 + ‖cr.t1 + cr.t2‖ + ‖cr.t1 * cr.t2‖) / ‖d3‖ * M_norm := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hhd3.le
      calc ‖u3‖ = 1 * ‖u3‖ := (one_mul _).symm
        _ ≤ (1 + ‖cr.t1 + cr.t2‖ + ‖cr.t1 * cr.t2‖) * M_norm :=
          mul_le_mul (by linarith [norm_nonneg (cr.t1 + cr.t2), norm_nonneg (cr.t1 * cr.t2)])
            hu3_le (norm_nonneg _) (by positivity)
    dsimp [B]; linarith
  have hby : (u.y.natAbs : ℝ) ≤ B * M_norm := by
    rw [hnorm_int, hy_eq, sub_eq_add_neg, sub_eq_add_neg]
    have h1 := htri3 (-(cr.t2 + cr.t3) * u1 / d1) (-((cr.t1 + cr.t3) * u2 / d2))
      (-((cr.t1 + cr.t2) * u3 / d3))
    simp only [norm_neg, norm_div, norm_mul] at h1
    have q1 : ‖cr.t2 + cr.t3‖ * ‖u1‖ / ‖d1‖ ≤
        (1 + ‖cr.t2 + cr.t3‖ + ‖cr.t2 * cr.t3‖) / ‖d1‖ * M_norm := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (by linarith [norm_nonneg (cr.t2 * cr.t3)]) hu1_le
          (norm_nonneg _) (by positivity)) hhd1.le
    have q2 : ‖cr.t1 + cr.t3‖ * ‖u2‖ / ‖d2‖ ≤
        (1 + ‖cr.t1 + cr.t3‖ + ‖cr.t1 * cr.t3‖) / ‖d2‖ * M_norm := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (by linarith [norm_nonneg (cr.t1 * cr.t3)]) hu2_le
          (norm_nonneg _) (by positivity)) hhd2.le
    have q3 : ‖cr.t1 + cr.t2‖ * ‖u3‖ / ‖d3‖ ≤
        (1 + ‖cr.t1 + cr.t2‖ + ‖cr.t1 * cr.t2‖) / ‖d3‖ * M_norm := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (by linarith [norm_nonneg (cr.t1 * cr.t2)]) hu3_le
          (norm_nonneg _) (by positivity)) hhd3.le
    dsimp [B]; linarith
  have hbx : (u.x.natAbs : ℝ) ≤ B * M_norm := by
    rw [hnorm_int, hx_eq]
    have h1 := htri3 ((cr.t2 * cr.t3) * u1 / d1) ((cr.t1 * cr.t3) * u2 / d2)
      ((cr.t1 * cr.t2) * u3 / d3)
    rw [norm_div, norm_div, norm_div, norm_mul (cr.t2 * cr.t3) u1,
      norm_mul (cr.t1 * cr.t3) u2, norm_mul (cr.t1 * cr.t2) u3] at h1
    have q1 : ‖cr.t2 * cr.t3‖ * ‖u1‖ / ‖d1‖ ≤
        (1 + ‖cr.t2 + cr.t3‖ + ‖cr.t2 * cr.t3‖) / ‖d1‖ * M_norm := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (by linarith [norm_nonneg (cr.t2 + cr.t3)]) hu1_le
          (norm_nonneg _) (by positivity)) hhd1.le
    have q2 : ‖cr.t1 * cr.t3‖ * ‖u2‖ / ‖d2‖ ≤
        (1 + ‖cr.t1 + cr.t3‖ + ‖cr.t1 * cr.t3‖) / ‖d2‖ * M_norm := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (by linarith [norm_nonneg (cr.t1 + cr.t3)]) hu2_le
          (norm_nonneg _) (by positivity)) hhd2.le
    have q3 : ‖cr.t1 * cr.t2‖ * ‖u3‖ / ‖d3‖ ≤
        (1 + ‖cr.t1 + cr.t2‖ + ‖cr.t1 * cr.t2‖) / ‖d3‖ * M_norm := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (by linarith [norm_nonneg (cr.t1 + cr.t2)]) hu3_le
          (norm_nonneg _) (by positivity)) hhd3.le
    dsimp [B]; linarith
  unfold Vec3.maxAbs
  simp only [Nat.cast_max]
  exact max_le hbx (max_le hby hbz)

end CubicRoots

/-! ## Trace pairing matrix, Cramer's rule, and finite `2`-torsion `mu2Finset` -/

/-- Symmetric trace pairing matrix `Tr(T^i * T^j)` in `ℤ[T]/(g(T))`. -/
def traceMat (g : CubicSpec) : Sym3 ℤ where
  m00 := 3
  m01 := -g.a2
  m02 := g.a2 ^ 2 - 2 * g.a1
  m11 := g.a2 ^ 2 - 2 * g.a1
  m12 := -g.a2 ^ 3 + 3 * g.a1 * g.a2 - 3 * g.a0
  m22 := g.a2 ^ 4 - 4 * g.a1 * g.a2 ^ 2 + 2 * g.a1 ^ 2 + 4 * g.a0 * g.a2

lemma det_traceMat (g : CubicSpec) : (g.traceMat).det = g.discr := by
  dsimp [traceMat, Sym3.det, discr]
  ring

lemma traceMat_mulVec {R : Type*} [CommRing R] (g : CubicSpec) (u : Vec3 R) :
    (g.traceMat.map fun z : ℤ => (z : R)).mulVec u =
      ⟨g.tr3 u, g.tr3 (g.mul3 u ⟨0, 1, 0⟩), g.tr3 (g.mul3 u ⟨0, 0, 1⟩)⟩ := by
  ext <;> dsimp [traceMat, Sym3.map, Sym3.mulVec, tr3, mul3] <;> push_cast <;> ring

/-- Adjugate linear operator of `M : Sym3 R` satisfying `M.adjMulVec (M.mulVec u) = u.smul M.det`. -/
def adjMulVec {R : Type*} [CommRing R] (M : Sym3 R) (v : Vec3 R) : Vec3 R where
  x := (M.m11 * M.m22 - M.m12 ^ 2) * v.x +
       (M.m02 * M.m12 - M.m01 * M.m22) * v.y +
       (M.m01 * M.m12 - M.m02 * M.m11) * v.z
  y := (M.m02 * M.m12 - M.m01 * M.m22) * v.x +
       (M.m00 * M.m22 - M.m02 ^ 2) * v.y +
       (M.m01 * M.m02 - M.m00 * M.m12) * v.z
  z := (M.m01 * M.m12 - M.m02 * M.m11) * v.x +
       (M.m01 * M.m02 - M.m00 * M.m12) * v.y +
       (M.m00 * M.m11 - M.m01 ^ 2) * v.z

lemma adjMulVec_mulVec {R : Type*} [CommRing R] (M : Sym3 R) (u : Vec3 R) :
    adjMulVec M (M.mulVec u) = u.smul M.det := by
  ext <;> dsimp [adjMulVec, Sym3.mulVec, Vec3.smul, Sym3.det] <;> ring

lemma rat_isInteger_of_isIntegral {q : ℚ} (hq : IsIntegral ℤ (q : ℂ)) :
    ∃ n : ℤ, (n : ℚ) = q := by
  obtain ⟨P, hP_monic, hP_eval⟩ := hq
  have hP_rat : aeval q P = 0 := by
    have hmap : (((aeval q P : ℚ) : ℝ) : ℂ) = eval₂ (algebraMap ℤ ℂ) (q : ℂ) P := by
      rw [aeval_def, eval₂_eq_sum_range, eval₂_eq_sum_range]
      simp only [eq_intCast]
      push_cast
      rfl
    rw [hP_eval] at hmap
    exact_mod_cast hmap
  let d := P.natDegree
  let a := q.num
  let b : ℤ := q.den
  have hb_pos : 0 < b := Nat.cast_pos.mpr q.den_pos
  have hq_eq : q = (a : ℚ) / (b : ℚ) := by
    dsimp [a, b]; rw [Int.cast_natCast, Rat.num_div_den]
  have hcop : IsCoprime a b := by
    have hg1 : Int.gcd a b = 1 := by simpa [Int.gcd, a, b] using q.reduced
    refine ⟨Int.gcdA a b, Int.gcdB a b, ?_⟩
    have hb0 := Int.gcd_eq_gcd_ab a b
    rw [hg1, Nat.cast_one] at hb0
    linarith
  by_cases hd0 : d = 0
  · have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_monic hd0
    rw [hP1, map_one] at hP_rat
    exact (one_ne_zero hP_rat).elim
  · have hclear : (b : ℚ) ^ d * aeval q P = 0 := by rw [hP_rat, mul_zero]
    have hsum_z : a ^ d + b * (∑ i ∈ range d, P.coeff i * a ^ i * b ^ (d - 1 - i)) = 0 := by
      have hq_sum :
          ((a ^ d + b * (∑ i ∈ range d, P.coeff i * a ^ i * b ^ (d - 1 - i)) : ℤ) : ℚ) =
            (b : ℚ) ^ d * aeval q P := by
        rw [aeval_def, eval₂_eq_sum_range, sum_range_succ, mul_add]
        have hlead : P.coeff d = 1 := hP_monic.leadingCoeff
        have hb_ne : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb_pos.ne'
        rw [hlead, eq_intCast, Int.cast_one, one_mul, hq_eq, div_pow,
          mul_div_cancel₀ _ (pow_ne_zero d hb_ne), mul_sum, add_comm]
        push_cast
        congr 1
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have hi_lt : i < d := mem_range.mp hi
        rw [eq_intCast, div_pow]
        have hpow_b : (b : ℚ) ^ d = (b : ℚ) ^ i * ((b : ℚ) * (b : ℚ) ^ (d - 1 - i)) := by
          rw [← pow_succ', ← pow_add, show i + (d - 1 - i + 1) = d by omega]
        rw [hpow_b]
        field_simp [hb_ne]
      have h0 :
          ((a ^ d + b * (∑ i ∈ range d, P.coeff i * a ^ i * b ^ (d - 1 - i)) : ℤ) : ℚ) = 0 :=
        hq_sum.trans hclear
      exact Int.cast_injective h0
    have hdvd : b ∣ a ^ d := ⟨-(∑ i ∈ range d, P.coeff i * a ^ i * b ^ (d - 1 - i)), by linarith⟩
    have hb_unit : IsUnit b := isUnit_of_dvd_one
      ((hcop.pow_left).symm.dvd_of_dvd_mul_right (by simpa using hdvd))
    have hb1 : b = 1 := by
      rcases Int.isUnit_iff.mp hb_unit with hb1 | hbm1 <;> omega
    refine ⟨a, ?_⟩
    rw [hq_eq, hb1, Int.cast_one, div_one]

lemma isIntegral_root_of_cubic (g : CubicSpec) {t : ℂ}
    (ht : t ^ 3 + (g.a2 : ℂ) * t ^ 2 + (g.a1 : ℂ) * t + (g.a0 : ℂ) = 0) :
    IsIntegral ℤ t := by
  let P : ℤ[X] := X ^ 3 + C g.a2 * X ^ 2 + C g.a1 * X + C g.a0
  have hc3 : P.coeff 3 = 1 := by
    dsimp [P]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    norm_num
  have hc_gt : ∀ n : ℕ, 3 < n → P.coeff n = 0 := fun n hn => by
    dsimp [P]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> omega
  have hdeg3 : P.natDegree = 3 :=
    le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr hc_gt)
      (le_natDegree_of_ne_zero (by rw [hc3]; exact one_ne_zero))
  have hmonic : P.Monic := by rw [Monic, leadingCoeff, hdeg3, hc3]
  refine ⟨P, hmonic, ?_⟩
  dsimp [P]
  rw [eval₂_add, eval₂_add, eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C,
    eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, eval₂_X, eval₂_C]
  simpa using ht

private lemma isIntegral_of_sq_eq_one {e : ℂ} (he : e ^ 2 = 1) :
    IsIntegral ℤ e := by
  let P : ℤ[X] := X ^ 2 - C 1
  have hc2 : P.coeff 2 = 1 := by
    dsimp [P]
    simp only [coeff_sub, coeff_X_pow, coeff_C]
    norm_num
  have hc_gt : ∀ n : ℕ, 2 < n → P.coeff n = 0 := fun n hn => by
    dsimp [P]
    simp only [coeff_sub, coeff_X_pow, coeff_C]
    split_ifs <;> omega
  have hdeg2 : P.natDegree = 2 :=
    le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr hc_gt)
      (le_natDegree_of_ne_zero (by rw [hc2]; exact one_ne_zero))
  have hmonic : P.Monic := by rw [Monic, leadingCoeff, hdeg2, hc2]
  refine ⟨P, hmonic, ?_⟩
  dsimp [P]
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_one, he, sub_self]
/-- Ambient integer box `{u : Vec3 ℤ | u.maxAbs ≤ B}` of `3`-vectors. -/
def vec3Box (B : ℕ) : Finset (Vec3 ℤ) :=
  let I := Icc (-(B : ℤ)) (B : ℤ)
  ((I ×ˢ I) ×ˢ I).image fun t => (⟨t.1.1, t.1.2, t.2⟩ : Vec3 ℤ)

lemma mem_vec3Box {B : ℕ} {u : Vec3 ℤ} :
    u ∈ vec3Box B ↔ u.maxAbs ≤ B := by
  unfold vec3Box Vec3.maxAbs
  simp only [mem_image, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨x, y⟩, z⟩, ⟨⟨hx, hy⟩, hz⟩, rfl⟩
    dsimp at hx hy hz ⊢
    refine max_le (by omega) (max_le (by omega) (by omega))
  · intro h
    have hx : u.x.natAbs ≤ B := (le_max_left _ _).trans h
    have hy : u.y.natAbs ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans h
    have hz : u.z.natAbs ≤ B := ((le_max_right _ _).trans (le_max_right _ _)).trans h
    exact ⟨((u.x, u.y), u.z), ⟨⟨by dsimp; omega, by dsimp; omega⟩, by dsimp; omega⟩, rfl⟩

/-- Explicit height bound capturing all `e : Vec3 ℤ` with `g.mul3 e e = ⟨g.discr², 0, 0⟩`. -/
def mu2Bound (g : CubicSpec) : ℕ :=
  if hg : g.discr ≠ 0 then
    let cr := Classical.choice g.exists_roots
    max g.discr.natAbs ⌈(cr.exists_inv_embed_bound hg).choose * (g.discr.natAbs : ℝ)⌉₊
  else 0

/-- Finite `2`-torsion set `{e ∈ ℤ³ | e² = (g.discr², 0, 0)}` of `K_g`. -/
def mu2Finset (g : CubicSpec) : Finset (Vec3 ℤ) :=
  (vec3Box g.mu2Bound).filter fun e => g.mul3 e e = ⟨g.discr ^ 2, 0, 0⟩

lemma mem_mu2Finset {g : CubicSpec} (hg : g.discr ≠ 0) {e : Vec3 ℤ} :
    e ∈ g.mu2Finset ↔ g.mul3 e e = ⟨g.discr ^ 2, 0, 0⟩ := by
  unfold mu2Finset
  rw [mem_filter, mem_vec3Box, and_iff_right_of_imp]
  intro hsq
  unfold mu2Bound
  rw [dite_eq_left_of_eq_true (eq_true hg)]
  let cr := Classical.choice g.exists_roots
  have hspec := (cr.exists_inv_embed_bound hg).choose_spec.2 e
  have hnorm_t : ∀ {t : ℂ},
      t ^ 3 + (g.a2 : ℂ) * t ^ 2 + (g.a1 : ℂ) * t + (g.a0 : ℂ) = 0 →
        ‖eval3Z e t‖ = (g.discr.natAbs : ℝ) := fun {t} ht => by
    have hmul : eval3Z (g.mul3 e e) t = (eval3Z e t) ^ 2 := by
      dsimp [eval3Z]
      have hm : (g.mul3 e e).map (fun n : ℤ => (n : ℂ)) =
          g.mul3 (e.map fun n : ℤ => (n : ℂ)) (e.map fun n : ℤ => (n : ℂ)) :=
        g.map_mul3 (Int.castRingHom ℂ) e e
      rw [hm, g.eval3C_mul3 ht, sq]
    rw [hsq] at hmul
    have hev : eval3Z ⟨g.discr ^ 2, 0, 0⟩ t = ((g.discr : ℂ)) ^ 2 := by
      dsimp [eval3Z, eval3C, Vec3.map]; push_cast; ring
    rw [hev] at hmul
    have hn : ‖eval3Z e t‖ ^ 2 = ((g.discr.natAbs : ℝ)) ^ 2 := by
      rw [← norm_pow, ← hmul, norm_pow, Complex.norm_intCast,
        ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact (sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp hn
  have h1 := hnorm_t cr.root_eval_t1
  have h2 := hnorm_t cr.root_eval_t2
  have h3 := hnorm_t cr.root_eval_t3
  rw [h1, h2, h3, max_self, max_self] at hspec
  exact (Nat.cast_le.mp (hspec.trans (Nat.le_ceil _))).trans (le_max_right _ _)

lemma card_mu2Finset_pos {g : CubicSpec} (hg : g.discr ≠ 0) :
    0 < #(g.mu2Finset) := by
  refine Finset.card_pos.mpr ⟨⟨g.discr, 0, 0⟩, (mem_mu2Finset hg).mpr ?_⟩
  ext <;> dsimp [mul3] <;> ring

lemma neg_mem_mu2Finset {g : CubicSpec} (hg : g.discr ≠ 0) {e : Vec3 ℤ} :
    e.smul (-1) ∈ g.mu2Finset ↔ e ∈ g.mu2Finset := by
  rw [mem_mu2Finset hg, mem_mu2Finset hg, g.mul3_smul_left, g.mul3_smul_right]
  constructor <;> intro h
  · refine Vec3.ext ?_ ?_ ?_
    · have hx := congrArg Vec3.x h; dsimp [Vec3.smul] at hx ⊢; linarith
    · have hy := congrArg Vec3.y h; dsimp [Vec3.smul] at hy ⊢; linarith
    · have hz := congrArg Vec3.z h; dsimp [Vec3.smul] at hz ⊢; linarith
  · rw [h]
    exact Vec3.ext (by dsimp [Vec3.smul]; ring) rfl rfl

lemma ne_neg_of_mem_mu2Finset {g : CubicSpec} (hg : g.discr ≠ 0) {e : Vec3 ℤ}
    (he : e ∈ g.mu2Finset) : e ≠ e.smul (-1) := by
  intro h0
  have hez : e = 0 := Vec3.ext
    (by have := congrArg Vec3.x h0; dsimp [Vec3.smul, Vec3.zero_x] at this ⊢; omega)
    (by have := congrArg Vec3.y h0; dsimp [Vec3.smul, Vec3.zero_y] at this ⊢; omega)
    (by have := congrArg Vec3.z h0; dsimp [Vec3.smul, Vec3.zero_z] at this ⊢; omega)
  have hsq := (mem_mu2Finset hg).mp he
  rw [hez] at hsq
  have hd0 : (0 : ℤ) = g.discr ^ 2 := by simpa [mul3] using congrArg Vec3.x hsq
  exact pow_ne_zero 2 hg hd0.symm

/-- Every rational `2`-torsion element `(u / m)² = 1` in `K_g` scales by `g.discr` into `g.mu2Finset`. -/
lemma lift_mu2_integral {g : CubicSpec} (hg : g.discr ≠ 0)
    {u : Vec3 ℤ} {m : ℤ} (hm : m ≠ 0) (hsq : g.mul3 u u = ⟨m ^ 2, 0, 0⟩) :
    ∃ e ∈ g.mu2Finset, e.smul m = u.smul g.discr := by
  let cr := Classical.choice g.exists_roots
  let uQ : Vec3 ℚ := u.map fun n : ℤ => (n : ℚ) / (m : ℚ)
  let uC : Vec3 ℂ := uQ.map fun q : ℚ => (q : ℂ)
  have hmq : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hmc : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have huQ_sq : g.mul3 uQ uQ = ⟨1, 0, 0⟩ := by
    have hmap := g.map_mul3 (Int.castRingHom ℚ) u u
    have hscale : uQ.smul (m : ℚ) = u.map (Int.castRingHom ℚ) := by
      ext <;> (dsimp [uQ, Vec3.map, Vec3.smul]; exact mul_div_cancel₀ _ hmq)
    have hmul_m : (g.mul3 uQ uQ).smul ((m : ℚ) ^ 2) = ⟨(m : ℚ) ^ 2, 0, 0⟩ := by
      calc
        (g.mul3 uQ uQ).smul ((m : ℚ) ^ 2)
          = g.mul3 (uQ.smul (m : ℚ)) (uQ.smul (m : ℚ)) := by
              rw [g.mul3_smul_left, g.mul3_smul_right]; ext <;> dsimp [Vec3.smul] <;> ring
        _ = (g.mul3 u u).map (Int.castRingHom ℚ) := by rw [hscale, ← hmap]
        _ = ⟨(m : ℚ) ^ 2, 0, 0⟩ := by rw [hsq]; ext <;> simp [Vec3.map]
    have hm2 : (m : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hmq
    exact Vec3.ext
      ((mul_right_injective₀ hm2) (by simpa [Vec3.smul] using congrArg Vec3.x hmul_m))
      ((mul_eq_zero.mp (by simpa [Vec3.smul] using congrArg Vec3.y hmul_m)).resolve_left hm2)
      ((mul_eq_zero.mp (by simpa [Vec3.smul] using congrArg Vec3.z hmul_m)).resolve_left hm2)
  have hint_t1 : IsIntegral ℤ cr.t1 := isIntegral_root_of_cubic g cr.root_eval_t1
  have hint_t2 : IsIntegral ℤ cr.t2 := isIntegral_root_of_cubic g cr.root_eval_t2
  have hint_t3 : IsIntegral ℤ cr.t3 := isIntegral_root_of_cubic g cr.root_eval_t3
  have hint_u : ∀ {t : ℂ},
      t ^ 3 + (g.a2 : ℂ) * t ^ 2 + (g.a1 : ℂ) * t + (g.a0 : ℂ) = 0 →
        IsIntegral ℤ (eval3C uC t) := fun {t} ht => by
    apply isIntegral_of_sq_eq_one
    have hm1 := g.eval3C_mul3 ht uC uC
    have huC_sq : g.mul3 uC uC = ⟨1, 0, 0⟩ := by
      have h1 := g.map_mul3 (Rat.castHom ℂ) uQ uQ
      rw [huQ_sq] at h1
      simpa [uC, Vec3.map] using h1.symm
    rw [huC_sq] at hm1
    simpa [sq, eval3C] using hm1.symm
  have htr_int : ∀ b : Vec3 ℤ, ∃ n : ℤ, (n : ℚ) = g.tr3 (g.mul3 uQ (b.map (Int.castRingHom ℚ))) :=
    fun b => by
      apply rat_isInteger_of_isIntegral
      let bC : Vec3 ℂ := b.map (Int.castRingHom ℂ)
      have hcast : ((g.tr3 (g.mul3 uQ (b.map (Int.castRingHom ℚ))) : ℚ) : ℂ) =
          g.tr3 (g.mul3 uC bC) := by
        have hm_eq : (g.mul3 uQ (b.map (Int.castRingHom ℚ))).map (Rat.castHom ℂ) =
            g.mul3 uC bC := by
          rw [g.map_mul3]
          ext <;> simp [uC, bC, Vec3.map]
        rw [← hm_eq]
        dsimp [tr3, Vec3.map]
        push_cast
        ring
      rw [hcast, cr.tr3_eq_sum,
        g.eval3C_mul3 cr.root_eval_t1,
        g.eval3C_mul3 cr.root_eval_t2,
        g.eval3C_mul3 cr.root_eval_t3]
      have hb_int : ∀ {t : ℂ}, IsIntegral ℤ t → IsIntegral ℤ (eval3C bC t) := fun {t} ht => by
        dsimp [eval3C, bC, Vec3.map]
        exact ((isIntegral_algebraMap (x := b.x)).add
          ((isIntegral_algebraMap (x := b.y)).mul ht)).add
            ((isIntegral_algebraMap (x := b.z)).mul (ht.pow 2))
      exact (((hint_u cr.root_eval_t1).mul (hb_int hint_t1)).add
        ((hint_u cr.root_eval_t2).mul (hb_int hint_t2))).add
          ((hint_u cr.root_eval_t3).mul (hb_int hint_t3))
  obtain ⟨n0, hn0⟩ := htr_int ⟨1, 0, 0⟩
  obtain ⟨n1, hn1⟩ := htr_int ⟨0, 1, 0⟩
  obtain ⟨n2, hn2⟩ := htr_int ⟨0, 0, 1⟩
  let e : Vec3 ℤ := adjMulVec g.traceMat ⟨n0, n1, n2⟩
  have he_Q : e.map (Int.castRingHom ℚ) = uQ.smul (g.discr : ℚ) := by
    have hmv : (g.traceMat.map (Int.castRingHom ℚ)).mulVec uQ = ⟨(n0 : ℚ), (n1 : ℚ), (n2 : ℚ)⟩ := by
      have h1 := g.traceMat_mulVec uQ
      have h1_0 : g.mul3 uQ ⟨1, 0, 0⟩ = uQ := g.mul3_one_right uQ
      rw [hn0, hn1, hn2]
      simpa [Vec3.map, h1_0] using h1
    have hadj := adjMulVec_mulVec (g.traceMat.map (Int.castRingHom ℚ)) uQ
    rw [hmv] at hadj
    have hdet_Q : (g.traceMat.map (Int.castRingHom ℚ)).det = (g.discr : ℚ) := by
      rw [← g.det_traceMat]; dsimp [Sym3.det, Sym3.map]; push_cast; ring
    rw [hdet_Q] at hadj
    have hlhs : adjMulVec (g.traceMat.map (Int.castRingHom ℚ)) ⟨(n0 : ℚ), (n1 : ℚ), (n2 : ℚ)⟩ =
        e.map (Int.castRingHom ℚ) := by
      ext <;> (dsimp [e, adjMulVec, Sym3.map, Vec3.map]; push_cast; ring)
    exact hlhs.symm.trans hadj
  have he_smul : e.smul m = u.smul g.discr := by
    have hscale : uQ.smul (m : ℚ) = u.map (Int.castRingHom ℚ) := by
      ext <;> (dsimp [uQ, Vec3.map, Vec3.smul]; exact mul_div_cancel₀ _ hmq)
    have hQ : (e.smul m).map (Int.castRingHom ℚ) = (u.smul g.discr).map (Int.castRingHom ℚ) := by
      have h1 : (e.smul m).map (Int.castRingHom ℚ) = (e.map (Int.castRingHom ℚ)).smul (m : ℚ) := by
        ext <;> simp [Vec3.smul, Vec3.map]
      rw [h1, he_Q]
      have h2 : (uQ.smul (g.discr : ℚ)).smul (m : ℚ) = (uQ.smul (m : ℚ)).smul (g.discr : ℚ) := by
        ext <;> dsimp [Vec3.smul] <;> ring
      rw [h2, hscale]
      ext <;> simp [Vec3.smul, Vec3.map]
    exact Vec3.ext
      (Int.cast_injective (congrArg Vec3.x hQ))
      (Int.cast_injective (congrArg Vec3.y hQ))
      (Int.cast_injective (congrArg Vec3.z hQ))
  have he_mem : e ∈ g.mu2Finset := by
    rw [mem_mu2Finset hg]
    have hmul_m : (g.mul3 e e).smul (m ^ 2) = (⟨g.discr ^ 2, 0, 0⟩ : Vec3 ℤ).smul (m ^ 2) := by
      calc
        (g.mul3 e e).smul (m ^ 2)
          = g.mul3 (e.smul m) (e.smul m) := by
              rw [g.mul3_smul_left, g.mul3_smul_right]; ext <;> dsimp [Vec3.smul] <;> ring
        _ = g.mul3 (u.smul g.discr) (u.smul g.discr) := by rw [he_smul]
        _ = (g.mul3 u u).smul (g.discr ^ 2) := by
              rw [g.mul3_smul_left, g.mul3_smul_right]; ext <;> dsimp [Vec3.smul] <;> ring
        _ = (⟨g.discr ^ 2, 0, 0⟩ : Vec3 ℤ).smul (m ^ 2) := by
              rw [hsq]; ext <;> dsimp [Vec3.smul] <;> ring
    have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
    exact Vec3.ext
      ((mul_left_injective₀ hm2) (by simpa [Vec3.smul] using congrArg Vec3.x hmul_m))
      ((mul_eq_zero.mp (by simpa [Vec3.smul] using congrArg Vec3.y hmul_m)).resolve_left hm2)
      ((mul_eq_zero.mp (by simpa [Vec3.smul] using congrArg Vec3.z hmul_m)).resolve_left hm2)
  exact ⟨e, he_mem, he_smul⟩

/-! ## Rational square-class equivalence `SqEquiv` in `K_g^× / (K_g^×)²` -/

/-- `α₁` and `α₂` lie in the same `(K_g)^×`-square-class: `m² • α₂ = α₁ * u²` with `m ≠ 0` and
`g.norm3 u ≠ 0`. -/
def SqEquiv (g : CubicSpec) (α1 α2 : Vec3 ℤ) : Prop :=
  ∃ (u : Vec3 ℤ) (m : ℤ), m ≠ 0 ∧ g.norm3 u ≠ 0 ∧
    α2.smul (m ^ 2) = g.mul3 α1 (g.mul3 u u)

lemma sqEquiv_refl (g : CubicSpec) (α : Vec3 ℤ) : g.SqEquiv α α :=
  ⟨⟨1, 0, 0⟩, 1, one_ne_zero, by simp [norm3_scalar],
   by rw [g.mul3_one_right, g.mul3_one_right]; ext <;> simp [Vec3.smul]⟩

lemma sqEquiv_symm {g : CubicSpec} {α1 α2 : Vec3 ℤ} (h : g.SqEquiv α1 α2) :
    g.SqEquiv α2 α1 := by
  obtain ⟨u, m, hm, hu_norm, heq⟩ := h
  refine ⟨(g.adj3 u).smul m, g.norm3 u, hu_norm, ?_, ?_⟩
  · rw [g.norm3_smul, g.norm3_adj3]
    exact mul_ne_zero (pow_ne_zero 3 hm) (pow_ne_zero 2 hu_norm)
  · have h1 : g.mul3 ((g.adj3 u).smul m) ((g.adj3 u).smul m) =
        (g.mul3 (g.adj3 u) (g.adj3 u)).smul (m ^ 2) := by
      rw [g.mul3_smul_left, g.mul3_smul_right]; ext <;> dsimp [Vec3.smul] <;> ring
    rw [h1, g.mul3_smul_right, ← g.mul3_smul_left, heq]
    have h2 : g.mul3 (g.mul3 u u) (g.mul3 (g.adj3 u) (g.adj3 u)) =
        ⟨(g.norm3 u) ^ 2, 0, 0⟩ := by
      calc
        g.mul3 (g.mul3 u u) (g.mul3 (g.adj3 u) (g.adj3 u))
          = g.mul3 (g.mul3 u (g.adj3 u)) (g.mul3 u (g.adj3 u)) := by
              ext <;> dsimp [mul3] <;> ring
        _ = g.mul3 ⟨g.norm3 u, 0, 0⟩ ⟨g.norm3 u, 0, 0⟩ := by rw [g.mul3_adj3]
        _ = ⟨(g.norm3 u) ^ 2, 0, 0⟩ := by ext <;> dsimp [mul3] <;> ring
    rw [g.mul3_assoc, h2, g.mul3_comm, g.mul3_scalar]

lemma sqEquiv_trans {g : CubicSpec} {α1 α2 α3 : Vec3 ℤ}
    (h12 : g.SqEquiv α1 α2) (h23 : g.SqEquiv α2 α3) :
    g.SqEquiv α1 α3 := by
  obtain ⟨u1, m1, hm1, hn1, he1⟩ := h12
  obtain ⟨u2, m2, hm2, hn2, he2⟩ := h23
  refine ⟨g.mul3 u1 u2, m1 * m2, mul_ne_zero hm1 hm2,
    by rw [g.norm3_mul3]; exact mul_ne_zero hn1 hn2, ?_⟩
  have hlhs : α3.smul ((m1 * m2) ^ 2) = (α3.smul (m2 ^ 2)).smul (m1 ^ 2) := by
    ext <;> dsimp [Vec3.smul] <;> ring
  rw [hlhs, he2, ← g.mul3_smul_left, he1]
  ext <;> dsimp [mul3] <;> ring

/-- If a nonzero-norm target `γ` lies in the square-classes of both `α₁` and `α₂`, then
`g.SqEquiv α₁ α₂`. -/
lemma sqEquiv_of_common {g : CubicSpec} {γ α1 α2 z1 z2 : Vec3 ℤ} {k1 k2 : ℤ}
    (hγ : g.norm3 γ ≠ 0) (hk1 : k1 ≠ 0) (hk2 : k2 ≠ 0)
    (he1 : γ.smul (k1 ^ 2) = g.mul3 α1 (g.mul3 z1 z1))
    (he2 : γ.smul (k2 ^ 2) = g.mul3 α2 (g.mul3 z2 z2)) :
    g.SqEquiv α1 α2 := by
  have hz1_norm : g.norm3 z1 ≠ 0 := by
    have hn := congrArg g.norm3 he1
    rw [g.norm3_smul, g.norm3_mul3, g.norm3_mul3] at hn
    intro h0; rw [h0, mul_zero, mul_zero] at hn
    exact mul_ne_zero (pow_ne_zero 3 (pow_ne_zero 2 hk1)) hγ hn
  have hz2_norm : g.norm3 z2 ≠ 0 := by
    have hn := congrArg g.norm3 he2
    rw [g.norm3_smul, g.norm3_mul3, g.norm3_mul3] at hn
    intro h0; rw [h0, mul_zero, mul_zero] at hn
    exact mul_ne_zero (pow_ne_zero 3 (pow_ne_zero 2 hk2)) hγ hn
  have h1 : g.SqEquiv α1 γ := ⟨z1, k1, hk1, hz1_norm, he1⟩
  have h2 : g.SqEquiv α2 γ := ⟨z2, k2, hk2, hz2_norm, he2⟩
  exact g.sqEquiv_trans h1 (g.sqEquiv_symm h2)

end CubicSpec

end BinaryCubicCampana
