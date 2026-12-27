/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.SmoothChowRing
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.NumericalPairing

/-! # The rational Chow ring and trace associativity of the intersection pairing

Extends the genuine Fulton diagonal Gysin intersection product on a smooth
scheme `s : X ⟶ Spec k` to rational Chow groups `ℚ ⊗[ℤ] CH_*(X)`, equips the
codimension-indexed direct sum with its canonical `DirectSum.GCommRing`
structure, and proves Frobenius trace associativity
`deg((x · y) · z) = deg(x · (y · z))` for the complementary intersection
degree pairing on any smooth proper scheme over a field of arbitrary
characteristic. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum

namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush
@[expose] public noncomputable section
universe u

/-- Right-curried rationalization of an integer bi-additive map. -/
def ratBilinearRight {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (F : A →+ B →+ C) : A →+ (ℚ ⊗[ℤ] B →ₗ[ℚ] ℚ ⊗[ℤ] C) where
  toFun a := ratMap (F a)
  map_zero' := by
    apply ratMap_ext_one
    intro b
    simp [ratMap]
  map_add' a₁ a₂ := by
    apply ratMap_ext_one
    intro b
    simp [ratMap]

/-- Extension of an integer bi-additive map to a `ℚ`-bilinear map on tensor products. -/
def ratBilinear {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (F : A →+ B →+ C) : ℚ ⊗[ℤ] A →ₗ[ℚ] ℚ ⊗[ℤ] B →ₗ[ℚ] ℚ ⊗[ℤ] C :=
  (ratBilinearRight F).toIntLinearMap.liftBaseChange ℚ

@[simp] theorem ratBilinear_tmul {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (F : A →+ B →+ C) (c c' : ℚ) (a : A) (b : B) :
    ratBilinear F (c ⊗ₜ[ℤ] a) (c' ⊗ₜ[ℤ] b) = (c * c') ⊗ₜ[ℤ] F a b := by
  simp [ratBilinear, ratBilinearRight, ratMap, TensorProduct.smul_tmul']

section Smooth
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (d : ℕ)
variable [SmoothOfRelativeDimension d s] [IsSeparated s] [LocallyOfFiniteType s] [QuasiCompact s]
variable [AlgebraicGeometry.IsNoetherian X]

local instance ratSquareNoetherian : AlgebraicGeometry.IsNoetherian (pullback s s) :=
  noetherianOverField (pullback.fst s s ≫ s)

/-- Changing the displayed intermediate exterior degree `n = p + q` in `intersectionAt`
does not alter the resulting Chow class. -/
theorem intersectionAt_congr_deg (p q r n₁ n₂ : ℤ)
    (e₁ : n₁ = p + q) (h₁ : n₁ = r + d) (e₂ : n₂ = p + q) (h₂ : n₂ = r + d)
    (a : ChowGroup (.ofField s) p) (b : ChowGroup (.ofField s) q) :
    intersectionAt s d p q r n₁ e₁ h₁ a b = intersectionAt s d p q r n₂ e₂ h₂ a b := by
  obtain rfl : n₁ = n₂ := e₁.trans e₂.symm
  rfl

/-- Bundled bi-additive homomorphism for the Fulton diagonal intersection `CH_p × CH_q → CH_r`
when `p + q = r + d`. -/
def intersectionHom (p q r : ℤ) (h : p + q = r + d) :
    ChowGroup (.ofField s) p →+ ChowGroup (.ofField s) q →+ ChowGroup (.ofField s) r :=
  (AddMonoidHom.compHom (diagonalPull s d r (p + q) h)).comp (chowExterior s s p q)

@[simp] theorem intersectionHom_apply (p q r : ℤ) (h : p + q = r + d)
    (a : ChowGroup (.ofField s) p) (b : ChowGroup (.ofField s) q) :
    intersectionHom s d p q r h a b = intersectionAt s d p q r (p + q) rfl h a b := rfl

theorem intersectionHom_eq_intersectionAt (p q r n : ℤ) (e : n = p + q) (h : n = r + d)
    (a : ChowGroup (.ofField s) p) (b : ChowGroup (.ofField s) q) :
    intersectionHom s d p q r (e.symm.trans h) a b = intersectionAt s d p q r n e h a b :=
  intersectionAt_congr_deg s d p q r (p + q) n rfl (e.symm.trans h) e h a b

theorem intersectionHom_comm (p q r : ℤ) (h : p + q = r + d) (h' : q + p = r + d)
    (a : ChowGroup (.ofField s) p) (b : ChowGroup (.ofField s) q) :
    intersectionHom s d p q r h a b = intersectionHom s d q p r h' b a :=
  (intersection_comm s d p q r (p + q) rfl (add_comm q p) h a b).trans
    (intersectionAt_congr_deg s d q p r (p + q) (q + p) (add_comm q p) h rfl h' b a)

theorem intersectionHom_assoc (p q r i j m : ℤ)
    (hpq : p + q = i + d) (hqr : q + r = j + d) (hA : i + r = m + d) (hB : p + j = m + d)
    (x : ChowGroup (.ofField s) p) (y : ChowGroup (.ofField s) q) (z : ChowGroup (.ofField s) r) :
    intersectionHom s d i r m hA (intersectionHom s d p q i hpq x y) z =
      intersectionHom s d p j m hB x (intersectionHom s d q r j hqr y z) := by
  have hL1 : intersectionHom s d p q i hpq x y =
      intersectionAt s d p q i (i + d) hpq.symm rfl x y :=
    intersectionAt_congr_deg s d p q i (p + q) (i + d) rfl hpq hpq.symm rfl x y
  have hR1 : intersectionHom s d q r j hqr y z =
      intersectionAt s d q r j (j + d) hqr.symm rfl y z :=
    intersectionAt_congr_deg s d q r j (q + r) (j + d) rfl hqr hqr.symm rfl y z
  rw [hL1, hR1]
  refine (intersectionAt_congr_deg s d i r m (i + r) (m + d) rfl hA hA.symm rfl _ z).trans ?_
  refine (intersection_assoc s d p q r i j m hpq.symm hqr.symm hA.symm hB.symm x y z).trans ?_
  exact intersectionAt_congr_deg s d p j m (m + d) (p + j) hB.symm rfl rfl hB x _

theorem intersectionHom_right_unit (p j : ℤ) (ej : j = d) (h : p + j = p + d)
    (x : ChowGroup (.ofField s) p) :
    intersectionHom s d p j p h x (fundamentalAt s d j ej) = x := by
  subst ej
  exact intersection_right_unit s d p x

theorem intersectionHom_left_unit (p j : ℤ) (ej : j = d) (h : j + p = p + d)
    (x : ChowGroup (.ofField s) p) :
    intersectionHom s d j p p h (fundamentalAt s d j ej) x = x := by
  subst ej
  exact (intersectionAt_congr_deg s d d p p (d + p) (p + d) rfl h (add_comm p d) rfl _ x).trans
    (intersection_left_unit s d p x)

/-- The `ℚ`-bilinear Fulton diagonal intersection product on genuine rational Chow groups. -/
def rationalIntersectionHom (p q r : ℤ) (h : p + q = r + d) :
    RationalChowGroup (.ofField s) p →ₗ[ℚ]
      RationalChowGroup (.ofField s) q →ₗ[ℚ] RationalChowGroup (.ofField s) r :=
  ratBilinear (intersectionHom s d p q r h)

@[simp] theorem rationalIntersectionHom_tmul (p q r : ℤ) (h : p + q = r + d)
    (c c' : ℚ) (a : ChowGroup (.ofField s) p) (b : ChowGroup (.ofField s) q) :
    rationalIntersectionHom s d p q r h (c ⊗ₜ[ℤ] a) (c' ⊗ₜ[ℤ] b) =
      (c * c') ⊗ₜ[ℤ] intersectionHom s d p q r h a b :=
  ratBilinear_tmul (intersectionHom s d p q r h) c c' a b

theorem rationalIntersectionHom_comm (p q r : ℤ) (h : p + q = r + d) (h' : q + p = r + d)
    (x : RationalChowGroup (.ofField s) p) (y : RationalChowGroup (.ofField s) q) :
    rationalIntersectionHom s d p q r h x y = rationalIntersectionHom s d q p r h' y x := by
  have eq : rationalIntersectionHom s d p q r h = (rationalIntersectionHom s d q p r h').flip := by
    apply ratMap_ext_one
    intro a
    apply ratMap_ext_one
    intro b
    simp [LinearMap.flip_apply, intersectionHom_comm s d p q r h h' a b]
  exact DFunLike.congr_fun (DFunLike.congr_fun eq x) y

theorem rationalIntersectionHom_assoc (p q r i j m : ℤ)
    (hpq : p + q = i + d) (hqr : q + r = j + d) (hA : i + r = m + d) (hB : p + j = m + d)
    (x : RationalChowGroup (.ofField s) p) (y : RationalChowGroup (.ofField s) q)
    (z : RationalChowGroup (.ofField s) r) :
    rationalIntersectionHom s d i r m hA (rationalIntersectionHom s d p q i hpq x y) z =
      rationalIntersectionHom s d p j m hB x (rationalIntersectionHom s d q r j hqr y z) := by
  have h1 : ∀ a : ChowGroup (.ofField s) p, ∀ b : ChowGroup (.ofField s) q,
      rationalIntersectionHom s d i r m hA
          (rationalIntersectionHom s d p q i hpq ((1 : ℚ) ⊗ₜ[ℤ] a) ((1 : ℚ) ⊗ₜ[ℤ] b)) =
        (rationalIntersectionHom s d p j m hB ((1 : ℚ) ⊗ₜ[ℤ] a)).comp
          (rationalIntersectionHom s d q r j hqr ((1 : ℚ) ⊗ₜ[ℤ] b)) := by
    intro a b
    apply ratMap_ext_one
    intro c
    simp [intersectionHom_assoc s d p q r i j m hpq hqr hA hB a b c]
  have h2 : ∀ a : ChowGroup (.ofField s) p,
      ((rationalIntersectionHom s d i r m hA).flip z).comp
          (rationalIntersectionHom s d p q i hpq ((1 : ℚ) ⊗ₜ[ℤ] a)) =
        (rationalIntersectionHom s d p j m hB ((1 : ℚ) ⊗ₜ[ℤ] a)).comp
          ((rationalIntersectionHom s d q r j hqr).flip z) := by
    intro a
    apply ratMap_ext_one
    intro b
    exact DFunLike.congr_fun (h1 a b) z
  have h3 :
      ((rationalIntersectionHom s d i r m hA).flip z).comp
          ((rationalIntersectionHom s d p q i hpq).flip y) =
        (rationalIntersectionHom s d p j m hB).flip
          (rationalIntersectionHom s d q r j hqr y z) := by
    apply ratMap_ext_one
    intro a
    exact DFunLike.congr_fun (h2 a) y
  exact DFunLike.congr_fun h3 x

/-- The fundamental class in `RationalChowGroup` transported to index `j = d`. -/
def rationalFundamentalAt (j : ℤ) (ej : j = d) : RationalChowGroup (.ofField s) j :=
  (1 : ℚ) ⊗ₜ[ℤ] fundamentalAt s d j ej

theorem rationalIntersectionHom_right_unit (p j : ℤ) (ej : j = d) (h : p + j = p + d)
    (x : RationalChowGroup (.ofField s) p) :
    rationalIntersectionHom s d p j p h x (rationalFundamentalAt s d j ej) = x := by
  have eq : (rationalIntersectionHom s d p j p h).flip (rationalFundamentalAt s d j ej) =
      LinearMap.id := by
    apply ratMap_ext_one
    intro a
    simp [LinearMap.flip_apply, rationalFundamentalAt, intersectionHom_right_unit s d p j ej h a]
  exact DFunLike.congr_fun eq x

theorem rationalIntersectionHom_left_unit (p j : ℤ) (ej : j = d) (h : j + p = p + d)
    (x : RationalChowGroup (.ofField s) p) :
    rationalIntersectionHom s d j p p h (rationalFundamentalAt s d j ej) x = x := by
  have eq : rationalIntersectionHom s d j p p h (rationalFundamentalAt s d j ej) =
      LinearMap.id := by
    apply ratMap_ext_one
    intro a
    simp [rationalFundamentalAt, intersectionHom_left_unit s d p j ej h a]
  exact DFunLike.congr_fun eq x

/-- Codimension-indexed rational Chow group `CH^i(X)_ℚ := CH_{d - i}(X)_ℚ`. -/
def RationalCodimGroup (i : ℤ) := RationalChowGroup (.ofField s) ((d : ℤ) - i)

instance (i : ℤ) : AddCommGroup (RationalCodimGroup s d i) :=
  inferInstanceAs (AddCommGroup (RationalChowGroup (.ofField s) ((d : ℤ) - i)))

instance (i : ℤ) : Module ℚ (RationalCodimGroup s d i) :=
  inferInstanceAs (Module ℚ (RationalChowGroup (.ofField s) ((d : ℤ) - i)))

/-- Codimension-graded `ℚ`-bilinear multiplication on `RationalCodimGroup`. -/
def rationalCodimMul (i j l : ℤ) (hl : l = i + j) :
    RationalCodimGroup s d i →ₗ[ℚ] RationalCodimGroup s d j →ₗ[ℚ] RationalCodimGroup s d l :=
  rationalIntersectionHom s d ((d : ℤ) - i) ((d : ℤ) - j) ((d : ℤ) - l) (by omega)

/-- The fundamental class `[X]_ℚ` in codimension `0`. -/
def rationalCodimOne : RationalCodimGroup s d 0 :=
  rationalFundamentalAt s d ((d : ℤ) - 0) (sub_zero _)

private theorem rationalCodimMul_homogeneous (i j l : ℤ) (e : l = i + j)
    (x : RationalCodimGroup s d i) (y : RationalCodimGroup s d j) :
    GradedMonoid.mk (i + j) (rationalCodimMul s d i j (i + j) rfl x y) =
      GradedMonoid.mk l (rationalCodimMul s d i j l e x y) := by
  subst e
  rfl

instance : GradedMonoid.GOne (RationalCodimGroup s d) := ⟨rationalCodimOne s d⟩
instance : GradedMonoid.GMul (RationalCodimGroup s d) :=
  ⟨fun {i j} x y ↦ rationalCodimMul s d i j (i + j) rfl x y⟩

instance rationalIntersectionGradedRing : DirectSum.GCommRing (RationalCodimGroup s d) where
  one_mul := by
    rintro ⟨i, x⟩
    exact (rationalCodimMul_homogeneous s d 0 i i (zero_add i).symm _ x).trans
      (congrArg (GradedMonoid.mk i)
        (rationalIntersectionHom_left_unit s d ((d : ℤ) - i) ((d : ℤ) - 0) (sub_zero _) (by omega) x))
  mul_one := by
    rintro ⟨i, x⟩
    exact (rationalCodimMul_homogeneous s d i 0 i (add_zero i).symm x _).trans
      (congrArg (GradedMonoid.mk i)
        (rationalIntersectionHom_right_unit s d ((d : ℤ) - i) ((d : ℤ) - 0) (sub_zero _) (by omega) x))
  mul_comm := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    refine (congrArg (GradedMonoid.mk (i + j)) ?_).trans
      (rationalCodimMul_homogeneous s d j i (i + j) (add_comm _ _) y x).symm
    exact rationalIntersectionHom_comm s d ((d : ℤ) - i) ((d : ℤ) - j) ((d : ℤ) - (i + j))
      (by omega) (by omega) x y
  mul_assoc := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨l, z⟩
    refine (rationalCodimMul_homogeneous s d (i + j) l (i + (j + l)) (add_assoc ..).symm _ z).trans ?_
    apply congrArg (GradedMonoid.mk (i + (j + l)))
    exact rationalIntersectionHom_assoc s d
      ((d : ℤ) - i) ((d : ℤ) - j) ((d : ℤ) - l)
      ((d : ℤ) - (i + j)) ((d : ℤ) - (j + l)) ((d : ℤ) - (i + (j + l)))
      (by omega) (by omega) (by omega) (by omega) x y z
  zero_mul _ _ y := by simp [GradedMonoid.GMul.mul]
  mul_zero _ _ x := by simp [GradedMonoid.GMul.mul]
  add_mul _ _ x y z := by simp [GradedMonoid.GMul.mul]
  mul_add _ _ x y z := by simp [GradedMonoid.GMul.mul]
  natCast n := n • rationalCodimOne s d
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ _
  intCast n := n • rationalCodimOne s d
  intCast_ofNat n := by simp
  intCast_negSucc_ofNat n := by simp

/-- The rational Chow ring `⨁ i : ℤ, CH^i(X)_ℚ` of a smooth scheme. -/
abbrev rationalChowRing := ⨁ i : ℤ, RationalCodimGroup s d i

end Smooth

section Proper
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
variable (d : ℕ) [SmoothOfRelativeDimension d s] [AlgebraicGeometry.IsNoetherian X]

/-- Integral trace associativity: `deg((x · y) · z) = deg(x · (y · z))`. -/
theorem intersectionDegree_assoc (p q r i j : ℤ)
    (hpq : p + q = i + d) (hqr : q + r = j + d) (hir : i + r = d) (hpj : p + j = d)
    (x : ChowGroup (.ofField s) p) (y : ChowGroup (.ofField s) q) (z : ChowGroup (.ofField s) r) :
    intersectionDegree s d i r hir (intersectionHom s d p q i hpq x y) z =
      intersectionDegree s d p j hpj x (intersectionHom s d q r j hqr y z) := by
  rw [intersectionDegree_common s d i r (i + r) hir rfl (by omega),
      intersectionDegree_common s d p j (p + j) hpj rfl (by omega)]
  exact congrArg (chowDegree s)
    (intersectionHom_assoc s d p q r i j 0 hpq hqr (by omega) (by omega) x y z)

/-- Frobenius trace associativity of the rational intersection degree pairing on any
smooth proper scheme over an arbitrary field: `deg((x · y) · z) = deg(x · (y · z))`. -/
theorem rationalIntersectionDegree_assoc (p q r i j : ℤ)
    (hpq : p + q = i + d) (hqr : q + r = j + d) (hir : i + r = d) (hpj : p + j = d)
    (x : RationalChowGroup (.ofField s) p) (y : RationalChowGroup (.ofField s) q)
    (z : RationalChowGroup (.ofField s) r) :
    rationalIntersectionDegree s d i r hir (rationalIntersectionHom s d p q i hpq x y) z =
      rationalIntersectionDegree s d p j hpj x (rationalIntersectionHom s d q r j hqr y z) := by
  have h1 : ∀ a : ChowGroup (.ofField s) p, ∀ b : ChowGroup (.ofField s) q,
      rationalIntersectionDegree s d i r hir
          (rationalIntersectionHom s d p q i hpq ((1 : ℚ) ⊗ₜ[ℤ] a) ((1 : ℚ) ⊗ₜ[ℤ] b)) =
        (rationalIntersectionDegree s d p j hpj ((1 : ℚ) ⊗ₜ[ℤ] a)).comp
          (rationalIntersectionHom s d q r j hqr ((1 : ℚ) ⊗ₜ[ℤ] b)) := by
    intro a b
    apply ratMap_ext_one
    intro c
    simp [intersectionDegree_assoc s d p q r i j hpq hqr hir hpj a b c]
  have h2 : ∀ a : ChowGroup (.ofField s) p,
      ((rationalIntersectionDegree s d i r hir).flip z).comp
          (rationalIntersectionHom s d p q i hpq ((1 : ℚ) ⊗ₜ[ℤ] a)) =
        (rationalIntersectionDegree s d p j hpj ((1 : ℚ) ⊗ₜ[ℤ] a)).comp
          ((rationalIntersectionHom s d q r j hqr).flip z) := by
    intro a
    apply ratMap_ext_one
    intro b
    exact DFunLike.congr_fun (h1 a b) z
  have h3 :
      ((rationalIntersectionDegree s d i r hir).flip z).comp
          ((rationalIntersectionHom s d p q i hpq).flip y) =
        (rationalIntersectionDegree s d p j hpj).flip
          (rationalIntersectionHom s d q r j hqr y z) := by
    apply ratMap_ext_one
    intro a
    exact DFunLike.congr_fun (h2 a) y
  exact DFunLike.congr_fun h3 x

end Proper

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
