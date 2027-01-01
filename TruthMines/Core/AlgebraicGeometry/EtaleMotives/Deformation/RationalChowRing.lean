/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.SmoothChowRing
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RationalChowQuotient
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Algebra.Basic

/-! # The rational Chow ring and its integral coefficient map

Extends the genuine Fulton diagonal Gysin intersection product on a smooth
scheme `s : X ⟶ Spec k` to rational Chow groups `ℚ ⊗[ℤ] CH_*(X)`, equips the
codimension-indexed direct sum with its canonical commutative graded rational algebra, on a separated smooth scheme of finite type over an arbitrary field.
Its compatibility with the complementary degree pairing on proper schemes
is established in NumericalChowRing. -/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush
@[expose] public noncomputable section
universe u

section AbstractRatBilinear

/-- Right-curried rationalization of an integer bi-additive map. -/
def ratBilinearRight {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (F : A →+ B →+ C) : A →+ (ℚ ⊗[ℤ] B →ₗ[ℚ] ℚ ⊗[ℤ] C) where
  toFun a := ratMap (F a)
  map_zero' := by
    apply ratMap_ext_one
    intro b
    simp [ratMap, TensorProduct.tmul_zero]
  map_add' a₁ a₂ := by
    apply ratMap_ext_one
    intro b
    simp [ratMap, TensorProduct.tmul_add]

/-- Extension of an integer bi-additive map to a `ℚ`-bilinear map on tensor products. -/
def ratBilinear {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (F : A →+ B →+ C) : ℚ ⊗[ℤ] A →ₗ[ℚ] ℚ ⊗[ℤ] B →ₗ[ℚ] ℚ ⊗[ℤ] C :=
  (ratBilinearRight F).toIntLinearMap.liftBaseChange ℚ

@[simp] theorem ratBilinear_tmul {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (F : A →+ B →+ C) (c c' : ℚ) (a : A) (b : B) :
    ratBilinear F (c ⊗ₜ[ℤ] a) (c' ⊗ₜ[ℤ] b) = (c * c') ⊗ₜ[ℤ] F a b := by
  simp [ratBilinear, ratBilinearRight, ratMap, TensorProduct.smul_tmul']

theorem ratBilinear_comm {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (F : A →+ B →+ C) (G : B →+ A →+ C) (hFG : ∀ a b, F a b = G b a)
    (x : ℚ ⊗[ℤ] A) (y : ℚ ⊗[ℤ] B) :
    ratBilinear F x y = ratBilinear G y x := by
  have eq : ratBilinear F = (ratBilinear G).flip := by
    apply ratMap_ext_one
    intro a
    apply ratMap_ext_one
    intro b
    simp [LinearMap.flip_apply, hFG a b]
  exact DFunLike.congr_fun (DFunLike.congr_fun eq x) y

theorem ratBilinear_assoc {A B C I J M : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup I] [AddCommGroup J] [AddCommGroup M]
    (F₁ : A →+ B →+ I) (F₂ : I →+ C →+ M)
    (G₁ : B →+ C →+ J) (G₂ : A →+ J →+ M)
    (h : ∀ a b c, F₂ (F₁ a b) c = G₂ a (G₁ b c))
    (x : ℚ ⊗[ℤ] A) (y : ℚ ⊗[ℤ] B) (z : ℚ ⊗[ℤ] C) :
    ratBilinear F₂ (ratBilinear F₁ x y) z = ratBilinear G₂ x (ratBilinear G₁ y z) := by
  have h1 : ∀ (a : A) (b : B),
      ratBilinear F₂ (ratBilinear F₁ ((1 : ℚ) ⊗ₜ[ℤ] a) ((1 : ℚ) ⊗ₜ[ℤ] b)) =
        (ratBilinear G₂ ((1 : ℚ) ⊗ₜ[ℤ] a)).comp (ratBilinear G₁ ((1 : ℚ) ⊗ₜ[ℤ] b)) := by
    intro a b
    apply ratMap_ext_one
    intro c
    simp [h a b c]
  have h2 : ∀ a : A,
      ((ratBilinear F₂).flip z).comp (ratBilinear F₁ ((1 : ℚ) ⊗ₜ[ℤ] a)) =
        (ratBilinear G₂ ((1 : ℚ) ⊗ₜ[ℤ] a)).comp ((ratBilinear G₁).flip z) := by
    intro a
    apply ratMap_ext_one
    intro b
    exact DFunLike.congr_fun (h1 a b) z
  have h3 :
      ((ratBilinear F₂).flip z).comp ((ratBilinear F₁).flip y) =
        (ratBilinear G₂).flip (ratBilinear G₁ y z) := by
    apply ratMap_ext_one
    intro a
    exact DFunLike.congr_fun (h2 a) y
  exact DFunLike.congr_fun h3 x

theorem ratBilinear_right_unit {A U : Type*} [AddCommGroup A] [AddCommGroup U]
    (F : A →+ U →+ A) (u : U) (hu : ∀ a, F a u = a) (x : ℚ ⊗[ℤ] A) :
    ratBilinear F x ((1 : ℚ) ⊗ₜ[ℤ] u) = x := by
  have eq : (ratBilinear F).flip ((1 : ℚ) ⊗ₜ[ℤ] u) = LinearMap.id := by
    apply ratMap_ext_one
    intro a
    simp [LinearMap.flip_apply, hu a]
  exact DFunLike.congr_fun eq x

theorem ratBilinear_left_unit {A U : Type*} [AddCommGroup A] [AddCommGroup U]
    (F : U →+ A →+ A) (u : U) (hu : ∀ a, F u a = a) (x : ℚ ⊗[ℤ] A) :
    ratBilinear F ((1 : ℚ) ⊗ₜ[ℤ] u) x = x := by
  have eq : ratBilinear F ((1 : ℚ) ⊗ₜ[ℤ] u) = LinearMap.id := by
    apply ratMap_ext_one
    intro a
    simp [hu a]
  exact DFunLike.congr_fun eq x

theorem ratBilinear_degree_assoc {A B C I J : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup I] [AddCommGroup J]
    (F₁ : A →+ B →+ I) (P₁ : ℚ ⊗[ℤ] I →ₗ[ℚ] ℚ ⊗[ℤ] C →ₗ[ℚ] ℚ)
    (G₁ : B →+ C →+ J) (P₂ : ℚ ⊗[ℤ] A →ₗ[ℚ] ℚ ⊗[ℤ] J →ₗ[ℚ] ℚ)
    (h : ∀ a b c,
      P₁ ((1 : ℚ) ⊗ₜ[ℤ] F₁ a b) ((1 : ℚ) ⊗ₜ[ℤ] c) =
        P₂ ((1 : ℚ) ⊗ₜ[ℤ] a) ((1 : ℚ) ⊗ₜ[ℤ] G₁ b c))
    (x : ℚ ⊗[ℤ] A) (y : ℚ ⊗[ℤ] B) (z : ℚ ⊗[ℤ] C) :
    P₁ (ratBilinear F₁ x y) z = P₂ x (ratBilinear G₁ y z) := by
  have h1 : ∀ (a : A) (b : B),
      P₁ (ratBilinear F₁ ((1 : ℚ) ⊗ₜ[ℤ] a) ((1 : ℚ) ⊗ₜ[ℤ] b)) =
        (P₂ ((1 : ℚ) ⊗ₜ[ℤ] a)).comp (ratBilinear G₁ ((1 : ℚ) ⊗ₜ[ℤ] b)) := by
    intro a b
    apply ratMap_ext_one
    intro c
    simp [h a b c]
  have h2 : ∀ a : A,
      (P₁.flip z).comp (ratBilinear F₁ ((1 : ℚ) ⊗ₜ[ℤ] a)) =
        (P₂ ((1 : ℚ) ⊗ₜ[ℤ] a)).comp ((ratBilinear G₁).flip z) := by
    intro a
    apply ratMap_ext_one
    intro b
    exact DFunLike.congr_fun (h1 a b) z
  have h3 :
      (P₁.flip z).comp ((ratBilinear F₁).flip y) =
        P₂.flip (ratBilinear G₁ y z) := by
    apply ratMap_ext_one
    intro a
    exact DFunLike.congr_fun (h2 a) y
  exact DFunLike.congr_fun h3 x

end AbstractRatBilinear

private theorem prop_irrel_eq₂ {α : Sort*} {P Q : Prop} (F : P → Q → α)
    (p₁ p₂ : P) (q₁ q₂ : Q) :
    F p₁ q₁ = F p₂ q₂ := rfl

section Smooth
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (d : ℕ)
variable [SmoothOfRelativeDimension d s] [IsSeparated s] [LocallyOfFiniteType s] [QuasiCompact s]
variable [_root_.AlgebraicGeometry.IsNoetherian X]

attribute [local instance] squareNoetherian

/-- Changing the displayed intermediate exterior degree `n = p + q` in `intersectionAt`
does not alter the resulting Chow class. -/
theorem intersectionAt_congr_deg (p q r n₁ n₂ : ℤ)
    (e₁ : n₁ = p + q) (h₁ : n₁ = r + d) (e₂ : n₂ = p + q) (h₂ : n₂ = r + d)
    (a : ChowGroup (.ofField s) p) (b : ChowGroup (.ofField s) q) :
    intersectionAt s d p q r n₁ e₁ h₁ a b = intersectionAt s d p q r n₂ e₂ h₂ a b := by
  obtain rfl : n₁ = n₂ := e₁.trans e₂.symm
  exact prop_irrel_eq₂ (fun e h ↦ intersectionAt s d p q r n₁ e h a b) e₁ e₂ h₁ h₂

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
  (intersection_comm s d p q r (p + q) rfl (add_comm p q) h a b).trans
    (intersectionAt_congr_deg s d q p r (p + q) (q + p) (add_comm p q) h rfl h' b a)

theorem intersectionHom_assoc (p q r i j m : ℤ)
    (hpq : p + q = i + d) (hqr : q + r = j + d) (hA : i + r = m + d) (hB : p + j = m + d)
    (x : ChowGroup (.ofField s) p) (y : ChowGroup (.ofField s) q) (z : ChowGroup (.ofField s) r) :
    intersectionHom s d i r m hA (intersectionHom s d p q i hpq x y) z =
      intersectionHom s d p j m hB x (intersectionHom s d q r j hqr y z) := by
  let uL := intersectionAt s d p q i (i + d) hpq.symm rfl x y
  let uR := intersectionAt s d q r j (j + d) hqr.symm rfl y z
  have hL1 : intersectionHom s d p q i hpq x y = uL :=
    (intersectionHom_apply s d p q i hpq x y).trans
      (intersectionAt_congr_deg s d p q i (p + q) (i + d) rfl hpq hpq.symm rfl x y)
  have hR1 : intersectionHom s d q r j hqr y z = uR :=
    (intersectionHom_apply s d q r j hqr y z).trans
      (intersectionAt_congr_deg s d q r j (q + r) (j + d) rfl hqr hqr.symm rfl y z)
  refine (congrArg (fun u ↦ intersectionHom s d i r m hA u z) hL1).trans ?_
  refine (intersectionHom_apply s d i r m hA uL z).trans ?_
  refine (intersectionAt_congr_deg s d i r m (i + r) (m + d) rfl hA hA.symm rfl uL z).trans ?_
  refine (intersection_assoc s d p q r i j m hpq.symm hqr.symm hA.symm hB.symm x y z).trans ?_
  refine (intersectionAt_congr_deg s d p j m (m + d) (p + j) hB.symm rfl rfl hB x uR).trans ?_
  refine (intersectionHom_apply s d p j m hB x uR).symm.trans ?_
  exact congrArg (intersectionHom s d p j m hB x) hR1.symm

-- Separate the dependent index conversion from the bundled map
-- application, so the kernel does not unfold the geometric intersection.
private theorem intersectionAt_right_unit_transport (p j : ℤ) (ej : j = d) (hp : p + d = p + j)
    (x : ChowGroup (.ofField s) p) :
    intersectionAt s d p j p (p + d) hp rfl x (fundamentalAt s d j ej) = x := by
  subst j
  exact intersection_right_unit s d p x

theorem intersectionHom_right_unit (p j : ℤ) (ej : j = d) (h : p + j = p + d)
    (x : ChowGroup (.ofField s) p) :
    intersectionHom s d p j p h x (fundamentalAt s d j ej) = x :=
  (intersectionHom_apply s d p j p h x (fundamentalAt s d j ej)).trans
    ((intersectionAt_congr_deg s d p j p (p + j) (p + d) rfl h h.symm rfl x
      (fundamentalAt s d j ej)).trans
      (intersectionAt_right_unit_transport s d p j ej h.symm x))

theorem intersectionHom_left_unit (p j : ℤ) (ej : j = d) (h : j + p = p + d)
    (x : ChowGroup (.ofField s) p) :
    intersectionHom s d j p p h (fundamentalAt s d j ej) x = x := by
  subst j
  exact (intersectionHom_eq_intersectionAt s d d p p (p+d) (by omega) rfl
    (smoothFundamentalClass s d) x).trans (intersection_left_unit s d p x)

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
    rationalIntersectionHom s d p q r h x y = rationalIntersectionHom s d q p r h' y x :=
  ratBilinear_comm (intersectionHom s d p q r h) (intersectionHom s d q p r h')
    (intersectionHom_comm s d p q r h h') x y

theorem rationalIntersectionHom_assoc (p q r i j m : ℤ)
    (hpq : p + q = i + d) (hqr : q + r = j + d) (hA : i + r = m + d) (hB : p + j = m + d)
    (x : RationalChowGroup (.ofField s) p) (y : RationalChowGroup (.ofField s) q)
    (z : RationalChowGroup (.ofField s) r) :
    rationalIntersectionHom s d i r m hA (rationalIntersectionHom s d p q i hpq x y) z =
      rationalIntersectionHom s d p j m hB x (rationalIntersectionHom s d q r j hqr y z) :=
  ratBilinear_assoc
    (intersectionHom s d p q i hpq) (intersectionHom s d i r m hA)
    (intersectionHom s d q r j hqr) (intersectionHom s d p j m hB)
    (intersectionHom_assoc s d p q r i j m hpq hqr hA hB) x y z

/-- The fundamental class in `RationalChowGroup` transported to index `j = d`. -/
def rationalFundamentalAt (j : ℤ) (ej : j = d) : RationalChowGroup (.ofField s) j :=
  (1 : ℚ) ⊗ₜ[ℤ] fundamentalAt s d j ej

theorem rationalIntersectionHom_right_unit (p j : ℤ) (ej : j = d) (h : p + j = p + d)
    (x : RationalChowGroup (.ofField s) p) :
    rationalIntersectionHom s d p j p h x (rationalFundamentalAt s d j ej) = x :=
  ratBilinear_right_unit (intersectionHom s d p j p h) (fundamentalAt s d j ej)
    (intersectionHom_right_unit s d p j ej h) x

theorem rationalIntersectionHom_left_unit (p j : ℤ) (ej : j = d) (h : j + p = p + d)
    (x : RationalChowGroup (.ofField s) p) :
    rationalIntersectionHom s d j p p h (rationalFundamentalAt s d j ej) x = x :=
  ratBilinear_left_unit (intersectionHom s d j p p h) (fundamentalAt s d j ej)
    (intersectionHom_left_unit s d p j ej h) x

omit [SmoothOfRelativeDimension d s] [IsSeparated s] [QuasiCompact s] in
/-- Dimension-reindexed rational Chow group `CH_{d-i}(X)_ℚ`. When `d` is
the constant relative dimension of the scheme, this is the usual codimension
group `CH^i(X)_ℚ`. -/
def RationalCodimGroup (i : ℤ) := RationalChowGroup (.ofField s) ((d : ℤ) - i)

omit [SmoothOfRelativeDimension d s] [IsSeparated s] [QuasiCompact s] in
instance (i : ℤ) : AddCommGroup (RationalCodimGroup s d i) :=
  inferInstanceAs (AddCommGroup (RationalChowGroup (.ofField s) ((d : ℤ) - i)))

omit [SmoothOfRelativeDimension d s] [IsSeparated s] [QuasiCompact s] in
instance (i : ℤ) : Module ℚ (RationalCodimGroup s d i) :=
  inferInstanceAs (Module ℚ (RationalChowGroup (.ofField s) ((d : ℤ) - i)))

/-- Codimension-graded multiplication on `RationalCodimGroup`. -/
def rationalCodimMul (i j l : ℤ) (_hl : l = i + j) (h : ((d : ℤ) - i) + ((d : ℤ) - j) = ((d : ℤ) - l) + d)
    (x : RationalCodimGroup s d i) (y : RationalCodimGroup s d j) : RationalCodimGroup s d l :=
  rationalIntersectionHom s d ((d : ℤ) - i) ((d : ℤ) - j) ((d : ℤ) - l) h x y

/-- The fundamental class `[X]_ℚ` in codimension `0`. -/
def rationalCodimOne : RationalCodimGroup s d 0 :=
  rationalFundamentalAt s d ((d : ℤ) - 0) (sub_zero _)

private theorem rationalCodimMul_homogeneous (i j l : ℤ) (e : l = i + j)
    (h1 : ((d : ℤ) - i) + ((d : ℤ) - j) = ((d : ℤ) - (i + j)) + d)
    (h2 : ((d : ℤ) - i) + ((d : ℤ) - j) = ((d : ℤ) - l) + d)
    (x : RationalCodimGroup s d i) (y : RationalCodimGroup s d j) :
    GradedMonoid.mk (i + j) (rationalCodimMul s d i j (i + j) rfl h1 x y) =
      GradedMonoid.mk l (rationalCodimMul s d i j l e h2 x y) := by
  subst e
  exact prop_irrel_eq₂ (fun e' h' ↦ GradedMonoid.mk (i + j) (rationalCodimMul s d i j (i + j) e' h' x y))
    rfl rfl h1 h2

instance : GradedMonoid.GOne (RationalCodimGroup s d) := ⟨rationalCodimOne s d⟩

instance : GradedMonoid.GMul (RationalCodimGroup s d) :=
  ⟨fun {i j} x y ↦ rationalCodimMul s d i j (i + j) rfl (by omega) x y⟩

private theorem rational_gmul_one_left (i : ℤ) (x : RationalCodimGroup s d i) :
    GradedMonoid.mk (0 + i)
        (GradedMonoid.GMul.mul (GradedMonoid.GOne.one (A := RationalCodimGroup s d)) x) =
      GradedMonoid.mk i x :=
  (rationalCodimMul_homogeneous s d 0 i i (zero_add i).symm _ (by omega) _ x).trans
    (congrArg (GradedMonoid.mk i)
      (rationalIntersectionHom_left_unit s d ((d : ℤ) - i) ((d : ℤ) - 0) (sub_zero _) (by omega) x))

private theorem rational_gmul_comm (i j : ℤ)
    (x : RationalCodimGroup s d i) (y : RationalCodimGroup s d j) :
    GradedMonoid.mk (i + j) (GradedMonoid.GMul.mul x y) =
      GradedMonoid.mk (j + i) (GradedMonoid.GMul.mul y x) := by
  refine (congrArg (GradedMonoid.mk (i + j)) ?_).trans
    (rationalCodimMul_homogeneous s d j i (i + j) (add_comm _ _) _ (by omega) y x).symm
  exact rationalIntersectionHom_comm s d ((d : ℤ) - i) ((d : ℤ) - j) ((d : ℤ) - (i + j))
    _ (by omega) x y

instance rationalIntersectionGradedRing : DirectSum.GCommRing (RationalCodimGroup s d) where
  one_mul := by
    rintro ⟨i, x⟩
    exact rational_gmul_one_left s d i x
  mul_one := by
    rintro ⟨i, x⟩
    exact (rational_gmul_comm s d i 0 x GradedMonoid.GOne.one).trans
      (rational_gmul_one_left s d i x)
  mul_comm := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    exact rational_gmul_comm s d i j x y
  mul_assoc := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨l, z⟩
    refine (rationalCodimMul_homogeneous s d (i + j) l (i + (j + l)) (add_assoc ..).symm _ (by omega) _ z).trans ?_
    apply congrArg (GradedMonoid.mk (i + (j + l)))
    exact rationalIntersectionHom_assoc s d
      ((d : ℤ) - i) ((d : ℤ) - j) ((d : ℤ) - l)
      ((d : ℤ) - (i + j)) ((d : ℤ) - (j + l)) ((d : ℤ) - (i + (j + l)))
      _ (by omega) _ (by omega) x y z
  zero_mul {i j} y :=
    DFunLike.congr_fun
      (map_zero (rationalIntersectionHom s d ((d : ℤ) - i) ((d : ℤ) - j) ((d : ℤ) - (i + j)) (by omega))) y
  mul_zero {i j} x :=
    map_zero (rationalIntersectionHom s d ((d : ℤ) - i) ((d : ℤ) - j) ((d : ℤ) - (i + j)) (by omega) x)
  add_mul {i j} x y z :=
    DFunLike.congr_fun
      (map_add (rationalIntersectionHom s d ((d : ℤ) - i) ((d : ℤ) - j) ((d : ℤ) - (i + j)) (by omega)) x y) z
  mul_add {i j} x y z :=
    map_add (rationalIntersectionHom s d ((d : ℤ) - i) ((d : ℤ) - j) ((d : ℤ) - (i + j)) (by omega) x) y z
  natCast n := n • rationalCodimOne s d
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ _
  intCast n := n • rationalCodimOne s d
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc_ofNat n := negSucc_zsmul _ n

omit [SmoothOfRelativeDimension d s] [IsSeparated s] [QuasiCompact s] in
/-- The rational Chow ring `⨁ i : ℤ, CH^i(X)_ℚ` of a smooth scheme. -/
abbrev rationalChowRing := ⨁ i : ℤ, RationalCodimGroup s d i

end Smooth


section SmoothRationalAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
variable [IsSeparated s] [LocallyOfFiniteType s] [QuasiCompact s]
variable [_root_.AlgebraicGeometry.IsNoetherian X] (d : ℕ) [SmoothOfRelativeDimension d s]

theorem rationalCodimMul_smul_left (i j : ℤ) (c : ℚ)
    (x : RationalCodimGroup s d i) (y : RationalCodimGroup s d j) :
    rationalCodimMul s d i j (i + j) rfl (by omega) (c • x) y =
      c • rationalCodimMul s d i j (i + j) rfl (by omega) x y := by
  change rationalIntersectionHom s d ((d : ℤ) - i) ((d : ℤ) - j)
      ((d : ℤ) - (i + j)) _ (c • x) y =
    c • rationalIntersectionHom s d ((d : ℤ) - i) ((d : ℤ) - j)
      ((d : ℤ) - (i + j)) _ x y
  rw [map_smul, LinearMap.smul_apply]

theorem rationalChowRing_smul_mul_assoc (c : ℚ) (x y : rationalChowRing s d) :
    (c • x) * y = c • (x * y) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [smul_zero, zero_mul]
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp only [mul_zero, smul_zero]
    | of j b =>
      rw [← DirectSum.of_smul, DirectSum.of_mul_of, DirectSum.of_mul_of, ← DirectSum.of_smul]
      exact congrArg (DirectSum.of (RationalCodimGroup s d) (i + j))
        (rationalCodimMul_smul_left s d i j c a b)
    | add y₁ y₂ hy₁ hy₂ => rw [mul_add, mul_add, smul_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => rw [smul_add, add_mul, add_mul, smul_add, hx₁, hx₂]

theorem rationalChowRing_mul_smul_comm (c : ℚ) (x y : rationalChowRing s d) :
    x * (c • y) = c • (x * y) := by
  rw [mul_comm, rationalChowRing_smul_mul_assoc, mul_comm]

/-- Canonical `ℚ`-algebra structure on the Fulton diagonal `rationalChowRing s d`
of a smooth scheme. -/
instance rationalChowRingAlgebra : Algebra ℚ (rationalChowRing s d) :=
  Algebra.ofModule (rationalChowRing_smul_mul_assoc s d) (rationalChowRing_mul_smul_comm s d)

theorem of_rationalCodimMul_eq (i j l : ℤ) (hl : l = i + j)
    (h : ((d : ℤ) - i) + ((d : ℤ) - j) = ((d : ℤ) - l) + d)
    (x : RationalCodimGroup s d i) (y : RationalCodimGroup s d j) :
    DirectSum.of (RationalCodimGroup s d) i x *
        DirectSum.of (RationalCodimGroup s d) j y =
      DirectSum.of (RationalCodimGroup s d) l (rationalCodimMul s d i j l hl h x y) := by
  rw [DirectSum.of_mul_of]
  change DirectSum.of (RationalCodimGroup s d) (i + j)
      (rationalCodimMul s d i j (i + j) rfl _ x y) = _
  subst hl
  rfl

/-- The homogeneous tensor coefficient map, assembled additively. -/
def integralToRationalAdd : chowRing s d →+ rationalChowRing s d :=
  DirectSum.toAddMonoid fun i =>
    (DirectSum.of (RationalCodimGroup s d) i).comp
      (TensorProduct.mk ℤ ℚ (codimensionGroup s d i) 1).toAddMonoidHom

@[simp] theorem integralToRationalAdd_of (i : ℤ) (x : codimensionGroup s d i) :
    integralToRationalAdd s d (DirectSum.of (codimensionGroup s d) i x) =
      DirectSum.of (RationalCodimGroup s d) i ((1 : ℚ) ⊗ₜ[ℤ] x) :=
  DirectSum.toAddMonoid_of _ _ _

theorem integralToRationalAdd_one : integralToRationalAdd s d 1 = 1 := by
  rw [← chowRing_of_fundamental, integralToRationalAdd_of]
  rfl

theorem integralToRationalAdd_mul (x y : chowRing s d) :
    integralToRationalAdd s d (x * y) =
      integralToRationalAdd s d x * integralToRationalAdd s d y := by
  induction x using DirectSum.induction_on with
  | zero => simp only [zero_mul,map_zero]
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp only [mul_zero,map_zero]
    | of j b =>
      rw [chowRing_of_mul,integralToRationalAdd_of,integralToRationalAdd_of,integralToRationalAdd_of,
        of_rationalCodimMul_eq s d i j (i+j) rfl (by omega)]
      apply congrArg (DirectSum.of (RationalCodimGroup s d) (i+j))
      change (1:ℚ) ⊗ₜ[ℤ] codimensionMul s d i j (i+j) rfl a b =
        rationalIntersectionHom s d ((d:ℤ)-i) ((d:ℤ)-j) ((d:ℤ)-(i+j)) (by omega)
          ((1:ℚ) ⊗ₜ[ℤ] a) ((1:ℚ) ⊗ₜ[ℤ] b)
      rw [rationalIntersectionHom_tmul,one_mul]
      exact congrArg (fun z ↦ (1:ℚ) ⊗ₜ[ℤ] z)
        (intersectionHom_eq_intersectionAt s d ((d:ℤ)-i) ((d:ℤ)-j) ((d:ℤ)-(i+j))
          ((d:ℤ)-(i+j)+d) (by omega) rfl a b).symm
    | add a b ha hb => rw [mul_add,map_add,map_add,ha,hb,mul_add]
  | add a b ha hb => rw [add_mul,map_add,map_add,ha,hb,add_mul]

/-- The geometric integral Chow ring maps to its rational coefficient
Chow algebra, by the natural coefficient map on homogeneous components. -/
def integralToRational : chowRing s d →+* rationalChowRing s d where
  toFun := integralToRationalAdd s d
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := integralToRationalAdd_one s d
  map_mul' := integralToRationalAdd_mul s d

@[simp] theorem integralToRational_of (i : ℤ) (x : codimensionGroup s d i) :
    integralToRational s d (DirectSum.of (codimensionGroup s d) i x) =
      DirectSum.of (RationalCodimGroup s d) i ((1 : ℚ) ⊗ₜ[ℤ] x) :=
  integralToRationalAdd_of s d i x

end SmoothRationalAlgebra

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
