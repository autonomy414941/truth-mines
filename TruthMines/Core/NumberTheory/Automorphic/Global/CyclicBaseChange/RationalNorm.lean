/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.MatrixHilbert90
public import TruthMines.Core.LinearAlgebra.Matrix.CyclicMatrixForm
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.MatrixPolynomialAlgebra
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Order.Setoid.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Rational conjugacy and the cyclic base-change norm

Arthur–Clozel, *Simple Algebras, Base Change*, I Lemma 1.1:
ordinary norm conjugacy and twisted conjugacy for the actual general
linear group of a cyclic extension, including non-semisimple matrices.
The rational representative uses Frobenius invariant factors, and
the twisted intertwiners use the existing semilinear fixed-span theorem.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix Polynomial
open scoped TensorProduct
open TruthMines.Core.LinearAlgebra.CyclicModules
open TruthMines.Core.NumberTheory.Automorphic.Shintani

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Ordered norm for an actual Galois generator. -/
def cyclicNorm (σ : Gal(E/F)) (n : ℕ) (x : GeneralLinearGroup (Fin n) E) :
    GeneralLinearGroup (Fin n) E :=
  twistedNorm (glCoefficients n σ) (orderOf σ) x

private theorem coeff_cycle (σ : Gal(E/F)) (n : ℕ) :
    glCoefficients n σ ^ orderOf σ = 1 := by
  rw [← map_pow, pow_orderOf_eq_one, map_one]

private theorem coeff_norm (σ : Gal(E/F)) (n : ℕ)
    (x : GeneralLinearGroup (Fin n) E) :
    glCoefficients n σ (cyclicNorm σ n x) =
      x⁻¹ * cyclicNorm σ n x * x := by
  let G := glCoefficients n σ
  have h := orderedNorm_twisted_conjugate G x x (orderOf σ)
  rw [inv_mul_cancel, one_mul, coeff_cycle σ n, MulAut.one_apply] at h
  change G (twistedNorm G (orderOf σ) x) = _
  exact (twistedNorm_map_intertwining G.toMonoidHom G G (fun _ => rfl)
    (orderOf σ) x).trans h

private theorem coeff_base {σ : Gal(E/F)} {n : ℕ}
    (u : GeneralLinearGroup (Fin n) F) :
    glCoefficients n σ (GeneralLinearGroup.map (algebraMap F E) u) =
      GeneralLinearGroup.map (algebraMap F E) u := by
  apply Units.ext
  ext i j
  exact σ.commutes (u i j)

private theorem matrix_conj_iff {K : Type*} [Field K] {n : ℕ}
    (a b : GeneralLinearGroup (Fin n) K) :
    IsConj (a : Matrix (Fin n) (Fin n) K) b ↔ IsConj a b := by
  constructor
  · rintro ⟨c,hc⟩
    apply isConj_iff.mpr
    refine ⟨c,Units.ext ?_⟩
    change c.val * a.val * c⁻¹.val = b.val
    rw [hc.eq, mul_assoc, Units.mul_inv, mul_one]
  · exact fun h => (Units.coeHom (Matrix (Fin n) (Fin n) K)).map_isConj h

private theorem fixed_in_base [FiniteDimensional F E] [IsGalois F E]
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤)
    (z : E) (hz : σ z = z) : z ∈ Set.range (algebraMap F E) := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed (F := F) z).mpr
  intro τ
  have ht : τ ∈ Subgroup.zpowers σ := hσ.symm ▸ Subgroup.mem_top τ
  obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp ht
  exact MulAction.mem_fixedBy_zpow (show z ∈ MulAction.fixedBy E σ from hz) m

/-- Every cyclic matrix norm has a representative over the base field.
No regularity or semisimplicity hypothesis is imposed. -/
theorem cyclicNorm_exists_rationalConj [FiniteDimensional F E] [IsGalois F E]
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) (n : ℕ)
    (x : GeneralLinearGroup (Fin n) E) :
    ∃ y : GeneralLinearGroup (Fin n) F,
      IsConj (cyclicNorm σ n x) (GeneralLinearGroup.map (algebraMap F E) y) := by
  let A := cyclicNorm σ n x
  have h : IsConj (A : Matrix (Fin n) (Fin n) E) (A.val.map σ.toRingHom) := by
    refine ⟨x⁻¹, ?_⟩
    have he := congrArg Units.val (coeff_norm σ n x)
    change (A.val.map σ.toRingHom) = x⁻¹.val * A.val * x.val at he
    change x⁻¹.val * A.val = (A.val.map σ.toRingHom) * x⁻¹.val
    rw [he, mul_assoc, Units.mul_inv, mul_one]
  obtain ⟨B,hB⟩ := exists_conj_of_invariant_class (algebraMap F E) σ.toRingHom
    (fixed_in_base σ hσ) A.val h
  have hb : B.det ≠ 0 := by
    obtain ⟨g,hg⟩ := hB
    intro hz
    have h0 : (B.map (algebraMap F E)).det = 0 := by
      rw [show (B.map (algebraMap F E)).det = algebraMap F E B.det from
        (RingHom.map_det (algebraMap F E) B).symm, hz, map_zero]
    have he := congrArg Matrix.det hg.eq
    simp only [Matrix.det_mul,h0,zero_mul] at he
    exact (mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero g)
      (Matrix.GeneralLinearGroup.det_ne_zero A)) he
  let y := Matrix.GeneralLinearGroup.mkOfDetNeZero B hb
  exact ⟨y,(matrix_conj_iff A _).mp hB⟩

/-- Ordinary conjugacy of rational norm representatives is reflected by
the scalar-extension homomorphism. -/
theorem rationalConj_iff_extension {n : ℕ} (a b : GeneralLinearGroup (Fin n) F) :
    IsConj (GeneralLinearGroup.map (algebraMap F E) a)
      (GeneralLinearGroup.map (algebraMap F E) b) ↔ IsConj a b :=
  (matrix_conj_iff _ _).symm.trans
    ((isConj_map_iff (algebraMap F E) a.val b.val).trans (matrix_conj_iff a b))

private theorem det_eval_line {n : ℕ} (A B : Matrix (Fin n) (Fin n) E) (r : E) :
    ((A.map Polynomial.C + (Polynomial.X : E[X]) • B.map Polynomial.C).det).eval r =
      (A + r • B).det := by
  let e : E[X] →+* E := Polynomial.evalRingHom r
  change e (A.map Polynomial.C + (Polynomial.X : E[X]) • B.map Polynomial.C).det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [e, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact mul_comm _ _

/-- A nonzero determinant on a line over the extension is nonzero
at some base-field parameter, by the finiteness of the roots. -/
private theorem exists_base_det [Infinite F] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) E) {r : E} (hr : (A + r • B).det ≠ 0) :
    ∃ c : F, (A + (algebraMap F E c) • B).det ≠ 0 := by
  let p := (A.map Polynomial.C + (Polynomial.X : E[X]) • B.map Polynomial.C).det
  have hp : p ≠ 0 := by
    intro h
    exact hr (by rw [← det_eval_line A B r, show
      (A.map Polynomial.C + (Polynomial.X : E[X]) • B.map Polynomial.C).det = 0 from h,
      Polynomial.eval_zero])
  have hf := Polynomial.finite_setOfPred_isRoot hp
  have hinf : (Set.range (algebraMap F E)).Infinite :=
    Set.infinite_range_of_injective (algebraMap F E).injective
  by_contra! H
  apply hinf.not_finite
  apply hf.subset
  rintro _ ⟨c,rfl⟩
  exact (det_eval_line A B _).trans (H c)

private def intertwiner {n : ℕ} (u v : GeneralLinearGroup (Fin n) E) :
    Submodule E (Matrix (Fin n) (Fin n) E) where
  carrier := {t | u.val * t = t * v.val}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change u.val * x = x * v.val at hx
    change u.val * y = y * v.val at hy
    change u.val * (x+y) = (x+y) * v.val
    rw [Matrix.mul_add,Matrix.add_mul,hx,hy]
  smul_mem' := by
    intro r x hx
    change u.val * x = x * v.val at hx
    change u.val * (r • x) = (r • x) * v.val
    rw [Matrix.mul_smul,Matrix.smul_mul,hx]

def twistedStep {n : ℕ} (σ : Gal(E/F))
    (a b : GeneralLinearGroup (Fin n) E) (t : Matrix (Fin n) (Fin n) E) :
    Matrix (Fin n) (Fin n) E :=
  a.val * t.map σ.toRingHom * b⁻¹.val

private theorem twistedStep_mem {n : ℕ} (σ : Gal(E/F))
    (a b : GeneralLinearGroup (Fin n) E) {t : Matrix (Fin n) (Fin n) E}
    (ht : t ∈ intertwiner (cyclicNorm σ n a) (cyclicNorm σ n b)) :
    twistedStep σ a b t ∈ intertwiner (cyclicNorm σ n a) (cyclicNorm σ n b) := by
  let u := cyclicNorm σ n a
  let v := cyclicNorm σ n b
  change u.val * t = t * v.val at ht
  have hu : u.val * a.val = a.val * u.val.map σ.toRingHom := by
    have h := congrArg Units.val (coeff_norm σ n a)
    change u.val.map σ.toRingHom = a⁻¹.val * u.val * a.val at h
    rw [h, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  have hv : v.val.map σ.toRingHom * b⁻¹.val = b⁻¹.val * v.val := by
    have h := congrArg Units.val (coeff_norm σ n b)
    change v.val.map σ.toRingHom = b⁻¹.val * v.val * b.val at h
    rw [h, mul_assoc, Units.mul_inv,mul_one]
  change u.val * (a.val * t.map σ.toRingHom * b⁻¹.val) =
    a.val * t.map σ.toRingHom * b⁻¹.val * v.val
  calc
    _ = a.val * (u.val.map σ.toRingHom * t.map σ.toRingHom) * b⁻¹.val := by
      simp only [← mul_assoc, hu]
    _ = a.val * (t.map σ.toRingHom * v.val.map σ.toRingHom) * b⁻¹.val := by
      rw [← Matrix.map_mul, ht, Matrix.map_mul]
    _ = _ := by simp only [mul_assoc,hv]

private def twistedEnd {n : ℕ} (σ : Gal(E/F)) (a b : GeneralLinearGroup (Fin n) E) :
    intertwiner (cyclicNorm σ n a) (cyclicNorm σ n b) →+
      intertwiner (cyclicNorm σ n a) (cyclicNorm σ n b) where
  toFun t := ⟨twistedStep σ a b t.val,twistedStep_mem σ a b t.property⟩
  map_zero' := Subtype.ext (by simp [twistedStep])
  map_add' t s := Subtype.ext (by simp [twistedStep,Matrix.map_add,Matrix.mul_add,Matrix.add_mul])

private theorem twistedEnd_scalar {n : ℕ} (σ : Gal(E/F))
    (a b : GeneralLinearGroup (Fin n) E) (c : E)
    (t : intertwiner (cyclicNorm σ n a) (cyclicNorm σ n b)) :
    twistedEnd σ a b (c • t) = σ c • twistedEnd σ a b t := by
  apply Subtype.ext
  change a.val * ((c • t.val).map σ.toRingHom) * b⁻¹.val =
    σ c • (a.val * t.val.map σ.toRingHom * b⁻¹.val)
  have h : (c • t.val).map σ.toRingHom = σ c • t.val.map σ.toRingHom := by
    ext i j
    simp [Matrix.smul_apply,smul_eq_mul]
  rw [h,Matrix.mul_smul,Matrix.smul_mul]

private theorem twistedStep_iterate {n : ℕ} (σ : Gal(E/F))
    (a b : GeneralLinearGroup (Fin n) E) (m : ℕ)
    (t : Matrix (Fin n) (Fin n) E) :
    (twistedStep σ a b)^[m] t =
      (twistedNorm (glCoefficients n σ) m a).val * t.map (σ ^ m).toRingHom *
        (twistedNorm (glCoefficients n σ) m b)⁻¹.val := by
  induction m generalizing t with
  | zero =>
    simp only [Function.iterate_zero_apply,twistedNorm,Units.val_one,inv_one,one_mul,mul_one,pow_zero]
    ext i j
    rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply,ih]
    simp only [twistedStep, Matrix.map_mul, Matrix.map_map, twistedNorm,
      _root_.mul_inv_rev,Units.val_mul]
    have h₁ : a.val.map (σ^m).toRingHom = (((glCoefficients n σ)^m) a).val := by
      ext i j; exact (glCoefficients_pow_entry n σ m a i j).symm
    have h₂ : b⁻¹.val.map (σ^m).toRingHom = ((((glCoefficients n σ)^m) b)⁻¹).val := by
      ext i j
      rw [← map_inv]
      exact (glCoefficients_pow_entry n σ m b⁻¹ i j).symm
    have h₃ : (σ^m).toRingHom ∘ σ.toRingHom = (σ^(m+1)).toRingHom := by
      funext z
      rw [pow_succ]
      rfl
    rw [h₁,h₂,h₃]
    simp only [mul_assoc]

private theorem twistedEnd_iterate {n : ℕ} (σ : Gal(E/F))
    (a b : GeneralLinearGroup (Fin n) E) (m : ℕ)
    (t : intertwiner (cyclicNorm σ n a) (cyclicNorm σ n b)) :
    (((twistedEnd σ a b : _ → _)^[m]) t).val =
      (twistedNorm (glCoefficients n σ) m a).val * t.val.map (σ ^ m).toRingHom *
        (twistedNorm (glCoefficients n σ) m b)⁻¹.val := by
  have h : (((twistedEnd σ a b : _ → _)^[m]) t).val = (twistedStep σ a b)^[m] t.val := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      change twistedStep σ a b (((twistedEnd σ a b : _ → _)^[m]) t).val = _
      rw [ih]
  rw [h,twistedStep_iterate]

private theorem twistedEnd_cycle {n : ℕ} (σ : Gal(E/F))
    (a b : GeneralLinearGroup (Fin n) E)
    (t : intertwiner (cyclicNorm σ n a) (cyclicNorm σ n b)) :
    (twistedEnd σ a b : _ → _)^[orderOf σ] t = t := by
  apply Subtype.ext
  rw [twistedEnd_iterate,pow_orderOf_eq_one]
  change (cyclicNorm σ n a).val * t.val.map (RingHom.id E) *
    (cyclicNorm σ n b)⁻¹.val = t.val
  have hm : t.val.map (RingHom.id E) = t.val := by ext i j; rfl
  rw [hm,show (cyclicNorm σ n a).val * t.val = t.val * (cyclicNorm σ n b).val from t.property,
    mul_assoc,Units.mul_inv,mul_one]

private theorem exists_invertible_fixed [Infinite F] {n : ℕ} (σ : Gal(E/F))
    (a b : GeneralLinearGroup (Fin n) E)
    (hspan : Submodule.span E {t | twistedEnd σ a b t = t} = ⊤)
    (t : intertwiner (cyclicNorm σ n a) (cyclicNorm σ n b)) (ht : t.val.det ≠ 0) :
    ∃ s : intertwiner (cyclicNorm σ n a) (cyclicNorm σ n b),
      twistedEnd σ a b s = s ∧ s.val.det ≠ 0 := by
  let W := intertwiner (cyclicNorm σ n a) (cyclicNorm σ n b)
  let T := twistedEnd σ a b
  have hmem : t ∈ Submodule.span E {s | T s = s} := hspan.symm ▸ Submodule.mem_top
  have h (z : W) (hz : z ∈ Submodule.span E {s | T s = s}) :
      ∀ (A : Matrix (Fin n) (Fin n) E) (r : E), (A + r • z.val).det ≠ 0 →
        ∃ s : W, T s = s ∧ (A+s.val).det ≠ 0 := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      intro A r h
      obtain ⟨c,hc⟩ := exists_base_det (F:=F) A z.val h
      refine ⟨algebraMap F E c • z, ?_, hc⟩
      rw [show T (algebraMap F E c • z) = σ (algebraMap F E c) • T z from
        twistedEnd_scalar σ a b _ z, σ.commutes, hz]
    | zero => intro A r h; exact ⟨0,map_zero _,by simpa using h⟩
    | add z w _ _ hz hw =>
      intro A r h
      have h' : ((A + r • w.val) + r • z.val).det ≠ 0 := by
        change (A + r • (z.val + w.val)).det ≠ 0 at h
        simpa [smul_add,add_assoc,add_comm,add_left_comm] using h
      obtain ⟨z',hz',hzdet⟩ := hz _ r h'
      obtain ⟨w',hw',hwdet⟩ := hw (A+z'.val) r (by
        simpa [add_assoc,add_comm,add_left_comm] using hzdet)
      refine ⟨z'+w',by rw [map_add,hz',hw'],?_⟩
      simpa [add_assoc] using hwdet
    | smul c z _ hz =>
      intro A r h
      exact hz A (r*c) (by simpa [mul_smul] using h)
  obtain ⟨s,hs,hd⟩ := h t hmem 0 1 (by simpa using ht)
  exact ⟨s,hs,by simpa using hd⟩

/-- The norm map is injective on twisted conjugacy classes, without any
regular-semisimple restriction (Arthur–Clozel I.1.1(ii)). -/
theorem cyclicNorm_isConj_iff_twistedConj [FiniteDimensional F E] [Infinite F]
    (σ : Gal(E/F)) (n : ℕ) (a b : GeneralLinearGroup (Fin n) E) :
    IsConj (cyclicNorm σ n a) (cyclicNorm σ n b) ↔
      ∃ g : GeneralLinearGroup (Fin n) E, g⁻¹ * a * glCoefficients n σ g = b := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := isConj_iff.mp h
    have hg' : (cyclicNorm σ n a).val * g⁻¹.val = g⁻¹.val * (cyclicNorm σ n b).val := by
      have h : cyclicNorm σ n a * g⁻¹ = g⁻¹ * cyclicNorm σ n b := by
        rw [← hg]; group
      exact congrArg Units.val h
    let t : intertwiner (cyclicNorm σ n a) (cyclicNorm σ n b) := ⟨g⁻¹.val,hg'⟩
    have hspan := span_fixed_eq_top_of_cyclic_semilinear σ (twistedEnd σ a b)
      (orderOf σ) (orderOf_pos σ)
      (fun i j h => Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt h))
      (twistedEnd_scalar σ a b) (twistedEnd_cycle σ a b)
    obtain ⟨s,hs,hdet⟩ := exists_invertible_fixed σ a b hspan t
      (Matrix.GeneralLinearGroup.det_ne_zero g⁻¹)
    let c := GeneralLinearGroup.mkOfDetNeZero s.val hdet
    have h := congrArg Subtype.val hs
    change a.val * c.val.map σ.toRingHom * b⁻¹.val = c.val at h
    have he : a * glCoefficients n σ c * b⁻¹ = c := Units.ext h
    refine ⟨c,?_⟩
    calc
      c⁻¹ * a * glCoefficients n σ c = c⁻¹ * (a * glCoefficients n σ c * b⁻¹) * b := by group
      _ = b := by rw [he,inv_mul_cancel,one_mul]
  · rintro ⟨g,rfl⟩
    apply isConj_iff.mpr
    refine ⟨g⁻¹,?_⟩
    unfold cyclicNorm
    rw [orderedNorm_twisted_conjugate,coeff_cycle σ n,MulAut.one_apply,inv_inv]

/-- The ordered product really uses the degree of the cyclic field extension. -/
theorem cyclicNorm_cycleLength [FiniteDimensional F E] [IsGalois F E]
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) :
    orderOf σ = Module.finrank F E := by
  rw [← Nat.card_zpowers, hσ, Nat.card_congr Subgroup.topEquiv.toEquiv,
    IsGalois.card_aut_eq_finrank]

def cyclicNormAsFixed (σ : Gal(E/F)) (n : ℕ) (g : GeneralLinearGroup (Fin n) E) :
    fixedGroup (glCoefficients n σ ^ orderOf σ) :=
  ⟨g,by change (glCoefficients n σ ^ orderOf σ) g = g; rw [coeff_cycle, MulAut.one_apply]⟩

/-- The actual twisted conjugacy relation on GL over the extension,
in the orientation of the common Shintani norm. -/
def cyclicTwistedSetoid (σ : Gal(E/F)) (n : ℕ) : Setoid (GeneralLinearGroup (Fin n) E) :=
  Setoid.comap (cyclicNormAsFixed σ n) (twistedSetoid (glCoefficients n σ) (orderOf σ))

theorem cyclicTwistedSetoid_iff (σ : Gal(E/F)) (n : ℕ)
    (a b : GeneralLinearGroup (Fin n) E) :
    (cyclicTwistedSetoid σ n).r a b ↔
      ∃ g : GeneralLinearGroup (Fin n) E, g⁻¹ * a * glCoefficients n σ g = b := by
  change TwistedRelated (glCoefficients n σ) (orderOf σ) (cyclicNormAsFixed σ n a) (cyclicNormAsFixed σ n b) ↔ _
  exact ⟨fun ⟨g,hg⟩ => ⟨g.val,hg⟩, fun ⟨g,hg⟩ => ⟨cyclicNormAsFixed σ n g,hg⟩⟩

/-- The rational norm class is independent of the representative over the base. -/
theorem rational_norm_unique [FiniteDimensional F E] [IsGalois F E]
    (σ : Gal(E/F)) (n : ℕ) (a : GeneralLinearGroup (Fin n) E)
    (u v : GeneralLinearGroup (Fin n) F)
    (hu : IsConj (cyclicNorm σ n a) (GeneralLinearGroup.map (algebraMap F E) u))
    (hv : IsConj (cyclicNorm σ n a) (GeneralLinearGroup.map (algebraMap F E) v)) :
    IsConj u v := (rationalConj_iff_extension (E:=E) u v).mp (hu.symm.trans hv)

def rationalNormRepresentative [FiniteDimensional F E] [IsGalois F E]
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) (n : ℕ)
    (a : GeneralLinearGroup (Fin n) E) : GeneralLinearGroup (Fin n) F :=
  (cyclicNorm_exists_rationalConj σ hσ n a).choose

theorem rationalNormRepresentative_spec [FiniteDimensional F E] [IsGalois F E]
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) (n : ℕ)
    (a : GeneralLinearGroup (Fin n) E) :
    IsConj (cyclicNorm σ n a)
      (GeneralLinearGroup.map (algebraMap F E) (rationalNormRepresentative σ hσ n a)) :=
  (cyclicNorm_exists_rationalConj σ hσ n a).choose_spec

/-- The true rational norm map of conjugacy classes, not just the
characteristic-polynomial map. -/
def rationalNormClasses [FiniteDimensional F E] [IsGalois F E] [Infinite F]
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) (n : ℕ) :
    Quotient (cyclicTwistedSetoid σ n) → ConjClasses (GeneralLinearGroup (Fin n) F) :=
  Quotient.lift (fun a => ConjClasses.mk (rationalNormRepresentative σ hσ n a)) (by
    intro a b hab
    apply ConjClasses.mk_eq_mk_iff_isConj.mpr
    exact rational_norm_unique σ n a _ _ (rationalNormRepresentative_spec σ hσ n a)
      (((cyclicNorm_isConj_iff_twistedConj σ n a b).mpr
        ((cyclicTwistedSetoid_iff σ n a b).mp hab)).trans
        (rationalNormRepresentative_spec σ hσ n b)))

/-- The rational norm map of actual twisted conjugacy classes is injective. -/
theorem rationalNormClasses_injective [FiniteDimensional F E] [IsGalois F E] [Infinite F]
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) (n : ℕ) :
    Function.Injective (rationalNormClasses σ hσ n) := by
  intro a b hab
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      apply Quotient.sound
      apply (cyclicTwistedSetoid_iff σ n a b).mpr
      apply (cyclicNorm_isConj_iff_twistedConj σ n a b).mp
      have hab' : IsConj (rationalNormRepresentative σ hσ n a)
          (rationalNormRepresentative σ hσ n b) :=
        ConjClasses.mk_eq_mk_iff_isConj.mp hab
      exact (rationalNormRepresentative_spec σ hσ n a).trans
        (((rationalConj_iff_extension (E:=E) _ _).mpr hab').trans
          (rationalNormRepresentative_spec σ hσ n b).symm)

/-- On a representative the actual rational norm class belongs to the
fiber of the extension map determined by the ordered matrix norm. -/
theorem rationalNormClasses_extension [FiniteDimensional F E] [IsGalois F E] [Infinite F]
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) (n : ℕ)
    (a : GeneralLinearGroup (Fin n) E) :
    ConjClasses.map (GeneralLinearGroup.map (algebraMap F E))
      (rationalNormClasses σ hσ n (Quotient.mk _ a)) =
      ConjClasses.mk (cyclicNorm σ n a) :=
  ConjClasses.mk_eq_mk_iff_isConj.mpr (rationalNormRepresentative_spec σ hσ n a).symm

/-- The actual stabilizer of the twisted conjugation orbit. -/
def twistedCentralizer (σ : Gal(E/F)) (n : ℕ)
    (a : GeneralLinearGroup (Fin n) E) : Subgroup (GeneralLinearGroup (Fin n) E) :=
  fixedGroup (MulAut.conj a * glCoefficients n σ)

theorem mem_twistedCentralizer_iff {σ : Gal(E/F)} {n : ℕ}
    {a g : GeneralLinearGroup (Fin n) E} :
    g ∈ twistedCentralizer σ n a ↔ a * glCoefficients n σ g = g * a := by
  change (MulAut.conj a * glCoefficients n σ) g = g ↔ _
  rw [MulAut.mul_apply,MulAut.conj_apply]
  exact mul_inv_eq_iff_eq_mul

/-- The twisted centralizer lies in the ordinary centralizer of the norm
(Arthur–Clozel I.1). This remains true for a non-semisimple norm. -/
theorem twistedCentralizer_le_normCentralizer {σ : Gal(E/F)} {n : ℕ}
    (a : GeneralLinearGroup (Fin n) E) :
    twistedCentralizer σ n a ≤ Subgroup.centralizer ({cyclicNorm σ n a} : Set _) := by
  intro g hg
  have h := mem_twistedCentralizer_iff.mp hg
  have he : g⁻¹ * a * glCoefficients n σ g = a := by
    rw [mul_assoc,h,← mul_assoc,inv_mul_cancel,one_mul]
  have he' := orderedNorm_twisted_conjugate (glCoefficients n σ) g a (orderOf σ)
  rw [he,coeff_cycle σ n,MulAut.one_apply] at he'
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  change g * cyclicNorm σ n a = cyclicNorm σ n a * g
  calc
    _ = g * (g⁻¹ * cyclicNorm σ n a * g) := congrArg (g * ·) he'
    _ = _ := by group

/-- A rational norm target forces the element to lie in its own ordinary
centralizer; the ordered matrix norm therefore restricts to that group. -/
theorem mem_rationalNorm_centralizer {σ : Gal(E/F)} {n : ℕ}
    {a : GeneralLinearGroup (Fin n) E} {u : GeneralLinearGroup (Fin n) F}
    (h : cyclicNorm σ n a = GeneralLinearGroup.map (algebraMap F E) u) :
    a ∈ Subgroup.centralizer ({GeneralLinearGroup.map (algebraMap F E) u} : Set _) := by
  have he := coeff_norm σ n a
  rw [h,coeff_base] at he
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  calc
    a * GeneralLinearGroup.map (algebraMap F E) u =
      a * (a⁻¹ * GeneralLinearGroup.map (algebraMap F E) u * a) := congrArg (a * ·) he
    _ = _ := by group


/-- The actual centralizer algebra for twisted conjugation. The fixed
matrices form an F-algebra inside the matrix algebra over E. -/
def twistedCentralizerAlgebra (σ : Gal(E/F)) (n : ℕ)
    (a : GeneralLinearGroup (Fin n) E) : Subalgebra F (Matrix (Fin n) (Fin n) E) where
  carrier := {t | a.val * t.map σ.toRingHom = t * a.val}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change a.val * x.map σ.toRingHom = x*a.val at hx
    change a.val * y.map σ.toRingHom = y*a.val at hy
    change a.val * (x+y).map σ.toRingHom = (x+y)*a.val
    rw [Matrix.map_add,Matrix.mul_add,Matrix.add_mul,hx,hy]
    exact map_add σ.toRingHom
  mul_mem' := by
    intro x y hx hy
    change a.val * x.map σ.toRingHom = x*a.val at hx
    change a.val * y.map σ.toRingHom = y*a.val at hy
    change a.val * (x*y).map σ.toRingHom = x*y*a.val
    calc
      _ = (a.val * x.map σ.toRingHom) * y.map σ.toRingHom := by rw [Matrix.map_mul,mul_assoc]
      _ = x * (a.val * y.map σ.toRingHom) := by rw [hx,mul_assoc]
      _ = _ := by rw [hy,mul_assoc]
  algebraMap_mem' c := by
    change a.val * (algebraMap F (Matrix (Fin n) (Fin n) E) c).map σ.toRingHom =
      algebraMap F (Matrix (Fin n) (Fin n) E) c * a.val
    have he : (algebraMap F (Matrix (Fin n) (Fin n) E) c).map σ.toRingHom =
        algebraMap F (Matrix (Fin n) (Fin n) E) c := by
      ext i j
      by_cases h : i=j <;> simp [IsScalarTower.algebraMap_apply F E (Matrix (Fin n) (Fin n) E),
        Matrix.algebraMap_matrix_apply,h]
    rw [he]
    exact (Algebra.commutes c a.val).symm

theorem mem_twistedCentralizerAlgebra_iff {σ : Gal(E/F)} {n : ℕ}
    {a : GeneralLinearGroup (Fin n) E} {t : Matrix (Fin n) (Fin n) E} :
    t ∈ twistedCentralizerAlgebra σ n a ↔
      twistedStep σ a a t = t := by
  change a.val * t.map σ.toRingHom = t*a.val ↔
    a.val * t.map σ.toRingHom * a⁻¹.val = t
  constructor
  · intro h
    rw [h,mul_assoc,Units.mul_inv,mul_one]
  · intro h
    rw [← mul_one (a.val * t.map σ.toRingHom),← Units.inv_mul a,← mul_assoc,h]

private theorem norm_commutes_of_twistedFixed {σ : Gal(E/F)} {n : ℕ}
    {a : GeneralLinearGroup (Fin n) E} {t : Matrix (Fin n) (Fin n) E}
    (ht : twistedStep σ a a t = t) :
    (cyclicNorm σ n a).val * t = t * (cyclicNorm σ n a).val := by
  have h : ∀ m : ℕ, (twistedStep σ a a)^[m] t = t := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',ih,ht]
  have he := twistedStep_iterate σ a a (orderOf σ) t
  rw [h,pow_orderOf_eq_one] at he
  change t = (cyclicNorm σ n a).val * t.map (RingHom.id E) *
    (cyclicNorm σ n a)⁻¹.val at he
  have hm : t.map (RingHom.id E) = t := by ext i j; rfl
  rw [hm] at he
  rw [← mul_one ((cyclicNorm σ n a).val * t),
    ← Units.inv_mul (cyclicNorm σ n a),← mul_assoc,← he]

/-- The twisted centralizer algebra, viewed over the base field, spans
the entire ordinary norm centralizer after extension of scalars. This
is the semilinear fixed-algebra statement used in AC I.1.1(ii). -/
theorem twistedCentralizerAlgebra_span [FiniteDimensional F E]
    (σ : Gal(E/F)) (n : ℕ) (a : GeneralLinearGroup (Fin n) E) :
    Submodule.span E (twistedCentralizerAlgebra σ n a : Set (Matrix (Fin n) (Fin n) E)) =
      (Subalgebra.centralizer E ({(cyclicNorm σ n a).val} : Set _)).toSubmodule := by
  let W := intertwiner (cyclicNorm σ n a) (cyclicNorm σ n a)
  let T := twistedEnd σ a a
  have hspan := span_fixed_eq_top_of_cyclic_semilinear σ T (orderOf σ) (orderOf_pos σ)
    (fun i j h => Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt h))
    (twistedEnd_scalar σ a a) (twistedEnd_cycle σ a a)
  have hset : (W.subtype : W → Matrix (Fin n) (Fin n) E) '' {t : W | T t = t} =
      (twistedCentralizerAlgebra σ n a : Set (Matrix (Fin n) (Fin n) E)) := by
    ext t
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact mem_twistedCentralizerAlgebra_iff.mpr (congrArg Subtype.val hs)
    · intro ht
      have he := mem_twistedCentralizerAlgebra_iff.mp ht
      refine ⟨⟨t,norm_commutes_of_twistedFixed he⟩,Subtype.ext he,rfl⟩
  have hmap := congrArg (Submodule.map W.subtype) hspan
  rw [Submodule.map_span,hset,Submodule.map_top,Submodule.range_subtype] at hmap
  refine hmap.trans ?_
  ext t
  change (cyclicNorm σ n a).val * t = t * (cyclicNorm σ n a).val ↔
    t ∈ Subalgebra.centralizer E ({(cyclicNorm σ n a).val} : Set _)
  simp [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, eq_comm]


/-- The actual twisted centralizer algebra is an E/F-form of the ordinary
norm centralizer. Scalar extension gives a genuine E-algebra equivalence,
not merely equality of dimensions. -/
theorem twistedCentralizerAlgebra_baseChange
    [FiniteDimensional F E] [IsGalois F E]
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) (n : ℕ)
    (a : GeneralLinearGroup (Fin n) E) :
    Nonempty (E ⊗[F] twistedCentralizerAlgebra σ n a ≃ₐ[E]
      Subalgebra.centralizer E ({(cyclicNorm σ n a).val} : Set _)) := by
  classical
  let W := intertwiner (cyclicNorm σ n a) (cyclicNorm σ n a)
  let T := twistedEnd σ a a
  let D := twistedCentralizerAlgebra σ n a
  let C := Subalgebra.centralizer E ({(cyclicNorm σ n a).val} : Set _)
  have hW : W = C.toSubmodule := by
    ext t
    change (cyclicNorm σ n a).val * t = t * (cyclicNorm σ n a).val ↔ t ∈ C
    simp [C,Subalgebra.mem_centralizer_iff,Set.mem_singleton_iff,eq_comm]
  have hspan := span_fixed_eq_top_of_cyclic_semilinear σ T (orderOf σ) (orderOf_pos σ)
    (fun i j h => Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt h))
    (twistedEnd_scalar σ a a) (twistedEnd_cycle σ a a)
  let S : Set W := {t | T t = t}
  obtain ⟨f,hfix,hfspan,hli⟩ := Submodule.exists_fun_fin_finrank_span_eq E S
  let I := Fin (Module.finrank E (Submodule.span E S))
  have hfull : Submodule.span E (Set.range f) = ⊤ := hfspan.trans hspan
  let b : Module.Basis I E W := Module.Basis.mk hli hfull.ge
  have hb (i : I) : b i = f i := Module.Basis.mk_apply hli _ i
  let v (i : I) : D := ⟨(f i).val,mem_twistedCentralizerAlgebra_iff.mpr
      (congrArg Subtype.val (hfix i))⟩
  have hliD : LinearIndependent F v := by
    refine LinearIndependent.of_comp D.toSubmodule.subtype ?_
    exact (hli.map' W.subtype (LinearMap.ker_eq_bot.mpr W.subtype_injective)).restrict_scalars' F
  have leDC : D ≤ C.restrictScalars F := by
    intro t ht
    change t ∈ C
    rw [← show (t ∈ W) = (t ∈ C) from congrArg (fun S : Submodule E _ => t ∈ S) hW]
    exact norm_commutes_of_twistedFixed (mem_twistedCentralizerAlgebra_iff.mp ht)
  let j : D →ₐ[F] C := Subalgebra.inclusion leDC
  have spanD : Submodule.span F (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hze : z.val ∈ W := norm_commutes_of_twistedFixed
      (mem_twistedCentralizerAlgebra_iff.mp z.property)
    let w : W := ⟨z.val,hze⟩
    have hw : T w = w := Subtype.ext (mem_twistedCentralizerAlgebra_iff.mp z.property)
    let c (i : I) := b.repr w i
    have hre : ∑ i, c i • f i = w := by simpa only [c,hb] using b.sum_repr w
    have he : ∑ i, σ (c i) • f i = ∑ i, c i • f i := by
      calc
        _ = T (∑ i, c i • f i) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show T (c i • f i) = σ (c i) • T (f i) from
            twistedEnd_scalar σ a a _ _,hfix i]
        _ = _ := by rw [hre,hw]
    have hzero : ∑ i, (σ (c i)-c i) • f i = 0 := by
      calc
        _ = ∑ i, (σ (c i) • f i - c i • f i) :=
          Finset.sum_congr rfl fun i _ => sub_smul _ _ _
        _ = 0 := by rw [Finset.sum_sub_distrib,he,sub_self]
    have hc (i : I) : σ (c i) = c i :=
      sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hzero i)
    choose d hd using fun i => fixed_in_base σ hσ (c i) (hc i)
    apply (Submodule.mem_span_range_iff_exists_fun F).mpr
    refine ⟨d,?_⟩
    apply Subtype.ext
    have h := congrArg Subtype.val hre
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower] at h
    change D.subtype (∑ i, d i • v i) = z.val
    rw [map_sum]
    calc
      _ = ∑ i, c i • (f i).val := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change d i • (f i).val = c i • (f i).val
        rw [← hd i,IsScalarTower.algebraMap_smul E]
      _ = _ := h
  let bf : Module.Basis I F D := Module.Basis.mk hliD spanD.ge
  let l : E ⊗[F] D →ₐ[E] C := (AlgHom.liftEquiv F E D C) j
  have lsurj : Function.Surjective l := by
    intro z
    let w : W := ⟨z.val,by rw [hW]; exact z.property⟩
    refine ⟨∑ i, b.repr w i ⊗ₜ[F] v i, ?_⟩
    apply Subtype.ext
    have h := congrArg Subtype.val (b.sum_repr w)
    change C.subtype (l (∑ i, b.repr w i ⊗ₜ[F] v i)) = z.val
    rw [map_sum,map_sum]
    calc
      _ = ∑ i, b.repr w i • (f i).val := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change (l (b.repr w i ⊗ₜ[F] v i)).val = _
        rw [show l (b.repr w i ⊗ₜ[F] v i) = b.repr w i • j (v i) from AlgHom.liftEquiv_tmul _ _ _]
        rfl
      _ = _ := by simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,hb] using h
  have hdim : Module.finrank E (E ⊗[F] D) = Module.finrank E C := by
    rw [Module.finrank_baseChange,Module.finrank_eq_card_basis bf,
      ← Module.finrank_eq_card_basis b,hW]
    rfl
  exact ⟨AlgEquiv.ofBijective l
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr lsurj,lsurj⟩⟩


theorem mem_twistedCentralizerAlgebra_of_unit {σ : Gal(E/F)} {n : ℕ}
    {a g : GeneralLinearGroup (Fin n) E} (h : g ∈ twistedCentralizer σ n a) :
    g.val ∈ twistedCentralizerAlgebra σ n a :=
  mem_twistedCentralizerAlgebra_iff.mpr (congrArg Units.val (show
    (MulAut.conj a * glCoefficients n σ) g = g from h))

/-- The rational points of the twisted centralizer are the units of its
actual fixed matrix algebra, not a formal choice of abstract centralizer. -/
def twistedCentralizerUnitsEquiv (σ : Gal(E/F)) (n : ℕ)
    (a : GeneralLinearGroup (Fin n) E) :
    (twistedCentralizerAlgebra σ n a)ˣ ≃* twistedCentralizer σ n a where
  toFun z := ⟨Units.map (twistedCentralizerAlgebra σ n a).subtype.toMonoidHom z,
    by
      change (MulAut.conj a * glCoefficients n σ) _ = _
      exact Units.ext (mem_twistedCentralizerAlgebra_iff.mp z.val.property)⟩
  invFun g :=
    { val := ⟨g.val.val,mem_twistedCentralizerAlgebra_of_unit g.property⟩
      inv := ⟨(g.val⁻¹).val,mem_twistedCentralizerAlgebra_of_unit
        ((twistedCentralizer σ n a).inv_mem g.property)⟩
      val_inv := Subtype.ext g.val.val_inv
      inv_val := Subtype.ext g.val.inv_val }
  left_inv z := Units.ext (Subtype.ext rfl)
  right_inv g := Subtype.ext (Units.ext rfl)
  map_mul' z w := Subtype.ext (Units.ext rfl)


/-- The rational norm image is exactly the set of classes whose
representative is an ordered norm inside its own extension centralizer.
This is the norm-image criterion at the general matrix level, without
assuming that the centralizer is an elliptic torus. -/
theorem rationalNormClasses_mem_range_iff [FiniteDimensional F E] [IsGalois F E] [Infinite F]
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) (n : ℕ)
    (u : GeneralLinearGroup (Fin n) F) :
    ConjClasses.mk u ∈ Set.range (rationalNormClasses σ hσ n) ↔
      ∃ a : Subgroup.centralizer ({GeneralLinearGroup.map (algebraMap F E) u} : Set _),
        cyclicNorm σ n a.val = GeneralLinearGroup.map (algebraMap F E) u := by
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨a,rfl⟩ := Quotient.exists_rep q
    have hc : IsConj (rationalNormRepresentative σ hσ n a) u :=
      ConjClasses.mk_eq_mk_iff_isConj.mp hq
    have hn := (rationalNormRepresentative_spec σ hσ n a).trans
      ((rationalConj_iff_extension (E:=E) _ _).mpr hc)
    obtain ⟨g,hg⟩ := isConj_iff.mp hn
    let b := g⁻¹⁻¹ * a * glCoefficients n σ g⁻¹
    have hb : cyclicNorm σ n b = GeneralLinearGroup.map (algebraMap F E) u := by
      unfold cyclicNorm b
      rw [orderedNorm_twisted_conjugate,coeff_cycle σ n,MulAut.one_apply,inv_inv]
      exact hg
    exact ⟨⟨b,mem_rationalNorm_centralizer hb⟩,hb⟩
  · rintro ⟨a,ha⟩
    refine ⟨Quotient.mk _ a.val, ConjClasses.mk_eq_mk_iff_isConj.mpr ?_⟩
    exact rational_norm_unique σ n a.val _ _
      (rationalNormRepresentative_spec σ hσ n a.val) (by rw [ha])

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
