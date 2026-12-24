/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.Matrix.CyclicMatrixForm
public import TruthMines.Core.Algebra.Polynomial.CoefficientAction
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Primary polynomial-module commutants

For grouped primary powers, the full polynomial endomorphism algebra
projects to the matrices over each residue polynomial algebra. Both that
projection and the lifting by block diagonal power-quotient matrices are
compatible with the actual coefficient automorphisms.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Matrix Polynomial Module
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

namespace TruthMines.Core.LinearAlgebra.CyclicModules.Primary
variable {R : Type*} [Field R]
variable {β : Type*} [Fintype β] [DecidableEq β]
variable (p : β → R[X]) (k m : β → ℕ)

abbrev V := (i : Σ b, Fin (m b)) → Block (p i.1 ^ k i.1)

def reduce (q : R[X]) (a : ℕ) (ha : 0 < a) :
    Block (q ^ a) →+* Block q :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
    (dvd_pow_self q ha.ne'))

@[simp] theorem reduce_mk (q : R[X]) (a : ℕ) (ha : 0 < a) (x : R[X]) :
    reduce q a ha (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := rfl

theorem reduce_scalar (q : R[X]) (a : ℕ) (ha : 0 < a) (t : R[X])
    (x : Block (q ^ a)) :
    reduce q a ha (t • x) = Ideal.Quotient.mk _ t * reduce q a ha x := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

def entry (f : Module.End R[X] (V p k m)) (i j : Σ b, Fin (m b)) :
    Block (p i.1 ^ k i.1) := f (Pi.single j 1) i

omit [Fintype β] in
theorem entry_annihilated (f : Module.End R[X] (V p k m))
    (i j : Σ b, Fin (m b)) :
    (p j.1 ^ k j.1) • entry p k m f i j = 0 := by
  have h : (p j.1 ^ k j.1) • (Pi.single j 1 : V p k m) = 0 := by
    ext v
    by_cases hv : v = j
    · subst v
      rw [Pi.smul_apply,Pi.single_eq_same,Pi.zero_apply]
      change Ideal.Quotient.mk _ (p j.1 ^ k j.1 * 1) = 0
      rw [mul_one,Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)
    · simp [Pi.single_eq_of_ne hv]
  change (p j.1 ^ k j.1) • (f (Pi.single j 1)) i = 0
  rw [← Pi.smul_apply,← map_smul,h,map_zero,Pi.zero_apply]

theorem quotient_smul_repr (q : R[X]) (r : R[X]) (x : Block q) :
    r • x = Ideal.Quotient.mk _ r * x := by
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

omit [Fintype β] in
theorem entry_zero_of_coprime (f : Module.End R[X] (V p k m))
    (i j : Σ b, Fin (m b)) (h : IsCoprime (p i.1) (p j.1)) :
    entry p k m f i j = 0 := by
  have hc : IsCoprime (p i.1 ^ k i.1) (p j.1 ^ k j.1) := h.pow_left.pow_right
  obtain ⟨a,b,hab⟩ := hc
  let x := entry p k m f i j
  have h1 : (p i.1 ^ k i.1) • x = 0 := by
    rw [quotient_smul_repr,Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (by simp)),zero_mul]
  have h2 : (p j.1 ^ k j.1) • x = 0 := entry_annihilated p k m f i j
  calc
    x = (a * p i.1 ^ k i.1 + b * p j.1 ^ k j.1) • x := by rw [hab,one_smul]
    _ = 0 := by rw [add_smul,mul_smul,mul_smul,h1,h2,smul_zero,smul_zero,zero_add]

theorem residue_zero_of_shorter (q : R[X]) (hq : q.Monic)
    (a b : ℕ) (hab : a < b) (x : Block (q^b))
    (hx : q^a • x = 0) :
    reduce q b (Nat.zero_lt_of_lt hab) x = 0 := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk _ (q^a*r) = 0 at hx
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at hx
  obtain ⟨s,hs⟩ := hx
  have hpow : b = a + (b-a) := by omega
  have heq : q^a*r = q^a*(q^(b-a)*s) := by
    calc
      _ = q^b*s := hs
      _ = _ := by conv_lhs => rw [hpow,pow_add,mul_assoc]
  have hcancel : r = q^(b-a)*s := by
    have hh := congrArg (fun v : R[X] => v /ₘ (q^a)) heq
    simpa only [mul_divByMonic_cancel_left _ (hq.pow a)] using hh
  rw [reduce_mk,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,hcancel]
  exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _

variable (hk : ∀ b, 0 < k b)

/-- The residue matrix of the endomorphism on the blocks of a fixed
primary polynomial and fixed length. The source is the true full
polynomial-module endomorphism ring, not just block-diagonal maps. -/
def residueMatrix (f : Module.End R[X] (V p k m)) (b : β) :
    Matrix (Fin (m b)) (Fin (m b)) (Block (p b)) :=
  fun i j => reduce (p b) (k b) (hk b) (entry p k m f ⟨b,i⟩ ⟨b,j⟩)

theorem entry_decomp (g : Module.End R[X] (V p k m))
    (l : Σ b, Fin (m b)) :
    ∃ r : (Σ b, Fin (m b)) → R[X],
      (∀ j, Ideal.Quotient.mk _ (r j) = entry p k m g j l) ∧
      g (Pi.single l 1) = ∑ j, r j • (Pi.single j 1 : V p k m) := by
  choose r hr using fun j : Σ b, Fin (m b) =>
    Ideal.Quotient.mk_surjective (entry p k m g j l)
  refine ⟨r,hr,?_⟩
  ext i
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · rw [Pi.smul_apply,Pi.single_eq_same,quotient_smul_repr,mul_one,hr]
    rfl
  · intro j hj hne
    rw [Pi.smul_apply,Pi.single_eq_of_ne hne.symm,smul_zero]
  · simp

theorem residueMatrix_mul (hmonic : ∀ b,(p b).Monic)
    (hpair : ∀ a b, p a = p b ∨ IsCoprime (p a) (p b))
    (hinj : Function.Injective (fun b => (p b,k b)))
    (f g : Module.End R[X] (V p k m)) (b : β) :
    residueMatrix p k m hk (f*g) b =
      residueMatrix p k m hk f b * residueMatrix p k m hk g b := by
  ext i l
  obtain ⟨r,hr,hdec⟩ := entry_decomp p k m g ⟨b,l⟩
  rw [Matrix.mul_apply]
  change reduce (p b) (k b) (hk b) ((f (g (Pi.single ⟨b,l⟩ 1))) ⟨b,i⟩) = _
  rw [hdec,map_sum,Finset.sum_apply,map_sum]
  simp_rw [map_smul,Pi.smul_apply,reduce_scalar]
  change (∑ j : Σ c, Fin (m c), Ideal.Quotient.mk _ (r j) *
    reduce (p b) (k b) (hk b) (entry p k m f ⟨b,i⟩ j)) = _
  change (∑ j : Σ c, Fin (m c), Ideal.Quotient.mk (Ideal.span {p b}) (r j) *
    reduce (p b) (k b) (hk b) (entry p k m f ⟨b,i⟩ j)) =
      ∑ j : Fin (m b), reduce (p b) (k b) (hk b) (entry p k m f ⟨b,i⟩ ⟨b,j⟩) *
        reduce (p b) (k b) (hk b) (entry p k m g ⟨b,j⟩ ⟨b,l⟩)
  rw [Fintype.sum_sigma (fun j : Σ c, Fin (m c) => Ideal.Quotient.mk (Ideal.span {p b}) (r j) *
    reduce (p b) (k b) (hk b) (entry p k m f ⟨b,i⟩ j))]
  rw [Finset.sum_eq_single b]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [← hr ⟨b,j⟩,reduce_mk,mul_comm]
  · intro c hc hcb
    apply Finset.sum_eq_zero
    intro j hj
    rcases hpair b c with heq|hcop
    · have hkb : k b ≠ k c := fun h => hcb (hinj (Prod.ext heq.symm h.symm))
      rcases lt_or_gt_of_ne hkb with hlt|hgt
      · -- The entry into the longer intermediate block vanishes after reduction.
        have hz : reduce (p c) (k c) (hk c) (entry p k m g ⟨c,j⟩ ⟨b,l⟩) = 0 := by
          have hann := entry_annihilated p k m g ⟨c,j⟩ ⟨b,l⟩
          rw [heq] at hann
          exact residue_zero_of_shorter (p c) (hmonic c) (k b) (k c) hlt _ hann
        rw [← hr ⟨c,j⟩,reduce_mk,← heq] at hz
        rw [hz,zero_mul]
      · -- The entry back from the shorter block vanishes after reduction.
        have hann := entry_annihilated p k m f ⟨b,i⟩ ⟨c,j⟩
        rw [← heq] at hann
        have hz := residue_zero_of_shorter (p b) (hmonic b) (k c) (k b) hgt _ hann
        rw [hz,mul_zero]
    · rw [entry_zero_of_coprime p k m f ⟨b,i⟩ ⟨c,j⟩ hcop,map_zero,mul_zero]
  · simp

def residueRingHom (hmonic : ∀ b,(p b).Monic)
    (hpair : ∀ a b, p a = p b ∨ IsCoprime (p a) (p b))
    (hinj : Function.Injective (fun b => (p b,k b))) (b : β) :
    Module.End R[X] (V p k m) →+* Matrix (Fin (m b)) (Fin (m b)) (Block (p b)) where
  toFun f := residueMatrix p k m hk f b
  map_one' := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [residueMatrix,entry]
    · have hne : (⟨b,i⟩ : Σ c,Fin (m c)) ≠ ⟨b,j⟩ := fun h' => h (Sigma.mk.inj_iff.mp h').2.eq
      simp [residueMatrix,entry,h]
  map_mul' f g := residueMatrix_mul p k m hk hmonic hpair hinj f g b
  map_zero' := by ext i j; simp [residueMatrix,entry]
  map_add' f g := by ext i j; simp [residueMatrix,entry]


section Coefficients
variable (σ : R ≃+* R)
theorem coeffInvPair : RingHomInvPair (Polynomial.mapEquiv σ).toRingHom
    (Polynomial.mapEquiv σ).symm.toRingHom := RingHomInvPair.of_ringEquiv (Polynomial.mapEquiv σ)
theorem coeffInvPairSymm : RingHomInvPair (Polynomial.mapEquiv σ).symm.toRingHom
    (Polynomial.mapEquiv σ).toRingHom := RingHomInvPair.of_ringEquiv_symm (Polynomial.mapEquiv σ)

attribute [local instance] coeffInvPair coeffInvPairSymm

/-- Reuse the common coefficient action with the primary block type
explicitly selected, so its native polynomial-module scalar action
remains the one inferred by the endomorphism construction. -/
abbrev quotientAut (q : R[X]) (h : q.map σ = q) : Block q ≃+* Block q :=
  monicCoefficientAut σ q (show q.map σ.toRingHom = q from h)

@[simp] theorem quotientAut_mk (q : R[X]) (h : q.map σ = q) (r : R[X]) :
    quotientAut σ q h (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (r.map σ) :=
  monicCoefficientAut_mk σ q (show q.map σ.toRingHom = q from h) r

def quotientSemi (q : R[X]) (h : q.map σ = q) :
    Block q ≃ₛₗ[(Polynomial.mapEquiv σ).toRingHom] Block q where
  toEquiv := (quotientAut σ q h).toEquiv
  map_add' := map_add _
  map_smul' r x := by
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective x
    change quotientAut σ q h (r • (Ideal.Quotient.mk _ t : Block q)) =
      (r.map (σ : R →+* R)) • quotientAut σ q h (Ideal.Quotient.mk _ t)
    simp only [quotient_smul_repr,map_mul,quotientAut_mk]

theorem reduce_quotientAut (q : R[X]) (h : q.map σ = q) (a : ℕ) (ha : 0 < a)
    (x : Block (q^a)) :
    reduce q a ha (quotientAut σ (q^a) (by rw [Polynomial.map_pow,h]) x) =
      quotientAut σ q h (reduce q a ha x) := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [quotientAut_mk,reduce_mk]

variable (hpoly : ∀ b, (p b).map σ = p b)

def familyCoefficients :
    V p k m ≃ₛₗ[(Polynomial.mapEquiv σ).toRingHom] V p k m where
  toEquiv := Equiv.piCongrRight (fun i => (quotientSemi σ (p i.1^k i.1)
    (by rw [Polynomial.map_pow,hpoly])).toEquiv)
  map_add' x y := by
    ext j
    let e := quotientSemi σ (p j.1^k j.1) (by rw [Polynomial.map_pow,hpoly])
    change e (x j+y j) = e (x j)+e (y j)
    exact map_add e _ _
  map_smul' r x := by
    ext j
    let e := quotientSemi σ (p j.1^k j.1) (by rw [Polynomial.map_pow,hpoly])
    change e (r • x j) = ((Polynomial.mapEquiv σ).toRingHom r) • e (x j)
    exact e.map_smulₛₗ _ _

omit [Fintype β] in
theorem familyCoefficients_single (j : Σ b,Fin (m b)) :
    familyCoefficients p k m σ hpoly (Pi.single j 1 : V p k m) = (Pi.single j 1 : V p k m) := by
  ext i
  change quotientAut σ (p i.1^k i.1) (by rw [Polynomial.map_pow,hpoly])
    ((Pi.single j 1 : V p k m) i) = (Pi.single j 1 : V p k m) i
  by_cases h : i = j
  · subst i; rw [Pi.single_eq_same,map_one]
  · rw [Pi.single_eq_of_ne h,map_zero]

omit [Fintype β] in
theorem residueMatrix_coefficients
    (f : Module.End R[X] (V p k m)) (b : β) :
    residueMatrix p k m hk ((familyCoefficients p k m σ hpoly).conj f) b =
      (residueMatrix p k m hk f b).map (quotientAut σ (p b) (hpoly b)).toRingHom := by
  ext i j
  change reduce (p b) (k b) (hk b) ((familyCoefficients p k m σ hpoly).conj f
    (Pi.single ⟨b,j⟩ 1) ⟨b,i⟩) =
      quotientAut σ (p b) (hpoly b) (reduce (p b) (k b) (hk b) (f (Pi.single ⟨b,j⟩ 1) ⟨b,i⟩))
  rw [LinearEquiv.conj_apply_apply,
    ← familyCoefficients_single p k m σ hpoly ⟨b,j⟩,LinearEquiv.symm_apply_apply]
  change reduce (p b) (k b) (hk b)
    (quotientAut σ (p b ^ k b) (by rw [Polynomial.map_pow,hpoly])
      (f (Pi.single ⟨b,j⟩ 1) ⟨b,i⟩)) = _
  rw [familyCoefficients_single]
  exact reduce_quotientAut σ (p b) (hpoly b) (k b) (hk b) _

end Coefficients

/-- Evaluation in the actual root, a quotient-ring map rather than a
characteristic-root label. -/
def residueAt (q : R[X]) (r : R) (hr : q.eval r = 0) : Block q →+* R :=
  AdjoinRoot.lift (RingHom.id R) r (by simpa using hr)

@[simp] theorem residueAt_mk (q : R[X]) (r : R) (hr : q.eval r = 0) (t : R[X]) :
    residueAt q r hr (Ideal.Quotient.mk _ t) = t.eval r := by
  change AdjoinRoot.lift (RingHom.id R) r _ (AdjoinRoot.mk q t) = t.eval r
  rw [AdjoinRoot.lift_mk]
  rfl

theorem residueAt_aut (σ : R ≃+* R) (q : R[X]) (r : R)
    (hq : q.map σ = q) (hr : q.eval r = 0) (hfix : σ r = r) (x : Block q) :
    residueAt q r hr (quotientAut σ q hq x) = σ (residueAt q r hr x) := by
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientAut_mk,residueAt_mk,residueAt_mk,Polynomial.eval_map]
  calc
    t.eval₂ σ.toRingHom r = t.eval₂ σ.toRingHom (σ r) := by rw [hfix]
    _ = σ (t.eval r) := Polynomial.eval₂_hom σ.toRingHom r

def rootMultiplicityMap (hmonic : ∀ b,(p b).Monic)
    (hpair : ∀ a b, p a = p b ∨ IsCoprime (p a) (p b))
    (hinj : Function.Injective (fun b => (p b,k b))) (b : β) (r : R) (hr : (p b).eval r = 0) :
    Module.End R[X] (V p k m) →+* Matrix (Fin (m b)) (Fin (m b)) R :=
  (residueAt (p b) r hr).mapMatrix.comp (residueRingHom p k m hk hmonic hpair hinj b)

omit [Fintype β] in
theorem residueMatrix_X (b : β) :
    residueMatrix p k m hk (Algebra.lsmul R[X] R[X] (V p k m) (X : R[X])) b =
      Matrix.scalar (Fin (m b)) (Ideal.Quotient.mk (Ideal.span {p b}) (X : R[X])) := by
  ext i j
  change reduce (p b) (k b) (hk b) ((X : R[X]) • ((Pi.single ⟨b,j⟩ 1 : V p k m) ⟨b,i⟩)) = _
  rw [reduce_scalar]
  by_cases h : i=j
  · subst j
    simp [Matrix.scalar,Pi.single_eq_same]
  · simp [Matrix.scalar,h]

theorem rootMultiplicityMap_X (hmonic : ∀ b,(p b).Monic)
    (hpair : ∀ a b, p a = p b ∨ IsCoprime (p a) (p b))
    (hinj : Function.Injective (fun b => (p b,k b))) (b : β) (r : R) (hr : (p b).eval r = 0) :
    rootMultiplicityMap p k m hk hmonic hpair hinj b r hr
      (Algebra.lsmul R[X] R[X] (V p k m) (X : R[X])) = Matrix.scalar (Fin (m b)) r := by
  change (residueMatrix p k m hk (Algebra.lsmul R[X] R[X] (V p k m) (X : R[X])) b).map
    (residueAt (p b) r hr) = _
  rw [residueMatrix_X]
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.scalar,residueAt_mk]
  · simp [Matrix.scalar,h]

section Coeff
variable (σ : R ≃+* R) (hpoly : ∀ b, (p b).map σ = p b)

attribute [local instance] coeffInvPair coeffInvPairSymm

theorem rootMultiplicityMap_coefficients
    (hmonic : ∀ b,(p b).Monic)
    (hpair : ∀ a b, p a = p b ∨ IsCoprime (p a) (p b))
    (hinj : Function.Injective (fun b => (p b,k b))) (b : β) (r : R) (hr : (p b).eval r = 0)
    (hfix : σ r = r) (f : Module.End R[X] (V p k m)) :
    rootMultiplicityMap p k m hk hmonic hpair hinj b r hr
      ((familyCoefficients p k m σ hpoly).conj f) =
      (rootMultiplicityMap p k m hk hmonic hpair hinj b r hr f).map σ.toRingHom := by
  change (residueMatrix p k m hk ((familyCoefficients p k m σ hpoly).conj f) b).map
    (residueAt (p b) r hr) = _
  rw [residueMatrix_coefficients]
  ext i j
  exact residueAt_aut σ (p b) r (hpoly b) hr hfix (residueMatrix p k m hk f b i j)
end Coeff



/-- Block diagonal action by arbitrary matrices over the genuine primary
power quotient rings. -/
def blockDiagonalEnd (A : (b : β) → Matrix (Fin (m b)) (Fin (m b)) (Block (p b ^ k b))) :
    Module.End R[X] (V p k m) where
  toFun f i := ∑ j, A i.1 i.2 j * f ⟨i.1,j⟩
  map_add' f g := by
    ext i
    change (∑ j, A i.1 i.2 j * (f ⟨i.1,j⟩ + g ⟨i.1,j⟩)) = _
    simp only [mul_add,Finset.sum_add_distrib,Pi.add_apply]
  map_smul' t f := by
    ext i
    change (∑ j, A i.1 i.2 j * (t • f ⟨i.1,j⟩)) = t • (∑ j, A i.1 i.2 j * f ⟨i.1,j⟩)
    simp_rw [quotient_smul_repr]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

def blockDiagonalEndHom :
    ((b : β) → Matrix (Fin (m b)) (Fin (m b)) (Block (p b ^ k b))) →+* Module.End R[X] (V p k m) where
  toFun := blockDiagonalEnd p k m
  map_one' := by
    apply LinearMap.ext
    intro f
    funext i
    change ((1 : Matrix (Fin (m i.1)) (Fin (m i.1)) (Block (p i.1 ^ k i.1))) *ᵥ
      (fun j => f ⟨i.1,j⟩)) i.2 = f i
    simp
  map_mul' A B := by
    apply LinearMap.ext
    intro f
    funext i
    change ((A i.1 * B i.1) *ᵥ (fun j => f ⟨i.1,j⟩)) i.2 =
      ((A i.1) *ᵥ ((B i.1) *ᵥ (fun j => f ⟨i.1,j⟩))) i.2
    rw [Matrix.mulVec_mulVec]
  map_zero' := by
    apply LinearMap.ext
    intro f
    funext i
    change (∑ j : Fin (m i.1), (0 : Block (p i.1 ^ k i.1)) * f ⟨i.1,j⟩) = 0
    simp
  map_add' A B := by
    apply LinearMap.ext
    intro f
    funext i
    change (∑ j, (A i.1 i.2 j + B i.1 i.2 j) * f ⟨i.1,j⟩) =
      (∑ j, A i.1 i.2 j * f ⟨i.1,j⟩) + ∑ j, B i.1 i.2 j * f ⟨i.1,j⟩
    simp only [add_mul,Finset.sum_add_distrib]

omit [Fintype β] [DecidableEq β] in
/-- The variable on the true polynomial module acts blockwise by its
root, preserving all primary-power lengths. -/
theorem blockDiagonalEnd_X :
    blockDiagonalEnd p k m (fun b => Matrix.scalar (Fin (m b))
      (Ideal.Quotient.mk (Ideal.span {p b ^ k b}) (X : R[X]))) =
        Algebra.lsmul R[X] R[X] (V p k m) (X : R[X]) := by
  apply LinearMap.ext
  intro f
  funext i
  change ((Matrix.scalar (Fin (m i.1))
      (Ideal.Quotient.mk (Ideal.span {p i.1 ^ k i.1}) (X : R[X]))) *ᵥ
        (fun j => f ⟨i.1,j⟩)) i.2 = (X : R[X]) • f i
  rw [quotient_smul_repr]
  simp [Matrix.scalar_apply,Matrix.mulVec,dotProduct,Matrix.diagonal_apply]

section
attribute [local instance] coeffInvPair coeffInvPairSymm
variable (σ : R ≃+* R) (hpoly : ∀ b, (p b).map σ = p b)

omit [Fintype β] [DecidableEq β] in
theorem blockDiagonalEnd_coefficients
    (A : (b : β) → Matrix (Fin (m b)) (Fin (m b)) (Block (p b ^ k b))) :
    (familyCoefficients p k m σ hpoly).conj (blockDiagonalEnd p k m A) =
      blockDiagonalEnd p k m (fun b => (A b).map
        (quotientAut σ (p b ^ k b) (by rw [Polynomial.map_pow,hpoly])).toRingHom) := by
  apply LinearMap.ext
  intro x
  funext i
  rw [LinearEquiv.conj_apply_apply]
  let e := familyCoefficients p k m σ hpoly
  let θ := quotientAut σ (p i.1 ^ k i.1) (by rw [Polynomial.map_pow,hpoly])
  change θ (∑ j, A i.1 i.2 j * (e.symm x) ⟨i.1,j⟩) =
    ∑ j, θ (A i.1 i.2 j) * x ⟨i.1,j⟩
  simp_rw [map_sum,map_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have h : θ ((e.symm x) ⟨i.1,j⟩) = x ⟨i.1,j⟩ :=
    congrFun (e.apply_symm_apply x) ⟨i.1,j⟩
  rw [h]

end


end TruthMines.Core.LinearAlgebra.CyclicModules.Primary
