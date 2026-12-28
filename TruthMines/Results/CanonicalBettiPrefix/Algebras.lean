module

public import TruthMines.Results.CanonicalBettiPrefix.Statement
public import Mathlib.RingTheory.DualNumber
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Tactic.Abel

@[expose] public noncomputable section

namespace TruthMines.Results.CanonicalBettiPrefix

open scoped TensorProduct

/-- A finite-dimensional commutative augmented rational algebra with
nilpotent augmentation elements. The hypotheses are checked on the actual
square-zero factors and preserved by their tensor products. -/
structure AugAlg where
  R : Type
  ring : CommRing R
  algebra : Algebra ℚ R
  finite : FiniteDimensional ℚ R
  ε : R →ₐ[ℚ] ℚ
  nil : ∀ x, ε x = 0 → IsNilpotent x

attribute [instance] AugAlg.ring AugAlg.algebra AugAlg.finite

namespace AugAlg

instance : CoeSort AugAlg Type := ⟨AugAlg.R⟩

variable (A : AugAlg)

theorem ε_surjective : Function.Surjective A.ε := by
  intro t
  exact ⟨algebraMap ℚ A t,A.ε.commutes t⟩

theorem scalar_mapped (x : ℚ) : A.ε (algebraMap ℚ A x) = x := A.ε.commutes x

instance : Nontrivial A := A.ε_surjective.nontrivial

theorem unit_of_nonzero {x : A} (hx : A.ε x ≠ 0) : IsUnit x := by
  have hnil : IsNilpotent (x - algebraMap ℚ A (A.ε x)) := A.nil _ (by simp)
  have hunit : IsUnit (algebraMap ℚ A (A.ε x)) := (isUnit_iff_ne_zero.mpr hx).map _
  have h := hnil.isUnit_add_left_of_commute hunit (Commute.all _ _)
  simpa using h

instance : IsLocalRing A := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  by_cases h : A.ε x = 0
  · right
    apply A.unit_of_nonzero
    simp [h]
  · exact .inl (A.unit_of_nonzero h)

theorem ker_eq : RingHom.ker A.ε.toRingHom = IsLocalRing.maximalIdeal A :=
  IsLocalRing.ker_eq_maximalIdeal A.ε.toRingHom A.ε_surjective

instance : IsNoetherianRing A := by
  letI : IsNoetherian ℚ A := inferInstance
  exact isNoetherian_of_tower ℚ inferInstance

/-- The unit rational algebra. -/
def trivial : AugAlg where
  R := ℚ
  ring := inferInstance
  algebra := inferInstance
  finite := inferInstance
  ε := AlgHom.id ℚ ℚ
  nil x h := by change x=0 at h; subst x; exact IsNilpotent.zero

/-- The standard commutative square-zero algebra ℚ ⊕ ℚ^e. -/
def square (e : ℕ) : AugAlg where
  R := TrivSqZeroExt ℚ (Fin e → ℚ)
  ring := inferInstance
  algebra := inferInstance
  finite := by
    exact inferInstanceAs (FiniteDimensional ℚ (ℚ × (Fin e → ℚ)))
  ε := TrivSqZeroExt.fstHom ℚ ℚ (Fin e → ℚ)
  nil x hx := by
    rw [TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst]
    change x.fst = 0 at hx
    rw [hx]; exact IsNilpotent.zero

/-- The genuine product of the two augmentation homomorphisms. -/
def tensorAug (B : AugAlg) : A ⊗[ℚ] B →ₐ[ℚ] ℚ :=
  Algebra.TensorProduct.lift A.ε B.ε (fun _ _ => Commute.all _ _)

@[simp] theorem tensorAug_tmul (B : AugAlg) (a : A) (b : B) :
    tensorAug A B (a ⊗ₜ[ℚ] b) = A.ε a * B.ε b := by
  simp [tensorAug]

private theorem nil_left (B : AugAlg) {a : A} (ha : IsNilpotent a) (b : B) :
    IsNilpotent (a ⊗ₜ[ℚ] b) := by
  obtain ⟨n,hn⟩ := ha
  exact ⟨n,by rw [Algebra.TensorProduct.tmul_pow,hn,TensorProduct.zero_tmul]⟩

private theorem nil_right (B : AugAlg) (a : A) {b : B} (hb : IsNilpotent b) :
    IsNilpotent (a ⊗ₜ[ℚ] b) := by
  obtain ⟨n,hn⟩ := hb
  exact ⟨n,by rw [Algebra.TensorProduct.tmul_pow,hn,TensorProduct.tmul_zero]⟩

theorem tensor_nil (B : AugAlg) (z : A ⊗[ℚ] B) :
    IsNilpotent (z - algebraMap ℚ (A ⊗[ℚ] B) (tensorAug A B z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    let a₀ := algebraMap ℚ A (A.ε a)
    let b₀ := algebraMap ℚ B (B.ε b)
    have h1 : IsNilpotent (a-a₀) := A.nil _ (by simp [a₀])
    have h2 : IsNilpotent (b-b₀) := B.nil _ (by simp [b₀])
    have he : algebraMap ℚ (A ⊗[ℚ] B) (tensorAug A B (a ⊗ₜ[ℚ] b)) = a₀ ⊗ₜ[ℚ] b₀ := by
      calc
        _ = algebraMap ℚ (A ⊗[ℚ] B) (A.ε a) * algebraMap ℚ (A ⊗[ℚ] B) (B.ε b) := by
          rw [tensorAug_tmul,map_mul]
        _ = _ := by
          rw [show algebraMap ℚ (A ⊗[ℚ] B) (A.ε a) = a₀ ⊗ₜ[ℚ] (1:B) from rfl,
            show algebraMap ℚ (A ⊗[ℚ] B) (B.ε b) = (1:A) ⊗ₜ[ℚ] b₀ from
              Algebra.TensorProduct.algebraMap_apply' _]
          rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [he]
    have h : a ⊗ₜ[ℚ] b - a₀ ⊗ₜ[ℚ] b₀ =
      (a-a₀) ⊗ₜ[ℚ] b + a₀ ⊗ₜ[ℚ] (b-b₀) := by rw [TensorProduct.sub_tmul,TensorProduct.tmul_sub]; abel
    rw [h]
    exact (Commute.all _ _).isNilpotent_add (nil_left A B h1 b) (nil_right A B a₀ h2)
  | add x y hx hy =>
    rw [map_add,map_add,show x+y-(algebraMap ℚ (A ⊗[ℚ] B) (tensorAug A B x) +
      algebraMap ℚ (A ⊗[ℚ] B) (tensorAug A B y)) =
      (x-algebraMap ℚ (A ⊗[ℚ] B) (tensorAug A B x)) +
      (y-algebraMap ℚ (A ⊗[ℚ] B) (tensorAug A B y)) by abel]
    exact (Commute.all _ _).isNilpotent_add hx hy

/-- The actual tensor product algebra, still augmented and local. -/
def tensor (B : AugAlg) : AugAlg where
  R := A ⊗[ℚ] B
  ring := inferInstance
  algebra := inferInstance
  finite := inferInstance
  ε := tensorAug A B
  nil z hz := by simpa [hz] using tensor_nil A B z

/-- A tensor product indexed by a list of square-zero dimensions. -/
def family : List ℕ → AugAlg
  | [] => trivial
  | e::es => (square (2^e)).tensor (family es)

end AugAlg

end TruthMines.Results.CanonicalBettiPrefix
