/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.CompactOpenHeckeAlgebra
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.CartanFiltration
public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.Theorem

/-!
# Local spherical basis and its product order

The coset labels and leading coefficients are for the actual finite-place
integer subgroup, not a model of a commutative algebra.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open Matrix CompactOpenHecke
open TruthMines.Core.NumberTheory.Arith TruthMines.Core.LinearAlgebra.GeneralLinear
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

abbrev AscendingWeight (n : ℕ) := {ell : Fin n → ℤ // Monotone ell}

abbrev Hyperspecial (n : ℕ) (v : FinPlace K) := finitePlaceIntegralSubgroup n v

abbrev LocalHecke (n : ℕ) (v : FinPlace K) := NativeHecke ℂ (Hyperspecial n v)

/-- Canonical uniformizer diagonal form of the local Cartan existence theorem. -/
def HasUniformizerCartan (n : ℕ) (v : FinPlace K) : Prop :=
  ∀ g : FinitePlaceGL n v, ∃ ell : AscendingWeight n, ∃ U V : Hyperspecial n v,
    g = U.val * uniformizerDiagonal v ell.val * V.val

def cartanDoubleCoset (v : FinPlace K) (ell : AscendingWeight n) : DoubleIndex (Hyperspecial n v) :=
  DoubleCoset.mk (Hyperspecial n v) (Hyperspecial n v) (uniformizerDiagonal v ell.val)

theorem cartanDoubleCoset_injective (v : FinPlace K) :
    Function.Injective (cartanDoubleCoset (n := n) v) := by
  intro ell eta h
  obtain ⟨a,ha,b,hb,he⟩ := DoubleCoset.eq.mp h
  have hM := congrArg (fun u : FinitePlaceGL n v => u.val) he
  change (uniformizerDiagonal v eta.val).val =
    a.val * (uniformizerDiagonal v ell.val).val * b.val at hM
  rw [uniformizerDiagonal_matrix,uniformizerDiagonal_matrix] at hM
  exact Subtype.ext (diagonal_exponents_unique v ell.val eta.val ell.property eta.property
    ⟨a,ha⟩ ⟨b,hb⟩ hM)

theorem cartanDoubleCoset_surjective (v : FinPlace K) (hC : HasUniformizerCartan n v) :
    Function.Surjective (cartanDoubleCoset (n := n) v) := by
  intro q
  obtain ⟨ell,a,b,he⟩ := hC q.out
  exact ⟨ell,(DoubleCoset.eq.mpr ⟨a.val,a.property,b.val,b.property,he⟩).trans
    (DoubleCoset.out_eq' q)⟩

def cartanLabels (v : FinPlace K) (hC : HasUniformizerCartan n v) :
    AscendingWeight n ≃ DoubleIndex (Hyperspecial n v) :=
  Equiv.ofBijective (cartanDoubleCoset v) ⟨cartanDoubleCoset_injective v,
    cartanDoubleCoset_surjective v hC⟩

def cartanOperator (v : FinPlace K) (ell : AscendingWeight n) : LocalHecke n v :=
  trueDoubleCoset ℂ (Hyperspecial n v) (uniformizerDiagonal v ell.val)
    (sphericalCosetSupport_finite v _)

def addWeight (ell eta : AscendingWeight n) : AscendingWeight n :=
  ⟨ell.val + eta.val,fun _ _ h => add_le_add (ell.property h) (eta.property h)⟩

theorem uniformizerDiagonal_add (v : FinPlace K) (ell eta : Fin n → ℤ) :
    uniformizerDiagonal v (ell+eta) = uniformizerDiagonal v ell * uniformizerDiagonal v eta := by
  unfold uniformizerDiagonal
  rw [← map_mul]
  exact congrArg (fun d : Fin n → (Place.fin v).Completionˣ => Gn.diag d)
    (funext fun i => zpow_add v.uniformizer (ell i) (eta i))

theorem cartanOperator_mul_support (v : FinPlace K) (ell eta nu : AscendingWeight n)
    (hc : (symbol (Hyperspecial n v) (cartanOperator v ell * cartanOperator v eta)).val.coeff
      (QuotientGroup.mk (uniformizerDiagonal v nu.val)) ≠ 0) :
    (∑ i, nu.val i) = (∑ i, ell.val i) + (∑ i, eta.val i) ∧
      ∀ k : ℕ, ∀ hk : k ≤ n, prefixSum ell.val hk + prefixSum eta.val hk ≤ prefixSum nu.val hk := by
  obtain ⟨x,hx,y,hy,hxy⟩ := doubleCosetProduct_mem_of_coeff_ne_zero (Hyperspecial n v)
    (uniformizerDiagonal v ell.val) (uniformizerDiagonal v eta.val)
      (uniformizerDiagonal v nu.val) (sphericalCosetSupport_finite v _)
      (sphericalCosetSupport_finite v _) hc
  obtain ⟨u,hu,w,hw,hx'⟩ := DoubleCoset.mem_doubleCoset.mp hx
  obtain ⟨a,ha,b,hb,hy'⟩ := DoubleCoset.mem_doubleCoset.mp hy
  exact cartan_product_dominance v ell.val eta.val nu.val ell.property eta.property nu.property
    ⟨u,hu⟩ ⟨w,hw⟩ ⟨a,ha⟩ ⟨b,hb⟩ 1 1 hx' hy' (by simpa using hxy)

theorem cartanOperator_mul_leading (v : FinPlace K) (ell eta : AscendingWeight n) :
    (symbol (Hyperspecial n v) (cartanOperator v ell * cartanOperator v eta)).val.coeff
      (QuotientGroup.mk (uniformizerDiagonal v (addWeight ell eta).val)) ≠ 0 := by
  obtain ⟨m,hm,h⟩ := doubleCosetProduct_count_pos (R := ℂ) (Hyperspecial n v)
    (uniformizerDiagonal v ell.val) (uniformizerDiagonal v eta.val)
      (sphericalCosetSupport_finite v _) (sphericalCosetSupport_finite v _)
  change (symbol (Hyperspecial n v) (cartanOperator v ell * cartanOperator v eta)).val.coeff
    (QuotientGroup.mk (uniformizerDiagonal v ell.val * uniformizerDiagonal v eta.val)) =
      (m : ℂ) at h
  change (symbol (Hyperspecial n v) (cartanOperator v ell * cartanOperator v eta)).val.coeff
    (QuotientGroup.mk (uniformizerDiagonal v (ell.val+eta.val))) ≠ 0
  rw [uniformizerDiagonal_add,h]
  exact_mod_cast (Nat.ne_of_gt hm)

private theorem tinv_mem_integral (v : FinPlace K) {x : FinitePlaceGL n v}
    (hx : x ∈ Hyperspecial n v) : Gn.tinv x ∈ Hyperspecial n v := by
  obtain ⟨u,rfl⟩ := hx
  exact ⟨Gn.tinv u,Gn.map_tinv _ u⟩

private theorem tinv_inv_uniformizerDiagonal (v : FinPlace K) (ell : Fin n → ℤ) :
    (Gn.tinv (uniformizerDiagonal v ell))⁻¹ = uniformizerDiagonal v ell := by
  apply Units.ext
  change ((Gn.tinv (uniformizerDiagonal v ell))⁻¹).val = (uniformizerDiagonal v ell).val
  rw [← map_inv,Gn.val_tinv,inv_inv,uniformizerDiagonal_matrix,Matrix.diagonal_transpose]

theorem transpose_fixes_doubleCosets (v : FinPlace K) (hC : HasUniformizerCartan n v)
    (g : FinitePlaceGL n v) :
    DoubleCoset.mk (Hyperspecial n v) (Hyperspecial n v) ((Gn.tinv g)⁻¹) =
      DoubleCoset.mk (Hyperspecial n v) (Hyperspecial n v) g := by
  obtain ⟨ell,U,V,hg⟩ := hC g
  have hx : (Gn.tinv g)⁻¹ =
      (Gn.tinv V.val)⁻¹ * uniformizerDiagonal v ell.val * (Gn.tinv U.val)⁻¹ := by
    simp only [hg,map_mul,_root_.mul_inv_rev,tinv_inv_uniformizerDiagonal,mul_assoc]
  have h₁ : DoubleCoset.mk (Hyperspecial n v) (Hyperspecial n v)
      (uniformizerDiagonal v ell.val) = DoubleCoset.mk (Hyperspecial n v) (Hyperspecial n v)
        ((Gn.tinv g)⁻¹) :=
    DoubleCoset.eq.mpr ⟨_,(Hyperspecial n v).inv_mem (tinv_mem_integral v V.property),
      _,(Hyperspecial n v).inv_mem (tinv_mem_integral v U.property),hx⟩
  exact h₁.symm.trans (DoubleCoset.eq.mpr ⟨U.val,U.property,V.val,V.property,hg⟩)

theorem localHecke_mul_comm (v : FinPlace K) (hC : HasUniformizerCartan n v) (s t : LocalHecke n v) :
    s*t = t*s :=
  commutative_of_coefficient_involution (Hyperspecial n v) Gn.tinv Gn.tinv_tinv
    (fun _ h => tinv_mem_integral v h)
    (fun u g => invariant_coeff_of_doubleClass_eq (Hyperspecial n v) u
      (transpose_fixes_doubleCosets v hC g)) s t

open scoped Classical in
def minusculeTail {n : ℕ} (r : ℕ) : AscendingWeight n :=
  ⟨fun i => if n - r ≤ i.val then 1 else 0, fun i j h => by
    by_cases hi : n - r ≤ i.val
    · have hj : n - r ≤ j.val := hi.trans h
      simp [hi,hj]
    · by_cases hj : n - r ≤ j.val <;> simp [hi,hj]⟩

open scoped Classical in
theorem minusculeTail_diagonal (v : FinPlace K) (r : ℕ) :
    uniformizerDiagonal v (minusculeTail (n := n) r).val =
      minusculeDiagonal v (Finset.univ.filter (fun (i : Fin n) => n-r ≤ i.val)) := by
  apply Units.ext
  rw [uniformizerDiagonal_matrix,Minuscule.minusculeDiagonal_matrix]
  congr 1
  funext i
  simp only [minusculeTail,Finset.mem_filter,Finset.mem_univ,true_and]
  split_ifs <;> simp

theorem cartanHeckeAction_eq (v : FinPlace K) (g : FinitePlaceGL n v)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (FinitePlaceGL n v) V) :
    fixedAction (Hyperspecial n v) ρ
      (trueDoubleCoset ℂ (Hyperspecial n v) g (sphericalCosetSupport_finite v g)) =
        sphericalHeckeOperator v g ρ := by
  apply LinearMap.ext
  intro w
  exact trueDoubleCoset_acts (Hyperspecial n v) g (sphericalCosetSupport_finite v g) ρ w

set_option maxHeartbeats 600000 in
theorem cartanOperator_minuscule_action (v : FinPlace K) (α : Fin n → ℂˣ)
    (I : Finset (Fin n)) (w : UnramifiedSphericalSpace v α) :
    fixedAction (R := ℂ) (V := UnramifiedPrincipalSeriesSpace v α)
      (Hyperspecial n v) (unramifiedPrincipalSeries v α)
      (trueDoubleCoset ℂ (Hyperspecial n v) (minusculeDiagonal v I)
        (sphericalCosetSupport_finite v _)) w =
      ((residueCardSqrt v : ℂ)^(I.card*(n-I.card)) * minusculeEulerCoefficient α I.card) • w := by
  rw [cartanHeckeAction_eq]
  exact sphericalHeckeOperator_minuscule_apply v α I w

end

end TruthMines.Core.NumberTheory.Automorphic.Spherical
