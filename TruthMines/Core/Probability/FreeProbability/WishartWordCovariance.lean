/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WishartSecondOrderLimit

/-! # Actual Wishart word means, covariances and normalized trace factorization

These specialize the all-order cumulant limits to the native integrals
of matrix words appearing in Mingo–Nica, Theorem 7.5.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv Matrix MeasureTheory IncidenceAlgebra Filter Topology
open scoped BigOperators Topology
namespace TruthMines.Core.Probability.GaussianWick.Wishart
open scoped GaussianWick
open TruthMines.Core.Probability.FreeProbability
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance {α : Type*} (σ : Perm α) (c : α→ι) : Decidable (PermColorRespect σ c) := Classical.propDecidable _

/-- The genuine ordinary (unnormalized) trace of a Wishart word. -/
def wishWordTrace (N M k : ℕ) (c : Fin k→ι) (z : ι×(Fin N×Fin M)→ℂ) : ℂ :=
  (List.ofFn (fun i=>coloredWishMatrix N M z (c i))).prod.trace

theorem wishWordJointCumulant_one_expectation (N M : ℕ) (n : Fin 1→ℕ) (c : ∀ b,Fin (n b)→ι) :
    wishWordJointCumulant N M n c=
      ∫ z,wishWordTrace N M (n 0) (c 0) z ∂iidComplexGaussian (ι×(Fin N×Fin M)) := by
  have h (Q : Finpartition (univ : Finset (Fin 1))) : Q=⊤ := by
    apply partition_eq_of_part_iff
    intro a _ b _
    rw [Subsingleton.elim a b]
    simp
  have hu : (univ : Finset (Finpartition (univ : Finset (Fin 1))))={⊤} := by
    ext Q
    simp [h Q]
  unfold wishWordJointCumulant wishWordTrace
  rw [hu,sum_singleton,mu_self,one_mul,top_parts_nonempty _ univ_nonempty,prod_singleton]
  simp only [Fin.prod_univ_one]

theorem wishWord_normalizedMean_limit (n : Fin 1→ℕ) (hn : ∀ b,0<n b) (c : ∀ b,Fin (n b)→ι)
    (rows cols : ℕ→ℕ) (hrows : Tendsto rows atTop atTop) (hpos : ∀ k,0<rows k) (r : ℝ)
    (hRatio : Tendsto (fun k : ℕ=>(cols k:ℝ)/(rows k)) atTop (𝓝 r)) :
    Tendsto (fun k : ℕ=>(rows k:ℂ)⁻¹ *
      ∫ z,wishWordTrace (rows k) (cols k) (n 0) (c 0) z
        ∂iidComplexGaussian (ι×(Fin (rows k)×Fin (cols k)))) atTop (𝓝 (wishWordGenusLimit n c 1 r)) := by
  simpa only [pow_one,wishWordJointCumulant_one_expectation] using
    wishWordCumulant_limit n hn c rows cols hrows hpos r hRatio 1 (by decide)

def wishWordCovariance (N M : ℕ) (n : Fin 2→ℕ) (c : ∀ b,Fin (n b)→ι) : ℂ :=
  (∫ z,wishWordTrace N M (n 0) (c 0) z * wishWordTrace N M (n 1) (c 1) z
    ∂iidComplexGaussian (ι×(Fin N×Fin M))) -
  (∫ z,wishWordTrace N M (n 0) (c 0) z ∂iidComplexGaussian (ι×(Fin N×Fin M))) *
  (∫ z,wishWordTrace N M (n 1) (c 1) z ∂iidComplexGaussian (ι×(Fin N×Fin M)))

theorem wishWordJointCumulant_two_covariance (N M : ℕ) (n : Fin 2→ℕ) (hn : ∀ b,0<n b)
    (c : ∀ b,Fin (n b)→ι) :
    wishWordJointCumulant N M n c=wishWordCovariance N M n c := by
  rw [wishWordJointCumulant_eq_polynomial N M n hn c,classicalCumulant_two]
  let p := wishWordPolynomial N M n c
  have he (b : Fin 2) (z : ι×(Fin N×Fin M)→ℂ) :
      realize (p b) z=wishWordTrace N M (n b) (c b) z :=
    wishWordPolynomial_realize N M n hn c b z
  change (∫ z,realize (p 0*p 1) z ∂iidComplexGaussian (ι×(Fin N×Fin M))) -
    (∫ z,realize (p 0) z ∂iidComplexGaussian (ι×(Fin N×Fin M))) *
    (∫ z,realize (p 1) z ∂iidComplexGaussian (ι×(Fin N×Fin M))) = _
  have hm (z : ι×(Fin N×Fin M)→ℂ) : realize (p 0*p 1) z=realize (p 0) z*realize (p 1) z := by
    simp [realize]
  simp_rw [hm,he]
  rfl

/-- Mingo–Nica Theorem 7.5, equation (7.5): exact covariance limit for
arbitrary independent Wishart matrix words. -/
theorem wishWordCovariance_limit (n : Fin 2→ℕ) (hn : ∀ b,0<n b) (c : ∀ b,Fin (n b)→ι)
    (rows cols : ℕ→ℕ) (hrows : Tendsto rows atTop atTop) (hpos : ∀ k,0<rows k) (r : ℝ)
    (hRatio : Tendsto (fun k : ℕ=>(cols k:ℝ)/(rows k)) atTop (𝓝 r)) :
    Tendsto (fun k : ℕ=>wishWordCovariance (rows k) (cols k) n c) atTop
      (𝓝 (wishWordGenusLimit n c 0 r)) := by
  simpa only [wishWordJointCumulant_two_covariance _ _ n hn c] using
    wishWordJointCumulant_second_limit n hn (by decide) c rows cols hrows hpos r hRatio

def wishWordNormalizedCovariance (N M : ℕ) (n : Fin 2→ℕ) (c : ∀ b,Fin (n b)→ι) : ℂ :=
  (∫ z,((N:ℂ)⁻¹*wishWordTrace N M (n 0) (c 0) z) *
    ((N:ℂ)⁻¹*wishWordTrace N M (n 1) (c 1) z) ∂iidComplexGaussian (ι×(Fin N×Fin M))) -
  (∫ z,(N:ℂ)⁻¹*wishWordTrace N M (n 0) (c 0) z ∂iidComplexGaussian (ι×(Fin N×Fin M))) *
  (∫ z,(N:ℂ)⁻¹*wishWordTrace N M (n 1) (c 1) z ∂iidComplexGaussian (ι×(Fin N×Fin M)))

theorem wishWordNormalizedCovariance_eq (N M : ℕ) (n : Fin 2→ℕ) (c : ∀ b,Fin (n b)→ι) :
    wishWordNormalizedCovariance N M n c=((N:ℂ)⁻¹)^2*wishWordCovariance N M n c := by
  unfold wishWordNormalizedCovariance wishWordCovariance
  have he (z : ι×(Fin N×Fin M)→ℂ) :
      ((N:ℂ)⁻¹*wishWordTrace N M (n 0) (c 0) z)*((N:ℂ)⁻¹*wishWordTrace N M (n 1) (c 1) z)=
        ((N:ℂ)⁻¹)^2*(wishWordTrace N M (n 0) (c 0) z*wishWordTrace N M (n 1) (c 1) z) := by ring
  simp_rw [he,integral_const_mul]
  ring

/-- The exact scaled normalized covariance formulation of (7.5). -/
theorem wishWordNormalizedCovariance_scaled_limit (n : Fin 2→ℕ) (hn : ∀ b,0<n b) (c : ∀ b,Fin (n b)→ι)
    (rows cols : ℕ→ℕ) (hrows : Tendsto rows atTop atTop) (hpos : ∀ k,0<rows k) (r : ℝ)
    (hRatio : Tendsto (fun k : ℕ=>(cols k:ℝ)/(rows k)) atTop (𝓝 r)) :
    Tendsto (fun k : ℕ=>(rows k:ℂ)^2*wishWordNormalizedCovariance (rows k) (cols k) n c) atTop
      (𝓝 (wishWordGenusLimit n c 0 r)) := by
  have he (k : ℕ) : (rows k:ℂ)^2*wishWordNormalizedCovariance (rows k) (cols k) n c=
      wishWordCovariance (rows k) (cols k) n c := by
    rw [wishWordNormalizedCovariance_eq,← mul_assoc,← mul_pow,mul_inv_cancel₀ (by exact_mod_cast (hpos k).ne'),one_pow,one_mul]
  simpa only [he] using wishWordCovariance_limit n hn c rows cols hrows hpos r hRatio

/-- Normalized trace products factorize in the limit as in (7.4):
the difference between their joint moment and product of means vanishes. -/
theorem wishWordNormalizedCovariance_vanish (n : Fin 2→ℕ) (hn : ∀ b,0<n b) (c : ∀ b,Fin (n b)→ι)
    (rows cols : ℕ→ℕ) (hrows : Tendsto rows atTop atTop) (hpos : ∀ k,0<rows k) (r : ℝ)
    (hRatio : Tendsto (fun k : ℕ=>(cols k:ℝ)/(rows k)) atTop (𝓝 r)) :
    Tendsto (fun k : ℕ=>wishWordNormalizedCovariance (rows k) (cols k) n c) atTop (𝓝 0) := by
  have hI : Tendsto (fun k : ℕ=>(rows k:ℂ)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun k : ℕ=>(rows k:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hrows)
    simpa [Function.comp_def,Complex.ofReal_inv] using (Complex.continuous_ofReal.tendsto 0).comp h
  have h := (hI.pow 2).mul (wishWordCovariance_limit n hn c rows cols hrows hpos r hRatio)
  rw [zero_pow (by decide : (2:ℕ)≠0),zero_mul] at h
  simpa only [wishWordNormalizedCovariance_eq] using h

/-- The one-boundary weighted sum is the ordinary disc geodesic
criterion: connectivity is automatic for a single true boundary. -/
theorem wishWordGenusLimit_single (n : Fin 1→ℕ) (c : ∀ b,Fin (n b)→ι) (r : ℂ) :
    wishWordGenusLimit n c 1 r=
      ∑ σ : Perm (WordPositions n),if PermColorRespect σ (wordBoundaryColor n c) ∧
        permutationCycleCount (wordBoundaryPerm n) σ=1+(∑ b,n b)
        then r^Nat.card (BoundaryVertex σ) else 0 := by
  classical
  unfold wishWordGenusLimit
  apply sum_congr rfl
  intro σ _
  have hc : PermConnected (wordBoundaryPerm n) σ := by
    intro i j
    have h : (wordBoundaryPerm n).SameCycle i j := (wordBoundary_sameCycle n i j).mp (Subsingleton.elim _ _)
    obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => exact Relation.EqvGen.refl _
    | succ k ih =>
      rw [pow_succ',Perm.mul_apply]
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inl rfl))
  simp [hc]

/-- The full normalized product-moment factorization into the two disc
limits, as in equation (7.4). -/
theorem wishWordNormalizedProduct_limit (n : Fin 2→ℕ) (hn : ∀ b,0<n b) (c : ∀ b,Fin (n b)→ι)
    (rows cols : ℕ→ℕ) (hrows : Tendsto rows atTop atTop) (hpos : ∀ k,0<rows k) (r : ℝ)
    (hRatio : Tendsto (fun k : ℕ=>(cols k:ℝ)/(rows k)) atTop (𝓝 r)) :
    Tendsto (fun k : ℕ=>∫ z,((rows k:ℂ)⁻¹*wishWordTrace (rows k) (cols k) (n 0) (c 0) z) *
      ((rows k:ℂ)⁻¹*wishWordTrace (rows k) (cols k) (n 1) (c 1) z)
      ∂iidComplexGaussian (ι×(Fin (rows k)×Fin (cols k)))) atTop
      (𝓝 (wishWordGenusLimit (fun _ : Fin 1=>n 0) (fun _=>c 0) 1 r *
        wishWordGenusLimit (fun _ : Fin 1=>n 1) (fun _=>c 1) 1 r)) := by
  have h0 := wishWord_normalizedMean_limit (fun _ : Fin 1=>n 0) (fun _=>hn 0) (fun _=>c 0)
    rows cols hrows hpos r hRatio
  have h1 := wishWord_normalizedMean_limit (fun _ : Fin 1=>n 1) (fun _=>hn 1) (fun _=>c 1)
    rows cols hrows hpos r hRatio
  simp_rw [← integral_const_mul] at h0 h1
  have h := (wishWordNormalizedCovariance_vanish n hn c rows cols hrows hpos r hRatio).add (h0.mul h1)
  rw [zero_add] at h
  convert h using 1
  funext k
  unfold wishWordNormalizedCovariance
  ring

end TruthMines.Core.Probability.GaussianWick.Wishart
