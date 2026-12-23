module

public import TruthMines.HodgeChernLifting.ScalarExtension
public import TruthMines.HodgeChernLifting.Dominance

/-!
# Horizontal components from the nonlinear Chern cone

Consider a local slice on which the curvature error is a linear
combination of finitely many obstruction representatives. The
coefficients and representatives can both vary. The reduced zero
locus is unchanged on retaining only a linear projection of the
coefficients whose kernel misses the projectivized Chern cone.

On a slice with isolated closed fibre, Krull's height theorem then
forces a component away from the special fibre as soon as the slice
dimension exceeds the number of retained equations. This allows
nontrivial lower-degree trace kernels, and does not require a section
over the original parameter or a reduced special fibre.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open IsLocalRing
open scoped TensorProduct

universe u

variable {A : Type u} [CommRing A] [IsLocalRing A]
variable {R ι δ κ : Type*} [Ring R] [Algebra A R] [Fintype ι]

/-- Over every field above the closed point, the projectivized kernel
of the projection is disjoint from the common zero set of the ordered
moment polynomials. This only tests the closed-fibre multiplications,
the traces, and the mixed component. -/
def SeparatesCone (τ : κ → R →ₗ[A] A) (q : ι → R) (b : R) (p : δ → ι → A) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra A K], (∀ x ∈ maximalIdeal A, algebraMap A K x = 0) →
    ∀ y : ι → K, (∀ j, ∑ i, algebraMap A K (p j i) * y i = 0) →
    (∀ l, ChernEquations (extendTrace K (τ l)) (combination (A := A) q y)
      (1 ⊗ₜ[A] b) 0) → ∀ i, y i = 0

/-- Set-theoretic elimination of obstruction equations by the full
nonlinear Chern cone. No dimension bound on the linear kernel enters. -/
theorem chern_radical {a : ι → A} {p : δ → ι → A} {τ : κ → R →ₗ[A] A}
    {q : ι → R} {b c : R} (ha : ∀ i, a i ∈ maximalIdeal A)
    (hc : ∀ l, ChernEquations (τ l) (∑ i, a i • q i) b c)
    (hsep : SeparatesCone τ q b p) :
    (equations a).radical = (equations (project p a)).radical := by
  apply radical_projection
  intro V _ _ _ g hg s hs y hy hp
  let _ : Algebra A V := g.toAlgebra
  let K := ResidueField V
  let _ : Field K := inferInstanceAs (Field (ResidueField V))
  let _ : Algebra A K := ((residue V).comp g).toAlgebra
  let ρ : V →ₐ[A] K := { (residue V) with commutes' := fun _ => rfl }
  have hzero (x : A) (hx : x ∈ maximalIdeal A) : algebraMap A K x = 0 :=
    (residue_eq_zero_iff _).mpr (fun hunit => hx (hg.1 x hunit))
  by_cases hr : ρ s = 0
  · have hproj (j : δ) : ∑ i, algebraMap A K (p j i) * ρ (y i) = 0 := by
      have he := congrArg ρ (hp j)
      rw [map_sum, map_zero] at he
      simp only [map_mul] at he
      exact he
    have hz := hsep K hzero (fun i => ρ (y i)) hproj (fun l =>
      (hc l).specialize hs hy ρ hr)
    exact fun i => (residue_eq_zero_iff _).mp (hz i)
  · intro i
    have h0 : ρ (g (a i)) = 0 := hzero _ (ha i)
    rw [hy, map_mul] at h0
    exact (residue_eq_zero_iff _).mp ((mul_eq_zero.mp h0).resolve_left hr)

variable {B : Type*} [CommRing B] [IsDomain B] [IsLocalRing B] [IsNoetherianRing B]
variable [IsNoetherianRing A] [Fintype δ] [HasUniqueDiv A]

/-- **Horizontal Chern criterion.** Over a local parameter ring, start
with a curved pencil and a family of odd corrections. Suppose their
curvature coefficients have isolated zero on the closed fibre of the
chosen slice. It suffices to count a projection separating the Chern
cone. A prime over zero annihilates every curvature coefficient, hence
also the corrected curvature in the corresponding scalar extension. -/
theorem horizontalChernCriterion
    {s : R →+* R} {d e : R →+ R} {f b c x : R} (φ : B →+* A) [IsLocalHom φ]
    (hcurv : IsCurved (Polynomial.mapRingHom s) (pencil d e) (total f b c))
    (τ : κ → R →ₗ[A] A)
    (htr : ∀ l, IsTrace s d (τ l).toAddMonoidHom)
    (he : ∀ l z, τ l (e z) = 0)
    (hper : ∀ l j, Polynomial.X ^ j ∣ onCoeffs (τ l).toAddMonoidHom (total f b c ^ j))
    (hx : s x = -x)
    (a : ι → A) (q : ι → R) (p : δ → ι → A)
    (heq : f + d x + x*x = ∑ i, a i • q i) (ha : ∀ i, a i ∈ maximalIdeal A)
    (hsep : SeparatesCone τ q (b + e x) p)
    (hiso : (equations a ⊔ (maximalIdeal B).map φ).radical = maximalIdeal A)
    (hdim : (Fintype.card δ : ℕ∞) + (maximalIdeal B).height ≤ (maximalIdeal A).height) :
    ∃ P : Ideal A, P.IsPrime ∧ P.comap φ = ⊥ ∧ (∀ i, a i ∈ P) ∧
      (1 : A ⧸ P) ⊗ₜ[A] (f + d x + x*x) = 0 := by
  have hcoeff (l : κ) : ChernEquations (τ l) (∑ i, a i • q i) (b + e x) c := by
    rw [← heq]
    apply chernEquations_of_dvd
    intro j
    have h := hcurv.pencil_invariant (htr l) (he l)
      (x := x) (by simp [Polynomial.coe_mapRingHom, hx]) j
    unfold twist at h
    rw [h]
    exact hper l j
  have hred := chern_radical ha hcoeff hsep
  obtain ⟨P, hP, hp, ht⟩ := dominant_prime_of_projection φ a p hred hiso hdim
  have hmem := equations_le.mp hp
  refine ⟨P, hP, ht, hmem, ?_⟩
  rw [heq, TensorProduct.tmul_sum]
  apply Finset.sum_eq_zero
  intro i _
  have ha0 : algebraMap A (A ⧸ P) (a i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hmem i)
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, ha0, zero_mul, TensorProduct.zero_tmul]

end TruthMines.HodgeChernLifting
