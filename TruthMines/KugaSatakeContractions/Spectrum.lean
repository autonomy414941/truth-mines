module

public import TruthMines.KugaSatakeContractions.Metric
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Recovering the identity from polynomial square roots

Interpolate the possible choices of signs on the distinct eigenvalues.
Changing one sign at a time shows that the roots span the identity. We also
construct the real eigenbasis in the positive metric of a period.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS.Descent

open scoped Polynomial

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- Polynomial evaluation with its finite expansion exposed. -/
def polynomial (A : Module.End ℝ U) (p : ℝ[X]) : Module.End ℝ U :=
  ∑ n ∈ p.support, p.coeff n • (A ^ n)

theorem polynomial_apply (A : Module.End ℝ U) (p : ℝ[X]) (x : U) :
    polynomial A p x = ∑ n ∈ p.support, p.coeff n • ((A ^ n) x) := by
  simp only [polynomial, LinearMap.sum_apply, LinearMap.smul_apply]

theorem polynomial_eigen {A : Module.End ℝ U} {a : ℝ} {x : U}
    (h : A x = a • x) (p : ℝ[X]) : polynomial A p x = p.eval a • x := by
  have he (n : ℕ) : (A ^ n) x = a ^ n • x := by
    induction n with
    | zero => rw [pow_zero, pow_zero, Module.End.one_apply, one_smul]
    | succ n ih =>
      rw [pow_succ' A, Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ]
  rw [polynomial_apply, Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [he, smul_smul]

variable {ι : Type*} [Fintype ι] {A : Module.End ℝ U}

/-- Diagonalize an arbitrary scalar function on the finite spectrum. -/
theorem interpolate (b : Module.Basis ι ℝ U) (a : ι → ℝ) (he : ∀ i, A (b i) = a i • b i)
    (f : ℝ → ℝ) : ∃ p : ℝ[X], ∀ i, polynomial A p (b i) = f (a i) • b i := by
  classical
  let s := Finset.univ.image a
  refine ⟨Lagrange.interpolate s id f, fun i => ?_⟩
  have h := Lagrange.eval_interpolate_at_node (v := id) (s := s) f
    (Set.injOn_id _) (show a i ∈ s from Finset.mem_image_of_mem a (Finset.mem_univ i))
  rw [polynomial_eigen (he i), show Polynomial.eval (a i) (Lagrange.interpolate s id f) =
    f (a i) from h]

theorem root_from_values (b : Module.Basis ι ℝ U) (a : ι → ℝ)
    (he : ∀ i, A (b i) = a i • b i)
    (f : ℝ → ℝ) (hf : ∀ i, f (a i) ^ 2 = a i) :
    ∃ p : ℝ[X], (∀ x, polynomial A p (polynomial A p x) = A x) ∧
      ∀ i, polynomial A p (b i) = f (a i) • b i := by
  obtain ⟨p, hp⟩ := interpolate b a he f
  have e : (polynomial A p).comp (polynomial A p) = A := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, hp, map_smul, hp, smul_smul, ← sq, hf, he]
  exact ⟨p, DFunLike.congr_fun e, hp⟩

/-- A general spanning theorem for polynomial square roots. -/
theorem identity_of_roots (b : Module.Basis ι ℝ U) (a : ι → ℝ)
    (he : ∀ i, A (b i) = a i • b i) (ha : ∀ i, 0 < a i)
    (M : Submodule ℝ (Module.End ℝ U))
    (hm : ∀ p : ℝ[X], (∀ x, polynomial A p (polynomial A p x) = A x) →
      polynomial A p ∈ M) : (LinearMap.id : Module.End ℝ U) ∈ M := by
  classical
  obtain ⟨p, hp, ep⟩ := root_from_values b a he Real.sqrt (fun i => Real.sq_sqrt (ha i).le)
  let f := fun u t : ℝ => if t = u then -Real.sqrt t else Real.sqrt t
  have hf (u : ℝ) (i : ι) : f u (a i) ^ 2 = a i := by
    unfold f
    split <;> simp [Real.sq_sqrt (ha i).le]
  choose q hq eq using fun u => root_from_values b a he (f u) (hf u)
  let V := fun u : ℝ => (2 * Real.sqrt u)⁻¹ • (polynomial A p - polynomial A (q u))
  have mem (u : ℝ) : V u ∈ M := M.smul_mem _ (M.sub_mem (hm p hp) (hm (q u) (hq u)))
  have proj (u : ℝ) (i : ι) : V u (b i) = if a i = u then b i else 0 := by
    simp only [V, LinearMap.smul_apply, LinearMap.sub_apply, ep, eq, f]
    split
    · rename_i hi
      rw [← hi, ← sub_smul, sub_neg_eq_add, ← two_mul,
        inv_smul_smul₀ (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (ha i)).ne')]
    · rw [sub_self, smul_zero]
  let s := Finset.univ.image a
  have iden : (LinearMap.id : Module.End ℝ U) = ∑ u ∈ s, V u := by
    apply b.ext
    intro i
    have hi : a i ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [LinearMap.id_apply, LinearMap.sum_apply]
    simp [proj, hi]
  rw [iden]
  exact M.sum_mem fun u _ => mem u

end KS.Descent

namespace KS

open CliffordAlgebra

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
  {q r : QuadraticForm ℝ U}

namespace Frame

variable {P : Frame q}

/-- Inner product data on the original real vector space. -/
@[instance_reducible] def positiveCore (P : Frame q) (hn : P.NegativeComplement) :
    InnerProductSpace.Core ℝ U where
  inner := P.metric
  conj_inner_symm x y := P.metric_comm y x
  re_inner_nonneg x := by
    change 0 ≤ P.metric x x
    by_cases hx : x = 0
    · rw [hx, metric]; simp [QuadraticMap.polar]
    exact (metric_pos hn hx).le
  add_left x y z := P.metric_add x y z
  smul_left x y t := P.metric_smul t x y
  definite x hx := by
    by_contra he
    exact (metric_pos hn he).ne' hx

theorem eigenbasis [FiniteDimensional ℝ U] (P : Frame q) (hn : P.NegativeComplement)
    (A : Module.End ℝ U) (hs : ∀ x y, P.metric (A x) y = P.metric x (A y))
    (hp : ∀ z, z ≠ 0 → 0 < P.metric (A z) z) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ U)) ℝ U, ∃ a : Fin (Module.finrank ℝ U) → ℝ,
      (∀ i, A (b i) = a i • b i) ∧ ∀ i, 0 < a i := by
  let : InnerProductSpace.Core ℝ U := P.positiveCore hn
  let : NormedAddCommGroup U := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ U := InnerProductSpace.ofCore (P.positiveCore hn).toCore
  have ha : A.IsSymmetric := hs
  let b := (ha.eigenvectorBasis rfl).toBasis
  let a := ha.eigenvalues rfl
  have he (i) : A (b i) = a i • b i := by
    simpa only [b, a, OrthonormalBasis.coe_toBasis, RCLike.ofReal_real_eq_id, id_eq] using
      ha.apply_eigenvectorBasis rfl i
  refine ⟨b, a, he, fun i => ?_⟩
  have h := hp (b i) (b.ne_zero i)
  rw [he, metric_smul] at h
  exact pos_of_mul_pos_left h (metric_pos hn (b.ne_zero i)).le

end Frame

end KS

end TruthMines.KugaSatakeContractions
