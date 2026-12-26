module

public import TruthMines.Results.LefschetzPrimitiveLifting.Slots
public import TruthMines.Results.LefschetzPrimitiveLifting.Primitive
public import TruthMines.Results.LefschetzPrimitiveLifting.Gram

/-!
# The permutation pairing survives passage to the quotient

The first factor of the test is the grading commutator. It is orthogonal
to every ambient primitive after inserting the sign. Partial trace ensures
that the test vectors remain numerically primitive on the power.
-/

@[expose] public section

set_option autoImplicit false
namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

open LinearMap Module Equiv
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
variable {K ι : Type*} [Field K] [Fintype ι] {m : ℕ}
  {C : Subalgebra K (End K (Power K ι m))}
  {A : Subalgebra K (End K (ι → K))} {z h e f : End K (ι → K)}
  {s : End K (Power K ι m)}

local notation "P" => place K ι
local notation "T" => trace K (Power K ι m)

omit [Fintype ι] in
theorem tensor_in {a : End K (ι → K)} (ha : TensorProduct.map a 1 ∈ C)
    {w : End K ((Fin m → ι) → K)} (hw : TensorProduct.map 1 w ∈ C) :
    TensorProduct.map a w ∈ C := by
  simpa only [← TensorProduct.map_mul, mul_one, one_mul] using C.mul_mem ha hw

omit [Fintype ι] in
/-- Numerical vanishing is stable under adjoining an allowed operator on
the remaining factors. This is where closure under partial trace is used. -/
theorem extend_null (ht : partialTraceClosed A C) (hz : z ∈ traceAnnihilator A)
    {w : End K ((Fin m → ι) → K)} (hw : TensorProduct.map 1 w ∈ C) :
    TensorProduct.map z w ∈ traceAnnihilator C := by
  intro y hy
  obtain ⟨a, ha, hac⟩ := ht _ (C.mul_mem hw hy)
  have h0 := hac z
  rw [← mul_assoc, ← TensorProduct.map_mul, mul_one, one_mul] at h0
  exact h0.trans (hz a ha)

omit [Fintype ι] in
theorem extend_witness (ht : partialTraceClosed A C)
    (ha : ∀ a ∈ A, TensorProduct.map a 1 ∈ C)
    (hp : ∀ σ : Perm (Fin m), TensorProduct.map 1 (P σ) ∈ C)
    (hs : s ∈ C) (hsh : s * total m h = total m h * s)
    (hse : s * total m e = -(total m e * s))
    (hz : z ∈ A) (hz0 : ⁅h, z⁆ = 0) (hz1 : ⁅e, z⁆ ∈ traceAnnihilator A)
    (σ : Perm (Fin m)) :
    s * TensorProduct.map z (P σ) ∈ numericalPrimitive C (total m h) (total m e) := by
  apply signed_primitive hs hsh hse (tensor_in (ha _ hz) (hp _))
  · rw [total_place, hz0]
    ext; simp
  · rw [total_place]
    exact extend_null ht hz1 (hp σ)

omit [Fintype ι] in
theorem trace_from_bracket {U : Type*} [AddCommGroup U] [Module K U]
    (D : Subalgebra K (End K U)) {g b a y v : End K U} (ha : a ∈ D)
    (hg : ⁅g, b⁆ = a) (hy : ⁅g, y⁆ = 0) (hv : v - y ∈ traceAnnihilator D) :
    trace K U (a * v) = 0 := by
  have h0 : trace K U (a * y) = 0 := by
    rw [← hg, ← lie_skew, neg_mul, map_neg, trace_lie_mul_eq, hy, mul_zero, map_zero, neg_zero]
  have hh := hv a ha
  rw [trace_mul_comm, mul_sub, map_sub, h0, sub_zero] at hh
  exact hh

omit [Fintype ι] in
/-- An ambient primitive, even a non-algebraic one, has zero pairing
against each of these test operators. -/
theorem detect_ambient (he : ⁅e, f⁆ = h)
    (hh : TensorProduct.map h 1 ∈ C)
    (hp : ∀ σ : Perm (Fin m), TensorProduct.map 1 (P σ) ∈ C)
    (hs : s ∈ C) (hse : s * total m e = -(total m e * s))
    {x : End K (Power K ι m)} (hx : x ∈ ambientLifts C (total m e))
    (σ : Perm (Fin m)) : T (TensorProduct.map h (P σ) * (s*x)) = 0 := by
  obtain ⟨y, hy, hrad⟩ := unsigned_lift hs hse hx
  have htest := total_place e f σ
  rw [he] at htest
  exact trace_from_bracket C (tensor_in hh (hp σ)) htest hy hrad

theorem perm_pair (hss : s * s = 1) (h z : End K (ι → K))
    (σ τ : Perm (Fin m)) :
    T (TensorProduct.map h (P σ⁻¹) * (s * (s * TensorProduct.map z (P τ)))) =
      trace K _ (h * z) * permGram K ι m σ τ := by
  rw [← mul_assoc s, hss, one_mul, ← TensorProduct.map_mul, place_mul,
    trace_tensorProduct', place_trace]
  rfl

omit [Fintype ι] in
theorem matrix_bound_of_pairings {I U : Type*} [Fintype I] [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] (Q R : Submodule K U) (a : I → U) (b : U →ₗ[K] (I → K))
    (M : Matrix I I K) (ha : ∀ i, a i ∈ Q) (hb : R ≤ ker b)
    (hpair : ∀ i j, b (a j) i = M i j) :
    M.rank ≤ finrank K (Q.map R.mkQ) := by
  let L := R.liftQ b hb
  have hle : Submodule.span K (Set.range M.col) ≤ (Q.map R.mkQ).map L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    refine ⟨R.mkQ (a j), ⟨a j, ha j, rfl⟩, ?_⟩
    exact funext fun i => hpair i j
  rw [Matrix.rank_eq_finrank_span_cols]
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)

/-- Each permutation matrix contributes a trace witness. Even if we
enlarge the algebra on the power, the same Gram matrix survives. -/
theorem gram_le_defect
    (ht : partialTraceClosed A C)
    (ha : ∀ a ∈ A, TensorProduct.map a 1 ∈ C)
    (hp : ∀ σ : Perm (Fin m), TensorProduct.map 1 (P σ) ∈ C)
    (hh : h ∈ A) (he : ⁅e, f⁆ = h)
    (hs : s ∈ C) (hss : s * s = 1) (hsh : s * total m h = total m h * s)
    (hse : s * total m e = -(total m e * s))
    (hz : z ∈ A) (hz0 : ⁅h, z⁆ = 0) (hz1 : ⁅e, z⁆ ∈ traceAnnihilator A)
    (hne : trace K _ (h*z) ≠ 0) :
    (permGram K ι m).rank ≤ liftingDefect C (total m h) (total m e) := by
  let b : End K (Power K ι m) →ₗ[K] (Perm (Fin m) → K) :=
    LinearMap.pi (fun σ => (trace K _ (h*z))⁻¹ •
      (T ∘ₗ mulLeft K (TensorProduct.map h (P σ⁻¹)) ∘ₗ mulLeft K s))
  apply matrix_bound_of_pairings (a := fun σ => s * TensorProduct.map z (P σ)) (b := b)
  · exact extend_witness ht ha hp hs hsh hse hz hz0 hz1
  · intro x hx
    change b x = 0
    funext σ
    change (trace K _ (h*z))⁻¹ * T (TensorProduct.map h (P σ⁻¹) * (s*x)) = 0
    rw [detect_ambient he (ha h hh) hp hs hse hx, mul_zero]
  · intro σ τ
    change (trace K _ (h*z))⁻¹ *
      T (TensorProduct.map h (P σ⁻¹) * (s*(s * TensorProduct.map z (P τ)))) = _
    rw [perm_pair hss, inv_mul_cancel_left₀ hne]

end
end TruthMines.Results.LefschetzPrimitiveLifting
