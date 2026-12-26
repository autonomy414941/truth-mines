module

public import Mathlib.Algebra.Lie.AdjointAction.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TruthMines.Results.LefschetzPrimitiveLifting.Radical
public import TruthMines.Results.LefschetzPrimitiveLifting.Square

/-!
# Trace duality and the approximate lowering

Weights are for the adjoint action. The trace pairing is allowed to be
degenerate, both on the algebra and on its weight-zero part.
-/

@[expose] public section

set_option autoImplicit false

open LinearMap LieAlgebra

namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V B : Type*} [Field K] [CharZero K]
    [Ring B] [Algebra K B] [FiniteDimensional K B]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]

local notation "D" => ad K B
variable {h e f x : B} (ρ : B →ₐ[K] Module.End K V)
local notation "T" => LinearMap.comp (trace K V) (AlgHom.toLinearMap ρ)

omit [CharZero K] [FiniteDimensional K B] [FiniteDimensional K V] in
theorem map_bracket (a b : B) : ρ ⁅a, b⁆ = ⁅ρ a, ρ b⁆ := by
  rw [Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]

omit [CharZero K] [FiniteDimensional K B] [FiniteDimensional K V] in
theorem trace_rotate (a b c : B) : T (⁅a, b⁆ * c) = T (a * ⁅b, c⁆) := by
  change trace K V (ρ _) = trace K V (ρ _)
  rw [map_mul ρ, map_mul ρ, map_bracket, map_bracket, trace_lie_mul_eq]

omit [CharZero K] [FiniteDimensional K B] [FiniteDimensional K V] in
theorem trace_skew (a b c : B) : T (⁅a, b⁆ * c) = - T (b * ⁅a, c⁆) := by
  rw [← lie_skew a b, neg_mul, map_neg, trace_rotate]

omit [FiniteDimensional K B] in
theorem no_shadow (hρ : Function.Injective ρ) (hs : (ρ h).IsSemisimple) (c : K)
    (y : B) (hy : ⁅h, ⁅h, y⁆ - c • y⁆ - c • (⁅h, y⁆ - c • y) = 0) :
    ⁅h, y⁆ - c • y = 0 := by
  let g := ad K (Module.End K V) (ρ h)
  have hg : g.IsSemisimple := LieAlgebra.ad_isSemisimple_of_isSemisimple hs
  have hy' := congrArg ρ hy
  simp only [map_sub, map_smul, map_bracket, map_zero] at hy'
  have hcy : ρ y ∈ g.eigenspace c := by
    rw [← hg.isFinitelySemisimple.genEigenspace_eq_eigenspace c (k := 2) (by decide)]
    refine Module.End.mem_genEigenspace.mpr ⟨2, by simp, ?_⟩
    rw [mem_ker, pow_two, Module.End.mul_apply]
    simpa only [g, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, ad_apply] using hy'
  apply hρ
  rw [map_sub, map_bracket, map_smul, map_zero, sub_eq_zero]
  exact Module.End.mem_eigenspace_iff.mp hcy

theorem split_weight (hρ : Function.Injective ρ) (hs : (ρ h).IsSemisimple)
    (c : K) (z : B) :
    ∃ a b : B, ⁅h, a⁆ = c • a ∧ z = a + (⁅h, b⁆ - c • b) := by
  let g : Module.End K B := D h - c • 1
  have hi : range g ⊓ ker g = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    obtain ⟨⟨v, rfl⟩, hv⟩ := Submodule.mem_inf.mp hu
    exact no_shadow ρ hρ hs c v hv
  have htop : range g ⊔ ker g = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hz := Submodule.finrank_sup_add_finrank_inf_eq (range g) (ker g)
    rw [hi, finrank_bot, add_zero, finrank_range_add_finrank_ker] at hz
    exact hz
  obtain ⟨v, ⟨b, rfl⟩, a, ha, hz⟩ :=
    Submodule.mem_sup.mp (show z ∈ range g ⊔ ker g from htop.symm ▸ Submodule.mem_top)
  exact ⟨a, b, sub_eq_zero.mp (show ⁅h, a⁆ - c • a = 0 from ha),
    hz.symm.trans (add_comm _ _)⟩

/-- To test a homogeneous element it suffices to pair against the opposite
weight. The test is in the algebra, not the ambient matrix space. -/
theorem test_opposite (hρ : Function.Injective ρ) (hs : (ρ h).IsSemisimple)
    {c : K} (hw : ⁅h, x⁆ = c • x) (test : ∀ y, ⁅h, y⁆ = -c • y → T (x * y) = 0)
    (y : B) : T (x * y) = 0 := by
  obtain ⟨a, b, ha, rfl⟩ := split_weight ρ hρ hs (-c) y
  rw [mul_add, map_add, test a ha, zero_add, mul_sub, map_sub,
    ← trace_rotate, ← lie_skew x h, hw, neg_mul, smul_mul_assoc, mul_smul_comm,
    map_neg, map_smul, map_smul, neg_smul, sub_self]

theorem approximation (hρ : Function.Injective ρ) (hs : (ρ h).IsSemisimple)
    (he : ⁅h, e⁆ = (2 : K) • e)
    (test : ∀ z : B, ⁅h, z⁆ = 0 → (∀ b : B, T (⁅e, z⁆ * b) = 0) → T (h * z) = 0) :
    ∃ f : B, ⁅h, f⁆ = (-2 : K) • f ∧ ⁅e, f⁆ - h ∈ Ring.jacobson B := by
  let W := ker (D h)
  let U := Module.End.eigenspace (D h) (-2 : K)
  let form : W →ₗ[K] U →ₗ[K] K :=
    LinearMap.mk₂ K (fun z b => T (⁅e, b.val⁆ * z.val))
      (by intros; rw [Submodule.coe_add, mul_add, map_add])
      (by intros; rw [Submodule.coe_smul_of_tower, mul_smul_comm, map_smul])
      (by intros; rw [Submodule.coe_add, lie_add, add_mul, map_add])
      (by intros; rw [Submodule.coe_smul_of_tower, lie_smul, smul_mul_assoc, map_smul])
  let phi : W →ₗ[K] K := T ∘ₗ (mulLeft K h) ∘ₗ W.subtype
  have hp : phi ∈ range form.flip := by
    rw [← dualAnnihilator_ker_eq_range_flip, Submodule.mem_dualAnnihilator]
    intro z hz
    have hz0 : ⁅h, z.val⁆ = 0 := z.property
    have hz2 : ⁅h, ⁅e, z.val⁆⁆ = (2 : K) • ⁅e, z.val⁆ := by
      rw [leibniz_lie, he, smul_lie, hz0, lie_zero, add_zero]
    apply test z.val hz0
    apply test_opposite ρ hρ hs hz2
    intro b hb
    have a := LinearMap.congr_fun (mem_ker.mp hz) (⟨b, Module.End.mem_eigenspace_iff.mpr hb⟩ : U)
    change T (⁅e, b⁆ * z.val) = 0 at a
    rw [trace_skew, neg_eq_zero] at a
    change trace K V (ρ _) = 0
    rw [map_mul ρ, trace_mul_comm, ← map_mul ρ]
    exact a
  obtain ⟨b, hb⟩ := hp
  have hbw : ⁅h, b.val⁆ = (-2 : K) • b.val := Module.End.mem_eigenspace_iff.mp b.property
  refine ⟨b.val, hbw, mem_jacobson_of_trace ρ hρ _ ?_⟩
  have hc : ⁅h, ⁅e, b.val⁆ - h⁆ = (0 : K) • (⁅e, b.val⁆ - h) := by
    rw [lie_sub, bracket_weight he hbw, neg_add_cancel, zero_smul, lie_self, sub_zero, zero_smul]
  apply test_opposite ρ hρ hs hc
  intro a ha
  rw [neg_zero, zero_smul] at ha
  rw [sub_mul, map_sub, sub_eq_zero]
  exact LinearMap.congr_fun hb (⟨a, ha⟩ : W)

end
end TruthMines.Results.LefschetzPrimitiveLifting
