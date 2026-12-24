module

public import TruthMines.Core.NumberTheory.PadicHodge.AdicRationalRepresentation
public import TruthMines.Core.NumberTheory.PadicHodge.PadicUniformDenominator
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Finite free adic lattices and their rationalizations

For a finite continuous integral coordinate system, the actual
adic tensor module has the corresponding rational coordinate system.
The tensor map is a topological embedding whose image is coordinatewise
integral. Compact families in the rational space admit one common
denominator in all coordinates. The tensor group action is jointly
continuous whenever the integral action is.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open scoped Padic TensorProduct nonZeroDivisors
open CategoryTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (T : TopRep ℤ_[ℓ] G)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Rational coordinates obtained from actual tensor extension of
integral coordinates via the native tensor-product equivalence. -/
def adicRationalPiCoordinate (e : (T : Type) ≃ₗ[ℤ_[ℓ]] (ι → ℤ_[ℓ])) :
    adicRationalSpace ℓ T ≃L[ℚ_[ℓ]] (ι → ℚ_[ℓ]) := by
  let q : adicRationalSpace ℓ T ≃ₗ[ℚ_[ℓ]] (ι → ℚ_[ℓ]) :=
    (e.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _).trans
      (TensorProduct.piScalarRight ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ] ι)
  exact {q with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap q.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap q.symm.toLinearMap}

theorem adicRationalPiCoordinate_inclusion (e : (T : Type) ≃ₗ[ℤ_[ℓ]] (ι → ℤ_[ℓ]))
    (x : T) (k : ι) :
    adicRationalPiCoordinate ℓ T e (adicRationalInclusion ℓ T x) k = (e x k : ℚ_[ℓ]) := by
  change (TensorProduct.piScalarRight ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ] ι)
    (e.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ (1 ⊗ₜ x)) k = _
  rw [LinearEquiv.baseChange_tmul, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul]
  change e x k • (1 : ℚ_[ℓ]) = _
  simp [Algebra.smul_def]

variable (e : (T : Type) ≃L[ℤ_[ℓ]] (ι → ℤ_[ℓ]))

include e in
/-- The canonical tensor inclusion is an embedding for a finite free
lattice in its usual module topology. -/
theorem adicRationalInclusion_isEmbedding : Topology.IsEmbedding (adicRationalInclusion ℓ T) := by
  let c := adicRationalPiCoordinate ℓ T e.toLinearEquiv
  have hcomp : c ∘ adicRationalInclusion ℓ T =
      (fun a : ι → ℤ_[ℓ] => fun k => (a k : ℚ_[ℓ])) ∘ e :=
    funext fun x => funext (adicRationalPiCoordinate_inclusion ℓ T e.toLinearEquiv x)
  have hp : Topology.IsEmbedding (fun a : ι → ℤ_[ℓ] => fun k => (a k : ℚ_[ℓ])) :=
    Topology.IsEmbedding.piMap (fun _ => Topology.IsEmbedding.subtypeVal)
  have h : Topology.IsEmbedding (c ∘ adicRationalInclusion ℓ T) := by
    rw [hcomp]
    exact hp.comp e.toHomeomorph.isEmbedding
  exact ⟨(c.toHomeomorph.isInducing.of_comp_iff).1 h.isInducing,
    fun x y hxy => h.injective (congrArg c hxy)⟩

/-- The image of the actual integral lattice consists of precisely the
vectors with integral coordinates. -/
theorem mem_adicRationalInclusion_range_iff (v : adicRationalSpace ℓ T) :
    v ∈ Set.range (adicRationalInclusion ℓ T) ↔
      ∀ k, ‖adicRationalPiCoordinate ℓ T e.toLinearEquiv v k‖ ≤ 1 := by
  let c := adicRationalPiCoordinate ℓ T e.toLinearEquiv
  constructor
  · rintro ⟨x,rfl⟩ k
    rw [adicRationalPiCoordinate_inclusion]
    exact (e x k).prop
  · intro hv
    let a : ι → ℤ_[ℓ] := fun k => ⟨c v k,hv k⟩
    refine ⟨e.symm a,c.injective ?_⟩
    funext k
    change adicRationalPiCoordinate ℓ T e.toLinearEquiv
      (adicRationalInclusion ℓ T (e.symm a)) k = c v k
    rw [adicRationalPiCoordinate_inclusion]
    exact congrArg (fun u : ι → ℤ_[ℓ] => (u k : ℚ_[ℓ])) (e.apply_symm_apply a)

include e in
/-- One coefficient denominator works for all coordinates throughout
the image of a continuous function from a compact space. -/
theorem adicRational_uniform_denominator {D : Type} [TopologicalSpace D] [CompactSpace D]
    (f : D → adicRationalSpace ℓ T) (hf : Continuous f) :
    ∃ s : (ℤ_[ℓ])⁰, ∀ u, ∃ x : T,
      adicRationalInclusion ℓ T x = (algebraMap ℤ_[ℓ] ℚ_[ℓ] (s : ℤ_[ℓ])) • f u := by
  let c := adicRationalPiCoordinate ℓ T e.toLinearEquiv
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  let F : D × ι → ℚ_[ℓ] := fun p => c (f p.1) p.2
  have hF : Continuous F := continuous_prod_of_discrete_right.2
    (fun k => (continuous_apply k).comp (c.continuous.comp hf))
  obtain ⟨n,hn⟩ := padicUniformPower ℓ F hF
  have hne : (ℓ : ℤ_[ℓ])^n ≠ 0 := pow_ne_zero _
    (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)
  let s : (ℤ_[ℓ])⁰ := ⟨(ℓ : ℤ_[ℓ])^n,mem_nonZeroDivisors_iff_ne_zero.mpr hne⟩
  refine ⟨s,fun u => (mem_adicRationalInclusion_range_iff ℓ T e _).2 ?_⟩
  intro k
  rw [map_smul]
  change ‖(algebraMap ℤ_[ℓ] ℚ_[ℓ] ((ℓ : ℤ_[ℓ])^n)) • c (f u) k‖ ≤ 1
  rw [map_pow,map_natCast,smul_eq_mul]
  exact hn (u,k)

variable [TopologicalSpace G]

include e in
/-- The actual rationalized action is jointly continuous whenever the
integral representation has a jointly continuous action. -/
theorem adicRationalRep_action_continuous
    (hact : Continuous (fun z : G × T => T.ρ z.1 z.2)) :
    Continuous (fun z : G × adicRationalRep ℓ T => (adicRationalRep ℓ T).ρ z.1 z.2) := by
  let c := adicRationalPiCoordinate ℓ T e.toLinearEquiv
  let b : ι → T := fun k => e.symm (Pi.single k 1)
  have hb (k : ι) : c (adicRationalInclusion ℓ T (b k)) = Pi.single k 1 := by
    funext i
    change adicRationalPiCoordinate ℓ T e.toLinearEquiv
      (adicRationalInclusion ℓ T (e.symm (Pi.single k 1))) i = _
    rw [adicRationalPiCoordinate_inclusion]
    exact (congrArg (fun u : ι → ℤ_[ℓ] => (u i : ℚ_[ℓ]))
      (e.apply_symm_apply (Pi.single k 1))).trans (by by_cases h : i = k <;> simp [h])
  have hsum (v : adicRationalSpace ℓ T) :
      v = ∑ k, c v k • adicRationalInclusion ℓ T (b k) := by
    apply c.injective
    rw [map_sum]
    simp only [map_smul, hb]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    simp
  have heq : (fun z : G × adicRationalRep ℓ T => (adicRationalRep ℓ T).ρ z.1 z.2) =
      (fun z => ∑ k, c z.2 k • adicRationalInclusion ℓ T (T.ρ z.1 (b k))) := by
    funext z
    conv_lhs => rw [hsum z.2]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, ← adicRationalInclusion_equivariant]
  rw [heq]
  exact continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp (c.continuous.comp continuous_snd)).smul
      ((adicRationalInclusion_isEmbedding ℓ T e).continuous.comp
        (hact.comp (continuous_fst.prodMk continuous_const)))

end TruthMines.Core.NumberTheory.PadicHodge
