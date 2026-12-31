module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Annihilation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The intrinsic J-valued obstruction

We reconstruct a tensor from the scalar components of the lifted
defect. Its characterization and the annihilation theorem are independent
of choices of projections, coordinates, and bases.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity

open TensorProduct

variable {K B R : Type*} [Field K] [CommRing B] [Algebra K B] [Ring R] [Algebra K R]

theorem retraction {V : Type*} [AddCommGroup V] [Module K V] (S : Submodule K V) :
    ∃ p : V →ₗ[K] S, ∀ x : S, p x.val = x := by
  obtain ⟨p,hp⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  exact ⟨p,fun x => LinearMap.congr_fun hp x⟩

theorem subspace_tensor_ext {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {S : Submodule K V} {x y : S ⊗[K] W}
    (h : ∀ l : V →ₗ[K] K, extract S (l.comp S.subtype) x = extract S (l.comp S.subtype) y) :
    x = y := by
  obtain ⟨p,hp⟩ := retraction S
  apply tensor_ext
  intro l
  have e : (l.comp p).comp S.subtype = l := by
    ext z
    exact congrArg l (hp z)
  simpa only [e] using h (l.comp p)

namespace Pair.Lift

variable {P : Pair K R} {m J : Ideal B} {x : B ⊗[K] R}

theorem obstruction_congr (h : P.Lift m J x) {l r : B →ₗ[K] K}
    (he : ∀ b ∈ J, l b = r b) : h.obstruction l = h.obstruction r := by
  obtain ⟨v,hv,z,hz,eq⟩ := Submodule.mem_sup.mp h.equation
  have h₀ : extract B l z = extract B r z := by
    apply coefficients.induction hz
    · intro b hb w _
      rw [extract_tmul,extract_tmul,he _ hb]
    · intro a b ha hb
      rw [map_add,map_add,ha,hb]
  rw [obstruction, obstruction, ← sub_eq_zero, ← map_sub, QuotientData.toH_eq_zero]
  refine ⟨0,Submodule.zero_mem _,?_⟩
  change extract B l (P.defect x) - extract B r (P.defect x) - P.D 0 ∈ P.I
  rw [map_zero,sub_zero,← eq,map_add,map_add,h₀,add_sub_add_right_eq_sub]
  exact P.I.sub_mem (coefficients.extract_mem l hv) (coefficients.extract_mem r hv)

theorem exists_tensor (h : P.Lift m J x) :
    ∃ t : (J.restrictScalars K) ⊗[K] P.lieQuotient.H 2, ∀ l : B →ₗ[K] K,
      extract (J.restrictScalars K) (l.comp (J.restrictScalars K).subtype) t =
        h.obstruction l := by
  let S := J.restrictScalars K
  obtain ⟨p,hp⟩ := retraction S
  obtain ⟨q,hq⟩ := retraction (P.lieQuotient.cycles 2)
  refine ⟨TensorProduct.map p ((P.lieQuotient.toH 2).comp q) (P.defect x),fun l => ?_⟩
  rw [extract_map,LinearMap.comp_apply]
  let r := (l.comp S.subtype).comp p
  change P.lieQuotient.toH 2 (q (h.cycle r).val) = _
  rw [hq]
  apply h.obstruction_congr (l := r)
  intro b hb
  have e : p b = ⟨b,hb⟩ := hp ⟨b,hb⟩
  change l (p b).val = _
  rw [e]

/-- The obstruction in J ⊗ H²(A/I), reconstructed without choosing
a basis of the extension ideal. -/
def obstructionTensor (h : P.Lift m J x) :
    (J.restrictScalars K) ⊗[K] P.lieQuotient.H 2 :=
  (exists_tensor h).choose

theorem extract_obstructionTensor (h : P.Lift m J x) (l : B →ₗ[K] K) :
    extract (J.restrictScalars K) (l.comp (J.restrictScalars K).subtype)
      h.obstructionTensor = h.obstruction l :=
  (exists_tensor h).choose_spec l

theorem tensor_eq_zero (h : P.Lift m J x) :
    h.obstructionTensor = 0 ↔ ∀ l : B →ₗ[K] K, h.obstruction l = 0 := by
  constructor
  · intro ht l
    rw [← h.extract_obstructionTensor l,ht,map_zero]
  · intro he
    exact subspace_tensor_ext fun l => by rw [h.extract_obstructionTensor,he,map_zero]

/-- **Semiregularity annihilates the full obstruction tensor** for
every small extension and every index k. -/
theorem sigma_tensor [CharZero K] (h : P.Lift m J x) (k : ℕ) :
    (P.sigma k).lTensor (J.restrictScalars K) h.obstructionTensor = 0 := by
  apply subspace_tensor_ext
  intro l
  rw [extract_lTensor, h.extract_obstructionTensor, h.sigma_obstruction, map_zero]

end Pair.Lift
end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity
