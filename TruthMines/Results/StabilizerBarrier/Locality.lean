module

public import TruthMines.Results.StabilizerBarrier.Qubits

/-!
# Input cones, retained support and changes of basis
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate
open TruthMines.Results.StabilizerEnergy (Compatible)
open TruthMines.Core.InformationTheory.Quantum.BinaryWeyl (spin pauli spin_move spin_apply phase phase_ne)

variable {n m : ℕ} {Ω : Type} [Fintype Ω]

theorem disjoint_word {S T : Wires n} (h : Disjoint S T) {p q : Label n}
    (hp : p ∈ supported S) (hq : q ∈ supported T) : Compatible p q := by
  unfold Compatible dotProduct
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · obtain ⟨hx,hz⟩ := hq i (Finset.disjoint_left.mp h hi)
    simp [hx,hz]
  · obtain ⟨hx,hz⟩ := hp i hi
    simp [hx,hz]

theorem spin_commutes {S T : Wires n} (h : Disjoint S T) {p : Label n}
    (hp : p ∈ supported S) {A : TruthMines.Core.InformationTheory.Quantum.BinaryWeyl.Op n} (ha : A ∈ onWires T) :
    Commute (spin p) A := by
  unfold onWires at ha
  induction ha using Submodule.span_induction with
  | mem B hb =>
    obtain ⟨q,hq,rfl⟩ := hb
    show _ * _ = _ * _
    apply LinearMap.ext
    intro v
    exact (spin_move (disjoint_word h hp hq) v).symm
  | zero => exact Commute.zero_right _
  | add B C _ _ hb hc => exact hb.add_right hc
  | smul z B _ hb =>
    show _ * _ = _ * _
    apply LinearMap.ext
    intro x
    rw [Module.End.mul_apply,Module.End.mul_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,map_smul,← Module.End.mul_apply,hb.eq,Module.End.mul_apply]

theorem in_frame (V : Input n ≃ₗᵢ[ℂ] Vec Ω) {S : Wires n} {A : TruthMines.Core.InformationTheory.Quantum.BinaryWeyl.Op n}
    (ha : A ∈ onWires S) :
    through V A ∈ Submodule.span ℂ ((qubits V).W '' supported S) := by
  unfold onWires at ha
  induction ha using Submodule.span_induction with
  | mem B hb =>
    obtain ⟨p,hp,rfl⟩ := hb
    have he : through V (pauli p) = (phase p)⁻¹ • (qubits V).W p := by
      apply LinearMap.ext
      intro x
      change V (pauli p (V.symm x)) = (phase p)⁻¹ • V (spin p (V.symm x))
      rw [spin_apply,map_smul,inv_smul_smul₀ (phase_ne p)]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p,hp,rfl⟩)
  | zero =>
    rw [show through V 0 = 0 by apply LinearMap.ext; intro x; simp]
    exact zero_mem _
  | add B C _ _ hb hc =>
    rw [show through V (B+C) = through V B + through V C by
      apply LinearMap.ext; intro x; simp]
    exact add_mem hb hc
  | smul z B _ hb =>
    rw [show through V (z • B) = z • through V B by
      apply LinearMap.ext; intro x; simp]
    exact Submodule.smul_mem _ z hb

theorem output_local {U : Input n ≃ₗᵢ[ℂ] Input n} {O : Wires n} {R : Fin n → Wires n}
    (hu : Causal U O R) {C : Wires n} {p : Label n} (hp : p ∈ supported C) :
    actsWithin O (reach O R C) (through U (spin p)) := by
  intro j hj hj' q hq
  have h : Disjoint C (R j) := by
    by_contra h
    exact hj' (mem_filter.mpr ⟨hj,h⟩)
  have hm := hu {j} (singleton_subset_iff.mpr hj) (pauli q) (Submodule.subset_span ⟨q,hq,rfl⟩)
  have hjc : cone R {j} = R j := by simp [cone]
  rw [hjc] at hm
  have he := through_comm U (spin_commutes h hp hm)
  rwa [through_symm] at he

end TruthMines.Results.StabilizerBarrier
