module

public import TruthMines.Results.StabilizerEnergy.RootDistance
import Mathlib.Tactic.Linarith

/-!
# The pinching cost at the discrete partition and refinement
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerEnergy

open TruthMines.Core.InformationTheory.Quantum.BinaryWeyl

open Finset TruthMines.Core.InformationTheory
open scoped InnerProductSpace Classical ComplexConjugate

namespace Density

variable {n : ℕ} {α β : Type} [Fintype α] [Fintype β] (ρ : Density n)

theorem through_on {v : Vec n} {r : ℝ} (hv : ρ.op v = (r : ℂ) • v) (f : ℝ → ℝ) :
    ρ.through f v = (f r : ℂ) • v := by
  rw [through_apply]
  conv_rhs => rhs; rw [← ρ.b.sum_repr' v]
  rw [Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_smul]
  by_cases h : ⟪ρ.b i, v⟫_ℂ = 0
  · rw [h, mul_zero, mul_zero]
  have e := ρ.symm (ρ.b i) v
  rw [hv, ρ.spectral, inner_smul_left, Complex.conj_ofReal, inner_smul_right] at e
  rw [Complex.ofReal_injective (mul_right_cancel₀ h e)]

theorem entropy_diagonal (hd : ρ.diagonal) :
    ρ.entropy = ∑ x, -(energy ρ.op (standard x) * Real.log (energy ρ.op (standard x))) := by
  let f := fun x : ℝ => -(x * Real.log x)
  refine Eq.trans (b := rtr (ρ.through f)) ?_ ?_
  · rw [rtr_eq _ ρ.b]
    exact sum_congr rfl fun i _ =>
      (energy_eigen (ρ.b.orthonormal.1 i) (ρ.through_eigen f i)).symm
  · rw [rtr_eq _ (EuclideanSpace.basisFun (Bits n) ℂ)]
    exact sum_congr rfl fun x _ => energy_eigen (norm_std x) (ρ.through_on (hd x) f)

theorem std_eval (x y : Bits n) : standard x y = if y = x then 1 else 0 := by
  simp [standard, eq_comm]

theorem std_inner (x : Bits n) (u : Vec n) : ⟪standard x, u⟫_ℂ = u x :=
  EuclideanSpace.basisFun_inner _ _ _ _

theorem readout_std {f : Bits n → α} (hf : Function.Injective f) (x : Bits n) :
    (ρ.readout f).op (standard x) = (energy ρ.op (standard x) : ℂ) • standard x := by
  apply PiLp.ext
  intro y
  change pinch f ρ.op (standard x) y = _
  rw [pinch_row, PiLp.smul_apply, std_eval]
  by_cases h : y = x
  · subst y
    have hr : mask (standard x) f (f x) = standard x := by
      apply PiLp.ext
      intro z
      simp [mask_apply, hf.eq_iff, std_eval]
    have he : (energy ρ.op (standard x) : ℂ) = ρ.op (standard x) x := by
      rw [energy, ← std_inner x (ρ.op (standard x))]
      apply Complex.conj_eq_iff_re.mp
      rw [inner_conj_symm, ρ.symm]
    simp [hr, he]
  · have hr : mask (standard x) f (f y) = 0 := by
      apply PiLp.ext
      intro z
      by_cases hz : z = y <;> simp [mask_apply, hf.eq_iff, std_eval, hz, h]
    simp [hr, h]

theorem readout_discrete {f : Bits n → α} (hf : Function.Injective f) :
    (ρ.readout f).entropy - ρ.entropy = ρ.coherence := by
  have h x := energy_eigen (norm_std x) (ρ.readout_std hf x)
  have hd : (ρ.readout f).diagonal := by
    intro x
    rw [h, readout_std _ hf]
  rw [entropy_diagonal _ hd, coherence]
  simp_rw [h]

def price (A : Block n) : ℝ := (ρ.readout (fiber A)).entropy - ρ.entropy

theorem price_nonneg (A : Block n) : 0 ≤ ρ.price A :=
  sub_nonneg.mpr (ρ.agrees_readout _).entropy_le

theorem price_bot : ρ.price ⊥ = ρ.coherence := by
  apply ρ.readout_discrete
  intro x y
  simp [fiber_eq, shifts, sub_eq_zero]

theorem agrees_refine (f : Bits n → α) (k : Bits n → β)
    (h : ∀ x y, f x = f y → k x = k y) :
    (ρ.readout k).Agrees (ρ.readout f) := by
  have e : (ρ.readout k).readout f = ρ.readout f := by
    have : ∀ a b : Density n, a.op = b.op → a = b := by
      rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ he
      cases he
      rfl
    exact this _ _ (pinch_refine f k _ h)
  rw [← e]
  exact agrees_readout _ _

theorem price_change {s : ℝ} (hs : 0 < s) {T : Op n} (ht : T.IsSymmetric)
    (hc : ∀ x, ‖T x‖ ≤ ‖x‖) {A B : Block n}
    (h : ρ.price A - ρ.price (A ⊔ B) ≤ s ^ 2)
    (hf : pinch (fiber (A ⊔ B)) T = T) :
    ρ.avg (pinch (fiber A) T) ≤ ρ.avg T + 2 * s := by
  have he := (ρ.agrees_refine (fiber A) (fiber (A ⊔ B))
    (fun _ _ => fiber_refines _ _)).expectation ht hc hs
  unfold price at h
  rw [avg_readout, avg_readout, hf] at he
  exact he (by linarith only [h])

end Density

end TruthMines.Results.StabilizerEnergy
