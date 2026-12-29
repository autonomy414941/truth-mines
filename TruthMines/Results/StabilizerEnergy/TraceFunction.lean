module

public import TruthMines.Results.StabilizerEnergy.Pinch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The weighted trace identity for a pinching, also at zero eigenvalues
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerEnergy

open TruthMines.Core.InformationTheory.Quantum.BinaryWeyl

open Finset TruthMines.Core.InformationTheory
open scoped InnerProductSpace Classical ComplexConjugate

variable {n : ℕ}
namespace Density

variable (ρ σ : Density n)

def through (f : ℝ → ℝ) : Op n where
  toFun u := ∑ i, ((f (ρ.p i) : ℂ) * ⟪ρ.b i, u⟫_ℂ) • ρ.b i
  map_add' u v := by simp [inner_add_right, mul_add, add_smul, sum_add_distrib]
  map_smul' c u := by
    simp only [inner_smul_right, RingHom.id_apply, Finset.smul_sum, smul_smul]
    exact sum_congr rfl fun _ _ => by rw [mul_left_comm]

theorem through_eigen (f : ℝ → ℝ) (j : Eig n) :
    ρ.through f (ρ.b j) = (f (ρ.p j) : ℂ) • ρ.b j := by
  change (∑ i, _ • ρ.b i) = _
  simp [orthonormal_iff_ite.mp ρ.b.orthonormal]

theorem through_apply (f : ℝ → ℝ) (x : Vec n) :
    ρ.through f x = ∑ i, ((f (ρ.p i) : ℂ) * ⟪ρ.b i, x⟫_ℂ) • ρ.b i := rfl

theorem through_comm {T : Op n} (h : Commute ρ.op T) (f : ℝ → ℝ) :
    Commute (ρ.through f) T := by
  have step (i j : Eig n) :
      (f (ρ.p i) : ℂ) * ⟪ρ.b i, T (ρ.b j)⟫_ℂ =
        (f (ρ.p j) : ℂ) * ⟪ρ.b i, T (ρ.b j)⟫_ℂ := by
    by_cases hn : ⟪ρ.b i, T (ρ.b j)⟫_ℂ = 0
    · rw [hn, mul_zero, mul_zero]
    have e : ρ.op (T (ρ.b j)) = T (ρ.op (ρ.b j)) := LinearMap.congr_fun h.eq _
    have ee := ρ.symm (ρ.b i) (T (ρ.b j))
    rw [e, ρ.spectral, ρ.spectral, inner_smul_left, Complex.conj_ofReal,
      map_smul, inner_smul_right] at ee
    rw [Complex.ofReal_injective (mul_right_cancel₀ hn ee)]
  change _ * _ = _ * _
  apply LinearMap.ext
  intro x
  rw [← ρ.b.sum_repr' x, map_sum, map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul, map_smul, Module.End.mul_apply, Module.End.mul_apply, through_eigen,
    map_smul, through_apply]
  simp_rw [step, mul_smul, ← Finset.smul_sum, ρ.b.sum_repr']

theorem through_energy (f : ℝ → ℝ) (x : Vec n) :
    energy (ρ.through f) x = ∑ j, f (ρ.p j) * ‖⟪x, ρ.b j⟫_ℂ‖ ^ 2 := by
  rw [energy, through_apply, inner_sum, Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [inner_smul_right, mul_assoc, mul_comm ⟪ρ.b j, x⟫_ℂ, norm_pair, ← Complex.ofReal_mul,
    Complex.ofReal_re]

def Agrees : Prop := ∀ f : ℝ → ℝ, ρ.avg (σ.through f) = σ.avg (σ.through f)

theorem agrees_readout {α : Type} [Fintype α] (k : Bits n → α) :
    ρ.Agrees (ρ.readout k) := by
  intro f
  have he : pinch k ((ρ.readout k).through f) = (ρ.readout k).through f :=
    pinch_fixed k fun a => (ρ.readout k).through_comm (pinches_slit k ρ.op a) f
  rw [avg_readout, he]

variable {ρ σ}

theorem Agrees.weighted (h : ρ.Agrees σ) (f : ℝ → ℝ) :
    (∑ i, ∑ j, ρ.p i * ‖⟪ρ.b i, σ.b j⟫_ℂ‖ ^ 2 * f (σ.p j)) =
      ∑ j, σ.p j * f (σ.p j) := by
  have h' := h f
  rw [avg_spec, avg_spec] at h'
  refine Eq.trans ?_ (h'.trans ?_)
  · apply sum_congr rfl
    intro i _
    rw [through_energy, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · apply sum_congr rfl
    intro j _
    rw [energy_eigen (σ.b.orthonormal.1 j) (σ.through_eigen f j)]

theorem Agrees.zero_mass (h : ρ.Agrees σ) (i j : Eig n) (hz : σ.p j = 0) :
    ρ.p i * ‖⟪ρ.b i, σ.b j⟫_ℂ‖ ^ 2 = 0 := by
  let f : ℝ → ℝ := fun a => if a = 0 then 1 else 0
  have he := h.weighted f
  have hq : ∑ j, σ.p j * f (σ.p j) = 0 := by
    apply sum_eq_zero
    intro k _
    by_cases eq : σ.p k = 0 <;> simp [f, eq]
  rw [hq] at he
  have hn (l r : Eig n) : 0 ≤ ρ.p l * ‖⟪ρ.b l, σ.b r⟫_ℂ‖ ^ 2 * f (σ.p r) :=
    mul_nonneg (mul_nonneg (ρ.p_pos _) (sq_nonneg _))
      (by unfold f; split <;> norm_num)
  have hi := (sum_eq_zero_iff_of_nonneg fun l _ =>
    sum_nonneg fun r _ => hn l r).mp he i (mem_univ _)
  simpa [f, hz] using (sum_eq_zero_iff_of_nonneg fun r _ => hn i r).mp hi j (mem_univ _)

end Density

end TruthMines.Results.StabilizerEnergy
