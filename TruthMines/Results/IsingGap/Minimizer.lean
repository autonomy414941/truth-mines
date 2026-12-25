module

public import TruthMines.Results.IsingGap.Dirichlet
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite-dimensional variational characterization. We minimize on the
full centered sphere before extracting an increasing odd eigenfunction. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pair_continuous (J : Bonds V) :
    Continuous (fun f : Obs V => pairing J f f) := by
  unfold pairing
  fun_prop

theorem form_continuous (J : Bonds V) :
    Continuous (fun f : Obs V => pairing J f (generator J f)) := by
  simp only [pairing, generator, Finset.sum_apply, residual_apply, diff_apply]
  fun_prop

theorem compact_ball (J : Bonds V) (r : ℝ) :
    IsCompact {f : Obs V | pairing J f f ≤ r} := by
  let b := fun x => Real.sqrt (r / gibbs J x)
  apply (isCompact_Icc (a := -b) (b := b)).of_isClosed_subset
    (isClosed_le (pair_continuous J) continuous_const)
  intro f hf
  have he (x : State V) : |f x| ≤ b x := by
    apply Real.abs_le_sqrt
    rw [le_div_iff₀ (gibbs_pos J x)]
    have hh : gibbs J x * f x * f x ≤ pairing J f f := by
      exact single_le_sum (f := fun z => gibbs J z * f z * f z)
        (fun z _ => by rw [mul_assoc]; exact mul_nonneg (gibbs_pos J z).le (mul_self_nonneg _))
        (mem_univ x)
    change pairing J f f ≤ r at hf
    linarith
  exact ⟨fun x => (abs_le.mp (he x)).1, fun x => (abs_le.mp (he x)).2⟩

private def sphere (J : Bonds V) := {f : Obs V | Centered J f ∧ pairing J f f = 1}

private theorem compact_sphere (J : Bonds V) : IsCompact (sphere J) := by
  have hc : Continuous (fun f => pairing J f 1) := by unfold pairing; fun_prop
  refine (compact_ball J 1).of_isClosed_subset
    ((isClosed_eq hc continuous_const).inter (isClosed_eq (pair_continuous J) continuous_const)) ?_
  exact fun _ h => le_of_eq h.2

private theorem normalize {J : Bonds V} {f : Obs V} (hc : Centered J f) (hn : f ≠ 0) :
    ∃ g ∈ sphere J, pairing J g (generator J g) = pairing J f (generator J f) / pairing J f f := by
  let a := (Real.sqrt (pairing J f f))⁻¹
  have h := pairing_pos J hn
  have he : a * a = (pairing J f f)⁻¹ := by
    unfold a
    rw [← mul_inv, Real.mul_self_sqrt h.le]
  refine ⟨a • f, ⟨?_, ?_⟩, ?_⟩
  · rw [Centered, scale_pair, show pairing J f 1 = 0 from hc, mul_zero]
  · rw [scale_pair, pair_scale, ← mul_assoc, he, inv_mul_cancel₀ h.ne']
  · rw [generator_scale, scale_pair, pair_scale, ← mul_assoc, he, div_eq_inv_mul]

omit [Fintype V] [DecidableEq V] in
theorem spin_ne (i : V) : spin i ≠ (0 : Obs V) := by
  intro h
  have he := spin_abs i (fun _ => true)
  rw [h, Pi.zero_apply, abs_zero] at he
  exact zero_ne_one he

private theorem attained [Nonempty V] (J : Bonds V) :
    ∃ f ∈ sphere J, IsMinOn (fun g => pairing J g (generator J g)) (sphere J) f := by
  obtain ⟨i⟩ := ‹Nonempty V›
  obtain ⟨g, hg, _⟩ := normalize (centered_spin J i) (spin_ne i)
  exact (compact_sphere J).exists_isMinOn ⟨g, hg⟩ (form_continuous J).continuousOn


/-- The gap is attained and is the optimal Poincaré constant. -/
theorem poincare [Nonempty V] (J : Bonds V) :
    (∃ f, Centered J f ∧ f ≠ 0 ∧ pairing J f (generator J f) = gap J * pairing J f f) ∧
    ∀ g, Centered J g → gap J * pairing J g g ≤ pairing J g (generator J g) := by
  obtain ⟨f, hf, hmin⟩ := attained J
  obtain ⟨hf, hu⟩ := hf
  have hn : f ≠ 0 := by
    intro he
    simp [he, pairing] at hu
  have hb (g : Obs V) (hg : Centered J g) (hg' : g ≠ 0) :
      pairing J f (generator J f) ≤ pairing J g (generator J g) / pairing J g g := by
    obtain ⟨k, hk, he⟩ := normalize hg hg'
    rw [← he]
    exact hmin hk
  have he : gap J = pairing J f (generator J f) := by
    have hh : IsLeast {r : ℝ | ∃ g : Obs V, Centered J g ∧ g ≠ 0 ∧
        r = pairing J g (generator J g) / pairing J g g} (pairing J f (generator J f)) := by
      refine ⟨⟨f, hf, hn, by rw [hu, div_one]⟩, ?_⟩
      rintro _ ⟨g, hg, hg', rfl⟩
      exact hb g hg hg'
    exact hh.csInf_eq
  refine ⟨⟨f, hf, hn, by rw [he, hu, mul_one]⟩, ?_⟩
  intro g hg
  by_cases hg' : g = 0
  · simp [hg', pairing]
  rw [he]
  exact (le_div_iff₀ (pairing_pos J hg')).mp (hb g hg hg')

theorem gap_pos [Nonempty V] {J : Bonds V} (hJ : Ferromagnetic J) : 0 < gap J := by
  obtain ⟨f, hf, hn, he⟩ := (poincare J).1
  have hh := dirichlet_pos hJ hf hn
  rw [he] at hh
  exact pos_of_mul_pos_left hh (pairing_nonneg _ _)

end TruthMines.Results.IsingGap
