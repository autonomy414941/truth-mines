module

public import TruthMines.Results.ZetaMultiplicity.LogJets
import Mathlib.Tactic.Linarith

/-!
# An additive functional on products

Evaluate the triangular sum of logarithmic derivatives at two points.
The correction involving the log modulus forces a positive contribution
from every zero on the critical line.
-/

@[expose] public noncomputable section

open Complex Filter Finset
open scoped Topology

namespace TruthMines.ZetaMultiplicity

/-- A triangular average of derivatives, with their Taylor normalization. -/
def triangle (N : ℕ) (f : ℂ → ℂ) (s : ℂ) : ℝ :=
  ∑ n ∈ range N, ((N : ℝ) - n) * (jet n f s).re

/-- Four evaluation points of the functional. -/
def sites (s : ℂ) : Set ℂ := {s, s + 2, -1, -2}

/-- The zero-counting functional at the point `s`. -/
def probe (N : ℕ) (s : ℂ) (f : ℂ → ℂ) (c : ℝ := 100) : ℝ :=
  c * N * rise (fun z => Real.log ‖f z‖) s + (triangle N f s - triangle N f (s + 2))

variable {f g : ℂ → ℂ} {s : ℂ} (N : ℕ)

theorem triangle_congr (h : f =ᶠ[𝓝 s] g) : triangle N f s = triangle N g s :=
  sum_congr rfl fun n _ => by rw [jet_congr h]

theorem triangle_mul (hf : Clear f s) (hg : Clear g s) :
    triangle N (f * g) s = triangle N f s + triangle N g s := by
  simp only [triangle, jet_mul hf hg, add_re, mul_add, sum_add_distrib]

theorem triangle_shift (f : ℂ → ℂ) (s a : ℂ) :
    triangle N (fun z => f (z + a)) s = triangle N f (s + a) := by
  simp only [triangle, jet_shift]

@[simp] theorem triangle_const (c : ℂ) (s : ℂ) : triangle N (fun _ => c) s = 0 := by
  simp [triangle]

theorem triangle_linear {ρ : ℂ} (h : s ≠ ρ) :
    triangle N (fun x => x - ρ) s = fejer N (s - ρ)⁻¹ := by
  simp only [triangle, jet_linear _ h, fejer]

theorem triangle_zpow (hf : Clear f s) (k : ℤ) :
    triangle N (f ^ k) s = k * triangle N f s := by
  rw [triangle, triangle, mul_sum]
  apply sum_congr rfl
  intro n _
  rw [jet_zpow hf, mul_re, intCast_re, intCast_im, zero_mul, sub_zero, mul_left_comm]

variable {c : ℝ}

theorem probe_congr (h : ∀ z ∈ sites s, f =ᶠ[𝓝 z] g) : probe N s f c = probe N s g c := by
  rw [probe, probe, triangle_congr N (h s (by simp [sites])),
    triangle_congr N (h (s+2) (by simp [sites])), rise, rise]
  simp only [(h s (by simp [sites])).eq_of_nhds, (h (s+2) (by simp [sites])).eq_of_nhds,
    (h (-1) (by simp [sites])).eq_of_nhds, (h (-2) (by simp [sites])).eq_of_nhds]

theorem probe_mul (hf : ∀ z ∈ sites s, Clear f z) (hg : ∀ z ∈ sites s, Clear g z) :
    probe N s (f * g) c = probe N s f c + probe N s g c := by
  have he (z) (h : z ∈ sites s) : Real.log ‖(f * g) z‖ =
      Real.log ‖f z‖ + Real.log ‖g z‖ := by
    rw [Pi.mul_apply, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (hf z h).ne)
      (norm_ne_zero_iff.mpr (hg z h).ne)]
  rw [probe, probe, probe, triangle_mul N (hf s (by simp [sites])) (hg s (by simp [sites])),
    triangle_mul N (hf (s + 2) (by simp [sites])) (hg (s+2) (by simp [sites])), rise, rise, rise,
    he s (by simp [sites]), he (s+2) (by simp [sites]), he (-1) (by simp [sites]),
    he (-2) (by simp [sites])]
  ring

theorem probe_zpow (hf : ∀ z ∈ sites s, Clear f z) (k : ℤ) :
    probe N s (f ^ k) c = k * probe N s f c := by
  rw [probe, probe, triangle_zpow N (hf s (by simp [sites])),
    triangle_zpow N (hf (s+2) (by simp [sites]))]
  simp only [rise, Pi.pow_apply, norm_zpow, Real.log_zpow]
  ring

theorem probe_linear {ρ : ℂ} (h : ρ ∉ sites s) :
    probe N s (fun z => z - ρ) c = kernel N s ρ c := by
  have hl : s ≠ ρ := by rintro rfl; simp [sites] at h
  have hr : s+2 ≠ ρ := by rintro rfl; simp [sites] at h
  rw [probe, kernel, triangle_linear N hl, triangle_linear N hr]

theorem probe_product {S : Finset ℂ} (m : ℂ → ℤ) (h : ∀ ρ ∈ S, ρ ∉ sites s) :
    (∀ z ∈ sites s, Clear (∏ ρ ∈ S, (fun x => x - ρ) ^ m ρ) z) ∧
    probe N s (∏ ρ ∈ S, (fun x => x - ρ) ^ m ρ) c =
      ∑ ρ ∈ S, (m ρ : ℝ) * kernel N s ρ c := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    refine ⟨fun z _ => ⟨analyticAt_const, one_ne_zero⟩, ?_⟩
    change probe N s (fun _ => 1) c = 0
    simp [probe, rise]
  | @insert a S ha ih =>
    obtain ⟨hu, he⟩ := ih (fun ρ hρ => h _ (mem_insert_of_mem hρ))
    have hh := h a (mem_insert_self ..)
    have hc : ∀ z ∈ sites s, Clear (fun x => x - a) z :=
      fun z hz => ⟨analyticAt_id.sub analyticAt_const, sub_ne_zero.mpr (by rintro rfl; exact hh hz)⟩
    rw [prod_insert ha, sum_insert ha]
    refine ⟨fun z hz => ((hc _ hz).zpow _).mul (hu z hz), ?_⟩
    rw [probe_mul N (fun z hz => (hc z hz).zpow _) hu, he, probe_zpow N hc, probe_linear N hh]

end TruthMines.ZetaMultiplicity
