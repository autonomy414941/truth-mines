module
public import TruthMines.Results.WilsonAdjointEdge.LowerLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Scale-independent bounds on discarded stars and additional target labels. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice


open Gibbs Real

def retained (q δ z E : ℝ) :=
  ballConstant * (1-3*δ-512*(q*E)/δ)^2 / q^2 - z

def upperBound (B M K q δ z Y E : ℝ) :=
  (2*log 2+3)*M*reciprocalLog E +
    (price B K*reciprocalLog E-3)*retained q δ z E +
    (log (alphabet K)*reciprocalLog E+1)*Y

variable {L : ℕ+} {β B M μ q δ t K z E m : ℝ} {n : ℕ}

theorem discarded (ht : 0 < t) (hk : 0 < K) (he : 0 < E) (hz : 16*q/(t*K)^2 = z) :
    16*(q*E)/(t*E*(K*√E))^2 * E^2 = z := by
  rw [← hz, mul_pow, mul_pow K,sq_sqrt he.le]
  field_simp

theorem starts_scaled (hq : 0 < q) (ht : 0 < t) (hk : 0 < K) (he : 0 < E)
    (hz : 16*q/(t*K)^2 = z) (δ : ℝ) :
    startsBound (q*E) (t*E) δ (K*√E) * E^2 = retained q δ z E := by
  rw [startsBound, sub_mul,discarded ht hk he hz,retained,mul_pow q]
  congr 1
  field_simp

theorem extras_scaled (ht : 0 < t) (hk : 0 < K) (he : 0 < E)
    (hz : 16*q/(t*K)^2 = z) (hm : m*E^2 ≤ M) (n : ℕ) :
    extraBound (q*E) (t*E) (K*√E) m n * E^2 ≤ z + 16*M/n := by
  rw [extraBound,add_mul,discarded ht hk he hz,div_mul_eq_mul_div,mul_assoc 16]
  exact add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by norm_num)) (by positivity)) _

theorem Admits.log_upper (hw : Admits L E μ M) (hβ : β ∈ Icc 0 B)
    (he : 0 < E) (he' : E < 1) (hp : 0 < density L β E)
    (hq : 0 < q) (hq' : 1+4*μ ≤ q) (hd : 0 < δ) (ht : 0 < t) (hk : 0 < K)
    (hm : M*(2*t)^2 ≤ δ^2) (hz : 16*q/(t*K)^2 = z) (hn : 0 < n)
    (hδ : 0 ≤ 1-3*δ-512*(q*E)/δ) (hr : 5*n*(K*√E) < 1) (hc : price B (K*√E) ≤ 0) :
    scaled L β E ≤ upperBound B M K q δ z (z+16*M/n) E := by
  obtain ⟨s,b,h,ho,-,hu,hf,hs⟩ := hw
  have heq : E + 4*free s b ≤ q*E := by
    nlinarith [mul_le_mul_of_nonneg_right hq' he.le]
  have hs' : s.card * (2*(t*E))^2 ≤ δ^2 := by
    calc
      _ = s.card*E^2 * (2*t)^2 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans hm
  have hh := h.upper_density ho hu heq (by positivity) hd (by positivity) hs' hδ hn
    (by positivity) hr hc hβ
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh' : K*√E ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hn' (show 0 ≤ K*√E by positivity)]
  have ha : 0 ≤ log (alphabet (K*√E)) := by
    apply log_nonneg
    rw [alphabet,le_div_iff₀ (by positivity)]
    nlinarith [show 0 < K*√E by positivity]
  exact scaled_upper he he' hk (Finset.card_pos.mpr (nonempty_of_unit hu)) hs ha
    (starts_scaled hq ht hk he hz δ) (extras_scaled ht hk he hz hs n) hp hh

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
