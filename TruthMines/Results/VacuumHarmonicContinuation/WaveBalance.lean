module

public import TruthMines.Results.VacuumHarmonicContinuation.WaveCurrent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Principal part and errors in the divergence of the wave current -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

theorem trace_pair (B : Arr (r+2)) (C : Arr r) :
    ip (tr B) C =
      -ip (slice B 0 0) C + ∑ i : J, ip (slice B i.succ i.succ) C := by
  change ip (fun I => ∑ j, sign j * slice B j j I) C = _
  rw [ip_fin (fun j => slice B j j),Fin.sum_univ_succ]
  simp [sign]

theorem curl_slice (B : Arr (r+2)) (i j : Idx) :
    slice (curl B) i j = slice B i j - slice B j i := funext (curl_head B i j)

theorem principal (A : Arr (r+1)) (B : Arr (r+2)) :
    traceDir (fun a => pulseD A (row B a)) =
      -2 * ip (tr B) (row A 0) +
      2 * ∑ i : J, ip (slice (curl B) 0 i.succ) (row A i.succ) := by
  rw [traceDir,Fin.sum_univ_succ,trace_pair]
  have ht : pulseD A (row B 0) 0 = 2 * ∑ a, ip (slice B 0 a) (row A a) := by
    change 2 * ip A (row B 0) = _
    rw [ip_comm,rows_pair]
    rfl
  have hs (i : J) : pulseD A (row B i.succ) i.succ = -2 *
      (ip (slice B i.succ 0) (row A i.succ) + ip (slice B i.succ i.succ) (row A 0)) := by
    rw [ip_comm (slice B i.succ i.succ)]
    simp [pulseD,joinTime,probe,slice]
  rw [ht,Fin.sum_univ_succ]
  simp_rw [hs,curl_slice,ip_sub,← Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

theorem principal_bound (A : Arr (r+1)) {B : Arr (r+2)} {x y : ℝ}
    (ht : Fits (tr B) x) (hc : Fits (curl B) y) :
    |traceDir (fun a => pulseD A (row B a))| ≤
      2 * (2^r * x * size A) + 2 * (3 * (2^r * y * size A)) := by
  rw [principal]
  refine bound_add (bound_mul (by norm_num) ?_) (bound_mul (by norm_num) (sum_abs3 fun i => ?_))
  · exact (ip_size _ _).trans (mul_le_mul ht.size_le (cut_size _ _) (size_nn _)
      (le_trans (size_nn _) ht.size_le))
  have he := ((hc.cut 0).cut i.succ).size_le
  exact (ip_size _ _).trans (mul_le_mul he (cut_size _ _) (size_nn _) ((size_nn _).trans he))

def waveFlow (g : Sym2Field4) (r : ℕ) (q : V) := pulse (T g (r+1) q)

variable {Λ : ℝ} (h : Region g U) (hp : p ∈ U)
  (hn : 0 < admLapse4 g p) (hl : admLapse4 g p ≤ Λ)
include h hp hn hl

theorem pulse_est {r : ℕ} {x : ℝ} (ht : Fits (tr (T g (r+2) p)) x) :
    let u := mag g (r+1) p
    let y := mag g 2 p
    let s := mag g 3 p
    let v := mag g r p
    let a := r * (4 * (W₀ Λ s * v))
    let e := 2^(r+1) * (((r+1:ℕ):ℝ) * (4*(Λ*y*u)))
    |divergence g (vector g (waveFlow g r)) p| ≤
      2*(2^r*x*u) + 2*(3*(2^r*a*u)) + 4*(4*(u*e)) + 16*(Λ*y*u^2) := by
  let A := T g (r+1) p
  let B := T g (r+2) p
  have he : traceDir (fun d => pulseD A (delta g (r+1) p d)) =
      traceDir (fun d => pulseD A (row B d)) +
      ∑ d, pulseD A (shiftTerm g (r+1) p d) d := by
    simp only [traceDir,delta,pulseD_add,Finset.sum_add_distrib,B]
  unfold waveFlow
  rw [div_step h hp (pulse_step h hp r),he]
  refine bound_add (bound_add (principal_bound A ht (force_curl h hp hn hl r))
    (sum_abs4 fun d => ?_)) (div_error h hp hn hl (pulse_bound A))
  exact (pulseD_bound _ _ _).trans <| mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (shift_bound h hp hn hl _ _) (size_nn _)) (by norm_num)

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
