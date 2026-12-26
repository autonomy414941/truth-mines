module

public import TruthMines.Results.FractionalDP.Parameters
public import TruthMines.Results.FractionalDP.Lift

/-!
# A universal leading constant for fractional DP-coloring
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.FractionalDP

open Real

variable {t d : ℕ} {X L : ℝ}

open Filter TruthMines.Core.Combinatorics

universe u v

/-- An explicit finite density, valid also for growing t. For every
sufficiently large fold, the conclusion holds for every cover. -/
theorem density_proof {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hd : 0 < d) (hx : 128 ≤ 2*log d) (hl : 16 < threshold t d)
    (degen : Degenerate G d) (free : FanFree G t) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ q ≥ q₀, ∀ {W : Type v} [Fintype W] (C : Cover G q W),
      ∃ I : Finset W, C.H.IsIndepSet I ∧
        ∀ j, (q : ℝ) * ((threshold t d - 16)/(4*d)) ≤ #(C.part j ∩ I) := by
  obtain ⟨A,hA⟩ := admissible hd hx hl
  let η := (threshold t d - 16)/(4*d)
  let n : ℝ := Fintype.card V
  let M := n * (n * ((n+1)^2)^2)
  have he : 0 < (A.target-η)^2 := sq_pos_of_pos (sub_pos.mpr hA)
  obtain ⟨k,hk⟩ := exists_nat_gt (M / (A.target-η)^2)
  refine ⟨k+1, by omega, ?_⟩
  intro q hq W _ C
  apply C.select degen free A hA.le
  exact ((div_lt_iff₀ he).mp hk).le.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast show k ≤ q by omega) he.le)

private theorem comparison (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, 0 < d ∧ 128 ≤ 2*log d ∧ 16 < threshold t d ∧
      log d / ((4+ε)*d) ≤ (threshold t d - 16)/(4*d) := by
  let K := ((2*t+6 : ℕ) : ℝ)
  let c := ε / (2*(4+ε)*(K+32))
  have hk : 0 < K := by unfold K; positivity
  have hc : 0 < c := by unfold c; positivity
  have lim : Tendsto (fun d : ℕ => 2*log d) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop 0, lim.eventually (eventually_ge_atTop 128),
    lim.eventually (isLittleO_log_id_atTop.def hc)] with d hd hx hl
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hlog := log_lb hx
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg (show 0 ≤ log (2*log d) by linarith),
    abs_of_nonneg (show 0 ≤ 2*log d by linarith)] at hl
  have loss : (4+ε)*((K+32)*log (2*log d)) ≤ ε*log d := by
    calc
      _ ≤ (4+ε)*((K+32)*(c*(2*log d))) := by gcongr
      _ = ε*log d := by unfold c; field_simp
  have left : 4*log d ≤ (4+ε)*(threshold t d - 16) := by
    change 4*log d ≤ (4+ε)*(log d - K*log (2*log d) - 16)
    nlinarith
  refine ⟨hd,hx,?_,?_⟩
  · by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4+ε by positivity)
      (sub_nonpos.mpr h)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right left hd'.le]

/-- Dhawan, Nguyen and Rathi, Question 4.2. For every fixed t the
fractional DP-chromatic number is at most (4+o(1))d/log d. -/
theorem fractional_dp_proof (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      Degenerate G d → FanFree G t →
      ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ q ≥ q₀, ∀ {W : Type v} [Fintype W] (C : Cover G q W),
        ∃ I : Finset W, C.H.IsIndepSet I ∧
          ∀ j, (q : ℝ) * (log d / ((4+ε)*d)) ≤ #(C.part j ∩ I) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (comparison t hε)
  refine ⟨n, ?_⟩
  intro d hd V _ G degen free
  obtain ⟨pos,base,level,le⟩ := hn d hd
  obtain ⟨k,hk,all⟩ := density_proof.{u,v} pos base level degen free
  refine ⟨k,hk,?_⟩
  intro q hq W _ C
  obtain ⟨I,hi,hit⟩ := all q hq C
  exact ⟨I,hi,fun j => (mul_le_mul_of_nonneg_left le (by positivity)).trans (hit j)⟩

end TruthMines.Results.FractionalDP
