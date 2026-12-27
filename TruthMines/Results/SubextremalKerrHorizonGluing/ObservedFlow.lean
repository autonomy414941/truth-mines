module

public import TruthMines.Results.SubextremalKerrHorizonGluing.FlowEquation
public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarFields

/-!
# Intertwining Banach transport and the null-cylinder solver
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar


open Superposition TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


open Parametric

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {n : ℕ}

abbrev EndVec (n : ℕ) := (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)

def observe (L : Y →L[ℝ] (Fin n → ℝ)) (u : Path Y) : Path (Fin n → ℝ) :=
  BoundedContinuousFunction.mkOfCompact ⟨fun t => L (u t), L.continuous.comp u.continuous⟩

lemma observe_equation (L : Y →L[ℝ] (Fin n → ℝ))
    (A : Path (Y →L[ℝ] Y)) (F : Path Y) (y : Y) (t : Window) (i : Fin n) :
    let u := source A F y
    observe L u t i = L y i +
      ∫ r : ℝ in 0..(t:ℝ), L (A (time r) (u (time r)) + F (time r)) i := by
  intro u
  let e : Y →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp L
  have hc : Continuous (fun r : ℝ => A (time r) (u (time r)) + F (time r)) :=
    ((A.continuous.comp time_cont).clm_apply
      (u.continuous.comp time_cont)).add (F.continuous.comp time_cont)
  change e (source A F y t) = e y + ∫ r : ℝ in 0..(t:ℝ),
    e (A (time r) (u (time r)) + F (time r))
  rw [source_spec A F y t,map_add,← e.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]

variable {lo hi a : ℝ} {B : Vec4 → EndVec n} {G : Vec4 → Fin n → ℝ}
    (ha : a ∈ Ioo lo hi) (hB : ContinuousOn B (cylH4 lo hi))
    (hG : ContinuousOn G (cylH4 lo hi)) (I : Vec4 → Fin n → ℝ)

theorem solve_of_source (L : Y →L[ℝ] (Fin n → ℝ))
    (A : Path (Y →L[ℝ] Y)) (F : Path Y) (y : Y) {z : Vec4} (hz : z ∈ cylH4 lo hi)
    (hy : L y = I (initSlice4 a z))
    (he : ∀ (t : Window) (w : Y), L (A t w + F t) =
      (z 1 - a) • (B (rayToZ4 a t z) (L w) + G (rayToZ4 a t z))) :
    solveLinearVODE ha hB hG I z = L (source A F y last) := by
  let u := source A F y
  have h := eq_linODESolCurve_of_integral ha hB hG I (adaptiveLambda_pos ha hB z) hz
    (norm_linODEOp_adaptiveLambda_lt_one ha hB z) (observe L u)
  have hu : observe L u =
      linODESolCurve ha hB hG I (adaptiveLambda ha hB z) (adaptiveLambda_pos ha hB z) z := by
    apply h
    intro t i
    unfold u
    rw [observe_equation L A F y, hy, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [he]
    rfl
  unfold solveLinearVODE
  rw [← hu]
  rfl

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a₀ : X → ℝ} {A : X × ℝ → Y →L[ℝ] Y} {F : X × ℝ → Y}
    (ha₀ : ContDiff ℝ ∞ a₀) (hA : ContDiff ℝ ∞ A) (hF : ContDiff ℝ ∞ F)

theorem solve_of_flow (L : Y →L[ℝ] (Fin n → ℝ)) (y : X → Y)
    (x : X) (hx : a₀ x ∈ Ioo lo hi) {z : Vec4} (hz : z ∈ cylH4 lo hi)
    (hy : L (y x) = I (initSlice4 (a₀ x) z))
    (he : ∀ (p : Vec4), p ∈ cylH4 lo hi → p 0 = 0 → angle p = angle z →
      ∀ w : Y, L (A (x,p 1) w + F (x,p 1)) = B p (L w) + G p) :
    solveLinearVODE hx hB hG I z = L (flow ha₀ hA hF y (x,z 1)) := by
  refine solve_of_source hx hB hG I L
    (sample ha₀ hA (x,z 1)) (sample ha₀ hF (x,z 1)) (y x) hz hy ?_
  intro t w
  have h := he _ (rayToZ4_mem_cylH4 hx t.property hz) (by rw [rayToZ4_eq_mkVec4]; rfl)
    (by rw [rayToZ4_eq_mkVec4]; rfl) w
  rw [sample_apply,sample_apply,smul_apply,← smul_add,map_smul,← h]
  rw [rayToZ4_eq_mkVec4,mkVec4_one]
  rw [show (z 1 - a₀ x)*t.val+a₀ x = (1-t.val)*a₀ x+t.val*z 1 by ring]

end TruthMines.SubextremalKerrHorizonGluing.Collar
