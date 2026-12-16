module

public import TruthMines.AdderRenyi.Channel
public import TruthMines.AdderRenyi.Finner

/-!
# Geometric mean of input masses subject to retained tests
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderRenyi

open Finset Function Real
open scoped Classical

open Sandglass

variable {I : Type} [Fintype I] [DecidableEq I]

def checkBits (J : Finset I) (s : I → Fin 3) (d x : I → Bool) : ℝ :=
  ∏ i ∈ J, if d i then test (s i) (x i) else 1

/-- Add a constant to the test score before normalizing, to make logarithms
well defined even for input laws with zeros. -/
def score (p : Law (I → Bool)) (ε : ℝ) (J : Finset I) (s : I → Fin 3) (d : I → Bool) :=
  (ε + p.mean (checkBits J s d)) * (1 + ε)⁻¹

variable (p : Law (I → Bool)) {ε : ℝ}

theorem score_pos (he : 0 < ε) (J : Finset I) (s : I → Fin 3) (d : I → Bool) :
    0 < score p ε J s d := by
  apply mul_pos _ (inv_pos.mpr (by positivity))
  apply add_pos_of_pos_of_nonneg he
  exact p.mean_nonneg fun x ↦ prod_nonneg fun _ _ ↦ by
    split; exact test_nonneg ..; exact zero_le_one

private theorem score_base (he : 0 < ε) (s : I → Fin 3) (d : I → Bool) :
    score p ε ∅ s d = 1 := by
  have hc : checkBits ∅ s d = fun _ ↦ 1 := by funext x; simp [checkBits]
  rw [score, hc, p.const]
  rw [add_comm ε, mul_inv_cancel₀ (by positivity)]

omit [Fintype I] in
private theorem check_insert {J : Finset I} {i : I} (hi : i ∉ J)
    (s : I → Fin 3) (d x : I → Bool) (z : Fin 3) :
    checkBits (insert i J) (update s i z) d x =
      (if d i then test z (x i) else 1) * checkBits J s d x := by
  unfold checkBits
  rw [prod_insert hi, update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]

private theorem score_mean (v : Tilt) (J : Finset I) (i : I) (hi : i ∉ J)
    (s : I → Fin 3) (d : I → Bool) :
    v.sumLaw.mean (fun z ↦ score p ε (insert i J) (update s i z) d) = score p ε J s d := by
  simp only [score, v.sumLaw.rmul, v.sumLaw.add, v.sumLaw.const]
  rw [mean_comm]
  congr 2
  apply p.congr
  intro x _
  simp only [check_insert hi, v.sumLaw.rmul]
  cases h : d i <;> simp [v.mean_test]

private theorem score_skip (J : Finset I) (i : I) (hi : i ∉ J)
    (s : I → Fin 3) (d : I → Bool) (hd : d i = false) (z : Fin 3) :
    score p ε (insert i J) (update s i z) d = score p ε J s d := by
  have he : checkBits (insert i J) (update s i z) d = checkBits J s d := by
    funext x
    simp [check_insert hi, hd]
  rw [score, he, score]

def logScore (v : Tilt) (ε : ℝ) (s : I → Fin 3) :=
  (iid I v.retain).mean (fun d ↦ log (score p ε univ s d))

theorem score_moment (he : 0 < ε) (v : Tilt) (k : ℝ) (hk : 0 ≤ k)
    (hcover : (1 - v.t) * k ≤ 1) :
    (iid I v.sumLaw).mean (fun s ↦ exp (k * logScore p v ε s)) ≤ 1 := by
  refine mask_moment v.sumLaw (iid I v.retain) k hk ?_ (score p ε)
    (score_pos p he) (score_base p he) (score_mean p v) (score_skip p) univ
  intro i
  rw [marginal v.retain (fun b ↦ if b then k else 0) i]
  simpa [Law.mean, Tilt.retain] using hcover

end TruthMines.AdderRenyi
