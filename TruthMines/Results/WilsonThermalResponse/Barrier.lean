module

public import TruthMines.Results.WilsonThermalResponse.Ratios
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonThermalResponse

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

open Set Real

/-- The comparison is needed only for leading physical ratios above one half. -/
def loss (u : ℝ) := 1 - u ^ 2

def clock (u : ℝ) := log (1 - log (loss u))

private theorem posloss {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : 0 < loss u := by
  unfold loss
  nlinarith [hu.1,hu.2]

private theorem poslog {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : 0 < 1 - log (loss u) := by
  have h := log_le_sub_one_of_pos (posloss hu)
  unfold loss at h ⊢
  nlinarith [sq_nonneg u]

private theorem contact {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1)
    (h : clock (1/2) ≤ clock u) : 1 / 2 ≤ u := by
  have ha : (1/2 : ℝ) ∈ Ico (0:ℝ) 1 := by constructor <;> norm_num
  have h₁ := (log_le_log_iff (poslog ha) (poslog hu)).mp h
  have h₂ : log (loss u) ≤ log (loss (1/2)) := by linarith
  have h₃ := (log_le_log_iff (posloss hu) (posloss ha)).mp h₂
  unfold loss at h₃
  nlinarith [hu.1]

private theorem slope_bound {u w c : ℝ} (hu : u ∈ Ico (0:ℝ) 1) (hc : 0 ≤ c)
    (hw : w ≤ c * loss u * (1 - log (loss u))) :
    (2*u*w / loss u) / (1 - log (loss u)) < 2*c+1 := by
  rw [div_lt_iff₀ (poslog hu), div_lt_iff₀ (posloss hu)]
  calc
    _ ≤ 2*u*(c * loss u * (1 - log (loss u))) :=
      mul_le_mul_of_nonneg_left hw (mul_nonneg (by norm_num) hu.1)
    _ = 2*u*c*(1 - log (loss u))*loss u := by ring
    _ < _ := by
      apply mul_lt_mul_of_pos_right _ (posloss hu)
      apply mul_lt_mul_of_pos_right _ (poslog hu)
      nlinarith only [hu.2, hc]

theorem clock_bound {q dq : ℝ → ℝ} {B c : ℝ} (_hB : 0 ≤ B) (hc : 0 ≤ c)
    (h0 : q 0 = 0) (hq : ∀ x ∈ Icc (0 : ℝ) B, q x ∈ Ico (0:ℝ) 1)
    (hq' : ContinuousOn q (Icc 0 B))
    (hd : ∀ x ∈ Ico 0 B, HasDerivWithinAt q (dq x) (Ici x) x)
    (hcap : ∀ x ∈ Ico 0 B, 1 / 2 ≤ q x →
      dq x ≤ c * loss (q x) * (1 - log (loss (q x)))) :
    ∀ x ∈ Icc (0 : ℝ) B, clock (q x) ≤ clock (1/2) + (2*c+1)*x := by
  let F := fun x => clock (q x)
  let dF := fun x => (2*q x*dq x / loss (q x)) / (1 - log (loss (q x)))
  let G := fun x => clock (1/2) + (2*c+1)*x
  have hF : ContinuousOn F (Icc 0 B) := by
    have hl : ContinuousOn (fun x => loss (q x)) (Icc 0 B) :=
      continuousOn_const.sub (hq'.pow 2)
    have ht := hl.log (fun x hx => (posloss (hq x hx)).ne')
    exact (continuousOn_const.sub ht).log (fun x hx => (poslog (hq x hx)).ne')
  have hdF : ∀ x ∈ Ico (0:ℝ) B, HasDerivWithinAt F (dF x) (Ici x) x := by
    intro x hx
    have hu := hq x (Ico_subset_Icc_self hx)
    have h := (hd x hx).pow 2
    have h₁ := (h.const_sub 1).log (posloss hu).ne'
    have h₂ := (h₁.const_sub 1).log (poslog hu).ne'
    convert h₂ using 1
    · rfl
    unfold dF loss
    simp only [Pi.pow_apply, Nat.cast_ofNat]
    ring
  have hdG : ∀ x ∈ Ico (0:ℝ) B, HasDerivWithinAt G (2*c+1) (Ici x) x := by
    intro x hx
    simpa [G] using ((((hasDerivAt_id' x).const_mul (2*c+1)).const_add
      (clock (1/2))).hasDerivWithinAt (s := Ici x))
  have hinit : F 0 ≤ G 0 := by
    have h : (1/2:ℝ) ∈ Ico (0:ℝ) 1 := by constructor <;> norm_num
    have ht : 0 ≤ clock (1/2) := by
      apply log_nonneg
      have h₁ := log_le_sub_one_of_pos (posloss h)
      norm_num [loss] at h₁ ⊢
      linarith
    simpa [F,G,h0,clock,loss] using ht
  have hlt : ∀ x ∈ Ico (0:ℝ) B, F x = G x → dF x < 2*c+1 := by
    intro x hx he
    have hu := hq x (Ico_subset_Icc_self hx)
    have ha : clock (1/2) ≤ clock (q x) := by
      change clock (1/2) ≤ F x
      rw [he]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) hx.1)
    exact slope_bound hu hc (hcap x hx (contact hu ha))
  intro x hx
  exact image_le_of_deriv_right_lt_deriv_boundary' hF hdF hinit
    (by unfold G; fun_prop) hdG hlt hx


/-- Positive at every finite pair of parameters. -/
def separation (B c : ℝ) := exp (1 - exp (clock (1/2) + (2*c+1)*B)) / 2

theorem separation_pos (B c : ℝ) : 0 < separation B c :=
  div_pos (exp_pos _) (by norm_num)

theorem uniform_separation {q dq : ℝ → ℝ} {B c : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c)
    (h0 : q 0 = 0) (hq : ∀ x ∈ Icc (0 : ℝ) B, q x ∈ Ico (0:ℝ) 1)
    (hq' : ContinuousOn q (Icc 0 B))
    (hd : ∀ x ∈ Ico 0 B, HasDerivWithinAt q (dq x) (Ici x) x)
    (hcap : ∀ x ∈ Ico 0 B, 1 / 2 ≤ q x →
      dq x ≤ c * loss (q x) * (1 - log (loss (q x)))) :
    ∀ x ∈ Icc (0 : ℝ) B, q x ≤ 1 - separation B c := by
  intro x hx
  have ht := clock_bound hB hc h0 hq hq' hd hcap x hx
  have hle := ht.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hx.2 (by positivity : 0 ≤ 2*c+1)) _)
  have ha := (log_le_iff_le_exp (poslog (hq x hx))).mp hle
  have hb : 1 - exp (clock (1/2) + (2*c+1)*B) ≤ log (loss (q x)) := by linarith only [ha]
  have h := (le_log_iff_exp_le (posloss (hq x hx))).mp hb
  unfold loss at h
  unfold separation
  nlinarith only [h, sq_nonneg (1-q x)]

end TruthMines.Results.WilsonThermalResponse
