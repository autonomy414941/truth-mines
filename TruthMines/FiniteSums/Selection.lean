module

public import TruthMines.FiniteSums.Discount
public import TruthMines.FiniteSums.Joint
public import TruthMines.FiniteSums.Dyadic

/-!
# Selecting references by conditioning on two candidate labels
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiniteSums

open Finset Function Real
open scoped Classical

namespace Law

variable {A B C G : Type} [AddCommGroup G]

private theorem random_pair (p x q : Law G) (t : G) :
    ((p.plus x).plus q).p t =
      p.D fun a b ↦ (x.plus ((coin (b-a)).plus q)).p (t-a) := by
  rw [assoc,plus_p,D]
  have he (a b : G) : (x.plus ((coin (b-a)).plus q)).p (t-a) =
      ((x.plus q).p (t-a) + (x.plus q).p (t-b))/2 := by
    rw [plus_left,p_step,show t-a-(b-a) = t-b by abel]
  simp only [he,split,const]
  ring

private theorem select_pair {δ : ℝ} {p : Law G} (hp : p.Floor δ) (x q : Law G) (t : G) :
    ∃ (a b : G), b ∈ p.s ∧
      ((p.plus x).plus q).p t ≤
        (x.plus ((coin (b-a)).plus q)).p (t-a) * exp (q.gain (b-a)/2 - δ/4 * cost p q a) := by
  by_contra! h
  let z := ((p.plus x).plus q).p t
  have he : z < z := by
    conv_lhs => unfold z; rw [random_pair,D]
    refine lt_of_lt_of_eq (p.strict (h := fun _ ↦ z) ?_) (p.const _)
    intro a _
    refine lt_of_lt_of_le (p.strict
      (h := fun b ↦ z * exp (δ/4 * cost p q a - q.gain (b-a)/2)) ?_) ?_
    · intro b hb
      rw [← neg_sub (q.gain (b-a)/2) (δ/4 * cost p q a),exp_neg,← div_eq_mul_inv]
      exact (lt_div_iff₀ (exp_pos _)).mpr (h a b hb)
    · rw [mul]
      exact mul_le_of_le_one_right (((p.plus x).plus q).nn _) (discount hp q a)
  exact lt_irrefl _ he

/-- Independent addition of a finite list of laws. -/
def roll : List (Law G) → Law G
  | [] => unit
  | p :: ps => p.plus (roll ps)

theorem select_reference (ps : List (Law G)) {δ : ℝ} (hd : 0 < δ)
    (hp : ∀ p ∈ ps, p.Floor δ) (q : Law G) (hq : q.Fair) (t : G) :
    ∃ r : Law G, r.Fair ∧ (roll ps).Cover r ∧
      ((roll ps).plus q).p t ≤ exp (-charge δ q r) := by
  induction ps generalizing q t with
  | nil =>
    refine ⟨unit, .start, cover_unit, ?_⟩
    simpa [roll,charge,neg_div] using hq.p_le t
  | cons p ps ih =>
    obtain ⟨a,b,hb,hs⟩ := select_pair (hp p (by simp)) (roll ps) q t
    obtain ⟨r,hr,hc,he⟩ := ih (fun x hx ↦ hp x (by simp [hx]))
      ((coin (b-a)).plus q) (.step _ hq) (t-a)
    refine ⟨(block p.s a).plus r, (fair_block ..).plus hr, (cover_block p a).plus hc, ?_⟩
    refine hs.trans ((mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_)
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith [charge_step hd p q r a b hb])

theorem compare (ps : List (Law G)) {δ : ℝ} (hd : 0 < δ)
    (hp : ∀ p ∈ ps, p.Floor δ) {t : G} (ht : t ∈ (roll ps).s) :
    ∃ r : Law G, r.Fair ∧ (roll ps).Cover r ∧ r.H ≤ 4/δ * -log ((roll ps).p t) := by
  obtain ⟨r,hr,hc,he⟩ := select_reference ps hd hp unit .start t
  have hu : (unit : Law G).H = 0 := by simp [H,unit,E]
  simp only [charge,plus_unit,hu,sub_zero,zero_div,add_zero] at he
  refine ⟨r,hr,hc,?_⟩
  have hh := (log_le_iff_le_exp ((roll ps).pos ht)).mpr he
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith

end Law

end TruthMines.FiniteSums
