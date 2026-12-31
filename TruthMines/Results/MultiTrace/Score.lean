module

public import TruthMines.Results.MultiTrace.Marked

/-!
# An output score for correlated sources
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

variable {q t n : ℕ}

namespace Parameter

variable (p : Parameter)

def charge (t : ℕ) := 2 * exp (t * (priceOne p.d + priceTwo p.d))

lemma charge_pos (t : ℕ) : 0 < (Parameter.charge p) t := by unfold charge; positivity

lemma letter_hit (hq : 0 < q) (y : Word q) (i : ℕ) :
    (letter hq).E (fun a => hit a i y) ≤ (q:ℝ)⁻¹ := by
  change (∑ a : Fin q, (Fintype.card (Fin q):ℝ)⁻¹ * hit a i y) ≤ _
  rw [← mul_sum,Fintype.card_fin]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hit_sum i y)
    (show (0:ℝ) ≤ (q:ℝ)⁻¹ by positivity)

lemma letter_charge (hq : 0 < q) (t : ℕ) (y : Word q) :
    (letter hq).E (fun a => exp (t * reward p.d a y)) ≤ 1 + (Parameter.charge p) t / q := by
  let c := exp (t * (priceOne p.d + priceTwo p.d))
  have hp : 0 < c := exp_pos _
  have he (a : Fin q) : exp (t * reward p.d a y) ≤ 1 + c * (hit a 0 y + hit a 1 y) := by
    have hu : exp (t * reward p.d a y) ≤ c := by
      apply exp_le_exp.mpr
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      unfold reward hit
      split <;> split <;> simp only [mul_one,mul_zero] <;>
        linarith only [priceOne_nonneg p.pos p.lt, priceTwo_nonneg p.pos p.lt]
    unfold hit at *
    split <;> split <;> try linarith only [hu,hp]
    simp_all only [reward,hit,ite_false,add_zero,mul_zero,exp_zero,le_refl]
  apply ((letter hq).mono he).trans
  rw [Experiment.add,Experiment.mul,Experiment.add,Experiment.const]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (letter_hit hq y 0) (letter_hit hq y 1)) hp.le).trans
  unfold charge c
  exact le_of_eq (by ring)

lemma front_charge (hq : 0 < q) (t : ℕ) (y : Word q) (b : Bool) :
    (letter hq).E (fun a => exp (t * energy p.d (front b a y))) ≤
      (1 + (Parameter.charge p) t / q) * exp (t * energy p.d y) := by
  cases b
  · simp only [front,Bool.false_eq_true,ite_false,Experiment.point_const]
    apply le_mul_of_one_le_left (exp_pos _).le
    exact le_add_of_nonneg_right (div_nonneg ((Parameter.charge_pos p) _).le (by positivity))
  simp only [front,ite_true,energy,mul_add,exp_add,emul_right]
  exact mul_le_mul_of_nonneg_right ((Parameter.letter_charge p) hq t y) (exp_pos _).le

lemma read_charge (hq : 0 < q) (i : Fin t) (w : Frames t) :
    (random hq w.length).dist.E (fun x => exp (t * energy p.d (read w x i))) ≤
      (1 + (Parameter.charge p) t / q) ^ w.length := by
  induction w with
  | nil => simp [random,read,energy]
  | cons a w ih =>
    rw [List.length_cons,random]
    dsimp only
    rw [sample_succ,switch,pow_succ']
    apply le_trans ((sample (letter hq) w.length).mono
      (fun x => (Parameter.front_charge p) hq t (read w x i) (a i)))
    rw [Experiment.mul]
    exact mul_le_mul_of_nonneg_left ih
      (add_nonneg zero_le_one (div_nonneg ((Parameter.charge_pos p) _).le (by positivity)))

lemma reference_charge (hq : 0 < q) (i : Fin t) (n : ℕ) :
    ((Parameter.reference p) hq t n).E (fun z => exp (t * energy p.d (z.2 i))) ≤
      (1 + (Parameter.charge p) t / q)^n := by
  rw [reference,marked_eval,← ((Parameter.masks p) t n).const ((1 + (Parameter.charge p) t / q)^n)]
  apply Experiment.mono_mass
  intro w hw
  have he : w.length = n := sample_len hw
  subst n
  exact (Parameter.read_charge p) hq i w

end Parameter

end

end TruthMines.Results.MultiTrace
