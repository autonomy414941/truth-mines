module

public import TruthMines.Results.MultiTrace.First

/-!
# Adjacent swaps force order uncertainty
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

variable {α β : Type} {t n : ℕ}

lemma push_two (P : Experiment α) (f : α → β) {x y : α} (h : x ≠ y) (hf : f x = f y) :
    P.mass x + P.mass y ≤ (push P f).mass (f x) := by
  rw [mass_push,Experiment.mass,Experiment.mass,← P.add]
  apply P.mono
  intro z
  by_cases hx : x = z
  · subst z
    simp [Ne.symm h]
  by_cases hy : y = z
  · subst z
    simp [h,hf]
  simp [hx,hy]
  split <;> norm_num

lemma surprise_two {P : Experiment α} {x y : α} (hx : 0 < P.mass x) (hy : 0 < P.mass y)
    (f : α → β) (h : x ≠ y) (hf : f x = f y) :
    2 * log 2 ≤ surprise P f x + surprise P f y := by
  have hp := push_pos hx f
  have hu := push_two P f h hf
  have he : 2^2 * (P.mass x * P.mass y) ≤ ((push P f).mass (f x))^2 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hu 2)
    nlinarith only [sq_nonneg (P.mass x - P.mass y)]
  have hl := log_le_log (by positivity) he
  rw [log_mul (by norm_num) (by positivity),log_mul hx.ne' hy.ne',log_pow,log_pow] at hl
  unfold surprise
  rw [← hf]
  norm_num at hl
  linarith only [hl]

open scoped Classical in
def separate (a b : Mark t) : ℝ := if apart a b then 1 else 0

def pairChance (P : Experiment (Mark t)) := P.E fun a => P.E (separate a)

lemma swap_saving (P : Experiment (Mark t)) (h : P.mass (blank t) = 0)
    {a b : Mark t} (ha : 0 < P.mass a) (hb : 0 < P.mass b)
    {w : Frames t} (hw : 0 < (sample P n).mass w) :
    let Q := joint P (shapes P (n+1))
    2 * (log 2 * separate a b) ≤ surprise Q prepend (a,shape (b::w)) +
      surprise Q prepend (b,shape (a::w)) := by
  intro Q
  have pos (u v : Mark t) (hu : 0 < P.mass u) (hv : 0 < P.mass v) :
      0 < Q.mass (u,shape (v::w)) := by
    rw [mass_joint,shapes]
    apply mul_pos hu
    apply push_pos
    rw [sample_mass]
    exact mul_pos hv hw
  rw [separate]
  split
  next he =>
    rw [mul_one]
    apply surprise_two (pos _ _ ha hb) (pos _ _ hb ha) prepend
    · exact fun hz => apart_ne he (by rintro rfl; rw [h] at ha; exact ha.false) (congrArg Prod.fst hz)
    rw [← shape_cons,← shape_cons,shape_swap he]
  rw [mul_zero,mul_zero]
  exact add_nonneg (surprise_nonneg (pos _ _ ha hb) _) (surprise_nonneg (pos _ _ hb ha) _)

lemma gap_lower (P : Experiment (Mark t)) (h : P.mass (blank t) = 0) (n : ℕ) :
    log 2 * pairChance P ≤ gap P (n+1) := by
  let Q := joint P (shapes P (n+1))
  let f (a b : Mark t) := (sample P n).E fun w => surprise Q prepend (a,shape (b::w))
  have he : gap P (n+1) = P.E (fun a => P.E (f a)) := gap_formula P (n+1)
  have hs : P.E (fun a => P.E (fun b => 2 * (log 2 * separate a b))) ≤
      P.E (fun a => P.E (fun b => f a b + f b a)) := by
    apply P.mono_mass
    intro a ha
    apply P.mono_mass
    intro b hb
    unfold f
    rw [← Experiment.add,← (sample P n).const (2 * _)]
    exact Experiment.mono_mass _ fun _ hw => swap_saving P h ha hb hw
  simp only [Experiment.add,Experiment.mul] at hs
  rw [← switch P P f] at hs
  rw [he,pairChance]
  linarith only [hs]

lemma shapes_upper (P : Experiment (Mark t)) (h : P.mass (blank t) = 0) (n : ℕ) :
    entropy (shapes P n) ≤ n * (entropy P - log 2 * pairChance P) + log 2 * pairChance P := by
  have hg (k : ℕ) : 0 ≤ gap P k := by
    rw [gap_formula]
    exact Experiment.mono_mass _ (f := fun _ => 0)
      (fun z hz => surprise_nonneg hz prepend) |>.trans' (by simp)
  induction n with
  | zero =>
    rw [shapes_nil,Nat.cast_zero,zero_mul,zero_add]
    exact mul_nonneg (log_nonneg (by norm_num)) (P.nonneg fun a =>
      P.nonneg fun b => by unfold separate; split <;> norm_num)
  | succ n ih =>
    rw [Nat.cast_succ]
    cases n with
    | zero =>
      have hh := hg 0
      rw [gap,shapes_nil] at hh
      rw [Nat.cast_zero]
      linarith only [hh]
    | succ n =>
      have hh := gap_lower P h n
      rw [gap] at hh
      linarith only [ih,hh]

end

end TruthMines.Results.MultiTrace
