module

public import TruthMines.Results.MultiTrace.Probe

/-!
# Expected log cost conditional on the deletion pattern
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

variable {q t n : ℕ}

def premium (t q : ℕ) := ((t:ℝ)+1) * (log ((q:ℝ)+1) + 2 * unitCost t) / q

lemma premium_nn (t q : ℕ) : 0 ≤ premium t q :=
  div_nonneg (mul_nonneg (by positivity) (add_nonneg (log_nonneg (by simp))
    (mul_nonneg (by positivity) (unitCost_nn t)))) (by positivity)

lemma price_bound (t q m : ℕ) :
    price t q m * (((t:ℝ)+1)*m^2/q) ≤ premium t q * (m:ℝ)^3 := by
  by_cases hm : m = 0
  · simp [hm]
  have h : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have he : price t q m ≤ (log ((q:ℝ)+1) + 2 * unitCost t) * m := by
    unfold price
    nlinarith only [mul_le_mul_of_nonneg_right h
      (show 0 ≤ log ((q:ℝ)+1) from log_nonneg (by simp)),
      mul_le_mul_of_nonneg_right h (unitCost_nn t)]
  apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ ((t:ℝ)+1)*m^2/q)).trans
  unfold premium
  exact le_of_eq (by ring)

lemma mean_fee (hq : 0 < q) (m : ℕ) (v : Views t (Fin q)) :
    (sample (letter hq) m).E (fun u => fee u v) ≤ 1/(q:ℝ) + premium t q * (m:ℝ)^3 := by
  have hh : (sample (letter hq) m).E (fun u => fee u v) =
      (sample (letter hq) m).E (fun u => 1/(q:ℝ) +
        price t q m * fault u (window m v)) := by
    apply econgr
    intro u hu
    rw [fee,sample_len hu]
  rw [hh,Experiment.add,Experiment.const,Experiment.mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (fault_window hq m v)
    (price_nn t q m)).trans (price_bound t q m))

/-- Charge the cubic length of the initial segment of every suffix. -/
def budget : Frames t → ℝ
  | [] => 0
  | c::w => (span (c::w):ℝ)^3 + budget w

lemma budget_suffix (a b : Frames t) : budget b ≤ budget (a++b) := by
  induction a with
  | nil => exact le_rfl
  | cons c a ih =>
    rw [List.cons_append,budget]
    exact ih.trans (le_add_of_nonneg_left (by positivity))

lemma budget_split (a b : Frames t) (h : a = [] → b = []) : (span (a++b):ℝ)^3 + budget b ≤ budget (a++b) := by
  cases a with
  | nil =>
    simp [h rfl,span]
  | cons c a =>
    rw [List.cons_append,budget]
    exact add_le_add le_rfl (budget_suffix a b)

lemma parse_bound (hq : 0 < q) (ht : 0 < t) (w : Frames t) (k : ℕ) (hw : w.length ≤ k) :
    ∃ f : Word q → ℝ,
      (∀ x, x.length = w.length → Covers (parse k (read w x)) (shape w) (f x)) ∧
      (sample (letter hq) w.length).E f ≤ k / (q:ℝ) + premium t q * budget w := by
  induction k generalizing w with
  | zero =>
    obtain rfl : w = [] := by simpa using hw
    exact ⟨fun _ => 0,fun _ _ => covers_point _,by simp [budget]⟩
  | succ k ih =>
    obtain ⟨a,b,rfl,hc,hl⟩ := cut_exists w
    have hz (ha : a = []) : b = [] := by
      subst a
      rcases hc with h|⟨l,_,h⟩
      · exact h.2
      simp at h
    rw [List.length_append] at hw
    have hb : b.length ≤ k := by
      by_cases ha : a = []
      · simp [hz ha]
      have := List.length_pos_iff.mpr ha
      omega
    obtain ⟨f,hf,hm⟩ := ih b hb
    refine ⟨fun x => fee (x.take a.length) (read b (x.drop a.length)) +
      f (x.drop a.length),?_,?_⟩
    · intro x hx
      rw [List.length_append] at hx
      have hu : (x.take a.length).length = a.length := by simp [hx]
      have hv : (x.drop a.length).length = b.length := by simp [hx]
      have hr : read (a++b) x = join (read a (x.take a.length)) (read b (x.drop a.length)) := by
        rw [← read_join _ _ _ _ hu.symm,List.take_append_drop]
      rw [hr,parse,shape_append]
      exact Covers.bind (probe_correct hq ht a b hc (by omega) _ _ hu)
        ((hf _ hv).map (fuse (shape a)))
    rw [List.length_append,sample_split,switch]
    let P := sample (letter hq) a.length
    let Q := sample (letter hq) b.length
    have est (v : Word q) : P.E (fun u =>
        fee ((u++v).take a.length) (read b ((u++v).drop a.length)) +
        f ((u++v).drop a.length)) ≤
        1/(q:ℝ) + premium t q * (a.length:ℝ)^3 + f v := by
      have hh := add_le_add_left (mean_fee hq a.length (read b v)) (f v)
      rw [← P.const (f v),← P.add,P.const] at hh
      apply le_trans _ hh
      apply P.mono_mass
      intro u hu
      rw [List.take_left' (sample_len hu),List.drop_left' (sample_len hu)]
    apply (Q.mono est).trans
    rw [Experiment.add,Experiment.const,Nat.cast_succ,add_div]
    dsimp only [Q]
    have hu := budget_split a b hz
    rw [← hl] at hu
    linarith only [hm,mul_le_mul_of_nonneg_left hu (premium_nn t q)]

end

end TruthMines.Results.MultiTrace
