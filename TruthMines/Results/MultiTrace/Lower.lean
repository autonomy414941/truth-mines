module

public import TruthMines.Results.MultiTrace.Moments
public import TruthMines.Results.MultiTrace.Converse

/-!
# The unaligned uniform-input lower bound
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

variable {q t n : ℕ}

def recover (n : ℕ) (y : Views t (Fin q)) := push (parse n y) (fun s => (s,y))

lemma recover_mass (n : ℕ) (s : Skeleton t) (y : Views t (Fin q)) :
    (recover n y).mass (s,y) = (parse n y).mass s :=
  push_injective _ (fun u => (u,y)) (fun _ _ h => congrArg Prod.fst h) s

namespace Parameter

variable (p : Parameter)

def error (q t : ℕ) := 1/(q:ℝ) + premium t q * (Parameter.waitThree p) t

lemma recover_pos (hq : 0 < q) (ht : 0 < t)
    (z : Skeleton t × Views t (Fin q)) (hz : 0 < ((Parameter.reference p) hq t n).mass z) :
    0 < (recover n z.2).mass z := by
  obtain ⟨⟨w,x⟩,h,rfl⟩ := from_push hz
  obtain ⟨hw,hx⟩ := from_joint h
  have he : w.length = n := sample_len hw
  obtain ⟨_,hf,_⟩ := parse_bound hq ht w n he.le
  rw [recover_mass]
  exact (hf x (((random hq n).size x hx).trans he.symm)).pos

lemma recover_cost (hq : 0 < q) (ht : 0 < t) (n : ℕ) :
    ((Parameter.reference p) hq t n).E (fun z => -log ((recover n z.2).mass z)) ≤ n * (Parameter.error p) q t := by
  have he (w : Frames t) (hw : 0 < ((Parameter.masks p) t n).mass w) :
      (random hq n).dist.E (fun x => -log ((recover n (read w x)).mass (shape w,read w x))) ≤
        n / (q:ℝ) + premium t q * budget w := by
    have hh : w.length = n := sample_len hw
    obtain ⟨f,hf,hm⟩ := parse_bound hq ht w n hh.le
    rw [hh] at hm
    apply le_trans _ hm
    apply (random hq n).dist.mono_mass
    intro x hx
    rw [recover_mass]
    exact (hf x (((random hq n).size x hx).trans hh.symm)).cost
  rw [reference,marked_eval]
  apply (((Parameter.masks p) t n).mono_mass he).trans
  rw [Experiment.add,Experiment.const,Experiment.mul,error]
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left ((Parameter.mean_budget p) t n) (premium_nn t q)]

lemma entropy_lower (hq : 0 < q) (ht : 0 < t) (n : ℕ) :
    entropy ((Parameter.skeleton p) t n) + n * (Parameter.leading p) q t ≤
      entropy ((Parameter.output p) t (random hq n)) + n * (Parameter.error p) q t := by
  have hh := entropy_guess ((Parameter.reference p) hq t n) Prod.snd (recover n) ((Parameter.recover_pos p) hq ht)
  rw [(Parameter.reference_entropy p)] at hh
  rw [(Parameter.forget p),leading,← mul_assoc]
  exact hh.trans (add_le_add le_rfl ((Parameter.recover_cost p) hq ht n))

lemma iid_lower (hq : 0 < q) (ht : 0 < t) (n : ℕ) :
    (n:ℝ) * ((Parameter.leading p) q t - (Parameter.loss p) t - (Parameter.error p) q t) ≤
      (Parameter.information p) t (random hq n) := by
  have hs : (n:ℝ) * (Parameter.alignmentRate p) t ≤ entropy ((Parameter.skeleton p) t n) := by
    cases n with
    | zero => simpa using entropy_nn ((Parameter.skeleton p) t 0)
    | succ m =>
      rw [mul_comm,Nat.cast_succ]
      exact (le_div_iff₀ (by positivity)).mp ((Parameter.alignment_le p) t m)
  let X := random hq n
  have hu : X.dist.E (fun x => entropy ((Parameter.given p) t x)) ≤ -(n:ℝ)*t*noise p.d := by
    rw [← X.dist.const (-(n:ℝ)*t*noise p.d)]
    apply X.dist.mono_mass
    intro x hx
    simpa only [X.size x hx] using (Parameter.given_upper p) t x
  dsimp only [X] at hu
  rw [information,loss]
  linarith only [hs,hu,(Parameter.entropy_lower p) hq ht n]

theorem capacity_lower (hq : 0 < q) (ht : 0 < t) :
    (Parameter.leading p) q t - (Parameter.loss p) t - (Parameter.error p) q t ≤ (Parameter.capacity p) q t := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨n,rfl⟩
  apply le_trans _ ((Parameter.source_block p) hq ht (Nat.succ_pos n) (random hq (n+1)))
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (Parameter.iid_lower p) hq ht _

end Parameter

end

end TruthMines.Results.MultiTrace
