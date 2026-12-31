module

public import TruthMines.Results.RoundAverage.CircularGood

/-!
# Populations of suffixes behind an observed marker
-/

@[expose] public section

namespace TruthMines.Results.RoundAverage

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {P Q : Experiment Bits} {f g : Test} {σ τ : Sym}

namespace MarkerStop

variable (b : Marker p)

def test (k : ℕ) (w : Bits) (r : ℕ) (f : Test) : Test :=
  fun y => f ((listen (done b k w) [] y).drop r)

lemma test_bound (hf : bounded f) (k : ℕ) (w : Bits) (r : ℕ) :
    bounded (test b k w r f) := fun _ => hf _

def population (k : ℕ) (w x : Bits) :=
  (spin x).bind (unseen (done b k w) p [])

lemma from_population (hx : 0 < x.length) (h : 0 < (population b k w x).mass u) :
    ∃ a : Bits, List.IsRotated x (a++u) := by
  obtain ⟨v,hv,hu⟩ := from_bind h
  obtain ⟨a,rfl⟩ := unseen_suffix _ hu
  exact ⟨a,from_spin hx hv⟩

lemma population_length (k : ℕ) (w : Bits) (hx : x.length = n) :
    within (population b k w x) n := by
  intro u h
  obtain ⟨v,hv,hu⟩ := from_bind h
  exact (unseen_suffix _ hu).length_le.trans_eq ((spin_length hv).trans hx)

lemma population_read (k : ℕ) (w x : Bits) (r : ℕ) (f : Test) :
    (((population b k w x).bind (skip p r)).bind (trace p)).E f =
      (randomRead p x).E (test b k w r f) := by
  have he (u : Bits) : (skip p r u).E (fun v => (trace p v).E f) =
      (trace p u).E (fun y => f (y.drop r)) := skip_read p r u f
  simp only [population,randomRead,Experiment.bind_eval,he]
  refine econgr fun v _ => ?_
  exact unseen_read (done b k w) p [] v (fun y => f (y.drop r))

def reference (k : ℕ) (r : ℕ) (U V : Bits) :=
  (b.shiftLaw k U).bind fun j => skip p (r+j) V

lemma reference_length (k r : ℕ) (U : Bits) (hv : V.length ≤ n) :
    within (reference b k r U V) n := by
  intro u hu
  obtain ⟨_,_,hh⟩ := from_bind hu
  exact (skip_length hh).trans hv

lemma reference_read (k r : ℕ) (U V : Bits) (hf : bounded f) :
    |((reference b k r U V).bind (trace p)).E f -
      (trace p (U++V)).E (test b k (b.tailBlock k U) r f)| ≤ 2*b.miss k U := by
  rw [abs_sub_comm,trace_append,reference,Experiment.bind_eval,Experiment.bind_eval,
    Marker.shiftLaw,eval_push]
  refine bad_mean (fun _ => abs_mean _ fun _ _ => hf _) (fun _ =>
    abs_mean _ fun _ _ => abs_mean _ fun _ _ => hf _) ?_
  intro y _ h
  rw [← Experiment.bind_eval,skip_read]
  refine econgr fun z _ => ?_
  rw [test,observed b (of_not_not h),List.drop_drop,Nat.add_comm]

/-- At each input cut, use the known marker endpoint to split the source.
The real detector does not have access to this split. -/
def proxy (hn : 0 < n) (k r : ℕ) (x U : Bits) :=
  (index hn).bind fun i =>
    reference b k r (x.drop i ++ U) ((x.take i).drop U.length)

lemma proxy_length (hn : 0 < n) (k r : ℕ) (hx : x.length = n) (U : Bits) :
    within (proxy b hn k r x U) n := by
  intro u hu
  obtain ⟨i,_,hi⟩ := from_bind hu
  exact reference_length b k r _ (by simp only [List.length_drop,List.length_take]; omega) _ hi

lemma cut_at (hx : x = U++V) (hi : i ≤ x.length) (hU : U.length ≤ i) :
    x.rotate i = (x.drop i ++ U) ++ (x.take i).drop U.length := by
  have hh := List.take_append_drop U.length (x.take i)
  rw [List.take_take,Nat.min_eq_left hU,show x.take U.length = U by rw [hx,List.take_left]] at hh
  rw [List.rotate_eq_drop_append_take hi,List.append_assoc,hh]

lemma proxy_read (hn : 0 < n) (hx : x.length = n) (he : x = U++V) (hr : reliable b k δ x)
    (hu : k*b.C ≤ U.length) (hδ : 0 ≤ δ) (hf : bounded f) (r : ℕ) :
    |((proxy b hn k r x U).bind (trace p)).E f -
      (randomRead p x).E (test b k (b.tailBlock k U) r f)| ≤ 2*δ + 2*U.length/n := by
  have hU : U.length ≤ n := by rw [he,List.length_append] at hx; omega
  rw [proxy,Experiment.bind_eval,Experiment.bind_eval,randomRead,Experiment.bind_eval,
    spin_sum hx hn,← index_sum hn,← Experiment.sub]
  refine average_error hn hU (by positivity) ?_ ?_
  · intro i
    exact (abs_sub _ _).trans ((add_le_add (abs_mean _ fun _ _ => abs_mean _ fun _ _ => hf _)
      (abs_mean _ fun _ _ => hf _)).trans (by norm_num))
  intro i hi hu'
  have hc := cut_at he (by omega : i ≤ x.length) hu'
  have hm := reliable.prefix b hr ⟨i,hc⟩ (by rw [List.length_append]; omega)
  rw [hc,← Experiment.bind_eval]
  have hh := reference_read b k r (x.drop i ++ U) ((x.take i).drop U.length) hf
  rw [tail_same b hu] at hh
  exact hh.trans (by linarith)

end MarkerStop

end

end TruthMines.Results.RoundAverage
