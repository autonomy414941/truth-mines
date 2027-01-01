module

public import TruthMines.Results.DegreeTrace.Model

/-!
# Distribution of the degree counts of a union of cliques
-/

@[expose] public section

namespace TruthMines.Results.DegreeTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped Nat

variable {p : Parameter} {i j k l m n N R M r s d t u a b L B : ℕ}
variable {c δ ε E X Y : ℝ} {S T : Finset ℕ} {x y : List ℕ}

def colors : List ℕ → List ℕ
  | [] => []
  | b::u => List.replicate b u.length ++ colors u

lemma colors_length (x : List ℕ) : (colors x).length = x.sum := by
  induction x <;> simp_all [colors]

lemma colors_lt (ha : a ∈ colors x) : a < x.length := by
  induction x with
  | nil => simp [colors] at ha
  | cons b x ih =>
    rw [colors,List.mem_append,List.mem_replicate] at ha
    rw [List.length_cons]
    rcases ha with h|h
    · omega
    exact Nat.lt_succ_of_lt (ih h)

lemma histogram_append (h : ∀ a ∈ x, a ∉ y) :
    histogram (x++y) = histogram x + histogram y := by
  have hx : (x.map fun a => (x++y).count a - 1) = x.map fun a => x.count a - 1 := by
    refine List.map_congr_left fun a ha => ?_
    rw [List.count_append,List.count_eq_zero.mpr (h a ha),Nat.add_zero]
  have hy : (y.map fun a => (x++y).count a - 1) = y.map fun a => y.count a - 1 := by
    refine List.map_congr_left fun a ha => ?_
    rw [List.count_append,List.count_eq_zero.mpr (show a ∉ x from fun hu => h a hu ha),
      Nat.zero_add]
  funext d
  simp only [histogram,Pi.add_apply,List.map_append,hx,hy]
  rw [List.count_append]

lemma histogram_rep (a b : ℕ) : histogram (List.replicate b a) = contribution b := by
  funext d
  simp [histogram,contribution,List.count_replicate]

lemma different {u v : List ℕ} (hu : u ⊆ List.replicate b x.length) (hv : v ⊆ colors x) :
    ∀ a ∈ u, a ∉ v := by
  intro a ha h
  have hh := (List.mem_replicate.mp (hu ha)).2
  have := colors_lt (hv h)
  omega

lemma histogram_colors (x : List ℕ) : histogram (colors x) = (x.map contribution).sum := by
  induction x with
  | nil => funext d; simp [colors,histogram]
  | cons b x ih =>
    rw [colors,histogram_append (different (by exact List.Subset.refl _)
      (by exact List.Subset.refl _)),histogram_rep,ih,List.map_cons,List.sum_cons]

/-- Add an independent binomial contribution for each component. -/
def law (p : Parameter) : List ℕ → Experiment Counts
  | [] => Experiment.point 0
  | b::x => (bin p b).bind fun j => push (law p x) fun q => contribution j + q

lemma law_cons (p : Parameter) (b : ℕ) (x : List ℕ) (f : Test) :
    (law p (b::x)).E f =
      (bin p b).E fun j => (law p x).E fun q => f (contribution j + q) := rfl

lemma select_rep (u : List Bool) (a : ℕ) (hu : u.length = b) :
    selectBits u (List.replicate b a) = List.replicate (u.count true) a := by
  have hh := selected_sublist u (List.replicate b a)
  have he := List.eq_replicate_of_mem (l := selectBits u (List.replicate b a))
    (a := a) (fun _ hi => (List.mem_replicate.mp (hh.subset hi)).2)
  rwa [select_length (by simp [hu])] at he

lemma law_colors (p : Parameter) (x : List ℕ) (f : Test) :
    (trace p (colors x)).E (fun y => f (histogram y)) = (law p x).E f := by
  induction x generalizing f with
  | nil => simp [colors,law,trace,eval_push,selectBits,show histogram [] = 0 by funext d; simp [histogram]]
  | cons b x ih =>
    rw [colors,trace_append,law_cons]
    simp only [trace,bin,eval_push,List.length_replicate]
    apply econgr
    intro u hu
    have hh := sample_len hu
    rw [select_rep u x.length hh,← ih (fun q => f (contribution (u.count true)+q))]
    simp only [trace,eval_push]
    apply econgr
    intro v _
    rw [histogram_append,histogram_rep]
    exact different (List.Subset.refl _) (selected_sublist _ _).subset

lemma realize (hn : x.sum = n) (p : Parameter) :
    ∃ G : Graph n, target G = (x.map contribution).sum ∧
      ∀ f : Test, (observation p G).E f = (law p x).E f := by
  have he := (colors_length x).trans hn
  exact ⟨cluster n (color (colors x)),(target_cluster he).trans (histogram_colors x),
    fun f => (cluster_observation he p f).trans (law_colors p x f)⟩

end

end TruthMines.Results.DegreeTrace
