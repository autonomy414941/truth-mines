module

public import TruthMines.Results.RoundAverage.CutError

/-!
# Typical markers simultaneously for all choices of the origin
-/

@[expose] public section

namespace TruthMines.Results.RoundAverage

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open TruthMines.Core.InformationTheory.UniformAverage (ind)
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {P Q : Experiment Bits} {f g : Test} {σ τ : Sym}

lemma source_rotate (hi : i ≤ n) (f : Test) :
    (source n).E (fun x => f (x.rotate i)) = (source n).E f := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Marker.source_split,add_comm,Marker.source_split]
  refine Eq.trans ?_ (switch (source i) (source j) (fun u v => f (v++u)))
  refine econgr fun u hu => econgr fun v _ => ?_
  rw [← source_len hu,List.rotate_eq_drop_append_take (by simp),List.drop_append_length,
    List.take_left]

variable (b : Marker p)

def reliable (k : ℕ) (δ : ℝ) (x : Bits) :=
  ∀ y, List.IsRotated x y → b.good k δ y

lemma reliable.rotate (h : reliable b k δ x) (hy : List.IsRotated x y) :
    reliable b k δ y := fun v hv => h v (hy.trans hv)

lemma unreliable (hn : 0 < n) (hδ : 0 < δ) (hk : 0 < k) :
    prob (source n) (fun x => ¬ reliable b k δ x) ≤
      n*(((n:ℝ)+1)*(b.missBound k n/δ)) := by
  let F (i : ℕ) (x : Bits) := ¬ b.good k δ (x.rotate i)
  have he (i : ℕ) (hi : i ∈ range n) :
      prob (source n) (F i) ≤ ((n:ℝ)+1)*(b.missBound k n/δ) := by
    rw [prob,source_rotate (mem_range.mp hi).le (fun u => ind (¬ b.good k δ u))]
    exact b.atypical hδ hk n
  have hh := prob_union (source n) (range n) F he
  rw [card_range] at hh
  refine (prob_mono ?_).trans hh
  intro x hx hh'
  unfold reliable at hh'
  push Not at hh'
  obtain ⟨y,hy,hg⟩ := hh'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ((mem_orbit_iff (by rw [source_len hx]; exact hn)).mpr hy)
  exact ⟨i,by rwa [source_len hx] at hi,hg⟩

lemma reliable.prefix (h : reliable b k δ x) (hy : List.IsRotated x (U++V)) (hu : k*b.C ≤ U.length) :
    b.miss k U ≤ δ := by
  have hh := h _ hy U.length (by simp) hu
  rwa [List.take_left] at hh

lemma tail_same (hu : k*b.C ≤ U.length) (a : Bits) :
    b.tailBlock k (a++U) = b.tailBlock k U := by
  rw [Marker.tailBlock,List.length_append,Nat.add_sub_assoc hu,
    List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append,Nat.add_sub_cancel_left]
  rfl

end

end TruthMines.Results.RoundAverage
