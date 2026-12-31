module

public import TruthMines.Results.RoundAverage.Assembly

/-!
# Distinct local windows in an independent fair word
-/

@[expose] public section

namespace TruthMines.Results.RoundAverage

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open TruthMines.Core.InformationTheory.UniformAverage (ind ind_nonneg ind_le_one)
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {P Q : Experiment Bits} {f g : Test} {σ τ : Sym}

lemma source_point (hx : x.length = n) : (source n).mass x = precision n := by
  induction n generalizing x with
  | zero =>
    have : x = [] := List.length_eq_zero_iff.mp hx
    simp [source,this,Experiment.mass,precision]
  | succ n ih =>
    cases x with
    | nil => simp at hx
    | cons a x =>
      simp only [List.length_cons,Nat.succ.injEq] at hx
      rw [source,sample_mass,letter_mass,← source,ih hx,precision,precision,pow_succ]
      simp

lemma singleton_bound {A : Bits → Prop}
    (h : ∀ x y : Bits, x.length = m → y.length = m → A x → A y → x = y) :
    prob (source m) A ≤ precision m := by
  by_cases hh : ∃ x : Bits, x.length = m ∧ A x
  · obtain ⟨x,hx,ha⟩ := hh
    rw [← source_point hx,Experiment.mass,prob]
    apply Experiment.mono_mass
    intro y hy
    by_cases he : x = y
    · rw [ite_eq_left he]
      exact ind_le_one _
    have hb : ¬ A y := fun a => he (h x y hx (source_len hy) ha a)
    simp [he,ind,hb]
  have he : prob (source m) A = 0 := by
    refine Eq.trans ?_ ((source m).const 0)
    exact econgr fun x hx => by simp [ind,show ¬ A x from fun a => hh ⟨_,source_len hx,a⟩]
  rw [he,precision]
  positivity

lemma echo_unique (hi : i < u.length) (hx : x.length = m) (hy : y.length = m)
    (h : slice i m (u++x) = x) (h' : slice i m (u++y) = y) : x = y := by
  by_contra hn
  obtain ⟨d,hd,hs⟩ := split_exists hx hy hn
  have he := (hs.prepend u).common (by omega : i+(d+1) ≤ u.length+d)
  apply hs.2
  calc
    _ = (slice i m (u++x)).take (d+1) := by rw [h]
    _ = (slice i m (u++y)).take (d+1) := by
      simp only [slice,List.take_take,Nat.min_eq_left hd]
      rw [List.take_drop,List.take_drop,he]
    _ = _ := by rw [h']

lemma pair_collision (hij : i < j) (hn : j+m ≤ n) :
    prob (source n) (fun x => slice i m x = slice j m x) ≤ precision m := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [prob,Marker.source_split,Marker.source_split]
  refine le_trans ?_ ((source j).const _).le
  apply Experiment.mono_mass
  intro u hu
  have hl := source_len hu
  refine le_trans ?_ (singleton_bound (m := m) (A := fun x => slice i m (u++x) = x)
    (fun _ _ => echo_unique (by omega : i < u.length)))
  apply le_of_eq
  apply econgr
  intro x hx
  have hh := source_len hx
  have ht : slice j m (u++x) = x := by rw [slice,← hl,List.drop_append_length,← hh,List.take_length]
  rw [← (source r).const (ind (slice i m (u++x) = x))]
  apply econgr
  intro v _
  rw [slice_first (by rw [List.length_append]; omega : i+m ≤ (u++x).length),
    slice_first (by rw [List.length_append]; omega : j+m ≤ (u++x).length),ht]

lemma repeat_bound (hn : N+(m+1) ≤ n) :
    prob (source n) (fun x => ¬ distinct N m x) ≤ ((N:ℝ)+2)^2*precision m := by
  let F (a : ℕ×ℕ) (x : Bits) := a.1 < a.2 ∧ slice a.1 m x = slice a.2 m x
  let T := range (N+2) ×ˢ range (N+2)
  have he (a : ℕ×ℕ) (ha : a ∈ T) : prob (source n) (F a) ≤ precision m := by
    by_cases h : a.1 < a.2
    · have hj := mem_range.mp (mem_product.mp ha).2
      exact (prob_mono fun _ _ ht => ht.2).trans (pair_collision h (by omega))
    simp [F,h,prob,ind,precision]
  have hh := prob_union (source n) T F he
  rw [show (T.card:ℝ) = (N+2:ℝ)^2 by simp [T,sq]] at hh
  refine (prob_mono ?_).trans hh
  intro x _ h
  unfold distinct at h
  push Not at h
  obtain ⟨i,hi,j,hj,he',hne⟩ := h
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨(i,j),by simp [T]; omega,hlt,he'⟩
  exact ⟨(j,i),by simp [T]; omega,hlt,he'.symm⟩

end

end TruthMines.Results.RoundAverage
