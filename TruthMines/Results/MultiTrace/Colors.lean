module

public import TruthMines.Results.MultiTrace.Model

/-!
# Uniform independent colors on each alignment

Each live column takes one free symbol. Two masks of the same shape give
the same output distribution, since they allow the same colorings.
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

variable {α β : Type} {q t n : ℕ}

lemma push_injective (P : Experiment α) (f : α → β) (h : Function.Injective f) (a : α) :
    (push P f).mass (f a) = P.mass a := by
  rw [mass_push,Experiment.mass]
  apply congrArg P.E
  funext b
  by_cases hab : a = b
  · subst b
    simp
  simp [hab,mt (@h a b) hab]

def colors (hq : 0 < q) (w : Frames t) :=
  push (random hq w.length).dist (read w)

lemma colors_mass (hq : 0 < q) (w : Frames t) (x : Word q) (hx : x.length = w.length) :
    (colors hq w).mass (read w x) = ((q:ℝ)⁻¹)^live w := by
  induction w generalizing x with
  | nil =>
    obtain rfl : x = [] := by simpa using hx
    simp [colors,random,Experiment.mass,eval_push,sample,live]
  | cons a w ih =>
    cases x with
    | nil => simp at hx
    | cons b x =>
      have he : x.length = w.length := by simpa using hx
      rw [read,live]
      by_cases ha : a = blank t
      · subst a
        simp only [put_blank,ite_true,zero_add]
        rw [← ih x he, colors, mass_push, colors,mass_push]
        change (sample (letter hq) (w.length+1)).E _ = _
        rw [sample_succ]
        exact (letter hq).const ((colors hq w).mass (read w x))
      let F : Fin q × Views t (Fin q) → Views t (Fin q) := fun c => put a c.1 c.2
      have hf : Function.Injective F := by
        intro c e h
        have h₁ := put_inj ha h
        exact Prod.ext h₁.1 h₁.2
      have hh := push_injective (joint (letter hq) (colors hq w)) F hf (b,read w x)
      rw [mass_joint, ih x he, letter_mass] at hh
      rw [ite_eq_right ha,pow_add,pow_one]
      exact hh

lemma same_colors (hq : 0 < q) {w v : Frames t} (h : shape w = shape v) :
    ((q:ℝ)⁻¹)^live w = ((q:ℝ)⁻¹)^live v := by
  let A := colors hq w
  let B := colors hq v
  have he {u z : Frames t} (hu : shape u = shape z) (y : Views t (Fin q))
      (hy : 0 < (colors hq u).mass y) : (colors hq z).mass y = ((q:ℝ)⁻¹)^live z := by
    obtain ⟨x,hx,rfl⟩ := from_push hy
    obtain ⟨a,ha,he⟩ := transfer_shape hq hu ((random hq u.length).size x hx)
    rw [← he,colors_mass hq z a ha]
  classical
  have ht : A.E B.mass = B.E A.mass := by
    unfold Experiment.mass
    rw [switch]
    apply congrArg B.E
    funext a
    apply congrArg A.E
    funext b
    by_cases hh : a = b
    · subst b; simp
    simp [hh,Ne.symm hh]
  have hw : B.E A.mass = ((q:ℝ)⁻¹)^live w := by
    rw [← B.const (((q:ℝ)⁻¹)^live w)]
    exact econgr (he h.symm)
  have hv : A.E B.mass = ((q:ℝ)⁻¹)^live v := by
    rw [← A.const (((q:ℝ)⁻¹)^live v)]
    exact econgr (he h)
  exact hw.symm.trans (ht.symm.trans hv)

lemma other_colors (hq : 0 < q) {w v : Frames t} (h : shape w = shape v)
    {x : Word q} (hx : x.length = w.length) :
    (colors hq v).mass (read w x) = ((q:ℝ)⁻¹)^live w := by
  obtain ⟨z,hz,he⟩ := transfer_shape hq h hx
  rw [← he,colors_mass hq v z hz,same_colors hq h]

end

end TruthMines.Results.MultiTrace
