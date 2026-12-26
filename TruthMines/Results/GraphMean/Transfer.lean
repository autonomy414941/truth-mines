module

public import TruthMines.Results.GraphMean.Edges

/-!
# How vertex deletion acts on the edge generating function
-/

@[expose] public section

namespace TruthMines.Results.GraphMean

noncomputable section

open LargeAlphabetDeletion hiding prob
open Finset Real RepeatChannel MultiTrace AverageTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {G F : Graph n} {x y : Vertices} {f g : Vertices → ℂ}

variable (P : Experiment Vertices)

lemma cm_uniform (f g : Vertices → ℂ) (h : ∀ x, 0 < P.mass x → f x = g x) :
    cm P f = cm P g := by
  apply Complex.ext <;> simp only [cm] <;> apply econgr <;> intro x hx <;> rw [h x hx]

lemma cm_sum (N : ℕ) (f : Vertices → ℕ → ℂ) :
    cm P (fun x => ∑ i ∈ range N, f x i) = ∑ i ∈ range N, cm P (fun x => f x i) := by
  apply Complex.ext <;> simp [cm,Complex.re_sum,Complex.im_sum,P.sum]

lemma cm_add (f g : Vertices → ℂ) : cm P (fun x => f x + g x) = cm P f + cm P g := by
  apply Complex.ext <;> simp [cm,P.add]

lemma cm_mul (z : ℂ) (f : Vertices → ℂ) : cm P (fun x => z*f x) = z*cm P f := by
  apply Complex.ext <;> simp [cm,Complex.mul_re,Complex.mul_im,P.add,P.sub,P.mul]

lemma cm_right (z : ℂ) (f : Vertices → ℂ) : cm P (fun x => f x*z) = cm P f*z := by
  simp_rw [mul_comm _ z,cm_mul]

lemma cm_real (f : Vertices → ℝ) : cm P (fun x => (f x:ℂ)) = (P.E f:ℂ) := by
  apply Complex.ext <;> simp [cm]

lemma cm_cons (p : Parameter) (a : ℕ) (x : Vertices) (f : Vertices → ℂ) :
    cm (trace p (a::x)) f =
      p.d * cm (trace p x) f + rate p * cm (trace p x) (fun u => f (a::u)) := by
  apply Complex.ext <;> simp only [cm,trace_cons,Complex.add_re,Complex.add_im,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul]

def channel (p : Parameter) (z : ℂ) := (p.d:ℂ) + rate p*z

lemma length_mean (p : Parameter) (w : ℂ) (x : Vertices) :
    cm (trace p x) (fun y => w^y.length) = channel p w ^ x.length := by
  induction x with
  | nil => apply Complex.ext <;> simp [cm,trace_empty]
  | cons a x ih =>
    rw [cm_cons,ih]
    simp only [List.length_cons,pow_succ,cm_right,ih,channel]
    ring

lemma row_mean (p : Parameter) (G : Graph n) (a : ℕ) (v w : ℂ) (x : Vertices) :
    cm (trace p x) (row G a v w) =
      rate p * row G a (channel p v) (channel p w) x := by
  induction x with
  | nil => apply Complex.ext <;> simp [cm,trace_empty,row]
  | cons b x ih =>
    rw [cm_cons,ih]
    simp only [row,cm_add,cm_mul,length_mean,ih,channel]
    ring

lemma edges_mean (p : Parameter) (G : Graph n) (z v w : ℂ) (x : Vertices) :
    cm (trace p x) (edges G z v w) =
      (rate p:ℂ)^2 * edges G (channel p z) (channel p v) (channel p w) x := by
  induction x with
  | nil => apply Complex.ext <;> simp [cm,trace_empty,edges]
  | cons a x ih =>
    rw [cm_cons,ih]
    simp only [edges,cm_add,cm_mul,row_mean,ih,channel]
    ring

def transform (p : Parameter) (G : Graph n) (z v w : ℂ) :=
  cm (survivors p n) (edges G z v w)

lemma transfer (p : Parameter) (G : Graph n) (z v w : ℂ) :
    transform p G z v w =
      (rate p:ℂ)^2 * surface G (channel p z) (channel p v) (channel p w) := by
  rw [transform,survivors,edges_mean,full_edges]

end

end TruthMines.Results.GraphMean
