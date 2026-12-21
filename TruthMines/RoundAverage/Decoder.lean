module

public import TruthMines.RoundAverage.Trials

/-!
# One set of observations for all candidate circles
-/

@[expose] public section

namespace TruthMines.RoundAverage

noncomputable section

open LargeAlphabetDeletion hiding prob
open Finset Real RepeatChannel MultiTrace AverageTrace CircularTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {P Q : Experiment Bits} {f g : Test} {σ τ : Sym}

open scoped Classical

variable (q₀ : Scale p) {data : List Bits}

def radius (p : Parameter) (δ : ℝ) := rate p*δ/2

def accepts (n M : ℕ) (δ : ℝ) (data : List Bits) (x : Bits) :=
  x.length = n ∧ reliable q₀.b q₀.k δ x ∧ seed q₀ x ∧
  ∀ f ∈ family q₀ n δ,
    |total (lifted p n f) data - M*(circular p x).E (lifted p n f)| < radius p δ*M

def decoder (n M : ℕ) (δ : ℝ) (data : List Bits) : Bits :=
  if h : ∃ x, accepts q₀ n M δ data x then h.choose else List.replicate n 0

def testCost (n M : ℕ) (δ : ℝ) :=
  ((family q₀ n δ).card:ℝ)*(2*exp (-(radius p δ)^2*M/8))

def markerCost (n : ℕ) (δ : ℝ) :=
  n*(((n:ℝ)+1)*(q₀.b.missBound q₀.k n/δ))

/-- Average failure to recover the input up to rotation for iid fair bits
and independent circular traces. -/
def averageError (p : Parameter) (n M : ℕ) (D : List Bits → Bits) :=
  (source n).E fun x => prob (sample (circular p x) M) (fun u => ¬ List.IsRotated x (D u))

namespace Setup

variable {q₀ : Scale p} (h : Setup q₀ n E δ)
include h

lemma recover (hx : accepts q₀ n M δ data x) (hy : accepts q₀ n M δ data y) :
    List.IsRotated x y := by
  refine h.unique hx.1 hy.1 hx.2.1 hy.2.1 hx.2.2.1 ?_
  intro f hf
  have h₁ := hx.2.2.2 f hf
  have h₂ := hy.2.2.2 f hf
  rw [lifted_mean p h.pos hx.1,abs_lt,radius] at h₁
  rw [lifted_mean p h.pos hy.1,abs_lt,radius] at h₂
  have hp : 0 < (M:ℝ) * rate p := by
    have hm : 0 < (M:ℝ) := by
      by_contra! hh
      have he := le_antisymm hh (Nat.cast_nonneg _)
      rw [he] at h₁
      linarith
    exact mul_pos hm (rate_pos _)
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hp <;> linarith

lemma radius_range : 0 ≤ radius p δ ∧ radius p δ ≤ 2 := by
  have hh : δ ≤ 1 := by
    have := h.fine
    unfold Scale.eta at this
    linarith [gap_le q₀.m]
  have hp := rate_pos p
  have hd := h.nonzero
  unfold radius
  exact ⟨by positivity,by nlinarith [rate_lt p]⟩

lemma sample_error (hx : x.length = n) (hg : reliable q₀.b q₀.k δ x) (hs : seed q₀ x) (M : ℕ) :
    prob (sample (circular p x) M) (fun u => ¬ List.IsRotated x (decoder q₀ n M δ u)) ≤
      testCost q₀ n M δ := by
  have hu := prob_union (sample (circular p x) M) (family q₀ n δ)
    (fun f data => radius p δ*M ≤ |total (lifted p n f) data - M*(circular p x).E (lifted p n f)|)
    (fun f hf => sample_tail _ (lifted_bound p h.pos (family_bounded q₀ hf))
      h.radius_range.1 h.radius_range.2 M)
  refine (prob_mono ?_).trans hu
  intro data _ hn
  by_contra! hh
  have hc : accepts q₀ n M δ data x := ⟨hx,hg,hs,hh⟩
  have he : ∃ y, accepts q₀ n M δ data y := ⟨x,hc⟩
  rw [decoder,dite_eq_left he] at hn
  exact hn (h.recover hc he.choose_spec)

lemma finite_bound (hb : ((q₀.B:ℝ)+2)^2*precision q₀.m ≤ A) (hn : r*blockSize q₀ ≤ n) (M : ℕ) :
    averageError p n M (decoder q₀ n M δ) ≤ markerCost q₀ n δ + A^r + testCost q₀ n M δ := by
  let F (x : Bits) := ¬ reliable q₀.b q₀.k δ x
  let G (x : Bits) := ¬ seed q₀ x
  have hc : 0 ≤ testCost q₀ n M δ := by unfold testCost; positivity
  calc
    _ ≤ (source n).E (fun x => flag (F x ∨ G x) + testCost q₀ n M δ) := by
      apply Experiment.mono_mass
      intro x hx
      by_cases hh : F x ∨ G x
      · rw [flag,ite_eq_left hh]
        exact (prob_le _ _).trans (le_add_of_nonneg_right hc)
      have hd := not_or.mp hh
      exact (h.sample_error (source_len hx) (of_not_not hd.1) (of_not_not hd.2) M).trans
        (le_add_of_nonneg_left (flag_pos _))
    _ ≤ _ := by
      rw [Experiment.add,Experiment.point_const]
      exact add_le_add_left ((prob_or _ F G).trans (add_le_add
        (unreliable _ h.pos h.nonzero q₀.hk) (trials q₀ hb hn))) _

end Setup

end

end TruthMines.RoundAverage
