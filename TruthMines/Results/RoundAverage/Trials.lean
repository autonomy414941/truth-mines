module

public import TruthMines.Results.RoundAverage.Late
public import TruthMines.Results.RoundAverage.Collisions

/-!
# Finding a suitable starting region in an independent source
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

variable (q₀ : Scale p)

def seed (x : Bits) :=
  ∃ a U V w, x = a++(U++(V++w)) ∧ U.length = q₀.D ∧
    V.length = q₀.B+(q₀.m+1) ∧ distinct q₀.B q₀.m V

lemma seed_append (h : seed q₀ y) (x : Bits) : seed q₀ (x++y) := by
  obtain ⟨a,U,V,w,rfl,hu,hv,hd⟩ := h
  exact ⟨x++a,U,V,w,by rw [List.append_assoc],hu,hv,hd⟩

lemma fail_block (hu : U.length = q₀.D) (hv : V.length = q₀.B+(q₀.m+1)) (x : Bits) :
    ind (¬ seed q₀ (U++V++x)) ≤ ind (¬ distinct q₀.B q₀.m V)*ind (¬ seed q₀ x) := by
  by_cases hh : seed q₀ (U++V++x)
  · simp only [ind,hh,not_true_eq_false,ite_false]
    exact mul_nonneg (ind_nonneg _) (ind_nonneg _)
  have hn : ¬ distinct q₀.B q₀.m V := fun h =>
    hh ⟨[],U,V,x,by simp,hu,hv,h⟩
  have hx : ¬ seed q₀ x := fun h => hh (seed_append q₀ h _)
  simp only [ind,ite_eq_left hh,ite_eq_left hn,ite_eq_left hx,mul_one,le_refl]

def blockSize := q₀.D + (q₀.B+(q₀.m+1))

lemma trials (hb : ((q₀.B:ℝ)+2)^2*precision q₀.m ≤ A) (hn : r*blockSize q₀ ≤ n) :
    prob (source n) (fun x => ¬ seed q₀ x) ≤ A^r := by
  have hA : 0 ≤ A := le_trans (by unfold precision; positivity) hb
  induction r generalizing n with
  | zero => rw [pow_zero]; exact prob_le _ _
  | succ r ih =>
    rw [Nat.succ_mul,add_comm] at hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_assoc,prob,Marker.source_split,blockSize,Marker.source_split,pow_succ']
    refine le_trans ?_ ((source q₀.D).const _).le
    apply Experiment.mono_mass
    intro U hu
    have hh := ih (n := r*(q₀.D+(q₀.B+(q₀.m+1)))+m) (Nat.le_add_right _ _)
    let T := source (q₀.B+(q₀.m+1))
    let P := source (r*(q₀.D+(q₀.B+(q₀.m+1)))+m)
    let F (V : Bits) := ind (¬ distinct q₀.B q₀.m V)
    let G (x : Bits) := ind (¬ seed q₀ x)
    refine le_trans (b := T.E fun V => P.E fun x => F V * G x) ?_ ?_
    · apply Experiment.mono_mass
      intro V hv
      apply Experiment.mono
      exact fail_block q₀ (source_len hu) (source_len hv)
    simp only [P.mul,emul_right]
    exact mul_le_mul ((repeat_bound le_rfl).trans hb) hh (P.nonneg fun _ => ind_nonneg _) hA

open scoped Classical

def family (n : ℕ) (δ : ℝ) := earlyTests q₀ n ∪ lateTests q₀ n δ

lemma family_bounded (h : f ∈ family q₀ n δ) : bounded f :=
  (mem_union.mp h).elim (early_bounded _) (late_bounded _)

namespace Setup

variable {q₀ : Scale p} (h : Setup q₀ n E δ)
include h

lemma unique (hx : x.length = n) (hy : y.length = n)
    (hx' : reliable q₀.b q₀.k δ x) (hy' : reliable q₀.b q₀.k δ y)
    (hs : seed q₀ x) (ht : agree p δ (family q₀ n δ) x y) : List.IsRotated x y := by
  obtain ⟨a,U,V,w,he,hu,hv,hd⟩ := hs
  let z := U++(V++(w++a))
  have hz : List.IsRotated x z := by
    rw [he]
    simpa [z] using (List.isRotated_append (l := a) (l' := U++(V++w)))
  have ht' := ht.rotate (by rw [hx]; exact h.pos) (by rw [hy]; exact h.pos) hz (.refl y)
  have hlen := hz.perm.length_eq.symm.trans hx
  have hg := reliable.rotate _ hx' hz
  have hh := h.begin_together hlen hy (by rfl : z = U++(V++(w++a))) hu hv hg hd
    (fun f hf => ht' f (mem_union_left _ hf))
  exact hz.trans (h.close hlen hy hg hy' (fun f hf => ht' f (mem_union_right _ hf)) hh)

end Setup

end

end TruthMines.Results.RoundAverage
