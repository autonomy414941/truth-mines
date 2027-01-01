module

public import TruthMines.Results.SyncTrace.Elimination

/-!
# Lifting a recurrence through unobserved variable-length blocks
-/

@[expose] public section

namespace TruthMines.Results.SyncTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {x y w : Bits} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ ε E H B L K M A : ℝ} {z v q α β γ : ℂ}
variable {f g h : Signal} {P Q : Experiment Bits} {σ τ : Sym}
variable {C : Emission}
variable {F G : Sym → Signal} {e u₀ : Sym → ℂ}

def accumulate (z : ℂ) (F : Sym → Signal) (α : ℂ) (y : Bits) : ℂ :=
  List.reverseRec (motive := fun _ : Bits => ℂ) α
    (fun u b v => z*v + F b u) y

lemma accumulate_nil (z : ℂ) (F : Sym → Signal) (α : ℂ) : accumulate z F α [] = α := by
  simp [accumulate]

lemma accumulate_snoc (z : ℂ) (F : Sym → Signal) (α : ℂ) (y : Bits) (b : Sym) :
    accumulate z F α (y++[b]) = z * accumulate z F α y + F b y := by
  simp [accumulate]

lemma accumulate_append (z : ℂ) (F : Sym → Signal) (α : ℂ) (y w : Bits) :
    accumulate z F α (y++w) = z^w.length*accumulate z F α y + feed z F y w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    rw [← List.append_assoc,accumulate_snoc,ih,feed_snoc,List.length_append,
      List.length_singleton,pow_succ]
    ring

lemma accumulate_mean (hC : Regular C H n) (hz : pgf (C 0) z = q)
    (hu : ∀ b y, responseTo C z F b y = G b y)
    (hstep : ∀ b x, f (x++[b]) = q*f x + cm (reads C x) (G b)) (x : Bits) :
    cm (reads C x) (accumulate z F (f [])) = f x := by
  induction x using List.reverseRecOn with
  | nil => apply Complex.ext <;> simp [cm,reads,accumulate_nil]
  | append_singleton x b ih =>
    have he (y : Bits) : cm (C b) (fun w => accumulate z F (f []) (y++w)) =
        q * accumulate z F (f []) y + G b y := by
      simp_rw [accumulate_append,cm_add,cm_mul']
      change pgf (C b) z * _ + responseTo C z F b y = _
      rw [hC.pgf_eq,hz,hu]
    rw [cm_snoc,hstep]
    simp_rw [he,cm_add,cm_mul,ih]

lemma Regular.lift (hC : Regular C H n) (hm : Margin H δ)
    (hq : Wedge δ q) (hr : r ≤ R)
    (hg : ∀ b, Shape (2*H*δ) r K (G b)) (h0 : f [] = 0)
    (hstep : ∀ b x, f (x++[b]) = q*f x + cm (reads C x) (G b)) :
    ∃ g, Shape (2*H*δ) (r+1) (2*(K*gain H n R^(r+1))) g ∧
      ∀ x, cm (reads C x) g = f x := by
  obtain ⟨z,hz,hz'⟩ := hm.root hq (hC.moment 0) hC.lower
  obtain ⟨F,hF,hF'⟩ := CanInvert.both (hC.eliminate hm hz hr) hg
  refine ⟨accumulate z F (f []),.step hz ?_ (fun b => ?_),
    accumulate_mean hC hz' hF' hstep⟩
  · rw [accumulate_nil,h0,norm_zero]
    exact (hF 0).nonneg
  simp_rw [accumulate_snoc,add_sub_cancel_left]
  exact hF b

lemma Regular.base (hC : Regular C H n) (hm : Margin H δ)
    (hq : Wedge δ q) (hα : ‖α‖ ≤ 1) (r : ℕ) :
    ∃ g, Shape (2*H*δ) (r+1) 1 g ∧ ∀ x, cm (reads C x) g = q^x.length*α := by
  obtain ⟨z,hz,hz'⟩ := hm.root hq (hC.moment 0) hC.lower
  refine ⟨fun y => z^y.length*α,.step hz (by simpa) (fun b => ?_),fun x => ?_⟩
  · simp only [List.length_append,List.length_singleton,pow_succ',mul_assoc,sub_self]
    exact .scalar (by simp)
  induction x using List.reverseRecOn with
  | nil => apply Complex.ext <;> simp [cm,reads]
  | append_singleton x b ih =>
    have he (y : Bits) : cm (C b) (fun w => z^(y++w).length*α) = q*(z^y.length*α) := by
      simp_rw [List.length_append,add_comm y.length,pow_add,mul_assoc,cm_mul']
      rw [← hz',← hC.pgf_eq b]; rfl
    rw [cm_snoc,List.length_append,List.length_singleton,pow_succ']
    simp_rw [he,cm_mul,ih,mul_assoc]

end

end TruthMines.Results.SyncTrace
