module

public import TruthMines.Results.SyncTrace.Translate
public import TruthMines.Results.SyncTrace.Matrix

/-!
# Isolating the leading response and its lower-rank correction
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

lemma feed_const (z : ℂ) (c : Sym → ℂ) (α : ℂ) (y w : Bits) :
    feed z (fun b _ => c b*α) y w = drive z 1 c w*α := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih => rw [feed_snoc,drive_snoc,ih,one_pow]; ring

lemma Shape.residual (hz : Near ε z) (hq : Near ε q)
    (hs : ∀ b : Sym, Shape ε r K (fun x => f (x++[b])-q*f x))
    (hB : 0 ≤ B) (he : ∀ b, ‖e b‖ ≤ B) (hw : w.length ≤ n) :
    Shape ε r (w.length*(B*n*(K*(↑n+1)^r)))
      (fun x => feed z (fun b y => e b*f y) x w - drive z q e w*f x) := by
  have hK := (hs 0).nonneg
  induction w using List.reverseRecOn with
  | nil =>
    simp only [feed_nil,drive_nil,zero_mul,sub_self,List.length_nil,Nat.cast_zero]
    exact .scalar (by simp)
  | append_singleton w b ih =>
    simp only [List.length_append,List.length_singleton] at hw ⊢
    have hu : w.length ≤ n := by omega
    have hh := Shape.error (f := f) hq (show 0 ≤ K*(↑n+1)^r by positivity)
      (fun j _ hl => (hs j).translate hl) hu
    convert (ih hu).mix hh (α := z) (β := e b)
      (K := ↑(w.length+1)*(B*n*(K*(↑n+1)^r))) (by
        rw [Nat.cast_succ,add_mul,one_mul]
        apply add_le_add (mul_le_of_le_one_left (by positivity) hz.unit)
        rw [← mul_assoc]
        gcongr; exact he b) using 1
    funext x
    rw [feed_snoc,drive_snoc]
    ring

lemma block_error (hC : Regular C H n) (hz : Near ε z) (hq : Near ε q)
    (hs : ∀ b : Sym, Shape ε r K (fun x => f (x++[b])-q*f x))
    (hB : 0 ≤ B) (he : ∀ b, ‖e b‖ ≤ B)
    (heq : ∀ b, cm (C b) (drive z q e) = u₀ b) (b : Sym) :
    Shape ε r (B*(↑n+1)^(r+2)*K)
      (fun x => responseTo C z (fun j y => e j*f y) b x-u₀ b*f x) := by
  have hK := (hs 0).nonneg
  have hu (w : Bits) (hw : 0 < (C b).mass w) :
      Shape ε r (B*(↑n+1)^(r+2)*K)
        (fun x => feed z (fun j y => e j*f y) x w-drive z q e w*f x) := by
    have hl := hC.finite b w hw
    refine (Shape.residual hz hq hs hB he hl).increase ?_
    rw [pow_add,show B*((↑n+1)^r*(↑n+1)^2)*K =
      (↑n+1)*(B*(↑n+1)*(K*(↑n+1)^r)) by ring]
    have hl' : (w.length:ℝ) ≤ ↑n+1 := by exact (Nat.cast_le.mpr hl).trans (by simp)
    gcongr
    simp
  simpa only [cm_sub,cm_mul',heq,responseTo] using
    Shape.mean (P := C b)
      (U := fun w x => feed z (fun j y => e j*f y) x w-drive z q e w*f x) hu

end

end TruthMines.Results.SyncTrace
