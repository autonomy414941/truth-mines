module

public import TruthMines.Results.SyncTrace.LengthRoot

/-!
# The triangular response of an emitted block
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

def drive (z q : ℂ) (e : Sym → ℂ) (w : Bits) : ℂ :=
  List.reverseRec (motive := fun _ : Bits => ℂ) 0
    (fun u b v => z*v + q^u.length*e b) w

def feed (z : ℂ) (F : Sym → Signal) (y w : Bits) : ℂ :=
  List.reverseRec (motive := fun _ : Bits => ℂ) 0
    (fun u b v => z*v + F b (y++u)) w

@[simp] lemma drive_nil (z q : ℂ) (e : Sym → ℂ) : drive z q e [] = 0 := by simp [drive]

lemma drive_snoc (z q : ℂ) (e : Sym → ℂ) (w : Bits) (b : Sym) :
    drive z q e (w++[b]) = z * drive z q e w + q^w.length*e b := by simp [drive]

@[simp] lemma feed_nil (z : ℂ) (F : Sym → Signal) (y : Bits) : feed z F y [] = 0 := by
  simp [feed]

lemma feed_snoc (z : ℂ) (F : Sym → Signal) (y w : Bits) (b : Sym) :
    feed z F y (w++[b]) = z * feed z F y w + F b (y++w) := by simp [feed]

lemma feed_mix (z α β : ℂ) (F G : Sym → Signal) (y w : Bits) :
    feed z (fun b x => α*F b x + β*G b x) y w =
      α*feed z F y w + β*feed z G y w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    rw [feed_snoc,feed_snoc,feed_snoc,ih]
    ring

def basis (b c : Sym) : ℂ := if c = b then 1 else 0

lemma drive_linear (z q : ℂ) (e : Sym → ℂ) (w : Bits) :
    drive z q e w = drive z q (basis 0) w*e 0 + drive z q (basis 1) w*e 1 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    rw [drive_snoc,drive_snoc,drive_snoc,ih]
    fin_cases b <;> norm_num [basis] <;> ring

def coeff (C : Emission) (z q : ℂ) (b c : Sym) := cm (C b) (drive z q (basis c))

def responseTo (C : Emission) (z : ℂ) (F : Sym → Signal) (b : Sym) (y : Bits) :=
  cm (C b) (feed z F y)

lemma response_mix (C : Emission) (z α β : ℂ) (F G : Sym → Signal) (b : Sym) (y : Bits) :
    responseTo C z (fun j x => α*F j x + β*G j x) b y =
      α*responseTo C z F b y + β*responseTo C z G b y := by
  unfold responseTo
  have he := funext (feed_mix z α β F G y)
  rw [he,cm_add,cm_mul,cm_mul]

lemma drive_cm (C : Emission) (z q : ℂ) (e : Sym → ℂ) (b : Sym) :
    cm (C b) (drive z q e) = coeff C z q b 0*e 0 + coeff C z q b 1*e 1 := by
  rw [funext (drive_linear z q e),cm_add,cm_mul',cm_mul']
  rfl

lemma drive_bound (hz : Near ε z) (hq : Near ε q) (b : Sym) (w : Bits) :
    ‖drive z q (basis b) w‖ ≤ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w j ih =>
    rw [drive_snoc,List.length_append,List.length_singleton,Nat.cast_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hz.unit).trans ih) ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) (hq.power_le _)).trans ?_
    unfold basis
    split <;> simp

end

end TruthMines.Results.SyncTrace
