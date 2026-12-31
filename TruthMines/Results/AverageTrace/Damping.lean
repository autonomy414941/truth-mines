module

public import TruthMines.Results.AverageTrace.Latest

/-!
# Moving each earlier letter to a damped history
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {σ : Type} [Inhabited σ] [Marks σ]
variable {x y w : List σ} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : List σ → ℂ} {α β γ : ℂ}
variable {P Q : MarkOn σ}
variable {W : ℕ → ℝ}
variable {S U : List (Tone σ)} {T : Tone σ}
variable {G : List (Gate σ)} {g₀ : Gate σ}

abbrev Curve (σ : Type) := List σ → Row

def frame (t : ℝ) (d j : ℕ) := (exp (t*((j:ℝ)-d)):ℂ)
def tilt (W : ℕ → ℝ) (t : ℝ) (d : ℕ) : Row := fun i => frame t d i*W i

lemma frame_step (t : ℝ) (d : ℕ) (h : i ≤ j) :
    frame t d i*(exp t:ℂ)^(j-i) = frame t d j := by
  unfold frame
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,← exp_nat_mul,← exp_add,Nat.cast_sub h]
  ring_nf

lemma frame_offset (t : ℝ) (d i : ℕ) : frame t d (d+i) = (exp t:ℂ)^i := by
  simpa [frame] using (frame_step t d (show d ≤ d+i by omega)).symm

lemma frame_cancel (b : ℝ) (d j n : ℕ) :
    frame (-b) d j * frame ((↑n+1)*b) d j * (frame (-b) d j)^n = 1 := by
  unfold frame
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_mul,← exp_nat_mul,
    ← exp_add,← exp_add]
  ring_nf
  simp

/-- Damping from an earlier index to the latest one. -/
def history (b : ℝ) (g : Gate σ) (K : Row) : Curve σ := fun x j =>
  ∑ i ∈ range (g.len j), K i *
    (((exp (-b):ℂ)*conj g.tone.phase)^(j-i)*readAt g.tone.mark x i)

def histories (W : ℕ → ℝ) (b : ℝ) (d : ℕ) (G : List (Gate σ)) : Curve σ := fun x j =>
  (G.map (fun g => history b g (tilt W (-b) d) x j)).prod

def top (P : MarkOn σ) (K : Row) : Curve σ := fun x j => K j * readAt P x j

def landed (W : ℕ → ℝ) (b : ℝ) (d : ℕ) (T : Tone σ) (G : List (Gate σ)) : Curve σ := fun x j =>
  top T.mark (tilt W ((G.length+1:ℝ)*b) d) x j * histories W b d G x j

private lemma gate_phase (hz : ‖z‖ = 1) (hi : i ≤ j) :
    (conj z)^(j-i) = (conj z)^j*z^i := by
  conv_rhs => lhs; arg 2; rw [← Nat.sub_add_cancel hi]
  rw [pow_add,mul_assoc,← mul_pow,conj_mul_unit hz,one_pow,mul_one]

omit [Marks σ] in
lemma damp_history (W : ℕ → ℝ) (b : ℝ) (d j : ℕ) (x : List σ) (hg : ‖g₀.tone.phase‖ = 1) :
    history b g₀ (tilt W (-b) d) x j =
      frame (-b) d j * (conj g₀.tone.phase)^j * g₀.tone.value W x (g₀.len j) := by
  rw [history,Tone.value,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hh := (mem_range.mp hi).trans_le (g₀.bounds j).2
  have ht : i ≤ j := by omega
  rw [tilt,mul_pow,gate_phase hg ht,Tone.term,← frame_step (-b) d ht]
  ring

lemma damp_histories (W : ℕ → ℝ) (b : ℝ) (d j : ℕ) (x : List σ)
    (hg : ∀ g ∈ G, Tone.Valid a δ r g.tone) :
    histories W b d G x j =
      (frame (-b) d j)^G.length * (conj (phaseProd (G.map Gate.tone)))^j * gates W x j G := by
  induction G with
  | nil => simp [histories,phaseProd,gates]
  | cons g G ih =>
    rw [show histories W b d (g::G) x j =
        history b g (tilt W (-b) d) x j * histories W b d G x j from rfl,
      damp_history W b d j x (hg g (by simp)).2.1,ih (fun u hu => hg _ (by simp [hu]))]
    simp only [List.length_cons,pow_succ,List.map_cons,phaseProd,List.prod_cons,
      map_mul,mul_pow,gates]
    ring

end

end TruthMines.Results.AverageTrace
