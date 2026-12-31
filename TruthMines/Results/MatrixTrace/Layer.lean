module

public import TruthMines.Results.MatrixTrace.Model
public import TruthMines.Results.AverageTrace.Product

/-!
# Triangular states with column statistics as coefficients

The row direction sees a function of one common mask as its coefficient.
When products are formed, the column ranks add. Taking the column inverse
at a fixed mask will turn these coefficients into bounded scalars.
-/

@[expose] public section

namespace TruthMines.Results.MatrixTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

abbrev Mask (n : ℕ) := {I : List ℕ // I.length ≤ n}
abbrev Surface (ι κ : Type) := List ι → κ → ℂ

/-- Admissible functions of the common mask, indexed by aperture and
degree. A coefficient can itself be a recurrence on further axes. -/
structure Grades (κ : Type) where
  valid : ℝ → ℕ → (κ → ℂ) → Prop
  scalar {ε : ℝ} {D : ℕ} {z : ℂ} : ‖z‖ ≤ 1 → valid ε D (fun _ => z)
  widen {ε : ℝ} {D T : ℕ} {f : κ → ℂ} : valid ε D f → 0 ≤ ε → D ≤ T → valid ε T f
  reflect {ε : ℝ} {D : ℕ} {f : κ → ℂ} : valid ε D f → valid ε D (fun i => conj (f i))
  mul {ε : ℝ} {D T : ℕ} {f g : κ → ℂ} :
    valid ε D f → valid ε T g → 0 ≤ ε → valid ε (D+T) (fun i => f i*g i)

def singles (n : ℕ) : Grades (Mask n) where
  valid ε D f := ∃ u : List ℕ → ℂ, State 0 ε D u ∧ f = fun I => u I.val
  scalar h := ⟨_,.scalar h,rfl⟩
  widen := by
    rintro ε D T f ⟨u,hu,rfl⟩ he hd
    exact ⟨_,hu.weaken le_rfl le_rfl he hd,rfl⟩
  reflect := by
    rintro ε D f ⟨u,hu,rfl⟩
    exact ⟨_,hu.conjugate,rfl⟩
  mul := by
    rintro ε D T f g ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ he
    exact ⟨_,hu.mul hv le_rfl he,rfl⟩

variable {ι κ : Type} {Γ : Grades κ}
variable {D T r R : ℕ} {δ ε : ℝ} {z α : ℂ} {u : κ → ℂ}

/-- A row recurrence of rank r allowing a column state of rank D in each
constant term. Both are evaluated with the same list of column indices. -/
inductive Layer (Γ : Grades κ) (δ ε : ℝ) (D : ℕ) : ℕ → Surface ι κ → Prop
  | coeff {r : ℕ} {u : κ → ℂ} (hu : Γ.valid ε D u) :
      Layer Γ δ ε D r (fun _ => u)
  | mix {r : ℕ} {A B : Surface ι κ} {α β : ℂ}
      (hA : Layer Γ δ ε D r A) (hB : Layer Γ δ ε D r B) (h : ‖α‖+‖β‖ ≤ 1) :
      Layer Γ δ ε D r (fun U I => α*A U I+β*B U I)
  | step {r : ℕ} {A : Surface ι κ} {z : ℂ}
      (hz : Disk 0 δ (r+1) z) (h0 : ∀ I, A [] I = 0)
      (hs : ∀ x : ι, Layer Γ δ ε D r (fun U I => (A (U++[x]) I - z*A U I)/4^r)) :
      Layer Γ δ ε D (r+1) A

namespace Layer

variable {A B C : Surface ι κ}

lemma scalar (h : ‖z‖ ≤ 1) : Layer Γ δ ε D r (fun _ : List ι => fun _ => z) :=
  .coeff (Γ.scalar h)

lemma scale (hA : Layer Γ δ ε D r A) (h : ‖α‖ ≤ 1) :
    Layer Γ δ ε D r (fun U I => α*A U I) := by
  simpa using hA.mix (scalar (z := 0) (by simp)) (α := α) (β := 0) (by simpa)

lemma widen (hA : Layer Γ δ ε D r A) (hδ : 0 ≤ δ) (he : 0 ≤ ε) (hd : D ≤ T)
    (hr : r ≤ R) : Layer Γ δ ε T R A := by
  induction hA generalizing R with
  | coeff hu => exact coeff (Γ.widen hu he hd)
  | mix _ _ h ihA ihB => exact mix (ihA hr) (ihB hr) h
  | @step r A z hz h0 _ ih =>
    obtain ⟨R,rfl⟩ : ∃ k, R = k+1 := ⟨R-1,by omega⟩
    refine step (hz.weaken le_rfl le_rfl hδ hr) h0 fun x => ?_
    have hh : ‖(4:ℂ)^r/4^R‖ ≤ 1 := by
      rw [norm_div,norm_pow,norm_pow,show ‖(4:ℂ)‖=4 by norm_num,div_le_one (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    convert (ih x (show r ≤ R by omega)).scale hh using 1
    funext U I
    field_simp

lemma reflect (hA : Layer Γ δ ε D r A) : Layer Γ δ ε D r (fun U I => conj (A U I)) := by
  induction hA with
  | coeff hu => exact coeff (Γ.reflect hu)
  | mix _ _ h ihA ihB =>
    simp only [map_add,map_mul]
    exact mix ihA ihB (by simpa)
  | step hz h0 _ ih =>
    refine step hz.conjugate (by simp [h0]) fun x => ?_
    simpa [map_ofNat] using ih x

lemma coeff_mul (hu : Γ.valid ε D u) (hA : Layer Γ δ ε T r A) (he : 0 ≤ ε) :
    Layer Γ δ ε (D+T) r (fun U I => u I*A U I) := by
  induction hA with
  | coeff hv => exact coeff (Γ.mul hu hv he)
  | @mix r A B α β _ _ h ihA ihB =>
    simp_rw [mul_add,mul_left_comm _ α,mul_left_comm _ β]
    exact mix ihA ihB h
  | step hz h0 _ ih =>
    refine step hz (by simp [h0]) fun x => ?_
    convert ih x using 1
    funext U I
    ring

end Layer

end

end TruthMines.Results.MatrixTrace
