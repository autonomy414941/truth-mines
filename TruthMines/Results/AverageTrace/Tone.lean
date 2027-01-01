module

public import TruthMines.Results.AverageTrace.PhaseTest

/-!
# Short products of localized Fourier values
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

/-- A marked word statistic with a Fourier frequency. -/
structure Tone (σ : Type) where
  mark : MarkOn σ
  phase : ℂ

namespace Tone

def Valid (a δ : ℝ) (r : ℕ) (T : Tone σ) :=
  Live a δ r T.mark ∧ ‖T.phase‖ = 1 ∧ ‖1-T.phase‖ ≤ 32*a

def flip (T : Tone σ) : Tone σ := ⟨reflected T.mark,conj T.phase⟩

lemma Valid.flip {T : Tone σ} (h : Valid a δ r T) : Valid a δ r T.flip :=
  ⟨h.1.reflected,by simpa only [Tone.flip,Complex.norm_conj] using h.2.1,
    by simpa only [Tone.flip,freq_conj] using h.2.2⟩

def term (T : Tone σ) (W : ℕ → ℝ) (x : List σ) (i : ℕ) :=
  T.phase^i*((W i:ℂ)*readAt T.mark x i)

def value (T : Tone σ) (W : ℕ → ℝ) (x : List σ) (j : ℕ) :=
  ∑ i ∈ range j, T.term W x i

omit [Marks σ] in
lemma flip_value (T : Tone σ) (W : ℕ → ℝ) (x : List σ) (j : ℕ) :
    T.flip.value W x j = conj (T.value W x j) := by
  simp only [value,term,flip,readAt,reflected,map_sum,map_mul,map_pow,Complex.conj_ofReal]

end Tone

def phaseProd (S : List (Tone σ)) := (S.map Tone.phase).prod

def values (W : ℕ → ℝ) (x : List σ) (j : ℕ) (S : List (Tone σ)) :=
  (S.map (fun T => T.value W x j)).prod

def Detect (W : ℕ → ℝ) (x y : List σ) (N : ℕ) (a b δ : ℝ) (r : ℕ) (L : ℝ) :=
  ∃ S : List (Tone σ), S.length ≤ 4 ∧ (∀ T ∈ S, Tone.Valid a δ r T) ∧ ‖1-phaseProd S‖ ≤ b ∧
    exp (-(200*L)) < ‖values W x N S - values W y N S‖

def visible (W : ℕ → ℝ) (x y : List σ) (N : ℕ) (P : MarkOn σ) (a L : ℝ) (z : ℂ) :=
  ‖z‖ = 1 ∧ ‖1-z‖ ≤ 32*a ∧ exp (-L) ≤
    ‖(Tone.mk P z).value W x N - (Tone.mk P z).value W y N‖

lemma visible_valid (hp : Live a δ r P) (hz : visible W x y N P a L z) :
    Tone.Valid a δ r ⟨P,z⟩ := ⟨hp,hz.1,hz.2.1⟩

lemma no_detection (h : ¬ Detect W x y N a b δ r L) (hp : Live a δ r P) (hb : 0 ≤ b) :
    Tiny (visible W x y N P a L) (fun z => (Tone.mk P z).value W x N)
      (fun z => (Tone.mk P z).value W y N) b L := by
  constructor
  · intro z w hz hw hzw
    by_contra! hh
    apply h
    refine ⟨[⟨P,z⟩,(Tone.mk P w).flip],by simp,?_,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      exact ⟨visible_valid hp hz,(visible_valid hp hw).flip⟩
    · simpa [phaseProd,Tone.flip,unit_dist hw.1,norm_sub_rev w z]
    simpa [values,Tone.flip_value] using hh
  · intro z w v hz hw hv he
    by_contra! hh
    apply h
    refine ⟨[⟨P,z⟩,⟨P,w⟩,(Tone.mk P v).flip],by simp,?_,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      exact ⟨visible_valid hp hz,visible_valid hp hw,(visible_valid hp hv).flip⟩
    · simpa [phaseProd,Tone.flip,← mul_assoc,he,mul_conj_unit hv.1]
    simpa [values,Tone.flip_value,← mul_assoc] using hh
  intro z w v q hz hw hv hq he
  by_contra! hh
  apply h
  refine ⟨[⟨P,z⟩,(Tone.mk P w).flip,(Tone.mk P v).flip,⟨P,q⟩],by simp,?_,?_,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨visible_valid hp hz,(visible_valid hp hw).flip,(visible_valid hp hv).flip,
      visible_valid hp hq⟩
  · simp only [phaseProd,Tone.flip,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [show z*(conj w*(conj v*q)) = z*q*conj (w*v) by rw [map_mul]; ring,
      he,mul_conj_unit (by rw [norm_mul,hw.1,hv.1,one_mul])]
    simpa
  simpa [values,Tone.flip_value,← mul_assoc] using hh

end

end TruthMines.Results.AverageTrace
