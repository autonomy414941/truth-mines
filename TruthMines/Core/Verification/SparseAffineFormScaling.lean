module

public import TruthMines.Core.Verification.SparseAffineForm
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact denominator clearing for sparse affine forms

The evaluator over real variables is unchanged after integer scaling,
when all denominators divide the chosen integer scale. No rounding
or floating-point assumption enters these certificate proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Verification.SparseAffineFormScaling

open TruthMines.Core.Verification
variable {d : Nat}

def scaleRatExact (S : Int) (q : ℚ) : Option Int :=
  let d : Int := (q.den : Int)
  if S % d == 0 then some (q.num * (S / d)) else none

lemma scaleRatExact_sound {S : Int} {q : ℚ} {m : Int}
    (h : scaleRatExact S q = some m) :
    (m : ℝ) = (S : ℝ) * (q : ℝ) := by
  unfold scaleRatExact at h
  dsimp only at h
  split_ifs at h with hmod
  · simp only [Option.some.injEq] at h
    rw [beq_iff_eq] at hmod
    have hd_pos : (0 : ℝ) < ((q.den : Nat) : ℝ) := by exact_mod_cast q.pos
    have hdiv : (q.den : Int) * (S / (q.den : Int)) = S := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod)
    have hdiv_r : ((q.den : Nat) : ℝ) * ((S / (q.den : Int) : Int) : ℝ) = (S : ℝ) := by
      exact_mod_cast hdiv
    have hq : (q : ℝ) = (q.num : ℝ) / ((q.den : Nat) : ℝ) := Rat.cast_def q
    rw [← h, hq]
    push_cast
    field_simp [hd_pos.ne']
    calc
      (q.num : ℝ) * ((S / (q.den : Int) : Int) : ℝ) * ((q.den : Nat) : ℝ)
          = (q.num : ℝ) * (((q.den : Nat) : ℝ) * ((S / (q.den : Int) : Int) : ℝ)) := by ring
      _ = (q.num : ℝ) * (S : ℝ) := by rw [hdiv_r]

def scaleTermsExact (S : Int) : List (Fin d × ℚ) → Option (List (Fin d × Int))
  | [] => some []
  | (k, q) :: rest =>
    match scaleRatExact S q, scaleTermsExact S rest with
    | some m, some rest' => some ((k, m) :: rest')
    | _, _ => none

def scaleFormExact (S : Int) (f : SparseAffineForm d ℚ) : Option (SparseAffineForm d Int) :=
  match scaleRatExact S f.const, scaleTermsExact S f.terms with
  | some c, some ts => some ⟨c, ts⟩
  | _, _ => none

lemma scaleFormExact_sound {S : Int} {f : SparseAffineForm d ℚ} {fi : SparseAffineForm d Int}
    (h : scaleFormExact S f = some fi) (v : Fin d → ℝ) :
    (fi.map (Int.cast : Int → ℝ)).eval v =
      (S : ℝ) * (f.map (Rat.cast : ℚ → ℝ)).eval v := by
  unfold scaleFormExact at h
  cases hc : scaleRatExact S f.const with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h
    cases hts : scaleTermsExact S f.terms with
    | none => rw [hts] at h; cases h
    | some ts =>
      rw [hts] at h
      simp only [Option.some.injEq] at h
      subst h
      rw [SparseAffineForm.eval_map_ratCast]
      unfold SparseAffineForm.map SparseAffineForm.eval
      dsimp only
      rw [scaleRatExact_sound hc]
      have hfold :
          ∀ (l : List (Fin d × ℚ)) (li : List (Fin d × Int)),
            scaleTermsExact S l = some li →
            (li.map (fun p => (p.1, (p.2 : ℝ)))).foldr (fun p acc => p.2 * v p.1 + acc) 0 =
              (S : ℝ) * l.foldr (fun p acc => (p.2 : ℝ) * v p.1 + acc) 0 := by
        intro l
        induction l with
        | nil =>
          intro li hli
          simp only [scaleTermsExact, Option.some.injEq] at hli
          subst hli; simp
        | cons hd tl ih =>
          intro li hli
          rcases hd with ⟨k, q⟩
          unfold scaleTermsExact at hli
          cases hq : scaleRatExact S q with
          | none => rw [hq] at hli; cases hli
          | some mq =>
            rw [hq] at hli
            cases htl : scaleTermsExact S tl with
            | none => rw [htl] at hli; cases hli
            | some tli =>
              rw [htl] at hli
              simp only [Option.some.injEq] at hli
              subst hli
              simp only [List.map_cons, List.foldr_cons]
              rw [ih tli htl, scaleRatExact_sound hq]
              ring
      rw [hfold f.terms ts hts]
      ring

def scaleFormListExact (S : Int) : List (SparseAffineForm d ℚ) → Option (List (SparseAffineForm d Int))
  | [] => some []
  | f :: fs =>
    match scaleFormExact S f, scaleFormListExact S fs with
    | some fi, some fsi => some (fi :: fsi)
    | _, _ => none
lemma scaleFormListExact_length {S : Int} :
    ∀ (fs : List (SparseAffineForm d ℚ)) (fsi : List (SparseAffineForm d Int)),
      scaleFormListExact S fs = some fsi → fsi.length = fs.length
  | [], fsi, h => by simp only [scaleFormListExact, Option.some.injEq] at h; subst h; rfl
  | f :: fs, fsi, h => by
    unfold scaleFormListExact at h
    cases hf : scaleFormExact S f with
    | none => rw [hf] at h; cases h
    | some fi =>
      rw [hf] at h
      cases hfs : scaleFormListExact S fs with
      | none => rw [hfs] at h; cases h
      | some rest =>
        rw [hfs] at h
        simp only [Option.some.injEq] at h
        subst h
        simp [scaleFormListExact_length fs rest hfs]
lemma scaleFormListExact_getD_sound {S : Int} :
    ∀ (fs : List (SparseAffineForm d ℚ)) (fsi : List (SparseAffineForm d Int)) (i : Nat) (v : Fin d → ℝ),
      scaleFormListExact S fs = some fsi → i < fs.length →
      ((fsi.getD i SparseAffineForm.zero).map (Int.cast : Int → ℝ)).eval v =
        (S : ℝ) * ((fs.getD i SparseAffineForm.zero).map (Rat.cast : ℚ → ℝ)).eval v
  | [], _, _, _, _, hi => by cases hi
  | f :: fs, fsi, i, v, h, hi => by
    unfold scaleFormListExact at h
    cases hf : scaleFormExact S f with
    | none => rw [hf] at h; cases h
    | some fi =>
      rw [hf] at h
      cases hfs : scaleFormListExact S fs with
      | none => rw [hfs] at h; cases h
      | some rest =>
        rw [hfs] at h
        simp only [Option.some.injEq] at h
        subst h
        cases i with
        | zero => exact scaleFormExact_sound hf v
        | succ k =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
          exact scaleFormListExact_getD_sound fs rest k v hfs hi

end TruthMines.Core.Verification.SparseAffineFormScaling
