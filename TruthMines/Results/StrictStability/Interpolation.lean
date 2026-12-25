module

public import TruthMines.Results.StrictStability.ScalarDescent
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
Sample both sides of the series. A generalized inverse of the finite
matrix of samples splices two translated matrices. This gives bounds in
both directions with only fixed finite changes of coordinates.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

open Matrix

variable {U V : Type} [Fintype U] [Fintype V]

theorem inner_inverse (M : Matrix U V ℚ) :
    ∃ G : Matrix V U ℚ, M * G * M = M := by
  classical
  let f := M.toLin'
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨a,ha⟩ := g.exists_extend
  refine ⟨Matrix.toLin'.symm a,?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul,LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  change f (a (f x)) = f x
  have he : a (f x) = g (f.rangeRestrict x) :=
    DFunLike.congr_fun ha (f.rangeRestrict x)
  rw [he]
  exact congrArg Subtype.val (DFunLike.congr_fun hg (f.rangeRestrict x))

variable {r : Word → ℚ}

structure Interpolator (r : Word → ℚ) (U V : Type) [Fintype U] [Fintype V] where
  rows : Samples (fun u v => r (u++v)) U
  cols : Samples (fun v u => r (u++v)) V

namespace Interpolator

def slice (P : Interpolator r U V) (w : Word) : Matrix U V ℚ :=
  Matrix.of fun i j => r (P.rows.word i ++ w ++ P.cols.word j)

variable (P : Interpolator r U V)

theorem at_zero (w : Word) : P.slice w P.rows.zero P.cols.zero = r w := by
  simp [slice,P.rows.empty,P.cols.empty]

theorem row_mul (u : Word) : ∃ A : Matrix U U ℚ, ∀ v, P.slice (u++v) = A * P.slice v := by
  choose c hc using fun i => P.rows.expand (P.rows.word i ++ u)
  refine ⟨Matrix.of c,fun v => ?_⟩
  ext i j
  simpa only [slice,Matrix.of_apply,Matrix.mul_apply,List.append_assoc] using
    hc i (v++P.cols.word j)

theorem col_mul (v : Word) : ∃ D : Matrix V V ℚ, ∀ u, P.slice (u++v) = P.slice u * D := by
  choose c hc using fun j => P.cols.expand (v ++ P.cols.word j)
  refine ⟨Matrix.of (fun i j => c j i),fun u => ?_⟩
  ext i j
  simpa only [slice,Matrix.of_apply,Matrix.mul_apply,List.append_assoc,mul_comm] using
    hc j (P.rows.word i ++ u)

theorem splice {G : Matrix V U ℚ} (hg : P.slice [] * G * P.slice [] = P.slice [])
    (u v : Word) : P.slice (u++v) = P.slice u * G * P.slice v := by
  obtain ⟨A,hA⟩ := P.row_mul u
  obtain ⟨D,hD⟩ := P.col_mul v
  have ha := hA []
  have hd := hD []
  rw [List.append_nil] at ha
  rw [List.nil_append] at hd
  calc
    _ = A * (P.slice [] * D) := by rw [hA,hd]
    _ = A * ((P.slice [] * G * P.slice []) * D) := by rw [hg]
    _ = _ := by rw [ha,hd]; simp only [Matrix.mul_assoc]

def letters (G : Matrix V U ℚ) (a : Bool) : Matrix U U ℚ := P.slice [a] * G

theorem product [DecidableEq U] {G : Matrix V U ℚ}
    (hg : P.slice [] * G * P.slice [] = P.slice []) (w : Word) (hw : w ≠ []) :
    wordProd (P.letters G) w = P.slice w * G := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    rw [wordProd_cons,letters]
    by_cases he : w = []
    · rw [he,wordProd_nil,mul_one]
    rw [ih he,show a::w = [a]++w from rfl,P.splice hg [a] w]
    simp only [Matrix.mul_assoc]

theorem reconstruct [DecidableEq U] {G : Matrix V U ℚ}
    (hg : P.slice [] * G * P.slice [] = P.slice []) (w : Word) :
    wordProd (P.letters G) w * P.slice [] = P.slice w := by
  by_cases hw : w = []
  · rw [hw,wordProd_nil,Matrix.one_mul]
  rw [P.product hg w hw,←P.splice hg,List.append_nil]

end Interpolator

theorem finite_representation (r : Word → ℚ)
    (h : FiniteKernel (fun u v => (r (u++v):ℂ))) :
    ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V),
      Nonempty (Interpolator r U V) := by
  obtain ⟨U,hU,⟨rows⟩⟩ := samples_exist (fun u v => r (u++v)) h
  obtain ⟨V,hV,⟨cols⟩⟩ := samples_exist (fun v u => r (u++v)) h.flip
  exact ⟨U,V,hU,hV,⟨rows,cols⟩⟩

end TruthMines.Results.StrictStability
