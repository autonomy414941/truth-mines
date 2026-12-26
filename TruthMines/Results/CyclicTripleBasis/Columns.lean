module

public import TruthMines.Results.CyclicTripleBasis.Scale
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Two- and three-row decoders -/

@[expose] public section

open Finset Matrix

namespace TruthMines.Results.CyclicTripleBasis

structure Col where
  m : ℤ
  a : ℤ
  b : ℤ
  deriving DecidableEq

def pairMat (x y : Col) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![x.m, y.m; x.a, y.a]

def triMat (x y z : Col) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![x.m, y.m, z.m; x.a, y.a, z.a; x.b, y.b, z.b]

def First {ι : Type} [Fintype ι] [DecidableEq ι] [Zero ι] (M : Matrix ι ι ℤ) :=
  ∃ z, M *ᵥ z = Pi.single 0 (1 : ℤ)

lemma pair_det (x y : Col) : (pairMat x y).det = x.m * y.a - y.m * x.a := by
  rw [det_fin_two]
  rfl

lemma tri_det (x y z : Col) : (triMat x y z).det =
    x.m * y.a * z.b - x.m * z.a * y.b - y.m * x.a * z.b + y.m * z.a * x.b +
      z.m * x.a * y.b - z.m * y.a * x.b := by
  rw [det_fin_three]
  rfl

lemma pair_mul (x y : Col) (v : Fin 2 → ℤ) :
    pairMat x y *ᵥ v =
      ![x.m * v 0 + y.m * v 1, x.a * v 0 + y.a * v 1] := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, pairMat, Fin.sum_univ_two]

lemma tri_mul (x y z : Col) (v : Fin 3 → ℤ) :
    triMat x y z *ᵥ v =
      ![x.m * v 0 + y.m * v 1 + z.m * v 2, x.a * v 0 + y.a * v 1 + z.a * v 2,
        x.b * v 0 + y.b * v 1 + z.b * v 2] := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, triMat, Fin.sum_univ_three, add_assoc]

lemma First.shift {ι : Type} [Fintype ι] [DecidableEq ι] [Zero ι]
    {M : Matrix ι ι ℤ} (h : First M) {D : ℤ} (hd : M.det ∣ D) (u : ι → ℤ) :
    ∃ z, M *ᵥ z = Pi.single 0 (1 : ℤ) + D • u := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨d, rfl⟩ := hd
  refine ⟨z + M.adjugate *ᵥ (d • u), ?_⟩
  rw [mulVec_add, hz, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, mul_smul]

variable {C R : ℕ} (s : Scale C R)

def Fit {ι : Type} [Fintype ι] [DecidableEq ι] [Zero ι]
    (M : Matrix ι ι ℤ) (p : ℕ) : Prop :=
  M.det ≠ 0 ∧ complexity M ≤ C ∧
  (s.Row p ∨ (|(p : ℤ) - s.P| ≤ s.K ∧ First M))

lemma pair_decode (x y : Col) {p q : ℕ} (h : Fit s (pairMat x y) p) (hq : s.Row q)
    (u v : ℤ) (hu : |u| < s.N) (hv : |v| < s.N)
    (hm : (p : ℤ) ∣ x.m * u + y.m * v) (ha : (q : ℤ) ∣ x.a * u + y.a * v) :
    u = 0 ∧ v = 0 := by
  have H := s.decode (pairMat x y) h.1 h.2.1 ![p, q]
    (by intro j; fin_cases j; exact h.2.2; exact Or.inl hq)
    ![u, v] (by intro j; fin_cases j; exact hu; exact hv)
    (by rw [pair_mul]; intro j; fin_cases j; exact hm; exact ha)
  exact ⟨congrFun H 0, congrFun H 1⟩

lemma tri_decode (x y z : Col) {p q r : ℕ} (h : Fit s (triMat x y z) p)
    (hq : s.Row q) (hr : s.Row r)
    (u v w : ℤ) (hu : |u| < s.N) (hv : |v| < s.N) (hw : |w| < s.N)
    (hm : (p : ℤ) ∣ x.m * u + y.m * v + z.m * w)
    (ha : (q : ℤ) ∣ x.a * u + y.a * v + z.a * w)
    (hb : (r : ℤ) ∣ x.b * u + y.b * v + z.b * w) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have H := s.decode (triMat x y z) h.1 h.2.1 ![p, q, r]
    (by intro j; fin_cases j; exact h.2.2; exact Or.inl hq; exact Or.inl hr)
    ![u, v, w] (by intro j; fin_cases j; exact hu; exact hv; exact hw)
    (by rw [tri_mul]; intro j; fin_cases j; exact hm; exact ha; exact hb)
  exact ⟨congrFun H 0, congrFun H 1, congrFun H 2⟩

end TruthMines.Results.CyclicTripleBasis
