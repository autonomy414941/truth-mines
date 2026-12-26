module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Simultaneous nonvanishing of finitely many polynomial tests.
We will use one test at each vertex. -/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.MycielskiHaemers

open MvPolynomial

variable {K : Type*} [Field K] {σ A B C : Type}

def Regular (f : (σ → K) → K) : Prop :=
  ∃ p : MvPolynomial σ K, ∀ z, eval z p = f z

theorem regular_const (c : K) : Regular (fun _ : σ → K => c) :=
  ⟨MvPolynomial.C c, fun _ => eval_C _⟩

theorem regular_var (i : σ) : Regular (fun z : σ → K => z i) :=
  ⟨X i, fun _ => eval_X _⟩

theorem Regular.mul {f g : (σ → K) → K} (hf : Regular f) (hg : Regular g) :
    Regular (fun z => f z * g z) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p*q, fun z => by rw [map_mul, hp, hq]⟩

def RegularM (F : (σ → K) → Matrix A B K) : Prop :=
  ∀ i j, Regular fun z => F z i j

theorem regular_matrix (M : Matrix A B K) : RegularM (fun _ : σ → K => M) :=
  fun _ _ => regular_const _

theorem RegularM.lift {F : (σ → K) → Matrix A B K} (h : RegularM F) :
    ∃ P : Matrix A B (MvPolynomial σ K), ∀ z, P.map (eval z) = F z := by
  unfold RegularM Regular at h
  choose p hp using h
  exact ⟨Matrix.of p, fun z => Matrix.ext fun i j => hp i j z⟩

theorem RegularM.mul [Fintype B] {F : (σ → K) → Matrix A B K}
    {H : (σ → K) → Matrix B C K} (hf : RegularM F) (hh : RegularM H) :
    RegularM fun z => F z * H z := by
  obtain ⟨P, hp⟩ := hf.lift
  obtain ⟨Q, hq⟩ := hh.lift
  intro i j
  refine ⟨(P*Q) i j, fun z => ?_⟩
  change ((P*Q).map (eval z)) i j = _
  rw [Matrix.map_mul, hp, hq]

variable [Fintype A] [DecidableEq A] {F : (σ → K) → Matrix A A K}

theorem RegularM.adj (h : RegularM F) : RegularM fun z => (F z).adjugate := by
  obtain ⟨P, hp⟩ := h.lift
  intro i j
  refine ⟨P.adjugate i j, fun z => ?_⟩
  change ((eval z).mapMatrix P.adjugate) i j = _
  rw [RingHom.map_adjugate, RingHom.mapMatrix_apply, hp]

theorem RegularM.det (h : RegularM F) : Regular fun z => (F z).det := by
  obtain ⟨P, hp⟩ := h.lift
  exact ⟨P.det, fun z => by rw [RingHom.map_det, RingHom.mapMatrix_apply, hp]⟩

theorem simultaneous [Infinite K] {V : Type} [Fintype V] (f : V → (σ → K) → K)
    (h : ∀ v, Regular (f v)) (good : ∀ v, ∃ z, f v z ≠ 0) :
    ∃ z, ∀ v, f v z ≠ 0 := by
  unfold Regular at h
  choose p hp using h
  have hn : ∏ v, p v ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun v _ e => ?_
    obtain ⟨z, hz⟩ := good v
    exact hz (by rw [← hp, e, map_zero])
  by_contra! hbad
  apply hn
  apply MvPolynomial.funext
  intro z
  obtain ⟨v, hv⟩ := hbad z
  rw [map_prod, map_zero]
  exact prod_eq_zero (mem_univ v) (by rw [hp, hv])

end TruthMines.Results.MycielskiHaemers
