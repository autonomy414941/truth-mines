/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.TaylorPolynomial
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Algebra.Ring.Parity

/-! # Even Taylor polynomials under genuine radial substitution

A homogeneous multilinear expression invariant under reflection of the
first real coordinate remains a polynomial of the same total degree when
that coordinate is replaced by the Euclidean norm of a vector. Only even
powers of the new length survive. Parameters are retained in the remaining
coordinates.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set
open scoped ContDiff BigOperators

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The genuine radial extension in one distinguished variable, retaining
all other coordinates as parameters. -/
def radialExtend (f : ℝ × P → ℝ) (z : X × P) : ℝ := f (‖z.1‖,z.2)

private theorem normSq_degree : JetDegreeLE 2 (fun z : X × P => ‖z.1‖^2) := by
  let b := stdOrthonormalBasis ℝ X
  have he : (fun z : X × P => ‖z.1‖^2) =
      (fun z : X × P => ∑ i, ((innerSL ℝ (b i)) z.1)^2) := by
    funext z
    rw [← b.sum_sq_norm_inner_right]
    apply Finset.sum_congr rfl
    intro i _
    simp only [innerSL_apply_apply, Real.norm_eq_abs, sq_abs]
  rw [he]
  apply JetDegreeLE.sum
  intro i _
  let L : X × P →L[ℝ] ℝ := (innerSL ℝ (b i)).comp (ContinuousLinearMap.fst ℝ X P)
  exact (JetDegreeLE.linear L).pow 2

variable {n : ℕ}

/-- Reflection of the first coordinate in every multilinear argument
leaves the coefficient unchanged. -/
def ReflectInvariant (M : (ℝ × P) [×n]→L[ℝ] ℝ) : Prop :=
  ∀ v : Fin n → ℝ × P, M (fun i => (-(v i).1,(v i).2)) = M v

omit [FiniteDimensional ℝ X] in
private theorem complementTerm_degree (M : (ℝ × P) [×n]→L[ℝ] ℝ) (s : Finset (Fin n)) :
    JetDegreeLE (n-s.card) (fun z : X × P => M (s.piecewise
      (fun _ => (1,0)) (fun _ => (0,z.2)))) := by
  classical
  let S : Set (Fin n) := {i | i ∉ s}
  let L := M.iteratedFDerivComponent (Equiv.refl S) (fun _ => ((1:ℝ),(0:P)))
  let A : X × P →L[ℝ] (∀ i : S, (∀ j : Fin n, ℝ × P)) :=
    ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.pi (fun _ =>
      (ContinuousLinearMap.inr ℝ ℝ P).comp (ContinuousLinearMap.snd ℝ X P)))
  have he : (fun z : X × P => L (A z)) =
      (fun z : X × P => M (s.piecewise (fun _ => (1,0)) (fun _ => (0,z.2)))) := by
    funext z
    rw [show L (A z) = M.iteratedFDerivComponent (Equiv.refl S) (fun _ => ((1:ℝ),(0:P))) (A z) from rfl,
      ContinuousMultilinearMap.iteratedFDerivComponent_apply]
    congr 1
    funext j
    by_cases hj : j ∈ s
    · simp [S,hj,Finset.piecewise]
    · simp [S,hj,Finset.piecewise,A]
  rw [← he]
  have hc : Fintype.card S = n-s.card := by
    change Fintype.card {i : Fin n // i ∉ s} = _
    rw [Fintype.card_subtype_compl]
    simp
  exact hc ▸ JetDegreeLE.multilinear_comp L A

private theorem complementTerm_zero_of_odd (M : (ℝ × P) [×n]→L[ℝ] ℝ) (hM : ReflectInvariant M)
    (s : Finset (Fin n)) (hs : Odd s.card) (z : P) :
    M (s.piecewise (fun _ => (1,0)) (fun _ => (0,z))) = 0 := by
  classical
  let v := s.piecewise (fun _ => ((1:ℝ),(0:P))) (fun _ => ((0:ℝ),z))
  have he : (fun i => (-(v i).1,(v i).2)) =
      s.piecewise (fun i => (-1:ℝ) • v i) v := by
    funext i
    by_cases hi : i ∈ s <;> simp [v, Finset.piecewise, hi]
  have h := hM v
  rw [he, M.map_piecewise_smul, Finset.prod_const, hs.neg_one_pow, neg_one_smul] at h
  change -M v = M v at h
  change M v = 0
  linarith

private theorem radialPiece_degree (M : (ℝ × P) [×n]→L[ℝ] ℝ) (hM : ReflectInvariant M)
    (s : Finset (Fin n)) :
    JetDegreeLE n (fun z : X × P => M (s.piecewise
      (fun _ => (‖z.1‖,0)) (fun _ => (0,z.2)))) := by
  classical
  have he : (fun z : X × P => M (s.piecewise (fun _ => (‖z.1‖,0)) (fun _ => (0,z.2)))) =
      (fun z : X × P => ‖z.1‖^s.card * M (s.piecewise (fun _ => (1,0)) (fun _ => (0,z.2)))) := by
    funext z
    let v := s.piecewise (fun _ => ((1:ℝ),(0:P))) (fun _ => ((0:ℝ),z.2))
    have hv : s.piecewise (fun _ => (‖z.1‖,(0:P))) (fun _ => (0,z.2)) =
        s.piecewise (fun i => ‖z.1‖ • v i) v := by
      funext i
      by_cases hi : i ∈ s <;> simp [v, Finset.piecewise, hi]
    rw [hv, M.map_piecewise_smul, Finset.prod_const, smul_eq_mul]
  rw [he]
  rcases Nat.even_or_odd s.card with heven | hodd
  · obtain ⟨k,hk⟩ := heven
    have hk' : s.card = 2*k := by omega
    have hdeg : JetDegreeLE (s.card) (fun z : X × P => ‖z.1‖^s.card) := by
      rw [hk']
      simpa only [pow_mul] using (normSq_degree (X := X) (P := P)).pow k
    have h := hdeg.mul (complementTerm_degree (X := X) M s)
    have hc : s.card ≤ n := by simpa using s.card_le_univ
    simpa only [Nat.add_sub_of_le hc] using h
  · have hz : (fun z : X × P => ‖z.1‖^s.card *
      M (s.piecewise (fun _ => (1,0)) (fun _ => (0,z.2)))) = fun _ => 0 := by
      funext z
      rw [complementTerm_zero_of_odd M hM s hodd, mul_zero]
    rw [hz]
    exact (JetDegreeLE.const (0:ℝ)).mono (Nat.zero_le n)

/-- Reflection-invariant homogeneous polynomials retain their degree
under the literal radial substitution. -/
theorem radial_diagonal_degree (M : (ℝ × P) [×n]→L[ℝ] ℝ) (hM : ReflectInvariant M) :
    JetDegreeLE n (fun z : X × P => M (fun _ => (‖z.1‖,z.2))) := by
  classical
  have he : (fun z : X × P => M (fun _ => (‖z.1‖,z.2))) =
      (fun z : X × P => ∑ s : Finset (Fin n), M (s.piecewise
        (fun _ => (‖z.1‖,0)) (fun _ => (0,z.2)))) := by
    funext z
    have h := M.map_add_univ (fun _ => (‖z.1‖,(0:P))) (fun _ => ((0:ℝ),z.2))
    rw [show ((fun _ : Fin n => (‖z.1‖,(0:P))) + fun _ => ((0:ℝ),z.2)) =
      fun _ => (‖z.1‖,z.2) by funext l; simp [Pi.add_apply,Prod.mk_add_mk]] at h
    exact h
  rw [he]
  exact JetDegreeLE.sum Finset.univ (fun s _ => radialPiece_degree M hM s)

/-- An even function has reflection-invariant derivative coefficients at
each point of the axis. -/
theorem iteratedFDeriv_reflectInvariant {f : ℝ × P → ℝ} {m : ℕ} (hf : ContDiff ℝ m f)
    (he : ∀ z : ℝ × P, f (-z.1,z.2) = f z) (hn : n ≤ m) (w : P) :
    ReflectInvariant (iteratedFDeriv ℝ n f (0,w)) := by
  let R : (ℝ × P) →L[ℝ] ℝ × P :=
    (-ContinuousLinearMap.fst ℝ ℝ P).prod (ContinuousLinearMap.snd ℝ ℝ P)
  have hfun : (fun z => f (R z)) = f := funext fun z => he z
  have h := R.iteratedFDeriv_comp_right hf ((0:ℝ),w) (by exact_mod_cast hn)
  rw [show f ∘ R = f from hfun, show R ((0:ℝ),w) = (0,w) by simp [R]] at h
  intro v
  exact (congrFun (congrArg DFunLike.coe h) v).symm

/-- The actual angular Taylor polynomial at an axis point becomes a
smooth polynomial of the same degree after radial extension. -/
theorem radial_jetTaylor_degree {f : ℝ × P → ℝ} (d : ℕ) (hf : ContDiff ℝ d f)
    (he : ∀ z : ℝ × P, f (-z.1,z.2) = f z) (w : P) :
    JetDegreeLE d (radialExtend (jetTaylor f (0,w) d) : X × P → ℝ) := by
  have hfun : (radialExtend (jetTaylor f (0,w) d) : X × P → ℝ) =
      (fun z => ∑ n ∈ Finset.range (d+1), ((n.factorial:ℝ)⁻¹) •
        (iteratedFDeriv ℝ n f (0,w)) (fun _ => (‖z.1‖,z.2-w))) := by
    funext z
    simp [radialExtend, jetTaylor, taylorHomogeneous, Prod.mk_sub_mk]
  rw [hfun]
  apply JetDegreeLE.sum
  intro n hn
  have hn' : n ≤ d := by simpa using hn
  have h := radial_diagonal_degree (X := X) (iteratedFDeriv ℝ n f (0,w))
    (iteratedFDeriv_reflectInvariant hf he hn' w)
  have h' := h.affine (ContinuousLinearMap.id ℝ (X × P)) ((0:X),-w)
  have h'' : JetDegreeLE n
      (fun z : X × P => iteratedFDeriv ℝ n f (0,w) (fun _ => (‖z.1‖,z.2-w))) := by
    simpa [sub_eq_add_neg] using h'
  exact (h''.smul _).mono hn'

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
