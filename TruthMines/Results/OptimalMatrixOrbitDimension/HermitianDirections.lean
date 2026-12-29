module

public import TruthMines.Results.OptimalMatrixOrbitDimension.BisectorEstimates
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Real orthogonal coordinates for the trace-free Hermitian model -/

@[expose] public section

open WithLp
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace TruthMines.Results.OptimalMatrixOrbitDimension

abbrev Upper (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def upperSigmaEquiv (n : ℕ) : Upper n ≃ (j : Fin n) × Fin j.val where
  toFun p := ⟨p.val.2,⟨p.val.1,p.property⟩⟩
  invFun p := ⟨(⟨p.2.val,p.2.isLt.trans p.1.isLt⟩,p.1),p.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_upper_twice (n : ℕ) : 2*Fintype.card (Upper n)=n*(n-1) := by
  rw [Fintype.card_congr (upperSigmaEquiv n),Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [mul_comm,Fin.sum_univ_eq_sum_range (fun i : ℕ => i)]
  exact Finset.sum_range_id_mul_two n

abbrev TraceAtom (n : ℕ) (J : Type*) := Fin n ⊕ (Upper (n+1) × J)

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {J : Type*} [Fintype J]

noncomputable def axis (i : Fin (n+1)) : RowSpace 𝕜 (n+1) := EuclideanSpace.single i 1

noncomputable def phaseAxis (ζ : 𝕜) (i : Fin (n+1)) : RowSpace 𝕜 (n+1) := ζ • axis i

noncomputable def posDirection (b : OrthonormalBasis J ℝ 𝕜) :
    TraceAtom n J → RowSpace 𝕜 (n+1) :=
  Sum.elim (fun i => axis i.castSucc) (fun ⟨p,j⟩ => bisector (axis p.val.1) (phaseAxis (b j) p.val.2))

noncomputable def negDirection (b : OrthonormalBasis J ℝ 𝕜) :
    TraceAtom n J → RowSpace 𝕜 (n+1) :=
  Sum.elim (fun _ => axis (Fin.last n)) (fun ⟨p,j⟩ => bisector (axis p.val.1) (-phaseAxis (b j) p.val.2))

theorem axis_norm (i : Fin (n+1)) : ‖axis (𝕜:=𝕜) i‖=1 := by simp [axis]

theorem phase_axis_orthogonal (b : OrthonormalBasis J ℝ 𝕜) (p : Upper (n+1)) (j : J) :
    ‖phaseAxis (b j) p.val.2‖=1 ∧ ⟪axis p.val.1,phaseAxis (b j) p.val.2⟫_𝕜=0 := by
  constructor
  · simp [phaseAxis,norm_smul,axis_norm,b.orthonormal.norm_eq_one]
  · simp [phaseAxis,axis,inner_smul_right,EuclideanSpace.inner_single_left,
      p.property.ne]

theorem trace_directions_unit (b : OrthonormalBasis J ℝ 𝕜) (a : TraceAtom n J) :
    ‖posDirection b a‖=1 ∧ ‖negDirection b a‖=1 := by
  cases a with
  | inl i => exact ⟨axis_norm _,axis_norm _⟩
  | inr q =>
    obtain ⟨p,j⟩ := q
    obtain ⟨hn,ho⟩ := phase_axis_orthogonal b p j
    obtain ⟨h1,h2,_⟩ := bisectors_orthonormal _ _ (axis_norm _) hn ho
    exact ⟨h1,h2⟩

theorem bisector_projectors_diff (x y : RowSpace 𝕜 n) :
    rowProjector (bisector x y)-rowProjector (bisector x (-y))=rowCross x y := by
  ext ij
  let d : 𝕜 := (((Real.sqrt 2)⁻¹:ℝ):𝕜)
  have hd : 2*d^2=1 := twice_half_sq
  simp only [rowProjector,bisector,rowCross,PiLp.toLp_apply,PiLp.smul_apply,PiLp.add_apply,
    PiLp.neg_apply,PiLp.sub_apply,smul_eq_mul,map_add,map_mul,map_neg,RCLike.conj_ofReal]
  change (d*conj (x ij.1)+d*conj (y ij.1))*(d*x ij.2+d*y ij.2) -
    (d*conj (x ij.1)+d*(-conj (y ij.1)))*(d*x ij.2+d*(-y ij.2)) = _
  linear_combination (conj (x ij.1)*y ij.2+conj (y ij.1)*x ij.2)*hd

end TruthMines.Results.OptimalMatrixOrbitDimension
