module

public import TruthMines.Results.VacuumTrappedSurfaces.LocalVacuumDevelopment

/-!
# The unit normal and full tangent change of basis at a spacelike slice
-/
@[expose] public section
open Finset Matrix
open TruthMines.BlackHoleUniqueness
open TruthMines.VacuumTrappedSurfaces.GaussianData
namespace TruthMines.VacuumTrappedSurfaces.WaveCoordinates
noncomputable section
set_option autoImplicit false
local notation "M" => Matrix (Fin 4) (Fin 4) ℝ

/-- Spacelikeness of the coordinate initial slice makes its conormal timelike,
even when the time coordinate vector itself is spacelike. -/
theorem inverse_time_negative {A:M} (lor:IsLorentzianMatrix4 A)
    (pos:(A.submatrix Fin.succ Fin.succ).PosDef) : A⁻¹ 0 0 < 0 := by
  rw [Matrix.inv_def]
  change Ring.inverse A.det*A.adjugate 0 0<0
  rw [Ring.inverse_eq_inv,Matrix.adjugate_fin_succ_eq_det_submatrix]
  simpa [Fin.succAbove_zero] using mul_neg_of_neg_of_pos (inv_lt_zero.mpr lor.det_neg) pos.det_pos

def markedNormal (A:M):Vec4:=
  WithLp.toLp 2 (fun j=> -(Real.sqrt (-A⁻¹ 0 0))⁻¹ * A⁻¹ j 0)

theorem normal_pair (A:M) (det:IsUnit A.det) (i:Fin 4) :
    (∑j,A i j * markedNormal A j)= -(Real.sqrt (-A⁻¹ 0 0))⁻¹ * (1:M) i 0 := by
  have one := congrArg (fun B:M=>B i 0) (Matrix.mul_nonsing_inv A det)
  change (∑j,A i j * A⁻¹ j 0)=(1:M) i 0 at one
  rw [←one,mul_sum]
  exact sum_congr rfl fun j _=>by change A i j * (_ * A⁻¹ j 0)= _ ;ring

theorem normal_time_positive (A:M) (h:A⁻¹ 0 0 < 0) :
    markedNormal A 0=Real.sqrt (-A⁻¹ 0 0) := by
  let q:=Real.sqrt (-A⁻¹ 0 0)
  have qp:0<q:=Real.sqrt_pos.2 (neg_pos.2 h)
  have sq:q^2= -A⁻¹ 0 0:=Real.sq_sqrt (by linarith)
  change -q⁻¹ * A⁻¹ 0 0 = q
  rw [show A⁻¹ 0 0= -(q^2) by linarith]
  field_simp [ne_of_gt qp]

/-- This is the unit normal with positive time component; every spatial vector
is exactly orthogonal to it, not just to first approximation. -/
theorem unit_normal_of_spacelike {A:M} (lor:IsLorentzianMatrix4 A)
    (pos:(A.submatrix Fin.succ Fin.succ).PosDef) :
    0<markedNormal A 0 ∧ quadForm4 A (markedNormal A)= -1 ∧
    ∀i:Fin 3, (∑j,A i.succ j*markedNormal A j)=0 := by
  have h:=inverse_time_negative lor pos
  let q:=Real.sqrt (-A⁻¹ 0 0)
  have qp:0<q:=Real.sqrt_pos.2 (neg_pos.2 h)
  have det:=isUnit_iff_ne_zero.2 (ne_of_lt lor.det_neg)
  refine ⟨by rw [normal_time_positive A h];exact qp,?_,?_⟩
  · change (∑i,∑j,A i j*markedNormal A i*markedNormal A j)= -1
    calc
      _=∑i,markedNormal A i*(∑j,A i j*markedNormal A j) := by
        refine sum_congr rfl fun i _=>?_
        rw [mul_sum];exact sum_congr rfl fun _ _=>by ring
      _=∑i,markedNormal A i*(-q⁻¹*(1:M) i 0) :=
        sum_congr rfl fun i _=> congrArg (fun t:ℝ=>markedNormal A i*t) (normal_pair A det i)
      _=markedNormal A 0*(-q⁻¹) := by simp [Matrix.one_apply]
      _= -1 :=by rw [normal_time_positive A h];change q*(-q⁻¹)= -1;field_simp [ne_of_gt qp]
  · intro i
    rw [normal_pair A det];simp

/-- Change from the time coordinate to a marked normal; all horizontal
coordinates are fixed. -/
def normalJac (n:Vec4) : M := fun i a=>Fin.cases (n i) (fun j=>(1:M) i j.succ) a

theorem det_normalJac (n:Vec4) : (normalJac n).det=n 0 := by
  have sub:(normalJac n).submatrix Fin.succ Fin.succ=1:=by
    ext i j;simp [Matrix.submatrix_apply,normalJac,Matrix.one_apply]
  have o(j:Fin 3):normalJac n 0 j.succ=0:=by simp [normalJac,Matrix.one_apply,ne_of_lt (Fin.succ_pos j)]
  have z:normalJac n 0 0=n 0:=rfl
  rw [Matrix.det_succ_row_zero,split_time]
  simp [sub,o,z]

/-- Pulling back a general, not necessarily shift-free Lorentzian metric
through its normal collar gives the normalized first form exactly. -/
theorem normal_frame_gram {A:M} (lor:IsLorentzianMatrix4 A)
    (pos:(A.submatrix Fin.succ Fin.succ).PosDef) :
    let J:=normalJac (markedNormal A)
    0<J.det ∧ J.transpose*A*J=border (-1) 0 (A.submatrix Fin.succ Fin.succ) := by
  let n:=markedNormal A
  let J:=normalJac n
  have good:=unit_normal_of_spacelike lor pos
  refine ⟨by rw [det_normalJac];exact good.1,?_⟩
  let G:=J.transpose*A*J
  have sym:G.IsSymm:=by
    change (J.transpose*A*J).transpose=J.transpose*A*J
    simp [Matrix.transpose_mul,lor.isSymm.eq,Matrix.mul_assoc]
  have r(i:Fin 4)(b:Fin 3):(A*J) i b.succ=A i b.succ:=by
    simp [Matrix.mul_apply,J,normalJac,Matrix.one_apply]
  have l(a:Fin 3)(j:Fin 4):G a.succ j=(A*J) a.succ j:=by
    change (J.transpose*A*J) a.succ j=_
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    simp [J,normalJac,Matrix.one_apply]
  have t(a:Fin 3):G a.succ 0=0:=by
    rw [l]
    exact good.2.2 a
  have z:G 0 0= -1:=by
    calc
      _ = ∑i,n i*(∑j,A i j*n j) := by
        change (J.transpose*A*J) 0 0=_
        rw [Matrix.mul_assoc,Matrix.mul_apply];rfl
      _ = quadForm4 A n := by
        change (∑i,n i*(∑j,A i j*n j))=(∑i,∑j,A i j*n i*n j)
        refine sum_congr rfl fun _ _=>?_
        rw [mul_sum];exact sum_congr rfl fun _ _=>by ring
      _ = _ := good.2.1
  ext i j
  change G i j=_
  refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun b=>?_) j
  · exact z
  · exact (sym.apply b.succ 0).trans (t b)
  · exact t a
  · exact (l a b.succ).trans (r a.succ b)

end
end TruthMines.VacuumTrappedSurfaces.WaveCoordinates

namespace TruthMines.VacuumTrappedSurfaces.WaveCoordinates
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open scoped ContDiff
set_option autoImplicit false
noncomputable section

/-- The actual induced coordinate Gram matrix and the signed covariant
second fundamental form of the embedded initial slice. The chosen time
orientation is the unit normal with increasing time coordinate, without
requiring the coordinate time vector itself to be timelike. -/
def HasSpacelikeCoordinateData (h:Sym2Field4) (g k:Sym2Field3) (Ω:Set Vec3) (U:Set Vec4) : Prop :=
  ∀y∈Ω,initialSlice y∈U→
    (h (initialSlice y)).submatrix Fin.succ Fin.succ=g y ∧
    ∀i j:Fin 3,
      (∑a:Fin 4,∑b:Fin 4,h (initialSlice y) a b * markedNormal (h (initialSlice y)) a *
        christoffel4 h (initialSlice y) b i.succ j.succ)=k y i j

/-- Target of the unrestricted chart germ theorem. The metric lapse and shift
are not prescribed, even on the slice. The locally invertible isometry fixes
the marked hypersurface and carries its chosen unit normal to the other. -/
def MarkedSpacelikeVacuumGermUniqueness : Prop :=
  ∀(Ω:Set Vec3) (p:Vec3) (g k:Sym2Field3) (U V:Set Vec4) (h₁ h₂:Sym2Field4),
    IsOpen Ω→p∈Ω→(∀y∈Ω,(g y).PosDef)→
    SatisfiesEinsteinVacuum4 h₁ U→SatisfiesEinsteinVacuum4 h₂ V→
    initialSlice p∈U→initialSlice p∈V→
    HasSpacelikeCoordinateData h₁ g k Ω U→HasSpacelikeCoordinateData h₂ g k Ω V→
    ∃F:OpenPartialHomeomorph Vec4 Vec4,initialSlice p∈F.source ∧ F.source⊆U ∧ F.target⊆V ∧
      IsLocalIsometry4 ⊤ h₁ h₂ F.source F.target F ∧ ContDiffOn ℝ ∞ (F.symm:Vec4→Vec4) F.target ∧
      ∀y∈Ω,initialSlice y∈F.source→F (initialSlice y)=initialSlice y ∧
        fderiv ℝ (F:Vec4→Vec4) (initialSlice y) (markedNormal (h₁ (initialSlice y))) =
          markedNormal (h₂ (initialSlice y))
end
end TruthMines.VacuumTrappedSurfaces.WaveCoordinates
