/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.UnitaryHaar
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.WeylIntegration
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.Conjugacy
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Weyl integration and spectral statistics on the actual U(N)

The full diagonal torus is the product of the existing rank-one unitary
groups, with product Haar probability. Lift the determinant-one Weyl
formula through the genuine scalar-times-SU map. The actual unitary
spectral theorem and power-sum matching descend every symmetric
continuous eigenvalue statistic, including spectra with multiplicity.

See Forrester, *Log-Gases and Random Matrices*, §2.2.1, and Bump,
*Lie Groups*, 2nd ed., Chapters 16–17.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Matrix BigOperators Topology
open Matrix Finset MeasureTheory Filter
open TruthMines.Core
open TruthMines.Core.LinearAlgebra
namespace TruthMines.Core.MeasureTheory.GaugeTheory.UnitaryWeylIntegration

open SUNWeylIntegration

variable {N k : ℕ}

abbrev FullTorus (N : ℕ) := Fin N → UN 1
abbrev fullHaar (N : ℕ) : Measure (FullTorus N) := Measure.pi fun _ => unHaar 1

theorem entry_injective : Function.Injective un1Entry := by
  intro a b h
  apply Subtype.ext
  ext i j
  fin_cases i
  fin_cases j
  exact h

theorem norm_phase (p : UN 1 × Torus N) (i : Fin N) :
    ‖un1Entry p.1 * coord p.2 i‖=1 := by rw [norm_mul,un1Entry_norm,coord_norm,mul_one]

def phaseTorusHom (N : ℕ) : UN 1 × Torus N →* FullTorus N where
  toFun p i := un1Scalar (norm_phase p i)
  map_one' := by
    funext i
    apply entry_injective
    change un1Entry (un1Scalar _) = un1Entry (1 : UN 1)
    rw [un1Entry_scalar]
    simp [un1Entry]
  map_mul' p q := by
    funext i
    apply entry_injective
    simp only [Pi.mul_apply,un1Entry_mul,coord_mul,un1Entry_scalar,Prod.fst_mul,Prod.snd_mul]
    ring

@[simp] theorem phaseTorusHom_entry (p : UN 1 × Torus N) (i : Fin N) :
    un1Entry (phaseTorusHom N p i) = un1Entry p.1 * coord p.2 i := by
  exact un1Entry_scalar (norm_phase p i)

theorem continuous_un1Scalar {X : Type*} [TopologicalSpace X]
    {f : X → ℂ} (hf : Continuous f) (h : ∀ x, ‖f x‖=1) :
    Continuous fun x => un1Scalar (h x) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i
  fin_cases j
  simpa [un1Scalar] using hf

theorem continuous_phaseTorusHom (N : ℕ) : Continuous (phaseTorusHom N) := by
  apply continuous_pi
  intro i
  change Continuous (fun p : UN 1 × Torus N => un1Scalar (norm_phase p i))
  apply continuous_un1Scalar
  exact (continuous_un1Entry.comp continuous_fst).mul ((continuous_coord i).comp continuous_snd)

def diagU (z : FullTorus N) : UN N :=
  ⟨diagonal (fun i => un1Entry (z i)),SUNSchurWeingarten.diagonal_unitary _ (fun _ => un1Entry_norm _)⟩

theorem continuous_diagU : Continuous (diagU (N:=N)) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  by_cases h : i=j
  · subst j
    change Continuous (fun z : FullTorus N => diagonal (fun i => un1Entry (z i)) i i)
    simp only [Matrix.diagonal_apply_eq]
    exact continuous_un1Entry.comp (continuous_apply i)
  · change Continuous (fun z : FullTorus N => diagonal (fun i => un1Entry (z i)) i j)
    simp only [Matrix.diagonal_apply_ne _ h]
    exact continuous_const

theorem phaseTorusHom_surjective [NeZero N] : Function.Surjective (phaseTorusHom N) := by
  intro z
  obtain ⟨a,g,ha,hg⟩ := SUNSchurWeingarten.scalar_times_sun (NeZero.pos N) (diagU z).prop
  have han : a ≠ 0 := by intro h; simp [h] at ha
  have hd : g.val.IsDiag := by
    intro i j hij
    have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) hg
    change (diagonal fun i => un1Entry (z i)) i j = a * g.val i j at h
    rw [Matrix.diagonal_apply_ne _ hij] at h
    exact (mul_eq_zero.mp h.symm).resolve_left han
  refine ⟨(un1Scalar ha,⟨g,hd⟩),?_⟩
  funext i
  apply entry_injective
  rw [phaseTorusHom_entry,un1Entry_scalar]
  have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) hg
  change (diagonal fun i => un1Entry (z i)) i i = a * g.val i i at h
  rw [Matrix.diagonal_apply_eq] at h
  exact h.symm

local instance (N : ℕ) : SecondCountableTopology (Torus N) :=
  TopologicalSpace.Subtype.secondCountableTopology _

local instance (N : ℕ) : BorelSpace (Torus N) :=
  inferInstanceAs (BorelSpace {g : SUN N // g ∈ diagonalTorus N})

local instance (N : ℕ) : Measure.IsHaarMeasure (torusHaar N) := by
  unfold torusHaar CompactHarmonic.Homogeneous.subgroupHaar
  infer_instance

theorem phaseTorusHom_measurePreserving [NeZero N] :
    MeasurePreserving (phaseTorusHom N) ((unHaar 1).prod (torusHaar N)) (fullHaar N) :=
  MonoidHom.measurePreserving (continuous_phaseTorusHom N) phaseTorusHom_surjective (by simp)

def fullWeylWeight (N : ℕ) (z : FullTorus N) : ℂ :=
  star ((Matrix.vandermonde (fun i => un1Entry (z i))).det) *
    (Matrix.vandermonde (fun i => un1Entry (z i))).det

theorem fullWeylWeight_phase (p : UN 1 × Torus N) :
    fullWeylWeight N (phaseTorusHom N p) = weylWeight N p.2 := by
  rw [weylWeight_product]
  unfold fullWeylWeight
  rw [Matrix.det_vandermonde]
  simp only [star_prod,← Finset.prod_mul_distrib,phaseTorusHom_entry]
  apply Finset.prod_congr rfl
  intro i hi
  apply Finset.prod_congr rfl
  intro j hj
  rw [← mul_sub,star_mul]
  have h : star (un1Entry p.1) * un1Entry p.1 = 1 := by
    rw [complex_star_mul_eq_norm_sq,un1Entry_norm]
    norm_num
  calc
    star (coord p.2 j - coord p.2 i) * star (un1Entry p.1) *
        (un1Entry p.1 * (coord p.2 j - coord p.2 i)) =
        (star (un1Entry p.1) * un1Entry p.1) *
          (star (coord p.2 j - coord p.2 i) * (coord p.2 j - coord p.2 i)) := by ring
    _ = _ := by rw [h,one_mul]

theorem diagU_phase (p : UN 1 × Torus N) :
    diagU (phaseTorusHom N p)=unPhaseProductHom N (p.1,p.2.val) := by
  apply Subtype.ext
  change diagonal (fun i => un1Entry (phaseTorusHom N p i)) = un1Entry p.1 • p.2.val.val
  rw [matrix_eq_diagonal p.2, ← Matrix.diagonal_smul]
  apply congrArg Matrix.diagonal
  funext i
  exact phaseTorusHom_entry p i

attribute [local fun_prop] continuous_un1Entry

theorem continuous_fullWeylWeight : Continuous (fullWeylWeight N) := by
  unfold fullWeylWeight
  have h : Continuous (fun z : FullTorus N => (vandermonde (fun i => un1Entry (z i))).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    exact (continuous_un1Entry.comp (continuous_apply i)).pow j.val
  exact h.star.mul h

theorem full_weyl_class_integration [NeZero N] (f : C(UN N,ℂ))
    (hf : CompactHarmonic.IsCentral f) :
    (∫ U, f U ∂unHaar N) = (N.factorial:ℂ)⁻¹ *
      ∫ z, fullWeylWeight N z * f (diagU z) ∂fullHaar N := by
  let F (z : UN 1) : C(SUN N,ℂ) := ⟨fun g => f (unPhaseProductHom N (z,g)),
    f.continuous.comp ((continuous_unPhaseProductHom N).comp (continuous_const.prodMk continuous_id))⟩
  have hF (z : UN 1) : CompactHarmonic.IsCentral (F z) := by
    intro v
    ext g
    change f (unPhaseProductHom N (z,v*g*v⁻¹)) = f (unPhaseProductHom N (z,g))
    have he := congrArg (fun h : C(UN N,ℂ) => h (unPhaseProductHom N (z,g)))
      (hf (unPhaseProductHom N (1,v)))
    change f (unPhaseProductHom N (1,v)*unPhaseProductHom N (z,g)*(unPhaseProductHom N (1,v))⁻¹) = _ at he
    rw [← map_inv,← map_mul,← map_mul] at he
    simpa using he
  let H : FullTorus N → ℂ := fun z => fullWeylWeight N z * f (diagU z)
  have hc : Continuous H := continuous_fullWeylWeight.mul (f.continuous.comp continuous_diagU)
  have hcp : Continuous (H ∘ phaseTorusHom N) := hc.comp (continuous_phaseTorusHom N)
  calc
    _ = ∫ z, ∫ g, F z g ∂sunHaar N ∂unHaar 1 := integral_unPhaseProduct f f.continuous
    _ = ∫ z, (N.factorial:ℂ)⁻¹ * ∫ t, weylWeight N t * F z t.val ∂torusHaar N ∂unHaar 1 := by
      apply integral_congr_ae
      filter_upwards [] with z
      exact weyl_class_integration (NeZero.pos N) (F z) (hF z)
    _ = (N.factorial:ℂ)⁻¹ * ∫ z, ∫ t, H (phaseTorusHom N (z,t)) ∂torusHaar N ∂unHaar 1 := by
      rw [integral_const_mul]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with z
      apply integral_congr_ae
      filter_upwards [] with t
      simp only [H,fullWeylWeight_phase,diagU_phase]
      rfl
    _ = (N.factorial:ℂ)⁻¹ * ∫ p, H (phaseTorusHom N p) ∂(unHaar 1).prod (torusHaar N) := by
      congr 1
      exact (integral_prod (H ∘ phaseTorusHom N) (hcp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
    _ = _ := by
      rw [← integral_map (phaseTorusHom_measurePreserving (N:=N)).measurable.aemeasurable hc.aestronglyMeasurable,
        (phaseTorusHom_measurePreserving (N:=N)).map_eq]


/-- The genuine diagonal conjugation parametrization of U(N). -/
def conjugationParam (p : UN N × FullTorus N) : UN N := p.1 * diagU p.2 * p.1⁻¹

theorem continuous_conjugationParam : Continuous (conjugationParam (N:=N)) :=
  (continuous_fst.mul (continuous_diagU.comp continuous_snd)).mul continuous_fst.inv

theorem conjugationParam_surjective : Function.Surjective (conjugationParam (N:=N)) := by
  intro U
  obtain ⟨W,d,hd,hU⟩ := TruthMines.Core.LinearAlgebra.unitary_spectral_diagonalization U
  refine ⟨(W,fun i => un1Scalar (hd i)),Subtype.ext ?_⟩
  change W.val * diagonal (fun i => un1Entry (un1Scalar (hd i))) * W.valᴴ = U.val
  simp_rw [un1Entry_scalar]
  exact hU.symm

private theorem group_pow_conj (a b : UN N) (n : ℕ) :
    (a*b*a⁻¹)^n = a*b^n*a⁻¹ := by
  induction n with
  | zero => simp
  | succ n hn => rw [pow_succ,hn,pow_succ]; simp [mul_assoc]

theorem trace_power_conjugationParam (p : UN N × FullTorus N) (n : ℕ) :
    ((conjugationParam p ^ n).val).trace = ∑ i, un1Entry (p.2 i)^n := by
  rw [conjugationParam,group_pow_conj]
  change (p.1.val*(diagU p.2 ^ n).val*p.1.valᴴ).trace = _
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc]
  have h : p.1.valᴴ*p.1.val=1 := Matrix.mem_unitaryGroup_iff'.mp p.1.prop
  rw [h,one_mul]
  change (diagonal (fun i => un1Entry (p.2 i)) ^ n).trace = _
  rw [Matrix.diagonal_pow,Matrix.trace_diagonal]
  rfl

/-- Equal unitary matrices in two diagonal conjugation parametrizations
have the same multiset of eigenvalues, with repetitions included. -/
theorem matching_spectrum {p q : UN N × FullTorus N}
    (h : conjugationParam p = conjugationParam q) :
    ∃ σ : Equiv.Perm (Fin N), p.2 = q.2 ∘ σ := by
  have hp n := congrArg (fun U : UN N => ((U^n).val).trace) h
  have he n := (trace_power_conjugationParam p n).symm.trans
    ((hp n).trans (trace_power_conjugationParam q n))
  obtain ⟨σ,hσ⟩ := exists_perm_of_power_sums _ _ he
  exact ⟨σ,funext (fun i => entry_injective (hσ i).symm)⟩

def IsSymmetric (h : C(FullTorus N,ℂ)) : Prop :=
  ∀ z : FullTorus N, ∀ σ : Equiv.Perm (Fin N), h (z ∘ σ) = h z

/-- Descend every symmetric continuous eigenvalue statistic to a genuine
central continuous function of the unitary matrix. -/
theorem exists_spectral_test [NeZero N] (h : C(FullTorus N,ℂ)) (hs : IsSymmetric h) :
    ∃ f : C(UN N,ℂ), CompactHarmonic.IsCentral f ∧
      ∀ p : UN N × FullTorus N, f (conjugationParam p) = h p.2 := by
  let q (U : UN N) := (conjugationParam_surjective U).choose
  have hq (U : UN N) : conjugationParam (q U) = U :=
    (conjugationParam_surjective U).choose_spec
  let f (U : UN N) := h (q U).2
  have hs' (p : UN N × FullTorus N) : f (conjugationParam p) = h p.2 := by
    obtain ⟨σ,hσ⟩ := matching_spectrum (hq (conjugationParam p))
    exact (congrArg h hσ).trans (hs p.2 σ)
  have hcont : Continuous f := by
    apply (Topology.IsQuotientMap.of_surjective_continuous conjugationParam_surjective
      continuous_conjugationParam).continuous_iff.mpr
    have he : f ∘ conjugationParam = h ∘ Prod.snd := funext hs'
    rw [he]
    exact h.continuous.comp continuous_snd
  refine ⟨⟨f,hcont⟩,?_,hs'⟩
  intro v
  ext U
  change f (v*U*v⁻¹) = f U
  obtain ⟨p,hp⟩ := conjugationParam_surjective U
  rw [← hp,hs' p]
  have he : v * conjugationParam p * v⁻¹ =
      conjugationParam (v*p.1,p.2) := by
    simp [conjugationParam,mul_assoc]
  rw [he,hs']

end TruthMines.Core.MeasureTheory.GaugeTheory.UnitaryWeylIntegration
