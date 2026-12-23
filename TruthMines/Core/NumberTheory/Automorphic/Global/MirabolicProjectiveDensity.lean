/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Place.Approx
public import TruthMines.Core.NumberTheory.Arith.Adele.Ray
public import TruthMines.Core.NumberTheory.Automorphic.AdelicGroup.RestrictedProduct
public import TruthMines.Core.LinearAlgebra.GeneralLinear.Basic
public import TruthMines.Core.NumberTheory.Automorphic.Global.RationalLattice
import Mathlib.Tactic.Group

/-!
# Projective weak approximation for the adelic mirabolic

Part of the all-rank adelic cuspidal Whittaker reconstruction.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Global

open Set Matrix NumberField Topology Filter
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear

variable {K : Type*} [Field K] [NumberField K]

/-- Ordinary weak approximation for the genuine bottom-row coordinates.
The codomain here has the product topology, not the topology of an
additive adelic restricted product. -/
theorem denseRange_rational_row (n : ℕ) :
    DenseRange (fun (y : Fin n → K) (v : Place K) (i : Fin n) =>
      algebraMap K v.Completion (y i)) := by
  let transpose : (Fin n → (v : Place K) → v.Completion) →
      (v : Place K) → Fin n → v.Completion := fun x v i => x i v
  have htr : Function.Surjective transpose :=
    fun x => ⟨fun i v => x v i,rfl⟩
  have hc : Continuous transpose :=
    continuous_pi fun _ => continuous_pi fun _ => (continuous_apply _).comp (continuous_apply _)
  have hd : DenseRange (Pi.map (fun _ : Fin n => algebraMap K ((v : Place K) → v.Completion))) :=
    DenseRange.piMap (fun _ => Place.denseRange_diagonal K)
  exact htr.denseRange.comp hd hc

section IntegralRow
variable {n : ℕ} {R : Type*} [CommRing R]

/-- Completing a row around a primitive pivot uses only a normalized
rank-one row replacement. This applies over the actual integer ring,
including residue characteristic two. -/
theorem det_updateRow_one_eq_pivot (j : Fin n) (row : Fin n → R) :
    Matrix.det (Matrix.updateRow (1 : Matrix (Fin n) (Fin n) R) j row) = row j := by
  let I : Matrix (Fin n) (Fin n) R := 1
  have hrow : (∑ k, row k • I k) = row := by
    funext i
    simp [I,Matrix.one_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_ite_eq']
  calc
    Matrix.det (Matrix.updateRow I j row) =
      Matrix.det (Matrix.updateRow I j (∑ k, row k • I k)) := by rw [hrow]
    _ = row j • Matrix.det I := Matrix.det_updateRow_sum I j row
    _ = row j := by simp [I,smul_eq_mul]

theorem integral_row_completion_of_unit_pivot (i j : Fin n) (row : Fin n → R)
    (hj : IsUnit (row j)) :
    ∃ g : GeneralLinearGroup (Fin n) R, ∀ k, g i k = row k := by
  let A := Matrix.updateRow (1 : Matrix (Fin n) (Fin n) R) j row
  have hA : IsUnit A.det := by simpa [A,det_updateRow_one_eq_pivot] using hj
  let a := GeneralLinearGroup.mk'' A hA
  refine ⟨Gn.perm R (Equiv.swap i j) * a,fun k => ?_⟩
  change (((Gn.perm R (Equiv.swap i j)).val)*A) i k = row k
  have hsw (l : Fin n) : i = Equiv.swap i j l ↔ l = j := by
    constructor
    · intro h
      exact (Equiv.swap i j).injective (h.symm.trans (Equiv.swap_apply_right i j).symm)
    · intro hl
      rw [hl,Equiv.swap_apply_right]
  simp only [Matrix.mul_apply,Gn.perm_apply,hsw,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_eq_single j]
  · simp [A]
  · intro b _ hb
    simp [hb]
  · simp

/-- An actually invertible matrix whose chosen row has only its
diagonal entry nonzero has a unit diagonal entry over the base ring.
For the adelic row parabolic this supplies the central idele without
any separate or unproved restricted-product support assertion. -/
theorem diagonal_isUnit_of_row_offDiagonal_zero
    (g : GeneralLinearGroup (Fin n) R) (i : Fin n)
    (h : ∀ j ≠ i, g i j = 0) : IsUnit (g i i) := by
  have hr : g i i * (g⁻¹) i i = 1 := by
    calc
      g i i * (g⁻¹) i i =
          ∑ j, g i j * (g⁻¹) j i := by
        symm
        refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
        rw [h j hj,zero_mul]
      _ = 1 := by
        change (g.val*g.inv) i i = 1
        rw [g.val_inv,Matrix.one_apply_eq]
  exact ⟨⟨g i i,(g⁻¹) i i,hr,by simpa [mul_comm] using hr⟩,rfl⟩


end IntegralRow

section LocalRowChart

variable {n : ℕ} {L : Type*} [NormedField L]

theorem gl_row_ne_zero (g : GeneralLinearGroup (Fin n) L) (i : Fin n) :
    (fun j => g i j) ≠ 0 := by
  intro h
  have hz (j : Fin n) : g i j = 0 := congrFun h j
  have he := congrFun (congrFun g.val_inv i) i
  simp only [Matrix.mul_apply,hz,zero_mul,Finset.sum_const_zero,Matrix.one_apply_eq] at he
  exact zero_ne_one he

/-- In the genuine local GL topology, a nearby row can replace the
chosen row of a given matrix while remaining in any prescribed
neighborhood. This does not use a quotient chart. -/
theorem exists_row_neighborhood_lift (g : GeneralLinearGroup (Fin n) L) (i : Fin n)
    {U : Set (GeneralLinearGroup (Fin n) L)} (hU : U ∈ 𝓝 g) :
    ∃ V ∈ 𝓝 (fun j => g i j), ∀ row ∈ V,
      ∃ q ∈ U, ∀ j, q i j = row j := by
  let A : (Fin n → L) → Matrix (Fin n) (Fin n) L := Matrix.updateRow g.val i
  have hA : Continuous A := by
    apply continuous_matrix
    intro a b
    by_cases ha : a = i
    · subst a
      simpa [A,Matrix.updateRow_self] using
        (continuous_apply b : Continuous (fun row : Fin n → L => row b))
    · simpa [A,Matrix.updateRow_ne ha] using
        (continuous_const : Continuous (fun _ : Fin n → L => g a b))
  let W : Set (Fin n → L) := {row | (A row).det ≠ 0}
  have hW : IsOpen W := isOpen_ne_fun hA.matrix_det continuous_const
  let row₀ : W := ⟨g.val i, by
    change (Matrix.updateRow g.val i (g.val i)).det ≠ 0
    rw [Matrix.updateRow_eq_self]
    exact (Matrix.isUnits_det_units g).ne_zero⟩
  let f : W → GeneralLinearGroup (Fin n) L :=
    fun row => GeneralLinearGroup.mk'' (A row.val) (isUnit_iff_ne_zero.mpr row.property)
  have hfg : f row₀ = g := by
    apply Units.ext
    exact Matrix.updateRow_eq_self g.val i
  have hf : Continuous f := by
    refine Units.continuous_iff.mpr ⟨hA.comp continuous_subtype_val,?_⟩
    change Continuous (fun row : W => (A row.val)⁻¹)
    simp_rw [Matrix.inv_def,Ring.inverse_eq_inv]
    exact (((hA.comp continuous_subtype_val).matrix_det).inv₀ fun r => r.property).smul
      (hA.comp continuous_subtype_val).matrix_adjugate
  have hU' : f ⁻¹' U ∈ 𝓝 row₀ := hf.continuousAt (by rwa [hfg])
  refine ⟨Subtype.val '' (f ⁻¹' U), hW.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hU',?_⟩
  rintro row ⟨x,hx,rfl⟩
  refine ⟨f x,hx,fun j => ?_⟩
  change Matrix.updateRow g.val i x.val i j = x.val j
  simp


end LocalRowChart

section NormRow

variable {n : ℕ} {L : Type*} [NormedField L]

/-- A nonzero local row has a norm-one pivot after a scalar rescaling
and all its other coordinates have norm at most one. -/
theorem exists_normOne_row_normalization (x : Fin (n+1) → L) (hx : x ≠ 0) :
    ∃ (j : Fin (n+1)) (c : Lˣ), (c : L)*x j = 1 ∧ ∀ k, ‖(c : L)*x k‖ ≤ 1 := by
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image Finset.univ (fun k => ‖x k‖)
    Finset.univ_nonempty
  have hj0 : x j ≠ 0 := by
    intro hj0
    apply hx
    funext k
    have hk := hjmax k (Finset.mem_univ k)
    rw [hj0,norm_zero] at hk
    exact norm_le_zero_iff.mp hk
  let c := (Units.mk0 (x j) hj0)⁻¹
  refine ⟨j,c,?_,fun k => ?_⟩
  · change (x j)⁻¹ * x j = 1
    exact inv_mul_cancel₀ hj0
  · change ‖(x j)⁻¹ * x k‖ ≤ 1
    rw [norm_mul,norm_inv,inv_mul_eq_div]
    exact (div_le_one (norm_pos_iff.mpr hj0)).mpr (hjmax k (Finset.mem_univ k))

end NormRow

/-- Every nonzero direction at a finite place has a representative that
is the chosen row of a genuine hyperspecial integral matrix. The scalar
multiplying the direction is a unit of the completion, not necessarily
of its integer ring. -/
theorem finitePlace_integral_row_normalization (n : ℕ) (v : FinPlace K) (i : Fin (n+1))
    (x : Fin (n+1) → (Place.fin v).Completion) (hx : x ≠ 0) :
    ∃ (c : (Place.fin v).Completionˣ) (g : FinitePlaceGL (n+1) v),
      g ∈ finitePlaceIntegralSubgroup (n+1) v ∧ ∀ k, g i k = (c : (Place.fin v).Completion)*x k := by
  obtain ⟨j,c,hj,hsmall⟩ := exists_normOne_row_normalization x hx
  let R := (Place.fin v).subring
  let row : Fin (n+1) → R := fun k => ⟨(c : (Place.fin v).Completion)*x k,
    (Place.mem_subring_fin v _).mpr (hsmall k)⟩
  have hj' : row j = 1 := Subtype.ext hj
  have hunit : IsUnit (row j) := by rw [hj']; exact isUnit_one
  obtain ⟨g,hg⟩ := integral_row_completion_of_unit_pivot i j row hunit
  refine ⟨c,GeneralLinearGroup.map R.subtype g,⟨g,rfl⟩,fun k => ?_⟩
  exact congrArg (fun z : R => (z : (Place.fin v).Completion)) (hg k)


/-- Dense projectively rational bottom rows in the actual
adelic restricted product topology. Unscaled rational tuples are
not asserted to be dense in the additive adeles. -/
theorem dense_restrictedAdelicGL_rational_row_direction (n : ℕ) :
    Dense {x : RestrictedAdelicGL (n+1) K | ∃ y : Fin (n+1) → K, y ≠ 0 ∧
      ∀ v : Place K, ∃ c : v.Completionˣ,
        ∀ j, x v (Fin.last n) j = (c : v.Completion)*algebraMap K v.Completion (y j)} := by
  classical
  rw [dense_iff_inter_open]
  intro W hW hne
  obtain ⟨x,hx⟩ := hne
  have hOpen (v : Place K) :
      IsOpen (placeGLSubgroup (n+1) v : Set (PlaceGL (n+1) v)) := by
    cases v with
    | fin w => simpa only [placeGLSubgroup_fin] using finitePlaceIntegralSubgroup_isOpen (n+1) w
    | inf w => rw [placeGLSubgroup_inf,Subgroup.coe_top]; exact isOpen_univ
  obtain ⟨U,hU,hUf,hUw⟩ := RProd.exists_pi hOpen (hW.mem_nhds hx)
  let S : Set (Place K) := {v | U v ≠ placeGLSubgroup (n+1) v ∨ v.IsInf}
  have hSco : Sᶜ ∈ (cofinite : Filter (Place K)) := by
    filter_upwards [hUf,Place.eventually_not_isInf] with v he hv
    exact fun h => (h.elim (fun h => h he) hv)
  have hSf : S.Finite := by simpa using hSco
  choose V hV hLV using fun (v : Place K) =>
    exists_row_neighborhood_lift (x v) (Fin.last n) (hU v)
  choose B hBV hBo hBx using fun v => mem_nhds_iff.mp (hV v)
  have hB : IsOpen (S.pi B) := isOpen_set_pi hSf (fun v _ => hBo v)
  obtain ⟨y,hy⟩ := (denseRange_rational_row (K := K) (n+1)).exists_mem_open hB
    ⟨fun v j => x v (Fin.last n) j,fun v _ => hBx v⟩
  have hS (v : Place K) (hv : v ∈ S) :
      ∃ g ∈ U v, ∀ j, g (Fin.last n) j = algebraMap K v.Completion (y j) :=
    hLV v _ (hBV v (hy v hv))
  have hy0 : y ≠ 0 := by
    intro h
    let v : Place K := Place.inf (Classical.choice inferInstance)
    have hv : v ∈ S := Or.inr rfl
    obtain ⟨g,_,hg⟩ := hS v hv
    apply gl_row_ne_zero g (Fin.last n)
    funext j
    change g (Fin.last n) j = 0
    rw [hg,h]
    simp
  have hL (v : Place K) : ∃ (g : PlaceGL (n+1) v) (c : v.Completionˣ),
      g ∈ U v ∧ ∀ j, g (Fin.last n) j = (c : v.Completion)*algebraMap K v.Completion (y j) := by
    by_cases hv : v ∈ S
    · obtain ⟨g,hg,he⟩ := hS v hv
      exact ⟨g,1,hg,fun j => by simpa using he j⟩
    · have hUv : U v = placeGLSubgroup (n+1) v :=
        Classical.not_not.mp (fun hu => hv (Or.inl hu))
      cases v with
      | inf w => exact (hv (Or.inr rfl)).elim
      | fin w =>
        let row : Fin (n+1) → (Place.fin w).Completion :=
          fun j => algebraMap K (Place.fin w).Completion (y j)
        have hr : row ≠ 0 := by
          intro h
          apply hy0
          funext j
          apply (algebraMap K (Place.fin w).Completion).injective
          simpa [row] using congrFun h j
        obtain ⟨c,g,hg,he⟩ := finitePlace_integral_row_normalization n w (Fin.last n) row hr
        refine ⟨g,c,?_,he⟩
        rwa [hUv,placeGLSubgroup_fin]
  choose g c hgU hgy using hL
  let g' : RestrictedAdelicGL (n+1) K := ⟨g,hUf.mono fun v hv => by
    change g v ∈ (placeGLSubgroup (n+1) v : Set (PlaceGL (n+1) v))
    rw [← hv]
    exact hgU v⟩
  exact ⟨g',hUw (fun v => hgU v),⟨y,hy0,fun v => ⟨c v,hgy v⟩⟩⟩


/-- The rational left saturation of the actual adelic mirabolic times
center is dense. Every scalar used to obtain the factorization is a
unit of the whole adele ring, not just a collection of local nonzeros. -/
theorem dense_global_rational_mirabolic_center (n : ℕ) :
    Dense {g : AdelicGL (n+1) K | ∃ γ : Gn (n+1) K,
      ∃ p ∈ mirabolicSubgroup (n+1) (Adele K), ∃ z : (Adele K)ˣ,
        g = rationalGL (n+1) K γ * p * Gn.scalar (n+1) z} := by
  let e := (adelicGLRestrictedProductEquiv (n+1) K).toHomeomorph
  let f := e.symm.trans (Homeomorph.inv (AdelicGL (n+1) K))
  have hd := f.surjective.denseRange.dense_image f.continuous
    (dense_restrictedAdelicGL_rational_row_direction (K := K) n)
  apply hd.mono
  rintro _ ⟨x,⟨y,hy,hx⟩,rfl⟩
  have hj : ∃ j, y j ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  obtain ⟨j,hj⟩ := hj
  obtain ⟨γ,hγ⟩ := integral_row_completion_of_unit_pivot (Fin.last n) j y
    (isUnit_iff_ne_zero.mpr hj)
  let q := e.symm x * (rationalGL (n+1) K γ)⁻¹
  have he (v : Place K) : adelicGLEval (n+1) v (e.symm x) = x v :=
    congrArg (fun y : RestrictedAdelicGL (n+1) K => y v) (e.apply_symm_apply x)
  have hOff (k : Fin (n+1)) (hk : k ≠ Fin.last n) : q (Fin.last n) k = 0 := by
    apply Subtype.ext
    funext v
    change adelicGLEval (n+1) v q (Fin.last n) k = 0
    dsimp only [q]
    rw [map_mul,map_inv,adelicGLEval_rationalGL,he]
    let C := GeneralLinearGroup.map (algebraMap K v.Completion) γ
    obtain ⟨c,hc⟩ := hx v
    change ((x v).val*C.inv) (Fin.last n) k = 0
    have hrow (l : Fin (n+1)) : x v (Fin.last n) l = (c : v.Completion)*C (Fin.last n) l := by
      change x v (Fin.last n) l =
        (c : v.Completion)*algebraMap K v.Completion (γ (Fin.last n) l)
      rw [hγ,hc]
    simp_rw [Matrix.mul_apply,hrow,mul_assoc]
    rw [← Finset.mul_sum,← Matrix.mul_apply,C.val_inv,Matrix.one_apply_ne hk.symm,mul_zero]
  obtain ⟨z,hz⟩ := diagonal_isUnit_of_row_offDiagonal_zero q (Fin.last n) hOff
  let p := Gn.scalar (n+1) z⁻¹ * q
  have hp : p ∈ mirabolicSubgroup (n+1) (Adele K) := by
    rw [mem_mirabolicSubgroup_succ]
    intro l
    change ((Gn.scalar (n+1) z⁻¹).val*q.val) (Fin.last n) l = _
    rw [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_mul]
    by_cases hl : l = Fin.last n
    · subst l
      rw [Matrix.one_apply_eq,← hz,← Units.val_mul,inv_mul_cancel,Units.val_one]
    · rw [Matrix.one_apply_ne (fun h => hl h.symm),hOff l hl,mul_zero]
  refine ⟨γ⁻¹,p⁻¹,(mirabolicSubgroup (n+1) (Adele K)).inv_mem hp,z⁻¹,?_⟩
  change (e.symm x)⁻¹ = _
  dsimp only [p,q]
  simp only [map_inv]
  group



end TruthMines.Core.NumberTheory.Automorphic.Global
