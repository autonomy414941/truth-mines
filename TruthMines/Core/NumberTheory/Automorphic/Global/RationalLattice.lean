/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.GeneralLinear.Bruhat
public import TruthMines.Core.NumberTheory.Automorphic.AdelicGroup.RestrictedProduct
public import TruthMines.Core.NumberTheory.Arith.Adele.Ideal

/-!
# The rational matrix lattice in `GL_n(𝔸_K)`, single-place embeddings, and mirabolic-Weyl generation

Defines the diagonal embedding `rationalGL n K : GL_n(K) →* AdelicGL n K` and
the continuous single-place inclusion `placeGLEmbed n v : PlaceGL n v →* AdelicGL n K`,
proves injectivity, discreteness, closedness, and placewise evaluation
compatibility of `rationalGL n K`, defines the mirabolic subgroup
`mirabolicSubgroup n R` fixing the final standard basis covector, and proves
via the Bruhat decomposition `Gn.bruhat` that `mirabolicSubgroup (m + 2) F` and
the single last adjacent transposition generate `GL_{m+2}(F)` over any field `F`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open Matrix Filter NumberField Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

section RationalLattice

variable {K : Type*} [Field K] [NumberField K]

/-- Diagonal embedding of `GL_n(K)` into `AdelicGL n K = GL_n(𝔸_K)`. -/
def rationalGL (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    GeneralLinearGroup (Fin n) K →* AdelicGL n K :=
  GeneralLinearGroup.map (algebraMap K (Adele K))

@[simp] theorem rationalGL_apply {n : ℕ} (γ : GeneralLinearGroup (Fin n) K) (i j : Fin n) :
    rationalGL n K γ i j = algebraMap K (Adele K) (γ i j) := rfl

@[simp] theorem rationalGL_inv_apply {n : ℕ} (γ : GeneralLinearGroup (Fin n) K) (i j : Fin n) :
    ((rationalGL n K γ)⁻¹ : AdelicGL n K) i j = algebraMap K (Adele K) ((γ⁻¹) i j) := by
  rw [← map_inv]
  rfl

theorem rationalGL_injective (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Function.Injective (rationalGL n K) := by
  intro γ₁ γ₂ h
  apply Units.ext
  ext i j
  exact (algebraMap K (Adele K)).injective
    (congrArg (fun g : AdelicGL n K => g i j) h)

@[simp] theorem adelicGLEval_rationalGL (n : ℕ) (v : Place K)
    (γ : GeneralLinearGroup (Fin n) K) :
    adelicGLEval n v (rationalGL n K γ) =
      GeneralLinearGroup.map (algebraMap K v.Completion) γ := by
  apply Units.ext
  ext i j
  rfl

/-- The diagonal image of `GL_n(K)` in `AdelicGL n K` carries the discrete topology. -/
instance discreteTopology_rationalGLRange (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    DiscreteTopology (rationalGL n K).range := by
  let φ : (rationalGL n K).range → (Fin n → Fin n → Adele.principal K) :=
    fun g i j => ⟨g.val i j, by
      obtain ⟨γ, hγ⟩ := g.property
      exact ⟨γ i j, by rw [← hγ]; rfl⟩⟩
  have hcont : Continuous φ := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hval : Continuous (fun g : (rationalGL n K).range => (g.val.val : Matrix (Fin n) (Fin n) (Adele K))) :=
      (Units.continuous_val : Continuous fun x : AdelicGL n K => x.val).comp continuous_subtype_val
    have hentry : Continuous (fun g : (rationalGL n K).range => g.val i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hval)
    exact hentry.subtype_mk _
  have hinj : Function.Injective φ := by
    intro g₁ g₂ h
    apply Subtype.ext
    apply Units.ext
    exact Matrix.ext fun i j => congrArg Subtype.val (congrFun (congrFun h i) j)
  apply discreteTopology_of_isOpen_singleton_one
  have he : φ ⁻¹' {φ 1} = ({1} : Set (rationalGL n K).range) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hg => hinj hg, fun hg => hg ▸ rfl⟩
  rw [← he]
  exact (isOpen_discrete {φ 1}).preimage hcont

/-- The diagonal subgroup `GL_n(K)` is closed in `AdelicGL n K`. -/
theorem isClosed_rationalGLRange (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    IsClosed ((rationalGL n K).range : Set (AdelicGL n K)) :=
  (rationalGL n K).range.isClosed_of_discreteTopology

/-- Single-place inclusion `PlaceGL n v →* RestrictedAdelicGL n K` placing `g` at `v`
and `1` at every place `w ≠ v`. -/
def restrictedPlaceGLEmbed (n : ℕ) (v : Place K) :
    PlaceGL n v →* RestrictedAdelicGL n K where
  toFun g := by
    classical
    refine ⟨fun w => if h : w = v then h ▸ g else 1, ?_⟩
    refine Filter.eventually_cofinite.mpr ?_
    refine (Set.finite_singleton v).subset fun w hw => ?_
    by_cases hwv : w = v
    · exact Set.mem_singleton_iff.mpr hwv
    · exfalso
      apply hw
      change (if h : w = v then h ▸ g else 1) ∈ placeGLSubgroup n w
      simp [hwv, (placeGLSubgroup n w).one_mem]
  map_one' := by
    classical
    apply Subtype.ext
    funext w
    change (if h : w = v then h ▸ (1 : PlaceGL n v) else 1) = 1
    by_cases hwv : w = v
    · subst hwv; simp
    · simp [hwv]
  map_mul' g₁ g₂ := by
    classical
    apply Subtype.ext
    funext w
    change (if h : w = v then h ▸ (g₁ * g₂) else 1) =
      (if h : w = v then h ▸ g₁ else 1) * (if h : w = v then h ▸ g₂ else 1)
    by_cases hwv : w = v
    · subst hwv; simp
    · simp [hwv]

private theorem continuous_restrictedPlaceGLEmbed (n : ℕ) (v : Place K) :
    Continuous (restrictedPlaceGLEmbed n v) := by
  classical
  refine continuous_iff_continuousAt.mpr fun g₀ => ?_
  apply (RProd.tendsto_iff (fun w => by
    cases w with
    | inf u => rw [placeGLSubgroup_inf, Subgroup.coe_top]; exact isOpen_univ
    | fin u => simpa only [placeGLSubgroup_fin] using finitePlaceIntegralSubgroup_isOpen n u)).mpr
  refine ⟨fun w => ?_, {v}ᶜ, (Set.finite_singleton v).compl_mem_cofinite, ?_⟩
  · by_cases hwv : w = v
    · subst hwv
      have heq : (fun g : PlaceGL n w => restrictedPlaceGLEmbed n w g w) = id := by
        funext g
        change (if h : w = w then h ▸ g else 1) = g
        simp
      have h0 : restrictedPlaceGLEmbed n w g₀ w = g₀ := congrFun heq g₀
      rw [heq, h0]
      exact tendsto_id
    · have heq : (fun g : PlaceGL n v => restrictedPlaceGLEmbed n v g w) = fun _ => 1 := by
        funext g
        change (if h : w = v then h ▸ g else 1) = 1
        simp [hwv]
      have h0 : restrictedPlaceGLEmbed n v g₀ w = 1 := congrFun heq g₀
      rw [heq, h0]
      exact tendsto_const_nhds
  · refine Filter.Eventually.of_forall fun g w hw => ?_
    have hwv : w ≠ v := by simpa using hw
    change (if h : w = v then h ▸ g else 1) ∈ placeGLSubgroup n w
    simp [hwv, (placeGLSubgroup n w).one_mem]

/-- Canonical single-place inclusion `PlaceGL n v →* AdelicGL n K` sending `g_v`
to the adelic matrix equal to `g_v` at `v` and `1` at all places `w ≠ v`. -/
def placeGLEmbed (n : ℕ) (v : Place K) : PlaceGL n v →* AdelicGL n K :=
  (adelicGLRestrictedProductEquiv n K).symm.toMonoidHom.comp (restrictedPlaceGLEmbed n v)

theorem continuous_placeGLEmbed (n : ℕ) (v : Place K) :
    Continuous (placeGLEmbed n v) :=
  (adelicGLRestrictedProductEquiv n K).symm.continuous.comp
    (continuous_restrictedPlaceGLEmbed n v)

@[simp] theorem adelicGLEval_placeGLEmbed_same (n : ℕ) (v : Place K) (g : PlaceGL n v) :
    adelicGLEval n v (placeGLEmbed n v g) = g := by
  classical
  have heval : adelicGLEval n v (placeGLEmbed n v g) =
      adelicGLRestrictedProductEquiv n K (placeGLEmbed n v g) v := rfl
  rw [heval, placeGLEmbed, MonoidHom.comp_apply]
  change (adelicGLRestrictedProductEquiv n K
    ((adelicGLRestrictedProductEquiv n K).symm (restrictedPlaceGLEmbed n v g))) v = g
  rw [(adelicGLRestrictedProductEquiv n K).apply_symm_apply]
  change (if h : v = v then h ▸ g else 1) = g
  simp

@[simp] theorem adelicGLEval_placeGLEmbed_ne (n : ℕ) {v w : Place K} (hwv : w ≠ v)
    (g : PlaceGL n v) :
    adelicGLEval n w (placeGLEmbed n v g) = 1 := by
  classical
  have heval : adelicGLEval n w (placeGLEmbed n v g) =
      adelicGLRestrictedProductEquiv n K (placeGLEmbed n v g) w := rfl
  rw [heval, placeGLEmbed, MonoidHom.comp_apply]
  change (adelicGLRestrictedProductEquiv n K
    ((adelicGLRestrictedProductEquiv n K).symm (restrictedPlaceGLEmbed n v g))) w = 1
  rw [(adelicGLRestrictedProductEquiv n K).apply_symm_apply]
  change (if h : w = v then h ▸ g else 1) = 1
  simp [hwv]

@[simp] theorem placeGLEmbed_apply_entry_eq_single (n : ℕ) (v : Place K)
    (g : PlaceGL n v) (i j : Fin n) (hij : i ≠ j) :
    (placeGLEmbed n v g) i j = Adele.single v (g i j) := by
  apply Adele.ext
  intro w
  change (adelicGLEval n w (placeGLEmbed n v g)).val i j = Adele.single v (g i j) w
  rcases eq_or_ne w v with rfl | hwv
  · rw [Adele.single_same]
    exact congrArg (fun M : PlaceGL n w => M.val i j) (adelicGLEval_placeGLEmbed_same n w g)
  · rw [Adele.single_ne hwv]
    have h1 := congrArg (fun M : PlaceGL n w => M.val i j) (adelicGLEval_placeGLEmbed_ne n hwv g)
    simpa [Matrix.one_apply_ne hij] using h1

end RationalLattice

section Mirabolic

/-- A matrix is mirabolic if every maximal-index row equals the corresponding
row of the identity matrix (vacuous for `n = 0`, and fixing the bottom row
`Fin.last m` for `n = m + 1`). -/
def IsMirabolicMatrix {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ ⦃i : Fin n⦄, (∀ k : Fin n, k ≤ i) → ∀ j : Fin n, A i j = (1 : Matrix (Fin n) (Fin n) R) i j

theorem isMirabolicMatrix_one (n : ℕ) (R : Type*) [CommRing R] :
    IsMirabolicMatrix (1 : Matrix (Fin n) (Fin n) R) :=
  fun _ _ _ => rfl

theorem IsMirabolicMatrix.mul {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R}
    (ha : IsMirabolicMatrix A) (hb : IsMirabolicMatrix B) :
    IsMirabolicMatrix (A * B) := by
  intro i hi j
  rw [Matrix.mul_apply]
  have hrow : ∀ k : Fin n, A i k * B k j = (1 : Matrix (Fin n) (Fin n) R) i k * B k j :=
    fun k => by rw [ha hi k]
  simp_rw [hrow, ← Matrix.mul_apply, Matrix.one_mul]
  exact hb hi j

/-- The mirabolic subgroup `P_n(R) ≤ GL_n(R)` of invertible matrices whose
bottom row coincides with the bottom row of `1`. -/
def mirabolicSubgroup (n : ℕ) (R : Type*) [CommRing R] :
    Subgroup (GeneralLinearGroup (Fin n) R) where
  carrier := {g | IsMirabolicMatrix g.val}
  one_mem' := isMirabolicMatrix_one n R
  mul_mem' := IsMirabolicMatrix.mul
  inv_mem' {g} hg := by
    intro i hi j
    have h1 : ((1 : Matrix (Fin n) (Fin n) R) * (g⁻¹).val) i j = (g⁻¹).val i j := by
      rw [Matrix.one_mul]
    rw [← h1, Matrix.mul_apply]
    have hrow : ∀ k : Fin n,
        (1 : Matrix (Fin n) (Fin n) R) i k * (g⁻¹).val k j = g.val i k * (g⁻¹).val k j :=
      fun k => by rw [hg hi k]
    simp_rw [hrow, ← Matrix.mul_apply]
    exact congrFun (congrFun g.val_inv i) j

theorem mem_mirabolicSubgroup_iff {n : ℕ} {R : Type*} [CommRing R]
    (g : GeneralLinearGroup (Fin n) R) :
    g ∈ mirabolicSubgroup n R ↔ IsMirabolicMatrix g.val := Iff.rfl

@[simp] theorem mem_mirabolicSubgroup_succ {m : ℕ} {R : Type*} [CommRing R]
    (g : GeneralLinearGroup (Fin (m + 1)) R) :
    g ∈ mirabolicSubgroup (m + 1) R ↔
      ∀ j : Fin (m + 1), g (Fin.last m) j = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (Fin.last m) j := by
  rw [mem_mirabolicSubgroup_iff, IsMirabolicMatrix]
  constructor
  · intro h j
    exact h Fin.le_last j
  · intro h i hi j
    have hil : i = Fin.last m := le_antisymm (Fin.le_last i) (hi (Fin.last m))
    subst hil
    exact h j

/-- The maximal upper unipotent subgroup `Gn.N n R` is contained in `mirabolicSubgroup n R`. -/
theorem N_le_mirabolicSubgroup (n : ℕ) (R : Type*) [CommRing R] :
    Gn.N n R ≤ mirabolicSubgroup n R := by
  intro g hg i hi j
  exact (Gn.mem_N g).mp hg (hi j)

theorem diag_mem_mirabolicSubgroup_of_last_eq_one {m : ℕ} {R : Type*} [CommRing R]
    {a : Fin (m + 1) → Rˣ} (ha : a (Fin.last m) = 1) :
    Gn.diag a ∈ mirabolicSubgroup (m + 1) R := by
  rw [mem_mirabolicSubgroup_succ]
  intro j
  rw [Gn.val_diag, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : Fin.last m = j
  · subst h
    simp [ha]
  · simp [h]

theorem perm_mem_mirabolicSubgroup_of_apply_last {m : ℕ} {R : Type*} [CommRing R]
    {w : Equiv.Perm (Fin (m + 1))} (hw : w (Fin.last m) = Fin.last m) :
    Gn.perm R w ∈ mirabolicSubgroup (m + 1) R := by
  rw [mem_mirabolicSubgroup_succ]
  intro j
  rw [Gn.perm_apply, Matrix.one_apply]
  have heq : (Fin.last m = w j) ↔ (Fin.last m = j) := by
    constructor
    · intro h
      exact w.injective (hw.trans h)
    · rintro rfl
      exact hw.symm
  simp [heq]

/-- The single adjacent Weyl transposition exchanging the last two indices `m` and `m + 1`. -/
abbrev lastAdjacentSwap (m : ℕ) : Equiv.Perm (Fin (m + 2)) :=
  Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1))

/-- Over any field `F` and in every rank `m + 2 ≥ 2`, the mirabolic subgroup
`mirabolicSubgroup (m + 2) F` together with the single adjacent Weyl swap
`Gn.perm F (lastAdjacentSwap m)` generates all of `GL_{m+2}(F)` via the Bruhat
decomposition `Gn.bruhat` (compare the rank-two `P_F` and `w` generation step in
the proof of Theorem 11.3 of Jacquet–Langlands, *Automorphic Forms on GL(2)*,
LNM 114 (1970), §11, and the mirabolic generation remarks in
Cogdell–Piatetski-Shapiro, *Publ. Math. IHÉS* 79 (1994), pp. 181, 189). -/
theorem mirabolic_and_lastSwap_closure_eq_top (m : ℕ) (F : Type*) [Field F] :
    Subgroup.closure
      ((mirabolicSubgroup (m + 2) F : Set (GeneralLinearGroup (Fin (m + 2)) F)) ∪
        {Gn.perm F (lastAdjacentSwap m)}) = ⊤ := by
  let P := mirabolicSubgroup (m + 2) F
  let p : Fin (m + 2) := Fin.castSucc (Fin.last m)
  let q : Fin (m + 2) := Fin.last (m + 1)
  have hpq : p ≠ q := by
    intro h
    have hv := congrArg Fin.val h
    simp [p, q] at hv
  let s : Equiv.Perm (Fin (m + 2)) := lastAdjacentSwap m
  let ws : GeneralLinearGroup (Fin (m + 2)) F := Gn.perm F s
  let H := Subgroup.closure ((P : Set (GeneralLinearGroup (Fin (m + 2)) F)) ∪ {ws})
  have hP_le : P ≤ H := fun x hx => Subgroup.subset_closure (Or.inl hx)
  have hws_mem : ws ∈ H := Subgroup.subset_closure (Or.inr rfl)
  have hN_le : Gn.N (m + 2) F ≤ H := (N_le_mirabolicSubgroup (m + 2) F).trans hP_le
  have hperm_mem : ∀ w : Equiv.Perm (Fin (m + 2)), Gn.perm F w ∈ H := by
    intro w
    let i₀ : Fin (m + 2) := w.symm q
    by_cases hiq : i₀ = q
    · have hwq : w q = q := by
        have h1 : w i₀ = q := w.apply_symm_apply q
        rwa [hiq] at h1
      exact hP_le (perm_mem_mirabolicSubgroup_of_apply_last hwq)
    · let τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap i₀ p
      have hτq : τ q = q := Equiv.swap_apply_of_ne_of_ne (Ne.symm hiq) hpq.symm
      have hτ_mem : Gn.perm F τ ∈ H :=
        hP_le (perm_mem_mirabolicSubgroup_of_apply_last hτq)
      let w₀ : Equiv.Perm (Fin (m + 2)) := w * τ * s
      have hw₀q : w₀ q = q := by
        change w (τ (s q)) = q
        have hsq : s q = p := Equiv.swap_apply_right p q
        have hτp : τ p = i₀ := Equiv.swap_apply_right i₀ p
        rw [hsq, hτp]
        exact w.apply_symm_apply q
      have hw₀_mem : Gn.perm F w₀ ∈ H :=
        hP_le (perm_mem_mirabolicSubgroup_of_apply_last hw₀q)
      have hw_eq : w = w₀ * s * τ := by
        apply Equiv.ext
        intro k
        change w k = w (τ (s (s (τ k))))
        simp [s, τ]
      rw [hw_eq, map_mul, map_mul]
      exact H.mul_mem (H.mul_mem hw₀_mem hws_mem) hτ_mem
  have hdiag_mem : ∀ a : Fin (m + 2) → Fˣ, Gn.diag a ∈ H := by
    intro a
    let d₁ : Fin (m + 2) → Fˣ := fun i => if i = q then 1 else a i
    have hd₁_mem : Gn.diag d₁ ∈ H :=
      hP_le (diag_mem_mirabolicSubgroup_of_last_eq_one (by simp [d₁, q]))
    let d₃ : Fin (m + 2) → Fˣ := fun i => if i = p then a q else 1
    have hd₃_mem : Gn.diag d₃ ∈ H :=
      hP_le (diag_mem_mirabolicSubgroup_of_last_eq_one (by simp [d₃, q, hpq.symm]))
    have hconj_mem : ws * Gn.diag d₃ * ws⁻¹ ∈ H :=
      H.mul_mem (H.mul_mem hws_mem hd₃_mem) (H.inv_mem hws_mem)
    have hfactor : Gn.diag a = Gn.diag d₁ * (ws * Gn.diag d₃ * ws⁻¹) := by
      apply Units.ext
      refine Matrix.ext fun i j => ?_
      rw [Units.val_mul, Gn.val_diag, Gn.val_diag]
      have hconj_apply : ∀ r c : Fin (m + 2),
          (ws * Gn.diag d₃ * ws⁻¹) r c =
            (Matrix.diagonal fun k : Fin (m + 2) => (if k = q then a q else 1 : Fˣ).val) r c := by
        intro r c
        rw [Gn.perm_mul_mul_inv, Gn.val_diag, Matrix.diagonal_apply, Matrix.diagonal_apply]
        have hs_eq : (s.symm r = s.symm c) ↔ (r = c) := s.symm.injective.eq_iff
        by_cases hrc : r = c
        · subst hrc
          simp only [↓reduceIte, d₃]
          have hsp : (s.symm r = p) ↔ (r = q) := by
            rw [Equiv.symm_apply_eq]
            change (r = Equiv.swap p q p) ↔ (r = q)
            rw [Equiv.swap_apply_left]
          by_cases hrq : r = q
          · rw [ite_eq_left (hsp.mpr hrq), ite_eq_left hrq]
          · rw [ite_eq_right (mt hsp.mp hrq), ite_eq_right hrq]
        · have hne : s.symm r ≠ s.symm c := fun h => hrc (hs_eq.mp h)
          simp [hrc, hne]
      have hconj_mat : (ws * Gn.diag d₃ * ws⁻¹).val =
          Matrix.diagonal fun k : Fin (m + 2) => (if k = q then a q else 1 : Fˣ).val :=
        Matrix.ext hconj_apply
      rw [hconj_mat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        by_cases hiq : i = q <;> simp [d₁, hiq]
      · simp [hij]
    rw [hfactor]
    exact H.mul_mem hd₁_mem hconj_mem
  rw [eq_top_iff]
  intro g _
  obtain ⟨x, hx, y, hy, a, w, rfl⟩ := Gn.bruhat g
  exact H.mul_mem (H.mul_mem (H.mul_mem (hN_le hx) (hdiag_mem a)) (hperm_mem w)) (hN_le hy)

/-- The standard `SL_2`-Weyl element `w₂ = ((0, 1), (-1, 0))` in `GL_2(R)`. -/
def weylElement2 (R : Type*) [CommRing R] : GeneralLinearGroup (Fin 2) R :=
  Gn.perm R (lastAdjacentSwap 0) * Gn.diag ![-1, 1]

@[simp] theorem weylElement2_apply_zero_zero (R : Type*) [CommRing R] :
    weylElement2 R 0 0 = 0 := by
  simp [weylElement2, lastAdjacentSwap, Units.val_mul, Gn.val_diag, Gn.perm_apply]

@[simp] theorem weylElement2_apply_zero_one (R : Type*) [CommRing R] :
    weylElement2 R 0 1 = 1 := by
  simp [weylElement2, lastAdjacentSwap, Units.val_mul, Gn.val_diag, Gn.perm_apply]

@[simp] theorem weylElement2_apply_one_zero (R : Type*) [CommRing R] :
    weylElement2 R 1 0 = -1 := by
  simp [weylElement2, lastAdjacentSwap, Units.val_mul, Gn.val_diag, Gn.perm_apply]

@[simp] theorem weylElement2_apply_one_one (R : Type*) [CommRing R] :
    weylElement2 R 1 1 = 0 := by
  simp [weylElement2, lastAdjacentSwap, Units.val_mul, Gn.val_diag, Gn.perm_apply]

/-- Over any field `F`, `mirabolicSubgroup 2 F` together with `weylElement2 F`
generates `GL_2(F)` (used in the proof of Theorem 11.3 of Jacquet–Langlands,
*Automorphic Forms on GL(2)*, LNM 114 (1970), §11). -/
theorem mirabolic2_and_weyl2_closure_eq_top (F : Type*) [Field F] :
    Subgroup.closure
      ((mirabolicSubgroup 2 F : Set (GeneralLinearGroup (Fin 2) F)) ∪
        {weylElement2 F}) = ⊤ := by
  let H := Subgroup.closure
    ((mirabolicSubgroup 2 F : Set (GeneralLinearGroup (Fin 2) F)) ∪ {weylElement2 F})
  rw [eq_top_iff, ← mirabolic_and_lastSwap_closure_eq_top 0 F, Subgroup.closure_le]
  intro g hg
  rcases hg with hgP | hgw
  · exact Subgroup.subset_closure (Or.inl hgP)
  · rw [Set.mem_singleton_iff.mp hgw]
    have hd : Gn.diag (![-1, 1] : Fin 2 → Fˣ) ∈ H :=
      Subgroup.subset_closure (Or.inl (diag_mem_mirabolicSubgroup_of_last_eq_one rfl))
    have hw : weylElement2 F ∈ H := Subgroup.subset_closure (Or.inr rfl)
    have heq : Gn.perm F (lastAdjacentSwap 0) = weylElement2 F * (Gn.diag ![-1, 1])⁻¹ := by
      simp [weylElement2]
    rw [heq]
    exact H.mul_mem hw (H.inv_mem hd)

end Mirabolic

end TruthMines.Core.NumberTheory.Automorphic
