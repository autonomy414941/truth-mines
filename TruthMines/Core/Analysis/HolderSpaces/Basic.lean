/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.HolderSpaces.JetGraph
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # The function interface and norm of bounded Hölder spaces

Every member of the closed jet graph corresponds to exactly one genuine
`C^m` function with bounded Fréchet derivatives and bounded top Hölder
seminorm, and conversely. The inherited norm is the ordinary maximum
of the derivative sup norms and the Hölder seminorm.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace TruthMines.Core.Analysis.HolderSpaces

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
/-- An upper bound on the ordinary Hölder difference quotient is
equivalent to Mathlib's Hölder-continuity predicate. -/
theorem holderWith_iff_differenceQuotient_le (C α : ℝ≥0) (f : E → F) :
    HolderWith C α f ↔
      ∀ z : OffDiagonal E, ‖differenceQuotient E F α f z‖ ≤ (C : ℝ) := by
  constructor
  · intro h z
    have hp : 0 < dist z.val.1 z.val.2 ^ (α : ℝ) :=
      Real.rpow_pos_of_pos (dist_pos.mpr z.property) _
    have hh : ‖f z.val.1 - f z.val.2‖ ≤ (C : ℝ) * dist z.val.1 z.val.2 ^ (α : ℝ) := by
      simpa only [dist_eq_norm] using h.dist_le z.val.1 z.val.2
    rw [differenceQuotient, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ hp).mpr hh
  · intro h x y
    have hh : dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (α : ℝ) := by
      by_cases hxy : x = y
      · subst y
        simp only [dist_self]
        positivity
      · have hp : 0 < dist x y ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
        have hq := h ⟨(x, y), hxy⟩
        change ‖(dist x y ^ (α : ℝ))⁻¹ • (f x - f y)‖ ≤ _ at hq
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), mul_comm,
          ← div_eq_mul_inv] at hq
        rw [dist_eq_norm]
        exact (div_le_iff₀ hp).mp hq
    have hnn : nndist (f x) (f y) ≤ C * nndist x y ^ (α : ℝ) := by
      exact_mod_cast hh
    rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
      ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    exact hnn

/-- Ordinary global bounded Hölder regularity, stated using Mathlib's
Fréchet derivatives and Hölder continuity. A single bound suffices since
there are only finitely many derivative orders. -/
def HasBoundedHolder (m : ℕ) (α : ℝ≥0) (f : E → F) : Prop :=
  ContDiff ℝ m f ∧ ∃ C : ℝ≥0,
    (∀ n : ℕ, n ≤ m → ∀ x : E, ‖iteratedFDeriv ℝ n f x‖ ≤ (C : ℝ)) ∧
    HolderWith C α (iteratedFDeriv ℝ m f)

namespace BoundedHolder

variable {m : ℕ} {α : ℝ≥0}

/-- Recover the original function from the zeroth jet. -/
def toFun (u : BoundedHolder E F m α) : E → F :=
  fun x => continuousMultilinearCurryFin0 ℝ E F (u.val.1 0 x)

/-- Each component of the stored jet is the actual iterated Fréchet
derivative of the underlying function. -/
theorem iteratedFDeriv_eq_jet_toFun (u : BoundedHolder E F m α) (j : Fin (m + 1)) :
    iteratedFDeriv ℝ j.val u.toFun = (u.val.1 j : E → DerivativeValue E F j.val) := by
  have hi : ∀ n : ℕ, ∀ h : n ≤ m,
      iteratedFDeriv ℝ n u.toFun =
        (u.val.1 ⟨n, Nat.lt_succ_of_le h⟩ : E → DerivativeValue E F n) := by
    intro n
    induction n with
    | zero =>
      intro h
      rw [iteratedFDeriv_zero_eq_comp]
      funext x
      change (continuousMultilinearCurryFin0 ℝ E F).symm
        (continuousMultilinearCurryFin0 ℝ E F (u.val.1 0 x)) = _
      exact LinearIsometryEquiv.symm_apply_apply _ _
    | succ n ih =>
      intro hn
      let i : Fin m := ⟨n, by omega⟩
      have he : (fun y => u.val.1 i.castSucc y) = iteratedFDeriv ℝ n u.toFun :=
        (ih (by omega)).symm
      funext x
      have hd := u.property.1 i x
      rw [he] at hd
      have hder := hd.fderiv
      rw [fderiv_iteratedFDeriv, Function.comp_apply] at hder
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).injective hder
  exact hi j.val (by omega)

/-- The underlying function of every member is genuinely C^m. -/
theorem contDiff_toFun (u : BoundedHolder E F m α) : ContDiff ℝ m u.toFun := by
  apply contDiff_nat_iff_continuous_differentiable.2
  constructor
  · intro n hn
    rw [iteratedFDeriv_eq_jet_toFun u ⟨n, Nat.lt_succ_of_le hn⟩]
    exact (u.val.1 ⟨n, Nat.lt_succ_of_le hn⟩).continuous
  · intro n hn x
    let j : Fin m := ⟨n, hn⟩
    have hh : iteratedFDeriv ℝ n u.toFun =
        (u.val.1 j.castSucc : E → DerivativeValue E F n) :=
      iteratedFDeriv_eq_jet_toFun u j.castSucc
    rw [hh]
    exact (u.property.1 j x).differentiableAt

/-- Equality in the Banach space is equality of the underlying functions. -/
theorem toFun_injective : Function.Injective (toFun (E := E) (F := F) (m := m) (α := α)) := by
  intro u v hfun
  apply Subtype.ext
  apply Prod.ext
  · funext j
    apply BoundedContinuousFunction.ext
    intro x
    have hu := congrFun (iteratedFDeriv_eq_jet_toFun u j) x
    have hv := congrFun (iteratedFDeriv_eq_jet_toFun v j) x
    rw [← hu, ← hv, hfun]
  · apply BoundedContinuousFunction.ext
    intro z
    rw [u.property.2 z, v.property.2 z]
    congr 1
    rw [← iteratedFDeriv_eq_jet_toFun u (Fin.last m), ← iteratedFDeriv_eq_jet_toFun v (Fin.last m), hfun]

instance : FunLike (BoundedHolder E F m α) E F where
  coe := toFun
  coe_injective := toFun_injective

/-- The underlying function is genuinely C^m. -/
theorem contDiff (u : BoundedHolder E F m α) : ContDiff ℝ m (u : E → F) :=
  contDiff_toFun u

/-- The actual derivative, expressed in the function interface. -/
theorem iteratedFDeriv_eq_jet (u : BoundedHolder E F m α) (j : Fin (m + 1)) :
    iteratedFDeriv ℝ j.val (u : E → F) = (u.val.1 j : E → DerivativeValue E F j.val) :=
  iteratedFDeriv_eq_jet_toFun u j

theorem iteratedFDeriv_eq_topJet (u : BoundedHolder E F m α) :
    iteratedFDeriv ℝ m (u : E → F) = (u.val.1 (Fin.last m) : E → DerivativeValue E F m) :=
  iteratedFDeriv_eq_jet u (Fin.last m)

@[ext] theorem ext {u v : BoundedHolder E F m α} (h : ∀ x : E, u x = v x) : u = v :=
  DFunLike.ext u v h

@[simp] theorem zero_apply (x : E) : (0 : BoundedHolder E F m α) x = 0 := by
  change continuousMultilinearCurryFin0 ℝ E F 0 = 0
  exact map_zero _

@[simp] theorem add_apply (u v : BoundedHolder E F m α) (x : E) :
    (u + v) x = u x + v x := by
  exact (continuousMultilinearCurryFin0 ℝ E F).map_add _ _

@[simp] theorem smul_apply (c : ℝ) (u : BoundedHolder E F m α) (x : E) :
    (c • u) x = c • u x := by
  exact (continuousMultilinearCurryFin0 ℝ E F).map_smul _ _

/-- The inherited max norm is bounded by C exactly when all derivative
sup norms and the top Hölder seminorm are bounded by C. -/
theorem norm_le_iff (u : BoundedHolder E F m α) (C : ℝ≥0) :
    ‖u‖ ≤ (C : ℝ) ↔
      (∀ n : ℕ, n ≤ m → ∀ x : E, ‖iteratedFDeriv ℝ n (u : E → F) x‖ ≤ (C : ℝ)) ∧
      HolderWith C α (iteratedFDeriv ℝ m (u : E → F)) := by
  change ‖u.val‖ ≤ (C : ℝ) ↔ _
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg C.coe_nonneg,
    BoundedContinuousFunction.norm_le C.coe_nonneg]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro n hn x
      rw [iteratedFDeriv_eq_jet u ⟨n, Nat.lt_succ_of_le hn⟩]
      exact (BoundedContinuousFunction.norm_le C.coe_nonneg).1 (h.1 ⟨n, Nat.lt_succ_of_le hn⟩) x
    · apply (holderWith_iff_differenceQuotient_le C α _).2
      intro z
      rw [iteratedFDeriv_eq_topJet u, ← u.property.2 z]
      exact h.2 z
  · intro h
    constructor
    · intro j
      apply (BoundedContinuousFunction.norm_le C.coe_nonneg).2
      intro x
      rw [← iteratedFDeriv_eq_jet u j]
      exact h.1 j.val (by omega) x
    · intro z
      rw [u.property.2 z, ← iteratedFDeriv_eq_topJet u]
      exact (holderWith_iff_differenceQuotient_le C α _).1 h.2 z

/-- Every member has actual bounded Hölder regularity. -/
theorem hasBoundedHolder (u : BoundedHolder E F m α) : HasBoundedHolder m α (u : E → F) :=
  ⟨u.contDiff, ‖u‖₊, (u.norm_le_iff ‖u‖₊).1 le_rfl⟩

/-- The stored difference quotient has precisely the least native Hölder
constant, rather than merely an upper bound. -/
theorem norm_topQuotient (u : BoundedHolder E F m α) :
    ‖u.val.2‖₊ = nnHolderNorm α (iteratedFDeriv ℝ m (u : E → F)) := by
  have hH : HolderWith ‖u.val.2‖₊ α (iteratedFDeriv ℝ m (u : E → F)) := by
    apply (holderWith_iff_differenceQuotient_le _ α _).2
    intro z
    rw [iteratedFDeriv_eq_topJet u, ← u.property.2 z]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).1 le_rfl z
  apply le_antisymm _ hH.nnholderNorm_le
  apply (BoundedContinuousFunction.nnnorm_le _ _).2
  intro z
  rw [u.property.2 z, ← iteratedFDeriv_eq_topJet u]
  exact_mod_cast (holderWith_iff_differenceQuotient_le _ α _).1 hH.memHolder.holderWith z

/-- The norm is the maximum of the sup norms of the derivatives of
orders zero through m and the actual top Hölder seminorm. -/
theorem norm_eq_max (u : BoundedHolder E F m α) :
    ‖u‖ = max
      (↑(Finset.univ.sup fun j : Fin (m+1) =>
        ⨆ x : E, ‖iteratedFDeriv ℝ j.val (u : E → F) x‖₊) : ℝ)
      (nnHolderNorm α (iteratedFDeriv ℝ m (u : E → F)) : ℝ) := by
  change ‖u.val‖ = _
  have hJ : ‖u.val.1‖ = (↑(Finset.univ.sup fun j : Fin (m+1) =>
        ⨆ x : E, ‖iteratedFDeriv ℝ j.val (u : E → F) x‖₊) : ℝ) := by
    rw [Pi.norm_def]
    congr 2
    funext j
    rw [BoundedContinuousFunction.nnnorm_eq_iSup_nnnorm, iteratedFDeriv_eq_jet]
  rw [Prod.norm_def, hJ, ← norm_topQuotient u]
  rw [coe_nnnorm]

/-- Point evaluation has operator norm at most one. -/
theorem norm_apply_le (u : BoundedHolder E F m α) (x : E) : ‖u x‖ ≤ ‖u‖ := by
  have h := (u.norm_le_iff ‖u‖₊).1 le_rfl
  simpa only [norm_iteratedFDeriv_zero, coe_nnnorm] using h.1 0 (Nat.zero_le _) x

/-- Continuous linear evaluation at a point. -/
def evalCLM (x : E) : BoundedHolder E F m α →L[ℝ] F :=
  ({ toFun := fun u => u x
     map_add' := fun u v => add_apply u v x
     map_smul' := fun c u => smul_apply c u x } : BoundedHolder E F m α →ₗ[ℝ] F).mkContinuous 1
    (by intro u; simpa using u.norm_apply_le x)

@[simp] theorem evalCLM_apply (x : E) (u : BoundedHolder E F m α) :
    evalCLM (E := E) (F := F) (m := m) (α := α) x u = u x := rfl

theorem norm_evalCLM_le (x : E) :
    ‖evalCLM (E := E) (F := F) (m := m) (α := α) x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun u => by simpa only [evalCLM_apply, one_mul] using norm_apply_le u x)

/-- Construct a member from a genuine C^m function with a uniform
derivative bound and a Hölder constant for the top derivative. -/
def ofBound (f : E → F) (hf : ContDiff ℝ m f) (C : ℝ≥0)
    (hJ : ∀ n : ℕ, n ≤ m → ∀ x : E, ‖iteratedFDeriv ℝ n f x‖ ≤ (C : ℝ))
    (hH : HolderWith C α (iteratedFDeriv ℝ m f)) : BoundedHolder E F m α := by
  let J (j : Fin (m + 1)) : E →ᵇ DerivativeValue E F j.val :=
    BoundedContinuousFunction.ofNormedAddCommGroup (iteratedFDeriv ℝ j.val f)
      (hf.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ j.isLt)) C
      (hJ _ (by omega))
  let Q : OffDiagonal E →ᵇ DerivativeValue E F m :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (differenceQuotient E (DerivativeValue E F m) α (iteratedFDeriv ℝ m f))
      (continuous_differenceQuotient α hf.continuous_iteratedFDeriv') C
      ((holderWith_iff_differenceQuotient_le C α _).1 hH)
  refine ⟨(J,Q), ?_⟩
  constructor
  · intro j x
    have hd := ((hf.differentiable_iteratedFDeriv (m := j.val)
      (by exact_mod_cast j.isLt)) x).hasFDerivAt
    rw [fderiv_iteratedFDeriv, Function.comp_apply] at hd
    exact hd
  · intro z
    rfl

/-- The constructor returns the original underlying function. -/
@[simp] theorem coe_ofBound (f : E → F) (hf : ContDiff ℝ m f) (C : ℝ≥0)
    (hJ : ∀ n : ℕ, n ≤ m → ∀ x : E, ‖iteratedFDeriv ℝ n f x‖ ≤ (C : ℝ))
    (hH : HolderWith C α (iteratedFDeriv ℝ m f)) :
    (ofBound f hf C hJ hH : E → F) = f := by
  funext x
  change continuousMultilinearCurryFin0 ℝ E F (iteratedFDeriv ℝ 0 f x) = f x
  rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]

/-- The constructor preserves the usual sup/Hölder norm bound. -/
theorem norm_ofBound_le (f : E → F) (hf : ContDiff ℝ m f) (C : ℝ≥0)
    (hJ : ∀ n : ℕ, n ≤ m → ∀ x : E, ‖iteratedFDeriv ℝ n f x‖ ≤ (C : ℝ))
    (hH : HolderWith C α (iteratedFDeriv ℝ m f)) :
    ‖ofBound f hf C hJ hH‖ ≤ (C : ℝ) := by
  apply (norm_le_iff _ C).2
  rw [coe_ofBound]
  exact ⟨hJ, hH⟩

/-- Ordinary bounded Hölder functions can be regarded canonically as
elements of the Banach space. -/
def ofFun (f : E → F) (h : HasBoundedHolder m α f) : BoundedHolder E F m α :=
  ofBound f h.1 h.2.choose h.2.choose_spec.1 h.2.choose_spec.2

@[simp] theorem coe_ofFun (f : E → F) (h : HasBoundedHolder m α f) :
    (ofFun f h : E → F) = f :=
  coe_ofBound _ _ _ _ _

@[simp] theorem ofFun_coe (u : BoundedHolder E F m α) :
    ofFun u u.hasBoundedHolder = u := by
  ext x
  exact congrFun (coe_ofFun u u.hasBoundedHolder) x

private theorem const_bound_data (c : F) :
    (∀ n : ℕ, n ≤ m → ∀ x : E, ‖iteratedFDeriv ℝ n (fun _ : E => c) x‖ ≤ ‖c‖) ∧
    HolderWith ‖c‖₊ α (iteratedFDeriv ℝ m (fun _ : E => c)) := by
  constructor
  · intro n hn x
    cases n with
    | zero => simp
    | succ n => simp [iteratedFDeriv_succ_const]
  · cases m with
    | zero =>
      rw [iteratedFDeriv_zero_eq_comp]
      exact HolderWith.const
    | succ m =>
      rw [iteratedFDeriv_succ_const]
      exact HolderWith.const

/-- The bounded Hölder function that is constantly c. -/
@[no_expose] def const (c : F) : BoundedHolder E F m α :=
  ofBound (fun _ => c) contDiff_const ‖c‖₊ (const_bound_data (E := E) (m := m) (α := α) c).1
    (const_bound_data (E := E) (m := m) (α := α) c).2

@[simp] theorem const_apply (c : F) (x : E) : (const (E := E) (m := m) (α := α) c) x = c :=
  congrFun (coe_ofBound _ _ _ _ _) x

@[simp] theorem norm_const (c : F) : ‖const (E := E) (m := m) (α := α) c‖ = ‖c‖ := by
  refine le_antisymm ?_ ?_
  · unfold const
    simpa only [coe_nnnorm] using
      norm_ofBound_le (m := m) (α := α) (fun _ : E => c) contDiff_const ‖c‖₊
        (const_bound_data (E := E) (m := m) (α := α) c).1
        (const_bound_data (E := E) (m := m) (α := α) c).2
  · simpa only [const_apply] using norm_apply_le (const (E := E) (m := m) (α := α) c) (0 : E)

/-- The graph representation is equivalent to the ordinary class of
bounded Hölder functions, with no extra jet choices. -/
def functionEquiv : BoundedHolder E F m α ≃ {f : E → F // HasBoundedHolder m α f} where
  toFun u := ⟨u, u.hasBoundedHolder⟩
  invFun f := ofFun f f.property
  left_inv := ofFun_coe
  right_inv _ := Subtype.ext (coe_ofFun _ _)

end BoundedHolder

end TruthMines.Core.Analysis.HolderSpaces
end
