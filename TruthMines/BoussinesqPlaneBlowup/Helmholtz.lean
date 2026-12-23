import TruthMines.BoussinesqPlaneBlowup.ShiftLimit
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# The projection onto divergence-free fields

`H₀` is a Hilbert space with translations, for example the square integrable functions on the
label space. Two directions `e₁`, `e₂` play the role of the two partial derivatives. The
orthogonal projection onto the complement of the gradients commutes with translations; on smooth
vectors its range is divergence free, and the remainder is curl free.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [Shift H₀]

theorem inner_shift (v : Shifts) (x y : H₀) : ⟪shift v x, shift v y⟫ = ⟪x, y⟫ :=
  (shift v).inner_map_map x y

/-- Derivatives are skew-adjoint. -/
theorem inner_dir {x y : H₀} (hx : IsSmooth x) (hy : IsSmooth y) (e : Shifts) :
    ⟪dir e x, y⟫ = -⟪x, dir e y⟫ := by
  have h1 : HasFDerivAt (fun v => ⟪orb x v, orb y v⟫)
      ((fderivInnerCLM ℝ (orb x 0, orb y 0)).comp
        ((fderiv ℝ (orb x) 0).prod (fderiv ℝ (orb y) 0))) 0 :=
    (hx.hasFDerivAt 0).inner ℝ (hy.hasFDerivAt 0)
  have h2 : HasFDerivAt (fun v => ⟪orb x v, orb y v⟫) (0 : Shifts →L[ℝ] ℝ) 0 := by
    have h3 : (fun v => ⟪orb x v, orb y v⟫) = fun _ => ⟪x, y⟫ :=
      funext fun v => inner_shift v x y
    rw [h3]; exact hasFDerivAt_const _ _
  have h4 := congrArg (fun L : Shifts →L[ℝ] ℝ => L e) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    orb_zero, zero_apply] at h4
  change ⟪x, dir e y⟫ + ⟪dir e x, y⟫ = 0 at h4
  linarith

theorem isSmooth_shift {x : H₀} (hx : IsSmooth x) (w : Shifts) : IsSmooth (shift w x) :=
  hx.map (shift w).toContinuousLinearMap fun v y => by
    change shift w (shift v y) = shift v (shift w y)
    rw [← shift_add, ← shift_add, add_comm]

theorem dir_shift {x : H₀} (hx : IsSmooth x) (w e : Shifts) :
    dir e (shift w x) = shift w (dir e x) :=
  dir_map (shift w).toContinuousLinearMap (fun v y => by
    change shift w (shift v y) = shift v (shift w y)
    rw [← shift_add, ← shift_add, add_comm]) hx e

/-- Pairs of vectors with the Hilbert norm. -/
abbrev Pair (H₀ : Type*) := WithLp 2 (H₀ × H₀)

noncomputable instance : Shift (Pair H₀) where
  shift v := LinearIsometry.withLpProdMap (𝕜 := ℝ) 2 (shift v) (shift v)
  shift_zero x := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    exacts [shift_zero x.fst, shift_zero x.snd]
  shift_add v w x := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    exacts [shift_add v w x.fst, shift_add v w x.snd]

/-- A pair from its components. -/
def mkPair (a b : H₀) : Pair H₀ := WithLp.toLp 2 (a, b)

theorem shift_mkPair (v : Shifts) (a b : H₀) :
    shift v (mkPair a b) = mkPair (shift v a) (shift v b) := rfl

omit [Shift H₀] in
theorem inner_mkPair (x : Pair H₀) (a b : H₀) : ⟪x, mkPair a b⟫ = ⟪x.fst, a⟫ + ⟪x.snd, b⟫ :=
  WithLp.prod_inner_apply x (mkPair a b)

theorem IsSmooth.fst {x : Pair H₀} (hx : IsSmooth x) : IsSmooth x.fst :=
  hx.map (WithLp.fstL 2 ℝ H₀ H₀) fun _ _ => rfl

theorem IsSmooth.snd {x : Pair H₀} (hx : IsSmooth x) : IsSmooth x.snd :=
  hx.map (WithLp.sndL 2 ℝ H₀ H₀) fun _ _ => rfl

variable (e₁ e₂ : Shifts)

/-- Gradients of smooth vectors. -/
noncomputable def gradients (H₀ : Type*) [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
    [Shift H₀] : Submodule ℝ (Pair H₀) where
  carrier := {x | ∃ φ : H₀, IsSmooth φ ∧ x = mkPair (dir e₁ φ) (dir e₂ φ)}
  zero_mem' := ⟨0, isSmooth_zero, by rw [dir_zero, dir_zero]; rfl⟩
  add_mem' := by
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨χ, hχ, rfl⟩
    exact ⟨φ + χ, hφ.add hχ, by rw [dir_add hφ hχ, dir_add hφ hχ]; rfl⟩
  smul_mem' := by
    rintro c _ ⟨φ, hφ, rfl⟩
    exact ⟨c • φ, hφ.smul c, by rw [dir_smul c hφ, dir_smul c hφ]; rfl⟩

theorem mem_orthogonal_gradients {x : Pair H₀} : x ∈ (gradients e₁ e₂ H₀)ᗮ ↔
    ∀ φ : H₀, IsSmooth φ → ⟪x.fst, dir e₁ φ⟫ + ⟪x.snd, dir e₂ φ⟫ = 0 := by
  rw [Submodule.mem_orthogonal']
  constructor
  · intro h φ hφ
    rw [← inner_mkPair]; exact h _ ⟨φ, hφ, rfl⟩
  · rintro h _ ⟨φ, hφ, rfl⟩
    rw [inner_mkPair]; exact h φ hφ

theorem shift_mem_orthogonal {x : Pair H₀} (hx : x ∈ (gradients e₁ e₂ H₀)ᗮ) (v : Shifts) :
    shift v x ∈ (gradients e₁ e₂ H₀)ᗮ := by
  rw [mem_orthogonal_gradients] at hx ⊢
  intro φ hφ
  have h1 := hx (shift (-v) φ) (isSmooth_shift hφ (-v))
  have h2 : ∀ (e : Shifts) (z : H₀), ⟪z, dir e (shift (-v) φ)⟫ = ⟪shift v z, dir e φ⟫ := by
    intro e z
    rw [dir_shift hφ, ← inner_shift v, ← shift_add, add_neg_cancel, shift_zero]
  rw [h2, h2] at h1
  exact h1

/-- Smooth vectors orthogonal to all gradients are divergence free. -/
theorem div_eq_zero {x : Pair H₀} (hx : x ∈ (gradients e₁ e₂ H₀)ᗮ) (hs : IsSmooth x) :
    dir e₁ x.fst + dir e₂ x.snd = 0 := by
  set φ := dir e₁ x.fst + dir e₂ x.snd with hφ
  have hφs : IsSmooth φ := (hs.fst.dir e₁).add (hs.snd.dir e₂)
  have h1 := (mem_orthogonal_gradients e₁ e₂).mp hx φ hφs
  have h2 := inner_dir hs.fst hφs e₁
  have h3 := inner_dir hs.snd hφs e₂
  have h4 : ⟪φ, φ⟫ = 0 := by
    nth_rewrite 1 [hφ]
    rw [inner_add_left]; linarith
  exact inner_self_eq_zero.mp h4

variable [CompleteSpace H₀]

/-- The projection onto divergence-free fields. -/
noncomputable def leray (H₀ : Type*) [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
    [Shift H₀] [CompleteSpace H₀] : Pair H₀ →L[ℝ] Pair H₀ :=
  ((gradients e₁ e₂ H₀)ᗮ).starProjection

theorem leray_mem (x : Pair H₀) : leray e₁ e₂ H₀ x ∈ (gradients e₁ e₂ H₀)ᗮ :=
  Submodule.starProjection_apply_mem _ x

theorem leray_leray (x : Pair H₀) : leray e₁ e₂ H₀ (leray e₁ e₂ H₀ x) = leray e₁ e₂ H₀ x :=
  Submodule.starProjection_eq_self_iff.mpr (leray_mem e₁ e₂ x)

theorem inner_leray (x y : Pair H₀) : ⟪leray e₁ e₂ H₀ x, y⟫ = ⟪x, leray e₁ e₂ H₀ y⟫ :=
  Submodule.inner_starProjection_left_eq_right _ x y

theorem sub_leray_mem (x : Pair H₀) : x - leray e₁ e₂ H₀ x ∈ (gradients e₁ e₂ H₀)ᗮᗮ :=
  Submodule.sub_starProjection_mem_orthogonal x

/-- The projection commutes with translations. -/
theorem leray_shift (v : Shifts) (x : Pair H₀) :
    leray e₁ e₂ H₀ (shift v x) = shift v (leray e₁ e₂ H₀ x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (shift_mem_orthogonal e₁ e₂ (leray_mem e₁ e₂ x) v) (fun z hz => ?_)
  rw [← map_sub]
  have h1 : ⟪shift v (x - leray e₁ e₂ H₀ x), z⟫ = ⟪x - leray e₁ e₂ H₀ x, shift (-v) z⟫ := by
    rw [← inner_shift (-v), ← shift_add, neg_add_cancel, shift_zero]
  rw [h1]
  exact (Submodule.mem_orthogonal' _ _).mp (sub_leray_mem e₁ e₂ x) _
    (shift_mem_orthogonal e₁ e₂ hz (-v))

omit [CompleteSpace H₀] in
/-- The complementary part of a smooth vector is curl free. -/
theorem curl_eq_zero {q : Pair H₀} (hq : q ∈ (gradients e₁ e₂ H₀)ᗮᗮ) (hs : IsSmooth q) :
    dir e₁ q.snd - dir e₂ q.fst = 0 := by
  set φ := dir e₁ q.snd - dir e₂ q.fst with hφ
  have hφs : IsSmooth φ := (hs.snd.dir e₁).sub (hs.fst.dir e₂)
  have h1 : mkPair (dir e₂ φ) (-dir e₁ φ) ∈ (gradients e₁ e₂ H₀)ᗮ := by
    rw [mem_orthogonal_gradients]
    intro χ hχ
    change ⟪dir e₂ φ, dir e₁ χ⟫ + ⟪-dir e₁ φ, dir e₂ χ⟫ = 0
    have a1 := inner_dir (hφs.dir e₂) hχ e₁
    have a2 := inner_dir (hφs.dir e₁) hχ e₂
    rw [dir_comm hφs e₁ e₂] at a1
    rw [inner_neg_left]
    linarith
  have h2 := (Submodule.mem_orthogonal' _ _).mp hq _ h1
  rw [inner_mkPair, inner_neg_right] at h2
  have h3 := inner_dir hs.fst hφs e₂
  have h4 := inner_dir hs.snd hφs e₁
  have h5 : ⟪φ, φ⟫ = 0 := by
    nth_rewrite 1 [hφ]
    rw [inner_sub_left]; linarith
  exact inner_self_eq_zero.mp h5

end TruthMines.BoussinesqPlaneBlowup
