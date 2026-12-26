module

public import TruthMines.Results.AdderRate.Estimate

/-!
# Propagating a terminal count back along one path
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderRate

open Finset Function Real
open scoped Classical

open IntegerAdder Data Poly Filter
open scoped Topology

/-- At a positive maximum strictly before the terminal point, the right
derivative cannot be positive, contradicting the differential inequality. -/
private theorem maximum (g d a : ℝ → ℝ)
    (diff : ∀ x ∈ Set.Icc (0:ℝ) 1, HasDerivAt g (d x) x)
    (ha : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ a x)
    (hg : ∀ x ∈ Set.Icc (0:ℝ) 1, g x ≤ a x*d x) (h₁ : g 1 ≤ 0) : g 0 ≤ 0 := by
  have hc : ContinuousOn g (Set.Icc (0:ℝ) 1) :=
    fun x hx ↦ (diff x hx).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hc
  refine le_trans (hm (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)) ?_
  rcases hx.2.eq_or_lt with he|hl
  · rwa [he]
  refine (hg x hx).trans (mul_nonpos_of_nonneg_of_nonpos (ha x hx) ?_)
  apply le_of_tendsto (diff x hx).tendsto_slope_zero_right
  filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr hl)] with t ht
  change t⁻¹*(g (x+t)-g x) ≤ 0
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
    (sub_nonpos.mpr (hm (show x+t ∈ Set.Icc (0:ℝ) 1 from
      ⟨add_nonneg hx.1 ht.1.le, by linarith [ht.2]⟩)))

structure Regular (f : Path) : Prop extends Certified f where
  inv : ∀ x, 0 < f.invSpeed.val x
  diff : ∀ x, HasDerivAt f.p.val (1/f.invSpeed.val x) x

theorem biased_regular : Regular biased := by
  refine ⟨biased_certified,fun x ↦ ?_,fun x ↦ ?_⟩
  · norm_num [biased, val_frac]
  convert ((hasDerivAt_id' x).const_mul ((91:ℝ)/200)).const_add (11/100) using 1
  · funext y
    norm_num [Path.p, biased, val_add, val_mul, val_frac, val_X]
  norm_num [biased, val_frac]

theorem reflected_regular : Regular reflected := by
  refine ⟨reflected_certified,fun x ↦ ?_,fun x ↦ ?_⟩
  · norm_num [reflected, val_frac]
  convert (hasDerivAt_id' x).const_mul ((11:ℝ)/100) using 1
  · funext y
    norm_num [Path.p, reflected, val_add, val_mul, val_frac, val_nat, val_X]
  norm_num [reflected, val_frac]

variable {f : Path} {x : ℝ}

theorem Regular.scale_pos (h : Regular f) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 < f.lengthScale.val x := by
  simp only [Path.lengthScale, val_mul, val_sub, val_nat, Nat.cast_one]
  exact mul_pos (h.inv _) (h.toCertified.bounds hx).complement

theorem Regular.diff_t (h : Regular f) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt f.t (1/f.lengthScale.val x) x := by
  have hp := (h.toCertified.bounds hx).complement
  have hi := h.inv x
  convert (((h.diff x).const_sub 1).log hp.ne').neg using 1
  · rfl
  simp only [Path.lengthScale,val_mul,val_sub,val_nat,Nat.cast_one]
  field_simp

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  (X : A → I → Letter 0) (Y : B → I → Letter 0) (b : I → ℝ)

private def error (f : Path) (x : ℝ) :=
  log (partitionSum X Y b (f.t x) (f.w.val x)) - Fintype.card I * f.rate x

private def changeRate (f : Path) (x : ℝ) :=
  (∑ z, tilted X Y b (f.t x) (f.w.val x) z * velocity X Y b f x z) /
    partitionSum X Y b (f.t x) (f.w.val x) -
    Fintype.card I * (f.V.deriv.val x + 1/f.lengthScale.val x)

private theorem diff_error (h : Regular f) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (error X Y b f) (changeRate X Y b f x) x := by
  have ht := h.diff_t hx
  have hd (z) : HasDerivAt (fun y ↦ tilted X Y b (f.t y) (f.w.val y) z)
      (tilted X Y b (f.t x) (f.w.val x) z * velocity X Y b f x z) x := by
    convert ((ht.mul_const (centers X Y z)).add
      ((f.w.diff x).mul_const (fields X Y b z))).exp using 1
    · rfl
    unfold tilted velocity
    simp only [Pi.add_apply]
    ring
  have ds := HasDerivAt.fun_sum (u := univ) (fun z _ ↦ hd z)
  exact (ds.log (partition_pos X Y b _ _).ne').sub
    (((f.V.diff x).add ht).const_mul (Fintype.card I : ℝ))

private theorem compare (hd : Decodes X Y) (h : Bounds f x) (hl : 0 < f.lengthScale.val x)
    (line : Line (f.B.val x) (f.slope.val x) (f.C.val x) (f.tax.val x)) :
    error X Y b f x ≤ f.D.val x*f.lengthScale.val x*changeRate X Y b f x := by
  have hp := partition_pos X Y b (f.t x) (f.w.val x)
  have he := estimate X Y b hd h hl line
  have hh := mul_le_mul_of_nonneg_left h.differential (Nat.cast_nonneg (Fintype.card I) (α := ℝ))
  unfold error changeRate
  rw [mul_sub, ← mul_div_assoc, mul_add, mul_add, mul_assoc (f.D.val x) (f.lengthScale.val x)
    ((Fintype.card I:ℝ) * (1/f.lengthScale.val x))]
  rw [show f.lengthScale.val x*((Fintype.card I:ℝ)*(1/f.lengthScale.val x)) =
    Fintype.card I by field_simp]
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sub _ (_ / _) _, mul_div_cancel₀ _ hp.ne']
  linarith only [he, mul_le_mul_of_nonneg_left hh hp.le]

theorem propagate (hd : Decodes X Y) (h : Regular f)
    (line : ∀ x, Bounds f x → Line (f.B.val x) (f.slope.val x) (f.C.val x) (f.tax.val x))
    (terminal : log (partitionSum X Y b (f.t 1) (f.w.val 1)) ≤ Fintype.card I * f.rate 1) :
    log (partitionSum X Y b (f.t 0) (f.w.val 0)) ≤ Fintype.card I * f.rate 0 := by
  refine sub_nonpos.mp (maximum (error X Y b f) (changeRate X Y b f)
    (fun x ↦ f.D.val x*f.lengthScale.val x) (fun _ hx ↦ diff_error X Y b h hx)
    (fun _ hx ↦ mul_nonneg (h.toCertified.bounds hx).d0 (h.scale_pos hx).le) ?_
    (sub_nonpos.mpr terminal))
  intro x hx
  exact compare X Y b hd (h.toCertified.bounds hx) (h.scale_pos hx)
    (line x (h.toCertified.bounds hx))

end TruthMines.Results.AdderRate
