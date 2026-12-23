module

public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Tactic.Abel

/-!
# Adic estimates for the Kuranishi construction

All ideals here belong to the commutative parameter ring. The
cochains form a possibly noncommutative and infinitely generated
algebra over this ring.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

variable {A M N R : Type*} [CommRing A]
variable [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
variable [Ring R] [Algebra A R]

/-- Cochains with coefficients in I. -/
abbrev thick (M : Type*) [AddCommGroup M] [Module A M] (I : Ideal A) : Submodule A M :=
  I • (⊤ : Submodule A M)

variable {I J : Ideal A}

theorem thick_mono (h : I ≤ J) : thick M I ≤ thick M J :=
  Submodule.smul_mono h le_rfl

theorem thick_map (f : M →ₗ[A] N) {x : M} (hx : x ∈ thick M I) : f x ∈ thick N I := by
  refine Submodule.smul_induction_on hx (fun r hr y _ => ?_) (fun a b ha hb => ?_)
  · rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · rw [map_add]
    exact (thick N I).add_mem ha hb

theorem thick_coeff (f : M →ₗ[A] A) {x : M} (hx : x ∈ thick M I) : f x ∈ I := by
  have h := thick_map f hx
  rwa [thick, Ideal.smul_eq_mul, Ideal.mul_top] at h

theorem thick_gain (f : M →ₗ[A] N) (hf : ∀ y, f y ∈ thick N J)
    {x : M} (hx : x ∈ thick M I) : f x ∈ thick N (I*J) := by
  rw [thick, Submodule.mul_smul]
  refine Submodule.smul_induction_on hx (fun r hr y _ => ?_) (fun a b ha hb => ?_)
  · rw [map_smul]
    exact Submodule.smul_mem_smul hr (hf y)
  · rw [map_add]
    exact Submodule.add_mem _ ha hb

theorem thick_mul {x y : R} (hx : x ∈ thick R I) (hy : y ∈ thick R J) :
    x * y ∈ thick R (I*J) := by
  refine thick_gain (LinearMap.mulRight A y) (fun z => ?_) hx
  exact thick_map (LinearMap.mulLeft A z) hy

@[simp] theorem thick_zero_pow (I : Ideal A) : thick M (I^0) = ⊤ := by
  rw [pow_zero, thick]
  exact top_unique (fun x _ => by
    simpa only [one_smul] using
      (Submodule.smul_mem_smul (show (1 : A) ∈ (1 : Ideal A) by simp)
        (show x ∈ (⊤ : Submodule A M) from Submodule.mem_top)))

variable [IsAdicComplete I M]

/-- Successive approximation on a submodule containing I M. The map
need only gain order on that submodule. -/
theorem adic_fixed_point {U : Submodule A M} (hu : thick M I ≤ U)
    (F : M → M) (hF : ∀ x ∈ U, F x ∈ U)
    (hgain : ∀ n : ℕ, ∀ x ∈ U, ∀ y ∈ U,
      x - y ∈ thick M (I^n) → F x - F y ∈ thick M (I^(n+1))) :
    ∃ x ∈ U, F x = x := by
  let f : ℕ → M := Nat.rec 0 fun _ z => F z
  have hf (n : ℕ) : f n ∈ U := by
    induction n with
    | zero => exact U.zero_mem
    | succ n ih => exact hF _ ih
  have step (n : ℕ) : f n - f (n+1) ∈ thick M (I^n) := by
    induction n with
    | zero => simp
    | succ n ih => exact hgain n _ (hf n) _ (hf (n+1)) ih
  have cauchy {m n : ℕ} (hle : m ≤ n) : f m ≡ f n [SMOD thick M (I^m)] := by
    induction n, hle using Nat.le_induction with
    | base => rfl
    | succ n hmn ih =>
      exact ih.trans (SModEq.sub_mem.mpr (thick_mono (Ideal.pow_le_pow_right hmn) (step n)))
  obtain ⟨x, hx⟩ := IsPrecomplete.prec' (I := I) f cauchy
  have hm : x - f 1 ∈ thick M I := by
    simpa only [pow_one] using SModEq.sub_mem.mp (hx 1).symm
  have hxu : x ∈ U := by simpa only [sub_add_cancel] using U.add_mem (hu hm) (hf 1)
  refine ⟨x, hxu, (IsHausdorff.eq_iff_smodEq (I := I)).mpr (fun n => ?_)⟩
  cases n with
  | zero =>
    apply SModEq.sub_mem.mpr
    change _ ∈ thick M (I^0)
    simp
  | succ n =>
    exact (SModEq.sub_mem.mpr
      (hgain n x hxu _ (hf n) (SModEq.sub_mem.mp (hx n).symm))).trans (hx (n+1))

/-- Invert one minus an order-raising endomorphism. The inverse
fixes every class on the central fibre. -/
theorem adic_linear_solve (U : M →ₗ[A] M) (hU : ∀ x, U x ∈ thick M I) (z : M) :
    ∃ y : M, y - U y = z ∧ y - z ∈ thick M I := by
  obtain ⟨y, _, hy⟩ := adic_fixed_point (I := I) (U := ⊤) le_top (fun y => z + U y)
    (fun _ _ => Submodule.mem_top) (by
      intro n a _ b _ hab
      rw [add_sub_add_left_eq_sub, ← map_sub, pow_succ]
      exact thick_gain U hU hab)
  have e : y - z = U y := by
    simpa only [add_sub_cancel_left] using congrArg (fun v => v-z) hy.symm
  exact ⟨y, by rw [← e]; abel, by rw [e]; exact hU y⟩

theorem adic_linear_injective (U : M →ₗ[A] M) (hU : ∀ x, U x ∈ thick M I) :
    Function.Injective (LinearMap.id - U : M →ₗ[A] M) := by
  intro x y h
  have e : x - y = U (x-y) := by
    change x - U x = y - U y at h
    rw [map_sub]
    calc
      _ = (x - U x) - (y - U y) + (U x - U y) := by abel
      _ = _ := by rw [h, sub_self, zero_add]
  refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n => SModEq.sub_mem.mpr ?_
  change _ ∈ thick M (I^n)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [e, pow_succ]
    exact thick_gain U hU ih

end TruthMines.HodgeChernLifting
