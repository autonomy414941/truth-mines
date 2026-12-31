module

public import TruthMines.Results.ExponentialSubspace.Small

/-! # A rational exceptional space for weighted exponential boxes -/

@[expose] public section
noncomputable section

namespace TruthMines.ExponentialSubspace

open TruthMines.Core.NumberTheory.Transcendence.Shared.RationalIntegers

open Module Finset Filter

variable {V J ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype J] [Fintype ι]
  {A : End ℚ V} {f : J → Dual ℚ V} {g : ι → Dual ℚ V} {b : J → ℕ}
  {B R : ℕ} {M : ℝ}

def pairing (g : ι → Dual ℚ V) (x : ι → ℚ) : Dual ℚ V := ∑ i, x i • g i

lemma pairing_apply (g : ι → Dual ℚ V) (x : ι → ℚ) (v : V) :
    pairing g x v = ∑ i, x i * g i v := by
  simp [pairing, LinearMap.sum_apply]

lemma Represents.scale {y : Dual ℚ V} {z : J → ℂ}
    (hy : Represents A (combine f z) y) (a : ℚ) :
    Represents A (combine f (fun j => (a : ℂ)*z j)) (a • y) := by
  intro v
  rw [LinearMap.smul_apply, smul_eq_mul, Rat.cast_mul]
  apply ((hy v).mul_left (a : ℂ)).congr_fun
  intro n
  simp only [combine_apply, ← mul_div_assoc, mul_sum, mul_assoc]

lemma Represents.rows {y : Dual ℚ V} {z : J → ℂ}
    (hy : Represents A (combine f z) y)
    {U : Submodule ℚ V} (hu : ∀ v ∈ U, A v ∈ U) :
    Represents (A.restrict hu) (combine (fun j => (f j).comp U.subtype) z)
      (y.comp U.subtype) := hy.restrict hu

/-- The rational observations detect every nonzero vector after some
number of applications of the system. -/
def Detects (A : End ℚ V) (g : ι → Dual ℚ V) : Prop :=
  ∀ v, v ≠ 0 → ∃ n : ℕ, ∃ i, g i ((A ^ n) v) ≠ 0

def Exceptional (A : End ℚ V) (f : J → Dual ℚ V) (b : J → ℕ) (g : ι → Dual ℚ V)
    (B : ℕ) (M : ℝ) : Prop :=
  ∃ R : ℕ, 0 < R ∧ ∃ W : Submodule ℚ (ι → ℚ), W ≠ ⊤ ∧
    ∀ᶠ t : ℕ in atTop, ∀ (x : ι → ℤ) (z : J → ℂ),
      Represents A (combine f z) (pairing g (fun i => (x i : ℚ))) →
      (∀ j, (t : ℝ)^(R*t*B) * ‖z j‖ ≤ M * (t : ℝ)^(R*t*b j)) →
      (fun i => (x i : ℚ)) ∈ W

variable [FiniteDimensional ℚ V]

omit [Fintype ι] in
private lemma observed (hg : Detects A g) {U : Submodule ℚ V}
    (hU : ∀ v ∈ U, A v ∈ U) (hne : finrank ℚ U ≠ 0) :
    ∃ (v : U) (i : ι), g i v ≠ 0 := by
  have : Nontrivial U := finrank_pos_iff.mp (Nat.pos_of_ne_zero hne)
  obtain ⟨v, hv⟩ := exists_ne (0 : U)
  obtain ⟨n, i, hi⟩ := hg v (by exact fun h => hv (Subtype.ext h))
  refine ⟨(A.restrict hU ^ n) v, i, ?_⟩
  rw [End.pow_restrict]
  exact hi

private lemma exceptional_spanning (hA : Split A) (hg : Detects A g)
    (hs : (tests f b).Spans) (hl : cost (tests f b) < B * finrank ℚ V) (hM : 0 ≤ M) :
    Exceptional A f b g B M := by
  classical
  obtain ⟨U, hU, hm⟩ := exists_minimal A hs hl
  obtain ⟨R, N, K, hR, hb⟩ := choose_budget hm.low
  obtain ⟨v, i, hi⟩ := observed hg hU (fun h => by have := hm.low; simp [h] at this)
  let e := finBasis ℚ U
  obtain ⟨a, ha, he⟩ := clear_den (fun p : ι × Fin (finrank ℚ U) => g p.1 (e p.2))
  let r : (ι → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun x => ∑ j, x j * g j v
      map_add' := by intros; simp [add_mul, sum_add_distrib]
      map_smul' := by intros; simp [mul_sum, mul_assoc] }
  refine ⟨R, hR, LinearMap.ker r, ?_, ?_⟩
  · intro h
    have hh := LinearMap.ker_eq_top.mp h
    apply hi
    have h' := DFunLike.congr_fun hh (Pi.single i (1 : ℚ))
    simpa [r, Pi.single_apply, ite_mul] using h'
  let F : J → Dual ℚ U := fun j => (f j).comp U.subtype
  have hmin : Minimal (A.restrict hU) (tests F b) B := hm
  have hc := hmin.vanish (hA.restrict hU) (hs.restrict U) hb e
    (mul_nonneg (norm_nonneg (a : ℂ)) hM)
  filter_upwards [hc] with t ht
  intro x z hy hz
  let y := pairing g (fun j => (x j : ℚ))
  have hyd := ((hy.rows hU).scale a)
  have he' : (a : ℚ) • y.comp U.subtype = 0 := by
    refine ht _ _ ?_ hyd ?_
    · intro l
      rw [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul, pairing_apply, mul_sum]
      apply integers.sum_mem
      intro j _
      rw [mul_left_comm]
      exact integers.mul_mem (intCast_mem _ _) (he (j,l))
    · intro j
      rw [norm_mul, Rat.cast_natCast, mul_left_comm, mul_assoc ‖(a : ℂ)‖]
      exact mul_le_mul_of_nonneg_left (hz j) (norm_nonneg _)
  have h' := DFunLike.congr_fun he' v
  rw [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul, LinearMap.zero_apply] at h'
  rw [LinearMap.mem_ker]
  exact (pairing_apply g _ _).symm.trans ((mul_eq_zero.mp h').resolve_left
    (by exact_mod_cast ha.ne'))

/-- A fixed proper rational subspace for all sufficiently large scales.
Zero-weight coordinate rows allow dependent tests and missing directions. -/
theorem weighted_boxes (hA : Split A) (hg : Detects A g)
    (hl : (∑ j, b j) < B * finrank ℚ V) (hM : 0 ≤ M) :
    Exceptional A f b g B M := by
  let e := (finBasis ℚ V).dualBasis
  let F : J ⊕ Fin (finrank ℚ V) → Dual ℚ V := Sum.elim f e
  let c : J ⊕ Fin (finrank ℚ V) → ℕ := Sum.elim b (fun _ => 0)
  have hs : (tests F c).Spans := by
    apply top_unique
    rw [← e.span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨Sum.inr i, rfl⟩
  have hc : cost (tests F c) < B * finrank ℚ V :=
    (cost_le_sum hs).trans_lt (by simpa [Fintype.sum_sum_type, c] using hl)
  obtain ⟨R, hR, W, hW, h⟩ := exceptional_spanning hA hg hs hc hM
  refine ⟨R, hR, W, hW, ?_⟩
  filter_upwards [h] with t ht
  intro x z hy hz
  let Z : J ⊕ Fin (finrank ℚ V) → ℂ := Sum.elim z (fun _ => 0)
  have he : combine F Z = combine f z := by
    ext v
    simp [combine_apply, Fintype.sum_sum_type, F, Z]
  apply ht x Z (by rwa [he])
  rintro (j | i)
  · exact hz j
  · simp [Z, c, hM]

end TruthMines.ExponentialSubspace
