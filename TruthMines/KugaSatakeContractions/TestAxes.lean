module

public import TruthMines.KugaSatakeContractions.SignBlocks

/-!
# A spanning set of orthogonal eigenvectors

A sign block of dimension at least three supplies a nonisotropic
eigenvector perpendicular to any two members of the spanning set.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS.Descent

open CliffordAlgebra

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {q : QuadraticForm ℝ U}

namespace Switch

structure Axes (S : q.IsometryEquiv q) where
  points : Set U
  nonzero : ∀ x ∈ points, x ≠ 0
  perp : ∀ x ∈ points, ∀ y ∈ points, x ≠ y → QuadraticMap.polar q x y = 0
  detect : ∀ f : U →ₗ[ℝ] ℝ, (∀ x ∈ points, f x = 0) → ∀ x, f x = 0
  spare : ∀ x y : U, ∀ a : ℝ, a ^ 2 = 1 →
    ∃ z ∈ points, z ≠ x ∧ z ≠ y ∧ S z = a • z

variable {S : q.IsometryEquiv q}

theorem Axes.value (E : Axes S) {T : Frame q} (ht : T.NegativeComplement)
    {x : U} (hx : x ∈ E.points) : q x ≠ 0 := by
  intro he
  apply E.nonzero x hx
  apply Frame.polar_detect ht
  intro z
  rw [QuadraticMap.polar_zero_left]
  refine E.detect (q.polarBilin x) ?_ z
  intro y hy
  rw [QuadraticMap.polarBilin_apply_apply]
  by_cases h : x = y
  · rw [← h, QuadraticMap.polar_self, he, smul_zero]
  · exact E.perp x hx y hy h

omit [AddCommGroup U] [Module ℝ U] in
theorem spare_of_three {n : ℕ} (hn : 3 ≤ n) (b : Fin n → U)
    (hi : Function.Injective b) (x y : U) :
    ∃ i, b i ≠ x ∧ b i ≠ y := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have hij : b i ≠ b j := hi.ne (by simp [i, j])
  have hik : b i ≠ b k := hi.ne (by simp [i, k])
  have hjk : b j ≠ b k := hi.ne (by simp [j, k])
  by_contra! h
  have h' (l : Fin n) : b l = x ∨ b l = y := or_iff_not_imp_left.mpr (h l)
  rcases h' i with hi | hi <;> rcases h' j with hj | hj <;> rcases h' k with hk | hk <;>
    first | exact hij (hi.trans hj.symm) | exact hik (hi.trans hk.symm) |
      exact hjk (hj.trans hk.symm)

structure BasisSet (q : QuadraticForm ℝ U) (M : Submodule ℝ U) where
  points : Set U
  mem : ∀ x ∈ points, x ∈ M
  nonzero : ∀ x ∈ points, x ≠ 0
  perp : ∀ x ∈ points, ∀ y ∈ points, x ≠ y → QuadraticMap.polar q x y = 0
  detect : ∀ f : U →ₗ[ℝ] ℝ, (∀ x ∈ points, f x = 0) → ∀ x ∈ M, f x = 0
  spare : ∀ x y : U, ∃ z ∈ points, z ≠ x ∧ z ≠ y

variable [FiniteDimensional ℝ U]

theorem basis_set (q : QuadraticForm ℝ U) (M : Submodule ℝ U)
    (hd : 3 ≤ Module.finrank ℝ M) : Nonempty (BasisSet q M) := by
  let B := LinearMap.BilinForm.restrict q.polarBilin M
  have hB : B.IsSymm := ⟨fun x y => QuadraticMap.polar_comm q x.val y.val⟩
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  let v := fun i => (b i).val
  refine ⟨⟨Set.range v, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro _ ⟨i, rfl⟩
    exact (b i).property
  · rintro _ ⟨i, rfl⟩ h
    exact b.ne_zero i (Subtype.ext h)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    exact hb (show i ≠ j from fun e => h (congrArg v e))
  · intro f hf x hx
    have e : f.domRestrict M = 0 :=
      b.ext fun i => hf _ ⟨i, rfl⟩
    exact DFunLike.congr_fun e ⟨x, hx⟩
  · intro x y
    have hi : Function.Injective v := fun _ _ h => b.injective (Subtype.ext h)
    obtain ⟨i, hx, hy⟩ := spare_of_three hd v hi x y
    exact ⟨_, ⟨i, rfl⟩, hx, hy⟩

theorem axes (S : q.IsometryEquiv q) (hs : ∀ x, S (S x) = x)
    (ht : LinearMap.trace ℝ U S.toLinearEquiv.toLinearMap = 0)
    (hd : 6 ≤ Module.finrank ℝ U) : Nonempty (Axes S) := by
  have hp : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hm : (-1 : ℝ) ^ 2 = 1 := by norm_num
  obtain ⟨P⟩ := basis_set q _ (three S hs ht hd hp)
  obtain ⟨M⟩ := basis_set q _ (three S hs ht hd hm)
  refine ⟨⟨P.points ∪ M.points, ?_, ?_, ?_, ?_⟩⟩
  · rintro x (hx | hx)
    · exact P.nonzero x hx
    · exact M.nonzero x hx
  · rintro x (hx | hx) y (hy | hy) h
    · exact P.perp x hx y hy h
    · exact perpendicular S (P.mem x hx) (M.mem y hy)
    · rw [QuadraticMap.polar_comm]
      exact perpendicular S (P.mem y hy) (M.mem x hx)
    · exact M.perp x hx y hy h
  · intro f hf x
    rw [← separate S x, map_add,
      P.detect f (fun z hz => hf z (.inl hz)) _ ((is_projection S hs hp).map_mem x),
      M.detect f (fun z hz => hf z (.inr hz)) _ ((is_projection S hs hm).map_mem x),
      add_zero]
  · intro x y a ha
    rcases sq_eq_one_iff.mp ha with rfl | rfl
    · obtain ⟨z, hz, hzx, hzy⟩ := P.spare x y
      exact ⟨z, .inl hz, hzx, hzy, mem.mp (P.mem z hz)⟩
    · obtain ⟨z, hz, hzx, hzy⟩ := M.spare x y
      exact ⟨z, .inr hz, hzx, hzy, mem.mp (M.mem z hz)⟩

end Switch

end KS.Descent

end TruthMines.KugaSatakeContractions
