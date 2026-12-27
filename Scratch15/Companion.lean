import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalEulerMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Max

/-! Trace cancellation for a rank-one companion perturbation. -/
set_option autoImplicit false
noncomputable section

namespace Projection.Companion
open scoped Classical
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (R : Subring K) (L M : Set V) (e : V) (A : V →ₗ[K] V)

/-- Stable sublattices containing the final unit vector contain the full standard
lattice. This only requires cyclicity over the valuation ring. -/
def CyclicOver : Prop :=
  ∀ (S : Set V), e ∈ S → (∀ x ∈ S, A x ∈ S) →
    (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) → (∀ x ∈ S, ∀ a ∈ R, a • x ∈ S) → L ⊆ S

def IntegralOn (x : Set V) (f : V →ₗ[K] K) : Prop := ∀ v ∈ x, f v ∈ R

def Stable (B : V →ₗ[K] V) (x : Set V) : Prop := ∀ v ∈ x, B v ∈ x

def shift (B : V →ₗ[K] V) (u : V) (h : V →ₗ[K] K) : V →ₗ[K] V :=
  B + h.smulRight u

variable {ι : Type*} [Fintype ι]

theorem extreme (R : Subring K) (hR : ∀ x : K, x ∈ R ∨ x⁻¹ ∈ R)
    (a : ι → K) (ha : ∃ i, a i ∉ R) :
    ∃ i, a i ∉ R ∧ ∀ j, a j / a i ∈ R := by
  have hh : ∀ s : Finset ι, (∃ i ∈ s, a i ∉ R) →
      ∃ i, a i ∉ R ∧ ∀ j ∈ s, a j / a i ∈ R := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih =>
      intro h
      by_cases hs : ∃ i ∈ s, a i ∉ R
      · obtain ⟨i,hi,hj⟩ := ih hs
        have hz : a i ≠ 0 := by intro h; exact hi (h ▸ R.zero_mem)
        rcases hR (a b/a i) with hu|hu
        · exact ⟨i,hi,fun j h ↦ by rcases Finset.mem_insert.mp h with rfl|h; exact hu; exact hj j h⟩
        · by_cases hx : a b/a i ∈ R
          · exact ⟨i,hi,fun j h ↦ by rcases Finset.mem_insert.mp h with rfl|h; exact hx; exact hj j h⟩
          have hn : a b ∉ R := fun hv ↦ hx (by rw [div_eq_mul_inv]; exact R.mul_mem hv ((hR _).resolve_left hi))
          have hn' : a b ≠ 0 := by intro h; exact hn (h ▸ R.zero_mem)
          refine ⟨b,hn,fun j h ↦ ?_⟩
          rcases Finset.mem_insert.mp h with h|h
          · rw [h,div_self hn']; exact R.one_mem
          · rw [inv_div] at hu; rw [← div_mul_div_cancel₀ hz]; exact R.mul_mem (hj j h) hu
      · have hn : a b ∉ R := by
          obtain ⟨i,hi,hj⟩ := h
          rcases Finset.mem_insert.mp hi with rfl|h
          · exact hj
          · exact (hs ⟨i,h,hj⟩).elim
        have hn' : a b ≠ 0 := by intro h; exact hn (h ▸ R.zero_mem)
        refine ⟨b,hn,fun j h ↦ ?_⟩
        rcases Finset.mem_insert.mp h with h|h
        · rw [h, div_self hn']; exact R.one_mem
        · rw [div_eq_mul_inv]
          exact R.mul_mem (by by_contra ht; exact hs ⟨j,h,ht⟩) ((hR _).resolve_left hn)
  simpa using hh Finset.univ (by simpa using ha)

theorem variation (hR : ∀ x : K, x ∈ R ∨ x⁻¹ ∈ R)
    (B : ι → V →ₗ[K] K) (hM : ∀ v, v ∈ M ↔ ∀ i, B i v ∈ R)
    (hc : CyclicOver R L e A) (hs : Stable A M) (he : e ∉ M) :
    ∃ f : V →ₗ[K] K, f e = 1 ∧ IntegralOn R L f ∧ IntegralOn R M f ∧
        ∀ v ∈ L, ∀ t ∈ R, Stable (shift A v (t • f)) M := by
  rw [hM,not_forall] at he
  obtain ⟨i,hi,hj⟩ := extreme R hR (fun i ↦ B i e) he
  have hz : B i e ≠ 0 := by intro h; exact hi (h ▸ R.zero_mem)
  let b := (B i e)⁻¹
  have hb : b ∈ R := (hR _).resolve_left hi
  have hm : b • e ∈ M := by
    rw [hM]
    exact fun j ↦ by simpa [b, div_eq_mul_inv, mul_comm] using hj j
  have hAdd (v w : V) (hv : v ∈ M) (hw : w ∈ M) : v+w ∈ M := by
    exact (hM _).mpr fun j ↦ by rw [map_add]; exact R.add_mem ((hM _).mp hv j) ((hM _).mp hw j)
  have hMul (v : V) (hv : v ∈ M) (a : K) (ha : a ∈ R) : a • v ∈ M := by
    exact (hM _).mpr fun j ↦ by rw [map_smul,smul_eq_mul]; exact R.mul_mem ha ((hM _).mp hv j)
  have hL : L ⊆ {x | b • x ∈ M} := by
    apply hc _ hm
    · intro v hv; show b • A v ∈ M; rw [← map_smul]; exact hs _ hv
    · intro x hx y hy; show b • (x+y) ∈ M; rw [smul_add]; exact hAdd _ _ hx hy
    · intro x hx a ha; show b • (a • x) ∈ M; rw [smul_comm]; exact hMul _ hx _ ha
  refine ⟨b • B i, by simp [b,hz], ?_, ?_, ?_⟩
  · intro x hx
    simpa using (hM _).mp (hL hx) i
  · exact fun v hv ↦ R.mul_mem hb ((hM _).mp hv i)
  · intro u hu t ht v hv
    change A v + (t*(b*B i v)) • u ∈ M
    rw [mul_left_comm, mul_comm b, mul_smul]
    exact hAdd _ _ (hs _ hv) (hMul _ (hL hu) _ (R.mul_mem ht ((hM _).mp hv i)))

omit [Fintype ι]

/-- For a cyclic direction, a bound on the denominators in *one* direction
is a bound in every direction. -/
theorem all_directions
    (B : ι → V →ₗ[K] K) (hM : ∀ v, v ∈ M ↔ ∀ i, B i v ∈ R)
    (hc : CyclicOver R L e A) (hs : Stable A M) (b : K) (he : b • e ∈ M) :
    ∀ x ∈ L, b • x ∈ M := by
  change L ⊆ {v | b • v ∈ M}
  apply hc _ he
  · intro v hv; show b • A v ∈ M; rw [← map_smul]; exact hs _ hv
  · intro v hv w hw
    simp only [Set.mem_ofPred_eq, smul_add] at hv hw ⊢
    exact (hM _).mpr fun j ↦ by rw [map_add]; exact R.add_mem ((hM _).mp hv j) ((hM _).mp hw j)
  · intro v hv a ha
    simp only [Set.mem_ofPred_eq] at hv ⊢
    rw [smul_comm b]
    exact (hM _).mpr fun j ↦ by rw [map_smul,smul_eq_mul]; exact R.mul_mem ha ((hM _).mp hv j)

/-- If the marking is primitive of lower degree and the final vector is in M,
a separating row is integral on M and the full standard lattice. -/
theorem separate
    (B : ι → V →ₗ[K] K) (hM : ∀ v, v ∈ M ↔ ∀ i, B i v ∈ R)
    (hc : CyclicOver R L e A) (hs : Stable A M) (he : e ∈ M)
    (π : K) (hπ : π⁻¹ ∉ R)
    (w : V →ₗ[K] K) (hw : IntegralOn R M w) (hw' : ∃ x ∈ L, w x = 1) :
    ∃ f : V →ₗ[K] K, π⁻¹ * f e ∉ R ∧ IntegralOn R L f ∧ IntegralOn R M f := by
  have h : π⁻¹ • e ∉ M := by
    intro h
    obtain ⟨x,hx,ht⟩ := hw'
    have hx' := hw _ (all_directions R L M e A B hM hc hs _ h _ hx)
    rw [map_smul, ht, smul_eq_mul, mul_one] at hx'
    exact hπ hx'
  rw [hM,not_forall] at h
  obtain ⟨i,hi⟩ := h
  rw [map_smul,smul_eq_mul] at hi
  refine ⟨B i,hi,fun x hx ↦ ?_,fun y hy ↦ (hM _).mp hy i⟩
  have h' := all_directions R L M e A B hM hc hs 1 (by simpa) _ hx
  rw [one_smul] at h'
  exact (hM _).mp h' i

theorem full_degree
    (B : ι → V →ₗ[K] K) (hM : ∀ v, v ∈ M ↔ ∀ i, B i v ∈ R)
    (he : e ∈ M) (f : V →ₗ[K] K) (hf : IntegralOn R M f) :
    Stable (shift A e f) M ↔ Stable A M := by
  have h : ∀ v ∈ M, ∀ i, f v * B i e ∈ R := fun v hv i ↦
    R.mul_mem (hf _ hv) ((hM _).mp he i)
  have eq (v : V) (i : ι) : B i (shift A e f v) = B i (A v) + f v * B i e := by
    simp [shift]
  constructor
  · intro hs v hv
    refine (hM _).mpr fun i ↦ ?_
    have h' := (hM _).mp (hs _ hv) i
    rw [eq] at h'
    simpa using R.sub_mem h' (h _ hv i)
  · intro hs v hv
    refine (hM _).mpr fun i ↦ ?_
    rw [eq]
    exact R.add_mem ((hM _).mp (hs _ hv) i) (h _ hv i)

/-- The finite Fourier cancellation used on a congruence cell. -/
theorem sum_eq_zero {α : Type*} [Fintype α] (σ : Equiv.Perm α) (φ : α → K)
    (ζ : K) (hζ : ζ ≠ 1) (hφ : ∀ x, φ (σ x) = ζ * φ x) :
    ∑ x, φ x = 0 := by
  have h := Equiv.sum_comp σ φ
  simp_rw [hφ] at h
  rw [← Finset.mul_sum] at h
  exact (mul_eq_zero.mp (by rw [sub_mul,one_mul,h,sub_self] :
    (ζ - 1) * ∑ x, φ x = 0)).resolve_left (sub_ne_zero.mpr hζ)

end Projection.Companion
