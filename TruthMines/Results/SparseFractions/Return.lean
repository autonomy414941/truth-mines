module

public import TruthMines.Results.SparseFractions.Shock

/-!
# A recurrent linear space of least dimension

We work with the matrices themselves in the finite tensor representation.
A space hit infinitely often can be pulled back across an incoming column
of exceptional letters. In least dimension the entire diagonal pencil
respects this pullback.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions
open Filter Finset
open scoped Classical Topology

variable {K V : Type} [Field K] [Ring V] [Algebra K V]

/-- The subalgebra of right multipliers preserving a linear space. -/
def keeps (W : Submodule K V) : Subalgebra K V where
  carrier := {a | ∀ x ∈ W, x * a ∈ W}
  add_mem' ha hb x hx := by rw [mul_add]; exact W.add_mem (ha x hx) (hb x hx)
  zero_mem' x _ := by simp
  mul_mem' ha hb x hx := by rw [← mul_assoc]; exact hb _ (ha x hx)
  one_mem' x hx := by simpa using hx
  algebraMap_mem' r x hx := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    exact W.smul_mem r hx

theorem kept {W : Submodule K V} {a x : V} (ha : a ∈ keeps W) (hx : x ∈ W) :
    x * a ∈ W := ha x hx

structure Least (Y : ℕ → V) (W : Submodule K V) : Prop where
  often : ∃ᶠ n in atTop, Y n ∈ W
  least : ∀ U : Submodule K V, (∃ᶠ n in atTop, Y n ∈ U) →
    Module.finrank K W ≤ Module.finrank K U

theorem least_exists (K : Type) [Field K] [Algebra K V] (Y : ℕ → V) :
    ∃ W : Submodule K V, Least Y W := by
  have he : ∃ k, ∃ U : Submodule K V, (∃ᶠ n in atTop, Y n ∈ U) ∧ Module.finrank K U = k :=
    ⟨_,⊤,(Eventually.of_forall fun _ => Submodule.mem_top).frequently,rfl⟩
  obtain ⟨U,hu,hk⟩ := Nat.find_spec he
  refine ⟨U,hu,fun W hw => ?_⟩
  rw [hk]
  exact Nat.find_min' he ⟨W,hw,rfl⟩

theorem Least.contained [FiniteDimensional K V] {Y : ℕ → V} {W : Submodule K V}
    (h : Least Y W) (U : Submodule K V) (hu : ∃ᶠ n in atTop, Y n ∈ W ∧ Y n ∈ U) :
    W ≤ U := by
  have he := Submodule.eq_of_le_of_finrank_le (inf_le_left (a := W) (b := U)) (h.least _ hu)
  exact inf_eq_left.mp he

theorem Least.pull [FiniteDimensional K V] {Y : ℕ → V} {W : Submodule K V}
    (h : Least Y W) (u v : V) (hu : u * v = 1) (hv : v * u = 1)
    (hf : ∃ᶠ n in atTop, Y n * u ∈ W) :
    Least Y (W.comap (LinearMap.mulRight K u)) := by
  have he : W.comap (LinearMap.mulRight K u) = W.map (LinearMap.mulRight K v) := by
    ext x
    constructor
    · intro hx
      exact ⟨x*u,hx,by rw [LinearMap.mulRight_apply, mul_assoc, hu, mul_one]⟩
    · rintro ⟨y,hy,rfl⟩
      rwa [Submodule.mem_comap, LinearMap.mulRight_apply, LinearMap.mulRight_apply,
        mul_assoc, hv, mul_one]
  refine ⟨hf,fun U hU => ?_⟩
  rw [he]
  exact (Submodule.finrank_map_le _ _).trans (h.least U hU)

theorem Least.right [FiniteDimensional K V] {Y : ℕ → V} {W : Submodule K V}
    (h : Least Y W) (u : V) (hu : ∃ᶠ n in atTop, Y n ∈ W ∧ Y n * u ∈ W) :
    u ∈ keeps W :=
  h.contained (W.comap (LinearMap.mulRight K u)) hu

theorem kept_conjugate {W : Submodule K V} (u v d : V) (hv : v * u = 1)
    (hd : d ∈ keeps (W.comap (LinearMap.mulRight K u))) :
    v * d * u ∈ keeps W := by
  intro x hx
  have hm : x * v ∈ W.comap (LinearMap.mulRight K u) := by
    change x * v * u ∈ W
    rwa [mul_assoc, hv, mul_one]
  rw [← mul_assoc, ← mul_assoc]
  exact hd _ hm

variable {J : Type} [Fintype J]

/-- Whenever the next observation is in a fixed space, one can replace
the gap's diagonal parameter by any prescribed scalar, eventually.
The exceptional column is fixed before the threshold is chosen. -/
def FreeGaps (Y : ℕ → Tensor J K) (a : ℕ → J → K) : Prop :=
  ∀ (W : Submodule K (Tensor J K)) (t : J → K) (s : K), ∀ᶠ n in atTop,
    a n = t → Y (n+1) ∈ W →
      Y n * pack (fun _ => torus s) * pack (fun j => shock (t j)) ∈ W

theorem transport {Y : ℕ → Tensor J K} {a : ℕ → J → K}
    (h : FreeGaps Y a) {W : Submodule K (Tensor J K)} (hw : Least Y W)
    {t : J → K} (hf : ∃ᶠ n in atTop, a n = t ∧ Y (n+1) ∈ W) :
    Crosses (keeps W) t ∧
    (∃ U : Submodule K (Tensor J K), Least Y U ∧ TorusStable (keeps U)) := by
  let u := pack (fun j => shock (t j))
  let v := pack (fun j => shock (-t j))
  have hu : u * v = 1 := by simp only [u,v,← pack_mul,shock_cancel',pack_one]
  have hv : v * u = 1 := by simp only [u,v,← pack_mul,shock_cancel,pack_one]
  let U := W.comap (LinearMap.mulRight K u)
  have he : ∀ᶠ n in atTop, a n = t → Y (n+1) ∈ W → Y n ∈ U := by
    simpa only [U,u,Submodule.mem_comap,LinearMap.mulRight_apply,torus_one,pack_one,mul_one]
      using h W t 1
  have hU : Least Y U :=
    hw.pull u v hu hv ((hf.and_eventually he).mono fun _ hn => hn.2 hn.1.1 hn.1.2)
  have hs : TorusStable (keeps U) := by
    intro s
    apply hU.right
    refine (hf.and_eventually (he.and (h W t s))).mono fun n hn => ?_
    exact ⟨hn.2.1 hn.1.1 hn.1.2,hn.2.2 hn.1.1 hn.1.2⟩
  refine ⟨?_,U,hU,hs⟩
  intro s
  rw [pack_mul, pack_mul]
  exact kept_conjugate u v _ hv (hs s)

end TruthMines.SparseFractions
