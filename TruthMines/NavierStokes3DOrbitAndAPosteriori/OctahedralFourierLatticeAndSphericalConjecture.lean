import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Octahedral Fourier Lattice Geometry and Log-Free Settlement of Kiriukhin's Spherical Conjecture

In *"Orbit-Level Stretching in Cubic Fourier–Galerkin Navier–Stokes: Sharp Incidence, Spectral
Decay, and a Continuation Criterion"* (`arXiv:2603.23293v1`, March 24, 2026) and its companion
*"Orbit-Level Transfer Matrix for the 3D Fourier–Galerkin Navier–Stokes System on the Periodic
Torus: Explicit Orbit–Triad Incidence Bounds and Deterministic Row-Sum Estimates"*
(`arXiv:2604.12188v1`, April 14, 2026), Oleg Kiriukhin reduced the nonlinear triadic interaction
of the 3D periodic Fourier–Galerkin Navier–Stokes equations by the full octahedral group `O_h`
of signed coordinate permutations (`|O_h| = 48`). For target and source orbits `α, β ∈ O_N`,
let `Γ(α, β)` count ordered triads `(k, p, k - p)` with `k ∈ α`, `p ∈ β`, and `k - p` in the
retained nonzero Fourier lattice.

* In `arXiv:2604.12188v1` (Proposition 4.9), the explicit face-height shell-counting proof yields
  only `max_α ∑_β √Γ(α, β) ≤ C_ε N^(4 + ε)`.
* In `arXiv:2603.23293v1` (Section 1, Remark 11.1, Table 6, Remark 13.4, and Conjecture 13.5),
  Kiriukhin notes that face-normalized box splitting relies essentially on the flat faces of the
  cubic max-norm box `Λ_N^cube` and leaves the spherical Fourier–Galerkin truncation
  `Λ_N^sph = {k ∈ ℤ³ \ {0} : |k|² ≤ N²}` open. Note that two statistics appear under `S^sph(N)`:
  Remark 11.1 and Table 6 evaluate the maximum square-root row sum
  `max_{α ∈ O(Λ_N^sph)} ∑_{β ∈ O(Λ_N^sph)} √Γ^sph(α, β)` (giving `25.21144...` at `N = 2`, matching
  Table 6's `25.2`), whereas Remark 13.4 immediately preceding Conjecture 13.5 writes the diagonal
  triad sum `∑_{α ∈ O(Λ_N^sph)} Γ^sph(α, α)` (which equals `126` at `N = 2`). We settle **both**
  statistics affirmatively with cubic growth `Θ(N³)` and logarithmic exponent `c = 0`.

This module establishes:

1. **Concrete `O_h` Action, Orbit Minimum-Size Theorem, and Exact Orbit Enumeration**:
   Full group-action laws on `ℤ³`, the sharp orbit-size bounds `6 ≤ |O_h · k| ≤ 48` for every
   `k ≠ 0`, exact lattice and triad counts (`|Λ_N^cube| = (2N + 1)³ - 1`,
   `T(k, N) = ∏_i (2N + 1 - |k_i|) - 2`), and the closed-form orbit cardinality
   `|O_N^cube| = Nat.choose (N + 3) 3 - 1` for every `N ≥ 0` (proving Remark 7.2 / Table 1 of
   `arXiv:2604.12188v1` for all `N`).
2. **Universal Global Orbit-Space Cauchy–Schwarz Law (`universal_octahedral_orbitTriadSqrtSum_le`)**:
   Replacing Kiriukhin's shell-by-shell Cauchy–Schwarz step (which stops at `O(N⁴)`, Remark 3.7)
   by global Cauchy–Schwarz across the quotient orbit space `O(D)` proves that for **every**
   `O_h`-invariant finite truncation `D ⊆ Λ_N^cube` (`N ≥ 1`),
   `max_{α ∈ O(D)} ∑_{β ∈ O(D)} √Γ^D(α, β) ≤ 20 (N + 1)³` with zero `ε`-loss and zero logarithmic
   factor, simultaneously upgrading `arXiv:2604.12188v1` Proposition 4.9 from `O(N^(4+ε))` to
   explicit `O(N³)`.
3. **Affirmative Log-Free (`c = 0`) Settlement of Conjecture 13.5 (`kiriukhin_conjecture_13_5_settled`)**:
   Combining the universal upper bound on `D = Λ_N^sph` with an explicit injection of
   `Nat.choose (N / 2) 3` strictly ordered positive source orbits coupled to the axial target
   orbit `O_h · (1, 0, 0)` proves `√6 · Nat.choose (N / 2) 3 ≤ S^sph(N) ≤ 20 (N + 1)³` for all
   `N ≥ 6` (and `(1 / 250) N³ ≤ S^sph(N) ≤ 30 N³` for all `N ≥ 8`), settling Conjecture 13.5
   with exact logarithmic exponent `c = 0`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.NavierStokes3DOrbitAndAPosteriori

/-! ## 3D Integer Wavevectors and Norms -/

/-- A 3D integer Fourier mode `k ∈ ℤ³`. -/
abbrev Wavevector : Type := Fin 3 → ℤ

theorem sum_fin_three {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) :
    (∑ i : Fin 3, f i) = f 0 + f 1 + f 2 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv]
  simp [add_assoc]

/-- Squared Euclidean wavenumber `|k|² = k₀² + k₁² + k₂²`. -/
def waveNormSq (k : Wavevector) : ℕ :=
  (k 0).natAbs ^ 2 + (k 1).natAbs ^ 2 + (k 2).natAbs ^ 2

/-- Cubic (`ℓ^∞`) wavenumber `|k|_∞ = max(|k₀|, |k₁|, |k₂|)`. -/
def waveSupNorm (k : Wavevector) : ℕ :=
  max (k 0).natAbs (max (k 1).natAbs (k 2).natAbs)

theorem waveNormSq_eq_sum (k : Wavevector) :
    waveNormSq k = ∑ i : Fin 3, (k i).natAbs ^ 2 := by
  rw [sum_fin_three]
  rfl

theorem waveNormSq_zero : waveNormSq 0 = 0 := by
  simp [waveNormSq]

theorem waveNormSq_eq_zero_iff {k : Wavevector} : waveNormSq k = 0 ↔ k = 0 := by
  constructor
  · intro h
    dsimp [waveNormSq] at h
    have h0 : (k 0).natAbs = 0 := by nlinarith
    have h1 : (k 1).natAbs = 0 := by nlinarith
    have h2 : (k 2).natAbs = 0 := by nlinarith
    funext i
    fin_cases i
    · exact Int.natAbs_eq_zero.mp h0
    · exact Int.natAbs_eq_zero.mp h1
    · exact Int.natAbs_eq_zero.mp h2
  · rintro rfl
    exact waveNormSq_zero

theorem one_le_waveNormSq {k : Wavevector} (hk : k ≠ 0) : 1 ≤ waveNormSq k := by
  have hne : waveNormSq k ≠ 0 := fun h => hk (waveNormSq_eq_zero_iff.mp h)
  omega

theorem natAbs_coord_sq_le_waveNormSq (k : Wavevector) (i : Fin 3) :
    (k i).natAbs ^ 2 ≤ waveNormSq k := by
  fin_cases i
  · change (k 0).natAbs ^ 2 ≤ (k 0).natAbs ^ 2 + (k 1).natAbs ^ 2 + (k 2).natAbs ^ 2; omega
  · change (k 1).natAbs ^ 2 ≤ (k 0).natAbs ^ 2 + (k 1).natAbs ^ 2 + (k 2).natAbs ^ 2; omega
  · change (k 2).natAbs ^ 2 ≤ (k 0).natAbs ^ 2 + (k 1).natAbs ^ 2 + (k 2).natAbs ^ 2; omega

theorem natAbs_coord_le_waveSupNorm (k : Wavevector) (i : Fin 3) :
    (k i).natAbs ≤ waveSupNorm k := by
  dsimp [waveSupNorm]
  fin_cases i
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem waveSupNorm_le_iff {k : Wavevector} {N : ℕ} :
    waveSupNorm k ≤ N ↔ ∀ i : Fin 3, (k i).natAbs ≤ N := by
  constructor
  · intro h i
    exact le_trans (natAbs_coord_le_waveSupNorm k i) h
  · intro h
    dsimp [waveSupNorm]
    exact max_le (h 0) (max_le (h 1) (h 2))

theorem waveNormSq_le_three_mul_waveSupNorm_sq (k : Wavevector) :
    waveNormSq k ≤ 3 * (waveSupNorm k) ^ 2 := by
  have h0 := Nat.pow_le_pow_left (natAbs_coord_le_waveSupNorm k 0) 2
  have h1 := Nat.pow_le_pow_left (natAbs_coord_le_waveSupNorm k 1) 2
  have h2 := Nat.pow_le_pow_left (natAbs_coord_le_waveSupNorm k 2) 2
  dsimp [waveNormSq]
  linarith

/-! ## Full Octahedral Symmetry Group `O_h` (`|O_h| = 48`) -/

/-- Elements of the full octahedral group `O_h = S₃ ⋉ (ℤ/2ℤ)³` of signed coordinate permutations. -/
abbrev OctahedralElem : Type := Equiv.Perm (Fin 3) × (Fin 3 → Bool)

theorem card_octahedralElem : Fintype.card OctahedralElem = 48 := by
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  decide

/-- Signed coordinate permutation action of `O_h` on `ℤ³`. -/
def octAct (g : OctahedralElem) (k : Wavevector) : Wavevector :=
  fun i => if g.2 i then -k (g.1 i) else k (g.1 i)

/-- Identity element of `O_h`. -/
def octId : OctahedralElem := (Equiv.refl (Fin 3), fun _ => false)

/-- Group composition in `O_h` compatible with `octAct`. -/
def octMul (g h : OctahedralElem) : OctahedralElem :=
  (g.1.trans h.1, fun i => xor (g.2 i) (h.2 (g.1 i)))

/-- Group inverse in `O_h`. -/
def octInv (g : OctahedralElem) : OctahedralElem :=
  (g.1.symm, fun j => g.2 (g.1.symm j))

@[simp]
theorem octAct_id (k : Wavevector) : octAct octId k = k := by
  funext i
  simp [octAct, octId]

theorem octAct_mul (g h : OctahedralElem) (k : Wavevector) :
    octAct (octMul g h) k = octAct g (octAct h k) := by
  funext i
  dsimp [octAct, octMul]
  by_cases hb1 : g.2 i = true <;> by_cases hb2 : h.2 (g.1 i) = true <;> simp [hb1, hb2]

theorem octMul_left_inv (g : OctahedralElem) : octMul (octInv g) g = octId := by
  ext i
  · simp [octMul, octInv, octId]
  · simp [octMul, octInv, octId]

theorem octMul_right_inv (g : OctahedralElem) : octMul g (octInv g) = octId := by
  ext i
  · simp [octMul, octInv, octId]
  · simp [octMul, octInv, octId]

@[simp]
theorem octAct_inv_left (g : OctahedralElem) (k : Wavevector) :
    octAct (octInv g) (octAct g k) = k := by
  rw [← octAct_mul, octMul_left_inv, octAct_id]

@[simp]
theorem octAct_inv_right (g : OctahedralElem) (k : Wavevector) :
    octAct g (octAct (octInv g) k) = k := by
  rw [← octAct_mul, octMul_right_inv, octAct_id]

theorem octAct_injective (g : OctahedralElem) : Function.Injective (octAct g) := by
  intro p q h
  have := congrArg (octAct (octInv g)) h
  simpa using this

@[simp]
theorem octAct_zero (g : OctahedralElem) : octAct g 0 = 0 := by
  funext i
  simp [octAct]

theorem octAct_eq_zero_iff (g : OctahedralElem) {k : Wavevector} :
    octAct g k = 0 ↔ k = 0 := by
  constructor
  · intro h
    apply octAct_injective g
    rw [h, octAct_zero]
  · rintro rfl
    exact octAct_zero g

theorem octAct_add (g : OctahedralElem) (p q : Wavevector) :
    octAct g (p + q) = octAct g p + octAct g q := by
  funext i
  dsimp [octAct]
  by_cases hb : g.2 i = true
  · simp [hb]; ring
  · simp [hb]

theorem octAct_neg (g : OctahedralElem) (p : Wavevector) :
    octAct g (-p) = -octAct g p := by
  funext i
  dsimp [octAct]
  by_cases hb : g.2 i = true <;> simp [hb]

theorem octAct_sub (g : OctahedralElem) (p q : Wavevector) :
    octAct g (p - q) = octAct g p - octAct g q := by
  funext i
  dsimp [octAct]
  by_cases hb : g.2 i = true
  · simp [hb]; ring
  · simp [hb]

theorem natAbs_octAct_apply (g : OctahedralElem) (k : Wavevector) (i : Fin 3) :
    (octAct g k i).natAbs = (k (g.1 i)).natAbs := by
  dsimp [octAct]
  by_cases hb : g.2 i = true <;> simp [hb]

@[simp]
theorem waveNormSq_octAct (g : OctahedralElem) (k : Wavevector) :
    waveNormSq (octAct g k) = waveNormSq k := by
  rw [waveNormSq_eq_sum, waveNormSq_eq_sum]
  simp_rw [natAbs_octAct_apply]
  exact Equiv.sum_comp g.1 (fun i => (k i).natAbs ^ 2)

@[simp]
theorem waveSupNorm_octAct (g : OctahedralElem) (k : Wavevector) :
    waveSupNorm (octAct g k) = waveSupNorm k := by
  have hle : ∀ (h : OctahedralElem) (v : Wavevector), waveSupNorm (octAct h v) ≤ waveSupNorm v := by
    intro h v
    rw [waveSupNorm_le_iff]
    intro i
    rw [natAbs_octAct_apply]
    exact natAbs_coord_le_waveSupNorm v (h.1 i)
  apply le_antisymm (hle g k)
  simpa using hle (octInv g) (octAct g k)

/-! ## `O_h`-Orbits and Sharp Orbit-Size Bounds (`6 ≤ |α| ≤ 48`) -/

/-- The `O_h`-orbit of a wavevector `k ∈ ℤ³`. -/
def octOrbit (k : Wavevector) : Finset Wavevector :=
  Finset.univ.image (fun g : OctahedralElem => octAct g k)

theorem self_mem_octOrbit (k : Wavevector) : k ∈ octOrbit k :=
  Finset.mem_image.mpr ⟨octId, Finset.mem_univ _, octAct_id k⟩

theorem octAct_mem_octOrbit (g : OctahedralElem) {p k : Wavevector} (hp : p ∈ octOrbit k) :
    octAct g p ∈ octOrbit k := by
  rcases Finset.mem_image.mp hp with ⟨h, _, rfl⟩
  exact Finset.mem_image.mpr ⟨octMul g h, Finset.mem_univ _, octAct_mul g h k⟩

theorem octOrbit_eq_of_mem {p k : Wavevector} (hp : p ∈ octOrbit k) :
    octOrbit p = octOrbit k := by
  rcases Finset.mem_image.mp hp with ⟨h, _, rfl⟩
  ext q
  constructor
  · intro hq
    rcases Finset.mem_image.mp hq with ⟨g, _, rfl⟩
    exact Finset.mem_image.mpr ⟨octMul g h, Finset.mem_univ _, octAct_mul g h k⟩
  · intro hq
    rcases Finset.mem_image.mp hq with ⟨g, _, rfl⟩
    refine Finset.mem_image.mpr ⟨octMul g (octInv h), Finset.mem_univ _, ?_⟩
    rw [octAct_mul, octAct_inv_left]

theorem waveNormSq_eq_of_mem_octOrbit {p k : Wavevector} (hp : p ∈ octOrbit k) :
    waveNormSq p = waveNormSq k := by
  rcases Finset.mem_image.mp hp with ⟨g, _, rfl⟩
  exact waveNormSq_octAct g k

theorem card_octOrbit_le_48 (k : Wavevector) : (octOrbit k).card ≤ 48 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, card_octahedralElem]

private theorem signed_eq_iff_of_ne_zero {x : ℤ} (hx : x ≠ 0) (b₁ b₂ : Bool) :
    (if b₁ then -x else x) = (if b₂ then -x else x) ↔ b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp <;> omega

/-- Every nonzero wavevector `k ∈ ℤ³ \ {0}` has `O_h`-orbit size at least `6`
(attained uniquely by the axial modes `(±a, 0, 0)`, `(0, ±a, 0)`, `(0, 0, ±a)`). -/
theorem six_le_card_octOrbit {k : Wavevector} (hk : k ≠ 0) : 6 ≤ (octOrbit k).card := by
  by_cases hall : ∀ i : Fin 3, k i ≠ 0
  · let f : (Fin 3 → Bool) → Wavevector := fun s => octAct (Equiv.refl (Fin 3), s) k
    have hinj : Function.Injective f := by
      intro s₁ s₂ h
      funext i
      have hi := congrFun h i
      dsimp [f, octAct] at hi
      exact (signed_eq_iff_of_ne_zero (hall i) (s₁ i) (s₂ i)).mp hi
    have hsub : Finset.univ.image f ⊆ octOrbit k := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨s, _, rfl⟩
      exact Finset.mem_image.mpr ⟨(Equiv.refl (Fin 3), s), Finset.mem_univ _, rfl⟩
    have hcard : (Finset.univ.image f).card = 8 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool]
      decide
    have h8 : 8 ≤ (octOrbit k).card := hcard ▸ Finset.card_le_card hsub
    omega
  · push Not at hall
    rcases hall with ⟨z, hkz⟩
    have hex_nz : ∃ m : Fin 3, k m ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hk
      funext i
      exact hno i
    rcases hex_nz with ⟨m, hkm⟩
    by_cases huniq_zero : ∀ q : Fin 3, q ≠ z → k q ≠ 0
    · let f : Fin 3 × Bool → Wavevector :=
        fun pb => octAct (Equiv.swap z pb.1, fun _ => pb.2) k
      have hinj : Function.Injective f := by
        rintro ⟨p₁, b₁⟩ ⟨p₂, b₂⟩ h
        have hp₁ : f (p₁, b₁) p₁ = 0 := by
          dsimp [f, octAct]
          rw [Equiv.swap_apply_right, hkz]
          simp
        have hp₂ : f (p₂, b₂) p₁ = 0 := h ▸ hp₁
        have hswap_zero : k (Equiv.swap z p₂ p₁) = 0 := by
          dsimp [f, octAct] at hp₂
          cases b₂ <;> simpa using hp₂
        have hswap_eq_z : Equiv.swap z p₂ p₁ = z := by
          by_contra hne
          exact huniq_zero _ hne hswap_zero
        have hp_eq : p₁ = p₂ := by
          apply (Equiv.swap z p₂).injective
          rw [hswap_eq_z, Equiv.swap_apply_right]
        subst hp_eq
        let q : Fin 3 := if p₁ = 0 then 1 else 0
        have hqp : q ≠ p₁ := by
          dsimp [q]
          split_ifs with h0 <;> omega
        have hswap_ne_z : Equiv.swap z p₁ q ≠ z := by
          intro heq
          apply hqp
          apply (Equiv.swap z p₁).injective
          rw [heq, Equiv.swap_apply_right]
        have hkq_nz : k (Equiv.swap z p₁ q) ≠ 0 := huniq_zero _ hswap_ne_z
        have hq_eq := congrFun h q
        dsimp [f, octAct] at hq_eq
        have hb : b₁ = b₂ := (signed_eq_iff_of_ne_zero hkq_nz b₁ b₂).mp hq_eq
        exact Prod.ext rfl hb
      have hsub : Finset.univ.image f ⊆ octOrbit k := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨pb, _, rfl⟩
        exact Finset.mem_image.mpr ⟨(Equiv.swap z pb.1, fun _ => pb.2), Finset.mem_univ _, rfl⟩
      have hcard : (Finset.univ.image f).card = 6 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_bool]
      exact hcard ▸ Finset.card_le_card hsub
    · push Not at huniq_zero
      rcases huniq_zero with ⟨z₂, hz₂_ne_z, hkz₂⟩
      have huniq_nz : ∀ q : Fin 3, q ≠ m → k q = 0 := by
        intro q hqm
        have hm_ne_z : m ≠ z := fun h => hkm (h ▸ hkz)
        have hm_ne_z₂ : m ≠ z₂ := fun h => hkm (h ▸ hkz₂)
        have hcases : q = z ∨ q = z₂ := by
          fin_cases q <;> fin_cases m <;> fin_cases z <;> fin_cases z₂ <;> simp_all
        rcases hcases with rfl | rfl
        · exact hkz
        · exact hkz₂
      let f : Fin 3 × Bool → Wavevector :=
        fun pb => octAct (Equiv.swap m pb.1, fun _ => pb.2) k
      have hinj : Function.Injective f := by
        rintro ⟨p₁, b₁⟩ ⟨p₂, b₂⟩ h
        have hp₁_nz : f (p₁, b₁) p₁ ≠ 0 := by
          dsimp [f, octAct]
          rw [Equiv.swap_apply_right]
          cases b₁ <;> simpa using hkm
        have hp₂_nz : f (p₂, b₂) p₁ ≠ 0 := h ▸ hp₁_nz
        have hswap_nz : k (Equiv.swap m p₂ p₁) ≠ 0 := by
          dsimp [f, octAct] at hp₂_nz
          cases b₂ <;> simpa using hp₂_nz
        have hswap_eq_m : Equiv.swap m p₂ p₁ = m := by
          by_contra hne
          exact hswap_nz (huniq_nz _ hne)
        have hp_eq : p₁ = p₂ := by
          apply (Equiv.swap m p₂).injective
          rw [hswap_eq_m, Equiv.swap_apply_right]
        subst hp_eq
        have hp_val := congrFun h p₁
        dsimp [f, octAct] at hp_val
        rw [Equiv.swap_apply_right] at hp_val
        have hb : b₁ = b₂ := (signed_eq_iff_of_ne_zero hkm b₁ b₂).mp hp_val
        exact Prod.ext rfl hb
      have hsub : Finset.univ.image f ⊆ octOrbit k := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨pb, _, rfl⟩
        exact Finset.mem_image.mpr ⟨(Equiv.swap m pb.1, fun _ => pb.2), Finset.mem_univ _, rfl⟩
      have hcard : (Finset.univ.image f).card = 6 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_bool]
      exact hcard ▸ Finset.card_le_card hsub

theorem card_octOrbit_axial : (octOrbit ![1, 0, 0]).card = 6 := by
  have hge : 6 ≤ (octOrbit ![1, 0, 0]).card := by
    apply six_le_card_octOrbit
    intro h
    have := congrFun h 0
    simp at this
  let S : Finset Wavevector :=
    {![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]}
  have hfin3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by
    intro j; fin_cases j <;> simp
  have hzero_non0 : ∀ j : Fin 3, j ≠ 0 → (![1, (0 : ℤ), 0] : Wavevector) j = 0 := by
    intro j hj; fin_cases j <;> simp_all
  have hsub : octOrbit ![1, 0, 0] ⊆ S := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨⟨σ, s⟩, _, rfl⟩
    rcases hfin3 (σ.symm 0) with h0 | h1 | h2
    · have ha0 : σ 0 = 0 := by
        have := congrArg σ h0
        simpa using this.symm
      have hk1 : (![1, (0 : ℤ), 0] : Wavevector) (σ 1) = 0 :=
        hzero_non0 (σ 1) (fun h => by have := σ.injective (h.trans ha0.symm); omega)
      have hk2 : (![1, (0 : ℤ), 0] : Wavevector) (σ 2) = 0 :=
        hzero_non0 (σ 2) (fun h => by have := σ.injective (h.trans ha0.symm); omega)
      cases hb : s 0
      · have hv_eq : octAct (σ, s) ![1, 0, 0] = ![1, 0, 0] := by
          funext i; fin_cases i <;> simp [octAct, ha0, hb, hk1, hk2]
        rw [hv_eq]; simp [S]
      · have hv_eq : octAct (σ, s) ![1, 0, 0] = ![-1, 0, 0] := by
          funext i; fin_cases i <;> simp [octAct, ha0, hb, hk1, hk2]
        rw [hv_eq]; simp [S]
    · have ha1 : σ 1 = 0 := by
        have := congrArg σ h1
        simpa using this.symm
      have hk0 : (![1, (0 : ℤ), 0] : Wavevector) (σ 0) = 0 :=
        hzero_non0 (σ 0) (fun h => by have := σ.injective (h.trans ha1.symm); omega)
      have hk2 : (![1, (0 : ℤ), 0] : Wavevector) (σ 2) = 0 :=
        hzero_non0 (σ 2) (fun h => by have := σ.injective (h.trans ha1.symm); omega)
      cases hb : s 1
      · have hv_eq : octAct (σ, s) ![1, 0, 0] = ![0, 1, 0] := by
          funext i; fin_cases i <;> simp [octAct, ha1, hb, hk0, hk2]
        rw [hv_eq]; simp [S]
      · have hv_eq : octAct (σ, s) ![1, 0, 0] = ![0, -1, 0] := by
          funext i; fin_cases i <;> simp [octAct, ha1, hb, hk0, hk2]
        rw [hv_eq]; simp [S]
    · have ha2 : σ 2 = 0 := by
        have := congrArg σ h2
        simpa using this.symm
      have hk0 : (![1, (0 : ℤ), 0] : Wavevector) (σ 0) = 0 :=
        hzero_non0 (σ 0) (fun h => by have := σ.injective (h.trans ha2.symm); omega)
      have hk1 : (![1, (0 : ℤ), 0] : Wavevector) (σ 1) = 0 :=
        hzero_non0 (σ 1) (fun h => by have := σ.injective (h.trans ha2.symm); omega)
      cases hb : s 2
      · have hv_eq : octAct (σ, s) ![1, 0, 0] = ![0, 0, 1] := by
          funext i; fin_cases i <;> simp [octAct, ha2, hb, hk0, hk1]
        rw [hv_eq]; simp [S]
      · have hv_eq : octAct (σ, s) ![1, 0, 0] = ![0, 0, -1] := by
          funext i; fin_cases i <;> simp [octAct, ha2, hb, hk0, hk1]
        rw [hv_eq]; simp [S]
  have hle : (octOrbit ![1, 0, 0]).card ≤ 6 := by
    refine (Finset.card_le_card hsub).trans ?_
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))))))))
  omega

/-! ## Canonical Sorted Representatives and Exact Orbit Enumeration -/

/-- Canonical non-increasing triple `(a, b, c)` (`a ≥ b ≥ c ≥ 0`) of absolute coordinate values. -/
def canonicalTriple (k : Wavevector) : ℕ × ℕ × ℕ :=
  let x := (k 0).natAbs
  let y := (k 1).natAbs
  let z := (k 2).natAbs
  let a := max x (max y z)
  let c := min x (min y z)
  (a, x + y + z - a - c, c)

theorem canonicalTriple_ordered (k : Wavevector) :
    (canonicalTriple k).2.2 ≤ (canonicalTriple k).2.1 ∧
    (canonicalTriple k).2.1 ≤ (canonicalTriple k).1 ∧
    (canonicalTriple k).1 = waveSupNorm k := by
  dsimp [canonicalTriple, waveSupNorm]
  omega

theorem canonicalTriple_of_sorted {a b c : ℕ} (hcb : c ≤ b) (hba : b ≤ a) :
    canonicalTriple ![(a : ℤ), (b : ℤ), (c : ℤ)] = (a, b, c) := by
  dsimp [canonicalTriple]
  have hmax : max a (max b c) = a := by omega
  have hmin : min a (min b c) = c := by omega
  rw [hmax, hmin]
  have hmid : a + b + c - a - c = b := by omega
  rw [hmid]

theorem canonicalTriple_octAct (g : OctahedralElem) (k : Wavevector) :
    canonicalTriple (octAct g k) = canonicalTriple k := by
  have hsum : (octAct g k 0).natAbs + (octAct g k 1).natAbs + (octAct g k 2).natAbs =
      (k 0).natAbs + (k 1).natAbs + (k 2).natAbs := by
    have hs : ∑ i : Fin 3, (octAct g k i).natAbs = ∑ i : Fin 3, (k i).natAbs := by
      simp_rw [natAbs_octAct_apply]
      exact Equiv.sum_comp g.1 (fun i => (k i).natAbs)
    rw [sum_fin_three, sum_fin_three] at hs
    exact hs
  have hmax : max (octAct g k 0).natAbs (max (octAct g k 1).natAbs (octAct g k 2).natAbs) =
      max (k 0).natAbs (max (k 1).natAbs (k 2).natAbs) := waveSupNorm_octAct g k
  have hmin_le : ∀ (h : OctahedralElem) (v : Wavevector),
      min (v 0).natAbs (min (v 1).natAbs (v 2).natAbs) ≤
      min (octAct h v 0).natAbs (min (octAct h v 1).natAbs (octAct h v 2).natAbs) := by
    intro h v
    have hcoord : ∀ j : Fin 3, min (v 0).natAbs (min (v 1).natAbs (v 2).natAbs) ≤ (v j).natAbs := by
      intro j; fin_cases j <;> simp [min_le_iff]
    refine le_min ?_ (le_min ?_ ?_) <;> rw [natAbs_octAct_apply] <;> exact hcoord _
  have hmin : min (octAct g k 0).natAbs (min (octAct g k 1).natAbs (octAct g k 2).natAbs) =
      min (k 0).natAbs (min (k 1).natAbs (k 2).natAbs) := by
    apply le_antisymm _ (hmin_le g k)
    simpa using hmin_le (octInv g) (octAct g k)
  dsimp [canonicalTriple]
  rw [hmax, hmin, hsum]

private theorem int_neg_or_pos_eq_natAbs (z : ℤ) :
    (if decide (z < 0) then -z else z) = (z.natAbs : ℤ) := by
  by_cases hlt : z < 0
  · rw [decide_eq_true hlt]
    exact (Int.ofNat_natAbs_of_nonpos (le_of_lt hlt)).symm
  · rw [decide_eq_false hlt]
    exact (Int.natAbs_of_nonneg (le_of_not_gt hlt)).symm

theorem sorted_rep_mem_octOrbit (k : Wavevector) :
    ![((canonicalTriple k).1 : ℤ), ((canonicalTriple k).2.1 : ℤ), ((canonicalTriple k).2.2 : ℤ)] ∈
      octOrbit k := by
  let s : Fin 3 → Bool := fun i => decide (k i < 0)
  have hperm : ∃ σ : Equiv.Perm (Fin 3),
      (k (σ 0)).natAbs = (canonicalTriple k).1 ∧
      (k (σ 1)).natAbs = (canonicalTriple k).2.1 ∧
      (k (σ 2)).natAbs = (canonicalTriple k).2.2 := by
    have hcases :
        ((k 2).natAbs ≤ (k 1).natAbs ∧ (k 1).natAbs ≤ (k 0).natAbs) ∨
        ((k 1).natAbs ≤ (k 2).natAbs ∧ (k 2).natAbs ≤ (k 0).natAbs) ∨
        ((k 2).natAbs ≤ (k 0).natAbs ∧ (k 0).natAbs ≤ (k 1).natAbs) ∨
        ((k 0).natAbs ≤ (k 2).natAbs ∧ (k 2).natAbs ≤ (k 1).natAbs) ∨
        ((k 1).natAbs ≤ (k 0).natAbs ∧ (k 0).natAbs ≤ (k 2).natAbs) ∨
        ((k 0).natAbs ≤ (k 1).natAbs ∧ (k 1).natAbs ≤ (k 2).natAbs) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨Equiv.refl (Fin 3), ?_⟩
      dsimp [canonicalTriple]; omega
    · refine ⟨Equiv.swap 1 2, ?_⟩
      have hs0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
      have hs1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
      have hs2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
      rw [hs0, hs1, hs2]; dsimp [canonicalTriple]; omega
    · refine ⟨Equiv.swap 0 1, ?_⟩
      have hs0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
      have hs1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
      have hs2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
      rw [hs0, hs1, hs2]; dsimp [canonicalTriple]; omega
    · let σ := (Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)
      refine ⟨σ, ?_⟩
      have hs0 : σ 0 = 1 := by decide
      have hs1 : σ 1 = 2 := by decide
      have hs2 : σ 2 = 0 := by decide
      rw [hs0, hs1, hs2]; dsimp [canonicalTriple]; omega
    · let σ := (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)
      refine ⟨σ, ?_⟩
      have hs0 : σ 0 = 2 := by decide
      have hs1 : σ 1 = 0 := by decide
      have hs2 : σ 2 = 1 := by decide
      rw [hs0, hs1, hs2]; dsimp [canonicalTriple]; omega
    · refine ⟨Equiv.swap 0 2, ?_⟩
      have hs0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
      have hs1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
      have hs2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
      rw [hs0, hs1, hs2]; dsimp [canonicalTriple]; omega
  rcases hperm with ⟨σ, hσ0, hσ1, hσ2⟩
  have hmem1 : octAct (Equiv.refl (Fin 3), s) k ∈ octOrbit k :=
    octAct_mem_octOrbit _ (self_mem_octOrbit k)
  have hmem2 : octAct (σ, fun _ => false) (octAct (Equiv.refl (Fin 3), s) k) ∈ octOrbit k :=
    octAct_mem_octOrbit _ hmem1
  convert hmem2 using 1
  funext i
  fin_cases i
  · change ((canonicalTriple k).1 : ℤ) =
        (if decide (k (σ 0) < 0) then -k (σ 0) else k (σ 0))
    rw [int_neg_or_pos_eq_natAbs (k (σ 0)), hσ0]
  · change ((canonicalTriple k).2.1 : ℤ) =
        (if decide (k (σ 1) < 0) then -k (σ 1) else k (σ 1))
    rw [int_neg_or_pos_eq_natAbs (k (σ 1)), hσ1]
  · change ((canonicalTriple k).2.2 : ℤ) =
        (if decide (k (σ 2) < 0) then -k (σ 2) else k (σ 2))
    rw [int_neg_or_pos_eq_natAbs (k (σ 2)), hσ2]

/-- Two wavevectors lie in the same `O_h`-orbit if and only if they share the same sorted
nonnegative canonical triple `a ≥ b ≥ c ≥ 0`. -/
theorem octOrbit_eq_iff_canonicalTriple_eq {k₁ k₂ : Wavevector} :
    octOrbit k₁ = octOrbit k₂ ↔ canonicalTriple k₁ = canonicalTriple k₂ := by
  constructor
  · intro h
    have hmem : k₁ ∈ octOrbit k₂ := h ▸ self_mem_octOrbit k₁
    rcases Finset.mem_image.mp hmem with ⟨g, _, rfl⟩
    exact canonicalTriple_octAct g k₂
  · intro h
    have hm1 := sorted_rep_mem_octOrbit k₁
    have hm2 := sorted_rep_mem_octOrbit k₂
    rw [h] at hm1
    rw [← octOrbit_eq_of_mem hm1, ← octOrbit_eq_of_mem hm2]

/-! ## Cubic and Spherical Truncated Fourier Lattices -/

/-- Box `[-N, N]³ ⊂ ℤ³` including `0`. -/
def fullBox (N : ℕ) : Finset Wavevector :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) (N : ℤ))

theorem mem_fullBox_iff {N : ℕ} {k : Wavevector} :
    k ∈ fullBox N ↔ waveSupNorm k ≤ N := by
  simp only [fullBox, Fintype.mem_piFinset, Finset.mem_Icc, waveSupNorm_le_iff]
  refine forall_congr' fun i => ?_
  omega

theorem card_fullBox (N : ℕ) : (fullBox N).card = (2 * N + 1) ^ 3 := by
  rw [fullBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  congr 1
  omega

/-- Cubic Fourier–Galerkin lattice `Λ_N^cube = {k ∈ ℤ³ \ {0} : |k|_∞ ≤ N}`. -/
def cubicLattice (N : ℕ) : Finset Wavevector :=
  (fullBox N).erase 0

theorem mem_cubicLattice_iff {N : ℕ} {k : Wavevector} :
    k ∈ cubicLattice N ↔ k ≠ 0 ∧ waveSupNorm k ≤ N := by
  rw [cubicLattice, Finset.mem_erase, mem_fullBox_iff]

/-- Exact nonzero mode count `|Λ_N^cube| = (2N + 1)³ - 1` (`arXiv:2604.12188v1` Proposition 7.1). -/
theorem card_cubicLattice (N : ℕ) : (cubicLattice N).card = (2 * N + 1) ^ 3 - 1 := by
  have h0 : (0 : Wavevector) ∈ fullBox N := by
    rw [mem_fullBox_iff]
    simp [waveSupNorm]
  rw [cubicLattice, Finset.card_erase_of_mem h0, card_fullBox]

/-- Spherical Fourier–Galerkin lattice `Λ_N^sph = {k ∈ ℤ³ \ {0} : |k|² ≤ N²}`
(`arXiv:2603.23293v1` Section 13 / Conjecture 13.5). -/
def sphericalLattice (N : ℕ) : Finset Wavevector :=
  (cubicLattice N).filter (fun k => waveNormSq k ≤ N ^ 2)

theorem mem_sphericalLattice_iff {N : ℕ} {k : Wavevector} :
    k ∈ sphericalLattice N ↔ k ≠ 0 ∧ waveNormSq k ≤ N ^ 2 := by
  rw [sphericalLattice, Finset.mem_filter, mem_cubicLattice_iff]
  refine ⟨fun ⟨⟨hk, _⟩, hsq⟩ => ⟨hk, hsq⟩, fun ⟨hk, hsq⟩ => ⟨⟨hk, ?_⟩, hsq⟩⟩
  rw [waveSupNorm_le_iff]
  intro i
  have hi2 : (k i).natAbs ^ 2 ≤ N ^ 2 := (natAbs_coord_sq_le_waveNormSq k i).trans hsq
  nlinarith

theorem sphericalLattice_subset_cubicLattice (N : ℕ) :
    sphericalLattice N ⊆ cubicLattice N :=
  Finset.filter_subset _ _

/-- An `O_h`-invariant nonzero finite Fourier truncation domain `D ⊂ ℤ³ \ {0}`. -/
def IsOctahedralTruncation (D : Finset Wavevector) : Prop :=
  (0 : Wavevector) ∉ D ∧ ∀ g : OctahedralElem, ∀ k ∈ D, octAct g k ∈ D

theorem isOctahedralTruncation_cubicLattice (N : ℕ) :
    IsOctahedralTruncation (cubicLattice N) := by
  refine ⟨by simp [cubicLattice], ?_⟩
  intro g k hk
  rw [mem_cubicLattice_iff] at hk ⊢
  exact ⟨(octAct_eq_zero_iff g).not.mpr hk.1, by rw [waveSupNorm_octAct]; exact hk.2⟩

theorem isOctahedralTruncation_sphericalLattice (N : ℕ) :
    IsOctahedralTruncation (sphericalLattice N) := by
  refine ⟨by simp [sphericalLattice, cubicLattice], ?_⟩
  intro g k hk
  rw [mem_sphericalLattice_iff] at hk ⊢
  exact ⟨(octAct_eq_zero_iff g).not.mpr hk.1, by rw [waveNormSq_octAct]; exact hk.2⟩

/-- Quotient orbit set `O(D) = D / O_h` of an `O_h`-invariant truncation `D`. -/
def orbitSet (D : Finset Wavevector) : Finset (Finset Wavevector) :=
  D.image octOrbit

theorem octOrbit_subset_of_mem {D : Finset Wavevector} (hD : IsOctahedralTruncation D)
    {k : Wavevector} (hk : k ∈ D) : octOrbit k ⊆ D := by
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨g, _, rfl⟩
  exact hD.2 g k hk

/-! ### Exact Mode-Level Triad Count and Closed-Form `O_h`-Orbit Count `Nat.choose (N + 3) 3 - 1` -/

/-- Number of ordered mode triads `(p, k - p) ∈ D × D` attached to target mode `k`. -/
def modeTriadCount (D : Finset Wavevector) (k : Wavevector) : ℕ :=
  (D.filter (fun p => k - p ∈ D)).card

/-- Exact mode-level triad count in `Λ_N^cube` (`arXiv:2603.23293v1` Theorem 3.1;
`arXiv:2604.12188v1` Theorem 3.1): `T(k, N) = ∏_{i=0}^2 (2N + 1 - |k_i|) - 2`. -/
theorem modeTriadCount_cubicLattice_eq {N : ℕ} {k : Wavevector} (hk : k ∈ cubicLattice N) :
    modeTriadCount (cubicLattice N) k =
      (∏ i : Fin 3, (2 * N + 1 - (k i).natAbs)) - 2 := by
  rcases mem_cubicLattice_iff.mp hk with ⟨hk0, hksup⟩
  have hcoord : ∀ i : Fin 3, (k i).natAbs ≤ N := waveSupNorm_le_iff.mp hksup
  let I : Fin 3 → Finset ℤ :=
    fun i => Finset.Icc (max (-(N : ℤ)) (k i - (N : ℤ))) (min (N : ℤ) (k i + (N : ℤ)))
  let B : Finset Wavevector := Fintype.piFinset I
  have hmemB : ∀ p : Wavevector, p ∈ B ↔ p ∈ fullBox N ∧ k - p ∈ fullBox N := by
    intro p
    simp only [B, Fintype.mem_piFinset, I, Finset.mem_Icc, mem_fullBox_iff, waveSupNorm_le_iff]
    constructor
    · intro hp
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have := hp i; omega
      · have := hp i; dsimp; omega
    · rintro ⟨hp1, hp2⟩ i
      have h1 := hp1 i
      have h2 := hp2 i
      dsimp at h2
      omega
  have h0B : (0 : Wavevector) ∈ B := by
    rw [hmemB]
    refine ⟨?_, ?_⟩
    · rw [mem_fullBox_iff]; simp [waveSupNorm]
    · simp [mem_fullBox_iff, hksup]
  have hkB : k ∈ B := by
    rw [hmemB]
    refine ⟨by rw [mem_fullBox_iff]; exact hksup, ?_⟩
    rw [sub_self, mem_fullBox_iff]; simp [waveSupNorm]
  have hfilter_eq : (cubicLattice N).filter (fun p => k - p ∈ cubicLattice N) =
      (B.erase 0).erase k := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase, hmemB, cubicLattice]
    constructor
    · rintro ⟨⟨hp0, hpbox⟩, ⟨hkp0, hkpbox⟩⟩
      refine ⟨?_, hp0, hpbox, hkpbox⟩
      intro hpk
      exact hkp0 (sub_eq_zero.mpr hpk.symm)
    · rintro ⟨hpk, hp0, hpbox, hkpbox⟩
      refine ⟨⟨hp0, hpbox⟩, ⟨?_, hkpbox⟩⟩
      intro hsub
      exact hpk (sub_eq_zero.mp hsub).symm
  have hcardB : B.card = ∏ i : Fin 3, (2 * N + 1 - (k i).natAbs) := by
    rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [I, Int.card_Icc]
    have hi := hcoord i
    omega
  rw [modeTriadCount, hfilter_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hk0, hkB⟩),
    Finset.card_erase_of_mem h0B, hcardB]
  omega

private def sortedTriples (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ (Finset.range (N + 1) ×ˢ Finset.range (N + 1))).filter
    (fun t => t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1)

private theorem card_sortedPairs (N : ℕ) :
    ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p => p.2 ≤ p.1)).card =
      Nat.choose (N + 2) 2 := by
  induction N with
  | zero => decide
  | succ n ih =>
    let S₁ := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.2 ≤ p.1)
    let S₂ := (Finset.range (n + 2)).image (fun c => (n + 1, c))
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_filter.mp hp1 with ⟨hp1_mem, _⟩
      rcases Finset.mem_product.mp hp1_mem with ⟨hb, _⟩
      rcases Finset.mem_image.mp hp2 with ⟨c, _, hpc⟩
      rw [← hpc, Finset.mem_range] at hb
      omega
    have hunion : (Finset.range (n + 2) ×ˢ Finset.range (n + 2)).filter (fun p => p.2 ≤ p.1) =
        S₁ ∪ S₂ := by
      ext ⟨b, c⟩
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hb, hc⟩, hcb⟩
        by_cases hbn : b = n + 1
        · right; exact ⟨c, hc, hbn.symm, rfl⟩
        · left; omega
      · rintro (⟨⟨hb, hc⟩, hcb⟩ | ⟨c', hc', rfl, rfl⟩)
        · omega
        · omega
    have hcard₂ : S₂.card = Nat.choose (n + 2) 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range,
        Nat.choose_one_right]
    rw [hunion, Finset.card_union_of_disjoint hdisj, ih, hcard₂]
    have hpas : Nat.choose (n + 1 + 2) 2 = Nat.choose (n + 2) 1 + Nat.choose (n + 2) 2 :=
      Nat.choose_succ_succ (n + 2) 1
    omega

private theorem card_sortedTriples (N : ℕ) :
    (sortedTriples N).card = Nat.choose (N + 3) 3 := by
  induction N with
  | zero =>
    have heq : sortedTriples 0 = {(0, 0, 0)} := by decide
    rw [heq]; decide
  | succ n ih =>
    let P := (Finset.range (n + 2) ×ˢ Finset.range (n + 2)).filter (fun p => p.2 ≤ p.1)
    let T₂ : Finset (ℕ × ℕ × ℕ) := P.image (fun p => (n + 1, p.1, p.2))
    have hdisj : Disjoint (sortedTriples n) T₂ := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      have ht1' := Finset.mem_filter.mp ht1
      rcases Finset.mem_product.mp ht1'.1 with ⟨ha, _⟩
      rcases Finset.mem_image.mp ht2 with ⟨p, _, hpt⟩
      rw [← hpt, Finset.mem_range] at ha
      omega
    have hunion : sortedTriples (n + 1) = sortedTriples n ∪ T₂ := by
      ext ⟨a, b, c⟩
      simp only [sortedTriples, T₂, P, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb, hc⟩, hcb, hba⟩
        by_cases han : a = n + 1
        · right; exact ⟨(b, c), ⟨⟨hb, hc⟩, hcb⟩, han.symm, rfl, rfl⟩
        · left; omega
      · rintro (⟨⟨ha, hb, hc⟩, hcb, hba⟩ | ⟨⟨b', c'⟩, ⟨⟨hb', hc'⟩, hcb'⟩, rfl, rfl, rfl⟩)
        · omega
        · omega
    have hcard₂ : T₂.card = Nat.choose (n + 3) 2 := by
      rw [Finset.card_image_of_injective]
      · exact card_sortedPairs (n + 1)
      · rintro ⟨b₁, c₁⟩ ⟨b₂, c₂⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2.1 h.2.2
    rw [hunion, Finset.card_union_of_disjoint hdisj, ih, hcard₂]
    have hpas : Nat.choose (n + 1 + 3) 3 = Nat.choose (n + 3) 2 + Nat.choose (n + 3) 3 :=
      Nat.choose_succ_succ (n + 3) 2
    omega

/-- Exact closed-form `O_h`-orbit count on `Λ_N^cube` (`arXiv:2604.12188v1` Table 1 & Remark 7.2,
proved unconditionally for every `N ≥ 0`): `|O_N^cube| = Nat.choose (N + 3) 3 - 1`. -/
theorem card_orbitSet_cubicLattice (N : ℕ) :
    (orbitSet (cubicLattice N)).card = Nat.choose (N + 3) 3 - 1 := by
  let S := (sortedTriples N).erase (0, 0, 0)
  have h0_mem : (0, 0, 0) ∈ sortedTriples N := by
    simp [sortedTriples]
  have hcardS : S.card = Nat.choose (N + 3) 3 - 1 := by
    rw [Finset.card_erase_of_mem h0_mem, card_sortedTriples]
  rw [← hcardS]
  symm
  refine Finset.card_bij (fun t _ => octOrbit ![(t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ)]) ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ ht
    rcases Finset.mem_erase.mp ht with ⟨hne, hmem⟩
    rcases Finset.mem_filter.mp hmem with ⟨hprod, hcb, hba⟩
    rcases Finset.mem_product.mp hprod with ⟨ha, hbc⟩
    rcases Finset.mem_product.mp hbc with ⟨hb, hc⟩
    rw [Finset.mem_range] at ha hb hc
    dsimp at ha hb hc hcb hba
    refine Finset.mem_image.mpr ⟨![(a : ℤ), (b : ℤ), (c : ℤ)], ?_, rfl⟩
    rw [mem_cubicLattice_iff]
    refine ⟨?_, ?_⟩
    · intro hzero
      apply hne
      have h0 : (a : ℤ) = 0 := congrFun hzero 0
      have h1 : (b : ℤ) = 0 := congrFun hzero 1
      have h2 : (c : ℤ) = 0 := congrFun hzero 2
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      have hc0 : c = 0 := by omega
      rw [ha0, hb0, hc0]
    · rw [waveSupNorm_le_iff]
      intro i
      fin_cases i
      · change ((a : ℤ)).natAbs ≤ N; omega
      · change ((b : ℤ)).natAbs ≤ N; omega
      · change ((c : ℤ)).natAbs ≤ N; omega
  · rintro ⟨a₁, b₁, c₁⟩ ht₁ ⟨a₂, b₂, c₂⟩ ht₂ heq
    rcases Finset.mem_filter.mp (Finset.mem_erase.mp ht₁).2 with ⟨_, hcb₁, hba₁⟩
    rcases Finset.mem_filter.mp (Finset.mem_erase.mp ht₂).2 with ⟨_, hcb₂, hba₂⟩
    have hcan := octOrbit_eq_iff_canonicalTriple_eq.mp heq
    rw [canonicalTriple_of_sorted hcb₁ hba₁, canonicalTriple_of_sorted hcb₂ hba₂] at hcan
    exact hcan
  · intro α hα
    rcases Finset.mem_image.mp hα with ⟨k, hk, rfl⟩
    rcases mem_cubicLattice_iff.mp hk with ⟨hk0, hksup⟩
    rcases canonicalTriple_ordered k with ⟨hcb, hba, ha_eq⟩
    refine ⟨canonicalTriple k, ?_, ?_⟩
    · refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro hzero
        apply hk0
        have ha0 : waveSupNorm k = 0 := by
          have : (canonicalTriple k).1 = 0 := congrArg Prod.fst hzero
          omega
        have hall0 := waveSupNorm_le_iff.mp (le_of_eq ha0)
        funext i
        exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (hall0 i))
      · refine Finset.mem_filter.mpr ⟨?_, hcb, hba⟩
        simp only [Finset.mem_product, Finset.mem_range]
        omega
    · rw [octOrbit_eq_iff_canonicalTriple_eq, canonicalTriple_of_sorted hcb hba]

theorem card_orbitSet_cubicLattice_le_cube (N : ℕ) :
    (orbitSet (cubicLattice N)).card ≤ (N + 1) ^ 3 := by
  rw [card_orbitSet_cubicLattice]
  have h6 : 6 * Nat.choose (N + 3) 3 = (N + 3) * (N + 2) * (N + 1) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (N + 3) 3
    dsimp [Nat.descFactorial, Nat.factorial] at h
    have h2 : N + 3 - 2 = N + 1 := by omega
    rw [h2] at h
    linarith
  have hquad : (N + 3) * (N + 2) ≤ 6 * (N + 1) ^ 2 := by nlinarith
  have h6le : 6 * (Nat.choose (N + 3) 3 - 1) ≤ 6 * (N + 1) ^ 3 := by
    calc
      6 * (Nat.choose (N + 3) 3 - 1) ≤ 6 * Nat.choose (N + 3) 3 :=
        Nat.mul_le_mul_left 6 (Nat.sub_le _ _)
      _ = ((N + 3) * (N + 2)) * (N + 1) := h6
      _ ≤ (6 * (N + 1) ^ 2) * (N + 1) := Nat.mul_le_mul_right (N + 1) hquad
      _ = 6 * (N + 1) ^ 3 := by ring
  omega

/-! ## Global Orbit-Space Cauchy–Schwarz & Settlement of Kiriukhin's Conjecture 13.5 -/

/-- Number of ordered triads `(k, p, k - p)` with `k ∈ α`, `p ∈ β`, and `k - p ∈ D`. -/
def orbitTriadCount (D α β : Finset Wavevector) : ℕ :=
  ((α ×ˢ β).filter (fun kp => kp.1 - kp.2 ∈ D)).card

/-- Unweighted square-root incidence row sum `∑_{β ∈ O(D)} √Γ^D(α, β)`. -/
noncomputable def orbitTriadSqrtSum (D α : Finset Wavevector) : ℝ :=
  ∑ β ∈ orbitSet D, Real.sqrt (orbitTriadCount D α β : ℝ)

/-- Maximum orbit-triad square-root sum `S^D = max_{α ∈ O(D)} ∑_{β ∈ O(D)} √Γ^D(α, β)`. -/
noncomputable def maxOrbitTriadSqrtSum (D : Finset Wavevector) : ℝ :=
  if h : (orbitSet D).Nonempty then
    (orbitSet D).sup' h (orbitTriadSqrtSum D)
  else 0

theorem orbitTriadSqrtSum_nonneg (D α : Finset Wavevector) :
    0 ≤ orbitTriadSqrtSum D α :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem le_maxOrbitTriadSqrtSum {D α : Finset Wavevector} (hα : α ∈ orbitSet D) :
    orbitTriadSqrtSum D α ≤ maxOrbitTriadSqrtSum D := by
  have hne : (orbitSet D).Nonempty := ⟨α, hα⟩
  dsimp [maxOrbitTriadSqrtSum]
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (orbitTriadSqrtSum D) hα

theorem maxOrbitTriadSqrtSum_le_iff {D : Finset Wavevector} {B : ℝ} (hB : 0 ≤ B) :
    maxOrbitTriadSqrtSum D ≤ B ↔ ∀ α ∈ orbitSet D, orbitTriadSqrtSum D α ≤ B := by
  dsimp [maxOrbitTriadSqrtSum]
  by_cases h : (orbitSet D).Nonempty
  · simp only [h, ↓reduceDIte, Finset.sup'_le_iff]
  · simp only [h, ↓reduceDIte]
    have hemp : orbitSet D = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [hemp, hB]

/-- Elementary finite Cauchy–Schwarz inequality `(∑_{x ∈ S} √(f x))² ≤ |S| · ∑_{x ∈ S} f x`. -/
theorem sq_sum_sqrt_le_card_mul_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) :
    (∑ x ∈ S, Real.sqrt (f x)) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, f x := by
  have hdiff : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (Real.sqrt (f x) - Real.sqrt (f y)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ x ∈ S, ∑ y ∈ S, (Real.sqrt (f x) - Real.sqrt (f y)) ^ 2 =
      2 * (S.card : ℝ) * (∑ x ∈ S, f x) - 2 * (∑ x ∈ S, Real.sqrt (f x)) ^ 2 := by
    have hsq : ∀ x ∈ S, Real.sqrt (f x) ^ 2 = f x := fun x hx => Real.sq_sqrt (hf x hx)
    calc
      ∑ x ∈ S, ∑ y ∈ S, (Real.sqrt (f x) - Real.sqrt (f y)) ^ 2
          = ∑ x ∈ S, ∑ y ∈ S,
              (Real.sqrt (f x) ^ 2 - 2 * (Real.sqrt (f x) * Real.sqrt (f y)) + Real.sqrt (f y) ^ 2) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ x ∈ S, ∑ y ∈ S, (f x - 2 * (Real.sqrt (f x) * Real.sqrt (f y)) + f y) := by
            refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
            rw [hsq x hx, hsq y hy]
      _ = (S.card : ℝ) * (∑ x ∈ S, f x) - 2 * (∑ x ∈ S, Real.sqrt (f x)) ^ 2 +
            (S.card : ℝ) * (∑ y ∈ S, f y) := by
            simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
              Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
            ring
      _ = 2 * (S.card : ℝ) * (∑ x ∈ S, f x) - 2 * (∑ x ∈ S, Real.sqrt (f x)) ^ 2 := by ring
  linarith

/-- Fiber-partition identity over `O_h`-orbits: for any `O_h`-invariant `D` and `φ : Wavevector → ℝ`,
`∑_{β ∈ O(D)} ∑_{p ∈ β} φ(p) = ∑_{p ∈ D} φ(p)`. -/
theorem sum_orbitSet_sum_eq {D : Finset Wavevector} (hD : IsOctahedralTruncation D)
    (φ : Wavevector → ℝ) :
    (∑ β ∈ orbitSet D, ∑ p ∈ β, φ p) = ∑ p ∈ D, φ p := by
  have hmaps : ∀ p ∈ D, octOrbit p ∈ orbitSet D :=
    fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps φ]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rcases Finset.mem_image.mp hβ with ⟨p₀, hp₀, rfl⟩
  have hfib : D.filter (fun p => octOrbit p = octOrbit p₀) = octOrbit p₀ := by
    ext p
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_, heq⟩
      rw [← heq]
      exact self_mem_octOrbit p
    · intro hp
      exact ⟨octOrbit_subset_of_mem hD hp₀ hp, octOrbit_eq_of_mem hp⟩
  rw [hfib]

/-- Total triad mass out of target orbit `α` across all source orbits `β ∈ O(D)` is at most
`|α| · |D| ≤ 48 · |D|`. -/
theorem sum_orbitTriadCount_le {D α : Finset Wavevector} (hD : IsOctahedralTruncation D)
    (hα : α ∈ orbitSet D) :
    (∑ β ∈ orbitSet D, orbitTriadCount D α β) ≤ 48 * D.card := by
  rcases Finset.mem_image.mp hα with ⟨k₀, _, rfl⟩
  have hcount_eq : ∀ β : Finset Wavevector,
      (orbitTriadCount D (octOrbit k₀) β : ℝ) =
      ∑ k ∈ octOrbit k₀, ∑ p ∈ β, (if k - p ∈ D then (1 : ℝ) else 0) := by
    intro β
    dsimp [orbitTriadCount]
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  have hreal : (∑ β ∈ orbitSet D, (orbitTriadCount D (octOrbit k₀) β : ℝ)) ≤
      48 * (D.card : ℝ) := by
    simp_rw [hcount_eq]
    rw [Finset.sum_comm]
    calc
      (∑ k ∈ octOrbit k₀, ∑ β ∈ orbitSet D, ∑ p ∈ β, (if k - p ∈ D then (1 : ℝ) else 0))
          = ∑ k ∈ octOrbit k₀, ∑ p ∈ D, (if k - p ∈ D then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            exact sum_orbitSet_sum_eq hD (fun p => if k - p ∈ D then (1 : ℝ) else 0)
      _ ≤ ∑ _k ∈ octOrbit k₀, (D.card : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            calc
              (∑ p ∈ D, (if k - p ∈ D then (1 : ℝ) else 0)) ≤ ∑ _p ∈ D, (1 : ℝ) := by
                refine Finset.sum_le_sum fun p _ => ?_
                split_ifs <;> norm_num
              _ = (D.card : ℝ) := by simp
      _ = ((octOrbit k₀).card : ℝ) * (D.card : ℝ) := by simp
      _ ≤ 48 * (D.card : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            exact_mod_cast card_octOrbit_le_48 k₀
  exact_mod_cast hreal

/-- **Universal Global Orbit-Space `O(N³)` Incidence Bound**:
For every `N ≥ 1` and every `O_h`-invariant Fourier truncation `D ⊆ Λ_N^cube` (including both
the cubic truncation `Λ_N^cube` and the spherical truncation `Λ_N^sph`),
`max_{α ∈ O(D)} ∑_{β ∈ O(D)} √Γ^D(α, β) ≤ 20 (N + 1)³` with zero logarithmic or `N^ε` loss,
strictly improving Proposition 4.9 (`C_ε N^(4+ε)`) of `arXiv:2604.12188v1`. -/
theorem universal_octahedral_orbitTriadSqrtSum_le {N : ℕ} {D : Finset Wavevector}
    (hD : IsOctahedralTruncation D) (hsub : D ⊆ cubicLattice N) :
    maxOrbitTriadSqrtSum D ≤ 20 * ((N : ℝ) + 1) ^ 3 := by
  rw [maxOrbitTriadSqrtSum_le_iff (by positivity)]
  intro α hα
  have horb_sub : orbitSet D ⊆ orbitSet (cubicLattice N) := Finset.image_subset_image hsub
  have horb_card : (orbitSet D).card ≤ (N + 1) ^ 3 :=
    (Finset.card_le_card horb_sub).trans (card_orbitSet_cubicLattice_le_cube N)
  have hD_card : D.card ≤ (2 * N + 1) ^ 3 - 1 :=
    (Finset.card_le_card hsub).trans (le_of_eq (card_cubicLattice N))
  have hD_le : D.card ≤ 8 * (N + 1) ^ 3 := by
    have : (2 * N + 1) ^ 3 - 1 ≤ (2 * (N + 1)) ^ 3 := by
      have hle : 2 * N + 1 ≤ 2 * (N + 1) := by omega
      exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left hle 3)
    have h8 : (2 * (N + 1)) ^ 3 = 8 * (N + 1) ^ 3 := by ring
    exact hD_card.trans (h8 ▸ this)
  have hmass : (∑ β ∈ orbitSet D, orbitTriadCount D α β) ≤ 384 * (N + 1) ^ 3 := by
    calc
      (∑ β ∈ orbitSet D, orbitTriadCount D α β) ≤ 48 * D.card := sum_orbitTriadCount_le hD hα
      _ ≤ 48 * (8 * (N + 1) ^ 3) := Nat.mul_le_mul_left 48 hD_le
      _ = 384 * (N + 1) ^ 3 := by ring
  have hcs := sq_sum_sqrt_le_card_mul_sum (orbitSet D)
    (fun β => (orbitTriadCount D α β : ℝ)) (fun _ _ => Nat.cast_nonneg _)
  have hsq_le : (orbitTriadSqrtSum D α) ^ 2 ≤ (20 * ((N : ℝ) + 1) ^ 3) ^ 2 := by
    have horb_r : ((orbitSet D).card : ℝ) ≤ ((N : ℝ) + 1) ^ 3 := by exact_mod_cast horb_card
    have hmass_r : (∑ β ∈ orbitSet D, (orbitTriadCount D α β : ℝ)) ≤
        384 * ((N : ℝ) + 1) ^ 3 := by exact_mod_cast hmass
    have hprod : ((orbitSet D).card : ℝ) * (∑ β ∈ orbitSet D, (orbitTriadCount D α β : ℝ)) ≤
        (((N : ℝ) + 1) ^ 3) * (384 * ((N : ℝ) + 1) ^ 3) :=
      mul_le_mul horb_r hmass_r (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
    dsimp [orbitTriadSqrtSum]
    nlinarith [hcs, hprod, show (0 : ℝ) ≤ ((N : ℝ) + 1) ^ 6 by positivity]
  exact le_of_sq_le_sq hsq_le (by positivity)

/-! ### Matching Spherical Lower Bound and Settlement of Conjecture 13.5 -/

private def strictPosTriples (M : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 M ×ˢ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M)).filter
    (fun t => t.2.2 < t.2.1 ∧ t.2.1 < t.1)

private theorem card_strictPosTriples (M : ℕ) :
    (strictPosTriples M).card = Nat.choose M 3 := by
  by_cases hlt : M < 3
  · have hchoose : Nat.choose M 3 = 0 := Nat.choose_eq_zero_of_lt hlt
    rw [hchoose, Finset.card_eq_zero]
    dsimp [strictPosTriples]
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨a, b, c⟩ hmem ⟨hcb, hba⟩
    rcases Finset.mem_product.mp hmem with ⟨ha, hbc⟩
    rcases Finset.mem_product.mp hbc with ⟨_, hc⟩
    rw [Finset.mem_Icc] at ha hc
    dsimp at ha hc hcb hba
    omega
  · have hM : M - 3 + 3 = M := by omega
    rw [← hM, ← card_sortedTriples (M - 3)]
    refine Finset.card_bij (fun t _ => (t.1 - 3, t.2.1 - 2, t.2.2 - 1)) ?_ ?_ ?_
    · rintro ⟨a, b, c⟩ ht
      rcases Finset.mem_filter.mp ht with ⟨hmem, hcb, hba⟩
      rcases Finset.mem_product.mp hmem with ⟨ha, hbc⟩
      rcases Finset.mem_product.mp hbc with ⟨hb, hc⟩
      rw [Finset.mem_Icc] at ha hb hc
      dsimp at ha hb hc hcb hba
      simp only [sortedTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · rintro ⟨a₁, b₁, c₁⟩ ht₁ ⟨a₂, b₂, c₂⟩ ht₂ heq
      rcases Finset.mem_filter.mp ht₁ with ⟨hmem₁, hcb₁, hba₁⟩
      rcases Finset.mem_product.mp hmem₁ with ⟨ha₁, hbc₁⟩
      rcases Finset.mem_product.mp hbc₁ with ⟨_, hc₁⟩
      rcases Finset.mem_filter.mp ht₂ with ⟨hmem₂, hcb₂, hba₂⟩
      rcases Finset.mem_product.mp hmem₂ with ⟨ha₂, hbc₂⟩
      rcases Finset.mem_product.mp hbc₂ with ⟨_, hc₂⟩
      rw [Finset.mem_Icc] at ha₁ hc₁ ha₂ hc₂
      dsimp at ha₁ hc₁ ha₂ hc₂ hcb₁ hba₁ hcb₂ hba₂
      simp only [Prod.mk.injEq] at heq
      ext <;> dsimp <;> omega
    · rintro ⟨x, y, z⟩ ht
      rcases Finset.mem_filter.mp ht with ⟨hmem, hzy, hyx⟩
      rcases Finset.mem_product.mp hmem with ⟨hx, hyz⟩
      rcases Finset.mem_product.mp hyz with ⟨hy, hz⟩
      rw [Finset.mem_range] at hx hy hz
      dsimp at hx hy hz hzy hyx
      refine ⟨(x + 3, y + 2, z + 1), ?_, ?_⟩
      · simp only [strictPosTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
      · ext <;> dsimp <;> omega

/-- Matching cubic-order lower bound on `S^sph(N)` for the spherical truncation `Λ_N^sph`:
for every `N ≥ 6`, the axial target orbit `α₀ = O_h · (1, 0, 0)` interacts with at least
`Nat.choose (N / 2) 3` distinct spherical source orbits with `Γ^sph(α₀, β) ≥ 6`. -/
theorem spherical_maxOrbitTriadSqrtSum_lower {N : ℕ} (hN : 6 ≤ N) :
    Real.sqrt 6 * (Nat.choose (N / 2) 3 : ℝ) ≤ maxOrbitTriadSqrtSum (sphericalLattice N) := by
  let D := sphericalLattice N
  have hD : IsOctahedralTruncation D := isOctahedralTruncation_sphericalLattice N
  let k₀ : Wavevector := ![1, 0, 0]
  have hk₀_mem : k₀ ∈ D := by
    rw [mem_sphericalLattice_iff]
    refine ⟨?_, ?_⟩
    · intro h
      have h0 : (1 : ℤ) = 0 := congrFun h 0
      omega
    · dsimp [waveNormSq, k₀]; nlinarith
  have hα₀_mem : octOrbit k₀ ∈ orbitSet D :=
    Finset.mem_image.mpr ⟨k₀, hk₀_mem, rfl⟩
  let T := strictPosTriples (N / 2)
  let orbMap : (ℕ × ℕ × ℕ) → Finset Wavevector :=
    fun t => octOrbit ![(t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ)]
  have horb_inj : Set.InjOn orbMap T := by
    rintro ⟨a₁, b₁, c₁⟩ ht₁ ⟨a₂, b₂, c₂⟩ ht₂ heq
    have ht₁' := Finset.mem_filter.mp ht₁
    have ht₂' := Finset.mem_filter.mp ht₂
    have hcan := octOrbit_eq_iff_canonicalTriple_eq.mp heq
    rw [canonicalTriple_of_sorted (le_of_lt ht₁'.2.1) (le_of_lt ht₁'.2.2),
        canonicalTriple_of_sorted (le_of_lt ht₂'.2.1) (le_of_lt ht₂'.2.2)] at hcan
    exact hcan
  have horb_sub : T.image orbMap ⊆ orbitSet D := by
    intro β hβ
    rcases Finset.mem_image.mp hβ with ⟨⟨a, b, c⟩, ht, rfl⟩
    have ht' := Finset.mem_filter.mp ht
    rcases Finset.mem_product.mp ht'.1 with ⟨ha, hbc⟩
    rcases Finset.mem_product.mp hbc with ⟨hb, hc⟩
    rw [Finset.mem_Icc] at ha hb hc
    dsimp at ha hb hc
    refine Finset.mem_image.mpr ⟨![(a : ℤ), (b : ℤ), (c : ℤ)], ?_, rfl⟩
    rw [mem_sphericalLattice_iff]
    refine ⟨?_, ?_⟩
    · intro h
      have h0 : (a : ℤ) = 0 := congrFun h 0
      omega
    · dsimp [waveNormSq]
      have hhalf : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
      nlinarith
  have htriad_ge6 : ∀ t ∈ T, 6 ≤ orbitTriadCount D (octOrbit k₀) (orbMap t) := by
    rintro ⟨a, b, c⟩ ht
    have ht' := Finset.mem_filter.mp ht
    rcases Finset.mem_product.mp ht'.1 with ⟨ha, hbc⟩
    rcases Finset.mem_product.mp hbc with ⟨hb, hc⟩
    rw [Finset.mem_Icc] at ha hb hc
    dsimp at ha hb hc
    have hcb : c < b := ht'.2.1
    have hba : b < a := ht'.2.2
    let p₀ : Wavevector := ![(a : ℤ), (b : ℤ), (c : ℤ)]
    have hdiff_D : k₀ - p₀ ∈ D := by
      rw [mem_sphericalLattice_iff]
      refine ⟨?_, ?_⟩
      · intro h
        have h1 : (k₀ - p₀) 1 = 0 := congrFun h 1
        dsimp [k₀, p₀] at h1
        omega
      · dsimp [waveNormSq, k₀, p₀]
        have ha_abs : ((1 : ℤ) - (a : ℤ)).natAbs = a - 1 := by omega
        have hb_abs : ((0 : ℤ) - (b : ℤ)).natAbs = b := by omega
        have hc_abs : ((0 : ℤ) - (c : ℤ)).natAbs = c := by omega
        rw [ha_abs, hb_abs, hc_abs]
        have hhalf : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
        have ha3 : 3 ≤ a := by omega
        zify [show 1 ≤ a by omega]
        nlinarith
    have hcount_sum : orbitTriadCount D (octOrbit k₀) (orbMap (a, b, c)) =
        ∑ k ∈ octOrbit k₀, ((orbMap (a, b, c)).filter (fun p => k - p ∈ D)).card := by
      dsimp [orbitTriadCount]
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.card_filter]
    rw [hcount_sum, ← card_octOrbit_axial]
    calc
      (octOrbit ![1, 0, 0]).card = ∑ _k ∈ octOrbit k₀, 1 := by simp [k₀]
      _ ≤ ∑ k ∈ octOrbit k₀, ((orbMap (a, b, c)).filter (fun p => k - p ∈ D)).card := by
            refine Finset.sum_le_sum fun k hk => ?_
            rcases Finset.mem_image.mp hk with ⟨g, _, rfl⟩
            refine Finset.card_pos.mpr ⟨octAct g p₀, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
            · exact octAct_mem_octOrbit g (self_mem_octOrbit p₀)
            · rw [← octAct_sub]
              exact hD.2 g (k₀ - p₀) hdiff_D
  calc
    Real.sqrt 6 * (Nat.choose (N / 2) 3 : ℝ)
        = Real.sqrt 6 * (T.card : ℝ) := by rw [card_strictPosTriples]
    _ = ∑ _t ∈ T.image orbMap, Real.sqrt 6 := by
          rw [Finset.sum_const, Finset.card_image_of_injOn horb_inj, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ β ∈ T.image orbMap, Real.sqrt (orbitTriadCount D (octOrbit k₀) β : ℝ) := by
          refine Finset.sum_le_sum fun β hβ => ?_
          rcases Finset.mem_image.mp hβ with ⟨t, ht, rfl⟩
          exact Real.sqrt_le_sqrt (by exact_mod_cast htriad_ge6 t ht)
    _ ≤ orbitTriadSqrtSum D (octOrbit k₀) :=
          Finset.sum_le_sum_of_subset_of_nonneg horb_sub (fun _ _ _ => Real.sqrt_nonneg _)
    _ ≤ maxOrbitTriadSqrtSum D := le_maxOrbitTriadSqrtSum hα₀_mem

/-- **Affirmative Log-Free (`c = 0`) Settlement of Kiriukhin's Conjecture 13.5 (Remark 11.1 /
Table 6 Maximum Square-Root Row-Sum Interpretation)** (`arXiv:2603.23293v1`, March 24, 2026):
For the spherical 3D Navier–Stokes Fourier–Galerkin truncation `Λ_N^sph = {k ∈ ℤ³ \ {0} : |k|² ≤ N²}`,
the maximum square-root row sum `maxOrbitTriadSqrtSum (sphericalLattice N)` satisfies
`(1 / 250) N³ ≤ maxOrbitTriadSqrtSum (sphericalLattice N) ≤ 30 N³` for every `N ≥ 8` (`c = 0`).
For the Remark 13.4 diagonal-sum interpretation `∑_α Γ^sph(α, α)`, see
`kiriukhin_conjecture_diagonal_interpretation_settled`. -/
theorem kiriukhin_conjecture_13_5_settled {N : ℕ} (hN : 8 ≤ N) :
    ((1 : ℝ) / 250) * (N : ℝ) ^ 3 ≤ maxOrbitTriadSqrtSum (sphericalLattice N) ∧
    maxOrbitTriadSqrtSum (sphericalLattice N) ≤ 30 * (N : ℝ) ^ 3 := by
  constructor
  · have hlow := spherical_maxOrbitTriadSqrtSum_lower (by omega : 6 ≤ N)
    let m := N / 2
    have hm4 : 4 ≤ m := by omega
    have h6choose : 6 * Nat.choose m 3 = m * (m - 1) * (m - 2) := by
      have h := Nat.descFactorial_eq_factorial_mul_choose m 3
      dsimp [Nat.descFactorial, Nat.factorial] at h
      linarith
    have hsqrt2 : (2 : ℝ) ≤ Real.sqrt 6 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hchoose_r : (6 : ℝ) * (Nat.choose m 3 : ℝ) =
        (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
      have hm1 : 1 ≤ m := by omega
      have hm2 : 2 ≤ m := by omega
      have : ((m * (m - 1) * (m - 2) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
        push_cast [Nat.cast_sub hm1, Nat.cast_sub hm2]
        ring
      rw [← this, ← Nat.cast_ofNat, ← Nat.cast_mul, h6choose]
    have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    have hN_r : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN_le_2m1 : (N : ℝ) ≤ 2 * (m : ℝ) + 1 := by
      have : N ≤ 2 * m + 1 := by omega
      exact_mod_cast this
    have hm_ge : (4 : ℝ) / 9 * (N : ℝ) ≤ (m : ℝ) := by linarith
    have hpoly : (3 : ℝ) / 8 * (m : ℝ) ^ 3 ≤ (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
      nlinarith [sq_nonneg ((m : ℝ) - 4)]
    have hcube_le : ((4 : ℝ) / 9 * (N : ℝ)) ^ 3 ≤ (m : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hm_ge 3
    have hchoose_lb : ((1 : ℝ) / 250) * (N : ℝ) ^ 3 ≤ 2 * (Nat.choose m 3 : ℝ) := by
      nlinarith [hchoose_r, hpoly, hcube_le, show (0 : ℝ) ≤ (N : ℝ) ^ 3 by positivity]
    have h2_le_sqrt : 2 * (Nat.choose m 3 : ℝ) ≤ Real.sqrt 6 * (Nat.choose m 3 : ℝ) :=
      mul_le_mul_of_nonneg_right hsqrt2 (Nat.cast_nonneg _)
    linarith
  · have hup := universal_octahedral_orbitTriadSqrtSum_le
      (isOctahedralTruncation_sphericalLattice N) (sphericalLattice_subset_cubicLattice N)
    have hN_r : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h98 : (N : ℝ) + 1 ≤ (9 : ℝ) / 8 * (N : ℝ) := by linarith
    have hpow : ((N : ℝ) + 1) ^ 3 ≤ ((9 : ℝ) / 8 * (N : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h98 3
    nlinarith [hup, hpow, show (0 : ℝ) ≤ (N : ℝ) ^ 3 by positivity]

/-! ### Remark 13.4 Diagonal Triad-Sum Interpretation of Conjecture 13.5 -/

/-- Diagonal orbit-triad sum `D^D = ∑_{α ∈ O(D)} Γ^D(α, α)` (the statistic printed in Remark 13.4
immediately preceding Conjecture 13.5 of `arXiv:2603.23293v1`, as distinct from Remark 11.1 and
Table 6's maximum square-root row sum `maxOrbitTriadSqrtSum`). -/
def diagonalOrbitTriadSum (D : Finset Wavevector) : ℕ :=
  ∑ α ∈ orbitSet D, orbitTriadCount D α α

theorem diagonalOrbitTriadSum_eq_canonicalTriple_sum {D : Finset Wavevector}
    (hD : IsOctahedralTruncation D) :
    diagonalOrbitTriadSum D =
      ∑ k ∈ D, (D.filter (fun p => canonicalTriple p = canonicalTriple k ∧ k - p ∈ D)).card := by
  have hreal :
      (diagonalOrbitTriadSum D : ℝ) =
        ∑ k ∈ D,
          ((D.filter (fun p => canonicalTriple p = canonicalTriple k ∧ k - p ∈ D)).card : ℝ) := by
    dsimp [diagonalOrbitTriadSum]
    rw [Nat.cast_sum]
    have horb : ∀ α ∈ orbitSet D,
        (orbitTriadCount D α α : ℝ) =
          ∑ k ∈ α,
            ((D.filter (fun p => canonicalTriple p = canonicalTriple k ∧ k - p ∈ D)).card : ℝ) := by
      intro α hα
      rcases Finset.mem_image.mp hα with ⟨k₀, hk₀, rfl⟩
      have hcnt : orbitTriadCount D (octOrbit k₀) (octOrbit k₀) =
          ∑ k ∈ octOrbit k₀, ((octOrbit k₀).filter (fun p => k - p ∈ D)).card := by
        dsimp [orbitTriadCount]
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.card_filter]
      rw [hcnt, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hfilt : (octOrbit k₀).filter (fun p => k - p ∈ D) =
          D.filter (fun p => canonicalTriple p = canonicalTriple k ∧ k - p ∈ D) := by
        ext p
        simp only [Finset.mem_filter]
        have hk_orb : octOrbit k = octOrbit k₀ := octOrbit_eq_of_mem hk
        constructor
        · rintro ⟨hp_orb, hdiff⟩
          refine ⟨octOrbit_subset_of_mem hD hk₀ hp_orb, ?_, hdiff⟩
          exact octOrbit_eq_iff_canonicalTriple_eq.mp ((octOrbit_eq_of_mem hp_orb).trans hk_orb.symm)
        · rintro ⟨_, hcan, hdiff⟩
          refine ⟨?_, hdiff⟩
          rw [← hk_orb, ← octOrbit_eq_iff_canonicalTriple_eq.mpr hcan]
          exact self_mem_octOrbit p
      rw [hfilt]
    rw [Finset.sum_congr rfl horb]
    exact sum_orbitSet_sum_eq hD
      (fun k => ((D.filter (fun p => canonicalTriple p = canonicalTriple k ∧ k - p ∈ D)).card : ℝ))
  exact_mod_cast hreal

/-- Direct verification at radius `N = 2` distinguishing Remark 13.4's diagonal sum (`126`) from
Remark 11.1 / Table 6's maximum square-root row sum (`25.21144... ≈ 25.2`). -/
theorem diagonalOrbitTriadSum_sphericalLattice_radius_two :
    diagonalOrbitTriadSum (sphericalLattice 2) = 126 := by
  rw [diagonalOrbitTriadSum_eq_canonicalTriple_sum (isOctahedralTruncation_sphericalLattice 2)]
  decide

/-- Universal `O(N³)` upper bound on the Remark 13.4 diagonal orbit-triad sum across all
`O_h`-invariant truncations `D ⊆ Λ_N^cube`. -/
theorem universal_octahedral_diagonalOrbitTriadSum_le {N : ℕ} {D : Finset Wavevector}
    (hD : IsOctahedralTruncation D) (hsub : D ⊆ cubicLattice N) :
    diagonalOrbitTriadSum D ≤ 384 * (N + 1) ^ 3 := by
  have hD_card : D.card ≤ (2 * N + 1) ^ 3 - 1 :=
    (Finset.card_le_card hsub).trans (le_of_eq (card_cubicLattice N))
  have hD_le : D.card ≤ 8 * (N + 1) ^ 3 := by
    have : (2 * N + 1) ^ 3 - 1 ≤ (2 * (N + 1)) ^ 3 := by
      have hle : 2 * N + 1 ≤ 2 * (N + 1) := by omega
      exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left hle 3)
    have h8 : (2 * (N + 1)) ^ 3 = 8 * (N + 1) ^ 3 := by ring
    exact hD_card.trans (h8 ▸ this)
  have hdiag_le : ∀ α ∈ orbitSet D, orbitTriadCount D α α ≤ 48 * α.card := by
    intro α hα
    rcases Finset.mem_image.mp hα with ⟨k₀, _, rfl⟩
    calc
      orbitTriadCount D (octOrbit k₀) (octOrbit k₀)
          ≤ ((octOrbit k₀) ×ˢ (octOrbit k₀)).card := Finset.card_filter_le _ _
      _ = (octOrbit k₀).card * (octOrbit k₀).card := Finset.card_product _ _
      _ ≤ 48 * (octOrbit k₀).card := Nat.mul_le_mul_right _ (card_octOrbit_le_48 k₀)
  have hsum_card_real : (∑ α ∈ orbitSet D, (α.card : ℝ)) = (D.card : ℝ) := by
    have h1 : ∀ α : Finset Wavevector, (α.card : ℝ) = ∑ _k ∈ α, (1 : ℝ) := fun _ => by simp
    simp_rw [h1]
    simpa using sum_orbitSet_sum_eq hD (fun _ => (1 : ℝ))
  have hsum_card : (∑ α ∈ orbitSet D, α.card) = D.card := by
    exact_mod_cast hsum_card_real
  calc
    diagonalOrbitTriadSum D
        ≤ ∑ α ∈ orbitSet D, 48 * α.card := Finset.sum_le_sum hdiag_le
    _ = 48 * (∑ α ∈ orbitSet D, α.card) := (Finset.mul_sum _ _ _).symm
    _ = 48 * D.card := by rw [hsum_card]
    _ ≤ 48 * (8 * (N + 1) ^ 3) := Nat.mul_le_mul_left 48 hD_le
    _ = 384 * (N + 1) ^ 3 := by ring

/-- Matching cubic lower bound `(N / 4)³ ≤ D^sph(N)` on the spherical diagonal triad sum via
antipodal pairs `(k, -k)` (`k - (-k) = 2 k ∈ Λ_N^sph`) on the positive octant box
`{1, ..., ⌊N / 4⌋}³`. -/
theorem spherical_diagonalOrbitTriadSum_lower (N : ℕ) :
    (N / 4) ^ 3 ≤ diagonalOrbitTriadSum (sphericalLattice N) := by
  let D := sphericalLattice N
  have hD : IsOctahedralTruncation D := isOctahedralTruncation_sphericalLattice N
  have hdiag_mode_real :
      (diagonalOrbitTriadSum D : ℝ) =
        ∑ k ∈ D, (((octOrbit k).filter (fun p => k - p ∈ D)).card : ℝ) := by
    dsimp [diagonalOrbitTriadSum]
    rw [Nat.cast_sum]
    have horb : ∀ α ∈ orbitSet D,
        (orbitTriadCount D α α : ℝ) =
          ∑ k ∈ α, (((octOrbit k).filter (fun p => k - p ∈ D)).card : ℝ) := by
      intro α hα
      rcases Finset.mem_image.mp hα with ⟨k₀, _, rfl⟩
      have hcnt : orbitTriadCount D (octOrbit k₀) (octOrbit k₀) =
          ∑ k ∈ octOrbit k₀, ((octOrbit k₀).filter (fun p => k - p ∈ D)).card := by
        dsimp [orbitTriadCount]
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.card_filter]
      rw [hcnt, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [octOrbit_eq_of_mem hk]
    rw [Finset.sum_congr rfl horb]
    exact sum_orbitSet_sum_eq hD (fun k => (((octOrbit k).filter (fun p => k - p ∈ D)).card : ℝ))
  have hdiag_mode :
      diagonalOrbitTriadSum D = ∑ k ∈ D, ((octOrbit k).filter (fun p => k - p ∈ D)).card := by
    exact_mod_cast hdiag_mode_real
  let M := N / 4
  let B : Finset (ℕ × ℕ × ℕ) := Finset.Icc 1 M ×ˢ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M)
  let vecMap : (ℕ × ℕ × ℕ) → Wavevector := fun t => ![(t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ)]
  have hinj : Set.InjOn vecMap B := by
    rintro ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ h
    have h0 : (a₁ : ℤ) = (a₂ : ℤ) := congrFun h 0
    have h1 : (b₁ : ℤ) = (b₂ : ℤ) := congrFun h 1
    have h2 : (c₁ : ℤ) = (c₂ : ℤ) := congrFun h 2
    ext <;> dsimp <;> omega
  have h4M : 4 * M ≤ N := Nat.mul_div_le N 4
  have hsub : B.image vecMap ⊆ D := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨⟨a, b, c⟩, ht, rfl⟩
    rcases Finset.mem_product.mp ht with ⟨ha, hbc⟩
    rcases Finset.mem_product.mp hbc with ⟨hb, hc⟩
    rw [Finset.mem_Icc] at ha hb hc
    dsimp at ha hb hc
    rw [mem_sphericalLattice_iff]
    refine ⟨?_, ?_⟩
    · intro h
      have h0 : (a : ℤ) = 0 := congrFun h 0
      omega
    · dsimp [waveNormSq, vecMap]
      nlinarith
  have hpos : ∀ k ∈ B.image vecMap, 1 ≤ ((octOrbit k).filter (fun p => k - p ∈ D)).card := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨⟨a, b, c⟩, ht, rfl⟩
    rcases Finset.mem_product.mp ht with ⟨ha, hbc⟩
    rcases Finset.mem_product.mp hbc with ⟨hb, hc⟩
    rw [Finset.mem_Icc] at ha hb hc
    dsimp at ha hb hc
    refine Finset.card_pos.mpr ⟨-vecMap (a, b, c), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · refine Finset.mem_image.mpr ⟨(Equiv.refl (Fin 3), fun _ => true), Finset.mem_univ _, ?_⟩
      funext i
      dsimp [octAct]
    · rw [mem_sphericalLattice_iff]
      refine ⟨?_, ?_⟩
      · intro h
        have h0 := congrFun h 0
        dsimp [vecMap] at h0
        omega
      · dsimp [waveNormSq, vecMap]
        have ha2 : ((a : ℤ) - -(a : ℤ)).natAbs = 2 * a := by omega
        have hb2 : ((b : ℤ) - -(b : ℤ)).natAbs = 2 * b := by omega
        have hc2 : ((c : ℤ) - -(c : ℤ)).natAbs = 2 * c := by omega
        rw [ha2, hb2, hc2]
        nlinarith
  have hBcard : B.card = M ^ 3 := by
    simp only [B, Finset.card_product, Nat.card_Icc]
    have : M + 1 - 1 = M := by omega
    rw [this]
    ring
  calc
    M ^ 3 = B.card := hBcard.symm
    _ = (B.image vecMap).card := (Finset.card_image_of_injOn hinj).symm
    _ = ∑ _k ∈ B.image vecMap, 1 := by simp
    _ ≤ ∑ k ∈ B.image vecMap, ((octOrbit k).filter (fun p => k - p ∈ D)).card :=
          Finset.sum_le_sum hpos
    _ ≤ ∑ k ∈ D, ((octOrbit k).filter (fun p => k - p ∈ D)).card :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ = diagonalOrbitTriadSum D := hdiag_mode.symm

/-- **Affirmative Log-Free (`c = 0`) Cubic Growth for the Remark 13.4 Diagonal Triad-Sum
Interpretation of Conjecture 13.5** (`arXiv:2603.23293v1` Remark 13.4):
For every `N ≥ 8`, `(1 / 170) N³ ≤ diagonalOrbitTriadSum (sphericalLattice N) ≤ 547 N³`. -/
theorem kiriukhin_conjecture_diagonal_interpretation_settled {N : ℕ} (hN : 8 ≤ N) :
    ((1 : ℝ) / 170) * (N : ℝ) ^ 3 ≤ (diagonalOrbitTriadSum (sphericalLattice N) : ℝ) ∧
    (diagonalOrbitTriadSum (sphericalLattice N) : ℝ) ≤ 547 * (N : ℝ) ^ 3 := by
  constructor
  · have hlow : (((N / 4) ^ 3 : ℕ) : ℝ) ≤ (diagonalOrbitTriadSum (sphericalLattice N) : ℝ) := by
      exact_mod_cast spherical_diagonalOrbitTriadSum_lower N
    let m := N / 4
    have hm2 : 2 ≤ m := by omega
    have hN_le : N ≤ 4 * m + 3 := by omega
    have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hN_r : (N : ℝ) ≤ 4 * (m : ℝ) + 3 := by exact_mod_cast hN_le
    have hm_ge : (2 : ℝ) / 11 * (N : ℝ) ≤ (m : ℝ) := by linarith
    have hcube : ((2 : ℝ) / 11 * (N : ℝ)) ^ 3 ≤ (m : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hm_ge 3
    have hm_pow : (((m ^ 3 : ℕ) : ℝ)) = (m : ℝ) ^ 3 := by push_cast; rfl
    rw [hm_pow] at hlow
    nlinarith [hlow, hcube, show (0 : ℝ) ≤ (N : ℝ) ^ 3 by positivity]
  · have hup : (diagonalOrbitTriadSum (sphericalLattice N) : ℝ) ≤
        384 * ((N : ℝ) + 1) ^ 3 := by
      exact_mod_cast universal_octahedral_diagonalOrbitTriadSum_le
        (isOctahedralTruncation_sphericalLattice N) (sphericalLattice_subset_cubicLattice N)
    have hN_r : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h98 : (N : ℝ) + 1 ≤ (9 : ℝ) / 8 * (N : ℝ) := by linarith
    have hpow : ((N : ℝ) + 1) ^ 3 ≤ ((9 : ℝ) / 8 * (N : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h98 3
    nlinarith [hup, hpow, show (0 : ℝ) ≤ (N : ℝ) ^ 3 by positivity]

end TruthMines.NavierStokes3DOrbitAndAPosteriori
