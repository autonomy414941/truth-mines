module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TruthMines.Core.Analysis.FiniteDimensionalIsometry.Averaging
public import TruthMines.Results.HereditarilyIndecomposableIsometries.MovingProjection

/-!
# Averaging a projection over a group of orthogonal maps

Let `p` be an orthogonal projection of rank `r` on a finite-dimensional real Hilbert space, and `𝒰`
a family of orthogonal maps closed under multiplication whose commutant commutes with `p`. Suppose
that every nonzero vector of the range of `p` has an orbit spanning a subspace of dimension at least
`N`, and let `s` be a finite family of elements of `𝒰`. If `|s| * r ^ 2 < κ * N`, then there is
`u ∈ 𝒰` such that the sum of the traces `tr (v p v⁻¹ u p u⁻¹)` over `v ∈ s` is less than `κ`.

The closed convex hull of the conjugates `u p u⁻¹` contains an operator `Z` commuting with `𝒰`. It
is positive with trace `r`, and an eigenvalue of `Z` on the range of `p` occurs with multiplicity at
least `N`, so it is at most `r / N`. Hence the traces `tr (v p v⁻¹ Z)` are at most `r ^ 2 / N`, and
their sum over `v ∈ s` is at most `|s| * r ^ 2 / N`. The bound for the sum passes from `Z` to one of
the conjugates.
-/

@[expose] public section

open Module Set
open TruthMines.Core.Analysis.FiniteDimensionalIsometry

namespace TruthMines.Results.HereditarilyIndecomposableIsometries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The trace as a linear functional on bounded operators. -/
noncomputable def opTrace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    (H →L[ℝ] H) →ₗ[ℝ] ℝ := (LinearMap.trace ℝ H).comp (ContinuousLinearMap.coeLM ℝ)

theorem opTrace_eq_sum_inner {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ H) (A : H →L[ℝ] H) :
    opTrace H A = ∑ i, inner ℝ (b i) (A (b i)) :=
  LinearMap.trace_eq_sum_inner _ b

theorem opTrace_comp_comm (A A' : H →L[ℝ] H) : opTrace H (A.comp A') = opTrace H (A'.comp A) :=
  LinearMap.trace_mul_comm ℝ (A : H →ₗ[ℝ] H) (A' : H →ₗ[ℝ] H)

theorem opTrace_conjIsometry (u : H ≃ₗᵢ[ℝ] H) (A : H →L[ℝ] H) :
    opTrace H (conjIsometry u A) = opTrace H A := by
  have h1 : conjIsometry u A = ((u : H →L[ℝ] H).comp A).comp (u.symm : H →L[ℝ] H) := rfl
  rw [h1, opTrace_comp_comm]
  congr 1
  ext x
  simp

variable [FiniteDimensional ℝ H]

/-- A positive operator dominates each of its eigenvalues times the multiplicity in trace. -/
theorem mul_finrank_eigenspace_le_opTrace {Z : H →L[ℝ] H}
    (hsymm : ∀ x y, inner ℝ (Z x) y = inner ℝ x (Z y)) (hpos : ∀ x, 0 ≤ inner ℝ (Z x) x) {c : ℝ}
    (W : Submodule ℝ H) (hW : ∀ x ∈ W, Z x = c • x) :
    c * finrank ℝ W ≤ opTrace H Z := by
  let q : H →L[ℝ] H := W.starProjection
  have hq : opTrace H q = finrank ℝ W :=
    LinearMap.IsProj.trace (f := (q : H →ₗ[ℝ] H))
      ⟨fun x => W.starProjection_apply_mem x,
        fun x hx => Submodule.starProjection_eq_self_iff.mpr hx⟩
  have h1 : 0 ≤ opTrace H (Z - c • q) := by
    rw [opTrace_eq_sum_inner (stdOrthonormalBasis ℝ H)]
    refine Finset.sum_nonneg fun i _ => ?_
    generalize stdOrthonormalBasis ℝ H i = x
    let y := q x
    let w := x - q x
    have hy : y ∈ W := W.starProjection_apply_mem x
    have hw : ∀ v ∈ W, inner ℝ v w = 0 := fun v hv =>
      W.sub_starProjection_mem_orthogonal x v hv
    have hx : x = y + w := by simp [y, w]
    have h2 : (Z - c • q) x = Z w := by
      change Z x - c • y = Z w
      rw [hx, map_add, hW y hy, add_sub_cancel_left]
    rw [h2, hx, inner_add_left]
    have h3 : inner ℝ y (Z w) = 0 := by
      rw [← hsymm, hW y hy, real_inner_smul_left, hw y hy, mul_zero]
    rw [h3, zero_add, real_inner_comm]
    exact hpos w
  rw [map_sub, map_smul, hq, smul_eq_mul] at h1
  linarith

/-- A lower bound for a linear functional on a set holds on the closed convex hull. -/
theorem le_of_mem_closure_convexHull {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {O : Set V} {Z : V} (hZ : Z ∈ closure (convexHull ℝ O))
    (f : V →ₗ[ℝ] ℝ) {c : ℝ} (h : ∀ A ∈ O, c ≤ f A) : c ≤ f Z := by
  have h1 : IsClosed {A : V | c ≤ f A} :=
    isClosed_le continuous_const f.continuous_of_finiteDimensional
  exact closure_minimal (convexHull_min h (convex_halfSpace_ge f.isLinear c)) h1 hZ

/-- A linear functional that is constant on a set is constant on the closed convex hull. -/
theorem eq_of_mem_closure_convexHull {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {O : Set V} {Z : V} (hZ : Z ∈ closure (convexHull ℝ O))
    (f : V →ₗ[ℝ] ℝ) {c : ℝ} (h : ∀ A ∈ O, f A = c) : f Z = c := by
  refine le_antisymm ?_ (le_of_mem_closure_convexHull hZ f fun A hA => (h A hA).ge)
  have h1 := le_of_mem_closure_convexHull hZ (-f) (c := -c) fun A hA => by simp [h A hA]
  simpa using h1

/-- Let `Z` be a positive operator commuting with a set `𝒰` of maps and with an orthogonal
projection `p`. If the orbits under `𝒰` of nonzero vectors in the range of `p` span subspaces of
dimension at least `N`, then `N * tr (Z p) ≤ rank p * tr Z`. -/
theorem mul_opTrace_comp_le (𝒰 : Set (H ≃ₗᵢ[ℝ] H)) (p Z : H →L[ℝ] H)
    (hidem : ∀ x, p (p x) = p x)
    (hZs : ∀ x y, inner ℝ (Z x) y = inner ℝ x (Z y)) (hZ0 : ∀ x, 0 ≤ inner ℝ (Z x) x)
    (hZp : ∀ x, Z (p x) = p (Z x)) (hZu : ∀ u ∈ 𝒰, ∀ x, Z (u x) = u (Z x)) {N : ℕ}
    (hN : ∀ x, x ≠ 0 → p x = x → N ≤ finrank ℝ (Submodule.span ℝ ((fun u => u x) '' 𝒰))) :
    N * opTrace H (Z.comp p) ≤ finrank ℝ (p : H →ₗ[ℝ] H).range * opTrace H Z := by
  let R : Submodule ℝ H := (p : H →ₗ[ℝ] H).range
  have hR : ∀ x ∈ R, p x = x := by
    rintro x ⟨y, rfl⟩
    exact hidem y
  have hZR : ∀ x ∈ R, Z x ∈ R := fun x hx => ⟨Z x, by
    change p (Z x) = Z x
    rw [← hZp, hR x hx]⟩
  let ZR : R →ₗ[ℝ] R := (Z : H →ₗ[ℝ] H).restrict hZR
  have hsymm : ZR.IsSymmetric := fun x y => hZs x y
  let b := hsymm.eigenvectorBasis rfl
  let c := hsymm.eigenvalues rfl
  have hb : ∀ i, Z (b i : H) = c i • (b i : H) := fun i =>
    congrArg Subtype.val (hsymm.apply_eigenvectorBasis rfl i)
  have htr : opTrace H (Z.comp p) = ∑ i, c i := by
    have h1 : ∀ x, ((Z.comp p : H →L[ℝ] H) : H →ₗ[ℝ] H) x ∈ R := fun x => hZR _ ⟨x, rfl⟩
    have h2 := LinearMap.trace_restrict_eq_of_forall_mem R _ h1
    have h3 : ((Z.comp p : H →L[ℝ] H) : H →ₗ[ℝ] H).restrict (fun x _ => h1 x) = ZR := by
      ext x
      change Z (p x) = Z x
      rw [hR x x.2]
    rw [h3] at h2
    change LinearMap.trace ℝ H ((Z.comp p : H →L[ℝ] H) : H →ₗ[ℝ] H) = _
    rw [← h2, LinearMap.trace_eq_sum_inner ZR b]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h4 : ZR (b i) = c i • b i := Subtype.ext (hb i)
    rw [h4, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
    simp
  have hc : ∀ i, N * c i ≤ opTrace H Z := by
    intro i
    have hbi : (b i : H) ≠ 0 := by
      intro h
      have h1 : ‖b i‖ = 1 := b.orthonormal.1 i
      have h2 : b i = 0 := Subtype.ext h
      rw [h2, norm_zero] at h1
      exact zero_ne_one h1
    have h0 : 0 ≤ c i := by
      have h1 := hZ0 (b i : H)
      rw [hb i, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
      have h2 : ‖(b i : H)‖ = 1 := b.orthonormal.1 i
      rw [h2] at h1
      simpa using h1
    let W : Submodule ℝ H := Submodule.span ℝ ((fun u : H ≃ₗᵢ[ℝ] H => u (b i : H)) '' 𝒰)
    have hW : ∀ x ∈ W, Z x = c i • x := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨u, hu, rfl⟩ := hx
        change Z (u _) = c i • u _
        rw [hZu u hu, hb i, map_smul]
      | zero => simp
      | add x y _ _ h1 h2 => rw [map_add, h1, h2, smul_add]
      | smul a x _ h1 => rw [map_smul, h1, smul_comm]
    have h1 := mul_finrank_eigenspace_le_opTrace hZs hZ0 W hW
    have h2 : (N : ℝ) ≤ finrank ℝ W := by exact_mod_cast hN _ hbi (hR _ (b i).2)
    nlinarith [mul_le_mul_of_nonneg_left h2 h0]
  rw [htr, Finset.mul_sum]
  calc ∑ i, N * c i ≤ ∑ _i : Fin (finrank ℝ R), opTrace H Z := Finset.sum_le_sum fun i _ => hc i
    _ = finrank ℝ R * opTrace H Z := by simp

/-- **Averaging a projection.** Let `𝒰` be a nonempty set of orthogonal maps closed under
multiplication, and `p` an orthogonal projection commuting with the commutant of `𝒰`. If the orbits
of nonzero vectors in the range of `p` span subspaces of dimension at least `N`, then some conjugate
of `p` under `𝒰` has small trace inner products with finitely many given conjugates. -/
theorem exists_sum_opTrace_conj_lt (𝒰 : Set (H ≃ₗᵢ[ℝ] H)) (hne : 𝒰.Nonempty)
    (hmul : ∀ u ∈ 𝒰, ∀ v ∈ 𝒰, v.trans u ∈ 𝒰) (p : H →L[ℝ] H)
    (hsymm : ∀ x y, inner ℝ (p x) y = inner ℝ x (p y)) (hidem : ∀ x, p (p x) = p x)
    (hcomm : ∀ Z : H →L[ℝ] H, (∀ u ∈ 𝒰, ∀ x, Z (u x) = u (Z x)) → ∀ x, Z (p x) = p (Z x)) {N : ℕ}
    (hN : ∀ x, x ≠ 0 → p x = x → N ≤ finrank ℝ (Submodule.span ℝ ((fun u => u x) '' 𝒰)))
    {ι : Type*} (s : Finset ι) (v : ι → H ≃ₗᵢ[ℝ] H) (hv : ∀ i ∈ s, v i ∈ 𝒰) {κ : ℝ}
    (hκ : s.card * (finrank ℝ (p : H →ₗ[ℝ] H).range : ℝ) ^ 2 < κ * N) :
    ∃ u ∈ 𝒰, ∑ i ∈ s, opTrace H ((conjIsometry (v i) p).comp (conjIsometry u p)) < κ := by
  let r : ℝ := finrank ℝ (p : H →ₗ[ℝ] H).range
  let O : Set (H →L[ℝ] H) := (fun u => conjIsometry u p) '' 𝒰
  have hOb : Bornology.IsBounded O := by
    refine isBounded_iff_forall_norm_le.mpr ⟨‖p‖, ?_⟩
    rintro _ ⟨u, -, rfl⟩
    exact ((conjIsometry u).norm_map p).le
  obtain ⟨Z, hZ, hfix⟩ := exists_fixed_mem_closure_convexHull O (hne.image _) hOb
  have hZu : ∀ u ∈ 𝒰, conjIsometry u Z = Z := by
    refine fun u hu => hfix (conjIsometry u) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w.trans u, hmul u hu w hw, by ext x; simp⟩
  have hZc : ∀ u ∈ 𝒰, ∀ x, Z (u x) = u (Z x) := by
    intro u hu x
    have h1 := congrArg (fun A : H →L[ℝ] H => A (u x)) (hZu u hu)
    simpa using h1.symm
  have hZs : ∀ x y, inner ℝ (Z x) y = inner ℝ x (Z y) := by
    intro x y
    let f : (H →L[ℝ] H) →ₗ[ℝ] ℝ :=
      { toFun := fun A => inner ℝ (A x) y - inner ℝ x (A y)
        map_add' := fun A A' => by simp [inner_add_left, inner_add_right]; ring
        map_smul' := fun a A => by simp [real_inner_smul_left, real_inner_smul_right]; ring }
    have h1 : f Z = 0 := by
      refine eq_of_mem_closure_convexHull hZ f ?_
      rintro _ ⟨u, -, rfl⟩
      change inner ℝ (u (p (u.symm x))) y - inner ℝ x (u (p (u.symm y))) = 0
      have h2 : inner ℝ (u (p (u.symm x))) y = inner ℝ (p (u.symm x)) (u.symm y) := by
        rw [← u.symm.inner_map_map, u.symm_apply_apply]
      have h3 : inner ℝ x (u (p (u.symm y))) = inner ℝ (u.symm x) (p (u.symm y)) := by
        rw [← u.symm.inner_map_map, u.symm_apply_apply]
      rw [h2, h3, hsymm, sub_self]
    exact sub_eq_zero.mp h1
  have hZ0 : ∀ x, 0 ≤ inner ℝ (Z x) x := by
    intro x
    let f : (H →L[ℝ] H) →ₗ[ℝ] ℝ :=
      { toFun := fun A => inner ℝ (A x) x
        map_add' := fun A A' => by simp [inner_add_left]
        map_smul' := fun a A => by simp [real_inner_smul_left] }
    refine le_of_mem_closure_convexHull hZ f ?_
    rintro _ ⟨u, -, rfl⟩
    change 0 ≤ inner ℝ (u (p (u.symm x))) x
    have h2 : inner ℝ (u (p (u.symm x))) x = inner ℝ (p (u.symm x)) (u.symm x) := by
      rw [← u.symm.inner_map_map, u.symm_apply_apply]
    rw [h2, ← hidem, hsymm]
    exact real_inner_self_nonneg
  have hptr : opTrace H p = r :=
    LinearMap.IsProj.trace (f := (p : H →ₗ[ℝ] H))
      ⟨fun x => ⟨x, rfl⟩, by rintro _ ⟨y, rfl⟩; exact hidem y⟩
  have hZtr : opTrace H Z = r := by
    refine eq_of_mem_closure_convexHull hZ (opTrace H) ?_
    rintro _ ⟨u, -, rfl⟩
    rw [opTrace_conjIsometry, hptr]
  have hZp := mul_opTrace_comp_le 𝒰 p Z hidem hZs hZ0 (hcomm Z hZc) hZc hN
  rw [hZtr] at hZp
  let f : (H →L[ℝ] H) →ₗ[ℝ] ℝ :=
    { toFun := fun A => ∑ i ∈ s, opTrace H ((conjIsometry (v i) p).comp A)
      map_add' := fun A A' => by
        simp only [ContinuousLinearMap.comp_add, map_add, Finset.sum_add_distrib]
      map_smul' := fun a A => by
        simp only [ContinuousLinearMap.comp_smul, map_smul, smul_eq_mul, Finset.mul_sum,
          RingHom.id_apply] }
  have hfZ : f Z = s.card * opTrace H (Z.comp p) := by
    change ∑ i ∈ s, opTrace H ((conjIsometry (v i) p).comp Z) = _
    rw [Finset.sum_congr rfl fun i hi => ?_, Finset.sum_const, nsmul_eq_mul]
    have h1 : (conjIsometry (v i) p).comp Z = conjIsometry (v i) (p.comp Z) := by
      ext x
      have h2 := hZc _ (hv i hi) ((v i).symm x)
      rw [LinearIsometryEquiv.apply_symm_apply] at h2
      simp [h2]
    rw [h1, opTrace_conjIsometry, opTrace_comp_comm]
  by_contra! hcon
  have h1 : κ ≤ f Z := by
    refine le_of_mem_closure_convexHull hZ f ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hcon u hu
  have h2 : κ * N ≤ s.card * r ^ 2 := by
    calc κ * N ≤ f Z * N := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg N)
      _ = s.card * (N * opTrace H (Z.comp p)) := by rw [hfZ]; ring
      _ ≤ s.card * (r * r) := mul_le_mul_of_nonneg_left hZp (Nat.cast_nonneg _)
      _ = s.card * r ^ 2 := by ring
  exact absurd hκ (not_lt.mpr h2)

end TruthMines.Results.HereditarilyIndecomposableIsometries
