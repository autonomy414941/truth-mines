/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import TruthMines.Results.HamiltonianDilutionImpossibility.MultiBlockPacking

/-!
# Lightcone Reduction, Active-Register Quantization Net, and Bessel–Selberg Gram Bound

This module establishes the quantitative upper bound on the number of codewords `c : CodeIdx n`
whose `2`-local `n`-qubit Hamiltonians `codeHam n c` admit a `k_sim`-local diluter `Hsim` via an
`η`-localized encoding `V` at level `b ≥ 2`:

1. **Coherent-to-incoherent & `η`-localization reductions**: `CoherentGapSimulates` implies
   `IncoherentGapSimulates` with the exact same error parameter, and replacing an `η`-localized
   encoding `V` by its underlying `(a, D, g)`-localized encoding `V_L = U * V_block` increases
   unfaithfulness by at most `2 * η`.
2. **Depth-`D` `g`-local circuit lightcones**: conjugating any `k_sim`-local term by `Uᴴ` produces
   an operator supported on at most `k_sim * g ^ D` simulator wires.
3. **Rayleigh ground-state perturbation & `V_free` elimination**: restricting `Uᴴ * Hsim * U` to
   the active wires `Active ⊆ Fin m` (`|Active| ≤ a * n + k_sim * g ^ D * M`) eliminates idle
   simulator wires and the arbitrary free-ancilla isometry `V_free` without any bit-length
   assumption on `V`, and bounds `2 * dA i ≤ d_sim ^ a` via trace cyclicity.
4. **Bessel–Selberg Gram collision bound & power-of-`2` net counting**: at most `⌊2 / τ₀⌋₊ + 1`
   near-orthogonal ground states `codeGroundVec n c` can collide at a single quantized net point,
   bounding the number of simulatable codewords at level `b` by `|CodeIdx n| / 2 ^ b`.
-/

@[expose] public section

set_option autoImplicit false

open Filter Finset
open scoped BigOperators Matrix Kronecker Matrix.Norms.L2Operator Topology ComplexOrder

namespace TruthMines.Results.HamiltonianDilutionImpossibility

open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

noncomputable section

/-! ## Section 1: Gap-Simulation Reductions, Frobenius Bounds, and `spinExtract` -/

lemma isHermitianProjector_one {B : Type*} [Fintype B] [DecidableEq B] :
    IsHermitianProjector (1 : Matrix B B ℂ) :=
  ⟨Matrix.isHermitian_one, mul_one 1⟩

lemma isHermitianProjector_one_sub {B : Type*} [Fintype B] [DecidableEq B]
    {P : Matrix B B ℂ} (hP : IsHermitianProjector P) :
    IsHermitianProjector (1 - P) := by
  refine ⟨?_, ?_⟩
  · change (1 - P)ᴴ = 1 - P
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.1.eq]
  · rw [mul_sub, mul_one, sub_mul, one_mul, hP.2, sub_self, sub_zero]

lemma isHermitianProjector_kronecker {B₁ B₂ : Type*}
    [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    {P : Matrix B₁ B₁ ℂ} {Q : Matrix B₂ B₂ ℂ}
    (hP : IsHermitianProjector P) (hQ : IsHermitianProjector Q) :
    IsHermitianProjector (P ⊗ₖ Q) := by
  refine ⟨?_, ?_⟩
  · change (P ⊗ₖ Q)ᴴ = P ⊗ₖ Q
    rw [Matrix.conjTranspose_kronecker, hP.1.eq, hQ.1.eq]
  · rw [← Matrix.mul_kronecker_mul, hP.2, hQ.2]

lemma isHermitianProjector_isometry_conj {B₁ B₂ : Type*}
    [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    {V : Matrix B₁ B₂ ℂ} (hV : IsIsometryMatrix V)
    {P : Matrix B₂ B₂ ℂ} (hP : IsHermitianProjector P) :
    IsHermitianProjector (V * P * Vᴴ) := by
  have hVV : Vᴴ * V = 1 := hV
  refine ⟨?_, ?_⟩
  · change (V * P * Vᴴ)ᴴ = V * P * Vᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hP.1.eq, Matrix.mul_assoc]
  · calc (V * P * Vᴴ) * (V * P * Vᴴ)
        = ((V * P) * (Vᴴ * V)) * P * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (P * P) * Vᴴ := by rw [hVV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * P * Vᴴ := by rw [hP.2]

/-- Coherent gap-simulation with incoherence `ε` implies incoherent gap-simulation with the exact
same unfaithfulness `δ = ε` (sharpening Aharonov–Zhou Lemma 1 via
`Psim - Q_full * Psim = (1 - Q_full) * (Psim - Q_anc)`). -/
theorem incoherent_of_coherent {B Bsim Anc : Type*}
    [Fintype B] [DecidableEq B] [Fintype Bsim] [DecidableEq Bsim] [Fintype Anc] [DecidableEq Anc]
    {H P : Matrix B B ℂ} {γ ε w_sim : ℝ} {Hsim : Matrix Bsim Bsim ℂ}
    {V : Matrix Bsim (B × Anc) ℂ}
    (hP : IsHermitianProjector P)
    (hCoh : CoherentGapSimulates H P γ Hsim V ε w_sim) :
    IncoherentGapSimulates H P γ Hsim V ε w_sim := by
  obtain ⟨hw, hε_nn, hV_iso, Psim, Panc, hQsim, hPanc, hnorm⟩ := hCoh
  refine ⟨hw, hε_nn, hV_iso, Psim, hQsim, ?_⟩
  let Q_full := V * (P ⊗ₖ (1 : Matrix Anc Anc ℂ)) * Vᴴ
  let Q_anc := V * (P ⊗ₖ Panc) * Vᴴ
  have hV_eq : Vᴴ * V = 1 := hV_iso
  have hQ_prod : Q_full * Q_anc = Q_anc := by
    dsimp [Q_full, Q_anc]
    have h1 : (V * (P ⊗ₖ (1 : Matrix Anc Anc ℂ)) * Vᴴ) * (V * (P ⊗ₖ Panc) * Vᴴ) =
        V * ((P ⊗ₖ (1 : Matrix Anc Anc ℂ)) * (Vᴴ * V) * (P ⊗ₖ Panc)) * Vᴴ := by
      simp only [Matrix.mul_assoc]
    rw [h1, hV_eq, mul_one, ← Matrix.mul_kronecker_mul, hP.2, one_mul]
  have hId : Psim - Q_full * Psim = (1 - Q_full) * (Psim - Q_anc) := by
    rw [sub_mul, one_mul, mul_sub, hQ_prod]
    ext i j
    simp only [Matrix.sub_apply]
    ring
  have hProj_1mQ : IsHermitianProjector (1 - Q_full) :=
    isHermitianProjector_one_sub
      (isHermitianProjector_isometry_conj hV_iso
        (isHermitianProjector_kronecker hP isHermitianProjector_one))
  calc ‖Psim - Q_full * Psim‖
      = ‖(1 - Q_full) * (Psim - Q_anc)‖ := by rw [hId]
    _ ≤ ‖1 - Q_full‖ * ‖Psim - Q_anc‖ := l2_opNorm_mul_le _ _
    _ ≤ 1 * ε := mul_le_mul (l2_opNorm_projector_le_one hProj_1mQ) hnorm
        (norm_nonneg _) (by norm_num)
    _ = ε := one_mul ε

/-- Monotonicity of `IncoherentGapSimulates` in the unfaithfulness parameter `δ`. -/
lemma incoherent_mono_delta {B Bsim Anc : Type*}
    [Fintype B] [DecidableEq B] [Fintype Bsim] [DecidableEq Bsim] [Fintype Anc] [DecidableEq Anc]
    {H P : Matrix B B ℂ} {γ δ₁ δ₂ w_sim : ℝ} {Hsim : Matrix Bsim Bsim ℂ}
    {V : Matrix Bsim (B × Anc) ℂ}
    (hδ : δ₁ ≤ δ₂) (hSim : IncoherentGapSimulates H P γ Hsim V δ₁ w_sim) :
    IncoherentGapSimulates H P γ Hsim V δ₂ w_sim := by
  obtain ⟨hw, hδ₁_nn, hV, Psim, hQ, hnorm⟩ := hSim
  exact ⟨hw, le_trans hδ₁_nn hδ, hV, Psim, hQ, le_trans hnorm hδ⟩

/-- An `a`-block isometric encoding `IsBlockIsometricEncoding a V_block` is an isometry. -/
lemma isIsometry_of_isBlockIsometricEncoding {n d_sim m d_anc a : ℕ}
    {V_block : Matrix (UniformWord d_sim m) (UniformWord 2 n × Fin d_anc) ℂ}
    (hB : IsBlockIsometricEncoding a V_block) :
    IsIsometryMatrix V_block := by
  obtain ⟨S, dA, d_free, Vi, V_free, eAnc, hDisj, _, hVi_iso, hVfree_iso, rfl⟩ := hB
  let S_sys := Finset.univ.biUnion S
  let S_free := (Finset.univ : Finset (Fin m)) \ S_sys
  -- Build a BlockPartition-like splitting of `UniformWord d_sim m` into `(∀ i, WordOn (S i)) × WordOn S_free`:
  let splitAll : UniformWord d_sim m ≃
      (((i : Fin n) → UniformWordOn d_sim m (S i)) × UniformWordOn d_sim m S_free) :=
    { toFun := fun y =>
        (fun i => restrictWord (d := fun _ : Fin m => d_sim) (S i) y,
         restrictWord (d := fun _ : Fin m => d_sim) S_free y)
      invFun := fun ⟨w, wf⟩ j =>
        if h : ∃ i : Fin n, j ∈ S i then
          w (Classical.choose h) ⟨j, Classical.choose_spec h⟩
        else
          have hj_free : j ∈ S_free := by
            dsimp [S_free, S_sys]
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, ?_⟩
            intro hmem
            obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hmem
            exact h ⟨i, hi⟩
          wf ⟨j, hj_free⟩
      left_inv := by
        intro y
        funext j
        dsimp only
        by_cases h : ∃ i : Fin n, j ∈ S i
        · simp only [h, ↓reduceDIte]
          rfl
        · simp only [h, ↓reduceDIte]
          rfl
      right_inv := by
        rintro ⟨w, wf⟩
        refine Prod.ext (funext fun i => funext fun ⟨j, hj⟩ => ?_) (funext fun ⟨j, hj⟩ => ?_)
        · dsimp [restrictWord]
          have hex : ∃ i' : Fin n, j ∈ S i' := ⟨i, hj⟩
          simp only [hex, ↓reduceDIte]
          have hi_eq : Classical.choose hex = i := by
            by_contra hne
            exact Finset.disjoint_left.mp (hDisj hne) (Classical.choose_spec hex) hj
          have hgen : ∀ (i' : Fin n) (hi' : j ∈ S i'), i' = i →
              w i' ⟨j, hi'⟩ = w i ⟨j, hj⟩ := by
            rintro i' hi' rfl; rfl
          exact hgen (Classical.choose hex) (Classical.choose_spec hex) hi_eq
        · dsimp [restrictWord]
          have hnot : ¬ ∃ i : Fin n, j ∈ S i := by
            rintro ⟨i, hi⟩
            exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
          simp only [hnot, ↓reduceDIte] }
  unfold IsIsometryMatrix
  ext ⟨x₁, α₁⟩ ⟨x₂, α₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [← Equiv.sum_comp splitAll.symm, Fintype.sum_prod_type]
  have h1 : ∀ (w : (i : Fin n) → UniformWordOn d_sim m (S i))
      (wf : UniformWordOn d_sim m S_free) (i : Fin n),
      restrictWord (d := fun _ : Fin m => d_sim) (S i) (splitAll.symm (w, wf)) = w i :=
    fun w wf i => congrFun (congrArg Prod.fst (splitAll.right_inv (w, wf))) i
  have h2 : ∀ (w : (i : Fin n) → UniformWordOn d_sim m (S i))
      (wf : UniformWordOn d_sim m S_free),
      restrictWord (d := fun _ : Fin m => d_sim) S_free (splitAll.symm (w, wf)) = wf :=
    fun w wf => congrArg Prod.snd (splitAll.right_inv (w, wf))
  have hsub_rw :
      (∑ x : (i : Fin n) → UniformWordOn d_sim m (S i),
        ∑ y : UniformWordOn d_sim m S_free,
          star ((∏ i : Fin n,
              Vi i (restrictWord (d := fun _ : Fin m => d_sim) (S i) (splitAll.symm (x, y)))
                (x₁ i, (eAnc α₁).1 i)) *
            V_free (restrictWord (d := fun _ : Fin m => d_sim) S_free (splitAll.symm (x, y)))
              (eAnc α₁).2) *
          ((∏ i : Fin n,
              Vi i (restrictWord (d := fun _ : Fin m => d_sim) (S i) (splitAll.symm (x, y)))
                (x₂ i, (eAnc α₂).1 i)) *
            V_free (restrictWord (d := fun _ : Fin m => d_sim) S_free (splitAll.symm (x, y)))
              (eAnc α₂).2)) =
      (∑ w : (i : Fin n) → UniformWordOn d_sim m (S i),
        ∑ wf : UniformWordOn d_sim m S_free,
          star ((∏ i : Fin n, Vi i (w i) (x₁ i, (eAnc α₁).1 i)) * V_free wf (eAnc α₁).2) *
            ((∏ i : Fin n, Vi i (w i) (x₂ i, (eAnc α₂).1 i)) * V_free wf (eAnc α₂).2)) := by
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun wf _ => ?_
    have hp1 : (∏ i : Fin n,
        Vi i (restrictWord (d := fun _ : Fin m => d_sim) (S i) (splitAll.symm (w, wf)))
          (x₁ i, (eAnc α₁).1 i)) =
        ∏ i : Fin n, Vi i (w i) (x₁ i, (eAnc α₁).1 i) :=
      Finset.prod_congr rfl fun i _ => by rw [h1 w wf i]
    have hp2 : (∏ i : Fin n,
        Vi i (restrictWord (d := fun _ : Fin m => d_sim) (S i) (splitAll.symm (w, wf)))
          (x₂ i, (eAnc α₂).1 i)) =
        ∏ i : Fin n, Vi i (w i) (x₂ i, (eAnc α₂).1 i) :=
      Finset.prod_congr rfl fun i _ => by rw [h1 w wf i]
    rw [hp1, hp2]
    have hf_eq : restrictWord (d := fun _ : Fin m => d_sim) S_free (splitAll.symm (w, wf)) = wf :=
      h2 w wf
    dsimp [S_free, S_sys] at hf_eq
    rw [hf_eq]
  rw [hsub_rw]
  have hfactor :
      (∑ w : (i : Fin n) → UniformWordOn d_sim m (S i),
        ∑ wf : UniformWordOn d_sim m S_free,
          star ((∏ i : Fin n, Vi i (w i) (x₁ i, (eAnc α₁).1 i)) * V_free wf (eAnc α₁).2) *
            ((∏ i : Fin n, Vi i (w i) (x₂ i, (eAnc α₂).1 i)) * V_free wf (eAnc α₂).2)) =
      (∏ i : Fin n,
        ∑ wi : UniformWordOn d_sim m (S i),
          star (Vi i wi (x₁ i, (eAnc α₁).1 i)) * Vi i wi (x₂ i, (eAnc α₂).1 i)) *
      (∑ wf : UniformWordOn d_sim m S_free,
        star (V_free wf (eAnc α₁).2) * V_free wf (eAnc α₂).2) := by
    have hinner : ∀ w : (i : Fin n) → UniformWordOn d_sim m (S i),
        (∑ wf : UniformWordOn d_sim m S_free,
          star ((∏ i : Fin n, Vi i (w i) (x₁ i, (eAnc α₁).1 i)) * V_free wf (eAnc α₁).2) *
            ((∏ i : Fin n, Vi i (w i) (x₂ i, (eAnc α₂).1 i)) * V_free wf (eAnc α₂).2)) =
        (∏ i : Fin n, star (Vi i (w i) (x₁ i, (eAnc α₁).1 i)) * Vi i (w i) (x₂ i, (eAnc α₂).1 i)) *
          (∑ wf : UniformWordOn d_sim m S_free,
            star (V_free wf (eAnc α₁).2) * V_free wf (eAnc α₂).2) := by
      intro w
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun wf _ => ?_
      have hpm : (∏ i : Fin n,
          star (Vi i (w i) (x₁ i, (eAnc α₁).1 i)) * Vi i (w i) (x₂ i, (eAnc α₂).1 i)) =
          (∏ i : Fin n, star (Vi i (w i) (x₁ i, (eAnc α₁).1 i))) *
            (∏ i : Fin n, Vi i (w i) (x₂ i, (eAnc α₂).1 i)) :=
        Finset.prod_mul_distrib
      rw [hpm, star_mul, star_prod]
      ring
    simp_rw [hinner, ← Finset.sum_mul]
    congr 1
    exact (Fintype.prod_sum fun i wi =>
      star (Vi i wi (x₁ i, (eAnc α₁).1 i)) * Vi i wi (x₂ i, (eAnc α₂).1 i)).symm
  rw [hfactor]
  have hVi_orth : ∀ i : Fin n,
      (∑ wi : UniformWordOn d_sim m (S i),
        star (Vi i wi (x₁ i, (eAnc α₁).1 i)) * Vi i wi (x₂ i, (eAnc α₂).1 i)) =
      if x₁ i = x₂ i ∧ (eAnc α₁).1 i = (eAnc α₂).1 i then 1 else 0 := by
    intro i
    have hiso := congrFun (congrFun (hVi_iso i) (x₁ i, (eAnc α₁).1 i)) (x₂ i, (eAnc α₂).1 i)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] using hiso
  have hVf_orth :
      (∑ wf : UniformWordOn d_sim m S_free,
        star (V_free wf (eAnc α₁).2) * V_free wf (eAnc α₂).2) =
      if (eAnc α₁).2 = (eAnc α₂).2 then 1 else 0 := by
    have hiso := congrFun (congrFun hVfree_iso (eAnc α₁).2) (eAnc α₂).2
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hiso
  simp_rw [hVi_orth, hVf_orth]
  by_cases heq : (x₁, α₁) = (x₂, α₂)
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    simp
  · rw [ite_eq_right heq]
    by_cases hf : (eAnc α₁).2 = (eAnc α₂).2
    · rw [ite_eq_left hf, mul_one]
      have hnot_all : ¬ ∀ i : Fin n, x₁ i = x₂ i ∧ (eAnc α₁).1 i = (eAnc α₂).1 i := by
        intro hall
        apply heq
        refine Prod.ext (funext fun i => (hall i).1) ?_
        apply eAnc.injective
        exact Prod.ext (funext fun i => (hall i).2) hf
      obtain ⟨i₀, hi₀⟩ := not_forall.mp hnot_all
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
    · rw [ite_eq_right hf, mul_zero]

/-- Product of unitary matrices is unitary. -/
lemma list_prod_unitary {B : Type*} [Fintype B] [DecidableEq B]
    (Gs : List (Matrix B B ℂ)) (hG : ∀ G ∈ Gs, Gᴴ * G = 1 ∧ G * Gᴴ = 1) :
    (Gs.prod)ᴴ * Gs.prod = 1 ∧ Gs.prod * (Gs.prod)ᴴ = 1 := by
  induction Gs with
  | nil =>
    simp
  | cons G rest ih =>
    have hhead := hG G List.mem_cons_self
    have hrest := ih (fun G' hG' => hG G' (List.mem_cons_of_mem G hG'))
    simp only [List.prod_cons, Matrix.conjTranspose_mul]
    refine ⟨?_, ?_⟩
    · calc rest.prodᴴ * Gᴴ * (G * rest.prod)
          = rest.prodᴴ * (Gᴴ * G) * rest.prod := by simp only [Matrix.mul_assoc]
        _ = rest.prodᴴ * rest.prod := by rw [hhead.1, mul_one]
        _ = 1 := hrest.1
    · calc G * rest.prod * (rest.prodᴴ * Gᴴ)
          = G * (rest.prod * rest.prodᴴ) * Gᴴ := by simp only [Matrix.mul_assoc]
        _ = G * Gᴴ := by rw [hrest.2, mul_one]
        _ = 1 := hhead.2

lemma isUnitary_of_isDisjointLocalUnitaryLayer {d_sim m g : ℕ} {L : UniformOp d_sim m}
    (hL : IsDisjointLocalUnitaryLayer d_sim m g L) :
    Lᴴ * L = 1 ∧ L * Lᴴ = 1 := by
  obtain ⟨r, S, gate, _, _, hgate, rfl⟩ := hL
  refine list_prod_unitary _ ?_
  intro G hG
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hG
  refine ⟨?_, ?_⟩
  · rw [spinLift_adjoint, ← spinLift_mul, (hgate j).1, spinLift_one]
  · rw [spinLift_adjoint, ← spinLift_mul, (hgate j).2, spinLift_one]

lemma isUnitary_of_isDepthBoundedCircuit {d_sim m D g : ℕ} {U : UniformOp d_sim m}
    (hU : IsDepthBoundedCircuit d_sim m D g U) :
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  obtain ⟨layers, _, hlayers, rfl⟩ := hU
  exact list_prod_unitary layers fun L hL => isUnitary_of_isDisjointLocalUnitaryLayer (hlayers L hL)

/-- An `(a, D, g)`-localized encoding `V_L = U * V_block` is an isometry. -/
lemma isIsometry_of_isLocalizedEncoding {n d_sim m d_anc a D g : ℕ}
    {V_L : Matrix (UniformWord d_sim m) (UniformWord 2 n × Fin d_anc) ℂ}
    (hL : IsLocalizedEncoding a D g V_L) :
    IsIsometryMatrix V_L := by
  obtain ⟨V_block, U, hB, hU, rfl⟩ := hL
  have hB_iso : V_blockᴴ * V_block = 1 := isIsometry_of_isBlockIsometricEncoding hB
  have hU_uni := (isUnitary_of_isDepthBoundedCircuit hU).1
  change (U * V_block)ᴴ * (U * V_block) = 1
  calc (U * V_block)ᴴ * (U * V_block)
      = (V_blockᴴ * (Uᴴ * U)) * V_block := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = V_blockᴴ * V_block := by rw [hU_uni, Matrix.mul_one]
    _ = 1 := hB_iso

/-- Replacing an `η`-localized encoding `V` by its underlying `(a, D, g)`-localized encoding `V_L`
increases unfaithfulness from `δ` to at most `δ + 2 * η`. -/
theorem incoherent_localized_of_etaLocalized {n d_sim m d_anc a D g : ℕ}
    {H P : UniformOp 2 n} {γ η δ w_sim : ℝ} {Hsim : UniformOp d_sim m}
    {V : Matrix (UniformWord d_sim m) (UniformWord 2 n × Fin d_anc) ℂ}
    (hP : IsHermitianProjector P)
    (hEta : IsEtaLocalizedEncoding a D g η V)
    (hSim : IncoherentGapSimulates H P γ Hsim V δ w_sim) :
    ∃ V_L : Matrix (UniformWord d_sim m) (UniformWord 2 n × Fin d_anc) ℂ,
      IsLocalizedEncoding a D g V_L ∧
      IncoherentGapSimulates H P γ Hsim V_L (δ + 2 * η) w_sim := by
  obtain ⟨hη_nn, _, V_L, hVL_loc, hV_diff⟩ := hEta
  obtain ⟨hw, hδ_nn, hV_iso, Psim, hQsim, hnorm⟩ := hSim
  have hVL_iso : IsIsometryMatrix V_L := isIsometry_of_isLocalizedEncoding hVL_loc
  refine ⟨V_L, hVL_loc, hw, by linarith, hVL_iso, Psim, hQsim, ?_⟩
  let PK : Matrix (UniformWord 2 n × Fin d_anc) (UniformWord 2 n × Fin d_anc) ℂ :=
    P ⊗ₖ (1 : Matrix (Fin d_anc) (Fin d_anc) ℂ)
  have hPK_le : ‖PK‖ ≤ 1 :=
    l2_opNorm_projector_le_one (isHermitianProjector_kronecker hP isHermitianProjector_one)
  have hPsim_le : ‖Psim‖ ≤ 1 := l2_opNorm_projector_le_one hQsim.2.2.2.2.1
  have hV_le : ‖Vᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    exact l2_opNorm_isometry_le_one hV_iso
  have hVL_le : ‖V_L‖ ≤ 1 := l2_opNorm_isometry_le_one hVL_iso
  have hdiff_adj : ‖(V - V_L)ᴴ‖ ≤ η := by
    rw [l2_opNorm_conjTranspose]
    exact hV_diff
  have hdecomp :
      (Psim - V_L * PK * V_Lᴴ * Psim) =
        (Psim - V * PK * Vᴴ * Psim) +
          ((V - V_L) * PK * Vᴴ * Psim + V_L * PK * (V - V_L)ᴴ * Psim) := by
    rw [Matrix.conjTranspose_sub]
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply]
    ring
  have hterm1 : ‖(V - V_L) * PK * Vᴴ * Psim‖ ≤ η := by
    have h1 : ‖(V - V_L) * PK‖ ≤ η := by
      calc ‖(V - V_L) * PK‖ ≤ ‖V - V_L‖ * ‖PK‖ := l2_opNorm_mul_le _ _
        _ ≤ η * 1 := mul_le_mul hV_diff hPK_le (norm_nonneg _) hη_nn
        _ = η := mul_one η
    have h2 : ‖(V - V_L) * PK * Vᴴ‖ ≤ η := by
      calc ‖(V - V_L) * PK * Vᴴ‖ ≤ ‖(V - V_L) * PK‖ * ‖Vᴴ‖ := l2_opNorm_mul_le _ _
        _ ≤ η * 1 := mul_le_mul h1 hV_le (norm_nonneg _) hη_nn
        _ = η := mul_one η
    calc ‖(V - V_L) * PK * Vᴴ * Psim‖ ≤ ‖(V - V_L) * PK * Vᴴ‖ * ‖Psim‖ := l2_opNorm_mul_le _ _
      _ ≤ η * 1 := mul_le_mul h2 hPsim_le (norm_nonneg _) hη_nn
      _ = η := mul_one η
  have hterm2 : ‖V_L * PK * (V - V_L)ᴴ * Psim‖ ≤ η := by
    have h1 : ‖V_L * PK‖ ≤ 1 := by
      calc ‖V_L * PK‖ ≤ ‖V_L‖ * ‖PK‖ := l2_opNorm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul hVL_le hPK_le (norm_nonneg _) (by norm_num)
        _ = 1 := mul_one 1
    have h2 : ‖V_L * PK * (V - V_L)ᴴ‖ ≤ η := by
      calc ‖V_L * PK * (V - V_L)ᴴ‖ ≤ ‖V_L * PK‖ * ‖(V - V_L)ᴴ‖ := l2_opNorm_mul_le _ _
        _ ≤ 1 * η := mul_le_mul h1 hdiff_adj (norm_nonneg _) (by norm_num)
        _ = η := one_mul η
    calc ‖V_L * PK * (V - V_L)ᴴ * Psim‖
        ≤ ‖V_L * PK * (V - V_L)ᴴ‖ * ‖Psim‖ := l2_opNorm_mul_le _ _
      _ ≤ η * 1 := mul_le_mul h2 hPsim_le (norm_nonneg _) hη_nn
      _ = η := mul_one η
  calc ‖Psim - V_L * PK * V_Lᴴ * Psim‖
      = ‖(Psim - V * PK * Vᴴ * Psim) +
          ((V - V_L) * PK * Vᴴ * Psim + V_L * PK * (V - V_L)ᴴ * Psim)‖ := by rw [hdecomp]
    _ ≤ ‖Psim - V * PK * Vᴴ * Psim‖ +
          ‖(V - V_L) * PK * Vᴴ * Psim + V_L * PK * (V - V_L)ᴴ * Psim‖ := norm_add_le _ _
    _ ≤ δ + (‖(V - V_L) * PK * Vᴴ * Psim‖ + ‖V_L * PK * (V - V_L)ᴴ * Psim‖) :=
          add_le_add hnorm (norm_add_le _ _)
    _ ≤ δ + (η + η) := add_le_add le_rfl (add_le_add hterm1 hterm2)
    _ = δ + 2 * η := by ring

/-- Entrywise bound `‖A r c‖ ≤ ‖A‖` from the `L²` operator norm. -/
lemma entry_norm_le_opNorm {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (A : Matrix R C ℂ) (r : R) (c : C) :
    ‖A r c‖ ≤ ‖A‖ := by
  let e_c : C → ℂ := fun c' => if c' = c then 1 else 0
  have h1 := l2_opNorm_mulVec_sq_le A e_c
  have hec_sum : (∑ c' : C, ‖e_c c'‖ ^ 2) = 1 := by
    rw [Finset.sum_eq_single c]
    · simp [e_c]
    · intro c' _ hne; simp [e_c, hne]
    · simp
  rw [hec_sum, mul_one] at h1
  have hmul_r : (A *ᵥ e_c) r = A r c := by
    simp only [Matrix.mulVec, dotProduct, e_c, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hne; simp [hne]
    · simp
  have hle_sum : ‖A r c‖ ^ 2 ≤ ∑ r' : R, ‖(A *ᵥ e_c) r'‖ ^ 2 := by
    rw [← hmul_r]
    exact Finset.single_le_sum (fun r' _ => sq_nonneg ‖(A *ᵥ e_c) r'‖) (Finset.mem_univ r)
  have hsq : ‖A r c‖ ^ 2 ≤ ‖A‖ ^ 2 := le_trans hle_sum h1
  rw [sq, sq] at hsq
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg A) hsq

/-- Frobenius-to-spectral norm bound: if every entry of `A : Matrix R C ℂ` has norm `≤ M` (`0 ≤ M`),
then `‖A‖ ≤ √(|R| · |C|) · M`. -/
lemma l2_opNorm_entrywise_le {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (A : Matrix R C ℂ) {M : ℝ} (hM_nn : 0 ≤ M) (hent : ∀ (r : R) (c : C), ‖A r c‖ ≤ M) :
    ‖A‖ ≤ Real.sqrt ((Fintype.card R : ℝ) * (Fintype.card C : ℝ)) * M := by
  refine l2_opNorm_le_of_mulVec_sq A (mul_nonneg (Real.sqrt_nonneg _) hM_nn) fun v => ?_
  have hrow : ∀ r : R,
      ‖(A *ᵥ v) r‖ ^ 2 ≤ ((Fintype.card C : ℝ) * M ^ 2) * (∑ c : C, ‖v c‖ ^ 2) := by
    intro r
    let row_conj : C → ℂ := fun c => star (A r c)
    have hdot : star row_conj ⬝ᵥ v = (A *ᵥ v) r := by
      simp [dotProduct, Matrix.mulVec, row_conj]
    have hcs := norm_dotProduct_le row_conj v
    rw [hdot] at hcs
    have hsq1 : ‖(A *ᵥ v) r‖ ^ 2 ≤
        (Real.sqrt (∑ c : C, ‖row_conj c‖ ^ 2) * Real.sqrt (∑ c : C, ‖v c‖ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcs 2
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq1
    have hrow_sum : (∑ c : C, ‖row_conj c‖ ^ 2) ≤ (Fintype.card C : ℝ) * M ^ 2 := by
      calc (∑ c : C, ‖row_conj c‖ ^ 2)
          ≤ ∑ _c : C, M ^ 2 := by
            refine Finset.sum_le_sum fun c _ => ?_
            have hrc : ‖row_conj c‖ = ‖A r c‖ := norm_star (A r c)
            rw [hrc]
            exact pow_le_pow_left₀ (norm_nonneg _) (hent r c) 2
        _ = (Fintype.card C : ℝ) * M ^ 2 := by simp
    exact le_trans hsq1
      (mul_le_mul_of_nonneg_right hrow_sum (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  calc (∑ r : R, ‖(A *ᵥ v) r‖ ^ 2)
      ≤ ∑ _r : R, ((Fintype.card C : ℝ) * M ^ 2) * (∑ c : C, ‖v c‖ ^ 2) :=
        Finset.sum_le_sum fun r _ => hrow r
    _ = ((Fintype.card R : ℝ) * (Fintype.card C : ℝ)) * M ^ 2 * (∑ c : C, ‖v c‖ ^ 2) := by
        simp [mul_assoc]
    _ = (Real.sqrt ((Fintype.card R : ℝ) * (Fintype.card C : ℝ)) * M) ^ 2 *
          (∑ c : C, ‖v c‖ ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- `spinExtract X z` contracts the `L²` operator norm: `‖spinExtract X z A‖ ≤ ‖A‖`. -/
lemma l2_opNorm_spinExtract_le {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (X : Finset ι) (z : WordOff d X) (A : SpinOp d) :
    ‖spinExtract X z A‖ ≤ ‖A‖ := by
  let e := splitSpinSites d X
  refine l2_opNorm_le_of_mulVec_sq (spinExtract X z A) (norm_nonneg A) fun u => ?_
  let v : SpinWord d → ℂ := fun y => if (e y).2 = z then u (e y).1 else 0
  have hmul : ∀ u' : WordOn d X, (spinExtract X z A *ᵥ u) u' = (A *ᵥ v) (e.symm (u', z)) := by
    intro u'
    simp only [Matrix.mulVec, dotProduct, spinExtract, Matrix.of_apply]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single z]
    · simp [v, e]
    · intro z' _ hne; simp [v, hne]
    · simp
  have hv_norm : (∑ y : SpinWord d, ‖v y‖ ^ 2) = ∑ u' : WordOn d X, ‖u u'‖ ^ 2 := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_eq_single z]
    · simp [v]
    · intro z' _ hne; simp [v, hne]
    · simp
  have hsub : (∑ u' : WordOn d X, ‖(A *ᵥ v) (e.symm (u', z))‖ ^ 2) ≤
      ∑ y : SpinWord d, ‖(A *ᵥ v) y‖ ^ 2 := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun u' _ => ?_
    exact Finset.single_le_sum
      (f := fun z' : WordOff d X => ‖(A *ᵥ v) (e.symm (u', z'))‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ z)
  calc (∑ u' : WordOn d X, ‖(spinExtract X z A *ᵥ u) u'‖ ^ 2)
      = ∑ u' : WordOn d X, ‖(A *ᵥ v) (e.symm (u', z))‖ ^ 2 :=
        Finset.sum_congr rfl fun u' _ => by rw [hmul u']
    _ ≤ ∑ y : SpinWord d, ‖(A *ᵥ v) y‖ ^ 2 := hsub
    _ ≤ ‖A‖ ^ 2 * ∑ y : SpinWord d, ‖v y‖ ^ 2 := l2_opNorm_mulVec_sq_le A v
    _ = ‖A‖ ^ 2 * ∑ u' : WordOn d X, ‖u u'‖ ^ 2 := by rw [hv_norm]

/-- `spinExtract X z` preserves `PosSemidef`. -/
lemma posSemidef_spinExtract {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (X : Finset ι) (z : WordOff d X) {A : SpinOp d} (hA : A.PosSemidef) :
    (spinExtract X z A).PosSemidef := by
  let e := splitSpinSites d X
  have hHerm : (spinExtract X z A).IsHermitian := by
    change (spinExtract X z A)ᴴ = spinExtract X z A
    rw [← spinExtract_adjoint, hA.isHermitian.eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun u => ?_
  let v : SpinWord d → ℂ := fun y => if (e y).2 = z then u (e y).1 else 0
  have hQuad : star u ⬝ᵥ (spinExtract X z A *ᵥ u) = star v ⬝ᵥ (A *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, spinExtract, Matrix.of_apply]
    symm
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [Finset.sum_eq_single z]
    · have hv1 : v (e.symm (u₁, z)) = u u₁ := by simp [v]
      simp only [Pi.star_apply, hv1]
      congr 1
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u₂ _ => ?_
      rw [Finset.sum_eq_single z]
      · simp [v, e]
      · intro z₂ _ hne; simp [v, hne]
      · intro hz; exact False.elim (hz (Finset.mem_univ _))
    · intro z₁ _ hne; simp [v, hne]
    · simp
  rw [hQuad]
  exact hA.dotProduct_mulVec_nonneg v

/-! ## Section 2: Unitary Layer & Depth-`D` `g`-Local Circuit Lightcones -/

private lemma ofFn_exists_list {α : Type*} :
    ∀ (r : ℕ) (f : Fin r → α), ∃ l : List (Fin r), List.ofFn f = l.map f
  | 0, _ => ⟨[], by simp⟩
  | r + 1, f => by
    obtain ⟨l, hl⟩ := ofFn_exists_list r (fun i => f i.succ)
    refine ⟨0 :: l.map Fin.succ, ?_⟩
    rw [List.ofFn_succ, hl, List.map_cons, List.map_map]
    rfl

/-- Single-layer lightcone lemma: conjugating an operator `A` supported on `X` by a disjoint
`g`-local unitary layer `L` (`1 ≤ g`) produces an operator `Lᴴ * A * L` supported on a set `Y` of
cardinality `|Y| ≤ |X| * g`. -/
lemma layer_lightcone {d_sim m g : ℕ} (hg : 1 ≤ g)
    {L : UniformOp d_sim m} (hL : IsDisjointLocalUnitaryLayer d_sim m g L)
    {X : Finset (Fin m)} {A : UniformOp d_sim m} (hA : SupportedOn X A) :
    ∃ Y : Finset (Fin m), Y.card ≤ X.card * g ∧ SupportedOn Y (Lᴴ * A * L) := by
  obtain ⟨r, S, gate, hDisj, hCard, hGate, rfl⟩ := hL
  let touch := (Finset.univ : Finset (Fin r)).filter fun j => ¬ Disjoint (S j) X
  let Y := X ∪ touch.biUnion S
  -- Step 1: Cardinality bound `Y.card ≤ X.card * g`:
  have htouch_card : touch.card ≤ X.card := by
    have hex_witness : ∀ j : {j // j ∈ touch}, ∃ x : Fin m, x ∈ S j.1 ∧ x ∈ X := by
      intro j
      exact Finset.not_disjoint_iff.mp (Finset.mem_filter.mp j.2).2
    let pick : {j // j ∈ touch} → {x // x ∈ X} := fun j =>
      ⟨Classical.choose (hex_witness j), (Classical.choose_spec (hex_witness j)).2⟩
    have hpick_inj : Function.Injective pick := by
      intro j₁ j₂ heq
      have hx : Classical.choose (hex_witness j₁) = Classical.choose (hex_witness j₂) :=
        congrArg Subtype.val heq
      have hm1 : Classical.choose (hex_witness j₁) ∈ S j₁.1 :=
        (Classical.choose_spec (hex_witness j₁)).1
      have hm2 : Classical.choose (hex_witness j₁) ∈ S j₂.1 := by
        rw [hx]; exact (Classical.choose_spec (hex_witness j₂)).1
      by_contra hne
      have hne_val : j₁.1 ≠ j₂.1 := fun h => hne (Subtype.ext h)
      exact Finset.disjoint_left.mp (hDisj hne_val) hm1 hm2
    have hle := Fintype.card_le_of_injective pick hpick_inj
    simpa only [Fintype.card_coe] using hle
  have hY_eq_sdiff : Y = X ∪ touch.biUnion (fun j => S j \ X) := by
    ext w
    simp only [Y, Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro (hwX | ⟨j, hj, hwS⟩)
      · exact Or.inl hwX
      · by_cases hwX : w ∈ X
        · exact Or.inl hwX
        · exact Or.inr ⟨j, hj, hwS, hwX⟩
    · rintro (hwX | ⟨j, hj, hwS, _⟩)
      · exact Or.inl hwX
      · exact Or.inr ⟨j, hj, hwS⟩
  have hsdiff_card : ∀ j ∈ touch, (S j \ X).card ≤ g - 1 := by
    intro j hj
    obtain ⟨x, hxS, hxX⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hj).2
    have hsub : S j \ X ⊆ (S j).erase x := by
      intro w hw
      obtain ⟨hwS, hwNotX⟩ := Finset.mem_sdiff.mp hw
      have hne : w ≠ x := fun heq => hwNotX (heq ▸ hxX)
      exact Finset.mem_erase.mpr ⟨hne, hwS⟩
    calc (S j \ X).card
        ≤ ((S j).erase x).card := Finset.card_le_card hsub
      _ = (S j).card - 1 := Finset.card_erase_of_mem hxS
      _ ≤ g - 1 := Nat.sub_le_sub_right (hCard j) 1
  have hY_card : Y.card ≤ X.card * g := by
    rw [hY_eq_sdiff]
    calc (X ∪ touch.biUnion (fun j => S j \ X)).card
        ≤ X.card + (touch.biUnion (fun j => S j \ X)).card := Finset.card_union_le _ _
      _ ≤ X.card + ∑ j ∈ touch, (S j \ X).card :=
          Nat.add_le_add_left Finset.card_biUnion_le X.card
      _ ≤ X.card + ∑ _j ∈ touch, (g - 1) :=
          Nat.add_le_add_left (Finset.sum_le_sum hsdiff_card) X.card
      _ = X.card + touch.card * (g - 1) := by simp
      _ ≤ X.card + X.card * (g - 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right (g - 1) htouch_card) X.card
      _ = X.card * g := by
          have hg1 : 1 + (g - 1) = g := by omega
          calc X.card + X.card * (g - 1)
              = X.card * (1 + (g - 1)) := by ring
            _ = X.card * g := by rw [hg1]
  -- Step 2: Conjugation preserves `SupportedOn Y`:
  let G_fn : Fin r → UniformOp d_sim m := fun j =>
    spinLift (d := fun _ : Fin m => d_sim) (S j) (gate j)
  have hStep : ∀ (j : Fin r) (B : UniformOp d_sim m),
      SupportedOn Y B → SupportedOn Y ((G_fn j)ᴴ * B * G_fn j) := by
    intro j B hB
    by_cases hnot : ¬ Disjoint (S j) X
    · have hj_touch : j ∈ touch := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩
      have hSj_sub : S j ⊆ Y := fun w hw =>
        Finset.mem_union_right X (Finset.mem_biUnion.mpr ⟨j, hj_touch, hw⟩)
      have hGj : SupportedOn Y (G_fn j) :=
        SupportedOn.mono ⟨gate j, rfl⟩ hSj_sub
      exact supportedOn_mul (supportedOn_mul (supportedOn_adjoint hGj) hB) hGj
    · have hdisjX : Disjoint (S j) X := not_not.mp hnot
      have hdisjY : Disjoint (S j) Y := by
        refine Finset.disjoint_left.mpr fun w hwS hwY => ?_
        rcases Finset.mem_union.mp hwY with hwX | hwB
        · exact Finset.disjoint_left.mp hdisjX hwS hwX
        · obtain ⟨j', hj', hwS'⟩ := Finset.mem_biUnion.mp hwB
          have hne : j ≠ j' := fun heq => (Finset.mem_filter.mp hj').2 (heq ▸ hdisjX)
          exact Finset.disjoint_left.mp (hDisj hne) hwS hwS'
      have hcomm : G_fn j * B = B * G_fn j :=
        SupportedOn.commute (⟨gate j, rfl⟩ : SupportedOn (S j) (G_fn j)) hB hdisjY
      have hunit : (G_fn j)ᴴ * G_fn j = 1 := by
        dsimp [G_fn]
        rw [spinLift_adjoint, ← spinLift_mul, (hGate j).1, spinLift_one]
      have heq : (G_fn j)ᴴ * B * G_fn j = B := by
        calc (G_fn j)ᴴ * B * G_fn j
            = (G_fn j)ᴴ * (B * G_fn j) := by rw [Matrix.mul_assoc]
          _ = (G_fn j)ᴴ * (G_fn j * B) := by rw [← hcomm]
          _ = ((G_fn j)ᴴ * G_fn j) * B := by rw [Matrix.mul_assoc]
          _ = B := by rw [hunit, one_mul]
      rwa [heq]
  have hList : ∀ (l : List (Fin r)) (B : UniformOp d_sim m),
      SupportedOn Y B → SupportedOn Y (((l.map G_fn).prod)ᴴ * B * (l.map G_fn).prod) := by
    intro l
    induction l with
    | nil =>
      intro B hB
      simpa using hB
    | cons j rest ih =>
      intro B hB
      simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul]
      have hassoc : (rest.map G_fn).prodᴴ * (G_fn j)ᴴ * B * (G_fn j * (rest.map G_fn).prod) =
          (rest.map G_fn).prodᴴ * ((G_fn j)ᴴ * B * G_fn j) * (rest.map G_fn).prod := by
        simp only [Matrix.mul_assoc]
      rw [hassoc]
      exact ih _ (hStep j B hB)
  obtain ⟨l, hl⟩ := ofFn_exists_list r G_fn
  refine ⟨Y, hY_card, ?_⟩
  change SupportedOn Y (((List.ofFn G_fn).prod)ᴴ * A * (List.ofFn G_fn).prod)
  rw [hl]
  exact hList l A (hA.mono Finset.subset_union_left)

/-- Depth-`D` `g`-local circuit lightcone theorem: conjugating an operator `A` supported on `X` by
`Uᴴ` (where `IsDepthBoundedCircuit d_sim m D g U`, `1 ≤ g`) produces an operator `Uᴴ * A * U`
supported on a set `Y` of cardinality `|Y| ≤ |X| * g ^ D`. -/
theorem circuit_lightcone {d_sim m D g : ℕ} (hg : 1 ≤ g)
    {U : UniformOp d_sim m} (hU : IsDepthBoundedCircuit d_sim m D g U)
    {X : Finset (Fin m)} {A : UniformOp d_sim m} (hA : SupportedOn X A) :
    ∃ Y : Finset (Fin m), Y.card ≤ X.card * g ^ D ∧ SupportedOn Y (Uᴴ * A * U) := by
  obtain ⟨layers, hlen, hlayers, rfl⟩ := hU
  have hInd : ∀ (ls : List (UniformOp d_sim m)),
      (∀ L ∈ ls, IsDisjointLocalUnitaryLayer d_sim m g L) →
      ∀ (X₀ : Finset (Fin m)) (A₀ : UniformOp d_sim m), SupportedOn X₀ A₀ →
        ∃ Y : Finset (Fin m), Y.card ≤ X₀.card * g ^ ls.length ∧
          SupportedOn Y ((ls.prod)ᴴ * A₀ * ls.prod) := by
    intro ls
    induction ls with
    | nil =>
      intro _ X₀ A₀ hA₀
      exact ⟨X₀, by simp, by simpa using hA₀⟩
    | cons L rest ih =>
      intro hls X₀ A₀ hA₀
      obtain ⟨Y₁, hY₁_card, hY₁_supp⟩ :=
        layer_lightcone hg (hls L List.mem_cons_self) hA₀
      obtain ⟨Y₂, hY₂_card, hY₂_supp⟩ :=
        ih (fun L' hL' => hls L' (List.mem_cons_of_mem L hL')) Y₁ (Lᴴ * A₀ * L) hY₁_supp
      refine ⟨Y₂, ?_, ?_⟩
      · calc Y₂.card
            ≤ Y₁.card * g ^ rest.length := hY₂_card
          _ ≤ (X₀.card * g) * g ^ rest.length := Nat.mul_le_mul_right _ hY₁_card
          _ = X₀.card * (g ^ rest.length * g) := by ring
          _ = X₀.card * g ^ (rest.length + 1) := by rw [← Nat.pow_succ]
          _ = X₀.card * g ^ (L :: rest).length := rfl
      · simp only [List.prod_cons, Matrix.conjTranspose_mul]
        have hassoc : rest.prodᴴ * Lᴴ * A₀ * (L * rest.prod) =
            rest.prodᴴ * (Lᴴ * A₀ * L) * rest.prod := by
          simp only [Matrix.mul_assoc]
        rwa [hassoc]
  obtain ⟨Y, hY_card, hY_supp⟩ := hInd layers hlayers X A hA
  refine ⟨Y, ?_, hY_supp⟩
  exact le_trans hY_card (Nat.mul_le_mul_left X.card (Nat.pow_le_pow_right hg hlen))

/-! ## Section 3: Ground-State Existence, Rayleigh Perturbation, and Ancilla Dimension -/

/-- Every Hermitian matrix `H` on a non-empty finite basis `B` satisfies `(H - Eg • 1).PosSemidef`
(`Eg = groundEnergy H`) and admits a unit eigenvector `ψ₀` with `H *ᵥ ψ₀ = (Eg : ℂ) • ψ₀`. -/
theorem exists_groundEnergy_eigenvector {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    {H : Matrix B B ℂ} (hH : H.IsHermitian) :
    (H - (groundEnergy H : ℂ) • (1 : Matrix B B ℂ)).PosSemidef ∧
    ∃ ψ₀ : B → ℂ, (star ψ₀ ⬝ᵥ ψ₀).re = 1 ∧ H *ᵥ ψ₀ = (groundEnergy H : ℂ) • ψ₀ := by
  let hne : (Finset.univ : Finset B).Nonempty := Finset.univ_nonempty
  let Eg := groundEnergy H
  have hEg_def : Eg = (Finset.univ : Finset B).inf' hne hH.eigenvalues := by
    dsimp [Eg]; simp only [groundEnergy, hH, hne, ↓reduceDIte]
  have ha_le : ∀ j : B, Eg ≤ hH.eigenvalues j := by
    intro j; rw [hEg_def]; exact Finset.inf'_le _ (Finset.mem_univ j)
  have hShift_herm : (H - (Eg : ℂ) • (1 : Matrix B B ℂ)).IsHermitian := by
    change (H - (Eg : ℂ) • (1 : Matrix B B ℂ))ᴴ = _
    rw [Matrix.conjTranspose_sub, hH.eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  have hPSD : (H - (Eg : ℂ) • (1 : Matrix B B ℂ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hShift_herm fun v => ?_
    rw [Complex.nonneg_iff]
    have hlow := Kitaev.eigenvalue_lower_energy hH ha_le v
    have hEq : star v ⬝ᵥ ((H - (Eg : ℂ) • (1 : Matrix B B ℂ)) *ᵥ v) =
        star v ⬝ᵥ (H *ᵥ v) - (Eg : ℂ) * (Kitaev.vectorNormSq v : ℂ) := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      congr 2
      exact Kitaev.overlap_self v
    refine ⟨?_, ?_⟩
    · rw [hEq, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re]
      change 0 ≤ Kitaev.energy H v - Eg * Kitaev.vectorNormSq v
      linarith
    · rw [hEq, Complex.sub_im, ← Complex.ofReal_mul, Complex.ofReal_im, sub_zero]
      -- Im(⟨v, H v⟩) = 0 from Hermiticity:
      have hconj : star (star v ⬝ᵥ (H *ᵥ v)) = star v ⬝ᵥ (H *ᵥ v) := by
        calc star (star v ⬝ᵥ (H *ᵥ v))
            = star (H *ᵥ v) ⬝ᵥ v := by simp [dotProduct, mul_comm]
          _ = (star v ᵥ* Hᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
          _ = star v ⬝ᵥ (Hᴴ *ᵥ v) := (Matrix.dotProduct_mulVec (star v) Hᴴ v).symm
          _ = star v ⬝ᵥ (H *ᵥ v) := by rw [hH.eq]
      have him := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
  obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hne hH.eigenvalues
  have hi₀ : hH.eigenvalues i₀ = Eg := by linarith
  let ψ₀ : B → ℂ := ⇑(hH.eigenvectorBasis i₀)
  have hψ_norm : (star ψ₀ ⬝ᵥ ψ₀).re = 1 := by
    have h1 : Kitaev.vectorNormSq ψ₀ = 1 := Kitaev.vectorNormSq_eigenvectorBasis hH i₀
    have h2 := Kitaev.overlap_self ψ₀
    simpa only [Kitaev.overlap, h1, Complex.ofReal_one, Complex.one_re] using
      congrArg Complex.re h2
  have hψ_eig : H *ᵥ ψ₀ = (Eg : ℂ) • ψ₀ := by
    calc H *ᵥ ψ₀ = (hH.eigenvalues i₀) • ψ₀ := hH.mulVec_eigenvectorBasis i₀
      _ = (Eg : ℂ) • ψ₀ := by rw [hi₀]; funext x; simp [Complex.real_smul]
  exact ⟨hPSD, ψ₀, hψ_norm, hψ_eig⟩

/-- Rayleigh perturbation & projector overlap bound (generalizing Aharonov–Zhou Lemma 6 without
requiring `w_sim`-dependent spectral cutoffs): if `IsQuasiGroundspace Hsim Psim γ w_sim`,
`‖Psim - Q * Psim‖ ≤ δ'` (`IsHermitianProjector Q`), and `ϕ` is a unit vector satisfying
`(star ϕ ⬝ᵥ ((Hsim - (groundEnergy Hsim : ℂ) • 1) *ᵥ ϕ)).re ≤ 2 * κ` (`0 ≤ κ`), then
`1 - δ' - 2 * √(2 * κ / γ) ≤ √(∑ y, ‖(Q *ᵥ ϕ) y‖ ^ 2)`. -/
theorem quasiGroundspace_perturbed_projector_lower {Bsim : Type*}
    [Fintype Bsim] [DecidableEq Bsim] [Nonempty Bsim]
    {Hsim Psim Q : Matrix Bsim Bsim ℂ} {γ w_sim δ' κ : ℝ}
    (hQuasi : IsQuasiGroundspace Hsim Psim γ w_sim)
    (hQ : IsHermitianProjector Q)
    (hUnfaith : ‖Psim - Q * Psim‖ ≤ δ')
    (_hκ_nn : 0 ≤ κ)
    {ϕ : Bsim → ℂ} (hϕ_unit : (star ϕ ⬝ᵥ ϕ).re = 1)
    (hϕ_energy : (star ϕ ⬝ᵥ ((Hsim - (groundEnergy Hsim : ℂ) • (1 : Matrix Bsim Bsim ℂ)) *ᵥ ϕ)).re
        ≤ 2 * κ) :
    1 - δ' - 2 * Real.sqrt (2 * κ / γ) ≤
      Real.sqrt (∑ y : Bsim, ‖(Q *ᵥ ϕ) y‖ ^ 2) := by
  obtain ⟨hHsim, hγ_pos, _, _, hPsim, hComm, _, hGapPSD⟩ := hQuasi
  let Eg := groundEnergy Hsim
  let ΔH := Hsim - (Eg : ℂ) • (1 : Matrix Bsim Bsim ℂ)
  have hΔH_PSD : ΔH.PosSemidef := (exists_groundEnergy_eigenvector hHsim).1
  have hCommΔ : ΔH * Psim = Psim * ΔH := by
    dsimp [ΔH]
    rw [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hComm]
  -- Decompose `ϕ = u + v` with `u = Psim *ᵥ ϕ`, `v = (1 - Psim) *ᵥ ϕ`:
  let u := Psim *ᵥ ϕ
  let v := ((1 : Matrix Bsim Bsim ℂ) - Psim) *ᵥ ϕ
  have hϕ_normSq : (∑ y : Bsim, ‖ϕ y‖ ^ 2) = 1 := by
    have h := Kitaev.overlap_self ϕ
    unfold Kitaev.overlap Kitaev.vectorNormSq at h
    simpa only [Complex.ofReal_re] using (congrArg Complex.re h).symm.trans hϕ_unit
  -- Step 1: `γ * ‖v‖₂² ≤ 2 * κ`:
  have hv_bound : (∑ y : Bsim, ‖v y‖ ^ 2) ≤ 2 * κ / γ := by
    have hP_v : Psim *ᵥ v = 0 := by
      dsimp [v]
      rw [Matrix.mulVec_mulVec, mul_sub, mul_one, hPsim.2, sub_self, Matrix.zero_mulVec]
    have h1mP_v : ((1 : Matrix Bsim Bsim ℂ) - Psim) *ᵥ v = v := by
      dsimp [v]
      rw [Matrix.mulVec_mulVec, (isHermitianProjector_one_sub hPsim).2]
    have hGap_v := (Complex.nonneg_iff.mp (hGapPSD.dotProduct_mulVec_nonneg v)).1
    have hGap_eval : (star v ⬝ᵥ
        ((((1 - Psim) * ΔH * (1 - Psim)) + (γ : ℂ) • Psim -
          (γ : ℂ) • (1 : Matrix Bsim Bsim ℂ)) *ᵥ v)).re =
        (star v ⬝ᵥ (ΔH *ᵥ v)).re - γ * (∑ y : Bsim, ‖v y‖ ^ 2) := by
      have h1 : (((1 - Psim) * ΔH * (1 - Psim)) + (γ : ℂ) • Psim -
          (γ : ℂ) • (1 : Matrix Bsim Bsim ℂ)) *ᵥ v =
          ((1 - Psim) *ᵥ (ΔH *ᵥ v)) - (γ : ℂ) • v := by
        simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          hP_v, smul_zero, add_zero]
        congr 1
        rw [← Matrix.mulVec_mulVec, h1mP_v, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
      have h2 : star v ⬝ᵥ ((1 - Psim) *ᵥ (ΔH *ᵥ v)) = star v ⬝ᵥ (ΔH *ᵥ v) := by
        have h1mP_H : (1 - Psim)ᴴ = 1 - Psim := (isHermitianProjector_one_sub hPsim).1.eq
        have hst : star v ᵥ* (1 - Psim) = star ((1 - Psim) *ᵥ v) := by
          conv_lhs => rw [← h1mP_H]
          exact (Matrix.star_mulVec (1 - Psim) v).symm
        calc star v ⬝ᵥ ((1 - Psim) *ᵥ (ΔH *ᵥ v))
            = (star v ᵥ* (1 - Psim)) ⬝ᵥ (ΔH *ᵥ v) :=
              Matrix.dotProduct_mulVec (star v) (1 - Psim) (ΔH *ᵥ v)
          _ = star ((1 - Psim) *ᵥ v) ⬝ᵥ (ΔH *ᵥ v) := by rw [hst]
          _ = star v ⬝ᵥ (ΔH *ᵥ v) := by rw [h1mP_v]
      have hvv := Kitaev.overlap_self v
      unfold Kitaev.overlap Kitaev.vectorNormSq at hvv
      rw [h1, dotProduct_sub, h2, dotProduct_smul, smul_eq_mul, hvv, Complex.sub_re,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hGap_eval] at hGap_v
    -- Cross terms vanish in `ϕ = u + v`:
    have hu_nn : 0 ≤ (star u ⬝ᵥ (ΔH *ᵥ u)).re :=
      (Complex.nonneg_iff.mp (hΔH_PSD.dotProduct_mulVec_nonneg u)).1
    have huv_zero : star u ⬝ᵥ (ΔH *ᵥ v) = 0 := by
      dsimp [u]
      calc star (Psim *ᵥ ϕ) ⬝ᵥ (ΔH *ᵥ v)
          = (star ϕ ᵥ* Psimᴴ) ⬝ᵥ (ΔH *ᵥ v) := by rw [Matrix.star_mulVec]
        _ = star ϕ ⬝ᵥ (Psim *ᵥ (ΔH *ᵥ v)) := by
            rw [hPsim.1.eq]; exact (Matrix.dotProduct_mulVec (star ϕ) Psim (ΔH *ᵥ v)).symm
        _ = star ϕ ⬝ᵥ ((Psim * ΔH) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = star ϕ ⬝ᵥ ((ΔH * Psim) *ᵥ v) := by rw [hCommΔ]
        _ = star ϕ ⬝ᵥ (ΔH *ᵥ (Psim *ᵥ v)) := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hP_v, Matrix.mulVec_zero, dotProduct_zero]
    have hvu_zero : star v ⬝ᵥ (ΔH *ᵥ u) = 0 := by
      dsimp [u]
      have hP_v_star : star v ᵥ* Psim = 0 := by
        have h := congrArg star hP_v
        rw [Matrix.star_mulVec, hPsim.1.eq, star_zero] at h
        exact h
      calc star v ⬝ᵥ (ΔH *ᵥ (Psim *ᵥ ϕ))
          = star v ⬝ᵥ ((ΔH * Psim) *ᵥ ϕ) := by rw [Matrix.mulVec_mulVec]
        _ = star v ⬝ᵥ ((Psim * ΔH) *ᵥ ϕ) := by rw [hCommΔ]
        _ = (star v ᵥ* Psim) ⬝ᵥ (ΔH *ᵥ ϕ) := by
            rw [← Matrix.mulVec_mulVec]
            exact Matrix.dotProduct_mulVec (star v) Psim (ΔH *ᵥ ϕ)
        _ = 0 := by rw [hP_v_star, zero_dotProduct]
    have hϕ_split : ϕ = u + v := by
      funext y
      simp [u, v, Matrix.sub_mulVec, Matrix.one_mulVec]
    have hϕ_en_eq : (star ϕ ⬝ᵥ (ΔH *ᵥ ϕ)).re =
        (star u ⬝ᵥ (ΔH *ᵥ u)).re + (star v ⬝ᵥ (ΔH *ᵥ v)).re := by
      conv_lhs => rw [hϕ_split]
      simp only [Matrix.mulVec_add, star_add, add_dotProduct, dotProduct_add, huv_zero, hvu_zero,
        add_zero, zero_add, Complex.add_re]
    have hv_en_le : (star v ⬝ᵥ (ΔH *ᵥ v)).re ≤ 2 * κ := by linarith
    have hγv : (∑ y : Bsim, ‖v y‖ ^ 2) * γ ≤ 2 * κ := by linarith
    exact (le_div_iff₀ hγ_pos).mpr hγv
  have hv_sqrt : Real.sqrt (∑ y : Bsim, ‖v y‖ ^ 2) ≤ Real.sqrt (2 * κ / γ) :=
    Real.sqrt_le_sqrt hv_bound
  -- Step 2: Euclidean triangle inequality on `WithLp 2 (Bsim → ℂ)`:
  let L2 := WithLp 2 (Bsim → ℂ)
  have htoLp_norm : ∀ w : Bsim → ℂ,
      ‖(WithLp.toLp 2 w : L2)‖ = Real.sqrt (∑ y : Bsim, ‖w y‖ ^ 2) := by
    intro w
    have hsq : ‖(WithLp.toLp 2 w : L2)‖ ^ 2 = ∑ y : Bsim, ‖w y‖ ^ 2 :=
      (Kitaev.vectorNormSq_eq_norm w).symm
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hϕ_L2 : ‖(WithLp.toLp 2 ϕ : L2)‖ = 1 := by
    rw [htoLp_norm, hϕ_normSq, Real.sqrt_one]
  have hv_L2 : ‖(WithLp.toLp 2 v : L2)‖ ≤ Real.sqrt (2 * κ / γ) := by
    rw [htoLp_norm]; exact hv_sqrt
  have hw1_L2 : ‖(WithLp.toLp 2 ((Psim - Q * Psim) *ᵥ ϕ) : L2)‖ ≤ δ' := by
    rw [htoLp_norm]
    have h1 := l2_opNorm_mulVec_sq_le (Psim - Q * Psim) ϕ
    rw [hϕ_normSq, mul_one] at h1
    calc Real.sqrt (∑ y : Bsim, ‖((Psim - Q * Psim) *ᵥ ϕ) y‖ ^ 2)
        ≤ Real.sqrt (‖Psim - Q * Psim‖ ^ 2) := Real.sqrt_le_sqrt h1
      _ = ‖Psim - Q * Psim‖ := Real.sqrt_sq (norm_nonneg _)
      _ ≤ δ' := hUnfaith
  have hw2_L2 : ‖(WithLp.toLp 2 (Q *ᵥ v) : L2)‖ ≤ Real.sqrt (2 * κ / γ) := by
    rw [htoLp_norm]
    have hQ_le : ‖Q‖ ≤ 1 := l2_opNorm_projector_le_one hQ
    have h1 := l2_opNorm_mulVec_sq_le Q v
    have h2 : ‖Q‖ ^ 2 * (∑ y : Bsim, ‖v y‖ ^ 2) ≤ 1 * (∑ y : Bsim, ‖v y‖ ^ 2) :=
      mul_le_mul_of_nonneg_right
        (by simpa using pow_le_pow_left₀ (norm_nonneg Q) hQ_le 2)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [one_mul] at h2
    exact le_trans (Real.sqrt_le_sqrt (le_trans h1 h2)) hv_sqrt
  -- Decompose `ϕ = Q *ᵥ ϕ + v + (Psim - Q * Psim) *ᵥ ϕ - Q *ᵥ v`:
  have hId_vec : (WithLp.toLp 2 ϕ : L2) =
      (WithLp.toLp 2 (Q *ᵥ ϕ) : L2) +
        ((WithLp.toLp 2 v : L2) +
          ((WithLp.toLp 2 ((Psim - Q * Psim) *ᵥ ϕ) : L2) -
            (WithLp.toLp 2 (Q *ᵥ v) : L2))) := by
    ext y
    change ϕ y = (Q *ᵥ ϕ) y + (v y + (((Psim - Q * Psim) *ᵥ ϕ) y - (Q *ᵥ v) y))
    have hQP : ((Q * Psim) *ᵥ ϕ) y = (Q *ᵥ u) y := by
      dsimp [u]; rw [← Matrix.mulVec_mulVec]
    have hQuv : (Q *ᵥ ϕ) y = (Q *ᵥ u) y + (Q *ᵥ v) y := by
      have hϕ_uv : ϕ = u + v := by funext z; simp [u, v, Matrix.sub_mulVec, Matrix.one_mulVec]
      conv_lhs => rw [hϕ_uv, Matrix.mulVec_add]
      rfl
    have hPmQP : ((Psim - Q * Psim) *ᵥ ϕ) y = u y - (Q *ᵥ u) y := by
      rw [Matrix.sub_mulVec, Pi.sub_apply, hQP]
    have hv_eq : v y = ϕ y - u y := by
      simp [v, u, Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [hQuv, hPmQP, hv_eq]
    ring
  have htri : ‖(WithLp.toLp 2 ϕ : L2)‖ ≤
      ‖(WithLp.toLp 2 (Q *ᵥ ϕ) : L2)‖ +
        ‖(WithLp.toLp 2 v : L2)‖ +
        ‖(WithLp.toLp 2 ((Psim - Q * Psim) *ᵥ ϕ) : L2)‖ +
        ‖(WithLp.toLp 2 (Q *ᵥ v) : L2)‖ := by
    calc ‖(WithLp.toLp 2 ϕ : L2)‖
        = ‖(WithLp.toLp 2 (Q *ᵥ ϕ) : L2) +
            ((WithLp.toLp 2 v : L2) +
              ((WithLp.toLp 2 ((Psim - Q * Psim) *ᵥ ϕ) : L2) -
                (WithLp.toLp 2 (Q *ᵥ v) : L2)))‖ := by rw [hId_vec]
      _ ≤ ‖(WithLp.toLp 2 (Q *ᵥ ϕ) : L2)‖ +
            ‖(WithLp.toLp 2 v : L2) +
              ((WithLp.toLp 2 ((Psim - Q * Psim) *ᵥ ϕ) : L2) -
                (WithLp.toLp 2 (Q *ᵥ v) : L2))‖ := norm_add_le _ _
      _ ≤ ‖(WithLp.toLp 2 (Q *ᵥ ϕ) : L2)‖ +
            (‖(WithLp.toLp 2 v : L2)‖ +
              ‖(WithLp.toLp 2 ((Psim - Q * Psim) *ᵥ ϕ) : L2) -
                (WithLp.toLp 2 (Q *ᵥ v) : L2)‖) :=
            add_le_add le_rfl (norm_add_le _ _)
      _ ≤ ‖(WithLp.toLp 2 (Q *ᵥ ϕ) : L2)‖ +
            (‖(WithLp.toLp 2 v : L2)‖ +
              (‖(WithLp.toLp 2 ((Psim - Q * Psim) *ᵥ ϕ) : L2)‖ +
                ‖(WithLp.toLp 2 (Q *ᵥ v) : L2)‖)) :=
            add_le_add le_rfl (add_le_add le_rfl (norm_sub_le _ _))
      _ = _ := by ring
  rw [hϕ_L2, htoLp_norm (Q *ᵥ ϕ)] at htri
  linarith

/-- Trace cyclicity bounds the domain cardinality of any isometric matrix `V : Matrix R C ℂ` by the
codomain cardinality: `Fintype.card C ≤ Fintype.card R`. -/
lemma card_le_of_isIsometryMatrix {R C : Type*}
    [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    {V : Matrix R C ℂ} (hV : IsIsometryMatrix V) :
    Fintype.card C ≤ Fintype.card R := by
  have hVH_V : Vᴴ * V = 1 := hV
  have htr_eq : (Matrix.trace (V * Vᴴ)).re = (Fintype.card C : ℝ) := by
    rw [Matrix.trace_mul_comm, hVH_V, Matrix.trace_one, Complex.natCast_re]
  have hProj : IsHermitianProjector (V * Vᴴ) := by
    have h1 := isHermitianProjector_isometry_conj hV isHermitianProjector_one
    rwa [Matrix.mul_one] at h1
  have hnorm_le : ‖V * Vᴴ‖ ≤ 1 := l2_opNorm_projector_le_one hProj
  have hdiag_le : ∀ r : R, ((V * Vᴴ) r r).re ≤ 1 := by
    intro r
    exact le_trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
      (le_trans (entry_norm_le_opNorm (V * Vᴴ) r r) hnorm_le)
  have hsum_le : (Matrix.trace (V * Vᴴ)).re ≤ (Fintype.card R : ℝ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    calc (∑ r : R, ((V * Vᴴ) r r).re)
        ≤ ∑ _r : R, (1 : ℝ) := Finset.sum_le_sum fun r _ => hdiag_le r
      _ = (Fintype.card R : ℝ) := by simp
  have hreal : (Fintype.card C : ℝ) ≤ (Fintype.card R : ℝ) := by linarith
  exact_mod_cast hreal

/-! ## Section 4: Bessel–Selberg Gram Collision Bound -/

/-- Bessel–Selberg Cauchy–Schwarz collision bound: if `{ψ j}_{j : Idx}` satisfies
`∑_j ‖ψ j‖₂² ≤ 1` and `K` unit vectors `g : Fin K → B → ℂ` with pairwise overlap
`‖star (g u) ⬝ᵥ g v‖ ≤ η_ov` (`u ≠ v`) each have `τ₀ ≤ ∑_j ‖star (g u) ⬝ᵥ ψ j‖ ^ 2`, then
`(K : ℝ) * τ₀ ≤ 1 + (K : ℝ) * η_ov`. -/
theorem gram_collision_bound {B Idx : Type*} [Fintype B] [Fintype Idx]
    (ψ : Idx → B → ℂ)
    (hψ_sum : (∑ j : Idx, ∑ x : B, ‖ψ j x‖ ^ 2) ≤ 1)
    {K : ℕ} (g : Fin K → B → ℂ)
    (hg_unit : ∀ u : Fin K, (star (g u) ⬝ᵥ g u).re = 1)
    {η_ov τ₀ : ℝ} (hη_nn : 0 ≤ η_ov)
    (hov : ∀ u v : Fin K, u ≠ v → ‖star (g u) ⬝ᵥ g v‖ ≤ η_ov)
    (hheavy : ∀ u : Fin K, τ₀ ≤ ∑ j : Idx, ‖star (g u) ⬝ᵥ ψ j‖ ^ 2) :
    (K : ℝ) * τ₀ ≤ 1 + (K : ℝ) * η_ov := by
  have hg_dot_self : ∀ u : Fin K, star (g u) ⬝ᵥ g u = 1 := by
    intro u
    have h := Kitaev.overlap_self (g u)
    have hre : Kitaev.vectorNormSq (g u) = 1 := by
      simpa only [Kitaev.overlap, Complex.ofReal_re] using
        (congrArg Complex.re h).symm.trans (hg_unit u)
    simpa only [Kitaev.overlap, hre, Complex.ofReal_one] using h
  -- Bound `∑ u : Fin K, ‖star (g u) ⬝ᵥ ψ j‖ ^ 2 ≤ (1 + K * η_ov) * ‖ψ j‖₂²` for each `j`:
  have hPerJ : ∀ j : Idx,
      (∑ u : Fin K, ‖star (g u) ⬝ᵥ ψ j‖ ^ 2) ≤
        (1 + (K : ℝ) * η_ov) * (∑ x : B, ‖ψ j x‖ ^ 2) := by
    intro j
    let α : Fin K → ℂ := fun u => star (g u) ⬝ᵥ ψ j
    let S : ℝ := ∑ u : Fin K, ‖α u‖ ^ 2
    change S ≤ (1 + (K : ℝ) * η_ov) * (∑ x : B, ‖ψ j x‖ ^ 2)
    by_cases hS0 : S ≤ 0
    · have hnn1 : 0 ≤ 1 + (K : ℝ) * η_ov := by positivity
      have hnn2 : 0 ≤ ∑ x : B, ‖ψ j x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact le_trans hS0 (mul_nonneg hnn1 hnn2)
    · have hS_pos : 0 < S := lt_of_not_ge hS0
      let Φ : B → ℂ := fun x => ∑ u : Fin K, α u * g u x
      have hΦ_ψ : star Φ ⬝ᵥ ψ j = (S : ℂ) := by
        calc star Φ ⬝ᵥ ψ j
            = ∑ x : B, (∑ u : Fin K, star (α u) * star (g u x)) * ψ j x := by
              simp only [dotProduct, Φ, Pi.star_apply, star_sum, star_mul, mul_comm (star (g _ _))]
          _ = ∑ x : B, ∑ u : Fin K, star (α u) * (star (g u x) * ψ j x) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => by ring
          _ = ∑ u : Fin K, star (α u) * (∑ x : B, star (g u x) * ψ j x) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum]
          _ = ∑ u : Fin K, star (α u) * α u := rfl
          _ = ∑ u : Fin K, ((‖α u‖ ^ 2 : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun u _ =>
                TruthMines.Core.complex_star_mul_eq_norm_sq (α u)
          _ = (S : ℂ) := by dsimp [S]; push_cast; rfl
      have hcs : S ^ 2 ≤ (∑ x : B, ‖Φ x‖ ^ 2) * (∑ x : B, ‖ψ j x‖ ^ 2) := by
        have h1 := norm_dotProduct_le Φ (ψ j)
        rw [hΦ_ψ, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hS_pos)] at h1
        have h2 := pow_le_pow_left₀ (le_of_lt hS_pos) h1 2
        rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
      have hΦ_norm : (∑ x : B, ‖Φ x‖ ^ 2) ≤ (1 + (K : ℝ) * η_ov) * S := by
        have hΦ_eq : ((∑ x : B, ‖Φ x‖ ^ 2 : ℝ) : ℂ) =
            ∑ u : Fin K, ∑ v : Fin K, star (α u) * α v * (star (g u) ⬝ᵥ g v) := by
          have hov_Φ := Kitaev.overlap_self Φ
          unfold Kitaev.overlap Kitaev.vectorNormSq at hov_Φ
          rw [← hov_Φ]
          simp only [dotProduct, Φ, Pi.star_apply, star_sum, star_mul]
          calc (∑ x : B, (∑ u : Fin K, star (g u x) * star (α u)) *
                  (∑ v : Fin K, α v * g v x))
              = ∑ x : B, ∑ u : Fin K, ∑ v : Fin K,
                  star (α u) * α v * (star (g u x) * g v x) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun v _ => by ring
            _ = ∑ u : Fin K, ∑ v : Fin K,
                  star (α u) * α v * (∑ x : B, star (g u x) * g v x) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum]
        have hre := congrArg Complex.re hΦ_eq
        simp only [Complex.ofReal_re, Complex.re_sum] at hre
        have hterm_le : ∀ (u v : Fin K),
            (star (α u) * α v * (star (g u) ⬝ᵥ g v)).re ≤
              (if u = v then ‖α u‖ ^ 2 else 0) + η_ov * (‖α u‖ * ‖α v‖) := by
          intro u v
          by_cases huv : u = v
          · subst huv
            rw [hg_dot_self u, mul_one, TruthMines.Core.complex_star_mul_eq_norm_sq,
              Complex.ofReal_re, ite_eq_left rfl]
            have : 0 ≤ η_ov * (‖α u‖ * ‖α u‖) := by positivity
            linarith
          · rw [ite_eq_right huv, zero_add]
            calc (star (α u) * α v * (star (g u) ⬝ᵥ g v)).re
                ≤ ‖star (α u) * α v * (star (g u) ⬝ᵥ g v)‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
              _ = ‖α u‖ * ‖α v‖ * ‖star (g u) ⬝ᵥ g v‖ := by
                  rw [norm_mul, norm_mul, norm_star]
              _ ≤ ‖α u‖ * ‖α v‖ * η_ov :=
                  mul_le_mul_of_nonneg_left (hov u v huv) (by positivity)
              _ = η_ov * (‖α u‖ * ‖α v‖) := by ring
        have hsum_uv :
            (∑ u : Fin K, ∑ v : Fin K, (star (α u) * α v * (star (g u) ⬝ᵥ g v)).re) ≤
              S + η_ov * (∑ u : Fin K, ‖α u‖) ^ 2 := by
          calc (∑ u : Fin K, ∑ v : Fin K, (star (α u) * α v * (star (g u) ⬝ᵥ g v)).re)
              ≤ ∑ u : Fin K, ∑ v : Fin K,
                  ((if u = v then ‖α u‖ ^ 2 else 0) + η_ov * (‖α u‖ * ‖α v‖)) :=
                Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm_le u v
            _ = (∑ u : Fin K, ∑ v : Fin K, if u = v then ‖α u‖ ^ 2 else 0) +
                  η_ov * (∑ u : Fin K, ∑ v : Fin K, ‖α u‖ * ‖α v‖) := by
                simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            _ = S + η_ov * (∑ u : Fin K, ‖α u‖) ^ 2 := by
                congr 1
                · refine Finset.sum_congr rfl fun u _ => ?_
                  rw [Finset.sum_eq_single u]
                  · simp
                  · intro v _ hne; exact ite_eq_right hne.symm
                  · intro hz; exact False.elim (hz (Finset.mem_univ _))
                · congr 1
                  rw [sq, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
        -- Cauchy–Schwarz `(∑ u, ‖α u‖) ^ 2 ≤ K * S`:
        have hcs_1 : (∑ u : Fin K, ‖α u‖) ^ 2 ≤ (K : ℝ) * S := by
          have hpair : (K : ℝ) * S - (∑ u : Fin K, ‖α u‖) ^ 2 =
              (1 / 2 : ℝ) * ∑ u : Fin K, ∑ v : Fin K, (‖α u‖ - ‖α v‖) ^ 2 := by
            have hexp : (∑ u : Fin K, ∑ v : Fin K, (‖α u‖ - ‖α v‖) ^ 2) =
                2 * (K : ℝ) * S - 2 * (∑ u : Fin K, ‖α u‖) ^ 2 := by
              have h1 : ∀ (u v : Fin K),
                  (‖α u‖ - ‖α v‖) ^ 2 = ‖α u‖ ^ 2 + ‖α v‖ ^ 2 - 2 * (‖α u‖ * ‖α v‖) :=
                fun _ _ => by ring
              simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
              have hs1 : (∑ u : Fin K, ∑ _v : Fin K, ‖α u‖ ^ 2) = (K : ℝ) * S := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  ← Finset.mul_sum]
                rfl
              have hs2 : (∑ _u : Fin K, ∑ v : Fin K, ‖α v‖ ^ 2) = (K : ℝ) * S := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                rfl
              have hs3 : (∑ u : Fin K, ∑ v : Fin K, 2 * (‖α u‖ * ‖α v‖)) =
                  2 * (∑ u : Fin K, ‖α u‖) ^ 2 := by
                calc (∑ u : Fin K, ∑ v : Fin K, 2 * (‖α u‖ * ‖α v‖))
                    = 2 * (∑ u : Fin K, ∑ v : Fin K, ‖α u‖ * ‖α v‖) := by
                      simp_rw [← Finset.mul_sum]
                  _ = 2 * (∑ u : Fin K, ‖α u‖) ^ 2 := by
                      congr 1
                      rw [sq, Finset.sum_mul]
                      exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
              linarith
            linarith
          have hnn_pair : 0 ≤ (1 / 2 : ℝ) * ∑ u : Fin K, ∑ v : Fin K, (‖α u‖ - ‖α v‖) ^ 2 :=
            mul_nonneg (by norm_num)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          linarith
        calc (∑ x : B, ‖Φ x‖ ^ 2)
            ≤ S + η_ov * (∑ u : Fin K, ‖α u‖) ^ 2 := by linarith
          _ ≤ S + η_ov * ((K : ℝ) * S) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs_1 hη_nn)
          _ = (1 + (K : ℝ) * η_ov) * S := by ring
      have hmul_S : S * S ≤ S * ((1 + (K : ℝ) * η_ov) * (∑ x : B, ‖ψ j x‖ ^ 2)) := by
        calc S * S
            = S ^ 2 := (sq S).symm
          _ ≤ (∑ x : B, ‖Φ x‖ ^ 2) * (∑ x : B, ‖ψ j x‖ ^ 2) := hcs
          _ ≤ ((1 + (K : ℝ) * η_ov) * S) * (∑ x : B, ‖ψ j x‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hΦ_norm (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = S * ((1 + (K : ℝ) * η_ov) * (∑ x : B, ‖ψ j x‖ ^ 2)) := by ring
      exact le_of_mul_le_mul_left hmul_S hS_pos
  calc (K : ℝ) * τ₀
      = ∑ _u : Fin K, τ₀ := by simp
    _ ≤ ∑ u : Fin K, ∑ j : Idx, ‖star (g u) ⬝ᵥ ψ j‖ ^ 2 :=
        Finset.sum_le_sum fun u _ => hheavy u
    _ = ∑ j : Idx, ∑ u : Fin K, ‖star (g u) ⬝ᵥ ψ j‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ j : Idx, (1 + (K : ℝ) * η_ov) * (∑ x : B, ‖ψ j x‖ ^ 2) :=
        Finset.sum_le_sum fun j _ => hPerJ j
    _ = (1 + (K : ℝ) * η_ov) * (∑ j : Idx, ∑ x : B, ‖ψ j x‖ ^ 2) := by
        rw [← Finset.mul_sum]
    _ ≤ (1 + (K : ℝ) * η_ov) * 1 :=
        mul_le_mul_of_nonneg_left hψ_sum (by positivity)
    _ = 1 + (K : ℝ) * η_ov := mul_one _


/-! ## Section 5: Finite Grid Quantization, Subset Tuples, and Padded Block Products -/

/-- Uniform real quantization grid on `[-R_max, R_max]` with `2 * G + 1` points and step
`R_max / G`. -/
def decodeGrid (G : ℕ) (R_max : ℝ) (q : Fin (2 * G + 1)) : ℝ :=
  ((q.val : ℝ) - (G : ℝ)) * (R_max / (G : ℝ))

lemma exists_decodeGrid_approx {G : ℕ} (hG : 1 ≤ G) {R_max : ℝ} (hR : 0 < R_max)
    {x : ℝ} (hx : |x| ≤ R_max) :
    ∃ q : Fin (2 * G + 1), |x - decodeGrid G R_max q| ≤ R_max / (G : ℝ) := by
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (by omega : 0 < G)
  let step := R_max / (G : ℝ)
  have hstep_pos : 0 < step := div_pos hR hG_pos
  have hx_bounds := abs_le.mp hx
  have hGs : (G : ℝ) * step = R_max := by
    dsimp [step]; exact mul_div_cancel₀ R_max (ne_of_gt hG_pos)
  let u := x / step
  have hu_low : -(G : ℝ) ≤ u := by
    dsimp [u]
    rw [le_div_iff₀ hstep_pos]
    linarith
  have hu_high : u ≤ (G : ℝ) := by
    dsimp [u]
    rw [div_le_iff₀ hstep_pos]
    linarith
  by_cases htop : (G : ℝ) ≤ u
  · have hu_eq : u = (G : ℝ) := le_antisymm hu_high htop
    have hx_eq : x = R_max := by
      have h1 : u * step = x := div_mul_cancel₀ x (ne_of_gt hstep_pos)
      rw [hu_eq, hGs] at h1
      exact h1.symm
    refine ⟨⟨2 * G, by omega⟩, ?_⟩
    have hd : decodeGrid G R_max ⟨2 * G, by omega⟩ = R_max := by
      unfold decodeGrid
      push_cast
      have h2G : (2 * (G : ℝ) - (G : ℝ)) = (G : ℝ) := by ring
      rw [h2G]
      exact hGs
    rw [hx_eq, hd, sub_self, abs_zero]
    exact le_of_lt hstep_pos
  · have hu_lt : u < (G : ℝ) := lt_of_not_ge htop
    have hnn : 0 ≤ u + (G : ℝ) := by linarith
    have hlt2G : u + (G : ℝ) < ((2 * G : ℕ) : ℝ) := by push_cast; linarith
    let k := Nat.floor (u + (G : ℝ))
    have hk_lt : k < 2 * G := (Nat.floor_lt hnn).mpr hlt2G
    have hk_le : (k : ℝ) ≤ u + (G : ℝ) := Nat.floor_le hnn
    have hk_gt : u + (G : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one (u + (G : ℝ))
    refine ⟨⟨k, by omega⟩, ?_⟩
    have hdiff : x - decodeGrid G R_max ⟨k, by omega⟩ = (u + (G : ℝ) - (k : ℝ)) * step := by
      unfold decodeGrid
      have hxs : x = u * step := (div_mul_cancel₀ x (ne_of_gt hstep_pos)).symm
      change x - ((k : ℝ) - (G : ℝ)) * step = _
      rw [hxs]
      ring
    rw [hdiff, abs_of_nonneg (mul_nonneg (by linarith) (le_of_lt hstep_pos))]
    nlinarith

/-- Complex grid point decoded from a pair of real grid indices. -/
def decodeComplex (G : ℕ) (R_max : ℝ) (p : Fin (2 * G + 1) × Fin (2 * G + 1)) : ℂ :=
  (decodeGrid G R_max p.1 : ℂ) + (decodeGrid G R_max p.2 : ℂ) * Complex.I

lemma exists_decodeComplex_approx {G : ℕ} (hG : 1 ≤ G) {R_max : ℝ} (hR : 0 < R_max)
    {z : ℂ} (hz : ‖z‖ ≤ R_max) :
    ∃ p : Fin (2 * G + 1) × Fin (2 * G + 1),
      ‖z - decodeComplex G R_max p‖ ≤ 2 * R_max / (G : ℝ) := by
  have hre : |z.re| ≤ R_max := le_trans (Complex.abs_re_le_norm z) hz
  have him : |z.im| ≤ R_max := le_trans (Complex.abs_im_le_norm z) hz
  obtain ⟨qr, hqr⟩ := exists_decodeGrid_approx hG hR hre
  obtain ⟨qi, hqi⟩ := exists_decodeGrid_approx hG hR him
  refine ⟨(qr, qi), ?_⟩
  have hsplit : z - decodeComplex G R_max (qr, qi) =
      ((z.re - decodeGrid G R_max qr : ℝ) : ℂ) +
        ((z.im - decodeGrid G R_max qi : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [decodeComplex]
  rw [hsplit]
  calc ‖((z.re - decodeGrid G R_max qr : ℝ) : ℂ) +
          ((z.im - decodeGrid G R_max qi : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((z.re - decodeGrid G R_max qr : ℝ) : ℂ)‖ +
          ‖((z.im - decodeGrid G R_max qi : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |z.re - decodeGrid G R_max qr| + |z.im - decodeGrid G R_max qi| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ R_max / (G : ℝ) + R_max / (G : ℝ) := add_le_add hqr hqi
    _ = 2 * R_max / (G : ℝ) := by ring

/-- Matrix decoded from a uniform `(Fin D_max × Fin D_max)` complex grid table. -/
def decodeMat (G : ℕ) (R_max : ℝ) (D_max : ℕ)
    (R C : Type*) [Fintype R] [Fintype C]
    (hR : Fintype.card R ≤ D_max) (hC : Fintype.card C ≤ D_max)
    (grid : (Fin D_max × Fin D_max) → (Fin (2 * G + 1) × Fin (2 * G + 1))) :
    Matrix R C ℂ :=
  let eR := Fintype.equivFin R
  let eC := Fintype.equivFin C
  Matrix.of fun r c =>
    decodeComplex G R_max (grid (Fin.castLE hR (eR r), Fin.castLE hC (eC c)))

lemma exists_decodeMat_approx {G D_max : ℕ} (hG : 1 ≤ G) {R_max : ℝ} (hR_pos : 0 < R_max)
    {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    (hR : Fintype.card R ≤ D_max) (hC : Fintype.card C ≤ D_max)
    (A : Matrix R C ℂ) (hA : ‖A‖ ≤ R_max) :
    ∃ grid : (Fin D_max × Fin D_max) → (Fin (2 * G + 1) × Fin (2 * G + 1)),
      ‖A - decodeMat G R_max D_max R C hR hC grid‖ ≤
        2 * (D_max : ℝ) * R_max / (G : ℝ) := by
  let eR := Fintype.equivFin R
  let eC := Fintype.equivFin C
  have hcell : ∀ (r : R) (c : C),
      ∃ p : Fin (2 * G + 1) × Fin (2 * G + 1),
        ‖A r c - decodeComplex G R_max p‖ ≤ 2 * R_max / (G : ℝ) := fun r c =>
    exists_decodeComplex_approx hG hR_pos (le_trans (entry_norm_le_opNorm A r c) hA)
  let default_p : Fin (2 * G + 1) × Fin (2 * G + 1) := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let grid : (Fin D_max × Fin D_max) → (Fin (2 * G + 1) × Fin (2 * G + 1)) := fun ⟨ir, ic⟩ =>
    if hr : ir.val < Fintype.card R then
      if hc : ic.val < Fintype.card C then
        Classical.choose (hcell (eR.symm ⟨ir.val, hr⟩) (eC.symm ⟨ic.val, hc⟩))
      else default_p
    else default_p
  refine ⟨grid, ?_⟩
  have hent : ∀ (r : R) (c : C),
      ‖(A - decodeMat G R_max D_max R C hR hC grid) r c‖ ≤ 2 * R_max / (G : ℝ) := by
    intro r c
    have hr : (eR r).val < Fintype.card R := (eR r).isLt
    have hc : (eC c).val < Fintype.card C := (eC c).isLt
    have hgrid_rc : grid (Fin.castLE hR (eR r), Fin.castLE hC (eC c)) =
        Classical.choose (hcell r c) := by
      dsimp [grid]
      simp only [hr, hc, ↓reduceDIte, Equiv.symm_apply_apply]
    change ‖A r c - decodeComplex G R_max (grid (Fin.castLE hR (eR r), Fin.castLE hC (eC c)))‖ ≤ _
    rw [hgrid_rc]
    exact Classical.choose_spec (hcell r c)
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (by omega : 0 < G)
  have hstep_nn : 0 ≤ 2 * R_max / (G : ℝ) := by positivity
  have hFrob := l2_opNorm_entrywise_le (A - decodeMat G R_max D_max R C hR hC grid) hstep_nn hent
  have hsqrt_le : Real.sqrt ((Fintype.card R : ℝ) * (Fintype.card C : ℝ)) ≤ (D_max : ℝ) := by
    have h1 : (Fintype.card R : ℝ) ≤ (D_max : ℝ) := by exact_mod_cast hR
    have h2 : (Fintype.card C : ℝ) ≤ (D_max : ℝ) := by exact_mod_cast hC
    have hprod : (Fintype.card R : ℝ) * (Fintype.card C : ℝ) ≤ (D_max : ℝ) ^ 2 := by
      rw [sq]
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hprod⟩
  calc ‖A - decodeMat G R_max D_max R C hR hC grid‖
      ≤ Real.sqrt ((Fintype.card R : ℝ) * (Fintype.card C : ℝ)) * (2 * R_max / (G : ℝ)) := hFrob
    _ ≤ (D_max : ℝ) * (2 * R_max / (G : ℝ)) :=
        mul_le_mul_of_nonneg_right hsqrt_le hstep_nn
    _ = 2 * (D_max : ℝ) * R_max / (G : ℝ) := by ring

/-- Radial clamping `((max 1 ‖M‖)⁻¹) • M` turning any matrix into an `L²` contraction (`‖·‖ ≤ 1`). -/
def scaleToContractive {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    (M : Matrix R C ℂ) : Matrix R C ℂ :=
  (((max (1 : ℝ) ‖M‖)⁻¹ : ℝ) : ℂ) • M

lemma scaleToContractive_norm_le_one {R C : Type*}
    [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    (M : Matrix R C ℂ) :
    ‖scaleToContractive M‖ ≤ 1 := by
  unfold scaleToContractive
  have hmax_pos : 0 < max (1 : ℝ) ‖M‖ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hmax_pos))]
  rw [inv_mul_le_iff₀ hmax_pos, mul_one]
  exact le_max_right _ _

lemma scaleToContractive_approx {R C : Type*}
    [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    {V M : Matrix R C ℂ} {ε : ℝ} (hV : ‖V‖ ≤ 1) (hε : 0 ≤ ε) (hdiff : ‖V - M‖ ≤ ε) :
    ‖V - scaleToContractive M‖ ≤ 2 * ε := by
  let m := max (1 : ℝ) ‖M‖
  have hm_ge1 : 1 ≤ m := le_max_left _ _
  have hm_pos : 0 < m := lt_of_lt_of_le (by norm_num) hm_ge1
  have hM_le : ‖M‖ ≤ 1 + ε := by
    have htri : ‖M‖ ≤ ‖V‖ + ‖V - M‖ := by
      calc ‖M‖ = ‖V - (V - M)‖ := by
            congr 1; ext r c; simp
        _ ≤ ‖V‖ + ‖V - M‖ := norm_sub_le _ _
    linarith
  have hm_le : m ≤ 1 + ε := max_le (by linarith) hM_le
  have hM_scale : ‖M - scaleToContractive M‖ ≤ ε := by
    have heq : M - scaleToContractive M = ((1 - m⁻¹ : ℝ) : ℂ) • M := by
      unfold scaleToContractive
      ext r c
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, m]
      push_cast; ring
    have h1m_nn : 0 ≤ 1 - m⁻¹ := by
      have : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm_ge1
      linarith
    rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg h1m_nn]
    have h1m_mul : (1 - m⁻¹) * ‖M‖ ≤ m - 1 := by
      have hmul_m : ((1 - m⁻¹) * ‖M‖) * m ≤ (m - 1) * m := by
        have hlhs : ((1 - m⁻¹) * ‖M‖) * m = (m - 1) * ‖M‖ := by
          have hminv : m⁻¹ * m = 1 := inv_mul_cancel₀ (ne_of_gt hm_pos)
          calc ((1 - m⁻¹) * ‖M‖) * m = (1 * m - m⁻¹ * m) * ‖M‖ := by ring
            _ = (m - 1) * ‖M‖ := by rw [one_mul, hminv]
        rw [hlhs]
        exact mul_le_mul_of_nonneg_left (le_max_right 1 ‖M‖) (by linarith)
      exact le_of_mul_le_mul_right hmul_m hm_pos
    linarith
  calc ‖V - scaleToContractive M‖
      = ‖(V - M) + (M - scaleToContractive M)‖ := by congr 1; ext r c; simp
    _ ≤ ‖V - M‖ + ‖M - scaleToContractive M‖ := norm_add_le _ _
    _ ≤ ε + ε := add_le_add hdiff hM_scale
    _ = 2 * ε := by ring

/-- Hermitian symmetrization `((1 / 2) : ℂ) • (M + Mᴴ)` of a decoded grid matrix. -/
def decodeHermMat (G : ℕ) (J_max : ℝ) (D_max : ℕ)
    (R : Type*) [Fintype R] (hR : Fintype.card R ≤ D_max)
    (grid : (Fin D_max × Fin D_max) → (Fin (2 * G + 1) × Fin (2 * G + 1))) :
    Matrix R R ℂ :=
  let M := decodeMat G J_max D_max R R hR hR grid
  (((1 / 2 : ℝ) : ℂ)) • (M + Mᴴ)

lemma decodeHermMat_isHermitian (G : ℕ) (J_max : ℝ) (D_max : ℕ)
    (R : Type*) [Fintype R] (hR : Fintype.card R ≤ D_max)
    (grid : (Fin D_max × Fin D_max) → (Fin (2 * G + 1) × Fin (2 * G + 1))) :
    (decodeHermMat G J_max D_max R hR grid).IsHermitian := by
  unfold decodeHermMat
  ext r₁ r₂
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    star_mul, Complex.star_def, Complex.conj_ofReal, map_add, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  ring

lemma exists_decodeHermMat_approx {G D_max : ℕ} (hG : 1 ≤ G) {J_max : ℝ} (hJ_pos : 0 < J_max)
    {R : Type*} [Fintype R] [DecidableEq R] (hR : Fintype.card R ≤ D_max)
    (A : Matrix R R ℂ) (hAH : A.IsHermitian) (hAnorm : ‖A‖ ≤ J_max) :
    ∃ grid : (Fin D_max × Fin D_max) → (Fin (2 * G + 1) × Fin (2 * G + 1)),
      ‖A - decodeHermMat G J_max D_max R hR grid‖ ≤
        2 * (D_max : ℝ) * J_max / (G : ℝ) := by
  obtain ⟨grid, hgrid⟩ := exists_decodeMat_approx hG hJ_pos hR hR A hAnorm
  refine ⟨grid, ?_⟩
  let M := decodeMat G J_max D_max R R hR hR grid
  have hId : A - decodeHermMat G J_max D_max R hR grid =
      (((1 / 2 : ℝ) : ℂ)) • ((A - M) + (A - M)ᴴ) := by
    unfold decodeHermMat
    have hA_eq : A = Aᴴ := hAH.eq.symm
    ext r₁ r₂
    have hr : A r₁ r₂ = (Aᴴ) r₁ r₂ := congrFun (congrFun hA_eq r₁) r₂
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
      star_sub, smul_eq_mul, M] at hr ⊢
    push_cast
    linear_combination (1 / 2 : ℂ) * hr
  rw [hId, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have htri : ‖(A - M) + (A - M)ᴴ‖ ≤ ‖A - M‖ + ‖(A - M)ᴴ‖ := norm_add_le _ _
  rw [l2_opNorm_conjTranspose] at htri
  have hbound : ‖A - M‖ ≤ 2 * (D_max : ℝ) * J_max / (G : ℝ) := hgrid
  linarith

/-- Finite subset of `Fin N` of cardinality `≤ k` decoded from an option tuple
`Fin k → Option (Fin N)`. -/
def decodeFinset {k N : ℕ} (t : Fin k → Option (Fin N)) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin k)).biUnion fun i =>
    match t i with
    | some x => {x}
    | none => ∅

lemma decodeFinset_card_le {k N : ℕ} (t : Fin k → Option (Fin N)) :
    (decodeFinset t).card ≤ k := by
  unfold decodeFinset
  calc ((Finset.univ : Finset (Fin k)).biUnion _).card
      ≤ ∑ i : Fin k, (match t i with | some x => ({x} : Finset (Fin N)).card | none => 0) := by
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun i _ => ?_)
        cases t i <;> simp
    _ ≤ ∑ _i : Fin k, 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        cases t i <;> simp
    _ = k := by simp

lemma exists_decodeFinset_eq {k N : ℕ} (S : Finset (Fin N)) (hS : S.card ≤ k) :
    ∃ t : Fin k → Option (Fin N), decodeFinset t = S := by
  let eS := S.equivFin
  let t : Fin k → Option (Fin N) := fun i =>
    if h : i.val < S.card then some (eS.symm ⟨i.val, h⟩).1 else none
  refine ⟨t, ?_⟩
  ext x
  simp only [decodeFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    dsimp [t] at hi
    by_cases h : i.val < S.card
    · simp only [h, ↓reduceDIte, Finset.mem_singleton] at hi
      rw [hi]
      exact (eS.symm ⟨i.val, h⟩).2
    · simp only [h, ↓reduceDIte] at hi
      nomatch hi
  · intro hx
    let j := eS ⟨x, hx⟩
    have hj_lt : j.val < k := lt_of_lt_of_le j.isLt hS
    refine ⟨⟨j.val, hj_lt⟩, ?_⟩
    have hlt : j.val < S.card := j.isLt
    have ht_eq : t ⟨j.val, hj_lt⟩ = some x := by
      change (if h : j.val < S.card then some (eS.symm ⟨j.val, h⟩).1 else none) = some x
      simp only [hlt, ↓reduceDIte]
      congr 1
      have hfin : (⟨j.val, hlt⟩ : Fin S.card) = j := Fin.ext rfl
      rw [hfin]
      exact congrArg Subtype.val (eS.symm_apply_apply ⟨x, hx⟩)
    rw [ht_eq]
    exact Finset.mem_singleton_self x

/-! ### Column-padded disjoint block products on an active register `Fin N_act` -/

open Classical in
/-- Zero-padded square matrix extending `M : Matrix R C ℂ` along an injection `e : C ↪ R`. -/
def padCols {R C : Type*} (e : C ↪ R) (M : Matrix R C ℂ) : Matrix R R ℂ :=
  Matrix.of fun r r' =>
    if h : ∃ c : C, e c = r' then M r (Classical.choose h) else 0

lemma padCols_apply_emb {R C : Type*} (e : C ↪ R) (M : Matrix R C ℂ) (r : R) (c : C) :
    padCols e M r (e c) = M r c := by
  have hex : ∃ c' : C, e c' = e c := ⟨c, rfl⟩
  have hch : Classical.choose hex = c := e.injective (Classical.choose_spec hex)
  dsimp [padCols]
  simp only [hex, ↓reduceDIte, hch]

lemma padCols_sub {R C : Type*} (e : C ↪ R) (M₁ M₂ : Matrix R C ℂ) :
    padCols e (M₁ - M₂) = padCols e M₁ - padCols e M₂ := by
  ext r r'
  dsimp [padCols]
  by_cases h : ∃ c : C, e c = r' <;> simp [h]

lemma l2_opNorm_padCols_le {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    (e : C ↪ R) (M : Matrix R C ℂ) :
    ‖padCols e M‖ ≤ ‖M‖ := by
  refine l2_opNorm_le_of_mulVec_sq (padCols e M) (norm_nonneg M) fun v => ?_
  have hmul : ∀ r : R, ((padCols e M) *ᵥ v) r = (M *ᵥ (fun c => v (e c))) r := by
    intro r
    simp only [Matrix.mulVec, dotProduct]
    have hsub : (∑ r' : R, padCols e M r r' * v r') =
        ∑ r' ∈ Finset.univ.map e, padCols e M r r' * v r' := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro r' _ hr'_not
      have hnot : ¬ ∃ c : C, e c = r' := by
        rintro ⟨c, rfl⟩
        exact hr'_not (Finset.mem_map_of_mem e (Finset.mem_univ c))
      dsimp [padCols]
      simp [hnot]
    rw [hsub, Finset.sum_map]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [padCols_apply_emb]
  have hv_le : (∑ c : C, ‖v (e c)‖ ^ 2) ≤ ∑ r' : R, ‖v r'‖ ^ 2 := by
    rw [← Finset.sum_map Finset.univ e (fun r' => ‖v r'‖ ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  calc (∑ r : R, ‖((padCols e M) *ᵥ v) r‖ ^ 2)
      = ∑ r : R, ‖(M *ᵥ (fun c => v (e c))) r‖ ^ 2 :=
        Finset.sum_congr rfl fun r _ => by rw [hmul r]
    _ ≤ ‖M‖ ^ 2 * ∑ c : C, ‖v (e c)‖ ^ 2 := l2_opNorm_mulVec_sq_le M _
    _ ≤ ‖M‖ ^ 2 * ∑ r' : R, ‖v r'‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hv_le (sq_nonneg _)

/-- Prefix operator product `∏_{i < r} X i` of `n` square matrices. -/
def prefBlockProd {B : Type*} [Fintype B] [DecidableEq B] {n : ℕ}
    (X : Fin n → Matrix B B ℂ) : (r : ℕ) → r ≤ n → Matrix B B ℂ
  | 0, _ => 1
  | r + 1, hr => prefBlockProd X r (Nat.le_of_succ_le hr) * X ⟨r, hr⟩

lemma prefBlockProd_norm_and_diff {B : Type*} [Fintype B] [DecidableEq B] {n : ℕ}
    (X Y : Fin n → Matrix B B ℂ)
    (hX : ∀ i : Fin n, ‖X i‖ ≤ 1)
    (hY : ∀ i : Fin n, ‖Y i‖ ≤ 1)
    (r : ℕ) (hr : r ≤ n) :
    ‖prefBlockProd Y r hr‖ ≤ 1 ∧
    ‖prefBlockProd X r hr - prefBlockProd Y r hr‖ ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r), ‖X i - Y i‖ := by
  induction r with
  | zero =>
    have h1_le : ‖(1 : Matrix B B ℂ)‖ ≤ 1 := l2_opNorm_projector_le_one isHermitianProjector_one
    have hemp : (Finset.univ.filter fun i : Fin n => i.val < 0) = ∅ := by ext i; simp
    change ‖(1 : Matrix B B ℂ)‖ ≤ 1 ∧ ‖(1 : Matrix B B ℂ) - 1‖ ≤ _
    rw [hemp, Finset.sum_empty, sub_self, norm_zero]
    exact ⟨h1_le, le_rfl⟩
  | succ r ih =>
    have hr' : r ≤ n := Nat.le_of_succ_le hr
    let i_r : Fin n := ⟨r, hr⟩
    obtain ⟨hPY, hDiff⟩ := ih hr'
    have hPX : ‖prefBlockProd X r hr'‖ ≤ 1 := by
      have hself : ∀ s : ℕ, ∀ hs : s ≤ n, ‖prefBlockProd X s hs‖ ≤ 1 := by
        intro s
        induction s with
        | zero => intro _; exact l2_opNorm_projector_le_one isHermitianProjector_one
        | succ s ihs =>
          intro hs
          calc ‖prefBlockProd X s (Nat.le_of_succ_le hs) * X ⟨s, hs⟩‖
              ≤ ‖prefBlockProd X s (Nat.le_of_succ_le hs)‖ * ‖X ⟨s, hs⟩‖ := l2_opNorm_mul_le _ _
            _ ≤ 1 * 1 := mul_le_mul (ihs _) (hX _) (norm_nonneg _) (by norm_num)
            _ = 1 := mul_one 1
      exact hself r hr'
    refine ⟨?_, ?_⟩
    · calc ‖prefBlockProd Y r hr' * Y i_r‖
          ≤ ‖prefBlockProd Y r hr'‖ * ‖Y i_r‖ := l2_opNorm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul hPY (hY i_r) (norm_nonneg _) (by norm_num)
        _ = 1 := mul_one 1
    · let PX := prefBlockProd X r hr'
      let PY := prefBlockProd Y r hr'
      have hsplit : PX * X i_r - PY * Y i_r = (PX - PY) * X i_r + PY * (X i_r - Y i_r) := by
        simp only [sub_mul, mul_sub]
        ext b₁ b₂; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
      have ht1 : ‖(PX - PY) * X i_r‖ ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r), ‖X i - Y i‖ := by
        calc ‖(PX - PY) * X i_r‖ ≤ ‖PX - PY‖ * ‖X i_r‖ := l2_opNorm_mul_le _ _
          _ ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r), ‖X i - Y i‖) * 1 :=
              mul_le_mul hDiff (hX i_r) (norm_nonneg _)
                (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          _ = _ := mul_one _
      have ht2 : ‖PY * (X i_r - Y i_r)‖ ≤ ‖X i_r - Y i_r‖ := by
        calc ‖PY * (X i_r - Y i_r)‖ ≤ ‖PY‖ * ‖X i_r - Y i_r‖ := l2_opNorm_mul_le _ _
          _ ≤ 1 * ‖X i_r - Y i_r‖ :=
              mul_le_mul_of_nonneg_right hPY (norm_nonneg _)
          _ = ‖X i_r - Y i_r‖ := one_mul _
      have hfilt : (Finset.univ.filter fun i : Fin n => i.val < r + 1) =
          insert i_r (Finset.univ.filter fun i : Fin n => i.val < r) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hlt
          by_cases heq : i.val = r
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr (by omega)
        · rintro (rfl | hlt)
          · exact Nat.lt_succ_self r
          · exact Nat.lt_succ_of_lt hlt
      have hnotmem : i_r ∉ Finset.univ.filter (fun i : Fin n => i.val < r) := by simp [i_r]
      rw [hfilt, Finset.sum_insert hnotmem]
      change ‖PX * X i_r - PY * Y i_r‖ ≤ _
      calc ‖PX * X i_r - PY * Y i_r‖
          = ‖(PX - PY) * X i_r + PY * (X i_r - Y i_r)‖ := by rw [hsplit]
        _ ≤ ‖(PX - PY) * X i_r‖ + ‖PY * (X i_r - Y i_r)‖ := norm_add_le _ _
        _ ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r), ‖X i - Y i‖) +
              ‖X i_r - Y i_r‖ := add_le_add ht1 ht2
        _ = ‖X i_r - Y i_r‖ +
              ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r), ‖X i - Y i‖ := add_comm _ _

lemma prefBlockProd_spinLift_entry {n d_sim N_act : ℕ}
    (S' : Fin n → Finset (Fin N_act))
    (hDisj : Pairwise (fun i₁ i₂ : Fin n => Disjoint (S' i₁) (S' i₂)))
    (A : (i : Fin n) → Matrix (UniformWordOn d_sim N_act (S' i))
      (UniformWordOn d_sim N_act (S' i)) ℂ)
    (r : ℕ) (hr : r ≤ n) (y y' : UniformWord d_sim N_act) :
    prefBlockProd (fun i => spinLift (d := fun _ : Fin N_act => d_sim) (S' i) (A i)) r hr y y' =
      if (∀ (i : Fin n), r ≤ i.val → ∀ w : {w // w ∈ S' i}, y w.1 = y' w.1) ∧
         (∀ w : {w // w ∉ Finset.univ.biUnion S'}, y w.1 = y' w.1) then
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r),
          A i (restrictWord (d := fun _ : Fin N_act => d_sim) (S' i) y)
              (restrictWord (d := fun _ : Fin N_act => d_sim) (S' i) y')
      else 0 := by
  let S_sys' := Finset.univ.biUnion S'
  induction r generalizing y y' with
  | zero =>
    have hiff : ((∀ (i : Fin n), 0 ≤ i.val → ∀ w : {w // w ∈ S' i}, y w.1 = y' w.1) ∧
        (∀ w : {w // w ∉ S_sys'}, y w.1 = y' w.1)) ↔ y = y' := by
      constructor
      · rintro ⟨hon, hoff⟩
        funext w
        by_cases hw : w ∈ S_sys'
        · obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp hw
          exact hon i (Nat.zero_le _) ⟨w, hwi⟩
        · exact hoff ⟨w, hw⟩
      · rintro rfl; exact ⟨fun _ _ _ => rfl, fun _ => rfl⟩
    have hemp : (Finset.univ.filter fun i : Fin n => i.val < 0) = ∅ := by ext i; simp
    change (1 : UniformOp d_sim N_act) y y' = _
    by_cases hyy : y = y'
    · rw [ite_eq_left (hiff.mpr hyy), hemp, Finset.prod_empty, hyy, Matrix.one_apply_eq]
    · rw [ite_eq_right (fun h => hyy (hiff.mp h)), Matrix.one_apply_ne hyy]
  | succ r ih =>
    have hr' : r ≤ n := Nat.le_of_succ_le hr
    let i_r : Fin n := ⟨r, hr⟩
    -- Define the unique intermediate word `z₀`:
    let z₀ : UniformWord d_sim N_act := fun w =>
      if ∃ i : Fin n, i.val < r ∧ w ∈ S' i then y' w else y w
    have hz₀_lt : ∀ (i : Fin n), i.val < r → ∀ w ∈ S' i, z₀ w = y' w := by
      intro i hi w hw
      have hex : ∃ i' : Fin n, i'.val < r ∧ w ∈ S' i' := ⟨i, hi, hw⟩
      dsimp [z₀]; exact ite_eq_left hex
    have hz₀_ge : ∀ (i : Fin n), r ≤ i.val → ∀ w ∈ S' i, z₀ w = y w := by
      intro i hi w hw
      have hnot : ¬ ∃ i' : Fin n, i'.val < r ∧ w ∈ S' i' := by
        rintro ⟨i', hi', hw'⟩
        have hne : i' ≠ i := fun heq => by subst heq; omega
        exact Finset.disjoint_left.mp (hDisj hne) hw' hw
      dsimp [z₀]; exact ite_eq_right hnot
    have hz₀_off : ∀ w ∉ S_sys', z₀ w = y w := by
      intro w hw
      have hnot : ¬ ∃ i' : Fin n, i'.val < r ∧ w ∈ S' i' := by
        rintro ⟨i', _, hw'⟩
        exact hw (Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ i', hw'⟩)
      dsimp [z₀]; exact ite_eq_right hnot
    change ((prefBlockProd (fun i => spinLift (d := fun _ : Fin N_act => d_sim) (S' i) (A i)) r hr' *
        spinLift (d := fun _ : Fin N_act => d_sim) (S' i_r) (A i_r)) : UniformOp d_sim N_act) y y' = _
    rw [Matrix.mul_apply, Finset.sum_eq_single z₀]
    · rw [ih hr' y z₀]
      have hleft : (∀ (i : Fin n), r ≤ i.val → ∀ w : {w // w ∈ S' i}, y w.1 = z₀ w.1) ∧
          (∀ w : {w // w ∉ S_sys'}, y w.1 = z₀ w.1) :=
        ⟨fun i hi w => (hz₀_ge i hi w.1 w.2).symm, fun w => (hz₀_off w.1 w.2).symm⟩
      rw [ite_eq_left hleft]
      have hOut_iff :
          EqOutside (d := fun _ : Fin N_act => d_sim) (S' i_r) z₀ y' ↔
            (∀ (i : Fin n), r + 1 ≤ i.val → ∀ w : {w // w ∈ S' i}, y w.1 = y' w.1) ∧
            (∀ w : {w // w ∉ S_sys'}, y w.1 = y' w.1) := by
        constructor
        · intro hOut
          refine ⟨fun i hi w => ?_, fun w => ?_⟩
          · have hne : i ≠ i_r := fun heq => by
              have := congrArg Fin.val heq; dsimp [i_r] at this; omega
            have hnot_ir : w.1 ∉ S' i_r :=
              fun hm => Finset.disjoint_left.mp (hDisj hne) w.2 hm
            rw [← hz₀_ge i (by omega) w.1 w.2]
            exact hOut w.1 hnot_ir
          · have hnot_ir : w.1 ∉ S' i_r :=
              fun hm => w.2 (Finset.mem_biUnion.mpr ⟨i_r, Finset.mem_univ i_r, hm⟩)
            rw [← hz₀_off w.1 w.2]
            exact hOut w.1 hnot_ir
        · rintro ⟨hon, hoff⟩ w hw_not_ir
          by_cases hsys : w ∈ S_sys'
          · obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp hsys
            by_cases hlt : i.val < r
            · exact hz₀_lt i hlt w hwi
            · have hne_val : i.val ≠ r := fun heq => hw_not_ir ((Fin.ext heq : i = i_r) ▸ hwi)
              rw [hz₀_ge i (by omega) w hwi]
              exact hon i (by omega) ⟨w, hwi⟩
          · rw [hz₀_off w hsys]
            exact hoff ⟨w, hsys⟩
      by_cases hcond : (∀ (i : Fin n), r + 1 ≤ i.val → ∀ w : {w // w ∈ S' i}, y w.1 = y' w.1) ∧
          (∀ w : {w // w ∉ S_sys'}, y w.1 = y' w.1)
      · rw [spinLift_entry_of_eqOutside _ (hOut_iff.mpr hcond), ite_eq_left hcond]
        have hprod_eq :
            (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r),
              A i (restrictWord (S' i) y) (restrictWord (S' i) z₀)) =
            (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r),
              A i (restrictWord (S' i) y) (restrictWord (S' i) y')) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hlt : i.val < r := (Finset.mem_filter.mp hi).2
          have hrw : restrictWord (d := fun _ : Fin N_act => d_sim) (S' i) z₀ =
              restrictWord (S' i) y' :=
            funext fun w => hz₀_lt i hlt w.1 w.2
          rw [hrw]
        have hir_eq : restrictWord (d := fun _ : Fin N_act => d_sim) (S' i_r) z₀ =
            restrictWord (S' i_r) y :=
          funext fun w => hz₀_ge i_r le_rfl w.1 w.2
        rw [hprod_eq, hir_eq]
        have hfilt : (Finset.univ.filter fun i : Fin n => i.val < r + 1) =
            insert i_r (Finset.univ.filter fun i : Fin n => i.val < r) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hlt
            by_cases heq : i.val = r
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr (by omega)
          · rintro (rfl | hlt)
            · exact Nat.lt_succ_self r
            · exact Nat.lt_succ_of_lt hlt
        have hnotmem : i_r ∉ Finset.univ.filter (fun i : Fin n => i.val < r) := by simp [i_r]
        rw [hfilt, Finset.prod_insert hnotmem, mul_comm]
      · have hnotOut : ¬ EqOutside (d := fun _ : Fin N_act => d_sim) (S' i_r) z₀ y' :=
          fun h => hcond (hOut_iff.mp h)
        rw [spinLift_entry_of_not_eqOutside _ hnotOut, ite_eq_right hcond, mul_zero]
    · intro z _ hzne
      rw [ih hr' y z]
      by_cases h1 : (∀ (i : Fin n), r ≤ i.val → ∀ w : {w // w ∈ S' i}, y w.1 = z w.1) ∧
          (∀ w : {w // w ∉ S_sys'}, y w.1 = z w.1)
      · by_cases h2 : EqOutside (d := fun _ : Fin N_act => d_sim) (S' i_r) z y'
        · exfalso
          apply hzne
          funext w
          by_cases hsys : w ∈ S_sys'
          · obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp hsys
            by_cases hlt : i.val < r
            · rw [hz₀_lt i hlt w hwi]
              have hne : i ≠ i_r := fun heq => by
                have := congrArg Fin.val heq; dsimp [i_r] at this; omega
              have hnot_ir : w ∉ S' i_r :=
                fun hm => Finset.disjoint_left.mp (hDisj hne) hwi hm
              exact h2 w hnot_ir
            · rw [hz₀_ge i (by omega) w hwi]
              exact (h1.1 i (by omega) ⟨w, hwi⟩).symm
          · rw [hz₀_off w hsys]
            exact (h1.2 ⟨w, hsys⟩).symm
        · rw [spinLift_entry_of_not_eqOutside _ h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    · simp

/-- Tensor-product block matrix on `Fin N_act` assembled from contractive local matrices
`Bi : (i : Fin n) → Matrix (UniformWordOn d_sim N_act (S' i)) (Fin 2 × Fin (dA i)) ℂ` on
pairwise-disjoint supports `S' : Fin n → Finset (Fin N_act)`. -/
def blockTensorMatrix {n d_sim N_act : ℕ}
    (S' : Fin n → Finset (Fin N_act))
    (dA : Fin n → ℕ)
    (Bi : (i : Fin n) → Matrix (UniformWordOn d_sim N_act (S' i)) (Fin 2 × Fin (dA i)) ℂ) :
    Matrix (UniformWord d_sim N_act)
      ((UniformWord 2 n × ((i : Fin n) → Fin (dA i))) ×
        WordOff (fun _ : Fin N_act => d_sim) (Finset.univ.biUnion S')) ℂ :=
  let S_sys' := Finset.univ.biUnion S'
  Matrix.of fun y ⟨⟨x, α⟩, r_off⟩ =>
    if (splitSpinSites (fun _ : Fin N_act => d_sim) S_sys' y).2 = r_off then
      ∏ i : Fin n, Bi i (restrictWord (d := fun _ : Fin N_act => d_sim) (S' i) y) (x i, α i)
    else 0

/-- Factoring `blockTensorMatrix S' dA Bi` as `prefBlockProd (...) n le_rfl * E_emb` yields both
`‖blockTensorMatrix S' dA Bi‖ ≤ 1` and the `n`-fold telescoping bound
`‖blockTensorMatrix S' dA Vi' - blockTensorMatrix S' dA Bi‖ ≤ ∑ i : Fin n, ‖Vi' i - Bi i‖`. -/
theorem blockTensorMatrix_norm_and_diff {n d_sim N_act : ℕ}
    (S' : Fin n → Finset (Fin N_act))
    (hDisj : Pairwise (fun i₁ i₂ : Fin n => Disjoint (S' i₁) (S' i₂)))
    (dA : Fin n → ℕ)
    (hdA_card : ∀ i : Fin n,
      Fintype.card (Fin 2 × Fin (dA i)) ≤ Fintype.card (UniformWordOn d_sim N_act (S' i)))
    (Vi' Bi : (i : Fin n) → Matrix (UniformWordOn d_sim N_act (S' i)) (Fin 2 × Fin (dA i)) ℂ)
    (hVi_le : ∀ i : Fin n, ‖Vi' i‖ ≤ 1)
    (hBi_le : ∀ i : Fin n, ‖Bi i‖ ≤ 1) :
    ‖blockTensorMatrix S' dA Bi‖ ≤ 1 ∧
    ‖blockTensorMatrix S' dA Vi' - blockTensorMatrix S' dA Bi‖ ≤
      ∑ i : Fin n, ‖Vi' i - Bi i‖ := by
  let S_sys' := Finset.univ.biUnion S'
  let embCol : (i : Fin n) → (Fin 2 × Fin (dA i)) ↪ UniformWordOn d_sim N_act (S' i) := fun i =>
    { toFun := fun p =>
        (Fintype.equivFin (UniformWordOn d_sim N_act (S' i))).symm
          (Fin.castLE (hdA_card i) (Fintype.equivFin (Fin 2 × Fin (dA i)) p))
      inj' := fun p₁ p₂ h => by
        have h1 := (Fintype.equivFin (UniformWordOn d_sim N_act (S' i))).symm.injective h
        have h2 : Fintype.equivFin (Fin 2 × Fin (dA i)) p₁ =
            Fintype.equivFin (Fin 2 × Fin (dA i)) p₂ :=
          Fin.castLE_injective (hdA_card i) h1
        exact (Fintype.equivFin (Fin 2 × Fin (dA i))).injective h2 }
  let embWord : ((UniformWord 2 n × ((i : Fin n) → Fin (dA i))) ×
      WordOff (fun _ : Fin N_act => d_sim) S_sys') → UniformWord d_sim N_act :=
    fun ⟨⟨x, α⟩, r_off⟩ w =>
      if h : ∃ i : Fin n, w ∈ S' i then
        let i := Classical.choose h
        embCol i (x i, α i) ⟨w, Classical.choose_spec h⟩
      else
        have hw_off : w ∉ S_sys' := by
          intro hmem
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hmem
          exact h ⟨i, hi⟩
        r_off ⟨w, hw_off⟩
  have hemb_on : ∀ (x : UniformWord 2 n) (α : (i : Fin n) → Fin (dA i))
      (r_off : WordOff (fun _ : Fin N_act => d_sim) S_sys') (i : Fin n),
      restrictWord (d := fun _ : Fin N_act => d_sim) (S' i) (embWord ((x, α), r_off)) =
        embCol i (x i, α i) := by
    intro x α r_off i
    funext ⟨w, hw⟩
    dsimp [restrictWord, embWord]
    have hex : ∃ i' : Fin n, w ∈ S' i' := ⟨i, hw⟩
    simp only [hex, ↓reduceDIte]
    have hi_eq : Classical.choose hex = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hDisj hne) (Classical.choose_spec hex) hw
    have hgen : ∀ (i' : Fin n) (hi' : w ∈ S' i'), i' = i →
        embCol i' (x i', α i') ⟨w, hi'⟩ = embCol i (x i, α i) ⟨w, hw⟩ := by
      rintro i' hi' rfl; rfl
    exact hgen (Classical.choose hex) (Classical.choose_spec hex) hi_eq
  have hemb_off : ∀ (x : UniformWord 2 n) (α : (i : Fin n) → Fin (dA i))
      (r_off : WordOff (fun _ : Fin N_act => d_sim) S_sys'),
      (splitSpinSites (fun _ : Fin N_act => d_sim) S_sys' (embWord ((x, α), r_off))).2 = r_off := by
    intro x α r_off
    funext ⟨w, hw⟩
    change embWord ((x, α), r_off) w = r_off ⟨w, hw⟩
    dsimp [embWord]
    have hnot : ¬ ∃ i : Fin n, w ∈ S' i := by
      rintro ⟨i, hi⟩
      exact hw (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
    simp only [hnot, ↓reduceDIte]
  have hemb_inj : Function.Injective embWord := by
    rintro ⟨⟨x₁, α₁⟩, r₁⟩ ⟨⟨x₂, α₂⟩, r₂⟩ heq
    have hr : r₁ = r₂ := by
      rw [← hemb_off x₁ α₁ r₁, ← hemb_off x₂ α₂ r₂, heq]
    have hxa : ∀ i : Fin n, (x₁ i, α₁ i) = (x₂ i, α₂ i) := by
      intro i
      apply (embCol i).injective
      rw [← hemb_on x₁ α₁ r₁ i, ← hemb_on x₂ α₂ r₂ i, heq]
    exact Prod.ext
      (Prod.ext (funext fun i => (Prod.mk.inj (hxa i)).1)
                (funext fun i => (Prod.mk.inj (hxa i)).2))
      hr
  let E_emb : Matrix (UniformWord d_sim N_act)
      ((UniformWord 2 n × ((i : Fin n) → Fin (dA i))) ×
        WordOff (fun _ : Fin N_act => d_sim) S_sys') ℂ :=
    Matrix.of fun y p => if y = embWord p then 1 else 0
  have hE_iso : IsIsometryMatrix E_emb := by
    unfold IsIsometryMatrix
    ext p₁ p₂
    simp only [E_emb, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (embWord p₁)]
    · by_cases hp : p₁ = p₂
      · subst hp; simp
      · have hne : embWord p₁ ≠ embWord p₂ := fun h => hp (hemb_inj h)
        simp [hp, hne]
    · intro y _ hy; simp [hy]
    · simp
  have hE_le : ‖E_emb‖ ≤ 1 := l2_opNorm_isometry_le_one hE_iso
  let liftPad : ((i : Fin n) →
      Matrix (UniformWordOn d_sim N_act (S' i)) (Fin 2 × Fin (dA i)) ℂ) →
      Fin n → UniformOp d_sim N_act :=
    fun M i => spinLift (d := fun _ : Fin N_act => d_sim) (S' i) (padCols (embCol i) (M i))
  have hFactor : ∀ M : (i : Fin n) →
      Matrix (UniformWordOn d_sim N_act (S' i)) (Fin 2 × Fin (dA i)) ℂ,
      prefBlockProd (liftPad M) n le_rfl * E_emb = blockTensorMatrix S' dA M := by
    intro M
    ext y ⟨⟨x, α⟩, r_off⟩
    simp only [Matrix.mul_apply, E_emb, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (embWord ((x, α), r_off))]
    · simp only [↓reduceIte, blockTensorMatrix, Matrix.of_apply]
      rw [prefBlockProd_spinLift_entry S' hDisj (fun i => padCols (embCol i) (M i)) n le_rfl]
      have hiff_off :
          ((∀ (i : Fin n), n ≤ i.val →
              ∀ w : {w // w ∈ S' i}, y w.1 = embWord ((x, α), r_off) w.1) ∧
            (∀ w : {w // w ∉ S_sys'}, y w.1 = embWord ((x, α), r_off) w.1)) ↔
          (splitSpinSites (fun _ : Fin N_act => d_sim) S_sys' y).2 = r_off := by
        constructor
        · rintro ⟨_, hoff⟩
          rw [← hemb_off x α r_off]
          exact funext fun w => hoff w
        · intro hr
          refine ⟨fun i hi _ => absurd i.isLt (Nat.not_lt.mpr hi), fun w => ?_⟩
          have h1 := congrFun (hr.trans (hemb_off x α r_off).symm) w
          exact h1
      have hfilt : (Finset.univ.filter fun i : Fin n => i.val < n) = Finset.univ := by
        ext i; simp
      by_cases hr : (splitSpinSites (fun _ : Fin N_act => d_sim) S_sys' y).2 = r_off
      · rw [ite_eq_left (hiff_off.mpr hr), ite_eq_left hr, hfilt]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hemb_on x α r_off i, padCols_apply_emb]
      · rw [ite_eq_right (fun h => hr (hiff_off.mp h)), ite_eq_right hr]
    · intro y' _ hne; simp [hne]
    · simp
  have hLP_Vi : ∀ i : Fin n, ‖liftPad Vi' i‖ ≤ 1 := fun i =>
    le_trans (l2_opNorm_spinLift_le _ _) (le_trans (l2_opNorm_padCols_le _ _) (hVi_le i))
  have hLP_Bi : ∀ i : Fin n, ‖liftPad Bi i‖ ≤ 1 := fun i =>
    le_trans (l2_opNorm_spinLift_le _ _) (le_trans (l2_opNorm_padCols_le _ _) (hBi_le i))
  have hLP_diff : ∀ i : Fin n, ‖liftPad Vi' i - liftPad Bi i‖ ≤ ‖Vi' i - Bi i‖ := by
    intro i
    have hsub_lift : liftPad Vi' i - liftPad Bi i =
        spinLift (d := fun _ : Fin N_act => d_sim) (S' i)
          (padCols (embCol i) (Vi' i - Bi i)) := by
      dsimp [liftPad]
      rw [padCols_sub]
      ext y₁ y₂
      by_cases h : EqOutside (d := fun _ : Fin N_act => d_sim) (S' i) y₁ y₂
      · simp [spinLift_entry_of_eqOutside _ h]
      · simp [spinLift_entry_of_not_eqOutside _ h]
    rw [hsub_lift]
    exact le_trans (l2_opNorm_spinLift_le _ _) (l2_opNorm_padCols_le _ _)
  obtain ⟨hPB_norm, hP_diff⟩ :=
    prefBlockProd_norm_and_diff (liftPad Vi') (liftPad Bi) hLP_Vi hLP_Bi n le_rfl
  have hfilt : (Finset.univ.filter fun i : Fin n => i.val < n) = Finset.univ := by
    ext i; simp
  rw [hfilt] at hP_diff
  rw [← hFactor Vi', ← hFactor Bi]
  refine ⟨?_, ?_⟩
  · calc ‖prefBlockProd (liftPad Bi) n le_rfl * E_emb‖
        ≤ ‖prefBlockProd (liftPad Bi) n le_rfl‖ * ‖E_emb‖ := l2_opNorm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul hPB_norm hE_le (norm_nonneg _) (by norm_num)
      _ = 1 := mul_one 1
  · have hsub_mul : prefBlockProd (liftPad Vi') n le_rfl * E_emb -
        prefBlockProd (liftPad Bi) n le_rfl * E_emb =
        (prefBlockProd (liftPad Vi') n le_rfl - prefBlockProd (liftPad Bi) n le_rfl) * E_emb := by
      rw [Matrix.sub_mul]
    rw [hsub_mul]
    calc ‖(prefBlockProd (liftPad Vi') n le_rfl - prefBlockProd (liftPad Bi) n le_rfl) * E_emb‖
        ≤ ‖prefBlockProd (liftPad Vi') n le_rfl - prefBlockProd (liftPad Bi) n le_rfl‖ *
            ‖E_emb‖ := l2_opNorm_mul_le _ _
      _ ≤ (∑ i : Fin n, ‖liftPad Vi' i - liftPad Bi i‖) * 1 :=
          mul_le_mul hP_diff hE_le (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      _ = ∑ i : Fin n, ‖liftPad Vi' i - liftPad Bi i‖ := mul_one _
      _ ≤ ∑ i : Fin n, ‖Vi' i - Bi i‖ := Finset.sum_le_sum fun i _ => hLP_diff i


/-! ### Section 5b: Canonical Active-Register Quantization Net `DiluterNetType` -/

/-- Net slice at fixed active-register cardinality `N_act`. -/
abbrev DiluterNetAt (n d_sim a k_hat M_max G_V G_H N_act : ℕ) : Type :=
  (Fin n → Fin a → Option (Fin N_act)) ×
  (Fin n → Fin (d_sim ^ a + 1)) ×
  (Fin n → (Fin (d_sim ^ a) × Fin (d_sim ^ a)) → (Fin (2 * G_V + 1) × Fin (2 * G_V + 1))) ×
  (Fin M_max → Fin k_hat → Option (Fin N_act)) ×
  (Fin M_max → (Fin (d_sim ^ k_hat) × Fin (d_sim ^ k_hat)) →
    (Fin (2 * G_H + 1) × Fin (2 * G_H + 1)))

/-- Complete discrete quantization net for `(a, D, g)`-localized `k_sim`-local `[r, M_max, J_max]`
diluters on `n` system qubits (independent of simulator size `m` and ancilla dimension `d_anc`). -/
instance (priority := 2000) instFintypeDiluterNetAt (n d_sim a k_hat M_max G_V G_H N_act : ℕ) :
    Fintype (DiluterNetAt n d_sim a k_hat M_max G_V G_H N_act) :=
  inferInstanceAs (Fintype (
    (Fin n → Fin a → Option (Fin N_act)) ×
    (Fin n → Fin (d_sim ^ a + 1)) ×
    (Fin n → (Fin (d_sim ^ a) × Fin (d_sim ^ a)) → (Fin (2 * G_V + 1) × Fin (2 * G_V + 1))) ×
    (Fin M_max → Fin k_hat → Option (Fin N_act)) ×
    (Fin M_max → (Fin (d_sim ^ k_hat) × Fin (d_sim ^ k_hat)) →
      (Fin (2 * G_H + 1) × Fin (2 * G_H + 1)))))

abbrev DiluterNetType (n k_sim d_sim a D g M_max G_V G_H : ℕ) : Type :=
  Σ s : Fin (a * n + (k_sim * g ^ D) * M_max + 1),
    DiluterNetAt n d_sim a (k_sim * g ^ D) M_max G_V G_H s.val

/-- Upper bound on the cardinality of `DiluterNetType`. -/
lemma card_diluterNetType_le (n k_sim d_sim a D g M_max G_V G_H : ℕ) :
    let k_hat := k_sim * g ^ D
    let N_wire := a * n + k_hat * M_max
    Fintype.card (DiluterNetType n k_sim d_sim a D g M_max G_V G_H) ≤
      (N_wire + 1) *
        ((N_wire + 1) ^ (a * n) *
          (d_sim ^ a + 1) ^ n *
          (2 * G_V + 1) ^ (2 * (d_sim ^ a * d_sim ^ a) * n) *
          (N_wire + 1) ^ (k_hat * M_max) *
          (2 * G_H + 1) ^ (2 * (d_sim ^ k_hat * d_sim ^ k_hat) * M_max)) := by
  intro k_hat N_wire
  let Bound : ℕ :=
    (N_wire + 1) ^ (a * n) *
      (d_sim ^ a + 1) ^ n *
      (2 * G_V + 1) ^ (2 * (d_sim ^ a * d_sim ^ a) * n) *
      (N_wire + 1) ^ (k_hat * M_max) *
      (2 * G_H + 1) ^ (2 * (d_sim ^ k_hat * d_sim ^ k_hat) * M_max)
  change Fintype.card (Σ s : Fin (N_wire + 1),
      DiluterNetAt n d_sim a k_hat M_max G_V G_H s.val) ≤ (N_wire + 1) * Bound
  rw [Fintype.card_sigma]
  have hslice : ∀ s : Fin (N_wire + 1),
      Fintype.card (DiluterNetAt n d_sim a k_hat M_max G_V G_H s.val) ≤ Bound := by
    intro s
    have hs_le : s.val + 1 ≤ N_wire + 1 := by have := s.isLt; omega
    dsimp [DiluterNetAt]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    have hc1 : ((s.val + 1) ^ a) ^ n ≤ (N_wire + 1) ^ (a * n) := by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_left hs_le (a * n)
    have hc3 : (((2 * G_V + 1) * (2 * G_V + 1)) ^ (d_sim ^ a * d_sim ^ a)) ^ n =
        (2 * G_V + 1) ^ (2 * (d_sim ^ a * d_sim ^ a) * n) := by
      rw [← sq (2 * G_V + 1), ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.mul_assoc]
    have hc4 : ((s.val + 1) ^ k_hat) ^ M_max ≤ (N_wire + 1) ^ (k_hat * M_max) := by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_left hs_le (k_hat * M_max)
    have hc5 : (((2 * G_H + 1) * (2 * G_H + 1)) ^ (d_sim ^ k_hat * d_sim ^ k_hat)) ^ M_max =
        (2 * G_H + 1) ^ (2 * (d_sim ^ k_hat * d_sim ^ k_hat) * M_max) := by
      rw [← sq (2 * G_H + 1), ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.mul_assoc]
    rw [hc3, hc5]
    dsimp [Bound]
    have hm12 : ((s.val + 1) ^ a) ^ n *
        ((d_sim ^ a + 1) ^ n *
          ((2 * G_V + 1) ^ (2 * (d_sim ^ a * d_sim ^ a) * n) *
            (((s.val + 1) ^ k_hat) ^ M_max *
              (2 * G_H + 1) ^ (2 * (d_sim ^ k_hat * d_sim ^ k_hat) * M_max)))) =
        (((s.val + 1) ^ a) ^ n *
          (d_sim ^ a + 1) ^ n *
          (2 * G_V + 1) ^ (2 * (d_sim ^ a * d_sim ^ a) * n) *
          ((s.val + 1) ^ k_hat) ^ M_max *
          (2 * G_H + 1) ^ (2 * (d_sim ^ k_hat * d_sim ^ k_hat) * M_max)) := by ring
    rw [hm12]
    exact Nat.mul_le_mul_right _
      (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc1))
        hc4)
  calc (∑ s : Fin (N_wire + 1), Fintype.card (DiluterNetAt n d_sim a k_hat M_max G_V G_H s.val))
      ≤ ∑ _s : Fin (N_wire + 1), Bound := Finset.sum_le_sum fun s _ => hslice s
    _ = (N_wire + 1) * Bound := by simp

/-- Sample index type `(α_sys, r_off)` associated with a net point `pt`. -/
abbrev NetSampleIdx {n k_sim d_sim a D g M_max G_V G_H : ℕ}
    (pt : DiluterNetType n k_sim d_sim a D g M_max G_V G_H) : Type :=
  (((i : Fin n) → Fin ((pt.2.2.1 i).val)) ×
    WordOff (fun _ : Fin pt.1.val => d_sim)
      (Finset.univ.biUnion fun i : Fin n => decodeFinset (pt.2.1 i)))

/-- Well-formedness of a net point `pt`: disjoint decoded block supports and valid column counts. -/
def IsWellFormedNetPt {n k_sim a D g M_max G_V G_H : ℕ} (d_sim : ℕ)
    (pt : DiluterNetType n k_sim d_sim a D g M_max G_V G_H) : Prop :=
  let N_act := pt.1.val
  let S' : Fin n → Finset (Fin N_act) := fun i => decodeFinset (pt.2.1 i)
  let dA : Fin n → ℕ := fun i => (pt.2.2.1 i).val
  Pairwise (fun i₁ i₂ : Fin n => Disjoint (S' i₁) (S' i₂)) ∧
  ∀ i : Fin n,
    Fintype.card (Fin 2 × Fin (dA i)) ≤ Fintype.card (UniformWordOn d_sim N_act (S' i))

lemma nonempty_uniformWord_of_le {d N : ℕ} (hd : 2 ≤ d) : Nonempty (UniformWord d N) :=
  ⟨fun _ => ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hd⟩⟩

lemma sum_sample_word_reindex {A B X : Type*} [Fintype A] [Fintype B] [Fintype X]
    (f : (X × A) × B → ℝ) :
    (∑ p : A × B, ∑ x : X, f ((x, p.1), p.2)) = ∑ q : (X × A) × B, f q := by
  let e : (A × B) × X ≃ (X × A) × B :=
    { toFun := fun ⟨⟨a, b⟩, x⟩ => ⟨⟨x, a⟩, b⟩
      invFun := fun ⟨⟨x, a⟩, b⟩ => ⟨⟨a, b⟩, x⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  calc (∑ p : A × B, ∑ x : X, f ((x, p.1), p.2))
      = ∑ px : (A × B) × X, f (e px) :=
          (Fintype.sum_prod_type (fun px : (A × B) × X => f (e px))).symm
    _ = ∑ q : (X × A) × B, f q := Equiv.sum_comp e f

lemma sum_netSampleIdx_eq {n k_sim d_sim a D g M_max G_V G_H : ℕ}
    (pt : DiluterNetType n k_sim d_sim a D g M_max G_V G_H)
    (f : NetSampleIdx pt → ℝ) :
    (∑ α_sys : (i : Fin n) → Fin ((pt.2.2.1 i).val),
      ∑ r_off : WordOff (fun _ : Fin pt.1.val => d_sim)
        (Finset.univ.biUnion fun i : Fin n => decodeFinset (pt.2.1 i)),
        f (α_sys, r_off)) =
    ∑ p : NetSampleIdx pt, f p :=
  (Fintype.sum_prod_type f).symm

lemma card_uniformWordOn_le_pow {d_sim N k : ℕ} (hd : 1 ≤ d_sim)
    (S : Finset (Fin N)) (hS : S.card ≤ k) :
    Fintype.card (UniformWordOn d_sim N S) ≤ d_sim ^ k := by
  have h1 : Fintype.card (UniformWordOn d_sim N S) = d_sim ^ S.card := by
    simp [UniformWordOn, WordOn]
  rw [h1]
  exact Nat.pow_le_pow_right hd hS

/-- Decoded active-register Hamiltonian `H_act_net` associated with a net point `pt`. -/
def netHamiltonian {n k_sim d_sim a D g M_max G_V G_H : ℕ}
    (hd : 2 ≤ d_sim) (J_max : ℝ)
    (pt : DiluterNetType n k_sim d_sim a D g M_max G_V G_H) :
    UniformOp d_sim pt.1.val :=
  let N_act := pt.1.val
  let k_hat := k_sim * g ^ D
  let Y_tup := pt.2.2.2.2.1
  let H_grid := pt.2.2.2.2.2
  let hd1 : 1 ≤ d_sim := le_trans (by decide : 1 ≤ 2) hd
  let Y' : Fin M_max → Finset (Fin N_act) := fun t => decodeFinset (Y_tup t)
  let hY_t : ∀ t : Fin M_max, Fintype.card (UniformWordOn d_sim N_act (Y' t)) ≤ d_sim ^ k_hat :=
    fun t => card_uniformWordOn_le_pow hd1 (Y' t) (decodeFinset_card_le (Y_tup t))
  ∑ t : Fin M_max,
    spinLift (d := fun _ : Fin N_act => d_sim) (Y' t)
      (decodeHermMat G_H J_max (d_sim ^ k_hat)
        (UniformWordOn d_sim N_act (Y' t)) (hY_t t) (H_grid t))

lemma netHamiltonian_isHermitian {n k_sim d_sim a D g M_max G_V G_H : ℕ}
    (hd : 2 ≤ d_sim) (J_max : ℝ)
    (pt : DiluterNetType n k_sim d_sim a D g M_max G_V G_H) :
    (netHamiltonian hd J_max pt).IsHermitian := by
  change (netHamiltonian hd J_max pt)ᴴ = netHamiltonian hd J_max pt
  unfold netHamiltonian
  dsimp only
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [spinLift_adjoint, (decodeHermMat_isHermitian _ _ _ _ _ _).eq]

/-- Canonical unit ground-state eigenvector of `netHamiltonian hd J_max pt`. -/
def netGroundVec {n k_sim d_sim a D g M_max G_V G_H : ℕ}
    (hd : 2 ≤ d_sim) (J_max : ℝ)
    (pt : DiluterNetType n k_sim d_sim a D g M_max G_V G_H) :
    UniformWord d_sim pt.1.val → ℂ :=
  Classical.choose
    (@exists_groundEnergy_eigenvector _ _ _ (nonempty_uniformWord_of_le hd) _
      (netHamiltonian_isHermitian hd J_max pt)).2

lemma netGroundVec_spec {n k_sim d_sim a D g M_max G_V G_H : ℕ}
    (hd : 2 ≤ d_sim) (J_max : ℝ)
    (pt : DiluterNetType n k_sim d_sim a D g M_max G_V G_H) :
    (netHamiltonian hd J_max pt -
      (groundEnergy (netHamiltonian hd J_max pt) : ℂ) •
        (1 : UniformOp d_sim pt.1.val)).PosSemidef ∧
    (star (netGroundVec hd J_max pt) ⬝ᵥ netGroundVec hd J_max pt).re = 1 ∧
    (netHamiltonian hd J_max pt) *ᵥ (netGroundVec hd J_max pt) =
      (groundEnergy (netHamiltonian hd J_max pt) : ℂ) • (netGroundVec hd J_max pt) := by
  have hex := @exists_groundEnergy_eigenvector _ _ _ (nonempty_uniformWord_of_le hd) _
    (netHamiltonian_isHermitian hd J_max pt)
  exact ⟨hex.1, Classical.choose_spec hex.2⟩

/-- Decoded block-tensor contraction matrix `W_net` associated with a well-formed net point `pt`. -/
def netBlockMatrix {n k_sim d_sim a D g M_max G_V G_H : ℕ}
    (hd : 2 ≤ d_sim)
    (pt : DiluterNetType n k_sim d_sim a D g M_max G_V G_H)
    (hwf : IsWellFormedNetPt d_sim pt) :
    Matrix (UniformWord d_sim pt.1.val)
      ((UniformWord 2 n × ((i : Fin n) → Fin ((pt.2.2.1 i).val))) ×
        WordOff (fun _ : Fin pt.1.val => d_sim)
          (Finset.univ.biUnion fun i : Fin n => decodeFinset (pt.2.1 i))) ℂ :=
  let N_act := pt.1.val
  let S' : Fin n → Finset (Fin N_act) := fun i => decodeFinset (pt.2.1 i)
  let dA : Fin n → ℕ := fun i => (pt.2.2.1 i).val
  let V_grid := pt.2.2.2.1
  let hd1 : 1 ≤ d_sim := le_trans (by decide : 1 ≤ 2) hd
  let hR_i : ∀ i : Fin n, Fintype.card (UniformWordOn d_sim N_act (S' i)) ≤ d_sim ^ a :=
    fun i => card_uniformWordOn_le_pow hd1 (S' i) (decodeFinset_card_le (pt.2.1 i))
  let hC_i : ∀ i : Fin n, Fintype.card (Fin 2 × Fin (dA i)) ≤ d_sim ^ a :=
    fun i => le_trans (hwf.2 i) (hR_i i)
  let Bi : (i : Fin n) → Matrix (UniformWordOn d_sim N_act (S' i)) (Fin 2 × Fin (dA i)) ℂ :=
    fun i => scaleToContractive
      (decodeMat G_V 1 (d_sim ^ a)
        (UniformWordOn d_sim N_act (S' i)) (Fin 2 × Fin (dA i))
        (hR_i i) (hC_i i) (V_grid i))
  blockTensorMatrix S' dA Bi

lemma netBlockMatrix_norm_le_one {n k_sim d_sim a D g M_max G_V G_H : ℕ}
    (hd : 2 ≤ d_sim)
    (pt : DiluterNetType n k_sim d_sim a D g M_max G_V G_H)
    (hwf : IsWellFormedNetPt d_sim pt) :
    ‖netBlockMatrix hd pt hwf‖ ≤ 1 := by
  let N_act := pt.1.val
  let S' : Fin n → Finset (Fin N_act) := fun i => decodeFinset (pt.2.1 i)
  let dA : Fin n → ℕ := fun i => (pt.2.2.1 i).val
  let V_grid := pt.2.2.2.1
  let hd1 : 1 ≤ d_sim := le_trans (by decide : 1 ≤ 2) hd
  let hR_i : ∀ i : Fin n, Fintype.card (UniformWordOn d_sim N_act (S' i)) ≤ d_sim ^ a :=
    fun i => card_uniformWordOn_le_pow hd1 (S' i) (decodeFinset_card_le (pt.2.1 i))
  let hC_i : ∀ i : Fin n, Fintype.card (Fin 2 × Fin (dA i)) ≤ d_sim ^ a :=
    fun i => le_trans (hwf.2 i) (hR_i i)
  let Bi : (i : Fin n) → Matrix (UniformWordOn d_sim N_act (S' i)) (Fin 2 × Fin (dA i)) ℂ :=
    fun i => scaleToContractive
      (decodeMat G_V 1 (d_sim ^ a)
        (UniformWordOn d_sim N_act (S' i)) (Fin 2 × Fin (dA i))
        (hR_i i) (hC_i i) (V_grid i))
  have hBi : ∀ i : Fin n, ‖Bi i‖ ≤ 1 := fun _ => scaleToContractive_norm_le_one _
  exact (blockTensorMatrix_norm_and_diff S' hwf.1 dA hwf.2 Bi Bi hBi hBi).1

open Classical in
/-- Decoded family of `n`-qubit vectors `{ψ_{pt, p}}_{p : NetSampleIdx pt}` determined solely by the
net point `pt` and interaction-strength scale `J_max`. -/
def netDecodedVec {n k_sim d_sim a D g M_max G_V G_H : ℕ} (hd : 2 ≤ d_sim) (J_max : ℝ)
    (pt : DiluterNetType n k_sim d_sim a D g M_max G_V G_H) :
    NetSampleIdx pt → UniformWord 2 n → ℂ :=
  if hwf : IsWellFormedNetPt d_sim pt then
    fun p x => (((netBlockMatrix hd pt hwf)ᴴ *ᵥ netGroundVec hd J_max pt) ((x, p.1), p.2))
  else
    fun _ _ => 0

/-- Every net point's decoded family `{netDecodedVec hd J_max pt p}` has total squared `L²` norm
at most `1`. -/
theorem netDecodedSum_le_one {n k_sim d_sim a D g M_max G_V G_H : ℕ}
    (hd : 2 ≤ d_sim) (J_max : ℝ)
    (pt : DiluterNetType n k_sim d_sim a D g M_max G_V G_H) :
    (∑ p : NetSampleIdx pt, ∑ x : UniformWord 2 n, ‖netDecodedVec hd J_max pt p x‖ ^ 2) ≤ 1 := by
  by_cases hwf : IsWellFormedNetPt d_sim pt
  · let N_act := pt.1.val
    let S' : Fin n → Finset (Fin N_act) := fun i => decodeFinset (pt.2.1 i)
    let dA : Fin n → ℕ := fun i => (pt.2.2.1 i).val
    let ϕ_act := netGroundVec hd J_max pt
    have hϕ_unit : (star ϕ_act ⬝ᵥ ϕ_act).re = 1 := (netGroundVec_spec hd J_max pt).2.1
    have hϕ_normSq : (∑ y : UniformWord d_sim N_act, ‖ϕ_act y‖ ^ 2) = 1 := by
      have h := Kitaev.overlap_self ϕ_act
      unfold Kitaev.overlap Kitaev.vectorNormSq at h
      simpa only [Complex.ofReal_re] using (congrArg Complex.re h).symm.trans hϕ_unit
    let W_net := netBlockMatrix hd pt hwf
    have hW_le : ‖W_netᴴ‖ ≤ 1 := by
      rw [l2_opNorm_conjTranspose]
      exact netBlockMatrix_norm_le_one hd pt hwf
    have hval : ∀ (p : NetSampleIdx pt) (x : UniformWord 2 n),
        netDecodedVec hd J_max pt p x = (W_netᴴ *ᵥ ϕ_act) ((x, p.1), p.2) := by
      intro p x
      unfold netDecodedVec
      simp only [hwf, ↓reduceDIte]
      rfl
    simp_rw [hval]
    have hsum_reindex :
        (∑ p : NetSampleIdx pt, ∑ x : UniformWord 2 n,
          ‖(W_netᴴ *ᵥ ϕ_act) ((x, p.1), p.2)‖ ^ 2) =
        ∑ q : ((UniformWord 2 n × ((i : Fin n) → Fin (dA i))) ×
          WordOff (fun _ : Fin N_act => d_sim) (Finset.univ.biUnion S')),
          ‖(W_netᴴ *ᵥ ϕ_act) q‖ ^ 2 :=
      sum_sample_word_reindex (fun q => ‖(W_netᴴ *ᵥ ϕ_act) q‖ ^ 2)
    rw [hsum_reindex]
    calc (∑ q, ‖(W_netᴴ *ᵥ ϕ_act) q‖ ^ 2)
        ≤ ‖W_netᴴ‖ ^ 2 * ∑ y : UniformWord d_sim N_act, ‖ϕ_act y‖ ^ 2 :=
          l2_opNorm_mulVec_sq_le W_netᴴ ϕ_act
      _ = ‖W_netᴴ‖ ^ 2 := by rw [hϕ_normSq, mul_one]
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hW_le 2
      _ = 1 := one_pow 2
  · have hval : ∀ (p : NetSampleIdx pt) (x : UniformWord 2 n),
        netDecodedVec hd J_max pt p x = 0 := by
      intro p x
      unfold netDecodedVec
      simp only [hwf, ↓reduceDIte]
    simp [hval]

/-- Active-register quantization & decoding theorem: every `(a, D, g)`-localized `k_sim`-local
`[r, M_max, J_max]`-diluter incoherently gap-simulating `(H, |g_vec⟩⟨g_vec|, γ)` at unfaithfulness
`δ'` and energy spread `w_sim` lands on a net point `pt : DiluterNetType ...` whose decoded vector
family `{netDecodedVec hd J_max pt p}` has large overlap with `g_vec`. -/
theorem exists_net_point_of_simulates
    {n k_sim d_sim a D g M_max G_V G_H m d_anc : ℕ}
    (_hk : 1 ≤ k_sim) (hd : 2 ≤ d_sim) (_ha : 1 ≤ a) (hg : 1 ≤ g)
    (hGV : 1 ≤ G_V) (hGH : 1 ≤ G_H) (_hd_anc : 1 ≤ d_anc)
    {J_max γ δ' w_sim : ℝ} (hJ_pos : 0 < J_max)
    {H : UniformOp 2 n} {g_vec : UniformWord 2 n → ℂ}
    (hg_unit : (star g_vec ⬝ᵥ g_vec).re = 1)
    {Hsim : LocalHamiltonian d_sim m k_sim}
    (hM_le : Hsim.numTerms ≤ M_max)
    (hStrength : Hsim.HasStrengthBound J_max)
    {V_L : Matrix (UniformWord d_sim m) (UniformWord 2 n × Fin d_anc) ℂ}
    (hLoc : IsLocalizedEncoding a D g V_L)
    (hSim : IncoherentGapSimulates H (Matrix.vecMulVec g_vec (star g_vec)) γ
      Hsim.matrix V_L δ' w_sim) :
    let κ := (M_max : ℝ) * (2 * ((d_sim ^ (k_sim * g ^ D) : ℕ) : ℝ) * J_max / (G_H : ℝ))
    let ε_V := 4 * ((d_sim ^ a : ℕ) : ℝ) / (G_V : ℝ)
    ∃ pt : DiluterNetType n k_sim d_sim a D g M_max G_V G_H,
      1 - δ' - 2 * Real.sqrt (2 * κ / γ) - (n : ℝ) * ε_V ≤
        Real.sqrt (∑ p : NetSampleIdx pt, ‖star g_vec ⬝ᵥ netDecodedVec hd J_max pt p‖ ^ 2) := by
  intro κ ε_V
  let k_hat := k_sim * g ^ D
  let N_wire := a * n + k_hat * M_max
  let P_proj := Matrix.vecMulVec g_vec (star g_vec)
  have hP_proj : IsHermitianProjector P_proj := isHermitianProjector_vecMulVec hg_unit
  obtain ⟨V_block, U, hBlock, hCirc, rfl⟩ := hLoc
  obtain ⟨hU_left, hU_right⟩ := isUnitary_of_isDepthBoundedCircuit hCirc
  have hU_le : ‖U‖ ≤ 1 := l2_opNorm_isometry_le_one hU_left
  have hUH_le : ‖Uᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact hU_le
  obtain ⟨S, dA, d_free, Vi, V_free, eAnc, hDisjS, hCardS, hVi_iso, hVfree_iso, hVblock_eq⟩ :=
    hBlock
  obtain ⟨_, _, hVL_iso, Psim, hQuasiSim, hUnfaith⟩ := hSim
  have hγ_pos : 0 < γ := hQuasiSim.2.1
  -- Step 1: Enumerate `Hsim.supports` into `Fin M_max` lightcone terms on `Fin m`:
  let eSupp := Hsim.supports.equivFin
  let z_off_m : (Z : Finset (Fin m)) → WordOff (fun _ : Fin m => d_sim) Z :=
    fun _ _ => ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hd⟩
  have hTermLC : ∀ t : Fin M_max,
      ∃ (Yt : Finset (Fin m))
        (At : Matrix (UniformWordOn d_sim m Yt) (UniformWordOn d_sim m Yt) ℂ),
        Yt.card ≤ k_hat ∧
        At.IsHermitian ∧
        ‖At‖ ≤ J_max ∧
        spinLift (d := fun _ : Fin m => d_sim) Yt At =
          if ht : t.val < Hsim.supports.card then
            let Xt := (eSupp.symm ⟨t.val, ht⟩).1
            Uᴴ * spinLift (d := fun _ : Fin m => d_sim) Xt (Hsim.term Xt) * U
          else 0 := by
    intro t
    by_cases ht : t.val < Hsim.supports.card
    · let Xt := (eSupp.symm ⟨t.val, ht⟩).1
      have hXt_mem : Xt ∈ Hsim.supports := (eSupp.symm ⟨t.val, ht⟩).2
      let Opt := Uᴴ * spinLift (d := fun _ : Fin m => d_sim) Xt (Hsim.term Xt) * U
      obtain ⟨Yt, hYt_card, hYt_supp⟩ :=
        circuit_lightcone hg hCirc (⟨Hsim.term Xt, rfl⟩ : SupportedOn Xt _)
      have hYt_le : Yt.card ≤ k_hat :=
        le_trans hYt_card (Nat.mul_le_mul_right (g ^ D) (Hsim.card_support_le Xt hXt_mem))
      let At := spinExtract Yt (z_off_m Yt) Opt
      have hOpt_H : Opt.IsHermitian := by
        change Optᴴ = Opt
        dsimp [Opt]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          spinLift_adjoint, (Hsim.hermitian_term Xt hXt_mem).eq, Matrix.mul_assoc]
      have hAt_H : At.IsHermitian := by
        change Atᴴ = At
        dsimp [At]
        rw [← spinExtract_adjoint, hOpt_H.eq]
      have hOpt_le : ‖Opt‖ ≤ J_max := by
        have h1 : ‖spinLift (d := fun _ : Fin m => d_sim) Xt (Hsim.term Xt)‖ ≤ J_max :=
          le_trans (l2_opNorm_spinLift_le _ _) (hStrength Xt hXt_mem)
        have h2 : ‖Uᴴ * spinLift (d := fun _ : Fin m => d_sim) Xt (Hsim.term Xt)‖ ≤ J_max := by
          calc ‖Uᴴ * spinLift (d := fun _ : Fin m => d_sim) Xt (Hsim.term Xt)‖
              ≤ ‖Uᴴ‖ * ‖spinLift (d := fun _ : Fin m => d_sim) Xt (Hsim.term Xt)‖ :=
                l2_opNorm_mul_le _ _
            _ ≤ 1 * J_max := mul_le_mul hUH_le h1 (norm_nonneg _) (by norm_num)
            _ = J_max := one_mul _
        calc ‖Opt‖ ≤ ‖Uᴴ * spinLift (d := fun _ : Fin m => d_sim) Xt (Hsim.term Xt)‖ * ‖U‖ :=
              l2_opNorm_mul_le _ _
          _ ≤ J_max * 1 := mul_le_mul h2 hU_le (norm_nonneg _) (le_of_lt hJ_pos)
          _ = J_max := mul_one _
      have hAt_le : ‖At‖ ≤ J_max := le_trans (l2_opNorm_spinExtract_le _ _ _) hOpt_le
      refine ⟨Yt, At, hYt_le, hAt_H, hAt_le, ?_⟩
      simp only [ht, ↓reduceDIte]
      exact hYt_supp.spinLift_extract (z_off_m Yt)
    · refine ⟨∅, 0, Nat.zero_le _, Matrix.isHermitian_zero, ?_, ?_⟩
      · rw [norm_zero]; exact le_of_lt hJ_pos
      · simp only [ht, ↓reduceDIte, spinLift_zero]
  let Y_m : Fin M_max → Finset (Fin m) := fun t => Classical.choose (hTermLC t)
  let A_m : (t : Fin M_max) → Matrix (UniformWordOn d_sim m (Y_m t))
      (UniformWordOn d_sim m (Y_m t)) ℂ :=
    fun t => Classical.choose (Classical.choose_spec (hTermLC t))
  have hYA_spec : ∀ t : Fin M_max,
      (Y_m t).card ≤ k_hat ∧
      (A_m t).IsHermitian ∧
      ‖A_m t‖ ≤ J_max ∧
      spinLift (d := fun _ : Fin m => d_sim) (Y_m t) (A_m t) =
        if ht : t.val < Hsim.supports.card then
          let Xt := (eSupp.symm ⟨t.val, ht⟩).1
          Uᴴ * spinLift (d := fun _ : Fin m => d_sim) Xt (Hsim.term Xt) * U
        else 0 :=
    fun t => Classical.choose_spec (Classical.choose_spec (hTermLC t))
  have hHsim_conj : Uᴴ * Hsim.matrix * U =
      ∑ t : Fin M_max, spinLift (d := fun _ : Fin m => d_sim) (Y_m t) (A_m t) := by
    have hsum_eq : (∑ t : Fin M_max, spinLift (d := fun _ : Fin m => d_sim) (Y_m t) (A_m t)) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin M_max => t.val < Hsim.supports.card),
          spinLift (d := fun _ : Fin m => d_sim) (Y_m t) (A_m t) := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro t _ ht_not
      have hnot : ¬ t.val < Hsim.supports.card := fun h =>
        ht_not (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)
      rw [(hYA_spec t).2.2.2]
      simp only [hnot, ↓reduceDIte]
    rw [hsum_eq]
    unfold LocalHamiltonian.matrix
    rw [Finset.mul_sum, Finset.sum_mul]
    -- Bijection between `filter (·.val < Hsim.supports.card)` and `Hsim.supports`:
    have hcard_le : Hsim.supports.card ≤ M_max := hM_le
    let embT : {X // X ∈ Hsim.supports} ↪ Fin M_max :=
      ⟨fun X => Fin.castLE hcard_le (eSupp X), fun X₁ X₂ h =>
        eSupp.injective (Fin.castLE_injective hcard_le h)⟩
    have hfilt_eq : Finset.univ.filter (fun t : Fin M_max => t.val < Hsim.supports.card) =
        Hsim.supports.attach.map embT := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach]
      constructor
      · intro hlt
        refine ⟨eSupp.symm ⟨t.val, hlt⟩, ?_⟩
        ext
        change (eSupp (eSupp.symm ⟨t.val, hlt⟩)).val = t.val
        rw [Equiv.apply_symm_apply]
      · rintro ⟨X, rfl⟩
        exact (eSupp X).isLt
    rw [hfilt_eq, Finset.sum_map, ← Finset.sum_attach Hsim.supports]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [(hYA_spec (embT X)).2.2.2]
    have hlt : (embT X).val < Hsim.supports.card := (eSupp X).isLt
    simp only [hlt, ↓reduceDIte]
    have hfin : (⟨(embT X).val, hlt⟩ : Fin Hsim.supports.card) = eSupp X := Fin.ext rfl
    rw [hfin, Equiv.symm_apply_apply]
  -- Step 2: Active wire set `Active ⊆ Fin m` and bijection `Active ≃ Fin N_act`:
  let S_sys := Finset.univ.biUnion S
  let Active : Finset (Fin m) := S_sys ∪ Finset.univ.biUnion Y_m
  have hAct_card : Active.card ≤ N_wire := by
    have h1 : S_sys.card ≤ a * n := by
      calc S_sys.card
          ≤ ∑ i : Fin n, (S i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin n, a := Finset.sum_le_sum fun i _ => hCardS i
        _ = n * a := by simp
        _ = a * n := Nat.mul_comm n a
    have h2 : (Finset.univ.biUnion Y_m).card ≤ k_hat * M_max := by
      calc (Finset.univ.biUnion Y_m).card
          ≤ ∑ t : Fin M_max, (Y_m t).card := Finset.card_biUnion_le
        _ ≤ ∑ _t : Fin M_max, k_hat := Finset.sum_le_sum fun t _ => (hYA_spec t).1
        _ = M_max * k_hat := by simp
        _ = k_hat * M_max := Nat.mul_comm M_max k_hat
    calc Active.card
        ≤ S_sys.card + (Finset.univ.biUnion Y_m).card := Finset.card_union_le _ _
      _ ≤ a * n + k_hat * M_max := Nat.add_le_add h1 h2
  let N_act := Active.card
  let eAct : {w // w ∈ Active} ≃ Fin N_act := Active.equivFin
  let mapToAct : Finset (Fin m) → Finset (Fin N_act) := fun Z =>
    (Active.attach.filter fun w => w.1 ∈ Z).map eAct.toEmbedding
  have hmap_mem : ∀ (Z : Finset (Fin m)) (hZ : Z ⊆ Active) (idx : Fin N_act),
      idx ∈ mapToAct Z ↔ (eAct.symm idx).1 ∈ Z := by
    intro Z _ idx
    simp only [mapToAct, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨w, hwZ, rfl⟩
      rw [eAct.symm_apply_apply]
      exact hwZ
    · intro hmem
      exact ⟨eAct.symm idx, hmem, eAct.apply_symm_apply idx⟩
  have hmap_card : ∀ (Z : Finset (Fin m)) (hZ : Z ⊆ Active), (mapToAct Z).card = Z.card := by
    intro Z hZ
    dsimp [mapToAct]
    rw [Finset.card_map]
    have himg : ((Active.attach.filter fun w => w.1 ∈ Z).map ⟨Subtype.val, Subtype.val_injective⟩) =
        Z := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists]
      exact ⟨fun ⟨_, hxA, hxZ, heq⟩ => heq ▸ hxZ, fun hxZ => ⟨x, hZ hxZ, hxZ, rfl⟩⟩
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, himg]

  -- Step 3: Build the discrete net point `pt : DiluterNetType ...`:
  have hS_sub : ∀ i : Fin n, S i ⊆ Active := fun i w hw =>
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hw⟩)
  have hY_sub : ∀ t : Fin M_max, Y_m t ⊆ Active := fun t w hw =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hw⟩)
  have hS_act_card : ∀ i : Fin n, (mapToAct (S i)).card ≤ a := fun i => by
    rw [hmap_card (S i) (hS_sub i)]; exact hCardS i
  have hY_act_card : ∀ t : Fin M_max, (mapToAct (Y_m t)).card ≤ k_hat := fun t => by
    rw [hmap_card (Y_m t) (hY_sub t)]; exact (hYA_spec t).1
  let S_tup : Fin n → Fin a → Option (Fin N_act) :=
    fun i => Classical.choose (exists_decodeFinset_eq (mapToAct (S i)) (hS_act_card i))
  have hS_tup_eq : ∀ i : Fin n, decodeFinset (S_tup i) = mapToAct (S i) :=
    fun i => Classical.choose_spec (exists_decodeFinset_eq (mapToAct (S i)) (hS_act_card i))
  let Y_tup : Fin M_max → Fin k_hat → Option (Fin N_act) :=
    fun t => Classical.choose (exists_decodeFinset_eq (mapToAct (Y_m t)) (hY_act_card t))
  have hY_tup_eq : ∀ t : Fin M_max, decodeFinset (Y_tup t) = mapToAct (Y_m t) :=
    fun t => Classical.choose_spec (exists_decodeFinset_eq (mapToAct (Y_m t)) (hY_act_card t))
  let S' : Fin n → Finset (Fin N_act) := fun i => decodeFinset (S_tup i)
  let Y' : Fin M_max → Finset (Fin N_act) := fun t => decodeFinset (Y_tup t)
  have hDisjS' : Pairwise (fun i₁ i₂ : Fin n => Disjoint (S' i₁) (S' i₂)) := by
    intro i₁ i₂ hne
    dsimp [S']
    rw [hS_tup_eq i₁, hS_tup_eq i₂]
    refine Finset.disjoint_left.mpr fun idx h1 h2 => ?_
    exact Finset.disjoint_left.mp (hDisjS hne)
      ((hmap_mem (S i₁) (hS_sub i₁) idx).mp h1)
      ((hmap_mem (S i₂) (hS_sub i₂) idx).mp h2)
  let eWordS : ∀ i : Fin n, UniformWordOn d_sim N_act (S' i) ≃ UniformWordOn d_sim m (S i) :=
    fun i =>
      { toFun := fun u w =>
          u ⟨eAct ⟨w.1, hS_sub i w.2⟩, by
            dsimp [S']; rw [hS_tup_eq i, hmap_mem (S i) (hS_sub i), eAct.symm_apply_apply]
            exact w.2⟩
        invFun := fun v idx =>
          v ⟨(eAct.symm idx.1).1, by
            have hm : idx.1 ∈ mapToAct (S i) := by rw [← hS_tup_eq i]; exact idx.2
            exact (hmap_mem (S i) (hS_sub i) idx.1).mp hm⟩
        left_inv := fun u => by
          funext ⟨idx, _⟩
          exact congrArg u (Subtype.ext (eAct.apply_symm_apply idx))
        right_inv := fun v => by
          funext ⟨w, hw⟩
          apply congrArg v
          have h := eAct.symm_apply_apply ⟨w, hS_sub i hw⟩
          apply Subtype.ext
          dsimp
          rw [h] }
  let Vi' : (i : Fin n) → Matrix (UniformWordOn d_sim N_act (S' i)) (Fin 2 × Fin (dA i)) ℂ :=
    fun i => Matrix.of fun u p => Vi i (eWordS i u) p
  have hVi'_iso : ∀ i : Fin n, IsIsometryMatrix (Vi' i) := by
    intro i
    unfold IsIsometryMatrix
    ext p₁ p₂
    simp only [Vi', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [← Equiv.sum_comp (eWordS i).symm]
    simp only [Equiv.apply_symm_apply]
    exact congrFun (congrFun (hVi_iso i) p₁) p₂
  have hdA_card : ∀ i : Fin n,
      Fintype.card (Fin 2 × Fin (dA i)) ≤ Fintype.card (UniformWordOn d_sim N_act (S' i)) :=
    fun i => card_le_of_isIsometryMatrix (hVi'_iso i)
  have hd1 : 1 ≤ d_sim := by omega
  have hR_i : ∀ i : Fin n, Fintype.card (UniformWordOn d_sim N_act (S' i)) ≤ d_sim ^ a :=
    fun i => card_uniformWordOn_le_pow hd1 (S' i) (decodeFinset_card_le (S_tup i))
  have hC_i : ∀ i : Fin n, Fintype.card (Fin 2 × Fin (dA i)) ≤ d_sim ^ a :=
    fun i => le_trans (hdA_card i) (hR_i i)
  have hdA_lt : ∀ i : Fin n, dA i < d_sim ^ a + 1 := by
    intro i
    have h1 := hC_i i
    simp only [Fintype.card_prod, Fintype.card_fin] at h1
    omega
  let dA_tup : Fin n → Fin (d_sim ^ a + 1) := fun i => ⟨dA i, hdA_lt i⟩
  have hVi'_le : ∀ i : Fin n, ‖Vi' i‖ ≤ 1 := fun i => l2_opNorm_isometry_le_one (hVi'_iso i)
  have hV_approx : ∀ i : Fin n,
      ∃ grid : (Fin (d_sim ^ a) × Fin (d_sim ^ a)) → (Fin (2 * G_V + 1) × Fin (2 * G_V + 1)),
        ‖Vi' i - decodeMat G_V 1 (d_sim ^ a)
          (UniformWordOn d_sim N_act (S' i)) (Fin 2 × Fin (dA i))
          (hR_i i) (hC_i i) grid‖ ≤ 2 * ((d_sim ^ a : ℕ) : ℝ) * 1 / (G_V : ℝ) :=
    fun i => exists_decodeMat_approx hGV (by norm_num) (hR_i i) (hC_i i) (Vi' i) (hVi'_le i)
  let V_grid : Fin n → (Fin (d_sim ^ a) × Fin (d_sim ^ a)) →
      (Fin (2 * G_V + 1) × Fin (2 * G_V + 1)) :=
    fun i => Classical.choose (hV_approx i)
  let eWordY : ∀ t : Fin M_max, UniformWordOn d_sim N_act (Y' t) ≃ UniformWordOn d_sim m (Y_m t) :=
    fun t =>
      { toFun := fun u w =>
          u ⟨eAct ⟨w.1, hY_sub t w.2⟩, by
            dsimp [Y']; rw [hY_tup_eq t, hmap_mem (Y_m t) (hY_sub t), eAct.symm_apply_apply]
            exact w.2⟩
        invFun := fun v idx =>
          v ⟨(eAct.symm idx.1).1, by
            have hm : idx.1 ∈ mapToAct (Y_m t) := by rw [← hY_tup_eq t]; exact idx.2
            exact (hmap_mem (Y_m t) (hY_sub t) idx.1).mp hm⟩
        left_inv := fun u => by
          funext ⟨idx, _⟩
          exact congrArg u (Subtype.ext (eAct.apply_symm_apply idx))
        right_inv := fun v => by
          funext ⟨w, hw⟩
          apply congrArg v
          have h := eAct.symm_apply_apply ⟨w, hY_sub t hw⟩
          apply Subtype.ext
          dsimp
          rw [h] }
  let A'_true : (t : Fin M_max) →
      Matrix (UniformWordOn d_sim N_act (Y' t)) (UniformWordOn d_sim N_act (Y' t)) ℂ :=
    fun t => Matrix.reindex (eWordY t).symm (eWordY t).symm (A_m t)
  have hA'_H : ∀ t : Fin M_max, (A'_true t).IsHermitian := by
    intro t
    ext u₁ u₂
    have hH := (hYA_spec t).2.1
    simpa [A'_true, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply] using
      congrFun (congrFun hH.eq (eWordY t u₁)) (eWordY t u₂)
  have hA'_le : ∀ t : Fin M_max, ‖A'_true t‖ ≤ J_max := fun t =>
    le_trans (l2_opNorm_reindex_le _ _) (hYA_spec t).2.2.1
  have hY_t : ∀ t : Fin M_max, Fintype.card (UniformWordOn d_sim N_act (Y' t)) ≤ d_sim ^ k_hat :=
    fun t => card_uniformWordOn_le_pow hd1 (Y' t) (decodeFinset_card_le (Y_tup t))
  have hH_approx : ∀ t : Fin M_max,
      ∃ grid : (Fin (d_sim ^ k_hat) × Fin (d_sim ^ k_hat)) →
        (Fin (2 * G_H + 1) × Fin (2 * G_H + 1)),
        ‖A'_true t - decodeHermMat G_H J_max (d_sim ^ k_hat)
          (UniformWordOn d_sim N_act (Y' t)) (hY_t t) grid‖ ≤
          2 * ((d_sim ^ k_hat : ℕ) : ℝ) * J_max / (G_H : ℝ) :=
    fun t => exists_decodeHermMat_approx hGH hJ_pos (hY_t t) (A'_true t) (hA'_H t) (hA'_le t)
  let H_grid : Fin M_max → (Fin (d_sim ^ k_hat) × Fin (d_sim ^ k_hat)) →
      (Fin (2 * G_H + 1) × Fin (2 * G_H + 1)) :=
    fun t => Classical.choose (hH_approx t)
  let pt : DiluterNetType n k_sim d_sim a D g M_max G_V G_H :=
    ⟨⟨N_act, Nat.lt_succ_of_le hAct_card⟩, (S_tup, dA_tup, V_grid, Y_tup, H_grid)⟩
  have hwf_pt : IsWellFormedNetPt d_sim pt := ⟨hDisjS', hdA_card⟩
  refine ⟨pt, ?_⟩
  -- Step 4: Active-register operator correspondence `Hsim' = spinLift Active (reindex ... H_act)`:
  let H_act : UniformOp d_sim N_act :=
    ∑ t : Fin M_max, spinLift (d := fun _ : Fin N_act => d_sim) (Y' t) (A'_true t)
  let A'_net : (t : Fin M_max) →
      Matrix (UniformWordOn d_sim N_act (Y' t)) (UniformWordOn d_sim N_act (Y' t)) ℂ :=
    fun t => decodeHermMat G_H J_max (d_sim ^ k_hat)
      (UniformWordOn d_sim N_act (Y' t)) (hY_t t) (H_grid t)
  let H_act_net : UniformOp d_sim N_act := netHamiltonian hd J_max pt
  have hH_act_diff : ‖H_act - H_act_net‖ ≤ κ := by
    have hsub_sum : H_act - H_act_net =
        ∑ t : Fin M_max,
          spinLift (d := fun _ : Fin N_act => d_sim) (Y' t) (A'_true t - A'_net t) := by
      change H_act - (∑ t : Fin M_max,
          spinLift (d := fun _ : Fin N_act => d_sim) (Y' t) (A'_net t)) = _
      dsimp only [H_act]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      ext y₁ y₂
      by_cases h : EqOutside (d := fun _ : Fin N_act => d_sim) (Y' t) y₁ y₂
      · simp [spinLift_entry_of_eqOutside _ h]
      · simp [spinLift_entry_of_not_eqOutside _ h]
    rw [hsub_sum]
    calc ‖∑ t : Fin M_max,
            spinLift (d := fun _ : Fin N_act => d_sim) (Y' t) (A'_true t - A'_net t)‖
        ≤ ∑ t : Fin M_max,
            ‖spinLift (d := fun _ : Fin N_act => d_sim) (Y' t) (A'_true t - A'_net t)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ t : Fin M_max, ‖A'_true t - A'_net t‖ :=
          Finset.sum_le_sum fun t _ => l2_opNorm_spinLift_le _ _
      _ ≤ ∑ _t : Fin M_max, (2 * ((d_sim ^ k_hat : ℕ) : ℝ) * J_max / (G_H : ℝ)) :=
          Finset.sum_le_sum fun t _ => Classical.choose_spec (hH_approx t)
      _ = κ := by simp [κ, k_hat]
  -- Equivalence `wordActEquiv : UniformWord d_sim N_act ≃ WordOn (fun _ : Fin m => d_sim) Active`:
  let wordActEquiv : UniformWord d_sim N_act ≃ WordOn (fun _ : Fin m => d_sim) Active :=
    { toFun := fun u w => u (eAct w)
      invFun := fun v idx => v (eAct.symm idx)
      left_inv := fun u => funext fun idx => congrArg u (eAct.apply_symm_apply idx)
      right_inv := fun v => funext fun w => congrArg v (eAct.symm_apply_apply w) }
  have hLiftTerm : ∀ (t : Fin M_max) (B : Matrix (UniformWordOn d_sim N_act (Y' t))
      (UniformWordOn d_sim N_act (Y' t)) ℂ),
      spinLift (d := fun _ : Fin m => d_sim) Active
        (Matrix.reindex wordActEquiv wordActEquiv
          (spinLift (d := fun _ : Fin N_act => d_sim) (Y' t) B)) =
      spinLift (d := fun _ : Fin m => d_sim) (Y_m t)
        (Matrix.reindex (eWordY t) (eWordY t) B) := by
    intro t B
    ext y₁ y₂
    have hOut_iff :
        EqOutside (d := fun _ : Fin m => d_sim) Active y₁ y₂ ∧
          EqOutside (d := fun _ : Fin N_act => d_sim) (Y' t)
            (wordActEquiv.symm (restrictWord Active y₁))
            (wordActEquiv.symm (restrictWord Active y₂)) ↔
        EqOutside (d := fun _ : Fin m => d_sim) (Y_m t) y₁ y₂ := by
      constructor
      · rintro ⟨hOutA, hOutY'⟩ w hw_notY
        by_cases hwA : w ∈ Active
        · have hnotY' : eAct ⟨w, hwA⟩ ∉ Y' t := by
            intro hm
            dsimp [Y'] at hm
            rw [hY_tup_eq t, hmap_mem (Y_m t) (hY_sub t)] at hm
            rw [eAct.symm_apply_apply] at hm
            exact hw_notY hm
          have h1 := hOutY' (eAct ⟨w, hwA⟩) hnotY'
          dsimp [wordActEquiv, restrictWord] at h1
          rw [eAct.symm_apply_apply] at h1
          exact h1
        · exact hOutA w hwA
      · intro hOutY
        refine ⟨fun w hw_notA => hOutY w (fun hm => hw_notA (hY_sub t hm)), ?_⟩
        intro idx hnotY'
        have hnotYm : (eAct.symm idx).1 ∉ Y_m t := by
          intro hm
          apply hnotY'
          dsimp [Y']
          rw [hY_tup_eq t, hmap_mem (Y_m t) (hY_sub t)]
          exact hm
        exact hOutY (eAct.symm idx).1 hnotYm
    by_cases hOutA : EqOutside (d := fun _ : Fin m => d_sim) Active y₁ y₂
    · rw [spinLift_entry_of_eqOutside _ hOutA]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      by_cases hOutY' : EqOutside (d := fun _ : Fin N_act => d_sim) (Y' t)
          (wordActEquiv.symm (restrictWord Active y₁))
          (wordActEquiv.symm (restrictWord Active y₂))
      · have hOutYm : EqOutside (d := fun _ : Fin m => d_sim) (Y_m t) y₁ y₂ :=
          hOut_iff.mp ⟨hOutA, hOutY'⟩
        rw [spinLift_entry_of_eqOutside _ hOutY', spinLift_entry_of_eqOutside _ hOutYm]
        rfl
      · have hnotYm : ¬ EqOutside (d := fun _ : Fin m => d_sim) (Y_m t) y₁ y₂ :=
          fun h => hOutY' (hOut_iff.mpr h).2
        rw [spinLift_entry_of_not_eqOutside _ hOutY', spinLift_entry_of_not_eqOutside _ hnotYm]
    · have hnotYm : ¬ EqOutside (d := fun _ : Fin m => d_sim) (Y_m t) y₁ y₂ :=
        fun h => hOutA (hOut_iff.mpr h).1
      rw [spinLift_entry_of_not_eqOutside _ hOutA, spinLift_entry_of_not_eqOutside _ hnotYm]
  have hHsim_lift : Uᴴ * Hsim.matrix * U =
      spinLift (d := fun _ : Fin m => d_sim) Active
        (Matrix.reindex wordActEquiv wordActEquiv H_act) := by
    rw [hHsim_conj]
    ext y₁ y₂
    rw [Matrix.sum_apply]
    by_cases hOutA : EqOutside (d := fun _ : Fin m => d_sim) Active y₁ y₂
    · rw [spinLift_entry_of_eqOutside _ hOutA]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, H_act, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hterm := congrFun (congrFun (hLiftTerm t (A'_true t)) y₁) y₂
      rw [spinLift_entry_of_eqOutside _ hOutA] at hterm
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at hterm
      rw [hterm]
      congr 2
      ext w₁ w₂
      simp [A'_true, Matrix.reindex_apply, Matrix.submatrix_apply]
    · rw [spinLift_entry_of_not_eqOutside _ hOutA]
      refine Finset.sum_eq_zero fun t _ => ?_
      have hnotY : ¬ EqOutside (d := fun _ : Fin m => d_sim) (Y_m t) y₁ y₂ :=
        fun h => hOutA (fun w hw => h w (fun hm => hw (hY_sub t hm)))
      exact spinLift_entry_of_not_eqOutside _ hnotY
  -- Step 5: Rayleigh energy bound for the canonical ground state `ϕ_act` of `H_act_net`:
  let ϕ_act : UniformWord d_sim N_act → ℂ := netGroundVec hd J_max pt
  obtain ⟨hH_net_psd, hϕ_act_unit, hϕ_act_eig⟩ := netGroundVec_spec hd J_max pt
  let E_net := groundEnergy H_act_net
  let Eg := groundEnergy Hsim.matrix
  -- Show `E_net ≤ Eg + κ` using the true ground state `ψ₀` of `Hsim.matrix`:
  have hE_net_le : E_net ≤ Eg + κ := by
    obtain ⟨_, ψ₀, hψ₀_unit, hψ₀_eig⟩ :=
      @exists_groundEnergy_eigenvector _ _ _ (nonempty_uniformWord_of_le hd) _ hQuasiSim.1
    let ψ₀' : UniformWord d_sim m → ℂ := Uᴴ *ᵥ ψ₀
    have hψ₀'_normSq : (∑ y : UniformWord d_sim m, ‖ψ₀' y‖ ^ 2) = 1 := by
      have h1 : star ψ₀' ⬝ᵥ ψ₀' = star ψ₀ ⬝ᵥ ψ₀ := by
        dsimp [ψ₀']
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
          ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU_right, Matrix.one_mulVec]
      have h2 := Kitaev.overlap_self ψ₀'
      unfold Kitaev.overlap Kitaev.vectorNormSq at h2
      have hre : (star ψ₀' ⬝ᵥ ψ₀').re = 1 := by rw [h1]; exact hψ₀_unit
      simpa only [Complex.ofReal_re] using (congrArg Complex.re h2).symm.trans hre
    have hψ₀'_eig : (Uᴴ * Hsim.matrix * U) *ᵥ ψ₀' = (Eg : ℂ) • ψ₀' := by
      dsimp [ψ₀']
      have hmul : (Uᴴ * Hsim.matrix * U) * Uᴴ = Uᴴ * Hsim.matrix := by
        calc (Uᴴ * Hsim.matrix * U) * Uᴴ
            = (Uᴴ * Hsim.matrix) * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
          _ = Uᴴ * Hsim.matrix := by rw [hU_right, Matrix.mul_one]
      rw [Matrix.mulVec_mulVec, hmul, ← Matrix.mulVec_mulVec, hψ₀_eig, Matrix.mulVec_smul]; rfl
    let H_full_net : UniformOp d_sim m :=
      spinLift (d := fun _ : Fin m => d_sim) Active
        (Matrix.reindex wordActEquiv wordActEquiv H_act_net)
    have hFull_PSD : (H_full_net - (E_net : ℂ) • (1 : UniformOp d_sim m)).PosSemidef := by
      have h1 : H_full_net - (E_net : ℂ) • (1 : UniformOp d_sim m) =
          spinLift (d := fun _ : Fin m => d_sim) Active
            (Matrix.reindex wordActEquiv wordActEquiv
              (H_act_net - (E_net : ℂ) • (1 : UniformOp d_sim N_act))) := by
        dsimp [H_full_net]
        ext y₁ y₂
        by_cases h : EqOutside (d := fun _ : Fin m => d_sim) Active y₁ y₂
        · rw [Matrix.sub_apply, spinLift_entry_of_eqOutside _ h, spinLift_entry_of_eqOutside _ h]
          by_cases hy : y₁ = y₂
          · subst hy
            simp [Matrix.submatrix_apply]
          · have hne_r : restrictWord Active y₁ ≠ restrictWord Active y₂ := by
              intro heq
              apply hy
              funext w
              by_cases hw : w ∈ Active
              · exact congrFun heq ⟨w, hw⟩
              · exact h w hw
            have hne_w : wordActEquiv.symm (restrictWord Active y₁) ≠
                wordActEquiv.symm (restrictWord Active y₂) :=
              fun heq => hne_r (wordActEquiv.symm.injective heq)
            simp [Matrix.submatrix_apply, hy, hne_w]
        · have hne : y₁ ≠ y₂ := fun heq => h (by subst heq; intro _ _; rfl)
          rw [Matrix.sub_apply, spinLift_entry_of_not_eqOutside _ h,
            spinLift_entry_of_not_eqOutside _ h]
          simp [hne]
      rw [h1]
      exact spinLift_posSemidef Active (posSemidef_reindex _ hH_net_psd)
    have hFull_diff : ‖Uᴴ * Hsim.matrix * U - H_full_net‖ ≤ κ := by
      have hsub : Uᴴ * Hsim.matrix * U - H_full_net =
          spinLift (d := fun _ : Fin m => d_sim) Active
            (Matrix.reindex wordActEquiv wordActEquiv (H_act - H_act_net)) := by
        rw [hHsim_lift]
        dsimp [H_full_net]
        ext y₁ y₂
        by_cases h : EqOutside (d := fun _ : Fin m => d_sim) Active y₁ y₂
        · simp [spinLift_entry_of_eqOutside _ h, Matrix.submatrix_apply]
        · simp [spinLift_entry_of_not_eqOutside _ h]
      rw [hsub]
      exact le_trans (l2_opNorm_spinLift_le _ _)
        (le_trans (l2_opNorm_reindex_le _ _) hH_act_diff)
    have hnn := (Complex.nonneg_iff.mp (hFull_PSD.dotProduct_mulVec_nonneg ψ₀')).1
    have hsplit_ψ : star ψ₀' ⬝ᵥ ((H_full_net - (E_net : ℂ) • (1 : UniformOp d_sim m)) *ᵥ ψ₀') =
        ((Eg - E_net : ℝ) : ℂ) -
          star ψ₀' ⬝ᵥ ((Uᴴ * Hsim.matrix * U - H_full_net) *ᵥ ψ₀') := by
      have h1 : (H_full_net - (E_net : ℂ) • (1 : UniformOp d_sim m)) *ᵥ ψ₀' =
          (Uᴴ * Hsim.matrix * U) *ᵥ ψ₀' - ((E_net : ℂ) • ψ₀') -
            (Uᴴ * Hsim.matrix * U - H_full_net) *ᵥ ψ₀' := by
        funext y
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.sub_apply, Pi.smul_apply]
        ring
      have hdot1 : star ψ₀' ⬝ᵥ ψ₀' = 1 := by
        have h := Kitaev.overlap_self ψ₀'
        unfold Kitaev.overlap Kitaev.vectorNormSq at h
        rwa [hψ₀'_normSq, Complex.ofReal_one] at h
      rw [h1, hψ₀'_eig, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
        hdot1, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      push_cast; ring
    have hre := congrArg Complex.re hsplit_ψ
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    have herr : ‖star ψ₀' ⬝ᵥ ((Uᴴ * Hsim.matrix * U - H_full_net) *ᵥ ψ₀')‖ ≤ κ := by
      have hcs := norm_dotProduct_mulVec_le (Uᴴ * Hsim.matrix * U - H_full_net) ψ₀' ψ₀'
      rw [hψ₀'_normSq, Real.sqrt_one, mul_one, mul_one] at hcs
      exact le_trans hcs hFull_diff
    have hre_ge : -κ ≤ (star ψ₀' ⬝ᵥ ((Uᴴ * Hsim.matrix * U - H_full_net) *ᵥ ψ₀')).re := by
      have habs := Complex.abs_re_le_norm
        (star ψ₀' ⬝ᵥ ((Uᴴ * Hsim.matrix * U - H_full_net) *ᵥ ψ₀'))
      linarith [(abs_le.mp habs).1, herr]
    linarith
  -- Embed `ϕ_act` into `Fin m` as `ϕ_full` and apply `U` to get `ϕ_sim`:
  let z₀_act : WordOff (fun _ : Fin m => d_sim) Active := z_off_m Active
  let embedActWord : UniformWord d_sim N_act → UniformWord d_sim m := fun u =>
    (splitSpinSites (fun _ : Fin m => d_sim) Active).symm (wordActEquiv u, z₀_act)
  have hembAct_inj : Function.Injective embedActWord := fun u₁ u₂ h =>
    wordActEquiv.injective (Prod.mk.inj ((splitSpinSites _ Active).symm.injective h)).1
  let ϕ_full : UniformWord d_sim m → ℂ := fun y =>
    if (splitSpinSites (fun _ : Fin m => d_sim) Active y).2 = z₀_act then
      ϕ_act (wordActEquiv.symm (splitSpinSites (fun _ : Fin m => d_sim) Active y).1)
    else 0
  have hϕ_act_normSq : (∑ u : UniformWord d_sim N_act, ‖ϕ_act u‖ ^ 2) = 1 := by
    have h := Kitaev.overlap_self ϕ_act
    unfold Kitaev.overlap Kitaev.vectorNormSq at h
    simpa only [Complex.ofReal_re] using (congrArg Complex.re h).symm.trans hϕ_act_unit
  have hϕ_full_normSq : (∑ y : UniformWord d_sim m, ‖ϕ_full y‖ ^ 2) = 1 := by
    rw [← Equiv.sum_comp (splitSpinSites (fun _ : Fin m => d_sim) Active).symm,
      Fintype.sum_prod_type]
    have hs : ∀ v : WordOn (fun _ : Fin m => d_sim) Active,
        (∑ z : WordOff (fun _ : Fin m => d_sim) Active,
          ‖ϕ_full ((splitSpinSites (fun _ : Fin m => d_sim) Active).symm (v, z))‖ ^ 2) =
        ‖ϕ_act (wordActEquiv.symm v)‖ ^ 2 := by
      intro v
      rw [Finset.sum_eq_single z₀_act]
      · simp [ϕ_full]
      · intro z _ hne; simp [ϕ_full, hne]
      · intro hz; exact False.elim (hz (Finset.mem_univ _))
    simp_rw [hs]
    rw [← Equiv.sum_comp wordActEquiv]
    simpa only [Equiv.symm_apply_apply] using hϕ_act_normSq
  let ϕ_sim : UniformWord d_sim m → ℂ := U *ᵥ ϕ_full
  have hϕ_sim_unit : (star ϕ_sim ⬝ᵥ ϕ_sim).re = 1 := by
    have h1 : star ϕ_sim ⬝ᵥ ϕ_sim = star ϕ_full ⬝ᵥ ϕ_full := by
      dsimp [ϕ_sim]
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU_left,
        Matrix.one_mulVec]
    rw [h1]
    have h2 := Kitaev.overlap_self ϕ_full
    unfold Kitaev.overlap Kitaev.vectorNormSq at h2
    rw [h2, hϕ_full_normSq, Complex.ofReal_one, Complex.one_re]
  have hϕ_sim_energy :
      (star ϕ_sim ⬝ᵥ
        ((Hsim.matrix - (Eg : ℂ) • (1 : UniformOp d_sim m)) *ᵥ ϕ_sim)).re ≤ 2 * κ := by
    have hquad_eq :
        star ϕ_sim ⬝ᵥ ((Hsim.matrix - (Eg : ℂ) • (1 : UniformOp d_sim m)) *ᵥ ϕ_sim) =
        star ϕ_act ⬝ᵥ ((H_act - (Eg : ℂ) • (1 : UniformOp d_sim N_act)) *ᵥ ϕ_act) := by
      have h1 : star ϕ_sim ⬝ᵥ ((Hsim.matrix - (Eg : ℂ) • (1 : UniformOp d_sim m)) *ᵥ ϕ_sim) =
          star ϕ_full ⬝ᵥ (((Uᴴ * Hsim.matrix * U) - (Eg : ℂ) • (1 : UniformOp d_sim m)) *ᵥ
            ϕ_full) := by
        dsimp [ϕ_sim]
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec]
        congr 2
        calc Uᴴ * (Hsim.matrix - (Eg : ℂ) • (1 : UniformOp d_sim m)) * U
            = Uᴴ * Hsim.matrix * U - (Eg : ℂ) • (Uᴴ * (1 : UniformOp d_sim m) * U) := by
                simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
                  Matrix.mul_assoc]
          _ = Uᴴ * Hsim.matrix * U - (Eg : ℂ) • (1 : UniformOp d_sim m) := by
                rw [Matrix.mul_one, hU_left]
      rw [h1, hHsim_lift]
      -- Compute on `(Active, z₀_act)`:
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      rw [← Equiv.sum_comp (splitSpinSites (fun _ : Fin m => d_sim) Active).symm,
        Fintype.sum_prod_type]
      have houter : ∀ v₁ : WordOn (fun _ : Fin m => d_sim) Active,
          (∑ z₁ : WordOff (fun _ : Fin m => d_sim) Active,
            star (ϕ_full ((splitSpinSites _ Active).symm (v₁, z₁))) *
              ∑ y₂ : UniformWord d_sim m,
                (spinLift Active (Matrix.reindex wordActEquiv wordActEquiv H_act)
                    ((splitSpinSites _ Active).symm (v₁, z₁)) y₂ -
                  (Eg : ℂ) *
                    if (splitSpinSites _ Active).symm (v₁, z₁) = y₂ then 1 else 0) *
                  ϕ_full y₂) =
          star (ϕ_act (wordActEquiv.symm v₁)) *
            ∑ u₂ : UniformWord d_sim N_act,
              (H_act (wordActEquiv.symm v₁) u₂ -
                (Eg : ℂ) * if wordActEquiv.symm v₁ = u₂ then 1 else 0) * ϕ_act u₂ := by
        intro v₁
        rw [Finset.sum_eq_single z₀_act]
        · have hf1 : ϕ_full ((splitSpinSites _ Active).symm (v₁, z₀_act)) =
              ϕ_act (wordActEquiv.symm v₁) := by simp [ϕ_full]
          rw [hf1]
          congr 1
          rw [← Equiv.sum_comp (splitSpinSites (fun _ : Fin m => d_sim) Active).symm,
            Fintype.sum_prod_type]
          have hinner : ∀ v₂ : WordOn (fun _ : Fin m => d_sim) Active,
              (∑ z₂ : WordOff (fun _ : Fin m => d_sim) Active,
                (spinLift Active (Matrix.reindex wordActEquiv wordActEquiv H_act)
                    ((splitSpinSites _ Active).symm (v₁, z₀_act))
                    ((splitSpinSites _ Active).symm (v₂, z₂)) -
                  (Eg : ℂ) *
                    if (splitSpinSites _ Active).symm (v₁, z₀_act) =
                        (splitSpinSites _ Active).symm (v₂, z₂) then 1 else 0) *
                  ϕ_full ((splitSpinSites _ Active).symm (v₂, z₂))) =
              (H_act (wordActEquiv.symm v₁) (wordActEquiv.symm v₂) -
                (Eg : ℂ) * if wordActEquiv.symm v₁ = wordActEquiv.symm v₂ then 1 else 0) *
                ϕ_act (wordActEquiv.symm v₂) := by
            intro v₂
            rw [Finset.sum_eq_single z₀_act]
            · have hf2 : ϕ_full ((splitSpinSites _ Active).symm (v₂, z₀_act)) =
                  ϕ_act (wordActEquiv.symm v₂) := by simp [ϕ_full]
              have hOut : EqOutside (d := fun _ : Fin m => d_sim) Active
                  ((splitSpinSites _ Active).symm (v₁, z₀_act))
                  ((splitSpinSites _ Active).symm (v₂, z₀_act)) := by
                intro w hw
                have hsplit1 := (splitSpinSites (fun _ : Fin m => d_sim) Active).apply_symm_apply
                  (v₁, z₀_act)
                have hsplit2 := (splitSpinSites (fun _ : Fin m => d_sim) Active).apply_symm_apply
                  (v₂, z₀_act)
                exact (congrFun (congrArg Prod.snd hsplit1) ⟨w, hw⟩).trans
                  (congrFun (congrArg Prod.snd hsplit2) ⟨w, hw⟩).symm
              rw [hf2, spinLift_entry_of_eqOutside _ hOut]
              have hr1 : restrictWord Active ((splitSpinSites _ Active).symm (v₁, z₀_act)) = v₁ :=
                congrArg Prod.fst ((splitSpinSites _ Active).apply_symm_apply (v₁, z₀_act))
              have hr2 : restrictWord Active ((splitSpinSites _ Active).symm (v₂, z₀_act)) = v₂ :=
                congrArg Prod.fst ((splitSpinSites _ Active).apply_symm_apply (v₂, z₀_act))
              simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hr1, hr2]
              have heq_iff :
                  ((splitSpinSites (fun _ : Fin m => d_sim) Active).symm (v₁, z₀_act) =
                    (splitSpinSites (fun _ : Fin m => d_sim) Active).symm (v₂, z₀_act)) ↔
                  wordActEquiv.symm v₁ = wordActEquiv.symm v₂ := by
                rw [(Equiv.injective _).eq_iff, Prod.mk.injEq, and_iff_left rfl,
                  (Equiv.injective _).eq_iff]
              by_cases hv : wordActEquiv.symm v₁ = wordActEquiv.symm v₂
              · rw [ite_eq_left (heq_iff.mpr hv), ite_eq_left hv]
              · rw [ite_eq_right (fun h => hv (heq_iff.mp h)), ite_eq_right hv]
            · intro z₂ _ hne
              have hf0 : ϕ_full ((splitSpinSites _ Active).symm (v₂, z₂)) = 0 := by
                simp [ϕ_full, hne]
              rw [hf0, mul_zero]
            · intro hz; exact False.elim (hz (Finset.mem_univ _))
          refine (Finset.sum_congr rfl fun v₂ _ => hinner v₂).trans ?_
          rw [← Equiv.sum_comp wordActEquiv]
          refine Finset.sum_congr rfl fun u₂ _ => ?_
          rw [Equiv.symm_apply_apply]
        · intro z₁ _ hne
          have hf0 : ϕ_full ((splitSpinSites _ Active).symm (v₁, z₁)) = 0 := by simp [ϕ_full, hne]
          rw [hf0, star_zero, zero_mul]
        · intro hz; exact False.elim (hz (Finset.mem_univ _))
      refine (Finset.sum_congr rfl fun v₁ _ => houter v₁).trans ?_
      rw [← Equiv.sum_comp wordActEquiv]
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Equiv.symm_apply_apply]; rfl
    rw [hquad_eq]
    have hsplit_act : (H_act - (Eg : ℂ) • (1 : UniformOp d_sim N_act)) *ᵥ ϕ_act =
        ((E_net - Eg : ℝ) : ℂ) • ϕ_act + (H_act - H_act_net) *ᵥ ϕ_act := by
      have h1 : (H_act - (Eg : ℂ) • (1 : UniformOp d_sim N_act)) *ᵥ ϕ_act =
          H_act_net *ᵥ ϕ_act - (Eg : ℂ) • ϕ_act + (H_act - H_act_net) *ᵥ ϕ_act := by
        funext u
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
        ring
      rw [h1, hϕ_act_eig]
      funext u
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
    have hdot_act : star ϕ_act ⬝ᵥ ϕ_act = 1 := by
      have h := Kitaev.overlap_self ϕ_act
      unfold Kitaev.overlap Kitaev.vectorNormSq at h
      rwa [hϕ_act_normSq, Complex.ofReal_one] at h
    rw [hsplit_act, dotProduct_add, dotProduct_smul, hdot_act, smul_eq_mul, mul_one,
      Complex.add_re, Complex.ofReal_re]
    have hcs_act := norm_dotProduct_mulVec_le (H_act - H_act_net) ϕ_act ϕ_act
    rw [hϕ_act_normSq, Real.sqrt_one, mul_one, mul_one] at hcs_act
    have hre_le : (star ϕ_act ⬝ᵥ ((H_act - H_act_net) *ᵥ ϕ_act)).re ≤ κ :=
      le_trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
        (le_trans hcs_act hH_act_diff)
    linarith
  -- Apply `quasiGroundspace_perturbed_projector_lower` to `Q_L`:
  let PK : Matrix (UniformWord 2 n × Fin d_anc) (UniformWord 2 n × Fin d_anc) ℂ :=
    P_proj ⊗ₖ (1 : Matrix (Fin d_anc) (Fin d_anc) ℂ)
  let Q_L := (U * V_block) * PK * (U * V_block)ᴴ
  have hQL_proj : IsHermitianProjector Q_L :=
    isHermitianProjector_isometry_conj hVL_iso
      (isHermitianProjector_kronecker hP_proj isHermitianProjector_one)
  have hκ_nn : 0 ≤ κ := by
    have hGH_pos : (0 : ℝ) < (G_H : ℝ) := by exact_mod_cast (by omega : 0 < G_H)
    dsimp [κ]; positivity
  have _ : Nonempty (UniformWord d_sim m) := nonempty_uniformWord_of_le hd
  have hRayleigh := quasiGroundspace_perturbed_projector_lower hQuasiSim hQL_proj hUnfaith
    hκ_nn hϕ_sim_unit hϕ_sim_energy
  -- Step 6: `‖Q_L *ᵥ ϕ_sim‖₂ = ‖Q_block *ᵥ ϕ_full‖₂ ≤ √(∑ p, ‖star g_vec ⬝ᵥ ψ_true p‖ ^ 2)`:
  let Q_block := V_block * PK * V_blockᴴ
  have hQblock_proj : IsHermitianProjector Q_block :=
    isHermitianProjector_isometry_conj (isIsometry_of_isBlockIsometricEncoding
      ⟨S, dA, d_free, Vi, V_free, eAnc, hDisjS, hCardS, hVi_iso, hVfree_iso, hVblock_eq⟩)
      (isHermitianProjector_kronecker hP_proj isHermitianProjector_one)
  have hQL_eq_Qblock :
      (∑ y : UniformWord d_sim m, ‖(Q_L *ᵥ ϕ_sim) y‖ ^ 2) =
      ∑ y : UniformWord d_sim m, ‖(Q_block *ᵥ ϕ_full) y‖ ^ 2 := by
    have hvec : Q_L *ᵥ ϕ_sim = U *ᵥ (Q_block *ᵥ ϕ_full) := by
      dsimp [Q_L, Q_block, ϕ_sim]
      rw [Matrix.conjTranspose_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      calc U * V_block * PK * (V_blockᴴ * Uᴴ) * U
          = U * V_block * PK * V_blockᴴ * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = U * (V_block * PK * V_blockᴴ) := by rw [hU_left, mul_one]; simp only [Matrix.mul_assoc]
    rw [hvec]
    have h1 := Kitaev.overlap_self (U *ᵥ (Q_block *ᵥ ϕ_full))
    have h2 := Kitaev.overlap_self (Q_block *ᵥ ϕ_full)
    unfold Kitaev.overlap Kitaev.vectorNormSq at h1 h2
    have hdot : star (U *ᵥ (Q_block *ᵥ ϕ_full)) ⬝ᵥ (U *ᵥ (Q_block *ᵥ ϕ_full)) =
        star (Q_block *ᵥ ϕ_full) ⬝ᵥ (Q_block *ᵥ ϕ_full) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU_left,
        Matrix.one_mulVec]
    have hre := congrArg Complex.re (h1.symm.trans (hdot.trans h2))
    simpa only [Complex.ofReal_re] using hre
  -- Evaluate `∑ y, ‖(Q_block *ᵥ ϕ_full) y‖ ^ 2` via `V_freeᴴ` contraction:
  let W_true := blockTensorMatrix S' dA Vi'
  let ψ_true : NetSampleIdx pt → UniformWord 2 n → ℂ :=
    fun p x => (W_trueᴴ *ᵥ ϕ_act) ((x, p.1), p.2)
  have hQblock_le_true :
      (∑ y : UniformWord d_sim m, ‖(Q_block *ᵥ ϕ_full) y‖ ^ 2) ≤
        ∑ p : NetSampleIdx pt, ‖star g_vec ⬝ᵥ ψ_true p‖ ^ 2 := by
    -- Projector norm identity `‖Q_block *ᵥ ϕ_full‖₂² = ∑ α, ‖∑ x, star (g_vec x) * (V_blockᴴ *ᵥ ϕ_full) (x, α)‖ ^ 2`:
    have hproj_norm :
        (∑ y : UniformWord d_sim m, ‖(Q_block *ᵥ ϕ_full) y‖ ^ 2) =
          ∑ α : Fin d_anc,
            ‖∑ x : UniformWord 2 n, star (g_vec x) * (V_blockᴴ *ᵥ ϕ_full) (x, α)‖ ^ 2 := by
      have h1 := Kitaev.overlap_self (Q_block *ᵥ ϕ_full)
      unfold Kitaev.overlap Kitaev.vectorNormSq at h1
      have hidem : star (Q_block *ᵥ ϕ_full) ⬝ᵥ (Q_block *ᵥ ϕ_full) =
          star (V_blockᴴ *ᵥ ϕ_full) ⬝ᵥ (PK *ᵥ (V_blockᴴ *ᵥ ϕ_full)) := by
        rw [Matrix.star_mulVec, hQblock_proj.1.eq, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, hQblock_proj.2]
        dsimp [Q_block]
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      let wv := V_blockᴴ *ᵥ ϕ_full
      have hPK_quad : star wv ⬝ᵥ (PK *ᵥ wv) =
          ∑ α : Fin d_anc,
            (((‖∑ x : UniformWord 2 n, star (g_vec x) * wv (x, α)‖ ^ 2 : ℝ)) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, PK, P_proj, Matrix.kroneckerMap_apply,
          Matrix.vecMulVec_apply, Matrix.one_apply, Pi.star_apply, mul_ite, mul_one, mul_zero]
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← TruthMines.Core.complex_star_mul_eq_norm_sq]
        simp only [star_sum, star_mul, star_star]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        have hinner_prod :
            (∑ p : UniformWord 2 n × Fin d_anc,
              (if α = p.2 then g_vec x₁ * star (g_vec p.1) else 0) * wv p) =
            ∑ x₂ : UniformWord 2 n, g_vec x₁ * star (g_vec x₂) * wv (x₂, α) := by
          rw [Fintype.sum_prod_type_right]
          rw [Finset.sum_eq_single α]
          · simp
          · intro α₂ _ hne; simp [hne.symm]
          · intro hz; exact False.elim (hz (Finset.mem_univ _))
        rw [hinner_prod, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => by ring
      have hre := congrArg Complex.re (h1.symm.trans (hidem.trans hPK_quad))
      simpa only [Complex.ofReal_re, Complex.re_sum] using hre
    rw [hproj_norm, ← Equiv.sum_comp eAnc.symm, Fintype.sum_prod_type]
    -- Map `r_off : WordOff _ S_sys'` injectively into `UniformWordOn d_sim m S_free`:
    let S_sys' := Finset.univ.biUnion S'
    let S_free := (Finset.univ : Finset (Fin m)) \ S_sys
    have hS_sys'_mem : ∀ idx : Fin N_act, idx ∈ S_sys' ↔ (eAct.symm idx).1 ∈ S_sys := by
      intro idx
      simp only [S_sys', S', S_sys, Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi⟩ => ⟨i, ?_⟩, fun ⟨i, hi⟩ => ⟨i, ?_⟩⟩
      · rw [hS_tup_eq i, hmap_mem (S i) (hS_sub i)] at hi; exact hi
      · rw [hS_tup_eq i, hmap_mem (S i) (hS_sub i)]; exact hi
    let wFreeOf : WordOff (fun _ : Fin N_act => d_sim) S_sys' →
        UniformWordOn d_sim m S_free := fun r_off w =>
      if hwA : w.1 ∈ Active then
        have hnot' : eAct ⟨w.1, hwA⟩ ∉ S_sys' := by
          intro hm
          have hm_sys := (hS_sys'_mem _).mp hm
          rw [eAct.symm_apply_apply] at hm_sys
          exact (Finset.mem_sdiff.mp w.2).2 hm_sys
        r_off ⟨eAct ⟨w.1, hwA⟩, hnot'⟩
      else
        z₀_act ⟨w.1, hwA⟩
    have hwFree_inj : Function.Injective wFreeOf := by
      intro r₁ r₂ heq
      funext ⟨idx, hidx⟩
      have hw_free : (eAct.symm idx).1 ∈ S_free :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => hidx ((hS_sys'_mem idx).mpr hm)⟩
      have h1 := congrFun heq ⟨(eAct.symm idx).1, hw_free⟩
      have hwA : (eAct.symm idx).1 ∈ Active := (eAct.symm idx).2
      dsimp [wFreeOf] at h1
      simp only [hwA, ↓reduceDIte] at h1
      convert h1 using 2 <;> exact Subtype.ext (eAct.apply_symm_apply idx).symm
    -- Relate `(V_blockᴴ *ᵥ ϕ_full) (x, eAnc.symm (α_sys, β_free))` to `V_free` and `ψ_true`:
    have hwv_eval : ∀ (x : UniformWord 2 n) (α_sys : (i : Fin n) → Fin (dA i))
        (β_free : Fin d_free),
        (V_blockᴴ *ᵥ ϕ_full) (x, eAnc.symm (α_sys, β_free)) =
          ∑ r_off : WordOff (fun _ : Fin N_act => d_sim) S_sys',
            star (V_free (wFreeOf r_off) β_free) * ψ_true (α_sys, r_off) x := by
      intro x α_sys β_free
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
      rw [← Equiv.sum_comp (splitSpinSites (fun _ : Fin m => d_sim) Active).symm,
        Fintype.sum_prod_type]
      have hsum_z : ∀ v : WordOn (fun _ : Fin m => d_sim) Active,
          (∑ z : WordOff (fun _ : Fin m => d_sim) Active,
            star (V_block ((splitSpinSites _ Active).symm (v, z))
              (x, eAnc.symm (α_sys, β_free))) *
              ϕ_full ((splitSpinSites _ Active).symm (v, z))) =
          star (V_block (embedActWord (wordActEquiv.symm v))
              (x, eAnc.symm (α_sys, β_free))) *
            ϕ_act (wordActEquiv.symm v) := by
        intro v
        rw [Finset.sum_eq_single z₀_act]
        · have hf : ϕ_full ((splitSpinSites _ Active).symm (v, z₀_act)) =
              ϕ_act (wordActEquiv.symm v) := by simp [ϕ_full]
          have he : embedActWord (wordActEquiv.symm v) =
              (splitSpinSites _ Active).symm (v, z₀_act) := by
            dsimp [embedActWord]; rw [wordActEquiv.apply_symm_apply]
          rw [hf, he]
        · intro z _ hne; simp [ϕ_full, hne]
        · intro hz; exact False.elim (hz (Finset.mem_univ _))
      simp_rw [hsum_z]
      rw [← Equiv.sum_comp wordActEquiv]
      simp only [Equiv.symm_apply_apply]
      -- Split `u : UniformWord d_sim N_act` along `S_sys'`:
      rw [← Equiv.sum_comp (splitSpinSites (fun _ : Fin N_act => d_sim) S_sys').symm,
        Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun r_off _ => ?_
      dsimp [ψ_true, W_true, blockTensorMatrix]
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [← Equiv.sum_comp (splitSpinSites (fun _ : Fin N_act => d_sim) S_sys').symm,
        Fintype.sum_prod_type_right]
      rw [Finset.sum_eq_single r_off]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u_on _ => ?_
        let u := (splitSpinSites (fun _ : Fin N_act => d_sim) S_sys').symm (u_on, r_off)
        have hu_off : (splitSpinSites (fun _ : Fin N_act => d_sim) S_sys' u).2 = r_off :=
          congrArg Prod.snd ((splitSpinSites _ S_sys').apply_symm_apply (u_on, r_off))
        change star (V_block (embedActWord u) (x, eAnc.symm (α_sys, β_free))) * ϕ_act u =
          star (V_free (wFreeOf r_off) β_free) *
            (star (if (splitSpinSites _ S_sys' u).2 = r_off then
                ∏ i : Fin n, Vi' i (restrictWord (S' i) u) (x i, α_sys i) else 0) * ϕ_act u)
        rw [ite_eq_left hu_off, hVblock_eq]
        simp only [Matrix.of_apply, Equiv.apply_symm_apply]
        have hVi_match : ∀ i : Fin n,
            Vi i (restrictWord (S i) (embedActWord u)) (x i, α_sys i) =
              Vi' i (restrictWord (S' i) u) (x i, α_sys i) := by
          intro i
          dsimp [Vi']
          congr 1
          funext ⟨w, hw⟩
          dsimp [restrictWord, embedActWord, eWordS, wordActEquiv]
          have hsp := (splitSpinSites (fun _ : Fin m => d_sim) Active).apply_symm_apply
            (wordActEquiv u, z₀_act)
          exact congrFun (congrArg Prod.fst hsp) ⟨w, hS_sub i hw⟩
        have hVf_match :
            restrictWord S_free (embedActWord u) = wFreeOf r_off := by
          funext ⟨w, hw⟩
          dsimp [restrictWord, embedActWord, wFreeOf]
          by_cases hwA : w ∈ Active
          · simp only [hwA, ↓reduceDIte]
            have hsp := (splitSpinSites (fun _ : Fin m => d_sim) Active).apply_symm_apply
              (wordActEquiv u, z₀_act)
            have h1 : (splitSpinSites (fun _ : Fin m => d_sim) Active).symm
                (wordActEquiv u, z₀_act) w = u (eAct ⟨w, hwA⟩) :=
              congrFun (congrArg Prod.fst hsp) ⟨w, hwA⟩
            have hnot' : eAct ⟨w, hwA⟩ ∉ S_sys' := by
              intro hm
              have hm_sys := (hS_sys'_mem _).mp hm
              rw [eAct.symm_apply_apply] at hm_sys
              exact (Finset.mem_sdiff.mp hw).2 hm_sys
            exact h1.trans (congrFun hu_off ⟨eAct ⟨w, hwA⟩, hnot'⟩)
          · simp only [hwA, ↓reduceDIte]
            have hsp := (splitSpinSites (fun _ : Fin m => d_sim) Active).apply_symm_apply
              (wordActEquiv u, z₀_act)
            exact congrFun (congrArg Prod.snd hsp) ⟨w, hwA⟩
        simp_rw [hVi_match]
        dsimp only [S_free, S_sys] at hVf_match
        rw [hVf_match, star_mul]
        ring
      · intro r₂ _ hne
        refine Finset.sum_eq_zero fun u_on _ => ?_
        have hu_off : (splitSpinSites (fun _ : Fin N_act => d_sim) S_sys'
            ((splitSpinSites _ S_sys').symm (u_on, r₂))).2 = r₂ :=
          congrArg Prod.snd ((splitSpinSites _ S_sys').apply_symm_apply (u_on, r₂))
        rw [hu_off, ite_eq_right hne, star_zero, zero_mul]
      · intro hz; exact False.elim (hz (Finset.mem_univ _))
    -- Bound each `α_sys` slice by `‖V_freeᴴ‖ ≤ 1`:
    have hVfreeH_le : ‖V_freeᴴ‖ ≤ 1 := by
      rw [l2_opNorm_conjTranspose]; exact l2_opNorm_isometry_le_one hVfree_iso
    have hPerAlpha : ∀ α_sys : (i : Fin n) → Fin (dA i),
        (∑ β_free : Fin d_free,
          ‖∑ x : UniformWord 2 n,
            star (g_vec x) * (V_blockᴴ *ᵥ ϕ_full) (x, eAnc.symm (α_sys, β_free))‖ ^ 2) ≤
        ∑ r_off : WordOff (fun _ : Fin N_act => d_sim) S_sys',
          ‖star g_vec ⬝ᵥ ψ_true (α_sys, r_off)‖ ^ 2 := by
      intro α_sys
      let c_free : UniformWordOn d_sim m S_free → ℂ := fun wf =>
        if h : ∃ r_off, wFreeOf r_off = wf then
          star g_vec ⬝ᵥ ψ_true (α_sys, Classical.choose h)
        else 0
      have hc_at : ∀ r_off, c_free (wFreeOf r_off) = star g_vec ⬝ᵥ ψ_true (α_sys, r_off) := by
        intro r_off
        have hex : ∃ r', wFreeOf r' = wFreeOf r_off := ⟨r_off, rfl⟩
        have hch : Classical.choose hex = r_off := hwFree_inj (Classical.choose_spec hex)
        dsimp [c_free]
        simp only [hex, ↓reduceDIte, hch]
      have hmul_Vf : ∀ β_free : Fin d_free,
          (∑ x : UniformWord 2 n,
            star (g_vec x) * (V_blockᴴ *ᵥ ϕ_full) (x, eAnc.symm (α_sys, β_free))) =
          (V_freeᴴ *ᵥ c_free) β_free := by
        intro β_free
        simp_rw [hwv_eval, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hlhs :
            (∑ r_off : WordOff (fun _ : Fin N_act => d_sim) S_sys',
              ∑ x : UniformWord 2 n,
                star (g_vec x) * (star (V_free (wFreeOf r_off) β_free) * ψ_true (α_sys, r_off) x)) =
            ∑ r_off : WordOff (fun _ : Fin N_act => d_sim) S_sys',
              star (V_free (wFreeOf r_off) β_free) * (star g_vec ⬝ᵥ ψ_true (α_sys, r_off)) := by
          refine Finset.sum_congr rfl fun r_off _ => ?_
          simp only [dotProduct, Finset.mul_sum, Pi.star_apply]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hlhs]
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
        have hsub_f :
            (∑ wf : UniformWordOn d_sim m S_free, star (V_free wf β_free) * c_free wf) =
            ∑ wf ∈ Finset.univ.image wFreeOf, star (V_free wf β_free) * c_free wf := by
          refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
          intro wf _ hwf_not
          have hnot : ¬ ∃ r_off, wFreeOf r_off = wf := by
            rintro ⟨r_off, rfl⟩
            exact hwf_not (Finset.mem_image_of_mem wFreeOf (Finset.mem_univ r_off))
          dsimp [c_free]; simp [hnot]
        dsimp only [S_free, S_sys] at hsub_f ⊢
        rw [hsub_f, Finset.sum_image (fun r₁ _ r₂ _ h => hwFree_inj h)]
        refine Finset.sum_congr rfl fun r_off _ => by rw [hc_at r_off]; rfl
      simp_rw [hmul_Vf]
      have hc_norm : (∑ wf : UniformWordOn d_sim m S_free, ‖c_free wf‖ ^ 2) =
          ∑ r_off : WordOff (fun _ : Fin N_act => d_sim) S_sys',
            ‖star g_vec ⬝ᵥ ψ_true (α_sys, r_off)‖ ^ 2 := by
        have hsub_c :
            (∑ wf : UniformWordOn d_sim m S_free, ‖c_free wf‖ ^ 2) =
            ∑ wf ∈ Finset.univ.image wFreeOf, ‖c_free wf‖ ^ 2 := by
          refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
          intro wf _ hwf_not
          have hnot : ¬ ∃ r_off, wFreeOf r_off = wf := by
            rintro ⟨r_off, rfl⟩
            exact hwf_not (Finset.mem_image_of_mem wFreeOf (Finset.mem_univ r_off))
          dsimp [c_free]; simp [hnot]
        rw [hsub_c, Finset.sum_image (fun r₁ _ r₂ _ h => hwFree_inj h)]
        refine Finset.sum_congr rfl fun r_off _ => by rw [hc_at r_off]
      calc (∑ β_free : Fin d_free, ‖(V_freeᴴ *ᵥ c_free) β_free‖ ^ 2)
          ≤ ‖V_freeᴴ‖ ^ 2 * ∑ wf : UniformWordOn d_sim m S_free, ‖c_free wf‖ ^ 2 :=
            l2_opNorm_mulVec_sq_le V_freeᴴ c_free
        _ ≤ 1 ^ 2 * ∑ wf : UniformWordOn d_sim m S_free, ‖c_free wf‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) hVfreeH_le 2)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = ∑ r_off, ‖star g_vec ⬝ᵥ ψ_true (α_sys, r_off)‖ ^ 2 := by rw [one_pow, one_mul, hc_norm]
    calc (∑ α_sys : (i : Fin n) → Fin (dA i), ∑ β_free : Fin d_free,
            ‖∑ x : UniformWord 2 n,
              star (g_vec x) * (V_blockᴴ *ᵥ ϕ_full) (x, eAnc.symm (α_sys, β_free))‖ ^ 2)
        ≤ ∑ α_sys : (i : Fin n) → Fin (dA i),
            ∑ r_off : WordOff (fun _ : Fin N_act => d_sim) S_sys',
              ‖star g_vec ⬝ᵥ ψ_true (α_sys, r_off)‖ ^ 2 :=
          Finset.sum_le_sum fun α_sys _ => hPerAlpha α_sys
      _ = ∑ p : NetSampleIdx pt, ‖star g_vec ⬝ᵥ ψ_true p‖ ^ 2 :=
          sum_netSampleIdx_eq pt (fun p => ‖star g_vec ⬝ᵥ ψ_true p‖ ^ 2)
  -- Step 7: Compare `ψ_true` with `netDecodedVec hd J_max pt` via `blockTensorMatrix_norm_and_diff`:
  let Bi : (i : Fin n) → Matrix (UniformWordOn d_sim N_act (S' i)) (Fin 2 × Fin (dA i)) ℂ :=
    fun i => scaleToContractive
      (decodeMat G_V 1 (d_sim ^ a)
        (UniformWordOn d_sim N_act (S' i)) (Fin 2 × Fin (dA i))
        (hR_i i) (hC_i i) (V_grid i))
  let W_net := netBlockMatrix hd pt hwf_pt
  have hnet_eq : ∀ (p : NetSampleIdx pt) (x : UniformWord 2 n),
      netDecodedVec hd J_max pt p x = (W_netᴴ *ᵥ ϕ_act) ((x, p.1), p.2) := by
    intro p x
    unfold netDecodedVec
    simp only [hwf_pt, ↓reduceDIte]
    rfl
  have hBi_le : ∀ i : Fin n, ‖Bi i‖ ≤ 1 := fun _ => scaleToContractive_norm_le_one _
  have hVi_Bi_diff : ∀ i : Fin n, ‖Vi' i - Bi i‖ ≤ ε_V := by
    intro i
    have hGV_pos : (0 : ℝ) < (G_V : ℝ) := by exact_mod_cast (by omega : 0 < G_V)
    have h1 : ‖Vi' i - decodeMat G_V 1 (d_sim ^ a)
        (UniformWordOn d_sim N_act (S' i)) (Fin 2 × Fin (dA i))
        (hR_i i) (hC_i i) (V_grid i)‖ ≤ 2 * ((d_sim ^ a : ℕ) : ℝ) / (G_V : ℝ) := by
      have hraw := Classical.choose_spec (hV_approx i)
      change ‖Vi' i - decodeMat G_V 1 (d_sim ^ a)
        (UniformWordOn d_sim N_act (S' i)) (Fin 2 × Fin (dA i))
        (hR_i i) (hC_i i) (V_grid i)‖ ≤ _ at hraw
      simpa only [mul_one] using hraw
    have h2 := scaleToContractive_approx (hVi'_le i) (by positivity) h1
    calc ‖Vi' i - Bi i‖
        ≤ 2 * (2 * ((d_sim ^ a : ℕ) : ℝ) / (G_V : ℝ)) := h2
      _ = ε_V := by dsimp [ε_V]; ring
  have hW_diff : ‖W_true - W_net‖ ≤ (n : ℝ) * ε_V := by
    have h1 : ‖W_true - blockTensorMatrix S' dA Bi‖ ≤ ∑ i : Fin n, ‖Vi' i - Bi i‖ :=
      (blockTensorMatrix_norm_and_diff S' hDisjS' dA hdA_card Vi' Bi hVi'_le hBi_le).2
    calc ‖W_true - W_net‖
        ≤ ∑ i : Fin n, ‖Vi' i - Bi i‖ := h1
      _ ≤ ∑ _i : Fin n, ε_V := Finset.sum_le_sum fun i _ => hVi_Bi_diff i
      _ = (n : ℝ) * ε_V := by simp
  -- Triangle inequality in `WithLp 2 (NetSampleIdx pt → ℂ)`:
  let L2_pt := WithLp 2 (NetSampleIdx pt → ℂ)
  let v_true : L2_pt := WithLp.toLp 2 (fun p => star g_vec ⬝ᵥ ψ_true p)
  let v_net : L2_pt := WithLp.toLp 2 (fun p => star g_vec ⬝ᵥ netDecodedVec hd J_max pt p)
  have hL2_norm : ∀ f : NetSampleIdx pt → ℂ,
      ‖(WithLp.toLp 2 f : L2_pt)‖ = Real.sqrt (∑ p : NetSampleIdx pt, ‖f p‖ ^ 2) := by
    intro f
    have hsq : ‖(WithLp.toLp 2 f : L2_pt)‖ ^ 2 = ∑ p : NetSampleIdx pt, ‖f p‖ ^ 2 :=
      (Kitaev.vectorNormSq_eq_norm f).symm
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hg_normSq : (∑ x : UniformWord 2 n, ‖g_vec x‖ ^ 2) = 1 := by
    have h := Kitaev.overlap_self g_vec
    unfold Kitaev.overlap Kitaev.vectorNormSq at h
    simpa only [Complex.ofReal_re] using (congrArg Complex.re h).symm.trans hg_unit
  have hv_diff_le : ‖v_true - v_net‖ ≤ (n : ℝ) * ε_V := by
    have hdiff_fn : v_true - v_net =
        WithLp.toLp 2 (fun p : NetSampleIdx pt =>
          star g_vec ⬝ᵥ (fun x => (((W_true - W_net)ᴴ *ᵥ ϕ_act) ((x, p.1), p.2)))) := by
      ext p
      change (star g_vec ⬝ᵥ ψ_true p) - (star g_vec ⬝ᵥ netDecodedVec hd J_max pt p) = _
      rw [← dotProduct_sub]
      congr 1
      funext x
      rw [Pi.sub_apply, hnet_eq p x, Matrix.conjTranspose_sub, Matrix.sub_mulVec]
      rfl
    rw [hdiff_fn, hL2_norm]
    let Δv := (W_true - W_net)ᴴ *ᵥ ϕ_act
    have hcs_slice : ∀ p : NetSampleIdx pt,
        ‖star g_vec ⬝ᵥ (fun x => Δv ((x, p.1), p.2))‖ ^ 2 ≤
          ∑ x : UniformWord 2 n, ‖Δv ((x, p.1), p.2)‖ ^ 2 := by
      intro p
      have h1 := norm_dotProduct_le g_vec (fun x => Δv ((x, p.1), p.2))
      rw [hg_normSq, Real.sqrt_one, one_mul] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
    have hsum_Δ :
        (∑ p : NetSampleIdx pt, ∑ x : UniformWord 2 n, ‖Δv ((x, p.1), p.2)‖ ^ 2) =
        ∑ q : ((UniformWord 2 n × ((i : Fin n) → Fin (dA i))) ×
          WordOff (fun _ : Fin N_act => d_sim) (Finset.univ.biUnion S')),
          ‖Δv q‖ ^ 2 :=
      sum_sample_word_reindex (fun q => ‖Δv q‖ ^ 2)
    have hΔ_sq :
        (∑ q, ‖Δv q‖ ^ 2) ≤ ((n : ℝ) * ε_V) ^ 2 := by
      have h1 := l2_opNorm_mulVec_sq_le (W_true - W_net)ᴴ ϕ_act
      rw [hϕ_act_normSq, mul_one, l2_opNorm_conjTranspose] at h1
      exact le_trans h1 (pow_le_pow_left₀ (norm_nonneg _) hW_diff 2)
    have hnε_nn : 0 ≤ (n : ℝ) * ε_V := by
      have hGV_pos : (0 : ℝ) < (G_V : ℝ) := by exact_mod_cast (by omega : 0 < G_V)
      dsimp [ε_V]; positivity
    calc Real.sqrt (∑ p : NetSampleIdx pt,
            ‖star g_vec ⬝ᵥ (fun x => Δv ((x, p.1), p.2))‖ ^ 2)
        ≤ Real.sqrt (∑ p : NetSampleIdx pt, ∑ x : UniformWord 2 n, ‖Δv ((x, p.1), p.2)‖ ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun p _ => hcs_slice p)
      _ = Real.sqrt (∑ q, ‖Δv q‖ ^ 2) := by rw [hsum_Δ]
      _ ≤ Real.sqrt (((n : ℝ) * ε_V) ^ 2) := Real.sqrt_le_sqrt hΔ_sq
      _ = (n : ℝ) * ε_V := Real.sqrt_sq hnε_nn
  have htri_pt : ‖v_true‖ ≤ ‖v_net‖ + ‖v_true - v_net‖ := by
    calc ‖v_true‖ = ‖v_net + (v_true - v_net)‖ := by rw [add_sub_cancel]
      _ ≤ ‖v_net‖ + ‖v_true - v_net‖ := norm_add_le _ _
  have htrue_ge : 1 - δ' - 2 * Real.sqrt (2 * κ / γ) ≤ ‖v_true‖ := by
    rw [hL2_norm]
    have hsqrt_le := Real.sqrt_le_sqrt hQblock_le_true
    rw [← hQL_eq_Qblock] at hsqrt_le
    exact le_trans hRayleigh hsqrt_le
  rw [← hL2_norm]
  linarith

end
end TruthMines.Results.HamiltonianDilutionImpossibility
