/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.HamiltonianDilutionImpossibility.DiluterEncodingAndGram

/-!
# Solution: Impossibility of Constant-Unfaithfulness Quantum Hamiltonian Dilution

This module assembles the multi-block ground-state packing code (`MultiBlockPacking.lean`) and the
active-register lightcone quantization net (`DiluterEncodingAndGram.lean`) to prove
`Claim.impossibility_of_constant_unfaithfulness_quantum_dilution`:

1. At each diagonalization level `b ≥ 2`, every `(a, D, g)`-localized `k_sim`-local diluter with
   parameters `(k_sim, d_sim, a, D, g) ≤ b`, term budget `M_max = M₀(n) / dilRatio b`, strength
   bound `J_max = b n^b`, and unfaithfulness `δ' = 1 - 1 / b` maps any simulated codeword
   `c : CodeIdx n` into a heavy fiber of `DiluterNetType` with total squared overlap
   `≥ 1 / (4 b²)`.
2. By the Bessel–Selberg Gram collision bound (`gram_collision_bound`), once the pairwise ground
   state overlap `(1 - cOverlap)^{⌊log₂ n / 2⌋}` drops below `1 / (8 b²)`, at most `8 b²` codewords
   can collide in a single net fiber.
3. Summing over all tuples `(k_sim, d_sim, a, D, g) ≤ b` and bounding the net size by pure powers of
   `2` shows `(badLevelSet b n).card * 2 ^ b ≤ Fintype.card (CodeIdx n)` for all `n ≥ N_level b`.
4. A finite geometric union bound `∑_{b=2}^n 2^{-b} ≤ 1/2 < 1` selects a single Hamiltonian
   `H(n) = codeHam n (selectedCode n)` simultaneously defeating all levels `2 ≤ b ≤ n` active at
   size `n`.
-/

set_option autoImplicit false

open Filter Finset
open scoped BigOperators Matrix Kronecker Matrix.Norms.L2Operator Topology

namespace TruthMines.Results.HamiltonianDilutionImpossibility

noncomputable section

/-! ## Section 1: Level-`b` Quantization Parameters and Arithmetic Estimates -/

def kHatMax (b : ℕ) : ℕ := b * b ^ b

def expCoeffH (b : ℕ) : ℕ := kHatMax b + 2 * (b ^ kHatMax b * b ^ kHatMax b) + 1

def dilRatio (b : ℕ) : ℕ := 16384 * (b + 3) * expCoeffH b

lemma dilRatio_pos (b : ℕ) : 0 < dilRatio b := by
  unfold dilRatio expCoeffH
  positivity

def levelMmax (b n : ℕ) : ℕ := M0 n / dilRatio b

def levelJmax (b n : ℕ) : ℝ := (b : ℝ) * (n : ℝ) ^ b

def levelGV (b n : ℕ) : ℕ := 16 * b * (b ^ b) * n + 1

def levelGH (b n : ℕ) : ℕ := 1280 * b ^ 3 * (b ^ kHatMax b) * n ^ (b + 2) + 1

lemma kHat_le_kHatMax {b k_sim D g : ℕ} (hb : 2 ≤ b)
    (hk : k_sim ≤ b) (hD : D ≤ b) (hg : g ≤ b) :
    k_sim * g ^ D ≤ kHatMax b := by
  have h1 : g ^ D ≤ b ^ b :=
    le_trans (Nat.pow_le_pow_left hg D) (Nat.pow_le_pow_right (by omega) hD)
  exact Nat.mul_le_mul hk h1

lemma level_epsV_bound {b n d_sim a : ℕ} (hb : 2 ≤ b)
    (hd : d_sim ≤ b) (ha : a ≤ b) :
    (n : ℝ) * (4 * ((d_sim ^ a : ℕ) : ℝ) / (levelGV b n : ℝ)) ≤ 1 / (4 * (b : ℝ)) := by
  have hda : d_sim ^ a ≤ b ^ b :=
    le_trans (Nat.pow_le_pow_left hd a) (Nat.pow_le_pow_right (by omega) ha)
  have hnat : 16 * b * n * d_sim ^ a ≤ levelGV b n := by
    unfold levelGV
    have hmul : 16 * b * n * d_sim ^ a ≤ 16 * b * n * b ^ b :=
      Nat.mul_le_mul_left (16 * b * n) hda
    linarith
  have hGV_pos : (0 : ℝ) < (levelGV b n : ℝ) := by unfold levelGV; positivity
  have hb_pos : (0 : ℝ) < 4 * (b : ℝ) := by positivity
  rw [le_div_iff₀ hb_pos]
  have hcast : ((16 * b * n * d_sim ^ a : ℕ) : ℝ) ≤ (levelGV b n : ℝ) := by exact_mod_cast hnat
  have hrew : (n : ℝ) * (4 * ((d_sim ^ a : ℕ) : ℝ) / (levelGV b n : ℝ)) * (4 * (b : ℝ)) =
      ((16 * b * n * d_sim ^ a : ℕ) : ℝ) / (levelGV b n : ℝ) := by
    push_cast; ring
  rw [hrew, div_le_one hGV_pos]
  exact hcast

lemma level_kappa_bound {b n k_sim d_sim D g : ℕ} (hb : 2 ≤ b) (hn : N_pack ≤ n)
    (hk : k_sim ≤ b) (hd : d_sim ≤ b) (hD : D ≤ b) (hg : g ≤ b)
    {γ : ℝ} (hγ : γBlock ≤ γ) :
    let κ := (levelMmax b n : ℝ) *
      (2 * ((d_sim ^ (k_sim * g ^ D) : ℕ) : ℝ) * levelJmax b n / (levelGH b n : ℝ))
    2 * Real.sqrt (2 * κ / γ) ≤ 1 / (4 * (b : ℝ)) := by
  intro κ
  have hM_n2 : levelMmax b n ≤ n ^ 2 :=
    le_trans (Nat.div_le_self _ _) (codeGroundVec_packing_and_overlap hn).2.1
  have hk_hat : k_sim * g ^ D ≤ kHatMax b := kHat_le_kHatMax hb hk hD hg
  have hd_pow : d_sim ^ (k_sim * g ^ D) ≤ b ^ kHatMax b :=
    le_trans (Nat.pow_le_pow_left hd _) (Nat.pow_le_pow_right (by omega) hk_hat)
  have hnat : 640 * b ^ 2 * (levelMmax b n * (2 * d_sim ^ (k_sim * g ^ D) * (b * n ^ b))) ≤
      levelGH b n := by
    unfold levelGH
    have h1 : levelMmax b n * n ^ b ≤ n ^ 2 * n ^ b := Nat.mul_le_mul_right (n ^ b) hM_n2
    have h2 : d_sim ^ (k_sim * g ^ D) * (levelMmax b n * n ^ b) ≤
        b ^ kHatMax b * (n ^ 2 * n ^ b) := Nat.mul_le_mul hd_pow h1
    have h3 : 1280 * b ^ 3 * (d_sim ^ (k_sim * g ^ D) * (levelMmax b n * n ^ b)) ≤
        1280 * b ^ 3 * (b ^ kHatMax b * (n ^ 2 * n ^ b)) :=
      Nat.mul_le_mul_left (1280 * b ^ 3) h2
    have hpow : n ^ 2 * n ^ b = n ^ (b + 2) := by rw [← Nat.pow_add, Nat.add_comm]
    rw [hpow] at h3
    linarith
  have hGH_pos : (0 : ℝ) < (levelGH b n : ℝ) := by unfold levelGH; positivity
  have hκ_nn : 0 ≤ κ := by
    dsimp [κ, levelJmax]; positivity
  have h640 : 640 * (b : ℝ) ^ 2 * κ ≤ 1 := by
    have hcast : ((640 * b ^ 2 * (levelMmax b n *
        (2 * d_sim ^ (k_sim * g ^ D) * (b * n ^ b))) : ℕ) : ℝ) ≤ (levelGH b n : ℝ) := by
      exact_mod_cast hnat
    have hrew : 640 * (b : ℝ) ^ 2 * κ =
        ((640 * b ^ 2 * (levelMmax b n *
          (2 * d_sim ^ (k_sim * g ^ D) * (b * n ^ b))) : ℕ) : ℝ) / (levelGH b n : ℝ) := by
      dsimp [κ, levelJmax]
      push_cast; ring
    rw [hrew, div_le_one hGH_pos]
    exact hcast
  have hγ_pos : 0 < γ := lt_of_lt_of_le γBlock_pos hγ
  have hdiv_γ : 2 * κ / γ ≤ 10 * κ := by
    rw [div_le_iff₀ hγ_pos]
    have hγ5 : (1 / 5 : ℝ) ≤ γ := by simpa [γBlock] using hγ
    nlinarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hsq_bound : 2 * κ / γ ≤ (1 / (8 * (b : ℝ))) ^ 2 := by
    have h10 : 10 * κ ≤ (1 / (8 * (b : ℝ))) ^ 2 := by
      have h64_pos : (0 : ℝ) < 64 * (b : ℝ) ^ 2 := by positivity
      have hrew : (1 / (8 * (b : ℝ))) ^ 2 = 1 / (64 * (b : ℝ) ^ 2) := by ring
      rw [hrew, le_div_iff₀ h64_pos]
      linarith
    exact le_trans hdiv_γ h10
  have hsqrt : Real.sqrt (2 * κ / γ) ≤ 1 / (8 * (b : ℝ)) := by
    calc Real.sqrt (2 * κ / γ)
        ≤ Real.sqrt ((1 / (8 * (b : ℝ))) ^ 2) := Real.sqrt_le_sqrt hsq_bound
      _ = 1 / (8 * (b : ℝ)) := Real.sqrt_sq (by positivity)
  calc 2 * Real.sqrt (2 * κ / γ)
      ≤ 2 * (1 / (8 * (b : ℝ))) := by linarith
    _ = 1 / (4 * (b : ℝ)) := by ring

/-! ## Section 2: Level-`b` Simulatable Codewords and Fiber Collision Counting -/

/-- Codeword `c : CodeIdx n` is simulatable at tuple `(k_sim, d_sim, a, D, g)` and level `b` if
some `(a, D, g)`-localized `k_sim`-local `[r, levelMmax b n, levelJmax b n]`-diluter incoherently
gap-simulates `codeHam n c` with unfaithfulness `1 - 1 / b`. -/
def IsBadForTuple (b n k_sim d_sim a D g : ℕ) (c : CodeIdx n) : Prop :=
  ∃ (m d_anc : ℕ) (w_sim : ℝ), 1 ≤ d_anc ∧
    ∃ (Hsim : LocalHamiltonian d_sim m k_sim)
      (V_L : Matrix (UniformWord d_sim m) (UniformWord 2 n × Fin d_anc) ℂ),
      Hsim.numTerms ≤ levelMmax b n ∧
      Hsim.HasStrengthBound (levelJmax b n) ∧
      IsLocalizedEncoding a D g V_L ∧
      IncoherentGapSimulates (codeHam n c).matrix (codeGroundProj n c)
        (spectralGap (codeHam n c).matrix) Hsim.matrix V_L (1 - 1 / (b : ℝ)) w_sim

/-- Parameter box `(k_sim, d_sim, a, D, g) ∈ {0, ..., b}^5` at level `b`. -/
abbrev LevelBox (b : ℕ) : Type :=
  Fin (b + 1) × Fin (b + 1) × Fin (b + 1) × Fin (b + 1) × Fin (b + 1)

def IsValidLevelTuple {b : ℕ} (tup : LevelBox b) : Prop :=
  1 ≤ tup.1.val ∧ 2 ≤ tup.2.1.val ∧ 1 ≤ tup.2.2.1.val ∧ 1 ≤ tup.2.2.2.2.val

open Classical in
/-- Finset of codewords `c : CodeIdx n` failing dilution impossibility at tuple `tup` and level `b`. -/
def badTupleSet (b n : ℕ) (tup : LevelBox b) : Finset (CodeIdx n) :=
  if IsValidLevelTuple tup then
    Finset.univ.filter
      (IsBadForTuple b n tup.1.val tup.2.1.val tup.2.2.1.val tup.2.2.2.1.val tup.2.2.2.2.val)
  else ∅

open Classical in
/-- Finset of all codewords `c : CodeIdx n` failing dilution impossibility at level `b`. -/
def badLevelSet (b n : ℕ) : Finset (CodeIdx n) :=
  (Finset.univ : Finset (LevelBox b)).biUnion (badTupleSet b n)

open Classical in
/-- Heavy fiber of codewords `c : CodeIdx n` having squared decoded overlap `≥ 1 / (4 b²)` with a
net point `pt`. -/
def heavyNetFiber (b n : ℕ) {k_sim d_sim a D g : ℕ} (hd : 2 ≤ d_sim)
    (pt : DiluterNetType n k_sim d_sim a D g (levelMmax b n) (levelGV b n) (levelGH b n)) :
    Finset (CodeIdx n) :=
  Finset.univ.filter fun c : CodeIdx n =>
    1 / (4 * (b : ℝ) ^ 2) ≤
      ∑ p : NetSampleIdx pt, ‖star (codeGroundVec n c) ⬝ᵥ netDecodedVec hd (levelJmax b n) pt p‖ ^ 2

lemma subset_biUnion_heavyNetFiber {b n : ℕ} (hb : 2 ≤ b) (hn : N_pack ≤ n)
    (tup : LevelBox b) (hv : IsValidLevelTuple tup) :
    let k_sim := tup.1.val
    let d_sim := tup.2.1.val
    let a := tup.2.2.1.val
    let D := tup.2.2.2.1.val
    let g := tup.2.2.2.2.val
    badTupleSet b n tup ⊆
      (Finset.univ : Finset (DiluterNetType n k_sim d_sim a D g
        (levelMmax b n) (levelGV b n) (levelGH b n))).biUnion
        (heavyNetFiber b n hv.2.1) := by
  intro k_sim d_sim a D g c hc
  unfold badTupleSet at hc
  simp only [hv, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  obtain ⟨m, d_anc, w_sim, hd_anc, Hsim, V_L, hM, hStr, hLoc, hSim⟩ := hc
  have hn4 : 4 ≤ n := by unfold N_pack at hn; omega
  have hspec := codeHam_spec hn4 c
  have hg_unit : (star (codeGroundVec n c) ⬝ᵥ (codeGroundVec n c)).re = 1 := hspec.2.2.2.1
  have hγ : γBlock ≤ spectralGap (codeHam n c).matrix := hspec.2.2.2.2.2.1
  have hJ_pos : 0 < levelJmax b n := by
    unfold levelJmax
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hGV1 : 1 ≤ levelGV b n := by unfold levelGV; omega
  have hGH1 : 1 ≤ levelGH b n := by unfold levelGH; omega
  obtain ⟨pt, hpt⟩ := exists_net_point_of_simulates
    hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 hGV1 hGH1 hd_anc hJ_pos hg_unit hM hStr hLoc hSim
  have hk_le : k_sim ≤ b := Nat.lt_succ_iff.mp tup.1.isLt
  have hd_le : d_sim ≤ b := Nat.lt_succ_iff.mp tup.2.1.isLt
  have ha_le : a ≤ b := Nat.lt_succ_iff.mp tup.2.2.1.isLt
  have hD_le : D ≤ b := Nat.lt_succ_iff.mp tup.2.2.2.1.isLt
  have hg_le : g ≤ b := Nat.lt_succ_iff.mp tup.2.2.2.2.isLt
  have hepsV := level_epsV_bound (n := n) hb hd_le ha_le
  have hkap := level_kappa_bound hb hn hk_le hd_le hD_le hg_le hγ
  dsimp only at hkap
  have hlow : 1 / (2 * (b : ℝ)) ≤
      Real.sqrt (∑ p : NetSampleIdx pt,
        ‖star (codeGroundVec n c) ⬝ᵥ netDecodedVec hv.2.1 (levelJmax b n) pt p‖ ^ 2) := by
    have hring : 1 - (1 - 1 / (b : ℝ)) - 1 / (4 * (b : ℝ)) - 1 / (4 * (b : ℝ)) =
        1 / (2 * (b : ℝ)) := by ring
    have h1 : 1 / (2 * (b : ℝ)) ≤
        1 - (1 - 1 / (b : ℝ)) -
          2 * Real.sqrt (2 * ((levelMmax b n : ℝ) *
            (2 * ((d_sim ^ (k_sim * g ^ D) : ℕ) : ℝ) * levelJmax b n / (levelGH b n : ℝ))) /
              spectralGap (codeHam n c).matrix) -
          (n : ℝ) * (4 * ((d_sim ^ a : ℕ) : ℝ) / (levelGV b n : ℝ)) := by
      linarith [hepsV, hkap, hring]
    exact le_trans h1 hpt
  have hsq : 1 / (4 * (b : ℝ) ^ 2) ≤
      ∑ p : NetSampleIdx pt,
        ‖star (codeGroundVec n c) ⬝ᵥ netDecodedVec hv.2.1 (levelJmax b n) pt p‖ ^ 2 := by
    have hb_nn : (0 : ℝ) ≤ 1 / (2 * (b : ℝ)) := by positivity
    have hpow := pow_le_pow_left₀ hb_nn hlow 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hpow
    have hrew : (1 / (2 * (b : ℝ))) ^ 2 = 1 / (4 * (b : ℝ) ^ 2) := by ring
    rwa [hrew] at hpow
  refine Finset.mem_biUnion.mpr ⟨pt, Finset.mem_univ pt, ?_⟩
  simp only [heavyNetFiber, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hsq

lemma card_heavyNetFiber_le {b n k_sim d_sim a D g : ℕ} (hb : 2 ≤ b) (hn : N_pack ≤ n)
    (hd : 2 ≤ d_sim)
    (hov_small : (1 - cOverlap) ^ (Nat.log 2 n / 2) ≤ 1 / (8 * (b : ℝ) ^ 2))
    (pt : DiluterNetType n k_sim d_sim a D g (levelMmax b n) (levelGV b n) (levelGH b n)) :
    (heavyNetFiber b n hd pt).card ≤ 8 * b ^ 2 := by
  let S_fib := heavyNetFiber b n hd pt
  let K := S_fib.card
  let eFib : Fin K ≃ {c // c ∈ S_fib} := S_fib.equivFin.symm
  let g_fam : Fin K → UniformWord 2 n → ℂ := fun u => codeGroundVec n (eFib u).1
  have hn4 : 4 ≤ n := by unfold N_pack at hn; omega
  have hg_unit : ∀ u : Fin K, (star (g_fam u) ⬝ᵥ g_fam u).re = 1 :=
    fun u => (codeHam_spec hn4 (eFib u).1).2.2.2.1
  let η_ov : ℝ := (1 - cOverlap) ^ (Nat.log 2 n / 2)
  have hη_nn : 0 ≤ η_ov := by
    dsimp [η_ov]
    exact pow_nonneg (by norm_num [cOverlap]) _
  have hov : ∀ u v : Fin K, u ≠ v → ‖star (g_fam u) ⬝ᵥ g_fam v‖ ≤ η_ov := by
    intro u v huv
    have hne : (eFib u).1 ≠ (eFib v).1 := fun h => huv (eFib.injective (Subtype.ext h))
    exact (codeGroundVec_packing_and_overlap hn).2.2.2 (eFib u).1 (eFib v).1 hne
  have hheavy : ∀ u : Fin K,
      1 / (4 * (b : ℝ) ^ 2) ≤
        ∑ p : NetSampleIdx pt,
          ‖star (g_fam u) ⬝ᵥ netDecodedVec hd (levelJmax b n) pt p‖ ^ 2 := by
    intro u
    have hmem := (eFib u).2
    simp only [S_fib, heavyNetFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  have hgram := gram_collision_bound
    (netDecodedVec hd (levelJmax b n) pt)
    (netDecodedSum_le_one hd (levelJmax b n) pt)
    g_fam hg_unit hη_nn hov hheavy
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hmul_ov : (K : ℝ) * η_ov ≤ (K : ℝ) * (1 / (8 * (b : ℝ) ^ 2)) :=
    mul_le_mul_of_nonneg_left hov_small hK_nn
  have hring_K : (K : ℝ) * (1 / (4 * (b : ℝ) ^ 2)) - (K : ℝ) * (1 / (8 * (b : ℝ) ^ 2)) =
      (K : ℝ) * (1 / (8 * (b : ℝ) ^ 2)) := by ring
  have hK_div : (K : ℝ) * (1 / (8 * (b : ℝ) ^ 2)) ≤ 1 := by
    linarith [hgram, hmul_ov, hring_K]
  have hb_pos : (0 : ℝ) < 8 * (b : ℝ) ^ 2 := by positivity
  have hK_real : (K : ℝ) ≤ ((8 * b ^ 2 : ℕ) : ℝ) := by
    have h1 : (K : ℝ) ≤ 8 * (b : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hK_div (le_of_lt hb_pos)
      have hrew : (K : ℝ) * (1 / (8 * (b : ℝ) ^ 2)) * (8 * (b : ℝ) ^ 2) = (K : ℝ) := by
        field_simp
      rwa [hrew, one_mul] at this
    simpa [Nat.cast_mul, Nat.cast_pow] using h1
  exact Nat.cast_le.mp hK_real

/-! ## Section 3: Power-of-`2` Net Counting and Level Threshold `N_level b` -/

lemma card_diluterNetType_pow2_le {b n : ℕ} (hb : 2 ≤ b) (hn : N_pack ≤ n)
    (hn_base : 2560 * b ^ 3 * b ^ kHatMax b + 32 * b * b ^ b + b + kHatMax b + 10 ≤ n)
    (tup : LevelBox b) :
    let k_sim := tup.1.val
    let d_sim := tup.2.1.val
    let a := tup.2.2.1.val
    let D := tup.2.2.2.1.val
    let g := tup.2.2.2.2.val
    let E_max := (2 + b + 2 * (b ^ b * b ^ b)) * n + expCoeffH b * levelMmax b n
    Fintype.card (DiluterNetType n k_sim d_sim a D g
      (levelMmax b n) (levelGV b n) (levelGH b n)) ≤
      2 ^ ((2 * (b + 3) * Nat.log 2 n) * E_max) := by
  intro k_sim d_sim a D g E_max
  have hk_le : k_sim ≤ b := Nat.lt_succ_iff.mp tup.1.isLt
  have hd_le : d_sim ≤ b := Nat.lt_succ_iff.mp tup.2.1.isLt
  have ha_le : a ≤ b := Nat.lt_succ_iff.mp tup.2.2.1.isLt
  have hD_le : D ≤ b := Nat.lt_succ_iff.mp tup.2.2.2.1.isLt
  have hg_le : g ≤ b := Nat.lt_succ_iff.mp tup.2.2.2.2.isLt
  let k_hat := k_sim * g ^ D
  have hk_hat : k_hat ≤ kHatMax b := kHat_le_kHatMax hb hk_le hD_le hg_le
  have hn1 : 1 ≤ n := by omega
  have hM_n2 : levelMmax b n ≤ n ^ 2 :=
    le_trans (Nat.div_le_self _ _) (codeGroundVec_packing_and_overlap hn).2.1
  -- Bound every base in `card_diluterNetType_le` by `n ^ (b + 3)`:
  let N_wire := a * n + k_hat * levelMmax b n
  have hbase1 : N_wire + 1 ≤ n ^ (b + 3) := by
    have hn_le_n2 : n ≤ n ^ 2 := by nlinarith
    have h1 : N_wire + 1 ≤ (b + kHatMax b + 1) * n ^ 2 := by
      have ha_n : a * n ≤ b * n ^ 2 :=
        le_trans (Nat.mul_le_mul_right n ha_le) (Nat.mul_le_mul_left b hn_le_n2)
      have hk_M : k_hat * levelMmax b n ≤ kHatMax b * n ^ 2 := Nat.mul_le_mul hk_hat hM_n2
      have h2 : 1 ≤ n ^ 2 := by nlinarith
      dsimp [N_wire]; linarith
    have hcoeff : b + kHatMax b + 1 ≤ n := by omega
    calc N_wire + 1
        ≤ n * n ^ 2 := le_trans h1 (Nat.mul_le_mul_right (n ^ 2) hcoeff)
      _ = n ^ 3 := by ring
      _ ≤ n ^ (b + 3) := Nat.pow_le_pow_right hn1 (by omega)
  have hbase2 : d_sim ^ a + 1 ≤ n ^ (b + 3) := by
    have hda : d_sim ^ a ≤ b ^ b :=
      le_trans (Nat.pow_le_pow_left hd_le a) (Nat.pow_le_pow_right (by omega) ha_le)
    have hbb_le : b ^ b + 1 ≤ n := by
      have : 1 * b ^ b ≤ 32 * b * b ^ b :=
        Nat.mul_le_mul_right (b ^ b) (by omega)
      omega
    calc d_sim ^ a + 1 ≤ n := le_trans (Nat.add_le_add_right hda 1) hbb_le
      _ = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ (b + 3) := Nat.pow_le_pow_right hn1 (by omega)
  have hbase3 : 2 * levelGV b n + 1 ≤ n ^ (b + 3) := by
    have h1 : 2 * levelGV b n + 1 ≤ (32 * b * b ^ b + 3) * n := by
      unfold levelGV; nlinarith
    have hcoeff : 32 * b * b ^ b + 3 ≤ n := by omega
    calc 2 * levelGV b n + 1
        ≤ n * n := le_trans h1 (Nat.mul_le_mul_right n hcoeff)
      _ = n ^ 2 := (sq n).symm
      _ ≤ n ^ (b + 3) := Nat.pow_le_pow_right hn1 (by omega)
  have hbase4 : 2 * levelGH b n + 1 ≤ n ^ (b + 3) := by
    have hpow_pos : 1 ≤ n ^ (b + 2) := Nat.one_le_pow _ _ hn1
    have h1 : 2 * levelGH b n + 1 ≤ (2560 * b ^ 3 * b ^ kHatMax b + 3) * n ^ (b + 2) := by
      unfold levelGH; linarith
    have hcoeff : 2560 * b ^ 3 * b ^ kHatMax b + 3 ≤ n := by omega
    calc 2 * levelGH b n + 1
        ≤ n * n ^ (b + 2) := le_trans h1 (Nat.mul_le_mul_right (n ^ (b + 2)) hcoeff)
      _ = n ^ (b + 3) := by rw [← Nat.pow_succ']
  -- Bound `n ^ (b + 3) ≤ 2 ^ (2 * (b + 3) * Nat.log 2 n)`:
  let B := 2 ^ (2 * (b + 3) * Nat.log 2 n)
  have hlog_ge1 : 1 ≤ Nat.log 2 n := by
    have hk64 : 64 ≤ packK n := (packing_params_bounds hn).1
    unfold packK at hk64; omega
  have hn_pow2 : n ^ (b + 3) ≤ B := by
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hn_le2 : n ≤ 2 ^ (2 * Nat.log 2 n) :=
      le_trans (le_of_lt hlt) (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc n ^ (b + 3)
        ≤ (2 ^ (2 * Nat.log 2 n)) ^ (b + 3) := Nat.pow_le_pow_left hn_le2 (b + 3)
      _ = B := by dsimp [B]; rw [← Nat.pow_mul]; ring_nf
  have hb1 : N_wire + 1 ≤ B := le_trans hbase1 hn_pow2
  have hb2 : d_sim ^ a + 1 ≤ B := le_trans hbase2 hn_pow2
  have hb3 : 2 * levelGV b n + 1 ≤ B := le_trans hbase3 hn_pow2
  have hb4 : 2 * levelGH b n + 1 ≤ B := le_trans hbase4 hn_pow2
  -- Combine the 6 factors in `card_diluterNetType_le`:
  let E_cur := 1 + (a * n + n + 2 * (d_sim ^ a * d_sim ^ a) * n +
      k_hat * levelMmax b n + 2 * (d_sim ^ k_hat * d_sim ^ k_hat) * levelMmax b n)
  have hcard := card_diluterNetType_le n k_sim d_sim a D g
    (levelMmax b n) (levelGV b n) (levelGH b n)
  dsimp only at hcard
  have hprod_B :
      (N_wire + 1) *
        ((N_wire + 1) ^ (a * n) *
          (d_sim ^ a + 1) ^ n *
          (2 * levelGV b n + 1) ^ (2 * (d_sim ^ a * d_sim ^ a) * n) *
          (N_wire + 1) ^ (k_hat * levelMmax b n) *
          (2 * levelGH b n + 1) ^ (2 * (d_sim ^ k_hat * d_sim ^ k_hat) * levelMmax b n)) ≤
      B ^ E_cur := by
    have p1 : N_wire + 1 ≤ B ^ 1 := by simpa using hb1
    have p2 : (N_wire + 1) ^ (a * n) ≤ B ^ (a * n) := Nat.pow_le_pow_left hb1 _
    have p3 : (d_sim ^ a + 1) ^ n ≤ B ^ n := Nat.pow_le_pow_left hb2 _
    have p4 : (2 * levelGV b n + 1) ^ (2 * (d_sim ^ a * d_sim ^ a) * n) ≤
        B ^ (2 * (d_sim ^ a * d_sim ^ a) * n) := Nat.pow_le_pow_left hb3 _
    have p5 : (N_wire + 1) ^ (k_hat * levelMmax b n) ≤ B ^ (k_hat * levelMmax b n) :=
      Nat.pow_le_pow_left hb1 _
    have p6 : (2 * levelGH b n + 1) ^ (2 * (d_sim ^ k_hat * d_sim ^ k_hat) * levelMmax b n) ≤
        B ^ (2 * (d_sim ^ k_hat * d_sim ^ k_hat) * levelMmax b n) := Nat.pow_le_pow_left hb4 _
    have hinner := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul p2 p3) p4) p5) p6
    have htot := Nat.mul_le_mul p1 hinner
    have hpow_eq : B ^ 1 * (B ^ (a * n) * B ^ n * B ^ (2 * (d_sim ^ a * d_sim ^ a) * n) *
        B ^ (k_hat * levelMmax b n) *
        B ^ (2 * (d_sim ^ k_hat * d_sim ^ k_hat) * levelMmax b n)) = B ^ E_cur := by
      dsimp [E_cur]
      simp only [Nat.pow_add, Nat.mul_assoc]
    rwa [hpow_eq] at htot
  have hE_le : E_cur ≤ E_max := by
    have hda : d_sim ^ a ≤ b ^ b :=
      le_trans (Nat.pow_le_pow_left hd_le a) (Nat.pow_le_pow_right (by omega) ha_le)
    have hdk : d_sim ^ k_hat ≤ b ^ kHatMax b :=
      le_trans (Nat.pow_le_pow_left hd_le k_hat) (Nat.pow_le_pow_right (by omega) hk_hat)
    have hda2 : d_sim ^ a * d_sim ^ a ≤ b ^ b * b ^ b := Nat.mul_le_mul hda hda
    have hdk2 : d_sim ^ k_hat * d_sim ^ k_hat ≤ b ^ kHatMax b * b ^ kHatMax b :=
      Nat.mul_le_mul hdk hdk
    have hn_part : 1 + (a * n + n + 2 * (d_sim ^ a * d_sim ^ a) * n) ≤
        (2 + b + 2 * (b ^ b * b ^ b)) * n := by
      have h1 : a * n ≤ b * n := Nat.mul_le_mul_right n ha_le
      have h2 : 2 * (d_sim ^ a * d_sim ^ a) * n ≤ 2 * (b ^ b * b ^ b) * n :=
        Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hda2)
      linarith
    have hM_part : k_hat * levelMmax b n + 2 * (d_sim ^ k_hat * d_sim ^ k_hat) * levelMmax b n ≤
        expCoeffH b * levelMmax b n := by
      unfold expCoeffH
      have h1 : k_hat * levelMmax b n ≤ kHatMax b * levelMmax b n :=
        Nat.mul_le_mul_right _ hk_hat
      have h2 : 2 * (d_sim ^ k_hat * d_sim ^ k_hat) * levelMmax b n ≤
          2 * (b ^ kHatMax b * b ^ kHatMax b) * levelMmax b n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hdk2)
      linarith
    dsimp [E_cur, E_max]
    linarith
  calc Fintype.card (DiluterNetType n k_sim d_sim a D g
          (levelMmax b n) (levelGV b n) (levelGH b n))
      ≤ B ^ E_cur := le_trans hcard hprod_B
    _ = 2 ^ ((2 * (b + 3) * Nat.log 2 n) * E_cur) := by dsimp [B]; rw [← Nat.pow_mul]
    _ ≤ 2 ^ ((2 * (b + 3) * Nat.log 2 n) * E_max) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hE_le)

lemma exists_level_threshold (b : ℕ) (hb : 2 ≤ b) :
    ∃ N_b : ℕ, N_pack ≤ N_b ∧
      ∀ n : ℕ, N_b ≤ n →
        (badLevelSet b n).card * 2 ^ b ≤ Fintype.card (CodeIdx n) := by
  -- 1. Overlap decay threshold `(1 - cOverlap) ^ (Nat.log 2 n / 2) ≤ 1 / (8 * b ^ 2)`:
  have hpow_zero : Tendsto (fun m : ℕ => (1 - cOverlap) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num [cOverlap]) (by norm_num [cOverlap])
  have hev_ov := hpow_zero.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < 1 / (8 * (b : ℝ) ^ 2)))
  rw [Filter.eventually_atTop] at hev_ov
  obtain ⟨L_ov, hL_ov⟩ := hev_ov
  let N_ov := 2 ^ (2 * L_ov)
  -- 2. Superlinear term-growth threshold `K_lin * n ≤ M0 n`:
  let C_outer : ℕ := (b + 1) ^ 5 * (8 * b ^ 2) * 2 ^ b
  let C_n : ℕ := 2 * (b + 3) * (2 + b + 2 * (b ^ b * b ^ b))
  let K_lin : ℕ := 8192 * (C_outer + C_n + 1)
  have hev_lin := Filter.tendsto_atTop_atTop.mp tendsto_M0_div_n_atTop (K_lin : ℝ)
  obtain ⟨N_lin, hN_lin⟩ := hev_lin
  let N_base := 2560 * b ^ 3 * b ^ kHatMax b + 32 * b * b ^ b + b + kHatMax b + 10
  let N_b := max N_pack (max N_ov (max N_lin N_base))
  refine ⟨N_b, le_max_left _ _, fun n hn => ?_⟩
  have hn_pack : N_pack ≤ n := le_trans (le_max_left _ _) hn
  have hn_ov : N_ov ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_lin : N_lin ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn_base : N_base ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  -- Verify overlap bound:
  have hov_small : (1 - cOverlap) ^ (Nat.log 2 n / 2) ≤ 1 / (8 * (b : ℝ) ^ 2) := by
    have hlog : 2 * L_ov ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn_ov
    exact hL_ov (Nat.log 2 n / 2) (by omega)
  -- Bound each `(badTupleSet b n tup).card`:
  let E_max := (2 + b + 2 * (b ^ b * b ^ b)) * n + expCoeffH b * levelMmax b n
  have htup_card : ∀ tup : LevelBox b,
      (badTupleSet b n tup).card ≤
        (8 * b ^ 2) * 2 ^ ((2 * (b + 3) * Nat.log 2 n) * E_max) := by
    intro tup
    by_cases hv : IsValidLevelTuple tup
    · have hsub := subset_biUnion_heavyNetFiber hb hn_pack tup hv
      calc (badTupleSet b n tup).card
          ≤ ((Finset.univ : Finset (DiluterNetType n tup.1.val tup.2.1.val tup.2.2.1.val
                tup.2.2.2.1.val tup.2.2.2.2.val
                (levelMmax b n) (levelGV b n) (levelGH b n))).biUnion
                (heavyNetFiber b n hv.2.1)).card := Finset.card_le_card hsub
        _ ≤ ∑ pt : DiluterNetType n tup.1.val tup.2.1.val tup.2.2.1.val
                tup.2.2.2.1.val tup.2.2.2.2.val
                (levelMmax b n) (levelGV b n) (levelGH b n),
              (heavyNetFiber b n hv.2.1 pt).card := Finset.card_biUnion_le
        _ ≤ ∑ _pt : DiluterNetType n tup.1.val tup.2.1.val tup.2.2.1.val
                tup.2.2.2.1.val tup.2.2.2.2.val
                (levelMmax b n) (levelGV b n) (levelGH b n),
              (8 * b ^ 2) :=
            Finset.sum_le_sum fun pt _ => card_heavyNetFiber_le hb hn_pack hv.2.1 hov_small pt
        _ = Fintype.card (DiluterNetType n tup.1.val tup.2.1.val tup.2.2.1.val
                tup.2.2.2.1.val tup.2.2.2.2.val
                (levelMmax b n) (levelGV b n) (levelGH b n)) * (8 * b ^ 2) := by simp
        _ = (8 * b ^ 2) * Fintype.card (DiluterNetType n tup.1.val tup.2.1.val tup.2.2.1.val
                tup.2.2.2.1.val tup.2.2.2.2.val
                (levelMmax b n) (levelGV b n) (levelGH b n)) := Nat.mul_comm _ _
        _ ≤ (8 * b ^ 2) * 2 ^ ((2 * (b + 3) * Nat.log 2 n) * E_max) :=
            Nat.mul_le_mul_left _ (card_diluterNetType_pow2_le hb hn_pack hn_base tup)
    · unfold badTupleSet
      simp [hv]
  -- Sum over `tup : LevelBox b`:
  have hbox_card : Fintype.card (LevelBox b) = (b + 1) ^ 5 := by
    simp only [LevelBox, Fintype.card_prod, Fintype.card_fin]
    ring
  have hlevel_pow : (badLevelSet b n).card * 2 ^ b ≤
      2 ^ (C_outer + (2 * (b + 3) * Nat.log 2 n) * E_max) := by
    have hbi : (badLevelSet b n).card ≤
        (b + 1) ^ 5 * ((8 * b ^ 2) * 2 ^ ((2 * (b + 3) * Nat.log 2 n) * E_max)) := by
      unfold badLevelSet
      calc ((Finset.univ : Finset (LevelBox b)).biUnion (badTupleSet b n)).card
          ≤ ∑ tup : LevelBox b, (badTupleSet b n tup).card := Finset.card_biUnion_le
        _ ≤ ∑ _tup : LevelBox b, ((8 * b ^ 2) * 2 ^ ((2 * (b + 3) * Nat.log 2 n) * E_max)) :=
            Finset.sum_le_sum fun tup _ => htup_card tup
        _ = Fintype.card (LevelBox b) *
              ((8 * b ^ 2) * 2 ^ ((2 * (b + 3) * Nat.log 2 n) * E_max)) := by simp
        _ = (b + 1) ^ 5 * ((8 * b ^ 2) * 2 ^ ((2 * (b + 3) * Nat.log 2 n) * E_max)) := by
            rw [hbox_card]
    have hmul := Nat.mul_le_mul_right (2 ^ b) hbi
    have hrew : (b + 1) ^ 5 * ((8 * b ^ 2) * 2 ^ ((2 * (b + 3) * Nat.log 2 n) * E_max)) * 2 ^ b =
        C_outer * 2 ^ ((2 * (b + 3) * Nat.log 2 n) * E_max) := by
      dsimp [C_outer]; ring
    rw [hrew] at hmul
    rw [Nat.pow_add]
    exact le_trans hmul (Nat.mul_le_mul_right _ (le_of_lt Nat.lt_two_pow_self))
  -- Bound the exponent by `(M0 n * Nat.log 2 n) / 2048`:
  have hexp_le : C_outer + (2 * (b + 3) * Nat.log 2 n) * E_max ≤
      (M0 n * Nat.log 2 n) / 2048 := by
    let K_log := Nat.log 2 n
    have hlog_ge1 : 1 ≤ K_log := by
      have hk64 : 64 ≤ packK n := (packing_params_bounds hn_pack).1
      unfold packK at hk64; dsimp [K_log]; omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := by unfold N_pack at hn_pack; omega
      exact_mod_cast this
    have hKlin_M0 : K_lin * n ≤ M0 n := by
      have hdiv := hN_lin n hn_lin
      have hreal : (K_lin : ℝ) * (n : ℝ) ≤ (M0 n : ℝ) := (le_div_iff₀ hn_pos).mp hdiv
      exact_mod_cast hreal
    have hpart1 : 8192 * (C_outer + C_n * n * K_log) ≤ M0 n * K_log := by
      have hn1_ge : 1 ≤ n := by unfold N_pack at hn_pack; omega
      have h1 : 1 ≤ n * K_log := by nlinarith
      have h2 : C_outer + C_n * n * K_log ≤ (C_outer + C_n + 1) * (n * K_log) := by nlinarith
      calc 8192 * (C_outer + C_n * n * K_log)
          ≤ 8192 * ((C_outer + C_n + 1) * (n * K_log)) := Nat.mul_le_mul_left 8192 h2
        _ = (K_lin * n) * K_log := by dsimp [K_lin]; ring
        _ ≤ M0 n * K_log := Nat.mul_le_mul_right K_log hKlin_M0
    have hpart2 : 8192 * (2 * (b + 3) * expCoeffH b * levelMmax b n * K_log) ≤ M0 n * K_log := by
      have hdiv_le : dilRatio b * levelMmax b n ≤ M0 n := Nat.mul_div_le (M0 n) (dilRatio b)
      have hrew : 8192 * (2 * (b + 3) * expCoeffH b * levelMmax b n * K_log) =
          (dilRatio b * levelMmax b n) * K_log := by
        dsimp [dilRatio]; ring
      rw [hrew]
      exact Nat.mul_le_mul_right K_log hdiv_le
    have hsplit : C_outer + (2 * (b + 3) * K_log) * E_max =
        (C_outer + C_n * n * K_log) + (2 * (b + 3) * expCoeffH b * levelMmax b n * K_log) := by
      dsimp [E_max, C_n]; ring
    change C_outer + (2 * (b + 3) * K_log) * E_max ≤ (M0 n * K_log) / 2048
    rw [hsplit]
    omega
  exact le_trans hlevel_pow
    (le_trans (Nat.pow_le_pow_right (by norm_num) hexp_le)
      (codeGroundVec_packing_and_overlap hn_pack).2.2.1)

open Classical in
/-- Threshold `N_level b` above which `(badLevelSet b n).card * 2 ^ b ≤ Fintype.card (CodeIdx n)`. -/
def N_level (b : ℕ) : ℕ :=
  if hb : 2 ≤ b then Classical.choose (exists_level_threshold b hb) else N_pack

lemma badLevelSet_card_le {b n : ℕ} (hb : 2 ≤ b) (hn : N_level b ≤ n) :
    (badLevelSet b n).card * 2 ^ b ≤ Fintype.card (CodeIdx n) := by
  unfold N_level at hn
  simp only [hb, ↓reduceDIte] at hn
  exact (Classical.choose_spec (exists_level_threshold b hb)).2 n hn

/-! ## Section 4: Finite Geometric Union Bound and Selection of `selectedCode n` -/

lemma sum_half_pow_Ico_two (k : ℕ) :
    (∑ b ∈ Finset.Ico 2 (2 + k), (1 / 2 : ℝ) ^ b) = 1 / 2 - (1 / 2 : ℝ) ^ (1 + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have htop : 2 + (k + 1) = (2 + k) + 1 := by omega
    rw [htop, Finset.sum_Ico_succ_top (by omega : 2 ≤ 2 + k), ih]
    have hexp : 1 + (k + 1) = (1 + k) + 1 := by omega
    rw [hexp, pow_succ, show 2 + k = (1 + k) + 1 from by omega, pow_succ]
    ring

lemma sum_half_pow_Icc_le_half (n : ℕ) :
    (∑ b ∈ Finset.Icc 2 n, (1 / 2 : ℝ) ^ b) ≤ 1 / 2 := by
  have hsub : Finset.Icc 2 n ⊆ Finset.Ico 2 (2 + n) := by
    intro b hb
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hb ⊢
    omega
  calc (∑ b ∈ Finset.Icc 2 n, (1 / 2 : ℝ) ^ b)
      ≤ ∑ b ∈ Finset.Ico 2 (2 + n), (1 / 2 : ℝ) ^ b :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = 1 / 2 - (1 / 2 : ℝ) ^ (1 + n) := sum_half_pow_Ico_two n
    _ ≤ 1 / 2 := by
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 + n) := by positivity
        linarith

open Classical in
def activeLevels (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter fun b => N_level b ≤ n

open Classical in
lemma exists_good_code (n : ℕ) :
    ∃ c : CodeIdx n, ∀ b ∈ activeLevels n, c ∉ badLevelSet b n := by
  let U_bad := (activeLevels n).biUnion fun b => badLevelSet b n
  have hcard_lt : U_bad.card < Fintype.card (CodeIdx n) := by
    have hpos_card : 0 < Fintype.card (CodeIdx n) :=
      @Fintype.card_pos _ _ (codeIdx_nonempty n)
    have hpos_real : (0 : ℝ) < (Fintype.card (CodeIdx n) : ℝ) := by exact_mod_cast hpos_card
    have hbi_le : (U_bad.card : ℝ) ≤
        ∑ b ∈ activeLevels n, ((badLevelSet b n).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le : U_bad.card ≤ _)
    have hterm_le : ∀ b ∈ activeLevels n,
        ((badLevelSet b n).card : ℝ) ≤ (Fintype.card (CodeIdx n) : ℝ) * (1 / 2 : ℝ) ^ b := by
      intro b hb
      simp only [activeLevels, Finset.mem_filter, Finset.mem_Icc] at hb
      have hnat := badLevelSet_card_le hb.1.1 hb.2
      have hreal : ((badLevelSet b n).card : ℝ) * (2 : ℝ) ^ b ≤
          (Fintype.card (CodeIdx n) : ℝ) := by exact_mod_cast hnat
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
      calc ((badLevelSet b n).card : ℝ)
          ≤ (Fintype.card (CodeIdx n) : ℝ) / (2 : ℝ) ^ b := (le_div_iff₀ h2pos).mpr hreal
        _ = (Fintype.card (CodeIdx n) : ℝ) * (1 / 2 : ℝ) ^ b := by
            rw [div_eq_mul_inv, ← inv_pow, one_div]
    have hsum_le :
        (U_bad.card : ℝ) < (Fintype.card (CodeIdx n) : ℝ) := by
      calc (U_bad.card : ℝ)
          ≤ ∑ b ∈ activeLevels n, ((badLevelSet b n).card : ℝ) := hbi_le
        _ ≤ ∑ b ∈ activeLevels n, (Fintype.card (CodeIdx n) : ℝ) * (1 / 2 : ℝ) ^ b :=
            Finset.sum_le_sum hterm_le
        _ = (Fintype.card (CodeIdx n) : ℝ) * ∑ b ∈ activeLevels n, (1 / 2 : ℝ) ^ b := by
            rw [← Finset.mul_sum]
        _ ≤ (Fintype.card (CodeIdx n) : ℝ) * ∑ b ∈ Finset.Icc 2 n, (1 / 2 : ℝ) ^ b :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => by positivity)
              (le_of_lt hpos_real)
        _ ≤ (Fintype.card (CodeIdx n) : ℝ) * (1 / 2) :=
            mul_le_mul_of_nonneg_left (sum_half_pow_Icc_le_half n) (le_of_lt hpos_real)
        _ < (Fintype.card (CodeIdx n) : ℝ) := by linarith
    exact_mod_cast hsum_le
  have hne : ((Finset.univ : Finset (CodeIdx n)) \ U_bad).Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h_empty
    have hle := Finset.card_le_card h_empty
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨c, hc⟩ := hne
  refine ⟨c, fun b hb hmem => ?_⟩
  exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_biUnion.mpr ⟨b, hb, hmem⟩)

open Classical in
/-- Selected codeword at each system size `n : ℕ`. -/
def selectedCode (n : ℕ) : CodeIdx n :=
  Classical.choose (exists_good_code n)

lemma selectedCode_not_bad {b n : ℕ} (hb : 2 ≤ b) (hbn : b ≤ n) (hNn : N_level b ≤ n) :
    selectedCode n ∉ badLevelSet b n := by
  have hact : b ∈ activeLevels n := by
    simp only [activeLevels, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hb, hbn⟩, hNn⟩
  exact Classical.choose_spec (exists_good_code n) b hact

/-! ## Section 5: Proof of `Claim.impossibility_of_constant_unfaithfulness_quantum_dilution` -/

public theorem main_dilution_impossibility :
    Claim.impossibility_of_constant_unfaithfulness_quantum_dilution := by
  let H : (n : ℕ) → LocalHamiltonian 2 n 2 := fun n => codeHam n (selectedCode n)
  let P : (n : ℕ) → UniformOp 2 n := fun n => codeGroundProj n (selectedCode n)
  refine ⟨γBlock, H, P, γBlock_pos, ?_, ?_, ?_⟩
  · -- Structural properties for `4 ≤ n`:
    intro n hn4
    have hspec := codeHam_spec hn4 (selectedCode n)
    exact ⟨hspec.2.1, hspec.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2⟩
  · -- Superlinear term density `(H n).numTerms / n → +∞`:
    have hev : (fun n : ℕ => (M0 n : ℝ) / (n : ℝ)) =ᶠ[atTop]
        (fun n : ℕ => ((H n).numTerms : ℝ) / (n : ℝ)) := by
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      refine ⟨4, fun n hn4 => ?_⟩
      rw [(codeHam_spec hn4 (selectedCode n)).1]
    exact tendsto_M0_div_n_atTop.congr' hev
  · -- Universal impossibility across all fixed locality/encoding/polynomial-strength regimes:
    intro k_sim d_sim a D g hk hd ha hg η δ ε w_sim C_J p_J
      hη_nn hδ_nn hδη_lt hε_nn hεη_lt _hw_nn _hw_lt hCJ_pos M hM_tendsto
    -- Pick level `b ≥ 2` dominating all fixed parameters:
    let μ : ℝ := max (δ + 2 * η) (ε + 2 * η)
    have hμ_lt : μ < 1 := max_lt hδη_lt hεη_lt
    have h1mμ_pos : 0 < 1 - μ := sub_pos.mpr hμ_lt
    obtain ⟨b_err, hb_err⟩ := exists_nat_gt (1 / (1 - μ))
    obtain ⟨b_J, hb_J⟩ := exists_nat_ge C_J
    let b : ℕ :=
      max 2 (max k_sim (max d_sim (max a (max D (max g (max p_J (max b_err b_J)))))))
    have hb2 : 2 ≤ b := le_max_left _ _
    have hk_le : k_sim ≤ b := le_trans (le_max_left _ _) (le_max_right _ _)
    have hd_le : d_sim ≤ b :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have ha_le : a ≤ b :=
      le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hD_le : D ≤ b :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hg_le : g ≤ b :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
    have hpJ_le : p_J ≤ b :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))))))
    have hberr_le : b_err ≤ b :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))))))
    have hbJ_le : b_J ≤ b :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))))))
    have hμ_le : μ ≤ 1 - 1 / (b : ℝ) := by
      have hb_gt : 1 / (1 - μ) < (b : ℝ) :=
        lt_of_lt_of_le hb_err (by exact_mod_cast hberr_le)
      have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
      have h1 : 1 < (b : ℝ) * (1 - μ) := (div_lt_iff₀ h1mμ_pos).mp hb_gt
      have h2 : 1 / (b : ℝ) < 1 - μ := (div_lt_iff₀ hb_pos).mpr (by linarith)
      linarith
    have hδη_le : δ + 2 * η ≤ 1 - 1 / (b : ℝ) := le_trans (le_max_left _ _) hμ_le
    have hεη_le : ε + 2 * η ≤ 1 - 1 / (b : ℝ) := le_trans (le_max_right _ _) hμ_le
    have hCJ_le : C_J ≤ (b : ℝ) := le_trans hb_J (by exact_mod_cast hbJ_le)
    -- Extract threshold `N_M` where `M n ≤ levelMmax b n`:
    have hdil_pos : (0 : ℝ) < 1 / (dilRatio b : ℝ) := by
      have := dilRatio_pos b; positivity
    have hev_M := hM_tendsto.eventually (Iio_mem_nhds hdil_pos)
    rw [Filter.eventually_atTop] at hev_M
    obtain ⟨N_M, hN_M⟩ := hev_M
    let n₀ : ℕ := max N_pack (max b (max (N_level b) N_M))
    refine ⟨n₀, fun n hn m d_anc hd_anc Hsim V hM_le hStr hEta => ?_⟩
    have hn_pack : N_pack ≤ n := le_trans (le_max_left _ _) hn
    have hbn : b ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hNn : N_level b ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
    have hNMn : N_M ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
    have hn4 : 4 ≤ n := by unfold N_pack at hn_pack; omega
    have hnot_bad : selectedCode n ∉ badLevelSet b n := selectedCode_not_bad hb2 hbn hNn
    -- Verify `Hsim.numTerms ≤ levelMmax b n` and `Hsim.HasStrengthBound (levelJmax b n)`:
    have hM_level : Hsim.numTerms ≤ levelMmax b n := by
      have hH_terms : (H n).numTerms = M0 n := (codeHam_spec hn4 (selectedCode n)).1
      have hM0_ge_n : n ≤ M0 n := (codeGroundVec_packing_and_overlap hn_pack).1
      have hM0_pos : (0 : ℝ) < (M0 n : ℝ) := by exact_mod_cast (by omega : 0 < M0 n)
      have hlt : (M n : ℝ) / ((H n).numTerms : ℝ) < 1 / (dilRatio b : ℝ) := hN_M n hNMn
      rw [hH_terms] at hlt
      have hdil_rpos : (0 : ℝ) < (dilRatio b : ℝ) := by exact_mod_cast dilRatio_pos b
      have hmul_lt : (M n : ℝ) * (dilRatio b : ℝ) < (M0 n : ℝ) := by
        have := (div_lt_div_iff₀ hM0_pos hdil_rpos).mp hlt
        linarith
      have hnat_le : M n * dilRatio b ≤ M0 n := le_of_lt (by exact_mod_cast hmul_lt)
      exact le_trans hM_le ((Nat.le_div_iff_mul_le (dilRatio_pos b)).mpr hnat_le)
    have hStr_level : Hsim.HasStrengthBound (levelJmax b n) := by
      intro X hX
      have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hpow_le : (n : ℝ) ^ p_J ≤ (n : ℝ) ^ b := pow_le_pow_right₀ hn1_real hpJ_le
      calc ‖Hsim.term X‖
          ≤ C_J * (n : ℝ) ^ p_J := hStr X hX
        _ ≤ (b : ℝ) * (n : ℝ) ^ b :=
            mul_le_mul hCJ_le hpow_le (by positivity) (by positivity)
    have hP_proj : IsHermitianProjector (P n) :=
      (codeHam_spec hn4 (selectedCode n)).2.2.2.2.2.2.1.2.2.2.2.1
    -- Common contradiction from `IncoherentGapSimulates ... V_L (1 - 1 / b) w_sim`:
    let tup : LevelBox b :=
      (⟨k_sim, Nat.lt_succ_of_le hk_le⟩,
       ⟨d_sim, Nat.lt_succ_of_le hd_le⟩,
       ⟨a, Nat.lt_succ_of_le ha_le⟩,
       ⟨D, Nat.lt_succ_of_le hD_le⟩,
       ⟨g, Nat.lt_succ_of_le hg_le⟩)
    have hv_tup : IsValidLevelTuple tup := ⟨hk, hd, ha, hg⟩
    have hrefute : ∀ {δ₀ : ℝ}, δ₀ + 2 * η ≤ 1 - 1 / (b : ℝ) →
        ¬ IncoherentGapSimulates (H n).matrix (P n) (spectralGap (H n).matrix)
            Hsim.matrix V δ₀ w_sim := by
      intro δ₀ hδ₀_le hSim
      obtain ⟨V_L, hLoc, hSimL⟩ := incoherent_localized_of_etaLocalized hP_proj hEta hSim
      have hSimB := incoherent_mono_delta hδ₀_le hSimL
      have hbad_c : IsBadForTuple b n k_sim d_sim a D g (selectedCode n) :=
        ⟨m, d_anc, w_sim, hd_anc, Hsim, V_L, hM_level, hStr_level, hLoc, hSimB⟩
      have hmem_tup : selectedCode n ∈ badTupleSet b n tup := by
        unfold badTupleSet
        simp only [hv_tup, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hbad_c
      exact hnot_bad (Finset.mem_biUnion.mpr ⟨tup, Finset.mem_univ tup, hmem_tup⟩)
    refine ⟨hrefute hδη_le, fun hCoh => hrefute hεη_le (incoherent_of_coherent hP_proj hCoh)⟩

end
end TruthMines.Results.HamiltonianDilutionImpossibility
