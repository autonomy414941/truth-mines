/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.HorizonJetInduction5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.HorizonJetsAndCalibration
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.KroneckerTorus

/-!
# Universal Exit-Packaging for Smooth 5D Degenerate Hawking Local Rigidity

Proves `hawking_rigidity_conclusion_of_killing_K`: whenever a smooth (`C^∞`) 5D pure-vacuum
mean-degenerate rotating horizon collar `D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂`
admits a subcollar `U = {x ∈ S.collarDomain5 | |S.r_fn (proj4 x)| < r₁}` (`0 < r₁ ≤ S.r₀`) on
which `K = horizonNullGen5` is Killing (`IsKillingField5 horizonNullGen5 g U`), `(U, S.horizonSet5)`
satisfies the complete conclusion of `Claim.smooth_five_dim_subcritical_twist_degenerate_hawking_rigidity`:

1. `IsDegenerateKillingHorizon5 g horizonNullGen5 U S.horizonSet5`;
2. in the rational-resonance regime `¬ (Ω₁ ≠ 0 ∧ Irrational (Ω₂ / Ω₁))`, existence of a primitive
   coprime lattice generator `(p₁, p₂) ∈ ℤ²` (`Int.gcd p₁ p₂ = 1`) and `ω₀ ≠ 0` such that
   `Z = p₁ Z₁ + p₂ Z₂` and `ΦZ θ = rotT2_5 (p₁ θ) (p₂ θ)` form an effective `2π`-periodic `U(1)`
   Killing flow with `K = T - ω₀ • Z`;
3. in the irrational regime `Ω₁ ≠ 0 ∧ Irrational (Ω₂ / Ω₁)` (including arbitrary Liouville ratios),
   Kronecker `T²` density upgrades `ℒ_{Ω₁ Z₁ + Ω₂ Z₂} g = 0` to full `T²` invariance
   `pullbackSym2_5 (rotT2_5 ψ₁ ψ₂) g = g`, making **both** `(Z₁, rotT2_5 · 0)` and
   `(Z₂, rotT2_5 0 ·)` effective `2π`-periodic `U(1)` Killing flows on `U`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff Real Topology

open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

private lemma rotT2_4_two_pi_int_mul (p q : ℤ) (X : Vec4) :
    rotT2_4 (2 * Real.pi * (p : ℝ)) (2 * Real.pi * (q : ℝ)) X = X := by
  have hsin : ∀ z : ℤ, Real.sin (2 * Real.pi * (z : ℝ)) = 0 := by
    intro z
    have h := Real.sin_int_mul_pi (2 * z)
    push_cast at h
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hcos : ∀ z : ℤ, Real.cos (2 * Real.pi * (z : ℝ)) = 1 := by
    intro z
    simpa [mul_comm] using Real.cos_int_mul_two_pi z
  unfold rotT2_4 mkVec4
  ext i
  fin_cases i <;> simp [hcos, hsin]

/-- Helical `2π`-periodic `U(1)` preservation at rational resonances `m₁ Ω₁ + m₂ Ω₂ = 0`. -/
theorem helical_rational_resonance_preserves_periodic_u1_killing
    {Ω₁ Ω₂ : ℝ} {m₁ m₂ : ℤ}
    (hm_ne : m₁ ≠ 0 ∨ m₂ ≠ 0)
    (hres0 : (m₁ : ℝ) * Ω₁ + (m₂ : ℝ) * Ω₂ = 0) :
    ∃ p q : ℤ,
      (p ≠ 0 ∨ q ≠ 0) ∧
      Int.gcd p q = 1 ∧
      m₁ * p + m₂ * q = 0 ∧
      (∀ θ₁ θ₂ ψ : ℝ,
        (m₁ : ℝ) * (θ₁ + (p : ℝ) * ψ) + (m₂ : ℝ) * (θ₂ + (q : ℝ) * ψ) =
          (m₁ : ℝ) * θ₁ + (m₂ : ℝ) * θ₂) ∧
      (∀ x : Vec5, rotT2_5 ((p : ℝ) * (2 * Real.pi)) ((q : ℝ) * (2 * Real.pi)) x = x) ∧
      (∀ s ψ : ℝ, ∀ x : Vec5,
        stationaryFlow5 Ω₁ Ω₂ s (rotT2_5 ((p : ℝ) * ψ) ((q : ℝ) * ψ) x) =
          rotT2_5 ((p : ℝ) * ψ) ((q : ℝ) * ψ) (stationaryFlow5 Ω₁ Ω₂ s x)) ∧
      ((Ω₁ ≠ 0 ∨ Ω₂ ≠ 0) →
        ∃ ω_hel : ℝ, ω_hel ≠ 0 ∧ Ω₁ = (p : ℝ) * ω_hel ∧ Ω₂ = (q : ℝ) * ω_hel) := by
  let g : ℕ := Int.gcd m₁ m₂
  have hg_ne0 : g ≠ 0 := by
    dsimp [g]
    intro hg0
    have ⟨h1, h2⟩ := Int.gcd_eq_zero_iff.mp hg0
    rcases hm_ne with hm1 | hm2
    · exact hm1 h1
    · exact hm2 h2
  have hg_pos : (0 : ℤ) < (g : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hg_ne0
  have hdvd1 : (g : ℤ) ∣ m₁ := Int.gcd_dvd_left m₁ m₂
  have hdvd2 : (g : ℤ) ∣ m₂ := Int.gcd_dvd_right m₁ m₂
  let p : ℤ := m₂ / (g : ℤ)
  let q : ℤ := -(m₁ / (g : ℤ))
  have hm₂_eq : m₂ = p * (g : ℤ) := (Int.ediv_mul_cancel hdvd2).symm
  have hm₁_eq : m₁ = (-q) * (g : ℤ) := by
    dsimp [q]; rw [neg_neg]; exact (Int.ediv_mul_cancel hdvd1).symm
  have hpq_ne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rcases hm_ne with hm1 | hm2
    · apply hm1; rw [hm₁_eq, hboth.2]; simp
    · apply hm2; rw [hm₂_eq, hboth.1]; simp
  have hcoprime : Int.gcd p q = 1 := by
    have h1 : Int.gcd m₁ m₂ = Int.gcd ((-q) * (g : ℤ)) (p * (g : ℤ)) := by
      rw [← hm₁_eq, ← hm₂_eq]
    rw [Int.gcd_mul_right] at h1
    have hnat_abs : (g : ℤ).natAbs = g := Int.natAbs_natCast g
    rw [hnat_abs] at h1
    have h2 : Int.gcd (-q) p = 1 := by
      have hmul : 1 * g = Int.gcd (-q) p * g := by simpa [g] using h1
      exact (Nat.mul_left_inj hg_ne0).mp hmul.symm
    simpa [Int.gcd_comm, Int.gcd_neg] using h2
  have horth_z : m₁ * p + m₂ * q = 0 := by
    rw [hm₁_eq, hm₂_eq]; ring
  have horth_r : (m₁ : ℝ) * (p : ℝ) + (m₂ : ℝ) * (q : ℝ) = 0 := by
    exact_mod_cast horth_z
  refine ⟨p, q, hpq_ne, hcoprime, horth_z, ?_, ?_, ?_, ?_⟩
  · intro θ₁ θ₂ ψ
    calc
      (m₁ : ℝ) * (θ₁ + (p : ℝ) * ψ) + (m₂ : ℝ) * (θ₂ + (q : ℝ) * ψ)
          = ((m₁ : ℝ) * θ₁ + (m₂ : ℝ) * θ₂) + ((m₁ : ℝ) * (p : ℝ) + (m₂ : ℝ) * (q : ℝ)) * ψ := by
            ring
      _ = (m₁ : ℝ) * θ₁ + (m₂ : ℝ) * θ₂ := by rw [horth_r, zero_mul, add_zero]
  · intro x
    unfold rotT2_5
    rw [show (p : ℝ) * (2 * Real.pi) = 2 * Real.pi * (p : ℝ) by ring,
      show (q : ℝ) * (2 * Real.pi) = 2 * Real.pi * (q : ℝ) by ring,
      rotT2_4_two_pi_int_mul, embed4_5_proj4]
  · intro s ψ x
    exact stationaryFlow5_comm_rotT2_5 Ω₁ Ω₂ s ((p : ℝ) * ψ) ((q : ℝ) * ψ) x
  · intro hΩ_ne
    have hg_r_ne : ((g : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hres_pq : (p : ℝ) * Ω₂ = (q : ℝ) * Ω₁ := by
      have h1 : (m₁ : ℝ) = -(q : ℝ) * ((g : ℤ) : ℝ) := by exact_mod_cast hm₁_eq
      have h2 : (m₂ : ℝ) = (p : ℝ) * ((g : ℤ) : ℝ) := by exact_mod_cast hm₂_eq
      rw [h1, h2] at hres0
      have hfac : (-(q : ℝ) * Ω₁ + (p : ℝ) * Ω₂) * ((g : ℤ) : ℝ) = 0 := by linarith
      have := (mul_eq_zero.mp hfac).resolve_right hg_r_ne
      linarith
    rcases hpq_ne with hp_ne | hq_ne
    · have hp_r_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp_ne
      let ω_hel : ℝ := Ω₁ / (p : ℝ)
      have hΩ₁ : Ω₁ = (p : ℝ) * ω_hel := by dsimp [ω_hel]; field_simp [hp_r_ne]
      have hΩ₂ : Ω₂ = (q : ℝ) * ω_hel := by
        dsimp [ω_hel]; field_simp [hp_r_ne]; linarith [hres_pq]
      have hω_ne : ω_hel ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hΩ₁ hΩ₂
        rcases hΩ_ne with h1 | h2 <;> contradiction
      exact ⟨ω_hel, hω_ne, hΩ₁, hΩ₂⟩
    · have hq_r_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq_ne
      let ω_hel : ℝ := Ω₂ / (q : ℝ)
      have hΩ₂ : Ω₂ = (q : ℝ) * ω_hel := by dsimp [ω_hel]; field_simp [hq_r_ne]
      have hΩ₁ : Ω₁ = (p : ℝ) * ω_hel := by
        dsimp [ω_hel]; field_simp [hq_r_ne]; linarith [hres_pq]
      have hω_ne : ω_hel ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hΩ₁ hΩ₂
        rcases hΩ_ne with h1 | h2 <;> contradiction
      exact ⟨ω_hel, hω_ne, hΩ₁, hΩ₂⟩

/-- Subcollar `U(S, r₁) = {x ∈ S.collarDomain5 | |S.r_fn (proj4 x)| < r₁}` around `S.horizonSet5`. -/
def subcollarDomain5 (S : CompactT2HorizonShell3) (r₁ : ℝ) : Set Vec5 :=
  S.collarDomain5 ∩ {x : Vec5 | |S.r_fn (proj4 x)| < r₁}

/-- Linear combination `c₁ • Z₁ + c₂ • Z₂` of the two canonical `T²` generators on `ℝ⁵`. -/
def torusLinGen5 (c₁ c₂ : ℝ) (x : Vec5) : Vec5 :=
  c₁ • torusGen1_5 x + c₂ • torusGen2_5 x

/-- Linear `1`-parameter rotation flow `θ ↦ rotT2_5 (c₁ * θ) (c₂ * θ)` on `ℝ⁵`. -/
def torusLinFlow5 (c₁ c₂ : ℝ) (θ : ℝ) (x : Vec5) : Vec5 :=
  rotT2_5 (c₁ * θ) (c₂ * θ) x

lemma isOpen_subcollarDomain5 (S : CompactT2HorizonShell3) (r₁ : ℝ) :
    IsOpen (subcollarDomain5 S r₁) := by
  have hr_cont : ContinuousOn (fun x : Vec5 => |S.r_fn (proj4 x)|) S.collarDomain5 :=
    continuous_abs.comp_continuousOn
      (S.smooth_r.continuousOn.comp contDiff_proj4.continuous.continuousOn fun _ hx => hx)
  exact hr_cont.isOpen_inter_preimage S.isOpen_collarDomain5 isOpen_Iio

lemma horizonSet5_subset_subcollarDomain5 (S : CompactT2HorizonShell3) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    S.horizonSet5 ⊆ subcollarDomain5 S r₁ := by
  intro x ⟨hx, hr0⟩
  refine ⟨hx, ?_⟩
  change |S.r_fn (proj4 x)| < r₁
  rw [hr0, abs_zero]; exact hr₁

lemma mapsTo_rotT2_5_subcollarDomain5 (S : CompactT2HorizonShell3) (r₁ ψ₁ ψ₂ : ℝ) :
    MapsTo (rotT2_5 ψ₁ ψ₂) (subcollarDomain5 S r₁) (subcollarDomain5 S r₁) := by
  intro x ⟨hx, hxr⟩
  have hproj : proj4 (rotT2_5 ψ₁ ψ₂ x) = rotT2_4 ψ₁ ψ₂ (proj4 x) := by
    simp [rotT2_5, proj4_embed4_5]
  refine ⟨?_, ?_⟩
  · show proj4 (rotT2_5 ψ₁ ψ₂ x) ∈ S.U_shell
    rw [hproj]; exact S.rot_invariant_shell ψ₁ ψ₂ hx
  · change |S.r_fn (proj4 (rotT2_5 ψ₁ ψ₂ x))| < r₁
    rw [hproj, S.rot_invariant_r ψ₁ ψ₂ (proj4 x) hx]; exact hxr

lemma mapsTo_rotT2_5_horizonSet5 (S : CompactT2HorizonShell3) (ψ₁ ψ₂ : ℝ) :
    MapsTo (rotT2_5 ψ₁ ψ₂) S.horizonSet5 S.horizonSet5 := by
  intro x ⟨hx, hxr⟩
  have hproj : proj4 (rotT2_5 ψ₁ ψ₂ x) = rotT2_4 ψ₁ ψ₂ (proj4 x) := by
    simp [rotT2_5, proj4_embed4_5]
  refine ⟨?_, ?_⟩
  · show proj4 (rotT2_5 ψ₁ ψ₂ x) ∈ S.U_shell
    rw [hproj]; exact S.rot_invariant_shell ψ₁ ψ₂ hx
  · rw [hproj, S.rot_invariant_r ψ₁ ψ₂ (proj4 x) hx]; exact hxr

lemma mapsTo_stationaryFlow5_subcollarDomain5 (S : CompactT2HorizonShell3)
    (r₁ Ω₁ Ω₂ s : ℝ) :
    MapsTo (stationaryFlow5 Ω₁ Ω₂ s) (subcollarDomain5 S r₁) (subcollarDomain5 S r₁) := by
  intro x ⟨hx, hxr⟩
  have hproj : proj4 (stationaryFlow5 Ω₁ Ω₂ s x) = rotT2_4 (s * Ω₁) (s * Ω₂) (proj4 x) := by
    simp [stationaryFlow5, proj4_embed4_5]
  refine ⟨?_, ?_⟩
  · show proj4 (stationaryFlow5 Ω₁ Ω₂ s x) ∈ S.U_shell
    rw [hproj]; exact S.rot_invariant_shell _ _ hx
  · change |S.r_fn (proj4 (stationaryFlow5 Ω₁ Ω₂ s x))| < r₁
    rw [hproj, S.rot_invariant_r _ _ (proj4 x) hx]; exact hxr

lemma contDiff_torusLinGen5 (c₁ c₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (torusLinGen5 c₁ c₂) := by
  let e5 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)
  have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec5 => fun μ : Fin 5 => torusLinGen5 c₁ c₂ x μ) := by
    rw [contDiff_pi]
    intro μ
    fin_cases μ
    · change ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec5 => torusLinGen5 c₁ c₂ x 0)
      have hfn : (fun x : Vec5 => torusLinGen5 c₁ c₂ x 0) = fun _ => 0 := by
        ext x; simp [torusLinGen5, torusGen1_5, torusGen2_5]
      rw [hfn]; exact contDiff_const
    · change ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec5 => torusLinGen5 c₁ c₂ x 1)
      have hfn : (fun x : Vec5 => torusLinGen5 c₁ c₂ x 1) = fun x => -c₁ * proj5CLM 2 x := by
        ext x; simp [torusLinGen5, torusGen1_5, torusGen2_5, proj5CLM]
      rw [hfn]; exact contDiff_const.mul (proj5CLM 2).contDiff
    · change ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec5 => torusLinGen5 c₁ c₂ x 2)
      have hfn : (fun x : Vec5 => torusLinGen5 c₁ c₂ x 2) = fun x => c₁ * proj5CLM 1 x := by
        ext x; simp [torusLinGen5, torusGen1_5, torusGen2_5, proj5CLM]
      rw [hfn]; exact contDiff_const.mul (proj5CLM 1).contDiff
    · change ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec5 => torusLinGen5 c₁ c₂ x 3)
      have hfn : (fun x : Vec5 => torusLinGen5 c₁ c₂ x 3) = fun x => -c₂ * proj5CLM 4 x := by
        ext x; simp [torusLinGen5, torusGen1_5, torusGen2_5, proj5CLM]
      rw [hfn]; exact contDiff_const.mul (proj5CLM 4).contDiff
    · change ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec5 => torusLinGen5 c₁ c₂ x 4)
      have hfn : (fun x : Vec5 => torusLinGen5 c₁ c₂ x 4) = fun x => c₂ * proj5CLM 3 x := by
        ext x; simp [torusLinGen5, torusGen1_5, torusGen2_5, proj5CLM]
      rw [hfn]; exact contDiff_const.mul (proj5CLM 3).contDiff
  exact e5.symm.contDiff.comp hpi

lemma lieDerivMetric5_stationaryGen5_split (Ω₁ Ω₂ : ℝ) (g : Sym2Field5) (x : Vec5)
    (μ ν : Fin 5) :
    lieDerivMetric5 (stationaryGen5 Ω₁ Ω₂) g x μ ν =
      pderiv5 0 (fun z => g z μ ν) x + lieDerivMetric5 (torusLinGen5 Ω₁ Ω₂) g x μ ν := by
  have hdiff_tor : ∀ σ : Fin 5, DifferentiableAt ℝ (fun z => torusLinGen5 Ω₁ Ω₂ z σ) x :=
    fun σ => ((proj5CLM σ).contDiff.comp (contDiff_torusLinGen5 Ω₁ Ω₂)).contDiffAt.differentiableAt (by simp)
  have hpT : ∀ (α σ : Fin 5),
      pderiv5 α (fun z => stationaryGen5 Ω₁ Ω₂ z σ) x =
        pderiv5 α (fun z => torusLinGen5 Ω₁ Ω₂ z σ) x := by
    intro α σ
    have hfn : (fun z : Vec5 => stationaryGen5 Ω₁ Ω₂ z σ) =
        fun z => torusLinGen5 Ω₁ Ω₂ z σ + basisVec5 0 σ := by
      ext z; simp [stationaryGen5, horizonNullGen5, torusLinGen5]; ring
    unfold pderiv5
    rw [hfn, partialAlong_add basisVec5 (hdiff_tor σ) (differentiableAt_const (basisVec5 0 σ)) α,
        partialAlong_const, add_zero]
  have hT_apply : ∀ σ : Fin 5,
      stationaryGen5 Ω₁ Ω₂ x σ = horizonNullGen5 x σ + torusLinGen5 Ω₁ Ω₂ x σ := by
    intro σ; simp [stationaryGen5, torusLinGen5, add_assoc]
  unfold lieDerivMetric5
  simp only [hpT, hT_apply, add_mul, Finset.sum_add_distrib]
  have hK0 : (∑ σ : Fin 5, horizonNullGen5 x σ * pderiv5 σ (fun z => g z μ ν) x) =
      pderiv5 0 (fun z => g z μ ν) x := by
    simp [horizonNullGen5, basisVec5, EuclideanSpace.single]
  rw [hK0]
  ring

lemma lieDerivMetric5_torusLinGen5_scale (s_sc c₁ c₂ : ℝ) (g : Sym2Field5) (x : Vec5)
    (μ ν : Fin 5) :
    lieDerivMetric5 (torusLinGen5 (s_sc * c₁) (s_sc * c₂)) g x μ ν =
      s_sc * lieDerivMetric5 (torusLinGen5 c₁ c₂) g x μ ν := by
  have hp1 := pderiv5_torusLinComb_eq (s_sc * c₁) (s_sc * c₂) x
  have hp2 := pderiv5_torusLinComb_eq c₁ c₂ x
  have hp_eq : ∀ α σ : Fin 5,
      pderiv5 α (fun z => torusLinGen5 (s_sc * c₁) (s_sc * c₂) z σ) x =
        s_sc * pderiv5 α (fun z => torusLinGen5 c₁ c₂ z σ) x := by
    intro α σ
    have h1 := congr_fun (congr_fun hp1 σ) α
    have h2 := congr_fun (congr_fun hp2 σ) α
    simp only [Matrix.of_apply] at h1 h2
    unfold torusLinGen5
    rw [h1, h2]
    fin_cases σ <;> fin_cases α <;> simp
  have hv_eq : ∀ σ : Fin 5,
      torusLinGen5 (s_sc * c₁) (s_sc * c₂) x σ = s_sc * torusLinGen5 c₁ c₂ x σ := by
    intro σ; simp [torusLinGen5]; ring
  unfold lieDerivMetric5
  simp only [hp_eq, hv_eq]
  simp only [Fin.sum_univ_five]
  ring

lemma contDiff_uncurry_torusLinFlow5 (c₁ c₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (torusLinFlow5 c₁ c₂)) := by
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec5 => (c₁ * p.1, (c₂ * p.1, p.2))) :=
    (contDiff_const.mul contDiff_fst).prodMk
      ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  exact contDiff_rotT2_5.comp harg

lemma hasDerivAt_torusLinFlow5_zero (c₁ c₂ : ℝ) (y : Vec5) (σ : Fin 5) :
    HasDerivAt (fun θ => torusLinFlow5 c₁ c₂ θ y σ) (torusLinGen5 c₁ c₂ y σ) 0 := by
  have hcos : ∀ c : ℝ, HasDerivAt (fun h : ℝ => Real.cos (c * h)) 0 0 := fun c => by
    have h1 := (Real.hasDerivAt_cos (c * 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul c)
    convert h1 using 1
    · ext h; rfl
    · simp
  have hsin : ∀ c : ℝ, HasDerivAt (fun h : ℝ => Real.sin (c * h)) c 0 := fun c => by
    have h1 := (Real.hasDerivAt_sin (c * 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul c)
    convert h1 using 1
    · ext h; rfl
    · simp
  fin_cases σ
  · change HasDerivAt (fun _ : ℝ => y 0) (c₁ * 0 + c₂ * 0) 0
    simpa using hasDerivAt_const (0 : ℝ) (y 0)
  · change HasDerivAt (fun h : ℝ => Real.cos (c₁ * h) * y 1 - Real.sin (c₁ * h) * y 2)
      (c₁ * (-y 2) + c₂ * 0) 0
    convert ((hcos c₁).mul_const (y 1)).sub ((hsin c₁).mul_const (y 2)) using 1; ring
  · change HasDerivAt (fun h : ℝ => Real.sin (c₁ * h) * y 1 + Real.cos (c₁ * h) * y 2)
      (c₁ * (y 1) + c₂ * 0) 0
    convert ((hsin c₁).mul_const (y 1)).add ((hcos c₁).mul_const (y 2)) using 1; ring
  · change HasDerivAt (fun h : ℝ => Real.cos (c₂ * h) * y 3 - Real.sin (c₂ * h) * y 4)
      (c₁ * 0 + c₂ * (-y 4)) 0
    convert ((hcos c₂).mul_const (y 3)).sub ((hsin c₂).mul_const (y 4)) using 1; ring
  · change HasDerivAt (fun h : ℝ => Real.sin (c₂ * h) * y 3 + Real.cos (c₂ * h) * y 4)
      (c₁ * 0 + c₂ * (y 3)) 0
    convert ((hsin c₂).mul_const (y 3)).add ((hcos c₂).mul_const (y 4)) using 1; ring

lemma pullbackSym2_5_torusLinFlow5_eq_of_isKilling
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (c₁ c₂ : ℝ)
    (hmaps : ∀ θ : ℝ, MapsTo (torusLinFlow5 c₁ c₂ θ) U U)
    (hKill : IsKillingField5 (torusLinGen5 c₁ c₂) g U) :
    ∀ θ : ℝ, ∀ x ∈ U, pullbackSym2_5 (torusLinFlow5 c₁ c₂ θ) g x = g x := by
  refine pullbackSym2_5_eq_of_isKillingField5 hOpen hg
    (fun θ => ((contDiff_uncurry_torusLinFlow5 c₁ c₂).comp
      (contDiff_const.prodMk contDiff_id)).contDiffOn)
    hmaps
    (fun x _ => by simp [torusLinFlow5, rotT2_5_zero])
    (fun s₁ s₂ x => by
      simp only [torusLinFlow5, mul_add]
      exact rotT2_5_add (c₁ * s₁) (c₂ * s₁) (c₁ * s₂) (c₂ * s₂) x)
    (fun y _ σ => hasDerivAt_torusLinFlow5_zero c₁ c₂ y σ)
    (fun y _ σ α => hasDerivAt_jacobian_rotT2_5_zero c₁ c₂ y σ α)
    hKill

lemma isKillingField5_torusLinGen5_of_pullback
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (c₁ c₂ : ℝ)
    (hpb : ∀ θ : ℝ, ∀ x ∈ U, pullbackSym2_5 (torusLinFlow5 c₁ c₂ θ) g x = g x) :
    IsKillingField5 (torusLinGen5 c₁ c₂) g U := by
  intro x hx μ ν
  have hJ0 : jacobianMat5 (torusLinFlow5 c₁ c₂ 0) x = 1 := by
    ext σ α
    change jacobianMat5 (rotT2_5 (c₁ * 0) (c₂ * 0)) x σ α = (1 : Matrix (Fin 5) (Fin 5) ℝ) σ α
    rw [jacobianMat5_rotT2_5_eq]
    fin_cases σ <;> fin_cases α <;> simp
  have hΦ0 : torusLinFlow5 c₁ c₂ 0 x = x := by simp [torusLinFlow5, rotT2_5_zero]
  have hγ_d : HasDerivAt (fun θ : ℝ => torusLinFlow5 c₁ c₂ θ x) (torusLinGen5 c₁ c₂ x) 0 :=
    hasDerivAt_vec5_of_coords fun σ => hasDerivAt_torusLinFlow5_zero c₁ c₂ x σ
  have hg_d : ∀ α β : Fin 5,
      HasDerivAt (fun θ : ℝ => g (torusLinFlow5 c₁ c₂ θ x) α β)
        (∑ σ : Fin 5, torusLinGen5 c₁ c₂ x σ * pderiv5 σ (fun z => g z α β) x) 0 := by
    intro α β
    have hdf : DifferentiableAt ℝ (fun z => g z α β) (torusLinFlow5 c₁ c₂ 0 x) := by
      rw [hΦ0]; exact ((hg α β).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
    have hc := hasDerivAt_comp_vec5 (γ := fun θ : ℝ => torusLinFlow5 c₁ c₂ θ x) hdf hγ_d
    rwa [hΦ0] at hc
  have hJ_d : ∀ α β : Fin 5,
      HasDerivAt (fun θ : ℝ => jacobianMat5 (torusLinFlow5 c₁ c₂ θ) x α β)
        (pderiv5 β (fun z => torusLinGen5 c₁ c₂ z α) x) 0 :=
    fun α β => hasDerivAt_jacobian_rotT2_5_zero c₁ c₂ x α β
  have hpb_entry : ∀ θ : ℝ,
      pullbackSym2_5 (torusLinFlow5 c₁ c₂ θ) g x μ ν =
        ∑ α : Fin 5, ∑ β : Fin 5,
          g (torusLinFlow5 c₁ c₂ θ x) α β *
            jacobianMat5 (torusLinFlow5 c₁ c₂ θ) x α μ *
            jacobianMat5 (torusLinFlow5 c₁ c₂ θ) x β ν := fun θ =>
    Coordinate.pullback_entry (g (torusLinFlow5 c₁ c₂ θ x))
      (jacobianMat5 (torusLinFlow5 c₁ c₂ θ) x) μ ν
  have hd_lhs : HasDerivAt (fun θ : ℝ => pullbackSym2_5 (torusLinFlow5 c₁ c₂ θ) g x μ ν) 0 0 := by
    have hfn : (fun θ : ℝ => pullbackSym2_5 (torusLinFlow5 c₁ c₂ θ) g x μ ν) = fun _ => g x μ ν := by
      ext θ; exact congr_fun (congr_fun (hpb θ x hx) μ) ν
    rw [hfn]; exact hasDerivAt_const 0 (g x μ ν)
  have hd_rhs : HasDerivAt
      (fun θ : ℝ =>
        ∑ α : Fin 5, ∑ β : Fin 5,
          g (torusLinFlow5 c₁ c₂ θ x) α β *
            jacobianMat5 (torusLinFlow5 c₁ c₂ θ) x α μ *
            jacobianMat5 (torusLinFlow5 c₁ c₂ θ) x β ν)
      (lieDerivMetric5 (torusLinGen5 c₁ c₂) g x μ ν) 0 := by
    have hd_sum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 5))) fun α _ =>
      HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 5))) fun β _ =>
        ((hg_d α β).mul (hJ_d α μ)).mul (hJ_d β ν)
    refine hd_sum.congr_deriv ?_
    have hJ0_entry : ∀ α β : Fin 5,
        jacobianMat5 (torusLinFlow5 c₁ c₂ 0) x α β = if α = β then 1 else 0 := by
      intro α β; rw [hJ0]; rfl
    simp_rw [Pi.mul_apply, hΦ0, hJ0_entry]
    let Dg : Fin 5 → Fin 5 → ℝ := fun α β =>
      ∑ σ : Fin 5, torusLinGen5 c₁ c₂ x σ * pderiv5 σ (fun z => g z α β) x
    let DJ : Fin 5 → Fin 5 → ℝ := fun α β =>
      pderiv5 β (fun z => torusLinGen5 c₁ c₂ z α) x
    change (∑ α : Fin 5, ∑ β : Fin 5,
        ((Dg α β * (if α = μ then 1 else 0) + g x α β * DJ α μ) * (if β = ν then 1 else 0) +
          g x α β * (if α = μ then 1 else 0) * DJ β ν)) =
      Dg μ ν + (∑ σ : Fin 5, g x σ ν * DJ σ μ) + (∑ σ : Fin 5, g x μ σ * DJ σ ν)
    have hinner : ∀ α : Fin 5,
        (∑ β : Fin 5,
          ((Dg α β * (if α = μ then 1 else 0) + g x α β * DJ α μ) * (if β = ν then 1 else 0) +
            g x α β * (if α = μ then 1 else 0) * DJ β ν)) =
          Dg α ν * (if α = μ then 1 else 0) + g x α ν * DJ α μ +
            (if α = μ then 1 else 0) * ∑ β : Fin 5, g x α β * DJ β ν := by
      intro α
      rw [Finset.sum_add_distrib]
      have h1 : (∑ β : Fin 5,
          (Dg α β * (if α = μ then 1 else 0) + g x α β * DJ α μ) * (if β = ν then 1 else 0)) =
          Dg α ν * (if α = μ then 1 else 0) + g x α ν * DJ α μ := by
        simp
      have h2 : (∑ β : Fin 5, g x α β * (if α = μ then 1 else 0) * DJ β ν) =
          (if α = μ then 1 else 0) * ∑ β : Fin 5, g x α β * DJ β ν := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ => by ring
      rw [h1, h2]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have ha1 : (∑ α : Fin 5, Dg α ν * (if α = μ then 1 else 0)) = Dg μ ν := by simp
    have ha3 : (∑ α : Fin 5, (if α = μ then 1 else 0) * ∑ β : Fin 5, g x α β * DJ β ν) =
        ∑ β : Fin 5, g x μ β * DJ β ν := by simp
    rw [ha1, ha3]
  have hfn_eq :
      (fun θ : ℝ => pullbackSym2_5 (torusLinFlow5 c₁ c₂ θ) g x μ ν) =
      fun θ : ℝ =>
        ∑ α : Fin 5, ∑ β : Fin 5,
          g (torusLinFlow5 c₁ c₂ θ x) α β *
            jacobianMat5 (torusLinFlow5 c₁ c₂ θ) x α μ *
            jacobianMat5 (torusLinFlow5 c₁ c₂ θ) x β ν := funext hpb_entry
  rw [hfn_eq] at hd_lhs
  exact (hd_rhs.unique hd_lhs)

lemma lieBracket5_horizonNullGen5_torusLinGen5 (c₁ c₂ : ℝ) (x : Vec5) :
    lieBracket5 horizonNullGen5 (torusLinGen5 c₁ c₂) x = 0 := by
  have hp_const : ∀ (α : Fin 5) (c : ℝ), pderiv5 α (fun _ : Vec5 => c) x = 0 :=
    fun α c => partialAlong_const basisVec5 α c x
  have hpZ := pderiv5_torusLinComb_eq c₁ c₂ x
  ext σ
  unfold lieBracket5 horizonNullGen5
  simp only [WithLp.equiv_symm_apply, hp_const, mul_zero, sub_zero, Fin.sum_univ_five,
    basisVec5, EuclideanSpace.single]
  have h0 := congr_fun (congr_fun hpZ σ) 0
  simp only [Matrix.of_apply] at h0
  unfold torusLinGen5
  fin_cases σ <;> simpa using h0

lemma lieBracket5_stationaryGen5_torusLinGen5 (Ω₁ Ω₂ c₁ c₂ : ℝ) (x : Vec5) :
    lieBracket5 (stationaryGen5 Ω₁ Ω₂) (torusLinGen5 c₁ c₂) x = 0 := by
  have hdiff_tor : ∀ σ : Fin 5, DifferentiableAt ℝ (fun z => torusLinGen5 Ω₁ Ω₂ z σ) x :=
    fun σ => ((proj5CLM σ).contDiff.comp (contDiff_torusLinGen5 Ω₁ Ω₂)).contDiffAt.differentiableAt (by simp)
  have hpT : ∀ (α σ : Fin 5),
      pderiv5 α (fun z => stationaryGen5 Ω₁ Ω₂ z σ) x =
        pderiv5 α (fun z => torusLinGen5 Ω₁ Ω₂ z σ) x := by
    intro α σ
    have hfn : (fun z : Vec5 => stationaryGen5 Ω₁ Ω₂ z σ) =
        fun z => torusLinGen5 Ω₁ Ω₂ z σ + basisVec5 0 σ := by
      ext z; simp [stationaryGen5, horizonNullGen5, torusLinGen5]; ring
    unfold pderiv5
    rw [hfn, partialAlong_add basisVec5 (hdiff_tor σ) (differentiableAt_const (basisVec5 0 σ)) α,
        partialAlong_const, add_zero]
  have hp1 := pderiv5_torusLinComb_eq Ω₁ Ω₂ x
  have hp2 := pderiv5_torusLinComb_eq c₁ c₂ x
  ext σ
  unfold lieBracket5
  simp only [WithLp.equiv_symm_apply, hpT, PiLp.zero_apply]
  have h1 : ∀ α : Fin 5,
      pderiv5 α (fun z => torusLinGen5 Ω₁ Ω₂ z σ) x =
        (Matrix.of fun a b : Fin 5 =>
          pderiv5 b (fun z => (Ω₁ • torusGen1_5 z + Ω₂ • torusGen2_5 z) a) x) σ α :=
    fun _ => rfl
  have h2 : ∀ α : Fin 5,
      pderiv5 α (fun z => torusLinGen5 c₁ c₂ z σ) x =
        (Matrix.of fun a b : Fin 5 =>
          pderiv5 b (fun z => (c₁ • torusGen1_5 z + c₂ • torusGen2_5 z) a) x) σ α :=
    fun _ => rfl
  simp_rw [h1, h2, hp1, hp2]
  fin_cases σ <;>
    simp [Fin.sum_univ_five, stationaryGen5, horizonNullGen5, torusLinGen5,
      torusGen1_5, torusGen2_5, basisVec5, EuclideanSpace.single] <;>
    ring

private lemma exists_int_two_pi_of_cos_eq_one_sin_eq_zero {α : ℝ}
    (hcos : Real.cos α = 1) (hsin : Real.sin α = 0) :
    ∃ m : ℤ, α = (m : ℝ) * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine ⟨m, ?_⟩
    rw [← hk]; push_cast; ring
  · exfalso
    have hc : Real.cos α = -1 := by
      rw [← hk]
      push_cast
      have hrew : (2 * (m : ℝ) + 1) * Real.pi =
          Real.pi + (m : ℝ) * (2 * Real.pi) := by ring
      rw [hrew, Real.cos_add_int_mul_two_pi, Real.cos_pi]
    linarith

lemma isEffectivePeriodicKillingFlow5_of_coprime_killing
    (S : CompactT2HorizonShell3) {g : Sym2Field5} {Ω₁ Ω₂ r₁ : ℝ}
    (hr₁_pos : 0 < r₁)
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) S.collarDomain5)
    {p₁ p₂ : ℤ} (hcop : Int.gcd p₁ p₂ = 1)
    (hKillZ : IsKillingField5 (torusLinGen5 (p₁ : ℝ) (p₂ : ℝ)) g (subcollarDomain5 S r₁)) :
    IsEffectivePeriodicKillingFlow5 g
      (stationaryGen5 Ω₁ Ω₂) (stationaryFlow5 Ω₁ Ω₂)
      (torusLinGen5 (p₁ : ℝ) (p₂ : ℝ)) (torusLinFlow5 (p₁ : ℝ) (p₂ : ℝ))
      (subcollarDomain5 S r₁) S.horizonSet5 where
  isOpen_domain := isOpen_subcollarDomain5 S r₁
  horizon_subset := horizonSet5_subset_subcollarDomain5 S hr₁_pos
  stationary_invariant := fun s => mapsTo_stationaryFlow5_subcollarDomain5 S r₁ Ω₁ Ω₂ s
  smooth_Z := (contDiff_torusLinGen5 (p₁ : ℝ) (p₂ : ℝ)).contDiffOn
  killing_Z := hKillZ
  smooth_flow_Z := (contDiff_uncurry_torusLinFlow5 (p₁ : ℝ) (p₂ : ℝ)).contDiffOn
  flow_mapsTo := fun θ => mapsTo_rotT2_5_subcollarDomain5 S r₁ ((p₁ : ℝ) * θ) ((p₂ : ℝ) * θ)
  horizon_mapsTo := fun θ => mapsTo_rotT2_5_horizonSet5 S ((p₁ : ℝ) * θ) ((p₂ : ℝ) * θ)
  flow_zero := fun x _ => by simp [torusLinFlow5, rotT2_5_zero]
  flow_add := fun θ₁ θ₂ x _ => by
    simp only [torusLinFlow5, mul_add]
    exact rotT2_5_add _ _ _ _ x
  flow_period_two_pi := fun x _ => by
    have hsin : ∀ z : ℤ, Real.sin ((z : ℝ) * (2 * Real.pi)) = 0 := by
      intro z
      have h := Real.sin_int_mul_pi (2 * z)
      push_cast at h
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    have hcos : ∀ z : ℤ, Real.cos ((z : ℝ) * (2 * Real.pi)) = 1 :=
      fun z => Real.cos_int_mul_two_pi z
    ext σ
    fin_cases σ <;>
      simp [torusLinFlow5, rotT2_5, rotT2_4, embed4_5, proj4, mkVec4, hcos, hsin]
  flow_effective_on_horizon := by
    intro θ hθ
    obtain ⟨q, hq_mem, hq_r0, hq12, hq34⟩ := S.principal_orbit_exists
    let x := embed4_5 0 q
    have hx_hor : x ∈ S.horizonSet5 := by
      simpa [x, CompactT2HorizonShell3.horizonSet5] using ⟨hq_mem, hq_r0⟩
    refine ⟨x, hx_hor, ?_⟩
    intro heq
    have hq_rot : rotT2_4 ((p₁ : ℝ) * θ) ((p₂ : ℝ) * θ) q = q := by
      have hp := congr_arg proj4 heq
      simpa [x, torusLinFlow5, rotT2_5, proj4_embed4_5] using hp
    have h0 := congr_arg (fun v : Vec4 => v 0) hq_rot
    have h1 := congr_arg (fun v : Vec4 => v 1) hq_rot
    have h2 := congr_arg (fun v : Vec4 => v 2) hq_rot
    have h3 := congr_arg (fun v : Vec4 => v 3) hq_rot
    simp only [rotT2_4, mkVec4, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h0 h1 h2 h3
    have hsq1 :
        ((Real.cos ((p₁ : ℝ) * θ) - 1) ^ 2 + (Real.sin ((p₁ : ℝ) * θ)) ^ 2) *
          ((q 0) ^ 2 + (q 1) ^ 2) = 0 := by
      have e0 : (Real.cos ((p₁ : ℝ) * θ) - 1) * q 0 - Real.sin ((p₁ : ℝ) * θ) * q 1 = 0 := by
        linarith
      have e1 : Real.sin ((p₁ : ℝ) * θ) * q 0 + (Real.cos ((p₁ : ℝ) * θ) - 1) * q 1 = 0 := by
        linarith
      linear_combination ((Real.cos ((p₁ : ℝ) * θ) - 1) * q 0 - Real.sin ((p₁ : ℝ) * θ) * q 1) * e0 +
        (Real.sin ((p₁ : ℝ) * θ) * q 0 + (Real.cos ((p₁ : ℝ) * θ) - 1) * q 1) * e1
    have hsq2 :
        ((Real.cos ((p₂ : ℝ) * θ) - 1) ^ 2 + (Real.sin ((p₂ : ℝ) * θ)) ^ 2) *
          ((q 2) ^ 2 + (q 3) ^ 2) = 0 := by
      have e2 : (Real.cos ((p₂ : ℝ) * θ) - 1) * q 2 - Real.sin ((p₂ : ℝ) * θ) * q 3 = 0 := by
        linarith
      have e3 : Real.sin ((p₂ : ℝ) * θ) * q 2 + (Real.cos ((p₂ : ℝ) * θ) - 1) * q 3 = 0 := by
        linarith
      linear_combination ((Real.cos ((p₂ : ℝ) * θ) - 1) * q 2 - Real.sin ((p₂ : ℝ) * θ) * q 3) * e2 +
        (Real.sin ((p₂ : ℝ) * θ) * q 2 + (Real.cos ((p₂ : ℝ) * θ) - 1) * q 3) * e3
    have hz1 := (mul_eq_zero.mp hsq1).resolve_right (ne_of_gt hq12)
    have hz2 := (mul_eq_zero.mp hsq2).resolve_right (ne_of_gt hq34)
    have hc1 : Real.cos ((p₁ : ℝ) * θ) = 1 := by
      have : (Real.cos ((p₁ : ℝ) * θ) - 1) ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg (Real.sin ((p₁ : ℝ) * θ))]) (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp this]
    have hs1 : Real.sin ((p₁ : ℝ) * θ) = 0 := by
      have : (Real.sin ((p₁ : ℝ) * θ)) ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg (Real.cos ((p₁ : ℝ) * θ) - 1)]) (sq_nonneg _)
      exact sq_eq_zero_iff.mp this
    have hc2 : Real.cos ((p₂ : ℝ) * θ) = 1 := by
      have : (Real.cos ((p₂ : ℝ) * θ) - 1) ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg (Real.sin ((p₂ : ℝ) * θ))]) (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp this]
    have hs2 : Real.sin ((p₂ : ℝ) * θ) = 0 := by
      have : (Real.sin ((p₂ : ℝ) * θ)) ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg (Real.cos ((p₂ : ℝ) * θ) - 1)]) (sq_nonneg _)
      exact sq_eq_zero_iff.mp this
    obtain ⟨m₁, hm₁⟩ := exists_int_two_pi_of_cos_eq_one_sin_eq_zero hc1 hs1
    obtain ⟨m₂, hm₂⟩ := exists_int_two_pi_of_cos_eq_one_sin_eq_zero hc2 hs2
    have hbez : p₁ * Int.gcdA p₁ p₂ + p₂ * Int.gcdB p₁ p₂ = 1 := by
      have hb := Int.gcd_eq_gcd_ab p₁ p₂
      rw [hcop] at hb
      exact hb.symm
    have hbez_r : (p₁ : ℝ) * (Int.gcdA p₁ p₂ : ℝ) + (p₂ : ℝ) * (Int.gcdB p₁ p₂ : ℝ) = 1 := by
      exact_mod_cast hbez
    let M : ℤ := m₁ * Int.gcdA p₁ p₂ + m₂ * Int.gcdB p₁ p₂
    have hθ_eq : θ = (M : ℝ) * (2 * Real.pi) := by
      calc
        θ = ((p₁ : ℝ) * (Int.gcdA p₁ p₂ : ℝ) + (p₂ : ℝ) * (Int.gcdB p₁ p₂ : ℝ)) * θ := by
          rw [hbez_r, one_mul]
        _ = ((p₁ : ℝ) * θ) * (Int.gcdA p₁ p₂ : ℝ) + ((p₂ : ℝ) * θ) * (Int.gcdB p₁ p₂ : ℝ) := by
          ring
        _ = (M : ℝ) * (2 * Real.pi) := by
          rw [hm₁, hm₂]; dsimp [M]; push_cast; ring
    have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
    have hM_gt0 : (0 : ℝ) < (M : ℝ) := by
      have : 0 < (M : ℝ) * (2 * Real.pi) := by rw [← hθ_eq]; exact hθ.1
      exact pos_of_mul_pos_left this h2pi_pos.le
    have hM_lt1 : (M : ℝ) < 1 := by
      have : (M : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by rw [← hθ_eq, one_mul]; exact hθ.2
      exact lt_of_mul_lt_mul_right this h2pi_pos.le
    have hM_z0 : (0 : ℤ) < M := by exact_mod_cast hM_gt0
    have hM_z1 : M < 1 := by exact_mod_cast hM_lt1
    omega
  flow_isometry :=
    pullbackSym2_5_torusLinFlow5_eq_of_isKilling (isOpen_subcollarDomain5 S r₁)
      (fun μ ν => (hg μ ν).mono fun _ h => h.1) (p₁ : ℝ) (p₂ : ℝ)
      (fun θ => mapsTo_rotT2_5_subcollarDomain5 S r₁ _ _) hKillZ
  flow_generator := fun x _ σ => hasDerivAt_torusLinFlow5_zero (p₁ : ℝ) (p₂ : ℝ) x σ
  commutes_with_T := fun x _ => lieBracket5_stationaryGen5_torusLinGen5 Ω₁ Ω₂ (p₁ : ℝ) (p₂ : ℝ) x
  flows_commute := fun s θ x _ => by
    simpa [torusLinFlow5] using stationaryFlow5_comm_rotT2_5 Ω₁ Ω₂ s ((p₁ : ℝ) * θ) ((p₂ : ℝ) * θ) x

/-- Kronecker `T²` upgrade: when `Ω₁ ≠ 0` and `Irrational (Ω₂ / Ω₁)`, `ℒ_{Ω₁ Z₁ + Ω₂ Z₂} g = 0`
on `subcollarDomain5 S r₁` upgrades to `pullbackSym2_5 (rotT2_5 θ₁ θ₂) g x = g x` for all
`(θ₁, θ₂) ∈ ℝ²`, hence **both** `Z₁` and `Z₂` are Killing vector fields on `subcollarDomain5 S r₁`. -/
lemma isKillingField5_torusGen12_of_irrational
    (S : CompactT2HorizonShell3) {g : Sym2Field5} {Ω₁ Ω₂ r₁ : ℝ}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) S.collarDomain5)
    (hΩ₁ : Ω₁ ≠ 0) (hIrr : Irrational (Ω₂ / Ω₁))
    (hKill_s : IsKillingField5 (torusLinGen5 Ω₁ Ω₂) g (subcollarDomain5 S r₁)) :
    IsKillingField5 torusGen1_5 g (subcollarDomain5 S r₁) ∧
    IsKillingField5 torusGen2_5 g (subcollarDomain5 S r₁) := by
  let U := subcollarDomain5 S r₁
  have hOpenU : IsOpen U := isOpen_subcollarDomain5 S r₁
  have hgU : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U :=
    fun μ ν => (hg μ ν).mono fun _ h => h.1
  have horb_pb : ∀ τ : ℝ, ∀ x ∈ U,
      pullbackSym2_5 (rotT2_5 (τ * Ω₁) (τ * Ω₂)) g x = g x := by
    intro τ x hx
    have h := pullbackSym2_5_torusLinFlow5_eq_of_isKilling hOpenU hgU Ω₁ Ω₂
      (fun θ => mapsTo_rotT2_5_subcollarDomain5 S r₁ _ _) hKill_s τ x hx
    have hfn : torusLinFlow5 Ω₁ Ω₂ τ = rotT2_5 (τ * Ω₁) (τ * Ω₂) := by
      ext z σ; simp [torusLinFlow5, mul_comm]
    rwa [hfn] at h
  have hJ_rot : ∀ θ₁ θ₂ : ℝ, ∀ x : Vec5,
      jacobianMat5 (rotT2_5 θ₁ θ₂) x =
        !![1, 0, 0, 0, 0;
           0, Real.cos θ₁, -Real.sin θ₁, 0, 0;
           0, Real.sin θ₁, Real.cos θ₁, 0, 0;
           0, 0, 0, Real.cos θ₂, -Real.sin θ₂;
           0, 0, 0, Real.sin θ₂, Real.cos θ₂] := by
    intro θ₁ θ₂ x
    simpa [mul_one] using jacobianMat5_rotT2_5_eq θ₁ θ₂ 1 x
  have hall_pb : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, pullbackSym2_5 (rotT2_5 θ₁ θ₂) g x = g x := by
    intro θ₁ θ₂ x hx
    ext μ ν
    let f : ℝ → ℝ → ℝ := fun a b => pullbackSym2_5 (rotT2_5 a b) g x μ ν
    have hf_cont : Continuous (Function.uncurry f) := by
      have hrew : Function.uncurry f = fun p : ℝ × ℝ =>
          ∑ α : Fin 5, ∑ β : Fin 5,
            g (rotT2_5 p.1 p.2 x) α β *
              jacobianMat5 (rotT2_5 p.1 p.2) x α μ *
              jacobianMat5 (rotT2_5 p.1 p.2) x β ν := by
        ext ⟨a, b⟩
        exact Coordinate.pullback_entry (g (rotT2_5 a b x)) (jacobianMat5 (rotT2_5 a b) x) μ ν
      rw [hrew]
      have hrot_c : Continuous (fun p : ℝ × ℝ => rotT2_5 p.1 p.2 x) :=
        contDiff_rotT2_5.continuous.comp
          (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
      have hrot_m : ∀ p : ℝ × ℝ, rotT2_5 p.1 p.2 x ∈ U :=
        fun p => mapsTo_rotT2_5_subcollarDomain5 S r₁ p.1 p.2 hx
      have hJ_c : ∀ α γ : Fin 5,
          Continuous (fun p : ℝ × ℝ => jacobianMat5 (rotT2_5 p.1 p.2) x α γ) := by
        intro α γ
        simp_rw [hJ_rot _ _ x]
        fin_cases α <;> fin_cases γ <;>
          simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
        all_goals
          first
          | exact continuous_const
          | exact Real.continuous_cos.comp continuous_fst
          | exact Real.continuous_sin.comp continuous_fst
          | exact (Real.continuous_sin.comp continuous_fst).neg
          | exact Real.continuous_cos.comp continuous_snd
          | exact Real.continuous_sin.comp continuous_snd
          | exact (Real.continuous_sin.comp continuous_snd).neg
      exact continuous_finsetSum Finset.univ fun α _ =>
        continuous_finsetSum Finset.univ fun β _ =>
          (((hgU α β).continuousOn.comp_continuous hrot_c hrot_m).mul (hJ_c α μ)).mul (hJ_c β ν)
    have hper1 : ∀ a b : ℝ, f (a + 2 * Real.pi) b = f a b := by
      intro a b
      have hr : rotT2_5 (a + 2 * Real.pi) b = rotT2_5 a b := by
        ext z σ
        have h4 : rotT2_4 (a + 2 * Real.pi) b (proj4 z) = rotT2_4 a b (proj4 z) := by
          rw [show b = b + 0 by ring, rotT2_4_add a b (2 * Real.pi) 0,
              rotT2_4_two_pi_left, rotT2_4_zero, add_zero]
        simp [rotT2_5, h4]
      dsimp [f]; rw [hr]
    have hper2 : ∀ a b : ℝ, f a (b + 2 * Real.pi) = f a b := by
      intro a b
      have hr : rotT2_5 a (b + 2 * Real.pi) = rotT2_5 a b := by
        ext z σ
        have h4 : rotT2_4 a (b + 2 * Real.pi) (proj4 z) = rotT2_4 a b (proj4 z) := by
          rw [show a = a + 0 by ring, rotT2_4_add a b 0 (2 * Real.pi),
              rotT2_4_two_pi_right, rotT2_4_zero, add_zero]
        simp [rotT2_5, h4]
      dsimp [f]; rw [hr]
    have hf00 : f 0 0 = g x μ ν := by
      dsimp [f]
      unfold pullbackSym2_5
      rw [hJ_rot 0 0 x, rotT2_5_zero]
      have hI : !![(1 : ℝ), 0, 0, 0, 0;
                   0, Real.cos 0, -Real.sin 0, 0, 0;
                   0, Real.sin 0, Real.cos 0, 0, 0;
                   0, 0, 0, Real.cos 0, -Real.sin 0;
                   0, 0, 0, Real.sin 0, Real.cos 0] = (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp
      rw [hI]
      simp
    have horb : ∀ τ : ℝ, f (τ * Ω₁) (τ * Ω₂) = f 0 0 := fun τ => by
      rw [hf00]; exact congr_fun (congr_fun (horb_pb τ x hx) μ) ν
    have hval := constant_on_torus2_of_orbit_const hΩ₁ hIrr hf_cont hper1 hper2 horb θ₁ θ₂
    rwa [hf00] at hval
  have hK1 := isKillingField5_torusLinGen5_of_pullback hOpenU hgU 1 0 fun θ y hy => by
    have hfn : torusLinFlow5 1 0 θ = rotT2_5 θ 0 := by ext z σ; simp [torusLinFlow5]
    rw [hfn]; exact hall_pb θ 0 y hy
  have hK2 := isKillingField5_torusLinGen5_of_pullback hOpenU hgU 0 1 fun θ y hy => by
    have hfn : torusLinFlow5 0 1 θ = rotT2_5 0 θ := by ext z σ; simp [torusLinFlow5]
    rw [hfn]; exact hall_pb 0 θ y hy
  have hZ1_eq : torusLinGen5 1 0 = torusGen1_5 := by ext z σ; simp [torusLinGen5]
  have hZ2_eq : torusLinGen5 0 1 = torusGen2_5 := by ext z σ; simp [torusLinGen5]
  rw [hZ1_eq] at hK1
  rw [hZ2_eq] at hK2
  exact ⟨hK1, hK2⟩

lemma pderiv5_r_fn_proj4 (S : CompactT2HorizonShell3)
    {x : Vec5} (hx : x ∈ S.collarDomain5) (ν : Fin 5) :
    pderiv5 ν (fun z => S.r_fn (proj4 z)) x = S.radialDir5 x ν := by
  have hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec5 => S.r_fn (proj4 z)) S.collarDomain5 :=
    S.smooth_r.comp contDiff_proj4.contDiffOn fun _ h => h
  fin_cases ν <;> dsimp only
  · have hd1 := hasDerivAt_along_basis5 S.isOpen_collarDomain5 hf_sm hx 0
    have hfn : (fun t : ℝ => S.r_fn (proj4 (x + t • basisVec5 0))) = fun _ => S.r_fn (proj4 x) := by
      ext t
      have hp : proj4 (x + t • basisVec5 0) = proj4 x := by
        ext i; fin_cases i <;> simp [proj4, mkVec4, basisVec5, EuclideanSpace.single]
      rw [hp]
    rw [hfn] at hd1
    simpa [CompactT2HorizonShell3.radialDir5, embed4_5] using
      hd1.unique (hasDerivAt_const 0 (S.r_fn (proj4 x)))
  · have hd1 := hasDerivAt_along_basis5 S.isOpen_collarDomain5 hf_sm hx 1
    have hr_diff : DifferentiableAt ℝ S.r_fn (proj4 x + (0 : ℝ) • basisVec4 0) := by
      simpa using (S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun t : ℝ => proj4 x + t • basisVec4 0) (basisVec4 0) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)
      rw [one_smul] at h1
      simpa using h1.const_add (proj4 x)
    have hc := hasDerivAt_comp_vec4 hr_diff hγ
    have hfn : (fun t : ℝ => S.r_fn (proj4 (x + t • basisVec5 1))) =
        fun t => S.r_fn (proj4 x + t • basisVec4 0) := by
      ext t; congr 1; ext i; fin_cases i <;>
        simp [proj4, mkVec4, basisVec5, basisVec4, EuclideanSpace.single]
    rw [hfn] at hd1
    have hval := hd1.unique hc
    simpa [CompactT2HorizonShell3.radialDir5, CompactT2HorizonShell3.gradR4, embed4_5,
      basisVec4, EuclideanSpace.single, Fin.sum_univ_four] using hval
  · have hd1 := hasDerivAt_along_basis5 S.isOpen_collarDomain5 hf_sm hx 2
    have hr_diff : DifferentiableAt ℝ S.r_fn (proj4 x + (0 : ℝ) • basisVec4 1) := by
      simpa using (S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun t : ℝ => proj4 x + t • basisVec4 1) (basisVec4 1) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 1)
      rw [one_smul] at h1
      simpa using h1.const_add (proj4 x)
    have hc := hasDerivAt_comp_vec4 hr_diff hγ
    have hfn : (fun t : ℝ => S.r_fn (proj4 (x + t • basisVec5 2))) =
        fun t => S.r_fn (proj4 x + t • basisVec4 1) := by
      ext t; congr 1; ext i; fin_cases i <;>
        simp [proj4, mkVec4, basisVec5, basisVec4, EuclideanSpace.single]
    rw [hfn] at hd1
    have hval := hd1.unique hc
    simpa [CompactT2HorizonShell3.radialDir5, CompactT2HorizonShell3.gradR4, embed4_5,
      basisVec4, EuclideanSpace.single, Fin.sum_univ_four] using hval
  · have hd1 := hasDerivAt_along_basis5 S.isOpen_collarDomain5 hf_sm hx 3
    have hr_diff : DifferentiableAt ℝ S.r_fn (proj4 x + (0 : ℝ) • basisVec4 2) := by
      simpa using (S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun t : ℝ => proj4 x + t • basisVec4 2) (basisVec4 2) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 2)
      rw [one_smul] at h1
      simpa using h1.const_add (proj4 x)
    have hc := hasDerivAt_comp_vec4 hr_diff hγ
    have hfn : (fun t : ℝ => S.r_fn (proj4 (x + t • basisVec5 3))) =
        fun t => S.r_fn (proj4 x + t • basisVec4 2) := by
      ext t; congr 1; ext i; fin_cases i <;>
        simp [proj4, mkVec4, basisVec5, basisVec4, EuclideanSpace.single]
    rw [hfn] at hd1
    have hval := hd1.unique hc
    simpa [CompactT2HorizonShell3.radialDir5, CompactT2HorizonShell3.gradR4, embed4_5,
      basisVec4, EuclideanSpace.single, Fin.sum_univ_four] using hval
  · have hd1 := hasDerivAt_along_basis5 S.isOpen_collarDomain5 hf_sm hx 4
    have hr_diff : DifferentiableAt ℝ S.r_fn (proj4 x + (0 : ℝ) • basisVec4 3) := by
      simpa using (S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun t : ℝ => proj4 x + t • basisVec4 3) (basisVec4 3) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 3)
      rw [one_smul] at h1
      simpa using h1.const_add (proj4 x)
    have hc := hasDerivAt_comp_vec4 hr_diff hγ
    have hfn : (fun t : ℝ => S.r_fn (proj4 (x + t • basisVec5 4))) =
        fun t => S.r_fn (proj4 x + t • basisVec4 3) := by
      ext t; congr 1; ext i; fin_cases i <;>
        simp [proj4, mkVec4, basisVec5, basisVec4, EuclideanSpace.single]
    rw [hfn] at hd1
    have hval := hd1.unique hc
    simpa [CompactT2HorizonShell3.radialDir5, CompactT2HorizonShell3.gradR4, embed4_5,
      basisVec4, EuclideanSpace.single, Fin.sum_univ_four] using hval

lemma pderiv5_g00_eq_zero_on_horizonSet5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) :
    ∀ x ∈ S.horizonSet5, ∀ μ : Fin 5, pderiv5 μ (fun z => g z 0 0) x = 0 := by
  have hOpenBox := isOpen_collarBeltBox5 S
  have hOpenDom := S.isOpen_collarDomain5
  have hr0_b : (0 : ℝ) ∈ Ioo (-S.r₀) S.r₀ := ⟨neg_lt_zero.mpr S.hr₀, S.hr₀⟩
  have hbelt : ∀ z ∈ collarBeltBox5 S, z 1 = 0 →
      ∀ μ : Fin 5, pderiv5 μ (fun u => g u 0 0) (collarBeltChart5 S z) = 0 := by
    intro z hz hz1
    let x := collarBeltChart5 S z
    let J := jacobianMat5 (collarBeltChart5 S) z
    have hdetJ : J.det ≠ 0 := jacobianMat5_collarBeltChart5_det_ne_zero S hz hz1
    have hgΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => g (collarBeltChart5 S w) 0 0) (collarBeltBox5 S) :=
      (D.vacuum.smooth 0 0).comp (contDiffOn_collarBeltChart5 S) (mapsTo_collarBeltChart5 S)
    have hpb_zero : ∀ α : Fin 5, pderiv5 α (fun w => g (collarBeltChart5 S w) 0 0) z = 0 := by
      intro α
      by_cases hα : α = 1
      · subst hα
        have hev : (fun w => g (collarBeltChart5 S w) 0 0) =ᶠ[𝓝 z]
            fun w => collarBeltMetric5 S g w 0 0 := by
          filter_upwards [hOpenBox.mem_nhds hz] with w hw
          exact (collarBeltMetric5_zero_zero_eq hw).symm
        unfold pderiv5
        rw [partialAlong_congr_nhds basisVec5 hev 1]
        exact pderiv5_one_collarBeltMetric5_zero_zero_eq_zero D hz hz1
      · have hd1 := hasDerivAt_along_basis5 hOpenBox hgΦ_sm hz α
        have hev0 : (fun t : ℝ => g (collarBeltChart5 S (z + t • basisVec5 α)) 0 0) =ᶠ[𝓝 (0 : ℝ)]
            fun _ => (0 : ℝ) := by
          have hcont : Continuous fun t : ℝ => z + t • basisVec5 α :=
            continuous_const.add (continuous_id.smul continuous_const)
          have hnhds : {t : ℝ | z + t • basisVec5 α ∈ collarBeltBox5 S} ∈ 𝓝 (0 : ℝ) :=
            hcont.continuousAt.preimage_mem_nhds (by simpa using hOpenBox.mem_nhds hz)
          filter_upwards [hnhds] with t ht
          have h1 : (z + t • basisVec5 α) 1 = 0 := by
            fin_cases α <;> first | exact absurd rfl hα | simp [hz1, basisVec5, EuclideanSpace.single]
          have hxh : collarBeltChart5 S (z + t • basisVec5 α) ∈ S.horizonSet5 :=
            collarBeltChart5_mem_horizonSet5 S ht h1
          rw [ambient_horizon_row_eq_radialDir5 D hxh 0]
          simp [CompactT2HorizonShell3.radialDir5, embed4_5]
        exact hd1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev0)
    let row : Matrix (Fin 1) (Fin 5) ℝ := fun _ μ => pderiv5 μ (fun u => g u 0 0) x
    have hrowJ : row * J = 0 := by
      ext _ α
      rw [Matrix.mul_apply, Matrix.zero_apply]
      have hch := partialAlong_comp basisVec5 proj5CLM vec5_eq_sum_proj_basis
        hOpenBox hOpenDom (contDiffOn_collarBeltChart5 S) (mapsTo_collarBeltChart5 S)
        (D.vacuum.smooth 0 0) hz α
      have h0 : Coordinate.partialAlong basisVec5 α
          (fun w => g (collarBeltChart5 S w) 0 0) z = 0 := hpb_zero α
      rw [hch] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun m _ => mul_comm _ _
    intro μ
    have hrow0 : row = 0 := by
      calc
        row = row * (J * J⁻¹) := by
          rw [Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hdetJ), Matrix.mul_one]
        _ = (row * J) * J⁻¹ := (Matrix.mul_assoc row J J⁻¹).symm
        _ = 0 := by rw [hrowJ, Matrix.zero_mul]
    exact congr_fun (congr_fun hrow0 0) μ
  intro x ⟨hx_shell, hxr0⟩ μ
  have hp_cont : ContinuousOn (fun u => pderiv5 μ (fun z => g z 0 0) u) S.collarDomain5 :=
    (contDiffOn_pderiv5 hOpenDom (D.vacuum.smooth 0 0) μ).continuousOn
  obtain ⟨y, hy_Icc, θ₁, _, θ₂, _, hch_q⟩ := S.chart_surj_section (proj4 x) hx_shell hxr0
  let γ_t : ℝ → Vec5 := fun t => embed4_5 (x 0) (S.chart ((1 - t) * y) θ₁ θ₂)
  have hγ0 : γ_t 0 = x := by
    dsimp [γ_t]; rw [sub_zero, one_mul, hch_q, embed4_5_proj4]
  have hγ_cont : Continuous γ_t :=
    contDiff_embed4_5.continuous.comp
      (continuous_const.prodMk
        (S.cont_chart.comp
          (((continuous_const.sub continuous_id).mul continuous_const).prodMk
            (continuous_const.prodMk continuous_const))))
  have hlim : Tendsto ((fun u => pderiv5 μ (fun z => g z 0 0) u) ∘ γ_t)
      (𝓝[>] (0 : ℝ)) (𝓝 (pderiv5 μ (fun z => g z 0 0) x)) := by
    have hcAt : ContinuousAt (fun u => pderiv5 μ (fun z => g z 0 0) u) (γ_t 0) := by
      rw [hγ0]; exact hp_cont.continuousAt (hOpenDom.mem_nhds hx_shell)
    simpa [hγ0] using (hcAt.comp hγ_cont.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hev0 : ((fun u => pderiv5 μ (fun z => g z 0 0) u) ∘ γ_t) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    have hy_t : (1 - t) * y ∈ Ioo (-1 : ℝ) 1 := by
      have habs : |y| ≤ 1 := abs_le.mpr hy_Icc
      refine abs_lt.mp ?_
      rw [abs_mul, abs_of_pos (by linarith [ht.2] : 0 < 1 - t)]
      calc
        (1 - t) * |y| ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left habs (by linarith [ht.2])
        _ < 1 := by linarith [ht.1]
    let z_t := mkVec5 (x 0) 0 ((1 - t) * y) θ₁ θ₂
    have hz_t : z_t ∈ collarBeltBox5 S := ⟨by simpa [z_t] using hr0_b, hy_t⟩
    have hΦ_t : collarBeltChart5 S z_t = γ_t t := by simp [collarBeltChart5, z_t, γ_t]
    rw [Function.comp_apply, ← hΦ_t]
    exact hbelt z_t hz_t (by simp [z_t]) μ
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev0.symm)

lemma isDegenerateKillingHorizon5_of_killing_K
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ r₁ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    (hr₁_pos : 0 < r₁)
    (hKill_K : IsKillingField5 horizonNullGen5 g (subcollarDomain5 S r₁)) :
    IsDegenerateKillingHorizon5 g horizonNullGen5 (subcollarDomain5 S r₁) S.horizonSet5 where
  isOpen_domain := isOpen_subcollarDomain5 S r₁
  subset_domain := horizonSet5_subset_subcollarDomain5 S hr₁_pos
  nonempty_horizon := by
    obtain ⟨q, hq, hq0, _, _⟩ := S.principal_orbit_exists
    exact ⟨embed4_5 0 q, by simpa [CompactT2HorizonShell3.horizonSet5] using ⟨hq, hq0⟩⟩
  embedded_null_hypersurface := by
    let f : Vec5 → ℝ := fun x => S.r_fn (proj4 x)
    refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
    · exact (S.smooth_r.comp contDiff_proj4.contDiffOn fun _ hx => hx).mono fun _ h => h.1
    · ext x
      change x ∈ S.horizonSet5 ↔ x ∈ subcollarDomain5 S r₁ ∧ f x = 0
      unfold subcollarDomain5 CompactT2HorizonShell3.horizonSet5 CompactT2HorizonShell3.collarDomain5
      refine ⟨fun ⟨hx, h0⟩ => ⟨⟨hx, ?_⟩, h0⟩, fun ⟨⟨hx, _⟩, h0⟩ => ⟨hx, h0⟩⟩
      change |S.r_fn (proj4 x)| < r₁
      rw [h0, abs_zero]; exact hr₁_pos
    · intro x hx
      by_contra hall
      push Not at hall
      have heik := S.eikonal_unit_grad (proj4 x) hx.1
      have h0 : ∀ i : Fin 4, pderiv4 i S.r_fn (proj4 x) = 0 := by
        intro i
        have h := hall ⟨i.1 + 1, by omega⟩
        rw [pderiv5_r_fn_proj4 S hx.1] at h
        fin_cases i <;>
          simpa [CompactT2HorizonShell3.radialDir5, CompactT2HorizonShell3.gradR4, embed4_5] using h
      simp [h0] at heik
    · intro x hx
      have hdet : (g x).det ≠ 0 := ne_of_lt (D.vacuum.lorentzian x hx.1).det_neg
      have hdf : ∀ α : Fin 5, pderiv5 α f x = g x 0 α := fun α => by
        rw [pderiv5_r_fn_proj4 S hx.1 α, ambient_horizon_row_eq_radialDir5 D hx α]
      unfold gradNormSq5
      simp_rw [hdf]
      have hinv_row : ∀ ν : Fin 5,
          (∑ μ : Fin 5, (g x)⁻¹ μ ν * g x 0 μ) = (1 : Matrix (Fin 5) (Fin 5) ℝ) 0 ν := by
        intro ν
        have hm := congr_fun (congr_fun (Matrix.mul_nonsing_inv (g x)
          (isUnit_iff_ne_zero.mpr hdet)) 0) ν
        rw [Matrix.mul_apply] at hm
        rw [← hm]
        exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
      calc
        (∑ μ : Fin 5, ∑ ν : Fin 5, (g x)⁻¹ μ ν * g x 0 μ * g x 0 ν)
          = ∑ ν : Fin 5, (∑ μ : Fin 5, (g x)⁻¹ μ ν * g x 0 μ) * g x 0 ν := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun ν _ => (Finset.sum_mul _ _ _).symm
        _ = g x 0 0 := by simp [hinv_row, Matrix.one_apply]
        _ = 0 := by
          rw [ambient_horizon_row_eq_radialDir5 D hx 0]
          simp [CompactT2HorizonShell3.radialDir5, embed4_5]
    · intro x hx
      refine ⟨1, one_ne_zero, fun ν => ?_⟩
      rw [one_mul, pderiv5_r_fn_proj4 S hx.1 ν, ← ambient_horizon_row_eq_radialDir5 D hx ν]
      simp [horizonNullGen5, basisVec5, EuclideanSpace.single]
  smooth_K := contDiffOn_const
  killing_K := hKill_K
  generator_nonvanishing := by
    intro x _ h0
    have h1 := congr_arg (fun v : Vec5 => v 0) h0
    simp [horizonNullGen5, basisVec5, EuclideanSpace.single] at h1
  null_on_horizon := fun x hx => D.horizon_generator_null x hx
  zero_surface_gravity := by
    intro x hx μ
    have hkn : killingNorm5 horizonNullGen5 g = fun z => g z 0 0 := by
      ext z; simp [killingNorm5, quadForm5, bilinForm5, horizonNullGen5,
        basisVec5, EuclideanSpace.single]
    rw [hkn]
    exact pderiv5_g00_eq_zero_on_horizonSet5 D x hx μ
  affinely_geodesic := by
    intro x hx
    have hxU : x ∈ subcollarDomain5 S r₁ := horizonSet5_subset_subcollarDomain5 S hr₁_pos hx
    have hp0_g : ∀ α β : Fin 5, pderiv5 0 (fun z => g z α β) x = 0 := fun α β => by
      have h := hKill_K x hxU α β
      rwa [lieDerivMetric5_horizonNullGen5_eq] at h
    have hp_g00 : ∀ ρ : Fin 5, pderiv5 ρ (fun z => g z 0 0) x = 0 :=
      pderiv5_g00_eq_zero_on_horizonSet5 D x hx
    ext σ
    have hpK_σ : pderiv5 0 (fun z => horizonNullGen5 z σ) x = 0 :=
      partialAlong_const basisVec5 0 (basisVec5 0 σ) x
    unfold covDerivVec5 covDerivAlongVec5 covDerivVec10_5 Coordinate.covariant
      christoffel5 Coordinate.christoffel
    simp only [WithLp.equiv_symm_apply, PiLp.zero_apply, Fin.sum_univ_five, hpK_σ,
      hp0_g, hp_g00]
    simp [horizonNullGen5, basisVec5, EuclideanSpace.single]

/-- **Universal Exit-Packaging Theorem**:
Once `IsKillingField5 horizonNullGen5 g (subcollarDomain5 S r₁)` (`0 < r₁ ≤ S.r₀`) is established
for `D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂`, the subcollar `U = subcollarDomain5 S r₁`
satisfies the complete conclusion of `Claim.smooth_five_dim_subcritical_twist_degenerate_hawking_rigidity` across
both rational resonances and arbitrary irrational rotation ratios. -/
theorem hawking_rigidity_conclusion_of_killing_K
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ r₁ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ S.r₀)
    (hKill_K : IsKillingField5 horizonNullGen5 g (subcollarDomain5 S r₁)) :
    ∃ U : Set Vec5,
      U ⊆ S.collarDomain5 ∧
      S.horizonSet5 ⊆ U ∧
      (∀ ψ₁ ψ₂ : ℝ, MapsTo (rotT2_5 ψ₁ ψ₂) U U) ∧
      IsDegenerateKillingHorizon5 g horizonNullGen5 U S.horizonSet5 ∧
      (∃ (Z : VecField5) (ΦZ : ℝ → Vec5 → Vec5),
        IsEffectivePeriodicKillingFlow5 g
          (stationaryGen5 Ω₁ Ω₂) (stationaryFlow5 Ω₁ Ω₂) Z ΦZ U S.horizonSet5 ∧
        ∀ x ∈ U, lieBracket5 horizonNullGen5 Z x = 0) ∧
      (¬ (Ω₁ ≠ 0 ∧ Irrational (Ω₂ / Ω₁)) →
        ∃ (Z : VecField5) (ΦZ : ℝ → Vec5 → Vec5) (ω₀ : ℝ),
          ω₀ ≠ 0 ∧
          IsEffectivePeriodicKillingFlow5 g
            (stationaryGen5 Ω₁ Ω₂) (stationaryFlow5 Ω₁ Ω₂) Z ΦZ U S.horizonSet5 ∧
          ∀ x ∈ U, horizonNullGen5 x = stationaryGen5 Ω₁ Ω₂ x - ω₀ • Z x) ∧
      (Ω₁ ≠ 0 → Irrational (Ω₂ / Ω₁) →
        IsEffectivePeriodicKillingFlow5 g
          (stationaryGen5 Ω₁ Ω₂) (stationaryFlow5 Ω₁ Ω₂)
          torusGen1_5 (fun θ => rotT2_5 θ 0) U S.horizonSet5 ∧
        IsEffectivePeriodicKillingFlow5 g
          (stationaryGen5 Ω₁ Ω₂) (stationaryFlow5 Ω₁ Ω₂)
          torusGen2_5 (fun θ => rotT2_5 0 θ) U S.horizonSet5 ∧
        ∀ x ∈ U,
          horizonNullGen5 x =
            stationaryGen5 Ω₁ Ω₂ x - Ω₁ • torusGen1_5 x - Ω₂ • torusGen2_5 x) := by
  let _ := hr₁_le
  let U := subcollarDomain5 S r₁
  have hKill_s : IsKillingField5 (torusLinGen5 Ω₁ Ω₂) g U := by
    intro x hx μ ν
    have hT := D.killing_T x hx.1 μ ν
    have hK := hKill_K x hx μ ν
    rw [lieDerivMetric5_horizonNullGen5_eq] at hK
    rw [lieDerivMetric5_stationaryGen5_split, hK, zero_add] at hT
    exact hT
  have hrat_branch :
      ¬ (Ω₁ ≠ 0 ∧ Irrational (Ω₂ / Ω₁)) →
        ∃ (Z : VecField5) (ΦZ : ℝ → Vec5 → Vec5) (ω₀ : ℝ),
          ω₀ ≠ 0 ∧
          IsEffectivePeriodicKillingFlow5 g
            (stationaryGen5 Ω₁ Ω₂) (stationaryFlow5 Ω₁ Ω₂) Z ΦZ U S.horizonSet5 ∧
          ∀ x ∈ U, horizonNullGen5 x = stationaryGen5 Ω₁ Ω₂ x - ω₀ • Z x := by
    intro hnot_irr
    have hres_exists : ∃ m₁ m₂ : ℤ, (m₁ ≠ 0 ∨ m₂ ≠ 0) ∧ (m₁ : ℝ) * Ω₁ + (m₂ : ℝ) * Ω₂ = 0 := by
      by_cases hΩ₁0 : Ω₁ = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hΩ₁0]⟩
      · have hnotI : ¬ Irrational (Ω₂ / Ω₁) := fun hI => hnot_irr ⟨hΩ₁0, hI⟩
        unfold Irrational at hnotI
        push Not at hnotI
        obtain ⟨q, hq⟩ := hnotI
        refine ⟨-q.num, (q.den : ℤ), Or.inr (Int.natCast_ne_zero.mpr q.pos.ne'), ?_⟩
        have hq' : (q.num : ℝ) / (q.den : ℝ) = Ω₂ / Ω₁ := by simpa [Rat.cast_def] using hq
        have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
        push_cast
        have hcross := (div_eq_div_iff hden_ne hΩ₁0).mp hq'
        linarith
    obtain ⟨m₁, m₂, hm_ne, hres0⟩ := hres_exists
    obtain ⟨p, q, _, hcop, _, _, _, _, hω_ex⟩ :=
      helical_rational_resonance_preserves_periodic_u1_killing hm_ne hres0
    obtain ⟨ω₀, hω0_ne, hΩ1_eq, hΩ2_eq⟩ := hω_ex D.nonzero_angular_velocity
    have hKill_pq : IsKillingField5 (torusLinGen5 (p : ℝ) (q : ℝ)) g U := by
      intro x hx μ ν
      have hs := hKill_s x hx μ ν
      rw [hΩ1_eq, hΩ2_eq, mul_comm (p : ℝ) ω₀, mul_comm (q : ℝ) ω₀,
          lieDerivMetric5_torusLinGen5_scale] at hs
      exact (mul_eq_zero.mp hs).resolve_left hω0_ne
    refine ⟨torusLinGen5 (p : ℝ) (q : ℝ), torusLinFlow5 (p : ℝ) (q : ℝ), ω₀, hω0_ne,
      isEffectivePeriodicKillingFlow5_of_coprime_killing S hr₁_pos D.vacuum.smooth hcop hKill_pq,
      fun x _ => ?_⟩
    ext σ
    simp [stationaryGen5, torusLinGen5, hΩ1_eq, hΩ2_eq]
    ring
  have hirr_branch :
      Ω₁ ≠ 0 → Irrational (Ω₂ / Ω₁) →
        IsEffectivePeriodicKillingFlow5 g
          (stationaryGen5 Ω₁ Ω₂) (stationaryFlow5 Ω₁ Ω₂)
          torusGen1_5 (fun θ => rotT2_5 θ 0) U S.horizonSet5 ∧
        IsEffectivePeriodicKillingFlow5 g
          (stationaryGen5 Ω₁ Ω₂) (stationaryFlow5 Ω₁ Ω₂)
          torusGen2_5 (fun θ => rotT2_5 0 θ) U S.horizonSet5 ∧
        ∀ x ∈ U,
          horizonNullGen5 x =
            stationaryGen5 Ω₁ Ω₂ x - Ω₁ • torusGen1_5 x - Ω₂ • torusGen2_5 x := by
    intro hΩ₁ hIrr
    obtain ⟨hK1, hK2⟩ := isKillingField5_torusGen12_of_irrational S D.vacuum.smooth hΩ₁ hIrr hKill_s
    have hZ1_eq : torusLinGen5 ((1 : ℤ) : ℝ) ((0 : ℤ) : ℝ) = torusGen1_5 := by
      ext z σ; simp [torusLinGen5]
    have hF1_eq : torusLinFlow5 ((1 : ℤ) : ℝ) ((0 : ℤ) : ℝ) = fun θ => rotT2_5 θ 0 := by
      ext θ z σ; simp [torusLinFlow5]
    have hZ2_eq : torusLinGen5 ((0 : ℤ) : ℝ) ((1 : ℤ) : ℝ) = torusGen2_5 := by
      ext z σ; simp [torusLinGen5]
    have hF2_eq : torusLinFlow5 ((0 : ℤ) : ℝ) ((1 : ℤ) : ℝ) = fun θ => rotT2_5 0 θ := by
      ext θ z σ; simp [torusLinFlow5]
    have hE1 := isEffectivePeriodicKillingFlow5_of_coprime_killing S hr₁_pos D.vacuum.smooth
      (Ω₁ := Ω₁) (Ω₂ := Ω₂) (p₁ := 1) (p₂ := 0) (by decide) (by rwa [hZ1_eq])
    rw [hZ1_eq, hF1_eq] at hE1
    have hE2 := isEffectivePeriodicKillingFlow5_of_coprime_killing S hr₁_pos D.vacuum.smooth
      (Ω₁ := Ω₁) (Ω₂ := Ω₂) (p₁ := 0) (p₂ := 1) (by decide) (by rwa [hZ2_eq])
    rw [hZ2_eq, hF2_eq] at hE2
    refine ⟨hE1, hE2, fun x _ => ?_⟩
    ext σ; simp [stationaryGen5]; ring
  refine ⟨U, fun _ h => h.1, horizonSet5_subset_subcollarDomain5 S hr₁_pos,
    fun ψ₁ ψ₂ => mapsTo_rotT2_5_subcollarDomain5 S r₁ ψ₁ ψ₂,
    isDegenerateKillingHorizon5_of_killing_K D hr₁_pos hKill_K,
    ?_, hrat_branch, hirr_branch⟩
  by_cases hirr : Ω₁ ≠ 0 ∧ Irrational (Ω₂ / Ω₁)
  · obtain ⟨hE1, _, _⟩ := hirr_branch hirr.1 hirr.2
    refine ⟨torusGen1_5, fun θ => rotT2_5 θ 0, hE1, fun x _ => ?_⟩
    have hZ1_eq : torusLinGen5 1 0 = torusGen1_5 := by ext z σ; simp [torusLinGen5]
    rw [← hZ1_eq]
    exact lieBracket5_horizonNullGen5_torusLinGen5 1 0 x
  · have hres_exists : ∃ m₁ m₂ : ℤ, (m₁ ≠ 0 ∨ m₂ ≠ 0) ∧ (m₁ : ℝ) * Ω₁ + (m₂ : ℝ) * Ω₂ = 0 := by
      by_cases hΩ₁0 : Ω₁ = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hΩ₁0]⟩
      · have hnotI : ¬ Irrational (Ω₂ / Ω₁) := fun hI => hirr ⟨hΩ₁0, hI⟩
        unfold Irrational at hnotI; push Not at hnotI
        obtain ⟨q, hq⟩ := hnotI
        refine ⟨-q.num, (q.den : ℤ), Or.inr (Int.natCast_ne_zero.mpr q.pos.ne'), ?_⟩
        have hq' : (q.num : ℝ) / (q.den : ℝ) = Ω₂ / Ω₁ := by simpa [Rat.cast_def] using hq
        have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
        push_cast
        have hcross := (div_eq_div_iff hden_ne hΩ₁0).mp hq'
        linarith
    obtain ⟨m₁, m₂, hm_ne, hres0⟩ := hres_exists
    obtain ⟨p, q, _, hcop, _, _, _, _, hω_ex⟩ :=
      helical_rational_resonance_preserves_periodic_u1_killing hm_ne hres0
    obtain ⟨ω₁, hω1_ne, hΩ1_eq, hΩ2_eq⟩ := hω_ex D.nonzero_angular_velocity
    have hKill_pq : IsKillingField5 (torusLinGen5 (p : ℝ) (q : ℝ)) g U := by
      intro y hy μ ν
      have hs := hKill_s y hy μ ν
      rw [hΩ1_eq, hΩ2_eq, mul_comm (p : ℝ) ω₁, mul_comm (q : ℝ) ω₁,
          lieDerivMetric5_torusLinGen5_scale] at hs
      exact (mul_eq_zero.mp hs).resolve_left hω1_ne
    exact ⟨torusLinGen5 (p : ℝ) (q : ℝ), torusLinFlow5 (p : ℝ) (q : ℝ),
      isEffectivePeriodicKillingFlow5_of_coprime_killing S hr₁_pos D.vacuum.smooth hcop hKill_pq,
      fun x _ => lieBracket5_horizonNullGen5_torusLinGen5 (p : ℝ) (q : ℝ) x⟩

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
