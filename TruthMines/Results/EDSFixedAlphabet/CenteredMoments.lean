module

public import TruthMines.Results.EDSFixedAlphabet.LayerSums
public import TruthMines.Results.EDSFixedAlphabet.Entropy

/-!
# The uniform layer lower-tail logarithmic moment bound

The comparison is for genuine subsets sampled without replacement.
The exponent sign is the one used in the EDS grounding argument.
-/

@[expose] public section

namespace TruthMines.Results.EDSFixedAlphabet.CenteredMoments

open scoped BigOperators
open TruthMines.Results.EDSFixedAlphabet.LayerSums TruthMines.Results.EDSFixedAlphabet.Entropy

/-- The centered lower-tail log-moment estimate on a uniform subset
layer of size j, with the actual target-population fraction. -/
theorem centered_log_mgf {Ω : Type*} [DecidableEq Ω] (X U : Finset Ω)
    (hUX : U ⊆ X) (hX : X.Nonempty) (j : ℕ) (hj : j ≤ X.card)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    let L := X.powersetCard j
    let p := (U.card : ℝ) / (X.card : ℝ)
    Real.log ((∑ S ∈ L, Real.exp (lam*((j : ℝ)*p - ((S∩U).card : ℝ)))) /
      (L.card : ℝ)) ≤ (j : ℝ)*p*lam^2/2 := by
  let L := X.powersetCard j
  let p := (U.card : ℝ)/(X.card : ℝ)
  let a := Real.exp (lam*p)
  let z := Real.exp (-lam)
  let b := 1-p+p*z
  let f (S : Finset Ω) := Real.exp (lam*((j : ℝ)*p-((S∩U).card : ℝ)))
  have hL : L.Nonempty := Finset.powersetCard_nonempty.mpr hj
  have hd : 0 < (L.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hL
  have hd' : 0 < (X.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hX
  have hp : 0 ≤ p := div_nonneg (by positivity) hd'.le
  have hp1 : p ≤ 1 := (div_le_one hd').mpr (by exact_mod_cast Finset.card_le_card hUX)
  have ha : 0 < a := Real.exp_pos _
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := by
    dsimp [z]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hb : 0 < b := by
    rcases eq_or_lt_of_le hp with h | h
    · simp [b, ← h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp1) (mul_pos h hz)
  have hh := without_replacement X U hUX hX z hz.le hz1 j hj
  have hμ : (1-(1-z)*p) = b := by dsimp [b]; ring
  have hW : (∑ S ∈ L, z^(S∩U).card) ≤ (L.card : ℝ)*b^j := by
    rw [← hμ]
    exact hh
  have hf (S : Finset Ω) : f S = a^j*z^(S∩U).card := by
    change Real.exp (lam*((j : ℝ)*p-((S∩U).card : ℝ))) = _
    rw [show lam*((j : ℝ)*p-((S∩U).card : ℝ)) =
      (j : ℝ)*(lam*p) + ((S∩U).card : ℝ)*(-lam) by ring]
    simp only [Real.exp_add, Real.exp_nat_mul, a, z]
  let M := (∑ S ∈ L, f S)/(L.card : ℝ)
  have hposM : 0 < M := div_pos (Finset.sum_pos (fun S _ => Real.exp_pos _) hL) hd
  have hMB : M ≤ (a*b)^j := by
    dsimp [M]
    rw [mul_pow]
    apply (div_le_iff₀ hd).mpr
    simp only [hf, ← Finset.mul_sum]
    have he := mul_le_mul_of_nonneg_left hW (pow_nonneg ha.le j)
    convert he using 1; ring
  change Real.log M ≤ (j : ℝ)*p*lam^2/2
  calc
    Real.log M ≤ Real.log ((a*b)^j) := Real.log_le_log hposM hMB
    _ = (j : ℝ)*Real.log (a*b) := Real.log_pow _ _
    _ ≤ (j : ℝ)*(p*lam^2/2) := mul_le_mul_of_nonneg_left
      (bernoulli_log_mgf p lam hp hp1 hlam) (by positivity)
    _ = _ := by ring


/-- The exact one-letter moment used in the truncated marginal. The
two zero cases (empty U or the empty layer) have zero left side. -/
theorem tilted_layer_moment {Ω : Type*} [DecidableEq Ω] (X U : Finset Ω)
    (hUX : U ⊆ X) (hX : X.Nonempty) (hU : U.Nonempty) (j : ℕ)
    (hj : j ≤ X.card) (hj0 : 0 < j) (C : ℝ) (hC : 1 < C)
    (delta : Finset Ω → ℝ)
    (hzero : ∑ S ∈ X.powersetCard j, delta S = 0)
    (hrad : ∀ S ∈ X.powersetCard j, 1-C ≤ delta S ∧ delta S ≤ 1) :
    let L := X.powersetCard j
    let p := (U.card : ℝ) / (X.card : ℝ)
    (∑ S ∈ L, delta S*((S∩U).card : ℝ)) / (L.card : ℝ) ≤
      Real.sqrt (2*Real.log C*((j : ℝ)*p)) := by
  let L := X.powersetCard j
  let N : ℝ := L.card
  let m : ℝ := X.card
  let p : ℝ := (U.card : ℝ)/m
  let rho := (j : ℝ)*p
  let D (S : Finset Ω) : ℝ := (S∩U).card
  let w (S : Finset Ω) := 1 - delta S
  let Y (S : Finset Ω) := rho - D S
  let E : ℝ := (∑ S ∈ L, delta S * D S)/N
  have hL : L.Nonempty := Finset.powersetCard_nonempty.mpr hj
  have hN : 0 < N := by unfold N; exact_mod_cast Finset.card_pos.mpr hL
  have hm : 0 < m := by unfold m; exact_mod_cast Finset.card_pos.mpr hX
  have hU' : 0 < (U.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hU
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj0
  have hrho : 0 < rho := mul_pos hj' (div_pos hU' hm)
  have hFirst : (∑ S ∈ L, D S) = N*rho := by
    have hc : m*(∑ S ∈ L, D S) = (j : ℝ)*(U.card : ℝ)*N :=
      total_inter_counts X U hUX j
    apply mul_left_cancel₀ hm.ne'
    rw [hc]
    unfold rho p
    field_simp
  have hY : (∑ S ∈ L, Y S) = 0 := by
    simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hFirst]
    exact sub_self _
  have hNorm : (∑ S ∈ L, (1/N)*w S) = 1 := by
    have hzero' : (∑ S ∈ L, delta S) = 0 := hzero
    rw [← Finset.mul_sum]
    simp only [w, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, hzero', sub_zero]
    field_simp
    rfl
  have hweighted : (∑ S ∈ L, w S*Y S) = ∑ S ∈ L, delta S*D S := by
    calc
      _ = ∑ S ∈ L, (Y S-rho*delta S+delta S*D S) := by
        apply Finset.sum_congr rfl
        intro S hS
        unfold w Y
        ring
      _ = _ := by
        have hzero' : (∑ S ∈ L, delta S) = 0 := hzero
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hzero', hY, mul_zero, sub_zero, zero_add]
  have hopt (lam : ℝ) (hl : 0 < lam) : lam*E ≤ Real.log C+rho*lam^2/2 := by
    let M := (∑ S ∈ L, Real.exp (lam*Y S))/N
    have hM : 0 < M := div_pos (Finset.sum_pos (fun S _ => Real.exp_pos _) hL) hN
    have hMeq : (∑ S ∈ L, (1/N)*Real.exp (lam*Y S)) = M := by
      rw [← Finset.mul_sum]
      unfold M
      ring
    have hh := uniform_density_variational L (fun _ => 1/N) w (fun S => lam*Y S) C M
      (fun _ _ => div_nonneg zero_le_one hN.le)
      (fun S hS => ⟨by dsimp [w]; linarith [(hrad S hS).2],
        by dsimp [w]; linarith [(hrad S hS).1]⟩) hM hMeq hNorm
    have hlhs : (∑ S ∈ L, (1/N)*(w S*(lam*Y S))) = lam*E := by
      calc
        _ = (lam/N)*(∑ S ∈ L, w S*Y S) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro S hS
          ring
        _ = _ := by rw [hweighted]; unfold E; ring
    have hmgf : Real.log M ≤ rho*lam^2/2 := centered_log_mgf X U hUX hX j hj lam hl.le
    rw [hlhs] at hh
    linarith
  exact optimize_gaussian E (Real.log C) rho (Real.log_pos hC) hrho hopt

end TruthMines.Results.EDSFixedAlphabet.CenteredMoments
