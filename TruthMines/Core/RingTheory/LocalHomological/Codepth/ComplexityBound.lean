module

public import TruthMines.Core.RingTheory.LocalHomological.Codepth.AverageLoss
public import TruthMines.Core.RingTheory.LocalHomological.Codepth.Complexity

@[expose] public noncomputable section

universe u

namespace TruthMines.Core.RingTheory.LocalHomological.Codepth

open _root_.CategoryTheory _root_.CategoryTheory.Limits IsLocalRing
open TruthMines.Core.RingTheory.LocalHomological
open TruthMines.Core.RingTheory.LocalHomological.ComplexTensor

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- Polynomially bounded Betti growth has the required exponential
upper bounds, by an ordinary summable polynomial-geometric series. -/
theorem polynomial_subexp (X : FiniteMod R)
    (h : ∃ C : ℝ, ∃ d : ℕ, 0<C ∧ ∀ n, (X.rank n:ℝ)≤C*((n+1:ℕ):ℝ)^d) :
    SubexpUpper (normalized (bettiSeq X) 1) := by
  obtain ⟨C,d,hC,h⟩ := h
  intro γ hγ
  have hγ' : 0 < γ := by linarith
  have ht := inv_pos.mpr hγ'
  have ht' := (inv_lt_one₀ hγ').mpr hγ
  let B := polynomialMoment d γ⁻¹
  have hB : 0≤B := (polynomialMoment_ge_one d ht ht').trans' zero_le_one
  refine ⟨C*B,by positivity,fun n => ?_⟩
  have hh := (summable_polynomial_geometric d ht ht').le_tsum n (fun m hm => by positivity)
  change ((n+1:ℕ):ℝ)^d * γ⁻¹^n ≤ B at hh
  rw [inv_pow, ← div_eq_mul_inv] at hh
  have hn := (div_le_iff₀ (pow_pos hγ' n)).mp hh
  simp only [normalized, one_pow, div_one, bettiSeq]
  exact (h n).trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hn hC.le)

theorem ghost_means_contradiction (G : MaximalGenerators R) (X : FiniteMod R)
    (c : ℕ) (hc : 0<c) (hle : c≤G.e)
    (hh : ∀ i : ℤ, i < -(c:ℤ) → IsZero (G.complex.obj.homology i))
    (hb : ∀ n, 0 < (X.rank n:ℝ))
    (hu : SubexpUpper (normalized (bettiSeq X) 1))
    (hunb : UnboundedMoment (normalized (bettiSeq X) 1) (c-1)) : False := by
  obtain ⟨A,kill⟩ := exists_bettiMean_polynomial hb one_pos hu (c-1) hunb
  have H : ∀ s≤c+1, ∀ ns : List ℕ, ns.length=c+1-s →
      (ns.map (bettiSeq X)).prod ≤ errorTotal (meanTheory G X hb hu A s) X ns.sum
        (unitCpx R) ns := by
    intro s
    induction s with
    | zero =>
      intro hs ns hn
      exact cut_product_inequality G X c hle hh ns (by simpa using hn)
    | succ s ih =>
      intro hs ns hn
      have hs' : s≤c := by omega
      let k := c+1-(s+1)
      have hk : k+1=c+1-s := by dsimp [k]; omega
      apply remove_last X hb hu A G s (c-1) k (by omega) kill
      · intro ms hm
        exact ih (by omega) ms (hm.trans hk)
      · exact hn
  have h := H (c+1) le_rfl [] (by simp)
  simp [errorTotal] at h
  exact (not_le_of_gt (zero_lt_one : (0:ℝ)<1)) h

/-- The native rank of each finite module of finite complexity has
precisely the bound demanded by the codepth, not an unspecified
ring-dependent larger polynomial exponent. -/
theorem rank_complexity_codepth (G : MaximalGenerators R) (X : FiniteMod R)
    (c : ℕ) (hc : c≤G.e)
    (hh : ∀ i : ℤ, i < -(c:ℤ) → IsZero (G.complex.obj.homology i))
    (h : ∃ d, complexityLE X.rank d) : complexityLE X.rank c := by
  by_cases hzero : c=0
  · subst c
    refine ⟨G.e+1,fun n hn => ?_⟩
    have hh' := cut_product_inequality G X 0 hc hh [n] (by simp)
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      bettiSeq,List.sum_cons,List.sum_nil,add_zero,errorTotal,cutLoss] at hh'
    have hmid := hh'.trans (min_le_right _ _)
    change (X.rank n:ℝ) ≤ G.baseTheory.value (n:ℤ)
      (finiteTensor X.freeCpx.toFiniteComplex (unitCpx R)) at hmid
    rw [G.baseTheory.tensorUnit_value, G.base_resolution_vanish X n (by omega)] at hmid
    exact Nat.eq_zero_of_le_zero (by exact_mod_cast hmid)
  by_cases hz : ∃ N, X.rank N=0
  · obtain ⟨N,hN⟩ := hz
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    obtain ⟨C,hC,hB⟩ := X.finiteRank_bound N hN k (r:=1) le_rfl
    exact ⟨C,hC,fun n => by simpa using hB n⟩
  have hb : ∀ n, 0 < (X.rank n:ℝ) := fun n =>
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h => hz ⟨n,h⟩))
  obtain ⟨d,hd⟩ := h
  have hp : ∃ C : ℝ, ∃ k : ℕ, 0<C ∧ ∀ n, (X.rank n:ℝ)≤C*((n+1:ℕ):ℝ)^k := by
    cases d with
    | zero =>
      obtain ⟨N,hN⟩ := hd
      exact (hz ⟨N,hN N le_rfl⟩).elim
    | succ d =>
      obtain ⟨C,hC,hB⟩ := hd
      exact ⟨C,d,hC,hB⟩
  have hu := polynomial_subexp X hp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hzero
  by_contra h
  have hunb : UnboundedMoment (normalized (bettiSeq X) 1) k := by
    intro C hC
    have h' : ¬ ∀ n, (X.rank n:ℝ)≤C*((n+1:ℕ):ℝ)^k := by
      intro hB; exact h ⟨C,hC,hB⟩
    obtain ⟨n,hn⟩ := not_forall.mp h'
    exact ⟨n,by simpa [normalized,bettiSeq] using lt_of_not_ge hn⟩
  exact ghost_means_contradiction G X (k+1) (by omega) hc hh hb hu (by simpa using hunb)

/-- Avramov's Problem 4.3.4, for arbitrary Noetherian local rings and
all finite modules, with complexity defined by the native Betti functor. -/
theorem complexity_le_codepth :
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
    (∃ d : ℕ, complexityLE (betti R M) d) →
      ∃ t : ℕ, IsLocalRing.depth (ModuleCat.of R R) = t ∧
        t ≤ Module.finrank (ResidueField R) (CotangentSpace R) ∧
        complexityLE (betti R M) (Module.finrank (ResidueField R) (CotangentSpace R) - t) := by
  intro R _ _ _ M _ _ _ h
  obtain ⟨G,hG⟩ := exists_minimalGenerators R
  obtain ⟨t,ht,hte,hvanish⟩ := depth_witness_koszul_vanish G
  let X : FiniteMod R := FiniteMod.mk (ModuleCat.of R M) inferInstance
  have hb : betti R M=X.rank := by
    funext n
    exact X.betti_eq_rank n
  refine ⟨t,ht,by omega,?_⟩
  rw [hb,← hG]
  apply rank_complexity_codepth G X (G.e-t) (by omega)
  · intro i hi
    let j := (-i).toNat
    have hj : -(j:ℤ)=i := by dsimp [j]; omega
    rw [← hj]
    exact hvanish j (by dsimp [j]; omega)
  · rw [hb] at h
    exact h

end TruthMines.Core.RingTheory.LocalHomological.Codepth
