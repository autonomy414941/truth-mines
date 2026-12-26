module

public import TruthMines.Results.WilsonSlabOverlap.Failures

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open Filter

variable {δ p x : ℝ}

theorem choose_tests (hx : 0 < x) (hδ : 0 < δ) :
    ∃ (K : ℝ) (M N : ℕ), 0 ≤ K ∧ 0 < M ∧ 0 < N ∧ 32 * Real.exp (6-K) ≤ x ∧
      24 * Real.exp 6 / M ≤ x ∧ (128*K+1)^2 < δ * ((N : ℝ)/2 * level M^2) := by
  let K := max 0 (6 - Real.log (x/32))
  have hK : 0 ≤ K := le_max_left _ _
  have hn : 32 * Real.exp (6-K) ≤ x := by
    have he : 6-K ≤ Real.log (x/32) := by
      linarith [show 6-Real.log (x/32) ≤ K from le_max_right _ _]
    have hu := Real.exp_le_exp.mpr he
    rw [Real.exp_log (by positivity)] at hu
    linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (24 * Real.exp 6 / x)
  have hM' : (0 : ℝ) < M := lt_trans (by positivity) hM
  have ha : 24 * Real.exp 6 / M ≤ x := by
    rw [div_le_iff₀ hM',mul_comm x]
    exact ((div_lt_iff₀ hx).mp hM).le
  have hl : 0 < level M := by unfold level; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((128*K+1)^2 / (δ/2 * level M^2))
  have hN' : (0 : ℝ) < N := lt_trans (by positivity) hN
  refine ⟨K,M,N,hK,by exact_mod_cast hM',by exact_mod_cast hN',hn,ha,?_⟩
  exact ((div_lt_iff₀ (by positivity)).mp hN).trans_eq (by ring)

theorem choose_radius (N : ℕ) : ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t →
    t * (Fintype.card (Tests N) * rowError N (radius η t)) ≤ 1 := by
  let A : ℝ := Fintype.card (Tests N) * (12 + 24 * (N : ℝ))
  have ha : 0 ≤ A := by unfold A; positivity
  let η := 1/(A+1)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,fun t ht => ?_⟩
  rw [rowError,radius_square hη ht]
  calc
    _ = A * η := by unfold A; field_simp
    _ ≤ 1 := by unfold η; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith

theorem tuning_exists (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ M N K η, ∀ᶠ t in atTop, Tuning M N t K (radius η t) δ p := by
  have hq : 0 < rate p := by unfold rate; positivity
  obtain ⟨K,M,N,hK,hM,hN,hk,hm,hn⟩ := choose_tests (pow_pos hq (Fintype.card Cause)) hδ
  obtain ⟨η,hη,he⟩ := choose_radius N
  have hc : 0 < singleRate N p ^ 6 := by unfold singleRate; positivity
  refine ⟨M,N,K,η,?_⟩
  filter_upwards [chess_small hη hc,eventually_ge_atTop 2,eventually_ge_atTop (16*η)] with
    t ht ht' ht''
  have ht₀ : 0 < t := by linarith
  exact ⟨hM,hN,ht',hK,Real.sqrt_nonneg _,
    Real.sqrt_le_iff.mpr ⟨by norm_num,(div_le_iff₀ ht₀).mpr (by linarith)⟩,
    hδ.le,hδ',hp.le,hp',he t ht₀,hn,ht,hk,hm⟩

/-- A uniform bound on every prescribed set of separated unreliable sites.
The same coupling and size cutoffs work for all planes. -/
theorem local_order (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ (B : ℝ) (n₀ : ℕ), ∀ b : ℝ, B ≤ b → ∀ n : ℕ, [NeZero n] → Even n → n₀ ≤ n →
      ∀ o : Plane, Joint (replicaLaw n b) (separate o) (unreliable o δ) p := by
  obtain ⟨M,N,K,η,h⟩ := tuning_exists hδ hδ' hp hp'
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨T^2,6*N+4,fun b hb n _ heven hn o => ?_⟩
  have hb' : 0 ≤ b := (sq_nonneg T).trans hb
  have ht : T ≤ Real.sqrt b :=
    (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hb)
  have hu := column_joint (hT _ ht) hn heven o
  rwa [Real.sq_sqrt hb'] at hu

end TruthMines.Results.WilsonSlabOverlap
