import TruthMines.UnconditionalPrimeGaps.ProbedOrdinarySieveCoupled

/-!
# Probe Packet Algebra, Continuum Collar Bounds, and Canonical Symmetric Orbit Reduction

First half of the three-array probed ordinary sieve assembly (completed in `ProbedOrdinarySieve`).
Defines `ProbePacket`, the `Option SmoothTruncProbe` / `mergeOptionProbe` algebra expanding
`1`, `V_n`, and `V_n^2` into `SiteInsertion` configurations with `≤ 4` active sites, the continuum
three-array `S₁` energy `probedThreeArrayEnergy`, `L¹ × L^∞` smooth-atom collar perturbation bounds,
and the exact canonical `0..4`-site orbit reduction for coordinate-symmetric profiles `(F, U)`.

## Main Results
- `ProbePacket.evalDiscrete_eq_sum_terms` & `ProbePacket.evalDiscrete_sq_eq_sum_terms`: exact
  finite expansion of `V_n` and `V_n^2` into `≤ 4`-active-site `SiteInsertion` configurations.
- `probedThreeArrayBilinear_approx`: uniform `L¹ × L^∞` continuum approximation of
  `probedThreeArrayEnergy` by finite combinations of `SmoothExpSimplexAtom`s.
- `multiSitePairing_perm_truncSimplex`: coordinate-permutation invariance of `multiSitePairing`.
- `totalTwoArrayMarginalEnergy_eq_mul_zero` & `probedThreeArrayEnergy_eq_canonical`: exact orbit
  reduction collapsing all symmetric `(k + 1)`-site probe pairings onto sites `0, 1, 2, 3`.
-/

set_option autoImplicit false

open scoped BigOperators
open Complex MeasureTheory Set Filter TruthMines.TwinPrimeActiveTubeBounds

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 1: `Option SmoothTruncProbe` Algebra, `ProbePacket`, and Continuum Three-Array Energy -/

/-- Lift an optional 1-site smooth probe to a `SiteInsertion` (`none` or `one`). -/
def optToInsertion : Option SmoothTruncProbe → SiteInsertion
  | none => .none
  | some P => .one P

/-- Pointwise multiplication of two optional 1-site smooth probes at the same site. -/
def mergeOptionProbe : Option SmoothTruncProbe → Option SmoothTruncProbe → SiteInsertion
  | none, none => .none
  | some P, none => .one P
  | none, some Q => .one Q
  | some P, some Q => .two P Q

/-- Logarithmic cutoff of an optional 1-site probe. -/
noncomputable def optProbeCutoff : Option SmoothTruncProbe → ℝ
  | none => 0
  | some P => P.cutoff

lemma optProbeCutoff_nonneg (o : Option SmoothTruncProbe) : 0 ≤ optProbeCutoff o := by
  cases o with
  | none => exact le_rfl
  | some P => exact P.cutoff_pos.le

lemma cutoff_optToInsertion (o : Option SmoothTruncProbe) :
    (optToInsertion o).cutoff = optProbeCutoff o := by
  cases o <;> rfl

lemma cutoff_mergeOptionProbe (o₁ o₂ : Option SmoothTruncProbe) :
    (mergeOptionProbe o₁ o₂).cutoff = optProbeCutoff o₁ + optProbeCutoff o₂ := by
  cases o₁ <;> cases o₂ <;> simp [mergeOptionProbe, optProbeCutoff, SiteInsertion.cutoff]

lemma siteProbeVal_mul_optToInsertion (W' N : ℕ) (logR : ℝ) (M : ℕ)
    (o₁ o₂ : Option SmoothTruncProbe) :
    siteProbeVal W' N logR M (optToInsertion o₁) *
      siteProbeVal W' N logR M (optToInsertion o₂) =
      siteProbeVal W' N logR M (mergeOptionProbe o₁ o₂) := by
  cases o₁ <;> cases o₂ <;> simp [optToInsertion, mergeOptionProbe, siteProbeVal]

lemma prod_siteProbeVal_mul_optToInsertion {n : ℕ} (W' N : ℕ) (logR : ℝ)
    (h_vec : Fin n → ℕ) (m : ℕ) (π₁ π₂ : Fin n → Option SmoothTruncProbe) :
    (∏ l : Fin n, siteProbeVal W' N logR (m + h_vec l) (optToInsertion (π₁ l))) *
      (∏ l : Fin n, siteProbeVal W' N logR (m + h_vec l) (optToInsertion (π₂ l))) =
      ∏ l : Fin n, siteProbeVal W' N logR (m + h_vec l) (mergeOptionProbe (π₁ l) (π₂ l)) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun l _ =>
    siteProbeVal_mul_optToInsertion W' N logR (m + h_vec l) (π₁ l) (π₂ l))

/-- Symmetric three-array probe packet `V = c_star + ∑_{i, a} P_{L, a}(i) + ∑_{i < j} H(i) H(j)`
where `H(i) = ∑_b P_{H, b}(i)`. Scalar weights are absorbed directly into `SmoothTruncProbe.coeff`. -/
structure ProbePacket where
  c_star : ℝ
  numL : ℕ
  probeL : Fin numL → SmoothTruncProbe
  numH : ℕ
  probeH : Fin numH → SmoothTruncProbe

/-- Trivial zero probe packet (`V = 0`), reducing the three-array sieve to the two-array sieve. -/
def ProbePacket.zero : ProbePacket where
  c_star := 0
  numL := 0
  probeL := Fin.elim0
  numH := 0
  probeH := Fin.elim0

/-- Discrete site-symmetric probe packet evaluation at integer `m`:
`c_star + ∑_{i, a} P_{L, a}(m + h_i) + (1 / 2) ∑_{i ≠ j} (∑_{b₁} P_{H, b₁}(m + h_i)) (∑_{b₂} P_{H, b₂}(m + h_j))`. -/
noncomputable def ProbePacket.evalDiscrete {n : ℕ} (pkt : ProbePacket)
    (W' N : ℕ) (logR : ℝ) (h_vec : Fin n → ℕ) (m : ℕ) : ℝ :=
  pkt.c_star +
    (∑ i : Fin n, ∑ a : Fin pkt.numL,
      siteProbeVal W' N logR (m + h_vec i) (.one (pkt.probeL a))) +
    (1 / 2 : ℝ) *
      (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2),
        (∑ b₁ : Fin pkt.numH, siteProbeVal W' N logR (m + h_vec p.1) (.one (pkt.probeH b₁))) *
        (∑ b₂ : Fin pkt.numH, siteProbeVal W' N logR (m + h_vec p.2) (.one (pkt.probeH b₂))))

/-- Equivalence between `(1 / 2) ∑_{i ≠ j} H(i) H(j)` and the ordered pair sum `∑_{i < j} H(i) H(j)`. -/
lemma ProbePacket.evalDiscrete_eq_lt {n : ℕ} (pkt : ProbePacket)
    (W' N : ℕ) (logR : ℝ) (h_vec : Fin n → ℕ) (m : ℕ) :
    pkt.evalDiscrete W' N logR h_vec m =
      pkt.c_star +
        (∑ i : Fin n, ∑ a : Fin pkt.numL,
          siteProbeVal W' N logR (m + h_vec i) (.one (pkt.probeL a))) +
        (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
          (∑ b₁ : Fin pkt.numH, siteProbeVal W' N logR (m + h_vec p.1) (.one (pkt.probeH b₁))) *
          (∑ b₂ : Fin pkt.numH, siteProbeVal W' N logR (m + h_vec p.2) (.one (pkt.probeH b₂)))) := by
  unfold ProbePacket.evalDiscrete
  congr 1
  let H : Fin n → ℝ := fun i =>
    ∑ b : Fin pkt.numH, siteProbeVal W' N logR (m + h_vec i) (.one (pkt.probeH b))
  let S_ne := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)
  let S_lt := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
  let S_gt := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1)
  have hunion : S_ne = S_lt ∪ S_gt := by
    ext ⟨i, j⟩
    simp only [S_ne, S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hswap : (∑ p ∈ S_gt, H p.1 * H p.2) = ∑ p ∈ S_lt, H p.1 * H p.2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      cases heq; rfl
    · intro ⟨i, j⟩ hp
      exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
    · intro ⟨i, j⟩ _
      exact mul_comm (H i) (H j)
  change (1 / 2 : ℝ) * (∑ p ∈ S_ne, H p.1 * H p.2) = ∑ p ∈ S_lt, H p.1 * H p.2
  rw [hunion, Finset.sum_union hdisj, hswap]
  ring

/-- Finite index type enumerating all 1-factor terms of a `ProbePacket` on `n` sites. -/
abbrev ProbeTermIdx (n : ℕ) (pkt : ProbePacket) : Type :=
  Unit ⊕ (Fin n × Fin pkt.numL) ⊕
    ({p : Fin n × Fin n // p.1 ≠ p.2} × Fin pkt.numH × Fin pkt.numH)

/-- Real coefficient of an indexed 1-factor term in `ProbePacket`. -/
noncomputable def probeTermWeight (n : ℕ) (pkt : ProbePacket) : ProbeTermIdx n pkt → ℝ
  | Sum.inl () => pkt.c_star
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 1 / 2

/-- Optional site-probe assignment of an indexed 1-factor term in `ProbePacket`. -/
def probeTermAssign (n : ℕ) (pkt : ProbePacket) :
    ProbeTermIdx n pkt → Fin n → Option SmoothTruncProbe
  | Sum.inl (), _ => none
  | Sum.inr (Sum.inl (i, a)), l => if l = i then some (pkt.probeL a) else none
  | Sum.inr (Sum.inr (⟨(i, j), _⟩, b₁, b₂)), l =>
      if l = i then some (pkt.probeH b₁) else if l = j then some (pkt.probeH b₂) else none

lemma prod_siteProbeVal_single {n : ℕ} (W' N : ℕ) (logR : ℝ) (h_vec : Fin n → ℕ) (m : ℕ)
    (i : Fin n) (P : SmoothTruncProbe) :
    (∏ l : Fin n,
        siteProbeVal W' N logR (m + h_vec l)
          (optToInsertion (if l = i then some P else none))) =
      siteProbeVal W' N logR (m + h_vec i) (.one P) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hhead : siteProbeVal W' N logR (m + h_vec i)
      (optToInsertion (if i = i then some P else none)) =
      siteProbeVal W' N logR (m + h_vec i) (.one P) := by
    simp [optToInsertion]
  have h1 : (∏ x ∈ Finset.univ.erase i,
      siteProbeVal W' N logR (m + h_vec x)
        (optToInsertion (if x = i then some P else none))) = 1 := by
    refine Finset.prod_eq_one (fun l hl => ?_)
    have hne : l ≠ i := Finset.ne_of_mem_erase hl
    simp [hne, optToInsertion, siteProbeVal]
  rw [hhead, h1, mul_one]

lemma prod_siteProbeVal_pair {n : ℕ} (W' N : ℕ) (logR : ℝ) (h_vec : Fin n → ℕ) (m : ℕ)
    {i j : Fin n} (hij : i ≠ j) (P₁ P₂ : SmoothTruncProbe) :
    (∏ l : Fin n,
        siteProbeVal W' N logR (m + h_vec l)
          (optToInsertion (if l = i then some P₁ else if l = j then some P₂ else none))) =
      siteProbeVal W' N logR (m + h_vec i) (.one P₁) *
        siteProbeVal W' N logR (m + h_vec j) (.one P₂) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hj_mem : j ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
  have hhead1 : siteProbeVal W' N logR (m + h_vec i)
      (optToInsertion (if i = i then some P₁ else if i = j then some P₂ else none)) =
      siteProbeVal W' N logR (m + h_vec i) (.one P₁) := by
    simp [optToInsertion]
  have hhead2 : siteProbeVal W' N logR (m + h_vec j)
      (optToInsertion (if j = i then some P₁ else if j = j then some P₂ else none)) =
      siteProbeVal W' N logR (m + h_vec j) (.one P₂) := by
    simp [hij.symm, optToInsertion]
  have h1 : (∏ x ∈ (Finset.univ.erase i).erase j,
      siteProbeVal W' N logR (m + h_vec x)
        (optToInsertion (if x = i then some P₁ else if x = j then some P₂ else none))) = 1 := by
    refine Finset.prod_eq_one (fun l hl => ?_)
    have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
    have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    simp [hli, hlj, optToInsertion, siteProbeVal]
  rw [hhead1, hhead2, h1, mul_one]

/-- Exact expansion of `pkt.evalDiscrete` as a finite sum over `ProbeTermIdx n pkt`. -/
lemma ProbePacket.evalDiscrete_eq_sum_terms {n : ℕ} (pkt : ProbePacket)
    (W' N : ℕ) (logR : ℝ) (h_vec : Fin n → ℕ) (m : ℕ) :
    pkt.evalDiscrete W' N logR h_vec m =
      ∑ idx : ProbeTermIdx n pkt,
        probeTermWeight n pkt idx *
          ∏ l : Fin n,
            siteProbeVal W' N logR (m + h_vec l)
              (optToInsertion (probeTermAssign n pkt idx l)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
  have hc : probeTermWeight n pkt (Sum.inl default) *
      (∏ l : Fin n, siteProbeVal W' N logR (m + h_vec l)
        (optToInsertion (probeTermAssign n pkt (Sum.inl default) l))) = pkt.c_star := by
    simp [probeTermWeight, probeTermAssign, optToInsertion, siteProbeVal]
  have hL : (∑ x : Fin n × Fin pkt.numL,
      probeTermWeight n pkt (Sum.inr (Sum.inl x)) *
        (∏ l : Fin n, siteProbeVal W' N logR (m + h_vec l)
          (optToInsertion (probeTermAssign n pkt (Sum.inr (Sum.inl x)) l)))) =
      ∑ i : Fin n, ∑ a : Fin pkt.numL,
        siteProbeVal W' N logR (m + h_vec i) (.one (pkt.probeL a)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ => ?_))
    dsimp [probeTermWeight, probeTermAssign]
    rw [one_mul, prod_siteProbeVal_single]
  have hH : (∑ x : {p : Fin n × Fin n // p.1 ≠ p.2} × Fin pkt.numH × Fin pkt.numH,
      probeTermWeight n pkt (Sum.inr (Sum.inr x)) *
        (∏ l : Fin n, siteProbeVal W' N logR (m + h_vec l)
          (optToInsertion (probeTermAssign n pkt (Sum.inr (Sum.inr x)) l)))) =
      (1 / 2 : ℝ) *
        (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2),
          (∑ b₁ : Fin pkt.numH, siteProbeVal W' N logR (m + h_vec p.1) (.one (pkt.probeH b₁))) *
          (∑ b₂ : Fin pkt.numH, siteProbeVal W' N logR (m + h_vec p.2) (.one (pkt.probeH b₂)))) := by
    rw [Fintype.sum_prod_type]
    have hper_p : ∀ q : {p : Fin n × Fin n // p.1 ≠ p.2},
        (∑ b : Fin pkt.numH × Fin pkt.numH,
          probeTermWeight n pkt (Sum.inr (Sum.inr (q, b))) *
            (∏ l : Fin n, siteProbeVal W' N logR (m + h_vec l)
              (optToInsertion (probeTermAssign n pkt (Sum.inr (Sum.inr (q, b))) l)))) =
        (1 / 2 : ℝ) *
          ((∑ b₁ : Fin pkt.numH, siteProbeVal W' N logR (m + h_vec q.1.1) (.one (pkt.probeH b₁))) *
           (∑ b₂ : Fin pkt.numH, siteProbeVal W' N logR (m + h_vec q.1.2) (.one (pkt.probeH b₂)))) := by
      rintro ⟨⟨i, j⟩, hij⟩
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b₁ _ => Finset.sum_congr rfl (fun b₂ _ => ?_))
      dsimp [probeTermWeight, probeTermAssign]
      rw [prod_siteProbeVal_pair W' N logR h_vec m hij]
    simp_rw [hper_p, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_subtype ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2))
      (fun _ => by simp)
      (fun p => (∑ b₁ : Fin pkt.numH, siteProbeVal W' N logR (m + h_vec p.1) (.one (pkt.probeH b₁))) *
        (∑ b₂ : Fin pkt.numH, siteProbeVal W' N logR (m + h_vec p.2) (.one (pkt.probeH b₂)))) |>.symm
  rw [hc, hL, hH]
  unfold ProbePacket.evalDiscrete
  ring

/-- Exact expansion of `(pkt.evalDiscrete)^2` via `mergeOptionProbe`. -/
lemma ProbePacket.evalDiscrete_sq_eq_sum_terms {n : ℕ} (pkt : ProbePacket)
    (W' N : ℕ) (logR : ℝ) (h_vec : Fin n → ℕ) (m : ℕ) :
    (pkt.evalDiscrete W' N logR h_vec m) ^ 2 =
      ∑ idx₁ : ProbeTermIdx n pkt, ∑ idx₂ : ProbeTermIdx n pkt,
        (probeTermWeight n pkt idx₁ * probeTermWeight n pkt idx₂) *
          ∏ l : Fin n,
            siteProbeVal W' N logR (m + h_vec l)
              (mergeOptionProbe (probeTermAssign n pkt idx₁ l) (probeTermAssign n pkt idx₂ l)) := by
  rw [sq, pkt.evalDiscrete_eq_sum_terms, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun idx₁ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun idx₂ _ => ?_)
  have hmul :
      (probeTermWeight n pkt idx₁ *
        ∏ l : Fin n, siteProbeVal W' N logR (m + h_vec l)
          (optToInsertion (probeTermAssign n pkt idx₁ l))) *
      (probeTermWeight n pkt idx₂ *
        ∏ l : Fin n, siteProbeVal W' N logR (m + h_vec l)
          (optToInsertion (probeTermAssign n pkt idx₂ l))) =
      (probeTermWeight n pkt idx₁ * probeTermWeight n pkt idx₂) *
        ((∏ l : Fin n, siteProbeVal W' N logR (m + h_vec l)
            (optToInsertion (probeTermAssign n pkt idx₁ l))) *
         (∏ l : Fin n, siteProbeVal W' N logR (m + h_vec l)
            (optToInsertion (probeTermAssign n pkt idx₂ l)))) := by ring
  rw [hmul, prod_siteProbeVal_mul_optToInsertion]

/-- Every 1-factor term of `ProbePacket` activates at most `2` sites. -/
lemma activeSites_probeTermAssign_le_two {n : ℕ} (pkt : ProbePacket)
    (idx : ProbeTermIdx n pkt) :
    open Classical in
    (Finset.univ.filter
      (fun l : Fin n => optToInsertion (probeTermAssign n pkt idx l) ≠ SiteInsertion.none)).card ≤ 2 := by
  classical
  rcases idx with ⟨⟩ | ⟨i, a⟩ | ⟨⟨⟨i, j⟩, _⟩, b₁, b₂⟩
  · have h0 : Finset.univ.filter
        (fun l : Fin n =>
          optToInsertion (probeTermAssign n pkt (Sum.inl ()) l) ≠ SiteInsertion.none) = ∅ := by
      ext l; simp [probeTermAssign, optToInsertion]
    rw [h0]; simp
  · refine (Finset.card_le_card (t := ({i} : Finset (Fin n))) ?_).trans
      ((Finset.card_singleton i).le.trans (by decide : 1 ≤ 2))
    intro l hl
    have hne := (Finset.mem_filter.mp hl).2
    rw [Finset.mem_singleton]
    by_contra hli
    exact hne (by simp [probeTermAssign, hli, optToInsertion])
  · refine (Finset.card_le_card (t := ({i, j} : Finset (Fin n))) ?_).trans Finset.card_le_two
    intro l hl
    have hne := (Finset.mem_filter.mp hl).2
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    push Not at hnot
    exact hne (by simp [probeTermAssign, hnot.1, hnot.2, optToInsertion])

lemma activeSites_probeTermAssign_le_four {n : ℕ} (pkt : ProbePacket)
    (idx : ProbeTermIdx n pkt) :
    open Classical in
    (Finset.univ.filter
      (fun l : Fin n => optToInsertion (probeTermAssign n pkt idx l) ≠ SiteInsertion.none)).card ≤ 4 :=
  (activeSites_probeTermAssign_le_two pkt idx).trans (by decide)

/-- Every merged 2-factor term of `ProbePacket` activates at most `4` sites. -/
lemma activeSites_merge_probeTermAssign_le_four {n : ℕ} (pkt : ProbePacket)
    (idx₁ idx₂ : ProbeTermIdx n pkt) :
    open Classical in
    (Finset.univ.filter
      (fun l : Fin n =>
        mergeOptionProbe (probeTermAssign n pkt idx₁ l) (probeTermAssign n pkt idx₂ l) ≠
          SiteInsertion.none)).card ≤ 4 := by
  classical
  let S₁ := Finset.univ.filter
    (fun l : Fin n => optToInsertion (probeTermAssign n pkt idx₁ l) ≠ SiteInsertion.none)
  let S₂ := Finset.univ.filter
    (fun l : Fin n => optToInsertion (probeTermAssign n pkt idx₂ l) ≠ SiteInsertion.none)
  have hsub : (Finset.univ.filter
      (fun l : Fin n =>
        mergeOptionProbe (probeTermAssign n pkt idx₁ l) (probeTermAssign n pkt idx₂ l) ≠
          SiteInsertion.none)) ⊆ S₁ ∪ S₂ := by
    intro l hl
    have hne := (Finset.mem_filter.mp hl).2
    rw [Finset.mem_union]
    by_contra hnot
    push Not at hnot
    have h1 : optToInsertion (probeTermAssign n pkt idx₁ l) = .none := by
      by_contra hc; exact hnot.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hc⟩)
    have h2 : optToInsertion (probeTermAssign n pkt idx₂ l) = .none := by
      by_contra hc; exact hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hc⟩)
    cases ho1 : probeTermAssign n pkt idx₁ l with
    | none =>
      cases ho2 : probeTermAssign n pkt idx₂ l with
      | none => exact hne (by simp [ho1, ho2, mergeOptionProbe])
      | some Q => rw [ho2] at h2; simp [optToInsertion] at h2
    | some P => rw [ho1] at h1; simp [optToInsertion] at h1
  calc _ ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    _ ≤ 2 + 2 := Nat.add_le_add
        (activeSites_probeTermAssign_le_two pkt idx₁)
        (activeSites_probeTermAssign_le_two pkt idx₂)
    _ = 4 := rfl

/-- Total cutoff bound `≤ C_V` for any 1-factor term of `ProbePacket`. -/
lemma sum_cutoff_probeTermAssign_le {n : ℕ} (pkt : ProbePacket) {C_V : ℝ}
    (hCV : 0 ≤ C_V)
    (hL_cut : ∀ a : Fin pkt.numL, (pkt.probeL a).cutoff ≤ C_V)
    (hH_cut : ∀ b₁ b₂ : Fin pkt.numH, (pkt.probeH b₁).cutoff + (pkt.probeH b₂).cutoff ≤ C_V)
    (idx : ProbeTermIdx n pkt) :
    (∑ l : Fin n, (optToInsertion (probeTermAssign n pkt idx l)).cutoff) ≤ C_V := by
  simp_rw [cutoff_optToInsertion]
  rcases idx with ⟨⟩ | ⟨i, a⟩ | ⟨⟨⟨i, j⟩, hij⟩, b₁, b₂⟩
  · simp [probeTermAssign, optProbeCutoff, hCV]
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have h0 : (∑ x ∈ Finset.univ.erase i,
        optProbeCutoff (probeTermAssign n pkt (Sum.inr (Sum.inl (i, a))) x)) = 0 := by
      refine Finset.sum_eq_zero (fun l hl => ?_)
      have hne : l ≠ i := Finset.ne_of_mem_erase hl
      simp [probeTermAssign, hne, optProbeCutoff]
    rw [h0, add_zero]
    dsimp [probeTermAssign]
    simp [optProbeCutoff, hL_cut a]
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
    have h0 : (∑ x ∈ (Finset.univ.erase i).erase j,
        optProbeCutoff (probeTermAssign n pkt
          (Sum.inr (Sum.inr (⟨(i, j), hij⟩, b₁, b₂))) x)) = 0 := by
      refine Finset.sum_eq_zero (fun l hl => ?_)
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      simp [probeTermAssign, hli, hlj, optProbeCutoff]
    rw [h0, add_zero]
    dsimp [probeTermAssign]
    simp [hij.symm, optProbeCutoff]
    exact hH_cut b₁ b₂

/-- Total cutoff bound `≤ 2 * C_V` for any merged 2-factor term of `ProbePacket`. -/
lemma sum_cutoff_merge_probeTermAssign_le {n : ℕ} (pkt : ProbePacket) {C_V : ℝ}
    (hCV : 0 ≤ C_V)
    (hL_cut : ∀ a : Fin pkt.numL, (pkt.probeL a).cutoff ≤ C_V)
    (hH_cut : ∀ b₁ b₂ : Fin pkt.numH, (pkt.probeH b₁).cutoff + (pkt.probeH b₂).cutoff ≤ C_V)
    (idx₁ idx₂ : ProbeTermIdx n pkt) :
    (∑ l : Fin n,
      (mergeOptionProbe (probeTermAssign n pkt idx₁ l) (probeTermAssign n pkt idx₂ l)).cutoff) ≤
      2 * C_V := by
  simp_rw [cutoff_mergeOptionProbe, Finset.sum_add_distrib, ← cutoff_optToInsertion]
  have h1 := sum_cutoff_probeTermAssign_le pkt hCV hL_cut hH_cut idx₁
  have h2 := sum_cutoff_probeTermAssign_le pkt hCV hL_cut hH_cut idx₂
  linarith

/-- Six-term bilinear algebraic expansion of `probedMajorantWeight F_n U_n V_n m`. -/
lemma probedMajorantWeight_expand (F_n U_n V_n : ℕ → ℝ) (m : ℕ) :
    probedMajorantWeight F_n U_n V_n m =
      (F_n m * F_n m)
        - 2 * (F_n m * F_n m * V_n m)
        + 2 * (F_n m * U_n m * V_n m)
        + 2 * (F_n m * F_n m * (V_n m) ^ 2)
        - 2 * (F_n m * U_n m * (V_n m) ^ 2)
        + (U_n m * U_n m * (V_n m) ^ 2) := by
  unfold probedMajorantWeight
  ring

/-- Dilated simplex truncation `1_{t ∈ dilatedSimplex n γ} * G t` on `ℝ^n`. -/
noncomputable def truncSimplex (n : ℕ) (γ : ℝ) (G : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) : ℝ :=
  open Classical in
  if t ∈ dilatedSimplex n γ then G t else 0

/-- Linear continuum `V`-pairing `∑_idx w_idx * multiSitePairing n (optToInsertion ∘ π_idx) Φ`. -/
noncomputable def probeLinearPairing (n : ℕ) (pkt : ProbePacket)
    (Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ idx : ProbeTermIdx n pkt,
    probeTermWeight n pkt idx *
      multiSitePairing n (fun l => optToInsertion (probeTermAssign n pkt idx l)) Φ

/-- Quadratic continuum `V^2`-pairing `∑_{idx₁, idx₂} w₁ w₂ * multiSitePairing n (mergeOptionProbe ...) Φ`. -/
noncomputable def probeQuadPairing (n : ℕ) (pkt : ProbePacket)
    (Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ idx₁ : ProbeTermIdx n pkt, ∑ idx₂ : ProbeTermIdx n pkt,
    (probeTermWeight n pkt idx₁ * probeTermWeight n pkt idx₂) *
      multiSitePairing n
        (fun l => mergeOptionProbe (probeTermAssign n pkt idx₁ l) (probeTermAssign n pkt idx₂ l)) Φ

/-- Continuum three-array bilinear energy functional for general profiles `f_F, f_U : ℝ^n → ℝ`. -/
noncomputable def probedThreeArrayBilinear (n : ℕ) (pkt : ProbePacket)
    (f_F f_U : (Fin n → ℝ) → ℝ) : ℝ :=
  let Φ_FF := fun x y : Fin n → ℝ => f_F x * f_F y
  let Φ_FU := fun x y : Fin n → ℝ => f_F x * f_U y
  let Φ_UU := fun x y : Fin n → ℝ => f_U x * f_U y
  multiSitePairing n (fun _ => .none) Φ_FF
    - 2 * probeLinearPairing n pkt Φ_FF
    + 2 * probeLinearPairing n pkt Φ_FU
    + 2 * probeQuadPairing n pkt Φ_FF
    - 2 * probeQuadPairing n pkt Φ_FU
    + probeQuadPairing n pkt Φ_UU

/-- Continuum three-array `S₁` denominator energy for profiles `(F, U)` on `(α Δ_n, β Δ_n)`. -/
noncomputable def probedThreeArrayEnergy (n : ℕ) (α β : ℝ) (pkt : ProbePacket)
    (F U : (Fin n → ℝ) → ℝ) : ℝ :=
  probedThreeArrayBilinear n pkt (truncSimplex n α F) (truncSimplex n β U)

/-! ## Section 2: `L¹ × L^∞` Continuum Collar Bounds and Coordinate-Permutation Invariance -/

lemma measurableSet_dilatedSimplex (n : ℕ) (γ : ℝ) : MeasurableSet (dilatedSimplex n γ) := by
  have heq : dilatedSimplex n γ =
      (⋂ i : Fin n, (fun t : Fin n → ℝ => t i) ⁻¹' Set.Ici (0 : ℝ)) ∩
        ((fun t : Fin n → ℝ => ∑ i : Fin n, t i) ⁻¹' Set.Iic γ) := by
    ext t
    simp [dilatedSimplex]
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter (fun i => (isClosed_Ici.preimage (continuous_apply i)).measurableSet)
  · have hcont : Continuous (fun t : Fin n → ℝ => ∑ i : Fin n, t i) :=
      continuous_finsetSum _ (fun i _ => continuous_apply i)
    exact (isClosed_Iic.preimage hcont).measurableSet

lemma measurable_truncSimplex {n : ℕ} (γ : ℝ) {G : (Fin n → ℝ) → ℝ} (hG : Measurable G) :
    Measurable (truncSimplex n γ G) := by
  classical
  have heq : truncSimplex n γ G = (dilatedSimplex n γ).indicator G := by
    ext t; simp [truncSimplex, Set.indicator]
  rw [heq]
  exact hG.indicator (measurableSet_dilatedSimplex n γ)

lemma truncSimplex_supp_box {n : ℕ} {γ B : ℝ} (hγB : γ ≤ B) (G : (Fin n → ℝ) → ℝ) :
    ∀ t : Fin n → ℝ, ¬ (∀ i : Fin n, 0 ≤ t i ∧ t i ≤ B) → truncSimplex n γ G t = 0 := by
  classical
  intro t hnot
  unfold truncSimplex
  refine ite_eq_right (fun hmem => hnot (fun i => ⟨hmem.1 i, ?_⟩))
  exact (Finset.single_le_sum (fun j _ => hmem.1 j) (Finset.mem_univ i)).trans (hmem.2.trans hγB)

lemma abs_truncSimplex_le {n : ℕ} {γ M_G : ℝ} (hMG_nn : 0 ≤ M_G) {G : (Fin n → ℝ) → ℝ}
    (hMG : ∀ t : Fin n → ℝ, (∀ i : Fin n, 0 ≤ t i ∧ t i ≤ γ) → |G t| ≤ M_G)
    (t : Fin n → ℝ) :
    |truncSimplex n γ G t| ≤ M_G := by
  classical
  unfold truncSimplex
  by_cases ht : t ∈ dilatedSimplex n γ
  · rw [ite_eq_left ht]
    exact hMG t (fun i => ⟨ht.1 i,
      (Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)).trans ht.2⟩)
  · rw [ite_eq_right ht, abs_zero]
    exact hMG_nn

lemma integrable_of_measurable_box_supp {n : ℕ} {B M : ℝ} (_hB : 0 ≤ B) (_hM : 0 ≤ M)
    {f : (Fin n → ℝ) → ℝ} (hf_m : Measurable f)
    (hf_supp : ∀ x : Fin n → ℝ, ¬ (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ B) → f x = 0)
    (hf_bd : ∀ x : Fin n → ℝ, |f x| ≤ M) :
    Integrable f volume := by
  let K_box : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) B)
  have hK_meas : MeasurableSet K_box :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hK_vol : volume K_box < ⊤ := by
    rw [MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Icc, sub_zero]
    exact ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)
  have hdom : Integrable (K_box.indicator (fun _ => M)) volume :=
    (integrableOn_const (hs := hK_vol.ne)).integrable_indicator hK_meas
  refine hdom.mono' hf_m.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ K_box
  · rw [Set.indicator_of_mem hx]; exact hf_bd x
  · have hnot : ¬ (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ B) :=
      fun hall => hx (Set.mem_univ_pi.mpr hall)
    rw [hf_supp x hnot, abs_zero, Set.indicator_of_notMem hx]

/-- Exact consistency with the two-array `L²` denominator when `pkt = ProbePacket.zero`. -/
lemma probedThreeArrayEnergy_zero {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (β : ℝ)
    {F U : (Fin n → ℝ) → ℝ} (hF : IsCoordPolynomial n F) :
    probedThreeArrayEnergy n α β ProbePacket.zero F U = dilatedSimplexEnergy n α F := by
  classical
  unfold probedThreeArrayEnergy probedThreeArrayBilinear
  have hlin0 : ∀ Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
      probeLinearPairing n ProbePacket.zero Φ = 0 := by
    intro Φ
    unfold probeLinearPairing
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
    have h1 : probeTermWeight n ProbePacket.zero (Sum.inl default) *
        multiSitePairing n
          (fun l => optToInsertion (probeTermAssign n ProbePacket.zero (Sum.inl default) l)) Φ = 0 := by
      simp [probeTermWeight, ProbePacket.zero]
    have h2 : (∑ x : Fin n × Fin ProbePacket.zero.numL,
        probeTermWeight n ProbePacket.zero (Sum.inr (Sum.inl x)) *
          multiSitePairing n
            (fun l => optToInsertion (probeTermAssign n ProbePacket.zero (Sum.inr (Sum.inl x)) l)) Φ) = 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero (fun _ _ => ?_)
      exact Finset.sum_eq_zero (fun a => Fin.elim0 a)
    have h3 : (∑ x : {p : Fin n × Fin n // p.1 ≠ p.2} × Fin ProbePacket.zero.numH × Fin ProbePacket.zero.numH,
        probeTermWeight n ProbePacket.zero (Sum.inr (Sum.inr x)) *
          multiSitePairing n
            (fun l => optToInsertion (probeTermAssign n ProbePacket.zero (Sum.inr (Sum.inr x)) l)) Φ) = 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero (fun _ _ => ?_)
      rw [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero (fun b₁ => Fin.elim0 b₁)
    rw [h1, h2, h3]; ring
  have hquad0 : ∀ Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
      probeQuadPairing n ProbePacket.zero Φ = 0 := by
    intro Φ
    unfold probeQuadPairing
    refine Finset.sum_eq_zero (fun idx₁ _ => ?_)
    rcases idx₁ with ⟨⟩ | ⟨_, a⟩ | ⟨_, b₁, _⟩
    · simp [probeTermWeight, ProbePacket.zero]
    · exact Fin.elim0 a
    · exact Fin.elim0 b₁
  simp only [hlin0, hquad0, mul_zero, sub_zero, add_zero]
  obtain ⟨M_F, hMF_pos, hMF_box⟩ := hF.exists_sup_bound_on_box (le_max_left (1 : ℝ) α)
  have hMF_α : ∀ t : Fin n → ℝ, (∀ i : Fin n, 0 ≤ t i ∧ t i ≤ α) → |F t| ≤ M_F :=
    fun t ht => hMF_box t (fun i => ⟨(ht i).1, (ht i).2.trans (le_max_right 1 α)⟩)
  have hf_m : Measurable (truncSimplex n α F) := measurable_truncSimplex α hF.continuous.measurable
  have hsq_int : Integrable (fun x : Fin n → ℝ => truncSimplex n α F x * truncSimplex n α F x) volume := by
    refine integrable_of_measurable_box_supp (B := α) (M := M_F * M_F) hα
      (mul_nonneg hMF_pos.le hMF_pos.le) (hf_m.mul hf_m)
      (fun x hx => by rw [truncSimplex_supp_box le_rfl F x hx, zero_mul])
      (fun x => by
        rw [abs_mul]
        exact mul_le_mul (abs_truncSimplex_le hMF_pos.le hMF_α x)
          (abs_truncSimplex_le hMF_pos.le hMF_α x) (abs_nonneg _) hMF_pos.le)
  rw [multiSitePairing_all_none_eq_integral n _ hsq_int (fun x hx => by
    have hnot : ¬ (x ∈ dilatedSimplex n α) := fun hm => hx hm.1
    unfold truncSimplex; rw [ite_eq_right hnot, zero_mul])]
  unfold dilatedSimplexEnergy
  rw [← MeasureTheory.integral_indicator (measurableSet_dilatedSimplex n α)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ dilatedSimplex n α
  · simp [truncSimplex, Set.indicator, hx, sq]
  · simp [truncSimplex, Set.indicator, hx]

/-- **1D Fubini Slice `L¹` Collar Bound on `ℝ^{k+1}`**:
If `f₁, f₂` vanish outside `[0, γ]^{k+1}` and on `{x ≥ 0 : γ < ∑ x_i}`, agree within `ε_unif`
on `{x ≥ 0 : ∑ x_i ≤ γ - η}`, and satisfy `|f₁ x - f₂ x| ≤ K_bd`, then
`∫ x, |f₁ x - f₂ x| ≤ γ ^ k * (ε_unif * γ + K_bd * η)`. -/
lemma integral_abs_collar_diff_le {k : ℕ} {γ η ε_unif K_bd : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (hε : 0 ≤ ε_unif) (hK : 0 ≤ K_bd)
    {f₁ f₂ : (Fin (k + 1) → ℝ) → ℝ}
    (hf₁_m : Measurable f₁) (hf₂_m : Measurable f₂)
    (hf_supp_box : ∀ x : Fin (k + 1) → ℝ,
      ¬ (∀ i : Fin (k + 1), 0 ≤ x i ∧ x i ≤ γ) → f₁ x - f₂ x = 0)
    (hf_supp_top : ∀ x : Fin (k + 1) → ℝ,
      (∀ i : Fin (k + 1), 0 ≤ x i) → γ < (∑ i : Fin (k + 1), x i) → f₁ x - f₂ x = 0)
    (hf_bd : ∀ x : Fin (k + 1) → ℝ, |f₁ x - f₂ x| ≤ K_bd)
    (hf_int : ∀ x : Fin (k + 1) → ℝ,
      (∀ i : Fin (k + 1), 0 ≤ x i) → (∑ i : Fin (k + 1), x i) ≤ γ - η →
        |f₁ x - f₂ x| ≤ ε_unif) :
    (∫ x : Fin (k + 1) → ℝ, |f₁ x - f₂ x|) ≤ γ ^ k * (ε_unif * γ + K_bd * η) := by
  let g : (Fin (k + 1) → ℝ) → ℝ := fun x => |f₁ x - f₂ x|
  have hg_m : Measurable g := continuous_abs.measurable.comp (hf₁_m.sub hf₂_m)
  have hg_int : Integrable g volume :=
    integrable_of_measurable_box_supp hγ.le hK hg_m
      (fun x hx => by dsimp [g]; rw [hf_supp_box x hx, abs_zero])
      (fun x => by dsimp [g]; rw [abs_abs]; exact hf_bd x)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  have he_mp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  have hsymm : ∀ p : ℝ × (Fin k → ℝ), e.symm p = (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ) := by
    intro ⟨x₀, x'⟩; ext i; refine Fin.cases (by simp [e]) (fun j => by simp [e]) i
  have hprod_int : Integrable (fun p : ℝ × (Fin k → ℝ) => g (Fin.cons p.1 p.2))
      (volume.prod volume) := by
    have h1 := (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hg_int
    have heq_fn : (g ∘ ⇑e.symm) = fun p : ℝ × (Fin k → ℝ) => g (Fin.cons p.1 p.2) := by
      ext p; dsimp [Function.comp]; rw [hsymm]
    rwa [heq_fn] at h1
  have hint_eq : (∫ x : Fin (k + 1) → ℝ, g x) =
      ∫ x' : Fin k → ℝ, ∫ x₀ : ℝ, g (Fin.cons x₀ x') := by
    have h1 := he_mp.symm.integral_comp' (g := g)
    simp_rw [hsymm] at h1
    rw [← h1, MeasureTheory.integral_prod_symm _ hprod_int]
  rw [hint_eq]
  let K_k : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ : Fin k => Set.Icc (0 : ℝ) γ)
  have hKk_meas : MeasurableSet K_k := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hKk_vol : volume K_k = ENNReal.ofReal (γ ^ k) := by
    rw [MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow hγ.le]
  have hKk_lt : volume K_k < ⊤ := by rw [hKk_vol]; exact ENNReal.ofReal_lt_top
  have hdom_k : Integrable (K_k.indicator (fun _ => ε_unif * γ + K_bd * η)) volume :=
    (integrableOn_const (hs := hKk_lt.ne)).integrable_indicator hKk_meas
  have hslice_ae : ∀ᵐ x' : Fin k → ℝ,
      Integrable (fun x₀ : ℝ => g (Fin.cons x₀ x')) volume := hprod_int.swap.prod_right_ae
  have hslice_le : ∀ᵐ x' : Fin k → ℝ,
      (∫ x₀ : ℝ, g (Fin.cons x₀ x')) ≤
        K_k.indicator (fun _ => ε_unif * γ + K_bd * η) x' := by
    refine hslice_ae.mono (fun x' hx'_int => ?_)
    by_cases hx' : x' ∈ K_k
    · rw [Set.indicator_of_mem hx']
      have hx'_box : ∀ j : Fin k, 0 ≤ x' j ∧ x' j ≤ γ :=
        fun j => hx' j (Set.mem_univ j)
      let S' : ℝ := ∑ j : Fin k, x' j
      let a : ℝ := max 0 (γ - η - S')
      let b : ℝ := max 0 (γ - S')
      have ha0 : 0 ≤ a := le_max_left 0 _
      have hab : a ≤ b := max_le_max_left 0 (by linarith)
      have ha_le_γ : a ≤ γ := by
        have hS'_nn : 0 ≤ S' := Finset.sum_nonneg (fun j _ => (hx'_box j).1)
        exact max_le hγ.le (by linarith)
      have hba_le_η : b - a ≤ η := by
        dsimp [a, b]
        by_cases h1 : 0 ≤ γ - S'
        · rw [max_eq_right h1]
          have h2 : γ - η - S' ≤ max 0 (γ - η - S') := le_max_right _ _
          linarith
        · rw [max_eq_left (le_of_not_ge h1)]
          linarith [ha0]
      let h_dom : ℝ → ℝ := fun x₀ =>
        (Set.Icc 0 a).indicator (fun _ => ε_unif) x₀ +
          (Set.Icc a b).indicator (fun _ => K_bd) x₀
      have hdom1 : Integrable ((Set.Icc 0 a).indicator (fun _ => ε_unif)) volume :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      have hdom2 : Integrable ((Set.Icc a b).indicator (fun _ => K_bd)) volume :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      have hsum_cons : ∀ x₀ : ℝ, (∑ i : Fin (k + 1), (Fin.cons x₀ x' : Fin (k + 1) → ℝ) i) = x₀ + S' := by
        intro x₀
        rw [Fin.sum_univ_succ]
        simp [S']
      have hpt : ∀ x₀ : ℝ, g (Fin.cons x₀ x') ≤ h_dom x₀ := by
        intro x₀
        let v : Fin (k + 1) → ℝ := Fin.cons x₀ x'
        have hv_sum : (∑ i : Fin (k + 1), v i) = x₀ + S' := hsum_cons x₀
        change |f₁ v - f₂ v| ≤ h_dom x₀
        dsimp [h_dom]
        by_cases hx0_neg : x₀ < 0
        · have hnot : ¬ (∀ i : Fin (k + 1), 0 ≤ v i ∧ v i ≤ γ) := by
            intro hall
            have h0 : 0 ≤ x₀ := (hall 0).1
            linarith
          rw [hf_supp_box v hnot, abs_zero]
          exact add_nonneg (Set.indicator_nonneg (fun _ _ => hε) _)
            (Set.indicator_nonneg (fun _ _ => hK) _)
        · have hx0_nn : 0 ≤ x₀ := not_lt.mp hx0_neg
          by_cases hx0_gt_b : b < x₀
          · have hgt1 : γ - S' < x₀ := lt_of_le_of_lt (le_max_right 0 _) hx0_gt_b
            have hall_nn : ∀ i : Fin (k + 1), 0 ≤ v i := by
              intro i; refine Fin.cases ?_ ?_ i
              · exact hx0_nn
              · intro j; exact (hx'_box j).1
            have hsum_gt : γ < ∑ i : Fin (k + 1), v i := by linarith [hv_sum, hgt1]
            rw [hf_supp_top v hall_nn hsum_gt, abs_zero]
            exact add_nonneg (Set.indicator_nonneg (fun _ _ => hε) _)
              (Set.indicator_nonneg (fun _ _ => hK) _)
          · have hx0_le_b : x₀ ≤ b := not_lt.mp hx0_gt_b
            by_cases hx0_gt_a : a < x₀
            · have hmem2 : x₀ ∈ Set.Icc a b := ⟨hx0_gt_a.le, hx0_le_b⟩
              have hnn1 : 0 ≤ (Set.Icc 0 a).indicator (fun _ => ε_unif) x₀ :=
                Set.indicator_nonneg (fun _ _ => hε) _
              rw [Set.indicator_of_mem hmem2]
              linarith [hf_bd v, hnn1]
            · have hx0_le_a : x₀ ≤ a := not_lt.mp hx0_gt_a
              by_cases ha_eq0 : a = 0
              · have hmem2 : x₀ ∈ Set.Icc a b := ⟨by linarith, hx0_le_b⟩
                have hnn1 : 0 ≤ (Set.Icc 0 a).indicator (fun _ => ε_unif) x₀ :=
                  Set.indicator_nonneg (fun _ _ => hε) _
                rw [Set.indicator_of_mem hmem2]
                linarith [hf_bd v, hnn1]
              · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq0)
                have ha_val : a = γ - η - S' := by
                  dsimp [a] at ha_pos ⊢
                  refine max_eq_right ?_
                  by_contra hnot_le
                  have hlt : γ - η - S' < 0 := not_le.mp hnot_le
                  rw [max_eq_left hlt.le] at ha_pos
                  exact lt_irrefl 0 ha_pos
                have hall_nn : ∀ i : Fin (k + 1), 0 ≤ v i := by
                  intro i; refine Fin.cases ?_ ?_ i
                  · exact hx0_nn
                  · intro j; exact (hx'_box j).1
                have hsum_le : (∑ i : Fin (k + 1), v i) ≤ γ - η := by
                  linarith [hv_sum, ha_val, hx0_le_a]
                have hmem1 : x₀ ∈ Set.Icc 0 a := ⟨hx0_nn, hx0_le_a⟩
                have hnn2 : 0 ≤ (Set.Icc a b).indicator (fun _ => K_bd) x₀ :=
                  Set.indicator_nonneg (fun _ _ => hK) _
                rw [Set.indicator_of_mem hmem1]
                linarith [hf_int v hall_nn hsum_le, hnn2]
      calc (∫ x₀ : ℝ, g (Fin.cons x₀ x'))
          ≤ ∫ x₀ : ℝ, h_dom x₀ :=
            integral_mono hx'_int (hdom1.add hdom2) hpt
        _ = (∫ x₀ : ℝ, (Set.Icc 0 a).indicator (fun _ => ε_unif) x₀) +
              (∫ x₀ : ℝ, (Set.Icc a b).indicator (fun _ => K_bd) x₀) :=
            integral_add hdom1 hdom2
        _ = ε_unif * a + K_bd * (b - a) := by
            rw [MeasureTheory.integral_indicator measurableSet_Icc,
              MeasureTheory.integral_indicator measurableSet_Icc,
              MeasureTheory.setIntegral_const, MeasureTheory.setIntegral_const]
            simp [Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ENNReal.toReal_ofReal ha0, mul_comm]
        _ ≤ ε_unif * γ + K_bd * η :=
            add_le_add (mul_le_mul_of_nonneg_left ha_le_γ hε)
              (mul_le_mul_of_nonneg_left hba_le_η hK)
    · rw [Set.indicator_of_notMem hx']
      have hzero : ∀ x₀ : ℝ, g (Fin.cons x₀ x') = 0 := by
        intro x₀
        let v : Fin (k + 1) → ℝ := Fin.cons x₀ x'
        have hnot : ¬ (∀ i : Fin (k + 1), 0 ≤ v i ∧ v i ≤ γ) := by
          intro hall
          exact hx' (Set.mem_univ_pi.mpr (fun j => hall j.succ))
        change |f₁ v - f₂ v| = 0
        rw [hf_supp_box v hnot, abs_zero]
      simp [hzero]
  calc (∫ x' : Fin k → ℝ, ∫ x₀ : ℝ, g (Fin.cons x₀ x'))
      ≤ ∫ x' : Fin k → ℝ, K_k.indicator (fun _ => ε_unif * γ + K_bd * η) x' :=
        integral_mono_ae hprod_int.swap.integral_prod_left hdom_k hslice_le
    _ = γ ^ k * (ε_unif * γ + K_bd * η) := by
        rw [MeasureTheory.integral_indicator hKk_meas, MeasureTheory.setIntegral_const]
        simp [Measure.real, hKk_vol, ENNReal.toReal_ofReal (pow_nonneg hγ.le k)]

/-- Two-profile `L¹ × L^∞` perturbation bound for `multiSitePairing n cfg (f₁ ⊗ g₁ - f₂ ⊗ g₂)`. -/
lemma abs_multiSitePairing_tensor_sub_le {n : ℕ} (cfg : Fin n → SiteInsertion)
    {B M_f M_g : ℝ} (hB : 0 ≤ B) (hMf : 0 ≤ M_f) (hMg : 0 ≤ M_g)
    {f₁ f₂ g₁ g₂ : (Fin n → ℝ) → ℝ}
    (hf₁_m : Measurable f₁) (hf₂_m : Measurable f₂)
    (hg₁_m : Measurable g₁) (hg₂_m : Measurable g₂)
    (hf₁_supp : ∀ x, ¬ (∀ i, 0 ≤ x i ∧ x i ≤ B) → f₁ x = 0)
    (hf₂_supp : ∀ x, ¬ (∀ i, 0 ≤ x i ∧ x i ≤ B) → f₂ x = 0)
    (hg₁_supp : ∀ y, ¬ (∀ i, 0 ≤ y i ∧ y i ≤ B) → g₁ y = 0)
    (hg₂_supp : ∀ y, ¬ (∀ i, 0 ≤ y i ∧ y i ≤ B) → g₂ y = 0)
    (hf₂_bd : ∀ x, |f₂ x| ≤ M_f)
    (hg₁_bd : ∀ y, |g₁ y| ≤ M_g)
    (hf_diff_bd : ∃ K_f ≥ 0, ∀ x, |f₁ x - f₂ x| ≤ K_f)
    (hg_diff_bd : ∃ K_g ≥ 0, ∀ y, |g₁ y - g₂ y| ≤ K_g) :
    |multiSitePairing n cfg (fun x y => f₁ x * g₁ y) -
        multiSitePairing n cfg (fun x y => f₂ x * g₂ y)| ≤
      (∏ i : Fin n, siteInsertionBoxWeight (cfg i) B) *
        (M_g * (∫ x : Fin n → ℝ, |f₁ x - f₂ x|) +
         M_f * (∫ y : Fin n → ℝ, |g₁ y - g₂ y|)) := by
  rcases hf_diff_bd with ⟨K_f, hKf_nn, hKf⟩
  rcases hg_diff_bd with ⟨K_g, hKg_nn, hKg⟩
  have hKg' : ∀ y, |g₂ y - g₁ y| ≤ K_g := fun y => by rw [abs_sub_comm]; exact hKg y
  have hf₁_bd : ∀ x, |f₁ x| ≤ K_f + M_f := fun x => by
    have h1 := abs_add_le (f₁ x - f₂ x) (f₂ x)
    rw [sub_add_cancel] at h1
    exact h1.trans (add_le_add (hKf x) (hf₂_bd x))
  have hg₂_bd : ∀ y, |g₂ y| ≤ K_g + M_g := fun y => by
    have h2 := abs_add_le (g₂ y - g₁ y) (g₁ y)
    rw [sub_add_cancel] at h2
    exact h2.trans (add_le_add (hKg' y) (hg₁_bd y))
  have hbox1 : IsBoxBounded2 n B (fun x y => f₁ x * g₁ y) :=
    isBoxBounded2_prod hf₁_m hg₁_m hf₁_supp hg₁_supp (by linarith) hMg hf₁_bd hg₁_bd
  have hbox2 : IsBoxBounded2 n B (fun x y => f₂ x * g₂ y) :=
    isBoxBounded2_prod hf₂_m hg₂_m hf₂_supp hg₂_supp hMf (by linarith) hf₂_bd hg₂_bd
  have hf_sub_supp : ∀ x, ¬ (∀ i, 0 ≤ x i ∧ x i ≤ B) → f₁ x - f₂ x = 0 :=
    fun x hx => by rw [hf₁_supp x hx, hf₂_supp x hx, sub_self]
  have hg_sub_supp : ∀ y, ¬ (∀ i, 0 ≤ y i ∧ y i ≤ B) → g₁ y - g₂ y = 0 :=
    fun y hy => by rw [hg₁_supp y hy, hg₂_supp y hy, sub_self]
  have hbox_mid1 : IsBoxBounded2 n B (fun x y => (f₁ x - f₂ x) * g₁ y) :=
    isBoxBounded2_prod (hf₁_m.sub hf₂_m) hg₁_m hf_sub_supp hg₁_supp hKf_nn hMg hKf hg₁_bd
  have hbox_mid2 : IsBoxBounded2 n B (fun x y => f₂ x * (g₁ y - g₂ y)) :=
    isBoxBounded2_prod hf₂_m (hg₁_m.sub hg₂_m) hf₂_supp hg_sub_supp hMf hKg_nn hf₂_bd hKg
  rw [← multiSitePairing_sub cfg hB hbox1 hbox2]
  have halg : (fun x y : Fin n → ℝ => f₁ x * g₁ y - f₂ x * g₂ y) =
      fun x y => (f₁ x - f₂ x) * g₁ y + f₂ x * (g₁ y - g₂ y) := by
    ext x y; ring
  rw [halg, multiSitePairing_add n cfg hB hbox_mid1 hbox_mid2]
  have hint_f : Integrable (fun x => f₁ x - f₂ x) volume :=
    integrable_of_measurable_box_supp hB hKf_nn (hf₁_m.sub hf₂_m) hf_sub_supp hKf
  have hint_g : Integrable (fun y => g₁ y - g₂ y) volume :=
    integrable_of_measurable_box_supp hB hKg_nn (hg₁_m.sub hg₂_m) hg_sub_supp hKg
  have hL := abs_multiSitePairing_le_L1_left n cfg hB hMg hint_f hf_sub_supp hg₁_supp hg₁_bd
  have hR := abs_multiSitePairing_le_L1_right n cfg hB hMf hint_g hf₂_supp hg_sub_supp hf₂_bd
  refine (abs_add_le _ _).trans ((add_le_add hL hR).trans_eq ?_)
  ring

/-- **Continuum `L¹ × L^∞` Perturbation Bound for `probedThreeArrayBilinear`**:
Bounds `|probedThreeArrayBilinear (k + 1) pkt F_apx U_apx - probedThreeArrayEnergy (k + 1) α β pkt F U|`
uniformly in terms of `(ε_u, η)` for any smooth-atom approximations to `(F, U)`. -/
theorem abs_probedThreeArrayBilinear_sub_energy_le {k : ℕ}
    {α β : ℝ} (hβ_pos : 0 < β) (hβα : β ≤ α) (pkt : ProbePacket)
    {F U : (Fin (k + 1) → ℝ) → ℝ}
    (hF : IsCoordPolynomial (k + 1) F) (hU : IsCoordPolynomial (k + 1) U)
    {M_F M_U : ℝ} (hMF_pos : 0 < M_F) (hMU_pos : 0 < M_U)
    (hMF_α : ∀ t : Fin (k + 1) → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ α) → |F t| ≤ M_F)
    (hMU_β : ∀ t : Fin (k + 1) → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ β) → |U t| ≤ M_U) :
    ∃ C_cont : ℝ, 0 < C_cont ∧
      ∀ {ε_u η : ℝ}, 0 < ε_u → ε_u ≤ 1 → 0 < η → η < β →
        ∀ {N_F N_U : ℕ}
          {atomF : Fin N_F → SmoothExpSimplexAtom (k + 1)} {wF : Fin N_F → ℝ}
          {atomU : Fin N_U → SmoothExpSimplexAtom (k + 1)} {wU : Fin N_U → ℝ},
          (∀ a : Fin N_F, (atomF a).cutoff ≤ α) →
          (∀ t, (∀ i, 0 ≤ t i) → |∑ a, wF a * (atomF a).eval t| ≤ M_F + ε_u) →
          (∀ t, (∀ i, 0 ≤ t i) → α ≤ ∑ i, t i → (∑ a, wF a * (atomF a).eval t) = 0) →
          (∀ t, (∀ i, 0 ≤ t i) → (∑ i, t i) ≤ α - η → |(∑ a, wF a * (atomF a).eval t) - F t| ≤ ε_u) →
          (∀ b : Fin N_U, (atomU b).cutoff ≤ β) →
          (∀ t, (∀ i, 0 ≤ t i) → |∑ b, wU b * (atomU b).eval t| ≤ M_U + ε_u) →
          (∀ t, (∀ i, 0 ≤ t i) → β ≤ ∑ i, t i → (∑ b, wU b * (atomU b).eval t) = 0) →
          (∀ t, (∀ i, 0 ≤ t i) → (∑ i, t i) ≤ β - η → |(∑ b, wU b * (atomU b).eval t) - U t| ≤ ε_u) →
          |probedThreeArrayBilinear (k + 1) pkt
              (fun x => ∑ a : Fin N_F, wF a * (atomF a).evalOrth x)
              (fun y => ∑ b : Fin N_U, wU b * (atomU b).evalOrth y) -
            probedThreeArrayEnergy (k + 1) α β pkt F U| ≤ C_cont * (ε_u + η) := by
  have hα_pos : 0 < α := lt_of_lt_of_le hβ_pos hβα
  let n : ℕ := k + 1
  let W₀_wt : ℝ := ∏ _i : Fin n, siteInsertionBoxWeight .none α
  let W_lin : ℝ := ∑ idx : ProbeTermIdx n pkt,
    |probeTermWeight n pkt idx| *
      ∏ l : Fin n, siteInsertionBoxWeight (optToInsertion (probeTermAssign n pkt idx l)) α
  let W_quad : ℝ := ∑ idx₁ : ProbeTermIdx n pkt, ∑ idx₂ : ProbeTermIdx n pkt,
    |probeTermWeight n pkt idx₁ * probeTermWeight n pkt idx₂| *
      ∏ l : Fin n,
        siteInsertionBoxWeight
          (mergeOptionProbe (probeTermAssign n pkt idx₁ l) (probeTermAssign n pkt idx₂ l)) α
  let M_max : ℝ := M_F + M_U + 2
  let K_col : ℝ := α ^ k * (α + 2 * M_F + 1) + β ^ k * (β + 2 * M_U + 1)
  let C_cont : ℝ := 1 + (W₀_wt + 4 * W_lin + 5 * W_quad) * (2 * M_max * K_col)
  have hW₀_nn : 0 ≤ W₀_wt :=
    Finset.prod_nonneg (fun _ _ => le_trans zero_le_one (one_le_siteInsertionBoxWeight _ hα_pos.le))
  have hWlin_nn : 0 ≤ W_lin := Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg (fun _ _ => le_trans zero_le_one (one_le_siteInsertionBoxWeight _ hα_pos.le))))
  have hWquad_nn : 0 ≤ W_quad := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (abs_nonneg _)
      (Finset.prod_nonneg (fun _ _ => le_trans zero_le_one (one_le_siteInsertionBoxWeight _ hα_pos.le)))))
  have hC_pos : 0 < C_cont := by
    have : 0 ≤ (W₀_wt + 4 * W_lin + 5 * W_quad) * (2 * M_max * K_col) := by
      dsimp [M_max, K_col]; positivity
    dsimp [C_cont]; linarith
  refine ⟨C_cont, hC_pos, ?_⟩
  intro ε_u η hε_pos hε_le1 hη_pos hη_lt_β N_F N_U atomF wF atomU wU
    hcutF hbdF htopF hintF hcutU hbdU htopU hintU
  let F_apx : (Fin n → ℝ) → ℝ := fun x => ∑ a : Fin N_F, wF a * (atomF a).evalOrth x
  let U_apx : (Fin n → ℝ) → ℝ := fun y => ∑ b : Fin N_U, wU b * (atomU b).evalOrth y
  let f_F : (Fin n → ℝ) → ℝ := truncSimplex n α F
  let f_U : (Fin n → ℝ) → ℝ := truncSimplex n β U
  have hF_apx_m : Measurable F_apx :=
    Finset.measurable_sum Finset.univ (fun a _ => measurable_const.mul (atomF a).measurable_evalOrth)
  have hU_apx_m : Measurable U_apx :=
    Finset.measurable_sum Finset.univ (fun b _ => measurable_const.mul (atomU b).measurable_evalOrth)
  have hf_F_m : Measurable f_F := measurable_truncSimplex α hF.continuous.measurable
  have hf_U_m : Measurable f_U := measurable_truncSimplex β hU.continuous.measurable
  have hF_apx_eq : ∀ {x : Fin n → ℝ}, (∀ i, 0 ≤ x i) → F_apx x = ∑ a, wF a * (atomF a).eval x := by
    intro x hx; dsimp [F_apx]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    congr 1; unfold SmoothExpSimplexAtom.evalOrth; classical exact ite_eq_left hx
  have hU_apx_eq : ∀ {y : Fin n → ℝ}, (∀ i, 0 ≤ y i) → U_apx y = ∑ b, wU b * (atomU b).eval y := by
    intro y hy; dsimp [U_apx]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    congr 1; unfold SmoothExpSimplexAtom.evalOrth; classical exact ite_eq_left hy
  have hF_apx_supp : ∀ x, ¬ (∀ i, 0 ≤ x i ∧ x i ≤ α) → F_apx x = 0 := fun x hx =>
    Finset.sum_eq_zero (fun a _ => by rw [(atomF a).evalOrth_supp_box (hcutF a) x hx, mul_zero])
  have hU_apx_supp_β : ∀ y, ¬ (∀ i, 0 ≤ y i ∧ y i ≤ β) → U_apx y = 0 := fun y hy =>
    Finset.sum_eq_zero (fun b _ => by rw [(atomU b).evalOrth_supp_box (hcutU b) y hy, mul_zero])
  have hU_apx_supp : ∀ y, ¬ (∀ i, 0 ≤ y i ∧ y i ≤ α) → U_apx y = 0 := fun y hy =>
    hU_apx_supp_β y (fun hall => hy (fun i => ⟨(hall i).1, (hall i).2.trans hβα⟩))
  have hf_F_supp : ∀ x, ¬ (∀ i, 0 ≤ x i ∧ x i ≤ α) → f_F x = 0 := truncSimplex_supp_box le_rfl F
  have hf_U_supp : ∀ y, ¬ (∀ i, 0 ≤ y i ∧ y i ≤ α) → f_U y = 0 := truncSimplex_supp_box hβα U
  have hF_apx_bd : ∀ x, |F_apx x| ≤ M_max := by
    intro x; classical
    by_cases hx : ∀ i, 0 ≤ x i
    · rw [hF_apx_eq hx]; exact (hbdF x hx).trans (by dsimp [M_max]; linarith)
    · rw [hF_apx_supp x (fun hall => hx (fun i => (hall i).1)), abs_zero]; dsimp [M_max]; positivity
  have hU_apx_bd : ∀ y, |U_apx y| ≤ M_max := by
    intro y; classical
    by_cases hy : ∀ i, 0 ≤ y i
    · rw [hU_apx_eq hy]; exact (hbdU y hy).trans (by dsimp [M_max]; linarith)
    · rw [hU_apx_supp y (fun hall => hy (fun i => (hall i).1)), abs_zero]; dsimp [M_max]; positivity
  have hf_F_bd : ∀ x, |f_F x| ≤ M_max := fun x =>
    (abs_truncSimplex_le hMF_pos.le hMF_α x).trans (by dsimp [M_max]; linarith)
  have hf_U_bd : ∀ y, |f_U y| ≤ M_max := fun y =>
    (abs_truncSimplex_le hMU_pos.le hMU_β y).trans (by dsimp [M_max]; linarith)
  have hL1_F : (∫ x : Fin n → ℝ, |F_apx x - f_F x|) ≤ α ^ k * (α + 2 * M_F + 1) * (ε_u + η) := by
    have h1 := integral_abs_collar_diff_le (γ := α) (η := η) (ε_unif := ε_u)
      (K_bd := 2 * M_F + 1) hα_pos hη_pos hε_pos.le (by linarith) hF_apx_m hf_F_m
      (fun x hx => by rw [hF_apx_supp x hx, hf_F_supp x hx, sub_self])
      (fun x hx_nn hgt => by
        rw [hF_apx_eq hx_nn, htopF x hx_nn hgt.le]
        have hnot : ¬ (x ∈ dilatedSimplex n α) := fun hm => not_le.mpr hgt hm.2
        dsimp [f_F]; unfold truncSimplex; classical rw [ite_eq_right hnot, sub_self])
      (fun x => by
        classical
        by_cases hx : ∀ i, 0 ≤ x i
        · have hbd1 : |F_apx x| ≤ M_F + 1 := by rw [hF_apx_eq hx]; linarith [hbdF x hx]
          exact (abs_sub _ _).trans (by linarith [hbd1, abs_truncSimplex_le hMF_pos.le hMF_α x])
        · have hnot : ¬ (∀ i, 0 ≤ x i ∧ x i ≤ α) := fun hall => hx (fun i => (hall i).1)
          rw [hF_apx_supp x hnot, hf_F_supp x hnot, sub_self, abs_zero]; linarith)
      (fun x hx_nn hle => by
        rw [hF_apx_eq hx_nn]
        have hmem : x ∈ dilatedSimplex n α := ⟨hx_nn, by linarith⟩
        dsimp [f_F]; unfold truncSimplex; classical rw [ite_eq_left hmem]
        exact hintF x hx_nn hle)
    refine h1.trans ?_
    have h2 : ε_u * α + (2 * M_F + 1) * η ≤ (α + 2 * M_F + 1) * (ε_u + η) := by nlinarith
    calc α ^ k * (ε_u * α + (2 * M_F + 1) * η)
        ≤ α ^ k * ((α + 2 * M_F + 1) * (ε_u + η)) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hα_pos.le k)
      _ = α ^ k * (α + 2 * M_F + 1) * (ε_u + η) := by ring
  have hL1_U : (∫ y : Fin n → ℝ, |U_apx y - f_U y|) ≤ β ^ k * (β + 2 * M_U + 1) * (ε_u + η) := by
    have h1 := integral_abs_collar_diff_le (γ := β) (η := η) (ε_unif := ε_u)
      (K_bd := 2 * M_U + 1) hβ_pos hη_pos hε_pos.le (by linarith) hU_apx_m hf_U_m
      (fun y hy => by dsimp [f_U]; rw [hU_apx_supp_β y hy, truncSimplex_supp_box le_rfl U y hy, sub_self])
      (fun y hy_nn hgt => by
        rw [hU_apx_eq hy_nn, htopU y hy_nn hgt.le]
        have hnot : ¬ (y ∈ dilatedSimplex n β) := fun hm => not_le.mpr hgt hm.2
        dsimp [f_U]; unfold truncSimplex; classical rw [ite_eq_right hnot, sub_self])
      (fun y => by
        classical
        by_cases hy : ∀ i, 0 ≤ y i
        · have hbd1 : |U_apx y| ≤ M_U + 1 := by rw [hU_apx_eq hy]; linarith [hbdU y hy]
          exact (abs_sub _ _).trans (by linarith [hbd1, abs_truncSimplex_le hMU_pos.le hMU_β y])
        · have hnot : ¬ (∀ i, 0 ≤ y i ∧ y i ≤ β) := fun hall => hy (fun i => (hall i).1)
          dsimp [f_U]; rw [hU_apx_supp_β y hnot, truncSimplex_supp_box le_rfl U y hnot, sub_self, abs_zero]; linarith)
      (fun y hy_nn hle => by
        rw [hU_apx_eq hy_nn]
        have hmem : y ∈ dilatedSimplex n β := ⟨hy_nn, by linarith⟩
        dsimp [f_U]; unfold truncSimplex; classical rw [ite_eq_left hmem]
        exact hintU y hy_nn hle)
    refine h1.trans ?_
    have h2 : ε_u * β + (2 * M_U + 1) * η ≤ (β + 2 * M_U + 1) * (ε_u + η) := by nlinarith
    calc β ^ k * (ε_u * β + (2 * M_U + 1) * η)
        ≤ β ^ k * ((β + 2 * M_U + 1) * (ε_u + η)) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hβ_pos.le k)
      _ = β ^ k * (β + 2 * M_U + 1) * (ε_u + η) := by ring
  have hMmax_nn : 0 ≤ M_max := by dsimp [M_max]; positivity
  have hcfg_FF : ∀ cfg : Fin n → SiteInsertion,
      |multiSitePairing n cfg (fun x y => F_apx x * F_apx y) -
        multiSitePairing n cfg (fun x y => f_F x * f_F y)| ≤
      (∏ i : Fin n, siteInsertionBoxWeight (cfg i) α) * (2 * M_max * K_col * (ε_u + η)) := by
    intro cfg
    have h1 := abs_multiSitePairing_tensor_sub_le cfg hα_pos.le hMmax_nn hMmax_nn
      hF_apx_m hf_F_m hF_apx_m hf_F_m hF_apx_supp hf_F_supp hF_apx_supp hf_F_supp
      hf_F_bd hF_apx_bd
      ⟨2 * M_max, by positivity, fun x => (abs_sub _ _).trans (by linarith [hF_apx_bd x, hf_F_bd x])⟩
      ⟨2 * M_max, by positivity, fun y => (abs_sub _ _).trans (by linarith [hF_apx_bd y, hf_F_bd y])⟩
    refine h1.trans (mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg (fun _ _ => le_trans zero_le_one (one_le_siteInsertionBoxWeight _ hα_pos.le))))
    have hK_nn : 0 ≤ β ^ k * (β + 2 * M_U + 1) * (ε_u + η) := by positivity
    have hF_le_K : α ^ k * (α + 2 * M_F + 1) * (ε_u + η) ≤ K_col * (ε_u + η) := by
      dsimp [K_col]; linarith
    have hm1 := mul_le_mul_of_nonneg_left (hL1_F.trans hF_le_K) hMmax_nn
    linarith
  have hcfg_FU : ∀ cfg : Fin n → SiteInsertion,
      |multiSitePairing n cfg (fun x y => F_apx x * U_apx y) -
        multiSitePairing n cfg (fun x y => f_F x * f_U y)| ≤
      (∏ i : Fin n, siteInsertionBoxWeight (cfg i) α) * (2 * M_max * K_col * (ε_u + η)) := by
    intro cfg
    have h1 := abs_multiSitePairing_tensor_sub_le cfg hα_pos.le hMmax_nn hMmax_nn
      hF_apx_m hf_F_m hU_apx_m hf_U_m hF_apx_supp hf_F_supp hU_apx_supp hf_U_supp
      hf_F_bd hU_apx_bd
      ⟨2 * M_max, by positivity, fun x => (abs_sub _ _).trans (by linarith [hF_apx_bd x, hf_F_bd x])⟩
      ⟨2 * M_max, by positivity, fun y => (abs_sub _ _).trans (by linarith [hU_apx_bd y, hf_U_bd y])⟩
    refine h1.trans (mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg (fun _ _ => le_trans zero_le_one (one_le_siteInsertionBoxWeight _ hα_pos.le))))
    have hm1 := mul_le_mul_of_nonneg_left hL1_F hMmax_nn
    have hm2 := mul_le_mul_of_nonneg_left hL1_U hMmax_nn
    have hsum : M_max * (α ^ k * (α + 2 * M_F + 1) * (ε_u + η)) +
        M_max * (β ^ k * (β + 2 * M_U + 1) * (ε_u + η)) ≤
        2 * M_max * K_col * (ε_u + η) := by
      have hnn : 0 ≤ M_max * K_col * (ε_u + η) := by dsimp [K_col]; positivity
      dsimp [K_col] at hnn ⊢; linarith
    linarith
  have hcfg_UU : ∀ cfg : Fin n → SiteInsertion,
      |multiSitePairing n cfg (fun x y => U_apx x * U_apx y) -
        multiSitePairing n cfg (fun x y => f_U x * f_U y)| ≤
      (∏ i : Fin n, siteInsertionBoxWeight (cfg i) α) * (2 * M_max * K_col * (ε_u + η)) := by
    intro cfg
    have h1 := abs_multiSitePairing_tensor_sub_le cfg hα_pos.le hMmax_nn hMmax_nn
      hU_apx_m hf_U_m hU_apx_m hf_U_m hU_apx_supp hf_U_supp hU_apx_supp hf_U_supp
      hf_U_bd hU_apx_bd
      ⟨2 * M_max, by positivity, fun x => (abs_sub _ _).trans (by linarith [hU_apx_bd x, hf_U_bd x])⟩
      ⟨2 * M_max, by positivity, fun y => (abs_sub _ _).trans (by linarith [hU_apx_bd y, hf_U_bd y])⟩
    refine h1.trans (mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg (fun _ _ => le_trans zero_le_one (one_le_siteInsertionBoxWeight _ hα_pos.le))))
    have hK_nn : 0 ≤ α ^ k * (α + 2 * M_F + 1) * (ε_u + η) := by positivity
    have hU_le_K : β ^ k * (β + 2 * M_U + 1) * (ε_u + η) ≤ K_col * (ε_u + η) := by
      dsimp [K_col]; linarith
    have hm1 := mul_le_mul_of_nonneg_left (hL1_U.trans hU_le_K) hMmax_nn
    linarith
  have hlin_bd : ∀ {Φ₁ Φ₂ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ},
      (∀ cfg, |multiSitePairing n cfg Φ₁ - multiSitePairing n cfg Φ₂| ≤
        (∏ i, siteInsertionBoxWeight (cfg i) α) * (2 * M_max * K_col * (ε_u + η))) →
      |probeLinearPairing n pkt Φ₁ - probeLinearPairing n pkt Φ₂| ≤
        W_lin * (2 * M_max * K_col * (ε_u + η)) := by
    intro Φ₁ Φ₂ hper
    unfold probeLinearPairing
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    dsimp [W_lin]; rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun idx _ => ?_)
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hper _) (abs_nonneg _)
  have hquad_bd : ∀ {Φ₁ Φ₂ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ},
      (∀ cfg, |multiSitePairing n cfg Φ₁ - multiSitePairing n cfg Φ₂| ≤
        (∏ i, siteInsertionBoxWeight (cfg i) α) * (2 * M_max * K_col * (ε_u + η))) →
      |probeQuadPairing n pkt Φ₁ - probeQuadPairing n pkt Φ₂| ≤
        W_quad * (2 * M_max * K_col * (ε_u + η)) := by
    intro Φ₁ Φ₂ hper
    unfold probeQuadPairing
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    dsimp [W_quad]; rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun idx₁ _ => ?_)
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun idx₂ _ => ?_))
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hper _) (abs_nonneg _)
  change |probedThreeArrayBilinear n pkt F_apx U_apx - probedThreeArrayBilinear n pkt f_F f_U| ≤ _
  unfold probedThreeArrayBilinear
  dsimp only
  let d0 := multiSitePairing n (fun _ => .none) (fun x y => F_apx x * F_apx y) -
    multiSitePairing n (fun _ => .none) (fun x y => f_F x * f_F y)
  let dL_FF := probeLinearPairing n pkt (fun x y => F_apx x * F_apx y) -
    probeLinearPairing n pkt (fun x y => f_F x * f_F y)
  let dL_FU := probeLinearPairing n pkt (fun x y => F_apx x * U_apx y) -
    probeLinearPairing n pkt (fun x y => f_F x * f_U y)
  let dQ_FF := probeQuadPairing n pkt (fun x y => F_apx x * F_apx y) -
    probeQuadPairing n pkt (fun x y => f_F x * f_F y)
  let dQ_FU := probeQuadPairing n pkt (fun x y => F_apx x * U_apx y) -
    probeQuadPairing n pkt (fun x y => f_F x * f_U y)
  let dQ_UU := probeQuadPairing n pkt (fun x y => U_apx x * U_apx y) -
    probeQuadPairing n pkt (fun x y => f_U x * f_U y)
  have hrew :
      (multiSitePairing n (fun _ => .none) (fun x y => F_apx x * F_apx y)
        - 2 * probeLinearPairing n pkt (fun x y => F_apx x * F_apx y)
        + 2 * probeLinearPairing n pkt (fun x y => F_apx x * U_apx y)
        + 2 * probeQuadPairing n pkt (fun x y => F_apx x * F_apx y)
        - 2 * probeQuadPairing n pkt (fun x y => F_apx x * U_apx y)
        + probeQuadPairing n pkt (fun x y => U_apx x * U_apx y)) -
      (multiSitePairing n (fun _ => .none) (fun x y => f_F x * f_F y)
        - 2 * probeLinearPairing n pkt (fun x y => f_F x * f_F y)
        + 2 * probeLinearPairing n pkt (fun x y => f_F x * f_U y)
        + 2 * probeQuadPairing n pkt (fun x y => f_F x * f_F y)
        - 2 * probeQuadPairing n pkt (fun x y => f_F x * f_U y)
        + probeQuadPairing n pkt (fun x y => f_U x * f_U y)) =
      d0 - 2 * dL_FF + 2 * dL_FU + 2 * dQ_FF - 2 * dQ_FU + dQ_UU := by
    dsimp [d0, dL_FF, dL_FU, dQ_FF, dQ_FU, dQ_UU]; ring
  rw [hrew]
  have hb0 : |d0| ≤ W₀_wt * (2 * M_max * K_col * (ε_u + η)) := hcfg_FF (fun _ => .none)
  have hb1 : |dL_FF| ≤ W_lin * (2 * M_max * K_col * (ε_u + η)) := hlin_bd hcfg_FF
  have hb2 : |dL_FU| ≤ W_lin * (2 * M_max * K_col * (ε_u + η)) := hlin_bd hcfg_FU
  have hb3 : |dQ_FF| ≤ W_quad * (2 * M_max * K_col * (ε_u + η)) := hquad_bd hcfg_FF
  have hb4 : |dQ_FU| ≤ W_quad * (2 * M_max * K_col * (ε_u + η)) := hquad_bd hcfg_FU
  have hb5 : |dQ_UU| ≤ W_quad * (2 * M_max * K_col * (ε_u + η)) := hquad_bd hcfg_UU
  have htri : |d0 - 2 * dL_FF + 2 * dL_FU + 2 * dQ_FF - 2 * dQ_FU + dQ_UU| ≤
      |d0| + 2 * |dL_FF| + 2 * |dL_FU| + 2 * |dQ_FF| + 2 * |dQ_FU| + |dQ_UU| := by
    have t1 := abs_add_le (d0 - 2 * dL_FF + 2 * dL_FU + 2 * dQ_FF - 2 * dQ_FU) dQ_UU
    have t2 := abs_sub (d0 - 2 * dL_FF + 2 * dL_FU + 2 * dQ_FF) (2 * dQ_FU)
    have t3 := abs_add_le (d0 - 2 * dL_FF + 2 * dL_FU) (2 * dQ_FF)
    have t4 := abs_add_le (d0 - 2 * dL_FF) (2 * dL_FU)
    have t5 := abs_sub d0 (2 * dL_FF)
    simp only [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at t2 t3 t4 t5
    linarith
  have hpos_eh : 0 ≤ ε_u + η := by linarith
  have hC_ge : (W₀_wt + 4 * W_lin + 5 * W_quad) * (2 * M_max * K_col) * (ε_u + η) ≤
      C_cont * (ε_u + η) :=
    mul_le_mul_of_nonneg_right (by dsimp [C_cont]; linarith) hpos_eh
  linarith

/-- Permuted smooth exponential-simplex atom `(A.perm σ).rate = A.rate ∘ σ`. -/
def SmoothExpSimplexAtom.perm {n : ℕ} (A : SmoothExpSimplexAtom n)
    (σ : Equiv.Perm (Fin n)) : SmoothExpSimplexAtom n where
  order := A.order
  order_ge := A.order_ge
  cutoff := A.cutoff
  cutoff_nonneg := A.cutoff_nonneg
  rate := A.rate ∘ σ
  rate_nonneg := fun i => A.rate_nonneg (σ i)

lemma SmoothExpSimplexAtom.evalOrth_perm {n : ℕ} (A : SmoothExpSimplexAtom n)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    (A.perm σ).evalOrth x = A.evalOrth (x ∘ σ.symm) := by
  classical
  unfold SmoothExpSimplexAtom.evalOrth SmoothExpSimplexAtom.eval SmoothExpSimplexAtom.perm
  dsimp only [Function.comp]
  have hcond : (∀ i : Fin n, 0 ≤ x i) ↔ (∀ i : Fin n, 0 ≤ x (σ.symm i)) :=
    ⟨fun h i => h (σ.symm i), fun h i => by simpa using h (σ i)⟩
  have hsum1 : (∑ i : Fin n, A.rate (σ i) * x i) = ∑ j : Fin n, A.rate j * x (σ.symm j) := by
    refine (Equiv.sum_comp σ.symm (fun i => A.rate (σ i) * x i)).symm.trans ?_
    exact Finset.sum_congr rfl (fun j _ => by simp)
  have hsum2 : (∑ i : Fin n, x i) = ∑ j : Fin n, x (σ.symm j) :=
    (Equiv.sum_comp σ.symm x).symm
  by_cases hx : ∀ i : Fin n, 0 ≤ x i
  · have hx' : ∀ i : Fin n, 0 ≤ x (σ.symm i) := hcond.mp hx
    rw [ite_eq_left hx, ite_eq_left hx', hsum1, hsum2]
  · have hx' : ¬ (∀ i : Fin n, 0 ≤ x (σ.symm i)) := fun hc => hx (hcond.mpr hc)
    rw [ite_eq_right hx, ite_eq_right hx']

/-- Exact coordinate-permutation invariance of `multiSitePairing` on smooth exponential-simplex atoms,
proved directly in frequency space via `hasBromwich2_multiSitePairing_atoms` and `Equiv.prod_comp`. -/
theorem multiSitePairing_perm_atoms {n : ℕ} (cfg : Fin n → SiteInsertion)
    (σ : Equiv.Perm (Fin n)) (A₁ A₂ : SmoothExpSimplexAtom n) :
    multiSitePairing n (cfg ∘ σ)
        (fun x y => A₁.evalOrth (x ∘ σ.symm) * A₂.evalOrth (y ∘ σ.symm)) =
      multiSitePairing n cfg (fun x y => A₁.evalOrth x * A₂.evalOrth y) := by
  have heq_fn :
      (fun x y : Fin n → ℝ => A₁.evalOrth (x ∘ σ.symm) * A₂.evalOrth (y ∘ σ.symm)) =
        fun x y => (A₁.perm σ).evalOrth x * (A₂.perm σ).evalOrth y := by
    ext x y
    rw [A₁.evalOrth_perm σ x, A₂.evalOrth_perm σ y]
  rw [heq_fn]
  rcases hasBromwich2_multiSitePairing_atoms (cfg ∘ σ) (A₁.perm σ) (A₂.perm σ) zero_lt_one
    with ⟨_, h1⟩
  rcases hasBromwich2_multiSitePairing_atoms cfg A₁ A₂ zero_lt_one with ⟨_, h2⟩
  refine Complex.ofReal_injective ?_
  rw [← h1.integral_eq, ← h2.integral_eq]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  have hbw1 : (A₁.perm σ).bromwichWeight 1 p.1 = A₁.bromwichWeight 1 p.1 := rfl
  have hbw2 : (A₂.perm σ).bromwichWeight 1 p.2 = A₂.bromwichWeight 1 p.2 := rfl
  rw [hbw1, hbw2]
  congr 1
  exact Equiv.prod_comp σ (fun j => siteInsertionLaplace (cfg j) (A₁.freq 1 p.1 j) (A₂.freq 1 p.2 j))

/-- Coordinate-permutation invariance of `multiSitePairing` for truncated simplex polynomial profiles. -/
theorem multiSitePairing_perm_truncSimplex {n : ℕ} (cfg : Fin n → SiteInsertion)
    (σ : Equiv.Perm (Fin n)) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {F U : (Fin n → ℝ) → ℝ} (hF : IsCoordPolynomial n F) (hU : IsCoordPolynomial n U) :
    multiSitePairing n (cfg ∘ σ)
        (fun x y => truncSimplex n α F (x ∘ σ.symm) * truncSimplex n β U (y ∘ σ.symm)) =
      multiSitePairing n cfg
        (fun x y => truncSimplex n α F x * truncSimplex n β U y) := by
  cases n with
  | zero =>
    have hcfg : cfg ∘ σ = cfg := funext (fun i => Fin.elim0 i)
    have hsub : ∀ x : Fin 0 → ℝ, x ∘ σ.symm = x := fun x => funext (fun i => Fin.elim0 i)
    simp [hcfg, hsub]
  | succ k =>
    refine eq_of_abs_sub_nonpos (le_of_forall_pos_le_add fun δ hδ => ?_)
    rw [zero_add]
    let B : ℝ := max α β
    have hB_pos : 0 < B := lt_of_lt_of_le hα (le_max_left α β)
    have hαB : α ≤ B := le_max_left α β
    have hβB : β ≤ B := le_max_right α β
    obtain ⟨M_F, hMF_pos, hMF_box⟩ := hF.exists_sup_bound_on_box (le_max_left (1 : ℝ) B)
    obtain ⟨M_U, hMU_pos, hMU_box⟩ := hU.exists_sup_bound_on_box (le_max_left (1 : ℝ) B)
    have hMF_α : ∀ t : Fin (k + 1) → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ α) → |F t| ≤ M_F :=
      fun t ht => hMF_box t (fun i => ⟨(ht i).1, (ht i).2.trans (hαB.trans (le_max_right 1 B))⟩)
    have hMU_β : ∀ t : Fin (k + 1) → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ β) → |U t| ≤ M_U :=
      fun t ht => hMU_box t (fun i => ⟨(ht i).1, (ht i).2.trans (hβB.trans (le_max_right 1 B))⟩)
    let W_box : ℝ := max (∏ i : Fin (k + 1), siteInsertionBoxWeight (cfg i) B)
      (∏ i : Fin (k + 1), siteInsertionBoxWeight (cfg (σ i)) B)
    have hW_nn : 0 ≤ W_box :=
      le_trans
        (Finset.prod_nonneg (fun i _ => le_trans zero_le_one (one_le_siteInsertionBoxWeight (cfg i) hB_pos.le)))
        (le_max_left _ _)
    let C_err : ℝ := 1 + 2 * W_box * (M_U + 1 + M_F) *
      (α ^ k * (α + 2 * M_F + 1) + β ^ k * (β + 2 * M_U + 1))
    have hC_pos : 0 < C_err := by
      have : 0 ≤ 2 * W_box * (M_U + 1 + M_F) *
          (α ^ k * (α + 2 * M_F + 1) + β ^ k * (β + 2 * M_U + 1)) := by positivity
      dsimp [C_err]; linarith
    let ε_u : ℝ := min 1 (δ / (2 * C_err))
    have hε_pos : 0 < ε_u := lt_min zero_lt_one (div_pos hδ (by positivity))
    have hε_le1 : ε_u ≤ 1 := min_le_left _ _
    let η : ℝ := min (min (α / 2) (β / 2)) ε_u
    have hη_pos : 0 < η := lt_min (lt_min (half_pos hα) (half_pos hβ)) hε_pos
    have hη_le_ε : η ≤ ε_u := min_le_right _ _
    have hη_lt_α : η < α := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hα)
    have hη_lt_β : η < β := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self hβ)
    rcases exists_smoothAtomSum_approx_coordPoly hα hF hMF_pos.le hMF_α hε_pos hη_pos hη_lt_α
      with ⟨N_F, atomF, wF, hcutF, hbdF, htopF, hintF⟩
    rcases exists_smoothAtomSum_approx_coordPoly hβ hU hMU_pos.le hMU_β hε_pos hη_pos hη_lt_β
      with ⟨N_U, atomU, wU, hcutU, hbdU, htopU, hintU⟩
    let F_apx : (Fin (k + 1) → ℝ) → ℝ := fun x => ∑ a : Fin N_F, wF a * (atomF a).evalOrth x
    let U_apx : (Fin (k + 1) → ℝ) → ℝ := fun y => ∑ b : Fin N_U, wU b * (atomU b).evalOrth y
    have hF_apx_m : Measurable F_apx :=
      Finset.measurable_sum Finset.univ (fun a _ => measurable_const.mul (atomF a).measurable_evalOrth)
    have hU_apx_m : Measurable U_apx :=
      Finset.measurable_sum Finset.univ (fun b _ => measurable_const.mul (atomU b).measurable_evalOrth)
    have hF_apx_eq_orth : ∀ (x : Fin (k + 1) → ℝ), (∀ i, 0 ≤ x i) →
        F_apx x = ∑ a : Fin N_F, wF a * (atomF a).eval x := by
      intro x hx; dsimp [F_apx]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      congr 1; unfold SmoothExpSimplexAtom.evalOrth; classical exact ite_eq_left hx
    have hU_apx_eq_orth : ∀ (y : Fin (k + 1) → ℝ), (∀ i, 0 ≤ y i) →
        U_apx y = ∑ b : Fin N_U, wU b * (atomU b).eval y := by
      intro y hy; dsimp [U_apx]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      congr 1; unfold SmoothExpSimplexAtom.evalOrth; classical exact ite_eq_left hy
    have hF_apx_supp_α : ∀ x, ¬ (∀ i, 0 ≤ x i ∧ x i ≤ α) → F_apx x = 0 := by
      intro x hx; dsimp [F_apx]
      exact Finset.sum_eq_zero (fun a _ => by
        rw [(atomF a).evalOrth_supp_box (hcutF a) x hx, mul_zero])
    have hU_apx_supp_β : ∀ y, ¬ (∀ i, 0 ≤ y i ∧ y i ≤ β) → U_apx y = 0 := by
      intro y hy; dsimp [U_apx]
      exact Finset.sum_eq_zero (fun b _ => by
        rw [(atomU b).evalOrth_supp_box (hcutU b) y hy, mul_zero])
    have hF_apx_bd : ∀ x, |F_apx x| ≤ M_F + 1 := by
      intro x; classical
      by_cases hx : ∀ i, 0 ≤ x i
      · rw [hF_apx_eq_orth x hx]; exact (hbdF x hx).trans (by linarith)
      · have h0 : F_apx x = 0 := hF_apx_supp_α x (fun hall => hx (fun i => (hall i).1))
        rw [h0, abs_zero]; linarith
    have hU_apx_bd : ∀ y, |U_apx y| ≤ M_U + 1 := by
      intro y; classical
      by_cases hy : ∀ i, 0 ≤ y i
      · rw [hU_apx_eq_orth y hy]; exact (hbdU y hy).trans (by linarith)
      · have h0 : U_apx y = 0 := hU_apx_supp_β y (fun hall => hy (fun i => (hall i).1))
        rw [h0, abs_zero]; linarith
    have hatom_perm :
        multiSitePairing (k + 1) (cfg ∘ σ) (fun x y => F_apx (x ∘ σ.symm) * U_apx (y ∘ σ.symm)) =
          multiSitePairing (k + 1) cfg (fun x y => F_apx x * U_apx y) := by
      have hbox_atom : ∀ (τ : Equiv.Perm (Fin (k + 1))) (a : Fin N_F) (b : Fin N_U),
          IsBoxBounded2 (k + 1) B
            (fun x y => (wF a * (atomF a).evalOrth (x ∘ τ)) * (wU b * (atomU b).evalOrth (y ∘ τ))) := by
        intro τ a b
        have hcont_τ : Continuous (fun x : Fin (k + 1) → ℝ => x ∘ τ) :=
          continuous_pi (fun i => continuous_apply (τ i))
        have hm1 : Measurable (fun x : Fin (k + 1) → ℝ => wF a * (atomF a).evalOrth (x ∘ τ)) :=
          measurable_const.mul ((atomF a).measurable_evalOrth.comp hcont_τ.measurable)
        have hm2 : Measurable (fun y : Fin (k + 1) → ℝ => wU b * (atomU b).evalOrth (y ∘ τ)) :=
          measurable_const.mul ((atomU b).measurable_evalOrth.comp hcont_τ.measurable)
        let Ma : ℝ := |wF a| * ((atomF a).cutoff ^ (atomF a).order / ((atomF a).order.factorial : ℝ))
        let Mb : ℝ := |wU b| * ((atomU b).cutoff ^ (atomU b).order / ((atomU b).order.factorial : ℝ))
        refine isBoxBounded2_prod (M₁ := Ma) (M₂ := Mb) hm1 hm2
          (fun x hx => by
            have hx' : ¬ (∀ i, 0 ≤ (x ∘ τ) i ∧ (x ∘ τ) i ≤ B) :=
              fun hall => hx (fun j => by simpa using hall (τ.symm j))
            rw [(atomF a).evalOrth_supp_box ((hcutF a).trans hαB) (x ∘ τ) hx', mul_zero])
          (fun y hy => by
            have hy' : ¬ (∀ i, 0 ≤ (y ∘ τ) i ∧ (y ∘ τ) i ≤ B) :=
              fun hall => hy (fun j => by simpa using hall (τ.symm j))
            rw [(atomU b).evalOrth_supp_box ((hcutU b).trans hβB) (y ∘ τ) hy', mul_zero])
          (mul_nonneg (abs_nonneg _) (div_nonneg (pow_nonneg (atomF a).cutoff_nonneg _) (Nat.cast_nonneg _)))
          (mul_nonneg (abs_nonneg _) (div_nonneg (pow_nonneg (atomU b).cutoff_nonneg _) (Nat.cast_nonneg _)))
          (fun x => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left ((atomF a).abs_evalOrth_le _) (abs_nonneg _))
          (fun y => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left ((atomU b).abs_evalOrth_le _) (abs_nonneg _))
      have hexp1 : (fun x y : Fin (k + 1) → ℝ => F_apx (x ∘ σ.symm) * U_apx (y ∘ σ.symm)) =
          fun x y => ∑ p ∈ (Finset.univ : Finset (Fin N_F × Fin N_U)),
            (wF p.1 * (atomF p.1).evalOrth (x ∘ σ.symm)) *
              (wU p.2 * (atomU p.2).evalOrth (y ∘ σ.symm)) := by
        ext x y; dsimp [F_apx, U_apx]; rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      have hexp2 : (fun x y : Fin (k + 1) → ℝ => F_apx x * U_apx y) =
          fun x y => ∑ p ∈ (Finset.univ : Finset (Fin N_F × Fin N_U)),
            (wF p.1 * (atomF p.1).evalOrth x) *
              (wU p.2 * (atomU p.2).evalOrth y) := by
        ext x y; dsimp [F_apx, U_apx]; rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      rw [hexp1, hexp2,
        multiSitePairing_finset_sum (cfg ∘ σ) hB_pos.le _ _
          (fun p _ => hbox_atom σ.symm p.1 p.2),
        multiSitePairing_finset_sum cfg hB_pos.le _ _
          (fun p _ => by simpa using hbox_atom (1 : Equiv.Perm (Fin (k + 1))) p.1 p.2)]
      refine Finset.sum_congr rfl (fun ⟨a, b⟩ _ => ?_)
      have hpull1 : (fun x y : Fin (k + 1) → ℝ =>
          (wF a * (atomF a).evalOrth (x ∘ σ.symm)) * (wU b * (atomU b).evalOrth (y ∘ σ.symm))) =
        fun x y => (wF a * wU b) *
          ((atomF a).evalOrth (x ∘ σ.symm) * (atomU b).evalOrth (y ∘ σ.symm)) := by
        ext x y; ring
      have hpull2 : (fun x y : Fin (k + 1) → ℝ =>
          (wF a * (atomF a).evalOrth x) * (wU b * (atomU b).evalOrth y)) =
        fun x y => (wF a * wU b) * ((atomF a).evalOrth x * (atomU b).evalOrth y) := by
        ext x y; ring
      rw [hpull1, hpull2, multiSitePairing_const_mul, multiSitePairing_const_mul,
        multiSitePairing_perm_atoms cfg σ (atomF a) (atomU b)]
    have hcollar_F : ∀ τ : Equiv.Perm (Fin (k + 1)),
        (∫ x : Fin (k + 1) → ℝ, |F_apx (x ∘ τ) - truncSimplex (k + 1) α F (x ∘ τ)|) ≤
          α ^ k * (α + 2 * M_F + 1) * ε_u := by
      intro τ
      have hcont_τ : Continuous (fun x : Fin (k + 1) → ℝ => x ∘ τ) :=
        continuous_pi (fun i => continuous_apply (τ i))
      have hm_F1 : Measurable (fun x : Fin (k + 1) → ℝ => F_apx (x ∘ τ)) :=
        hF_apx_m.comp hcont_τ.measurable
      have hm_F2 : Measurable (fun x : Fin (k + 1) → ℝ => truncSimplex (k + 1) α F (x ∘ τ)) :=
        (measurable_truncSimplex α hF.continuous.measurable).comp hcont_τ.measurable
      have h1 := integral_abs_collar_diff_le (γ := α) (η := η) (ε_unif := ε_u)
        (K_bd := 2 * M_F + 1) hα hη_pos hε_pos.le (by linarith) hm_F1 hm_F2
        (fun x hx => by
          have hx' : ¬ (∀ i, 0 ≤ (x ∘ τ) i ∧ (x ∘ τ) i ≤ α) :=
            fun hall => hx (fun j => by simpa using hall (τ.symm j))
          rw [hF_apx_supp_α (x ∘ τ) hx', truncSimplex_supp_box le_rfl F (x ∘ τ) hx', sub_self])
        (fun x hx_nn hsum_gt => by
          have hx'_nn : ∀ i, 0 ≤ (x ∘ τ) i := fun i => hx_nn (τ i)
          have hsum'_gt : α < ∑ i, (x ∘ τ) i := by
            have hs : (∑ i, (x ∘ τ) i) = ∑ i, x i := Equiv.sum_comp τ x
            linarith
          rw [hF_apx_eq_orth (x ∘ τ) hx'_nn, htopF (x ∘ τ) hx'_nn hsum'_gt.le]
          have hnot : ¬ ((x ∘ τ) ∈ dilatedSimplex (k + 1) α) := fun hm => not_le.mpr hsum'_gt hm.2
          unfold truncSimplex; classical rw [ite_eq_right hnot, sub_self])
        (fun x =>
          (abs_sub _ _).trans (by
            linarith [hF_apx_bd (x ∘ τ), abs_truncSimplex_le hMF_pos.le hMF_α (x ∘ τ)]))
        (fun x hx_nn hsum_le => by
          have hx'_nn : ∀ i, 0 ≤ (x ∘ τ) i := fun i => hx_nn (τ i)
          have hsum'_le : (∑ i, (x ∘ τ) i) ≤ α - η := by
            have hs : (∑ i, (x ∘ τ) i) = ∑ i, x i := Equiv.sum_comp τ x
            linarith
          have hmem : (x ∘ τ) ∈ dilatedSimplex (k + 1) α := ⟨hx'_nn, by linarith⟩
          rw [hF_apx_eq_orth (x ∘ τ) hx'_nn]
          unfold truncSimplex; classical rw [ite_eq_left hmem]
          exact hintF (x ∘ τ) hx'_nn hsum'_le)
      refine h1.trans ?_
      have h2 : ε_u * α + (2 * M_F + 1) * η ≤ (α + 2 * M_F + 1) * ε_u := by
        have h3 : (2 * M_F + 1) * η ≤ (2 * M_F + 1) * ε_u :=
          mul_le_mul_of_nonneg_left hη_le_ε (by linarith)
        linarith
      calc α ^ k * (ε_u * α + (2 * M_F + 1) * η)
          ≤ α ^ k * ((α + 2 * M_F + 1) * ε_u) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg hα.le k)
        _ = α ^ k * (α + 2 * M_F + 1) * ε_u := by ring
    have hcollar_U : ∀ τ : Equiv.Perm (Fin (k + 1)),
        (∫ y : Fin (k + 1) → ℝ, |U_apx (y ∘ τ) - truncSimplex (k + 1) β U (y ∘ τ)|) ≤
          β ^ k * (β + 2 * M_U + 1) * ε_u := by
      intro τ
      have hcont_τ : Continuous (fun y : Fin (k + 1) → ℝ => y ∘ τ) :=
        continuous_pi (fun i => continuous_apply (τ i))
      have hm_U1 : Measurable (fun y : Fin (k + 1) → ℝ => U_apx (y ∘ τ)) :=
        hU_apx_m.comp hcont_τ.measurable
      have hm_U2 : Measurable (fun y : Fin (k + 1) → ℝ => truncSimplex (k + 1) β U (y ∘ τ)) :=
        (measurable_truncSimplex β hU.continuous.measurable).comp hcont_τ.measurable
      have h1 := integral_abs_collar_diff_le (γ := β) (η := η) (ε_unif := ε_u)
        (K_bd := 2 * M_U + 1) hβ hη_pos hε_pos.le (by linarith) hm_U1 hm_U2
        (fun y hy => by
          have hy' : ¬ (∀ i, 0 ≤ (y ∘ τ) i ∧ (y ∘ τ) i ≤ β) :=
            fun hall => hy (fun j => by simpa using hall (τ.symm j))
          rw [hU_apx_supp_β (y ∘ τ) hy', truncSimplex_supp_box le_rfl U (y ∘ τ) hy', sub_self])
        (fun y hy_nn hsum_gt => by
          have hy'_nn : ∀ i, 0 ≤ (y ∘ τ) i := fun i => hy_nn (τ i)
          have hsum'_gt : β < ∑ i, (y ∘ τ) i := by
            have hs : (∑ i, (y ∘ τ) i) = ∑ i, y i := Equiv.sum_comp τ y
            linarith
          rw [hU_apx_eq_orth (y ∘ τ) hy'_nn, htopU (y ∘ τ) hy'_nn hsum'_gt.le]
          have hnot : ¬ ((y ∘ τ) ∈ dilatedSimplex (k + 1) β) := fun hm => not_le.mpr hsum'_gt hm.2
          unfold truncSimplex; classical rw [ite_eq_right hnot, sub_self])
        (fun y =>
          (abs_sub _ _).trans (by
            linarith [hU_apx_bd (y ∘ τ), abs_truncSimplex_le hMU_pos.le hMU_β (y ∘ τ)]))
        (fun y hy_nn hsum_le => by
          have hy'_nn : ∀ i, 0 ≤ (y ∘ τ) i := fun i => hy_nn (τ i)
          have hsum'_le : (∑ i, (y ∘ τ) i) ≤ β - η := by
            have hs : (∑ i, (y ∘ τ) i) = ∑ i, y i := Equiv.sum_comp τ y
            linarith
          have hmem : (y ∘ τ) ∈ dilatedSimplex (k + 1) β := ⟨hy'_nn, by linarith⟩
          rw [hU_apx_eq_orth (y ∘ τ) hy'_nn]
          unfold truncSimplex; classical rw [ite_eq_left hmem]
          exact hintU (y ∘ τ) hy'_nn hsum'_le)
      refine h1.trans ?_
      have h2 : ε_u * β + (2 * M_U + 1) * η ≤ (β + 2 * M_U + 1) * ε_u := by
        have h3 : (2 * M_U + 1) * η ≤ (2 * M_U + 1) * ε_u :=
          mul_le_mul_of_nonneg_left hη_le_ε (by linarith)
        linarith
      calc β ^ k * (ε_u * β + (2 * M_U + 1) * η)
          ≤ β ^ k * ((β + 2 * M_U + 1) * ε_u) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg hβ.le k)
        _ = β ^ k * (β + 2 * M_U + 1) * ε_u := by ring
    have hcont_σ : Continuous (fun x : Fin (k + 1) → ℝ => x ∘ σ.symm) :=
      continuous_pi (fun i => continuous_apply (σ.symm i))
    have hm_Fs1 : Measurable (fun x : Fin (k + 1) → ℝ => F_apx (x ∘ σ.symm)) :=
      hF_apx_m.comp hcont_σ.measurable
    have hm_Fs2 : Measurable (fun x : Fin (k + 1) → ℝ => truncSimplex (k + 1) α F (x ∘ σ.symm)) :=
      (measurable_truncSimplex α hF.continuous.measurable).comp hcont_σ.measurable
    have hm_Us1 : Measurable (fun y : Fin (k + 1) → ℝ => U_apx (y ∘ σ.symm)) :=
      hU_apx_m.comp hcont_σ.measurable
    have hm_Us2 : Measurable (fun y : Fin (k + 1) → ℝ => truncSimplex (k + 1) β U (y ∘ σ.symm)) :=
      (measurable_truncSimplex β hU.continuous.measurable).comp hcont_σ.measurable
    have herr_id := abs_multiSitePairing_tensor_sub_le cfg hB_pos.le hMF_pos.le (by linarith : 0 ≤ M_U + 1)
      hF_apx_m (measurable_truncSimplex α hF.continuous.measurable)
      hU_apx_m (measurable_truncSimplex β hU.continuous.measurable)
      (fun x hx => hF_apx_supp_α x (fun hall => hx (fun i => ⟨(hall i).1, (hall i).2.trans hαB⟩)))
      (truncSimplex_supp_box hαB F)
      (fun y hy => hU_apx_supp_β y (fun hall => hy (fun i => ⟨(hall i).1, (hall i).2.trans hβB⟩)))
      (truncSimplex_supp_box hβB U)
      (abs_truncSimplex_le hMF_pos.le hMF_α) hU_apx_bd
      ⟨2 * M_F + 1, by linarith, fun x => (abs_sub _ _).trans (by linarith [hF_apx_bd x, abs_truncSimplex_le hMF_pos.le hMF_α x])⟩
      ⟨2 * M_U + 1, by linarith, fun y => (abs_sub _ _).trans (by linarith [hU_apx_bd y, abs_truncSimplex_le hMU_pos.le hMU_β y])⟩
    have herr_σ := abs_multiSitePairing_tensor_sub_le (cfg ∘ σ) hB_pos.le hMF_pos.le (by linarith : 0 ≤ M_U + 1)
      hm_Fs1 hm_Fs2 hm_Us1 hm_Us2
      (fun x hx => hF_apx_supp_α (x ∘ σ.symm) (fun hall => hx (fun j => by
        have hj := hall (σ j); simp only [Function.comp, Equiv.symm_apply_apply] at hj
        exact ⟨hj.1, hj.2.trans hαB⟩)))
      (fun x hx => truncSimplex_supp_box hαB F (x ∘ σ.symm) (fun hall => hx (fun j => by
        have hj := hall (σ j); simp only [Function.comp, Equiv.symm_apply_apply] at hj
        exact ⟨hj.1, hj.2⟩)))
      (fun y hy => hU_apx_supp_β (y ∘ σ.symm) (fun hall => hy (fun j => by
        have hj := hall (σ j); simp only [Function.comp, Equiv.symm_apply_apply] at hj
        exact ⟨hj.1, hj.2.trans hβB⟩)))
      (fun y hy => truncSimplex_supp_box hβB U (y ∘ σ.symm) (fun hall => hy (fun j => by
        have hj := hall (σ j); simp only [Function.comp, Equiv.symm_apply_apply] at hj
        exact ⟨hj.1, hj.2⟩)))
      (fun x => abs_truncSimplex_le hMF_pos.le hMF_α (x ∘ σ.symm))
      (fun y => hU_apx_bd (y ∘ σ.symm))
      ⟨2 * M_F + 1, by linarith, fun x => (abs_sub _ _).trans (by linarith [hF_apx_bd (x ∘ σ.symm), abs_truncSimplex_le hMF_pos.le hMF_α (x ∘ σ.symm)])⟩
      ⟨2 * M_U + 1, by linarith, fun y => (abs_sub _ _).trans (by linarith [hU_apx_bd (y ∘ σ.symm), abs_truncSimplex_le hMU_pos.le hMU_β (y ∘ σ.symm)])⟩
    have htri :
        |multiSitePairing (k + 1) (cfg ∘ σ)
            (fun x y => truncSimplex (k + 1) α F (x ∘ σ.symm) * truncSimplex (k + 1) β U (y ∘ σ.symm)) -
          multiSitePairing (k + 1) cfg
            (fun x y => truncSimplex (k + 1) α F x * truncSimplex (k + 1) β U y)| ≤
        |multiSitePairing (k + 1) (cfg ∘ σ) (fun x y => F_apx (x ∘ σ.symm) * U_apx (y ∘ σ.symm)) -
          multiSitePairing (k + 1) (cfg ∘ σ)
            (fun x y => truncSimplex (k + 1) α F (x ∘ σ.symm) * truncSimplex (k + 1) β U (y ∘ σ.symm))| +
        |multiSitePairing (k + 1) cfg (fun x y => F_apx x * U_apx y) -
          multiSitePairing (k + 1) cfg
            (fun x y => truncSimplex (k + 1) α F x * truncSimplex (k + 1) β U y)| := by
      let T₁ := multiSitePairing (k + 1) (cfg ∘ σ)
        (fun x y => truncSimplex (k + 1) α F (x ∘ σ.symm) * truncSimplex (k + 1) β U (y ∘ σ.symm))
      let T₂ := multiSitePairing (k + 1) cfg
        (fun x y => truncSimplex (k + 1) α F x * truncSimplex (k + 1) β U y)
      let A₁ := multiSitePairing (k + 1) (cfg ∘ σ)
        (fun x y => F_apx (x ∘ σ.symm) * U_apx (y ∘ σ.symm))
      let A₂ := multiSitePairing (k + 1) cfg (fun x y => F_apx x * U_apx y)
      change |T₁ - T₂| ≤ |A₁ - T₁| + |A₂ - T₂|
      have hsplit : T₁ - T₂ = (T₁ - A₁) + (A₂ - T₂) := by linarith [hatom_perm]
      rw [hsplit, abs_sub_comm A₁ T₁]
      exact abs_add_le (T₁ - A₁) (A₂ - T₂)
    have hcF_id := hcollar_F (1 : Equiv.Perm (Fin (k + 1)))
    have hcU_id := hcollar_U (1 : Equiv.Perm (Fin (k + 1)))
    have hcF_σ := hcollar_F σ.symm
    have hcU_σ := hcollar_U σ.symm
    have hId_le :
        |multiSitePairing (k + 1) cfg (fun x y => F_apx x * U_apx y) -
          multiSitePairing (k + 1) cfg
            (fun x y => truncSimplex (k + 1) α F x * truncSimplex (k + 1) β U y)| ≤
        W_box * (M_U + 1 + M_F) *
          (α ^ k * (α + 2 * M_F + 1) + β ^ k * (β + 2 * M_U + 1)) * ε_u := by
      have hW_id : (∏ i : Fin (k + 1), siteInsertionBoxWeight (cfg i) B) ≤ W_box := le_max_left _ _
      refine herr_id.trans ?_
      have hsum_int :
          (M_U + 1) * (∫ x, |F_apx x - truncSimplex (k + 1) α F x|) +
            M_F * (∫ y, |U_apx y - truncSimplex (k + 1) β U y|) ≤
          (M_U + 1 + M_F) *
            (α ^ k * (α + 2 * M_F + 1) + β ^ k * (β + 2 * M_U + 1)) * ε_u := by
        have h1 : (M_U + 1) * (∫ x, |F_apx x - truncSimplex (k + 1) α F x|) ≤
            (M_U + 1 + M_F) * (α ^ k * (α + 2 * M_F + 1) * ε_u) :=
          mul_le_mul (by linarith) (by simpa using hcF_id)
            (integral_nonneg fun _ => abs_nonneg _) (by positivity)
        have h2 : M_F * (∫ y, |U_apx y - truncSimplex (k + 1) β U y|) ≤
            (M_U + 1 + M_F) * (β ^ k * (β + 2 * M_U + 1) * ε_u) :=
          mul_le_mul (by linarith) (by simpa using hcU_id)
            (integral_nonneg fun _ => abs_nonneg _) (by positivity)
        linarith
      calc _ ≤ W_box * ((M_U + 1) * (∫ x, |F_apx x - truncSimplex (k + 1) α F x|) +
                M_F * (∫ y, |U_apx y - truncSimplex (k + 1) β U y|)) :=
            mul_le_mul_of_nonneg_right hW_id
              (add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _))
                (mul_nonneg hMF_pos.le (integral_nonneg fun _ => abs_nonneg _)))
        _ ≤ W_box * ((M_U + 1 + M_F) *
              (α ^ k * (α + 2 * M_F + 1) + β ^ k * (β + 2 * M_U + 1)) * ε_u) :=
            mul_le_mul_of_nonneg_left hsum_int hW_nn
        _ = W_box * (M_U + 1 + M_F) *
              (α ^ k * (α + 2 * M_F + 1) + β ^ k * (β + 2 * M_U + 1)) * ε_u := by ring
    have hσ_le :
        |multiSitePairing (k + 1) (cfg ∘ σ) (fun x y => F_apx (x ∘ σ.symm) * U_apx (y ∘ σ.symm)) -
          multiSitePairing (k + 1) (cfg ∘ σ)
            (fun x y => truncSimplex (k + 1) α F (x ∘ σ.symm) * truncSimplex (k + 1) β U (y ∘ σ.symm))| ≤
        W_box * (M_U + 1 + M_F) *
          (α ^ k * (α + 2 * M_F + 1) + β ^ k * (β + 2 * M_U + 1)) * ε_u := by
      have hW_σ : (∏ i : Fin (k + 1), siteInsertionBoxWeight ((cfg ∘ σ) i) B) ≤ W_box := le_max_right _ _
      refine herr_σ.trans ?_
      have hsum_int :
          (M_U + 1) * (∫ x, |F_apx (x ∘ σ.symm) - truncSimplex (k + 1) α F (x ∘ σ.symm)|) +
            M_F * (∫ y, |U_apx (y ∘ σ.symm) - truncSimplex (k + 1) β U (y ∘ σ.symm)|) ≤
          (M_U + 1 + M_F) *
            (α ^ k * (α + 2 * M_F + 1) + β ^ k * (β + 2 * M_U + 1)) * ε_u := by
        have h1 : (M_U + 1) * (∫ x, |F_apx (x ∘ σ.symm) - truncSimplex (k + 1) α F (x ∘ σ.symm)|) ≤
            (M_U + 1 + M_F) * (α ^ k * (α + 2 * M_F + 1) * ε_u) :=
          mul_le_mul (by linarith) hcF_σ
            (integral_nonneg fun _ => abs_nonneg _) (by positivity)
        have h2 : M_F * (∫ y, |U_apx (y ∘ σ.symm) - truncSimplex (k + 1) β U (y ∘ σ.symm)|) ≤
            (M_U + 1 + M_F) * (β ^ k * (β + 2 * M_U + 1) * ε_u) :=
          mul_le_mul (by linarith) hcU_σ
            (integral_nonneg fun _ => abs_nonneg _) (by positivity)
        linarith
      calc _ ≤ W_box * ((M_U + 1) * (∫ x, |F_apx (x ∘ σ.symm) - truncSimplex (k + 1) α F (x ∘ σ.symm)|) +
                M_F * (∫ y, |U_apx (y ∘ σ.symm) - truncSimplex (k + 1) β U (y ∘ σ.symm)|)) :=
            mul_le_mul_of_nonneg_right hW_σ
              (add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _))
                (mul_nonneg hMF_pos.le (integral_nonneg fun _ => abs_nonneg _)))
        _ ≤ W_box * ((M_U + 1 + M_F) *
              (α ^ k * (α + 2 * M_F + 1) + β ^ k * (β + 2 * M_U + 1)) * ε_u) :=
            mul_le_mul_of_nonneg_left hsum_int hW_nn
        _ = W_box * (M_U + 1 + M_F) *
              (α ^ k * (α + 2 * M_F + 1) + β ^ k * (β + 2 * M_U + 1)) * ε_u := by ring
    have hε_bound : ε_u ≤ δ / (2 * C_err) := min_le_right _ _
    have hCerr_mul : 2 * W_box * (M_U + 1 + M_F) *
        (α ^ k * (α + 2 * M_F + 1) + β ^ k * (β + 2 * M_U + 1)) * ε_u ≤ C_err * ε_u :=
      mul_le_mul_of_nonneg_right (by dsimp [C_err]; linarith) hε_pos.le
    have hCerr_δ : C_err * ε_u ≤ δ / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hε_bound hC_pos.le
      have h2 : C_err * (δ / (2 * C_err)) = δ / 2 := by field_simp [hC_pos.ne']
      rwa [h2] at h1
    linarith [htri, hId_le, hσ_le, hCerr_mul, hCerr_δ, hδ]

/-! ## Section 3: Symmetric Orbit Reduction for `totalTwoArrayMarginalEnergy` and `probedThreeArrayEnergy` -/

/-- Coordinate-permutation symmetry of a continuum profile `G : ℝ^n → ℝ`. -/
def IsPermSymmetric (n : ℕ) (G : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), G (x ∘ σ) = G x

lemma truncSimplex_perm {n : ℕ} (γ : ℝ) {G : (Fin n → ℝ) → ℝ} (hG : IsPermSymmetric n G)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    truncSimplex n γ G (x ∘ σ) = truncSimplex n γ G x := by
  classical
  unfold truncSimplex
  have hmem : (x ∘ σ) ∈ dilatedSimplex n γ ↔ x ∈ dilatedSimplex n γ := by
    unfold dilatedSimplex
    constructor
    · intro h
      refine ⟨fun j => by simpa using h.1 (σ.symm j), ?_⟩
      have hs : (∑ i, (x ∘ σ) i) = ∑ i, x i := Equiv.sum_comp σ x
      linarith [h.2, hs]
    · intro h
      refine ⟨fun i => h.1 (σ i), ?_⟩
      have hs : (∑ i, (x ∘ σ) i) = ∑ i, x i := Equiv.sum_comp σ x
      linarith [h.2, hs]
  by_cases hx : x ∈ dilatedSimplex n γ
  · rw [ite_eq_left (hmem.mpr hx), ite_eq_left hx, hG σ x]
  · rw [ite_eq_right (fun hm => hx (hmem.mp hm)), ite_eq_right hx]

/-- Permutation `0 ↦ m`, `j.succ ↦ m.succAbove j` intertwining `m.insertNth` and `0.insertNth`. -/
noncomputable def insertNthPerm {k : ℕ} (m : Fin (k + 1)) : Equiv.Perm (Fin (k + 1)) :=
  Equiv.ofBijective (Fin.cases m m.succAbove) <| by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro i₁ i₂
    refine Fin.cases ?_ ?_ i₁
    · refine Fin.cases (fun _ => rfl) (fun j₂ h => ?_) i₂
      exact False.elim ((Fin.succAbove_ne m j₂) h.symm)
    · intro j₁
      refine Fin.cases (fun h => False.elim ((Fin.succAbove_ne m j₁) h)) (fun j₂ h => ?_) i₂
      exact congrArg Fin.succ (Fin.succAbove_right_injective h)

lemma insertNth_comp_insertNthPerm {k : ℕ} (m : Fin (k + 1)) (u : ℝ) (s : Fin k → ℝ) :
    (m.insertNth u s) ∘ (insertNthPerm m) = (0 : Fin (k + 1)).insertNth u s := by
  ext i
  refine Fin.cases ?_ ?_ i
  · dsimp [insertNthPerm]
    rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  · intro j
    dsimp [insertNthPerm]
    have h2 : (0 : Fin (k + 1)).succAbove j = j.succ := congrFun Fin.succAbove_zero j
    rw [Fin.insertNth_apply_succAbove, ← h2, Fin.insertNth_apply_succAbove]

lemma marginalFiberIntegral_eq_zero_of_symm {k : ℕ} (γ : ℝ) (m : Fin (k + 1))
    {G : (Fin (k + 1) → ℝ) → ℝ} (hG : IsPermSymmetric (k + 1) G) (s : Fin k → ℝ) :
    marginalFiberIntegral γ m G s = marginalFiberIntegral γ 0 G s := by
  unfold marginalFiberIntegral
  congr 1; ext u
  rw [← insertNth_comp_insertNthPerm m u s, hG (insertNthPerm m)]

/-- **Symmetric Marginal Orbit Reduction (`S₂` Numerator)**:
When `F` and `U` are coordinate-permutation symmetric, all `k + 1` marginal integrals coincide
with coordinate `0`: `totalTwoArrayMarginalEnergy α β F U = (k + 1) * twoArrayMarginalEnergy α β 0 F U`. -/
theorem totalTwoArrayMarginalEnergy_eq_mul_zero {k : ℕ} (α β : ℝ)
    {F U : (Fin (k + 1) → ℝ) → ℝ}
    (hF_sym : IsPermSymmetric (k + 1) F) (hU_sym : IsPermSymmetric (k + 1) U) :
    totalTwoArrayMarginalEnergy α β F U =
      ((k + 1 : ℕ) : ℝ) * twoArrayMarginalEnergy α β 0 F U := by
  unfold totalTwoArrayMarginalEnergy
  have hper_m : ∀ m : Fin (k + 1),
      twoArrayMarginalEnergy α β m F U = twoArrayMarginalEnergy α β 0 F U := by
    intro m
    unfold twoArrayMarginalEnergy
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_dilatedSimplex k β) (fun s _ => ?_)
    rw [marginalFiberIntegral_eq_zero_of_symm α m hF_sym s,
      marginalFiberIntegral_eq_zero_of_symm β m hU_sym s]
  simp_rw [hper_m, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Any injective `r`-tuple `f : Fin r → Fin n` (`r ≤ n`) extends to a permutation `σ : Equiv.Perm (Fin n)`
mapping `⟨m, _⟩ ↦ f m` for all `m : Fin r`. -/
lemma exists_perm_of_injective :
    ∀ {r n : ℕ} (hr : r ≤ n) (f : Fin r → Fin n), Function.Injective f →
      ∃ σ : Equiv.Perm (Fin n), ∀ m : Fin r, σ ⟨m.1, lt_of_lt_of_le m.2 hr⟩ = f m
  | 0, n, _, _, _ => ⟨Equiv.refl (Fin n), fun m => Fin.elim0 m⟩
  | r + 1, n, hr, f, hf => by
      classical
      have hr' : r ≤ n := Nat.le_of_succ_le hr
      have hf' : Function.Injective (f ∘ Fin.castSucc) :=
        hf.comp (Fin.castSucc_injective r)
      rcases exists_perm_of_injective hr' (f ∘ Fin.castSucc) hf' with ⟨σ₀, hσ₀⟩
      let a : Fin n := ⟨r, hr⟩
      let b : Fin n := σ₀.symm (f (Fin.last r))
      refine ⟨σ₀ * Equiv.swap a b, fun m => ?_⟩
      refine Fin.lastCases ?_ ?_ m
      · change σ₀ (Equiv.swap a b a) = f (Fin.last r)
        rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]
      · intro j
        let j_n : Fin n := ⟨(Fin.castSucc j).1, lt_of_lt_of_le (Fin.castSucc j).2 hr⟩
        have hja : j_n ≠ a := by
          intro heq
          exact Nat.ne_of_lt j.2 (congrArg Fin.val heq)
        have hjb : j_n ≠ b := by
          intro heq
          have happ := congrArg σ₀ heq
          dsimp [b] at happ
          rw [Equiv.apply_symm_apply] at happ
          have hj_eq : j_n = ⟨j.1, lt_of_lt_of_le j.2 hr'⟩ := by ext; simp [j_n]
          rw [hj_eq, hσ₀ j] at happ
          exact Fin.castSucc_ne_last j (hf happ)
        change σ₀ (Equiv.swap a b j_n) = f j.castSucc
        rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
        have hj_eq : j_n = ⟨j.1, lt_of_lt_of_le j.2 hr'⟩ := by ext; simp [j_n]
        rw [hj_eq]; exact hσ₀ j

/-- Canonical `0..4`-active-site configurations on `Fin n` supported on sites `0, 1, 2, 3`. -/
def canonCfg0 (n : ℕ) : Fin n → SiteInsertion := fun _ => .none

def canonCfg1 (n : ℕ) (ins₀ : SiteInsertion) : Fin n → SiteInsertion :=
  fun l => if l.1 = 0 then ins₀ else .none

def canonCfg2 (n : ℕ) (ins₀ ins₁ : SiteInsertion) : Fin n → SiteInsertion :=
  fun l => if l.1 = 0 then ins₀ else if l.1 = 1 then ins₁ else .none

def canonCfg3 (n : ℕ) (ins₀ ins₁ ins₂ : SiteInsertion) : Fin n → SiteInsertion :=
  fun l => if l.1 = 0 then ins₀ else if l.1 = 1 then ins₁ else if l.1 = 2 then ins₂ else .none

def canonCfg4 (n : ℕ) (ins₀ ins₁ ins₂ ins₃ : SiteInsertion) : Fin n → SiteInsertion :=
  fun l => if l.1 = 0 then ins₀ else if l.1 = 1 then ins₁ else if l.1 = 2 then ins₂
    else if l.1 = 3 then ins₃ else .none

lemma pairing_eq_canonCfg1 {n : ℕ} (hn : 1 ≤ n)
    {Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hperm : ∀ (cfg : Fin n → SiteInsertion) (σ : Equiv.Perm (Fin n)),
      multiSitePairing n (cfg ∘ σ) Φ = multiSitePairing n cfg Φ)
    (i₀ : Fin n) (ins₀ : SiteInsertion) :
    multiSitePairing n (fun l => if l = i₀ then ins₀ else .none) Φ =
      multiSitePairing n (canonCfg1 n ins₀) Φ := by
  let f : Fin 1 → Fin n := fun _ => i₀
  rcases exists_perm_of_injective hn f (fun a b _ => Subsingleton.elim a b) with ⟨σ, hσ⟩
  have h0 : σ ⟨0, hn⟩ = i₀ := hσ ⟨0, zero_lt_one⟩
  rw [← hperm _ σ]
  congr 1; ext l
  dsimp [Function.comp, canonCfg1]
  have hl0 : σ l = i₀ ↔ l.1 = 0 := by
    rw [← h0, σ.injective.eq_iff]
    exact ⟨fun h => by rw [h], fun h => by ext; exact h⟩
  by_cases c0 : l.1 = 0
  · rw [ite_eq_left (hl0.mpr c0), ite_eq_left c0]
  · rw [ite_eq_right (mt hl0.mp c0), ite_eq_right c0]

lemma pairing_eq_canonCfg2 {n : ℕ} (hn : 2 ≤ n)
    {Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hperm : ∀ (cfg : Fin n → SiteInsertion) (σ : Equiv.Perm (Fin n)),
      multiSitePairing n (cfg ∘ σ) Φ = multiSitePairing n cfg Φ)
    {i₀ i₁ : Fin n} (h01 : i₀ ≠ i₁) (ins₀ ins₁ : SiteInsertion) :
    multiSitePairing n (fun l => if l = i₀ then ins₀ else if l = i₁ then ins₁ else .none) Φ =
      multiSitePairing n (canonCfg2 n ins₀ ins₁) Φ := by
  let f : Fin 2 → Fin n := fun m => if m.1 = 0 then i₀ else i₁
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [f] at hab
    · rfl
    · exact False.elim (h01 hab)
    · exact False.elim (h01 hab.symm)
    · rfl
  rcases exists_perm_of_injective hn f hf with ⟨σ, hσ⟩
  have h0 : σ ⟨0, by omega⟩ = i₀ := by simpa [f] using hσ ⟨0, by decide⟩
  have h1 : σ ⟨1, by omega⟩ = i₁ := by simpa [f] using hσ ⟨1, by decide⟩
  rw [← hperm _ σ]
  congr 1; ext l
  dsimp [Function.comp, canonCfg2]
  have hl0 : σ l = i₀ ↔ l.1 = 0 := by
    rw [← h0, σ.injective.eq_iff]; exact ⟨fun h => by rw [h], fun h => by ext; exact h⟩
  have hl1 : σ l = i₁ ↔ l.1 = 1 := by
    rw [← h1, σ.injective.eq_iff]; exact ⟨fun h => by rw [h], fun h => by ext; exact h⟩
  by_cases c0 : l.1 = 0
  · rw [ite_eq_left (hl0.mpr c0), ite_eq_left c0]
  · rw [ite_eq_right (mt hl0.mp c0), ite_eq_right c0]
    by_cases c1 : l.1 = 1
    · rw [ite_eq_left (hl1.mpr c1), ite_eq_left c1]
    · rw [ite_eq_right (mt hl1.mp c1), ite_eq_right c1]

lemma pairing_eq_canonCfg3 {n : ℕ} (hn : 3 ≤ n)
    {Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hperm : ∀ (cfg : Fin n → SiteInsertion) (σ : Equiv.Perm (Fin n)),
      multiSitePairing n (cfg ∘ σ) Φ = multiSitePairing n cfg Φ)
    {i₀ i₁ i₂ : Fin n} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (ins₀ ins₁ ins₂ : SiteInsertion) :
    multiSitePairing n
        (fun l => if l = i₀ then ins₀ else if l = i₁ then ins₁ else if l = i₂ then ins₂ else .none) Φ =
      multiSitePairing n (canonCfg3 n ins₀ ins₁ ins₂) Φ := by
  let f : Fin 3 → Fin n := fun m => if m.1 = 0 then i₀ else if m.1 = 1 then i₁ else i₂
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [f] at hab
    · rfl
    · exact False.elim (h01 hab)
    · exact False.elim (h02 hab)
    · exact False.elim (h01 hab.symm)
    · rfl
    · exact False.elim (h12 hab)
    · exact False.elim (h02 hab.symm)
    · exact False.elim (h12 hab.symm)
    · rfl
  rcases exists_perm_of_injective hn f hf with ⟨σ, hσ⟩
  have h0 : σ ⟨0, by omega⟩ = i₀ := by simpa [f] using hσ ⟨0, by decide⟩
  have h1 : σ ⟨1, by omega⟩ = i₁ := by simpa [f] using hσ ⟨1, by decide⟩
  have h2 : σ ⟨2, by omega⟩ = i₂ := by simpa [f] using hσ ⟨2, by decide⟩
  rw [← hperm _ σ]
  congr 1; ext l
  dsimp [Function.comp, canonCfg3]
  have hl0 : σ l = i₀ ↔ l.1 = 0 := by
    rw [← h0, σ.injective.eq_iff]; exact ⟨fun h => by rw [h], fun h => by ext; exact h⟩
  have hl1 : σ l = i₁ ↔ l.1 = 1 := by
    rw [← h1, σ.injective.eq_iff]; exact ⟨fun h => by rw [h], fun h => by ext; exact h⟩
  have hl2 : σ l = i₂ ↔ l.1 = 2 := by
    rw [← h2, σ.injective.eq_iff]; exact ⟨fun h => by rw [h], fun h => by ext; exact h⟩
  by_cases c0 : l.1 = 0
  · rw [ite_eq_left (hl0.mpr c0), ite_eq_left c0]
  · rw [ite_eq_right (mt hl0.mp c0), ite_eq_right c0]
    by_cases c1 : l.1 = 1
    · rw [ite_eq_left (hl1.mpr c1), ite_eq_left c1]
    · rw [ite_eq_right (mt hl1.mp c1), ite_eq_right c1]
      by_cases c2 : l.1 = 2
      · rw [ite_eq_left (hl2.mpr c2), ite_eq_left c2]
      · rw [ite_eq_right (mt hl2.mp c2), ite_eq_right c2]

lemma pairing_eq_canonCfg4 {n : ℕ} (hn : 4 ≤ n)
    {Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hperm : ∀ (cfg : Fin n → SiteInsertion) (σ : Equiv.Perm (Fin n)),
      multiSitePairing n (cfg ∘ σ) Φ = multiSitePairing n cfg Φ)
    {i₀ i₁ i₂ i₃ : Fin n}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (ins₀ ins₁ ins₂ ins₃ : SiteInsertion) :
    multiSitePairing n
        (fun l => if l = i₀ then ins₀ else if l = i₁ then ins₁ else if l = i₂ then ins₂
          else if l = i₃ then ins₃ else .none) Φ =
      multiSitePairing n (canonCfg4 n ins₀ ins₁ ins₂ ins₃) Φ := by
  let f : Fin 4 → Fin n := fun m =>
    if m.1 = 0 then i₀ else if m.1 = 1 then i₁ else if m.1 = 2 then i₂ else i₃
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [f] at hab
    · rfl
    · exact False.elim (h01 hab)
    · exact False.elim (h02 hab)
    · exact False.elim (h03 hab)
    · exact False.elim (h01 hab.symm)
    · rfl
    · exact False.elim (h12 hab)
    · exact False.elim (h13 hab)
    · exact False.elim (h02 hab.symm)
    · exact False.elim (h12 hab.symm)
    · rfl
    · exact False.elim (h23 hab)
    · exact False.elim (h03 hab.symm)
    · exact False.elim (h13 hab.symm)
    · exact False.elim (h23 hab.symm)
    · rfl
  rcases exists_perm_of_injective hn f hf with ⟨σ, hσ⟩
  have h0 : σ ⟨0, by omega⟩ = i₀ := by simpa [f] using hσ ⟨0, by decide⟩
  have h1 : σ ⟨1, by omega⟩ = i₁ := by simpa [f] using hσ ⟨1, by decide⟩
  have h2 : σ ⟨2, by omega⟩ = i₂ := by simpa [f] using hσ ⟨2, by decide⟩
  have h3 : σ ⟨3, by omega⟩ = i₃ := by simpa [f] using hσ ⟨3, by decide⟩
  rw [← hperm _ σ]
  congr 1; ext l
  dsimp [Function.comp, canonCfg4]
  have hl0 : σ l = i₀ ↔ l.1 = 0 := by
    rw [← h0, σ.injective.eq_iff]; exact ⟨fun h => by rw [h], fun h => by ext; exact h⟩
  have hl1 : σ l = i₁ ↔ l.1 = 1 := by
    rw [← h1, σ.injective.eq_iff]; exact ⟨fun h => by rw [h], fun h => by ext; exact h⟩
  have hl2 : σ l = i₂ ↔ l.1 = 2 := by
    rw [← h2, σ.injective.eq_iff]; exact ⟨fun h => by rw [h], fun h => by ext; exact h⟩
  have hl3 : σ l = i₃ ↔ l.1 = 3 := by
    rw [← h3, σ.injective.eq_iff]; exact ⟨fun h => by rw [h], fun h => by ext; exact h⟩
  by_cases c0 : l.1 = 0
  · rw [ite_eq_left (hl0.mpr c0), ite_eq_left c0]
  · rw [ite_eq_right (mt hl0.mp c0), ite_eq_right c0]
    by_cases c1 : l.1 = 1
    · rw [ite_eq_left (hl1.mpr c1), ite_eq_left c1]
    · rw [ite_eq_right (mt hl1.mp c1), ite_eq_right c1]
      by_cases c2 : l.1 = 2
      · rw [ite_eq_left (hl2.mpr c2), ite_eq_left c2]
      · rw [ite_eq_right (mt hl2.mp c2), ite_eq_right c2]
        by_cases c3 : l.1 = 3
        · rw [ite_eq_left (hl3.mpr c3), ite_eq_left c3]
        · rw [ite_eq_right (mt hl3.mp c3), ite_eq_right c3]

lemma sum_ne_pairs_eq_erase {n : ℕ} (g : (q : {p : Fin n × Fin n // p.1 ≠ p.2}) → ℝ) :
    (∑ q : {p : Fin n × Fin n // p.1 ≠ p.2}, g q) =
      ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
        if h : i₁ ≠ i₂ then g ⟨(i₁, i₂), h⟩ else 0 := by
  classical
  have h1 : (∑ q : {p : Fin n × Fin n // p.1 ≠ p.2}, g q) =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2),
        if h : p.1 ≠ p.2 then g ⟨p, h⟩ else 0 := by
    refine Finset.sum_bij (fun q _ => q.1) ?_ ?_ ?_ ?_
    · intro q _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩
    · intro q₁ _ q₂ _ h; exact Subtype.ext h
    · intro p hp; exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
    · rintro ⟨p, hp⟩ _; simp [hp]
  rw [h1, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i₁ _ => ?_)
  have h2 : (∑ x : Fin n, if i₁ ≠ x then (if h : i₁ ≠ x then g ⟨(i₁, x), h⟩ else 0) else 0) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n => i₁ ≠ x),
        if h : i₁ ≠ x then g ⟨(i₁, x), h⟩ else 0 := (Finset.sum_filter _ _).symm
  rw [h2]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext i₂
  simp [Finset.mem_erase, ne_comm]

/-- Canonical 0/1/2-site evaluation of `probeLinearPairing` for permutation-invariant `Φ`. -/
noncomputable def canonicalLinearPairing (n : ℕ) (pkt : ProbePacket)
    (Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) : ℝ :=
  pkt.c_star * multiSitePairing n (canonCfg0 n) Φ +
    (n : ℝ) * (∑ a : Fin pkt.numL, multiSitePairing n (canonCfg1 n (.one (pkt.probeL a))) Φ) +
    ((n : ℝ) * ((n : ℝ) - 1) / 2) *
      (∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH,
        multiSitePairing n (canonCfg2 n (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂))) Φ)

/-- Canonical `0..4`-site evaluation of `probeQuadPairing` for permutation-invariant `Φ`. -/
noncomputable def canonicalQuadPairing (n : ℕ) (pkt : ProbePacket)
    (Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) : ℝ :=
  let P := fun cfg => multiSitePairing n cfg Φ
  let nr : ℝ := (n : ℝ)
  pkt.c_star ^ 2 * P (canonCfg0 n)
    + 2 * pkt.c_star * nr * (∑ a : Fin pkt.numL, P (canonCfg1 n (.one (pkt.probeL a))))
    + pkt.c_star * nr * (nr - 1) *
        (∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH,
          P (canonCfg2 n (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂))))
    + nr * (∑ a₁ : Fin pkt.numL, ∑ a₂ : Fin pkt.numL,
        P (canonCfg1 n (.two (pkt.probeL a₁) (pkt.probeL a₂))))
    + nr * (nr - 1) * (∑ a₁ : Fin pkt.numL, ∑ a₂ : Fin pkt.numL,
        P (canonCfg2 n (.one (pkt.probeL a₁)) (.one (pkt.probeL a₂))))
    + (nr * (nr - 1) / 2) *
        (∑ a : Fin pkt.numL, ∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH,
          (P (canonCfg2 n (.two (pkt.probeL a) (pkt.probeH b₁)) (.one (pkt.probeH b₂))) +
           P (canonCfg2 n (.one (pkt.probeH b₁)) (.two (pkt.probeL a) (pkt.probeH b₂))) +
           P (canonCfg2 n (.two (pkt.probeH b₁) (pkt.probeL a)) (.one (pkt.probeH b₂))) +
           P (canonCfg2 n (.one (pkt.probeH b₁)) (.two (pkt.probeH b₂) (pkt.probeL a)))))
    + nr * (nr - 1) * (nr - 2) *
        (∑ a : Fin pkt.numL, ∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH,
          P (canonCfg3 n (.one (pkt.probeL a)) (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂))))
    + (nr * (nr - 1) / 4) *
        (∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH, ∑ b₃ : Fin pkt.numH, ∑ b₄ : Fin pkt.numH,
          (P (canonCfg2 n (.two (pkt.probeH b₁) (pkt.probeH b₃)) (.two (pkt.probeH b₂) (pkt.probeH b₄))) +
           P (canonCfg2 n (.two (pkt.probeH b₁) (pkt.probeH b₄)) (.two (pkt.probeH b₂) (pkt.probeH b₃)))))
    + (nr * (nr - 1) * (nr - 2) / 4) *
        (∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH, ∑ b₃ : Fin pkt.numH, ∑ b₄ : Fin pkt.numH,
          (P (canonCfg3 n (.two (pkt.probeH b₁) (pkt.probeH b₃)) (.one (pkt.probeH b₂)) (.one (pkt.probeH b₄))) +
           P (canonCfg3 n (.one (pkt.probeH b₁)) (.two (pkt.probeH b₂) (pkt.probeH b₃)) (.one (pkt.probeH b₄))) +
           P (canonCfg3 n (.two (pkt.probeH b₁) (pkt.probeH b₄)) (.one (pkt.probeH b₂)) (.one (pkt.probeH b₃))) +
           P (canonCfg3 n (.one (pkt.probeH b₁)) (.two (pkt.probeH b₂) (pkt.probeH b₄)) (.one (pkt.probeH b₃)))))
    + (nr * (nr - 1) * (nr - 2) * (nr - 3) / 4) *
        (∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH, ∑ b₃ : Fin pkt.numH, ∑ b₄ : Fin pkt.numH,
          P (canonCfg4 n (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂))
            (.one (pkt.probeH b₃)) (.one (pkt.probeH b₄))))

theorem probeLinearPairing_eq_canonical {n : ℕ} (hn : 2 ≤ n) (pkt : ProbePacket)
    {Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hperm : ∀ (cfg : Fin n → SiteInsertion) (σ : Equiv.Perm (Fin n)),
      multiSitePairing n (cfg ∘ σ) Φ = multiSitePairing n cfg Φ) :
    probeLinearPairing n pkt Φ = canonicalLinearPairing n pkt Φ := by
  have hn1 : 1 ≤ n := by omega
  unfold probeLinearPairing canonicalLinearPairing
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
  have hc : probeTermWeight n pkt (Sum.inl default) *
      multiSitePairing n (fun l => optToInsertion (probeTermAssign n pkt (Sum.inl default) l)) Φ =
      pkt.c_star * multiSitePairing n (canonCfg0 n) Φ := rfl
  have hL : (∑ x : Fin n × Fin pkt.numL,
      probeTermWeight n pkt (Sum.inr (Sum.inl x)) *
        multiSitePairing n (fun l => optToInsertion (probeTermAssign n pkt (Sum.inr (Sum.inl x)) l)) Φ) =
      (n : ℝ) * ∑ a : Fin pkt.numL, multiSitePairing n (canonCfg1 n (.one (pkt.probeL a))) Φ := by
    rw [Fintype.sum_prod_type]
    have hper : ∀ (i : Fin n) (a : Fin pkt.numL),
        probeTermWeight n pkt (Sum.inr (Sum.inl (i, a))) *
          multiSitePairing n (fun l => optToInsertion (probeTermAssign n pkt (Sum.inr (Sum.inl (i, a))) l)) Φ =
        multiSitePairing n (canonCfg1 n (.one (pkt.probeL a))) Φ := by
      intro i a
      dsimp [probeTermWeight, probeTermAssign]
      rw [one_mul]
      have hcfg : (fun l : Fin n => optToInsertion (if l = i then some (pkt.probeL a) else none)) =
          fun l => if l = i then .one (pkt.probeL a) else .none := by
        ext l; by_cases h : l = i <;> simp [h, optToInsertion]
      rw [hcfg, pairing_eq_canonCfg1 hn1 hperm i]
    simp_rw [hper, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hH : (∑ x : {p : Fin n × Fin n // p.1 ≠ p.2} × Fin pkt.numH × Fin pkt.numH,
      probeTermWeight n pkt (Sum.inr (Sum.inr x)) *
        multiSitePairing n (fun l => optToInsertion (probeTermAssign n pkt (Sum.inr (Sum.inr x)) l)) Φ) =
      ((n : ℝ) * ((n : ℝ) - 1) / 2) *
        (∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH,
          multiSitePairing n (canonCfg2 n (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂))) Φ) := by
    rw [Fintype.sum_prod_type]
    have hper : ∀ q : {p : Fin n × Fin n // p.1 ≠ p.2},
        (∑ b : Fin pkt.numH × Fin pkt.numH,
          probeTermWeight n pkt (Sum.inr (Sum.inr (q, b))) *
            multiSitePairing n (fun l => optToInsertion (probeTermAssign n pkt (Sum.inr (Sum.inr (q, b))) l)) Φ) =
        (1 / 2 : ℝ) *
          (∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH,
            multiSitePairing n (canonCfg2 n (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂))) Φ) := by
      rintro ⟨⟨i, j⟩, hij⟩
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b₁ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b₂ _ => ?_)
      dsimp [probeTermWeight, probeTermAssign]
      congr 1
      have hcfg : (fun l : Fin n => optToInsertion
          (if l = i then some (pkt.probeH b₁) else if l = j then some (pkt.probeH b₂) else none)) =
          fun l => if l = i then .one (pkt.probeH b₁) else if l = j then .one (pkt.probeH b₂) else .none := by
        ext l
        by_cases h1 : l = i
        · rw [ite_eq_left h1, ite_eq_left h1]; rfl
        · rw [ite_eq_right h1, ite_eq_right h1]
          by_cases h2 : l = j
          · rw [ite_eq_left h2, ite_eq_left h2]; rfl
          · rw [ite_eq_right h2, ite_eq_right h2]; rfl
      rw [hcfg, pairing_eq_canonCfg2 hn hperm hij]
    rw [sum_ne_pairs_eq_erase]
    have herase_card : ∀ i₁ : Fin n, (((Finset.univ.erase i₁).card : ℕ) : ℝ) = (n : ℝ) - 1 := by
      intro i₁
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hn1, Nat.cast_one]
    have hinner : ∀ i₁ : Fin n,
        (∑ i₂ ∈ Finset.univ.erase i₁,
          if h : i₁ ≠ i₂ then
            ∑ b : Fin pkt.numH × Fin pkt.numH,
              probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), h⟩, b))) *
                multiSitePairing n
                  (fun l => optToInsertion (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), h⟩, b))) l)) Φ
          else 0) =
        ((n : ℝ) - 1) * ((1 / 2 : ℝ) *
          (∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH,
            multiSitePairing n (canonCfg2 n (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂))) Φ)) := by
      intro i₁
      have hcongr : ∀ i₂ ∈ Finset.univ.erase i₁,
          (if h : i₁ ≠ i₂ then
            ∑ b : Fin pkt.numH × Fin pkt.numH,
              probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), h⟩, b))) *
                multiSitePairing n
                  (fun l => optToInsertion (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), h⟩, b))) l)) Φ
          else 0) =
          (1 / 2 : ℝ) *
            (∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH,
              multiSitePairing n (canonCfg2 n (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂))) Φ) := by
        intro i₂ hi₂
        have hne : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂).1.symm
        rw [dite_eq_left hne, hper ⟨(i₁, i₂), hne⟩]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, herase_card i₁]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hc, hL, hH]; ring

set_option maxHeartbeats 600000 in
/-- **Exact Canonical `0..4`-Site Orbit Reduction for `probeQuadPairing`**:
For `4 ≤ n` and any coordinate-permutation-invariant `Φ`, `probeQuadPairing n pkt Φ` collapses
identically to `canonicalQuadPairing n pkt Φ`. -/
theorem probeQuadPairing_eq_canonical {n : ℕ} (hn : 4 ≤ n) (pkt : ProbePacket)
    {Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hperm : ∀ (cfg : Fin n → SiteInsertion) (σ : Equiv.Perm (Fin n)),
      multiSitePairing n (cfg ∘ σ) Φ = multiSitePairing n cfg Φ) :
    probeQuadPairing n pkt Φ = canonicalQuadPairing n pkt Φ := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  let P := fun cfg => multiSitePairing n cfg Φ
  have her1 : ∀ i₁ : Fin n, (((Finset.univ.erase i₁).card : ℕ) : ℝ) = (n : ℝ) - 1 := by
    intro i₁
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hn1, Nat.cast_one]
  have her2 : ∀ {i₁ i₂ : Fin n}, i₂ ∈ Finset.univ.erase i₁ →
      ((((Finset.univ.erase i₁).erase i₂).card : ℕ) : ℝ) = (n : ℝ) - 2 := by
    intro i₁ i₂ hi₂
    rw [Finset.card_erase_of_mem hi₂, Finset.card_erase_of_mem (Finset.mem_univ i₁),
      Finset.card_univ, Fintype.card_fin]
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub, Nat.cast_sub hn2]; norm_num
  have her3 : ∀ {i₁ i₂ i₃ : Fin n}, i₂ ∈ Finset.univ.erase i₁ →
      i₃ ∈ (Finset.univ.erase i₁).erase i₂ →
      (((((Finset.univ.erase i₁).erase i₂).erase i₃).card : ℕ) : ℝ) = (n : ℝ) - 3 := by
    intro i₁ i₂ i₃ hi₂ hi₃
    rw [Finset.card_erase_of_mem hi₃, Finset.card_erase_of_mem hi₂,
      Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin]
    have hsub : n - 1 - 1 - 1 = n - 3 := by omega
    rw [hsub, Nat.cast_sub hn3]; norm_num
  -- Split outer sum over `idx₁` into `c`, `L`, `H`
  unfold probeQuadPairing
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
  -- Row 1: `idx₁ = Sum.inl default` gives `pkt.c_star * canonicalLinearPairing`
  have hrow_c :
      (∑ idx₂ : ProbeTermIdx n pkt,
        (probeTermWeight n pkt (Sum.inl default) * probeTermWeight n pkt idx₂) *
          P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inl default) l)
            (probeTermAssign n pkt idx₂ l))) =
      pkt.c_star * canonicalLinearPairing n pkt Φ := by
    rw [← probeLinearPairing_eq_canonical hn2 pkt hperm]
    unfold probeLinearPairing
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun idx₂ _ => ?_)
    have hm : ∀ o, mergeOptionProbe none o = optToInsertion o := by intro o; cases o <;> rfl
    dsimp [probeTermWeight, probeTermAssign, P]
    simp_rw [hm]; ring
  -- Row 2: `idx₁ = Sum.inr (Sum.inl (i, a₁))`
  have hrow_L :
      (∑ x₁ : Fin n × Fin pkt.numL, ∑ idx₂ : ProbeTermIdx n pkt,
        (probeTermWeight n pkt (Sum.inr (Sum.inl x₁)) * probeTermWeight n pkt idx₂) *
          P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inl x₁)) l)
            (probeTermAssign n pkt idx₂ l))) =
      pkt.c_star * (n : ℝ) * (∑ a : Fin pkt.numL, P (canonCfg1 n (.one (pkt.probeL a))))
        + (n : ℝ) * (∑ a₁ : Fin pkt.numL, ∑ a₂ : Fin pkt.numL,
            P (canonCfg1 n (.two (pkt.probeL a₁) (pkt.probeL a₂))))
        + (n : ℝ) * ((n : ℝ) - 1) * (∑ a₁ : Fin pkt.numL, ∑ a₂ : Fin pkt.numL,
            P (canonCfg2 n (.one (pkt.probeL a₁)) (.one (pkt.probeL a₂))))
        + ((n : ℝ) * ((n : ℝ) - 1) / 2) *
            (∑ a : Fin pkt.numL, ∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH,
              (P (canonCfg2 n (.two (pkt.probeL a) (pkt.probeH b₁)) (.one (pkt.probeH b₂))) +
               P (canonCfg2 n (.one (pkt.probeH b₁)) (.two (pkt.probeL a) (pkt.probeH b₂))) +
               ((n : ℝ) - 2) * P (canonCfg3 n (.one (pkt.probeL a))
                 (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂))))) := by
    simp_rw [Fintype.sum_sum_type, Fintype.sum_unique, Finset.sum_add_distrib]
    -- Block (L, c)
    have hLc : (∑ x₁ : Fin n × Fin pkt.numL,
        (probeTermWeight n pkt (Sum.inr (Sum.inl x₁)) * probeTermWeight n pkt (Sum.inl default)) *
          P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inl x₁)) l)
            (probeTermAssign n pkt (Sum.inl default) l))) =
        pkt.c_star * (n : ℝ) * ∑ a : Fin pkt.numL, P (canonCfg1 n (.one (pkt.probeL a))) := by
      rw [Fintype.sum_prod_type]
      have hper : ∀ (i : Fin n) (a : Fin pkt.numL),
          (probeTermWeight n pkt (Sum.inr (Sum.inl (i, a))) * probeTermWeight n pkt (Sum.inl default)) *
            P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inl (i, a))) l)
              (probeTermAssign n pkt (Sum.inl default) l)) =
          pkt.c_star * P (canonCfg1 n (.one (pkt.probeL a))) := by
        intro i a
        dsimp [probeTermWeight, probeTermAssign, P]
        rw [one_mul]
        congr 1
        have hcfg : (fun l : Fin n => mergeOptionProbe (if l = i then some (pkt.probeL a) else none) none) =
            fun l => if l = i then .one (pkt.probeL a) else .none := by
          ext l; by_cases h : l = i <;> simp [h, mergeOptionProbe]
        rw [hcfg, pairing_eq_canonCfg1 hn1 hperm i]
      simp_rw [hper, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    -- Block (L, L)
    have hLL : (∑ x₁ : Fin n × Fin pkt.numL, ∑ x₂ : Fin n × Fin pkt.numL,
        (probeTermWeight n pkt (Sum.inr (Sum.inl x₁)) * probeTermWeight n pkt (Sum.inr (Sum.inl x₂))) *
          P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inl x₁)) l)
            (probeTermAssign n pkt (Sum.inr (Sum.inl x₂)) l))) =
        (n : ℝ) * (∑ a₁ : Fin pkt.numL, ∑ a₂ : Fin pkt.numL,
            P (canonCfg1 n (.two (pkt.probeL a₁) (pkt.probeL a₂)))) +
        (n : ℝ) * ((n : ℝ) - 1) * (∑ a₁ : Fin pkt.numL, ∑ a₂ : Fin pkt.numL,
            P (canonCfg2 n (.one (pkt.probeL a₁)) (.one (pkt.probeL a₂)))) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hper_i : ∀ i : Fin n,
          (∑ a₁ : Fin pkt.numL, ∑ j : Fin n, ∑ a₂ : Fin pkt.numL,
            (probeTermWeight n pkt (Sum.inr (Sum.inl (i, a₁))) *
              probeTermWeight n pkt (Sum.inr (Sum.inl (j, a₂)))) *
            P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inl (i, a₁))) l)
              (probeTermAssign n pkt (Sum.inr (Sum.inl (j, a₂))) l))) =
          (∑ a₁ : Fin pkt.numL, ∑ a₂ : Fin pkt.numL,
            P (canonCfg1 n (.two (pkt.probeL a₁) (pkt.probeL a₂)))) +
          ((n : ℝ) - 1) * (∑ a₁ : Fin pkt.numL, ∑ a₂ : Fin pkt.numL,
            P (canonCfg2 n (.one (pkt.probeL a₁)) (.one (pkt.probeL a₂)))) := by
        intro i
        have hper_a1 : ∀ a₁ : Fin pkt.numL,
            (∑ j : Fin n, ∑ a₂ : Fin pkt.numL,
              (probeTermWeight n pkt (Sum.inr (Sum.inl (i, a₁))) *
                probeTermWeight n pkt (Sum.inr (Sum.inl (j, a₂)))) *
              P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inl (i, a₁))) l)
                (probeTermAssign n pkt (Sum.inr (Sum.inl (j, a₂))) l))) =
            (∑ a₂ : Fin pkt.numL, P (canonCfg1 n (.two (pkt.probeL a₁) (pkt.probeL a₂)))) +
            ((n : ℝ) - 1) * (∑ a₂ : Fin pkt.numL,
              P (canonCfg2 n (.one (pkt.probeL a₁)) (.one (pkt.probeL a₂)))) := by
          intro a₁
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          congr 1
          · refine Finset.sum_congr rfl (fun a₂ _ => ?_)
            dsimp [probeTermWeight, probeTermAssign, P]; rw [one_mul, one_mul]
            have hcfg : (fun l : Fin n => mergeOptionProbe
                (if l = i then some (pkt.probeL a₁) else none)
                (if l = i then some (pkt.probeL a₂) else none)) =
                fun l => if l = i then .two (pkt.probeL a₁) (pkt.probeL a₂) else .none := by
              ext l; by_cases h : l = i <;> simp [h, mergeOptionProbe]
            rw [hcfg, pairing_eq_canonCfg1 hn1 hperm i]
          · have hneq : ∀ j ∈ Finset.univ.erase i,
                (∑ a₂ : Fin pkt.numL,
                  (probeTermWeight n pkt (Sum.inr (Sum.inl (i, a₁))) *
                    probeTermWeight n pkt (Sum.inr (Sum.inl (j, a₂)))) *
                  P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inl (i, a₁))) l)
                    (probeTermAssign n pkt (Sum.inr (Sum.inl (j, a₂))) l))) =
                ∑ a₂ : Fin pkt.numL, P (canonCfg2 n (.one (pkt.probeL a₁)) (.one (pkt.probeL a₂))) := by
              intro j hj
              have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
              refine Finset.sum_congr rfl (fun a₂ _ => ?_)
              dsimp [probeTermWeight, probeTermAssign, P]; rw [one_mul, one_mul]
              have hcfg : (fun l : Fin n => mergeOptionProbe
                  (if l = i then some (pkt.probeL a₁) else none)
                  (if l = j then some (pkt.probeL a₂) else none)) =
                  fun l => if l = i then .one (pkt.probeL a₁)
                    else if l = j then .one (pkt.probeL a₂) else .none := by
                ext l
                by_cases h1 : l = i
                · subst h1; simp [hij, mergeOptionProbe]
                · rw [ite_eq_right h1, ite_eq_right h1]
                  by_cases h2 : l = j
                  · rw [ite_eq_left h2, ite_eq_left h2]; rfl
                  · rw [ite_eq_right h2, ite_eq_right h2]; rfl
              rw [hcfg, pairing_eq_canonCfg2 hn2 hperm hij]
            rw [Finset.sum_congr rfl hneq, Finset.sum_const, nsmul_eq_mul, her1 i]
        simp_rw [hper_a1, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp_rw [hper_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    -- Block (L, H)
    have hLH : (∑ x₁ : Fin n × Fin pkt.numL,
        ∑ x₂ : {p : Fin n × Fin n // p.1 ≠ p.2} × Fin pkt.numH × Fin pkt.numH,
          (probeTermWeight n pkt (Sum.inr (Sum.inl x₁)) * probeTermWeight n pkt (Sum.inr (Sum.inr x₂))) *
            P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inl x₁)) l)
              (probeTermAssign n pkt (Sum.inr (Sum.inr x₂)) l))) =
        ((n : ℝ) * ((n : ℝ) - 1) / 2) *
          (∑ a : Fin pkt.numL, ∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH,
            (P (canonCfg2 n (.two (pkt.probeL a) (pkt.probeH b₁)) (.one (pkt.probeH b₂))) +
             P (canonCfg2 n (.one (pkt.probeH b₁)) (.two (pkt.probeL a) (pkt.probeH b₂))) +
             ((n : ℝ) - 2) * P (canonCfg3 n (.one (pkt.probeL a))
               (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂))))) := by
      rw [Finset.sum_comm, Fintype.sum_prod_type, sum_ne_pairs_eq_erase]
      have hper_q : ∀ (j₁ : Fin n) (j₂ : Fin n), j₂ ∈ Finset.univ.erase j₁ →
          (if h : j₁ ≠ j₂ then
            ∑ b : Fin pkt.numH × Fin pkt.numH, ∑ x₁ : Fin n × Fin pkt.numL,
              (probeTermWeight n pkt (Sum.inr (Sum.inl x₁)) *
                probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), h⟩, b)))) *
              P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inl x₁)) l)
                (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), h⟩, b))) l))
          else 0) =
          (1 / 2 : ℝ) *
            (∑ a : Fin pkt.numL, ∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH,
              (P (canonCfg2 n (.two (pkt.probeL a) (pkt.probeH b₁)) (.one (pkt.probeH b₂))) +
               P (canonCfg2 n (.one (pkt.probeH b₁)) (.two (pkt.probeL a) (pkt.probeH b₂))) +
               ((n : ℝ) - 2) * P (canonCfg3 n (.one (pkt.probeL a))
                 (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂))))) := by
        intro j₁ j₂ hj₂
        have hj12 : j₁ ≠ j₂ := (Finset.mem_erase.mp hj₂).1.symm
        rw [dite_eq_left hj12, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have hper_b : ∀ (b₁ b₂ : Fin pkt.numH),
            (∑ i : Fin n, ∑ a : Fin pkt.numL,
              (probeTermWeight n pkt (Sum.inr (Sum.inl (i, a))) *
                probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), hj12⟩, b₁, b₂)))) *
              P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inl (i, a))) l)
                (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), hj12⟩, b₁, b₂))) l))) =
            (1 / 2 : ℝ) * ∑ a : Fin pkt.numL,
              (P (canonCfg2 n (.two (pkt.probeL a) (pkt.probeH b₁)) (.one (pkt.probeH b₂))) +
               P (canonCfg2 n (.one (pkt.probeH b₁)) (.two (pkt.probeL a) (pkt.probeH b₂))) +
               ((n : ℝ) - 2) * P (canonCfg3 n (.one (pkt.probeL a))
                 (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂)))) := by
          intro b₁ b₂
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁),
            ← Finset.add_sum_erase (Finset.univ.erase j₁) _ hj₂]
          have hi1 : (probeTermWeight n pkt (Sum.inr (Sum.inl (j₁, a))) *
              probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), hj12⟩, b₁, b₂)))) *
              P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inl (j₁, a))) l)
                (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), hj12⟩, b₁, b₂))) l)) =
              (1 / 2 : ℝ) * P (canonCfg2 n (.two (pkt.probeL a) (pkt.probeH b₁)) (.one (pkt.probeH b₂))) := by
            dsimp [probeTermWeight, probeTermAssign, P]; rw [one_mul]; congr 1
            have hcfg : (fun l : Fin n => mergeOptionProbe
                (if l = j₁ then some (pkt.probeL a) else none)
                (if l = j₁ then some (pkt.probeH b₁) else if l = j₂ then some (pkt.probeH b₂) else none)) =
                fun l => if l = j₁ then .two (pkt.probeL a) (pkt.probeH b₁)
                  else if l = j₂ then .one (pkt.probeH b₂) else .none := by
              ext l
              by_cases h1 : l = j₁
              · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1]; rfl
              · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h1]
                by_cases h2 : l = j₂
                · rw [ite_eq_left h2, ite_eq_left h2]; rfl
                · rw [ite_eq_right h2, ite_eq_right h2]; rfl
            rw [hcfg, pairing_eq_canonCfg2 hn2 hperm hj12]
          have hi2 : (probeTermWeight n pkt (Sum.inr (Sum.inl (j₂, a))) *
              probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), hj12⟩, b₁, b₂)))) *
              P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inl (j₂, a))) l)
                (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), hj12⟩, b₁, b₂))) l)) =
              (1 / 2 : ℝ) * P (canonCfg2 n (.one (pkt.probeH b₁)) (.two (pkt.probeL a) (pkt.probeH b₂))) := by
            dsimp [probeTermWeight, probeTermAssign, P]; rw [one_mul]; congr 1
            have hcfg : (fun l : Fin n => mergeOptionProbe
                (if l = j₂ then some (pkt.probeL a) else none)
                (if l = j₁ then some (pkt.probeH b₁) else if l = j₂ then some (pkt.probeH b₂) else none)) =
                fun l => if l = j₁ then .one (pkt.probeH b₁)
                  else if l = j₂ then .two (pkt.probeL a) (pkt.probeH b₂) else .none := by
              ext l
              by_cases h1 : l = j₁
              · subst h1; simp [hj12, mergeOptionProbe]
              · rw [ite_eq_right h1, ite_eq_right h1]
                by_cases h2 : l = j₂
                · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_left h2]; rfl
                · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h2]; rfl
            rw [hcfg, pairing_eq_canonCfg2 hn2 hperm hj12]
          have hi3 : (∑ i ∈ (Finset.univ.erase j₁).erase j₂,
              (probeTermWeight n pkt (Sum.inr (Sum.inl (i, a))) *
                probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), hj12⟩, b₁, b₂)))) *
              P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inl (i, a))) l)
                (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), hj12⟩, b₁, b₂))) l))) =
              (1 / 2 : ℝ) * ((n : ℝ) - 2) * P (canonCfg3 n (.one (pkt.probeL a))
                (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂))) := by
            have hper3 : ∀ i ∈ (Finset.univ.erase j₁).erase j₂,
                (probeTermWeight n pkt (Sum.inr (Sum.inl (i, a))) *
                  probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), hj12⟩, b₁, b₂)))) *
                P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inl (i, a))) l)
                  (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), hj12⟩, b₁, b₂))) l)) =
                (1 / 2 : ℝ) * P (canonCfg3 n (.one (pkt.probeL a))
                  (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂))) := by
              intro i hi
              have hij2 : i ≠ j₂ := (Finset.mem_erase.mp hi).1
              have hij1 : i ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              dsimp [probeTermWeight, probeTermAssign, P]; rw [one_mul]; congr 1
              have hcfg : (fun l : Fin n => mergeOptionProbe
                  (if l = i then some (pkt.probeL a) else none)
                  (if l = j₁ then some (pkt.probeH b₁) else if l = j₂ then some (pkt.probeH b₂) else none)) =
                  fun l => if l = i then .one (pkt.probeL a)
                    else if l = j₁ then .one (pkt.probeH b₁)
                    else if l = j₂ then .one (pkt.probeH b₂) else .none := by
                ext l
                by_cases h0 : l = i
                · subst h0; simp [hij1, hij2, mergeOptionProbe]
                · rw [ite_eq_right h0, ite_eq_right h0]
                  by_cases h1 : l = j₁
                  · rw [ite_eq_left h1, ite_eq_left h1]; rfl
                  · rw [ite_eq_right h1, ite_eq_right h1]
                    by_cases h2 : l = j₂
                    · rw [ite_eq_left h2, ite_eq_left h2]; rfl
                    · rw [ite_eq_right h2, ite_eq_right h2]; rfl
              rw [hcfg, pairing_eq_canonCfg3 hn3 hperm hij1 hij2 hj12]
            rw [Finset.sum_congr rfl hper3, Finset.sum_const, nsmul_eq_mul, her2 hj₂]; ring
          rw [hi1, hi2, hi3]; ring
        simp_rw [hper_b, ← Finset.mul_sum]
        congr 1
        refine (Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)).trans ?_
        exact Finset.sum_comm
      have hinner : ∀ j₁ : Fin n,
          (∑ j₂ ∈ Finset.univ.erase j₁,
            if h : j₁ ≠ j₂ then
              ∑ b : Fin pkt.numH × Fin pkt.numH, ∑ x₁ : Fin n × Fin pkt.numL,
                (probeTermWeight n pkt (Sum.inr (Sum.inl x₁)) *
                  probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), h⟩, b)))) *
                P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inl x₁)) l)
                  (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), h⟩, b))) l))
            else 0) =
          ((n : ℝ) - 1) * ((1 / 2 : ℝ) *
            (∑ a : Fin pkt.numL, ∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH,
              (P (canonCfg2 n (.two (pkt.probeL a) (pkt.probeH b₁)) (.one (pkt.probeH b₂))) +
               P (canonCfg2 n (.one (pkt.probeH b₁)) (.two (pkt.probeL a) (pkt.probeH b₂))) +
               ((n : ℝ) - 2) * P (canonCfg3 n (.one (pkt.probeL a))
                 (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂)))))) := by
        intro j₁
        rw [Finset.sum_congr rfl (fun j₂ hj₂ => hper_q j₁ j₂ hj₂), Finset.sum_const, nsmul_eq_mul, her1 j₁]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hLc, hLL, hLH]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  -- Row 3: `idx₁ = Sum.inr (Sum.inr x₁)`
  have hrow_H :
      (∑ x₁ : {p : Fin n × Fin n // p.1 ≠ p.2} × Fin pkt.numH × Fin pkt.numH,
        ∑ idx₂ : ProbeTermIdx n pkt,
          (probeTermWeight n pkt (Sum.inr (Sum.inr x₁)) * probeTermWeight n pkt idx₂) *
            P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr x₁)) l)
              (probeTermAssign n pkt idx₂ l))) =
      pkt.c_star * ((n : ℝ) * ((n : ℝ) - 1) / 2) *
          (∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH,
            P (canonCfg2 n (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂))))
        + ((n : ℝ) * ((n : ℝ) - 1) / 2) *
            (∑ a : Fin pkt.numL, ∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH,
              (P (canonCfg2 n (.two (pkt.probeH b₁) (pkt.probeL a)) (.one (pkt.probeH b₂))) +
               P (canonCfg2 n (.one (pkt.probeH b₁)) (.two (pkt.probeH b₂) (pkt.probeL a))) +
               ((n : ℝ) - 2) * P (canonCfg3 n (.one (pkt.probeL a))
                 (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂)))))
        + ((n : ℝ) * ((n : ℝ) - 1) / 4) *
            (∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH, ∑ b₃ : Fin pkt.numH, ∑ b₄ : Fin pkt.numH,
              (P (canonCfg2 n (.two (pkt.probeH b₁) (pkt.probeH b₃)) (.two (pkt.probeH b₂) (pkt.probeH b₄))) +
               P (canonCfg2 n (.two (pkt.probeH b₁) (pkt.probeH b₄)) (.two (pkt.probeH b₂) (pkt.probeH b₃)))))
        + ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 4) *
            (∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH, ∑ b₃ : Fin pkt.numH, ∑ b₄ : Fin pkt.numH,
              (P (canonCfg3 n (.two (pkt.probeH b₁) (pkt.probeH b₃)) (.one (pkt.probeH b₂)) (.one (pkt.probeH b₄))) +
               P (canonCfg3 n (.one (pkt.probeH b₁)) (.two (pkt.probeH b₂) (pkt.probeH b₃)) (.one (pkt.probeH b₄))) +
               P (canonCfg3 n (.two (pkt.probeH b₁) (pkt.probeH b₄)) (.one (pkt.probeH b₂)) (.one (pkt.probeH b₃))) +
               P (canonCfg3 n (.one (pkt.probeH b₁)) (.two (pkt.probeH b₂) (pkt.probeH b₄)) (.one (pkt.probeH b₃)))))
        + ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / 4) *
            (∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH, ∑ b₃ : Fin pkt.numH, ∑ b₄ : Fin pkt.numH,
              P (canonCfg4 n (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂))
                (.one (pkt.probeH b₃)) (.one (pkt.probeH b₄)))) := by
    simp_rw [Fintype.sum_sum_type, Fintype.sum_unique, Finset.sum_add_distrib]
    -- Block (H, c)
    have hHc : (∑ x₁ : {p : Fin n × Fin n // p.1 ≠ p.2} × Fin pkt.numH × Fin pkt.numH,
        (probeTermWeight n pkt (Sum.inr (Sum.inr x₁)) * probeTermWeight n pkt (Sum.inl default)) *
          P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr x₁)) l)
            (probeTermAssign n pkt (Sum.inl default) l))) =
        pkt.c_star * ((n : ℝ) * ((n : ℝ) - 1) / 2) *
          (∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH,
            P (canonCfg2 n (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂)))) := by
      rw [Fintype.sum_prod_type, sum_ne_pairs_eq_erase]
      have hper : ∀ (i₁ i₂ : Fin n), i₂ ∈ Finset.univ.erase i₁ →
          (if h : i₁ ≠ i₂ then
            ∑ b : Fin pkt.numH × Fin pkt.numH,
              (probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), h⟩, b))) *
                probeTermWeight n pkt (Sum.inl default)) *
              P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), h⟩, b))) l)
                (probeTermAssign n pkt (Sum.inl default) l))
          else 0) =
          (1 / 2 : ℝ) * pkt.c_star *
            (∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH,
              P (canonCfg2 n (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂)))) := by
        intro i₁ i₂ hi₂
        have h12 : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂).1.symm
        rw [dite_eq_left h12, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b₁ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b₂ _ => ?_)
        dsimp [probeTermWeight, probeTermAssign, P]
        congr 1
        have hcfg : (fun l : Fin n => mergeOptionProbe
            (if l = i₁ then some (pkt.probeH b₁) else if l = i₂ then some (pkt.probeH b₂) else none) none) =
            fun l => if l = i₁ then .one (pkt.probeH b₁) else if l = i₂ then .one (pkt.probeH b₂) else .none := by
          ext l
          by_cases c1 : l = i₁
          · rw [ite_eq_left c1, ite_eq_left c1]; rfl
          · rw [ite_eq_right c1, ite_eq_right c1]
            by_cases c2 : l = i₂
            · rw [ite_eq_left c2, ite_eq_left c2]; rfl
            · rw [ite_eq_right c2, ite_eq_right c2]; rfl
        rw [hcfg, pairing_eq_canonCfg2 hn2 hperm h12]
      have hinner : ∀ i₁ : Fin n,
          (∑ i₂ ∈ Finset.univ.erase i₁,
            if h : i₁ ≠ i₂ then
              ∑ b : Fin pkt.numH × Fin pkt.numH,
                (probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), h⟩, b))) *
                  probeTermWeight n pkt (Sum.inl default)) *
                P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), h⟩, b))) l)
                  (probeTermAssign n pkt (Sum.inl default) l))
            else 0) =
          ((n : ℝ) - 1) * ((1 / 2 : ℝ) * pkt.c_star *
            (∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH,
              P (canonCfg2 n (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂))))) := by
        intro i₁
        rw [Finset.sum_congr rfl (fun i₂ hi₂ => hper i₁ i₂ hi₂), Finset.sum_const, nsmul_eq_mul, her1 i₁]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    -- Block (H, L)
    have hHL : (∑ x₁ : {p : Fin n × Fin n // p.1 ≠ p.2} × Fin pkt.numH × Fin pkt.numH,
        ∑ x₂ : Fin n × Fin pkt.numL,
          (probeTermWeight n pkt (Sum.inr (Sum.inr x₁)) * probeTermWeight n pkt (Sum.inr (Sum.inl x₂))) *
            P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr x₁)) l)
              (probeTermAssign n pkt (Sum.inr (Sum.inl x₂)) l))) =
        ((n : ℝ) * ((n : ℝ) - 1) / 2) *
          (∑ a : Fin pkt.numL, ∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH,
            (P (canonCfg2 n (.two (pkt.probeH b₁) (pkt.probeL a)) (.one (pkt.probeH b₂))) +
             P (canonCfg2 n (.one (pkt.probeH b₁)) (.two (pkt.probeH b₂) (pkt.probeL a))) +
             ((n : ℝ) - 2) * P (canonCfg3 n (.one (pkt.probeL a))
               (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂))))) := by
      rw [Fintype.sum_prod_type, sum_ne_pairs_eq_erase]
      have hper_q : ∀ (j₁ j₂ : Fin n), j₂ ∈ Finset.univ.erase j₁ →
          (if h : j₁ ≠ j₂ then
            ∑ b : Fin pkt.numH × Fin pkt.numH, ∑ x₂ : Fin n × Fin pkt.numL,
              (probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), h⟩, b))) *
                probeTermWeight n pkt (Sum.inr (Sum.inl x₂))) *
              P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), h⟩, b))) l)
                (probeTermAssign n pkt (Sum.inr (Sum.inl x₂)) l))
          else 0) =
          (1 / 2 : ℝ) *
            (∑ a : Fin pkt.numL, ∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH,
              (P (canonCfg2 n (.two (pkt.probeH b₁) (pkt.probeL a)) (.one (pkt.probeH b₂))) +
               P (canonCfg2 n (.one (pkt.probeH b₁)) (.two (pkt.probeH b₂) (pkt.probeL a))) +
               ((n : ℝ) - 2) * P (canonCfg3 n (.one (pkt.probeL a))
                 (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂))))) := by
        intro j₁ j₂ hj₂
        have hj12 : j₁ ≠ j₂ := (Finset.mem_erase.mp hj₂).1.symm
        rw [dite_eq_left hj12, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have hper_b : ∀ (b₁ b₂ : Fin pkt.numH),
            (∑ i : Fin n, ∑ a : Fin pkt.numL,
              (probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), hj12⟩, b₁, b₂))) *
                probeTermWeight n pkt (Sum.inr (Sum.inl (i, a)))) *
              P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), hj12⟩, b₁, b₂))) l)
                (probeTermAssign n pkt (Sum.inr (Sum.inl (i, a))) l))) =
            (1 / 2 : ℝ) * ∑ a : Fin pkt.numL,
              (P (canonCfg2 n (.two (pkt.probeH b₁) (pkt.probeL a)) (.one (pkt.probeH b₂))) +
               P (canonCfg2 n (.one (pkt.probeH b₁)) (.two (pkt.probeH b₂) (pkt.probeL a))) +
               ((n : ℝ) - 2) * P (canonCfg3 n (.one (pkt.probeL a))
                 (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂)))) := by
          intro b₁ b₂
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁),
            ← Finset.add_sum_erase (Finset.univ.erase j₁) _ hj₂]
          have hi1 : (probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), hj12⟩, b₁, b₂))) *
              probeTermWeight n pkt (Sum.inr (Sum.inl (j₁, a)))) *
              P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), hj12⟩, b₁, b₂))) l)
                (probeTermAssign n pkt (Sum.inr (Sum.inl (j₁, a))) l)) =
              (1 / 2 : ℝ) * P (canonCfg2 n (.two (pkt.probeH b₁) (pkt.probeL a)) (.one (pkt.probeH b₂))) := by
            dsimp [probeTermWeight, probeTermAssign, P]; rw [mul_one]; congr 1
            have hcfg : (fun l : Fin n => mergeOptionProbe
                (if l = j₁ then some (pkt.probeH b₁) else if l = j₂ then some (pkt.probeH b₂) else none)
                (if l = j₁ then some (pkt.probeL a) else none)) =
                fun l => if l = j₁ then .two (pkt.probeH b₁) (pkt.probeL a)
                  else if l = j₂ then .one (pkt.probeH b₂) else .none := by
              ext l
              by_cases h1 : l = j₁
              · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1]; rfl
              · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h1]
                by_cases h2 : l = j₂
                · rw [ite_eq_left h2, ite_eq_left h2]; rfl
                · rw [ite_eq_right h2, ite_eq_right h2]; rfl
            rw [hcfg, pairing_eq_canonCfg2 hn2 hperm hj12]
          have hi2 : (probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), hj12⟩, b₁, b₂))) *
              probeTermWeight n pkt (Sum.inr (Sum.inl (j₂, a)))) *
              P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), hj12⟩, b₁, b₂))) l)
                (probeTermAssign n pkt (Sum.inr (Sum.inl (j₂, a))) l)) =
              (1 / 2 : ℝ) * P (canonCfg2 n (.one (pkt.probeH b₁)) (.two (pkt.probeH b₂) (pkt.probeL a))) := by
            dsimp [probeTermWeight, probeTermAssign, P]; rw [mul_one]; congr 1
            have hcfg : (fun l : Fin n => mergeOptionProbe
                (if l = j₁ then some (pkt.probeH b₁) else if l = j₂ then some (pkt.probeH b₂) else none)
                (if l = j₂ then some (pkt.probeL a) else none)) =
                fun l => if l = j₁ then .one (pkt.probeH b₁)
                  else if l = j₂ then .two (pkt.probeH b₂) (pkt.probeL a) else .none := by
              ext l
              by_cases h1 : l = j₁
              · subst h1; simp [hj12, mergeOptionProbe]
              · rw [ite_eq_right h1, ite_eq_right h1]
                by_cases h2 : l = j₂
                · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_left h2]; rfl
                · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h2]; rfl
            rw [hcfg, pairing_eq_canonCfg2 hn2 hperm hj12]
          have hi3 : (∑ i ∈ (Finset.univ.erase j₁).erase j₂,
              (probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), hj12⟩, b₁, b₂))) *
                probeTermWeight n pkt (Sum.inr (Sum.inl (i, a)))) *
              P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), hj12⟩, b₁, b₂))) l)
                (probeTermAssign n pkt (Sum.inr (Sum.inl (i, a))) l))) =
              (1 / 2 : ℝ) * ((n : ℝ) - 2) * P (canonCfg3 n (.one (pkt.probeL a))
                (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂))) := by
            have hper3 : ∀ i ∈ (Finset.univ.erase j₁).erase j₂,
                (probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), hj12⟩, b₁, b₂))) *
                  probeTermWeight n pkt (Sum.inr (Sum.inl (i, a)))) *
                P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), hj12⟩, b₁, b₂))) l)
                  (probeTermAssign n pkt (Sum.inr (Sum.inl (i, a))) l)) =
                (1 / 2 : ℝ) * P (canonCfg3 n (.one (pkt.probeL a))
                  (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂))) := by
              intro i hi
              have hij2 : i ≠ j₂ := (Finset.mem_erase.mp hi).1
              have hij1 : i ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              dsimp [probeTermWeight, probeTermAssign, P]; rw [mul_one]; congr 1
              have hcfg : (fun l : Fin n => mergeOptionProbe
                  (if l = j₁ then some (pkt.probeH b₁) else if l = j₂ then some (pkt.probeH b₂) else none)
                  (if l = i then some (pkt.probeL a) else none)) =
                  fun l => if l = i then .one (pkt.probeL a)
                    else if l = j₁ then .one (pkt.probeH b₁)
                    else if l = j₂ then .one (pkt.probeH b₂) else .none := by
                ext l
                by_cases h0 : l = i
                · subst h0; simp [hij1, hij2, mergeOptionProbe]
                · rw [ite_eq_right h0, ite_eq_right h0]
                  by_cases h1 : l = j₁
                  · rw [ite_eq_left h1, ite_eq_left h1]; rfl
                  · rw [ite_eq_right h1, ite_eq_right h1]
                    by_cases h2 : l = j₂
                    · rw [ite_eq_left h2, ite_eq_left h2]; rfl
                    · rw [ite_eq_right h2, ite_eq_right h2]; rfl
              rw [hcfg, pairing_eq_canonCfg3 hn3 hperm hij1 hij2 hj12]
            rw [Finset.sum_congr rfl hper3, Finset.sum_const, nsmul_eq_mul, her2 hj₂]; ring
          rw [hi1, hi2, hi3]; ring
        simp_rw [hper_b, ← Finset.mul_sum]
        congr 1
        refine (Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)).trans ?_
        exact Finset.sum_comm
      have hinner : ∀ j₁ : Fin n,
          (∑ j₂ ∈ Finset.univ.erase j₁,
            if h : j₁ ≠ j₂ then
              ∑ b : Fin pkt.numH × Fin pkt.numH, ∑ x₂ : Fin n × Fin pkt.numL,
                (probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), h⟩, b))) *
                  probeTermWeight n pkt (Sum.inr (Sum.inl x₂))) *
                P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), h⟩, b))) l)
                  (probeTermAssign n pkt (Sum.inr (Sum.inl x₂)) l))
            else 0) =
          ((n : ℝ) - 1) * ((1 / 2 : ℝ) *
            (∑ a : Fin pkt.numL, ∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH,
              (P (canonCfg2 n (.two (pkt.probeH b₁) (pkt.probeL a)) (.one (pkt.probeH b₂))) +
               P (canonCfg2 n (.one (pkt.probeH b₁)) (.two (pkt.probeH b₂) (pkt.probeL a))) +
               ((n : ℝ) - 2) * P (canonCfg3 n (.one (pkt.probeL a))
                 (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂)))))) := by
        intro j₁
        rw [Finset.sum_congr rfl (fun j₂ hj₂ => hper_q j₁ j₂ hj₂), Finset.sum_const, nsmul_eq_mul, her1 j₁]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    -- Block (H, H)
    have hHH : (∑ x₁ : {p : Fin n × Fin n // p.1 ≠ p.2} × Fin pkt.numH × Fin pkt.numH,
        ∑ x₂ : {p : Fin n × Fin n // p.1 ≠ p.2} × Fin pkt.numH × Fin pkt.numH,
          (probeTermWeight n pkt (Sum.inr (Sum.inr x₁)) * probeTermWeight n pkt (Sum.inr (Sum.inr x₂))) *
            P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr x₁)) l)
              (probeTermAssign n pkt (Sum.inr (Sum.inr x₂)) l))) =
        ((n : ℝ) * ((n : ℝ) - 1) / 4) *
          (∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH, ∑ b₃ : Fin pkt.numH, ∑ b₄ : Fin pkt.numH,
            (P (canonCfg2 n (.two (pkt.probeH b₁) (pkt.probeH b₃)) (.two (pkt.probeH b₂) (pkt.probeH b₄))) +
             P (canonCfg2 n (.two (pkt.probeH b₁) (pkt.probeH b₄)) (.two (pkt.probeH b₂) (pkt.probeH b₃))) +
             ((n : ℝ) - 2) *
               (P (canonCfg3 n (.two (pkt.probeH b₁) (pkt.probeH b₃)) (.one (pkt.probeH b₂)) (.one (pkt.probeH b₄))) +
                P (canonCfg3 n (.one (pkt.probeH b₁)) (.two (pkt.probeH b₂) (pkt.probeH b₃)) (.one (pkt.probeH b₄))) +
                P (canonCfg3 n (.two (pkt.probeH b₁) (pkt.probeH b₄)) (.one (pkt.probeH b₂)) (.one (pkt.probeH b₃))) +
                P (canonCfg3 n (.one (pkt.probeH b₁)) (.two (pkt.probeH b₂) (pkt.probeH b₄)) (.one (pkt.probeH b₃)))) +
             ((n : ℝ) - 2) * ((n : ℝ) - 3) *
               P (canonCfg4 n (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂))
                 (.one (pkt.probeH b₃)) (.one (pkt.probeH b₄))))) := by
      rw [Fintype.sum_prod_type, sum_ne_pairs_eq_erase]
      have hper_i : ∀ (i₁ i₂ : Fin n), i₂ ∈ Finset.univ.erase i₁ →
          (if h : i₁ ≠ i₂ then
            ∑ b : Fin pkt.numH × Fin pkt.numH,
              ∑ x₂ : {p : Fin n × Fin n // p.1 ≠ p.2} × Fin pkt.numH × Fin pkt.numH,
                (probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), h⟩, b))) *
                  probeTermWeight n pkt (Sum.inr (Sum.inr x₂))) *
                P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), h⟩, b))) l)
                  (probeTermAssign n pkt (Sum.inr (Sum.inr x₂)) l))
          else 0) =
          (1 / 4 : ℝ) *
            (∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH, ∑ b₃ : Fin pkt.numH, ∑ b₄ : Fin pkt.numH,
              (P (canonCfg2 n (.two (pkt.probeH b₁) (pkt.probeH b₃)) (.two (pkt.probeH b₂) (pkt.probeH b₄))) +
               P (canonCfg2 n (.two (pkt.probeH b₁) (pkt.probeH b₄)) (.two (pkt.probeH b₂) (pkt.probeH b₃))) +
               ((n : ℝ) - 2) *
                 (P (canonCfg3 n (.two (pkt.probeH b₁) (pkt.probeH b₃)) (.one (pkt.probeH b₂)) (.one (pkt.probeH b₄))) +
                  P (canonCfg3 n (.one (pkt.probeH b₁)) (.two (pkt.probeH b₂) (pkt.probeH b₃)) (.one (pkt.probeH b₄))) +
                  P (canonCfg3 n (.two (pkt.probeH b₁) (pkt.probeH b₄)) (.one (pkt.probeH b₂)) (.one (pkt.probeH b₃))) +
                  P (canonCfg3 n (.one (pkt.probeH b₁)) (.two (pkt.probeH b₂) (pkt.probeH b₄)) (.one (pkt.probeH b₃)))) +
               ((n : ℝ) - 2) * ((n : ℝ) - 3) *
                 P (canonCfg4 n (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂))
                   (.one (pkt.probeH b₃)) (.one (pkt.probeH b₄))))) := by
        intro i₁ i₂ hi₂
        have hi12 : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂).1.symm
        have hi₁_mem_er₂ : i₁ ∈ Finset.univ.erase i₂ :=
          Finset.mem_erase.mpr ⟨hi12, Finset.mem_univ i₁⟩
        rw [dite_eq_left hi12, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b₁ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b₂ _ => ?_)
        rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b₃ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b₄ _ => ?_)
        rw [sum_ne_pairs_eq_erase]
        let H₁ := pkt.probeH b₁
        let H₂ := pkt.probeH b₂
        let H₃ := pkt.probeH b₃
        let H₄ := pkt.probeH b₄
        -- Case A: `j₁ = i₁`
        have hj1_eq_i1 :
            (∑ j₂ ∈ Finset.univ.erase i₁,
              if h : i₁ ≠ j₂ then
                (probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), hi12⟩, b₁, b₂))) *
                  probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(i₁, j₂), h⟩, b₃, b₄)))) *
                P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), hi12⟩, b₁, b₂))) l)
                  (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(i₁, j₂), h⟩, b₃, b₄))) l))
              else 0) =
            (1 / 4 : ℝ) *
              (P (canonCfg2 n (.two H₁ H₃) (.two H₂ H₄)) +
               ((n : ℝ) - 2) * P (canonCfg3 n (.two H₁ H₃) (.one H₂) (.one H₄))) := by
          rw [← Finset.add_sum_erase (Finset.univ.erase i₁) _ hi₂, dite_eq_left hi12]
          have hA1 :
              (probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), hi12⟩, b₁, b₂))) *
                probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), hi12⟩, b₃, b₄)))) *
              P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), hi12⟩, b₁, b₂))) l)
                (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), hi12⟩, b₃, b₄))) l)) =
              (1 / 4 : ℝ) * P (canonCfg2 n (.two H₁ H₃) (.two H₂ H₄)) := by
            dsimp [probeTermWeight, probeTermAssign, P, H₁, H₂, H₃, H₄]
            have h14 : (1 / 2 : ℝ) * (1 / 2) = 1 / 4 := by norm_num
            rw [h14]; congr 1
            have hcfg : (fun l : Fin n => mergeOptionProbe
                (if l = i₁ then some H₁ else if l = i₂ then some H₂ else none)
                (if l = i₁ then some H₃ else if l = i₂ then some H₄ else none)) =
                fun l => if l = i₁ then .two H₁ H₃ else if l = i₂ then .two H₂ H₄ else .none := by
              ext l
              by_cases c1 : l = i₁
              · subst c1; simp [mergeOptionProbe]
              · by_cases c2 : l = i₂
                · subst c2; simp [c1, mergeOptionProbe]
                · simp [c1, c2, mergeOptionProbe]
            rw [hcfg, pairing_eq_canonCfg2 hn2 hperm hi12]
          have hA2 : ∀ j₂ ∈ (Finset.univ.erase i₁).erase i₂,
              (if h : i₁ ≠ j₂ then
                (probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), hi12⟩, b₁, b₂))) *
                  probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(i₁, j₂), h⟩, b₃, b₄)))) *
                P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), hi12⟩, b₁, b₂))) l)
                  (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(i₁, j₂), h⟩, b₃, b₄))) l))
              else 0) =
              (1 / 4 : ℝ) * P (canonCfg3 n (.two H₁ H₃) (.one H₂) (.one H₄)) := by
            intro j₂ hj₂_er
            have hj2_i2 : i₂ ≠ j₂ := (Finset.mem_erase.mp hj₂_er).1.symm
            have hj2_i1 : i₁ ≠ j₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₂_er).2).1.symm
            rw [dite_eq_left hj2_i1]
            dsimp [probeTermWeight, probeTermAssign, P, H₁, H₂, H₃, H₄]
            have h14 : (1 / 2 : ℝ) * (1 / 2) = 1 / 4 := by norm_num
            rw [h14]; congr 1
            have hcfg : (fun l : Fin n => mergeOptionProbe
                (if l = i₁ then some H₁ else if l = i₂ then some H₂ else none)
                (if l = i₁ then some H₃ else if l = j₂ then some H₄ else none)) =
                fun l => if l = i₁ then .two H₁ H₃ else if l = i₂ then .one H₂
                  else if l = j₂ then .one H₄ else .none := by
              ext l
              by_cases c1 : l = i₁
              · subst c1; simp [mergeOptionProbe]
              · by_cases c2 : l = i₂
                · subst c2; simp [c1, hj2_i2, mergeOptionProbe]
                · by_cases c3 : l = j₂
                  · subst c3; simp [c1, c2, mergeOptionProbe]
                  · simp [c1, c2, c3, mergeOptionProbe]
            rw [hcfg, pairing_eq_canonCfg3 hn3 hperm hi12 hj2_i1 hj2_i2]
          rw [hA1, Finset.sum_congr rfl hA2, Finset.sum_const, nsmul_eq_mul, her2 hi₂]; ring
        -- Case B: `j₁ = i₂`
        have hj1_eq_i2 :
            (∑ j₂ ∈ Finset.univ.erase i₂,
              if h : i₂ ≠ j₂ then
                (probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), hi12⟩, b₁, b₂))) *
                  probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(i₂, j₂), h⟩, b₃, b₄)))) *
                P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), hi12⟩, b₁, b₂))) l)
                  (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(i₂, j₂), h⟩, b₃, b₄))) l))
              else 0) =
            (1 / 4 : ℝ) *
              (P (canonCfg2 n (.two H₁ H₄) (.two H₂ H₃)) +
               ((n : ℝ) - 2) * P (canonCfg3 n (.one H₁) (.two H₂ H₃) (.one H₄))) := by
          rw [← Finset.add_sum_erase (Finset.univ.erase i₂) _ hi₁_mem_er₂, dite_eq_left hi12.symm]
          have hB1 :
              (probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), hi12⟩, b₁, b₂))) *
                probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(i₂, i₁), hi12.symm⟩, b₃, b₄)))) *
              P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), hi12⟩, b₁, b₂))) l)
                (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(i₂, i₁), hi12.symm⟩, b₃, b₄))) l)) =
              (1 / 4 : ℝ) * P (canonCfg2 n (.two H₁ H₄) (.two H₂ H₃)) := by
            dsimp [probeTermWeight, probeTermAssign, P, H₁, H₂, H₃, H₄]
            have h14 : (1 / 2 : ℝ) * (1 / 2) = 1 / 4 := by norm_num
            rw [h14]; congr 1
            have hcfg : (fun l : Fin n => mergeOptionProbe
                (if l = i₁ then some H₁ else if l = i₂ then some H₂ else none)
                (if l = i₂ then some H₃ else if l = i₁ then some H₄ else none)) =
                fun l => if l = i₁ then .two H₁ H₄ else if l = i₂ then .two H₂ H₃ else .none := by
              ext l
              by_cases c1 : l = i₁
              · subst c1; simp [hi12, mergeOptionProbe]
              · by_cases c2 : l = i₂
                · subst c2; simp [c1, mergeOptionProbe]
                · simp [c1, c2, mergeOptionProbe]
            rw [hcfg, pairing_eq_canonCfg2 hn2 hperm hi12]
          have hB2 : ∀ j₂ ∈ (Finset.univ.erase i₂).erase i₁,
              (if h : i₂ ≠ j₂ then
                (probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), hi12⟩, b₁, b₂))) *
                  probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(i₂, j₂), h⟩, b₃, b₄)))) *
                P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), hi12⟩, b₁, b₂))) l)
                  (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(i₂, j₂), h⟩, b₃, b₄))) l))
              else 0) =
              (1 / 4 : ℝ) * P (canonCfg3 n (.one H₁) (.two H₂ H₃) (.one H₄)) := by
            intro j₂ hj₂_er
            have hj2_i1 : i₁ ≠ j₂ := (Finset.mem_erase.mp hj₂_er).1.symm
            have hj2_i2 : i₂ ≠ j₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₂_er).2).1.symm
            rw [dite_eq_left hj2_i2]
            dsimp [probeTermWeight, probeTermAssign, P, H₁, H₂, H₃, H₄]
            have h14 : (1 / 2 : ℝ) * (1 / 2) = 1 / 4 := by norm_num
            rw [h14]; congr 1
            have hcfg : (fun l : Fin n => mergeOptionProbe
                (if l = i₁ then some H₁ else if l = i₂ then some H₂ else none)
                (if l = i₂ then some H₃ else if l = j₂ then some H₄ else none)) =
                fun l => if l = i₁ then .one H₁ else if l = i₂ then .two H₂ H₃
                  else if l = j₂ then .one H₄ else .none := by
              ext l
              by_cases c1 : l = i₁
              · subst c1; simp [hi12, hj2_i1, mergeOptionProbe]
              · by_cases c2 : l = i₂
                · subst c2; simp [c1, mergeOptionProbe]
                · by_cases c3 : l = j₂
                  · subst c3; simp [c1, c2, mergeOptionProbe]
                  · simp [c1, c2, c3, mergeOptionProbe]
            rw [hcfg, pairing_eq_canonCfg3 hn3 hperm hi12 hj2_i1 hj2_i2]
          rw [hB1, Finset.sum_congr rfl hB2, Finset.sum_const, nsmul_eq_mul, her2 hi₁_mem_er₂]; ring
        -- Case C: `j₁ ∈ (Finset.univ.erase i₁).erase i₂`
        have hj1_other : ∀ j₁ ∈ (Finset.univ.erase i₁).erase i₂,
            (∑ j₂ ∈ Finset.univ.erase j₁,
              if h : j₁ ≠ j₂ then
                (probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), hi12⟩, b₁, b₂))) *
                  probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), h⟩, b₃, b₄)))) *
                P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), hi12⟩, b₁, b₂))) l)
                  (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), h⟩, b₃, b₄))) l))
              else 0) =
            (1 / 4 : ℝ) *
              (P (canonCfg3 n (.two H₁ H₄) (.one H₂) (.one H₃)) +
               P (canonCfg3 n (.one H₁) (.two H₂ H₄) (.one H₃)) +
               ((n : ℝ) - 3) * P (canonCfg4 n (.one H₁) (.one H₂) (.one H₃) (.one H₄))) := by
          intro j₁ hj₁
          have hj1_i2 : j₁ ≠ i₂ := (Finset.mem_erase.mp hj₁).1
          have hj1_i1 : j₁ ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₁).2).1
          have hi1_er_j1 : i₁ ∈ Finset.univ.erase j₁ :=
            Finset.mem_erase.mpr ⟨hj1_i1.symm, Finset.mem_univ i₁⟩
          have hi2_er_j1_i1 : i₂ ∈ (Finset.univ.erase j₁).erase i₁ :=
            Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_erase.mpr ⟨hj1_i2.symm, Finset.mem_univ i₂⟩⟩
          rw [← Finset.add_sum_erase (Finset.univ.erase j₁) _ hi1_er_j1,
            ← Finset.add_sum_erase ((Finset.univ.erase j₁).erase i₁) _ hi2_er_j1_i1,
            dite_eq_left hj1_i1, dite_eq_left hj1_i2]
          have hC1 :
              (probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), hi12⟩, b₁, b₂))) *
                probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(j₁, i₁), hj1_i1⟩, b₃, b₄)))) *
              P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), hi12⟩, b₁, b₂))) l)
                (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(j₁, i₁), hj1_i1⟩, b₃, b₄))) l)) =
              (1 / 4 : ℝ) * P (canonCfg3 n (.two H₁ H₄) (.one H₂) (.one H₃)) := by
            dsimp [probeTermWeight, probeTermAssign, P, H₁, H₂, H₃, H₄]
            have h14 : (1 / 2 : ℝ) * (1 / 2) = 1 / 4 := by norm_num
            rw [h14]; congr 1
            have hcfg : (fun l : Fin n => mergeOptionProbe
                (if l = i₁ then some H₁ else if l = i₂ then some H₂ else none)
                (if l = j₁ then some H₃ else if l = i₁ then some H₄ else none)) =
                fun l => if l = i₁ then .two H₁ H₄ else if l = i₂ then .one H₂
                  else if l = j₁ then .one H₃ else .none := by
              ext l
              by_cases c1 : l = i₁
              · subst c1; simp [hj1_i1.symm, mergeOptionProbe]
              · by_cases c2 : l = i₂
                · subst c2; simp [c1, hj1_i2.symm, mergeOptionProbe]
                · by_cases c3 : l = j₁
                  · subst c3; simp [c1, c2, mergeOptionProbe]
                  · simp [c1, c2, c3, mergeOptionProbe]
            rw [hcfg, pairing_eq_canonCfg3 hn3 hperm hi12 hj1_i1.symm hj1_i2.symm]
          have hC2 :
              (probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), hi12⟩, b₁, b₂))) *
                probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(j₁, i₂), hj1_i2⟩, b₃, b₄)))) *
              P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), hi12⟩, b₁, b₂))) l)
                (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(j₁, i₂), hj1_i2⟩, b₃, b₄))) l)) =
              (1 / 4 : ℝ) * P (canonCfg3 n (.one H₁) (.two H₂ H₄) (.one H₃)) := by
            dsimp [probeTermWeight, probeTermAssign, P, H₁, H₂, H₃, H₄]
            have h14 : (1 / 2 : ℝ) * (1 / 2) = 1 / 4 := by norm_num
            rw [h14]; congr 1
            have hcfg : (fun l : Fin n => mergeOptionProbe
                (if l = i₁ then some H₁ else if l = i₂ then some H₂ else none)
                (if l = j₁ then some H₃ else if l = i₂ then some H₄ else none)) =
                fun l => if l = i₁ then .one H₁ else if l = i₂ then .two H₂ H₄
                  else if l = j₁ then .one H₃ else .none := by
              ext l
              by_cases c1 : l = i₁
              · subst c1; simp [hi12, hj1_i1.symm, mergeOptionProbe]
              · by_cases c2 : l = i₂
                · subst c2; simp [c1, hj1_i2.symm, mergeOptionProbe]
                · by_cases c3 : l = j₁
                  · subst c3; simp [c1, c2, mergeOptionProbe]
                  · simp [c1, c2, c3, mergeOptionProbe]
            rw [hcfg, pairing_eq_canonCfg3 hn3 hperm hi12 hj1_i1.symm hj1_i2.symm]
          have hC3 : ∀ j₂ ∈ ((Finset.univ.erase j₁).erase i₁).erase i₂,
              (if h : j₁ ≠ j₂ then
                (probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), hi12⟩, b₁, b₂))) *
                  probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), h⟩, b₃, b₄)))) *
                P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), hi12⟩, b₁, b₂))) l)
                  (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(j₁, j₂), h⟩, b₃, b₄))) l))
              else 0) =
              (1 / 4 : ℝ) * P (canonCfg4 n (.one H₁) (.one H₂) (.one H₃) (.one H₄)) := by
            intro j₂ hj₂_er
            have hj2_i2 : i₂ ≠ j₂ := (Finset.mem_erase.mp hj₂_er).1.symm
            have hj2_i1 : i₁ ≠ j₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₂_er).2).1.symm
            have hj1_j2 : j₁ ≠ j₂ :=
              (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj₂_er).2).2).1.symm
            rw [dite_eq_left hj1_j2]
            dsimp [probeTermWeight, probeTermAssign, P, H₁, H₂, H₃, H₄]
            have h14 : (1 / 2 : ℝ) * (1 / 2) = 1 / 4 := by norm_num
            rw [h14]; congr 1
            have hcfg : (fun l : Fin n => mergeOptionProbe
                (if l = i₁ then some H₁ else if l = i₂ then some H₂ else none)
                (if l = j₁ then some H₃ else if l = j₂ then some H₄ else none)) =
                fun l => if l = i₁ then .one H₁ else if l = i₂ then .one H₂
                  else if l = j₁ then .one H₃ else if l = j₂ then .one H₄ else .none := by
              ext l
              by_cases c1 : l = i₁
              · subst c1; simp [hj1_i1.symm, hj2_i1, mergeOptionProbe]
              · by_cases c2 : l = i₂
                · subst c2; simp [c1, hj1_i2.symm, hj2_i2, mergeOptionProbe]
                · by_cases c3 : l = j₁
                  · subst c3; simp [c1, c2, mergeOptionProbe]
                  · by_cases c4 : l = j₂
                    · subst c4; simp [c1, c2, c3, mergeOptionProbe]
                    · simp [c1, c2, c3, c4, mergeOptionProbe]
            rw [hcfg, pairing_eq_canonCfg4 hn hperm hi12 hj1_i1.symm hj2_i1 hj1_i2.symm hj2_i2 hj1_j2]
          rw [hC1, hC2, Finset.sum_congr rfl hC3, Finset.sum_const, nsmul_eq_mul,
            her3 hi1_er_j1 hi2_er_j1_i1]
          ring
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁), hj1_eq_i1,
          ← Finset.add_sum_erase (Finset.univ.erase i₁) _ hi₂, hj1_eq_i2,
          Finset.sum_congr rfl hj1_other, Finset.sum_const, nsmul_eq_mul, her2 hi₂]
        dsimp [H₁, H₂, H₃, H₄]; ring
      have hinner : ∀ i₁ : Fin n,
          (∑ i₂ ∈ Finset.univ.erase i₁,
            if h : i₁ ≠ i₂ then
              ∑ b : Fin pkt.numH × Fin pkt.numH,
                ∑ x₂ : {p : Fin n × Fin n // p.1 ≠ p.2} × Fin pkt.numH × Fin pkt.numH,
                  (probeTermWeight n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), h⟩, b))) *
                    probeTermWeight n pkt (Sum.inr (Sum.inr x₂))) *
                  P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr (⟨(i₁, i₂), h⟩, b))) l)
                    (probeTermAssign n pkt (Sum.inr (Sum.inr x₂)) l))
            else 0) =
          ((n : ℝ) - 1) * ((1 / 4 : ℝ) *
            (∑ b₁ : Fin pkt.numH, ∑ b₂ : Fin pkt.numH, ∑ b₃ : Fin pkt.numH, ∑ b₄ : Fin pkt.numH,
              (P (canonCfg2 n (.two (pkt.probeH b₁) (pkt.probeH b₃)) (.two (pkt.probeH b₂) (pkt.probeH b₄))) +
               P (canonCfg2 n (.two (pkt.probeH b₁) (pkt.probeH b₄)) (.two (pkt.probeH b₂) (pkt.probeH b₃))) +
               ((n : ℝ) - 2) *
                 (P (canonCfg3 n (.two (pkt.probeH b₁) (pkt.probeH b₃)) (.one (pkt.probeH b₂)) (.one (pkt.probeH b₄))) +
                  P (canonCfg3 n (.one (pkt.probeH b₁)) (.two (pkt.probeH b₂) (pkt.probeH b₃)) (.one (pkt.probeH b₄))) +
                  P (canonCfg3 n (.two (pkt.probeH b₁) (pkt.probeH b₄)) (.one (pkt.probeH b₂)) (.one (pkt.probeH b₃))) +
                  P (canonCfg3 n (.one (pkt.probeH b₁)) (.two (pkt.probeH b₂) (pkt.probeH b₄)) (.one (pkt.probeH b₃)))) +
               ((n : ℝ) - 2) * ((n : ℝ) - 3) *
                 P (canonCfg4 n (.one (pkt.probeH b₁)) (.one (pkt.probeH b₂))
                   (.one (pkt.probeH b₃)) (.one (pkt.probeH b₄)))))) := by
        intro i₁
        rw [Finset.sum_congr rfl (fun i₂ hi₂ => hper_i i₁ i₂ hi₂), Finset.sum_const, nsmul_eq_mul, her1 i₁]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hHc, hHL, hHH]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  change (∑ idx₂ : ProbeTermIdx n pkt,
      (probeTermWeight n pkt (Sum.inl default) * probeTermWeight n pkt idx₂) *
        P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inl default) l)
          (probeTermAssign n pkt idx₂ l))) +
    ((∑ x₁ : Fin n × Fin pkt.numL, ∑ idx₂ : ProbeTermIdx n pkt,
        (probeTermWeight n pkt (Sum.inr (Sum.inl x₁)) * probeTermWeight n pkt idx₂) *
          P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inl x₁)) l)
            (probeTermAssign n pkt idx₂ l))) +
     (∑ x₁ : {p : Fin n × Fin n // p.1 ≠ p.2} × Fin pkt.numH × Fin pkt.numH,
        ∑ idx₂ : ProbeTermIdx n pkt,
          (probeTermWeight n pkt (Sum.inr (Sum.inr x₁)) * probeTermWeight n pkt idx₂) *
            P (fun l => mergeOptionProbe (probeTermAssign n pkt (Sum.inr (Sum.inr x₁)) l)
              (probeTermAssign n pkt idx₂ l)))) = canonicalQuadPairing n pkt Φ
  rw [hrow_c, hrow_L, hrow_H]
  unfold canonicalLinearPairing canonicalQuadPairing
  dsimp [P]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Canonical `0..4`-site evaluation of `probedThreeArrayEnergy` for symmetric profiles `(F, U)`. -/
noncomputable def canonicalProbedThreeArrayEnergy (n : ℕ) (α β : ℝ) (pkt : ProbePacket)
    (F U : (Fin n → ℝ) → ℝ) : ℝ :=
  let Φ_FF := fun x y : Fin n → ℝ => truncSimplex n α F x * truncSimplex n α F y
  let Φ_FU := fun x y : Fin n → ℝ => truncSimplex n α F x * truncSimplex n β U y
  let Φ_UU := fun x y : Fin n → ℝ => truncSimplex n β U x * truncSimplex n β U y
  multiSitePairing n (canonCfg0 n) Φ_FF
    - 2 * canonicalLinearPairing n pkt Φ_FF
    + 2 * canonicalLinearPairing n pkt Φ_FU
    + 2 * canonicalQuadPairing n pkt Φ_FF
    - 2 * canonicalQuadPairing n pkt Φ_FU
    + canonicalQuadPairing n pkt Φ_UU

/-- **Master Canonical Symmetric Orbit Reduction (`S₁` Denominator)**:
For `4 ≤ n` and coordinate-symmetric `IsCoordPolynomial n` profiles `F, U` (`0 < α`, `0 < β`),
`probedThreeArrayEnergy n α β pkt F U = canonicalProbedThreeArrayEnergy n α β pkt F U`. -/
theorem probedThreeArrayEnergy_eq_canonical {n : ℕ} (hn : 4 ≤ n)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (pkt : ProbePacket)
    {F U : (Fin n → ℝ) → ℝ}
    (hF : IsCoordPolynomial n F) (hU : IsCoordPolynomial n U)
    (hF_sym : IsPermSymmetric n F) (hU_sym : IsPermSymmetric n U) :
    probedThreeArrayEnergy n α β pkt F U =
      canonicalProbedThreeArrayEnergy n α β pkt F U := by
  have hn2 : 2 ≤ n := by omega
  have hperm_pair : ∀ {γ₁ γ₂ : ℝ} {G₁ G₂ : (Fin n → ℝ) → ℝ},
      0 < γ₁ → 0 < γ₂ → IsCoordPolynomial n G₁ → IsCoordPolynomial n G₂ →
      IsPermSymmetric n G₁ → IsPermSymmetric n G₂ →
      ∀ (cfg : Fin n → SiteInsertion) (σ : Equiv.Perm (Fin n)),
        multiSitePairing n (cfg ∘ σ)
          (fun x y => truncSimplex n γ₁ G₁ x * truncSimplex n γ₂ G₂ y) =
        multiSitePairing n cfg
          (fun x y => truncSimplex n γ₁ G₁ x * truncSimplex n γ₂ G₂ y) := by
    intro γ₁ γ₂ G₁ G₂ hγ₁ hγ₂ hG₁ hG₂ hS₁ hS₂ cfg σ
    have h1 := multiSitePairing_perm_truncSimplex cfg σ hγ₁ hγ₂ hG₁ hG₂
    have heq : (fun x y : Fin n → ℝ =>
        truncSimplex n γ₁ G₁ (x ∘ σ.symm) * truncSimplex n γ₂ G₂ (y ∘ σ.symm)) =
      fun x y => truncSimplex n γ₁ G₁ x * truncSimplex n γ₂ G₂ y := by
      ext x y
      rw [truncSimplex_perm γ₁ hS₁ σ.symm x, truncSimplex_perm γ₂ hS₂ σ.symm y]
    rwa [heq] at h1
  unfold probedThreeArrayEnergy probedThreeArrayBilinear canonicalProbedThreeArrayEnergy
  dsimp only
  rw [probeLinearPairing_eq_canonical hn2 pkt (hperm_pair hα hα hF hF hF_sym hF_sym),
    probeLinearPairing_eq_canonical hn2 pkt (hperm_pair hα hβ hF hU hF_sym hU_sym),
    probeQuadPairing_eq_canonical hn pkt (hperm_pair hα hα hF hF hF_sym hF_sym),
    probeQuadPairing_eq_canonical hn pkt (hperm_pair hα hβ hF hU hF_sym hU_sym),
    probeQuadPairing_eq_canonical hn pkt (hperm_pair hβ hβ hU hU hU_sym hU_sym)]
  rfl

end TruthMines.UnconditionalPrimeGaps
