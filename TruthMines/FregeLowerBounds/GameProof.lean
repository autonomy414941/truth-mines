module

public import TruthMines.FregeLowerBounds.GameBound
public import TruthMines.FregeLowerBounds.HilbertSystem

/-!
# Frege proofs give fast Prover strategies; an adversary criterion for the open problem

* `FregeSystem.forces_of_proves`: for a Frege system `F` over a basis with a conjunction gadget
  `G`, every `F`-proof `π` of `τ` yields a Prover strategy convicting an Adversary who claims `¬τ`
  within `1 + K (|G| + 3) + W + W K (|G| + 2)` queries of size at most `|G| ^ K * proofSize π`,
  where `K = ⌈log₂ (number of lines)⌉` and `W` is the total size of the rules.
* `FregeSystem.not_polynomiallyBounded_of_adversary`: **adversary criterion.** If for every `k`
  some tautology `τ` admits no Prover strategy with `k ⌈log₂ |τ|⌉ + k` queries of size at most
  `|τ| ^ k + k`, then `F` is not polynomially bounded.
* `not_polynomiallyBounded_hilbert_of_adversary`: the criterion for the Hilbert calculus.

This is the lower-bound direction of Pudlák–Buss (CSL 1994, Proposition 2, with query sizes
counted). It reduces the open problem to the construction of Adversary strategies; no such
strategy beyond `O(log n)` rounds is known for any tautology family.
-/

@[expose] public section

namespace TruthMines.FregeLowerBounds

variable {B : Basis}

/-- Every line of a hypothesis-free derivation, read in chronological order, is inferred from
lines at smaller positions. -/
theorem Derivation.justified_reverse {R : List (Rule B)} {π : List (Formula B)}
    (h : Derivation R ∅ π) : ∀ (i : ℕ) (A : Formula B), π.reverse[i]? = some A →
      ∃ r ∈ R, ∃ θ : ℕ → Formula B, r.concl.subst θ = A ∧
        ∀ P ∈ r.prems, ∃ j < i, π.reverse[j]? = some (P.subst θ) := by
  induction h with
  | nil => intro i A hA; simp at hA
  | hyp _ hA => exact absurd hA (Set.notMem_empty _)
  | @rule π r θ _ hr hp ih =>
    intro i A hA
    rw [List.reverse_cons] at hA ⊢
    rcases Nat.lt_or_ge i π.reverse.length with hi | hi
    · rw [List.getElem?_append_left hi] at hA
      obtain ⟨r', hr', θ', hθ', hp'⟩ := ih i A hA
      refine ⟨r', hr', θ', hθ', fun P hP => ?_⟩
      obtain ⟨j, hj, hjP⟩ := hp' P hP
      exact ⟨j, hj, by rw [List.getElem?_append_left (lt_trans hj hi)]; exact hjP⟩
    · rw [List.getElem?_append_right hi] at hA
      have hi0 : i - π.reverse.length = 0 := by
        by_contra hne
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
        rw [hm] at hA
        simp at hA
      rw [hi0] at hA
      have hAeq : r.concl.subst θ = A := by simpa using hA
      refine ⟨r, hr, θ, hAeq, fun P hP => ?_⟩
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.2 (hp P hP))
      obtain ⟨hjlt, -⟩ := List.getElem?_eq_some_iff.1 hj
      exact ⟨j, by omega, by rw [List.getElem?_append_left hjlt]; exact hj⟩

/-- The lines of a proof in chronological order, continued by repeating the last line. -/
def chron (π : List (Formula B)) (d : Formula B) (i : ℕ) : Formula B :=
  (π.reverse[min i (π.length - 1)]?).getD d

theorem chron_spec {π : List (Formula B)} (hne : π ≠ []) (d : Formula B) (i : ℕ) :
    π.reverse[min i (π.length - 1)]? = some (chron π d i) := by
  have hlen : 0 < π.length := List.length_pos_iff.2 hne
  have hlt : min i (π.length - 1) < π.reverse.length := by
    rw [List.length_reverse]
    exact lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
  simp [chron, List.getElem?_eq_getElem hlt]

theorem chron_mem {π : List (Formula B)} (hne : π ≠ []) (d : Formula B) (i : ℕ) :
    chron π d i ∈ π :=
  List.mem_reverse.1 (List.mem_of_getElem? (chron_spec hne d i))

theorem chron_justified {R : List (Rule B)} {π : List (Formula B)} (h : Derivation R ∅ π)
    (hne : π ≠ []) (d : Formula B) : Justified R (chron π d) := by
  intro i
  obtain ⟨r, hr, θ, hθ, hp⟩ := h.justified_reverse _ _ (chron_spec hne d i)
  refine ⟨r, hr, θ, hθ, fun P hP => ?_⟩
  obtain ⟨j, hj, hjP⟩ := hp P hP
  refine ⟨j, lt_of_lt_of_le hj (Nat.min_le_left _ _), ?_⟩
  have hjm : min j (π.length - 1) = j :=
    Nat.min_eq_left (le_of_lt (lt_of_lt_of_le hj (Nat.min_le_right _ _)))
  have := chron_spec hne d j
  rw [hjm, hjP] at this
  exact Option.some.inj this

/-- **Frege proofs give fast Prover strategies** (Pudlák–Buss). -/
theorem FregeSystem.forces_of_proves (F : FregeSystem B) (g : ConjGadget B)
    {π : List (Formula B)} {τ : Formula B} (h : F.Proves π τ) :
    Forces (g.G.size ^ Nat.clog 2 π.length * proofSize π)
      (1 + Nat.clog 2 π.length * (g.G.size + 3) +
        (ruleWeight F.rules + ruleWeight F.rules * (Nat.clog 2 π.length * (g.G.size + 2))))
      [(τ, false)] := by
  obtain ⟨hπ, hτ⟩ := h
  have hne : π ≠ [] := List.ne_nil_of_mem hτ
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.2 hτ)
  obtain ⟨htlt, -⟩ := List.getElem?_eq_some_iff.1 ht
  rw [List.length_reverse] at htlt
  have hline : chron π τ t = τ := by
    have h1 := chron_spec hne τ t
    rw [Nat.min_eq_left (by omega), ht] at h1
    exact (Option.some.inj h1).symm
  have hM : 1 ≤ proofSize π := le_trans τ.size_pos (size_le_proofSize hτ)
  have hG : 0 < g.G.size := g.G.size_pos
  have hblk : ∀ k ≤ Nat.clog 2 π.length, ∀ a,
      (g.blk (chron π τ) k a).size ≤ g.G.size ^ Nat.clog 2 π.length * proofSize π :=
    fun k hk a => le_trans
      (g.size_blk_le (chron π τ) hM (fun i => size_le_proofSize (chron_mem hne τ i)) k a)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hG hk))
  have key := Forces.of_lines g (chron π τ) F.rules F.sound (chron_justified hπ hne τ) hblk t
    (lt_of_lt_of_le htlt (Nat.le_pow_clog (by norm_num) _))
  rwa [hline] at key

theorem two_pow_clog_le (n : ℕ) (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have h1 : n = 1 := by omega
    subst h1
    simp
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < n by omega)
    have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
    obtain ⟨L, hL⟩ : ∃ L, Nat.clog 2 n = L + 1 := ⟨Nat.clog 2 n - 1, by omega⟩
    rw [hL] at h1 ⊢
    rw [Nat.pred_succ] at h1
    rw [pow_succ]
    omega

/-- **Adversary criterion for the open problem.** Let `F` be a Frege system over a basis with a
conjunction gadget. If for every `k` there is a tautology `τ` for which the Prover has no strategy
convicting the Adversary within `k ⌈log₂ |τ|⌉ + k` queries of size at most `|τ| ^ k + k`, then `F`
is not polynomially bounded. -/
theorem FregeSystem.not_polynomiallyBounded_of_adversary (F : FregeSystem B) (g : ConjGadget B)
    (h : ∀ k : ℕ, ∃ τ : Formula B, τ.Tautology ∧
      ¬ Forces (τ.size ^ k + k) (k * Nat.clog 2 τ.size + k) [(τ, false)]) :
    ¬ F.PolynomiallyBounded := by
  rintro ⟨k₀, hk₀⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = g.G.size := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ruleWeight F.rules := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (γ + 3) + W * (γ + 2) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = γ * k₀ + k₀ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = γ ^ k₀ * 2 ^ (γ * k₀) * (k₀ + 1) := ⟨_, rfl⟩
  obtain ⟨τ, hτ, hadv⟩ := h ((1 + W + k₀ * c) + (e + C))
  obtain ⟨π, hπ, hsize⟩ := hk₀ τ hτ
  apply hadv
  have hF := F.forces_of_proves g hπ
  rw [← hγ, ← hW] at hF
  obtain ⟨n, hn⟩ : ∃ n, n = τ.size := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.clog 2 n := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = Nat.clog 2 π.length := ⟨_, rfl⟩
  rw [← hn] at hsize ⊢
  rw [← hL]
  rw [← hK] at hF
  have hn1 : 1 ≤ n := hn ▸ τ.size_pos
  have hnL : n ≤ 2 ^ L := hL ▸ Nat.le_pow_clog (by norm_num) n
  have hpow1 : 1 ≤ n ^ k₀ := Nat.one_le_pow _ _ hn1
  have hγ1 : 1 ≤ γ := hγ ▸ g.G.size_pos
  have hS : proofSize π ≤ (k₀ + 1) * n ^ k₀ := by nlinarith
  have hk2 : k₀ + 1 ≤ 2 ^ k₀ := Nat.succ_le_of_lt Nat.lt_two_pow_self
  -- the number of lines is polynomial, so its logarithm is linear in `L`
  have hKb : K ≤ k₀ * L + k₀ := by
    rw [hK]
    apply Nat.clog_le_of_le_pow
    calc π.length ≤ proofSize π := length_le_proofSize π
      _ ≤ (k₀ + 1) * n ^ k₀ := hS
      _ ≤ 2 ^ k₀ * (2 ^ L) ^ k₀ := Nat.mul_le_mul hk2 (Nat.pow_le_pow_left hnL k₀)
      _ = 2 ^ (k₀ * L + k₀) := by rw [← pow_mul, ← pow_add]; ring_nf
  -- the depth bound
  have hdepth : 1 + K * (γ + 3) + (W + W * (K * (γ + 2))) ≤
      ((1 + W + k₀ * c) + (e + C)) * L + ((1 + W + k₀ * c) + (e + C)) := by
    have h1 : K * (γ + 3) ≤ (k₀ * L + k₀) * (γ + 3) := Nat.mul_le_mul_right _ hKb
    have h2 : W * (K * (γ + 2)) ≤ W * ((k₀ * L + k₀) * (γ + 2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hKb)
    have h3 : 1 + (k₀ * L + k₀) * (γ + 3) + (W + W * ((k₀ * L + k₀) * (γ + 2))) =
        (1 + W + k₀ * c) + (k₀ * c) * L := by rw [hc]; ring
    have h4 : k₀ * c * L ≤ ((1 + W + k₀ * c) + (e + C)) * L :=
      Nat.mul_le_mul_right _ (by omega)
    linarith
  -- the size bound
  have hsz : γ ^ K * proofSize π ≤ n ^ ((1 + W + k₀ * c) + (e + C)) + ((1 + W + k₀ * c) + (e + C)) := by
    have hγL : γ ^ L ≤ (2 * n) ^ γ := by
      calc γ ^ L ≤ (2 ^ γ) ^ L := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) L
        _ = (2 ^ L) ^ γ := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (2 * n) ^ γ := Nat.pow_le_pow_left (hL ▸ two_pow_clog_le n hn1) γ
    have hγK : γ ^ K ≤ γ ^ k₀ * 2 ^ (γ * k₀) * n ^ (γ * k₀) := by
      calc γ ^ K ≤ γ ^ (k₀ * L + k₀) := Nat.pow_le_pow_right hγ1 hKb
        _ = (γ ^ L) ^ k₀ * γ ^ k₀ := by rw [pow_add, mul_comm k₀ L, pow_mul]
        _ ≤ ((2 * n) ^ γ) ^ k₀ * γ ^ k₀ :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hγL k₀)
        _ = γ ^ k₀ * 2 ^ (γ * k₀) * n ^ (γ * k₀) := by rw [← pow_mul, mul_pow]; ring
    calc γ ^ K * proofSize π
        ≤ (γ ^ k₀ * 2 ^ (γ * k₀) * n ^ (γ * k₀)) * ((k₀ + 1) * n ^ k₀) :=
          Nat.mul_le_mul hγK hS
      _ = C * n ^ e := by rw [hC, he, pow_add]; ring
      _ ≤ n ^ (e + C) + (e + C) := poly_absorb C e n hn1
      _ ≤ n ^ ((1 + W + k₀ * c) + (e + C)) + ((1 + W + k₀ * c) + (e + C)) :=
        Nat.add_le_add (Nat.pow_le_pow_right hn1 (by omega)) (by omega)
  exact (hF.mono_size hsz).mono_depth hdepth

/-- The conjunction gadget `¬(p₀ → ¬p₁)` over `{→, ¬}`. -/
def hilbertConj : ConjGadget inBasis where
  G := neg (imp (.var 0) (neg (.var 1)))
  eval_G v := by
    simp only [eval_neg, eval_imp, Formula.eval]
    cases v 0 <;> cases v 1 <;> rfl

/-- **Adversary criterion for the Hilbert calculus.** By
`forall_not_polynomiallyBounded_iff_hilbert` its conclusion is the open problem for all Frege
systems over `{→, ¬}`. -/
theorem not_polynomiallyBounded_hilbert_of_adversary
    (h : ∀ k : ℕ, ∃ τ : PF, τ.Tautology ∧
      ¬ Forces (τ.size ^ k + k) (k * Nat.clog 2 τ.size + k) [(τ, false)]) :
    ¬ hilbert.PolynomiallyBounded :=
  hilbert.not_polynomiallyBounded_of_adversary hilbertConj h

/-- The adversary criterion gives the open problem for every Frege system over `{→, ¬}`. -/
theorem forall_not_polynomiallyBounded_of_adversary
    (h : ∀ k : ℕ, ∃ τ : PF, τ.Tautology ∧
      ¬ Forces (τ.size ^ k + k) (k * Nat.clog 2 τ.size + k) [(τ, false)]) :
    ∀ F : FregeSystem inBasis, ¬ F.PolynomiallyBounded :=
  fun F => F.not_polynomiallyBounded_of_adversary hilbertConj h

/-! ## Sanity checks on the game -/

/-- A truthful Adversary is never convicted: if all answers in the record agree with one
assignment, the Prover cannot force a simple contradiction. -/
theorem Forces.not_of_truthful {s d : ℕ} {ρ : Record B} (v : ℕ → Bool)
    (hρ : ∀ x ∈ ρ, x.1.eval v = x.2) : ¬ Forces s d ρ := by
  intro h
  induction h with
  | done hc =>
    rcases hc with ⟨A, h1, h0⟩ | ⟨o, args, b, hargs, hnode⟩
    · have e1 : A.eval v = true := hρ _ h1
      have e0 : A.eval v = false := hρ _ h0
      rw [e1] at e0
      exact Bool.noConfusion e0
    · have hnode' : (Formula.app o args).eval v = !B.interp o b := hρ _ hnode
      have hb : (fun i => (args i).eval v) = b := funext fun i => hρ _ (hargs i)
      simp only [Formula.eval, hb] at hnode'
      cases hi : B.interp o b <;> rw [hi] at hnode' <;> exact Bool.noConfusion hnode'
  | @ask d ρ A hA _ _ ih₁ ih₀ =>
    cases hv : A.eval v with
    | true =>
      refine ih₁ fun x hx => ?_
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hv
      · exact hρ x hx
    | false =>
      refine ih₀ fun x hx => ?_
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hv
      · exact hρ x hx

/-- **The game is sound and complete over `{→, ¬}`.** The Prover can convict an Adversary
claiming `¬τ` (with some bound on the number and size of the queries) exactly when `τ` is a
tautology. -/
theorem exists_forces_iff_tautology (τ : PF) :
    (∃ s d, Forces s d [(τ, false)]) ↔ τ.Tautology := by
  constructor
  · rintro ⟨s, d, h⟩ v
    by_contra hv
    refine Forces.not_of_truthful v (fun x hx => ?_) h
    rw [List.mem_singleton] at hx
    subst hx
    simpa using hv
  · intro hτ
    obtain ⟨π, hπ, hmem⟩ := hilbert.complete [] τ fun v _ => hτ v
    have hπ' : Derivation hilbert.rules ∅ π := by
      have hset : {P : PF | P ∈ ([] : List PF)} = ∅ := by
        ext P
        simp
      rwa [hset] at hπ
    exact ⟨_, _, hilbert.forces_of_proves hilbertConj ⟨hπ', hmem⟩⟩

end TruthMines.FregeLowerBounds
