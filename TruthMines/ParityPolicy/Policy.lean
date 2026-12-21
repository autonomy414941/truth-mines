import TruthMines.ParityPolicy.Rounds
import TruthMines.ParityPolicy.Queries
import TruthMines.AlternatingRank.Bound

/-! A deterministic policy on all branches, with the paired rank bound. -/

open Module TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy

noncomputable section

def cost (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => charge b k + cost b k

theorem cost_bound (b k : ℕ) : cost b (k+1) ≤ 1 + 2 * charge b k := by
  induction k with
  | zero => rw [cost,cost]; omega
  | succ k ih =>
    rw [cost]
    have := charge_double b k
    omega

namespace Tables

variable {ι J τ : Type} [Fintype ι] [DecidableEq ι] [Fintype J]

/-- At parameter k the input has binary degree at most k+1. The
continuation reads only the answers to the current batch. -/
def policy : (k : ℕ) → Tables ι J τ → AlternatingRank.Tree ι
  | 0, T => finish T.value
  | k+1, T => askCosets (T.batch k) fun P a => policy k (T.restrict P a)

variable [Fintype τ] [DecidableEq τ]

/-- The work bounds hold at the root and every affine restriction
arising from a batch, for every choice of complement and coset. -/
def Covered : ℕ → Tables ι J τ → Prop
  | 0, _ => True
  | k+1, T => T.BatchBound k ∧ ∀ P : Bits ι →ₗ[Bit] Bits ι,
      (∀ x, P x ∈ T.batch k) → ∀ a, Covered k (T.restrict P a)

private theorem drop (T : Tables ι J τ) (k b : ℕ)
    (h : Degree T.value (k+2)) (hb : (xorTable T.value).rank ≤ 2^b) :
    T.BatchBound k ∧ Fintype.card ι ≤ finrank Bit (T.batch k) + charge b k ∧
    ∀ P : Bits ι →ₗ[Bit] Bits ι, (∀ x, P x ∈ T.batch k) →
      ∀ a, Degree (T.restrict P a).value (k+1) := by
  obtain ⟨hc,hl,hr,hz⟩ := T.batch_spec k
  have he : score T.value (T.anchors k) ≤ charge b k := by
    let φ := up.comp (Polynomial.C : Bit →+* Poly)
    let : CharP Frac 2 := by
      apply CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero
      rw [← map_ofNat φ 2,show (2 : Bit) = 0 by decide,map_zero]
    have ha : ((T.anchors k).map (fun v => up ∘ v)).length = k := by simp [hl]
    rw [score,matrix,gram_map]
    have hx := extended_rank T.value ((T.anchors k).map (fun v => up ∘ v)) φ
      (by rw [ha]; exact h) b hb
    rw [ha] at hx
    exact hx
  refine ⟨hc,hr.trans (Nat.add_le_add_left he _),?_⟩
  intro P hp a
  rw [restrict_value]
  intro l he
  have hk : (l.map P).length = k+2 := by rw [List.length_map]; exact he
  have h₀ : Degree (diff (l.map P) T.value) 0 :=
    Degree.diff (k := 0) (d := k+2) (by rwa [zero_add]) _ hk
  funext x
  rw [diff_affine,constant_of_degree_zero h₀,← top_eq _ _ (by rwa [hk])]
  exact hz _ hk (by rintro _ hy; obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy; exact hp y)

theorem policy_spec (T : Tables ι J τ) (k b : ℕ)
    (h : Degree T.value (k+1)) (hb : (xorTable T.value).rank ≤ 2^b) :
    T.Covered k ∧ (T.policy k).depth ≤ cost b k ∧ ∀ x, (T.policy k).run x = T.value x := by
  induction k generalizing T with
  | zero => exact ⟨True.intro,finish_spec _ h⟩
  | succ k ih =>
    obtain ⟨hc,hr,hd⟩ := drop T k b h hb
    have he (P : Bits ι →ₗ[Bit] Bits ι) (hp : ∀ x, P x ∈ T.batch k) (a : Bits ι) :=
      ih (T.restrict P a) (hd P hp a)
        (by rw [restrict_value]; exact (rank_affine _ _ _).trans hb)
    refine ⟨⟨hc,fun P hp a => (he P hp a).1⟩,?_⟩
    rw [policy,cost]
    apply askCosets_spec _ _ _ _ _ hr
    intro P hp a
    refine ⟨(he P hp a).2.1,fun x => ((he P hp a).2.2 x).trans ?_⟩
    rw [restrict_value]

end Tables

end

end TruthMines.ParityPolicy
