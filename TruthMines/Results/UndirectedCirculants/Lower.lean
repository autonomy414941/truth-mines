module

public import TruthMines.Results.UndirectedCirculants.Graph
public import TruthMines.Results.UndirectedCirculants.Rates
public import TruthMines.Core.Combinatorics.PowerScaleCounting


/-! # All large degrees attain every coefficient below the template supremum -/

@[expose] public section

open Finset TruthMines.Results.CirculantBases TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis TruthMines.Core.Combinatorics.PowerScaleCounting
open Filter
open scoped Classical

namespace TruthMines.Results.UndirectedCirculants

variable {k L t w : ℕ} {u : ℝ}

theorem attain [NeZero w] (a : Fin t → ZMod w) (ha : Restricted (k+1) 2 w a)
    (ht : 0 < t) (hk : 0 < k) (hL : 0 < L)
    (hu : 0 < u) (hv : u < (w : ℝ) / (2 * t : ℝ) ^ (k+1)) :
    ∀ᶠ d : ℕ in atTop, ∃ n : ℕ, 0 < n ∧ L ∣ n ∧ Circulant (k+1) 2 d n ∧
      u * (d : ℝ) ^ (k+1) ≤ n := by
  obtain ⟨B,hB⟩ := spread_exists k t (2*L) (by positivity)
  rw [lt_div_iff₀ (by positivity : 0 < (2*t : ℝ) ^ (k+1))] at hv
  obtain ⟨N,hN⟩ := absorb (k+1) (B+1) (by positivity) hv
  filter_upwards [choose_scale (2*t) B k (by positivity) N] with d hd
  obtain ⟨X,hx,hb,hl,hr,hd'⟩ := hd
  obtain ⟨M,hdvd,hm,_,hs⟩ := hB X hb
  have hw := NeZero.pos w
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (hd'.trans_le hm)
  refine ⟨w*M, by positivity, dvd_mul_of_dvd_right ((dvd_mul_left L 2).trans hdvd) _,
    graph ha hk hs hl ((dvd_mul_right 2 _).trans hdvd) (hd'.trans_le hm), ?_⟩
  have hle : (d : ℝ) ≤ 2*(t : ℝ)*(X+((B+1 : ℕ) : ℝ)) := by exact_mod_cast hr
  calc
    _ ≤ u * (2*(t : ℝ)*(X+((B+1 : ℕ) : ℝ))) ^ (k+1) := by gcongr
    _ ≤ (w : ℝ) * (X : ℝ) ^ (k+1) := by rw [mul_pow, ← mul_assoc]; exact hN _ hx
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_left w hm

theorem eventual_graph (hk : 0 < k) (hL : 0 < L) (hu : u < coefficient (k+1)) :
    ∀ᶠ d : ℕ in atTop, ∃ n : ℕ, 0 < n ∧ L ∣ n ∧ Circulant (k+1) 2 d n ∧
      u < (n : ℝ) / (d : ℝ) ^ (k+1) := by
  obtain ⟨v,hv,hc⟩ := exists_between (max_lt hu (bounds (Nat.succ_pos k)).1)
  have he : (rates (k+1)).Nonempty := by
    refine ⟨_, k+1, 1, Nat.succ_pos _, one_pos, ⟨fun _ => 0, ?_⟩, rfl⟩
    exact fun _ => ⟨Function.Embedding.refl _, fun _ => 0, Subsingleton.elim _ _⟩
  obtain ⟨_,⟨t,w,ht,hw,⟨a,ha⟩,rfl⟩,h⟩ := exists_lt_of_lt_csSup he hc
  have : NeZero w := ⟨hw.ne'⟩
  filter_upwards [attain a ha ht hk hL ((le_max_right _ _).trans_lt hv) h,
    eventually_gt_atTop 0] with d hd hd'
  obtain ⟨n,hn,hl,hg,hs⟩ := hd
  exact ⟨n,hn,hl,hg,((le_max_left _ _).trans_lt hv).trans_le ((le_div_iff₀
    (by positivity : 0 < (d : ℝ) ^ (k+1))).mpr hs)⟩

end TruthMines.Results.UndirectedCirculants
