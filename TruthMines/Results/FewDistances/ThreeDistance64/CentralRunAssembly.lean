module

public import TruthMines.Results.FewDistances.ThreeDistance64.CentralRun

/-! # Arithmetic and bookkeeping for a full central-sector run -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

/-- The uniform tilt radius converts the norm envelope into either
of the step inequalities used by the central count. -/
theorem central_gap_growth_of_norm_bounds {x y g n δ : ℝ}
    (hxy : x ≤ y) (hδ : 23/33 ≤ δ) (hl : g ≤ n) (hu : n ≤ (1+1/δ)*(y-x)) :
    x+(41/100)*g ≤ y := by
  have hδp : 0<δ := (by norm_num : (0:ℝ) < 23/33).trans_le hδ
  have hrec : 1/δ ≤ (33/23:ℝ) := by
    have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 23/33) hδ
    exact hi.trans_eq (by norm_num)
  have hM := mul_le_mul_of_nonneg_left (hl.trans hu) (by norm_num : (0:ℝ) ≤ 41/100)
  have hm : (41/100:ℝ)*(1+1/δ) ≤ 1 := by linarith only [hrec]
  have hs := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hxy)
  linarith only [hM,hs]

/-- The edge locality flags of a consecutive integer interval. -/
def edgeFlagsFrom (loc : ℕ → Bool) (i : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => loc i::edgeFlagsFrom loc (i+1) n

/-- A gap is strong exactly when both adjoining edges are loc. -/
def gapFlagsFrom (loc : ℕ → Bool) (i : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => (loc i && loc (i+1))::gapFlagsFrom loc (i+1) n

private theorem gapFlagsFrom_length (loc : ℕ → Bool) (i n : ℕ) :
    (gapFlagsFrom loc i n).length=n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [gapFlagsFrom,List.length_cons,ih]

private theorem gapFlagsFrom_eq_neighbor (loc : ℕ → Bool) (i n : ℕ) :
    gapFlagsFrom loc i n=neighborLocalFlags (edgeFlagsFrom loc i (n+1)) := by
  induction n generalizing i with
  | zero => simp [gapFlagsFrom,edgeFlagsFrom,neighborLocalFlags]
  | succ n ih =>
    rw [gapFlagsFrom,ih]
    rfl

private theorem gapFlagsFrom_append (loc : ℕ → Bool) (i n k : ℕ) :
    gapFlagsFrom loc i (n+k)=gapFlagsFrom loc i n++gapFlagsFrom loc (i+n) k := by
  induction n generalizing i with
  | zero => simp [gapFlagsFrom]
  | succ n ih =>
    rw [show n+1+k=(n+k)+1 by omega,gapFlagsFrom,gapFlagsFrom,ih,List.cons_append]
    rw [show i+1+n=i+(n+1) by omega]

private theorem centralWeakCount_append (a b : List Bool) :
    centralWeakCount (a++b)=centralWeakCount a+centralWeakCount b := by
  induction a with
  | nil => simp [centralWeakCount]
  | cons a tail ih => simp only [List.cons_append,centralWeakCount,ih,Nat.add_assoc]

private theorem central_run_from_values (x : ℕ → ℝ) (loc : ℕ → Bool) (i len : ℕ)
    (hg : ∀ j, i ≤ j → j < i+len →
      centralUpdate (loc j && loc (j+1)) (x j+1/2) ≤ x (j+1)+1/2) :
    CentralRun (x i+1/2) (gapFlagsFrom loc i len) (x (i+len)+1/2) := by
  induction len generalizing i with
  | zero => simpa only [gapFlagsFrom,add_zero] using (CentralRun.empty (x i+1/2))
  | succ len ih =>
    rw [gapFlagsFrom,show i+(len+1)=i+1+len by omega]
    exact CentralRun.extend (hg i le_rfl (by omega))
      (ih (i+1) (fun j hj hj' => hg j (by omega) (by omega)))

/-- The exact geometric weak and strong envelopes imply at most
nine plus the number of cross edges for a central run. -/
theorem central_run_edges_le_nine_plus_cross
    (x : ℕ → ℝ) (loc : ℕ → Bool) (n k : ℕ)
    (hRange : ∀ i ≤ n,0 ≤ x i ∧ x i ≤ 16/3)
    (hMono : ∀ i j,i ≤ j → j ≤ n → x i ≤ x j)
    (hWeak : ∀ i < n,x i+(41/100)*max (1/2) (x i/2+1/4) ≤ x (i+1))
    (hStrong : ∀ i < n,(loc i && loc (i+1))=true →
      x i+(41/100)*min (2*x i-1) (19/5) ≤ x (i+1))
    (hCross : centralWeakCount (edgeFlagsFrom loc 0 (n+1)) ≤ k) :
    n+1 ≤ 9+k := by
  by_contra! hn
  have hn5 : 5 ≤ n := by omega
  have weak_const (i : ℕ) (hi : i < n) : x i+41/200 ≤ x (i+1) := by
    have H := mul_le_mul_of_nonneg_left (le_max_left (1/2:ℝ) (x i/2+1/4))
      (by norm_num : (0:ℝ) ≤ 41/100)
    linarith only [H,hWeak i hi]
  have weak_linear (i : ℕ) (hi : i < n) : (241/200)*(x i+1/2) ≤ x (i+1)+1/2 := by
    have H := mul_le_mul_of_nonneg_left (le_max_right (1/2:ℝ) (x i/2+1/4))
      (by norm_num : (0:ℝ) ≤ 41/100)
    linarith only [H,hWeak i hi]
  have hseed := central_seed_after_five (hRange 0 (by omega)).1
    (weak_const 0 (by omega)) (weak_const 1 (by omega)) (weak_const 2 (by omega))
    (weak_linear 3 (by omega)) (weak_linear 4 (by omega))
  have hstep (i : ℕ) (hi : 5 ≤ i) (hi' : i < n) :
      centralUpdate (loc i && loc (i+1)) (x i+1/2) ≤ x (i+1)+1/2 := by
    by_cases ht : (loc i && loc (i+1))=true
    · rw [ht]
      have hU : 1 ≤ x i+1/2 := by
        have H := hMono 5 i hi hi'.le
        linarith only [H,hseed]
      have hB : min (1+(91/50)*(x i+1/2-1)) (x i+1/2+31/20) ≤ x (i+1)+1/2 := by
        have hG := hStrong i hi' ht
        rcases le_total (2*x i-1) (19/5:ℝ) with h|h
        · rw [min_eq_left h] at hG
          exact (min_le_left _ _).trans (by linarith only [hG])
        · rw [min_eq_right h] at hG
          exact (min_le_right _ _).trans (by linarith only [hG])
      exact (centralUpdate_le_original_strong hU).trans hB
    · have he : (loc i && loc (i+1))=false := by simpa only [Bool.not_eq_true] using ht
      rw [he]
      exact (centralUpdate_le_original_weak (by linarith only [(hRange i hi'.le).1])).trans
        (weak_linear i hi')
  have hRun := central_run_from_values x loc 5 (n-5)
    (fun j hj hj' => hstep j hj (by omega))
  rw [show 5+(n-5)=n by omega] at hRun
  have hCost := neighbor_weak_count (edgeFlagsFrom loc 0 (n+1))
  rw [← gapFlagsFrom_eq_neighbor] at hCost
  have hDrop : centralWeakCount (gapFlagsFrom loc 5 (n-5)) ≤ 2*k := by
    have hsplit := congrArg centralWeakCount (gapFlagsFrom_append loc 0 5 (n-5))
    rw [show 5+(n-5)=n by omega,zero_add,centralWeakCount_append] at hsplit
    have hCost' : centralWeakCount (gapFlagsFrom loc 0 n) ≤ 2*k := hCost.trans (by omega)
    omega
  exact hRun.not_many_gaps hseed (by linarith only [(hRange n le_rfl).2]) hDrop
    (by rw [gapFlagsFrom_length]; omega)

end TruthMines.FewDistances.ThreeDistance64
