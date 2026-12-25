/-
Adapted from Danil Pokulevskii, E160Upper/Mixing.lean (Apache-2.0).
Source revision and changes are documented in NOTICE.md.
-/
module

public import TruthMines.Results.ProgressionColors.SignExtend
public import TruthMines.Results.ProgressionColors.Scale

/-!
# Mixing into a positive fraction of moderate blocks

The matrices used here are not required to be orthogonal: there is a fixed
absolute stack of sign matrices, rescaled by 1/√D. The palette uses coordinate
bounds, linearity and the existence of sufficiently many moderate blocks in
at least one system. These are precisely the conclusions of mixing_exists.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ProgressionColors.Mixing

open Real Finset

variable {m n D k q : ℕ}

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1000000 in
theorem count_moderate (hm : 1 ≤ m) (e : BIdx m → ℝ) (he : ∀ i, 0 ≤ e i)
    {A : ℝ} (hA : 0 < A) (hi : ∑ i, e i ≤ 5000*m*A)
    (lo : ∀ s : Finset (BIdx m), 512*m ≤ s.card → 60*m*A ≤ ∑ i ∈ s, e i) :
    ∃ b : Fin 1024, ∃ J : Finset (Fin m), m ≤ 32*J.card ∧
      ∀ j ∈ J, A/10000 ≤ e (b,j) ∧ e (b,j) ≤ 32*A := by
  classical
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let L := univ.filter (fun i => e i < A/10000)
  let U := univ.filter (fun i => 32*A < e i)
  let G := univ.filter (fun i => A/10000 ≤ e i ∧ e i ≤ 32*A)
  have hc : Fintype.card (BIdx m) = 1024 * m := by simp [BIdx]
  have hL : L.card < 512*m := by
    by_contra! h
    have hu : (L.card:ℝ) ≤ 1024*m := by exact_mod_cast ((card_le_univ L).trans hc.le)
    have hsum : ∑ i ∈ L, e i ≤ ∑ _i ∈ L, A/10000 :=
      sum_le_sum fun i hi' => by simp only [L,mem_filter,mem_univ,true_and] at hi'; exact hi'.le
    rw [sum_const,nsmul_eq_mul] at hsum
    linarith only [lo L h,hsum,mul_le_mul_of_nonneg_right hu hA.le,mul_pos hm' hA]
  have hU : U.card ≤ 256*m := by
    have hs : ∑ _i ∈ U, 32*A ≤ ∑ i ∈ U, e i :=
      sum_le_sum fun i hi' => by simp only [U,mem_filter,mem_univ,true_and] at hi'; exact hi'.le
    rw [sum_const,nsmul_eq_mul] at hs
    have hv := (hs.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => he i))).trans hi
    have hbound : (U.card:ℝ) ≤ 256*m := by
      apply le_of_mul_le_mul_right _ hA
      linarith [mul_pos hm' hA]
    exact_mod_cast hbound
  have hG : 256*m ≤ G.card := by
    have hcover : (univ : Finset (BIdx m)) ⊆ G ∪ (L ∪ U) := by
      intro i _
      simp only [G,L,U,mem_union,mem_filter,mem_univ,true_and]
      by_cases hl : e i < A/10000
      · exact Or.inr (Or.inl hl)
      by_cases hu : 32*A < e i
      · exact Or.inr (Or.inr hu)
      exact Or.inl ⟨le_of_not_gt hl,le_of_not_gt hu⟩
    have hh := (card_le_card hcover).trans (card_union_le _ _)
    rw [card_univ,hc] at hh
    have := card_union_le L U
    omega
  let J := fun b : Fin 1024 => univ.filter fun j => (b,j) ∈ G
  have heq : ∑ b, (J b).card = G.card := by
    calc
      _ = ∑ b : Fin 1024, ∑ j : Fin m, if (b,j) ∈ G then 1 else 0 := by
        simp [J, sum_boole]
      _ = ∑ i : BIdx m, if i ∈ G then 1 else 0 :=
        (Fintype.sum_prod_type (fun i : BIdx m => if i ∈ G then 1 else 0)).symm
      _ = G.card := by simp
  have hsome : ∃ b, m ≤ 32*(J b).card := by
    by_contra! h
    have hh : ∑ b, 32*(J b).card ≤ ∑ _b : Fin 1024, m :=
      sum_le_sum fun b _ => (h b).le
    rw [← mul_sum,heq,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
    omega
  obtain ⟨b,hb⟩ := hsome
  refine ⟨b,J b,hb,?_⟩
  intro j hj
  simpa only [J,G,mem_filter,mem_univ,true_and] using hj

def stackLinear (w : Stack m n D) (b : Fin 1024) :
    (Fin D → ℝ) →ₗ[ℝ] (Fin m → Fin n → ℝ) where
  toFun x j i := dot (w (b,j) i) x / √(D:ℝ)
  map_add' x y := by
    ext j i
    simp [dot,mul_add,sum_add_distrib,add_div]
  map_smul' c x := by
    ext j i
    simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      ← mul_div_assoc, mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring

theorem stackLinear_bound (w : Stack m n D) (hd : 1 ≤ D)
    (b : Fin 1024) (x : Fin D → ℝ) (j : Fin m) (i : Fin n)
    (hx : ∀ a, |x a| ≤ (q:ℝ)) :
    |stackLinear w b x j i| ≤ q*√(D:ℝ) := by
  have hd0 : (0:ℝ) < D := by exact_mod_cast hd
  change |dot (w (b,j) i) x / √(D:ℝ)| ≤ _
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (by positivity),
    mul_assoc,Real.mul_self_sqrt hd0.le]
  calc
    _ ≤ ∑ a, |coeff (w (b,j) i a) * x a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin D, (q:ℝ) := sum_le_sum fun a _ => by
      have hh : |coeff (w (b,j) i a)| = 1 := by unfold coeff; split <;> norm_num
      rw [abs_mul,hh,one_mul]; exact hx _
    _ = _ := by simp [mul_comm]

theorem stackLinear_energy (w : Stack m n D) (b : Fin 1024) (x : Fin D → ℝ)
    (j : Fin m) (W : ℝ) :
    ∑ i, (stackLinear w b x j i / W)^2 =
      blockSq (w (b,j)) x / (D:ℝ) / W^2 := by
  simp only [stackLinear, LinearMap.coe_mk, AddHom.coe_mk, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) D), ← sum_div, blockSq]

private theorem moderate_scaled {n D μ W S E : ℝ} (hd : 0 < D) (hn : 0 ≤ n)
    (hW : 0 < W) (hs : μ*D ≤ S/W^2) (hs' : S/W^2 ≤ 16*μ*D)
    (he : n*S/10000 ≤ E) (he' : E ≤ 32*(n*S)) :
    1/10000*μ*n ≤ E/D/W^2 ∧ E/D/W^2 ≤ 512*μ*n := by
  constructor
  · calc
      _ = (μ*D)*n/(D*10000) := by field_simp
      _ ≤ (S/W^2)*n/(D*10000) := by gcongr
      _ = (n*S/10000)/D/W^2 := by ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (32*(n*S))/D/W^2 := by gcongr
      _ = (S/W^2)*(32*n)/D := by ring
      _ ≤ (16*μ*D)*(32*n)/D := by gcongr
      _ = _ := by field_simp; ring

theorem mixing_exists (hm : 1 ≤ m) (hn : 1024 ≤ n) (hD : D = m*n) (hk : 1 ≤ k)
    (hq : 1 ≤ q) (hcap : D^2*k*q ≤ 4^(5*k)) :
    ∃ (V : Fin 1024 → (Fin D → ℝ) →ₗ[ℝ] (Fin m → Fin n → ℝ)) (W : Fin (5*k+1) → ℝ),
      (∀ b (x : Fin D → Fin q) j i, ∃ z : ℤ,
        V b (fun a => (x a).val) j i * √(D:ℝ) = z) ∧
      (∀ b z j i, (∀ a, |z a| ≤ (q:ℝ)) → |V b z j i| ≤ q*√(D:ℝ)) ∧
      ∀ h : Fin D → ℝ, 1 ≤ ∑ a, h a ^ 2 → ∑ a, h a ^ 2 ≤ (D:ℝ)*(q:ℝ)^2 →
        ∃ b s, ∃ J : Finset (Fin m), m ≤ 32*J.card ∧ ∀ j ∈ J,
          ((1/10000:ℝ) * (1/(k:ℝ)^2) * n ≤ ∑ i, (V b h j i / W s)^2) ∧
          ((∑ i, (V b h j i / W s)^2) ≤ 512*(1/(k:ℝ)^2)*n) := by
  have hn0 : 1 ≤ n := by omega
  have hd : 1 ≤ D := by rw [hD]; exact Nat.mul_pos hm hn0
  have hd' : (0:ℝ) < D := by exact_mod_cast hd
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hD' : (D:ℝ) = m*(n:ℝ) := by exact_mod_cast hD
  obtain ⟨w,hi,lo⟩ := uniform_stack hn hD hd
  let W := fun s : Fin (5*k+1) => (4:ℝ)^s.val/D
  have hiZ (b) (x : Fin D → Fin q) j i : ∃ z : ℤ,
      stackLinear w b (fun a => (x a).val) j i * √(D:ℝ) = z := by
    refine ⟨∑ a, if w (b,j) i a then ((x a).val:ℤ) else -((x a).val:ℤ),?_⟩
    change dot (w (b,j) i) (fun a => (x a).val) / √(D:ℝ) * √(D:ℝ) = _
    rw [div_mul_cancel₀ _ (by positivity),Int.cast_sum]
    apply sum_congr rfl
    intro a _
    unfold coeff
    split <;> simp
  refine ⟨stackLinear w, W, hiZ, stackLinear_bound w hd, ?_⟩
  intro h h1 h2
  let S := ∑ a, h a ^ 2
  have hp : 0 < S := zero_lt_one.trans_le h1
  obtain ⟨s,hs,hs'⟩ := scale_select hd hk hq hcap S h1 h2
  let e (i : BIdx m) := blockSq (w i) h
  have hhi : ∑ i, e i ≤ 5000*m*(n*S) := by
    exact (hi h).trans_eq (by rw [hD']; unfold S; ring)
  have hlo : ∀ t : Finset (BIdx m), 512*m ≤ t.card → 60*m*(n*S) ≤ ∑ i ∈ t, e i := by
    intro t ht
    exact le_trans (le_of_eq (by rw [hD']; unfold S; ring)) (lo h hp t ht)
  obtain ⟨b,J,hJ,hj⟩ := count_moderate hm e
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _) (mul_pos hn' hp) hhi hlo
  refine ⟨b,s,J,hJ,?_⟩
  intro j hj'
  rw [stackLinear_energy]
  exact moderate_scaled hd' hn'.le (by unfold W; positivity) hs hs'
    (hj j hj').1 (hj j hj').2

end TruthMines.Results.ProgressionColors.Mixing
