import TruthMines.OrbitReset.AdaptiveTransfer

/-!
# Subcubic synchronization with sparse adaptive orbit capture

A bounded number of comparable permutation orbits may pass states
through a single portal at a time. If each round of cost O(n) can
protect the occupied receiving states while sending one more state,
the short-fiber bound propagates without assuming a dense letter.
-/

open Finset TruthMines.CernyCubicResetBound TruthMines.TransitiveReset
open TruthMines.SubcubicSynchronization

namespace TruthMines.OrbitReset

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {r : ℕ} {o : Q → Fin r}

private def captureScale (e q l C : ℕ) := 2*C*(q*l+e)

private def captureDensity (e q l C : ℕ) := 2*captureScale e q l C

private def captureCut (e q l C : ℕ) := transferCut (captureDensity e q l C) q C

private lemma capture_step {e q l C T : ℕ} {i j : Fin r}
    (ho : Classifies (forward A) o) (he : 0 < e) (hq : 0 < q) (hl : 0 < l)
    (hC : 0 < C)
    (hK : captureDensity e q l C ≤ Fintype.card Q)
    (hn : captureCut e q l C ≤ Fintype.card Q)
    (hi : Fintype.card Q ≤ e*#(shade o i)) (hj : Fintype.card Q ≤ e*#(shade o j))
    (h : AdaptiveCapture A (shade o i) (shade o j) (l*Fintype.card Q) #(shade o j))
    (hI : OnOrbitFiber A o i (T+2*(Fintype.card Q^2/q)) C) :
    OnOrbitFiber A o j T (transferCount (captureDensity e q l C) C) := by
  let n := Fintype.card Q
  let K := captureScale e q l C
  let g := n/K
  let t := n/(q*l)
  have hpos : 0 < K := by unfold K captureScale; positivity
  have hkg : g*K ≤ n := Nat.div_mul_le_self _ _
  have hqC : C*(q*l) ≤ K := by
    unfold K captureScale
    calc
      _ ≤ C*(q*l+e) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      _ ≤ _ := by ring_nf; omega
  have heC : e*C ≤ K := by
    unfold K captureScale
    rw [Nat.mul_comm e C]
    calc
      _ ≤ C*(q*l+e) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      _ ≤ _ := by ring_nf; omega
  have hCt : C*g ≤ t := (Nat.le_div_iff_mul_le (Nat.mul_pos hq hl)).2 (by
    calc
      _ = g*(C*(q*l)) := by ring
      _ ≤ g*K := Nat.mul_le_mul_left _ hqC
      _ ≤ n := hkg)
  have hi' : C*g ≤ #(shade o i) := by
    apply Nat.le_of_mul_le_mul_left _ he
    calc
      _ = g*(e*C) := by ring
      _ ≤ g*K := Nat.mul_le_mul_left _ heC
      _ ≤ n := hkg
      _ ≤ _ := hi
  have hj' : g ≤ #(shade o j) := by
    apply Nat.le_of_mul_le_mul_left _ he
    calc
      _ = g*e := Nat.mul_comm _ _
      _ ≤ g*K := Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right _ hC).trans heC)
      _ ≤ n := hkg
      _ ≤ _ := hj
  have hg : n ≤ (2*K)*g := by
    have hn' : 2*K ≤ n := hK
    have hgpos := (Nat.le_div_iff_mul_le hpos).2 (show 1*K ≤ n by omega)
    have hnlt : n < (g+1)*K := by
      have hm := Nat.mod_add_div n K
      have hr := Nat.mod_lt n hpos
      change n % K + K*g = n at hm
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm g K]
      omega
    have hm : (g+1)*K ≤ g*(2*K) := by
      calc
        _ ≤ (2*g)*K := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    exact (hnlt.trans_le hm).le.trans_eq (Nat.mul_comm _ _)
  have htt : t*(l*n) ≤ n^2/q := by
    apply (Nat.le_div_iff_mul_le hq).2
    calc
      _ = (t*(q*l))*n := by ring
      _ ≤ n*n := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = n^2 := by ring
  have h' : AdaptiveCapture A (shade o i) (shade o j) (l*n) g :=
    fun U hU hcard => h U hU (hcard.trans_le hj')
  have hT : OnOrbitFiber A o i (T+n^2/q+t*(l*n)) C :=
    fun w y hw => hI w y (hw.trans (by change T+n^2/q+t*(l*n) ≤ T+2*(n^2/q); omega))
  have hdensity : 0 < captureDensity e q l C := by unfold captureDensity; change 0 < 2*K; positivity
  have hh := adaptive_fiber_transfer ho hC hdensity hq h' hT (le_min hCt hi')
    ((card_le_univ (shade o j)).trans hg) hn
  exact fun w y hw => (hh w y hw).trans (Nat.sub_le _ _)


inductive CapturePath (A : Automaton Q α) (o : Q → Fin r) (L : ℕ) (i : Fin r) :
    ℕ → Fin r → Prop
  | nil : CapturePath A o L i 0 i
  | step {j k : Fin r} {t : ℕ} :
      CapturePath A o L i t j → (shade o j).Nonempty →
      AdaptiveCapture A (shade o j) (shade o k) L #(shade o k) →
      CapturePath A o L i (t+1) k

def AdaptiveLinks (A : Automaton Q α) (r e l : ℕ) : Prop :=
  ∃ o : Q → Fin r, Classifies (forward A) o ∧
    (∀ x, Fintype.card Q ≤ e*#(shade o (o x))) ∧
    ∀ x y, ∃ t ≤ r, CapturePath A o (l*Fintype.card Q) (o x) t (o y)

private def adaptiveBudget (e q l C : ℕ) : ℕ → ℕ
  | 0 => C
  | t+1 =>
    let B := adaptiveBudget e q l C t
    transferCount (captureDensity e q l B) B

private lemma adaptiveBudget_mono {e q l C : ℕ} (he : 0 < e) (hC : 0 < C)
    {i j : ℕ} (hij : i ≤ j) : adaptiveBudget e q l C i ≤ adaptiveBudget e q l C j := by
  have hpos (t : ℕ) : 0 < adaptiveBudget e q l C t := by
    induction t with
    | zero => exact hC
    | succ t ih => simp only [adaptiveBudget,transferCount,captureDensity,captureScale]; positivity
  induction hij with
  | refl => exact le_rfl
  | @step t _ ih =>
    refine ih.trans ?_
    rw [adaptiveBudget,transferCount]
    have hp : 0 < captureDensity e q l (adaptiveBudget e q l C t) := by
      have := hpos t
      unfold captureDensity captureScale
      positivity
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ hp)

private lemma path_adaptive_fibers {e q l C T : ℕ} {i j : Fin r} {t : ℕ}
    (ho : Classifies (forward A) o) (he : 0 < e) (hq : 0 < q) (hl : 0 < l)
    (hC : 0 < C)
    (hsize : ∀ x, Fintype.card Q ≤ e*#(shade o (o x)))
    (hp : CapturePath A o (l*Fintype.card Q) i t j)
    (hj : (shade o j).Nonempty)
    (hn : ∀ s < t,
      max (captureDensity e q l (adaptiveBudget e q l C s))
          (captureCut e q l (adaptiveBudget e q l C s)) ≤ Fintype.card Q)
    (hI : OnOrbitFiber A o i (T+t*(2*(Fintype.card Q^2/q))) C) :
    OnOrbitFiber A o j T (adaptiveBudget e q l C t) := by
  induction hp generalizing T with
  | nil => simpa [adaptiveBudget] using hI
  | @step j k s hs hnonJ he' ih =>
    let h := 2*(Fintype.card Q^2/q)
    have hI' : OnOrbitFiber A o i ((T+h)+s*h) C := by
      convert hI using 1
      simp only [h,Nat.succ_mul]
      ac_rfl
    have hnonJ' := hnonJ
    obtain ⟨x,hx⟩ := hnonJ
    obtain ⟨y,hy⟩ := hj
    have hJ := ih (T := T+h) hnonJ' (fun p hp => hn p (by omega)) hI'
    have hpos : 0 < adaptiveBudget e q l C s := hC.trans_le (adaptiveBudget_mono he hC (Nat.zero_le _))
    have hszI := hsize x
    have hszJ := hsize y
    rw [mem_shade.mp hx] at hszI
    rw [mem_shade.mp hy] at hszJ
    exact capture_step ho he hq hl hpos ((le_max_left ..).trans (hn s (by omega)))
      ((le_max_right ..).trans (hn s (by omega))) hszI hszJ he' hJ


private lemma total_adaptive_fibers {e q l C : ℕ}
    (ho : Classifies (forward A) o) (he : 0 < e) (hq : 0 < q) (hl : 0 < l) (hC : 0 < C)
    (hsize : ∀ x, Fintype.card Q ≤ e*#(shade o (o x)))
    (hp : ∀ x y, ∃ t ≤ r, CapturePath A o (l*Fintype.card Q) (o x) t (o y))
    (hn : ∀ s < r,
      max (captureDensity e q l (adaptiveBudget e q l C s))
          (captureCut e q l (adaptiveBudget e q l C s)) ≤ Fintype.card Q)
    {x : Q}
    (hI : OnOrbitFiber A o (o x) (1+r*(2*(Fintype.card Q^2/q))) C) :
    BoundedFibers A (r*adaptiveBudget e q l C r) := by
  intro a y
  have all (j : Fin r) : #(A.preimage {y} [a] ∩ shade o j) ≤ adaptiveBudget e q l C r := by
    by_cases hj : (shade o j).Nonempty
    · obtain ⟨z,hz⟩ := hj
      obtain ⟨t,ht,hp⟩ := hp x z
      rw [← mem_shade.mp hz]
      have hpath := path_adaptive_fibers (T := 1) ho he hq hl hC hsize hp ⟨z,mem_shade.mpr rfl⟩
        (fun s hs => hn s (hs.trans_le ht))
        (fun w z hw => hI w z (hw.trans (by gcongr)))
      exact (hpath [a] y (by rfl)).trans (adaptiveBudget_mono he hC ht)
    · simp [not_nonempty_iff_eq_empty.mp hj]
  have he : A.preimage {y} [a] = univ.biUnion
      (fun j : Fin r => A.preimage {y} [a] ∩ shade o j) := by
    ext x
    simp only [mem_biUnion,mem_univ,true_and,mem_inter,mem_shade]
    exact ⟨fun hx => ⟨o x,hx,rfl⟩,fun ⟨_,hx,_⟩ => hx⟩
  rw [he]
  exact card_biUnion_le.trans ((sum_le_sum (fun j _ => all j)).trans (by simp))

private def scale (b : ℕ) := 2*(4*((2:ℕ)^(4*b))^2+4*b+8)

private def price (r k D : ℕ) := (2*r+7)*(D^2+4)*variationBound k

private lemma price_time {r k D n : ℕ} (hk : 0 < k) (hn : price r k D ≤ n) :
    0 < price r k D ∧
    4 * variationBound k * ((n+(r+2)*(n^2/price r k D+1))+1) ≤ n^2 ∧
    D^2 * variationBound k * ((n+(r+2)*(n^2/price r k D+1))+1) ≤ n^2 := by
  let q := price r k D
  have hq : 0 < q := by unfold q price variationBound; positivity
  have hnq : q ≤ n := hn
  have hqnn : q*n ≤ n^2 := by rw [sq]; gcongr
  have hqn : q ≤ n^2 := hqnn.trans' (Nat.le_mul_of_pos_right _ (hq.trans_le hnq))
  have hm : q*(n^2/q) ≤ n^2 := Nat.mul_div_le _ _
  have hb : q*(n+(r+2)*(n^2/q+1)+1) ≤ (2*r+7)*n^2 := by
    calc
      _ = q*n+(r+2)*(q*(n^2/q)+q)+q := by ring
      _ ≤ n^2+(r+2)*(n^2+n^2)+n^2 := by gcongr
      _ ≤ _ := by linarith only [Nat.zero_le (n^2)]
  have hf : ((D^2+4)*variationBound k)*(n+(r+2)*(n^2/q+1)+1) ≤ n^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*r+7)
    rw [show q = (2*r+7)*((D^2+4)*variationBound k) by unfold q price; ring] at hb ⊢
    simpa [Nat.mul_assoc] using hb
  refine ⟨hq,?_,?_⟩
  · exact ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 4 ≤ D^2+4)))).trans hf
  · exact ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : D^2 ≤ D^2+4)))).trans hf


private def massCap (k : ℕ) := scale (10*k)*height k

private def adaptiveLimit (r e l k : ℕ) :=
  let b := 10*k
  let q := price (2*r) k (scale b)
  50*k + q + cut b (massCap k) q + cut (4*b) (massCap k) q +
    (Finset.range r).sup (fun s =>
      let C := adaptiveBudget e q l (4*b-1) s
      max (captureDensity e q l C) (captureCut e q l C))

private lemma adaptive_bounded_of_slow [Nonempty Q] {e l k : ℕ} {S : Finset Q}
    (hc : A.IsStronglyConnected) (he : 0 < e) (hl₀ : 0 < l) (hk : 0 < k)
    (hD : AdaptiveLinks A r e l) (hn : adaptiveLimit r e l k ≤ Fintype.card Q)
    (hs : Fintype.card Q ≤ k*#S) (H : Slow A k S) :
    BoundedFibers A (r*adaptiveBudget e (price (2*r) k (scale (10*k))) l (4*(10*k)-1) r) := by
  let b := 10*k
  let D := scale b
  let q := price (2*r) k D
  let n := Fintype.card Q
  let L := n+(2*r+2)*(n^2/q+1)
  have hn' : 0 < n := Fintype.card_pos
  change 50*k + q + cut b (massCap k) q + cut (4*b) (massCap k) q +
    (Finset.range r).sup (fun s => max (captureDensity e q l (adaptiveBudget e q l (4*b-1) s)) (captureCut e q l (adaptiveBudget e q l (4*b-1) s))) ≤ n at hn
  obtain ⟨hq,hl,ht⟩ := price_time (r := 2*r) (D := D) hk (show q ≤ n by omega)
  obtain ⟨p,w,J,T,_⟩ := H.balanced hk (by omega) hs hl
  have he : J.Nonempty := by
    have hh := T.many
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,mul_zero] at hh
    exact hn'.not_ge hh
  obtain ⟨j,hj⟩ := he
  let F := A.preimage {j} w
  let z := push A p w j
  have hDpos : 0 < D := by unfold D scale; positivity
  have hDr : (0:ℝ) < D := by exact_mod_cast hDpos
  have ha : Nearly A F (fun x => D*p x) (D*z) L := by
    intro v hv
    have hw := accuracy hn' hv ht (T.variation _ hj v hv)
    rw [push_preimage] at hw
    rw [← mul_sum]
    exact hw
  have hp (x) : 0 ≤ D*p x := mul_nonneg hDr.le (T.nonneg x)
  have hF : F.Nonempty := by
    by_contra hf
    have hh := (T.load j hj).1
    have hu : z = ∑ x ∈ F, p x := push_preimage A p [] w j |>.trans (by rw [empty_pull])
    rw [not_nonempty_iff_eq_empty.mp hf,sum_empty] at hu
    change 1/2 < z at hh
    linarith only [hu,hh]
  have hm : (D:ℝ)*z+1 ≤ (massCap k:ℝ) := by
    have h := (T.load j hj).2
    have hheight : z+1 ≤ (height k:ℝ) := by unfold height; push_cast; linarith only [h]
    have hD₁ : (1:ℝ) ≤ D := by exact_mod_cast hDpos
    unfold massCap
    rw [Nat.cast_mul]
    change (D:ℝ)*z+1 ≤ D*height k
    linarith only [mul_le_mul_of_nonneg_left hheight hDr.le,hD₁]
  have hpC x : (D:ℝ)*p x ≤ massCap k := (ha.bound hc (by unfold L; omega) hp hF x).trans hm
  obtain ⟨o,ho,hsize,hpaths⟩ := hD
  have hz : 4*((2:ℝ)^(4*b))^2 + 4*b + 8 ≤ (D:ℝ)*z := by
    have h := mul_lt_mul_of_pos_left (T.load j hj).1 hDr
    change D*(1/2:ℝ) < D*z at h
    have he : (D:ℝ)*(1/2) = 4*((2:ℝ)^(4*b))^2 + 4*b + 8 := by
      unfold D scale
      push_cast
      ring
    exact he ▸ h.le
  have hroom : 1+r*(2*(n^2/q))+n+n^2/q ≤ L := by
    unfold L
    rw [show (2*r+2)*(n^2/q+1) = r*(2*(n^2/q))+2*r+2*(n^2/q+1) by ring]
    omega
  obtain ⟨x,_,hx⟩ := seed_orbit (b := b) (q := q) (C := massCap k)
    (T := 1+r*(2*(n^2/q))) hc ho (by unfold b; omega) hq
    (by unfold massCap scale height; positivity) (by omega) (by omega)
    (T.small j hj) hp hpC hz (fun v hv => ha v (hv.trans hroom))
  refine total_adaptive_fibers ho he hq hl₀ (show 0 < 4*b-1 by unfold b; omega) hsize hpaths (fun s hs => ?_) hx
  exact (Finset.le_sup (f := fun s => max (captureDensity e q l (adaptiveBudget e q l (4*b-1) s)) (captureCut e q l (adaptiveBudget e q l (4*b-1) s)))
    (mem_range.mpr hs)).trans (by omega)




lemma AdaptiveLinks.strong {e l : ℕ} (H : AdaptiveLinks A r e l) : A.IsStronglyConnected := by
  obtain ⟨o,ho,_,hp⟩ := H
  intro x y
  obtain ⟨t,_,hxy⟩ := hp x y
  have reach {t j} (h : CapturePath A o (l*Fintype.card Q) (o x) t j) :
      ∀ z, o z = j → ∃ w, A.eval x w = z := by
    induction h with
    | nil =>
      intro z hz
      obtain ⟨w,hw⟩ := (ho x z).mp hz.symm
      exact ⟨w.map Subtype.val,by rwa [forward_eval]⟩
    | @step j k t h hn he ih =>
      intro z hz
      by_cases heq : j = k
      · exact ih z (hz.trans heq.symm)
      obtain ⟨p,hp⟩ := hn
      have hpj := mem_shade.mp hp
      obtain ⟨w,hw⟩ := ih p hpj
      have hpk : p ∉ shade o k := by
        intro hp'
        exact heq (hpj.symm.trans (mem_shade.mp hp'))
      have hs : ({p} : Finset Q) ⊆ shade o j ∪ shade o k :=
        singleton_subset_iff.mpr (mem_union_left _ hp)
      have hi : #(({p} : Finset Q) ∩ shade o k) < #(shade o k) := by
        rw [singleton_inter_of_notMem hpk,card_empty]
        exact card_pos.mpr ⟨z,mem_shade.mpr hz⟩
      obtain ⟨u,_,hu,_,_⟩ := he _ hs hi p (by simp [hp])
      obtain ⟨v,hv⟩ := (ho (A.eval p u) z).mp ((mem_shade.mp hu).trans hz.symm)
      exact ⟨w++u++v.map Subtype.val,by simpa [hw,← forward_eval] using hv⟩
  exact reach hxy y rfl

universe u v

/-- Sparse adaptive gates suffice for subcubic reset in comparable
permutation orbits. Each round costs at most a fixed multiple of n;
previously captured labels must stay in the receiving orbit. -/
theorem adaptive_orbit_subcubic (r e l m : ℕ)
    (he : 0 < e) (hl : 0 < l) (hm : 0 < m) :
    ∃ N : ℕ, ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] [Nonempty Q]
      (A : Automaton Q α), N ≤ Fintype.card Q → AdaptiveLinks A r e l →
      A.IsSynchronizing → m*A.resetThreshold ≤ Fintype.card Q^3 := by
  let k := 2*m
  let B := r*adaptiveBudget e (price (2*r) k (scale (10*k))) l (4*(10*k)-1) r
  obtain ⟨N,hN⟩ := orbit_subcubic r B m hm
  refine ⟨max N (adaptiveLimit r e l k),?_⟩
  intro Q α _ _ _ A hn hA hs
  by_cases hf : BoundedFibers A B
  · obtain ⟨o,ho,_⟩ := hA
    exact hN A ((le_max_left ..).trans hn) ⟨o,ho⟩ hf hs
  · have hh : k*A.resetThreshold ≤ 2*Fintype.card Q^3 := by
      apply bound_of_no_slow hs
      intro S hS hSlow
      exact hf (adaptive_bounded_of_slow hA.strong he hl (by unfold k; omega) hA
        ((le_max_right ..).trans hn) hS hSlow)
    unfold k at hh
    linarith

end TruthMines.OrbitReset
