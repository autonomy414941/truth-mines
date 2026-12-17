import TruthMines.OrbitReset.Reset

open Finset TruthMines.CernyCubicResetBound TruthMines.TransitiveReset
open TruthMines.SubcubicSynchronization

namespace TruthMines.OrbitReset

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {r : ℕ} {o : Q → Fin r}

def OnOrbitFiber (A : Automaton Q α) (o : Q → Fin r) (i : Fin r) (T C : ℕ) :=
  ∀ (w : List α) (y : Q), w.length ≤ T →
    #((A.preimage {y} w) ∩ shade o i) ≤ C

private lemma pull_subset (w : List (Letter A)) (X Y : Finset Q)
    (h : X ⊆ Y) : (backward A).image X w ⊆ (backward A).image Y w := by
  intro x hx
  rw [Automaton.mem_image] at hx ⊢
  obtain ⟨s, hs, he⟩ := hx
  exact ⟨s, h hs, he⟩

lemma orbit_fiber_transfer {i j : Fin r} {T h C K : ℕ} {a : List α}
    (hK : 0 < K) (hI : OnOrbitFiber A o i (T + h + a.length) C)
    (placement : ∀ X ⊆ shade o j, #X = K → ∃ v : List (Letter A),
      v.length ≤ h ∧ C < #((backward A).image X v ∩ A.image (shade o i) a)) :
    OnOrbitFiber A o j T (K-1) := by
  intro w y hw
  by_contra! hsize
  let Y := A.preimage {y} w
  have hYK : K ≤ #(Y ∩ shade o j) := by
    change K - 1 < #(Y ∩ shade o j) at hsize
    omega
  obtain ⟨X, hX, hcard⟩ := exists_subset_card_eq hYK
  obtain ⟨v, hv, hbig⟩ := placement X (hX.trans inter_subset_right) hcard
  let u := v.reverse.map Subtype.val ++ w
  have hu : (a++u).length ≤ T+h+a.length := by
    simp only [u,List.length_append,List.length_reverse,List.length_map]
    omega
  let Z := A.preimage {y} (a++u) ∩ shade o i
  have hb : #Z ≤ C := hI _ _ hu
  apply (not_lt_of_ge hb)
  have hsub : (backward A).image X v ∩ A.image (shade o i) a ⊆ Z.image (fun x => A.eval x a) := by
    intro s hs
    have ha := (mem_inter.mp hs).2
    rw [Automaton.mem_image] at ha
    obtain ⟨x, hx, he⟩ := ha
    refine mem_image.mpr ⟨x, ?_, he⟩
    have hm := pull_subset v X Y (hX.trans inter_subset_left) (mem_inter.mp hs).1
    have hp : s ∈ A.preimage {y} u := by
      unfold u
      rwa [pullback]
    exact mem_inter.mpr ⟨by simpa [Automaton.mem_preimage, he] using hp, hx⟩
  exact hbig.trans_le ((card_le_card hsub).trans card_image_le)


lemma dense_placement (ho : Classifies (forward A) o)
    (d q C : ℕ) (hd : 0 < d) (hq : 0 < q) {j : Fin r}
    {D X : Finset Q} (hD : D ⊆ shade o j) (hX : X ⊆ shade o j)
    (hden : #(shade o j) ≤ d*#D)
    (hcard : #X = d*(C+2))
    (hn : cut (d*(C+2)) ((2^(d*(C+2)))^2) q ≤ Fintype.card Q) :
    ∃ v : List (Letter A), q*v.length ≤ Fintype.card Q^2 ∧
      C < #((backward A).image X v ∩ D) := by
  let K := d*(C+2)
  let E := (2^K)^2
  have hK : 0 < K := by dsimp [K]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hEr : (0:ℚ) < E := by exact_mod_cast hE
  let f (x : Q) : ℚ := if x ∈ D then E else 0
  have hf x : 0 ≤ f x ∧ f x ≤ E := by
    dsimp [f]
    split
    · exact ⟨hEr.le,le_rfl⟩
    · exact ⟨le_rfl,hEr.le⟩
  have hsum (U : Finset Q) : ∑ x ∈ U, f x = (#(U ∩ D):ℚ)*E := by
    classical
    rw [← nsmul_eq_mul, ← sum_const]
    have hi : U ∩ D = U.filter (· ∈ D) := by ext; simp
    rw [hi, sum_filter]
  by_contra! he
  have h := average_upper (backward_perm A) (backwards ho) hq hK hE hn hcard.le hf
    (z := C*(E:ℚ)) (by
      intro v hv
      rw [hsum]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast he v hv) hEr.le)
  have hJ : (0:ℚ) < #(shade o j) := by
    have hXp : 0 < #X := by rw [hcard]; exact hK
    obtain ⟨x,hx⟩ := card_pos.mp hXp
    exact_mod_cast card_pos.mpr ⟨x,hX hx⟩
  have hmean : (E:ℚ)/d ≤ mean o f j := by
    rw [mean,hsum,inter_eq_right.mpr hD,div_le_div_iff₀ (by exact_mod_cast hd) hJ]
    have hn' : (#(shade o j):ℚ) ≤ d*#D := by exact_mod_cast hden
    nlinarith only [mul_le_mul_of_nonneg_left hn' hEr.le]
  have hB := sum_le_sum (s := X) (f := fun _ => (E:ℚ)/d)
    (g := fun x => mean o f (o x)) (fun x hx => by rw [mem_shade.mp (hX hx)]; exact hmean)
  rw [sum_const,nsmul_eq_mul,hcard] at hB
  have hcast : ((2:ℚ)^K)^2 = E := by norm_cast
  rw [hcast] at h
  push_cast at hB
  have hdn : (d:ℚ) ≠ 0 := by positivity
  have heq : (d:ℚ)*((C:ℚ)+2)*((E:ℚ)/d) = (C+2)*E := by field_simp
  rw [heq] at hB
  nlinarith only [h,hB,hEr]



/-- A single balanced small test gives one orbit on which all short
fibers are bounded. The approximation used here is independent of
the final bound needed by the bounded-fiber theorem. -/
lemma seed_orbit {F : Finset Q} {p : Q → ℝ} {z : ℝ} {b q C T : ℕ}
    (hc : A.IsStronglyConnected) (ho : Classifies (forward A) o) (hb : 0 < b) (hq : 0 < q) (hC : 0 < C)
    (hn₁ : cut b C q ≤ Fintype.card Q)
    (hn₂ : cut (4*b) C q ≤ Fintype.card Q)
    (hF : #F ≤ b)
    (hp : ∀ x, 0 ≤ p x) (hpC : ∀ x, p x ≤ C)
    (hz : 4*((2:ℝ)^(4*b))^2 + 4*b + 8 ≤ z)
    (H : Nearly A F p z (T + Fintype.card Q + Fintype.card Q^2/q)) :
    ∃ x ∈ F, OnOrbitFiber A o (o x) T (4*b-1) := by
  let f (x : Q) : ℚ := ⌊p x⌋₊
  let Z : ℚ := ⌊z⌋₊
  have hf (x : Q) : 0 ≤ f x ∧ f x ≤ C :=
    ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (Nat.floor_le_of_le (hpC x))⟩
  have hz₀ : 0 ≤ z := (by positivity : 0 ≤ 4*((2:ℝ)^(4*b))^2 + 4*b + 8).trans hz
  have hconst : 4*((2:ℚ)^(4*b))^2+4*b+7 ≤ Z := by
    have h := Nat.lt_floor_add_one z
    have hn : 4*((2:ℕ)^(4*b))^2+4*b+7 ≤ ⌊z⌋₊ := by
      exact_mod_cast (show 4*((2:ℝ)^(4*b))^2+4*b+7 ≤ (↑⌊z⌋₊:ℝ) by linarith)
    dsimp [Z]
    exact_mod_cast hn
  have wordlen (v : List (Letter A)) (hv : q*v.length ≤ Fintype.card Q^2) :
      v.length ≤ Fintype.card Q^2/q := by
    apply (Nat.le_div_iff_mul_le hq).2
    simpa [mul_comm] using hv
  have hlow := average_lower (backward_perm A) (backwards ho) hq hb hC hn₁ hF hf
    (z := Z-b-1) (by
      intro v hv
      let w := v.reverse.map Subtype.val
      have hw := H w (by
        have h := wordlen v hv
        simp only [w,List.length_map,List.length_reverse]
        omega)
      have he : A.preimage F w = (backward A).image F v := by
        simpa [w,empty_pull] using pullback A F v []
      rw [he] at hw
      have hsize := (backward_perm A).card F v
      have h1 := sum_le_sum (s := (backward A).image F v)
        (fun x _ => (Nat.lt_floor_add_one (p x)).le)
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,hsize] at h1
      have h2 : (↑⌊z⌋₊:ℝ) ≤ (∑ x ∈ (backward A).image F v, (↑⌊p x⌋₊:ℝ))+b+1 := by
        linarith only [h1,hw.1,Nat.floor_le hz₀,(Nat.cast_le (α := ℝ)).mpr hF]
      rw [sub_le_iff_le_add,sub_le_iff_le_add,add_right_comm]
      dsimp [f,Z]
      exact_mod_cast h2)
  have hbq : (0:ℚ) < b := by exact_mod_cast hb
  have hpow : ((2:ℚ)^b)^2 ≤ ((2:ℚ)^(4*b))^2 := by
    gcongr <;> (first | omega | norm_num)
  have hs : Z/2 < ∑ x ∈ F, mean o f (o x) := by linarith only [hlow,hpow,hconst,hbq,show 0 ≤ ((2:ℚ)^(4*b))^2 by positivity]
  obtain ⟨x,hx,hxmean⟩ : ∃ x ∈ F, Z/(2*b) ≤ mean o f (o x) := by
    by_contra! h
    have hf' := sum_le_sum (s := F) (f := fun x => mean o f (o x))
      (g := fun _ => Z/(2*b)) (fun x hx => (h x hx).le)
    rw [sum_const,nsmul_eq_mul] at hf'
    have hzq : 0 ≤ Z := Nat.cast_nonneg _
    have h2 : ((#F:ℚ)*(Z/(2*b))) ≤ Z/2 := by
      calc
        _ ≤ b*(Z/(2*b)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hF) (by positivity)
        _ = _ := by field_simp
    exact hs.not_ge (hf'.trans h2)
  refine ⟨x,hx,?_⟩
  intro u y hu
  by_contra! hbad
  have hsz : 4*b ≤ #(A.preimage {y} u ∩ shade o (o x)) := by omega
  obtain ⟨Y,hY,hYc⟩ := exists_subset_card_eq hsz
  obtain ⟨f₀,hf₀⟩ := (show F.Nonempty from ⟨x,hx⟩)
  obtain ⟨t,ht,hte⟩ := A.exists_word_le_pred_card hc y f₀
  have hinc : Y ⊆ A.preimage F (u++t) := by
    intro s hs
    have hu' : A.eval s u = y := by
      simpa using (mem_inter.mp (hY hs)).1
    exact A.mem_preimage.mpr (by simpa [hu',hte] using hf₀)
  have hupper := average_upper (backward_perm A) (backwards ho) hq (show 0 < 4*b by omega)
    hC hn₂ hYc.le hf (z := Z+2) (by
      intro v hv
      let w := v.reverse.map Subtype.val ++ (u++t)
      have hw := H w (by
        have h := wordlen v hv
        simp only [w,List.length_append,List.length_map,List.length_reverse]
        omega)
      have hi := pull_subset v Y _ hinc
      have he : A.preimage F w = (backward A).image (A.preimage F (u++t)) v :=
        pullback A F v (u++t)
      rw [← he] at hi
      have hs := sum_le_sum_of_subset_of_nonneg hi (fun s _ _ => hp s)
      have hfl := sum_le_sum (s := (backward A).image Y v) (fun s _ => Nat.floor_le (hp s))
      have hc' : (∑ s ∈ (backward A).image Y v, (↑⌊p s⌋₊:ℝ)) ≤ ↑⌊z⌋₊+2 := by
        linarith only [hfl,hs,hw.2,Nat.lt_floor_add_one z]
      dsimp [f,Z]
      exact_mod_cast hc')
  have hm : (∑ y ∈ Y, mean o f (o y)) = (4*(b:ℚ))*mean o f (o x) := by
    have hcon (y) (hy : y ∈ Y) : mean o f (o y) = mean o f (o x) := by
      rw [mem_shade.mp (mem_inter.mp (hY hy)).2]
    rw [sum_congr rfl hcon,sum_const,nsmul_eq_mul,hYc]
    push_cast
    rfl
  rw [hm] at hupper
  have hZ2 : 2*Z ≤ (4*(b:ℚ))*mean o f (o x) := by
    have he : (4*(b:ℚ))*(Z/(2*b)) = 2*Z := by field_simp; ring
    rw [← he]
    exact mul_le_mul_of_nonneg_left hxmean (by positivity)
  linarith only [hupper,hZ2,hconst,show 0 ≤ ((2:ℚ)^(4*b))^2 by positivity,Nat.cast_nonneg (α := ℚ) b]

def DenseEdge (A : Automaton Q α) (o : Q → Fin r) (d : ℕ) (i j : Fin r) :=
  ∃ a : α, #(shade o j) ≤ d * #(A.image (shade o i) [a] ∩ shade o j)

def transferCount (d C : ℕ) : ℕ := d*(C+2)

def transferCut (d q C : ℕ) := cut (transferCount d C) ((2^(transferCount d C))^2) q

lemma dense_edge_transfer {d q C T : ℕ} {i j : Fin r}
    (ho : Classifies (forward A) o) (hd : 0 < d) (hq : 0 < q)
    (hn : transferCut d q C ≤ Fintype.card Q)
    (he : DenseEdge A o d i j)
    (hI : OnOrbitFiber A o i (T+Fintype.card Q^2/q+1) C) :
    OnOrbitFiber A o j T (transferCount d C-1) := by
  obtain ⟨a,ha⟩ := he
  apply orbit_fiber_transfer (a := [a]) (h := Fintype.card Q^2/q)
    (hK := (by unfold transferCount; positivity : 0 < transferCount d C)) hI
  intro X hX hcard
  obtain ⟨v,hv,hh⟩ := dense_placement ho d q C hd hq inter_subset_right hX ha hcard hn
  have hl := (Nat.le_div_iff_mul_le hq).mpr (by simpa [mul_comm] using hv :
    v.length*q ≤ Fintype.card Q^2)
  exact ⟨v,hl,hh.trans_le (card_le_card (inter_subset_inter (Subset.rfl) inter_subset_left))⟩


inductive DensePath (A : Automaton Q α) (o : Q → Fin r) (d : ℕ) (i : Fin r) :
    ℕ → Fin r → Prop
  | nil : DensePath A o d i 0 i
  | step {j k : Fin r} {t : ℕ} :
      DensePath A o d i t j → DenseEdge A o d j k → DensePath A o d i (t+1) k

def transferBudget (d C : ℕ) : ℕ → ℕ
  | 0 => C
  | t+1 => transferCount d (transferBudget d C t)

lemma transferBudget_mono {d C : ℕ} (hd : 0 < d) {i j : ℕ} (hij : i ≤ j) :
    transferBudget d C i ≤ transferBudget d C j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans ?_
    rw [transferBudget]
    unfold transferCount
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ hd)

lemma path_fibers {d q C T : ℕ} {i j : Fin r} {t : ℕ}
    (ho : Classifies (forward A) o) (hd : 0 < d) (hq : 0 < q)
    (hp : DensePath A o d i t j)
    (hn : ∀ s < t, transferCut d q (transferBudget d C s) ≤ Fintype.card Q)
    (hI : OnOrbitFiber A o i (T+t*(Fintype.card Q^2/q+1)) C) :
    OnOrbitFiber A o j T (transferBudget d C t) := by
  induction hp generalizing T with
  | nil => simpa [transferBudget] using hI
  | @step j k s hs he ih =>
    let h := Fintype.card Q^2/q+1
    have hI' : OnOrbitFiber A o i ((T+h)+s*h) C := by
      convert hI using 1
      simp only [h,Nat.succ_mul]
      ac_rfl
    have hJ := ih (T := T+h) (fun p hp => hn p (by omega)) hI'
    have hK := dense_edge_transfer ho hd hq (hn s (by omega)) he
      (show OnOrbitFiber A o j (T+Fintype.card Q^2/q+1) _ from by simpa [h,Nat.add_assoc] using hJ)
    intro w y hw
    exact (hK w y hw).trans (by rw [transferBudget]; omega)


def DenseLinks (A : Automaton Q α) (r d : ℕ) : Prop :=
  ∃ o : Q → Fin r, Classifies (forward A) o ∧
    ∀ x y, ∃ t ≤ r, DensePath A o d (o x) t (o y)

private lemma all_fibers_from_paths {d q C : ℕ}
    (ho : Classifies (forward A) o) (hd : 0 < d) (hq : 0 < q)
    (hp : ∀ x y, ∃ t ≤ r, DensePath A o d (o x) t (o y))
    (hn : ∀ s < r, transferCut d q (transferBudget d C s) ≤ Fintype.card Q)
    {x : Q}
    (hI : OnOrbitFiber A o (o x) (1+r*(Fintype.card Q^2/q+1)) C) :
    BoundedFibers A (r*transferBudget d C r) := by
  intro a y
  have all (j : Fin r) : #(A.preimage {y} [a] ∩ shade o j) ≤ transferBudget d C r := by
    by_cases hj : (shade o j).Nonempty
    · obtain ⟨z,hz⟩ := hj
      obtain ⟨t,ht,hp⟩ := hp x z
      rw [← mem_shade.mp hz]
      have hpath := path_fibers (T := 1) ho hd hq hp
        (fun s hs => hn s (hs.trans_le ht))
        (fun w z hw => hI w z (hw.trans (by gcongr)))
      exact (hpath [a] y (by rfl)).trans (transferBudget_mono hd ht)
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

private def denseLimit (r d k : ℕ) :=
  let b := 10*k
  let q := price r k (scale b)
  50*k + q + cut b (massCap k) q + cut (4*b) (massCap k) q +
    (Finset.range r).sup (fun s => transferCut d q (transferBudget d (4*b-1) s))

private lemma dense_bounded_of_slow [Nonempty Q] {d k : ℕ} {S : Finset Q}
    (hc : A.IsStronglyConnected) (hd : 0 < d) (hk : 0 < k)
    (hD : DenseLinks A r d) (hn : denseLimit r d k ≤ Fintype.card Q)
    (hs : Fintype.card Q ≤ k*#S) (H : Slow A k S) :
    BoundedFibers A (r*transferBudget d (4*(10*k)-1) r) := by
  let b := 10*k
  let D := scale b
  let q := price r k D
  let n := Fintype.card Q
  let L := n+(r+2)*(n^2/q+1)
  have hn' : 0 < n := Fintype.card_pos
  change 50*k + q + cut b (massCap k) q + cut (4*b) (massCap k) q +
    (Finset.range r).sup (fun s => transferCut d q (transferBudget d (4*b-1) s)) ≤ n at hn
  obtain ⟨hq,hl,ht⟩ := price_time (r := r) (D := D) hk (show q ≤ n by omega)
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
  obtain ⟨o,ho,hpaths⟩ := hD
  have hz : 4*((2:ℝ)^(4*b))^2 + 4*b + 8 ≤ (D:ℝ)*z := by
    have h := mul_lt_mul_of_pos_left (T.load j hj).1 hDr
    change D*(1/2:ℝ) < D*z at h
    have he : (D:ℝ)*(1/2) = 4*((2:ℝ)^(4*b))^2 + 4*b + 8 := by
      unfold D scale
      push_cast
      ring
    exact he ▸ h.le
  have hroom : 1+r*(n^2/q+1)+n+n^2/q ≤ L := by
    unfold L
    rw [show (r+2)*(n^2/q+1) = r*(n^2/q+1)+2*(n^2/q+1) by ring]
    omega
  obtain ⟨x,_,hx⟩ := seed_orbit (b := b) (q := q) (C := massCap k)
    (T := 1+r*(n^2/q+1)) hc ho (by unfold b; omega) hq
    (by unfold massCap scale height; positivity) (by omega) (by omega)
    (T.small j hj) hp hpC hz (fun v hv => ha v (hv.trans hroom))
  refine all_fibers_from_paths ho hd hq hpaths (fun s hs => ?_) hx
  exact (Finset.le_sup (f := fun s => transferCut d q (transferBudget d (4*b-1) s))
    (mem_range.mpr hs)).trans (by omega)


lemma DenseLinks.strong {d : ℕ} (H : DenseLinks A r d) : A.IsStronglyConnected := by
  obtain ⟨o,ho,hp⟩ := H
  intro x y
  obtain ⟨t,_,hxy⟩ := hp x y
  have reach {t j} (h : DensePath A o d (o x) t j) :
      ∀ z, o z = j → ∃ w, A.eval x w = z := by
    induction h with
    | nil =>
      intro z hz
      obtain ⟨w,hw⟩ := (ho x z).mp hz.symm
      exact ⟨w.map Subtype.val,by rwa [forward_eval]⟩
    | @step j k t h he ih =>
      intro z hz
      obtain ⟨a,ha⟩ := he
      have hz' : z ∈ shade o k := mem_shade.mpr hz
      have hpos : 0 < #(A.image (shade o j) [a] ∩ shade o k) := by
        have hs := card_pos.mpr (show (shade o k).Nonempty from ⟨z,hz'⟩)
        exact Nat.pos_of_ne_zero (by intro h; rw [h,Nat.mul_zero] at ha; omega)
      obtain ⟨s,hs⟩ := card_pos.mp hpos
      have hs' := (mem_inter.mp hs).1
      rw [Automaton.mem_image] at hs'
      obtain ⟨p,hp,hpa⟩ := hs'
      obtain ⟨w,hw⟩ := ih p (mem_shade.mp hp)
      obtain ⟨v,hv⟩ := (ho s z).mp ((mem_shade.mp (mem_inter.mp hs).2).trans hz.symm)
      have hpa' : A.step p a = s := hpa
      exact ⟨w ++ [a] ++ v.map Subtype.val,by simpa [hw,hpa',← forward_eval] using hv⟩
  exact reach hxy y rfl

universe u v

/-- Uniformly subcubic reset for a bounded number of permutation
orbits connected by transfers of a fixed positive fraction of distinct
destinations. Individual letters may have unbounded fibers. -/
theorem dense_orbit_subcubic (r d m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    ∃ N : ℕ, ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] [Nonempty Q]
      (A : Automaton Q α), N ≤ Fintype.card Q → DenseLinks A r d →
        A.IsSynchronizing → m*A.resetThreshold ≤ Fintype.card Q^3 := by
  let k := 2*m
  let B := r*transferBudget d (4*(10*k)-1) r
  obtain ⟨N,hN⟩ := orbit_subcubic r B m hm
  refine ⟨max N (denseLimit r d k),?_⟩
  intro Q α _ _ _ A hn hD hs
  by_cases hf : BoundedFibers A B
  · obtain ⟨o,ho,_⟩ := hD
    exact hN A ((le_max_left ..).trans hn) ⟨o,ho⟩ hf hs
  · have hh : k*A.resetThreshold ≤ 2*Fintype.card Q^3 := by
      apply bound_of_no_slow hs
      intro S hS hSlow
      exact hf (dense_bounded_of_slow hD.strong hd (by unfold k; omega) hD
        ((le_max_right ..).trans hn) hS hSlow)
    unfold k at hh
    linarith

end TruthMines.OrbitReset
