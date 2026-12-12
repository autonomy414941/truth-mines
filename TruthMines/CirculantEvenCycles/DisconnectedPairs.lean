import TruthMines.CirculantEvenCycles.LargeStepOrders

/-!
# Connected examples requiring disconnected pairs

Use one unit step and a progression of multiples of a common divisor `t`.
This works in every degree `4r ≥ 8` and allows arbitrarily large `t`.
-/

set_option autoImplicit false

namespace TruthMines.CirculantEvenCycles

/-- The progression `1, t, 2t, ..., (2r-1)t`. -/
def progressionSteps (r t : ℕ) : Finset ℕ :=
  (Finset.range (2*r)).image fun j => if j = 0 then 1 else t*j

/-- For any common divisor `t` of both steps and the odd order, every colour class
in every local 3-ecd colouring uses at least four vertices in each residue modulo `t`. -/
theorem circulantFour_multiple_support {n t a b : ℕ} [NeZero n] (ho : Odd n)
    (htn : t ∣ n) (hta : t ∣ a) (htb : t ∣ b)
    (ha : 0 < a) (hab : a < b) (hb : 2*b < n)
    {f : Sym2 (ZMod n) → Fin 6} (hf : IsKEcdColoring (circulantFour n a b) 3 f)
    (c : Fin 3) : 4*t ≤ (classSupport (circulantFour n a b) f c).card := by
  obtain ⟨q, hq⟩ := htn
  obtain ⟨x, rfl⟩ := hta
  obtain ⟨y, rfl⟩ := htb
  have he := hq.symm
  have hp : 0 < t*q := he ▸ NeZero.pos n
  let : NeZero q := ⟨(Nat.pos_of_mul_pos_left hp).ne'⟩
  let : NeZero t := ⟨(Nat.pos_of_mul_pos_right hp).ne'⟩
  have hx : 0 < x := Nat.pos_of_mul_pos_left ha
  have hxy := Nat.lt_of_mul_lt_mul_left hab
  have hy : 2*y < q := Nat.lt_of_mul_lt_mul_left
    (show t*(2*y) < t*q by rw [he, mul_left_comm]; exact hb)
  have hodd : Odd (Fintype.card (ZMod q)) := by
    rw [ZMod.card]
    exact ho.of_dvd_nat ⟨t, hq.trans (mul_comm ..)⟩
  let v (i : Fin t) (u : ZMod q) := blocks he (u,i)
  let F (i : Fin t) (e : Sym2 (ZMod q)) := f (e.map (v i))
  have fe (i u w) : F i s(u,w) = f s(v i u,v i w) := by simp [F]
  have adj (i u w) : (circulantFour q x y).Adj u w →
      (circulantFour n (t*x) (t*y)).Adj (v i u) (v i w) :=
    fun h => (blocks_adj ..).mpr ⟨h, rfl⟩
  have local_col (i) : IsKEcdColoring (circulantFour q x y) 3 (F i) := by
    intro u l
    have transfer (k : ℕ) (hk : ∃! z, (circulantFour n (t*x) (t*y)).Adj (v i u) z ∧
        (f s(v i u,z)).val = k) :
        ∃! w, (circulantFour q x y).Adj u w ∧ (F i s(u,w)).val = k := by
      obtain ⟨z, ⟨hz, hkz⟩, uniq⟩ := hk
      obtain ⟨⟨w,j⟩, rfl⟩ := (blocks he).surjective z
      obtain ⟨hw, hj⟩ := (blocks_adj ..).mp hz
      subst j
      refine ⟨w, ⟨hw, by rw [fe]; exact hkz⟩, fun w' hw' => ?_⟩
      exact congrArg Prod.fst ((blocks he).injective
        (uniq (v i w') ⟨adj _ _ _ hw'.1, by rw [← fe]; exact hw'.2⟩))
    rcases hf (v i u) l with hn | ⟨hl, hr⟩
    · exact Or.inl fun w hw => by rw [fe]; exact hn _ (adj _ _ _ hw)
    · exact Or.inr ⟨transfer _ hl, transfer _ hr⟩
  let T (i) := classSupport (circulantFour q x y) (F i) c
  calc
    _ = ∑ _i : Fin t, 4 := by simp [mul_comm]
    _ ≤ ∑ i : Fin t, (T i).card := Finset.sum_le_sum fun i _ =>
      odd_order_four_regular_threeEcd_support_ge_four hodd
        (circulantFour_regular hx hxy hy) (local_col i) c
    _ = (Finset.univ.sigma T).card := (Finset.card_sigma ..).symm
    _ ≤ _ := by
      apply Finset.card_le_card_of_injOn (fun p => v p.1 p.2)
      · rintro ⟨i,u⟩ h
        have hu : u ∈ T i := (Finset.mem_sigma.mp h).2
        simp only [T, classSupport, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_coe] at hu ⊢
        obtain ⟨w, hw, hcol⟩ := hu
        exact ⟨v i w, adj _ _ _ hw, by rw [fe] at hcol; exact hcol⟩
      · rintro ⟨i,u⟩ _ ⟨j,w⟩ _ h
        have eq : (u,i) = (w,j) := (blocks he).injective h
        cases eq
        rfl

private theorem progressionSteps_multiple {r t x : ℕ} (hx : x ∈ progressionSteps r t)
    (hne : x ≠ 1) : t ∣ x := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
  split at hne
  · contradiction
  · rw [ite_eq_right (by assumption)]
    exact dvd_mul_right ..

/-- For odd `n = t*q` with `t > 1` and `q > 16(r-1)`, the progression gives a connected
circulant of index `2r+1`. Every partition into pairs has a disconnected factor.
Indeed, some pair has gcd with `n` divisible by `t`. -/
theorem progressionSteps_ecdIndex {n r t q : ℕ} [NeZero n] (hr : 2 ≤ r)
    (he : t*q = n) (ho : Odd n) (ht : 1 < t) (hq : 16 * (r-1) < q) :
    let S := progressionSteps r t
    let H := circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))
    S.card = 2*r ∧ (∀ x ∈ S, 0 < x ∧ 2*x < n) ∧ H.Connected ∧
    ecdIndex H = ((2*r + 1 : ℕ) : ℕ∞) ∧
    ∀ a b : Fin r → ℕ, (∀ i, a i ∈ S ∧ b i ∈ S ∧ a i < b i) →
      Function.Injective a → ∃ i, t ∣ n.gcd ((a i).gcd (b i)) ∧
        ¬(circulantFour n (a i) (b i)).Connected := by
  let step (j : ℕ) := if j = 0 then 1 else t*j
  let S := progressionSteps r t
  have hpos : 0 < t := by omega
  have mono : StrictMono step := by
    intro i j hij
    change (if i = 0 then 1 else t*i) < (if j = 0 then 1 else t*j)
    rw [ite_eq_right (by omega : j ≠ 0)]
    split
    · exact ht.trans_le (Nat.le_mul_of_pos_right _ (by omega))
    · exact Nat.mul_lt_mul_of_pos_left hij hpos
  have mem (j) (hj : j < 2*r) : step j ∈ S :=
    Finset.mem_image_of_mem step (Finset.mem_range.mpr hj)
  have bounds (x) (hx : x ∈ S) : 0 < x ∧ 2*x < n := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hj' := Finset.mem_range.mp hj
    have lo : 1 ≤ step j := mono.monotone (Nat.zero_le j)
    have hi : step j ≤ t*(2*r-1) := by
      simpa only [step, ite_eq_right (by omega : 2*r-1 ≠ 0)] using
        mono.monotone (show j ≤ 2*r-1 by omega)
    refine ⟨lo, (Nat.mul_le_mul_left 2 hi).trans_lt ?_⟩
    rw [mul_left_comm, ← he]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hpos
  refine ⟨(Finset.card_image_of_injective _ mono.injective).trans (Finset.card_range _),
    bounds, ?_, ?_, ?_⟩
  · have one : 1 ∈ S := mem 0 (by omega)
    have tm : t ∈ S := by simpa [step] using mem 1 (by omega)
    have hc := (circulantFour_connected_iff_gcd_eq_one (by decide : 0 < 1) ht
      (bounds t tm).2).mpr (by simp)
    have sub : ({((1 : ℕ) : ZMod n), (t : ZMod n)} : Finset _) ⊆
        S.image (fun x : ℕ => (x : ZMod n)) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_image_of_mem _ one
      · rw [Finset.mem_singleton.mp hz]
        exact Finset.mem_image_of_mem _ tm
    apply hc.mono
    intro u v huv
    exact ⟨huv.1, huv.2.imp (sub ·) (sub ·)⟩
  · let a (i : Fin r) := step (2*i.val)
    let b (i : Fin r) := step (2*i.val+1)
    have hset : S.image (fun x : ℕ => (x : ZMod n)) =
        Finset.univ.biUnion (fun i : Fin r =>
          ({(a i : ZMod n), (b i : ZMod n)} : Finset _)) := by
      ext z
      simp only [S, progressionSteps, Finset.mem_image, Finset.mem_range, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        refine ⟨⟨j/2, by omega⟩, ?_⟩
        change (step j : ZMod n) = ↑(step (2*(j/2))) ∨
          (step j : ZMod n) = ↑(step (2*(j/2)+1))
        rcases (show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega) with h | h
        · exact Or.inl (congrArg (fun k => (step k : ZMod n)) h)
        · exact Or.inr (congrArg (fun k => (step k : ZMod n)) h)
      · rintro ⟨i, rfl | rfl⟩
        · exact ⟨_, ⟨2*i.val, by omega, rfl⟩, rfl⟩
        · exact ⟨_, ⟨2*i.val+1, by omega, rfl⟩, rfl⟩
    rw [hset]
    apply circulant_four_r_paired_blocks_ecdIndex hr ho a b
    · exact fun i => ⟨(bounds _ (mem (2*i.val) (by omega))).1, mono (Nat.lt_succ_self _),
        (bounds _ (mem (2*i.val+1) (by omega))).2⟩
    · intro i j hij
      have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
      simp only [a, b, ne_eq, mono.injective.eq_iff]
      omega
    · refine ⟨t, he ▸ Nat.mul_lt_mul_of_pos_left hq hpos,
        Or.inl ⟨⟨q, he.symm⟩, fun i => ?_⟩⟩
      apply dvd_trans (Nat.gcd_dvd_right ..)
      simp only [a, b, step, ite_eq_right (by omega : 2*i.val+1 ≠ 0)]
      split
      · simp
      · rw [Nat.gcd_mul_left, Nat.gcd_self_add_right, Nat.gcd_one_right, mul_one]
  · intro a b hab hinj
    let i : Fin r := ⟨0, by omega⟩
    let j : Fin r := ⟨1, by omega⟩
    have ex : ∃ k, a k ≠ 1 := by
      by_contra! h
      exact (show i ≠ j by simp [i,j]) (hinj ((h i).trans (h j).symm))
    obtain ⟨k, hk⟩ := ex
    obtain ⟨ha, hb, hlt⟩ := hab k
    have hpa := (bounds _ ha).1
    have hd : t ∣ n.gcd ((a k).gcd (b k)) :=
      Nat.dvd_gcd ⟨q, he.symm⟩ (Nat.dvd_gcd
        (progressionSteps_multiple ha hk) (progressionSteps_multiple hb (by omega)))
    refine ⟨k, hd, fun hc => ?_⟩
    rw [(circulantFour_connected_iff_gcd_eq_one hpa hlt (bounds _ hb).2).mp hc] at hd
    exact (Nat.ne_of_gt ht) (Nat.eq_one_of_dvd_one hd)

/-- The cardinality hypothesis of rotation merging (Diko–Mazák, Lemma 21)
fails for every ordering of paired factors and every choice of local 3-ecd
colourings and designated classes in this range. Two factors avoid the unit
step, so the product of their support sizes is already at least `n`. -/
theorem progressionSteps_rotation_obstruction {n r t : ℕ} [NeZero n]
    (hr : 3 ≤ r) (ho : Odd n) (ht : t ∣ n) (hn : n ≤ 16*t*t)
    (a b : Fin r → ℕ) (hinj : Function.Injective a)
    (hm : ∀ i, a i ∈ progressionSteps r t ∧ b i ∈ progressionSteps r t)
    (hb : ∀ i, 0 < a i ∧ a i < b i ∧ 2 * b i < n)
    (f : Fin r → Sym2 (ZMod n) → Fin 6)
    (hf : ∀ i, IsKEcdColoring (circulantFour n (a i) (b i)) 3 (f i)) (c : Fin r → Fin 3) :
    let s (i) := (classSupport (circulantFour n (a i) (b i)) (f i) (c i)).card
    ∃ i, n ≤ s i * ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i.val), s j := by
  let s (i) := (classSupport (circulantFour n (a i) (b i)) (f i) (c i)).card
  have hc : (Finset.univ.filter fun i => a i = 1).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact hinj ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  let T := Finset.univ.filter fun i => a i ≠ 1
  have hT : 1 < T.card := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => a i = 1)
    rw [Finset.card_univ, Fintype.card_fin] at h
    change _ + T.card = r at h
    omega
  have lower (i) (hi : i ∈ T) : 4*t ≤ s i := by
    obtain ⟨hp, hlt, hlt'⟩ := hb i
    exact circulantFour_multiple_support ho ht
      (progressionSteps_multiple (hm i).1 (Finset.mem_filter.mp hi).2)
      (progressionSteps_multiple (hm i).2 (by omega)) hp hlt hlt' (hf i) (c i)
  obtain ⟨i,hi,j,hj,hne⟩ := Finset.one_lt_card.mp hT
  wlog hij : j < i generalizing i j
  · exact this j hj i hi hne.symm (lt_of_le_of_ne (le_of_not_gt hij) hne)
  refine ⟨i, hn.trans ?_⟩
  calc
    _ = (4*t)*(4*t) := by ring
    _ ≤ s i * s j := Nat.mul_le_mul (lower _ hi) (lower _ hj)
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩))

end TruthMines.CirculantEvenCycles
