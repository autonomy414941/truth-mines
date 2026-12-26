module

public import TruthMines.Results.CirculantEvenCycles.BlockPacking
public import TruthMines.Results.CirculantEvenCycles.SingleSquareSupport
public import TruthMines.Results.CirculantEvenCycles.StepPairing

/-!
# The odd-order circulant conjecture for generators of large additive order

Conjecture 5 of Diko and Mazák (arXiv:2611.41240) holds if every generator has
order greater than `16(r-1)`, or if at least half the generators have order
greater than `32(r-1)`. The paired factors may all be disconnected.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CirculantEvenCycles

variable {n r : ℕ} [NeZero n]

/-- A component of size at least seven admits the single-square colouring.
Copying it across the graph gives four aligned blocks in the shared class. -/
theorem circulant4_block_cover {a b : ℕ} (hodd : Odd n)
    (ha : 0 < a) (hab : a < b) (hb : 2 * b < n)
    (hm : 7 ≤ n / n.gcd (a.gcd b)) :
    ∃ f : Sym2 (ZMod n) → Fin 6, IsKEcdColoring (circulant4 n a b) 3 f ∧
      BlockCover (n.gcd (a.gcd b)) (classSupport (circulant4 n a b) f (2 : Fin 3)) := by
  let g := n.gcd (a.gcd b)
  let m := n / g
  let x := a / g
  let y := b / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (NeZero.pos n)
  have he : g * m = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hx : g * x = a := Nat.mul_div_cancel'
    (dvd_trans (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..))
  have hy : g * y = b := Nat.mul_div_cancel'
    (dvd_trans (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..))
  have hxy : x < y := Nat.lt_of_mul_lt_mul_left (by rw [hx, hy]; exact hab : g*x < g*y)
  have hx0 : 0 < x := Nat.lt_of_mul_lt_mul_left (by rw [hx, mul_zero]; exact ha : g*0 < g*x)
  have hy2 : 2 * y < m := Nat.lt_of_mul_lt_mul_left (show g*(2*y) < g*m by
    rw [mul_left_comm, hy, he]; exact hb)
  have hconn : m.gcd (x.gcd y) = 1 := by
    apply Nat.mul_left_cancel hg
    rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, hx, hy, he, mul_one]
  have hmo : Odd m := hodd.of_dvd_nat ⟨g, by rw [mul_comm, he]⟩
  let : NeZero m := ⟨by change 7 ≤ m at hm; omega⟩
  let : NeZero g := ⟨hg.ne'⟩
  obtain ⟨F, hF, hs⟩ := circulant4_odd_has3Ecd_support_le_4 hmo hm hx0 hxy hy2 hconn
  obtain ⟨f, hf, hc⟩ := copy_coloring (k := 3) he F hF 2
  rw [hx,hy] at hf hc
  refine ⟨f, hf, (classSupport (circulant4 m x y) F (2 : Fin 3)).image ZMod.val,
    Finset.card_image_le.trans hs, ?_⟩
  intro v hv
  obtain ⟨z, hz, i, rfl⟩ := hc v hv
  exact ⟨z.val, Finset.mem_image_of_mem _ hz, i.val, i.isLt, by
    rw [blocks_apply, stride_val, Nat.cast_add]⟩

/-- A sufficient condition on the component counts `d i = gcd(n,a i,b i)`.
They may divide one common block size `G`, or all be at most half of `G`. -/
theorem circulant_4r_paired_blocks_ecdIndex (hr : 2 ≤ r) (hodd : Odd n)
    (a b : Fin r → ℕ)
    (hbounds : ∀ i, 0 < a i ∧ a i < b i ∧ 2 * b i < n)
    (hdisj : ∀ i j, i ≠ j → a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ a j ∧ b i ≠ b j)
    (hwidth : WidthCondition n (fun i => n.gcd ((a i).gcd (b i)))) :
    ecdIndex (circulantGraph n (Finset.univ.biUnion (fun i : Fin r =>
      ({(a i : ZMod n), (b i : ZMod n)} : Finset (ZMod n))))) =
      ((2*r + 1 : ℕ) : ℕ∞) := by
  let d (i) := n.gcd ((a i).gcd (b i))
  obtain ⟨G, hG, hmode⟩ := hwidth
  have hle (i) : d i ≤ G := by
    rcases hmode with ⟨hdiv, hd⟩ | hd
    · exact Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hdiv (NeZero.pos n)) (hd i)
    · have h : 2 * d i ≤ G := hd i
      omega
  have hm (i) : 7 ≤ n / d i := by
    have hlt : d i * (16 * (r-1)) < d i * (n / d i) := by
      rw [Nat.mul_div_cancel' (show d i ∣ n from Nat.gcd_dvd_left ..)]
      exact (Nat.mul_le_mul_right _ (hle i)).trans_lt hG
    have := Nat.lt_of_mul_lt_mul_left hlt
    omega
  choose f hf hcover using fun i => circulant4_block_cover hodd
    (hbounds i).1 (hbounds i).2.1 (hbounds i).2.2 (hm i)
  apply circulant_4r_paired_translates_ecdIndex (by omega) hodd a b hbounds hdisj f hf
  let S (i) := classSupport (circulant4 n (a i) (b i)) (f i) (2 : Fin 3)
  rcases hmode with ⟨hdiv, hd⟩ | hd
  · have he := Nat.mul_div_cancel' hdiv
    have hlt : 16 * (r-1) < n / G := Nat.lt_of_mul_lt_mul_left
      (show G * (16 * (r-1)) < G * (n / G) by rw [he]; exact hG)
    have hp := Nat.pos_of_dvd_of_pos hdiv (NeZero.pos n)
    let : NeZero G := ⟨hp.ne'⟩
    let : NeZero (n / G) := ⟨by omega⟩
    exact pack_common_blocks he S (fun i => (hcover i).coarsen (hd i) hp) hlt
  · apply pack_blocks S d hcover
    intro i
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i, 16 * G := by
        apply Finset.sum_le_sum
        intro j _
        have hi : 2 * d i ≤ G := hd i
        have hj : 2 * d j ≤ G := hd j
        omega
      _ = (r - 1) * (16 * G) := by simp
      _ = G * (16 * (r - 1)) := by ring
      _ < n := hG

/-- **Diko–Mazák, Conjecture 5 for long steps.** For odd order and degree
`4r`, `r ≥ 2`, it suffices that every step has additive order greater than
`16(r-1)`, or that at least `r` steps have order greater than `32(r-1)`.
No connectivity assumption is required. -/
theorem circulant_4r_large_steps_ecdIndex (hr : 2 ≤ r) (hodd : Odd n)
    (S : Finset ℕ) (hs : S.card = 2*r) (hb : ∀ x ∈ S, 0 < x ∧ 2*x < n)
    (h : (∀ x ∈ S, 16 * (r-1) < addOrderOf (x : ZMod n)) ∨
      r ≤ (S.filter fun x : ℕ => 32 * (r-1) < addOrderOf (x : ZMod n)).card) :
    ecdIndex (circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))) =
      ((2*r + 1 : ℕ) : ℕ∞) := by
  obtain ⟨a,b,hab,hmem,hdisj,hwidth⟩ := exists_step_pairing (by omega) S hs h
  have he : S.image (fun x : ℕ => (x : ZMod n)) =
      Finset.univ.biUnion (fun i : Fin r =>
        ({(a i : ZMod n), (b i : ZMod n)} : Finset (ZMod n))) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, hmem]
    constructor
    · rintro ⟨x, ⟨i, rfl | rfl⟩, rfl⟩
      · exact ⟨i, Or.inl rfl⟩
      · exact ⟨i, Or.inr rfl⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨a i, ⟨i, Or.inl rfl⟩, rfl⟩
      · exact ⟨b i, ⟨i, Or.inr rfl⟩, rfl⟩
  rw [he]
  refine circulant_4r_paired_blocks_ecdIndex hr hodd a b (fun i => ?_) hdisj hwidth
  exact ⟨(hb _ ((hmem _).mpr ⟨i, Or.inl rfl⟩)).1, hab i,
    (hb _ ((hmem _).mpr ⟨i, Or.inr rfl⟩)).2⟩

/-- In particular, Conjecture 5 holds for *every* step set if the least
prime divisor of the order exceeds `16(r-1)`. -/
theorem circulant_4r_minFac_ecdIndex (hr : 2 ≤ r) (hodd : Odd n)
    (hmin : 16 * (r-1) < n.minFac)
    (S : Finset ℕ) (hs : S.card = 2*r) (hb : ∀ x ∈ S, 0 < x ∧ 2*x < n) :
    ecdIndex (circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))) =
      ((2*r + 1 : ℕ) : ℕ∞) := by
  apply circulant_4r_large_steps_ecdIndex hr hodd S hs hb
  left
  intro x hx
  rw [ZMod.addOrderOf_coe x (NeZero.ne n)]
  have hdx := Nat.gcd_dvd_left n x
  apply hmin.trans_le
  apply Nat.minFac_le_of_dvd _ (Nat.div_dvd_of_dvd hdx)
  have hx' := hb x hx
  have hg := Nat.le_of_dvd hx'.1 (Nat.gcd_dvd_right n x)
  have hlt : n.gcd x * 1 < n.gcd x * (n / n.gcd x) := by
    rw [Nat.mul_div_cancel' hdx, mul_one]
    omega
  exact Nat.lt_of_mul_lt_mul_left hlt

end TruthMines.Results.CirculantEvenCycles
