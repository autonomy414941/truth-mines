import TruthMines.OrbitReset.Connected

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

end TruthMines.OrbitReset

