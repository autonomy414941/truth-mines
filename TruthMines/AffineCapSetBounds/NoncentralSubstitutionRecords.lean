import TruthMines.AffineCapSetBounds.ReflectionAndExtendedProducts

/-!
# Ten New Explicit Cap-Set Lower Bounds in `AG(d, 3)` (`13 ≤ d ≤ 22`) and the Affine-Centroid Reflection-Lift Obstruction

Constructs and certifies in pure-kernel Lean 4:
1. Holden's `5,744`-cap (`exists_holdenCapEleven`) in `AG(11, 3)` (with certified `2,304`-point
   double-noncentral section) and Edel's `12,928`-cap `edelCapTwelve` in `AG(12, 3)` (with
   certified orthogonal noncentral sections of sizes `5,232`, `5,184`, and `2,097`).
2. Reusable `6`-dimensional and `7`-dimensional affine hyperplane substitution operators
   `substSix` and `substSeven`, yielding **ten new explicit cap-set lower bounds** across every
   dimension `13 ≤ d ≤ 22`:
   - `d = 13`: `27,200` (`> 26,432`)
   - `d = 14`: `59,904` (`> 57,344`, centrally symmetric and origin-avoiding, giving `29,952` in `PG(13, 3)`)
   - `d = 15`: `129,088` (`> 124,928`, surpassing Karapetyan & Karapetyan `arXiv:2601.16917`)
   - `d = 16`: `294,400` (`> 274,432`, surpassing Karapetyan CSIT 2025)
   - `d = 17`: `664,832` (`> 643,328`)
   - `d = 18`: `1,490,944` (`> 1,447,936`)
   - `d = 19`: `3,137,024` (`> 3,051,008`)
   - `d = 20`: `6,905,856` (`> 6,619,136`)
   - `d = 21`: `15,051,776` (`> 14,272,512 > 13,991,936`)
   - `d = 22`: `34,068,736` (`> 32,993,536 > 30,294,016`)
3. **Affine-Centroid Reflection-Lift Obstruction Theorem**:
   - `hillCap` (`112`), `calderbankFishburnCap` (`236`), and `funsearchCapEight` (`512`) each have
     invertible cardinality modulo `3` and zero centroid `∑ x ∈ S, x = 0`, forcing every
     `S`-preserving affine bijection `g(x) = L x + b` to fix the origin (`b = 0`).
   - Every linear codimension-`2` subspace of `AG(6, 3)` meets `hillCap` in at most `16` points
     (`hillCap_linearCodimTwo_card_le`), strictly below the `18`-point noncentral affine
     codimension-`2` section (`card_hillCap_doubleNoncentral`), capping any affine codimension-`2`
     involution reflection lift of `hillCap` at `4 * (112 + 16) = 512 < 520`.
-/

set_option autoImplicit false

namespace TruthMines.AffineCapSetBounds

/-! ## Universal Sparse-Weight Coordinate-Splitting Helpers -/

/-- Weight vector on `Fin m` placing `1` at two distinct indices `j₁ ≠ j₂` and `0` elsewhere. -/
def twoCoordWeights {m : ℕ} (j₁ j₂ : Fin m) : Fin m → ZMod 3 :=
  fun j => if j = j₁ then 1 else if j = j₂ then 1 else 0

lemma sum_twoCoordWeights {m : ℕ} (j₁ j₂ : Fin m) (hne : j₁ ≠ j₂) (f : Fin m → ZMod 3) :
    (∑ j : Fin m, twoCoordWeights j₁ j₂ j * f j) = f j₁ + f j₂ := by
  unfold twoCoordWeights
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩)]
  simp only [↓reduceIte, one_mul, hne.symm]
  have hZero : ∑ x ∈ (Finset.univ.erase j₁).erase j₂,
      (if x = j₁ then (1 : ZMod 3) else if x = j₂ then 1 else 0) * f x = 0 := by
    refine Finset.sum_eq_zero (fun x hx => ?_)
    have hxTwo : x ≠ j₂ := (Finset.mem_erase.mp hx).1
    have hxOne : x ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [hxOne, hxTwo]
  rw [hZero, add_zero]

lemma zmodThree_add_two_eq_zero_iff : ∀ a : ZMod 3, a + 2 = 0 ↔ a = 1 := by
  decide

lemma fin_eq_of_val {n : ℕ} (a b : Fin n) (h : a.val = b.val) : a = b :=
  Fin.ext h

/-! ## Reusable Six- and Seven-Dimensional Affine Hyperplane Substitution Lifts -/

/-- Six-dimensional noncentral hyperplane substitution `Φ(S; T_6(80, 32, 32)) ⊆ AG(m + 6, 3)`. -/
def substSix {m : ℕ} (S : Finset (TernarySpace (m + 1)))
    (k : Fin (m + 1)) (w : Fin m → ZMod 3) (b : ZMod 3) :
    Finset (TernarySpace (m + 6)) :=
  coordSubst S (unitCoordSplit k w b) hillSparseSet evenCubeSet oddCubeSet

theorem substSix_isCapSet {m : ℕ} {S : Finset (TernarySpace (m + 1))}
    (hCap : IsCapSet S) (k : Fin (m + 1)) (w : Fin m → ZMod 3) (b : ZMod 3) :
    IsCapSet (substSix S k w b) :=
  coordSubst_isCapSet hCap (unitCoordSplit_isAffineSplit k w b) hill_isPairwiseCapTriple

theorem card_substSix {m : ℕ} (S : Finset (TernarySpace (m + 1)))
    (k : Fin (m + 1)) (w : Fin m → ZMod 3) (b : ZMod 3) :
    (substSix S k w b).card =
      32 * S.card +
        48 * (S.filter (fun x => x k + (∑ j : Fin m, w j * x (k.succAbove j)) + b = 0)).card := by
  rw [substSix,
      card_coordSubst_balanced S (unitCoordSplit_isAffineSplit k w b) hill_isPairwiseCapTriple
        (by rw [card_evenCubeSet, card_oddCubeSet])
        (by rw [card_evenCubeSet, card_hillSparseSet]; decide),
      card_evenCubeSet, card_hillSparseSet]
  rfl

theorem card_substSix_secondAlphaOne {m : ℕ} (S : Finset (TernarySpace (m + 1)))
    (k : Fin (m + 1)) (w : Fin m → ZMod 3) (b : ZMod 3) :
    ((substSix S k w b).filter
      (fun z => hillAlphaOne (rightProj (m := m) (r := 6) z) = 0)).card =
      12 * S.card +
        21 * (S.filter (fun x => x k + (∑ j : Fin m, w j * x (k.succAbove j)) + b = 0)).card := by
  rw [substSix,
      card_filter_rightProj_coordSubst S (unitCoordSplit_isAffineSplit k w b)
        hill_isPairwiseCapTriple (fun a => hillAlphaOne a = 0)
        (by rw [card_evenCubeSet_alphaOne, card_oddCubeSet_alphaOne])
        (by rw [card_evenCubeSet_alphaOne, card_hillSparseSet_alphaOne]; decide),
      card_evenCubeSet_alphaOne, card_hillSparseSet_alphaOne]
  rfl

/-- Seven-dimensional noncentral hyperplane substitution `Φ(S; T_7(172, 64, 64)) ⊆ AG(m + 7, 3)`. -/
def substSeven {m : ℕ} (S : Finset (TernarySpace (m + 1)))
    (k : Fin (m + 1)) (w : Fin m → ZMod 3) (b : ZMod 3) :
    Finset (TernarySpace (m + 7)) :=
  coordSubst S (unitCoordSplit k w b)
    calderbankTripleZero calderbankTripleOne calderbankTripleTwo

theorem substSeven_isCapSet {m : ℕ} {S : Finset (TernarySpace (m + 1))}
    (hCap : IsCapSet S) (k : Fin (m + 1)) (w : Fin m → ZMod 3) (b : ZMod 3) :
    IsCapSet (substSeven S k w b) :=
  coordSubst_isCapSet hCap (unitCoordSplit_isAffineSplit k w b) calderbank_isPairwiseCapTriple

theorem card_substSeven {m : ℕ} (S : Finset (TernarySpace (m + 1)))
    (k : Fin (m + 1)) (w : Fin m → ZMod 3) (b : ZMod 3) :
    (substSeven S k w b).card =
      64 * S.card +
        108 * (S.filter (fun x => x k + (∑ j : Fin m, w j * x (k.succAbove j)) + b = 0)).card := by
  rw [substSeven,
      card_coordSubst_balanced S (unitCoordSplit_isAffineSplit k w b)
        calderbank_isPairwiseCapTriple
        (by rw [card_calderbankTripleOne, card_calderbankTripleTwo])
        (by rw [card_calderbankTripleOne, card_calderbankTripleZero]; decide),
      card_calderbankTripleOne, card_calderbankTripleZero]
  rfl

theorem card_substSeven_secondTopOne {m : ℕ} (S : Finset (TernarySpace (m + 1)))
    (k : Fin (m + 1)) (w : Fin m → ZMod 3) (b : ZMod 3) :
    ((substSeven S k w b).filter
      (fun z => (rightProj (m := m) (r := 7) z) 6 = 1)).card =
      32 * S.card +
        48 * (S.filter (fun x => x k + (∑ j : Fin m, w j * x (k.succAbove j)) + b = 0)).card := by
  rw [substSeven,
      card_filter_rightProj_coordSubst S (unitCoordSplit_isAffineSplit k w b)
        calderbank_isPairwiseCapTriple (fun a => a 6 = 1)
        (by rw [card_calderbankTripleOne_topOne, card_calderbankTripleTwo_topOne])
        (by rw [card_calderbankTripleOne_topOne, card_calderbankTripleZero_topOne]; decide),
      card_calderbankTripleOne_topOne, card_calderbankTripleZero_topOne]
  rfl

lemma card_filter_singleCoord_one {m : ℕ} (S : Finset (TernarySpace (m + 1)))
    (k : Fin (m + 1)) :
    (S.filter (fun x =>
      x k + (∑ j : Fin m, (0 : Fin m → ZMod 3) j * x (k.succAbove j)) + 2 = 0)).card =
      (S.filter (fun x => x k = 1)).card := by
  refine congrArg Finset.card (Finset.filter_congr (fun x _ => ?_))
  have hZeroSum : (∑ j : Fin m, (0 : Fin m → ZMod 3) j * x (k.succAbove j)) = 0 := by
    refine Finset.sum_eq_zero (fun j _ => ?_)
    change (0 : ZMod 3) * x (k.succAbove j) = 0
    exact zero_mul _
  rw [hZeroSum, add_zero, zmodThree_add_two_eq_zero_iff]

/-! ## Dimension-Parametric Existential Substitution Step Lemmas -/

theorem exists_substSix_card {m d : ℕ} (hd : m + 6 = d)
    {S : Finset (TernarySpace (m + 1))} (hCap : IsCapSet S)
    (k : Fin (m + 1)) (w : Fin m → ZMod 3) (b : ZMod 3)
    (p : TernarySpace (m + 1) → Prop) [DecidablePred p]
    (hp : ∀ x : TernarySpace (m + 1),
      (x k + (∑ j : Fin m, w j * x (k.succAbove j)) + b = 0) ↔ p x)
    {cS cF target : ℕ}
    (hCard : S.card = cS)
    (hSec : (S.filter p).card = cF)
    (hTarget : 32 * cS + 48 * cF = target) :
    ∃ T : Finset (TernarySpace d), IsCapSet T ∧ T.card = target := by
  subst hd
  refine ⟨substSix S k w b, substSix_isCapSet hCap k w b, ?_⟩
  have hFib :
      S.filter (fun x => x k + (∑ j : Fin m, w j * x (k.succAbove j)) + b = 0) =
        S.filter p :=
    Finset.filter_congr (fun x _ => hp x)
  rw [card_substSix, hFib, hCard, hSec, hTarget]

theorem exists_substSeven_card {m d : ℕ} (hd : m + 7 = d)
    {S : Finset (TernarySpace (m + 1))} (hCap : IsCapSet S)
    (k : Fin (m + 1)) (w : Fin m → ZMod 3) (b : ZMod 3)
    (p : TernarySpace (m + 1) → Prop) [DecidablePred p]
    (hp : ∀ x : TernarySpace (m + 1),
      (x k + (∑ j : Fin m, w j * x (k.succAbove j)) + b = 0) ↔ p x)
    {cS cF target : ℕ}
    (hCard : S.card = cS)
    (hSec : (S.filter p).card = cF)
    (hTarget : 64 * cS + 108 * cF = target) :
    ∃ T : Finset (TernarySpace d), IsCapSet T ∧ T.card = target := by
  subst hd
  refine ⟨substSeven S k w b, substSeven_isCapSet hCap k w b, ?_⟩
  have hFib :
      S.filter (fun x => x k + (∑ j : Fin m, w j * x (k.succAbove j)) + b = 0) =
        S.filter p :=
    Finset.filter_congr (fun x _ => hp x)
  rw [card_substSeven, hFib, hCard, hSec, hTarget]

theorem exists_substSeven_with_topOne {m d : ℕ} (hd : m + 7 = d)
    (iTop : Fin d) (hiTop : iTop.val = m + 6)
    {S : Finset (TernarySpace (m + 1))} (hCap : IsCapSet S)
    (k : Fin (m + 1))
    {cS cF target secTarget : ℕ}
    (hCard : S.card = cS)
    (hSec : (S.filter (fun x => x k = 1)).card = cF)
    (hTarget : 64 * cS + 108 * cF = target)
    (hSecTarget : 32 * cS + 48 * cF = secTarget) :
    ∃ T : Finset (TernarySpace d),
      IsCapSet T ∧ T.card = target ∧ (T.filter (fun z => z iTop = 1)).card = secTarget := by
  subst hd
  refine ⟨substSeven S k 0 2, substSeven_isCapSet hCap k 0 2, ?_, ?_⟩
  · rw [card_substSeven, card_filter_singleCoord_one, hCard, hSec, hTarget]
  · have hIdx : Fin.natAdd m (6 : Fin 7) = iTop := Fin.ext (by simp [hiTop])
    have hFilt :
        (substSeven S k 0 2).filter (fun z => z iTop = 1) =
          (substSeven S k 0 2).filter
            (fun z => (rightProj (m := m) (r := 7) z) 6 = 1) := by
      refine Finset.filter_congr (fun z _ => ?_)
      change z iTop = 1 ↔ z (Fin.natAdd m (6 : Fin 7)) = 1
      rw [hIdx]
    rw [hFilt, card_substSeven_secondTopOne, card_filter_singleCoord_one,
        hCard, hSec, hSecTarget]

theorem exists_substSix_with_secondAlphaOne {m d : ℕ} (hd : m + 6 = d)
    (i₁ i₂ i₃ : Fin d)
    (hi₁ : i₁.val = m + 2) (hi₂ : i₂.val = m + 3) (hi₃ : i₃.val = m + 4)
    {S : Finset (TernarySpace (m + 1))} (hCap : IsCapSet S)
    (k : Fin (m + 1)) (w : Fin m → ZMod 3) (b : ZMod 3)
    (p : TernarySpace (m + 1) → Prop) [DecidablePred p]
    (hp : ∀ x : TernarySpace (m + 1),
      (x k + (∑ j : Fin m, w j * x (k.succAbove j)) + b = 0) ↔ p x)
    {cS cF target secTarget : ℕ}
    (hCard : S.card = cS)
    (hSec : (S.filter p).card = cF)
    (hTarget : 32 * cS + 48 * cF = target)
    (hSecTarget : 12 * cS + 21 * cF = secTarget) :
    ∃ T : Finset (TernarySpace d),
      IsCapSet T ∧ T.card = target ∧
      (T.filter (fun z => z i₁ + z i₂ + z i₃ + 2 = 0)).card = secTarget := by
  subst hd
  refine ⟨substSix S k w b, substSix_isCapSet hCap k w b, ?_, ?_⟩
  · have hFib :
        S.filter (fun x => x k + (∑ j : Fin m, w j * x (k.succAbove j)) + b = 0) =
          S.filter p :=
      Finset.filter_congr (fun x _ => hp x)
    rw [card_substSix, hFib, hCard, hSec, hTarget]
  · have h1 : Fin.natAdd m (2 : Fin 6) = i₁ := Fin.ext (by simp [hi₁])
    have h2 : Fin.natAdd m (3 : Fin 6) = i₂ := Fin.ext (by simp [hi₂])
    have h3 : Fin.natAdd m (4 : Fin 6) = i₃ := Fin.ext (by simp [hi₃])
    have hFilt :
        (substSix S k w b).filter (fun z => z i₁ + z i₂ + z i₃ + 2 = 0) =
          (substSix S k w b).filter
            (fun z => hillAlphaOne (rightProj (m := m) (r := 6) z) = 0) := by
      refine Finset.filter_congr (fun z _ => ?_)
      change z i₁ + z i₂ + z i₃ + 2 = 0 ↔
        z (Fin.natAdd m (2 : Fin 6)) + z (Fin.natAdd m (3 : Fin 6)) +
          z (Fin.natAdd m (4 : Fin 6)) + 2 = 0
      rw [h1, h2, h3]
    have hFib :
        S.filter (fun x => x k + (∑ j : Fin m, w j * x (k.succAbove j)) + b = 0) =
          S.filter p :=
      Finset.filter_congr (fun x _ => hp x)
    rw [hFilt, card_substSix_secondAlphaOne, hFib, hCard, hSec, hSecTarget]

theorem exists_substSix_with_leftSection {m d : ℕ} (hd : m + 6 = d)
    (j₁ j₂ j₃ : Fin m)
    (i₁ i₂ i₃ : Fin d)
    (hi₁ : i₁.val = j₁.val) (hi₂ : i₂.val = j₂.val) (hi₃ : i₃.val = j₃.val)
    {S : Finset (TernarySpace (m + 1))} (hCap : IsCapSet S)
    (k : Fin (m + 1)) (w : Fin m → ZMod 3) (b : ZMod 3)
    (p₁ p₂ : TernarySpace (m + 1) → Prop) [DecidablePred p₁] [DecidablePred p₂]
    (hp₁ : ∀ x : TernarySpace (m + 1),
      (x k + (∑ j : Fin m, w j * x (k.succAbove j)) + b = 0) ↔ p₁ x)
    (hp₂ : ∀ x : TernarySpace (m + 1),
      (x (k.succAbove j₁) + x (k.succAbove j₂) + x (k.succAbove j₃) + 2 = 0) ↔ p₂ x)
    {cS cF₁ cF₂ cF₁₂ target secTarget : ℕ}
    (hCard : S.card = cS)
    (hSec₁ : (S.filter p₁).card = cF₁)
    (hSec₂ : (S.filter p₂).card = cF₂)
    (hSec₁₂ : ((S.filter p₂).filter p₁).card = cF₁₂)
    (hTarget : 32 * cS + 48 * cF₁ = target)
    (hSecTarget : 32 * cF₂ + 48 * cF₁₂ = secTarget) :
    ∃ T : Finset (TernarySpace d),
      IsCapSet T ∧ T.card = target ∧
      (T.filter (fun z => z i₁ + z i₂ + z i₃ + 2 = 0)).card = secTarget := by
  subst hd
  refine ⟨substSix S k w b, substSix_isCapSet hCap k w b, ?_, ?_⟩
  · have hFib :
        S.filter (fun x => x k + (∑ j : Fin m, w j * x (k.succAbove j)) + b = 0) =
          S.filter p₁ :=
      Finset.filter_congr (fun x _ => hp₁ x)
    rw [card_substSix, hFib, hCard, hSec₁, hTarget]
  · have h1 : Fin.castAdd 6 j₁ = i₁ := Fin.ext (by simp [hi₁])
    have h2 : Fin.castAdd 6 j₂ = i₂ := Fin.ext (by simp [hi₂])
    have h3 : Fin.castAdd 6 j₃ = i₃ := Fin.ext (by simp [hi₃])
    have hLeft :
        (substSix S k w b).filter (fun z => z i₁ + z i₂ + z i₃ + 2 = 0) =
          (coordSubst S (unitCoordSplit k w b) hillSparseSet evenCubeSet oddCubeSet).filter
            (fun z => (fun y : TernarySpace m => y j₁ + y j₂ + y j₃ + 2 = 0)
              (leftProj (m := m) (r := 6) z)) := by
      unfold substSix
      refine Finset.filter_congr (fun z _ => ?_)
      change z i₁ + z i₂ + z i₃ + 2 = 0 ↔
        z (Fin.castAdd 6 j₁) + z (Fin.castAdd 6 j₂) + z (Fin.castAdd 6 j₃) + 2 = 0
      rw [h1, h2, h3]
    rw [hLeft, filter_leftProj_coordSubst (p := fun y : TernarySpace m => y j₁ + y j₂ + y j₃ + 2 = 0)]
    have hBaseEq :
        S.filter (fun x => (fun y : TernarySpace m => y j₁ + y j₂ + y j₃ + 2 = 0)
          (unitCoordSplit k w b x).2) = S.filter p₂ := by
      refine Finset.filter_congr (fun x _ => ?_)
      exact hp₂ x
    have hEqSubst :
        coordSubst (S.filter (fun x => (fun y : TernarySpace m => y j₁ + y j₂ + y j₃ + 2 = 0)
          (unitCoordSplit k w b x).2)) (unitCoordSplit k w b) hillSparseSet evenCubeSet oddCubeSet =
        substSix (S.filter p₂) k w b := by
      rw [hBaseEq]; rfl
    rw [hEqSubst, card_substSix]
    have hFib₁₂ :
        (S.filter p₂).filter (fun x => x k + (∑ j : Fin m, w j * x (k.succAbove j)) + b = 0) =
          (S.filter p₂).filter p₁ :=
      Finset.filter_congr (fun x _ => hp₁ x)
    rw [hFib₁₂, hSec₂, hSec₁₂, hSecTarget]

/-! ## Base Caps in Dimensions Eleven (`5,744`) and Twelve (`12,928`) -/

lemma hillCap_splitTwo_val (x : TernarySpace 6) :
    x 2 + (∑ j : Fin 5, twoCoordWeights 2 3 j * x ((2 : Fin 6).succAbove j)) + 2 =
      hillAlphaOne x := by
  rw [sum_twoCoordWeights (2 : Fin 5) (3 : Fin 5) (by decide)]
  have h1 : x ((2 : Fin 6).succAbove 2) = x 3 := congrArg x (Fin.ext rfl)
  have h2 : x ((2 : Fin 6).succAbove 3) = x 4 := congrArg x (Fin.ext rfl)
  rw [h1, h2]
  dsimp [hillAlphaOne]
  ring

/-- Holden's `5,744`-cap `L_{5744} ⊆ AG(11, 3)` with certified `2,304`-point double-noncentral
hyperplane section `{w | w 1 + w 3 + w 4 + 2 = 0}`. -/
theorem exists_holdenCapEleven :
    ∃ S : Finset (TernarySpace 11),
      IsCapSet S ∧ S.card = 5744 ∧
      (S.filter (fun w => w 1 + w 3 + w 4 + 2 = 0)).card = 2304 := by
  have hBase : ∃ S : Finset (TernarySpace 6),
      IsCapSet S ∧ S.card = 112 ∧
      (S.filter (fun x => hillAlphaOne x = 0)).card = 45 ∧
      (S.filter (fun x => hillAlphaTwo x = 0)).card = 45 ∧
      (S.filter (fun x => hillAlphaOne x = 0 ∧ hillAlphaTwo x = 0)).card = 18 :=
    ⟨hillCap, hillCap_isCapSet, card_hillCap, card_hillCap_alphaOne,
     card_hillCap_alphaTwo, card_hillCap_doubleNoncentral⟩
  rcases hBase with ⟨S, hCap, hCard, hA₁, hA₂, hA₁₂⟩
  have hBoth :
      ((S.filter (fun x => hillAlphaTwo x = 0)).filter (fun x => hillAlphaOne x = 0)).card = 18 := by
    have hEq :
        (S.filter (fun x => hillAlphaTwo x = 0)).filter (fun x => hillAlphaOne x = 0) =
          S.filter (fun x => hillAlphaOne x = 0 ∧ hillAlphaTwo x = 0) := by
      ext x
      simp only [Finset.mem_filter]
      tauto
    rw [hEq, hA₁₂]
  exact exists_substSix_with_leftSection (m := 5) (d := 11) rfl
    (1 : Fin 5) (3 : Fin 5) (4 : Fin 5)
    (1 : Fin 11) (3 : Fin 11) (4 : Fin 11) rfl rfl rfl
    hCap 2 (twoCoordWeights 2 3) 2
    (fun x => hillAlphaOne x = 0)
    (fun x => hillAlphaTwo x = 0)
    (fun x => by rw [hillCap_splitTwo_val])
    (fun x => by
      have h1 : x ((2 : Fin 6).succAbove 1) = x 1 := congrArg x (Fin.ext rfl)
      have h2 : x ((2 : Fin 6).succAbove 3) = x 4 := congrArg x (Fin.ext rfl)
      have h3 : x ((2 : Fin 6).succAbove 4) = x 5 := congrArg x (Fin.ext rfl)
      unfold hillAlphaTwo
      rw [h1, h2, h3])
    hCard hA₁ hA₂ hBoth (by decide) (by decide)

/-- Edel's `12,928`-cap `C_{12928} = (H × Q₁) ∪ (H' × P) ∪ (E₆ × Q₋₁) ⊆ AG(12, 3)`. -/
def edelCapTwelve : Finset (TernarySpace 12) :=
  threeProductSet hillCap hillCompCap axisCapSix evenCubeSet hillSparseSet oddCubeSet

theorem edelCapTwelve_isCapSet : IsCapSet edelCapTwelve := by
  refine threeProductSet_isCapSet
    hillCap_isCapSet hillCompCap_isCapSet axisCapSix_isCapSet
    (hill_isPairwiseCapTriple.cap_one_two.subset Finset.subset_union_left)
    (hill_isPairwiseCapTriple.cap_zero_one.subset Finset.subset_union_left)
    (hill_isPairwiseCapTriple.cap_one_two.subset Finset.subset_union_right)
    ?_ ?_ ?_
    hill_comp_axis_avoid_zero_sum
    axis_axis_hill_avoid_zero_sum
  · intro b₁ hb₁ b₂ hb₂ b₃ hb₃ hsum
    have hCap : IsCapSet (evenCubeSet ∪ hillSparseSet) := by
      rw [Finset.union_comm]; exact hillCap_isCapSet
    obtain ⟨hEq, _⟩ := hCap b₁ (Finset.mem_union_left _ hb₁)
      b₂ (Finset.mem_union_right _ hb₂) b₃ hb₃ hsum
    rw [hEq] at hb₁
    exact Finset.disjoint_left.mp hill_isPairwiseCapTriple.disjoint_zero_one hb₂ hb₁
  · intro b₁ hb₁ b₂ hb₂ b₃ hb₃ hsum
    obtain ⟨_, hEq⟩ := hill_isPairwiseCapTriple.cap_one_two
      b₁ (Finset.mem_union_left _ hb₁)
      b₂ (Finset.mem_union_left _ hb₂)
      b₃ (Finset.mem_union_right _ hb₃) hsum
    rw [hEq] at hb₂
    exact Finset.disjoint_left.mp hill_isPairwiseCapTriple.disjoint_one_two hb₂ hb₃
  · intro b₁ hb₁ b₂ hb₂ b₃ hb₃ hsum
    obtain ⟨_, hEq⟩ := hill_isPairwiseCapTriple.cap_zero_two
      b₁ (Finset.mem_union_left _ hb₁)
      b₂ (Finset.mem_union_left _ hb₂)
      b₃ (Finset.mem_union_right _ hb₃) hsum
    rw [hEq] at hb₂
    exact Finset.disjoint_left.mp hill_isPairwiseCapTriple.disjoint_zero_two hb₂ hb₃

theorem card_edelCapTwelve : edelCapTwelve.card = 12928 := by
  rw [edelCapTwelve,
      card_threeProductSet _ _ _
        hill_isPairwiseCapTriple.disjoint_zero_one.symm
        hill_isPairwiseCapTriple.disjoint_one_two
        hill_isPairwiseCapTriple.disjoint_zero_two,
      card_hillCap, card_hillCompCap, card_axisCapSix,
      card_evenCubeSet, card_hillSparseSet, card_oddCubeSet]

theorem card_edelCapTwelve_firstAllSection :
    (edelCapTwelve.filter
      (fun w => hillAlphaAll (leftProj (m := 6) (r := 6) w) = 0)).card = 5232 := by
  have hEq :
      edelCapTwelve.filter (fun w => hillAlphaAll (leftProj (m := 6) (r := 6) w) = 0) =
        (threeProductSet hillCap hillCompCap axisCapSix
          evenCubeSet hillSparseSet oddCubeSet).filter
          (fun w => (fun a => hillAlphaAll a = 0) (leftProj (m := 6) (r := 6) w)) := rfl
  rw [hEq, filter_leftProj_threeProductSet (p := fun a => hillAlphaAll a = 0),
      card_threeProductSet _ _ _
        hill_isPairwiseCapTriple.disjoint_zero_one.symm
        hill_isPairwiseCapTriple.disjoint_one_two
        hill_isPairwiseCapTriple.disjoint_zero_two,
      card_hillCap_alphaAll, card_hillCompCap_alphaAll, card_axisCapSix_alphaAll,
      card_evenCubeSet, card_hillSparseSet, card_oddCubeSet]

theorem card_edelCapTwelve_secondAlphaOneSection :
    (edelCapTwelve.filter
      (fun w => hillAlphaOne (rightProj (m := 6) (r := 6) w) = 0)).card = 5184 := by
  have hEq :
      edelCapTwelve.filter (fun w => hillAlphaOne (rightProj (m := 6) (r := 6) w) = 0) =
        (threeProductSet hillCap hillCompCap axisCapSix
          evenCubeSet hillSparseSet oddCubeSet).filter
          (fun w => (fun b => hillAlphaOne b = 0) (rightProj (m := 6) (r := 6) w)) := rfl
  rw [hEq, filter_rightProj_threeProductSet (q := fun b => hillAlphaOne b = 0),
      card_threeProductSet _ _ _
        (hill_isPairwiseCapTriple.disjoint_zero_one.symm.mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (hill_isPairwiseCapTriple.disjoint_one_two.mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (hill_isPairwiseCapTriple.disjoint_zero_two.mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      card_hillCap, card_hillCompCap, card_axisCapSix,
      card_evenCubeSet_alphaOne, card_hillSparseSet_alphaOne, card_oddCubeSet_alphaOne]

theorem card_edelCapTwelve_jointOrthogonalSection :
    ((edelCapTwelve.filter
      (fun w => hillAlphaOne (rightProj (m := 6) (r := 6) w) = 0)).filter
      (fun w => hillAlphaAll (leftProj (m := 6) (r := 6) w) = 0)).card = 2097 := by
  have hEq :
      (edelCapTwelve.filter
        (fun w => hillAlphaOne (rightProj (m := 6) (r := 6) w) = 0)).filter
        (fun w => hillAlphaAll (leftProj (m := 6) (r := 6) w) = 0) =
      ((threeProductSet hillCap hillCompCap axisCapSix
        evenCubeSet hillSparseSet oddCubeSet).filter
        (fun w => (fun b => hillAlphaOne b = 0) (rightProj (m := 6) (r := 6) w))).filter
        (fun w => (fun a => hillAlphaAll a = 0) (leftProj (m := 6) (r := 6) w)) := rfl
  rw [hEq,
      filter_rightProj_threeProductSet (q := fun b => hillAlphaOne b = 0),
      filter_leftProj_threeProductSet (p := fun a => hillAlphaAll a = 0),
      card_threeProductSet _ _ _
        (hill_isPairwiseCapTriple.disjoint_zero_one.symm.mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (hill_isPairwiseCapTriple.disjoint_one_two.mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (hill_isPairwiseCapTriple.disjoint_zero_two.mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      card_hillCap_alphaAll, card_hillCompCap_alphaAll, card_axisCapSix_alphaAll,
      card_evenCubeSet_alphaOne, card_hillSparseSet_alphaOne, card_oddCubeSet_alphaOne]

/-! ## Nine Noncentral Substitution Records in `AG(13, 3)` and `AG(15, 3)` through `AG(22, 3)` -/

lemma singleCoord_one_iff {m : ℕ} (k : Fin (m + 1)) (x : TernarySpace (m + 1)) :
    (x k + (∑ j : Fin m, (0 : Fin m → ZMod 3) j * x (k.succAbove j)) + 2 = 0) ↔ x k = 1 := by
  have hZ : (∑ j : Fin m, (0 : Fin m → ZMod 3) j * x (k.succAbove j)) = 0 :=
    Finset.sum_eq_zero (fun j _ => zero_mul _)
  rw [hZ, add_zero, zmodThree_add_two_eq_zero_iff]

/-! ### Dimension `13`: `27,200` (`> 26,432`) -/

/-- Certified `27,200`-point cap set in `AG(13, 3)` with `12,928`-point top section `{z | z 12 = 1}`. -/
theorem exists_capThirteenRecord :
    ∃ S : Finset (TernarySpace 13),
      IsCapSet S ∧ S.card = 27200 ∧ (S.filter (fun z => z 12 = 1)).card = 12928 := by
  have hBase : ∃ S : Finset (TernarySpace 7),
      IsCapSet S ∧ S.card = 236 ∧ (S.filter (fun x => x 6 = 1)).card = 112 :=
    ⟨calderbankFishburnCap, calderbankFishburnCap_isCapSet,
     card_calderbankFishburnCap, card_calderbankFishburnCap_topOne⟩
  rcases hBase with ⟨S, hCap, hCard, hTop⟩
  exact exists_substSeven_with_topOne (m := 6) (d := 13) rfl (12 : Fin 13) rfl
    hCap 6 hCard hTop (by decide) (by decide)

theorem exists_capThirteen_beats_baseline :
    ∃ S : Finset (TernarySpace 13), IsCapSet S ∧ 26432 < S.card := by
  rcases exists_capThirteenRecord with ⟨S, hCap, hCard, _⟩
  exact ⟨S, hCap, by omega⟩

/-! ### Dimension `15`: `129,088` (`> 124,928`, Karapetyan & Karapetyan `arXiv:2601.16917`) -/

/-- Certified `129,088`-point cap set in `AG(15, 3)`, surpassing Karapetyan–Karapetyan `124,928`. -/
theorem exists_capFifteenRecord :
    ∃ S : Finset (TernarySpace 15), IsCapSet S ∧ S.card = 129088 := by
  have hBase : ∃ S : Finset (TernarySpace 10),
      IsCapSet S ∧ S.card = 2432 ∧
      (S.filter (fun w => w 7 + w 8 + w 9 + 2 = 0)).card = 1068 :=
    ⟨edelCapTen, edelCapTen_isCapSet, card_edelCapTen, card_edelCapTen_tangentSection⟩
  rcases hBase with ⟨S, hCap, hCard, hSec⟩
  exact exists_substSix_card (m := 9) (d := 15) rfl
    hCap 7 (twoCoordWeights 7 8) 2
    (fun w => w 7 + w 8 + w 9 + 2 = 0)
    (fun x => by
      have hVal :
          x 7 + (∑ j : Fin 9, twoCoordWeights 7 8 j * x ((7 : Fin 10).succAbove j)) + 2 =
            x 7 + x 8 + x 9 + 2 := by
        rw [sum_twoCoordWeights (7 : Fin 9) (8 : Fin 9) (by decide)]
        have h1 : x ((7 : Fin 10).succAbove 7) = x 8 := congrArg x (Fin.ext rfl)
        have h2 : x ((7 : Fin 10).succAbove 8) = x 9 := congrArg x (Fin.ext rfl)
        rw [h1, h2]
        ring
      rw [hVal])
    hCard hSec (by decide)

theorem exists_capFifteen_beats_karapetyan :
    ∃ S : Finset (TernarySpace 15), IsCapSet S ∧ 124928 < S.card := by
  rcases exists_capFifteenRecord with ⟨S, hCap, hCard⟩
  exact ⟨S, hCap, by omega⟩

/-! ### Dimension `16`: `294,400` (`> 274,432`, Karapetyan CSIT 2025) -/

/-- Certified `294,400`-point cap set in `AG(16, 3)` with `117,312`-point second-factor noncentral
section `{z | z 12 + z 13 + z 14 + 2 = 0}`. -/
theorem exists_capSixteenRecord :
    ∃ S : Finset (TernarySpace 16),
      IsCapSet S ∧ S.card = 294400 ∧
      (S.filter (fun z => z 12 + z 13 + z 14 + 2 = 0)).card = 117312 := by
  rcases exists_holdenCapEleven with ⟨S, hCap, hCard, hSec⟩
  exact exists_substSix_with_secondAlphaOne (m := 10) (d := 16) rfl
    (12 : Fin 16) (13 : Fin 16) (14 : Fin 16) rfl rfl rfl
    hCap 1 (twoCoordWeights 2 3) 2
    (fun w => w 1 + w 3 + w 4 + 2 = 0)
    (fun x => by
      have hVal :
          x 1 + (∑ j : Fin 10, twoCoordWeights 2 3 j * x ((1 : Fin 11).succAbove j)) + 2 =
            x 1 + x 3 + x 4 + 2 := by
        rw [sum_twoCoordWeights (2 : Fin 10) (3 : Fin 10) (by decide)]
        have h1 : x ((1 : Fin 11).succAbove 2) = x 3 := congrArg x (Fin.ext rfl)
        have h2 : x ((1 : Fin 11).succAbove 3) = x 4 := congrArg x (Fin.ext rfl)
        rw [h1, h2]
        ring
      rw [hVal])
    hCard hSec (by decide) (by decide)

theorem exists_capSixteen_beats_karapetyan :
    ∃ S : Finset (TernarySpace 16), IsCapSet S ∧ 274432 < S.card := by
  rcases exists_capSixteenRecord with ⟨S, hCap, hCard, _⟩
  exact ⟨S, hCap, by omega⟩

/-! ### Dimension `17`: `664,832` (`> 643,328`) -/

/-- First-five weight vector on `Fin 11` for eliminating `w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + 2 = 0`. -/
def weightsFirstFiveEleven : Fin 11 → ZMod 3 :=
  fun j => if j.val < 5 then 1 else 0

lemma sum_weightsFirstFiveEleven (x : TernarySpace 12) :
    x 0 + (∑ j : Fin 11, weightsFirstFiveEleven j * x ((0 : Fin 12).succAbove j)) + 2 =
      hillAlphaAll (leftProj (m := 6) (r := 6) x) := by
  have hUniv : (Finset.univ : Finset (Fin 11)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  rw [hUniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  change x 0 + (1 * x ((0 : Fin 12).succAbove 0) +
    (1 * x ((0 : Fin 12).succAbove 1) +
    (1 * x ((0 : Fin 12).succAbove 2) +
    (1 * x ((0 : Fin 12).succAbove 3) +
    (1 * x ((0 : Fin 12).succAbove 4) +
    (0 * x ((0 : Fin 12).succAbove 5) +
    (0 * x ((0 : Fin 12).succAbove 6) +
    (0 * x ((0 : Fin 12).succAbove 7) +
    (0 * x ((0 : Fin 12).succAbove 8) +
    (0 * x ((0 : Fin 12).succAbove 9) +
    0 * x ((0 : Fin 12).succAbove 10))))))))))) + 2 =
    x (Fin.castAdd 6 0) + x (Fin.castAdd 6 1) + x (Fin.castAdd 6 2) +
    x (Fin.castAdd 6 3) + x (Fin.castAdd 6 4) + x (Fin.castAdd 6 5) + 2
  have a1 : x ((0 : Fin 12).succAbove 0) = x 1 := congrArg x (Fin.ext rfl)
  have a2 : x ((0 : Fin 12).succAbove 1) = x 2 := congrArg x (Fin.ext rfl)
  have a3 : x ((0 : Fin 12).succAbove 2) = x 3 := congrArg x (Fin.ext rfl)
  have a4 : x ((0 : Fin 12).succAbove 3) = x 4 := congrArg x (Fin.ext rfl)
  have a5 : x ((0 : Fin 12).succAbove 4) = x 5 := congrArg x (Fin.ext rfl)
  have b0 : x (Fin.castAdd 6 0) = x 0 := congrArg x (Fin.ext rfl)
  have b1 : x (Fin.castAdd 6 1) = x 1 := congrArg x (Fin.ext rfl)
  have b2 : x (Fin.castAdd 6 2) = x 2 := congrArg x (Fin.ext rfl)
  have b3 : x (Fin.castAdd 6 3) = x 3 := congrArg x (Fin.ext rfl)
  have b4 : x (Fin.castAdd 6 4) = x 4 := congrArg x (Fin.ext rfl)
  have b5 : x (Fin.castAdd 6 5) = x 5 := congrArg x (Fin.ext rfl)
  rw [a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5]
  ring

/-- Certified `664,832`-point cap set in `AG(17, 3)` with `266,544`-point orthogonal noncentral
section `{z | z 7 + z 8 + z 9 + 2 = 0}`. -/
theorem exists_capSeventeenRecord :
    ∃ S : Finset (TernarySpace 17),
      IsCapSet S ∧ S.card = 664832 ∧
      (S.filter (fun z => z 7 + z 8 + z 9 + 2 = 0)).card = 266544 := by
  have hBase : ∃ S : Finset (TernarySpace 12),
      IsCapSet S ∧ S.card = 12928 ∧
      (S.filter (fun w => hillAlphaAll (leftProj (m := 6) (r := 6) w) = 0)).card = 5232 ∧
      (S.filter (fun w => hillAlphaOne (rightProj (m := 6) (r := 6) w) = 0)).card = 5184 ∧
      ((S.filter (fun w => hillAlphaOne (rightProj (m := 6) (r := 6) w) = 0)).filter
        (fun w => hillAlphaAll (leftProj (m := 6) (r := 6) w) = 0)).card = 2097 :=
    ⟨edelCapTwelve, edelCapTwelve_isCapSet, card_edelCapTwelve,
     card_edelCapTwelve_firstAllSection, card_edelCapTwelve_secondAlphaOneSection,
     card_edelCapTwelve_jointOrthogonalSection⟩
  rcases hBase with ⟨S, hCap, hCard, hSec₁, hSec₂, hSec₁₂⟩
  exact exists_substSix_with_leftSection (m := 11) (d := 17) rfl
    (7 : Fin 11) (8 : Fin 11) (9 : Fin 11)
    (7 : Fin 17) (8 : Fin 17) (9 : Fin 17) rfl rfl rfl
    hCap 0 weightsFirstFiveEleven 2
    (fun w => hillAlphaAll (leftProj (m := 6) (r := 6) w) = 0)
    (fun w => hillAlphaOne (rightProj (m := 6) (r := 6) w) = 0)
    (fun x => by rw [sum_weightsFirstFiveEleven])
    (fun x => by
      have h1 : x ((0 : Fin 12).succAbove 7) = rightProj (m := 6) (r := 6) x 2 :=
        congrArg x (Fin.ext rfl)
      have h2 : x ((0 : Fin 12).succAbove 8) = rightProj (m := 6) (r := 6) x 3 :=
        congrArg x (Fin.ext rfl)
      have h3 : x ((0 : Fin 12).succAbove 9) = rightProj (m := 6) (r := 6) x 4 :=
        congrArg x (Fin.ext rfl)
      unfold hillAlphaOne
      rw [h1, h2, h3])
    hCard hSec₁ hSec₂ hSec₁₂ (by decide) (by decide)

theorem exists_capSeventeen_beats_baseline :
    ∃ S : Finset (TernarySpace 17), IsCapSet S ∧ 643328 < S.card := by
  rcases exists_capSeventeenRecord with ⟨S, hCap, hCard, _⟩
  exact ⟨S, hCap, by omega⟩

/-! ### Dimension `18`: `1,490,944` (`> 1,447,936`) -/

/-- Certified `1,490,944`-point cap set in `AG(18, 3)`. -/
theorem exists_capEighteenRecord :
    ∃ S : Finset (TernarySpace 18), IsCapSet S ∧ S.card = 1490944 := by
  rcases exists_capThirteenRecord with ⟨S, hCap, hCard, hTop⟩
  exact exists_substSix_card (m := 12) (d := 18) rfl
    hCap 12 0 2 (fun z => z 12 = 1) (singleCoord_one_iff 12)
    hCard hTop (by decide)

theorem exists_capEighteen_beats_baseline :
    ∃ S : Finset (TernarySpace 18), IsCapSet S ∧ 1447936 < S.card := by
  rcases exists_capEighteenRecord with ⟨S, hCap, hCard⟩
  exact ⟨S, hCap, by omega⟩

/-! ### Dimension `19`: `3,137,024` (`> 3,051,008`) -/

/-- Certified `3,137,024`-point cap set in `AG(19, 3)`. -/
theorem exists_capNineteenRecord :
    ∃ S : Finset (TernarySpace 19), IsCapSet S ∧ S.card = 3137024 := by
  rcases exists_capThirteenRecord with ⟨S, hCap, hCard, hTop⟩
  exact exists_substSeven_card (m := 12) (d := 19) rfl
    hCap 12 0 2 (fun z => z 12 = 1) (singleCoord_one_iff 12)
    hCard hTop (by decide)

theorem exists_capNineteen_beats_baseline :
    ∃ S : Finset (TernarySpace 19), IsCapSet S ∧ 3051008 < S.card := by
  rcases exists_capNineteenRecord with ⟨S, hCap, hCard⟩
  exact ⟨S, hCap, by omega⟩

/-! ### Dimension `20`: `6,905,856` (`> 6,619,136`) -/

/-- Intermediate `125,952`-point cap set `Φ(K_{1104}; T_7(172, 64, 64)) ⊆ AG(15, 3)` with
`59,904`-point top section `{z | z 14 = 1}`. -/
theorem exists_capFifteenBridge :
    ∃ S : Finset (TernarySpace 15),
      IsCapSet S ∧ S.card = 125952 ∧ (S.filter (fun z => z 14 = 1)).card = 59904 := by
  have hBase : ∃ S : Finset (TernarySpace 9),
      IsCapSet S ∧ S.card = 1104 ∧ (S.filter (fun x => x 8 = 1)).card = 512 :=
    ⟨holdenCapNine, holdenCapNine_isCapSet, card_holdenCapNine, card_holdenCapNine_topOne⟩
  rcases hBase with ⟨S, hCap, hCard, hTop⟩
  exact exists_substSeven_with_topOne (m := 8) (d := 15) rfl (14 : Fin 15) rfl
    hCap 8 hCard hTop (by decide) (by decide)

/-- Certified `6,905,856`-point cap set in `AG(20, 3)`. -/
theorem exists_capTwentyRecord :
    ∃ S : Finset (TernarySpace 20), IsCapSet S ∧ S.card = 6905856 := by
  rcases exists_capFifteenBridge with ⟨S, hCap, hCard, hTop⟩
  exact exists_substSix_card (m := 14) (d := 20) rfl
    hCap 14 0 2 (fun z => z 14 = 1) (singleCoord_one_iff 14)
    hCard hTop (by decide)

theorem exists_capTwenty_beats_baseline :
    ∃ S : Finset (TernarySpace 20), IsCapSet S ∧ 6619136 < S.card := by
  rcases exists_capTwentyRecord with ⟨S, hCap, hCard⟩
  exact ⟨S, hCap, by omega⟩

/-! ### Dimension `21`: `15,051,776` (`> 14,272,512 > 13,991,936`) -/

/-- Certified `15,051,776`-point cap set in `AG(21, 3)`. -/
theorem exists_capTwentyOneRecord :
    ∃ S : Finset (TernarySpace 21), IsCapSet S ∧ S.card = 15051776 := by
  rcases exists_capSixteenRecord with ⟨S, hCap, hCard, hSec⟩
  exact exists_substSix_card (m := 15) (d := 21) rfl
    hCap 12 (twoCoordWeights 12 13) 2
    (fun z => z 12 + z 13 + z 14 + 2 = 0)
    (fun x => by
      have hVal :
          x 12 + (∑ j : Fin 15, twoCoordWeights 12 13 j * x ((12 : Fin 16).succAbove j)) + 2 =
            x 12 + x 13 + x 14 + 2 := by
        rw [sum_twoCoordWeights (12 : Fin 15) (13 : Fin 15) (by decide)]
        have h1 : x ((12 : Fin 16).succAbove 12) = x 13 := congrArg x (Fin.ext rfl)
        have h2 : x ((12 : Fin 16).succAbove 13) = x 14 := congrArg x (Fin.ext rfl)
        rw [h1, h2]
        ring
      rw [hVal])
    hCard hSec (by decide)

theorem exists_capTwentyOne_beats_product_baseline :
    ∃ S : Finset (TernarySpace 21), IsCapSet S ∧ 14272512 < S.card := by
  rcases exists_capTwentyOneRecord with ⟨S, hCap, hCard⟩
  exact ⟨S, hCap, by omega⟩

theorem exists_capTwentyOne_beats_karapetyan :
    ∃ S : Finset (TernarySpace 21), IsCapSet S ∧ 13991936 < S.card := by
  rcases exists_capTwentyOneRecord with ⟨S, hCap, hCard⟩
  exact ⟨S, hCap, by omega⟩

/-! ### Dimension `22`: `34,068,736` (`> 32,993,536 > 30,294,016`) -/

/-- Certified `34,068,736`-point cap set in `AG(22, 3)`. -/
theorem exists_capTwentyTwoRecord :
    ∃ S : Finset (TernarySpace 22), IsCapSet S ∧ S.card = 34068736 := by
  rcases exists_capSeventeenRecord with ⟨S, hCap, hCard, hSec⟩
  exact exists_substSix_card (m := 16) (d := 22) rfl
    hCap 7 (twoCoordWeights 7 8) 2
    (fun z => z 7 + z 8 + z 9 + 2 = 0)
    (fun x => by
      have hVal :
          x 7 + (∑ j : Fin 16, twoCoordWeights 7 8 j * x ((7 : Fin 17).succAbove j)) + 2 =
            x 7 + x 8 + x 9 + 2 := by
        rw [sum_twoCoordWeights (7 : Fin 16) (8 : Fin 16) (by decide)]
        have h1 : x ((7 : Fin 17).succAbove 7) = x 8 := congrArg x (Fin.ext rfl)
        have h2 : x ((7 : Fin 17).succAbove 8) = x 9 := congrArg x (Fin.ext rfl)
        rw [h1, h2]
        ring
      rw [hVal])
    hCard hSec (by decide)

theorem exists_capTwentyTwo_beats_square_baseline :
    ∃ S : Finset (TernarySpace 22), IsCapSet S ∧ 32993536 < S.card := by
  rcases exists_capTwentyTwoRecord with ⟨S, hCap, hCard⟩
  exact ⟨S, hCap, by omega⟩

theorem exists_capTwentyTwo_beats_karapetyan :
    ∃ S : Finset (TernarySpace 22), IsCapSet S ∧ 30294016 < S.card := by
  rcases exists_capTwentyTwoRecord with ⟨S, hCap, hCard⟩
  exact ⟨S, hCap, by omega⟩

/-! ## Affine-Centroid Reflection-Lift Obstruction Theorem -/

lemma zmodThree_eq_zero_of_eq_neg : ∀ a : ZMod 3, a = -a → a = 0 := by
  decide

/-- Central symmetry (`x ∈ S → -x ∈ S`), packaged as an inductive `Prop` structure so
dimension-bridging comparisons never unfold `@[reducible] Finset.instSetLike` on large `Finset`s. -/
structure NegClosed {d : ℕ} (S : Finset (TernarySpace d)) : Prop where
  mem_neg : ∀ x ∈ S, -x ∈ S

/-- Cross-layer zero-sum avoidance, packaged as an inductive `Prop` structure. -/
structure AvoidZeroSumTriple {d : ℕ} (A B C : Finset (TernarySpace d)) : Prop where
  avoid : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, a + b + c ≠ 0

/-- Any centrally symmetric subset `S ⊆ AG(d, 3)` (`NegClosed S`) has zero vector sum `∑ x ∈ S, x = 0`. -/
theorem sum_eq_zero_of_negClosed {d : ℕ} (S : Finset (TernarySpace d))
    (hNeg : NegClosed S) :
    ∑ x ∈ S, x = 0 := by
  have hImg : S.image (fun x : TernarySpace d => -x) = S := by
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hNeg.mem_neg x hx
    · intro hy; exact ⟨-y, hNeg.mem_neg y hy, neg_neg y⟩
  have hSum : ∑ x ∈ S, x = -(∑ x ∈ S, x) := by
    calc
      ∑ x ∈ S, x = ∑ y ∈ S.image (fun x : TernarySpace d => -x), y := by rw [hImg]
      _ = ∑ x ∈ S, (-x) := Finset.sum_image (fun _ _ _ _ h => neg_inj.mp h)
      _ = -(∑ x ∈ S, x) := Finset.sum_neg_distrib (f := fun x : TernarySpace d => x)
  funext i
  exact zmodThree_eq_zero_of_eq_neg _ (congrFun hSum i)

lemma encodeSix_neg (x : TernarySpace 6) :
    encodeSix (-x) = negSumSix (encodeSix x) ⟨0, by decide⟩ := by
  apply decodeSix_injective
  rw [decodeSix_encodeSix, decodeSix_negSumSix, decodeSix_encodeSix]
  have hZero : decodeSix ⟨0, by decide⟩ = 0 := by
    funext i; fin_cases i <;> rfl
  rw [hZero, add_zero]

lemma liftSix_negClosed {pred : Fin 729 → Bool}
    (h : ((collectSix pred).all (fun c => pred (negSumSix c ⟨0, by decide⟩))) = true) :
    NegClosed (liftSix pred) := by
  refine ⟨fun x hx => ?_⟩
  rw [mem_liftSix] at hx ⊢
  rw [encodeSix_neg]
  rw [List.all_eq_true] at h
  exact h _ (mem_collectSix.mpr hx)

lemma hillCap_negClosed : NegClosed hillCap := by
  have hU : hillCap = liftSix (fun c => predHillSparse c || predEvenCube c) := union_liftSix _ _
  rw [hU]
  exact liftSix_negClosed (by decide)

lemma hillCompCap_negClosed : NegClosed hillCompCap := by
  have hU : hillCompCap = liftSix (fun c => predHillCompSparse c || predEvenCube c) :=
    union_liftSix _ _
  rw [hU]
  exact liftSix_negClosed (by decide)

lemma axisCapSix_negClosed : NegClosed axisCapSix :=
  liftSix_negClosed (by decide)

theorem hillCap_sum_eq_zero : ∑ x ∈ hillCap, x = 0 :=
  sum_eq_zero_of_negClosed hillCap hillCap_negClosed

theorem hillCap_card_mod_three_ne_zero : (hillCap.card : ZMod 3) ≠ 0 := by
  rw [card_hillCap]; decide

lemma encodeFour_neg (x : TernarySpace 4) :
    encodeFour (-x) = negSumFour (encodeFour x) ⟨0, by decide⟩ := by
  apply decodeFour_injective
  rw [decodeFour_encodeFour, decodeFour_negSumFour, decodeFour_encodeFour]
  have hZero : decodeFour ⟨0, by decide⟩ = 0 := by
    funext i; fin_cases i <;> rfl
  rw [hZero, add_zero]

lemma blockSetFour_negClosed (k : Fin 5) : ∀ z ∈ blockSetFour k, -z ∈ blockSetFour k := by
  intro z hz
  rw [blockSetFour, mem_liftFour] at hz ⊢
  rw [encodeFour_neg]
  have hAll : ∀ k : Fin 5,
      (((List.finRange 81).filter (predBlockFour k)).all
        (fun c => predBlockFour k (negSumFour c ⟨0, by decide⟩))) = true := by decide
  have hk := hAll k
  rw [List.all_eq_true] at hk
  exact hk _ (List.mem_filter.mpr ⟨List.mem_finRange _, hz⟩)

lemma concatVec_neg {m r : ℕ} (u : TernarySpace m) (v : TernarySpace r) :
    -(concatVec u v) = concatVec (-u) (-v) := by
  funext idx
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) idx <;> simp [concatVec]

lemma reflectionLift_negClosed {m : ℕ} (S : Finset (TernarySpace (m + 2)))
    (hNeg : NegClosed S) (hSym : IsTwoNegInvariant S) :
    NegClosed (reflectionLift S) := by
  refine ⟨fun w hw => ?_⟩
  simp only [reflectionLift, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_concatSet, mem_retainedFiberTwo] at hw ⊢
  rcases hw with ⟨k, v, hv, z, hz, rfl⟩
  refine ⟨k, -v, ?_, -z, blockSetFour_negClosed k z hz, (concatVec_neg v z).symm⟩
  have h1 : concatVec (-v) (-(dirRepTwo k)) ∈ S := by
    rw [← concatVec_neg]; exact hNeg.mem_neg _ hv
  have h2 := hSym (-v) (-(dirRepTwo k)) h1
  simpa using h2

theorem funsearchCapEight_negClosed : NegClosed funsearchCapEight :=
  reflectionLift_negClosed (m := 4) hillCap hillCap_negClosed hillCap_twoNegInvariant

theorem holdenMiddleEight_negClosed : NegClosed holdenMiddleEight :=
  reflectionLift_negClosed (m := 4) axisCapSix axisCapSix_negClosed axisCapSix_twoNegInvariant

theorem funsearchPartnerEight_negClosed : NegClosed funsearchPartnerEight :=
  reflectionLift_negClosed (m := 4) hillCompCap hillCompCap_negClosed hillCompCap_twoNegInvariant

theorem funsearchCapEight_sum_eq_zero : ∑ w ∈ funsearchCapEight, w = 0 :=
  sum_eq_zero_of_negClosed funsearchCapEight funsearchCapEight_negClosed

theorem funsearchCapEight_card_mod_three_ne_zero : (funsearchCapEight.card : ZMod 3) ≠ 0 := by
  rw [card_funsearchCapEight]; decide

/-- Three-layer centroid theorem: if all three layers have zero vector sum and the top/bottom
layers have equal cardinality, then `threeLayerSet U_pos U_zero U_neg` has zero vector sum. -/
lemma eval_ternary_sum {d : ℕ} {α : Type*} (T : Finset α)
    (g : α → TernarySpace d) (idx : Fin d) :
    (∑ a ∈ T, g a) idx = ∑ a ∈ T, g a idx := by
  induction T using Finset.cons_induction with
  | empty => rfl
  | cons a T ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Pi.add_apply, ih]

theorem threeLayerSet_sum_eq_zero {m : ℕ}
    (U_pos U_zero U_neg : Finset (TernarySpace m))
    (hPos : ∑ u ∈ U_pos, u = 0)
    (hZero : ∑ u ∈ U_zero, u = 0)
    (hNeg : ∑ u ∈ U_neg, u = 0)
    (hBal : U_pos.card = U_neg.card) :
    ∑ w ∈ threeLayerSet U_pos U_zero U_neg, w = 0 := by
  have sum_layer : ∀ (U : Finset (TernarySpace m)) (t : ZMod 3),
      ∑ u ∈ U, u = 0 →
      ∑ w ∈ concatSet U {scalarVec t}, w =
        concatVec (0 : TernarySpace m) (fun _ => (U.card : ZMod 3) * t) := by
    intro U t hU0
    have hImg : concatSet U {scalarVec t} =
        U.image (fun u => concatVec u (scalarVec t)) := by
      ext w
      simp only [mem_concatSet, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro ⟨u, hu, _, rfl, rfl⟩
        exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, hu, scalarVec t, rfl, rfl⟩
    rw [hImg, Finset.sum_image (fun u₁ _ u₂ _ h => by simpa using congrArg leftProj h)]
    funext idx
    rw [eval_ternary_sum]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · simp only [concatVec, Fin.addCases_left]
      rw [← eval_ternary_sum U (fun x => x) i, hU0]
    · fin_cases j
      simp only [concatVec, Fin.addCases_right, scalarVec]
      rw [Finset.sum_const, nsmul_eq_mul]
  unfold threeLayerSet
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have hd1 := disjoint_layer_scalars U_pos U_zero h10
  have hd2 := Finset.disjoint_union_left.mpr
    ⟨disjoint_layer_scalars U_pos U_neg h12, disjoint_layer_scalars U_zero U_neg h02⟩
  rw [Finset.sum_union hd2, Finset.sum_union hd1,
      sum_layer U_pos 1 hPos, sum_layer U_zero 0 hZero, sum_layer U_neg 2 hNeg, ← hBal]
  funext idx
  refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
  · simp only [Pi.add_apply, Pi.zero_apply, concatVec, Fin.addCases_left, add_zero]
  · fin_cases j
    change (concatVec (0 : TernarySpace m) (fun _ => (U_pos.card : ZMod 3) * 1)) (Fin.natAdd m 0) +
           (concatVec (0 : TernarySpace m) (fun _ => (U_zero.card : ZMod 3) * 0)) (Fin.natAdd m 0) +
           (concatVec (0 : TernarySpace m) (fun _ => (U_pos.card : ZMod 3) * 2)) (Fin.natAdd m 0) = 0
    simp only [concatVec, Fin.addCases_right]
    have hOneTwo : (1 : ZMod 3) + 2 = 0 := by decide
    calc
      (U_pos.card : ZMod 3) * 1 + (U_zero.card : ZMod 3) * 0 + (U_pos.card : ZMod 3) * 2
        = (U_pos.card : ZMod 3) * ((1 : ZMod 3) + 2) := by ring
      _ = 0 := by rw [hOneTwo, mul_zero]

theorem calderbankFishburnCap_sum_eq_zero : ∑ w ∈ calderbankFishburnCap, w = 0 :=
  threeLayerSet_sum_eq_zero hillCap axisCapSix hillCompCap
    hillCap_sum_eq_zero
    (sum_eq_zero_of_negClosed axisCapSix axisCapSix_negClosed)
    (sum_eq_zero_of_negClosed hillCompCap hillCompCap_negClosed)
    (by rw [card_hillCap, card_hillCompCap])

theorem calderbankFishburnCap_card_mod_three_ne_zero :
    (calderbankFishburnCap.card : ZMod 3) ≠ 0 := by
  rw [card_calderbankFishburnCap]; decide

/-- Every affine bijection `g(x) = L x + b` preserving `hillCap` fixes the origin (`b = 0`). -/
theorem hillCap_affineAutomorphism_fixes_origin
    {L : TernarySpace 6 → TernarySpace 6}
    (hZero : L 0 = 0) (hAdd : ∀ x y, L (x + y) = L x + L y)
    {b : TernarySpace 6}
    (hInj : Set.InjOn (fun x => L x + b) hillCap)
    (hImg : hillCap.image (fun x => L x + b) = hillCap) :
    b = 0 :=
  affineMap_fixes_origin_of_zero_sum (S := hillCap) hillCap_card_mod_three_ne_zero
    hillCap_sum_eq_zero hZero hAdd hInj hImg

/-- Every affine bijection `g(x) = L x + b` preserving `calderbankFishburnCap` fixes `0` (`b = 0`). -/
theorem calderbankFishburnCap_affineAutomorphism_fixes_origin
    {L : TernarySpace 7 → TernarySpace 7}
    (hZero : L 0 = 0) (hAdd : ∀ x y, L (x + y) = L x + L y)
    {b : TernarySpace 7}
    (hInj : Set.InjOn (fun x => L x + b) calderbankFishburnCap)
    (hImg : calderbankFishburnCap.image (fun x => L x + b) = calderbankFishburnCap) :
    b = 0 :=
  affineMap_fixes_origin_of_zero_sum (S := calderbankFishburnCap)
    calderbankFishburnCap_card_mod_three_ne_zero
    calderbankFishburnCap_sum_eq_zero hZero hAdd hInj hImg

/-- Every affine bijection `g(x) = L x + b` preserving `funsearchCapEight` fixes `0` (`b = 0`). -/
theorem funsearchCapEight_affineAutomorphism_fixes_origin
    {L : TernarySpace 8 → TernarySpace 8}
    (hZero : L 0 = 0) (hAdd : ∀ x y, L (x + y) = L x + L y)
    {b : TernarySpace 8}
    (hInj : Set.InjOn (fun x => L x + b) funsearchCapEight)
    (hImg : funsearchCapEight.image (fun x => L x + b) = funsearchCapEight) :
    b = 0 :=
  affineMap_fixes_origin_of_zero_sum (S := funsearchCapEight)
    funsearchCapEight_card_mod_three_ne_zero
    funsearchCapEight_sum_eq_zero hZero hAdd hInj hImg

/-! ## Sharp Linear Codimension-Two Upper Bound (`≤ 16`) on `hillCap` via Dual Signed-Permutation Orbits -/

/-- Standard bilinear dot product on `TernarySpace 6`. -/
def dotSix (u x : TernarySpace 6) : ZMod 3 :=
  u 0 * x 0 + u 1 * x 1 + u 2 * x 2 + u 3 * x 3 + u 4 * x 4 + u 5 * x 5

/-- Code-level dot product modulo `3` on `Fin 729`. -/
def dotCodeSix (a b : Fin 729) : ℕ :=
  (digitSix a.val 0 * digitSix b.val 0 +
   digitSix a.val 1 * digitSix b.val 1 +
   digitSix a.val 2 * digitSix b.val 2 +
   digitSix a.val 3 * digitSix b.val 3 +
   digitSix a.val 4 * digitSix b.val 4 +
   digitSix a.val 5 * digitSix b.val 5) % 3

lemma dotSix_eq_zero_iff_dotCodeSix (u x : TernarySpace 6) :
    dotSix u x = 0 ↔ dotCodeSix (encodeSix u) (encodeSix x) = 0 := by
  have hMod : ∀ s : ℕ, ((s : ZMod 3) = 0) ↔ s % 3 = 0 := by
    intro s
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_iff_mod_eq_zero
  have hCast :
      dotSix u x =
        (((u 0).val * (x 0).val + (u 1).val * (x 1).val + (u 2).val * (x 2).val +
          (u 3).val * (x 3).val + (u 4).val * (x 4).val + (u 5).val * (x 5).val : ℕ) : ZMod 3) := by
    push_cast
    simp only [ZMod.natCast_zmod_val, dotSix]
  rw [hCast, hMod]
  dsimp [dotCodeSix, encodeSix]
  repeat rw [digitSix_packSix _ (fun j => ZMod.val_lt _)]

/-- Six primal signed-permutation generators preserving `hillCap` (`0` = identity). -/
def primalHillGen (op : Fin 6) (x : TernarySpace 6) : TernarySpace 6 :=
  match op.val with
  | 0 => x
  | 1 => fun i =>
      match i.val with
      | 0 => x 0 | 1 => x 1 | 2 => x 3 | 3 => x 2 | 4 => x 5 | _ => x 4
  | 2 => fun i =>
      match i.val with
      | 0 => x 1 | 1 => x 2 | 2 => x 0 | 3 => x 5 | 4 => x 3 | _ => x 4
  | 3 => fun i =>
      match i.val with
      | 0 => -(x 0) | 1 => -(x 1) | 2 => x 2 | 3 => x 3 | 4 => x 4 | _ => x 5
  | 4 => fun i =>
      match i.val with
      | 0 => x 2 | 1 => x 0 | 2 => x 1 | 3 => x 4 | 4 => x 5 | _ => x 3
  | _ => -x

/-- Adjoint dual generators satisfying `dotSix u (primalHillGen op x) = dotSix (dualHillGen op u) x`. -/
def dualHillGen (op : Fin 6) (u : TernarySpace 6) : TernarySpace 6 :=
  match op.val with
  | 0 => u
  | 1 => fun i =>
      match i.val with
      | 0 => u 0 | 1 => u 1 | 2 => u 3 | 3 => u 2 | 4 => u 5 | _ => u 4
  | 2 => fun i =>
      match i.val with
      | 0 => u 2 | 1 => u 0 | 2 => u 1 | 3 => u 4 | 4 => u 5 | _ => u 3
  | 3 => fun i =>
      match i.val with
      | 0 => -(u 0) | 1 => -(u 1) | 2 => u 2 | 3 => u 3 | 4 => u 4 | _ => u 5
  | 4 => fun i =>
      match i.val with
      | 0 => u 1 | 1 => u 2 | 2 => u 0 | 3 => u 5 | 4 => u 3 | _ => u 4
  | _ => -u

/-- Explicit inverse index for both `primalHillGen` and `dualHillGen`. -/
def invHillGenIdx (op : Fin 6) : Fin 6 :=
  match op.val with
  | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 3 | 4 => 2 | _ => 5

lemma primalHillGen_leftInverse (op : Fin 6) (x : TernarySpace 6) :
    primalHillGen (invHillGenIdx op) (primalHillGen op x) = x := by
  fin_cases op <;> dsimp <;>
    (funext i; fin_cases i <;> dsimp [primalHillGen, invHillGenIdx] <;> simp)

lemma primalHillGen_rightInverse (op : Fin 6) (x : TernarySpace 6) :
    primalHillGen op (primalHillGen (invHillGenIdx op) x) = x := by
  fin_cases op <;> dsimp <;>
    (funext i; fin_cases i <;> dsimp [primalHillGen, invHillGenIdx] <;> simp)

lemma dualHillGen_leftInverse (op : Fin 6) (u : TernarySpace 6) :
    dualHillGen (invHillGenIdx op) (dualHillGen op u) = u := by
  fin_cases op <;> dsimp <;>
    (funext i; fin_cases i <;> dsimp [dualHillGen, invHillGenIdx] <;> simp)

lemma dualHillGen_smul (op : Fin 6) (c : ZMod 3) (u : TernarySpace 6) :
    dualHillGen op (fun i => c * u i) = fun i => c * dualHillGen op u i := by
  funext i
  match op, i with
  | ⟨0, _⟩, _ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨3, _⟩ | ⟨1, _⟩, ⟨4, _⟩ | ⟨1, _⟩, ⟨5, _⟩ => rfl
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨3, _⟩ | ⟨2, _⟩, ⟨4, _⟩ | ⟨2, _⟩, ⟨5, _⟩ => rfl
  | ⟨3, _⟩, ⟨0, _⟩ => change -(c * u 0) = c * -(u 0); ring
  | ⟨3, _⟩, ⟨1, _⟩ => change -(c * u 1) = c * -(u 1); ring
  | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨4, _⟩ | ⟨3, _⟩, ⟨5, _⟩ => rfl
  | ⟨4, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨4, _⟩, ⟨2, _⟩
  | ⟨4, _⟩, ⟨3, _⟩ | ⟨4, _⟩, ⟨4, _⟩ | ⟨4, _⟩, ⟨5, _⟩ => rfl
  | ⟨5, _⟩, j => change -(c * u j) = c * -(u j); ring

lemma dotSix_primalHillGen (op : Fin 6) (u x : TernarySpace 6) :
    dotSix u (primalHillGen op x) = dotSix (dualHillGen op u) x := by
  match op with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ =>
    change u 0 * x 0 + u 1 * x 1 + u 2 * x 3 + u 3 * x 2 + u 4 * x 5 + u 5 * x 4 =
      u 0 * x 0 + u 1 * x 1 + u 3 * x 2 + u 2 * x 3 + u 5 * x 4 + u 4 * x 5
    ring
  | ⟨2, _⟩ =>
    change u 0 * x 1 + u 1 * x 2 + u 2 * x 0 + u 3 * x 5 + u 4 * x 3 + u 5 * x 4 =
      u 2 * x 0 + u 0 * x 1 + u 1 * x 2 + u 4 * x 3 + u 5 * x 4 + u 3 * x 5
    ring
  | ⟨3, _⟩ =>
    change u 0 * -(x 0) + u 1 * -(x 1) + u 2 * x 2 + u 3 * x 3 + u 4 * x 4 + u 5 * x 5 =
      -(u 0) * x 0 + -(u 1) * x 1 + u 2 * x 2 + u 3 * x 3 + u 4 * x 4 + u 5 * x 5
    ring
  | ⟨4, _⟩ =>
    change u 0 * x 2 + u 1 * x 0 + u 2 * x 1 + u 3 * x 4 + u 4 * x 5 + u 5 * x 3 =
      u 1 * x 0 + u 2 * x 1 + u 0 * x 2 + u 5 * x 3 + u 3 * x 4 + u 4 * x 5
    ring
  | ⟨5, _⟩ =>
    change u 0 * -(x 0) + u 1 * -(x 1) + u 2 * -(x 2) + u 3 * -(x 3) + u 4 * -(x 4) + u 5 * -(x 5) =
      -(u 0) * x 0 + -(u 1) * x 1 + -(u 2) * x 2 + -(u 3) * x 3 + -(u 4) * x 4 + -(u 5) * x 5
    ring

def predHillCapCode (c : Fin 729) : Bool :=
  predHillSparse c || predEvenCube c

def primalHillGenCode (op : Fin 6) (c : Fin 729) : Fin 729 :=
  encodeSix (primalHillGen op (decodeSix c))

lemma primalHillGen_mem_hillCap (op : Fin 6) {x : TernarySpace 6} (hx : x ∈ hillCap) :
    primalHillGen op x ∈ hillCap := by
  have hU : hillCap = liftSix predHillCapCode := union_liftSix _ _
  rw [hU, mem_liftSix] at hx ⊢
  have hCheck : ∀ op : Fin 6,
      ((collectSix predHillCapCode).all (fun c => predHillCapCode (primalHillGenCode op c))) = true := by
    decide
  have hOp := hCheck op
  rw [List.all_eq_true] at hOp
  have hc := hOp (encodeSix x) (mem_collectSix.mpr hx)
  dsimp [primalHillGenCode] at hc
  rwa [decodeSix_encodeSix] at hc

lemma card_hillCap_dot_dualHillGen (op : Fin 6) (u v : TernarySpace 6) :
    (hillCap.filter (fun x => dotSix u x = 0 ∧ dotSix v x = 0)).card =
      (hillCap.filter (fun y => dotSix (dualHillGen op u) y = 0 ∧ dotSix (dualHillGen op v) y = 0)).card := by
  let f : TernarySpace 6 ↪ TernarySpace 6 :=
    ⟨primalHillGen (invHillGenIdx op),
     Function.LeftInverse.injective (primalHillGen_rightInverse op)⟩
  have hMap :
      (hillCap.filter (fun x => dotSix u x = 0 ∧ dotSix v x = 0)).map f =
        hillCap.filter (fun y => dotSix (dualHillGen op u) y = 0 ∧ dotSix (dualHillGen op v) y = 0) := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, f, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨x, ⟨hxH, hu, hv⟩, rfl⟩
      refine ⟨primalHillGen_mem_hillCap (invHillGenIdx op) hxH, ?_, ?_⟩
      · rwa [← dotSix_primalHillGen op u _, primalHillGen_rightInverse]
      · rwa [← dotSix_primalHillGen op v _, primalHillGen_rightInverse]
    · rintro ⟨hyH, hu, hv⟩
      refine ⟨primalHillGen op y, ⟨?_, ?_, ?_⟩, primalHillGen_leftInverse op y⟩
      · exact primalHillGen_mem_hillCap op hyH
      · rwa [dotSix_primalHillGen op u y]
      · rwa [dotSix_primalHillGen op v y]
  rw [← hMap, Finset.card_map]

/-- Apply `n` packed base-`6` dual steps to `u : TernarySpace 6`. -/
def applyDualSteps : ℕ → ℕ → TernarySpace 6 → TernarySpace 6
  | 0, _, u => u
  | n + 1, w, u =>
      applyDualSteps n (w / 6) (dualHillGen ⟨w % 6, Nat.mod_lt _ (by decide)⟩ u)

lemma card_hillCap_dot_applyDualSteps :
    ∀ (n w : ℕ) (u v : TernarySpace 6),
      (hillCap.filter (fun x => dotSix u x = 0 ∧ dotSix v x = 0)).card =
        (hillCap.filter
          (fun y => dotSix (applyDualSteps n w u) y = 0 ∧
                    dotSix (applyDualSteps n w v) y = 0)).card
  | 0, _, _, _ => rfl
  | n + 1, w, u, v => by
      dsimp [applyDualSteps]
      rw [card_hillCap_dot_dualHillGen ⟨w % 6, Nat.mod_lt _ (by decide)⟩ u v]
      exact card_hillCap_dot_applyDualSteps n (w / 6) _ _

lemma applyDualSteps_injective :
    ∀ (n w : ℕ), Function.Injective (applyDualSteps n w)
  | 0, _ => Function.injective_id
  | n + 1, w => by
      dsimp [applyDualSteps]
      exact (applyDualSteps_injective n (w / 6)).comp
        (Function.LeftInverse.injective (dualHillGen_leftInverse _))

lemma applyDualSteps_smul :
    ∀ (n w : ℕ) (c : ZMod 3) (u : TernarySpace 6),
      applyDualSteps n w (fun i => c * u i) = fun i => c * applyDualSteps n w u i
  | 0, _, _, _ => rfl
  | n + 1, w, c, u => by
      dsimp [applyDualSteps]
      rw [dualHillGen_smul]
      exact applyDualSteps_smul n (w / 6) c _

/-- Pure `Nat` code-level dual step on `Fin 729`, avoiding `ZMod 3` casts during kernel/elaborator
orbit evaluation. -/
def dualHillGenCode (op : Fin 6) (c : Fin 729) : Fin 729 :=
  let da := c.val % 3
  let db := (c.val / 3) % 3
  let dc := (c.val / 9) % 3
  let dd := (c.val / 27) % 3
  let de := (c.val / 81) % 3
  let df := (c.val / 243) % 3
  let na := (3 - da) % 3
  let nb := (3 - db) % 3
  let nc := (3 - dc) % 3
  let nd := (3 - dd) % 3
  let ne := (3 - de) % 3
  let nf := (3 - df) % 3
  match op.val with
  | 0 => c
  | 1 => ⟨da + 3 * db + 9 * dd + 27 * dc + 81 * df + 243 * de, by omega⟩
  | 2 => ⟨dc + 3 * da + 9 * db + 27 * de + 81 * df + 243 * dd, by omega⟩
  | 3 => ⟨na + 3 * nb + 9 * dc + 27 * dd + 81 * de + 243 * df, by omega⟩
  | 4 => ⟨db + 3 * dc + 9 * da + 27 * df + 81 * dd + 243 * de, by omega⟩
  | _ => ⟨na + 3 * nb + 9 * nc + 27 * nd + 81 * ne + 243 * nf, by omega⟩

lemma encodeSix_dualHillGen (op : Fin 6) (u : TernarySpace 6) :
    encodeSix (dualHillGen op u) = dualHillGenCode op (encodeSix u) := by
  have hAll :
      allSix (fun c => (List.finRange 6).all (fun o =>
        encodeSix (dualHillGen o (decodeSix c)) == dualHillGenCode o c)) = true := by
    decide
  have hc := (allSix_eq_true_iff _).mp hAll (encodeSix u)
  rw [List.all_eq_true] at hc
  have ho := hc op (List.mem_finRange _)
  rw [beq_iff_eq, decodeSix_encodeSix] at ho
  exact ho

/-- Code-level `n`-step dual word evaluation on `Fin 729`. -/
def applyDualStepsCode : ℕ → ℕ → Fin 729 → Fin 729
  | 0, _, c => c
  | n + 1, w, c =>
      applyDualStepsCode n (w / 6)
        (dualHillGenCode ⟨w % 6, Nat.mod_lt _ (by decide)⟩ c)

lemma encodeSix_applyDualSteps :
    ∀ (n w : ℕ) (u : TernarySpace 6),
      encodeSix (applyDualSteps n w u) = applyDualStepsCode n w (encodeSix u)
  | 0, _, _ => rfl
  | n + 1, w, u => by
      dsimp [applyDualSteps, applyDualStepsCode]
      rw [← encodeSix_dualHillGen]
      exact encodeSix_applyDualSteps n (w / 6) _

/-- `27 × 27` lookup table of packed `≤ 9`-step dual words mapping every nonzero `c : Fin 729`
into the `8` dual orbit representatives `[243, 324, 351, 279, 360, 363, 364, 485]`. -/
def dualOrbitWordTable : List (List ℕ) :=
[
  [0, 82, 495, 80, 2962, 32888, 483, 17770, 17775, 13, 493, 2961, 913, 481, 2929, 5481, 13309, 2889, 83, 17771, 2963, 17768, 17339, 17336, 5483, 17338, 2891],
  [2, 82, 495, 152, 80, 488, 915, 2218, 483, 2890, 298, 1791, 368, 2890, 33200, 2211, 17578, 17343, 17338, 1786, 10676, 2216, 105466, 33320, 13299, 17338, 632756],
  [17, 2975, 497, 5495, 2903, 13313, 917, 2933, 485, 104029, 10717, 10721, 13297, 632797, 104033, 13301, 104029, 632801, 17345, 10751, 1793, 13271, 104063, 105473, 2213, 199205, 17345],
  [1, 154, 927, 481, 370, 10705, 2889, 2218, 2223, 13, 61, 369, 49, 481, 2929, 297, 17577, 2889, 2902, 490, 2900, 10748, 33202, 104060, 10678, 33322, 199215],
  [4, 10, 63, 2, 154, 5492, 15, 922, 927, 1, 82, 495, 913, 82, 4383, 5481, 730, 495, 310, 490, 2900, 17768, 4378, 2900, 106611, 490, 26228],
  [32965, 79621, 80041, 13297, 105457, 104017, 17413, 624105, 632745, 565, 197341, 639913, 5521, 4369, 2929, 33129, 17577, 26217, 105893, 3812101, 732737, 635351, 119602, 632819, 105893, 105893, 632758],
  [11, 5567, 929, 17339, 13343, 13313, 2891, 64235, 2225, 17417, 17405, 2945, 64073, 1195295, 199937, 64493, 624365, 199217, 83, 2219, 371, 1787, 17339, 105467, 299, 17579, 2891],
  [104480, 386936, 384416, 11168, 639656, 3744635, 67011, 624107, 632747, 17648, 122122, 732735, 17648, 157309, 17648, 105891, 105469, 717617, 3395, 732730, 1184051, 104408, 104408, 105467, 33131, 17579, 26219],
  [29, 383, 65, 95, 5567, 5537, 17, 32957, 929, 1865, 17405, 2945, 639671, 157373, 2945, 106613, 17405, 26273, 11, 2975, 497, 32891, 2975, 4385, 5483, 26303, 497],
  [0, 925, 5553, 80, 296, 1784, 483, 10707, 1779, 25, 61, 369, 13, 925, 32953, 81, 5533, 5553, 5494, 13270, 13340, 2216, 17576, 17336, 2902, 104019, 105459],
  [2, 10, 63, 8, 80, 488, 51, 2931, 483, 0, 493, 2961, 152, 80, 4376, 915, 4381, 483, 94, 32890, 106652, 920, 728, 488, 5523, 2931, 4371],
  [17413, 2941, 17401, 64489, 122120, 624361, 64069, 199933, 732723, 1861, 2941, 17401, 106609, 26269, 17401, 639657, 2941, 157369, 402070, 635350, 198785, 3744641, 122120, 105473, 635339, 632831, 157313],
  [0, 4, 27, 8, 2962, 32888, 51, 17770, 17775, 1, 25, 153, 13, 13, 121, 81, 729, 81, 310, 5494, 5564, 2972, 26290, 2972, 2902, 2902, 26230],
  [0, 4, 27, 2, 2, 20, 15, 123, 15, 0, 4, 27, 0, 0, 497, 3, 485, 3, 94, 22, 92, 164, 83, 20, 94, 22, 491],
  [1861, 32965, 33385, 17833, 28808, 17833, 17413, 17413, 157381, 565, 133, 553, 985, 17, 121, 565, 133, 95, 122134, 28822, 28892, 122134, 26290, 125, 122204, 353, 26230],
  [197792, 67021, 67025, 3392, 33128, 198776, 20355, 626461, 105905, 67021, 20365, 122193, 1184048, 4813, 105464, 1201885, 19933, 28881, 402059, 624104, 3744627, 732731, 17576, 157304, 122123, 122123, 105459],
  [11168, 107000, 104480, 3392, 5912, 3392, 20355, 20355, 35475, 197792, 28810, 104480, 800, 11, 800, 4803, 4381, 59, 200312, 107000, 642003, 3320, 728, 133, 19923, 137, 4371],
  [67025, 122207, 20369, 1201889, 28895, 19937, 1186769, 119615, 4817, 626893, 20365, 20369, 626893, 4813, 94, 626897, 56, 4817, 642017, 212927, 35489, 172859, 3, 4385, 28811, 26303, 0],
  [5, 33323, 5555, 2903, 10679, 64247, 485, 10709, 1781, 32969, 79786, 79625, 17417, 632759, 624119, 13301, 104021, 105461, 155, 2219, 371, 491, 33323, 33203, 83, 197723, 5555],
  [104483, 3394, 17651, 384419, 1184050, 1199603, 386939, 3746171, 732725, 79786, 33130, 198783, 105889, 26218, 105471, 624106, 17578, 157311, 11171, 104411, 17651, 733160, 105466, 17651, 639659, 104411, 157619],
  [17, 383, 65, 311, 2903, 17591, 53, 2933, 485, 569, 639917, 197345, 33143, 26231, 17591, 5525, 2933, 4373, 5, 17771, 2963, 5495, 2903, 26291, 917, 26261, 485],
  [104482, 11170, 67023, 17650, 17650, 626463, 20357, 104410, 105903, 67009, 639658, 626881, 20353, 35473, 20353, 122121, 104410, 105461, 384418, 733163, 122195, 1199602, 17650, 119603, 4396342, 632789, 28883],
  [11170, 3394, 20367, 197794, 802, 19935, 200314, 3322, 4815, 107002, 5914, 35487, 4801, 5, 4383, 28809, 730, 23, 104482, 3394, 20367, 104482, 802, 341, 626895, 337, 4815],
  [67013, 626885, 642005, 122135, 105457, 122135, 20357, 20357, 35477, 1201873, 642001, 642005, 19921, 4369, 22, 19925, 92, 4373, 1186757, 626885, 172865, 28823, 9, 26291, 4805, 4805, 1],
  [5, 167, 29, 311, 106655, 106625, 53, 197333, 17777, 1865, 33389, 32969, 17417, 157385, 17417, 17837, 17837, 157745, 11, 923, 155, 491, 491, 4379, 83, 731, 83],
  [11171, 200315, 197795, 104483, 944291, 104483, 107003, 107003, 172853, 732809, 119530, 172937, 122192, 26218, 58, 732809, 20, 157311, 3395, 3323, 803, 3395, 15, 803, 5915, 731, 2],
  [5, 167, 29, 95, 95, 743, 17, 125, 17, 569, 557, 137, 569, 81, 137, 989, 125, 13, 5, 167, 29, 23, 23, 80, 5, 82, 5]
]

def lookupDualWord (c : Fin 729) : ℕ :=
  (dualOrbitWordTable.getD (c.val / 27) []).getD (c.val % 27) 0

def hillDualRepCodes : List (Fin 729) :=
  [⟨243, by decide⟩, ⟨324, by decide⟩, ⟨351, by decide⟩, ⟨279, by decide⟩,
   ⟨360, by decide⟩, ⟨363, by decide⟩, ⟨364, by decide⟩, ⟨485, by decide⟩]

lemma dualOrbitWordTable_reaches_rep :
    allSix (fun c =>
      (c.val == 0) ||
      hillDualRepCodes.contains (applyDualStepsCode 9 (lookupDualWord c) c)) = true := by
  decide

lemma rep_topCoord_eq_one {u : TernarySpace 6}
    (hMem : encodeSix u ∈ hillDualRepCodes) : u 5 = 1 := by
  have hDig : (hillDualRepCodes.all (fun r => digitSix r.val 5 == 1)) = true := by decide
  rw [List.all_eq_true] at hDig
  have hd : digitSix (encodeSix u).val 5 = 1 := beq_iff_eq.mp (hDig (encodeSix u) hMem)
  dsimp [encodeSix] at hd
  rw [digitSix_packSix _ (fun j => ZMod.val_lt (u j)) 5] at hd
  have hCast := ZMod.natCast_zmod_val (u 5)
  rw [hd] at hCast
  exact hCast.symm

lemma eightReps_secondFunctional_le_sixteen :
    (hillDualRepCodes.all (fun r =>
      let hk := collectSix (fun c => predHillCapCode c && (dotCodeSix r c == 0))
      (List.finRange 9).all (fun b =>
        (List.finRange 27).all (fun a =>
          (a.val == 0 && b.val == 0) ||
          decide ((hk.filter (fun c =>
            dotCodeSix (pairToSix a ⟨b.val, by omega⟩) c == 0)).length ≤ 16))))) = true := by
  decide

/-- **Sharp Linear Codimension-Two Upper Bound on `hillCap`**:
For ANY two linearly independent vectors `u, v ∈ AG(6, 3)` (`u ≠ 0` and `∀ c, v ≠ c • u`),
the linear codimension-`2` subspace `{x | dotSix u x = 0 ∧ dotSix v x = 0}` meets `hillCap`
in **at most `16` points** — strictly less than the `18`-point noncentral affine codimension-`2`
flat certified in `card_hillCap_doubleNoncentral`. -/
theorem hillCap_linearCodimTwo_card_le
    {u v : TernarySpace 6}
    (hu : u ≠ 0)
    (hIndep : ∀ c : ZMod 3, v ≠ fun i => c * u i) :
    (hillCap.filter (fun x => dotSix u x = 0 ∧ dotSix v x = 0)).card ≤ 16 := by
  let w := lookupDualWord (encodeSix u)
  rw [card_hillCap_dot_applyDualSteps 9 w u v]
  let u' := applyDualSteps 9 w u
  let v' := applyDualSteps 9 w v
  have huCodeNe : (encodeSix u).val ≠ 0 := by
    intro h0
    apply hu
    have hEq : encodeSix u = ⟨0, by decide⟩ := Fin.ext h0
    rw [← decodeSix_encodeSix u, hEq]
    funext i; fin_cases i <;> rfl
  have hReach := (allSix_eq_true_iff _).mp dualOrbitWordTable_reaches_rep (encodeSix u)
  have hBeqFalse : ((encodeSix u).val == 0) = false := beq_false_of_ne huCodeNe
  rw [hBeqFalse, Bool.false_or, List.contains_iff_mem] at hReach
  have hu'Mem : encodeSix u' ∈ hillDualRepCodes := by
    dsimp [u', w]
    rwa [encodeSix_applyDualSteps]
  have hu'Top : u' 5 = 1 := rep_topCoord_eq_one hu'Mem
  let v'' : TernarySpace 6 := fun i => v' i - v' 5 * u' i
  have hv''Top : v'' 5 = 0 := by
    dsimp [v'']; rw [hu'Top]; ring
  have hv''Ne : v'' ≠ 0 := by
    intro hZero
    have hv'Proportional : v' = fun i => v' 5 * u' i := by
      funext i
      have hi : v' i - v' 5 * u' i = 0 := congrFun hZero i
      calc
        v' i = (v' i - v' 5 * u' i) + v' 5 * u' i := by ring
        _ = v' 5 * u' i := by rw [hi, zero_add]
    have hvProp : applyDualSteps 9 w v = applyDualSteps 9 w (fun i => v' 5 * u i) := by
      rw [applyDualSteps_smul]
      exact hv'Proportional
    exact hIndep (v' 5) (applyDualSteps_injective 9 w hvProp)
  have hFilterEq :
      hillCap.filter (fun y => dotSix u' y = 0 ∧ dotSix v' y = 0) =
        hillCap.filter (fun y => dotSix u' y = 0 ∧ dotSix v'' y = 0) := by
    refine Finset.filter_congr (fun y _ => ?_)
    have hDot : dotSix v'' y = dotSix v' y - v' 5 * dotSix u' y := by
      dsimp [dotSix, v'']; ring
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [hDot, h1, h2]; ring
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [hDot, h1, mul_zero, sub_zero] at h2; exact h2
  rw [hFilterEq]
  have hv''Lt : (encodeSix v'').val < 243 := by
    have h5 : (v'' 5).val = 0 := by rw [hv''Top]; rfl
    have h0 := ZMod.val_lt (v'' 0); have h1 := ZMod.val_lt (v'' 1)
    have h2 := ZMod.val_lt (v'' 2); have h3 := ZMod.val_lt (v'' 3)
    have h4 := ZMod.val_lt (v'' 4)
    dsimp [encodeSix, packSix]
    omega
  have hv''CodeNe : (encodeSix v'').val ≠ 0 := by
    intro h0
    apply hv''Ne
    have hEq : encodeSix v'' = ⟨0, by decide⟩ := Fin.ext h0
    rw [← decodeSix_encodeSix v'', hEq]
    funext i; fin_cases i <;> rfl
  let aIdx : Fin 27 := ⟨(encodeSix v'').val % 27, Nat.mod_lt _ (by decide)⟩
  let bIdx : Fin 9 := ⟨(encodeSix v'').val / 27, by omega⟩
  have hPairEq : pairToSix aIdx ⟨bIdx.val, by omega⟩ = encodeSix v'' :=
    pairToSix_div_mod (encodeSix v'')
  have hNotZeroAB : (aIdx.val == 0 && bIdx.val == 0) = false := by
    rw [Bool.and_eq_false_iff]
    by_cases ha : aIdx.val = 0
    · right; apply beq_false_of_ne; intro hb
      apply hv''CodeNe
      dsimp [aIdx, bIdx] at ha hb
      omega
    · left; exact beq_false_of_ne ha
  have hAll := eightReps_secondFunctional_le_sixteen
  rw [List.all_eq_true] at hAll
  have hRep := hAll (encodeSix u') hu'Mem
  dsimp only at hRep
  rw [List.all_eq_true] at hRep
  have hB := hRep bIdx (List.mem_finRange _)
  rw [List.all_eq_true] at hB
  have hA := hB aIdx (List.mem_finRange _)
  rw [hNotZeroAB, Bool.false_or, decide_eq_true_iff, hPairEq] at hA
  have hCardEq :
      (hillCap.filter (fun y => dotSix u' y = 0 ∧ dotSix v'' y = 0)).card =
        ((collectSix (fun c => predHillCapCode c && (dotCodeSix (encodeSix u') c == 0))).filter
          (fun c => dotCodeSix (encodeSix v'') c == 0)).length := by
    have hU : hillCap = liftSix predHillCapCode := union_liftSix _ _
    let bothDot : Fin 729 → Bool :=
      fun c => (dotCodeSix (encodeSix u') c == 0) && (dotCodeSix (encodeSix v'') c == 0)
    have hFilt :
        hillCap.filter (fun y => dotSix u' y = 0 ∧ dotSix v'' y = 0) =
          (liftSix predHillCapCode).filter (fun y => bothDot (encodeSix y) = true) := by
      rw [hU]; ext y
      simp [bothDot, dotSix_eq_zero_iff_dotCodeSix, Bool.and_eq_true]
    rw [hFilt, card_filter_liftSix predHillCapCode bothDot]
    have hListEq :
        collectSix (fun c => predHillCapCode c &&
          ((dotCodeSix (encodeSix u') c == 0) && (dotCodeSix (encodeSix v'') c == 0))) =
        (collectSix (fun c => predHillCapCode c && (dotCodeSix (encodeSix u') c == 0))).filter
          (fun c => dotCodeSix (encodeSix v'') c == 0) := by
      unfold collectSix
      rw [List.filter_flatMap]
      refine congrArg ((List.finRange 27).flatMap) (funext (fun b => ?_))
      rw [List.filter_map, List.filter_filter]
      refine congrArg (List.map (fun a => pairToSix a b)) (List.filter_congr fun a _ => ?_)
      dsimp [Function.comp]
      rcases predHillCapCode (pairToSix a b) <;>
        rcases (dotCodeSix (encodeSix u') (pairToSix a b) == 0) <;>
        rcases (dotCodeSix (encodeSix v'') (pairToSix a b) == 0) <;> rfl
    rw [hListEq]
  rwa [hCardEq]

/-- **Affine-Centroid Reflection-Lift Obstruction on `hillCap`**:
For ANY affine bijection `g(x) = L x + b` preserving `hillCap` whose fixed-point set
`{x | L x + b = x}` is contained in ANY affine codimension-`2` flat
`{x | dotSix u x = d₁ ∧ dotSix v x = d₂}` (`u, v` linearly independent), `b = 0` holds
unconditionally (so `L 0 + b = 0`, forcing `d₁ = 0` and `d₂ = 0`), and the reflection-lift
cardinality `4 * (hillCap.card + (hillCap.filter (fun x => L x + b = x)).card)` is at most **`512`**,
strictly below `4 * (112 + 18) = 520`. -/
theorem hillCap_affine_reflectionLift_le_fiveHundredTwelve
    {L : TernarySpace 6 → TernarySpace 6}
    (hZero : L 0 = 0) (hAdd : ∀ x y, L (x + y) = L x + L y)
    {b u v : TernarySpace 6} {d₁ d₂ : ZMod 3}
    (hInj : Set.InjOn (fun x => L x + b) hillCap)
    (hImg : hillCap.image (fun x => L x + b) = hillCap)
    (hu : u ≠ 0) (hIndep : ∀ c : ZMod 3, v ≠ fun i => c * u i)
    (hFixSub : ∀ x : TernarySpace 6, L x + b = x → dotSix u x = d₁ ∧ dotSix v x = d₂) :
    b = 0 ∧
    4 * (hillCap.card + (hillCap.filter (fun x => L x + b = x)).card) ≤ 512 := by
  have hb : b = 0 := hillCap_affineAutomorphism_fixes_origin hZero hAdd hInj hImg
  refine ⟨hb, ?_⟩
  have hOriginFix : L 0 + b = 0 := by rw [hZero, hb, add_zero]
  obtain ⟨hd₁, hd₂⟩ := hFixSub 0 hOriginFix
  have hZeroDotU : dotSix u 0 = 0 := by dsimp [dotSix]; ring
  have hZeroDotV : dotSix v 0 = 0 := by dsimp [dotSix]; ring
  rw [hZeroDotU] at hd₁
  rw [hZeroDotV] at hd₂
  subst hd₁; subst hd₂
  have hSub :
      hillCap.filter (fun x => L x + b = x) ⊆
        hillCap.filter (fun x => dotSix u x = 0 ∧ dotSix v x = 0) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hFixSub x hx.2⟩
  have hLe :
      (hillCap.filter (fun x => L x + b = x)).card ≤ 16 :=
    (Finset.card_le_card hSub).trans (hillCap_linearCodimTwo_card_le hu hIndep)
  rw [card_hillCap]
  omega

/-! ## Projective Corollary in Dimension Fourteen (`29,952` in `PG(13, 3)`) -/

lemma substSix_threeLayer_negClosed {m : ℕ}
    (U_pos U_zero U_neg : Finset (TernarySpace m))
    (hPos : NegClosed U_pos)
    (hZero : NegClosed U_zero)
    (hNeg : NegClosed U_neg) :
    NegClosed (substSix (threeLayerSet U_pos U_zero U_neg) (Fin.last m) 0 2) := by
  refine ⟨fun z hz => ?_⟩
  unfold substSix threeLayerSet coordSubst at hz ⊢
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_concatSet,
    splitProjFiber, splitFiber, Finset.mem_image, Finset.mem_filter] at hz ⊢
  rcases hz with ⟨i, _, ⟨x, ⟨hxH, hxi⟩, rfl⟩, a, ha, rfl⟩
  have hSplit1 : ∀ y : TernarySpace (m + 1),
      (unitCoordSplit (Fin.last m) 0 2 y).1 = y (Fin.last m) + 2 := by
    intro y
    dsimp [unitCoordSplit]
    have hZ : (∑ j : Fin m, (0 : ZMod 3) * y ((Fin.last m).succAbove j)) = 0 :=
      Finset.sum_eq_zero (fun _ _ => zero_mul _)
    rw [hZ, add_zero]
  rw [hSplit1] at hxi
  have hRem : ∀ (u : TernarySpace m) (t : ZMod 3),
      (unitCoordSplit (Fin.last m) 0 2 (concatVec u (scalarVec t))).2 = u := by
    intro u t; funext j
    dsimp [unitCoordSplit, Fin.removeNth]
    have hj : (Fin.last m).succAbove j = Fin.castAdd 1 j := by
      apply Fin.ext
      simp [Fin.succAbove, Fin.lt_def, j.isLt]
    rw [hj]
    simp [concatVec]
  have hLast : ∀ (u : TernarySpace m) (t : ZMod 3),
      concatVec u (scalarVec t) (Fin.last m) = t := by
    intro u t
    have hL : (Fin.last m : Fin (m + 1)) = Fin.natAdd m 0 := Fin.ext (by simp)
    rw [hL]; simp [concatVec, scalarVec]
  simp only [Finset.mem_union, mem_concatSet, Finset.mem_singleton] at hxH
  rcases hxH with (⟨u, hu, _, rfl, rfl⟩ | ⟨u, hu, _, rfl, rfl⟩) | ⟨u, hu, _, rfl, rfl⟩
  · rw [hLast] at hxi
    have hi0 : i = 0 := hxi.symm.trans (by decide)
    subst hi0; rw [hRem]
    simp only [selectTriple_zero] at ha
    have haNeg : -a ∈ hillSparseSet := (liftSix_negClosed (by decide)).mem_neg a ha
    refine ⟨0, -u, ⟨concatVec (-u) (scalarVec 1), ⟨?_, ?_⟩, hRem (-u) 1⟩,
      -a, by simpa using haNeg, (concatVec_neg u a).symm⟩
    · simp only [Finset.mem_union, mem_concatSet, Finset.mem_singleton]
      exact Or.inl (Or.inl ⟨-u, hPos.mem_neg u hu, scalarVec 1, rfl, rfl⟩)
    · rw [hSplit1, hLast]; decide
  · rw [hLast] at hxi
    have hi2 : i = 2 := hxi.symm.trans (by decide)
    subst hi2; rw [hRem]
    rw [selectTriple_two] at ha
    have haNeg : -a ∈ oddCubeSet := (liftSix_negClosed (by decide)).mem_neg a ha
    refine ⟨2, -u, ⟨concatVec (-u) (scalarVec 0), ⟨?_, ?_⟩, hRem (-u) 0⟩,
      -a, by rw [selectTriple_two]; exact haNeg, (concatVec_neg u a).symm⟩
    · simp only [Finset.mem_union, mem_concatSet, Finset.mem_singleton]
      exact Or.inl (Or.inr ⟨-u, hZero.mem_neg u hu, scalarVec 0, rfl, rfl⟩)
    · rw [hSplit1, hLast]; decide
  · rw [hLast] at hxi
    have hi1 : i = 1 := hxi.symm.trans (by decide)
    subst hi1; rw [hRem]
    simp only [selectTriple_one] at ha
    have haNeg : -a ∈ evenCubeSet := (liftSix_negClosed (by decide)).mem_neg a ha
    refine ⟨1, -u, ⟨concatVec (-u) (scalarVec 2), ⟨?_, ?_⟩, hRem (-u) 2⟩,
      -a, by simpa using haNeg, (concatVec_neg u a).symm⟩
    · simp only [Finset.mem_union, mem_concatSet, Finset.mem_singleton]
      exact Or.inr ⟨-u, hNeg.mem_neg u hu, scalarVec 2, rfl, rfl⟩
    · rw [hSplit1, hLast]; decide

lemma substSix_zero_notMem {m : ℕ} (S : Finset (TernarySpace (m + 1)))
    (k : Fin (m + 1)) (w : Fin m → ZMod 3) (b : ZMod 3) :
    (0 : TernarySpace (m + 6)) ∉ substSix S k w b := by
  intro h0
  unfold substSix coordSubst at h0
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_concatSet] at h0
  rcases h0 with ⟨i, u, _, a, ha, hEq⟩
  have haZero : a = 0 := by
    funext j
    have hr := congrFun hEq (Fin.natAdd m j)
    simpa [concatVec] using hr
  subst haZero
  have hCode0 : encodeSix (0 : TernarySpace 6) = ⟨0, by decide⟩ := Fin.ext rfl
  rcases zmodThree_cases i with rfl | rfl | rfl
  · change (0 : TernarySpace 6) ∈ liftSix predHillSparse at ha
    rw [mem_liftSix, hCode0] at ha
    revert ha; decide
  · change (0 : TernarySpace 6) ∈ liftSix predEvenCube at ha
    rw [mem_liftSix, hCode0] at ha
    revert ha; decide
  · rw [selectTriple_two] at ha
    change (0 : TernarySpace 6) ∈ liftSix predOddCube at ha
    rw [mem_liftSix, hCode0] at ha
    revert ha; decide

/-! ## Dimension `14` (`59,904 > 57,344`) and Projective Corollary (`29,952` in `PG(13, 3)`) -/

theorem exists_substSix_threeLayer_symmetric {m d : ℕ} (hd : m + 6 = d)
    (U_pos U_zero U_neg : Finset (TernarySpace m))
    (hCapPos : IsCapSet U_pos) (hCapZero : IsCapSet U_zero) (hCapNeg : IsCapSet U_neg)
    (hAvoid : AvoidZeroSumTriple U_pos U_neg U_zero)
    (hNegPos : NegClosed U_pos)
    (hNegZero : NegClosed U_zero)
    (hNegNeg : NegClosed U_neg)
    {cPos cZero cNeg target : ℕ}
    (hCardPos : U_pos.card = cPos)
    (hCardZero : U_zero.card = cZero)
    (hCardNeg : U_neg.card = cNeg)
    (hTarget : 32 * (cPos + cZero + cNeg) + 48 * cPos = target) :
    ∃ T : Finset (TernarySpace d),
      IsCapSet T ∧ T.card = target ∧ (0 : TernarySpace d) ∉ T ∧ NegClosed T := by
  subst hd
  let H := threeLayerSet U_pos U_zero U_neg
  have hCapH : IsCapSet H := threeLayerCap_isCapSet hCapPos hCapZero hCapNeg hAvoid.avoid
  refine ⟨substSix H (Fin.last m) 0 2,
    substSix_isCapSet hCapH (Fin.last m) 0 2, ?_,
    substSix_zero_notMem H (Fin.last m) 0 2,
    substSix_threeLayer_negClosed U_pos U_zero U_neg hNegPos hNegZero hNegNeg⟩
  have hIdx : Fin.natAdd m (0 : Fin 1) = Fin.last m := Fin.ext (by simp)
  have hFilt :
      H.filter (fun w => w (Fin.last m) = 1) =
        H.filter (fun w => rightProj (m := m) (r := 1) w 0 = 1) := by
    refine Finset.filter_congr (fun w _ => ?_)
    change w (Fin.last m) = 1 ↔ w (Fin.natAdd m (0 : Fin 1)) = 1
    rw [hIdx]
  have hTop : (H.filter (fun w => w (Fin.last m) = 1)).card = cPos := by
    rw [hFilt, card_filter_topLayer_one, hCardPos]
  rw [card_substSix, card_filter_singleCoord_one,
      card_threeLayerSet, hCardPos, hCardZero, hCardNeg, hTop, hTarget]

/-- Certified `59,904`-point origin-avoiding, centrally symmetric cap set in `AG(14, 3)`
(surpassing `57,344` in `AG(14, 3)` and giving a `29,952`-point projective cap in `PG(13, 3)`). -/
theorem exists_capFourteenRecord :
    ∃ S : Finset (TernarySpace 14),
      IsCapSet S ∧ S.card = 59904 ∧ (0 : TernarySpace 14) ∉ S ∧ (∀ z ∈ S, -z ∈ S) := by
  have hAvoidEight :
      AvoidZeroSumTriple funsearchCapEight funsearchPartnerEight holdenMiddleEight :=
    ⟨holdenEight_layers_avoid_zero_sum⟩
  rcases exists_substSix_threeLayer_symmetric (m := 8) (d := 14) (target := 59904) rfl
      funsearchCapEight holdenMiddleEight funsearchPartnerEight
      funsearchCapEight_isCapSet holdenMiddleEight_isCapSet funsearchPartnerEight_isCapSet
      hAvoidEight
      funsearchCapEight_negClosed holdenMiddleEight_negClosed funsearchPartnerEight_negClosed
      card_funsearchCapEight card_holdenMiddleEight card_funsearchPartnerEight
      (by decide) with ⟨S, hCap, hCard, hZero, hNeg⟩
  exact ⟨S, hCap, hCard, hZero, hNeg.mem_neg⟩

theorem exists_capFourteen_beats_baseline :
    ∃ S : Finset (TernarySpace 14), IsCapSet S ∧ 57344 < S.card := by
  rcases exists_capFourteenRecord with ⟨S, hCap, hCard, _, _⟩
  exact ⟨S, hCap, by omega⟩

end TruthMines.AffineCapSetBounds
