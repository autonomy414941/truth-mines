module

public import TruthMines.Results.SixthAndFifthTensor.Statement
import TruthMines.Results.SixthAndFifthTensor.Sixth
import TruthMines.Results.MixedTensor.ExactModel
import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.EulerHalfDisk
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit rational SOS certificates for `Claim.adjointFifth`
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.SixthAndFifthTensor

open TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2Trace MixedTensor

variable {ι : Type}

private def adjChunk0 (x v : ℝ) : ℝ :=
  (1 / 152978000000000 : ℝ) * (-(1092362 * x ^ 2 * v) + 740806 * x ^ 2 - 2481968 * x * v ^ 3 + 5692084 * x * v ^ 2 + 10068940 * x * v - 3941376 * x + 3992340 * v ^ 5 + 3103266 * v ^ 4 - 6443206 * v ^ 3 - 16683230 * v ^ 2 - 10225249 * v + 7648900) ^ 2 +
  (1 / 11014222042681545422000000000 : ℝ) * (10325494798862 * x ^ 2 * v + 1953657413894 * x ^ 2 + 55309138142768 * x * v ^ 3 + 108123200825116 * x * v ^ 2 - 141491894804540 * x * v - 67655202982124 * x + 38808424564460 * v ^ 5 - 7424351849766 * v ^ 4 - 123807778762794 * v ^ 3 - 23206326271670 * v ^ 2 + 71998732122799 * v) ^ 2 +
  (1 / 285029939987295294897385563046692320000000 : ℝ) * (-(7960827158743001236 * x ^ 2 * v) + 10449576856512290506 * x ^ 2 - 50529362906000808970 * x * v ^ 3 + 198598849995663280140 * x * v ^ 2 - 28051073690448188272 * x * v - 123810046097890548137 * x + 109535020668990643300 * v ^ 5 - 141639807013008024275 * v ^ 4 - 203234137623008649341 * v ^ 3 + 197940943946871380584 * v ^ 2) ^ 2 +
  (1 / 50545361182243623961081520501066073211260693280000000 : ℝ) * (31028509972089740089716 * x ^ 2 * v - 547519291774432495583426 * x ^ 2 - 428824189199132174325374 * x * v ^ 3 - 11460854201342588268571628 * x * v ^ 2 + 4467238269711024215207136 * x * v + 7254555441747365477958645 * x - 5623306307909566054685228 * v ^ 5 + 3415837693016970557782247 * v ^ 4 + 12767788254008307452476121 * v ^ 3) ^ 2 +
  (1 / 6852772182805398142076683211281411451373226661496181680000000 : ℝ) * (986584787156380041156368128 * x ^ 2 * v - 526855433702521485801610106 * x ^ 2 + 5289142524285290436090229376 * x * v ^ 3 - 5846063876080080262632976080 * x * v ^ 2 - 6049561705789661508034985444 * x * v + 3697246578833026814074278395 * x - 4245595278764250327303969403 * v ^ 5 + 26836175719996160178284192604 * v ^ 4) ^ 2

private def adjChunk1 (x v : ℝ) : ℝ :=
  (1 / 28140316509278236464004217785200225914256541329578539024422480000000 : ℝ) * (-(1158677253341601190231277177368 * x ^ 2 * v) + 1134581151186712116868739170658 * x ^ 2 - 4644538651650049036967998720808 * x * v ^ 3 + 16247172607296054901181118122976 * x * v ^ 2 + 4523098331639976618804816639716 * x * v - 10411573355808740747407591579031 * x + 52429818620375062306243732122631 * v ^ 5) ^ 2 +
  (1 / 111120239667232416535207947242964581399491345518030693285923471657200000000 : ℝ) * (-(111466959162763762059101427317298 * x ^ 2 * v) - 1728460749910382533002939165547355 * x ^ 2 - 2815675011096378071283347625301170 * x * v ^ 3 - 35008017630564537515332624998687673 * x * v ^ 2 + 15522315128646385991968530708147938 * x * v + 105970459741443128069628693551975060 * x) ^ 2 +
  (1 / 257442992486152205066754889672640411644686453415128638702198448323488142800000000 : ℝ) * (-(15548636330535442984123334920211709378 * x ^ 2 * v) + 3944074215354031891542115866540677165 * x ^ 2 - 72691481102532514755174454841795575430 * x * v ^ 3 - 22164245710636685106915532106505476773 * x * v ^ 2 + 242938450124955824883619352899006937738 * x * v) ^ 2 +
  (1 / 705330034809895055897056121298933571177000316537433811459603887499007529709202300000000 : ℝ) * (-(2224434472064990430035339925739875606750 * x ^ 2 * v) + 5361207784567632452802786061836554281556 * x ^ 2 - 5004660133796992244275637941259682254886 * x * v ^ 3 + 290332812466329350159245125868357505081335 * x * v ^ 2) ^ 2 +
  (1 / 790548967954468812949047464430195765400987073581566066226529130376012011001525113452550000000 : ℝ) * (7984419376437943185579301880250477736136145 * x ^ 2 * v - 2712546567275986662105866686441156621519423 * x ^ 2 + 272290603751910001108686409513584697383060753 * x * v ^ 3) ^ 2

private def adjChunk2 (x v : ℝ) : ℝ :=
  (1 / 2376012364364030610243298396710136298762534051954610567638802558957288304291014315774865076220000000 : ℝ) * (-(899628497982403296150398030984168213677443582 * x ^ 2 * v) + 436300836610738887571758893463144316136988381187 * x ^ 2) ^ 2 +
  (10977522801602727548487047014976700414161204849981 / 136344011440855902366174654207232598792808869120937500 : ℝ) * (x ^ 2 * v) ^ 2 +
  (1 / 8020530000000 : ℝ) * x * (641189 * x ^ 2 + 227467 * x * v ^ 2 + 32141 * x * v - 1970541 * x + 27950 * v ^ 4 + 354182 * v ^ 3 - 173255 * v ^ 2 - 693329 * v + 802053) ^ 2 +
  (1 / 34963241993854650000000 : ℝ) * x * (988388428 * x ^ 2 - 45775888585 * x * v ^ 2 + 38982303229 * x * v + 40591315188 * x + 46479335518 * v ^ 4 - 34345043126 * v ^ 3 - 91469338066 * v ^ 2 + 30514528835 * v) ^ 2 +
  (1 / 252968663210340135944900000000 : ℝ) * x * (-(2587294639911 * x ^ 2) + 7835511178850 * x * v ^ 2 - 7518169123443 * x * v - 336474101696 * x - 8922055904061 * v ^ 4 + 5195545595862 * v ^ 3 + 19067242641362 * v ^ 2) ^ 2

private def adjChunk3 (x v : ℝ) : ℝ :=
  (1 / 23075122055953602235940643794982590000000 : ℝ) * x * (225829490733422567 * x ^ 2 + 280164114893293403 * x * v ^ 2 - 157727051888864299 * x * v - 879904800117393096 * x - 191803613097406763 * v ^ 4 + 1503350454743411899 * v ^ 3) ^ 2 +
  (1 / 87927647328173347464491392266715888294300000000 : ℝ) * x * (140225667559141811801 * x ^ 2 - 459273545385322436562 * x * v ^ 2 + 437132692559266239509 * x * v + 48307331865164396808 * x + 2924389554369763326785 * v ^ 4) ^ 2 +
  (1 / 1110959092967098451805341894474960197127349638800000000 : ℝ) * x * (-(4571524263930470490968407 * x ^ 2) - 1897459465873467302990786 * x * v ^ 2 + 2700197684229770477742 * x * v + 18994717911419325396755284 * x) ^ 2 +
  (1 / 3249024387582807306305720398307234538178149606269310960000000 : ℝ) * x * (683056995072857467952761557 * x ^ 2 - 1973655843591235571132470430 * x * v ^ 2 + 17104883593083238104185471694 * x * v) ^ 2 +
  (7 / 94704760241840344567928479393350482343477069629712213007740000000 : ℝ) * x * (-(9276363594736759596619527483 * x ^ 2) + 1107341768524358053144474321642 * x * v ^ 2) ^ 2 +
  (193403602434991544140920603774447 / 2214683537048716106288948643284000000 : ℝ) * x * (x ^ 2) ^ 2

private lemma adjChunk0_nonneg (x v : ℝ) : 0 ≤ adjChunk0 x v := by unfold adjChunk0; positivity
private lemma adjChunk1_nonneg (x v : ℝ) : 0 ≤ adjChunk1 x v := by unfold adjChunk1; positivity
private lemma adjChunk2_nonneg (x v : ℝ) (hx : 0 ≤ x) : 0 ≤ adjChunk2 x v := by unfold adjChunk2; positivity
private lemma adjChunk3_nonneg (x v : ℝ) (hx : 0 ≤ x) : 0 ≤ adjChunk3 x v := by unfold adjChunk3; positivity

private lemma adjointFifth_sep_xv_nonneg {x v : ℝ} (hx : 0 ≤ x) :
    0 ≤ (1610663 / 2500000 : ℝ) +
      (3441729 / 5000000 : ℝ) * (x - 1) +
      (5578069 / 10000000 : ℝ) * (v ^ 2 - 1) +
      (4108307 / 10000000 : ℝ) * (x ^ 2 - 3 * x + 1) +
      (4605991 / 10000000 : ℝ) * (v ^ 4 - 3 * v ^ 2 + 1) +
      (2837503 / 10000000 : ℝ) * (v ^ 4 - 3 * v ^ 2 + 1) ^ 2 +
      (189613 / 1000000 : ℝ) * ((v ^ 2 - 2) * (v ^ 4 - 3 * v ^ 2 + 1)) +
      (1971641 / 5000000 : ℝ) * ((x - 1) * (v ^ 4 - 3 * v ^ 2 + 1)) +
      (156619 / 312500 : ℝ) * ((v ^ 2 - 1) * (x ^ 2 - 3 * x + 1)) +
      (7336243 / 10000000 : ℝ) * ((x - 1) * (v ^ 2 - 1)) +
      (2159971 / 10000000 : ℝ) * ((x ^ 2 - 3 * x + 1) * (v ^ 4 - 3 * v ^ 2 + 1)) +
      (25711 / 500000 : ℝ) * (1 + (x ^ 2 - 3 * x + 1) + (x ^ 4 - 7 * x ^ 3 + 15 * x ^ 2 - 10 * x + 1)) +
      (355839 / 2000000 : ℝ) * v +
      (2572281 / 5000000 : ℝ) * ((x - 1) * v) +
      (37067 / 625000 : ℝ) * ((x ^ 2 - 3 * x + 1) * v) +
      (174763 / 2500000 : ℝ) * ((x - 1) * (v ^ 2 - 2) * v) +
      (560689 / 10000000 : ℝ) * ((x ^ 2 - 3 * x + 1) * (v ^ 2 - 2) * v) +
      (28379 / 125000 : ℝ) * ((v ^ 4 - 3 * v ^ 2 + 1) * v) +
      (x - 1) * (v ^ 4 - 3 * v ^ 2 + 1) * v := by
  have hmult : 0 < 1 + x + v ^ 2 := by positivity
  have hid : (1 + x + v ^ 2) * ((1610663 / 2500000 : ℝ) +
      (3441729 / 5000000 : ℝ) * (x - 1) +
      (5578069 / 10000000 : ℝ) * (v ^ 2 - 1) +
      (4108307 / 10000000 : ℝ) * (x ^ 2 - 3 * x + 1) +
      (4605991 / 10000000 : ℝ) * (v ^ 4 - 3 * v ^ 2 + 1) +
      (2837503 / 10000000 : ℝ) * (v ^ 4 - 3 * v ^ 2 + 1) ^ 2 +
      (189613 / 1000000 : ℝ) * ((v ^ 2 - 2) * (v ^ 4 - 3 * v ^ 2 + 1)) +
      (1971641 / 5000000 : ℝ) * ((x - 1) * (v ^ 4 - 3 * v ^ 2 + 1)) +
      (156619 / 312500 : ℝ) * ((v ^ 2 - 1) * (x ^ 2 - 3 * x + 1)) +
      (7336243 / 10000000 : ℝ) * ((x - 1) * (v ^ 2 - 1)) +
      (2159971 / 10000000 : ℝ) * ((x ^ 2 - 3 * x + 1) * (v ^ 4 - 3 * v ^ 2 + 1)) +
      (25711 / 500000 : ℝ) * (1 + (x ^ 2 - 3 * x + 1) + (x ^ 4 - 7 * x ^ 3 + 15 * x ^ 2 - 10 * x + 1)) +
      (355839 / 2000000 : ℝ) * v +
      (2572281 / 5000000 : ℝ) * ((x - 1) * v) +
      (37067 / 625000 : ℝ) * ((x ^ 2 - 3 * x + 1) * v) +
      (174763 / 2500000 : ℝ) * ((x - 1) * (v ^ 2 - 2) * v) +
      (560689 / 10000000 : ℝ) * ((x ^ 2 - 3 * x + 1) * (v ^ 2 - 2) * v) +
      (28379 / 125000 : ℝ) * ((v ^ 4 - 3 * v ^ 2 + 1) * v) +
      (x - 1) * (v ^ 4 - 3 * v ^ 2 + 1) * v) =
      adjChunk0 x v + adjChunk1 x v + adjChunk2 x v + adjChunk3 x v := by
    unfold adjChunk0 adjChunk1 adjChunk2 adjChunk3
    ring
  have hprod : 0 ≤ (1 + x + v ^ 2) * ((1610663 / 2500000 : ℝ) +
      (3441729 / 5000000 : ℝ) * (x - 1) +
      (5578069 / 10000000 : ℝ) * (v ^ 2 - 1) +
      (4108307 / 10000000 : ℝ) * (x ^ 2 - 3 * x + 1) +
      (4605991 / 10000000 : ℝ) * (v ^ 4 - 3 * v ^ 2 + 1) +
      (2837503 / 10000000 : ℝ) * (v ^ 4 - 3 * v ^ 2 + 1) ^ 2 +
      (189613 / 1000000 : ℝ) * ((v ^ 2 - 2) * (v ^ 4 - 3 * v ^ 2 + 1)) +
      (1971641 / 5000000 : ℝ) * ((x - 1) * (v ^ 4 - 3 * v ^ 2 + 1)) +
      (156619 / 312500 : ℝ) * ((v ^ 2 - 1) * (x ^ 2 - 3 * x + 1)) +
      (7336243 / 10000000 : ℝ) * ((x - 1) * (v ^ 2 - 1)) +
      (2159971 / 10000000 : ℝ) * ((x ^ 2 - 3 * x + 1) * (v ^ 4 - 3 * v ^ 2 + 1)) +
      (25711 / 500000 : ℝ) * (1 + (x ^ 2 - 3 * x + 1) + (x ^ 4 - 7 * x ^ 3 + 15 * x ^ 2 - 10 * x + 1)) +
      (355839 / 2000000 : ℝ) * v +
      (2572281 / 5000000 : ℝ) * ((x - 1) * v) +
      (37067 / 625000 : ℝ) * ((x ^ 2 - 3 * x + 1) * v) +
      (174763 / 2500000 : ℝ) * ((x - 1) * (v ^ 2 - 2) * v) +
      (560689 / 10000000 : ℝ) * ((x ^ 2 - 3 * x + 1) * (v ^ 2 - 2) * v) +
      (28379 / 125000 : ℝ) * ((v ^ 4 - 3 * v ^ 2 + 1) * v) +
      (x - 1) * (v ^ 4 - 3 * v ^ 2 + 1) * v) := by
    rw [hid]
    linarith [adjChunk0_nonneg x v, adjChunk1_nonneg x v, adjChunk2_nonneg x v hx, adjChunk3_nonneg x v hx]
  exact nonneg_of_mul_nonneg_right hprod hmult

private lemma adjointFifth_sep_pointwise
    {x : Fin 2 → ι → ℝ} {b : ι → ℝ}
    (hx : ∀ i j, 0 ≤ x i j) (hb : ∀ j, b j ^ 2 ≤ x 1 j) (j : ι) :
    0 ≤ (1610663 / 2500000 : ℝ) +
      (3441729 / 5000000 : ℝ) * adj (x 0) j +
      (5578069 / 10000000 : ℝ) * adj (x 1) j +
      (4108307 / 10000000 : ℝ) * fourth (x 0) j +
      (4605991 / 10000000 : ℝ) * fourth (x 1) j +
      (2837503 / 10000000 : ℝ) * (fourth (x 1) j * fourth (x 1) j) +
      (189613 / 1000000 : ℝ) * ((adj (x 1) j - 1) * fourth (x 1) j) +
      (1971641 / 5000000 : ℝ) * (adj (x 0) j * fourth (x 1) j) +
      (156619 / 312500 : ℝ) * (adj (x 1) j * fourth (x 0) j) +
      (7336243 / 10000000 : ℝ) * (adj (x 0) j * adj (x 1) j) +
      (2159971 / 10000000 : ℝ) * (fourth (x 0) j * fourth (x 1) j) +
      (25711 / 500000 : ℝ) * eighthQuot (x 0) j +
      (355839 / 2000000 : ℝ) * b j +
      (2572281 / 5000000 : ℝ) * (adj (x 0) j * b j) +
      (37067 / 625000 : ℝ) * (fourth (x 0) j * b j) +
      (174763 / 2500000 : ℝ) * (adj (x 0) j * cubicFactor (x 1) j * b j) +
      (560689 / 10000000 : ℝ) * (fourth (x 0) j * cubicFactor (x 1) j * b j) +
      (28379 / 125000 : ℝ) * (fourth (x 1) j * b j) +
      1 * (adj (x 0) j * fourth (x 1) j * b j) := by
  let v : ℝ := Real.sqrt (x 1 j)
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v ^ 2 = x 1 j := Real.sq_sqrt (hx 1 j)
  have hbz : b j ^ 2 ≤ v ^ 2 := by linarith [hb j, hv2]
  have hpos := adjointFifth_sep_xv_nonneg (x := x 0 j) (v := v) (hx 0 j)
  have hneg := adjointFifth_sep_xv_nonneg (x := x 0 j) (v := -v) (hx 0 j)
  let A : ℝ := (1610663 / 2500000 : ℝ) + (3441729 / 5000000 : ℝ) * adj (x 0) j + (5578069 / 10000000 : ℝ) * adj (x 1) j + (4108307 / 10000000 : ℝ) * fourth (x 0) j + (4605991 / 10000000 : ℝ) * fourth (x 1) j + (2837503 / 10000000 : ℝ) * (fourth (x 1) j * fourth (x 1) j) + (189613 / 1000000 : ℝ) * ((adj (x 1) j - 1) * fourth (x 1) j) + (1971641 / 5000000 : ℝ) * (adj (x 0) j * fourth (x 1) j) + (156619 / 312500 : ℝ) * (adj (x 1) j * fourth (x 0) j) + (7336243 / 10000000 : ℝ) * (adj (x 0) j * adj (x 1) j) + (2159971 / 10000000 : ℝ) * (fourth (x 0) j * fourth (x 1) j) + (25711 / 500000 : ℝ) * eighthQuot (x 0) j
  let B : ℝ := (355839 / 2000000 : ℝ) + (2572281 / 5000000 : ℝ) * (adj (x 0) j ) + (37067 / 625000 : ℝ) * (fourth (x 0) j ) + (174763 / 2500000 : ℝ) * (adj (x 0) j * cubicFactor (x 1) j ) + (560689 / 10000000 : ℝ) * (fourth (x 0) j * cubicFactor (x 1) j ) + (28379 / 125000 : ℝ) * (fourth (x 1) j ) + (adj (x 0) j * fourth (x 1) j)
  have hpos' : 0 ≤ A + v * B := by
    dsimp [A, B, adj, fourth, eighthQuot, eighth, cubicFactor]
    rw [← hv2]
    linarith [hpos]
  have hneg' : 0 ≤ A - v * B := by
    dsimp [A, B, adj, fourth, eighthQuot, eighth, cubicFactor]
    rw [← hv2]
    linarith [hneg]
  have hmain := affine_interval_nonneg hv hbz hpos' hneg'
  dsimp [A, B] at hmain
  linarith [hmain]

private lemma adjointFifth_coinc_v_nonneg (v : ℝ) :
    0 ≤ (44681 / 100000 : ℝ) +
    (10073 / 20000 : ℝ) * ((v ^ 2) - 1) +
    (10073 / 20000 : ℝ) * (v ^ 2 - 1) +
    (7419 / 50000 : ℝ) * ((v ^ 2) ^ 2 - 3 * (v ^ 2) + 1) +
    (7419 / 50000 : ℝ) * (v ^ 4 - 3 * v ^ 2 + 1) +
    (5613 / 50000 : ℝ) * ((v ^ 2) ^ 2 - 3 * (v ^ 2) + 1) ^ 2 +
    (5613 / 50000 : ℝ) * (v ^ 4 - 3 * v ^ 2 + 1) ^ 2 +
    (55549 / 100000 : ℝ) * (((v ^ 2) - 1) * (v ^ 4 - 3 * v ^ 2 + 1)) +
    (55549 / 100000 : ℝ) * ((v ^ 2 - 1) * ((v ^ 2) ^ 2 - 3 * (v ^ 2) + 1)) +
    (45023 / 50000 : ℝ) * (((v ^ 2) - 1) * (v ^ 2 - 1)) +
    (7247 / 100000 : ℝ) * (1 + ((v ^ 2) ^ 2 - 3 * (v ^ 2) + 1) + ((v ^ 2) ^ 4 - 7 * (v ^ 2) ^ 3 + 15 * (v ^ 2) ^ 2 - 10 * (v ^ 2) + 1)) +
    (7247 / 100000 : ℝ) * (1 + (v ^ 4 - 3 * v ^ 2 + 1) + (v ^ 8 - 7 * v ^ 6 + 15 * v ^ 4 - 10 * v ^ 2 + 1)) +
    (19813 / 100000 : ℝ) * v +
    (13177 / 50000 : ℝ) * (((v ^ 2) - 1) * v) +
    (6541 / 100000 : ℝ) * ((v ^ 2 - 2) * v) +
    (19813 / 100000 : ℝ) * (((v ^ 2) - 1) * (v ^ 2 - 2) * v) +
    (v ^ 2 - 1) * (v ^ 4 - 3 * v ^ 2 + 1) * v := by
  have hid : (44681 / 100000 : ℝ) +
    (10073 / 20000 : ℝ) * ((v ^ 2) - 1) +
    (10073 / 20000 : ℝ) * (v ^ 2 - 1) +
    (7419 / 50000 : ℝ) * ((v ^ 2) ^ 2 - 3 * (v ^ 2) + 1) +
    (7419 / 50000 : ℝ) * (v ^ 4 - 3 * v ^ 2 + 1) +
    (5613 / 50000 : ℝ) * ((v ^ 2) ^ 2 - 3 * (v ^ 2) + 1) ^ 2 +
    (5613 / 50000 : ℝ) * (v ^ 4 - 3 * v ^ 2 + 1) ^ 2 +
    (55549 / 100000 : ℝ) * (((v ^ 2) - 1) * (v ^ 4 - 3 * v ^ 2 + 1)) +
    (55549 / 100000 : ℝ) * ((v ^ 2 - 1) * ((v ^ 2) ^ 2 - 3 * (v ^ 2) + 1)) +
    (45023 / 50000 : ℝ) * (((v ^ 2) - 1) * (v ^ 2 - 1)) +
    (7247 / 100000 : ℝ) * (1 + ((v ^ 2) ^ 2 - 3 * (v ^ 2) + 1) + ((v ^ 2) ^ 4 - 7 * (v ^ 2) ^ 3 + 15 * (v ^ 2) ^ 2 - 10 * (v ^ 2) + 1)) +
    (7247 / 100000 : ℝ) * (1 + (v ^ 4 - 3 * v ^ 2 + 1) + (v ^ 8 - 7 * v ^ 6 + 15 * v ^ 4 - 10 * v ^ 2 + 1)) +
    (19813 / 100000 : ℝ) * v +
    (13177 / 50000 : ℝ) * (((v ^ 2) - 1) * v) +
    (6541 / 100000 : ℝ) * ((v ^ 2 - 2) * v) +
    (19813 / 100000 : ℝ) * (((v ^ 2) - 1) * (v ^ 2 - 2) * v) +
    (v ^ 2 - 1) * (v ^ 4 - 3 * v ^ 2 + 1) * v =
      (18509 / 100000) * ((25619 / 18509) * v ^ 4 + (35145 / 18509) * v ^ 3 - (136483 / 37018) * v ^ 2 - (79997 / 37018) * v + 1) ^ 2 +
      (215670627 / 7403600000) * (-((114206330 / 215670627) * v ^ 4) - (156853318 / 215670627) * v ^ 3 + (304368437 / 215670627) * v ^ 2 + v) ^ 2 +
      (366665383231 / 21567062700000) * (-((194490650633 / 733330766462) * v ^ 4) - (38217612019 / 104761538066) * v ^ 3 + v ^ 2) ^ 2 +
      (24907304163499 / 4190461522640000) * ((460344811449 / 4017307123145) * v ^ 4 + v ^ 3) ^ 2 +
      (15228595636559979 / 2812114986201500000) * (v ^ 4) ^ 2 := by ring
  rw [hid]
  positivity

private lemma eighthQuot_eq_zero_of_fourth_eq_zero {z : ℝ} (hz : z ^ 2 - 3 * z + 1 = 0) :
    1 + (z ^ 2 - 3 * z + 1) + (z ^ 4 - 7 * z ^ 3 + 15 * z ^ 2 - 10 * z + 1) = 0 := by
  have hid : 1 + (z ^ 2 - 3 * z + 1) + (z ^ 4 - 7 * z ^ 3 + 15 * z ^ 2 - 10 * z + 1) =
      (z ^ 2 - 4 * z + 3) * (z ^ 2 - 3 * z + 1) := by ring
  rw [hid, hz, mul_zero]

private lemma adjointFifth_coinc_pointwise
    {x : Fin 2 → ι → ℝ} {b : ι → ℝ}
    (hx : ∀ i j, 0 ≤ x i j) (hb : ∀ j, b j ^ 2 ≤ x 1 j)
    (hc : CoincidentPair (x 0) (x 1)) (j : ι) :
    0 ≤ (44681 / 100000 : ℝ) +
      (10073 / 20000 : ℝ) * adj (x 0) j +
      (10073 / 20000 : ℝ) * adj (x 1) j +
      (7419 / 50000 : ℝ) * fourth (x 0) j +
      (7419 / 50000 : ℝ) * fourth (x 1) j +
      (5613 / 50000 : ℝ) * (fourth (x 0) j * fourth (x 0) j) +
      (5613 / 50000 : ℝ) * (fourth (x 1) j * fourth (x 1) j) +
      (55549 / 100000 : ℝ) * (adj (x 0) j * fourth (x 1) j) +
      (55549 / 100000 : ℝ) * (adj (x 1) j * fourth (x 0) j) +
      (45023 / 50000 : ℝ) * (adj (x 0) j * adj (x 1) j) +
      (7247 / 100000 : ℝ) * eighthQuot (x 0) j +
      (7247 / 100000 : ℝ) * eighthQuot (x 1) j +
      (19813 / 100000 : ℝ) * b j +
      (13177 / 50000 : ℝ) * (adj (x 0) j * b j) +
      (6541 / 100000 : ℝ) * (cubicFactor (x 1) j * b j) +
      (19813 / 100000 : ℝ) * (adj (x 0) j * cubicFactor (x 1) j * b j) +
      1 * (adj (x 0) j * fourth (x 1) j * b j) := by
  rcases coincident_dichotomy hc j with heq | ⟨hsum, hprod, hB0, hB1, _⟩
  · let v : ℝ := Real.sqrt (x 1 j)
    have hv : 0 ≤ v := Real.sqrt_nonneg _
    have hv2 : v ^ 2 = x 1 j := Real.sq_sqrt (hx 1 j)
    have hbz : b j ^ 2 ≤ v ^ 2 := by linarith [hb j, hv2]
    have hpos := adjointFifth_coinc_v_nonneg v
    have hneg := adjointFifth_coinc_v_nonneg (-v)
    let A : ℝ := (44681 / 100000 : ℝ) + (10073 / 20000 : ℝ) * adj (x 0) j + (10073 / 20000 : ℝ) * adj (x 1) j + (7419 / 50000 : ℝ) * fourth (x 0) j + (7419 / 50000 : ℝ) * fourth (x 1) j + (5613 / 50000 : ℝ) * (fourth (x 0) j * fourth (x 0) j) + (5613 / 50000 : ℝ) * (fourth (x 1) j * fourth (x 1) j) + (55549 / 100000 : ℝ) * (adj (x 0) j * fourth (x 1) j) + (55549 / 100000 : ℝ) * (adj (x 1) j * fourth (x 0) j) + (45023 / 50000 : ℝ) * (adj (x 0) j * adj (x 1) j) + (7247 / 100000 : ℝ) * eighthQuot (x 0) j + (7247 / 100000 : ℝ) * eighthQuot (x 1) j
    let B : ℝ := (19813 / 100000 : ℝ) + (13177 / 50000 : ℝ) * (adj (x 0) j ) + (6541 / 100000 : ℝ) * (cubicFactor (x 1) j ) + (19813 / 100000 : ℝ) * (adj (x 0) j * cubicFactor (x 1) j ) + (adj (x 0) j * fourth (x 1) j)
    have hpos' : 0 ≤ A + v * B := by
      dsimp [A, B, adj, fourth, eighthQuot, eighth, cubicFactor]
      rw [heq, ← hv2]
      linarith [hpos]
    have hneg' : 0 ≤ A - v * B := by
      dsimp [A, B, adj, fourth, eighthQuot, eighth, cubicFactor]
      rw [heq, ← hv2]
      linarith [hneg]
    have hmain := affine_interval_nonneg hv hbz hpos' hneg'
    dsimp [A, B] at hmain
    linarith [hmain]
  · have h8_0 : eighthQuot (x 0) j = 0 := by
      unfold eighthQuot eighth fourth
      exact eighthQuot_eq_zero_of_fourth_eq_zero (by simpa [fourth] using hB0)
    have h8_1 : eighthQuot (x 1) j = 0 := by
      unfold eighthQuot eighth fourth
      exact eighthQuot_eq_zero_of_fourth_eq_zero (by simpa [fourth] using hB1)
    have hcub_rel : cubicFactor (x 1) j = adj (x 1) j - 1 := by unfold cubicFactor adj; ring
    have hadj1 : adj (x 1) j = 1 - adj (x 0) j := by linarith [hsum]
    have hter : adj (x 0) j * (adj (x 1) j - 1) * b j = (-1 - adj (x 0) j) * b j := by
      calc adj (x 0) j * (adj (x 1) j - 1) * b j
          = (adj (x 0) j * adj (x 1) j - adj (x 0) j) * b j := by ring
        _ = (-1 - adj (x 0) j) * b j := by rw [hprod]
    simp only [hB0, hB1, h8_0, h8_1, hcub_rel]
    rw [hter, hprod, hadj1]
    linarith

/-- Explicit proof of `Claim.adjointFifth`. -/
theorem prove_adjointFifth : Claim.adjointFifth := by
  intro ι L m x b f hL hsys h hh hh' hz
  obtain ⟨⟨⟨hm, hx, h1, hadj, hfourth, hBsq, hquot, hadjFourth, hadjAdj, hpair⟩, heighth⟩,
    hb, hb0, hadjb, hB0b, hcub1b, hadjcub1b, hB0cub1b, hB1b, hf⟩ := hsys
  let u : ℝ := 1 / (100000000 * L)
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have huL : u * L = 1 / 100000000 := by unfold u; field_simp
  have hw : ∀ j, 0 ≤ u * m u j := fun j => mul_nonneg hu.le (hm u hu hu' j)
  rcases hpair 0 1 (by decide) with hsep | hcoinc
  ·
    have bs0 := (companion_bound hL hu hu' huL h1).constant (1610663 / 2500000 : ℝ) (by norm_num)
    have bs1 := (companion_bound hL hu hu' huL (hadj 0)).scale (3441729 / 5000000 : ℝ) (by norm_num)
    have bs2 := (companion_bound hL hu hu' huL (hadj 1)).scale (5578069 / 10000000 : ℝ) (by norm_num)
    have bs3 := (companion_bound hL hu hu' huL (hfourth 0)).scale (4108307 / 10000000 : ℝ) (by norm_num)
    have bs4 := (companion_bound hL hu hu' huL (hfourth 1)).scale (4605991 / 10000000 : ℝ) (by norm_num)
    have bs5 := (companion_bound hL hu hu' huL (hBsq 1)).scale (2837503 / 10000000 : ℝ) (by norm_num)
    have bs6 := (companion_bound hL hu hu' huL (hquot 1)).scale (189613 / 1000000 : ℝ) (by norm_num)
    have bs7 := (companion_bound hL hu hu' huL (hadjFourth 0 1)).scale (1971641 / 5000000 : ℝ) (by norm_num)
    have bs8 := (companion_bound hL hu hu' huL (hadjFourth 1 0)).scale (156619 / 312500 : ℝ) (by norm_num)
    have bs9 := (companion_bound hL hu hu' huL (hadjAdj 0 1 (by decide))).scale (7336243 / 10000000 : ℝ) (by norm_num)
    have bs10 := (companion_bound hL hu hu' huL (hsep)).scale (2159971 / 10000000 : ℝ) (by norm_num)
    have bs11 := (companion_bound hL hu hu' huL (heighth 0)).scale (25711 / 500000 : ℝ) (by norm_num)
    have bs12 := (companion_bound hL hu hu' huL (hb0)).scale (355839 / 2000000 : ℝ) (by norm_num)
    have bs13 := (companion_bound hL hu hu' huL (hadjb)).scale (2572281 / 5000000 : ℝ) (by norm_num)
    have bs14 := (companion_bound hL hu hu' huL (hB0b)).scale (37067 / 625000 : ℝ) (by norm_num)
    have bs15 := (companion_bound hL hu hu' huL (hadjcub1b)).scale (174763 / 2500000 : ℝ) (by norm_num)
    have bs16 := (companion_bound hL hu hu' huL (hB0cub1b)).scale (560689 / 10000000 : ℝ) (by norm_num)
    have bs17 := (companion_bound hL hu hu' huL (hB1b)).scale (28379 / 125000 : ℝ) (by norm_num)
    have bstarg := (target_bound hL hu hu' huL hh hh' hf hz).scale 1 (by norm_num)
    have btot := ((((((((((((((((((bs0.add bs1).add bs2).add bs3).add bs4).add bs5).add bs6).add bs7).add bs8).add bs9).add bs10).add bs11).add bs12).add bs13).add bs14).add bs15).add bs16).add bs17).add bstarg)
    exact btot.reject hw (fun j => adjointFifth_sep_pointwise hx hb j) (by norm_num)
  ·
    have bc0 := (companion_bound hL hu hu' huL h1).constant (44681 / 100000 : ℝ) (by norm_num)
    have bc1 := (companion_bound hL hu hu' huL (hadj 0)).scale (10073 / 20000 : ℝ) (by norm_num)
    have bc2 := (companion_bound hL hu hu' huL (hadj 1)).scale (10073 / 20000 : ℝ) (by norm_num)
    have bc3 := (companion_bound hL hu hu' huL (hfourth 0)).scale (7419 / 50000 : ℝ) (by norm_num)
    have bc4 := (companion_bound hL hu hu' huL (hfourth 1)).scale (7419 / 50000 : ℝ) (by norm_num)
    have bc5 := (companion_bound hL hu hu' huL (hBsq 0)).scale (5613 / 50000 : ℝ) (by norm_num)
    have bc6 := (companion_bound hL hu hu' huL (hBsq 1)).scale (5613 / 50000 : ℝ) (by norm_num)
    have bc7 := (companion_bound hL hu hu' huL (hadjFourth 0 1)).scale (55549 / 100000 : ℝ) (by norm_num)
    have bc8 := (companion_bound hL hu hu' huL (hadjFourth 1 0)).scale (55549 / 100000 : ℝ) (by norm_num)
    have bc9 := (companion_bound hL hu hu' huL (hadjAdj 0 1 (by decide))).scale (45023 / 50000 : ℝ) (by norm_num)
    have bc10 := (companion_bound hL hu hu' huL (heighth 0)).scale (7247 / 100000 : ℝ) (by norm_num)
    have bc11 := (companion_bound hL hu hu' huL (heighth 1)).scale (7247 / 100000 : ℝ) (by norm_num)
    have bc12 := (companion_bound hL hu hu' huL (hb0)).scale (19813 / 100000 : ℝ) (by norm_num)
    have bc13 := (companion_bound hL hu hu' huL (hadjb)).scale (13177 / 50000 : ℝ) (by norm_num)
    have bc14 := (companion_bound hL hu hu' huL (hcub1b)).scale (6541 / 100000 : ℝ) (by norm_num)
    have bc15 := (companion_bound hL hu hu' huL (hadjcub1b)).scale (19813 / 100000 : ℝ) (by norm_num)
    have bctarg := (target_bound hL hu hu' huL hh hh' hf hz).scale 1 (by norm_num)
    have btot := ((((((((((((((((bc0.add bc1).add bc2).add bc3).add bc4).add bc5).add bc6).add bc7).add bc8).add bc9).add bc10).add bc11).add bc12).add bc13).add bc14).add bc15).add bctarg)
    exact btot.reject hw (fun j => adjointFifth_coinc_pointwise hx hb hcoinc j) (by norm_num)

end TruthMines.Results.SixthAndFifthTensor
