import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHB_ccc4_p0 : List (List Int) := [
  [
    Int.ofNat 78386319991149, Int.negSucc 134240758369904, Int.ofNat 79293424279521, Int.negSucc 20582375887475, Int.negSucc 17040603983523, Int.ofNat 26523901256703, Int.negSucc 17506567026822, Int.ofNat 4673841545252,
    Int.ofNat 2870316459982, Int.negSucc 4143611661032, Int.ofNat 2414351714666, Int.negSucc 666382031809, Int.negSucc 103236163139, Int.ofNat 195369972250, Int.negSucc 98319727997, Int.ofNat 29832734689,
    Int.negSucc 6945598512, Int.ofNat 1792903286, Int.negSucc 406331035, Int.negSucc 46075958, Int.ofNat 88293293, Int.negSucc 10774642, Int.negSucc 19811496, Int.ofNat 12074724,
    Int.ofNat 10339898, Int.negSucc 6847637, Int.negSucc 1222509, Int.ofNat 4480710, Int.negSucc 3691391, Int.negSucc 2980969, Int.negSucc 1301975, Int.negSucc 5044535,
    Int.negSucc 2874893, Int.ofNat 323133, Int.ofNat 574704, Int.ofNat 3787864, Int.ofNat 5420668, Int.ofNat 902812, Int.negSucc 2212531, Int.negSucc 369819,
    Int.ofNat 552610, Int.negSucc 1333489, Int.negSucc 2102733, Int.negSucc 534360, Int.ofNat 1001225, Int.ofNat 999525, Int.ofNat 249784, Int.negSucc 159933,
    Int.negSucc 146848, Int.negSucc 25421, Int.ofNat 12483, Int.negSucc 15594, Int.negSucc 20967, Int.negSucc 6818, Int.ofNat 5177, Int.ofNat 7752,
    Int.ofNat 3073, Int.negSucc 14, Int.negSucc 1078, Int.negSucc 880, Int.negSucc 357, Int.negSucc 127, Int.negSucc 7, Int.ofNat 4,
    Int.ofNat 6, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 29470476090168, Int.negSucc 59046578570844, Int.ofNat 57458843015808, Int.negSucc 50594081451795, Int.ofNat 37330332168863, Int.negSucc 20880774388293, Int.ofNat 6642993743929, Int.ofNat 1661896234638,
    Int.negSucc 3992473078726, Int.ofNat 2916344993648, Int.negSucc 1169460302764, Int.ofNat 119169578818, Int.ofNat 172853071239, Int.negSucc 126395093216, Int.ofNat 44794008713, Int.negSucc 9139192384,
    Int.ofNat 1474493179, Int.negSucc 493308451, Int.ofNat 96123131, Int.ofNat 86395806, Int.negSucc 50290792, Int.ofNat 4324379, Int.ofNat 30124852, Int.negSucc 10024168,
    Int.ofNat 2526102, Int.ofNat 4910312, Int.negSucc 249190, Int.ofNat 913861, Int.negSucc 5644209, Int.negSucc 3091645, Int.negSucc 4731595, Int.negSucc 10797834,
    Int.negSucc 4224218, Int.ofNat 632212, Int.ofNat 381146, Int.ofNat 7925731, Int.ofNat 11163943, Int.ofNat 1429024, Int.negSucc 4507108, Int.negSucc 572655,
    Int.ofNat 1082098, Int.negSucc 2742851, Int.negSucc 4198663, Int.negSucc 988616, Int.ofNat 1994902, Int.ofNat 1973576, Int.ofNat 519360, Int.negSucc 342135,
    Int.negSucc 293125, Int.negSucc 40253, Int.ofNat 17120, Int.negSucc 27311, Int.negSucc 42957, Int.negSucc 14084, Int.ofNat 11803, Int.ofNat 14374,
    Int.ofNat 6667, Int.negSucc 221, Int.negSucc 2218, Int.negSucc 1656, Int.negSucc 782, Int.negSucc 212, Int.negSucc 30, Int.ofNat 15,
    Int.ofNat 11, Int.ofNat 5, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 144621696100887, Int.ofNat 246359932797420, Int.negSucc 141853101135413, Int.ofNat 30422706500778, Int.ofNat 40460775753713, Int.negSucc 57296361914366, Int.ofNat 38508806486832, Int.negSucc 12304071193989,
    Int.negSucc 3639147996545, Int.ofNat 7173589109454, Int.negSucc 4456822849301, Int.ofNat 1311312355601, Int.ofNat 152688917165, Int.negSucc 359650055639, Int.ofNat 188690614787, Int.negSucc 58599623352,
    Int.ofNat 13380102605, Int.negSucc 3257674305, Int.ofNat 792789800, Int.ofNat 61680325, Int.negSucc 147790263, Int.ofNat 31255148, Int.ofNat 53786830, Int.negSucc 26531732,
    Int.negSucc 2344224, Int.ofNat 12509024, Int.negSucc 59949, Int.negSucc 2543951, Int.negSucc 4960709, Int.negSucc 1813071, Int.negSucc 5725529, Int.negSucc 11159837,
    Int.negSucc 3368072, Int.ofNat 773763, Int.ofNat 167740, Int.ofNat 8242046, Int.ofNat 11213239, Int.ofNat 1008053, Int.negSucc 4600369, Int.negSucc 407351,
    Int.ofNat 1049740, Int.negSucc 2862539, Int.negSucc 4167585, Int.negSucc 864950, Int.ofNat 2036269, Int.ofNat 1944648, Int.ofNat 489607, Int.negSucc 360048,
    Int.negSucc 287360, Int.negSucc 33808, Int.ofNat 15130, Int.negSucc 26818, Int.negSucc 43218, Int.negSucc 13442, Int.ofNat 12540, Int.ofNat 14003,
    Int.ofNat 6627, Int.negSucc 378, Int.negSucc 2249, Int.negSucc 1613, Int.negSucc 781, Int.negSucc 194, Int.negSucc 32, Int.ofNat 17,
    Int.ofNat 10, Int.ofNat 5, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 80706221903103, Int.ofNat 162414786883607, Int.negSucc 159240682942513, Int.ofNat 140313351283247, Int.negSucc 102039148697322, Int.ofNat 54515831547038, Int.negSucc 14271432827517, Int.negSucc 7921262696320,
    Int.ofNat 12743309907956, Int.negSucc 8383414267841, Int.ofNat 2907615958541, Int.ofNat 56078449689, Int.negSucc 705811780257, Int.ofNat 438218939334, Int.negSucc 146775844119, Int.ofNat 28657807427,
    Int.negSucc 4254370437, Int.ofNat 1475261307, Int.negSucc 305940506, Int.negSucc 232610927, Int.ofNat 179524086, Int.ofNat 6674406, Int.negSucc 49800688, Int.ofNat 16898528,
    Int.ofNat 26526609, Int.negSucc 13499192, Int.negSucc 4685395, Int.ofNat 8987361, Int.negSucc 6984051, Int.negSucc 6411776, Int.negSucc 3377239, Int.negSucc 9660502,
    Int.negSucc 4958669, Int.ofNat 761645, Int.ofNat 1731035, Int.ofNat 8320906, Int.ofNat 10311754, Int.ofNat 843642, Int.negSucc 4460352, Int.negSucc 423297,
    Int.ofNat 946360, Int.negSucc 2944947, Int.negSucc 4092644, Int.negSucc 744154, Int.ofNat 2142063, Int.ofNat 1920122, Int.ofNat 390461, Int.negSucc 358657,
    Int.negSucc 278617, Int.negSucc 35838, Int.ofNat 24414, Int.negSucc 33438, Int.negSucc 41408, Int.negSucc 11320, Int.ofNat 11604, Int.ofNat 15144,
    Int.ofNat 5643, Int.negSucc 406, Int.negSucc 2204, Int.negSucc 1694, Int.negSucc 671, Int.negSucc 220, Int.negSucc 10, Int.ofNat 12,
    Int.ofNat 12, Int.ofNat 4, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 118740469639850, Int.negSucc 201378376418804, Int.ofNat 112466748686172, Int.negSucc 15463883404693, Int.negSucc 48948251729337, Int.ofNat 66445643092982, Int.negSucc 49872200578490, Int.ofNat 23036970757435,
    Int.negSucc 3422836094868, Int.negSucc 4337108839627, Int.ofNat 4302945204399, Int.negSucc 1999862941725, Int.ofNat 386096344221, Int.ofNat 138121962171, Int.negSucc 136405961530, Int.ofNat 51481423528,
    Int.negSucc 11065283431, Int.ofNat 1864284292, Int.negSucc 604067102, Int.ofNat 184031414, Int.ofNat 44904568, Int.negSucc 54399066, Int.ofNat 20663210, Int.ofNat 13559996,
    Int.negSucc 924393, Int.negSucc 4422810, Int.ofNat 3797438, Int.ofNat 2030077, Int.negSucc 8608176, Int.negSucc 2862681, Int.negSucc 4539647, Int.negSucc 11111140,
    Int.negSucc 3299444, Int.ofNat 1553056, Int.ofNat 1320221, Int.ofNat 8728185, Int.ofNat 10374617, Int.ofNat 5912, Int.negSucc 4659979, Int.negSucc 76941,
    Int.ofNat 865397, Int.negSucc 3201975, Int.negSucc 4006340, Int.negSucc 454842, Int.ofNat 2231358, Int.ofNat 1833208, Int.ofNat 322982, Int.negSucc 389815,
    Int.negSucc 267650, Int.negSucc 20228, Int.ofNat 19960, Int.negSucc 33426, Int.negSucc 41061, Int.negSucc 10127, Int.ofNat 13248, Int.ofNat 14336,
    Int.ofNat 5419, Int.negSucc 676, Int.negSucc 2290, Int.negSucc 1591, Int.negSucc 664, Int.negSucc 186, Int.negSucc 10, Int.ofNat 14,
    Int.ofNat 11, Int.ofNat 4, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 103775906923204, Int.negSucc 209579532399508, Int.ofNat 207214708293795, Int.negSucc 184365515506887, Int.ofNat 135260223936176, Int.negSucc 72593735153765, Int.ofNat 18424942541621, Int.ofNat 12093511414906,
    Int.negSucc 18996641508312, Int.ofNat 12909018753823, Int.negSucc 4912646540577, Int.ofNat 329064775570, Int.ofNat 872101386896, Int.negSucc 606001480641, Int.ofNat 210338669372, Int.negSucc 38428448389,
    Int.ofNat 3249863085, Int.negSucc 1242390549, Int.ofNat 617713017, Int.ofNat 150183339, Int.negSucc 218779297, Int.ofNat 51230960, Int.ofNat 64460805, Int.negSucc 39382019,
    Int.negSucc 1839522, Int.ofNat 15184025, Int.negSucc 1059102, Int.negSucc 4790215, Int.negSucc 4900741, Int.negSucc 1548536, Int.negSucc 7516157, Int.negSucc 10595061,
    Int.negSucc 1250514, Int.ofNat 1282956, Int.ofNat 1338752, Int.ofNat 9727653, Int.ofNat 9890936, Int.negSucc 1165682, Int.negSucc 4577577, Int.ofNat 338707,
    Int.ofNat 623089, Int.negSucc 3487199, Int.negSucc 3827618, Int.negSucc 103769, Int.ofNat 2312471, Int.ofNat 1726621, Int.ofNat 238478, Int.negSucc 430459,
    Int.negSucc 247859, Int.negSucc 1782, Int.ofNat 13249, Int.negSucc 32745, Int.negSucc 41079, Int.negSucc 8077, Int.ofNat 15063, Int.ofNat 13164,
    Int.ofNat 5301, Int.negSucc 1129, Int.negSucc 2337, Int.negSucc 1460, Int.negSucc 667, Int.negSucc 131, Int.negSucc 17, Int.ofNat 20,
    Int.ofNat 9, Int.ofNat 4, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 86977870321470, Int.ofNat 147189006877134, Int.negSucc 80036015177270, Int.ofNat 3809236049260, Int.ofNat 50589731486162, Int.negSucc 68822413620015, Int.ofNat 56821018431174, Int.negSucc 31973549519304,
    Int.ofNat 10293856305615, Int.ofNat 1204081977780, Int.negSucc 3942742610901, Int.ofNat 2649150695627, Int.negSucc 948970925152, Int.ofNat 100138661101, Int.ofNat 82554604837, Int.negSucc 46355718669,
    Int.ofNat 9152101077, Int.ofNat 65721523, Int.ofNat 57721531, Int.negSucc 295276633, Int.ofNat 107135522, Int.ofNat 42555798, Int.negSucc 42133138, Int.ofNat 4654817,
    Int.ofNat 25183213, Int.negSucc 10923120, Int.negSucc 3690964, Int.ofNat 5105315, Int.negSucc 7922469, Int.negSucc 5068545, Int.negSucc 5356666, Int.negSucc 9416339,
    Int.negSucc 2074923, Int.ofNat 1794408, Int.ofNat 2981677, Int.ofNat 9866035, Int.ofNat 8623559, Int.negSucc 1828559, Int.negSucc 4371578, Int.ofNat 519098,
    Int.ofNat 364273, Int.negSucc 3712978, Int.negSucc 3589535, Int.ofNat 240486, Int.ofNat 2437490, Int.ofNat 1608690, Int.ofNat 80991, Int.negSucc 437225,
    Int.negSucc 220968, Int.ofNat 3628, Int.ofNat 18396, Int.negSucc 39502, Int.negSucc 38544, Int.negSucc 4536, Int.ofNat 14813, Int.ofNat 13690,
    Int.ofNat 4045, Int.negSucc 1341, Int.negSucc 2284, Int.negSucc 1476, Int.negSucc 539, Int.negSucc 139, Int.ofNat 3, Int.ofNat 16,
    Int.ofNat 10, Int.ofNat 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 98917503692111, Int.ofNat 200246095729001, Int.negSucc 199093345007848, Int.ofNat 178208905677177, Int.negSucc 131265291283638, Int.ofNat 70154683498853, Int.negSucc 16557847792820, Int.negSucc 14010329523047,
    Int.ofNat 20901309150743, Int.negSucc 14387429486954, Int.ofNat 5721264592187, Int.negSucc 585097944445, Int.negSucc 877035908564, Int.ofNat 652405360518, Int.negSucc 226487170513, Int.ofNat 34808678589,
    Int.ofNat 1446756512, Int.ofNat 24418769, Int.negSucc 796183191, Int.ofNat 70969036, Int.ofNat 170093195, Int.negSucc 57344283, Int.negSucc 15958023, Int.ofNat 24937528,
    Int.ofNat 8518773, Int.negSucc 13830506, Int.ofNat 2519615, Int.ofNat 2928451, Int.negSucc 9658350, Int.negSucc 3883590, Int.negSucc 6019458, Int.negSucc 9310654,
    Int.negSucc 703743, Int.ofNat 2315566, Int.ofNat 3648737, Int.ofNat 10344264, Int.ofNat 7517584, Int.negSucc 2951234, Int.negSucc 4105064, Int.ofNat 916425,
    Int.negSucc 16807, Int.negSucc 4009919, Int.negSucc 3248840, Int.ofNat 687560, Int.ofNat 2519935, Int.ofNat 1425462, Int.negSucc 60821, Int.negSucc 446065,
    Int.negSucc 193056, Int.ofNat 17906, Int.ofNat 16699, Int.negSucc 44262, Int.negSucc 35592, Int.negSucc 1373, Int.ofNat 15657, Int.ofNat 13183,
    Int.ofNat 3033, Int.negSucc 1601, Int.negSucc 2298, Int.negSucc 1385, Int.negSucc 455, Int.negSucc 121, Int.ofNat 15, Int.ofNat 14,
    Int.ofNat 10, Int.ofNat 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc4_p1 : List (List Int) := [
  [
    Int.ofNat 57971247111982, Int.negSucc 97709821960760, Int.ofNat 50964722020993, Int.ofNat 4451365133227, Int.negSucc 46851397979207, Int.ofNat 63384758686965, Int.negSucc 55143292321209, Int.ofNat 33822617909979,
    Int.negSucc 12963842982126, Int.ofNat 378980679740, Int.ofNat 3618010071990, Int.negSucc 2884922605531, Int.ofNat 1182545990591, Int.negSucc 188630706900, Int.negSucc 70949264088, Int.ofNat 46243769278,
    Int.negSucc 5745438633, Int.negSucc 2742589645, Int.ofNat 548776591, Int.ofNat 463583512, Int.negSucc 199284090, Int.negSucc 31997227, Int.ofNat 76459603, Int.negSucc 16925698,
    Int.negSucc 14037966, Int.ofNat 6953951, Int.ofNat 6502396, Int.negSucc 7491802, Int.negSucc 8819443, Int.negSucc 336752, Int.negSucc 8544787, Int.negSucc 9465433,
    Int.ofNat 2039066, Int.ofNat 2948684, Int.ofNat 3624812, Int.ofNat 10766130, Int.ofNat 6522286, Int.negSucc 4251939, Int.negSucc 3776372, Int.ofNat 1383129,
    Int.negSucc 492614, Int.negSucc 4307903, Int.negSucc 2806971, Int.ofNat 1224277, Int.ofNat 2524672, Int.ofNat 1184471, Int.negSucc 169441, Int.negSucc 470880,
    Int.negSucc 154986, Int.ofNat 41997, Int.ofNat 1927, Int.negSucc 42679, Int.negSucc 33607, Int.ofNat 1400, Int.ofNat 17999, Int.ofNat 11010,
    Int.ofNat 2719, Int.negSucc 2097, Int.negSucc 2326, Int.negSucc 1159, Int.negSucc 458, Int.negSucc 52, Int.ofNat 5, Int.ofNat 20,
    Int.ofNat 7, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 81457551520298, Int.negSucc 165883598949440, Int.ofNat 167087891601177, Int.negSucc 151437475523769, Int.ofNat 112327714547001, Int.negSucc 59598141028030, Int.ofNat 12500326590496, Int.ofNat 14565203772109,
    Int.negSucc 20382985628600, Int.ofNat 13932804302854, Int.negSucc 5516570716319, Int.ofNat 512185041171, Int.ofNat 897225849213, Int.negSucc 639856036492, Int.ofNat 198772511845, Int.negSucc 12932255361,
    Int.negSucc 9966705176, Int.ofNat 536344043, Int.ofNat 1807858781, Int.negSucc 427314454, Int.negSucc 198087514, Int.ofNat 139373014, Int.ofNat 6881839, Int.negSucc 42421741,
    Int.ofNat 20658076, Int.ofNat 5083896, Int.negSucc 6525088, Int.negSucc 5037182, Int.negSucc 4833237, Int.negSucc 3359656, Int.negSucc 9855602, Int.negSucc 6229374,
    Int.ofNat 3046340, Int.ofNat 2326185, Int.ofNat 5216396, Int.ofNat 11226634, Int.ofNat 4226120, Int.negSucc 5291488, Int.negSucc 2868392, Int.ofNat 1622780,
    Int.negSucc 1192543, Int.negSucc 4459179, Int.negSucc 2174852, Int.ofNat 1686086, Int.ofNat 2486318, Int.ofNat 944885, Int.negSucc 332516, Int.negSucc 452495,
    Int.negSucc 105125, Int.ofNat 45999, Int.negSucc 796, Int.negSucc 47353, Int.negSucc 29636, Int.ofNat 6328, Int.ofNat 17533, Int.ofNat 10425,
    Int.ofNat 1497, Int.negSucc 2425, Int.negSucc 2163, Int.negSucc 1093, Int.negSucc 344, Int.negSucc 40, Int.ofNat 15, Int.ofNat 18,
    Int.ofNat 6, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 42992998609752, Int.ofNat 74564614354143, Int.negSucc 43689355496831, Int.ofNat 3265797129588, Int.ofNat 32611497754215, Int.negSucc 51602654871261, Int.ofNat 49829177461767, Int.negSucc 33686629999931,
    Int.ofNat 14681812317729, Int.negSucc 1661597269099, Int.negSucc 3245410343060, Int.ofNat 2966257222117, Int.negSucc 1294880564818, Int.ofNat 224653185176, Int.ofNat 65692915938, Int.negSucc 37409213879,
    Int.negSucc 4795857250, Int.ofNat 8004776422, Int.negSucc 1259760549, Int.negSucc 951488571, Int.ofNat 483218787, Int.ofNat 26115172, Int.negSucc 121287786, Int.ofNat 44310187,
    Int.ofNat 34181241, Int.negSucc 33514353, Int.negSucc 511267, Int.ofNat 6109660, Int.negSucc 11080569, Int.negSucc 6550846, Int.negSucc 6161046, Int.negSucc 4509649,
    Int.ofNat 2193515, Int.ofNat 3599339, Int.ofNat 7249737, Int.ofNat 10029158, Int.ofNat 1806649, Int.negSucc 5509378, Int.negSucc 1996613, Int.ofNat 1535832,
    Int.negSucc 1864632, Int.negSucc 4430257, Int.negSucc 1477613, Int.ofNat 2127957, Int.ofNat 2396921, Int.ofNat 642119, Int.negSucc 480418, Int.negSucc 401808,
    Int.negSucc 61248, Int.ofNat 49368, Int.negSucc 4862, Int.negSucc 53105, Int.negSucc 22769, Int.ofNat 10248, Int.ofNat 16955, Int.ofNat 9780,
    Int.negSucc 75, Int.negSucc 2475, Int.negSucc 2042, Int.negSucc 1006, Int.negSucc 211, Int.negSucc 47, Int.ofNat 33, Int.ofNat 11,
    Int.ofNat 7, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 57248204542311, Int.ofNat 118084735054507, Int.negSucc 122684937551040, Int.ofNat 115693486389459, Int.negSucc 90135575099102, Int.ofNat 51668495474811, Int.negSucc 14571630108838, Int.negSucc 8814943176046,
    Int.ofNat 15625174425955, Int.negSucc 11670733349131, Int.ofNat 5071958356592, Int.negSucc 752540327004, Int.negSucc 618441933890, Int.ofNat 477678486186, Int.negSucc 122366920083, Int.negSucc 17306159830,
    Int.ofNat 16448522988, Int.ofNat 1631505688, Int.negSucc 4128711078, Int.ofNat 1175207529, Int.ofNat 219390135, Int.negSucc 271430835, Int.ofNat 96394597, Int.ofNat 31946522,
    Int.negSucc 46284369, Int.ofNat 285207, Int.ofNat 19028184, Int.negSucc 15930569, Int.negSucc 10855283, Int.ofNat 1985551, Int.negSucc 9973006, Int.negSucc 5056327,
    Int.ofNat 6640004, Int.ofNat 4336397, Int.ofNat 6285701, Int.ofNat 9608099, Int.ofNat 356368, Int.negSucc 6405047, Int.negSucc 1163306, Int.ofNat 1730364,
    Int.negSucc 2650445, Int.negSucc 4387010, Int.negSucc 620008, Int.ofNat 2605576, Int.ofNat 2132562, Int.ofNat 290466, Int.negSucc 539345, Int.negSucc 365697,
    Int.negSucc 15055, Int.ofNat 61324, Int.negSucc 24307, Int.negSucc 49403, Int.negSucc 17485, Int.ofNat 13205, Int.ofNat 18071, Int.ofNat 6876,
    Int.negSucc 520, Int.negSucc 2749, Int.negSucc 1966, Int.negSucc 735, Int.negSucc 210, Int.ofNat 9, Int.ofNat 21, Int.ofNat 14,
    Int.ofNat 5, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 36583459648155, Int.negSucc 66984461398868, Int.ofNat 48573233610769, Int.negSucc 20410001140007, Int.negSucc 9895267796400, Int.ofNat 31617027333389, Int.negSucc 37604746280740, Int.ofNat 29320837365884,
    Int.negSucc 15103066322010, Int.ofNat 3534385832276, Int.ofNat 1779463457085, Int.negSucc 2278679470261, Int.ofNat 1093683035697, Int.negSucc 204022985213, Int.negSucc 46040597364, Int.ofNat 17280931160,
    Int.ofNat 16245569228, Int.negSucc 11016054657, Int.ofNat 531851184, Int.ofNat 1852447126, Int.negSucc 785170360, Int.ofNat 74131393, Int.ofNat 109829348, Int.negSucc 92564602,
    Int.ofNat 14559152, Int.ofNat 21947386, Int.negSucc 12614547, Int.negSucc 14275427, Int.ofNat 434060, Int.negSucc 4493835, Int.negSucc 11339628, Int.ofNat 1538946,
    Int.ofNat 6747323, Int.ofNat 3023476, Int.ofNat 8287199, Int.ofNat 8506944, Int.negSucc 2832555, Int.negSucc 6171840, Int.ofNat 352287, Int.ofNat 1187991,
    Int.negSucc 3572693, Int.negSucc 3888311, Int.ofNat 361499, Int.ofNat 2850769, Int.ofNat 1780423, Int.negSucc 17123, Int.negSucc 601888, Int.negSucc 298666,
    Int.ofNat 37496, Int.ofNat 54791, Int.negSucc 37337, Int.negSucc 46868, Int.negSucc 10883, Int.ofNat 17066, Int.ofNat 16831, Int.ofNat 4951,
    Int.negSucc 1318, Int.negSucc 2942, Int.negSucc 1691, Int.negSucc 587, Int.negSucc 149, Int.ofNat 34, Int.ofNat 16, Int.ofNat 15,
    Int.ofNat 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 32629286335023, Int.negSucc 68811660281295, Int.ofNat 75421626450296, Int.negSucc 76257312948300, Int.ofNat 64943701908188, Int.negSucc 42818293252163, Int.ofNat 18044374430624, Int.ofNat 334845140616,
    Int.negSucc 8226660420621, Int.ofNat 7756435841801, Int.negSucc 4017495064016, Int.ofNat 973983498952, Int.ofNat 215268631312, Int.negSucc 248477492616, Int.ofNat 43761101930, Int.ofNat 30956994804,
    Int.negSucc 12785226003, Int.negSucc 5619642495, Int.ofNat 5109501376, Int.negSucc 661697001, Int.negSucc 578680365, Int.ofNat 333723335, Int.negSucc 131038932, Int.ofNat 18550238,
    Int.ofNat 50749569, Int.negSucc 40161372, Int.negSucc 4568785, Int.ofNat 2223663, Int.negSucc 8226387, Int.negSucc 7398993, Int.negSucc 4865577, Int.ofNat 3188997,
    Int.ofNat 5259529, Int.ofNat 4814725, Int.ofNat 9262314, Int.ofNat 5461694, Int.negSucc 4986342, Int.negSucc 4991733, Int.ofNat 1254251, Int.ofNat 319570,
    Int.negSucc 4157061, Int.negSucc 3148353, Int.ofNat 1307839, Int.ofNat 2928513, Int.ofNat 1368976, Int.negSucc 316083, Int.negSucc 644385, Int.negSucc 184126,
    Int.ofNat 75077, Int.ofNat 31988, Int.negSucc 40163, Int.negSucc 47106, Int.negSucc 1878, Int.ofNat 20362, Int.ofNat 13847, Int.ofNat 4075,
    Int.negSucc 2755, Int.negSucc 2706, Int.negSucc 1394, Int.negSucc 532, Int.negSucc 14, Int.ofNat 5, Int.ofNat 32, Int.ofNat 7,
    Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 30991878482434, Int.ofNat 59414194837103, Int.negSucc 50085661986990, Int.ofNat 32100806548515, Int.negSucc 8373205569922, Int.negSucc 12871625792170, Int.ofNat 23616441822751, Int.negSucc 22086651814648,
    Int.ofNat 13349539476393, Int.negSucc 4513428519387, Int.negSucc 350302054077, Int.ofNat 1399094892731, Int.negSucc 787399480784, Int.ofNat 175841623856, Int.ofNat 12768224044, Int.ofNat 2683888853,
    Int.negSucc 19142964413, Int.ofNat 7772785838, Int.ofNat 1968675986, Int.negSucc 2150341529, Int.ofNat 235311903, Int.ofNat 218940844, Int.negSucc 83871721, Int.ofNat 57616773,
    Int.negSucc 38658725, Int.negSucc 16216666, Int.ofNat 18612113, Int.negSucc 15766994, Int.negSucc 7342123, Int.negSucc 1860173, Int.negSucc 5781267, Int.ofNat 4885316,
    Int.ofNat 7214077, Int.ofNat 5078837, Int.ofNat 8423608, Int.ofNat 2954095, Int.negSucc 6445088, Int.negSucc 3845842, Int.ofNat 2055603, Int.negSucc 654399,
    Int.negSucc 4639453, Int.negSucc 2133623, Int.ofNat 2217651, Int.ofNat 2846633, Int.ofNat 833671, Int.negSucc 598691, Int.negSucc 566869, Int.negSucc 89768,
    Int.ofNat 90277, Int.ofNat 22606, Int.negSucc 54903, Int.negSucc 38895, Int.ofNat 6861, Int.ofNat 20656, Int.ofNat 12647, Int.ofNat 1381,
    Int.negSucc 3144, Int.negSucc 2491, Int.negSucc 1230, Int.negSucc 304, Int.negSucc 9, Int.ofNat 27, Int.ofNat 24, Int.ofNat 6,
    Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 13486144318907, Int.ofNat 29801447896925, Int.negSucc 36354325656869, Int.ofNat 41819355028163, Int.negSucc 41247079576056, Int.ofNat 32813603201543, Int.negSucc 19301424544476, Int.ofNat 6270975752765,
    Int.ofNat 1788758016224, Int.negSucc 4075167730073, Int.ofNat 2899849572178, Int.negSucc 1109787696553, Int.ofNat 139673513147, Int.ofNat 52930994221, Int.ofNat 5829515226, Int.negSucc 27294594196,
    Int.ofNat 5421367341, Int.ofNat 6682970846, Int.negSucc 3054290587, Int.negSucc 915075084, Int.ofNat 789646055, Int.ofNat 55878032, Int.negSucc 102684468, Int.negSucc 8743424,
    Int.negSucc 24476895, Int.ofNat 25520455, Int.negSucc 1510841, Int.negSucc 24506138, Int.ofNat 1633371, Int.negSucc 2204554, Int.negSucc 4644546, Int.ofNat 7898454,
    Int.ofNat 7363232, Int.ofNat 5319689, Int.ofNat 7099127, Int.negSucc 151933, Int.negSucc 6962863, Int.negSucc 2105312, Int.ofNat 2236333, Int.negSucc 1920788,
    Int.negSucc 4629978, Int.negSucc 853029, Int.ofNat 2940124, Int.ofNat 2518387, Int.ofNat 240322, Int.negSucc 764085, Int.negSucc 444146, Int.negSucc 13753,
    Int.ofNat 106083, Int.ofNat 1698, Int.negSucc 67395, Int.negSucc 24465, Int.ofNat 12617, Int.ofNat 20913, Int.ofNat 10502, Int.negSucc 1343,
    Int.negSucc 2953, Int.negSucc 2425, Int.negSucc 939, Int.negSucc 119, Int.negSucc 29, Int.ofNat 60, Int.ofNat 7, Int.ofNat 9,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc4_p2 : List (List Int) := [
  [
    Int.ofNat 24127285306052, Int.negSucc 47788742418748, Int.ofNat 44348465288296, Int.negSucc 34458045367943, Int.ofNat 18166527793784, Int.negSucc 708738238800, Int.negSucc 11084871071467, Int.ofNat 13984470046330,
    Int.negSucc 10167636565484, Int.ofNat 4527293919751, Int.negSucc 709655792064, Int.negSucc 570428381342, Int.ofNat 455003962771, Int.negSucc 126550366090, Int.ofNat 5079225331, Int.negSucc 8454955343,
    Int.ofNat 13351209280, Int.negSucc 2822206654, Int.negSucc 2660416892, Int.ofNat 827275372, Int.ofNat 776189421, Int.negSucc 314149699, Int.negSucc 186241589, Int.ofNat 91196273,
    Int.ofNat 26002179, Int.negSucc 9617946, Int.negSucc 25864971, Int.negSucc 6356025, Int.ofNat 7901096, Int.negSucc 9412184, Int.negSucc 289294, Int.ofNat 12653654,
    Int.ofNat 4926199, Int.ofNat 4140652, Int.ofNat 6817170, Int.negSucc 2873110, Int.negSucc 7686755, Int.negSucc 23175, Int.ofNat 2267602, Int.negSucc 3392575,
    Int.negSucc 4247470, Int.ofNat 690824, Int.ofNat 3418298, Int.ofNat 1847205, Int.negSucc 273146, Int.negSucc 794178, Int.negSucc 342376, Int.ofNat 89881,
    Int.ofNat 98959, Int.negSucc 37287, Int.negSucc 58028, Int.negSucc 16960, Int.ofNat 19817, Int.ofNat 20831, Int.ofNat 5495, Int.negSucc 1658,
    Int.negSucc 3623, Int.negSucc 1977, Int.negSucc 551, Int.negSucc 141, Int.ofNat 69, Int.ofNat 22, Int.ofNat 16, Int.ofNat 3,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1014775923028, Int.negSucc 3849701398626, Int.ofNat 9006161479647, Int.negSucc 15999562310755, Int.ofNat 21658573424917, Int.negSucc 22593621200239, Int.ofNat 17844483583361, Int.negSucc 9904901577551,
    Int.ofNat 2779755594840, Int.ofNat 1022319363085, Int.negSucc 1705449284565, Int.ofNat 994526263110, Int.negSucc 311334582209, Int.ofNat 54418762962, Int.negSucc 24717409593, Int.ofNat 19567864813,
    Int.negSucc 2921237259, Int.negSucc 3463210557, Int.ofNat 272713762, Int.ofNat 1254745269, Int.ofNat 107303255, Int.negSucc 698028134, Int.ofNat 121739961, Int.ofNat 208561748,
    Int.negSucc 86040934, Int.negSucc 41280422, Int.ofNat 7264476, Int.ofNat 6575232, Int.negSucc 6038537, Int.negSucc 8838940, Int.ofNat 10566060, Int.ofNat 10099575,
    Int.ofNat 1449033, Int.ofNat 6978390, Int.ofNat 4388210, Int.negSucc 7309239, Int.negSucc 5755393, Int.ofNat 2508073, Int.ofNat 696617, Int.negSucc 4691018,
    Int.negSucc 2890051, Int.ofNat 2162176, Int.ofNat 3326693, Int.ofNat 1106267, Int.negSucc 675797, Int.negSucc 778008, Int.negSucc 163860, Int.ofNat 155620,
    Int.ofNat 59215, Int.negSucc 56208, Int.negSucc 52939, Int.negSucc 4381, Int.ofNat 25569, Int.ofNat 16791, Int.ofNat 2823, Int.negSucc 2965,
    Int.negSucc 3636, Int.negSucc 1349, Int.negSucc 421, Int.negSucc 32, Int.ofNat 81, Int.ofNat 8, Int.ofNat 19, Int.negSucc 0,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 16645231588161, Int.ofNat 33811947491020, Int.negSucc 33724040357214, Int.ofNat 29790097088795, Int.negSucc 20666173451505, Int.ofNat 8743877992546, Int.ofNat 1403852062822, Int.negSucc 6436557527503,
    Int.ofNat 6358975410415, Int.negSucc 3732555098547, Int.ofNat 1247511826154, Int.negSucc 46779529092, Int.negSucc 162763983141, Int.ofNat 61339947632, Int.negSucc 2392344226, Int.ofNat 3300975991,
    Int.negSucc 6057753069, Int.ofNat 896642896, Int.ofNat 715545219, Int.ofNat 1001950659, Int.negSucc 983346899, Int.negSucc 355358145, Int.ofNat 661837039, Int.negSucc 100856253,
    Int.negSucc 211416915, Int.ofNat 86451912, Int.ofNat 20843176, Int.negSucc 31266944, Int.negSucc 1796193, Int.ofNat 7227723, Int.ofNat 7476247, Int.ofNat 5403999,
    Int.ofNat 5791055, Int.ofNat 5864592, Int.negSucc 1873491, Int.negSucc 7328659, Int.negSucc 2290807, Int.ofNat 2440971, Int.negSucc 1171136, Int.negSucc 4676893,
    Int.negSucc 1290007, Int.ofNat 3159758, Int.ofNat 2953320, Int.ofNat 328849, Int.negSucc 1017351, Int.negSucc 621781, Int.ofNat 42732, Int.ofNat 148724,
    Int.ofNat 19357, Int.negSucc 63854, Int.negSucc 49165, Int.ofNat 13499, Int.ofNat 25719, Int.ofNat 12421, Int.ofNat 915, Int.negSucc 4891,
    Int.negSucc 2504, Int.negSucc 1139, Int.negSucc 264, Int.ofNat 122, Int.negSucc 0, Int.ofNat 44, Int.negSucc 1, Int.ofNat 4,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 6133819970974, Int.negSucc 11428905243073, Int.ofNat 8133724777904, Int.negSucc 1542541978484, Int.negSucc 6810631814229, Int.ofNat 13117060293481, Int.negSucc 14274236163329, Int.ofNat 10530620360351,
    Int.negSucc 5003506442049, Int.ofNat 865443644813, Int.ofNat 795063489364, Int.negSucc 795498731458, Int.ofNat 361318186601, Int.negSucc 100823944452, Int.ofNat 29708580150, Int.negSucc 14946319448,
    Int.ofNat 4403584878, Int.negSucc 234845002, Int.ofNat 841141802, Int.negSucc 114462179, Int.negSucc 1301917452, Int.ofNat 898563839, Int.ofNat 297749485, Int.negSucc 571387256,
    Int.ofNat 103119163, Int.ofNat 150525846, Int.negSucc 97873546, Int.negSucc 10112955, Int.ofNat 26992167, Int.negSucc 5696700, Int.ofNat 7290164, Int.ofNat 11275812,
    Int.ofNat 1753812, Int.ofNat 1567894, Int.negSucc 2157575, Int.negSucc 6945915, Int.negSucc 1219549, Int.ofNat 2862627, Int.negSucc 2490463, Int.negSucc 4701789,
    Int.ofNat 583738, Int.ofNat 4009974, Int.ofNat 2112961, Int.negSucc 560973, Int.negSucc 1064904, Int.negSucc 334666, Int.ofNat 134982, Int.ofNat 134899,
    Int.negSucc 14067, Int.negSucc 81418, Int.negSucc 26580, Int.ofNat 23523, Int.ofNat 24069, Int.ofNat 8775, Int.negSucc 2958, Int.negSucc 4239,
    Int.negSucc 2196, Int.negSucc 791, Int.ofNat 19, Int.ofNat 47, Int.ofNat 40, Int.ofNat 21, Int.ofNat 0, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 8712836518671, Int.negSucc 18160289286614, Int.ofNat 19603067209448, Int.negSucc 19928158289548, Int.ofNat 17473386886975, Int.negSucc 12088329866502, Int.ofNat 5507761516289, Int.negSucc 217513653396,
    Int.negSucc 2297446908668, Int.ofNat 2353385675390, Int.negSucc 1347998864994, Int.ofNat 472501229560, Int.negSucc 91320560899, Int.ofNat 15445757202, Int.negSucc 11704861473, Int.ofNat 3921600208,
    Int.ofNat 1350192407, Int.negSucc 1157022312, Int.ofNat 1349418381, Int.negSucc 1775613832, Int.ofNat 373453973, Int.ofNat 1104052378, Int.negSucc 854465531, Int.negSucc 155472667,
    Int.ofNat 432288268, Int.negSucc 129764251, Int.negSucc 104382288, Int.ofNat 80124952, Int.negSucc 3617131, Int.negSucc 12046143, Int.ofNat 22639052, Int.ofNat 2872088,
    Int.negSucc 2585321, Int.ofNat 3968954, Int.negSucc 5283865, Int.negSucc 7254942, Int.ofNat 2341652, Int.ofNat 2114348, Int.negSucc 4851245, Int.negSucc 3291224,
    Int.ofNat 2864157, Int.ofNat 3878291, Int.ofNat 866836, Int.negSucc 1114250, Int.negSucc 867609, Int.negSucc 98331, Int.ofNat 189379, Int.ofNat 113619,
    Int.negSucc 66092, Int.negSucc 79853, Int.ofNat 1594, Int.ofNat 26474, Int.ofNat 21674, Int.ofNat 3620, Int.negSucc 5311, Int.negSucc 3167,
    Int.negSucc 2095, Int.negSucc 204, Int.ofNat 80, Int.ofNat 1, Int.ofNat 83, Int.negSucc 15, Int.ofNat 13, Int.negSucc 3,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 7972717966750, Int.ofNat 15799341565979, Int.negSucc 14395512202091, Int.ofNat 10144819440015, Int.negSucc 3219974121983, Int.negSucc 3791323768270, Int.ofNat 7803599491917, Int.negSucc 7711864163353,
    Int.ofNat 4964987055954, Int.negSucc 1974024201747, Int.ofNat 218374144001, Int.ofNat 279661677855, Int.negSucc 200466005302, Int.ofNat 68247273095, Int.negSucc 19263344863, Int.ofNat 9883228139,
    Int.negSucc 4945290519, Int.ofNat 1891576378, Int.negSucc 690674998, Int.negSucc 885612197, Int.ofNat 1696454905, Int.negSucc 610144274, Int.negSucc 705457202, Int.ofNat 664109782,
    Int.ofNat 15928098, Int.negSucc 288085628, Int.ofNat 105091305, Int.ofNat 53370170, Int.negSucc 47506499, Int.ofNat 20017508, Int.ofNat 16362903, Int.negSucc 8133621,
    Int.ofNat 4357675, Int.ofNat 802836, Int.negSucc 9979720, Int.negSucc 2530910, Int.ofNat 4566827, Int.negSucc 1328138, Int.negSucc 5482611, Int.negSucc 519970,
    Int.ofNat 4169977, Int.ofNat 2918236, Int.negSucc 283134, Int.negSucc 1289043, Int.negSucc 606259, Int.ofNat 98757, Int.ofNat 254630, Int.ofNat 17836,
    Int.negSucc 101599, Int.negSucc 43610, Int.ofNat 10155, Int.ofNat 33223, Int.ofNat 15307, Int.negSucc 2535, Int.negSucc 4164, Int.negSucc 3851,
    Int.negSucc 862, Int.negSucc 7, Int.negSucc 23, Int.ofNat 136, Int.negSucc 11, Int.ofNat 16, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2726551296469, Int.ofNat 6020112574630, Int.negSucc 7634342134520, Int.ofNat 9752746913064, Int.negSucc 11136498065684, Int.ofNat 10497079291793, Int.negSucc 7642399936659, Int.ofNat 3819189349013,
    Int.negSucc 740366335292, Int.negSucc 710139479389, Int.ofNat 836955398720, Int.negSucc 465573483497, Int.ofNat 164313727711, Int.negSucc 46329920659, Int.ofNat 17580909316, Int.negSucc 6847066974,
    Int.ofNat 539245629, Int.ofNat 1471717667, Int.negSucc 1971361151, Int.ofNat 1488609903, Int.ofNat 166423974, Int.negSucc 1242799928, Int.ofNat 619336241, Int.ofNat 351524673,
    Int.negSucc 458365873, Int.ofNat 24524544, Int.ofNat 166504795, Int.negSucc 61983404, Int.negSucc 18879866, Int.ofNat 36764309, Int.negSucc 1847282, Int.negSucc 3633184,
    Int.ofNat 4722368, Int.negSucc 6529291, Int.negSucc 7440048, Int.ofNat 2215369, Int.ofNat 2787406, Int.negSucc 3906114, Int.negSucc 4130100, Int.ofNat 1996161,
    Int.ofNat 4512226, Int.ofNat 1557971, Int.negSucc 1182646, Int.negSucc 1236624, Int.negSucc 240555, Int.ofNat 305149, Int.ofNat 172317, Int.negSucc 67588,
    Int.negSucc 86219, Int.negSucc 26095, Int.ofNat 26840, Int.ofNat 32372, Int.ofNat 5676, Int.negSucc 4022, Int.negSucc 5048, Int.negSucc 2750,
    Int.negSucc 73, Int.negSucc 141, Int.ofNat 146, Int.ofNat 68, Int.negSucc 18, Int.ofNat 24, Int.negSucc 9, Int.ofNat 3,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 7464236351898, Int.negSucc 15174059711765, Int.ofNat 14959600010877, Int.negSucc 12527719745339, Int.ofNat 7417418277983, Int.negSucc 1321956996579, Int.negSucc 3171590518403, Int.ofNat 4623150733337,
    Int.negSucc 3589098880648, Int.ofNat 1738951033528, Int.negSucc 400431077889, Int.negSucc 107635160665, Int.ofNat 130686552754, Int.negSucc 51102709894, Int.ofNat 13188355793, Int.negSucc 6544531504,
    Int.ofNat 4434277207, Int.negSucc 2011012887, Int.ofNat 249688915, Int.ofNat 1105146933, Int.negSucc 1369405225, Int.ofNat 230842832, Int.ofNat 706430620, Int.negSucc 476562480,
    Int.negSucc 156450982, Int.ofNat 263056422, Int.negSucc 14561745, Int.negSucc 82822892, Int.ofNat 38283790, Int.ofNat 24626866, Int.negSucc 11332369, Int.negSucc 896264,
    Int.negSucc 215771, Int.negSucc 7506076, Int.negSucc 2688898, Int.ofNat 3481607, Int.ofNat 40865, Int.negSucc 4998759, Int.negSucc 1811385, Int.ofNat 4128384,
    Int.ofNat 3851867, Int.negSucc 73018, Int.negSucc 1710141, Int.negSucc 855860, Int.ofNat 193016, Int.ofNat 320776, Int.ofNat 30229, Int.negSucc 80231,
    Int.negSucc 77310, Int.negSucc 5770, Int.ofNat 45239, Int.ofNat 19466, Int.ofNat 762, Int.negSucc 5833, Int.negSucc 5277, Int.negSucc 535,
    Int.negSucc 500, Int.ofNat 206, Int.ofNat 152, Int.negSucc 52, Int.ofNat 57, Int.negSucc 21, Int.ofNat 8, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
]
]

private def st_LHB_ccc4_p3 : List (List Int) := [
  [
    Int.negSucc 2019943683192, Int.ofNat 3805126829936, Int.negSucc 2487287127001, Int.negSucc 702162509303, Int.ofNat 5013198598426, Int.negSucc 8179077519862, Int.ofNat 8361826633558, Int.negSucc 5810107486210,
    Int.ofNat 2456317270697, Int.negSucc 123467941689, Int.negSucc 693244981408, Int.ofNat 580745229182, Int.negSucc 269608779478, Int.ofNat 86420348573, Int.negSucc 25445372186, Int.ofNat 8762944673,
    Int.negSucc 1734432029, Int.negSucc 1249148400, Int.ofNat 1789910458, Int.negSucc 1051370720, Int.negSucc 337219880, Int.ofNat 959905917, Int.negSucc 357613252, Int.negSucc 360213446,
    Int.ofNat 300630474, Int.ofNat 77309695, Int.negSucc 134498558, Int.ofNat 6122881, Int.ofNat 61101579, Int.negSucc 5611588, Int.negSucc 17957136, Int.ofNat 3339804,
    Int.negSucc 771166, Int.negSucc 6909658, Int.negSucc 36416, Int.ofNat 3240644, Int.negSucc 2486686, Int.negSucc 4719720, Int.ofNat 1319728, Int.ofNat 5217665,
    Int.ofNat 2092467, Int.negSucc 1538547, Int.negSucc 1606069, Int.negSucc 201629, Int.ofNat 380486, Int.ofNat 195860, Int.negSucc 22628, Int.negSucc 109625,
    Int.negSucc 58962, Int.ofNat 33964, Int.ofNat 39203, Int.ofNat 10486, Int.negSucc 4271, Int.negSucc 7178, Int.negSucc 2595, Int.negSucc 661,
    Int.ofNat 34, Int.ofNat 262, Int.negSucc 18, Int.ofNat 40, Int.ofNat 3, Int.negSucc 4, Int.ofNat 3, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 4325644183548, Int.ofNat 8974020184087, Int.negSucc 9628324435336, Int.ofNat 9797958289675, Int.negSucc 8626693441293, Int.ofNat 5922174430507, Int.negSucc 2507215256610, Int.negSucc 283478614797,
    Int.ofNat 1589621346430, Int.negSucc 1545926534786, Int.ofNat 915397810036, Int.negSucc 362255075236, Int.ofNat 96094019318, Int.negSucc 19755586351, Int.ofNat 4622899594, Int.ofNat 689152707,
    Int.negSucc 2485953210, Int.ofNat 1661489262, Int.negSucc 265843605, Int.negSucc 854555749, Int.ofNat 984213252, Int.negSucc 153771206, Int.negSucc 510627575, Int.ofNat 298998355,
    Int.ofNat 144949602, Int.negSucc 147346046, Int.negSucc 32332389, Int.ofNat 74158459, Int.ofNat 19327305, Int.negSucc 32336467, Int.negSucc 5973406, Int.ofNat 9857617,
    Int.negSucc 4967351, Int.negSucc 6648063, Int.ofNat 2511411, Int.ofNat 2115104, Int.negSucc 4324550, Int.negSucc 2883522, Int.ofNat 4211982, Int.ofNat 4749984,
    Int.negSucc 198784, Int.negSucc 2284726, Int.negSucc 924398, Int.ofNat 315475, Int.ofNat 355196, Int.ofNat 85169, Int.negSucc 79884, Int.negSucc 127002,
    Int.negSucc 4557, Int.ofNat 54655, Int.ofNat 21896, Int.ofNat 5138, Int.negSucc 8817, Int.negSucc 6025, Int.negSucc 555, Int.negSucc 909,
    Int.ofNat 672, Int.negSucc 9, Int.negSucc 23, Int.ofNat 91, Int.negSucc 55, Int.ofNat 27, Int.negSucc 10, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3762005219516, Int.negSucc 7570340979022, Int.ofNat 7069091033478, Int.negSucc 4927369205019, Int.ofNat 1123730696246, Int.ofNat 2836466962477, Int.negSucc 5080876176936, Int.ofNat 4909229409966,
    Int.negSucc 3170433759062, Int.ofNat 1304104580911, Int.negSucc 193574089742, Int.negSucc 147863094696, Int.ofNat 123950641009, Int.negSucc 49466669622, Int.ofNat 15543722905, Int.negSucc 5882447649,
    Int.ofNat 1624438189, Int.ofNat 658006078, Int.negSucc 1244010751, Int.ofNat 747054534, Int.ofNat 176773317, Int.negSucc 648402779, Int.ofNat 279300446, Int.ofNat 201578561,
    Int.negSucc 163911204, Int.negSucc 39186963, Int.ofNat 59140776, Int.ofNat 42853189, Int.negSucc 25157572, Int.negSucc 30451988, Int.ofNat 16361133, Int.ofNat 8003394,
    Int.negSucc 15299399, Int.negSucc 3280374, Int.ofNat 8118511, Int.negSucc 1087945, Int.negSucc 7038053, Int.ofNat 1224473, Int.ofNat 6760790, Int.ofNat 2117883,
    Int.negSucc 2426485, Int.negSucc 1828466, Int.ofNat 6832, Int.ofNat 442223, Int.ofNat 249505, Int.ofNat 4437, Int.negSucc 176659, Int.negSucc 60447,
    Int.ofNat 46491, Int.ofNat 34270, Int.ofNat 21727, Int.negSucc 7180, Int.negSucc 9790, Int.negSucc 1606, Int.negSucc 1953, Int.ofNat 930,
    Int.ofNat 99, Int.negSucc 104, Int.ofNat 181, Int.negSucc 88, Int.ofNat 34, Int.negSucc 8, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1190944336452, Int.negSucc 2581297235419, Int.ofNat 3319778345486, Int.negSucc 4632780463393, Int.ofNat 5910863581319, Int.negSucc 6152140104570, Int.ofNat 4887295038740, Int.negSucc 2696646048820,
    Int.ofNat 702960058560, Int.ofNat 363033833115, Int.negSucc 553636954214, Int.ofNat 350380733267, Int.negSucc 142245391740, Int.ofNat 42341456138, Int.negSucc 11198610484, Int.ofNat 2111273570,
    Int.ofNat 921611394, Int.negSucc 1129244591, Int.ofNat 266015591, Int.ofNat 523453906, Int.negSucc 696223637, Int.ofNat 192262724, Int.ofNat 297114905, Int.negSucc 226352811,
    Int.negSucc 15242111, Int.ofNat 60106569, Int.ofNat 24502525, Int.ofNat 7395891, Int.negSucc 50285538, Int.ofNat 3121575, Int.ofNat 32091278, Int.negSucc 19284072,
    Int.negSucc 16516660, Int.ofNat 14456351, Int.ofNat 4611859, Int.negSucc 10791466, Int.negSucc 2244739, Int.ofNat 7554117, Int.ofNat 4325762, Int.negSucc 1614984,
    Int.negSucc 2492524, Int.negSucc 669399, Int.ofNat 375912, Int.ofNat 439134, Int.ofNat 153472, Int.negSucc 179641, Int.negSucc 136350, Int.ofNat 22580,
    Int.ofNat 37493, Int.ofNat 37282, Int.ofNat 6210, Int.negSucc 14621, Int.negSucc 4057, Int.negSucc 2718, Int.ofNat 261, Int.ofNat 807,
    Int.negSucc 431, Int.ofNat 326, Int.negSucc 68, Int.negSucc 22, Int.ofNat 37, Int.negSucc 23, Int.ofNat 10, Int.negSucc 3,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3361605845636, Int.ofNat 6878988506480, Int.negSucc 6916123604523, Int.ofNat 6000361393984, Int.negSucc 3808957028598, Int.ofNat 993190261345, Int.ofNat 1270794072609, Int.negSucc 2194263587965,
    Int.ofNat 1882241712685, Int.negSucc 1049307717884, Int.ofNat 358394988552, Int.negSucc 36307550348, Int.negSucc 31604889942, Int.ofNat 18770355173, Int.negSucc 6592747156, Int.ofNat 2997648478,
    Int.negSucc 1130987504, Int.negSucc 310966560, Int.ofNat 772790746, Int.negSucc 509743006, Int.negSucc 66652562, Int.ofNat 435650761, Int.negSucc 259001205, Int.negSucc 44495324,
    Int.ofNat 119953162, Int.negSucc 29807724, Int.ofNat 30153172, Int.negSucc 36415910, Int.negSucc 32856259, Int.ofNat 54901561, Int.negSucc 9115101, Int.negSucc 38160104,
    Int.ofNat 18581671, Int.ofNat 14319421, Int.negSucc 15208618, Int.negSucc 5438983, Int.ofNat 8189737, Int.ofNat 5080583, Int.negSucc 199427, Int.negSucc 2128579,
    Int.negSucc 1696441, Int.negSucc 104890, Int.ofNat 704753, Int.ofNat 395361, Int.negSucc 181298, Int.negSucc 198265, Int.negSucc 429, Int.ofNat 11959,
    Int.ofNat 49374, Int.ofNat 31423, Int.negSucc 16995, Int.negSucc 7352, Int.negSucc 4809, Int.negSucc 422, Int.ofNat 1622, Int.negSucc 950,
    Int.ofNat 646, Int.negSucc 97, Int.negSucc 89, Int.ofNat 104, Int.negSucc 61, Int.ofNat 26, Int.negSucc 8, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 468827042978, Int.negSucc 864865895479, Int.ofNat 405811111359, Int.ofNat 766971868977, Int.negSucc 2406690455892, Int.ofNat 3657543890090, Int.negSucc 3769175937737, Int.ofNat 2768329501305,
    Int.negSucc 1373266927113, Int.ofNat 325165451200, Int.ofNat 124142471143, Int.negSucc 167142096915, Int.ofNat 87812307737, Int.negSucc 30529343598, Int.ofNat 9204203828, Int.negSucc 2449971129,
    Int.negSucc 222228887, Int.ofNat 716347500, Int.negSucc 194276888, Int.negSucc 340952081, Int.ofNat 492666330, Int.negSucc 175395448, Int.negSucc 167148765, Int.ofNat 219786779,
    Int.negSucc 61660429, Int.negSucc 8470930, Int.ofNat 22455620, Int.negSucc 67245012, Int.ofNat 50205267, Int.ofNat 20521928, Int.negSucc 59517712, Int.ofNat 13039699,
    Int.ofNat 29336899, Int.negSucc 18555426, Int.negSucc 10075165, Int.ofNat 9624569, Int.ofNat 4670428, Int.ofNat 805948, Int.negSucc 424857, Int.negSucc 2687385,
    Int.negSucc 1233274, Int.ofNat 1028550, Int.ofNat 757479, Int.negSucc 203856, Int.negSucc 230114, Int.negSucc 20253, Int.negSucc 29436, Int.ofNat 43765,
    Int.ofNat 61274, Int.negSucc 6425, Int.negSucc 14710, Int.negSucc 7208, Int.negSucc 1077, Int.ofNat 1530, Int.negSucc 743, Int.ofNat 611,
    Int.ofNat 32, Int.negSucc 180, Int.ofNat 138, Int.negSucc 56, Int.ofNat 10, Int.ofNat 3, Int.negSucc 3, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3030363781162, Int.negSucc 6263054558369, Int.ofNat 6455154510233, Int.negSucc 5836475264996, Int.ofNat 4083804245442, Int.negSucc 1745256402261, Int.negSucc 194978355753, Int.ofNat 1093742129259,
    Int.negSucc 1028565201839, Int.ofNat 541437456504, Int.negSucc 127590704116, Int.negSucc 43547635408, Int.ofNat 52441757305, Int.negSucc 21837941196, Int.ofNat 5409623835, Int.negSucc 1934208122,
    Int.ofNat 1032274856, Int.negSucc 6595642, Int.negSucc 482356908, Int.ofNat 382460978, Int.ofNat 33269217, Int.negSucc 313360891, Int.ofNat 256153752, Int.negSucc 2518075,
    Int.negSucc 109790772, Int.ofNat 85363649, Int.negSucc 59761680, Int.ofNat 4456777, Int.ofNat 57059653, Int.negSucc 63781226, Int.negSucc 7305727, Int.ofNat 46549549,
    Int.negSucc 16656992, Int.negSucc 18777225, Int.ofNat 11639773, Int.ofNat 5274674, Int.ofNat 367762, Int.ofNat 1798263, Int.negSucc 2901341, Int.negSucc 2897486,
    Int.ofNat 1134940, Int.ofNat 1310685, Int.negSucc 220299, Int.negSucc 287976, Int.ofNat 2866, Int.negSucc 73421, Int.negSucc 2709, Int.ofNat 99580,
    Int.ofNat 16801, Int.negSucc 25919, Int.negSucc 6848, Int.negSucc 4057, Int.ofNat 964, Int.ofNat 366, Int.negSucc 104, Int.ofNat 623,
    Int.negSucc 468, Int.ofNat 191, Int.ofNat 3, Int.negSucc 61, Int.ofNat 49, Int.negSucc 25, Int.ofNat 9, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2934786772301, Int.ofNat 5977897718737, Int.negSucc 5542933045429, Int.ofNat 3352113673639, Int.ofNat 419034931081, Int.negSucc 3921076910889, Int.ofNat 5266392975694, Int.negSucc 4187876791862,
    Int.ofNat 2005101186494, Int.negSucc 245425608157, Int.negSucc 479728306211, Int.ofNat 463855631808, Int.negSucc 234910014282, Int.ofNat 77963230329, Int.negSucc 19733005431, Int.ofNat 5241580611,
    Int.negSucc 1135685932, Int.negSucc 311562914, Int.ofNat 335367509, Int.ofNat 121926270, Int.negSucc 352976167, Int.ofNat 206920340, Int.ofNat 113261087, Int.negSucc 219282026,
    Int.ofNat 101376455, Int.ofNat 10248706, Int.negSucc 68925104, Int.ofNat 74417020, Int.negSucc 35043985, Int.negSucc 39928946, Int.ofNat 55755519, Int.negSucc 3944353,
    Int.negSucc 31471960, Int.ofNat 11344878, Int.ofNat 9746318, Int.negSucc 1325224, Int.ofNat 2510064, Int.negSucc 1765925, Int.negSucc 4280464, Int.ofNat 572400,
    Int.ofNat 1893432, Int.negSucc 56333, Int.negSucc 373856, Int.ofNat 19206, Int.negSucc 105457, Int.negSucc 63184, Int.ofNat 124221, Int.ofNat 48062,
    Int.negSucc 31370, Int.negSucc 7173, Int.negSucc 6947, Int.negSucc 1975, Int.ofNat 2317, Int.negSucc 351, Int.ofNat 590, Int.negSucc 363,
    Int.ofNat 98, Int.ofNat 77, Int.negSucc 100, Int.ofNat 60, Int.negSucc 23, Int.ofNat 6, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_ccc4_p4 : List (List Int) := [
  [
    Int.ofNat 21681873247, Int.ofNat 32612353890, Int.negSucc 690429056688, Int.ofNat 2434804001577, Int.negSucc 4646314210792, Int.ofNat 5779219418488, Int.negSucc 4866881915414, Int.ofNat 2504428534443,
    Int.negSucc 207836731406, Int.negSucc 964848324211, Int.ofNat 1031545760846, Int.negSucc 621425512728, Int.ofNat 253392188676, Int.negSucc 74233264482, Int.ofNat 17698983025, Int.negSucc 4097473014,
    Int.ofNat 553286123, Int.ofNat 242414476, Int.negSucc 41432923, Int.negSucc 162741280, Int.ofNat 93207166, Int.ofNat 147819875, Int.negSucc 222132477, Int.ofNat 56661958,
    Int.ofNat 93812753, Int.negSucc 122310505, Int.ofNat 56673546, Int.ofNat 18453520, Int.negSucc 71286636, Int.ofNat 49334397, Int.ofNat 19415412, Int.negSucc 45322594,
    Int.ofNat 6642880, Int.ofNat 19644273, Int.negSucc 4080246, Int.negSucc 33982, Int.ofNat 1379693, Int.negSucc 4623276, Int.negSucc 1194186, Int.ofNat 2307084,
    Int.ofNat 597108, Int.negSucc 504369, Int.negSucc 120570, Int.negSucc 43202, Int.negSucc 111607, Int.ofNat 91996, Int.ofNat 102992, Int.negSucc 35436,
    Int.negSucc 7969, Int.negSucc 4092, Int.negSucc 13429, Int.ofNat 7981, Int.negSucc 457, Int.negSucc 874, Int.ofNat 1132, Int.negSucc 834,
    Int.ofNat 454, Int.negSucc 128, Int.negSucc 38, Int.ofNat 70, Int.negSucc 48, Int.ofNat 22, Int.negSucc 8, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1802721827926, Int.negSucc 3745586391864, Int.ofNat 4027611470200, Int.negSucc 4051901908861, Int.ofNat 3348859471934, Int.negSucc 1808497294867, Int.negSucc 55915060845, Int.ofNat 1424666123717,
    Int.negSucc 1823601054972, Int.ofNat 1433058962803, Int.negSucc 792441004847, Int.ofNat 313320393283, Int.negSucc 86857954730, Int.ofNat 16838510702, Int.negSucc 2415725448, Int.negSucc 35498536,
    Int.ofNat 326775195, Int.negSucc 94401300, Int.negSucc 15088640, Int.negSucc 17416138, Int.ofNat 105713626, Int.negSucc 109305155, Int.negSucc 33491252, Int.ofNat 133737716,
    Int.negSucc 105279807, Int.negSucc 198465, Int.ofNat 67702828, Int.negSucc 76256937, Int.ofNat 23269786, Int.ofNat 43583548, Int.negSucc 51582850, Int.negSucc 2732529,
    Int.ofNat 31254802, Int.negSucc 6404515, Int.negSucc 4923995, Int.ofNat 5821206, Int.negSucc 4199708, Int.negSucc 3879545, Int.ofNat 2666174, Int.ofNat 1622454,
    Int.negSucc 698561, Int.negSucc 379259, Int.ofNat 92261, Int.negSucc 146110, Int.ofNat 28615, Int.ofNat 160574, Int.negSucc 43396, Int.ofNat 3220,
    Int.negSucc 659, Int.negSucc 32188, Int.ofNat 17336, Int.negSucc 1739, Int.negSucc 2127, Int.ofNat 3184, Int.negSucc 2587, Int.ofNat 1383,
    Int.negSucc 312, Int.negSucc 193, Int.ofNat 254, Int.negSucc 157, Int.ofNat 66, Int.negSucc 21, Int.ofNat 4, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 761918504485, Int.ofNat 1563049815965, Int.negSucc 1422251578024, Int.ofNat 649635125647, Int.ofNat 787200341360, Int.negSucc 2286237340026, Int.ofNat 3059986700126, Int.negSucc 2792685555788,
    Int.ofNat 1842774511449, Int.negSucc 851741374102, Int.ofNat 230027773369, Int.ofNat 4868657596, Int.negSucc 36309949644, Int.ofNat 18255447023, Int.negSucc 5998528906, Int.ofNat 1784549713,
    Int.negSucc 328625134, Int.negSucc 70874644, Int.ofNat 37465198, Int.ofNat 22202224, Int.negSucc 13274634, Int.negSucc 72145169, Int.ofNat 104921090, Int.negSucc 40107369,
    Int.negSucc 61267458, Int.ofNat 87672369, Int.negSucc 46574732, Int.negSucc 17780883, Int.ofNat 58454770, Int.negSucc 42480386, Int.negSucc 17532704, Int.ofNat 40344589,
    Int.negSucc 4899626, Int.negSucc 11664454, Int.ofNat 9536314, Int.negSucc 2703012, Int.negSucc 6669843, Int.ofNat 2822225, Int.ofNat 2648122, Int.negSucc 836152,
    Int.negSucc 589225, Int.ofNat 153880, Int.negSucc 164909, Int.negSucc 4558, Int.ofNat 189696, Int.negSucc 53054, Int.ofNat 21218, Int.ofNat 9220,
    Int.negSucc 53841, Int.ofNat 21290, Int.ofNat 906, Int.negSucc 3601, Int.ofNat 4607, Int.negSucc 4122, Int.ofNat 2193, Int.negSucc 234,
    Int.negSucc 612, Int.ofNat 568, Int.negSucc 275, Int.ofNat 73, Int.ofNat 1, Int.negSucc 13, Int.ofNat 8, Int.negSucc 3,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 943920496027, Int.ofNat 1963290451408, Int.negSucc 2198887890648, Int.ofNat 2533437167390, Int.negSucc 2733144628753, Int.ofNat 2515635103678, Int.negSucc 1823608716495, Int.ofNat 925302964392,
    Int.negSucc 201735270244, Int.negSucc 148844303680, Int.ofNat 193781104852, Int.negSucc 116444297634, Int.ofNat 45687982307, Int.negSucc 12934264242, Int.ofNat 2910203417, Int.negSucc 364257831,
    Int.negSucc 156769355, Int.ofNat 88542557, Int.negSucc 14857520, Int.ofNat 7702806, Int.negSucc 38393184, Int.ofNat 31855956, Int.ofNat 22107056, Int.negSucc 79492748,
    Int.ofNat 62006403, Int.ofNat 2824568, Int.negSucc 52287069, Int.ofNat 53162905, Int.negSucc 17281468, Int.negSucc 33380555, Int.ofNat 42429098, Int.ofNat 1987519,
    Int.negSucc 19473527, Int.ofNat 11318323, Int.ofNat 166946, Int.negSucc 9242425, Int.ofNat 2694969, Int.ofNat 3522282, Int.negSucc 909424, Int.negSucc 600184,
    Int.ofNat 78064, Int.negSucc 270822, Int.ofNat 79633, Int.ofNat 231414, Int.negSucc 133478, Int.ofNat 48602, Int.ofNat 59617, Int.negSucc 95466,
    Int.ofNat 15443, Int.ofNat 15165, Int.negSucc 8297, Int.ofNat 5747, Int.negSucc 5435, Int.ofNat 2782, Int.ofNat 437, Int.negSucc 1665,
    Int.ofNat 1223, Int.negSucc 451, Int.ofNat 15, Int.ofNat 97, Int.negSucc 76, Int.ofNat 37, Int.negSucc 14, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 785017862017, Int.negSucc 1629415041283, Int.ofNat 1673426929800, Int.negSucc 1432059711702, Int.ofNat 780587236493, Int.ofNat 91164779898, Int.negSucc 794947729267, Int.ofNat 1047357627635,
    Int.negSucc 869187050677, Int.ofNat 508558458143, Int.negSucc 206989217737, Int.ofNat 51599769389, Int.negSucc 2948286984, Int.negSucc 3646770346, Int.ofNat 2319551475, Int.negSucc 1024105407,
    Int.ofNat 180224989, Int.ofNat 109789931, Int.negSucc 66650676, Int.negSucc 9233788, Int.ofNat 5869443, Int.ofNat 33635511, Int.negSucc 56416579, Int.ofNat 15489946,
    Int.ofNat 43767349, Int.negSucc 61463892, Int.ofNat 25087149, Int.ofNat 16841886, Int.negSucc 41805948, Int.ofNat 32384112, Int.ofNat 14406854, Int.negSucc 25957736,
    Int.ofNat 9298610, Int.ofNat 4793284, Int.negSucc 11252440, Int.ofNat 2035395, Int.ofNat 4367675, Int.negSucc 1010848, Int.negSucc 381557, Int.negSucc 78034,
    Int.negSucc 584097, Int.ofNat 341904, Int.ofNat 339135, Int.negSucc 352629, Int.ofNat 94496, Int.ofNat 168657, Int.negSucc 162184, Int.negSucc 5467,
    Int.ofNat 41643, Int.negSucc 10917, Int.ofNat 2025, Int.negSucc 5578, Int.ofNat 4321, Int.ofNat 370, Int.negSucc 2569, Int.ofNat 1916,
    Int.negSucc 635, Int.negSucc 60, Int.ofNat 200, Int.negSucc 133, Int.ofNat 57, Int.negSucc 18, Int.ofNat 4, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1127911865397, Int.negSucc 2316851775969, Int.ofNat 2336399962797, Int.negSucc 2033272314908, Int.ofNat 1371948686378, Int.negSucc 636515301282, Int.ofNat 156224708055, Int.negSucc 25456473372,
    Int.ofNat 96873505836, Int.negSucc 175546568785, Int.ofNat 173585735828, Int.negSucc 113922186968, Int.ofNat 51508169658, Int.negSucc 15256605656, Int.ofNat 2689369953, Int.negSucc 636291561,
    Int.ofNat 508402886, Int.negSucc 192427333, Int.negSucc 57688990, Int.ofNat 74721151, Int.negSucc 685360, Int.negSucc 37221524, Int.negSucc 5015068, Int.ofNat 52768448,
    Int.negSucc 45829654, Int.negSucc 10026457, Int.ofNat 44157660, Int.negSucc 35874988, Int.ofNat 10143331, Int.ofNat 28744641, Int.negSucc 27271082, Int.ofNat 1569084,
    Int.ofNat 11456106, Int.negSucc 12063319, Int.negSucc 182226, Int.ofNat 5904554, Int.negSucc 1082704, Int.negSucc 362897, Int.negSucc 118991, Int.negSucc 1056918,
    Int.ofNat 694818, Int.ofNat 563991, Int.negSucc 692888, Int.ofNat 99652, Int.ofNat 362241, Int.negSucc 227915, Int.negSucc 76102, Int.ofNat 90052,
    Int.negSucc 1666, Int.negSucc 17312, Int.negSucc 356, Int.ofNat 6865, Int.negSucc 1490, Int.negSucc 2437, Int.ofNat 2033, Int.negSucc 469,
    Int.negSucc 290, Int.ofNat 309, Int.negSucc 134, Int.ofNat 22, Int.ofNat 11, Int.negSucc 11, Int.ofNat 5, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2360777146356, Int.ofNat 4849934256027, Int.negSucc 4621245544836, Int.ofNat 3057779122814, Int.negSucc 286456512272, Int.negSucc 2271015539006, Int.ofNat 3214174921645, Int.negSucc 2414703590526,
    Int.ofNat 903815275821, Int.ofNat 216842757473, Int.negSucc 573486192690, Int.ofNat 438193961965, Int.negSucc 205967078645, Int.ofNat 65543013650, Int.negSucc 15685622340, Int.ofNat 4051591467,
    Int.negSucc 1138521497, Int.negSucc 60050511, Int.ofNat 283555773, Int.negSucc 93980441, Int.negSucc 66197250, Int.ofNat 51114577, Int.ofNat 26263790, Int.negSucc 38379726,
    Int.negSucc 20643446, Int.ofNat 53117072, Int.negSucc 21211950, Int.negSucc 14427541, Int.ofNat 38764850, Int.negSucc 21336665, Int.negSucc 11652760, Int.ofNat 19021733,
    Int.negSucc 10129013, Int.negSucc 5429201, Int.ofNat 8848620, Int.negSucc 486786, Int.negSucc 1773645, Int.ofNat 328572, Int.negSucc 1217489, Int.ofNat 769886,
    Int.ofNat 880650, Int.negSucc 1027201, Int.ofNat 21185, Int.ofNat 624091, Int.negSucc 273076, Int.negSucc 202916, Int.ofNat 156537, Int.ofNat 25611,
    Int.negSucc 53990, Int.ofNat 7797, Int.ofNat 13062, Int.negSucc 5990, Int.negSucc 1711, Int.ofNat 2261, Int.negSucc 383, Int.negSucc 519,
    Int.ofNat 422, Int.negSucc 126, Int.negSucc 24, Int.ofNat 49, Int.negSucc 32, Int.ofNat 14, Int.negSucc 5, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1375961658544, Int.negSucc 2803902366410, Int.ofNat 2347151692122, Int.negSucc 502071025411, Int.negSucc 2324946666801, Int.ofNat 4437399388641, Int.negSucc 4474011753805, Int.ofNat 2696193077724,
    Int.negSucc 555330567407, Int.negSucc 721837463068, Int.ofNat 939367193226, Int.negSucc 614316490449, Int.ofNat 265695142917, Int.negSucc 81098572441, Int.ofNat 19527844492, Int.negSucc 4753579757,
    Int.ofNat 887665100, Int.ofNat 270651546, Int.negSucc 263823270, Int.negSucc 19047503, Int.ofNat 122955104, Int.negSucc 47717246, Int.negSucc 32373296, Int.ofNat 15658756,
    Int.ofNat 29403301, Int.negSucc 10529240, Int.negSucc 20428564, Int.ofNat 34668823, Int.negSucc 12149324, Int.negSucc 22071840, Int.ofNat 23652379, Int.negSucc 5942431,
    Int.negSucc 12438857, Int.ofNat 12993335, Int.ofNat 859000, Int.negSucc 5683335, Int.ofNat 1996827, Int.negSucc 402888, Int.negSucc 306165, Int.ofNat 1300301,
    Int.negSucc 945441, Int.negSucc 281978, Int.ofNat 824365, Int.negSucc 189408, Int.negSucc 374686, Int.ofNat 184661, Int.ofNat 103436, Int.negSucc 108451,
    Int.ofNat 7393, Int.ofNat 32154, Int.negSucc 17842, Int.ofNat 1452, Int.ofNat 2584, Int.negSucc 1489, Int.ofNat 575, Int.negSucc 326,
    Int.ofNat 192, Int.negSucc 55, Int.negSucc 22, Int.ofNat 36, Int.negSucc 23, Int.ofNat 10, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc4_p5 : List (List Int) := [
  [
    Int.ofNat 596533555635, Int.negSucc 1275490003306, Int.ofNat 1674878643361, Int.negSucc 2471774746568, Int.ofNat 3177958053507, Int.negSucc 3025200533555, Int.ofNat 1801747497919, Int.negSucc 163205354628,
    Int.negSucc 979542504829, Int.ofNat 1243604421617, Int.negSucc 907335172527, Int.ofNat 456471634768, Int.negSucc 164468639348, Int.ofNat 43668958631, Int.negSucc 9624310994, Int.ofNat 2010775949,
    Int.negSucc 129188260, Int.negSucc 213685112, Int.ofNat 56528457, Int.ofNat 86943526, Int.negSucc 73739993, Int.negSucc 12034775, Int.ofNat 44813587, Int.negSucc 5545902,
    Int.negSucc 3235119, Int.negSucc 8454010, Int.ofNat 14628007, Int.negSucc 1230991, Int.negSucc 22213648, Int.ofNat 18924216, Int.ofNat 657153, Int.negSucc 16708329,
    Int.ofNat 14224138, Int.ofNat 2978942, Int.negSucc 10047747, Int.ofNat 4080975, Int.ofNat 1222748, Int.negSucc 2589042, Int.ofNat 1854042, Int.negSucc 164763,
    Int.negSucc 1025413, Int.ofNat 893949, Int.ofNat 173024, Int.negSucc 639705, Int.ofNat 140452, Int.ofNat 268183, Int.negSucc 190092, Int.negSucc 5559,
    Int.ofNat 67224, Int.negSucc 38277, Int.ofNat 9202, Int.ofNat 491, Int.negSucc 2724, Int.ofNat 3527, Int.negSucc 2962, Int.ofNat 1493,
    Int.negSucc 264, Int.negSucc 254, Int.ofNat 286, Int.negSucc 168, Int.ofNat 70, Int.negSucc 22, Int.ofNat 5, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1587716086783, Int.ofNat 3303339952078, Int.negSucc 3325216698884, Int.ofNat 2565755940079, Int.negSucc 836430689910, Int.negSucc 1218686472385, Int.ofNat 2601829024588, Int.negSucc 2775035285212,
    Int.ofNat 2006972003995, Int.negSucc 1003682701599, Int.ofNat 302941858517, Int.negSucc 10461716345, Int.negSucc 39581583777, Int.ofNat 20851139912, Int.negSucc 6219051825, Int.ofNat 1792905634,
    Int.negSucc 574186638, Int.ofNat 28886090, Int.ofNat 116633884, Int.negSucc 56359031, Int.negSucc 28699351, Int.ofNat 59633408, Int.negSucc 11246362, Int.negSucc 16721321,
    Int.ofNat 7245784, Int.ofNat 1195939, Int.ofNat 2845209, Int.negSucc 14736870, Int.ofNat 8531315, Int.ofNat 7654607, Int.negSucc 16777095, Int.ofNat 10314831,
    Int.ofNat 6852088, Int.negSucc 12794277, Int.ofNat 4115125, Int.ofNat 3802753, Int.negSucc 4834727, Int.ofNat 1807481, Int.ofNat 1259076, Int.negSucc 1946934,
    Int.ofNat 680003, Int.ofNat 838318, Int.negSucc 949901, Int.negSucc 25948, Int.ofNat 526338, Int.negSucc 271419, Int.negSucc 55005, Int.ofNat 119940,
    Int.negSucc 56090, Int.ofNat 12251, Int.negSucc 1169, Int.negSucc 3398, Int.ofNat 7111, Int.negSucc 6612, Int.ofNat 3186, Int.negSucc 277,
    Int.negSucc 811, Int.ofNat 728, Int.negSucc 364, Int.ofNat 118, Int.negSucc 18, Int.negSucc 5, Int.ofNat 5, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1014660988822, Int.negSucc 2075799276777, Int.ofNat 1713439807974, Int.negSucc 195364916340, Int.negSucc 2209324101544, Int.ofNat 4136684222027, Int.negSucc 4384635125019, Int.ofNat 3020091748647,
    Int.negSucc 1162234520567, Int.negSucc 116399350868, Int.ofNat 526700633601, Int.negSucc 411157933723, Int.ofNat 192767984554, Int.negSucc 61578408641, Int.ofNat 14938096167, Int.negSucc 3530678513,
    Int.ofNat 731161190, Int.ofNat 110968341, Int.negSucc 161753311, Int.ofNat 9481602, Int.ofNat 76678252, Int.negSucc 32651397, Int.negSucc 31260006, Int.ofNat 30648209,
    Int.negSucc 3627698, Int.negSucc 8297280, Int.ofNat 104272, Int.ofNat 835331, Int.ofNat 7198878, Int.negSucc 10944876, Int.ofNat 4404053, Int.ofNat 9215737,
    Int.negSucc 12719021, Int.ofNat 2347848, Int.ofNat 6578527, Int.negSucc 6301108, Int.ofNat 844066, Int.ofNat 3108349, Int.negSucc 2633572, Int.negSucc 40378,
    Int.ofNat 1760104, Int.negSucc 1141868, Int.negSucc 442666, Int.ofNat 912194, Int.negSucc 310845, Int.negSucc 200919, Int.ofNat 221929, Int.negSucc 69943,
    Int.negSucc 3011, Int.ofNat 7991, Int.negSucc 8196, Int.ofNat 12687, Int.negSucc 10938, Int.ofNat 4079, Int.ofNat 1163, Int.negSucc 2481,
    Int.ofNat 1625, Int.negSucc 576, Int.ofNat 38, Int.ofNat 97, Int.negSucc 77, Int.ofNat 38, Int.negSucc 14, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 76801964284, Int.ofNat 98239908537, Int.ofNat 327253396840, Int.negSucc 1400337869753, Int.ofNat 2679174596582, Int.negSucc 3193894332451, Int.ofNat 2431795555190, Int.negSucc 888380266040,
    Int.negSucc 446949573678, Int.ofNat 983800989747, Int.negSucc 839948117811, Int.ofNat 465947110137, Int.negSucc 181703682536, Int.ofNat 50978744930, Int.negSucc 11053853370, Int.ofNat 2283670238,
    Int.negSucc 384156845, Int.negSucc 91924062, Int.ofNat 104007081, Int.ofNat 3478762, Int.negSucc 43197178, Int.ofNat 1491060, Int.ofNat 25606393, Int.negSucc 11557267,
    Int.negSucc 10608951, Int.ofNat 12171203, Int.negSucc 5543111, Int.ofNat 2055908, Int.negSucc 10311, Int.negSucc 2208067, Int.ofNat 7226671, Int.negSucc 7595508,
    Int.negSucc 639889, Int.ofNat 6990920, Int.negSucc 5378977, Int.negSucc 435705, Int.ofNat 4091786, Int.negSucc 2684761, Int.negSucc 910641, Int.ofNat 2603270,
    Int.negSucc 1152388, Int.negSucc 1057193, Int.ofNat 1383427, Int.negSucc 287836, Int.negSucc 454435, Int.ofNat 375086, Int.negSucc 75252, Int.negSucc 39542,
    Int.ofNat 26705, Int.negSucc 15480, Int.ofNat 21003, Int.negSucc 17921, Int.ofNat 5379, Int.ofNat 4054, Int.negSucc 5764, Int.ofNat 3360,
    Int.negSucc 931, Int.negSucc 180, Int.ofNat 364, Int.negSucc 236, Int.ofNat 105, Int.negSucc 36, Int.ofNat 9, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 49919356657, Int.negSucc 36743216791, Int.negSucc 236034716363, Int.ofNat 736363610520, Int.negSucc 1130987408044, Int.ofNat 963441541671, Int.negSucc 183368464271, Int.negSucc 728651421229,
    Int.ofNat 1217796142495, Int.negSucc 1133438898626, Int.ofNat 733411112667, Int.negSucc 345843003148, Int.ofNat 118931528547, Int.negSucc 29378961922, Int.ofNat 5382946655, Int.negSucc 988431179,
    Int.ofNat 237900127, Int.ofNat 19298024, Int.negSucc 75167646, Int.ofNat 13656588, Int.ofNat 24819685, Int.negSucc 12845972, Int.negSucc 4359180, Int.ofNat 1027999,
    Int.ofNat 6249591, Int.negSucc 6312664, Int.ofNat 918024, Int.ofNat 6019012, Int.negSucc 6806735, Int.ofNat 3797859, Int.negSucc 559670, Int.negSucc 3883719,
    Int.ofNat 5190915, Int.negSucc 1769254, Int.negSucc 2253506, Int.ofNat 3430091, Int.negSucc 1296193, Int.negSucc 1703217, Int.ofNat 2713148, Int.negSucc 806111,
    Int.negSucc 1619079, Int.ofNat 1721084, Int.negSucc 164037, Int.negSucc 765646, Int.ofNat 520876, Int.negSucc 31563, Int.negSucc 110224, Int.ofNat 45114,
    Int.negSucc 9191, Int.ofNat 22309, Int.negSucc 25425, Int.ofNat 8375, Int.ofNat 6845, Int.negSucc 9677, Int.ofNat 5371, Int.negSucc 1121,
    Int.negSucc 663, Int.ofNat 784, Int.negSucc 432, Int.ofNat 157, Int.negSucc 35, Int.ofNat 0, Int.ofNat 3, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 480664671609, Int.ofNat 965752905583, Int.negSucc 884648514332, Int.ofNat 612497983359, Int.negSucc 281146657289, Int.ofNat 170951865545, Int.negSucc 380180086031, Int.ofNat 699828062198,
    Int.negSucc 842701789951, Int.ofNat 717895551711, Int.negSucc 451647944315, Int.ofNat 212093365502, Int.negSucc 73481576637, Int.ofNat 18453003449, Int.negSucc 3645627523, Int.ofNat 904513665,
    Int.negSucc 267763375, Int.negSucc 36317002, Int.ofNat 78527135, Int.negSucc 3656382, Int.negSucc 35764188, Int.ofNat 17021081, Int.ofNat 7449508, Int.negSucc 9246841,
    Int.ofNat 303932, Int.ofNat 2926440, Int.ofNat 2902953, Int.negSucc 6231710, Int.ofNat 2025711, Int.ofNat 2980021, Int.negSucc 5006681, Int.ofNat 2740925,
    Int.ofNat 1759482, Int.negSucc 3704338, Int.ofNat 1807644, Int.ofNat 1214199, Int.negSucc 2545823, Int.ofNat 1867236, Int.ofNat 200559, Int.negSucc 2036466,
    Int.ofNat 1679761, Int.ofNat 119507, Int.negSucc 1060061, Int.ofNat 610315, Int.ofNat 64329, Int.negSucc 212878, Int.ofNat 65533, Int.ofNat 11833,
    Int.ofNat 11565, Int.negSucc 29099, Int.ofNat 11265, Int.ofNat 9605, Int.negSucc 13617, Int.ofNat 6931, Int.negSucc 554, Int.negSucc 1754,
    Int.ofNat 1477, Int.negSucc 654, Int.ofNat 142, Int.ofNat 32, Int.negSucc 49, Int.ofNat 29, Int.negSucc 12, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 249105997022, Int.negSucc 537072352952, Int.ofNat 584749946368, Int.negSucc 523769927780, Int.ofNat 339263981139, Int.negSucc 141475754170, Int.ofNat 44439633708, Int.negSucc 58217315584,
    Int.ofNat 107090434616, Int.negSucc 121878160091, Int.ofNat 93036370160, Int.negSucc 50391078682, Int.ofNat 19870638097, Int.negSucc 6138112058, Int.ofNat 1916646875, Int.negSucc 667794995,
    Int.ofNat 92088480, Int.ofNat 90318614, Int.negSucc 36941739, Int.negSucc 28311357, Int.ofNat 26272380, Int.ofNat 4412618, Int.negSucc 16603612, Int.ofNat 6304740,
    Int.ofNat 4582318, Int.negSucc 2839939, Int.negSucc 2809326, Int.ofNat 1768702, Int.ofNat 2278443, Int.negSucc 3554969, Int.ofNat 828399, Int.ofNat 2971941,
    Int.negSucc 3392573, Int.negSucc 17325, Int.ofNat 3251060, Int.negSucc 2903660, Int.ofNat 395772, Int.ofNat 1656412, Int.negSucc 2274636, Int.ofNat 1155990,
    Int.ofNat 629681, Int.negSucc 1276924, Int.ofNat 571074, Int.ofNat 209393, Int.negSucc 308801, Int.ofNat 69558, Int.ofNat 41299, Int.negSucc 290,
    Int.negSucc 34008, Int.ofNat 14738, Int.ofNat 12529, Int.negSucc 17649, Int.ofNat 8286, Int.ofNat 257, Int.negSucc 2944, Int.ofNat 2147,
    Int.negSucc 822, Int.ofNat 91, Int.ofNat 114, Int.negSucc 102, Int.ofNat 53, Int.negSucc 21, Int.ofNat 7, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 784212627712, Int.negSucc 1576764235120, Int.ofNat 1458705527661, Int.negSucc 996913577594, Int.ofNat 252302691077, Int.ofNat 408890149174, Int.negSucc 651123498148, Int.ofNat 465406502460,
    Int.negSucc 118426065361, Int.negSucc 123728050735, Int.ofNat 180959686470, Int.negSucc 126671756950, Int.ofNat 57620306656, Int.negSucc 17507598005, Int.ofNat 3539714245, Int.negSucc 734698832,
    Int.ofNat 327450960, Int.negSucc 79119448, Int.negSucc 59977019, Int.ofNat 51479649, Int.ofNat 6686289, Int.negSucc 29543019, Int.ofNat 9502684, Int.ofNat 11658201,
    Int.negSucc 9371986, Int.negSucc 2606907, Int.ofNat 5208450, Int.negSucc 148946, Int.negSucc 2931702, Int.ofNat 792412, Int.ofNat 2636218, Int.negSucc 2363148,
    Int.negSucc 1445499, Int.ofNat 4247388, Int.negSucc 2454327, Int.negSucc 1426668, Int.ofNat 3033047, Int.negSucc 1990980, Int.ofNat 79594, Int.ofNat 1254231,
    Int.negSucc 1253621, Int.ofNat 301146, Int.ofNat 421040, Int.negSucc 369903, Int.ofNat 22658, Int.ofNat 102134, Int.negSucc 21171, Int.negSucc 42767,
    Int.ofNat 25233, Int.ofNat 9941, Int.negSucc 18576, Int.ofNat 8646, Int.ofNat 607, Int.negSucc 3099, Int.ofNat 1937, Int.negSucc 541,
    Int.negSucc 63, Int.ofNat 143, Int.negSucc 77, Int.ofNat 23, Int.negSucc 2, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc4_p6 : List (List Int) := [
  [
    Int.negSucc 1595718303608, Int.ofNat 3258995907454, Int.negSucc 2998879557290, Int.ofNat 1707041947429, Int.ofNat 425729203547, Int.negSucc 2235519091862, Int.ofNat 2681700942893, Int.negSucc 1797114664662,
    Int.ofNat 492154598913, Int.ofNat 370556496603, Int.negSucc 572511908419, Int.ofNat 397203395543, Int.negSucc 178467038198, Int.ofNat 55363900975, Int.negSucc 12927637446, Int.ofNat 3120261663,
    Int.negSucc 804881404, Int.negSucc 46388403, Int.ofNat 187680952, Int.negSucc 44079636, Int.negSucc 62040072, Int.ofNat 45175643, Int.ofNat 14979337, Int.negSucc 28121791,
    Int.ofNat 812229, Int.ofNat 14592670, Int.negSucc 6479076, Int.negSucc 4577159, Int.ofNat 5189699, Int.ofNat 661848, Int.negSucc 2793652, Int.negSucc 894417,
    Int.ofNat 4393145, Int.negSucc 2305388, Int.negSucc 2761113, Int.ofNat 4267917, Int.negSucc 1459961, Int.negSucc 1429518, Int.ofNat 1917662, Int.negSucc 810966,
    Int.negSucc 313000, Int.ofNat 635577, Int.negSucc 273143, Int.negSucc 134554, Int.ofNat 188951, Int.negSucc 28530, Int.negSucc 70661, Int.ofNat 49854,
    Int.negSucc 483, Int.negSucc 17203, Int.ofNat 10425, Int.negSucc 1681, Int.negSucc 1305, Int.ofNat 1000, Int.negSucc 312, Int.ofNat 36,
    Int.negSucc 1, Int.ofNat 13, Int.negSucc 15, Int.ofNat 11, Int.negSucc 6, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 998230396083, Int.negSucc 2037744182948, Int.ofNat 1687668793026, Int.negSucc 281762435136, Int.negSucc 1827043810417, Int.ofNat 3310576613703, Int.negSucc 3168844238629, Int.ofNat 1696229488806,
    Int.negSucc 63604555448, Int.negSucc 814960316160, Int.ofNat 862672862438, Int.negSucc 529412914275, Int.ofNat 221506416717, Int.negSucc 66136053854, Int.ofNat 15606466080, Int.negSucc 3731646461,
    Int.ofNat 715391696, Int.ofNat 190577716, Int.negSucc 192875733, Int.negSucc 16021312, Int.ofNat 89699230, Int.negSucc 24721665, Int.negSucc 36186012, Int.ofNat 21683510,
    Int.ofNat 13110671, Int.negSucc 15381394, Int.negSucc 1944900, Int.ofNat 10321173, Int.negSucc 4317756, Int.negSucc 2957957, Int.ofNat 2309236, Int.ofNat 2246712,
    Int.negSucc 2467702, Int.negSucc 2145112, Int.ofNat 4531542, Int.negSucc 1480274, Int.negSucc 2369418, Int.ofNat 2569869, Int.negSucc 332127, Int.negSucc 1115369,
    Int.ofNat 842131, Int.ofNat 50994, Int.negSucc 472016, Int.ofNat 281366, Int.ofNat 53822, Int.negSucc 174943, Int.ofNat 101820, Int.negSucc 6367,
    Int.negSucc 29468, Int.ofNat 24441, Int.negSucc 12035, Int.ofNat 3835, Int.ofNat 513, Int.negSucc 2213, Int.ofNat 2040, Int.negSucc 1091,
    Int.ofNat 290, Int.ofNat 72, Int.negSucc 130, Int.ofNat 83, Int.negSucc 36, Int.ofNat 11, Int.negSucc 2, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 683970536678, Int.negSucc 1427811556956, Int.ofNat 1601129007383, Int.negSucc 1780856273167, Int.ofNat 1699584871134, Int.negSucc 1142809279208, Int.ofNat 238422213742, Int.ofNat 579543119584,
    Int.negSucc 941232045905, Int.ofNat 829398521983, Int.negSucc 503006811822, Int.ofNat 218938287272, Int.negSucc 68503660975, Int.ofNat 15994828373, Int.negSucc 3424016392, Int.ofNat 679987982,
    Int.ofNat 99178484, Int.negSucc 155662356, Int.ofNat 7726194, Int.ofNat 66039171, Int.negSucc 31629127, Int.negSucc 24628862, Int.ofNat 25736974, Int.ofNat 5203985,
    Int.negSucc 13481000, Int.negSucc 387162, Int.ofNat 9472475, Int.negSucc 5140290, Int.negSucc 2831875, Int.ofNat 4320511, Int.negSucc 208026, Int.negSucc 1867732,
    Int.negSucc 824995, Int.ofNat 3177514, Int.negSucc 1129430, Int.negSucc 2305959, Int.ofNat 2475850, Int.ofNat 53816, Int.negSucc 1609785, Int.ofNat 901784,
    Int.ofNat 451402, Int.negSucc 860760, Int.ofNat 341875, Int.ofNat 231445, Int.negSucc 352056, Int.ofNat 164958, Int.ofNat 11550, Int.negSucc 64483,
    Int.ofNat 49352, Int.negSucc 26528, Int.ofNat 10625, Int.ofNat 400, Int.negSucc 6133, Int.ofNat 6305, Int.negSucc 3570, Int.ofNat 971,
    Int.ofNat 284, Int.negSucc 505, Int.ofNat 338, Int.negSucc 155, Int.ofNat 53, Int.negSucc 13, Int.ofNat 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1790148061249, Int.ofNat 3693004699218, Int.negSucc 3514184914826, Int.ofNat 2199006687868, Int.ofNat 196207514301, Int.negSucc 2491561888327, Int.ofNat 3433903284323, Int.negSucc 2797943051696,
    Int.ofNat 1403700699257, Int.negSucc 241823515478, Int.negSucc 266185905170, Int.ofNat 285957375445, Int.negSucc 151075682796, Int.ofNat 51569969859, Int.negSucc 12886552047, Int.ofNat 3190088148,
    Int.negSucc 805021763, Int.negSucc 36007561, Int.ofNat 170820871, Int.negSucc 45806491, Int.negSucc 54032863, Int.ofNat 47571255, Int.ofNat 9023903, Int.negSucc 26194363,
    Int.ofNat 2239665, Int.ofNat 12900332, Int.negSucc 5714436, Int.negSucc 5263016, Int.ofNat 6658119, Int.negSucc 518282, Int.negSucc 3526205, Int.ofNat 1152089,
    Int.ofNat 2393853, Int.negSucc 1540454, Int.negSucc 1712786, Int.ofNat 2164540, Int.ofNat 375802, Int.negSucc 1908699, Int.ofNat 762197, Int.ofNat 981794,
    Int.negSucc 1251021, Int.ofNat 285388, Int.ofNat 540542, Int.negSucc 575052, Int.ofNat 186110, Int.ofNat 90182, Int.negSucc 127321, Int.ofNat 70874,
    Int.negSucc 30185, Int.ofNat 11509, Int.ofNat 2342, Int.negSucc 11367, Int.ofNat 11534, Int.negSucc 6149, Int.ofNat 1093, Int.ofNat 1118,
    Int.negSucc 1230, Int.ofNat 683, Int.negSucc 246, Int.ofNat 48, Int.ofNat 5, Int.negSucc 10, Int.ofNat 5, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1239357837475, Int.negSucc 2519288555574, Int.ofNat 2067402522221, Int.negSucc 302820519737, Int.negSucc 2381993064008, Int.ofNat 4379547463759, Int.negSucc 4400410877559, Int.ofNat 2690597945428,
    Int.negSucc 626306935202, Int.negSucc 622921896230, Int.ofNat 861530872513, Int.negSucc 573353037506, Int.ofNat 250954525708, Int.negSucc 77272892566, Int.ofNat 18411757107, Int.negSucc 4261507410,
    Int.ofNat 803000371, Int.ofNat 177434781, Int.negSucc 197774923, Int.negSucc 4237324, Int.ofNat 86419769, Int.negSucc 28757586, Int.negSucc 35154617, Int.ofNat 25322440,
    Int.ofNat 9596254, Int.negSucc 14763632, Int.negSucc 189291, Int.ofNat 8232005, Int.negSucc 2961808, Int.negSucc 4573771, Int.ofNat 4063716, Int.ofNat 1635576,
    Int.negSucc 3723714, Int.ofNat 594970, Int.ofNat 1955224, Int.negSucc 618877, Int.negSucc 1373457, Int.ofNat 648632, Int.ofNat 1330643, Int.negSucc 1607284,
    Int.ofNat 142541, Int.ofNat 1038909, Int.negSucc 921829, Int.ofNat 181837, Int.ofNat 266075, Int.negSucc 261635, Int.ofNat 113759, Int.negSucc 28661,
    Int.ofNat 983, Int.ofNat 16509, Int.negSucc 27530, Int.ofNat 23006, Int.negSucc 9210, Int.negSucc 1622, Int.ofNat 4951, Int.negSucc 3601,
    Int.ofNat 1442, Int.negSucc 181, Int.negSucc 202, Int.ofNat 190, Int.negSucc 101, Int.ofNat 40, Int.negSucc 12, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 297038733831, Int.negSucc 683283874973, Int.ofNat 1087234957643, Int.negSucc 1862646744408, Int.ofNat 2531756245134, Int.negSucc 2377993541346, Int.ofNat 1237634578387, Int.ofNat 240011463863,
    Int.negSucc 1203935364937, Int.ofNat 1333957377871, Int.negSucc 929404767774, Int.ofNat 457049152303, Int.negSucc 162427232070, Int.ofNat 42421733437, Int.negSucc 8962047914, Int.ofNat 1791807828,
    Int.negSucc 151993461, Int.negSucc 169306034, Int.ofNat 71888591, Int.ofNat 48789255, Int.negSucc 51825001, Int.negSucc 11023155, Int.ofNat 30419750, Int.negSucc 901264,
    Int.negSucc 16371971, Int.ofNat 6864745, Int.ofNat 5132262, Int.negSucc 5295389, Int.negSucc 1532250, Int.ofNat 3538334, Int.ofNat 1360914, Int.negSucc 4799184,
    Int.ofNat 2232870, Int.ofNat 1885288, Int.negSucc 2360928, Int.ofNat 275553, Int.ofNat 269143, Int.ofNat 1062228, Int.negSucc 1343252, Int.negSucc 246951,
    Int.ofNat 1583119, Int.negSucc 1239505, Int.ofNat 80222, Int.ofNat 560375, Int.negSucc 469190, Int.ofNat 173686, Int.negSucc 15790, Int.negSucc 28370,
    Int.ofNat 50677, Int.negSucc 60402, Int.ofNat 42713, Int.negSucc 11471, Int.negSucc 9633, Int.ofNat 13622, Int.negSucc 8320, Int.ofNat 2562,
    Int.ofNat 313, Int.negSucc 910, Int.ofNat 635, Int.negSucc 295, Int.ofNat 103, Int.negSucc 27, Int.ofNat 4, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1492427712561, Int.ofNat 3088921094713, Int.negSucc 2924146677026, Int.ofNat 1699255556010, Int.ofNat 559621487100, Int.negSucc 2766010300363, Int.ofNat 3711988801940, Int.negSucc 3119735589686,
    Int.ofNat 1726624318499, Int.negSucc 496776103396, Int.negSucc 110925202358, Int.ofNat 213714528743, Int.negSucc 125829676914, Int.ofNat 45066683052, Int.negSucc 11559155339, Int.ofNat 2862479653,
    Int.negSucc 709650048, Int.negSucc 26927551, Int.ofNat 148535810, Int.negSucc 47605925, Int.negSucc 41591512, Int.ofNat 40076922, Int.ofNat 10356381, Int.negSucc 26340530,
    Int.ofNat 3671770, Int.ofNat 12016025, Int.negSucc 7684530, Int.negSucc 1446067, Int.ofNat 2900308, Int.ofNat 2441269, Int.negSucc 5082629, Int.ofNat 974800,
    Int.ofNat 4019062, Int.negSucc 4044216, Int.ofNat 789405, Int.ofNat 687472, Int.ofNat 332171, Int.negSucc 615375, Int.negSucc 918937, Int.ofNat 2003950,
    Int.negSucc 1177872, Int.negSucc 361987, Int.ofNat 1005851, Int.negSucc 655657, Int.ofNat 130941, Int.ofNat 95804, Int.negSucc 111913, Int.ofNat 96871,
    Int.negSucc 82156, Int.ofNat 44364, Int.ofNat 1673, Int.negSucc 26038, Int.ofNat 23828, Int.negSucc 10770, Int.ofNat 835, Int.ofNat 2607,
    Int.negSucc 2271, Int.ofNat 1103, Int.negSucc 331, Int.ofNat 30, Int.ofNat 32, Int.negSucc 25, Int.ofNat 11, Int.negSucc 4,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 821821339799, Int.negSucc 1628758552653, Int.ofNat 1146706314184, Int.ofNat 371540610888, Int.negSucc 2469081318976, Int.ofNat 3780456517071, Int.negSucc 3373774934072, Int.ofNat 1668901002469,
    Int.ofNat 76963662499, Int.negSucc 954206833540, Int.ofNat 948863486537, Int.negSucc 566995678421, Int.ofNat 233516131428, Int.negSucc 68991963720, Int.ofNat 15927341339, Int.negSucc 3517774712,
    Int.ofNat 581263317, Int.ofNat 180868612, Int.negSucc 157754330, Int.negSucc 19068114, Int.ofNat 74238488, Int.negSucc 14648844, Int.negSucc 32315264, Int.ofNat 13767393,
    Int.ofNat 15627765, Int.negSucc 15347750, Int.ofNat 508163, Int.ofNat 5808714, Int.negSucc 983015, Int.negSucc 3268833, Int.negSucc 35063, Int.ofNat 5282189,
    Int.negSucc 5113479, Int.ofNat 538191, Int.ofNat 2321056, Int.negSucc 1386037, Int.ofNat 188449, Int.negSucc 997523, Int.ofNat 1787692, Int.negSucc 717140,
    Int.negSucc 970047, Int.ofNat 1434417, Int.negSucc 712049, Int.negSucc 66025, Int.ofNat 321021, Int.negSucc 246131, Int.ofNat 139600, Int.negSucc 70724,
    Int.ofNat 8812, Int.ofNat 39667, Int.negSucc 50984, Int.ofNat 31126, Int.negSucc 6333, Int.negSucc 6505, Int.ofNat 7609, Int.negSucc 4162,
    Int.ofNat 1185, Int.ofNat 116, Int.negSucc 350, Int.ofNat 234, Int.negSucc 105, Int.ofNat 36, Int.negSucc 10, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc4_p7 : List (List Int) := [
  [
    Int.ofNat 631919195139, Int.negSucc 1320792390324, Int.ofNat 1367197009809, Int.negSucc 1147991783591, Int.ofNat 536591128966, Int.ofNat 294016128204, Int.negSucc 966422034297, Int.ofNat 1191212457742,
    Int.negSucc 978399914201, Int.ofNat 576288960096, Int.negSucc 237844633961, Int.ofNat 60235120413, Int.negSucc 3958397804, Int.negSucc 2991634607, Int.ofNat 1219536023, Int.negSucc 452779018,
    Int.ofNat 239837035, Int.negSucc 52987371, Int.negSucc 43479840, Int.ofNat 42672514, Int.negSucc 1356890, Int.negSucc 19409468, Int.ofNat 2547278, Int.ofNat 14313565,
    Int.negSucc 8824378, Int.negSucc 2935971, Int.ofNat 6071462, Int.negSucc 2439058, Int.negSucc 9247, Int.negSucc 2108318, Int.ofNat 4565703, Int.negSucc 2887029,
    Int.negSucc 1255107, Int.ofNat 3297326, Int.negSucc 2141259, Int.ofNat 685530, Int.negSucc 770692, Int.ofNat 935848, Int.ofNat 166630, Int.negSucc 1446707,
    Int.ofNat 1456229, Int.negSucc 466097, Int.negSucc 356152, Int.ofNat 513215, Int.negSucc 312092, Int.ofNat 122927, Int.negSucc 23566, Int.negSucc 37920,
    Int.ofNat 72285, Int.negSucc 64946, Int.ofNat 29595, Int.ofNat 2274, Int.negSucc 14406, Int.ofNat 11589, Int.negSucc 4908, Int.ofNat 566,
    Int.ofNat 837, Int.negSucc 770, Int.ofNat 397, Int.negSucc 145, Int.ofNat 37, Int.negSucc 5, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 404417701134, Int.ofNat 813934941453, Int.negSucc 650290372696, Int.ofNat 65807443974, Int.ofNat 804855658462, Int.negSucc 1444257310787, Int.ofNat 1442521271253, Int.negSucc 883665300064,
    Int.ofNat 212682150995, Int.ofNat 193945529260, Int.negSucc 273759759089, Int.ofNat 182878594681, Int.negSucc 80130676512, Int.ofNat 24675583582, Int.negSucc 5870678528, Int.ofNat 1346101535,
    Int.negSucc 242168496, Int.negSucc 66470266, Int.ofNat 68444116, Int.negSucc 656354, Int.negSucc 26302072, Int.ofNat 7001719, Int.ofNat 12695528, Int.negSucc 6703288,
    Int.negSucc 6768547, Int.ofNat 8913223, Int.negSucc 3437238, Int.ofNat 68865, Int.negSucc 1150911, Int.ofNat 2405728, Int.negSucc 432409, Int.negSucc 2874947,
    Int.ofNat 3849944, Int.negSucc 2058970, Int.ofNat 192884, Int.ofNat 106467, Int.negSucc 44485, Int.ofNat 806484, Int.negSucc 1533230, Int.ofNat 1133823,
    Int.negSucc 45534, Int.negSucc 646427, Int.ofNat 617202, Int.negSucc 284031, Int.ofNat 41044, Int.ofNat 54452, Int.negSucc 85567, Int.ofNat 87820,
    Int.negSucc 59123, Int.ofNat 15657, Int.ofNat 14389, Int.negSucc 20511, Int.ofNat 12483, Int.negSucc 3431, Int.negSucc 1028, Int.ofNat 1718,
    Int.negSucc 1039, Int.ofNat 387, Int.negSucc 75, Int.negSucc 12, Int.ofNat 18, Int.negSucc 9, Int.ofNat 3, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 114332460307, Int.ofNat 236076096938, Int.negSucc 259926928083, Int.ofNat 287853141095, Int.negSucc 278458057599, Int.ofNat 194067111174, Int.negSucc 50916097675, Int.negSucc 82560331473,
    Int.ofNat 144940473232, Int.negSucc 130820926666, Int.ofNat 80607004401, Int.negSucc 35764097814, Int.ofNat 11602360167, Int.negSucc 2904407630, Int.ofNat 651783269, Int.negSucc 105876222,
    Int.negSucc 31941807, Int.ofNat 27074503, Int.ofNat 3786843, Int.negSucc 13571424, Int.ofNat 4911726, Int.ofNat 2896538, Int.ofNat 397505, Int.negSucc 6375813,
    Int.ofNat 6077184, Int.negSucc 2041461, Int.negSucc 458121, Int.ofNat 599108, Int.negSucc 595844, Int.ofNat 1855699, Int.negSucc 3184302, Int.ofNat 2865541,
    Int.negSucc 1084533, Int.negSucc 490359, Int.ofNat 916277, Int.negSucc 879512, Int.ofNat 1112801, Int.negSucc 1180168, Int.ofNat 543440, Int.ofNat 362018,
    Int.negSucc 778663, Int.ofNat 585874, Int.negSucc 199204, Int.negSucc 46043, Int.ofNat 120678, Int.negSucc 118933, Int.ofNat 90838, Int.negSucc 45592,
    Int.negSucc 234, Int.ofNat 24952, Int.negSucc 24549, Int.ofNat 12234, Int.negSucc 1666, Int.negSucc 2566, Int.ofNat 2511, Int.negSucc 1263,
    Int.ofNat 360, Int.negSucc 0, Int.negSucc 65, Int.ofNat 43, Int.negSucc 18, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2309157110, Int.ofNat 5975876109, Int.negSucc 10308649505, Int.ofNat 18607201067, Int.negSucc 31488792423, Int.ofNat 46103759873, Int.negSucc 55475222867, Int.ofNat 53475624769,
    Int.negSucc 40700868806, Int.ofNat 24118032288, Int.negSucc 10936570447, Int.ofNat 3743824234, Int.negSucc 990083018, Int.ofNat 222724124, Int.negSucc 35470371, Int.negSucc 7822781,
    Int.ofNat 4557497, Int.ofNat 5519818, Int.negSucc 7739039, Int.ofNat 4449974, Int.negSucc 1726338, Int.ofNat 2290599, Int.negSucc 3428488, Int.ofNat 2098022,
    Int.ofNat 450067, Int.negSucc 1981110, Int.ofNat 2282845, Int.negSucc 2261220, Int.ofNat 2399802, Int.negSucc 2236267, Int.ofNat 1255460, Int.ofNat 179989,
    Int.negSucc 1206163, Int.ofNat 1416379, Int.negSucc 1181470, Int.ofNat 936403, Int.negSucc 578820, Int.negSucc 49633, Int.ofNat 631276, Int.negSucc 756200,
    Int.ofNat 456271, Int.negSucc 81032, Int.negSucc 126809, Int.ofNat 167055, Int.negSucc 133139, Int.ofNat 80667, Int.negSucc 26119, Int.negSucc 16177,
    Int.ofNat 32834, Int.negSucc 26063, Int.ofNat 10763, Int.ofNat 302, Int.negSucc 3932, Int.ofNat 3136, Int.negSucc 1408, Int.ofNat 311,
    Int.ofNat 78, Int.negSucc 117, Int.ofNat 68, Int.negSucc 28, Int.ofNat 9, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 10185560550, Int.negSucc 20353048652, Int.ofNat 20253713684, Int.negSucc 19926945798, Int.ofNat 19063538798, Int.negSucc 17196291717, Int.ofNat 14022282433, Int.negSucc 9882669101,
    Int.ofNat 5774351906, Int.negSucc 2695266478, Int.ofNat 976833223, Int.negSucc 275917518, Int.ofNat 65465888, Int.negSucc 13135230, Int.ofNat 1637785, Int.negSucc 2420066,
    Int.ofNat 4544519, Int.negSucc 4248769, Int.ofNat 2526886, Int.negSucc 1039983, Int.ofNat 381401, Int.ofNat 123882, Int.negSucc 1195216, Int.ofNat 2374460,
    Int.negSucc 2848042, Int.ofNat 2622030, Int.negSucc 2082310, Int.ofNat 1443287, Int.negSucc 662191, Int.negSucc 298602, Int.ofNat 1160330, Int.negSucc 1558515,
    Int.ofNat 1401930, Int.negSucc 933907, Int.ofNat 437115, Int.ofNat 30084, Int.negSucc 467666, Int.ofNat 710819, Int.negSucc 610025, Int.ofNat 273398,
    Int.ofNat 42273, Int.negSucc 187913, Int.ofNat 187496, Int.negSucc 126731, Int.ofNat 59340, Int.negSucc 3861, Int.negSucc 29946, Int.ofNat 37166,
    Int.negSucc 24969, Int.ofNat 8225, Int.ofNat 2315, Int.negSucc 5019, Int.ofNat 3535, Int.negSucc 1454, Int.ofNat 238, Int.ofNat 155,
    Int.negSucc 166, Int.ofNat 91, Int.negSucc 36, Int.ofNat 11, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2667152989, Int.ofNat 5231751684, Int.negSucc 4924224995, Int.ofNat 4414634981, Int.negSucc 3716180880, Int.ofNat 2870433047, Int.negSucc 1971260576, Int.ofNat 1159722364,
    Int.negSucc 562381953, Int.ofNat 217726671, Int.negSucc 67267932, Int.ofNat 18218742, Int.negSucc 5246835, Int.ofNat 2089933, Int.negSucc 1629172, Int.ofNat 1408077,
    Int.negSucc 591554, Int.negSucc 478493, Int.ofNat 1353927, Int.negSucc 1918031, Int.ofNat 2265855, Int.negSucc 2536993, Int.ofNat 2592933, Int.negSucc 2242195,
    Int.ofNat 1554312, Int.negSucc 746058, Int.negSucc 36979, Int.ofNat 721486, Int.negSucc 1244994, Int.ofNat 1489505, Int.negSucc 1365087, Int.ofNat 932247,
    Int.negSucc 377022, Int.negSucc 113459, Int.ofNat 457734, Int.negSucc 638483, Int.ofNat 616861, Int.negSucc 391971, Int.ofNat 83818, Int.ofNat 143822,
    Int.negSucc 218648, Int.ofNat 180296, Int.negSucc 102453, Int.ofNat 31277, Int.ofNat 17376, Int.negSucc 39572, Int.ofNat 37574, Int.negSucc 21586,
    Int.ofNat 4976, Int.ofNat 4171, Int.negSucc 5739, Int.ofNat 3677, Int.negSucc 1391, Int.ofNat 142, Int.ofNat 227, Int.negSucc 206,
    Int.ofNat 110, Int.negSucc 44, Int.ofNat 13, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 414327761, Int.negSucc 802805899, Int.ofNat 728398718, Int.negSucc 613964480, Int.ofNat 474239617, Int.negSucc 328371914, Int.ofNat 198166861, Int.negSucc 100549275,
    Int.ofNat 41582763, Int.negSucc 13593342, Int.ofNat 3555186, Int.negSucc 359892, Int.negSucc 610678, Int.ofNat 1172713, Int.negSucc 1504831, Int.ofNat 1971377,
    Int.negSucc 2302690, Int.ofNat 2485800, Int.negSucc 2451458, Int.ofNat 2216437, Int.negSucc 1859914, Int.ofNat 1329126, Int.negSucc 694664, Int.negSucc 13277,
    Int.ofNat 634249, Int.negSucc 1096853, Int.ofNat 1353030, Int.negSucc 1373058, Int.ofNat 1169482, Int.negSucc 767979, Int.ofNat 275544, Int.ofNat 180017,
    Int.negSucc 492656, Int.ofNat 622493, Int.negSucc 584418, Int.ofNat 412026, Int.negSucc 161746, Int.negSucc 72591, Int.ofNat 204520, Int.negSucc 214911,
    Int.ofNat 149318, Int.negSucc 66710, Int.ofNat 2183, Int.ofNat 34092, Int.negSucc 43858, Int.ofNat 34306, Int.negSucc 16568, Int.ofNat 1492,
    Int.ofNat 5664, Int.negSucc 6044, Int.ofNat 3565, Int.negSucc 1231, Int.ofNat 31, Int.ofNat 288, Int.negSucc 237, Int.ofNat 123,
    Int.negSucc 49, Int.ofNat 15, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 46405502, Int.ofNat 88817903, Int.negSucc 78018906, Int.ofNat 61958391, Int.negSucc 44032679, Int.ofNat 26905800, Int.negSucc 13633079, Int.ofNat 4817869,
    Int.negSucc 459848, Int.negSucc 1505342, Int.ofNat 2011083, Int.negSucc 2340129, Int.ofNat 2294737, Int.negSucc 2344054, Int.ofNat 2174128, Int.negSucc 2011560,
    Int.ofNat 1680508, Int.negSucc 1266261, Int.ofNat 799805, Int.negSucc 255602, Int.negSucc 224574, Int.ofNat 717875, Int.negSucc 1056896, Int.ofNat 1284621,
    Int.negSucc 1308408, Int.ofNat 1170560, Int.negSucc 885533, Int.ofNat 501643, Int.negSucc 92735, Int.negSucc 271918, Int.ofNat 516641, Int.negSucc 608101,
    Int.ofNat 551663, Int.negSucc 389100, Int.ofNat 176304, Int.ofNat 28578, Int.negSucc 170472, Int.ofNat 217564, Int.negSucc 180876, Int.ofNat 103253,
    Int.negSucc 27823, Int.negSucc 22466, Int.ofNat 43947, Int.negSucc 42675, Int.ofNat 28196, Int.negSucc 10777, Int.negSucc 1732, Int.ofNat 6635,
    Int.negSucc 5935, Int.ofNat 3232, Int.negSucc 996, Int.negSucc 83, Int.ofNat 336, Int.negSucc 255, Int.ofNat 130, Int.negSucc 51,
    Int.ofNat 16, Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_ccc4_p8 : List (List Int) := [
  [
    Int.ofNat 3119857, Int.negSucc 5748163, Int.ofNat 4645519, Int.negSucc 2954917, Int.ofNat 1296429, Int.ofNat 210863, Int.negSucc 1158967, Int.ofNat 1698764,
    Int.negSucc 1818159, Int.ofNat 1774157, Int.negSucc 1605750, Int.ofNat 1381147, Int.negSucc 1117415, Int.ofNat 791736, Int.negSucc 463945, Int.ofNat 79793,
    Int.ofNat 266341, Int.negSucc 622960, Int.ofNat 892286, Int.negSucc 1111030, Int.ofNat 1204855, Int.negSucc 1203487, Int.ofNat 1068168, Int.negSucc 841730,
    Int.ofNat 531288, Int.negSucc 199087, Int.negSucc 123386, Int.ofNat 376781, Int.negSucc 534056, Int.ofNat 570487, Int.negSucc 496862, Int.ofNat 342821,
    Int.negSucc 154608, Int.negSucc 21020, Int.ofNat 147303, Int.negSucc 203270, Int.ofNat 189089, Int.negSucc 127621, Int.ofNat 53178, Int.ofNat 6275,
    Int.negSucc 38823, Int.ofNat 46262, Int.negSucc 36938, Int.ofNat 20480, Int.negSucc 5099, Int.negSucc 4292, Int.ofNat 7004, Int.negSucc 5461,
    Int.ofNat 2738, Int.negSucc 719, Int.negSucc 191, Int.ofNat 366, Int.negSucc 261, Int.ofNat 131, Int.negSucc 51, Int.ofNat 16,
    Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 141023, Int.negSucc 234715, Int.ofNat 377862, Int.negSucc 376026, Int.ofNat 517934, Int.negSucc 426000, Int.ofNat 469104, Int.negSucc 243324,
    Int.ofNat 203997, Int.ofNat 95240, Int.negSucc 170578, Int.ofNat 482842, Int.negSucc 572519, Int.ofNat 839462, Int.negSucc 916835, Int.ofNat 1074797,
    Int.negSucc 1098466, Int.ofNat 1097424, Int.negSucc 1025668, Int.ofNat 860867, Int.negSucc 681158, Int.ofNat 410062, Int.negSucc 166370, Int.negSucc 101091,
    Int.ofNat 307893, Int.negSucc 457139, Int.ofNat 526746, Int.negSucc 504920, Int.ofNat 415333, Int.negSucc 270069, Int.ofNat 109589, Int.ofNat 36440,
    Int.negSucc 140183, Int.ofNat 188394, Int.negSucc 181914, Int.ofNat 134645, Int.negSucc 69335, Int.ofNat 9372, Int.ofNat 30068, Int.negSucc 45465,
    Int.ofNat 42003, Int.negSucc 28306, Int.ofNat 12501, Int.negSucc 273, Int.negSucc 5940, Int.ofNat 6788, Int.negSucc 4711, Int.ofNat 2154,
    Int.negSucc 434, Int.negSucc 281, Int.ofNat 377, Int.negSucc 254, Int.ofNat 126, Int.negSucc 49, Int.ofNat 15, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 307689, Int.negSucc 764285, Int.ofNat 631385, Int.negSucc 798077, Int.ofNat 686554, Int.negSucc 872195, Int.ofNat 782136, Int.negSucc 971013,
    Int.ofNat 891029, Int.negSucc 1052836, Int.ofNat 969096, Int.negSucc 1069225, Int.ofNat 968984, Int.negSucc 976073, Int.ofNat 849237, Int.negSucc 748452,
    Int.ofNat 593166, Int.negSucc 401551, Int.ofNat 232123, Int.negSucc 4834, Int.negSucc 144569, Int.ofNat 328284, Int.negSucc 411482, Int.ofNat 483661,
    Int.negSucc 467336, Int.ofNat 412793, Int.negSucc 307719, Int.ofNat 178949, Int.negSucc 48415, Int.negSucc 64948, Int.ofNat 141982, Int.negSucc 175895,
    Int.ofNat 167834, Int.negSucc 128314, Int.ofNat 73045, Int.negSucc 18800, Int.negSucc 21334, Int.ofNat 41507, Int.negSucc 43381, Int.ofNat 33313,
    Int.negSucc 18701, Int.ofNat 5425, Int.ofNat 3229, Int.negSucc 6620, Int.ofNat 6089, Int.negSucc 3800, Int.ofNat 1552, Int.negSucc 174,
    Int.negSucc 344, Int.ofNat 370, Int.negSucc 238, Int.ofNat 116, Int.negSucc 45, Int.ofNat 14, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 415211, Int.ofNat 897557, Int.negSucc 825492, Int.ofNat 879506, Int.negSucc 807457, Int.ofNat 837569, Int.negSucc 765906, Int.ofNat 759973,
    Int.negSucc 684765, Int.ofNat 633197, Int.negSucc 548690, Int.ofNat 449525, Int.negSucc 351875, Int.ofNat 215322, Int.negSucc 107734, Int.negSucc 41760,
    Int.ofNat 144486, Int.negSucc 271662, Int.ofNat 343594, Int.negSucc 413120, Int.ofNat 426910, Int.negSucc 419155, Int.ofNat 363926, Int.negSucc 288647,
    Int.ofNat 185480, Int.negSucc 83096, Int.negSucc 18625, Int.ofNat 94990, Int.negSucc 146177, Int.ofNat 162263, Int.negSucc 149265, Int.ofNat 113413,
    Int.negSucc 66500, Int.ofNat 20163, Int.ofNat 16012, Int.negSucc 36752, Int.ofNat 41858, Int.negSucc 35259, Int.ofNat 22778, Int.negSucc 9834,
    Int.ofNat 22, Int.ofNat 5257, Int.negSucc 6446, Int.ofNat 5069, Int.negSucc 2847, Int.ofNat 996, Int.ofNat 37, Int.negSucc 377,
    Int.ofNat 347, Int.negSucc 214, Int.ofNat 102, Int.negSucc 40, Int.ofNat 12, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 134913, Int.negSucc 213153, Int.ofNat 254353, Int.negSucc 178159, Int.ofNat 207690, Int.negSucc 109578, Int.ofNat 129824, Int.negSucc 11502,
    Int.ofNat 23268, Int.ofNat 106960, Int.negSucc 103487, Int.ofNat 229554, Int.negSucc 232803, Int.ofNat 332692, Int.negSucc 337329, Int.ofNat 389079,
    Int.negSucc 385040, Int.ofNat 376096, Int.negSucc 351553, Int.ofNat 287454, Int.negSucc 236652, Int.ofNat 142940, Int.negSucc 75111, Int.negSucc 11485,
    Int.ofNat 71226, Int.negSucc 119555, Int.ofNat 144219, Int.negSucc 143957, Int.ofNat 126339, Int.negSucc 92298, Int.ofNat 53089, Int.negSucc 14942,
    Int.negSucc 14994, Int.ofNat 33115, Int.negSucc 38859, Int.ofNat 34586, Int.negSucc 24414, Int.ofNat 12718, Int.negSucc 2863, Int.negSucc 3412,
    Int.ofNat 5941, Int.negSucc 5648, Int.ofNat 3907, Int.negSucc 1955, Int.ofNat 529, Int.ofNat 190, Int.negSucc 380, Int.ofNat 312,
    Int.negSucc 185, Int.ofNat 87, Int.negSucc 33, Int.ofNat 10, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 98801, Int.negSucc 289627, Int.ofNat 206227, Int.negSucc 303851, Int.ofNat 230433, Int.negSucc 328312, Int.ofNat 265040, Int.negSucc 355064,
    Int.ofNat 301086, Int.negSucc 372682, Int.ofNat 326077, Int.negSucc 367916, Int.ofNat 325730, Int.negSucc 329129, Int.ofNat 287962, Int.negSucc 251396,
    Int.ofNat 208931, Int.negSucc 141715, Int.ofNat 98991, Int.negSucc 21216, Int.negSucc 15701, Int.ofNat 79133, Int.negSucc 100412, Int.ofNat 130488,
    Int.negSucc 128198, Int.ofNat 121584, Int.negSucc 97313, Int.ofNat 68023, Int.negSucc 35469, Int.ofNat 5767, Int.ofNat 17149, Int.negSucc 31003,
    Int.ofNat 35473, Int.negSucc 32148, Int.ofNat 23850, Int.negSucc 13790, Int.ofNat 4702, Int.ofNat 1729, Int.negSucc 5009, Int.ofNat 5604,
    Int.negSucc 4503, Int.ofNat 2768, Int.negSucc 1197, Int.ofNat 174, Int.ofNat 281, Int.negSucc 358, Int.ofNat 269, Int.negSucc 154,
    Int.ofNat 71, Int.negSucc 27, Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 128628, Int.ofNat 293347, Int.negSucc 256356, Int.ofNat 287020, Int.negSucc 252436, Int.ofNat 272518, Int.negSucc 242077, Int.ofNat 246739,
    Int.negSucc 220438, Int.ofNat 206556, Int.negSucc 182839, Int.ofNat 150616, Int.negSucc 127193, Int.ofNat 81384, Int.negSucc 56827, Int.ofNat 6662,
    Int.ofNat 17659, Int.negSucc 60578, Int.ofNat 79564, Int.negSucc 105133, Int.ofNat 111672, Int.negSucc 115391, Int.ofNat 105095, Int.negSucc 90220,
    Int.ofNat 66348, Int.negSucc 42698, Int.ofNat 16298, Int.ofNat 4065, Int.negSucc 20873, Int.ofNat 29516, Int.negSucc 32024, Int.ofNat 28639,
    Int.negSucc 21648, Int.ofNat 13205, Int.negSucc 5328, Int.negSucc 613, Int.ofNat 4059, Int.negSucc 5184, Int.ofNat 4646, Int.negSucc 3269,
    Int.ofNat 1773, Int.negSucc 610, Int.negSucc 63, Int.ofNat 318, Int.negSucc 319, Int.ofNat 222, Int.negSucc 123, Int.ofNat 56,
    Int.negSucc 21, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 51782, Int.negSucc 75253, Int.ofNat 99025, Int.negSucc 64947, Int.ofNat 85308, Int.negSucc 44857, Int.ofNat 62337, Int.negSucc 16364,
    Int.ofNat 30693, Int.ofNat 17771, Int.negSucc 7465, Int.ofNat 53020, Int.negSucc 47523, Int.ofNat 83224, Int.negSucc 82195, Int.ofNat 101642,
    Int.negSucc 102735, Int.ofNat 102927, Int.negSucc 102030, Int.ofNat 85534, Int.negSucc 78815, Int.ofNat 53508, Int.negSucc 40533, Int.ofNat 16357,
    Int.negSucc 1669, Int.negSucc 13839, Int.ofNat 23301, Int.negSucc 27790, Int.ofNat 28273, Int.negSucc 24337, Int.ofNat 18385, Int.negSucc 11369,
    Int.ofNat 4866, Int.ofNat 199, Int.negSucc 3352, Int.ofNat 4635, Int.negSucc 4466, Int.ofNat 3441, Int.negSucc 2141, Int.ofNat 990,
    Int.negSucc 202, Int.negSucc 199, Int.ofNat 312, Int.negSucc 268, Int.ofNat 176, Int.negSucc 95, Int.ofNat 43, Int.negSucc 16,
    Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc4_p9 : List (List Int) := [
  [
    Int.ofNat 12734, Int.negSucc 70143, Int.ofNat 28589, Int.negSucc 74616, Int.ofNat 37514, Int.negSucc 82467, Int.ofNat 50863, Int.negSucc 91539,
    Int.ofNat 66177, Int.negSucc 98781, Int.ofNat 79899, Int.negSucc 100701, Int.ofNat 87749, Int.negSucc 94229, Int.ofNat 85725, Int.negSucc 77888,
    Int.ofNat 71712, Int.negSucc 52919, Int.ofNat 47167, Int.negSucc 23716, Int.ofNat 17800, Int.ofNat 3047, Int.negSucc 7890, Int.ofNat 20748,
    Int.negSucc 22356, Int.ofNat 25827, Int.negSucc 23151, Int.ofNat 19842, Int.negSucc 14357, Int.ofNat 8810, Int.negSucc 3632, Int.negSucc 381,
    Int.ofNat 2966, Int.negSucc 4119, Int.ofNat 4110, Int.negSucc 3352, Int.ofNat 2276, Int.negSucc 1233, Int.ofNat 435, Int.ofNat 47,
    Int.negSucc 254, Int.ofNat 278, Int.negSucc 215, Int.ofNat 134, Int.negSucc 70, Int.ofNat 31, Int.negSucc 11, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 29617, Int.ofNat 80762, Int.negSucc 59786, Int.ofNat 79843, Int.negSucc 61091, Int.ofNat 77483, Int.negSucc 62130, Int.ofNat 72784,
    Int.negSucc 61353, Int.ofNat 64771, Int.negSucc 56996, Int.ofNat 52817, Int.negSucc 47681, Int.ofNat 37119, Int.negSucc 33211, Int.ofNat 19048,
    Int.negSucc 15269, Int.ofNat 1173, Int.ofNat 2516, Int.negSucc 13220, Int.ofNat 15645, Int.negSucc 21156, Int.ofNat 20809, Int.negSucc 21302,
    Int.ofNat 17835, Int.negSucc 15011, Int.ofNat 9963, Int.negSucc 6150, Int.ofNat 1918, Int.ofNat 854, Int.negSucc 2849, Int.ofNat 3683,
    Int.negSucc 3681, Int.ofNat 3088, Int.negSucc 2213, Int.ofNat 1319, Int.negSucc 583, Int.ofNat 87, Int.ofNat 173, Int.negSucc 254,
    Int.ofNat 230, Int.negSucc 164, Int.ofNat 98, Int.negSucc 50, Int.ofNat 22, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 19024, Int.negSucc 32307, Int.ofNat 37181, Int.negSucc 29924, Int.ofNat 34495, Int.negSucc 25225, Int.ofNat 29786, Int.negSucc 18425,
    Int.ofNat 22883, Int.negSucc 10011, Int.ofNat 13881, Int.negSucc 841, Int.ofNat 3425, Int.ofNat 7871, Int.negSucc 7098, Int.ofNat 14734,
    Int.negSucc 15662, Int.ofNat 18528, Int.negSucc 20169, Int.ofNat 18599, Int.negSucc 19449, Int.ofNat 15157, Int.negSucc 14160, Int.ofNat 9372,
    Int.negSucc 6809, Int.ofNat 3158, Int.negSucc 495, Int.negSucc 1447, Int.ofNat 2843, Int.negSucc 3273, Int.ofNat 3233, Int.negSucc 2717,
    Int.ofNat 2007, Int.negSucc 1267, Int.ofNat 632, Int.negSucc 173, Int.negSucc 98, Int.ofNat 213, Int.negSucc 222, Int.ofNat 178,
    Int.negSucc 119, Int.ofNat 69, Int.negSucc 34, Int.ofNat 15, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5455, Int.negSucc 5737, Int.negSucc 9920, Int.negSucc 7209, Int.negSucc 7020, Int.negSucc 9898, Int.negSucc 2453, Int.negSucc 13297,
    Int.ofNat 3294, Int.negSucc 16677, Int.ofNat 9431, Int.negSucc 19187, Int.ofNat 14858, Int.negSucc 20032, Int.ofNat 18344, Int.negSucc 18721,
    Int.ofNat 18878, Int.negSucc 15284, Int.ofNat 16150, Int.negSucc 10355, Int.ofNat 10911, Int.negSucc 5037, Int.ofNat 4873, Int.negSucc 551,
    Int.ofNat 2, Int.ofNat 2196, Int.negSucc 2492, Int.ofNat 2976, Int.negSucc 2712, Int.ofNat 2303, Int.negSucc 1709, Int.ofNat 1114,
    Int.negSucc 593, Int.ofNat 201, Int.ofNat 47, Int.negSucc 171, Int.ofNat 201, Int.negSucc 177, Int.ofNat 130, Int.negSucc 83,
    Int.ofNat 46, Int.negSucc 23, Int.ofNat 9, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1575, Int.ofNat 16081, Int.negSucc 3695, Int.ofNat 16400, Int.negSucc 5240, Int.ofNat 16862, Int.negSucc 7513, Int.ofNat 17151,
    Int.negSucc 10048, Int.ofNat 16879, Int.negSucc 12210, Int.ofNat 15696, Int.negSucc 13299, Int.ofNat 13419, Int.negSucc 12755, Int.ofNat 10142,
    Int.negSucc 10430, Int.ofNat 6270, Int.negSucc 6778, Int.ofNat 2454, Int.negSucc 2803, Int.negSucc 591, Int.ofNat 342, Int.negSucc 2328,
    Int.ofNat 1941, Int.negSucc 2643, Int.ofNat 2048, Int.negSucc 1939, Int.ofNat 1319, Int.negSucc 929, Int.ofNat 488, Int.negSucc 183,
    Int.negSucc 26, Int.ofNat 138, Int.negSucc 176, Int.ofNat 165, Int.negSucc 130, Int.ofNat 90, Int.negSucc 55, Int.ofNat 30,
    Int.negSucc 14, Int.ofNat 6, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3036, Int.negSucc 10837, Int.ofNat 6189, Int.negSucc 10604, Int.ofNat 6495, Int.negSucc 10088, Int.ofNat 6852, Int.negSucc 9215,
    Int.ofNat 7048, Int.negSucc 7926, Int.ofNat 6830, Int.negSucc 6231, Int.ofNat 5990, Int.negSucc 4241, Int.ofNat 4468, Int.negSucc 2171,
    Int.ofNat 2459, Int.negSucc 294, Int.ofNat 415, Int.ofNat 1122, Int.negSucc 1114, Int.ofNat 1889, Int.negSucc 1764, Int.ofNat 1954,
    Int.negSucc 1574, Int.ofNat 1459, Int.negSucc 948, Int.ofNat 735, Int.negSucc 335, Int.ofNat 151, Int.ofNat 33, Int.negSucc 117,
    Int.ofNat 153, Int.negSucc 148, Int.ofNat 123, Int.negSucc 90, Int.ofNat 59, Int.negSucc 35, Int.ofNat 18, Int.negSucc 9,
    Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2234, Int.ofNat 3506, Int.negSucc 4374, Int.ofNat 3212, Int.negSucc 4082, Int.ofNat 2645, Int.negSucc 3572, Int.ofNat 1854,
    Int.negSucc 2827, Int.ofNat 921, Int.negSucc 1857, Int.negSucc 30, Int.negSucc 727, Int.negSucc 862, Int.ofNat 418, Int.negSucc 1446,
    Int.ofNat 1368, Int.negSucc 1709, Int.ofNat 1904, Int.negSucc 1655, Int.ofNat 1907, Int.negSucc 1354, Int.ofNat 1452, Int.negSucc 912,
    Int.ofNat 802, Int.negSucc 450, Int.ofNat 252, Int.negSucc 86, Int.negSucc 48, Int.ofNat 101, Int.negSucc 134, Int.ofNat 129,
    Int.negSucc 111, Int.ofNat 84, Int.negSucc 59, Int.ofNat 37, Int.negSucc 21, Int.ofNat 11, Int.negSucc 5, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1196, Int.ofNat 544, Int.ofNat 2257, Int.ofNat 724, Int.ofNat 1859, Int.ofNat 1048, Int.ofNat 1228, Int.ofNat 1447,
    Int.ofNat 425, Int.ofNat 1826, Int.negSucc 450, Int.ofNat 2086, Int.negSucc 1261, Int.ofNat 2146, Int.negSucc 1850, Int.ofNat 1973,
    Int.negSucc 2084, Int.ofNat 1599, Int.negSucc 1917, Int.ofNat 1112, Int.negSucc 1431, Int.ofNat 624, Int.negSucc 818, Int.ofNat 233,
    Int.negSucc 296, Int.negSucc 10, Int.ofNat 7, Int.negSucc 111, Int.ofNat 107, Int.negSucc 114, Int.ofNat 95, Int.negSucc 75,
    Int.ofNat 54, Int.negSucc 36, Int.ofNat 22, Int.negSucc 12, Int.ofNat 6, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def st_LHB_ccc4_M : List (List Int) := st_LHB_ccc4_p0 ++ st_LHB_ccc4_p1 ++ st_LHB_ccc4_p2 ++ st_LHB_ccc4_p3 ++ st_LHB_ccc4_p4 ++ st_LHB_ccc4_p5 ++ st_LHB_ccc4_p6 ++ st_LHB_ccc4_p7 ++ st_LHB_ccc4_p8 ++ st_LHB_ccc4_p9
def st_LHB_ccc4 : List (List Int) × Nat := (st_LHB_ccc4_M, 963124514963932271)
private theorem cert_LHB_ccc4_s0 :
    bsCheckConv80Slice (bsPrepC2 false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 0 (st_LHB_ccc4).1 962578241489118674 = true := by decide +kernel
private theorem cert_LHB_ccc4_s1 :
    bsCheckConv80Slice (bsPrepC2 false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 16 (st_LHB_ccc4).1 52316255013629 = true := by decide +kernel
private theorem cert_LHB_ccc4_s2 :
    bsCheckConv80Slice (bsPrepC2 false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 32 (st_LHB_ccc4).1 798219414003 = true := by decide +kernel
private theorem cert_LHB_ccc4_s3 :
    bsCheckConv80Slice (bsPrepC2 false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 48 (st_LHB_ccc4).1 61762179425 = true := by decide +kernel
private theorem cert_LHB_ccc4_s4 :
    bsCheckConv80Slice (bsPrepC2 false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 64 (st_LHB_ccc4).1 562340 = true := by decide +kernel
private theorem cert_LHB_ccc4_sj :
    bsCheckConv80Join (bsPrepC2 false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) st_LHB_ccc4 962578241489118674 52316255013629 798219414003 61762179425 562340 = true := by decide +kernel

theorem cert_LHB_ccc4 :
    bTube2DEq (fStageC2Chunk false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs)
      st_LHB_ccc4 = true :=
  cert_fStageC2Chunk_split5 false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs st_LHB_ccc4
    962578241489118674 52316255013629 798219414003 61762179425 562340 cert_LHB_ccc4_s0 cert_LHB_ccc4_s1 cert_LHB_ccc4_s2 cert_LHB_ccc4_s3 cert_LHB_ccc4_s4 cert_LHB_ccc4_sj

end TruthMines.UnconditionalPrimeGaps
