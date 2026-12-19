import TruthMines.UnconditionalPrimeGaps.Probe12SurrHH_Cd_l3a2

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def cd_HH_l3a_c3_fst_p0 : List (List Int) := [
  [
    Int.negSucc 132142782852377, Int.ofNat 136075056880030, Int.ofNat 101724100270200, Int.negSucc 191358681424232, Int.ofNat 78574795262219, Int.ofNat 58386245692807, Int.negSucc 76835609058997, Int.ofNat 17900549540501,
    Int.ofNat 21652416470375, Int.negSucc 20365722506827, Int.ofNat 7438846279874, Int.negSucc 849396046393, Int.negSucc 367584285020, Int.ofNat 207011883455, Int.negSucc 36789339053, Int.ofNat 12169604245,
    Int.negSucc 12285262316, Int.negSucc 15456345168, Int.ofNat 6094621897, Int.ofNat 12639974614, Int.negSucc 961640336, Int.negSucc 5985280507, Int.negSucc 605470293, Int.ofNat 1843594656,
    Int.ofNat 375326710, Int.negSucc 413832755, Int.negSucc 67042197, Int.ofNat 122613842, Int.ofNat 4796464, Int.negSucc 67261536, Int.negSucc 24474132, Int.ofNat 28717142,
    Int.ofNat 31151171, Int.negSucc 1156199, Int.negSucc 22228405, Int.negSucc 10028617, Int.ofNat 11988092, Int.ofNat 11021515, Int.negSucc 5884701, Int.negSucc 8739930,
    Int.ofNat 3645117, Int.ofNat 5994318, Int.negSucc 3312193, Int.negSucc 3159695, Int.ofNat 3012104, Int.ofNat 739173, Int.negSucc 2128375, Int.ofNat 743236,
    Int.ofNat 646122, Int.negSucc 772615, Int.ofNat 269255, Int.ofNat 103841, Int.negSucc 94936, Int.negSucc 61869, Int.ofNat 233247, Int.negSucc 317542
],
  [
    Int.ofNat 147624976533010, Int.negSucc 143298172917338, Int.negSucc 125259807487125, Int.ofNat 205792801963961, Int.negSucc 67943913820645, Int.negSucc 70621492892458, Int.ofNat 74788210355746, Int.negSucc 10206110848943,
    Int.negSucc 24610407991241, Int.ofNat 18832131950046, Int.negSucc 5353936214081, Int.negSucc 217131808870, Int.ofNat 699684068739, Int.negSucc 275916087167, Int.ofNat 48599537654, Int.negSucc 12388414612,
    Int.ofNat 11221977182, Int.ofNat 13271985530, Int.negSucc 6003288637, Int.negSucc 10698732249, Int.ofNat 1291912596, Int.ofNat 4943025871, Int.ofNat 333447925, Int.negSucc 1426562278,
    Int.negSucc 247470790, Int.ofNat 261538830, Int.ofNat 13359316, Int.negSucc 64099844, Int.ofNat 25499742, Int.ofNat 46709590, Int.ofNat 4019565, Int.negSucc 25362372,
    Int.negSucc 18741413, Int.ofNat 4106262, Int.ofNat 15885365, Int.ofNat 6153113, Int.negSucc 9101561, Int.negSucc 8050419, Int.ofNat 4579804, Int.ofNat 6766955,
    Int.negSucc 2951466, Int.negSucc 4718625, Int.ofNat 2765654, Int.ofNat 2475771, Int.negSucc 2480113, Int.negSucc 538635, Int.ofNat 1711677, Int.negSucc 647403,
    Int.negSucc 500586, Int.ofNat 617848, Int.negSucc 230923, Int.negSucc 74667, Int.ofNat 40525, Int.ofNat 142899, Int.negSucc 370432, Int.ofNat 505436
],
  [
    Int.ofNat 186604466894177, Int.negSucc 184797276739024, Int.negSucc 153461148454166, Int.ofNat 263504976994819, Int.negSucc 94237178360321, Int.negSucc 87000927294975, Int.ofNat 99195281707354, Int.negSucc 17034120855422,
    Int.negSucc 30921634895639, Int.ofNat 25449044305952, Int.negSucc 8010083293483, Int.ofNat 215683249520, Int.ofNat 762987964296, Int.negSucc 329811880911, Int.ofNat 58361249109, Int.negSucc 16208954932,
    Int.ofNat 14962898644, Int.ofNat 18259837025, Int.negSucc 7574387096, Int.negSucc 14677167365, Int.ofNat 1288309908, Int.ofNat 6743316914, Int.ofNat 676192994, Int.negSucc 1926783612,
    Int.negSucc 408562609, Int.ofNat 350558272, Int.ofNat 37313028, Int.negSucc 89817937, Int.ofNat 26910013, Int.ofNat 65911618, Int.ofNat 10743593, Int.negSucc 34490012,
    Int.negSucc 28803883, Int.ofNat 4354862, Int.ofNat 23261805, Int.ofNat 9674026, Int.negSucc 13076246, Int.negSucc 11912093, Int.ofNat 6515380, Int.ofNat 9830665,
    Int.negSucc 4152578, Int.negSucc 6820391, Int.ofNat 3880249, Int.ofNat 3594436, Int.negSucc 3516699, Int.negSucc 809806, Int.ofNat 2447823, Int.negSucc 896549,
    Int.negSucc 730093, Int.ofNat 884450, Int.negSucc 320388, Int.negSucc 114787, Int.ofNat 78504, Int.ofNat 158204, Int.negSucc 443100, Int.ofNat 606700
],
  [
    Int.negSucc 213475233291435, Int.ofNat 220382242122073, Int.ofNat 163591096055431, Int.negSucc 309631326390781, Int.ofNat 128181371980796, Int.ofNat 93982094305905, Int.negSucc 124816312287181, Int.ofNat 29525034666700,
    Int.ofNat 34960656033432, Int.negSucc 33151580807486, Int.ofNat 12204934946637, Int.negSucc 1446052435938, Int.negSucc 575516251501, Int.ofNat 331698507230, Int.negSucc 58887344760, Int.ofNat 19733476546,
    Int.negSucc 20139931189, Int.negSucc 25348970532, Int.ofNat 10018250469, Int.ofNat 20794957149, Int.negSucc 1596395404, Int.negSucc 9892477780, Int.negSucc 993078811, Int.ofNat 3073260683,
    Int.ofNat 626472172, Int.negSucc 699895218, Int.negSucc 119780448, Int.ofNat 206739932, Int.ofNat 12949414, Int.negSucc 110729509, Int.negSucc 41924979, Int.ofNat 46662620,
    Int.ofNat 51513593, Int.negSucc 1650759, Int.negSucc 36518200, Int.negSucc 16489973, Int.ofNat 19681078, Int.ofNat 18029039, Int.negSucc 9674395, Int.negSucc 14269705,
    Int.ofNat 5986497, Int.ofNat 9780418, Int.negSucc 5420544, Int.negSucc 5149278, Int.ofNat 4920324, Int.ofNat 1200880, Int.negSucc 3475362, Int.ofNat 1214548,
    Int.ofNat 1053560, Int.negSucc 1262979, Int.ofNat 440147, Int.ofNat 169396, Int.negSucc 158263, Int.negSucc 92809, Int.ofNat 364594, Int.negSucc 496159
],
  [
    Int.ofNat 41003214598654, Int.negSucc 32363756181048, Int.negSucc 44690693596094, Int.ofNat 50316252513469, Int.negSucc 1916065623055, Int.negSucc 24220737241578, Int.ofNat 11317625787144, Int.ofNat 5550571978290,
    Int.negSucc 7211297439392, Int.ofNat 1890344331203, Int.ofNat 1035923388974, Int.negSucc 1055581278479, Int.ofNat 440977657994, Int.negSucc 115028333668, Int.ofNat 19764848061, Int.negSucc 2358534840,
    Int.ofNat 1381118237, Int.ofNat 577996279, Int.negSucc 1467762472, Int.negSucc 476389699, Int.ofNat 878967677, Int.ofNat 229895111, Int.negSucc 336695887, Int.negSucc 56123371,
    Int.ofNat 101406687, Int.negSucc 11446370, Int.negSucc 38309633, Int.ofNat 16002655, Int.ofNat 22520863, Int.negSucc 5036847, Int.negSucc 13331053, Int.negSucc 1701895,
    Int.ofNat 6442335, Int.ofNat 3104436, Int.negSucc 2506109, Int.negSucc 2345078, Int.ofNat 832817, Int.ofNat 1359169, Int.negSucc 273782, Int.negSucc 719734,
    Int.ofNat 63447, Int.ofNat 422007, Int.negSucc 13805, Int.negSucc 249850, Int.ofNat 79104, Int.ofNat 111378, Int.negSucc 100870, Int.negSucc 23295,
    Int.ofNat 57235, Int.negSucc 38555, Int.negSucc 5945, Int.ofNat 18699, Int.negSucc 43969, Int.ofNat 91042, Int.negSucc 168593, Int.ofNat 227714
],
  [
    Int.ofNat 248660320017173, Int.negSucc 247763825553575, Int.negSucc 202480696234943, Int.ofNat 352517669345816, Int.negSucc 129013911678879, Int.negSucc 114998017716656, Int.ofNat 134097412544268, Int.negSucc 24395345303851,
    Int.negSucc 41132101054536, Int.ofNat 34591733934646, Int.negSucc 11186319990778, Int.ofNat 489526554901, Int.ofNat 966612969700, Int.negSucc 431769487762, Int.ofNat 76467048648, Int.negSucc 21800979558,
    Int.ofNat 20399771828, Int.ofNat 25038426389, Int.negSucc 10277522285, Int.negSucc 20176001289, Int.ofNat 1716861318, Int.ofNat 9312297896, Int.ofNat 940606453, Int.negSucc 2694232544,
    Int.negSucc 567962196, Int.ofNat 510770885, Int.ofNat 60000997, Int.negSucc 135742647, Int.ofNat 29657141, Int.ofNat 93682541, Int.ofNat 18980711, Int.negSucc 47229200,
    Int.negSucc 41447584, Int.ofNat 5255942, Int.ofNat 32651580, Int.ofNat 13815898, Int.negSucc 18205057, Int.negSucc 16631695, Int.ofNat 9041439, Int.ofNat 13623510,
    Int.negSucc 5732169, Int.negSucc 9432121, Int.ofNat 5332283, Int.ofNat 4972448, Int.negSucc 4838033, Int.negSucc 1129459, Int.ofNat 3377481, Int.negSucc 1225723,
    Int.negSucc 1011209, Int.ofNat 1221160, Int.negSucc 439075, Int.negSucc 159729, Int.ofNat 115882, Int.ofNat 196847, Int.negSucc 568372, Int.ofNat 777745
],
  [
    Int.negSucc 157589411173898, Int.ofNat 162366495667596, Int.ofNat 121182713235137, Int.negSucc 228244097674174, Int.ofNat 93853530779922, Int.ofNat 69583514847711, Int.negSucc 91700980133360, Int.ofNat 21397431448571,
    Int.ofNat 25842812691927, Int.negSucc 24332082708019, Int.ofNat 8899611359938, Int.negSucc 1023781197156, Int.negSucc 435661883710, Int.ofNat 246792632302, Int.negSucc 43590882446, Int.ofNat 14502978288,
    Int.negSucc 15121143748, Int.negSucc 18868965615, Int.ofNat 7713135615, Int.ofNat 15619212974, Int.negSucc 1377926442, Int.negSucc 7531181240, Int.negSucc 671107387, Int.ofNat 2396597515,
    Int.ofNat 466034726, Int.negSucc 565887743, Int.negSucc 102395411, Int.ofNat 164767706, Int.ofNat 17117247, Int.negSucc 82852236, Int.negSucc 33171470, Int.ofNat 34026628,
    Int.ofNat 38290418, Int.negSucc 1136199, Int.negSucc 26891931, Int.negSucc 11998480, Int.ofNat 14525492, Int.ofNat 13079438, Int.negSucc 7182838, Int.negSucc 10340680,
    Int.ofNat 4444807, Int.ofNat 7083078, Int.negSucc 3989402, Int.negSucc 3712580, Int.ofNat 3592513, Int.ofNat 851155, Int.negSucc 2529256, Int.ofNat 893650,
    Int.ofNat 759890, Int.negSucc 921673, Int.ofNat 324010, Int.ofNat 120642, Int.negSucc 115884, Int.negSucc 63749, Int.ofNat 256325, Int.negSucc 347791
],
  [
    Int.negSucc 49336924392190, Int.ofNat 61675575321920, Int.ofNat 23513852029115, Int.negSucc 81455373138974, Int.ofNat 54126183367971, Int.ofNat 15068063735142, Int.negSucc 42514122159727, Int.ofNat 18946695325962,
    Int.ofNat 7531683127697, Int.negSucc 12485426551767, Int.ofNat 6465288239415, Int.negSucc 1771963269916, Int.ofNat 223236888317, Int.ofNat 21071475897, Int.negSucc 4600477808, Int.ofNat 6161704899,
    Int.negSucc 6971781264, Int.negSucc 10226561969, Int.ofNat 2335097221, Int.ofNat 8221146169, Int.ofNat 589526626, Int.negSucc 3770608123, Int.negSucc 948361013, Int.ofNat 1095611818,
    Int.ofNat 416497725, Int.negSucc 232484638, Int.negSucc 86868147, Int.ofNat 78366741, Int.ofNat 19748292, Int.negSucc 47051739, Int.negSucc 27166609, Int.ofNat 18068093,
    Int.ofNat 27303847, Int.ofNat 2153424, Int.negSucc 17919963, Int.negSucc 9444454, Int.ofNat 9209282, Int.ofNat 9287785, Int.negSucc 4384904, Int.negSucc 7050437,
    Int.ofNat 2626441, Int.ofNat 4772559, Int.negSucc 2379400, Int.negSucc 2554374, Int.ofNat 2254724, Int.ofNat 656878, Int.negSucc 1637188, Int.ofNat 509068,
    Int.ofNat 529055, Int.negSucc 595493, Int.ofNat 185319, Int.ofNat 98460, Int.negSucc 116451, Int.ofNat 45961, Int.ofNat 6294, Int.negSucc 13842
]
]

private def cd_HH_l3a_c3_fst_p1 : List (List Int) := [
  [
    Int.ofNat 270365688222966, Int.negSucc 268727258155054, Int.negSucc 221032372146318, Int.ofNat 382658507944725, Int.negSucc 138740394150796, Int.negSucc 125449797809308, Int.ofNat 144940435007630, Int.negSucc 25755742134608,
    Int.negSucc 44766393796404, Int.ofNat 37315118213801, Int.negSucc 11936899231017, Int.ofNat 443032996111, Int.ofNat 1073064964973, Int.negSucc 473067894409, Int.ofNat 83617662299, Int.negSucc 23579576674,
    Int.ofNat 22261615721, Int.ofNat 27129731574, Int.negSucc 11435143384, Int.negSucc 21968881250, Int.ofNat 2097924632, Int.ofNat 10226049806, Int.ofNat 912712598, Int.negSucc 3014380064,
    Int.negSucc 592458461, Int.ofNat 596903697, Int.ofNat 68641218, Int.negSucc 160053685, Int.ofNat 27282293, Int.ofNat 103511964, Int.ofNat 22351805, Int.negSucc 51037118,
    Int.negSucc 45116260, Int.ofNat 5657178, Int.ofNat 35259222, Int.ofNat 14782472, Int.negSucc 19657458, Int.negSucc 17772243, Int.ofNat 9781950, Int.ofNat 14549252,
    Int.negSucc 6197253, Int.negSucc 10070667, Int.ofNat 5738187, Int.ofNat 5297923, Int.negSucc 5184599, Int.negSucc 1193808, Int.ofNat 3615425, Int.negSucc 1319018,
    Int.negSucc 1077067, Int.ofNat 1308336, Int.negSucc 473103, Int.negSucc 167780, Int.ofNat 121586, Int.ofNat 212100, Int.negSucc 608268, Int.ofNat 830604
],
  [
    Int.negSucc 79882539227050, Int.ofNat 80539686749069, Int.ofNat 63760705873417, Int.negSucc 114023472808700, Int.ofNat 43493621482845, Int.ofNat 36373847901028, Int.negSucc 44193011129508, Int.ofNat 8801886637648,
    Int.ofNat 13217500137901, Int.negSucc 11547543452832, Int.ofNat 3911125930991, Int.negSucc 281842958543, Int.negSucc 279569830727, Int.ofNat 134620921197, Int.negSucc 23345557796, Int.ofNat 7071216867,
    Int.negSucc 7756224965, Int.negSucc 9277693824, Int.ofNat 4351807485, Int.ofNat 7904527655, Int.negSucc 1079805354, Int.negSucc 3970934471, Int.negSucc 180903709, Int.ofNat 1349494816,
    Int.ofNat 216536913, Int.negSucc 345315985, Int.negSucc 67028465, Int.ofNat 95064104, Int.ofNat 17504783, Int.negSucc 40194569, Int.negSucc 17530805, Int.ofNat 15625372,
    Int.ofNat 17699301, Int.negSucc 810756, Int.negSucc 12301053, Int.negSucc 5094503, Int.ofNat 6769641, Int.ofNat 5649559, Int.negSucc 3436925, Int.negSucc 4495399,
    Int.ofNat 2141571, Int.ofNat 3081412, Int.negSucc 1871187, Int.negSucc 1583763, Int.ofNat 1629505, Int.ofNat 331326, Int.negSucc 1127395, Int.ofNat 422276,
    Int.ofNat 323889, Int.negSucc 414824, Int.ofNat 152953, Int.ofNat 47760, Int.negSucc 47963, Int.negSucc 34140, Int.ofNat 122513, Int.negSucc 164477
],
  [
    Int.negSucc 132304198551720, Int.ofNat 145307833114690, Int.ofNat 89786992692937, Int.negSucc 199952938366393, Int.ofNat 99358599668671, Int.ofNat 52843982392378, Int.negSucc 88473777151630, Int.ofNat 28162243527337,
    Int.ofNat 21213281575301, Int.negSucc 24461790601814, Int.ofNat 10524602407444, Int.negSucc 2064154618091, Int.negSucc 67378112826, Int.ofNat 160197041865, Int.negSucc 29245405072, Int.ofNat 13600527170,
    Int.negSucc 14031568708, Int.negSucc 19052558326, Int.ofNat 5742543701, Int.ofNat 15335686713, Int.ofNat 167933676, Int.negSucc 7044052632, Int.negSucc 1383620052, Int.ofNat 2028729375,
    Int.ofNat 659439031, Int.negSucc 399309319, Int.negSucc 120872839, Int.ofNat 119424144, Int.ofNat 11815253, Int.negSucc 77543295, Int.negSucc 33971532, Int.ofNat 33991830,
    Int.ofNat 41782828, Int.ofNat 475481, Int.negSucc 29375300, Int.negSucc 14370883, Int.ofNat 15626489, Int.ofNat 15188797, Int.negSucc 7591237, Int.negSucc 11880368,
    Int.ofNat 4662790, Int.ofNat 8114340, Int.negSucc 4271005, Int.negSucc 4314326, Int.ofNat 3972332, Int.ofNat 1054646, Int.negSucc 2833191, Int.ofNat 942915,
    Int.ofNat 887949, Int.negSucc 1029244, Int.ofNat 339947, Int.ofNat 157378, Int.negSucc 163288, Int.negSucc 15027, Int.ofNat 193506, Int.negSucc 271848
],
  [
    Int.ofNat 245158062439717, Int.negSucc 242898796091978, Int.negSucc 201441408571056, Int.ofNat 346228752517754, Int.negSucc 123995054367259, Int.negSucc 114238591702340, Int.ofNat 130404910113048, Int.negSucc 22438596344767,
    Int.negSucc 40653618128828, Int.ofNat 33492861125920, Int.negSucc 10560071128733, Int.ofNat 297357594667, Int.ofNat 998822971429, Int.negSucc 433324949629, Int.ofNat 76295546926, Int.negSucc 21220175738,
    Int.ofNat 20475840089, Int.ofNat 24653656803, Int.negSucc 10882278779, Int.negSucc 20175227773, Int.ofNat 2297782525, Int.ofNat 9556428847, Int.ofNat 658947312, Int.negSucc 2921723160,
    Int.negSucc 508047482, Int.ofNat 625081937, Int.ofNat 74067021, Int.negSucc 169805263, Int.ofNat 13911655, Int.ofNat 97597407, Int.ofNat 24303761, Int.negSucc 45907462,
    Int.negSucc 41619531, Int.ofNat 4922493, Int.ofNat 31902713, Int.ofNat 13169746, Int.negSucc 17771865, Int.negSucc 15731178, Int.ofNat 8881497, Int.ofNat 12847266,
    Int.negSucc 5615368, Int.negSucc 8884741, Int.ofNat 5144733, Int.ofNat 4652346, Int.negSucc 4608145, Int.negSucc 1030599, Int.ofNat 3206282, Int.negSucc 1181448,
    Int.negSucc 945625, Int.ofNat 1162952, Int.negSucc 424841, Int.negSucc 143508, Int.ofNat 105776, Int.ofNat 185386, Int.negSucc 529360, Int.ofNat 719951
],
  [
    Int.negSucc 2282448718126, Int.negSucc 4051398103511, Int.ofNat 10253385037924, Int.ofNat 2664409907830, Int.negSucc 13328906081431, Int.ofNat 4986936031321, Int.ofNat 6885501254987, Int.negSucc 6994963347816,
    Int.ofNat 742107065845, Int.ofNat 2514042502800, Int.negSucc 2045629643349, Int.ofNat 843573161953, Int.negSucc 218985952773, Int.ofNat 37269703689, Int.negSucc 5657571761, Int.negSucc 759377692,
    Int.ofNat 491575183, Int.ofNat 1702403343, Int.ofNat 704641963, Int.negSucc 1020591033, Int.negSucc 872730946, Int.ofNat 213372187, Int.ofNat 451545825, Int.ofNat 78109531,
    Int.negSucc 108483515, Int.negSucc 58573186, Int.negSucc 4177593, Int.ofNat 4068724, Int.ofNat 6441088, Int.ofNat 10356018, Int.ofNat 5450189, Int.negSucc 4644353,
    Int.negSucc 7803462, Int.negSucc 1341101, Int.ofNat 5071307, Int.ofNat 3350090, Int.negSucc 2361965, Int.negSucc 3101048, Int.ofNat 972752, Int.ofNat 2288604,
    Int.negSucc 543408, Int.negSucc 1540940, Int.ofNat 562030, Int.ofNat 870836, Int.negSucc 623841, Int.negSucc 271555, Int.ofNat 487367, Int.negSucc 111947,
    Int.negSucc 180834, Int.ofNat 171479, Int.negSucc 41498, Int.negSucc 38519, Int.ofNat 42275, Int.negSucc 28916, Int.ofNat 24201, Int.negSucc 29158
],
  [
    Int.negSucc 205220639311805, Int.ofNat 213749888435775, Int.ofNat 154764041080966, Int.negSucc 299438168952486, Int.ofNat 127575663259498, Int.ofNat 89176718980235, Int.negSucc 122432294352829, Int.ofNat 30554899398723,
    Int.ofNat 33494664017681, Int.negSucc 32715731099912, Int.ofNat 12376053204929, Int.negSucc 1643952432310, Int.negSucc 490556157223, Int.ofNat 308600176417, Int.negSucc 55152492133, Int.ofNat 19403660088,
    Int.negSucc 19076458468, Int.negSucc 24718423526, Int.ofNat 8614112298, Int.ofNat 19918088474, Int.negSucc 557048535, Int.negSucc 9160609085, Int.negSucc 1478820331, Int.ofNat 2624202359,
    Int.ofNat 761181942, Int.negSucc 490063767, Int.negSucc 123953700, Int.ofNat 132334668, Int.negSucc 5212339, Int.negSucc 91862188, Int.negSucc 30130941, Int.ofNat 44285977,
    Int.ofNat 46535181, Int.negSucc 2344973, Int.negSucc 34714125, Int.negSucc 15920746, Int.ofNat 18978258, Int.ofNat 17913351, Int.negSucc 9362473, Int.negSucc 14347222,
    Int.ofNat 5856190, Int.ofNat 9866249, Int.negSucc 5403963, Int.negSucc 5218583, Int.ofNat 4959582, Int.ofNat 1224020, Int.negSucc 3491115, Int.ofNat 1218445,
    Int.ofNat 1068935, Int.negSucc 1267317, Int.ofNat 436413, Int.ofNat 182241, Int.negSucc 167077, Int.negSucc 103385, Int.ofNat 402525, Int.negSucc 557833
],
  [
    Int.ofNat 167504310086633, Int.negSucc 166564965137071, Int.negSucc 136808482667078, Int.ofNat 237045072219042, Int.negSucc 86014922988529, Int.negSucc 77691207795461, Int.ofNat 89799726764441, Int.negSucc 15934899236624,
    Int.negSucc 27785567498496, Int.ofNat 23163312982970, Int.negSucc 7417712218353, Int.ofNat 282562747055, Int.ofNat 662697652170, Int.negSucc 293572583673, Int.ofNat 51296304070, Int.negSucc 14524855148,
    Int.ofNat 14907191001, Int.ofNat 17749104136, Int.negSucc 8280217839, Int.negSucc 14854467019, Int.ofNat 2022182791, Int.ofNat 7282764644, Int.ofNat 328731368, Int.negSucc 2377711447,
    Int.negSucc 363143986, Int.ofNat 573450743, Int.ofNat 85728094, Int.negSucc 158486217, Int.negSucc 11744915, Int.ofNat 75137313, Int.ofNat 25775619, Int.negSucc 31750113,
    Int.negSucc 31910015, Int.ofNat 2658887, Int.ofNat 23185832, Int.ofNat 9491457, Int.negSucc 12832478, Int.negSucc 10948815, Int.ofNat 6464328, Int.ofNat 8833451,
    Int.negSucc 4055941, Int.negSucc 6084039, Int.ofNat 3622827, Int.ofNat 3154129, Int.negSucc 3192186, Int.negSucc 676982, Int.ofNat 2214300, Int.negSucc 825683,
    Int.negSucc 642366, Int.ofNat 808560, Int.negSucc 298448, Int.negSucc 94302, Int.ofNat 79473, Int.ofNat 104014, Int.negSucc 313610, Int.ofNat 423176
],
  [
    Int.ofNat 65751082243166, Int.negSucc 80038012918650, Int.negSucc 34220127853351, Int.ofNat 106612880591101, Int.negSucc 67266398571336, Int.negSucc 21407948302090, Int.ofNat 53955745022615, Int.negSucc 22865042267625,
    Int.negSucc 10121987346679, Int.ofNat 15665367954731, Int.negSucc 7885849911028, Int.ofNat 2073697575134, Int.negSucc 226193742933, Int.negSucc 38901630832, Int.ofNat 8154014777, Int.negSucc 7894956244,
    Int.ofNat 8422458791, Int.ofNat 12366610174, Int.negSucc 2756830301, Int.negSucc 9791350851, Int.negSucc 745928504, Int.ofNat 4389621551, Int.ofNat 1127571605, Int.negSucc 1222139297,
    Int.negSucc 467261385, Int.ofNat 243149561, Int.ofNat 79822303, Int.negSucc 87963480, Int.negSucc 13342264, Int.ofNat 58203473, Int.ofNat 30273089, Int.negSucc 23181908,
    Int.negSucc 32958666, Int.negSucc 2281366, Int.ofNat 21924263, Int.ofNat 11590727, Int.negSucc 11231321, Int.negSucc 11511111, Int.ofNat 5292800, Int.ofNat 8771755,
    Int.negSucc 3170001, Int.negSucc 5948091, Int.ofNat 2912133, Int.ofNat 3200125, Int.negSucc 2785609, Int.negSucc 835859, Int.ofNat 2031405, Int.negSucc 625106,
    Int.negSucc 661283, Int.ofNat 735118, Int.negSucc 227927, Int.negSucc 122142, Int.ofNat 136807, Int.negSucc 40816, Int.negSucc 38427, Int.ofNat 58363
]
]

private def cd_HH_l3a_c3_fst_p2 : List (List Int) := [
  [
    Int.negSucc 264627739290352, Int.ofNat 263824462684092, Int.ofNat 215268062041688, Int.negSucc 375246384888632, Int.ofNat 137586899817999, Int.ofNat 122299630541159, Int.negSucc 142857082604366, Int.ofNat 26079985718133,
    Int.ofNat 43793424044829, Int.negSucc 36886945836864, Int.ofNat 11954601520500, Int.negSucc 540265702333, Int.negSucc 1023930255487, Int.ofNat 459033682673, Int.negSucc 81013158303, Int.ofNat 23248000407,
    Int.negSucc 22099011677, Int.negSucc 27096767253, Int.ofNat 11164370209, Int.ofNat 21973015292, Int.negSucc 1838882823, Int.negSucc 10223069813, Int.negSucc 1081035470, Int.ofNat 2990054680,
    Int.ofNat 671380742, Int.negSucc 569853665, Int.negSucc 93915598, Int.ofNat 143178618, Int.negSucc 23655784, Int.negSucc 96553914, Int.negSucc 20762913, Int.ofNat 49298531,
    Int.ofNat 43597326, Int.negSucc 5701673, Int.negSucc 34534857, Int.negSucc 14431114, Int.ofNat 19417047, Int.ofNat 17509222, Int.negSucc 9735574, Int.negSucc 14386344,
    Int.ofNat 6193267, Int.ofNat 9964409, Int.negSucc 5729617, Int.negSucc 5230846, Int.ofNat 5164709, Int.ofNat 1162935, Int.negSucc 3585920, Int.ofNat 1318965,
    Int.ofNat 1064697, Int.negSucc 1300769, Int.ofNat 470939, Int.ofNat 169138, Int.negSucc 127508, Int.negSucc 205284, Int.ofNat 599297, Int.negSucc 821890
],
  [
    Int.ofNat 84184685941719, Int.negSucc 80764879905940, Int.negSucc 72651333260647, Int.ofNat 116326475155484, Int.negSucc 36399538988456, Int.negSucc 40887402268740, Int.ofNat 41294071124427, Int.negSucc 4581495320619,
    Int.negSucc 14166333601538, Int.ofNat 10328249302226, Int.negSucc 2724836311996, Int.negSucc 254400851602, Int.ofNat 431199064808, Int.negSucc 163589073017, Int.ofNat 27830267864, Int.negSucc 6790870562,
    Int.ofNat 7836284003, Int.ofNat 8559067190, Int.negSucc 5178477590, Int.negSucc 7631955865, Int.ofNat 1872229204, Int.ofNat 4085140408, Int.negSucc 207373950, Int.negSucc 1529007495,
    Int.negSucc 120425841, Int.ofNat 438940457, Int.ofNat 69175622, Int.negSucc 118302341, Int.negSucc 26319357, Int.ofNat 39662175, Int.ofNat 17732471, Int.negSucc 13732133,
    Int.negSucc 14708409, Int.ofNat 1405397, Int.ofNat 9981401, Int.ofNat 3364758, Int.negSucc 5663393, Int.negSucc 3947374, Int.ofNat 2994307, Int.ofNat 3198759,
    Int.negSucc 1884855, Int.negSucc 2199875, Int.ofNat 1570315, Int.ofNat 1078331, Int.negSucc 1275418, Int.negSucc 171594, Int.ofNat 853223, Int.negSucc 360916,
    Int.negSucc 218629, Int.ofNat 318885, Int.negSucc 131552, Int.negSucc 22575, Int.ofNat 21735, Int.ofNat 48255, Int.negSucc 127406, Int.ofNat 166250
],
  [
    Int.ofNat 96283789426992, Int.negSucc 117982145833586, Int.negSucc 49058845972465, Int.ofNat 156775309567708, Int.negSucc 100201062319224, Int.negSucc 30884137069667, Int.ofNat 79944199795933, Int.negSucc 34290352987280,
    Int.negSucc 14820757000377, Int.ofNat 23297876675897, Int.negSucc 11810201164586, Int.ofNat 3139579145685, Int.negSucc 356624514403, Int.negSucc 53287803307, Int.ofNat 10954624210, Int.negSucc 11765199493,
    Int.ofNat 12839383428, Int.ofNat 18903765810, Int.negSucc 4064257837, Int.negSucc 15082294748, Int.negSucc 1385186702, Int.ofNat 6797850864, Int.ofNat 1943135618, Int.negSucc 1873421498,
    Int.negSucc 839809772, Int.ofNat 337575304, Int.ofNat 166822173, Int.negSucc 104949951, Int.negSucc 26157466, Int.ofNat 75363528, Int.ofNat 41784906, Int.negSucc 32186954,
    Int.negSucc 46373630, Int.negSucc 2905018, Int.ofNat 31573182, Int.ofNat 16525786, Int.negSucc 16500540, Int.negSucc 16708604, Int.ofNat 7934960, Int.ofNat 12846426,
    Int.negSucc 4813093, Int.negSucc 8727512, Int.ofNat 4406045, Int.ofNat 4667661, Int.negSucc 4171233, Int.negSucc 1182278, Int.ofNat 3004350, Int.negSucc 953280,
    Int.negSucc 966523, Int.ofNat 1093526, Int.negSucc 343297, Int.negSucc 183415, Int.ofNat 211242, Int.negSucc 61319, Int.negSucc 64961, Int.ofNat 103349
],
  [
    Int.negSucc 185077432132849, Int.ofNat 188926319462880, Int.ofNat 144666534274916, Int.negSucc 266438568540268, Int.ofNat 106207513401463, Int.ofNat 82817879040501, Int.negSucc 105461961532104, Int.ofNat 23143135081904,
    Int.ofNat 30442934100078, Int.negSucc 27787515401621, Int.ofNat 9855501634064, Int.negSucc 966901514541, Int.negSucc 570194925939, Int.ofNat 298700306814, Int.negSucc 52625650391, Int.ofNat 16935095133,
    Int.negSucc 16959720416, Int.negSucc 21314035277, Int.ofNat 8224869687, Int.ofNat 17451744885, Int.negSucc 1007014538, Int.negSucc 8215855719, Int.negSucc 1106623123, Int.ofNat 2448133500,
    Int.ofNat 655719518, Int.negSucc 481252867, Int.negSucc 129788333, Int.ofNat 117497183, Int.ofNat 2782348, Int.negSucc 73488066, Int.negSucc 23442499, Int.ofNat 36207907,
    Int.ofNat 36391433, Int.negSucc 3022501, Int.negSucc 27780038, Int.negSucc 12021356, Int.ofNat 15538775, Int.ofNat 14024239, Int.negSucc 7835722, Int.negSucc 11382105,
    Int.ofNat 4955944, Int.ofNat 7850905, Int.negSucc 4523369, Int.negSucc 4107164, Int.ofNat 4068163, Int.ofNat 908627, Int.negSucc 2822706, Int.ofNat 1030536,
    Int.ofNat 840341, Int.negSucc 1030259, Int.ofNat 367218, Int.ofNat 139477, Int.negSucc 126041, Int.negSucc 108897, Int.ofNat 374534, Int.negSucc 517700
],
  [
    Int.negSucc 108326556175186, Int.ofNat 104916916991674, Int.ofNat 92260474425652, Int.negSucc 150904961249249, Int.ofNat 49455787030874, Int.ofNat 51938972179081, Int.negSucc 54682448099790, Int.ofNat 7350151336792,
    Int.ofNat 18002583823113, Int.negSucc 13697547950542, Int.ofNat 3851505470791, Int.ofNat 188730697258, Int.negSucc 520553964175, Int.ofNat 203009907281, Int.negSucc 36454211561, Int.ofNat 8928938256,
    Int.negSucc 7488421517, Int.negSucc 8751908646, Int.ofNat 4191850744, Int.ofNat 6810445759, Int.negSucc 1219483419, Int.negSucc 3042823572, Int.ofNat 117730567, Int.ofNat 876590093,
    Int.negSucc 39571967, Int.negSucc 198686570, Int.ofNat 70215548, Int.ofNat 79320282, Int.negSucc 31775658, Int.negSucc 50400969, Int.negSucc 6928021, Int.ofNat 22075714,
    Int.ofNat 17637843, Int.negSucc 2203367, Int.negSucc 13202240, Int.negSucc 5708806, Int.ofNat 6938112, Int.ofNat 6633596, Int.negSucc 3211849, Int.negSucc 5342712,
    Int.ofNat 1979770, Int.ofNat 3693844, Int.negSucc 1900647, Int.negSucc 1993015, Int.ofNat 1781615, Int.ofNat 506307, Int.negSucc 1291139, Int.ofNat 435102,
    Int.ofNat 400724, Int.negSucc 455159, Int.ofNat 161407, Int.ofNat 54522, Int.negSucc 19325, Int.negSucc 104911, Int.ofNat 259756, Int.negSucc 346106
],
  [
    Int.ofNat 396988625117786, Int.negSucc 382065039002181, Int.negSucc 341204946218532, Int.ofNat 550336018309210, Int.negSucc 175163821357325, Int.negSucc 191950359323974, Int.ofNat 196888450663038, Int.negSucc 23688496835526,
    Int.negSucc 66370131141874, Int.ofNat 49168891957098, Int.negSucc 13279540588048, Int.negSucc 1025133479734, Int.ofNat 1990659800212, Int.negSucc 759611134461, Int.ofNat 133304177383, Int.negSucc 32629395605,
    Int.ofNat 30327944118, Int.ofNat 34861758834, Int.negSucc 17424292104, Int.negSucc 28554326873, Int.ofNat 4797998656, Int.ofNat 13597608809, Int.ofNat 164640787, Int.negSucc 4218250070,
    Int.negSucc 436332221, Int.ofNat 929024871, Int.ofNat 17912742, Int.negSucc 254712783, Int.ofNat 47921540, Int.ofNat 142692953, Int.ofNat 22337939, Int.negSucc 68409512,
    Int.negSucc 52998963, Int.ofNat 10272950, Int.ofNat 42466911, Int.ofNat 16022516, Int.negSucc 24022038, Int.negSucc 20506145, Int.ofNat 12055414, Int.ofNat 17098992,
    Int.negSucc 7701332, Int.negSucc 11899166, Int.ofNat 7096408, Int.ofNat 6209181, Int.negSucc 6285301, Int.negSucc 1331675, Int.ofNat 4344647, Int.negSucc 1656678,
    Int.negSucc 1252268, Int.ofNat 1569057, Int.negSucc 597047, Int.negSucc 171315, Int.ofNat 83197, Int.ofNat 371934, Int.negSucc 936448, Int.ofNat 1264580
],
  [
    Int.negSucc 438410049130181, Int.ofNat 400259447663690, Int.ofNat 405602248975692, Int.negSucc 587674134757522, Int.ofNat 143880857184520, Int.ofNat 225408527651759, Int.negSucc 189743348181816, Int.ofNat 1578796829656,
    Int.ofNat 74460976595249, Int.negSucc 44578424508457, Int.ofNat 7307669077713, Int.ofNat 4035165313392, Int.negSucc 2917294949563, Int.ofNat 952343092298, Int.negSucc 164928725030, Int.ofNat 32484770838,
    Int.negSucc 30623448587, Int.negSucc 30907822046, Int.ofNat 21641957343, Int.ofNat 26479535923, Int.negSucc 9052306892, Int.negSucc 13597367044, Int.ofNat 2102136022, Int.ofNat 4854156629,
    Int.negSucc 267035090, Int.negSucc 1336672807, Int.ofNat 74409606, Int.ofNat 378184207, Int.negSucc 35157426, Int.negSucc 152624232, Int.negSucc 19145514, Int.ofNat 64192711,
    Int.ofNat 39608766, Int.negSucc 13884048, Int.negSucc 32103448, Int.negSucc 8124554, Int.ofNat 18805756, Int.ofNat 12832086, Int.negSucc 9743062, Int.negSucc 11259850,
    Int.ofNat 6315054, Int.ofNat 7943261, Int.negSucc 5604496, Int.negSucc 3982286, Int.ofNat 4613530, Int.ofNat 666204, Int.negSucc 3093002, Int.ofNat 1353421,
    Int.ofNat 782328, Int.negSucc 1118556, Int.ofNat 495711, Int.ofNat 48344, Int.ofNat 68952, Int.negSucc 486375, Int.ofNat 1041733, Int.negSucc 1377133
],
  [
    Int.ofNat 387351889984297, Int.negSucc 307287952309877, Int.negSucc 420103233413526, Int.ofNat 476712384232737, Int.negSucc 21609131177612, Int.negSucc 227821169666353, Int.ofNat 108833834702457, Int.ofNat 50715582374067,
    Int.negSucc 68044892389826, Int.ofNat 18546107757273, Int.ofNat 9266414044401, Int.negSucc 9766225067975, Int.ofNat 4113841845777, Int.negSucc 1080125604064, Int.ofNat 185543891065, Int.negSucc 21652475301,
    Int.ofNat 15765990018, Int.ofNat 6963538496, Int.negSucc 18364099086, Int.negSucc 6963617331, Int.ofNat 12236952760, Int.ofNat 4562662189, Int.negSucc 5348809678, Int.negSucc 2244371281,
    Int.ofNat 1696701930, Int.ofNat 821538529, Int.negSucc 441052225, Int.negSucc 227524555, Int.ofNat 129676908, Int.ofNat 61111480, Int.negSucc 56429326, Int.negSucc 30144869,
    Int.ofNat 27002174, Int.ofNat 22306686, Int.negSucc 10592892, Int.negSucc 15451033, Int.ofNat 3209938, Int.ofNat 9599839, Int.negSucc 927876, Int.negSucc 5559172,
    Int.ofNat 64868, Int.ofNat 3381090, Int.negSucc 69694, Int.negSucc 2046668, Int.ofNat 756167, Int.ofNat 866423, Int.negSucc 784070, Int.negSucc 160958,
    Int.ofNat 478968, Int.negSucc 309161, Int.negSucc 67329, Int.ofNat 208600, Int.negSucc 418441, Int.ofNat 727389, Int.negSucc 1258508, Int.ofNat 1644700
]
]

private def cd_HH_l3a_c3_fst_p3 : List (List Int) := [
  [
    Int.negSucc 358388772597410, Int.ofNat 273043928595314, Int.ofNat 403737977807514, Int.negSucc 430870749138733, Int.negSucc 5483387394196, Int.ofNat 217713585107912, Int.negSucc 86525898013342, Int.negSucc 59430416425207,
    Int.ofNat 63416559289538, Int.negSucc 12071920097078, Int.negSucc 12392932726253, Int.ofNat 10540865483964, Int.negSucc 4178737711920, Int.ofNat 1056705244110, Int.negSucc 182139226919, Int.ofNat 18043687339,
    Int.negSucc 11250914746, Int.negSucc 454573742, Int.ofNat 17116766533, Int.ofNat 1452698309, Int.negSucc 13208346845, Int.negSucc 1977986891, Int.ofNat 6543669906, Int.ofNat 1585916735,
    Int.negSucc 2305630718, Int.negSucc 803416578, Int.ofNat 612892095, Int.ofNat 276161514, Int.negSucc 149911495, Int.negSucc 73921762, Int.ofNat 55645350, Int.ofNat 27832126,
    Int.negSucc 30449278, Int.negSucc 21088655, Int.ofNat 15468274, Int.ofNat 17319525, Int.negSucc 6800474, Int.negSucc 12557545, Int.ofNat 3132782, Int.ofNat 8226022,
    Int.negSucc 1591825, Int.negSucc 5252889, Int.ofNat 1433490, Int.ofNat 2963656, Int.negSucc 1914401, Int.negSucc 983356, Int.ofNat 1504737, Int.negSucc 159996,
    Int.negSucc 673479, Int.ofNat 589021, Int.negSucc 35982, Int.negSucc 258037, Int.ofNat 487203, Int.negSucc 727478, Int.ofNat 1186615, Int.negSucc 1526583
],
  [
    Int.ofNat 763679775514553, Int.negSucc 654082226722737, Int.negSucc 764147272628112, Int.ofNat 984642072813822, Int.negSucc 153050521672688, Int.negSucc 419213101252165, Int.ofNat 276274879004714, Int.ofNat 45165541810426,
    Int.negSucc 131499145125363, Int.ofNat 58190393040190, Int.ofNat 1888505057903, Int.negSucc 12789831291631, Int.ofNat 6508892721234, Int.negSucc 1877179565187, Int.ofNat 326944206182, Int.negSucc 49962701152,
    Int.ofNat 38326319027, Int.ofNat 30404213925, Int.negSucc 33407638741, Int.negSucc 25357452185, Int.ofNat 18449379746, Int.ofNat 13006242476, Int.negSucc 7131889525, Int.negSucc 4857261612,
    Int.ofNat 2332106306, Int.ofNat 1492453702, Int.negSucc 779848816, Int.negSucc 487765725, Int.ofNat 257092416, Int.ofNat 209644845, Int.negSucc 54633823, Int.negSucc 95684414,
    Int.negSucc 11660184, Int.ofNat 33554682, Int.ofNat 20648715, Int.negSucc 4464619, Int.negSucc 13590221, Int.negSucc 5153116, Int.ofNat 6851288, Int.ofNat 6827404,
    Int.negSucc 4828486, Int.negSucc 5297228, Int.ofNat 4682963, Int.ofNat 2611731, Int.negSucc 3576861, Int.negSucc 263735, Int.ofNat 2325175, Int.negSucc 1291935,
    Int.negSucc 439104, Int.ofNat 772072, Int.negSucc 491260, Int.ofNat 121342, Int.negSucc 483070, Int.ofNat 1189913, Int.negSucc 2256825, Int.ofNat 2964556
],
  [
    Int.negSucc 1210092942027277, Int.ofNat 1074942684436111, Int.ofNat 1159503068646987, Int.negSucc 1595414292445067, Int.ofNat 330015406345905, Int.ofNat 640493716174836, Int.negSucc 486516319392654, Int.negSucc 28427101548062,
    Int.ofNat 206580651197848, Int.negSucc 109542596890924, Int.ofNat 10068648855425, Int.ofNat 15116505315770, Int.negSucc 9038283245543, Int.ofNat 2776722217229, Int.negSucc 484190688199, Int.ofNat 85368602455,
    Int.negSucc 70490684550, Int.negSucc 66029684150, Int.ofNat 52883067475, Int.ofNat 54643629395, Int.negSucc 24529773880, Int.negSucc 27040560425, Int.ofNat 7476876749, Int.ofNat 9249362306,
    Int.negSucc 2042734990, Int.negSucc 2457921134, Int.ofNat 805083275, Int.ofNat 740135269, Int.negSucc 326389215, Int.negSucc 349933993, Int.ofNat 45392385, Int.ofNat 166319231,
    Int.ofNat 57900557, Int.negSucc 47341055, Int.negSucc 60369652, Int.negSucc 8800896, Int.ofNat 36700689, Int.ofNat 23963111, Int.negSucc 18622741, Int.negSucc 22969728,
    Int.ofNat 12467390, Int.ofNat 16617680, Int.negSucc 11746535, Int.negSucc 8474897, Int.ofNat 9736292, Int.ofNat 1447048, Int.negSucc 6528033, Int.ofNat 2970947,
    Int.ofNat 1613181, Int.negSucc 2288226, Int.ofNat 1094476, Int.ofNat 23804, Int.ofNat 454293, Int.negSucc 1666069, Int.ofNat 3381186, Int.negSucc 4480647
],
  [
    Int.ofNat 1370062116135836, Int.negSucc 1203554509029002, Int.negSucc 1330707966765454, Int.ofNat 1793803680576234, Int.negSucc 342770599134508, Int.negSucc 733529168447804, Int.ofNat 533580757318945, Int.ofNat 47504811429942,
    Int.negSucc 234624340761453, Int.ofNat 117973891830886, Int.negSucc 6818837431327, Int.negSucc 18922468574701, Int.ofNat 10680775963594, Int.negSucc 3214525252469, Int.ofNat 559151546421, Int.negSucc 94460681099,
    Int.ofNat 78112283390, Int.ofNat 70146713300, Int.negSucc 61394968072, Int.negSucc 58844525950, Int.ofNat 30077041775, Int.ofNat 29802466761, Int.negSucc 9842581215, Int.negSucc 10614634236,
    Int.ofNat 2751348539, Int.ofNat 2975165610, Int.negSucc 960044979, Int.negSucc 894050285, Int.ofNat 356852567, Int.ofNat 390971604, Int.negSucc 55395290, Int.negSucc 180771041,
    Int.negSucc 53231964, Int.ofNat 55291625, Int.ofNat 58914047, Int.ofNat 3837163, Int.negSucc 36697821, Int.negSucc 20913535, Int.ofNat 18874870, Int.ofNat 21201264,
    Int.negSucc 12772566, Int.negSucc 15541941, Int.ofNat 11922956, Int.ofNat 7779047, Int.negSucc 9576099, Int.negSucc 1122212, Int.ofNat 6322705, Int.negSucc 3071773,
    Int.negSucc 1447433, Int.ofNat 2207246, Int.negSucc 1138087, Int.ofNat 60864, Int.negSucc 613364, Int.ofNat 1933593, Int.negSucc 3834669, Int.ofNat 5064390
],
  [
    Int.negSucc 1206390274040573, Int.ofNat 1003619161179351, Int.ofNat 1246577883743993, Int.negSucc 1528172595571645, Int.ofNat 174199052750209, Int.ofNat 680593968877147, Int.negSucc 398754516711862, Int.negSucc 104771261419022,
    Int.ofNat 209234135852617, Int.negSucc 78615618622973, Int.negSucc 13036523144957, Int.ofNat 24170209019925, Int.negSucc 11265154060629, Int.ofNat 3118202651004, Int.negSucc 541365454066, Int.ofNat 74769222813,
    Int.negSucc 53299407441, Int.negSucc 35587123777, Int.ofNat 51250277733, Int.ofNat 29882389574, Int.negSucc 30513121414, Int.negSucc 15683485685, Int.ofNat 12563399095, Int.ofNat 6057378159,
    Int.negSucc 4210706982, Int.negSucc 1868371928, Int.ofNat 1376853218, Int.ofNat 570080742, Int.negSucc 479827669, Int.negSucc 240129472, Int.ofNat 155487072, Int.ofNat 127328843,
    Int.negSucc 33696140, Int.negSucc 62029347, Int.negSucc 2920232, Int.ofNat 24322721, Int.ofNat 7375079, Int.negSucc 6687529, Int.negSucc 4448297, Int.negSucc 264709,
    Int.ofNat 4064702, Int.ofNat 1394395, Int.negSucc 4309026, Int.negSucc 349699, Int.ofNat 2619863, Int.negSucc 657226, Int.negSucc 1363149, Int.ofNat 1436010,
    Int.negSucc 95892, Int.negSucc 379431, Int.ofNat 544923, Int.negSucc 342194, Int.ofNat 979879, Int.negSucc 2104995, Int.ofNat 3882192, Int.negSucc 5115881
],
  [
    Int.ofNat 716487037096231, Int.negSucc 547135991734548, Int.negSucc 805653508142983, Int.ofNat 863190646035191, Int.ofNat 7348449802784, Int.negSucc 434365010288396, Int.ofNat 175190806876669, Int.ofNat 116702976586812,
    Int.negSucc 126374095634243, Int.ofNat 24636424073253, Int.ofNat 24323090307727, Int.negSucc 20890276467214, Int.ofNat 8309531557851, Int.negSucc 2100405376769, Int.ofNat 365859300245, Int.negSucc 36899196582,
    Int.ofNat 15750153001, Int.negSucc 4336586569, Int.negSucc 26500574012, Int.ofNat 4449573071, Int.ofNat 21521984623, Int.negSucc 1858995461, Int.negSucc 11372738820, Int.ofNat 49987822,
    Int.ofNat 4504937791, Int.ofNat 295323861, Int.negSucc 1483222951, Int.negSucc 166951856, Int.ofNat 480768268, Int.ofNat 77232108, Int.negSucc 186460858, Int.negSucc 55409325,
    Int.ofNat 84707176, Int.ofNat 47371967, Int.negSucc 38351577, Int.negSucc 36073366, Int.ofNat 17130677, Int.ofNat 23998226, Int.negSucc 8515036, Int.negSucc 14732984,
    Int.ofNat 4357363, Int.ofNat 9128717, Int.negSucc 3103957, Int.negSucc 4902763, Int.ofNat 3512622, Int.ofNat 1516518, Int.negSucc 2713860, Int.ofNat 331894,
    Int.ofNat 1144246, Int.negSucc 1116073, Int.ofNat 91873, Int.ofNat 443736, Int.negSucc 986415, Int.ofNat 1621246, Int.negSucc 2771973, Int.ofNat 3632833
],
  [
    Int.negSucc 409790742491090, Int.ofNat 300037275269833, Int.ofNat 478170710371106, Int.negSucc 482554958952127, Int.negSucc 32757292775478, Int.ofNat 256278429987649, Int.negSucc 84481676109185, Int.negSucc 80494246360796,
    Int.ofNat 72519203092910, Int.negSucc 8212881980496, Int.negSucc 18263483830329, Int.ofNat 13659261355964, Int.negSucc 5176846376467, Int.ofNat 1262201301818, Int.negSucc 223550876147, Int.ofNat 19407850356,
    Int.ofNat 792963360, Int.ofNat 14183563269, Int.ofNat 8608016589, Int.negSucc 14832264738, Int.negSucc 10258050644, Int.ofNat 8745842131, Int.ofNat 6844968726, Int.negSucc 3406980899,
    Int.negSucc 3313334800, Int.ofNat 933760220, Int.ofNat 1298354651, Int.negSucc 174911971, Int.negSucc 466387614, Int.ofNat 2935018, Int.ofNat 178833470, Int.ofNat 29960565,
    Int.negSucc 77904087, Int.negSucc 32585306, Int.ofNat 36219208, Int.ofNat 26194068, Int.negSucc 17815855, Int.negSucc 17658525, Int.ofNat 9638455, Int.ofNat 10937157,
    Int.negSucc 5366921, Int.negSucc 6770103, Int.ofNat 3645353, Int.ofNat 3318094, Int.negSucc 3237226, Int.negSucc 745834, Int.ofNat 2283612, Int.negSucc 570523,
    Int.negSucc 778890, Int.ofNat 964356, Int.negSucc 189799, Int.negSucc 271620, Int.ofNat 696021, Int.negSucc 1142380, Int.ofNat 1970178, Int.negSucc 2605672
],
  [
    Int.ofNat 198056952392170, Int.negSucc 161092081512875, Int.negSucc 209870199262776, Int.ofNat 248555698576151, Int.negSucc 21426938535450, Int.negSucc 113837302042108, Int.ofNat 61784070151250, Int.ofNat 20207457477468,
    Int.negSucc 33957420203003, Int.ofNat 11139990675879, Int.ofNat 3351124543982, Int.negSucc 4438357781817, Int.ofNat 1967049800755, Int.negSucc 521781250950, Int.ofNat 96716423732, Int.negSucc 12641150903,
    Int.negSucc 3468478447, Int.negSucc 5243752727, Int.ofNat 3806238292, Int.ofNat 9023595471, Int.negSucc 1959334057, Int.negSucc 7658327568, Int.ofNat 5219209, Int.ofNat 4350346725,
    Int.ofNat 811628271, Int.negSucc 1774965245, Int.negSucc 711972892, Int.ofNat 503288133, Int.ofNat 379037860, Int.negSucc 71376955, Int.negSucc 149507677, Int.negSucc 19068568,
    Int.ofNat 48159033, Int.ofNat 19104361, Int.negSucc 14986540, Int.negSucc 8366766, Int.ofNat 6537484, Int.ofNat 1518582, Int.negSucc 3990170, Int.ofNat 1043659,
    Int.ofNat 1928717, Int.negSucc 1238775, Int.negSucc 326625, Int.ofNat 1071465, Int.negSucc 324183, Int.negSucc 472878, Int.ofNat 279525, Int.negSucc 73775,
    Int.negSucc 175800, Int.ofNat 3969, Int.negSucc 10177, Int.negSucc 26030, Int.negSucc 228012, Int.ofNat 641136, Int.negSucc 1294488, Int.ofNat 1783793
]
]

private def cd_HH_l3a_c3_fst_p4 : List (List Int) := [
  [
    Int.ofNat 241043735291570, Int.negSucc 193763885412350, Int.negSucc 257877304474015, Int.ofNat 298471181085150, Int.negSucc 18663628509742, Int.negSucc 140257337615419, Int.ofNat 70460796890474, Int.ofNat 29240759737702,
    Int.negSucc 42483249548123, Int.ofNat 12731035163463, Int.ofNat 4924879332710, Int.negSucc 5748441859888, Int.ofNat 2477272072452, Int.negSucc 664249796350, Int.ofNat 111207271765, Int.negSucc 12851456007,
    Int.ofNat 17265869468, Int.ofNat 10406765991, Int.negSucc 20122389603, Int.negSucc 12389944047, Int.ofNat 13510587385, Int.ofNat 9167963185, Int.negSucc 5758393573, Int.negSucc 5022163839,
    Int.ofNat 1501259867, Int.ofNat 2100793666, Int.negSucc 103115594, Int.negSucc 672464993, Int.negSucc 114192310, Int.ofNat 162059012, Int.ofNat 68795667, Int.negSucc 28918368,
    Int.negSucc 25432075, Int.ofNat 5072880, Int.ofNat 9193067, Int.negSucc 3190947, Int.negSucc 4638737, Int.ofNat 3700779, Int.ofNat 2687032, Int.negSucc 3162956,
    Int.negSucc 1500176, Int.ofNat 2214387, Int.ofNat 455958, Int.negSucc 1559988, Int.ofNat 448745, Int.ofNat 691357, Int.negSucc 416390, Int.negSucc 131300,
    Int.ofNat 351012, Int.negSucc 134144, Int.negSucc 84605, Int.ofNat 190572, Int.negSucc 232801, Int.ofNat 227603, Int.negSucc 255103, Int.ofNat 246990
],
  [
    Int.negSucc 720132960432345, Int.ofNat 634139807975013, Int.ofNat 697363904720188, Int.negSucc 944111429611020, Int.ofNat 183498178633911, Int.ofNat 384598216674693, Int.negSucc 282244480426090, Int.negSucc 23391288446112,
    Int.ofNat 123301193323208, Int.negSucc 62696643308124, Int.ofNat 4091143164960, Int.ofNat 9746014971477, Int.negSucc 5563201822077, Int.ofNat 1684276189926, Int.negSucc 292309110993, Int.ofNat 48829418114,
    Int.negSucc 45149100575, Int.negSucc 39387697425, Int.ofNat 38471453461, Int.ofNat 34842927954, Int.negSucc 20925344576, Int.negSucc 19242723907, Int.ofNat 7833094555, Int.ofNat 7988641898,
    Int.negSucc 2274535823, Int.negSucc 2799250885, Int.ofNat 549502389, Int.ofNat 948974037, Int.negSucc 66742015, Int.negSucc 336521798, Int.negSucc 59574033, Int.ofNat 110537165,
    Int.ofNat 69116007, Int.negSucc 20490458, Int.negSucc 46579842, Int.negSucc 9634907, Int.ofNat 24996183, Int.ofNat 14387247, Int.negSucc 12116085, Int.negSucc 12237906,
    Int.ofNat 7495451, Int.ofNat 8617849, Int.negSucc 6375321, Int.negSucc 4270749, Int.ofNat 4975285, Int.ofNat 721896, Int.negSucc 3463166, Int.ofNat 1552146,
    Int.ofNat 796488, Int.negSucc 1211472, Int.ofNat 613927, Int.negSucc 78695, Int.ofNat 323542, Int.negSucc 843162, Int.ofNat 1582994, Int.negSucc 2010397
],
  [
    Int.ofNat 1103344380373758, Int.negSucc 985885878790503, Int.negSucc 1049561689520080, Int.ofNat 1460075073768788, Int.negSucc 314190454344730, Int.negSucc 580360920582929, Int.ofNat 451005383336566, Int.ofNat 19290104766162,
    Int.negSucc 187982480397836, Int.ofNat 102443256732907, Int.negSucc 11134497904357, Int.negSucc 13010307786748, Int.ofNat 8048364238512, Int.negSucc 2502518887212, Int.ofNat 437456325129, Int.negSucc 77754265449,
    Int.ofNat 66906868829, Int.ofNat 62313040806, Int.negSucc 52137045734, Int.negSucc 52348056987, Int.ofNat 25910771295, Int.ofNat 26818753252, Int.negSucc 8938741064, Int.negSucc 9984793316,
    Int.ofNat 2688315179, Int.ofNat 3139229332, Int.negSucc 875618479, Int.negSucc 1076050418, Int.ofNat 228877091, Int.ofNat 447695817, Int.ofNat 35059141, Int.negSucc 171842708,
    Int.negSucc 95266734, Int.ofNat 34635222, Int.ofNat 73021969, Int.ofNat 18039283, Int.negSucc 40074565, Int.negSucc 27893959, Int.ofNat 19261620, Int.ofNat 24142274,
    Int.negSucc 12177296, Int.negSucc 17060710, Int.ofNat 11098996, Int.ofNat 8809277, Int.negSucc 9303844, Int.negSucc 1784073, Int.ofNat 6507291, Int.negSucc 2705361,
    Int.negSucc 1689615, Int.ofNat 2269651, Int.negSucc 1034693, Int.negSucc 17290, Int.negSucc 394978, Int.ofNat 1367522, Int.negSucc 2726248, Int.ofNat 3544640
],
  [
    Int.negSucc 959201416538991, Int.ofNat 823581810755068, Int.ofNat 957197786893505, Int.negSucc 1239010642430582, Int.ofNat 197349611366586, Int.ofNat 525199382403514, Int.negSucc 349970816703265, Int.negSucc 53990830263378,
    Int.ofNat 164832032174668, Int.negSucc 73953806841437, Int.negSucc 1669295811597, Int.ofNat 15783913383625, Int.negSucc 8105826793604, Int.ofNat 2344262122182, Int.negSucc 410883574990, Int.ofNat 63045572139,
    Int.negSucc 45088058328, Int.negSucc 35594686651, Int.ofNat 39082916826, Int.ofNat 28297216714, Int.negSucc 21873972444, Int.negSucc 13711166247, Int.ofNat 8894953875, Int.ofNat 4830469709,
    Int.negSucc 3227773958, Int.negSucc 1473225720, Int.ofNat 1191152227, Int.ofNat 549179455, Int.negSucc 401333419, Int.negSucc 272422319, Int.ofNat 82878405, Int.ofNat 127499880,
    Int.ofNat 16550239, Int.negSucc 41955682, Int.negSucc 27995614, Int.ofNat 2940837, Int.ofNat 17251588, Int.ofNat 9062064, Int.negSucc 8020943, Int.negSucc 10497137,
    Int.ofNat 5594623, Int.ofNat 7976932, Int.negSucc 5793999, Int.negSucc 4177115, Int.ofNat 4739939, Int.ofNat 742035, Int.negSucc 3234991, Int.ofNat 1592616,
    Int.ofNat 729298, Int.negSucc 1050278, Int.ofNat 612399, Int.negSucc 118188, Int.ofNat 613750, Int.negSucc 1536192, Int.ofNat 2928974, Int.negSucc 3850452
],
  [
    Int.ofNat 52896103097033, Int.ofNat 20223738753509, Int.negSucc 140512347238005, Int.ofNat 9121740451108, Int.ofNat 137352921322746, Int.negSucc 69351166427720, Int.negSucc 63043276321648, Int.ofNat 75662025012524,
    Int.negSucc 11706365817229, Int.negSucc 25556127774106, Int.ofNat 22326587200701, Int.negSucc 9631483846375, Int.ofNat 2617633287778, Int.negSucc 459613062674, Int.ofNat 83904678589, Int.ofNat 6431290143,
    Int.negSucc 22548686741, Int.negSucc 35537130414, Int.ofNat 6695347632, Int.ofNat 32484624053, Int.ofNat 3908724508, Int.negSucc 17351972401, Int.negSucc 5341238155, Int.ofNat 6201409853,
    Int.ofNat 3029726751, Int.negSucc 1580526740, Int.negSucc 1145494417, Int.ofNat 340177099, Int.ofNat 376316026, Int.negSucc 89667820, Int.negSucc 160692262, Int.ofNat 17293664,
    Int.ofNat 93290876, Int.ofNat 18072799, Int.negSucc 54393939, Int.negSucc 28915703, Int.ofNat 29369962, Int.ofNat 25393943, Int.negSucc 15714507, Int.negSucc 18430182,
    Int.ofNat 9498090, Int.ofNat 12190556, Int.negSucc 7535140, Int.negSucc 6063941, Int.ofNat 6471909, Int.ofNat 1185471, Int.negSucc 4415283, Int.ofNat 1550409,
    Int.ofNat 1309205, Int.negSucc 1723085, Int.ofNat 542369, Int.ofNat 299809, Int.negSucc 593883, Int.ofNat 657734, Int.negSucc 953490, Int.ofNat 1244716
],
  [
    Int.ofNat 832004727098796, Int.negSucc 808051863402354, Int.negSucc 704910818776834, Int.ofNat 1158706598003222, Int.negSucc 382162031189314, Int.negSucc 398004706724285, Int.ofNat 420614301617583, Int.negSucc 56358499103136,
    Int.negSucc 139522315314444, Int.ofNat 106500210860647, Int.negSucc 30269578586788, Int.negSucc 1197026496836, Int.ofNat 3935258510650, Int.negSucc 1565957457614, Int.ofNat 266636112935, Int.negSucc 68633869817,
    Int.ofNat 79696133167, Int.ofNat 88803232327, Int.negSucc 51151981035, Int.negSucc 78761722138, Int.ofNat 17469744196, Int.ofNat 41827614015, Int.negSucc 1250849858, Int.negSucc 15469117223,
    Int.negSucc 1511901670, Int.ofNat 4380273565, Int.ofNat 760114215, Int.negSucc 1180405784, Int.negSucc 276940510, Int.ofNat 405031584, Int.ofNat 188654718, Int.negSucc 141169269,
    Int.negSucc 157686122, Int.ofNat 11937258, Int.ofNat 106623742, Int.ofNat 37947303, Int.negSucc 60061654, Int.negSucc 43434409, Int.ofNat 31558728, Int.ofNat 34919173,
    Int.negSucc 19800240, Int.negSucc 23964964, Int.ofNat 16581199, Int.ofNat 11852033, Int.negSucc 13636700, Int.negSucc 2009939, Int.ofNat 9182036, Int.negSucc 3787321,
    Int.negSucc 2411806, Int.ofNat 3427408, Int.negSucc 1378375, Int.negSucc 278111, Int.ofNat 290570, Int.ofNat 418237, Int.negSucc 1198448, Int.ofNat 1568569
],
  [
    Int.negSucc 1016123541697004, Int.ofNat 913843887337071, Int.ofNat 958336098964913, Int.negSucc 1348728900380767, Int.ofNat 301227395032090, Int.ofNat 531079629391892, Int.negSucc 421582607879240, Int.negSucc 12590393090310,
    Int.ofNat 173583623882334, Int.negSucc 97149625518766, Int.ofNat 12210955614295, Int.ofNat 11220109397912, Int.negSucc 7222648999486, Int.ofNat 2285226165820, Int.negSucc 391604908676, Int.ofNat 71855393835,
    Int.negSucc 76306151869, Int.negSucc 71793406080, Int.ofNat 61080283682, Int.ofNat 65526367893, Int.negSucc 30218760327, Int.negSucc 36835622541, Int.ofNat 9371408206, Int.ofNat 15150730711,
    Int.negSucc 1776296629, Int.negSucc 5021747857, Int.ofNat 104846661, Int.ofNat 1529761982, Int.ofNat 131564026, Int.negSucc 490007431, Int.negSucc 152424659, Int.ofNat 152785550,
    Int.ofNat 124287438, Int.negSucc 24339063, Int.negSucc 80743649, Int.negSucc 19019563, Int.ofNat 44903843, Int.ofNat 25097861, Int.negSucc 23256032, Int.negSucc 20833734,
    Int.ofNat 14510419, Int.ofNat 14476803, Int.negSucc 11758303, Int.negSucc 6841122, Int.ofNat 8931399, Int.ofNat 832126, Int.negSucc 5970890, Int.ofNat 2787727,
    Int.ofNat 1319619, Int.negSucc 2189617, Int.ofNat 1065878, Int.negSucc 59250, Int.ofNat 258029, Int.negSucc 946165, Int.ofNat 1854194, Int.negSucc 2341080
],
  [
    Int.ofNat 557107098103500, Int.negSucc 414733465126683, Int.negSucc 640600442396390, Int.ofNat 661128629614182, Int.ofNat 30286237922134, Int.negSucc 344328722047534, Int.ofNat 122406441800746, Int.ofNat 102985353677824,
    Int.negSucc 98866161762208, Int.ofNat 14349368307183, Int.ofNat 22557096378005, Int.negSucc 17680586632944, Int.ofNat 6815125842381, Int.negSucc 1692296750749, Int.ofNat 293216913912, Int.negSucc 25362452400,
    Int.ofNat 15638498376, Int.negSucc 5095383125, Int.negSucc 30400613270, Int.ofNat 1819584018, Int.ofNat 26202785497, Int.ofNat 2208959109, Int.negSucc 14133617556, Int.negSucc 3268986682,
    Int.ofNat 5258173373, Int.ofNat 2122633471, Int.negSucc 1333420099, Int.negSucc 873550445, Int.ofNat 206892515, Int.ofNat 250918692, Int.negSucc 22528525, Int.negSucc 60653426,
    Int.ofNat 16979310, Int.ofNat 25830352, Int.negSucc 15642746, Int.negSucc 22152937, Int.ofNat 9727366, Int.ofNat 19110039, Int.negSucc 5784953, Int.negSucc 14084689,
    Int.ofNat 3730037, Int.ofNat 9321550, Int.negSucc 3665447, Int.negSucc 5095270, Int.ofNat 4197067, Int.ofNat 1377313, Int.negSucc 2881974, Int.ofNat 653152,
    Int.ofNat 1163706, Int.negSucc 1153164, Int.ofNat 151350, Int.ofNat 491770, Int.negSucc 870454, Int.ofNat 1065451, Int.negSucc 1552620, Int.ofNat 1893732
]
]

private def cd_HH_l3a_c3_fst_p5 : List (List Int) := [
  [
    Int.ofNat 254850206656291, Int.negSucc 335028550987166, Int.negSucc 98959901227277, Int.ofNat 433838609448660, Int.negSucc 314638254262017, Int.negSucc 68121136624206, Int.ofNat 238621333544048, Int.negSucc 114119745820059,
    Int.negSucc 39297756547229, Int.ofNat 72154449821129, Int.negSucc 38922833258532, Int.ofNat 11315117867693, Int.negSucc 1687383144322, Int.negSucc 37775585855, Int.negSucc 580519190, Int.negSucc 35445259321,
    Int.ofNat 55180901351, Int.ofNat 76702151944, Int.negSucc 21758135023, Int.negSucc 67641792188, Int.negSucc 3743336161, Int.ofNat 34513311476, Int.ofNat 9296979818, Int.negSucc 11314759408,
    Int.negSucc 5434851952, Int.ofNat 2352024737, Int.ofNat 1843544451, Int.negSucc 343581256, Int.negSucc 460988645, Int.ofNat 113967819, Int.ofNat 175429704, Int.negSucc 56087070,
    Int.negSucc 129597524, Int.negSucc 8052030, Int.ofNat 90699747, Int.ofNat 41330107, Int.negSucc 53366262, Int.negSucc 43962310, Int.ofNat 29522746, Int.ofNat 34798767,
    Int.negSucc 18790983, Int.negSucc 23657562, Int.ofNat 15759211, Int.ofNat 11721778, Int.negSucc 13386295, Int.negSucc 1993995, Int.ofNat 8835541, Int.negSucc 3489563,
    Int.negSucc 2482619, Int.ofNat 3403678, Int.negSucc 1196014, Int.negSucc 528320, Int.ofNat 860955, Int.negSucc 474493, Int.ofNat 257704, Int.negSucc 234898
],
  [
    Int.negSucc 828083416557462, Int.ofNat 767356560664496, Int.ofNat 750444547179086, Int.negSucc 1118512011856175, Int.ofNat 295332068428213, Int.ofNat 419141332304363, Int.negSucc 371004404447591, Int.ofNat 13624118630956,
    Int.ofNat 141195371722534, Int.negSucc 89535404155491, Int.ofNat 17592898469716, Int.ofNat 6142531452394, Int.negSucc 5143973350596, Int.ofNat 1754633820310, Int.negSucc 292480702259, Int.ofNat 63193002284,
    Int.negSucc 77171236489, Int.negSucc 79686466539, Int.ofNat 54591808578, Int.ofNat 74024248893, Int.negSucc 21167795970, Int.negSucc 41290616492, Int.ofNat 2629972106, Int.ofNat 16001734349,
    Int.ofNat 1575317180, Int.negSucc 4543544894, Int.negSucc 1023424550, Int.ofNat 1049741082, Int.ofNat 343551882, Int.negSucc 275932357, Int.negSucc 134234752, Int.ofNat 98551385,
    Int.ofNat 92953792, Int.negSucc 22773104, Int.negSucc 68210913, Int.negSucc 12876243, Int.ofNat 43492455, Int.ofNat 21460443, Int.negSucc 25403946, Int.negSucc 19225206,
    Int.ofNat 16666179, Int.ofNat 13476714, Int.negSucc 13263793, Int.negSucc 5821464, Int.ofNat 9736679, Int.negSucc 15832, Int.negSucc 5950749, Int.ofNat 3166310,
    Int.ofNat 1170800, Int.negSucc 2319450, Int.ofNat 1125102, Int.ofNat 45198, Int.negSucc 64094, Int.negSucc 592695, Int.ofNat 1381741, Int.negSucc 1826760
],
  [
    Int.ofNat 582392675789941, Int.negSucc 450483806748063, Int.negSucc 646693934651752, Int.ofNat 705205854078690, Int.negSucc 5141900104081, Int.negSucc 349815312141826, Int.ofNat 148092464729165, Int.ofNat 90252660882384,
    Int.negSucc 103393121807365, Int.ofNat 22803643378284, Int.ofNat 17877395322495, Int.negSucc 16246233894242, Int.ofNat 6571133868483, Int.negSucc 1691997077212, Int.ofNat 284606265045, Int.negSucc 29776309994,
    Int.ofNat 31776301905, Int.ofNat 14281058013, Int.negSucc 39504105211, Int.negSucc 18373542653, Int.ofNat 26992375988, Int.ofNat 14301626742, Int.negSucc 11528687846, Int.negSucc 7962294425,
    Int.ofNat 3070051790, Int.ofNat 3218693593, Int.negSucc 355916637, Int.negSucc 932398933, Int.negSucc 65414519, Int.ofNat 191538448, Int.ofNat 19102442, Int.negSucc 41138708,
    Int.ofNat 14917342, Int.ofNat 27213558, Int.negSucc 11853576, Int.negSucc 25283215, Int.ofNat 3271686, Int.ofNat 20265218, Int.ofNat 147508, Int.negSucc 14118372,
    Int.negSucc 542852, Int.ofNat 9303645, Int.negSucc 791274, Int.negSucc 5772937, Int.ofNat 2628291, Int.ofNat 2276494, Int.negSucc 2350721, Int.negSucc 39021,
    Int.ofNat 1267902, Int.negSucc 826133, Int.negSucc 54633, Int.ofNat 478190, Int.negSucc 685465, Int.ofNat 892887, Int.negSucc 1331567, Int.ofNat 1643246
],
  [
    Int.ofNat 174329563364100, Int.negSucc 245730554249529, Int.negSucc 45817304024588, Int.ofNat 312497857019364, Int.negSucc 253510651024524, Int.negSucc 36310195870565, Int.ofNat 184759120681746, Int.negSucc 97241558771799,
    Int.negSucc 25804209047953, Int.ofNat 56754753140244, Int.negSucc 32264350555043, Int.ofNat 9966932291402, Int.negSucc 1704305155872, Int.ofNat 65324888481, Int.negSucc 12534266315, Int.negSucc 28127656618,
    Int.ofNat 33834597112, Int.ofNat 54294678061, Int.negSucc 4541422753, Int.negSucc 44020836941, Int.negSucc 11924800533, Int.ofNat 19347670210, Int.ofNat 11164143629, Int.negSucc 4223750831,
    Int.negSucc 5074037841, Int.negSucc 227179666, Int.ofNat 1272707154, Int.ofNat 409042511, Int.negSucc 124863679, Int.negSucc 59148592, Int.ofNat 18007935, Int.negSucc 33985343,
    Int.negSucc 58850092, Int.ofNat 1924191, Int.ofNat 57477182, Int.ofNat 28793720, Int.negSucc 36365343, Int.negSucc 35449131, Int.ofNat 20267154, Int.ofNat 29650805,
    Int.negSucc 13467164, Int.negSucc 20507261, Int.ofNat 12380978, Int.ofNat 10571770, Int.negSucc 11197545, Int.negSucc 2073495, Int.ofNat 7406826, Int.negSucc 2817688,
    Int.negSucc 2229190, Int.ofNat 2800742, Int.negSucc 927779, Int.negSucc 543250, Int.ofNat 713888, Int.negSucc 169439, Int.negSucc 349770, Int.ofNat 647933
],
  [
    Int.negSucc 573954019792066, Int.ofNat 544350634329269, Int.ofNat 503370058677164, Int.negSucc 786215039484715, Int.ofNat 232495263227870, Int.ofNat 282963643038195, Int.negSucc 272555340780197, Int.ofNat 22895816773599,
    Int.ofNat 97595341608934, Int.negSucc 67761749718491, Int.ofNat 16425399074272, Int.ofNat 2594568836215, Int.negSucc 3155421178537, Int.ofNat 1153337032283, Int.negSucc 188886856278, Int.ofNat 47382537513,
    Int.negSucc 57044463933, Int.negSucc 64055690720, Int.ofNat 33570665958, Int.ofNat 58094662475, Int.negSucc 7283466360, Int.negSucc 30684374225, Int.negSucc 3627643949, Int.ofNat 10404356594,
    Int.ofNat 3507702933, Int.negSucc 2074592601, Int.negSucc 1308167773, Int.ofNat 133013863, Int.ofNat 228432425, Int.ofNat 876857, Int.negSucc 8862774, Int.ofNat 41516559,
    Int.ofNat 21332421, Int.negSucc 25544775, Int.negSucc 34693276, Int.negSucc 1259928, Int.ofNat 28798737, Int.ofNat 13289978, Int.negSucc 19023909, Int.negSucc 14370576,
    Int.ofNat 13422428, Int.ofNat 10426276, Int.negSucc 11187283, Int.negSucc 4369927, Int.ofNat 8328370, Int.negSucc 371115, Int.negSucc 4748257, Int.ofNat 2759783,
    Int.ofNat 905233, Int.negSucc 1901672, Int.ofNat 911581, Int.ofNat 143737, Int.negSucc 201605, Int.negSucc 488776, Int.ofNat 1331753, Int.negSucc 1889211
],
  [
    Int.ofNat 321808001824609, Int.negSucc 246722722170802, Int.negSucc 359889660164305, Int.ofNat 386406370841479, Int.ofNat 3642465963039, Int.negSucc 194935953596024, Int.ofNat 77891023691205, Int.ofNat 53732373234360,
    Int.negSucc 57981200203101, Int.ofNat 11779667759174, Int.ofNat 10655413302933, Int.negSucc 9294403427543, Int.ofNat 3710431538957, Int.negSucc 954745389695, Int.ofNat 152786648299, Int.negSucc 16799477732,
    Int.ofNat 26511526045, Int.ofNat 17321106904, Int.negSucc 27745235758, Int.negSucc 21460958674, Int.ofNat 15689772921, Int.ofNat 15308481125, Int.negSucc 4607626604, Int.negSucc 7403473058,
    Int.ofNat 56728321, Int.ofNat 2415455174, Int.ofNat 569991797, Int.negSucc 455083798, Int.negSucc 234741202, Int.ofNat 7505670, Int.ofNat 13924000, Int.ofNat 7370789,
    Int.ofNat 31448473, Int.ofNat 19527161, Int.negSucc 17960071, Int.negSucc 24583839, Int.ofNat 3447419, Int.ofNat 19273091, Int.ofNat 1827442, Int.negSucc 12960198,
    Int.negSucc 2045857, Int.ofNat 8547383, Int.ofNat 374033, Int.negSucc 5598943, Int.ofNat 1668549, Int.ofNat 2517687, Int.negSucc 2006023, Int.negSucc 277939,
    Int.ofNat 1170161, Int.negSucc 600375, Int.negSucc 79431, Int.ofNat 320107, Int.negSucc 313355, Int.ofNat 423390, Int.negSucc 639995, Int.ofNat 823255
],
  [
    Int.ofNat 130105254365758, Int.negSucc 182690028487445, Int.negSucc 35421030857867, Int.ofNat 233536882166229, Int.negSucc 188726625749849, Int.negSucc 27333754249974, Int.ofNat 137887386475190, Int.negSucc 72842658419553,
    Int.negSucc 18733973998279, Int.ofNat 41919206266411, Int.negSucc 23867804688361, Int.ofNat 7362923770748, Int.negSucc 1253402970089, Int.ofNat 52184105548, Int.negSucc 4026490630, Int.negSucc 20756147001,
    Int.ofNat 16890800130, Int.ofNat 32014500137, Int.ofNat 3093375676, Int.negSucc 22646228688, Int.negSucc 11076734587, Int.ofNat 7528790031, Int.ofNat 7840166635, Int.negSucc 54106264,
    Int.negSucc 2826461476, Int.negSucc 1075120272, Int.ofNat 393704256, Int.ofNat 431894916, Int.ofNat 96897991, Int.negSucc 20943077, Int.negSucc 22592710, Int.negSucc 40847617,
    Int.negSucc 44146827, Int.ofNat 1530252, Int.ofNat 44284761, Int.ofNat 25697031, Int.negSucc 25594096, Int.negSucc 30349299, Int.ofNat 12730286, Int.ofNat 24907487,
    Int.negSucc 8294474, Int.negSucc 17228607, Int.ofNat 8420905, Int.ofNat 9365606, Int.negSucc 8349721, Int.negSucc 2361973, Int.ofNat 5859059, Int.negSucc 1898638,
    Int.negSucc 1947984, Int.ofNat 2127486, Int.negSucc 637001, Int.negSucc 452670, Int.ofNat 471975, Int.negSucc 4101, Int.negSucc 493723, Int.ofNat 787649
],
  [
    Int.negSucc 307696054743763, Int.ofNat 308687571172856, Int.ofNat 247422864015097, Int.negSucc 437022711069176, Int.ofNat 163080632131370, Int.ofNat 141285242795005, Int.negSucc 167580835672059, Int.ofNat 31287020346764,
    Int.ofNat 51482625896204, Int.negSucc 43910393341256, Int.ofNat 14530793163053, Int.negSucc 866752148694, Int.negSucc 1133072802212, Int.ofNat 530099329908, Int.negSucc 86825957693, Int.ofNat 28625171462,
    Int.negSucc 32589527609, Int.negSucc 40808062395, Int.ofNat 14598229124, Int.ofNat 35286330131, Int.ofNat 851052887, Int.negSucc 17265382040, Int.negSucc 4954554271, Int.ofNat 4944327171,
    Int.ofNat 2982666588, Int.negSucc 504791551, Int.negSucc 888116765, Int.negSucc 182757975, Int.ofNat 90117624, Int.ofNat 54384504, Int.ofNat 21375391, Int.ofNat 22378453,
    Int.ofNat 9607760, Int.negSucc 15177115, Int.negSucc 23791616, Int.negSucc 4505182, Int.ofNat 19535677, Int.ofNat 12943810, Int.negSucc 12555779, Int.negSucc 12901375,
    Int.ofNat 8922097, Int.ofNat 9250674, Int.negSucc 7879290, Int.negSucc 4326357, Int.ofNat 6356138, Int.ofNat 255664, Int.negSucc 3799592, Int.ofNat 1921064,
    Int.ofNat 904683, Int.negSucc 1484572, Int.ofNat 622652, Int.ofNat 201357, Int.negSucc 247645, Int.negSucc 252377, Int.ofNat 847408, Int.negSucc 1246247
]
]

private def cd_HH_l3a_c3_fst_p6 : List (List Int) := [
  [
    Int.ofNat 169652370826858, Int.negSucc 133121476878718, Int.negSucc 185525388253136, Int.ofNat 206044994954670, Int.negSucc 4466163552702, Int.negSucc 101003674778798, Int.ofNat 44515224573293, Int.ofNat 25422462154632,
    Int.negSucc 30708255841772, Int.ofNat 7652072746139, Int.ofNat 4590931634452, Int.negSucc 4499623362084, Int.ofNat 1857773999982, Int.negSucc 490176549609, Int.ofNat 75376802330, Int.negSucc 10014169985,
    Int.ofNat 17234941755, Int.ofNat 14092424010, Int.negSucc 14760657192, Int.negSucc 16131197900, Int.ofNat 6188464257, Int.ofNat 10504655708, Int.negSucc 315467117, Int.negSucc 4421546668,
    Int.negSucc 1120459131, Int.ofNat 1094361114, Int.ofNat 674941036, Int.negSucc 39068554, Int.negSucc 169391938, Int.negSucc 80770529, Int.negSucc 18513396, Int.ofNat 19870304,
    Int.ofNat 36155774, Int.ofNat 14513014, Int.negSucc 16466371, Int.negSucc 18124717, Int.ofNat 2768835, Int.ofNat 12790074, Int.ofNat 1777723, Int.negSucc 7884686,
    Int.negSucc 2059099, Int.ofNat 5078775, Int.ofNat 988094, Int.negSucc 3480191, Int.ofNat 471565, Int.ofNat 1761282, Int.negSucc 1060856, Int.negSucc 379710,
    Int.ofNat 711586, Int.negSucc 268783, Int.negSucc 92809, Int.ofNat 149182, Int.negSucc 102248, Int.ofNat 232010, Int.negSucc 432307, Int.ofNat 609809
],
  [
    Int.ofNat 44591489116873, Int.negSucc 83394385131500, Int.ofNat 15324578672039, Int.ofNat 99801276816527, Int.negSucc 112810405124907, Int.ofNat 3635057230677, Int.ofNat 74269329189707, Int.negSucc 49103250816854,
    Int.negSucc 4996209698646, Int.ofNat 23617432292616, Int.negSucc 15246924989035, Int.ofNat 5316512845444, Int.negSucc 1121897803031, Int.ofNat 129787026344, Int.negSucc 15707226651, Int.negSucc 9995893377,
    Int.ofNat 5293969646, Int.ofNat 14208908473, Int.ofNat 4557709293, Int.negSucc 8174030994, Int.negSucc 6492268284, Int.ofNat 1350090607, Int.ofNat 3445625217, Int.ofNat 983723254,
    Int.negSucc 764076894, Int.negSucc 678685637, Int.negSucc 122878701, Int.ofNat 113402128, Int.ofNat 111503742, Int.ofNat 66268058, Int.ofNat 13489057, Int.negSucc 40430853,
    Int.negSucc 50493287, Int.negSucc 5429945, Int.ofNat 36590117, Int.ofNat 23568792, Int.negSucc 17582182, Int.negSucc 23434345, Int.ofNat 7257636, Int.ofNat 17867185,
    Int.negSucc 4211604, Int.negSucc 12158696, Int.ofNat 4565431, Int.ofNat 6884179, Int.negSucc 5040765, Int.negSucc 2108796, Int.ofNat 3879519, Int.negSucc 955512,
    Int.negSucc 1420129, Int.ofNat 1355282, Int.negSucc 347419, Int.negSucc 296997, Int.ofNat 277930, Int.negSucc 73676, Int.negSucc 117631, Int.ofNat 194100
],
  [
    Int.negSucc 139064361321508, Int.ofNat 154308479319503, Int.ofNat 92246407595539, Int.negSucc 211509550978600, Int.ofNat 107882259194826, Int.ofNat 54615931572149, Int.negSucc 94903529455254, Int.ofNat 31242096306076,
    Int.ofNat 22300089920814, Int.negSucc 26443089453571, Int.ofNat 11597405806334, Int.negSucc 2379099313583, Int.negSucc 19619446677, Int.ofNat 160308092921, Int.negSucc 28629541502, Int.ofNat 15106111298,
    Int.negSucc 14766417325, Int.negSucc 21324881041, Int.ofNat 4093544585, Int.ofNat 16830179594, Int.ofNat 2619087900, Int.negSucc 7226509099, Int.negSucc 3096124664, Int.ofNat 1572617628,
    Int.ofNat 1376603093, Int.ofNat 30932891, Int.negSucc 274603410, Int.negSucc 93658569, Int.negSucc 9212679, Int.negSucc 12664035, Int.negSucc 113972, Int.ofNat 26001746,
    Int.ofNat 25523127, Int.negSucc 3445077, Int.negSucc 24389081, Int.negSucc 11440431, Int.ofNat 14714979, Int.ofNat 14469533, Int.negSucc 7757349, Int.negSucc 12136596,
    Int.ofNat 5102753, Int.ofNat 8430007, Int.negSucc 4831411, Int.negSucc 4426802, Int.ofNat 4439678, Int.ofNat 954640, Int.negSucc 3011649, Int.ofNat 1112349,
    Int.ofNat 916912, Int.negSucc 1110632, Int.ofNat 377601, Int.ofNat 192738, Int.negSucc 201065, Int.negSucc 67922, Int.ofNat 367073, Int.negSucc 545041
],
  [
    Int.ofNat 97160165561380, Int.negSucc 87888009693903, Int.negSucc 90823148869582, Int.ofNat 128971872529081, Int.negSucc 29402676709756, Int.negSucc 50589975577160, Int.ofNat 40539539719120, Int.ofNat 1154217485517,
    Int.negSucc 16859686688013, Int.ofNat 9586265486196, Int.negSucc 1330894162879, Int.negSucc 1012968090267, Int.ofNat 676632135508, Int.negSucc 218423298511, Int.ofNat 34490098897, Int.negSucc 7639740715,
    Int.ofNat 9887289949, Int.ofNat 10659628829, Int.negSucc 5897713046, Int.negSucc 10121904628, Int.ofNat 1029729653, Int.ofNat 5508075920, Int.ofNat 1020842576, Int.negSucc 1837967655,
    Int.negSucc 893806452, Int.ofNat 276849468, Int.ofNat 340373935, Int.ofNat 60807959, Int.negSucc 51737544, Int.negSucc 41667159, Int.negSucc 15451422, Int.ofNat 2724374,
    Int.ofNat 11057386, Int.ofNat 7089995, Int.negSucc 1392604, Int.negSucc 4554664, Int.negSucc 2250121, Int.ofNat 1351181, Int.ofNat 2502072, Int.ofNat 107426,
    Int.negSucc 2048276, Int.negSucc 253469, Int.ofNat 1634875, Int.negSucc 170312, Int.negSucc 996974, Int.ofNat 429088, Int.ofNat 376910, Int.negSucc 441680,
    Int.ofNat 30903, Int.ofNat 186212, Int.negSucc 132196, Int.negSucc 378, Int.ofNat 18293, Int.ofNat 116213, Int.negSucc 291829, Int.ofNat 424464
],
  [
    Int.negSucc 10823067842465, Int.negSucc 7867144176573, Int.ofNat 33481975563804, Int.ofNat 2331928941935, Int.negSucc 37510579713505, Int.ofNat 16664410410551, Int.ofNat 18350412019745, Int.negSucc 20536506347723,
    Int.ofNat 3034317843286, Int.ofNat 6804300981045, Int.negSucc 5853919449995, Int.ofNat 2484339021127, Int.negSucc 663168211756, Int.ofNat 118767309391, Int.negSucc 16477898762, Int.negSucc 1631243991,
    Int.negSucc 784551548, Int.ofNat 2337583259, Int.ofNat 3109265689, Int.negSucc 142187107, Int.negSucc 2286344583, Int.negSucc 1051549271, Int.ofNat 628414996, Int.ofNat 798687077,
    Int.ofNat 163527086, Int.negSucc 229271173, Int.negSucc 201412854, Int.negSucc 39274350, Int.ofNat 55929608, Int.ofNat 62133050, Int.ofNat 21532598, Int.negSucc 20904719,
    Int.negSucc 30401223, Int.negSucc 5682681, Int.ofNat 17873806, Int.ofNat 12466069, Int.negSucc 7260038, Int.negSucc 10755170, Int.ofNat 2366753, Int.ofNat 7606808,
    Int.negSucc 1088570, Int.negSucc 5077793, Int.ofNat 1319436, Int.ofNat 2986744, Int.negSucc 1738205, Int.negSucc 1067405, Int.ofNat 1509678, Int.negSucc 230317,
    Int.negSucc 613019, Int.ofNat 505483, Int.negSucc 99827, Int.negSucc 116515, Int.ofNat 102404, Int.negSucc 82822, Int.ofNat 90622, Int.negSucc 128730
],
  [
    Int.negSucc 41124755572838, Int.ofNat 55327185275289, Int.ofNat 14463842979159, Int.negSucc 71758367309406, Int.ofNat 54347599729780, Int.ofNat 10083609680427, Int.negSucc 40657115160013, Int.ofNat 20491886829038,
    Int.ofNat 5932778338614, Int.negSucc 12135147066469, Int.ofNat 6725636031922, Int.negSucc 2006276247314, Int.ofNat 317198633498, Int.negSucc 4635109534, Int.negSucc 1770957480, Int.ofNat 5738945610,
    Int.negSucc 4378861736, Int.negSucc 7930046278, Int.negSucc 5870578, Int.ofNat 5385625166, Int.ofNat 1673498371, Int.negSucc 1781724472, Int.negSucc 1077436682, Int.ofNat 153934111,
    Int.ofNat 249649042, Int.ofNat 70973945, Int.ofNat 43918983, Int.ofNat 21037925, Int.negSucc 31452273, Int.negSucc 46915213, Int.negSucc 15830345, Int.ofNat 21055745,
    Int.ofNat 26742604, Int.ofNat 2327382, Int.negSucc 18192961, Int.negSucc 10751086, Int.ofNat 8808137, Int.ofNat 10552368, Int.negSucc 3770388, Int.negSucc 7987121,
    Int.ofNat 2185934, Int.ofNat 5421238, Int.negSucc 2207038, Int.negSucc 3025692, Int.ofNat 2314606, Int.ofNat 895615, Int.negSucc 1765955, Int.ofNat 464171,
    Int.ofNat 622502, Int.negSucc 621221, Int.ofNat 172053, Int.ofNat 119466, Int.negSucc 112672, Int.ofNat 24700, Int.ofNat 55802, Int.negSucc 82330
],
  [
    Int.ofNat 43885684933407, Int.negSucc 49132240611035, Int.negSucc 28549232583567, Int.ofNat 67210966334465, Int.negSucc 35114561927649, Int.negSucc 16948819144041, Int.ofNat 30559980474996, Int.negSucc 10421646715590,
    Int.negSucc 6976299014359, Int.ofNat 8531183391367, Int.negSucc 3808914778019, Int.ofNat 810200107346, Int.negSucc 8651416573, Int.negSucc 48002439716, Int.ofNat 9011961870, Int.negSucc 4731965712,
    Int.ofNat 4436669396, Int.ofNat 6428652330, Int.negSucc 1318879128, Int.negSucc 4965431494, Int.negSucc 589605568, Int.ofNat 2098318333, Int.ofNat 734728407, Int.negSucc 474277821,
    Int.negSucc 297621290, Int.ofNat 27954690, Int.ofNat 41437221, Int.negSucc 2676316, Int.ofNat 6803361, Int.ofNat 17759099, Int.ofNat 5417809, Int.negSucc 10987463,
    Int.negSucc 12115370, Int.ofNat 274572, Int.ofNat 9461271, Int.ofNat 4780291, Int.negSucc 5168679, Int.negSucc 5332346, Int.ofNat 2521508, Int.ofNat 4266136,
    Int.negSucc 1582075, Int.negSucc 2932892, Int.ofNat 1507844, Int.ofNat 1573330, Int.negSucc 1432945, Int.negSucc 388784, Int.ofNat 1016149, Int.negSucc 337403,
    Int.negSucc 324143, Int.ofNat 367960, Int.negSucc 118990, Int.negSucc 62487, Int.ofNat 61287, Int.ofNat 13865, Int.negSucc 94273, Int.ofNat 136459
],
  [
    Int.negSucc 22650780022925, Int.ofNat 21485549204154, Int.ofNat 19860623007747, Int.negSucc 31027949548676, Int.ofNat 9178312471796, Int.ofNat 11167293624923, Int.negSucc 10758429817686, Int.ofNat 903394630807,
    Int.ofNat 3854033038682, Int.negSucc 2676504518979, Int.ofNat 649423643240, Int.ofNat 101984040365, Int.negSucc 124472618255, Int.ofNat 45467023317, Int.negSucc 7423702653, Int.ofNat 1909029084,
    Int.negSucc 2185088023, Int.negSucc 2529304218, Int.ofNat 1156497643, Int.ofNat 2253530594, Int.negSucc 117564799, Int.negSucc 1147173927, Int.negSucc 245979774, Int.ofNat 351812519,
    Int.ofNat 177367898, Int.negSucc 45458323, Int.negSucc 58124910, Int.negSucc 10714126, Int.ofNat 6341781, Int.ofNat 4816208, Int.ofNat 2444395, Int.ofNat 989473,
    Int.negSucc 559113, Int.negSucc 1302134, Int.negSucc 844184, Int.ofNat 230777, Int.ofNat 967421, Int.ofNat 395396, Int.negSucc 702360, Int.negSucc 523063,
    Int.ofNat 522248, Int.ofNat 391607, Int.negSucc 449846, Int.negSucc 160314, Int.ofNat 336216, Int.negSucc 24286, Int.negSucc 183666, Int.ofNat 113944,
    Int.ofNat 33472, Int.negSucc 74369, Int.ofNat 36274, Int.ofNat 7241, Int.negSucc 8886, Int.negSucc 24153, Int.ofNat 65749, Int.negSucc 94890
]
]

def cd_HH_l3a_c3_fst_M : List (List Int) := cd_HH_l3a_c3_fst_p0 ++ cd_HH_l3a_c3_fst_p1 ++ cd_HH_l3a_c3_fst_p2 ++ cd_HH_l3a_c3_fst_p3 ++ cd_HH_l3a_c3_fst_p4 ++ cd_HH_l3a_c3_fst_p5 ++ cd_HH_l3a_c3_fst_p6
def cd_HH_l3a_c3_fst : List (List Int) × Nat := (cd_HH_l3a_c3_fst_M, 720303288748576)

private def cd_HH_l3a_c3_snd_p0 : List (List Int) := [
  [
    Int.ofNat 2251157, Int.ofNat 2742792, Int.ofNat 4532478, Int.ofNat 2908412, Int.ofNat 4547466, Int.ofNat 3142134, Int.ofNat 4317557, Int.ofNat 3231856,
    Int.ofNat 3477418, Int.ofNat 2861700, Int.ofNat 1647671, Int.ofNat 1739858, Int.negSucc 1240151, Int.negSucc 78263, Int.negSucc 4435695, Int.negSucc 1788016,
    Int.negSucc 6085015, Int.negSucc 1913621, Int.negSucc 4066320, Int.ofNat 337425, Int.ofNat 1511782, Int.ofNat 2881874, Int.ofNat 6128256, Int.ofNat 1272178,
    Int.ofNat 4003916, Int.negSucc 4502420, Int.negSucc 2823327, Int.negSucc 4714678, Int.negSucc 3809579, Int.ofNat 5555898, Int.ofNat 1379801, Int.ofNat 7075283,
    Int.negSucc 191970, Int.negSucc 8723015, Int.negSucc 108728, Int.negSucc 3377847, Int.ofNat 5558812, Int.ofNat 11308602, Int.negSucc 10967095, Int.negSucc 9098057,
    Int.ofNat 10723023, Int.ofNat 3680759, Int.negSucc 6729920, Int.negSucc 457909, Int.ofNat 2985163, Int.negSucc 382757, Int.negSucc 971871, Int.ofNat 296413,
    Int.ofNat 230963, Int.negSucc 119734, Int.negSucc 36716, Int.ofNat 33629, Int.ofNat 2253, Int.negSucc 6877, Int.ofNat 502, Int.ofNat 1050
],
  [
    Int.negSucc 8887876, Int.ofNat 5075624, Int.negSucc 17694471, Int.ofNat 4604395, Int.negSucc 17217190, Int.ofNat 3630688, Int.negSucc 15658254, Int.ofNat 2150127,
    Int.negSucc 11997367, Int.ofNat 270652, Int.negSucc 5298141, Int.negSucc 1753010, Int.ofNat 4361523, Int.negSucc 3634625, Int.ofNat 14584733, Int.negSucc 5274012,
    Int.ofNat 20062281, Int.negSucc 6639676, Int.ofNat 14861540, Int.negSucc 6765937, Int.negSucc 1195040, Int.negSucc 2824439, Int.negSucc 16697605, Int.ofNat 6848084,
    Int.negSucc 15129219, Int.ofNat 14520503, Int.ofNat 3208535, Int.ofNat 4387771, Int.ofNat 13276674, Int.negSucc 17909282, Int.ofNat 2490482, Int.negSucc 11021956,
    Int.negSucc 4906345, Int.ofNat 22052193, Int.negSucc 3820298, Int.ofNat 3028067, Int.negSucc 3179133, Int.negSucc 22931684, Int.ofNat 16680925, Int.ofNat 19901691,
    Int.negSucc 19565583, Int.negSucc 8430387, Int.ofNat 13130432, Int.ofNat 1249265, Int.negSucc 5984652, Int.ofNat 726907, Int.ofNat 1962826, Int.negSucc 606091,
    Int.negSucc 463093, Int.ofNat 247526, Int.ofNat 71459, Int.negSucc 69606, Int.negSucc 3448, Int.ofNat 14340, Int.negSucc 1526, Int.negSucc 2193
],
  [
    Int.ofNat 4561843, Int.ofNat 5090789, Int.ofNat 9189908, Int.ofNat 5357880, Int.ofNat 9237965, Int.ofNat 5706826, Int.ofNat 8809778, Int.ofNat 5740839,
    Int.ofNat 7176917, Int.ofNat 4884741, Int.ofNat 3581342, Int.ofNat 2643974, Int.negSucc 2123568, Int.negSucc 775803, Int.negSucc 8475243, Int.negSucc 3740598,
    Int.negSucc 11847882, Int.negSucc 3445066, Int.negSucc 8092067, Int.ofNat 1369135, Int.ofNat 2605472, Int.ofNat 6262874, Int.ofNat 11534681, Int.ofNat 2511602,
    Int.ofNat 7634614, Int.negSucc 9318233, Int.negSucc 5115525, Int.negSucc 9579187, Int.negSucc 6819108, Int.ofNat 11000417, Int.ofNat 2520038, Int.ofNat 14033200,
    Int.negSucc 1131937, Int.negSucc 16921212, Int.ofNat 108303, Int.negSucc 6650777, Int.ofNat 11395351, Int.ofNat 21595054, Int.negSucc 22090296, Int.negSucc 17011626,
    Int.ofNat 21260913, Int.ofNat 6608658, Int.negSucc 13179513, Int.negSucc 607020, Int.ofNat 5783001, Int.negSucc 846910, Int.negSucc 1861994, Int.ofNat 602889,
    Int.ofNat 436244, Int.negSucc 237409, Int.negSucc 67487, Int.ofNat 65758, Int.ofNat 3507, Int.negSucc 13323, Int.ofNat 1149, Int.ofNat 2014
],
  [
    Int.negSucc 9223759, Int.ofNat 5920026, Int.negSucc 18357951, Int.ofNat 5570163, Int.negSucc 17850991, Int.ofNat 4820682, Int.negSucc 16229809, Int.ofNat 3614269,
    Int.negSucc 12467037, Int.ofNat 1946859, Int.negSucc 5639309, Int.negSucc 108116, Int.ofNat 4132700, Int.negSucc 2464560, Int.ofNat 14403343, Int.negSucc 5081611,
    Int.ofNat 19886835, Int.negSucc 7614347, Int.ofNat 14821082, Int.negSucc 8356330, Int.negSucc 776183, Int.negSucc 3824945, Int.negSucc 15721402, Int.ofNat 7228205,
    Int.negSucc 14384636, Int.ofNat 15494366, Int.ofNat 2506937, Int.ofNat 4531682, Int.ofNat 11727131, Int.negSucc 18162576, Int.ofNat 2740001, Int.negSucc 10637788,
    Int.negSucc 3232977, Int.ofNat 21396976, Int.negSucc 4468571, Int.ofNat 2419546, Int.negSucc 4065865, Int.negSucc 20675627, Int.ofNat 17529291, Int.ofNat 17378350,
    Int.negSucc 19658846, Int.negSucc 6770989, Int.ofNat 12830895, Int.ofNat 513339, Int.negSucc 5711888, Int.ofNat 954291, Int.ofNat 1826510, Int.negSucc 652169,
    Int.negSucc 415855, Int.ofNat 251341, Int.ofNat 59373, Int.negSucc 68478, Int.negSucc 1110, Int.ofNat 13816, Int.negSucc 1934, Int.negSucc 2064
],
  [
    Int.ofNat 4722151, Int.ofNat 3650664, Int.ofNat 9525239, Int.ofNat 3731209, Int.ofNat 9620106, Int.ofNat 3743338, Int.ofNat 9279503, Int.ofNat 3385205,
    Int.ofNat 7789466, Int.ofNat 2265342, Int.ofNat 4402666, Int.ofNat 160124, Int.negSucc 1054255, Int.negSucc 2465712, Int.negSucc 7247667, Int.negSucc 3973381,
    Int.negSucc 10832129, Int.negSucc 2087728, Int.negSucc 7968674, Int.ofNat 3444870, Int.ofNat 1280152, Int.ofNat 7521118, Int.ofNat 9305423, Int.ofNat 2206226,
    Int.ofNat 6577070, Int.negSucc 10132995, Int.negSucc 3413841, Int.negSucc 9747400, Int.negSucc 4515983, Int.ofNat 10580777, Int.ofNat 1654922, Int.ofNat 13394912,
    Int.negSucc 3129207, Int.negSucc 15171679, Int.ofNat 1126161, Int.negSucc 6191782, Int.ofNat 11789508, Int.ofNat 18304417, Int.negSucc 21981019, Int.negSucc 13360651,
    Int.ofNat 20265406, Int.ofNat 4368249, Int.negSucc 12107536, Int.ofNat 271170, Int.ofNat 5132669, Int.negSucc 1058184, Int.negSucc 1591965, Int.ofNat 618737,
    Int.ofNat 354396, Int.negSucc 226659, Int.negSucc 49200, Int.ofNat 60147, Int.ofNat 585, Int.negSucc 11826, Int.ofNat 1542, Int.ofNat 1729
],
  [
    Int.negSucc 9530369, Int.ofNat 7341643, Int.negSucc 18960170, Int.ofNat 7232295, Int.negSucc 18419673, Int.ofNat 6929683, Int.negSucc 16746157, Int.ofNat 6276888,
    Int.negSucc 12934718, Int.ofNat 5056987, Int.negSucc 6116705, Int.ofNat 2998849, Int.ofNat 3516468, Int.negSucc 187946, Int.ofNat 13521774, Int.negSucc 4567034,
    Int.ofNat 18849369, Int.negSucc 9205358, Int.ofNat 14253237, Int.negSucc 11061048, Int.ofNat 89520, Int.negSucc 5559800, Int.negSucc 13308637, Int.ofNat 7699289,
    Int.negSucc 12513748, Int.ofNat 16773378, Int.ofNat 1052429, Int.ofNat 4638378, Int.ofNat 8423933, Int.negSucc 17985900, Int.ofNat 3160188, Int.negSucc 9546258,
    Int.negSucc 15105, Int.ofNat 19398098, Int.negSucc 5549614, Int.ofNat 1215886, Int.negSucc 5522652, Int.negSucc 15735710, Int.ofNat 18434955, Int.ofNat 12050973,
    Int.negSucc 19092593, Int.negSucc 3435177, Int.ofNat 11791815, Int.negSucc 874672, Int.negSucc 4989353, Int.ofNat 1341729, Int.ofNat 1503772, Int.negSucc 713446,
    Int.negSucc 312108, Int.ofNat 248965, Int.ofNat 34589, Int.negSucc 63785, Int.ofNat 3292, Int.ofNat 12316, Int.negSucc 2625, Int.negSucc 1746
],
  [
    Int.ofNat 4903671, Int.ofNat 561822, Int.ofNat 9903606, Int.ofNat 358519, Int.ofNat 10053726, Int.negSucc 117655, Int.ofNat 9837880, Int.negSucc 976881,
    Int.ofNat 8591135, Int.negSucc 2271721, Int.ofNat 5610927, Int.negSucc 3777154, Int.ofNat 686248, Int.negSucc 4687888, Int.negSucc 5108598, Int.negSucc 3568162,
    Int.negSucc 8996852, Int.ofNat 724546, Int.negSucc 7736410, Int.ofNat 6752668, Int.negSucc 1084455, Int.ofNat 8817296, Int.ofNat 5475950, Int.ofNat 1103976,
    Int.ofNat 5033099, Int.negSucc 11030489, Int.negSucc 326784, Int.negSucc 9158839, Int.negSucc 1072316, Int.ofNat 9600304, Int.negSucc 185824, Int.ofNat 11478827,
    Int.negSucc 5603942, Int.negSucc 11769017, Int.ofNat 2883627, Int.negSucc 5016836, Int.ofNat 11076489, Int.ofNat 12280269, Int.negSucc 20005432, Int.negSucc 7144981,
    Int.ofNat 17275476, Int.ofNat 799542, Int.negSucc 9646699, Int.ofNat 1539977, Int.ofNat 3802178, Int.negSucc 1295895, Int.negSucc 1077016, Int.ofNat 598966,
    Int.ofNat 206893, Int.negSucc 194777, Int.negSucc 18227, Int.ofNat 47551, Int.negSucc 3882, Int.negSucc 8765, Int.ofNat 2047, Int.ofNat 1182
],
  [
    Int.negSucc 8990304, Int.ofNat 8544698, Int.negSucc 17884337, Int.ofNat 8777523, Int.negSucc 17379918, Int.ofNat 9121012, Int.negSucc 15847503, Int.ofNat 9298053,
    Int.negSucc 12407266, Int.ofNat 8823139, Int.negSucc 6336013, Int.ofNat 6982045, Int.ofNat 2126055, Int.ofNat 2997397, Int.ofNat 10816750, Int.negSucc 3339504,
    Int.ofNat 15523380, Int.negSucc 10405202, Int.ofNat 12178394, Int.negSucc 13657692, Int.ofNat 1449699, Int.negSucc 7469191, Int.negSucc 8609327, Int.ofNat 7458143,
    Int.negSucc 8825603, Int.ofNat 16865159, Int.negSucc 1178673, Int.ofNat 4495321, Int.ofNat 3120759, Int.negSucc 15914380, Int.ofNat 3532032, Int.negSucc 7326385,
    Int.ofNat 4334058, Int.ofNat 14771914, Int.negSucc 6518287, Int.negSucc 314449, Int.negSucc 6935290, Int.negSucc 7731470, Int.ofNat 17862750, Int.ofNat 3798090,
    Int.negSucc 16463714, Int.ofNat 1350391, Int.ofNat 9232852, Int.negSucc 2640218, Int.negSucc 3523344, Int.ofNat 1724317, Int.ofNat 920180, Int.negSucc 723024,
    Int.negSucc 141534, Int.ofNat 220379, Int.negSucc 2128, Int.negSucc 50960, Int.ofNat 8852, Int.ofNat 9038, Int.negSucc 3280, Int.negSucc 1140
]
]

private def cd_HH_l3a_c3_snd_p1 : List (List Int) := [
  [
    Int.ofNat 4860028, Int.negSucc 4443427, Int.ofNat 9822270, Int.negSucc 4967636, Int.ofNat 10013538, Int.negSucc 5953458, Int.ofNat 9946842, Int.negSucc 7211730,
    Int.ofNat 9075643, Int.negSucc 8308734, Int.ofNat 6811527, Int.negSucc 8452319, Int.ofNat 2903488, Int.negSucc 6555786, Int.negSucc 2015761, Int.negSucc 1795367,
    Int.negSucc 6139091, Int.ofNat 5117511, Int.negSucc 7195484, Int.ofNat 10590210, Int.negSucc 4379834, Int.ofNat 9073204, Int.ofNat 183045, Int.negSucc 1186357,
    Int.ofNat 3240551, Int.negSucc 11181418, Int.ofNat 4069271, Int.negSucc 6897040, Int.ofNat 2808948, Int.ofNat 7621131, Int.negSucc 3168518, Int.ofNat 7472634,
    Int.negSucc 7360274, Int.negSucc 6320652, Int.ofNat 5163269, Int.negSucc 2814315, Int.ofNat 7806656, Int.ofNat 3435356, Int.negSucc 14230575, Int.ofNat 1215542,
    Int.ofNat 10958764, Int.negSucc 3552435, Int.negSucc 5202632, Int.ofNat 2831604, Int.ofNat 1614862, Int.negSucc 1391757, Int.negSucc 287219, Int.ofNat 486755,
    Int.negSucc 5203, Int.negSucc 127140, Int.ofNat 22822, Int.ofNat 25095, Int.negSucc 8902, Int.negSucc 3720, Int.ofNat 2410, Int.ofNat 336
],
  [
    Int.negSucc 6391053, Int.ofNat 7950740, Int.negSucc 12740948, Int.ofNat 8571291, Int.negSucc 12475639, Int.ofNat 9675514, Int.negSucc 11582607, Int.ofNat 10909018,
    Int.negSucc 9501460, Int.ofNat 11571740, Int.negSucc 5790802, Int.ofNat 10557863, Int.negSucc 616044, Int.ofNat 6624159, Int.ofNat 4753221, Int.negSucc 662742,
    Int.ofNat 8043308, Int.negSucc 9312860, Int.ofNat 7350395, Int.negSucc 13977499, Int.ofNat 3289929, Int.negSucc 8730166, Int.negSucc 784437, Int.ofNat 5038428,
    Int.negSucc 2635296, Int.ofNat 13538922, Int.negSucc 3987536, Int.ofNat 4113501, Int.negSucc 4073220, Int.negSucc 9918669, Int.ofNat 3422026, Int.negSucc 3909104,
    Int.ofNat 8894078, Int.ofNat 6150808, Int.negSucc 6416457, Int.negSucc 1341495, Int.negSucc 7538639, Int.ofNat 2747220, Int.ofNat 13956033, Int.negSucc 6512971,
    Int.negSucc 10233143, Int.ofNat 6688921, Int.ofNat 4404887, Int.negSucc 4186815, Int.negSucc 1087486, Int.ofNat 1824187, Int.ofNat 43541, Int.negSucc 585224,
    Int.ofNat 89284, Int.ofNat 140631, Int.negSucc 45113, Int.negSucc 25047, Int.ofNat 13564, Int.ofNat 3230, Int.negSucc 3353, Int.negSucc 175
],
  [
    Int.ofNat 3970820, Int.negSucc 9830479, Int.ofNat 8037030, Int.negSucc 10610813, Int.ofNat 8255731, Int.negSucc 11957303, Int.ofNat 8396943, Int.negSucc 13352323,
    Int.ofNat 8144940, Int.negSucc 13865321, Int.ofNat 7134963, Int.negSucc 12201359, Int.ofNat 5086238, Int.negSucc 7200786, Int.ofNat 1971403, Int.ofNat 996618,
    Int.negSucc 1854930, Int.ofNat 9559825, Int.negSucc 5568143, Int.ofNat 13075642, Int.negSucc 7668520, Int.ofNat 7409655, Int.negSucc 5897204, Int.negSucc 3879782,
    Int.ofNat 1026867, Int.negSucc 9250822, Int.ofNat 8654118, Int.negSucc 2809004, Int.ofNat 6325011, Int.ofNat 3965353, Int.negSucc 6410649, Int.ofNat 1419506,
    Int.negSucc 7444561, Int.ofNat 1065973, Int.ofNat 6978359, Int.ofNat 146548, Int.ofNat 1858572, Int.negSucc 7025315, Int.negSucc 4217856, Int.ofNat 10180916,
    Int.ofNat 1236240, Int.negSucc 7583596, Int.ofNat 1038369, Int.ofNat 3625691, Int.negSucc 1241516, Int.negSucc 1177391, Int.ofNat 678374, Int.ofNat 246620,
    Int.negSucc 246310, Int.negSucc 20628, Int.ofNat 64622, Int.negSucc 6376, Int.negSucc 12637, Int.ofNat 2910, Int.ofNat 2291, Int.negSucc 708
],
  [
    Int.negSucc 866585, Int.ofNat 3739709, Int.negSucc 1829807, Int.ofNat 4671551, Int.negSucc 2117873, Int.ofNat 6445153, Int.negSucc 2592909, Int.ofNat 8763995,
    Int.negSucc 3247907, Int.ofNat 10934333, Int.negSucc 4054479, Int.ofNat 11742852, Int.negSucc 4879282, Int.ofNat 9703500, Int.negSucc 5286228, Int.ofNat 4019261,
    Int.negSucc 4317873, Int.negSucc 3875885, Int.negSucc 766726, Int.negSucc 9610786, Int.ofNat 5230788, Int.negSucc 8423990, Int.ofNat 9706592, Int.negSucc 912735,
    Int.ofNat 5802015, Int.ofNat 5028080, Int.negSucc 6599679, Int.ofNat 3795037, Int.negSucc 11897342, Int.ofNat 1129356, Int.ofNat 2263504, Int.negSucc 27927,
    Int.ofNat 12084912, Int.negSucc 6356351, Int.negSucc 4187056, Int.negSucc 669185, Int.negSucc 6743539, Int.ofNat 13101581, Int.ofNat 5810971, Int.negSucc 16111458,
    Int.negSucc 127937, Int.ofNat 10712635, Int.negSucc 2507615, Int.negSucc 4640484, Int.ofNat 2082369, Int.ofNat 1347625, Int.negSucc 993139, Int.negSucc 230454,
    Int.ofNat 330287, Int.negSucc 351, Int.negSucc 80556, Int.ofNat 14090, Int.ofNat 14508, Int.negSucc 4785, Int.negSucc 2269, Int.ofNat 1037
],
  [
    Int.ofNat 1212150, Int.negSucc 10887409, Int.ofNat 2511803, Int.negSucc 11738784, Int.ofNat 2788884, Int.negSucc 13168350, Int.ofNat 3299201, Int.negSucc 14535235,
    Int.ofNat 4100347, Int.negSucc 14742834, Int.ofNat 5186196, Int.negSucc 12392935, Int.ofNat 6281160, Int.negSucc 6506907, Int.ofNat 6526863, Int.ofNat 2107244,
    Int.ofNat 4409584, Int.ofNat 9721762, Int.negSucc 1240088, Int.ofNat 10982651, Int.negSucc 8663490, Int.ofNat 4140350, Int.negSucc 11290417, Int.negSucc 3984322,
    Int.negSucc 2708608, Int.negSucc 3763265, Int.ofNat 10600263, Int.ofNat 1312698, Int.ofNat 9127291, Int.negSucc 2057066, Int.negSucc 7119906, Int.negSucc 4652426,
    Int.negSucc 6331111, Int.ofNat 9155548, Int.ofNat 6243797, Int.ofNat 2487234, Int.negSucc 3479151, Int.negSucc 15850324, Int.ofNat 6409409, Int.ofNat 16835012,
    Int.negSucc 8820087, Int.negSucc 9785999, Int.ofNat 7128857, Int.ofNat 3481610, Int.negSucc 3842720, Int.negSucc 631719, Int.ofNat 1487816, Int.negSucc 72856,
    Int.negSucc 426295, Int.ofNat 96534, Int.ofNat 89313, Int.negSucc 37494, Int.negSucc 12766, Int.ofNat 9042, Int.ofNat 1437, Int.negSucc 1605
],
  [
    Int.ofNat 6208521, Int.negSucc 3797891, Int.ofNat 12145534, Int.negSucc 2829496, Int.ofNat 11165431, Int.negSucc 866034, Int.ofNat 9010481, Int.ofNat 2029333,
    Int.ofNat 5056211, Int.ofNat 5498327, Int.negSucc 1096480, Int.ofNat 8698222, Int.negSucc 8885769, Int.ofNat 10351275, Int.negSucc 15886210, Int.ofNat 9270059,
    Int.negSucc 17645291, Int.ofNat 5249207, Int.negSucc 9917496, Int.negSucc 452975, Int.ofNat 5970767, Int.negSucc 5825882, Int.ofNat 18712424, Int.negSucc 8963097,
    Int.ofNat 13562067, Int.negSucc 6912775, Int.negSucc 7306566, Int.ofNat 3484839, Int.negSucc 16827722, Int.ofNat 14038187, Int.negSucc 127010, Int.ofNat 2922730,
    Int.ofNat 11781033, Int.negSucc 18363837, Int.ofNat 185882, Int.ofNat 1797045, Int.negSucc 4437950, Int.ofNat 18563639, Int.negSucc 4432246, Int.negSucc 20194778,
    Int.ofNat 10618047, Int.ofNat 10961088, Int.negSucc 9039921, Int.negSucc 3329667, Int.ofNat 4755362, Int.ofNat 285502, Int.negSucc 1751346, Int.ofNat 259047,
    Int.ofNat 467623, Int.negSucc 159186, Int.negSucc 87818, Int.ofNat 52763, Int.ofNat 9620, Int.negSucc 11986, Int.negSucc 66, Int.ofNat 2006
],
  [
    Int.negSucc 3754701, Int.negSucc 2145025, Int.negSucc 7415814, Int.negSucc 2793720, Int.negSucc 7016497, Int.negSucc 3991005, Int.negSucc 5964367, Int.negSucc 5461214,
    Int.negSucc 3751169, Int.negSucc 6660363, Int.ofNat 51610, Int.negSucc 6808616, Int.ofNat 5251269, Int.negSucc 5248562, Int.ofNat 10272047, Int.negSucc 2166996,
    Int.ofNat 11853277, Int.ofNat 884240, Int.ofNat 6619613, Int.ofNat 1904856, Int.negSucc 4672688, Int.ofNat 1127354, Int.negSucc 13466364, Int.ofNat 1971346,
    Int.negSucc 8757661, Int.ofNat 5073257, Int.ofNat 6471476, Int.ofNat 2086054, Int.ofNat 11007053, Int.negSucc 9612677, Int.negSucc 1929872, Int.negSucc 6881784,
    Int.negSucc 5880419, Int.ofNat 14778091, Int.ofNat 1033021, Int.ofNat 2214523, Int.negSucc 2331396, Int.negSucc 18101297, Int.ofNat 10025899, Int.ofNat 17397502,
    Int.negSucc 12851709, Int.negSucc 8737585, Int.ofNat 9327111, Int.ofNat 2333208, Int.negSucc 4565765, Int.negSucc 1429, Int.ofNat 1613105, Int.negSucc 304655,
    Int.negSucc 418029, Int.ofNat 158228, Int.ofNat 76102, Int.negSucc 49698, Int.negSucc 7821, Int.ofNat 10911, Int.negSucc 2, Int.negSucc 1781
],
  [
    Int.ofNat 9525606, Int.negSucc 9221493, Int.ofNat 18762645, Int.negSucc 8689046, Int.ofNat 17663752, Int.negSucc 7492253, Int.ofNat 15097687, Int.negSucc 5428861,
    Int.ofNat 10180125, Int.negSucc 2352255, Int.ofNat 2313200, Int.ofNat 1651026, Int.negSucc 7866304, Int.ofNat 6075852, Int.negSucc 17396608, Int.ofNat 9850506,
    Int.negSucc 20923443, Int.ofNat 11246202, Int.negSucc 13512849, Int.ofNat 8065811, Int.ofNat 3307874, Int.negSucc 907956, Int.ofNat 17453826, Int.negSucc 12065183,
    Int.ofNat 14212146, Int.negSucc 14136595, Int.negSucc 3957582, Int.ofNat 1753058, Int.negSucc 13275514, Int.ofNat 18632679, Int.negSucc 2662324, Int.ofNat 3961724,
    Int.ofNat 6235486, Int.negSucc 19960865, Int.ofNat 4198455, Int.ofNat 3072827, Int.negSucc 1006493, Int.ofNat 14435739, Int.negSucc 10527890, Int.negSucc 14120991,
    Int.ofNat 14408698, Int.ofNat 5997248, Int.negSucc 10150146, Int.negSucc 655563, Int.ofNat 4707126, Int.negSucc 739011, Int.negSucc 1543235, Int.ofNat 545015,
    Int.ofNat 356835, Int.negSucc 215856, Int.negSucc 51273, Int.ofNat 59786, Int.ofNat 789, Int.negSucc 12255, Int.ofNat 1850, Int.ofNat 1852
]
]

private def cd_HH_l3a_c3_snd_p2 : List (List Int) := [
  [
    Int.negSucc 7762108, Int.ofNat 12476042, Int.negSucc 15441835, Int.ofNat 12310635, Int.negSucc 15023764, Int.ofNat 11741481, Int.negSucc 13773583, Int.ofNat 10321857,
    Int.negSucc 10964107, Int.ofNat 7505264, Int.negSucc 5928788, Int.ofNat 2912200, Int.ofNat 1333398, Int.negSucc 3196173, Int.ofNat 9330741, Int.negSucc 9350565,
    Int.ofNat 14646012, Int.negSucc 12670513, Int.ofNat 13109338, Int.negSucc 9886653, Int.ofNat 3397377, Int.negSucc 293773, Int.negSucc 8909014, Int.ofNat 10587944,
    Int.negSucc 12804310, Int.ofNat 11886595, Int.negSucc 3007598, Int.negSucc 1133179, Int.ofNat 9300151, Int.negSucc 13157299, Int.ofNat 7118431, Int.negSucc 3155746,
    Int.negSucc 5556414, Int.ofNat 12562680, Int.negSucc 6284352, Int.negSucc 631144, Int.ofNat 5417690, Int.negSucc 9947367, Int.ofNat 2815613, Int.ofNat 8953206,
    Int.negSucc 6471370, Int.negSucc 3688569, Int.ofNat 4872310, Int.ofNat 465699, Int.negSucc 2253897, Int.ofNat 355164, Int.ofNat 716355, Int.negSucc 267135,
    Int.negSucc 156150, Int.ofNat 103138, Int.ofNat 19536, Int.negSucc 27722, Int.ofNat 765, Int.ofNat 5617, Int.negSucc 1235, Int.negSucc 834
],
  [
    Int.ofNat 3398339, Int.negSucc 4733693, Int.ofNat 6832776, Int.negSucc 5025841, Int.ofNat 6866253, Int.negSucc 5524002, Int.ofNat 6675479, Int.negSucc 6022097,
    Int.ofNat 5921202, Int.negSucc 6146946, Int.ofNat 4255425, Int.negSucc 5357104, Int.ofNat 1560777, Int.negSucc 3104241, Int.negSucc 1721651, Int.ofNat 706225,
    Int.negSucc 4428246, Int.ofNat 4999937, Int.negSucc 5096836, Int.ofNat 7185080, Int.negSucc 3108324, Int.ofNat 4486424, Int.ofNat 333619, Int.negSucc 2445217,
    Int.ofNat 2894924, Int.negSucc 7061177, Int.ofNat 3126635, Int.negSucc 2738313, Int.ofNat 879687, Int.ofNat 5121357, Int.negSucc 2981398, Int.ofNat 3245149,
    Int.negSucc 3214309, Int.negSucc 3740476, Int.ofNat 3750956, Int.negSucc 788048, Int.ofNat 2526352, Int.ofNat 1240812, Int.negSucc 6275531, Int.ofNat 1040500,
    Int.ofNat 5047163, Int.negSucc 2097743, Int.negSucc 2364047, Int.ofNat 1580132, Int.ofNat 681068, Int.negSucc 751634, Int.negSucc 87935, Int.ofNat 254479,
    Int.negSucc 21627, Int.negSucc 63765, Int.ofNat 16343, Int.ofNat 11876, Int.negSucc 5432, Int.negSucc 1643, Int.ofNat 1421, Int.ofNat 120
],
  [
    Int.negSucc 3717520, Int.ofNat 12319276, Int.negSucc 7473043, Int.ofNat 12759065, Int.negSucc 7533285, Int.ofNat 13357200, Int.negSucc 7457962, Int.ofNat 13509158,
    Int.negSucc 7002554, Int.ofNat 12291656, Int.negSucc 5881267, Int.ofNat 8697024, Int.negSucc 3850716, Int.ofNat 2311654, Int.negSucc 836243, Int.negSucc 5599258,
    Int.ofNat 2870944, Int.negSucc 11405569, Int.ofNat 6277775, Int.negSucc 10552692, Int.ofNat 7358594, Int.negSucc 2137295, Int.ofNat 3747695, Int.ofNat 6916404,
    Int.negSucc 3947272, Int.ofNat 6626778, Int.negSucc 8359965, Int.negSucc 1634111, Int.negSucc 1407872, Int.negSucc 3571973, Int.ofNat 7919364, Int.ofNat 1836780,
    Int.ofNat 719081, Int.negSucc 1031590, Int.negSucc 6526555, Int.negSucc 1534183, Int.ofNat 5721189, Int.ofNat 5483714, Int.negSucc 4524743, Int.negSucc 6321880,
    Int.ofNat 4048108, Int.ofNat 4086777, Int.negSucc 3025313, Int.negSucc 1647519, Int.ofNat 1665943, Int.ofNat 381249, Int.negSucc 676627, Int.negSucc 7124,
    Int.ofNat 205378, Int.negSucc 33799, Int.negSucc 46139, Int.ofNat 15463, Int.ofNat 7418, Int.negSucc 3904, Int.negSucc 1155, Int.ofNat 723
],
  [
    Int.negSucc 6913689, Int.ofNat 6235748, Int.negSucc 13440151, Int.ofNat 5435351, Int.negSucc 12105862, Int.ofNat 3752055, Int.negSucc 9356394, Int.ofNat 1111591,
    Int.negSucc 4627082, Int.negSucc 2377386, Int.ofNat 2283670, Int.negSucc 6212074, Int.ofNat 10448680, Int.negSucc 9374365, Int.ofNat 17052013, Int.negSucc 10477144,
    Int.ofNat 17634818, Int.negSucc 8267020, Int.ofNat 8778327, Int.negSucc 2385330, Int.negSucc 6824845, Int.ofNat 5686205, Int.negSucc 17651637, Int.ofNat 11504134,
    Int.negSucc 11432714, Int.ofNat 8217966, Int.ofNat 7091936, Int.negSucc 5778760, Int.ofNat 13997779, Int.negSucc 14734939, Int.negSucc 40558, Int.ofNat 756660,
    Int.negSucc 9142416, Int.ofNat 16449084, Int.negSucc 1067693, Int.negSucc 5614211, Int.ofNat 3958277, Int.negSucc 10955864, Int.ofNat 3978343, Int.ofNat 13331569,
    Int.negSucc 9083044, Int.negSucc 7009578, Int.ofNat 7529255, Int.ofNat 1753064, Int.negSucc 3857333, Int.ofNat 149100, Int.ofNat 1374933, Int.negSucc 330409,
    Int.negSucc 349625, Int.ofNat 158646, Int.ofNat 59641, Int.negSucc 48346, Int.negSucc 4469, Int.ofNat 10529, Int.negSucc 808, Int.negSucc 1688
],
  [
    Int.ofNat 7642932, Int.negSucc 11799998, Int.ofNat 15075079, Int.negSucc 11140174, Int.ofNat 14269343, Int.negSucc 9599800, Int.ofNat 12375270, Int.negSucc 6826789,
    Int.ofNat 8706402, Int.negSucc 2552977, Int.ofNat 2728583, Int.ofNat 3038729, Int.negSucc 5268834, Int.ofNat 8879942, Int.negSucc 13306935, Int.ofNat 12821947,
    Int.negSucc 17377401, Int.ofNat 12196260, Int.negSucc 13020789, Int.ofNat 5519194, Int.ofNat 270601, Int.negSucc 5103102, Int.ofNat 14375492, Int.negSucc 12825130,
    Int.ofNat 15362593, Int.negSucc 9430999, Int.negSucc 885975, Int.ofNat 5046487, Int.negSucc 15287313, Int.ofNat 14251988, Int.negSucc 5777640, Int.ofNat 839705,
    Int.ofNat 11879123, Int.negSucc 15377890, Int.ofNat 4231995, Int.ofNat 2484777, Int.negSucc 9780786, Int.ofNat 13727814, Int.ofNat 1564498, Int.negSucc 15139023,
    Int.ofNat 5178852, Int.ofNat 8205337, Int.negSucc 5416250, Int.negSucc 2527276, Int.ofNat 2986677, Int.ofNat 270496, Int.negSucc 1108225, Int.ofNat 151961,
    Int.ofNat 293077, Int.negSucc 99602, Int.negSucc 53804, Int.ofNat 33229, Int.ofNat 5481, Int.negSucc 7645, Int.ofNat 279, Int.ofNat 1285
],
  [
    Int.negSucc 4510334, Int.ofNat 5243007, Int.negSucc 8961989, Int.ofNat 5041750, Int.negSucc 8678163, Int.ofNat 4553507, Int.negSucc 7855677, Int.ofNat 3634645,
    Int.negSucc 6036078, Int.ofNat 2148096, Int.negSucc 2809665, Int.ofNat 70047, Int.ofNat 1775157, Int.negSucc 2377427, Int.ofNat 6652334, Int.negSucc 4613076,
    Int.ofNat 9479486, Int.negSucc 5670378, Int.ofNat 7566794, Int.negSucc 4393267, Int.ofNat 526294, Int.negSucc 196851, Int.negSucc 7077166, Int.ofNat 5266402,
    Int.negSucc 7759478, Int.ofNat 6890400, Int.ofNat 44615, Int.ofNat 163149, Int.ofNat 6500985, Int.negSucc 8372011, Int.ofNat 2794624, Int.negSucc 3160027,
    Int.negSucc 3481923, Int.ofNat 9191525, Int.negSucc 2746181, Int.ofNat 215140, Int.ofNat 1541688, Int.negSucc 8522289, Int.ofNat 4106284, Int.ofNat 7774808,
    Int.negSucc 6230383, Int.negSucc 3424529, Int.ofNat 4486126, Int.ofNat 599377, Int.negSucc 2099008, Int.ofNat 221592, Int.ofNat 694036, Int.negSucc 209771,
    Int.negSucc 163263, Int.ofNat 87406, Int.ofNat 24778, Int.negSucc 24710, Int.negSucc 1008, Int.ofNat 5137, Int.negSucc 662, Int.negSucc 789
],
  [
    Int.ofNat 5344092, Int.negSucc 13050076, Int.ofNat 10654258, Int.negSucc 13123468, Int.ofNat 10453161, Int.negSucc 12988945, Int.ofNat 9796850, Int.negSucc 12087622,
    Int.ofNat 8259631, Int.negSucc 9666441, Int.ofNat 5423741, Int.negSucc 5081155, Int.ofNat 1171089, Int.ofNat 1563050, Int.negSucc 3907123, Int.ofNat 8578967,
    Int.negSucc 8201186, Int.ofNat 12436181, Int.negSucc 9330622, Int.ofNat 9419257, Int.negSucc 5459567, Int.negSucc 296574, Int.ofNat 2368362, Int.negSucc 9390198,
    Int.ofNat 8557628, Int.negSucc 8022958, Int.ofNat 5877084, Int.ofNat 2808133, Int.negSucc 4660976, Int.ofNat 7534568, Int.negSucc 7941436, Int.negSucc 742607,
    Int.ofNat 3998804, Int.negSucc 4788298, Int.ofNat 6222482, Int.ofNat 1626852, Int.negSucc 7842401, Int.ofNat 1533039, Int.ofNat 4015721, Int.negSucc 1364055,
    Int.negSucc 1138536, Int.ofNat 298111, Int.ofNat 239394, Int.ofNat 143070, Int.negSucc 111441, Int.negSucc 129100, Int.ofNat 77401, Int.ofNat 46371,
    Int.negSucc 37448, Int.negSucc 8629, Int.ofNat 12260, Int.ofNat 376, Int.negSucc 2968, Int.ofNat 104, Int.ofNat 842, Int.negSucc 56
],
  [
    Int.ofNat 6255097, Int.negSucc 5917495, Int.ofNat 12108935, Int.negSucc 5309834, Int.ofNat 10752044, Int.negSucc 4012585, Int.ofNat 8034047, Int.negSucc 1925891,
    Int.ofNat 3501861, Int.ofNat 940812, Int.negSucc 2901364, Int.ofNat 4299207, Int.negSucc 10149553, Int.ofNat 7434032, Int.negSucc 15550763, Int.ofNat 9177586,
    Int.negSucc 15205895, Int.ofNat 8120414, Int.negSucc 6646862, Int.ofNat 3248694, Int.ofNat 6853303, Int.negSucc 4626520, Int.ofNat 14932700, Int.negSucc 10860287,
    Int.ofNat 8389829, Int.negSucc 7744069, Int.negSucc 6554060, Int.ofNat 5902318, Int.negSucc 10405089, Int.ofNat 13123577, Int.ofNat 698509, Int.negSucc 2347617,
    Int.ofNat 6078660, Int.negSucc 13410942, Int.ofNat 1083567, Int.ofNat 6840687, Int.negSucc 2296376, Int.ofNat 5584041, Int.negSucc 4161535, Int.negSucc 7949932,
    Int.ofNat 7745018, Int.ofNat 3921931, Int.negSucc 6086663, Int.negSucc 606713, Int.ofNat 3010943, Int.negSucc 410222, Int.negSucc 1035134, Int.ofNat 346936,
    Int.ofNat 249703, Int.negSucc 144821, Int.negSucc 37898, Int.ofNat 41503, Int.ofNat 1091, Int.negSucc 8721, Int.ofNat 1213, Int.ofNat 1345
]
]

private def cd_HH_l3a_c3_snd_p3 : List (List Int) := [
  [
    Int.negSucc 11169799, Int.ofNat 22949681, Int.negSucc 22017809, Int.ofNat 22237732, Int.negSucc 20823328, Int.ofNat 20341448, Int.negSucc 18112436, Int.ofNat 16421027,
    Int.negSucc 13012192, Int.ofNat 9587751, Int.negSucc 4878151, Int.negSucc 411770, Int.ofNat 5877054, Int.negSucc 12147327, Int.ofNat 16773725, Int.negSucc 21611527,
    Int.ofNat 22899199, Int.negSucc 22822012, Int.ofNat 18676275, Int.negSucc 11549782, Int.ofNat 2765286, Int.ofNat 8323855, Int.negSucc 16248870, Int.ofNat 21878180,
    Int.negSucc 21277044, Int.ofNat 13532265, Int.negSucc 3014833, Int.negSucc 10700034, Int.ofNat 19467055, Int.negSucc 18927184, Int.ofNat 11752166, Int.ofNat 3614456,
    Int.negSucc 16954255, Int.ofNat 17084478, Int.negSucc 8434695, Int.negSucc 6328493, Int.ofNat 19155153, Int.negSucc 11293817, Int.negSucc 9863020, Int.ofNat 14366439,
    Int.negSucc 161362, Int.negSucc 8242579, Int.ofNat 3052078, Int.ofNat 2754061, Int.negSucc 2079596, Int.negSucc 443314, Int.ofNat 823889, Int.negSucc 66161,
    Int.negSucc 222044, Int.ofNat 67881, Int.ofNat 40582, Int.negSucc 24402, Int.negSucc 3868, Int.ofNat 5938, Int.negSucc 582, Int.negSucc 1029
],
  [
    Int.negSucc 1719619, Int.ofNat 448940, Int.negSucc 3165663, Int.ofNat 384432, Int.negSucc 2302035, Int.ofNat 264024, Int.negSucc 759236, Int.ofNat 97958,
    Int.ofNat 1467765, Int.negSucc 122050, Int.ofNat 4074319, Int.negSucc 452623, Int.ofNat 6206508, Int.negSucc 993788, Int.ofNat 6484341, Int.negSucc 1747702,
    Int.ofNat 3733455, Int.negSucc 2292615, Int.negSucc 1456725, Int.negSucc 1613775, Int.negSucc 5585428, Int.ofNat 1003946, Int.negSucc 4277046, Int.ofNat 3810716,
    Int.ofNat 1788995, Int.ofNat 2445543, Int.ofNat 4491778, Int.negSucc 3364495, Int.negSucc 652183, Int.negSucc 3983207, Int.negSucc 3288661, Int.ofNat 4103696,
    Int.ofNat 2366920, Int.ofNat 2248911, Int.ofNat 592285, Int.negSucc 6166152, Int.negSucc 3152842, Int.ofNat 6161446, Int.ofNat 3895133, Int.negSucc 4646670,
    Int.negSucc 2891944, Int.ofNat 2981644, Int.ofNat 1434203, Int.negSucc 1601483, Int.negSucc 471664, Int.ofNat 697633, Int.ofNat 83948, Int.negSucc 242727,
    Int.ofNat 7478, Int.ofNat 67005, Int.negSucc 11338, Int.negSucc 14557, Int.ofNat 4620, Int.ofNat 2442, Int.negSucc 1314, Int.negSucc 273
],
  [
    Int.ofNat 7160988, Int.negSucc 15637987, Int.ofNat 14034875, Int.negSucc 15094770, Int.ofNat 13030485, Int.negSucc 13681656, Int.ofNat 10917300, Int.negSucc 10821608,
    Int.ofNat 7200943, Int.negSucc 5917276, Int.ofNat 1607841, Int.ofNat 1156601, Int.negSucc 5383177, Int.ofNat 9302753, Int.negSucc 11973986, Int.ofNat 15580634,
    Int.negSucc 14998238, Int.ofNat 15717583, Int.negSucc 11245123, Int.ofNat 6951173, Int.negSucc 525028, Int.negSucc 7296193, Int.ofNat 11224708, Int.negSucc 15737384,
    Int.ofNat 13439972, Int.negSucc 7918562, Int.ofNat 1086171, Int.ofNat 9321094, Int.negSucc 13138544, Int.ofNat 12204102, Int.negSucc 7248669, Int.negSucc 4931075,
    Int.ofNat 12088455, Int.negSucc 10405587, Int.ofNat 5090250, Int.ofNat 6206208, Int.negSucc 14123571, Int.ofNat 4911640, Int.ofNat 8979225, Int.negSucc 8101193,
    Int.negSucc 1869876, Int.ofNat 5100853, Int.negSucc 978475, Int.negSucc 1873589, Int.ofNat 983114, Int.ofNat 382211, Int.negSucc 435950, Int.negSucc 691,
    Int.ofNat 125151, Int.negSucc 30370, Int.negSucc 24219, Int.ofNat 12648, Int.ofNat 2584, Int.negSucc 3304, Int.ofNat 303, Int.ofNat 597
],
  [
    Int.negSucc 412499, Int.ofNat 1839650, Int.negSucc 907515, Int.ofNat 1627449, Int.negSucc 1146897, Int.ofNat 1159682, Int.negSucc 1503896, Int.ofNat 385431,
    Int.negSucc 1866138, Int.negSucc 674259, Int.negSucc 1997587, Int.negSucc 1812837, Int.negSucc 1542470, Int.negSucc 2564923, Int.negSucc 206262, Int.negSucc 2339810,
    Int.ofNat 1791182, Int.negSucc 908301, Int.ofNat 3222128, Int.ofNat 988494, Int.ofNat 2207197, Int.ofNat 1804489, Int.negSucc 1609883, Int.ofNat 847413,
    Int.negSucc 4529187, Int.negSucc 283454, Int.negSucc 1427325, Int.negSucc 96226, Int.ofNat 4744382, Int.negSucc 646975, Int.ofNat 2638081, Int.negSucc 1816952,
    Int.negSucc 5206931, Int.ofNat 2246162, Int.negSucc 616531, Int.ofNat 2521651, Int.ofNat 4821397, Int.negSucc 6928708, Int.negSucc 3756584, Int.ofNat 6973974,
    Int.ofNat 1120402, Int.negSucc 4354518, Int.ofNat 268470, Int.ofNat 1908271, Int.negSucc 448365, Int.negSucc 611629, Int.ofNat 250301, Int.ofNat 142056,
    Int.negSucc 91852, Int.negSucc 21555, Int.ofNat 24919, Int.ofNat 981, Int.negSucc 5227, Int.ofNat 493, Int.ofNat 943, Int.negSucc 190
],
  [
    Int.negSucc 2618670, Int.ofNat 6592633, Int.negSucc 5104552, Int.ofNat 6437352, Int.negSucc 4658028, Int.ofNat 5984440, Int.negSucc 3771473, Int.ofNat 4971175,
    Int.negSucc 2304309, Int.ofNat 3095647, Int.negSucc 226730, Int.ofNat 217274, Int.ofNat 2204724, Int.negSucc 3298912, Int.ofNat 4308647, Int.negSucc 6238416,
    Int.ofNat 5065860, Int.negSucc 6659365, Int.ofNat 3626551, Int.negSucc 3135826, Int.ofNat 174224, Int.ofNat 2965161, Int.negSucc 3437755, Int.ofNat 6511492,
    Int.negSucc 4259165, Int.ofNat 2817703, Int.negSucc 712647, Int.negSucc 4367704, Int.ofNat 4022419, Int.negSucc 4205823, Int.ofNat 2814883, Int.ofNat 3207890,
    Int.negSucc 4030243, Int.ofNat 2731520, Int.negSucc 2094301, Int.negSucc 3376453, Int.ofNat 5706328, Int.ofNat 674521, Int.negSucc 4451251, Int.ofNat 865096,
    Int.ofNat 1976552, Int.negSucc 802552, Int.negSucc 541574, Int.ofNat 351406, Int.ofNat 79284, Int.negSucc 92848, Int.ofNat 1087, Int.ofNat 13249,
    Int.negSucc 2725, Int.ofNat 370, Int.ofNat 204, Int.negSucc 809, Int.ofNat 247, Int.ofNat 325, Int.negSucc 239, Int.negSucc 65
],
  [
    Int.ofNat 371623, Int.negSucc 1317653, Int.ofNat 751928, Int.negSucc 1179963, Int.ofNat 770917, Int.negSucc 874506, Int.ofNat 775901, Int.negSucc 362061,
    Int.ofNat 717313, Int.ofNat 357749, Int.ofNat 515396, Int.ofNat 1173044, Int.ofNat 80021, Int.ofNat 1798008, Int.negSucc 607973, Int.ofNat 1819639,
    Int.negSucc 1338396, Int.ofNat 965704, Int.negSucc 1550123, Int.negSucc 465704, Int.negSucc 590553, Int.negSucc 1477115, Int.ofNat 1344561, Int.negSucc 1149352,
    Int.ofNat 2346883, Int.ofNat 106728, Int.ofNat 331648, Int.ofNat 835122, Int.negSucc 2700992, Int.ofNat 676461, Int.negSucc 1203171, Int.ofNat 131788,
    Int.ofNat 2958900, Int.negSucc 1273136, Int.ofNat 266944, Int.negSucc 475238, Int.negSucc 2863278, Int.ofNat 2841032, Int.ofNat 2392711, Int.negSucc 3233015,
    Int.negSucc 861651, Int.ofNat 2122300, Int.negSucc 20749, Int.negSucc 950626, Int.ofNat 195081, Int.ofNat 306124, Int.negSucc 119932, Int.negSucc 70225,
    Int.ofNat 45135, Int.ofNat 10138, Int.negSucc 12258, Int.negSucc 241, Int.ofNat 2529, Int.negSucc 314, Int.negSucc 434, Int.ofNat 106
],
  [
    Int.ofNat 649965, Int.negSucc 1968522, Int.ofNat 1261088, Int.negSucc 1968403, Int.ofNat 1134351, Int.negSucc 1924082, Int.ofNat 894948, Int.negSucc 1747857,
    Int.ofNat 522429, Int.negSucc 1322305, Int.ofNat 32466, Int.negSucc 552372, Int.negSucc 489362, Int.ofNat 522435, Int.negSucc 882175, Int.ofNat 1582861,
    Int.negSucc 971130, Int.ofNat 2000102, Int.negSucc 690116, Int.ofNat 1185975, Int.negSucc 164078, Int.negSucc 607630, Int.ofNat 365603, Int.negSucc 1795905,
    Int.ofNat 662891, Int.negSucc 772457, Int.ofNat 438371, Int.ofNat 1278884, Int.negSucc 415304, Int.ofNat 896115, Int.negSucc 787238, Int.negSucc 1241084,
    Int.ofNat 544595, Int.negSucc 141061, Int.ofNat 683260, Int.ofNat 1198076, Int.negSucc 1390171, Int.negSucc 1308541, Int.ofNat 1321642, Int.ofNat 886587,
    Int.negSucc 906680, Int.negSucc 423449, Int.ofNat 493382, Int.ofNat 139932, Int.negSucc 217069, Int.negSucc 26006, Int.ofNat 77039, Int.negSucc 2007,
    Int.negSucc 21815, Int.ofNat 3539, Int.ofNat 4809, Int.negSucc 1431, Int.negSucc 811, Int.ofNat 334, Int.ofNat 155, Int.negSucc 60
],
  [
    Int.negSucc 90380, Int.ofNat 510610, Int.negSucc 178957, Int.ofNat 471137, Int.negSucc 172541, Int.ofNat 379918, Int.negSucc 158142, Int.ofNat 218418,
    Int.negSucc 128894, Int.negSucc 23021, Int.negSucc 73039, Int.negSucc 318852, Int.ofNat 24520, Int.negSucc 579553, Int.ofNat 169525, Int.negSucc 652554,
    Int.ofNat 325526, Int.negSucc 403083, Int.ofNat 375786, Int.ofNat 116220, Int.ofNat 157633, Int.ofNat 549521, Int.negSucc 323617, Int.ofNat 459088,
    Int.negSucc 620409, Int.negSucc 102620, Int.negSucc 125992, Int.negSucc 432315, Int.ofNat 744584, Int.negSucc 134658, Int.ofNat 380699, Int.ofNat 197562,
    Int.negSucc 903999, Int.ofNat 211361, Int.negSucc 88898, Int.negSucc 24325, Int.ofNat 1008422, Int.negSucc 515678, Int.negSucc 984221, Int.ofNat 715109,
    Int.ofNat 508356, Int.negSucc 528356, Int.negSucc 147999, Int.ofNat 263284, Int.ofNat 9822, Int.negSucc 95852, Int.ofNat 13414, Int.ofNat 26221,
    Int.negSucc 7980, Int.negSucc 5334, Int.ofNat 2708, Int.ofNat 745, Int.negSucc 664, Int.negSucc 46, Int.ofNat 129, Int.negSucc 9
]
]

private def cd_HH_l3a_c3_snd_p4 : List (List Int) := [
  [
    Int.negSucc 130529, Int.ofNat 448449, Int.negSucc 253221, Int.ofNat 462379, Int.negSucc 228010, Int.ofNat 479971, Int.negSucc 181700, Int.ofNat 478967,
    Int.negSucc 112778, Int.ofNat 425017, Int.negSucc 28220, Int.ofNat 280539, Int.ofNat 52082, Int.ofNat 31776, Int.ofNat 100714, Int.negSucc 266402,
    Int.ofNat 103767, Int.negSucc 461605, Int.ofNat 83802, Int.negSucc 368723, Int.ofNat 82589, Int.ofNat 21797, Int.ofNat 84703, Int.ofNat 359559,
    Int.negSucc 5762, Int.ofNat 201630, Int.negSucc 169549, Int.negSucc 241427, Int.negSucc 119570, Int.negSucc 139782, Int.ofNat 171642, Int.ofNat 308147,
    Int.ofNat 80399, Int.negSucc 109675, Int.negSucc 186378, Int.negSucc 296728, Int.ofNat 188036, Int.ofNat 548116, Int.negSucc 220872, Int.negSucc 486480,
    Int.ofNat 226793, Int.ofNat 275054, Int.negSucc 166874, Int.negSucc 104932, Int.ofNat 88396, Int.ofNat 25536, Int.negSucc 34865, Int.negSucc 2288,
    Int.ofNat 10449, Int.negSucc 1101, Int.negSucc 2373, Int.ofNat 615, Int.ofNat 402, Int.negSucc 164, Int.negSucc 66, Int.ofNat 31
],
  [
    Int.ofNat 4262, Int.negSucc 137411, Int.ofNat 7867, Int.negSucc 132735, Int.ofNat 6249, Int.negSucc 119843, Int.ofNat 4737, Int.negSucc 92478,
    Int.ofNat 4844, Int.negSucc 44413, Int.ofNat 7442, Int.ofNat 24374, Int.ofNat 10482, Int.ofNat 98535, Int.ofNat 7020, Int.ofNat 141839,
    Int.negSucc 11537, Int.ofNat 110560, Int.negSucc 41656, Int.negSucc 2262, Int.negSucc 51884, Int.negSucc 118092, Int.negSucc 1543, Int.negSucc 107031,
    Int.ofNat 80497, Int.ofNat 43311, Int.ofNat 60305, Int.ofNat 122046, Int.negSucc 94367, Int.negSucc 15864, Int.negSucc 92223, Int.negSucc 102254,
    Int.ofNat 157677, Int.ofNat 39830, Int.ofNat 28719, Int.ofNat 40105, Int.negSucc 234779, Int.negSucc 22148, Int.ofNat 275073, Int.negSucc 31395,
    Int.negSucc 189052, Int.ofNat 51128, Int.ofNat 89764, Int.negSucc 38179, Int.negSucc 30728, Int.ofNat 19054, Int.ofNat 7383, Int.negSucc 7044,
    Int.negSucc 1013, Int.ofNat 2010, Int.negSucc 60, Int.negSucc 446, Int.ofNat 80, Int.ofNat 74, Int.negSucc 24, Int.negSucc 8
],
  [
    Int.ofNat 27020, Int.negSucc 82407, Int.ofNat 52830, Int.negSucc 87201, Int.ofNat 48823, Int.negSucc 94933, Int.ofNat 41146, Int.negSucc 101276,
    Int.ofNat 29249, Int.negSucc 98842, Int.ofNat 14157, Int.negSucc 78149, Int.negSucc 591, Int.negSucc 32516, Int.negSucc 10036, Int.ofNat 32012,
    Int.negSucc 12265, Int.ofNat 87149, Int.negSucc 13344, Int.ofNat 89724, Int.negSucc 22755, Int.ofNat 22187, Int.negSucc 33649, Int.negSucc 58379,
    Int.negSucc 14324, Int.negSucc 53029, Int.ofNat 40858, Int.ofNat 27716, Int.ofNat 51646, Int.ofNat 27195, Int.negSucc 30763, Int.negSucc 48356,
    Int.negSucc 50299, Int.ofNat 27765, Int.ofNat 42001, Int.ofNat 53083, Int.negSucc 4276, Int.negSucc 124118, Int.ofNat 7584, Int.ofNat 123166,
    Int.negSucc 26050, Int.negSucc 75700, Int.ofNat 28178, Int.ofNat 31599, Int.negSucc 17798, Int.negSucc 8961, Int.ofNat 7761, Int.ofNat 1473,
    Int.negSucc 2494, Int.ofNat 32, Int.ofNat 602, Int.negSucc 103, Int.negSucc 109, Int.ofNat 33, Int.ofNat 18, Int.negSucc 7
],
  [
    Int.ofNat 2719, Int.ofNat 28522, Int.ofNat 5470, Int.ofNat 29104, Int.ofNat 5375, Int.ofNat 29488, Int.ofNat 4580, Int.ofNat 28087,
    Int.ofNat 2210, Int.ofNat 22726, Int.negSucc 2497, Int.ofNat 11641, Int.negSucc 9175, Int.negSucc 4366, Int.negSucc 14919, Int.negSucc 19433,
    Int.negSucc 14062, Int.negSucc 23159, Int.negSucc 2072, Int.negSucc 8727, Int.ofNat 15937, Int.ofNat 13575, Int.ofNat 21547, Int.ofNat 16502,
    Int.ofNat 1474, Int.negSucc 9470, Int.negSucc 20846, Int.negSucc 22016, Int.negSucc 5412, Int.ofNat 13815, Int.ofNat 18313, Int.ofNat 27240,
    Int.negSucc 10898, Int.negSucc 28212, Int.negSucc 8633, Int.negSucc 12142, Int.ofNat 37234, Int.ofNat 36626, Int.negSucc 53860, Int.negSucc 28080,
    Int.ofNat 46756, Int.ofNat 10023, Int.negSucc 27796, Int.ofNat 51, Int.ofNat 11997, Int.negSucc 2114, Int.negSucc 3844, Int.ofNat 1334,
    Int.ofNat 901, Int.negSucc 511, Int.negSucc 139, Int.ofNat 140, Int.ofNat 6, Int.negSucc 28, Int.ofNat 2, Int.ofNat 4
],
  [
    Int.negSucc 6159, Int.ofNat 12754, Int.negSucc 12138, Int.ofNat 13552, Int.negSucc 11483, Int.ofNat 14883, Int.negSucc 10058, Int.ofNat 16112,
    Int.negSucc 7533, Int.ofNat 16111, Int.negSucc 3839, Int.ofNat 13331, Int.ofNat 469, Int.ofNat 6462, Int.ofNat 4102, Int.negSucc 4033,
    Int.ofNat 5627, Int.negSucc 14107, Int.ofNat 4834, Int.negSucc 16467, Int.ofNat 3406, Int.negSucc 6366, Int.ofNat 2704, Int.ofNat 9157,
    Int.ofNat 389, Int.ofNat 12421, Int.negSucc 5798, Int.negSucc 1438, Int.negSucc 7454, Int.negSucc 8126, Int.ofNat 4616, Int.ofNat 3798,
    Int.ofNat 9787, Int.ofNat 250, Int.negSucc 7516, Int.negSucc 7026, Int.negSucc 3365, Int.ofNat 15235, Int.ofNat 6169, Int.negSucc 16737,
    Int.negSucc 2361, Int.ofNat 11574, Int.negSucc 770, Int.negSucc 5533, Int.ofNat 1334, Int.ofNat 1898, Int.negSucc 799, Int.negSucc 461,
    Int.ofNat 309, Int.ofNat 70, Int.negSucc 87, Int.negSucc 2, Int.ofNat 18, Int.negSucc 1, Int.negSucc 3, Int.ofNat 0
],
  [
    Int.negSucc 647, Int.negSucc 4904, Int.negSucc 1273, Int.negSucc 5250, Int.negSucc 1170, Int.negSucc 5806, Int.negSucc 863, Int.negSucc 6262,
    Int.negSucc 171, Int.negSucc 6115, Int.ofNat 1066, Int.negSucc 4781, Int.ofNat 2765, Int.negSucc 1988, Int.ofNat 4269, Int.ofNat 1599,
    Int.ofNat 4222, Int.ofNat 4077, Int.ofNat 1319, Int.ofNat 3371, Int.negSucc 3691, Int.negSucc 49, Int.negSucc 6505, Int.negSucc 1885,
    Int.negSucc 2519, Int.ofNat 895, Int.ofNat 4885, Int.ofNat 2578, Int.ofNat 4531, Int.negSucc 3261, Int.negSucc 3119, Int.negSucc 4670,
    Int.negSucc 1724, Int.ofNat 6958, Int.ofNat 2124, Int.ofNat 2196, Int.negSucc 3958, Int.negSucc 10042, Int.ofNat 7382, Int.ofNat 9355,
    Int.negSucc 7930, Int.negSucc 4677, Int.ofNat 5450, Int.ofNat 1247, Int.negSucc 2623, Int.ofNat 5, Int.ofNat 926, Int.negSucc 170,
    Int.negSucc 242, Int.ofNat 88, Int.ofNat 44, Int.negSucc 28, Int.negSucc 4, Int.ofNat 6, Int.ofNat 0, Int.negSucc 1
],
  [
    Int.ofNat 1280, Int.negSucc 1696, Int.ofNat 2529, Int.negSucc 1744, Int.ofNat 2402, Int.negSucc 1810, Int.ofNat 2104, Int.negSucc 1827,
    Int.ofNat 1531, Int.negSucc 1684, Int.ofNat 624, Int.negSucc 1238, Int.negSucc 527, Int.negSucc 371, Int.negSucc 1592, Int.ofNat 851,
    Int.negSucc 2034, Int.ofNat 1991, Int.negSucc 1452, Int.ofNat 2197, Int.negSucc 110, Int.ofNat 787, Int.ofNat 964, Int.negSucc 1540,
    Int.ofNat 930, Int.negSucc 2313, Int.ofNat 258, Int.negSucc 13, Int.negSucc 116, Int.ofNat 2149, Int.negSucc 560, Int.ofNat 194,
    Int.negSucc 720, Int.negSucc 1555, Int.ofNat 1017, Int.ofNat 721, Int.ofNat 604, Int.negSucc 237, Int.negSucc 1807, Int.ofNat 535,
    Int.ofNat 1594, Int.negSucc 712, Int.negSucc 819, Int.ofNat 528, Int.ofNat 268, Int.negSucc 261, Int.negSucc 49, Int.ofNat 93,
    Int.negSucc 1, Int.negSucc 25, Int.ofNat 4, Int.ofNat 5, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 21, Int.ofNat 733, Int.ofNat 38, Int.ofNat 802, Int.ofNat 17, Int.ofNat 921, Int.negSucc 29, Int.ofNat 1042,
    Int.negSucc 121, Int.ofNat 1083, Int.negSucc 275, Int.ofNat 937, Int.negSucc 474, Int.ofNat 525, Int.negSucc 634, Int.negSucc 92,
    Int.negSucc 578, Int.negSucc 641, Int.negSucc 130, Int.negSucc 729, Int.ofNat 610, Int.negSucc 260, Int.ofNat 1034, Int.ofNat 226,
    Int.ofNat 429, Int.ofNat 94, Int.negSucc 790, Int.negSucc 183, Int.negSucc 868, Int.ofNat 371, Int.ofNat 462, Int.ofNat 530,
    Int.ofNat 559, Int.negSucc 968, Int.negSucc 402, Int.negSucc 275, Int.ofNat 271, Int.ofNat 1543, Int.negSucc 671, Int.negSucc 1562,
    Int.ofNat 900, Int.ofNat 867, Int.negSucc 698, Int.negSucc 288, Int.ofNat 363, Int.ofNat 42, Int.negSucc 136, Int.ofNat 11,
    Int.ofNat 38, Int.negSucc 10, Int.negSucc 7, Int.ofNat 3, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
]

private def cd_HH_l3a_c3_snd_p5 : List (List Int) := [
  [
    Int.negSucc 209, Int.ofNat 190, Int.negSucc 412, Int.ofNat 181, Int.negSucc 388, Int.ofNat 161, Int.negSucc 333, Int.ofNat 124,
    Int.negSucc 226, Int.ofNat 68, Int.negSucc 55, Int.negSucc 7, Int.ofNat 164, Int.negSucc 98, Int.ofNat 370, Int.negSucc 187,
    Int.ofNat 445, Int.negSucc 239, Int.ofNat 285, Int.negSucc 197, Int.negSucc 70, Int.negSucc 13, Int.negSucc 360, Int.ofNat 248,
    Int.negSucc 284, Int.ofNat 324, Int.ofNat 81, Int.negSucc 15, Int.ofNat 250, Int.negSucc 406, Int.ofNat 48, Int.negSucc 97,
    Int.negSucc 87, Int.ofNat 426, Int.negSucc 96, Int.negSucc 66, Int.negSucc 25, Int.negSucc 285, Int.ofNat 279, Int.ofNat 265,
    Int.negSucc 339, Int.negSucc 98, Int.ofNat 227, Int.negSucc 1, Int.negSucc 102, Int.ofNat 21, Int.ofNat 32, Int.negSucc 13,
    Int.negSucc 7, Int.ofNat 4, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 18, Int.negSucc 97, Int.ofNat 37, Int.negSucc 104, Int.ofNat 38, Int.negSucc 117, Int.ofNat 40, Int.negSucc 130,
    Int.ofNat 42, Int.negSucc 133, Int.ofNat 45, Int.negSucc 112, Int.ofNat 47, Int.negSucc 60, Int.ofNat 42, Int.ofNat 18,
    Int.ofNat 24, Int.ofNat 90, Int.negSucc 16, Int.ofNat 106, Int.negSucc 69, Int.ofNat 43, Int.negSucc 88, Int.negSucc 40,
    Int.negSucc 21, Int.negSucc 48, Int.ofNat 87, Int.ofNat 8, Int.ofNat 80, Int.negSucc 2, Int.negSucc 58, Int.negSucc 36,
    Int.negSucc 64, Int.ofNat 65, Int.ofNat 57, Int.ofNat 26, Int.negSucc 16, Int.negSucc 137, Int.ofNat 32, Int.ofNat 148,
    Int.negSucc 57, Int.negSucc 90, Int.ofNat 51, Int.ofNat 34, Int.negSucc 29, Int.negSucc 7, Int.ofNat 12, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 25, Int.negSucc 16, Int.ofNat 49, Int.negSucc 14, Int.ofNat 45, Int.negSucc 8, Int.ofNat 38, Int.negSucc 0,
    Int.ofNat 23, Int.ofNat 10, Int.ofNat 0, Int.ofNat 21, Int.negSucc 29, Int.ofNat 28, Int.negSucc 56, Int.ofNat 29,
    Int.negSucc 64, Int.ofNat 23, Int.negSucc 37, Int.ofNat 8, Int.ofNat 18, Int.negSucc 11, Int.ofNat 62, Int.negSucc 32,
    Int.ofNat 45, Int.negSucc 33, Int.negSucc 22, Int.ofNat 7, Int.negSucc 51, Int.ofNat 53, Int.negSucc 1, Int.ofNat 13,
    Int.ofNat 30, Int.negSucc 65, Int.ofNat 4, Int.ofNat 6, Int.negSucc 6, Int.ofNat 59, Int.negSucc 27, Int.negSucc 61,
    Int.ofNat 44, Int.ofNat 30, Int.negSucc 34, Int.negSucc 7, Int.ofNat 16, Int.negSucc 0, Int.negSucc 5, Int.ofNat 1,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4, Int.ofNat 11, Int.negSucc 9, Int.ofNat 11, Int.negSucc 9, Int.ofNat 12, Int.negSucc 9, Int.ofNat 12,
    Int.negSucc 7, Int.ofNat 11, Int.negSucc 5, Int.ofNat 7, Int.negSucc 1, Int.ofNat 2, Int.ofNat 2, Int.negSucc 5,
    Int.ofNat 6, Int.negSucc 11, Int.ofNat 7, Int.negSucc 11, Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.ofNat 7,
    Int.negSucc 4, Int.ofNat 8, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0, Int.negSucc 6, Int.ofNat 6, Int.ofNat 0,
    Int.ofNat 1, Int.ofNat 2, Int.negSucc 6, Int.negSucc 2, Int.ofNat 2, Int.ofNat 3, Int.ofNat 0, Int.negSucc 4,
    Int.negSucc 0, Int.ofNat 3, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 4, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 3, Int.negSucc 3, Int.ofNat 5, Int.negSucc 3,
    Int.ofNat 6, Int.negSucc 1, Int.ofNat 3, Int.ofNat 0, Int.negSucc 2, Int.ofNat 2, Int.negSucc 6, Int.ofNat 3,
    Int.negSucc 4, Int.ofNat 2, Int.ofNat 2, Int.negSucc 1, Int.ofNat 5, Int.negSucc 4, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 4, Int.ofNat 6, Int.ofNat 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 6, Int.ofNat 1, Int.ofNat 7,
    Int.negSucc 3, Int.negSucc 3, Int.ofNat 3, Int.ofNat 1, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_HH_l3a_c3_snd_p6 : List (List Int) := [
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
]

def cd_HH_l3a_c3_snd_M : List (List Int) := cd_HH_l3a_c3_snd_p0 ++ cd_HH_l3a_c3_snd_p1 ++ cd_HH_l3a_c3_snd_p2 ++ cd_HH_l3a_c3_snd_p3 ++ cd_HH_l3a_c3_snd_p4 ++ cd_HH_l3a_c3_snd_p5 ++ cd_HH_l3a_c3_snd_p6
def cd_HH_l3a_c3_snd : List (List Int) × Nat := (cd_HH_l3a_c3_snd_M, 2756375178)

def cd_HH_l3a_c3 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_HH_l3a_c3_fst, cd_HH_l3a_c3_snd)
theorem cert_cd_HH_l3a_c3 :
    bTube2DPairEq (fBuildCdChunk false false 12 4 raw_sep_bH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      cd_HH_l3a_c3 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
