import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHA_Ba1

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHA_bxc2_p0 : List (List Int) := [
  [
    Int.ofNat 10549989965706467, Int.negSucc 16623149835687016, Int.ofNat 6430312251542662, Int.ofNat 2680243026160911, Int.negSucc 6074823350140860, Int.ofNat 4230515747375474, Int.negSucc 823890801302759, Int.negSucc 1113998923749745,
    Int.ofNat 1090371588938908, Int.negSucc 256429232704024, Int.negSucc 322124790223790, Int.ofNat 405883704954006, Int.negSucc 254031380133520, Int.ofNat 110739369117705, Int.negSucc 39848353232633, Int.ofNat 13335821529463,
    Int.negSucc 3341472371650, Int.negSucc 49957813200, Int.ofNat 329674099526, Int.ofNat 59266728715, Int.negSucc 118133064977, Int.negSucc 2936812941, Int.ofNat 44338267757, Int.negSucc 7510989476,
    Int.negSucc 17419942527, Int.ofNat 6880961796, Int.ofNat 7025207214, Int.negSucc 4691588984, Int.negSucc 2997506098, Int.ofNat 3205117533, Int.ofNat 1408582454, Int.negSucc 2292444061,
    Int.negSucc 726720416, Int.ofNat 1548224322, Int.ofNat 427642924, Int.negSucc 920477644, Int.negSucc 289158975, Int.ofNat 482264513, Int.ofNat 198430334, Int.negSucc 232763587,
    Int.negSucc 124622849, Int.ofNat 111488840, Int.ofNat 70503439, Int.negSucc 58549790, Int.negSucc 35694469, Int.ofNat 36142823, Int.ofNat 13487730, Int.negSucc 23870595,
    Int.ofNat 725842, Int.ofNat 12364560, Int.negSucc 6206127, Int.negSucc 2375527, Int.ofNat 3831533, Int.negSucc 1453198, Int.negSucc 285529, Int.ofNat 648961,
    Int.negSucc 390684, Int.ofNat 101303, Int.ofNat 19037, Int.negSucc 32737, Int.ofNat 19663, Int.negSucc 7688, Int.ofNat 2161, Int.negSucc 421,
    Int.ofNat 16, Int.ofNat 25, Int.negSucc 12, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1839703128760039, Int.ofNat 1411203991265017, Int.ofNat 3394290427162590, Int.negSucc 6709403649598933, Int.ofNat 6235110601015214, Int.negSucc 3052076642131871, Int.negSucc 61106829756290, Int.ofNat 1323148116594595,
    Int.negSucc 938735076716001, Int.ofNat 97388019518544, Int.ofNat 367576749582683, Int.negSucc 379247450071643, Int.ofNat 217851543181667, Int.negSucc 89470853771863, Int.ofNat 31142605050405, Int.negSucc 10281552012110,
    Int.ofNat 2355378041624, Int.ofNat 249792486021, Int.negSucc 303744729449, Int.negSucc 77418242397, Int.ofNat 107730175639, Int.ofNat 9722642598, Int.negSucc 41210258199, Int.ofNat 4211183249,
    Int.ofNat 16953967089, Int.negSucc 5416323666, Int.negSucc 7317621968, Int.ofNat 4345270704, Int.ofNat 2859487332, Int.negSucc 2973470474, Int.negSucc 1098639244, Int.ofNat 1835075038,
    Int.ofNat 787805593, Int.negSucc 1104473139, Int.negSucc 807949596, Int.ofNat 684683355, Int.ofNat 683235518, Int.negSucc 428427821, Int.negSucc 455946241, Int.ofNat 255801900,
    Int.ofNat 256370297, Int.negSucc 141764804, Int.negSucc 129412406, Int.ofNat 75405136, Int.ofNat 60388925, Int.negSucc 41901580, Int.negSucc 23796262, Int.ofNat 24674323,
    Int.ofNat 3793769, Int.negSucc 12070862, Int.ofNat 4291792, Int.ofNat 2260873, Int.negSucc 3304176, Int.ofNat 1439405, Int.ofNat 301778, Int.negSucc 663278,
    Int.ofNat 342924, Int.negSucc 86825, Int.negSucc 17475, Int.ofNat 33065, Int.negSucc 18046, Int.ofNat 6997, Int.negSucc 2013, Int.ofNat 348,
    Int.negSucc 12, Int.negSucc 23, Int.ofNat 12, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 19271572292305066, Int.ofNat 31334691599021105, Int.negSucc 14631364177892184, Int.negSucc 1075572288057192, Int.ofNat 8233752259465975, Int.negSucc 6883773309529762, Int.ofNat 2223237443320976, Int.ofNat 972207586532879,
    Int.negSucc 1441749038043279, Int.ofNat 516323966902135, Int.ofNat 284620444829587, Int.negSucc 478018995812857, Int.ofNat 325008677367306, Int.negSucc 147979593821414, Int.ofNat 53990119435828, Int.negSucc 18131131388591,
    Int.ofNat 4888492802246, Int.negSucc 235569749571, Int.negSucc 400683874211, Int.negSucc 23331492479, Int.ofNat 139894247673, Int.negSucc 11110369283, Int.negSucc 49558468479, Int.ofNat 13179130301,
    Int.ofNat 18855760884, Int.negSucc 9597920977, Int.negSucc 7501375452, Int.ofNat 6402309910, Int.ofNat 2612473132, Int.negSucc 4055651418, Int.negSucc 805313139, Int.ofNat 2479376566,
    Int.ofNat 574076070, Int.negSucc 1532035140, Int.negSucc 690074636, Int.ofNat 970750932, Int.ofNat 629647463, Int.negSucc 606132478, Int.negSucc 432858247, Int.ofNat 354944185,
    Int.ofNat 245503453, Int.negSucc 191770911, Int.negSucc 123790310, Int.ofNat 99324185, Int.ofNat 56895102, Int.negSucc 53432077, Int.negSucc 20589052, Int.ofNat 29842765,
    Int.ofNat 677005, Int.negSucc 13328032, Int.ofNat 6253827, Int.ofNat 1751542, Int.negSucc 3759337, Int.ofNat 1900819, Int.ofNat 153693, Int.negSucc 703962,
    Int.ofNat 408767, Int.negSucc 120423, Int.negSucc 8897, Int.ofNat 33619, Int.negSucc 19692, Int.ofNat 7815, Int.negSucc 2244, Int.ofNat 369,
    Int.ofNat 4, Int.negSucc 34, Int.ofNat 17, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4615329998337862, Int.negSucc 3844732874479036, Int.negSucc 7617069761426904, Int.ofNat 15664035901824925, Int.negSucc 14802870857271359, Int.ofNat 7457550443074518, Int.negSucc 111013887973442, Int.negSucc 2988334960648426,
    Int.ofNat 2211609726058704, Int.negSucc 289250544488178, Int.negSucc 810729948809974, Int.ofNat 864358550163803, Int.negSucc 502103556708357, Int.ofNat 206105562733471, Int.negSucc 70786757518966, Int.ofNat 23269207089457,
    Int.negSucc 5632916597704, Int.negSucc 367876426239, Int.ofNat 699574335730, Int.ofNat 122359272238, Int.negSucc 239592652456, Int.negSucc 5808129663, Int.ofNat 89799436453, Int.negSucc 15674698254,
    Int.negSucc 35127808165, Int.ofNat 14212095019, Int.ofNat 14064849968, Int.negSucc 9663342161, Int.negSucc 5903089726, Int.ofNat 6603690218, Int.ofNat 2655998140, Int.negSucc 4707785936,
    Int.negSucc 1280290339, Int.ofNat 3165279794, Int.ofNat 721016084, Int.negSucc 1883943469, Int.negSucc 493190014, Int.ofNat 996991974, Int.ofNat 346779343, Int.negSucc 488927850,
    Int.negSucc 219120229, Int.ofNat 236736065, Int.ofNat 121950262, Int.negSucc 123013026, Int.negSucc 59026449, Int.ofNat 72920947, Int.ofNat 19436893, Int.negSucc 45335823,
    Int.ofNat 4667613, Int.ofNat 21830414, Int.negSucc 12380581, Int.negSucc 3471466, Int.ofNat 6803811, Int.negSucc 2769080, Int.negSucc 368456, Int.ofNat 1086227,
    Int.negSucc 677942, Int.ofNat 182915, Int.ofNat 26986, Int.negSucc 51661, Int.ofNat 30660, Int.negSucc 11404, Int.ofNat 2820, Int.negSucc 359,
    Int.negSucc 100, Int.ofNat 83, Int.negSucc 32, Int.ofNat 10, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 14965197811039431, Int.negSucc 26602451655951020, Int.ofNat 18066751804866021, Int.negSucc 7895202779429053, Int.negSucc 120592894300463, Int.ofNat 3902088130994743, Int.negSucc 3830266581314875, Int.ofNat 1900326592955650,
    Int.negSucc 99625062716949, Int.negSucc 687814049379069, Int.ofNat 648427925218944, Int.negSucc 337056695003596, Int.ofNat 108575906216568, Int.negSucc 20316840266682, Int.ofNat 2597034040918, Int.negSucc 536244539615,
    Int.negSucc 665552609530, Int.ofNat 835039424633, Int.negSucc 218422177597, Int.negSucc 135590988833, Int.ofNat 82744134320, Int.ofNat 27858370852, Int.negSucc 35798794724, Int.negSucc 2449685051,
    Int.ofNat 16085925879, Int.negSucc 2800228294, Int.negSucc 7266807972, Int.ofNat 3191831925, Int.ofNat 2895542084, Int.negSucc 2355125011, Int.negSucc 1128750375, Int.ofNat 1504961443,
    Int.ofNat 781327122, Int.negSucc 978235762, Int.negSucc 756216727, Int.ofNat 671511611, Int.ofNat 607857962, Int.negSucc 452352492, Int.negSucc 383933101, Int.ofNat 279441647,
    Int.ofNat 201604206, Int.negSucc 155273723, Int.negSucc 92865565, Int.ofNat 79471672, Int.ofNat 37886624, Int.negSucc 39291769, Int.negSucc 11715394, Int.ofNat 18627116,
    Int.ofNat 49137, Int.negSucc 6790122, Int.ofNat 2918357, Int.ofNat 572108, Int.negSucc 1471655, Int.ofNat 848493, Int.ofNat 32165, Int.negSucc 266082,
    Int.ofNat 122079, Int.negSucc 27879, Int.negSucc 3688, Int.ofNat 8118, Int.negSucc 1922, Int.negSucc 503, Int.ofNat 744, Int.negSucc 491,
    Int.ofNat 204, Int.negSucc 69, Int.ofNat 20, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5794907616869269, Int.ofNat 5953401979938103, Int.ofNat 6338416890449490, Int.negSucc 15754883906440735, Int.ofNat 16282702782722633, Int.negSucc 9583108631099907, Int.ofNat 1815969000572809, Int.ofNat 2340370717458604,
    Int.negSucc 2497995706808996, Int.ofNat 947286731569293, Int.ofNat 258342954357044, Int.negSucc 569601435763351, Int.ofNat 392769005059399, Int.negSucc 174625878490114, Int.ofNat 61024462288109, Int.negSucc 20003736125333,
    Int.ofNat 5486869523470, Int.negSucc 227516158202, Int.negSucc 542794952969, Int.ofNat 18009113364, Int.ofNat 160156317445, Int.negSucc 23975254931, Int.negSucc 52276534581, Int.ofNat 17618927597,
    Int.ofNat 18547442705, Int.negSucc 11172925343, Int.negSucc 6909231889, Int.ofNat 6865054452, Int.ofNat 2242533641, Int.negSucc 4073053494, Int.negSucc 702358919, Int.ofNat 2416366259,
    Int.ofNat 605800958, Int.negSucc 1514771783, Int.negSucc 735150114, Int.ofNat 979522186, Int.ofNat 651516702, Int.negSucc 608657991, Int.negSucc 441272845, Int.ofNat 348021293,
    Int.ofNat 252555028, Int.negSucc 183574299, Int.negSucc 132551884, Int.ofNat 94738069, Int.ofNat 65822581, Int.negSucc 53160889, Int.negSucc 27497763, Int.ofNat 32682014,
    Int.ofNat 3904051, Int.negSucc 16691484, Int.ofNat 6402618, Int.ofNat 3223089, Int.negSucc 4771983, Int.ofNat 2083874, Int.ofNat 375360, Int.negSucc 959064,
    Int.ofNat 540082, Int.negSucc 146187, Int.negSucc 22330, Int.ofNat 50858, Int.negSucc 30655, Int.ofNat 12783, Int.negSucc 4093, Int.ofNat 952,
    Int.negSucc 149, Int.ofNat 0, Int.ofNat 10, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 10033921440868784, Int.ofNat 20233478535920412, Int.negSucc 19288156046135602, Int.ofNat 14898674324625237, Int.negSucc 7273168201217103, Int.negSucc 281259782445123, Int.ofNat 4298663933126899, Int.negSucc 4102543813681191,
    Int.ofNat 1752666138096613, Int.ofNat 292392961717983, Int.negSucc 1017545540178680, Int.ofNat 808579693384282, Int.negSucc 394232581057147, Int.ofNat 138322598391035, Int.negSucc 42795616036591, Int.ofNat 14061053404304,
    Int.negSucc 2958282420267, Int.negSucc 899935860019, Int.ofNat 666769235110, Int.ofNat 152856940527, Int.negSucc 216841202063, Int.negSucc 14499000989, Int.ofNat 79695936386, Int.negSucc 11033989203,
    Int.negSucc 30777638023, Int.ofNat 11218409892, Int.ofNat 12336283273, Int.negSucc 7807090393, Int.negSucc 5276075306, Int.ofNat 5465859826, Int.ofNat 2378068543, Int.negSucc 3884273647,
    Int.negSucc 1096511662, Int.ofNat 2503253320, Int.ofNat 590208690, Int.negSucc 1395683223, Int.negSucc 412845159, Int.ofNat 688551281, Int.ofNat 306085502, Int.negSucc 319326935,
    Int.negSucc 201776889, Int.ofNat 151762587, Int.ofNat 115359703, Int.negSucc 81630245, Int.negSucc 57390612, Int.ofNat 52123009, Int.ofNat 21096072, Int.negSucc 35194875,
    Int.ofNat 1173368, Int.ofNat 18444462, Int.negSucc 9543446, Int.negSucc 3601290, Int.ofNat 5925398, Int.negSucc 2159869, Int.negSucc 509239, Int.ofNat 987402,
    Int.negSucc 574134, Int.ofNat 140603, Int.ofNat 35326, Int.negSucc 49722, Int.ofNat 28005, Int.negSucc 10298, Int.ofNat 2534, Int.negSucc 334,
    Int.negSucc 76, Int.ofNat 68, Int.negSucc 26, Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 5811619294352215, Int.negSucc 7657729022893088, Int.negSucc 1425900947530064, Int.ofNat 9534895266629004, Int.negSucc 12112197893544405, Int.ofNat 9081220870720369, Int.negSucc 3801616622066280, Int.negSucc 225816437929848,
    Int.ofNat 1683566847815447, Int.negSucc 1334668407784159, Int.ofNat 524381328055141, Int.negSucc 23787993286959, Int.negSucc 102377973000993, Int.ofNat 67813015775554, Int.negSucc 25028704432392, Int.ofNat 7799416917537,
    Int.negSucc 3069207493765, Int.ofNat 962343440246, Int.ofNat 77003376021, Int.negSucc 180839114166, Int.ofNat 10170628283, Int.ofNat 45433251799, Int.negSucc 12366247984, Int.negSucc 11925988511,
    Int.ofNat 7737816395, Int.ofNat 2575584643, Int.negSucc 4001659537, Int.negSucc 95786744, Int.ofNat 1664512653, Int.negSucc 164033067, Int.negSucc 765218182, Int.ofNat 89640069,
    Int.ofNat 643380226, Int.negSucc 156220539, Int.negSucc 587115242, Int.ofNat 227094800, Int.ofNat 410811273, Int.negSucc 212083191, Int.negSucc 221960575, Int.ofNat 147576074,
    Int.ofNat 98895945, Int.negSucc 83710902, Int.negSucc 38335220, Int.ofNat 40205257, Int.ofNat 13123615, Int.negSucc 16083268, Int.negSucc 4094209, Int.ofNat 4806182,
    Int.ofNat 1675638, Int.negSucc 862984, Int.negSucc 1108307, Int.ofNat 234553, Int.ofNat 479232, Int.negSucc 226815, Int.ofNat 43147, Int.ofNat 37310,
    Int.negSucc 87318, Int.ofNat 46423, Int.negSucc 6078, Int.negSucc 5411, Int.ofNat 7196, Int.negSucc 4452, Int.ofNat 1946, Int.negSucc 732,
    Int.ofNat 223, Int.negSucc 57, Int.ofNat 13, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_bxc2_p1 : List (List Int) := [
  [
    Int.ofNat 5522141064719188, Int.negSucc 13304479359445334, Int.ofNat 17198303986691509, Int.negSucc 17271025372541079, Int.ofNat 11404953050810279, Int.negSucc 2855793499588920, Int.negSucc 3262421959899698, Int.ofNat 4604189469588109,
    Int.negSucc 2660197745441228, Int.ofNat 299660723148970, Int.ofNat 839673151006243, Int.negSucc 840451981555840, Int.ofNat 456222276905735, Int.negSucc 171532154198028, Int.ofNat 54590993293650, Int.negSucc 18508711375653,
    Int.ofNat 4928907642258, Int.ofNat 432965729932, Int.negSucc 813844146443, Int.negSucc 41877884593, Int.ofNat 232865619286, Int.negSucc 17235391160, Int.negSucc 76459761558, Int.ofNat 19446970198,
    Int.ofNat 27742703048, Int.negSucc 13863140453, Int.negSucc 10521857991, Int.ofNat 8804042147, Int.ofNat 3753878578, Int.negSucc 5332912067, Int.negSucc 1490791356, Int.ofNat 3378901603,
    Int.ofNat 1082404102, Int.negSucc 2297456519, Int.negSucc 1009643256, Int.ofNat 1539120541, Int.ofNat 793669835, Int.negSucc 944646175, Int.negSucc 508764809, Int.ofNat 523463450,
    Int.ofNat 283108000, Int.negSucc 268481615, Int.negSucc 146396744, Int.ofNat 135969915, Int.ofNat 71620798, Int.negSucc 74626569, Int.negSucc 28165708, Int.ofNat 43966464,
    Int.ofNat 1420023, Int.negSucc 21137343, Int.ofNat 9124452, Int.ofNat 3649707, Int.negSucc 5843858, Int.ofNat 2589470, Int.ofNat 342756, Int.negSucc 1094161,
    Int.ofNat 638697, Int.negSucc 173715, Int.negSucc 22251, Int.ofNat 54640, Int.negSucc 32918, Int.ofNat 13224, Int.negSucc 3983, Int.ofNat 820,
    Int.negSucc 75, Int.negSucc 26, Int.ofNat 19, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 4971924311970003, Int.ofNat 8565546687804926, Int.negSucc 4715149950402699, Int.negSucc 473208614368688, Int.ofNat 4920361518794172, Int.negSucc 6636741438462074, Int.ofNat 5224357265414820, Int.negSucc 2186385943210330,
    Int.negSucc 397753543680216, Int.ofNat 1448164330555493, Int.negSucc 1249375112533757, Int.ofNat 653969079532271, Int.negSucc 229330279567754, Int.ofNat 60936878606282, Int.negSucc 19919498103321, Int.ofNat 7907575495454,
    Int.negSucc 443138366246, Int.negSucc 1663001247626, Int.ofNat 532872872756, Int.ofNat 323605790502, Int.negSucc 213904551722, Int.negSucc 57592291286, Int.ofNat 85737096741, Int.ofNat 1518964004,
    Int.negSucc 35429056920, Int.ofNat 7232511651, Int.ofNat 15259291135, Int.negSucc 6741354294, Int.negSucc 6835502621, Int.ofNat 5382313357, Int.ofNat 3084931574, Int.negSucc 3911993690,
    Int.negSucc 1474097474, Int.ofNat 2425671860, Int.ofNat 887239369, Int.negSucc 1291070932, Int.negSucc 652053149, Int.ofNat 627924011, Int.ofNat 464599157, Int.negSucc 301899568,
    Int.negSucc 286127886, Int.ofNat 152827901, Int.ofNat 151335892, Int.negSucc 85363113, Int.negSucc 68906665, Int.ofNat 53600871, Int.ofNat 22972567, Int.negSucc 34245370,
    Int.ofNat 1344442, Int.ofNat 16665288, Int.negSucc 9017315, Int.negSucc 2790210, Int.ofNat 5223376, Int.negSucc 1962942, Int.negSucc 422025, Int.ofNat 808015,
    Int.negSucc 450540, Int.ofNat 105850, Int.ofNat 29191, Int.negSucc 35878, Int.ofNat 17725, Int.negSucc 5301, Int.ofNat 604, Int.ofNat 294,
    Int.negSucc 242, Int.ofNat 106, Int.negSucc 33, Int.ofNat 9, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2041354106736268, Int.ofNat 6491423212988302, Int.negSucc 11301480684258751, Int.ofNat 13662819102313550, Int.negSucc 10925732462300832, Int.ofNat 4773803959186395, Int.ofNat 842622616409975, Int.negSucc 3285680059207751,
    Int.ofNat 2775035291719195, Int.negSucc 1177062423813080, Int.ofNat 21877435953598, Int.ofNat 328894511715502, Int.negSucc 240574463442960, Int.ofNat 97580868275144, Int.negSucc 29495132836295, Int.ofNat 11116327230817,
    Int.negSucc 4916294762590, Int.ofNat 826454286841, Int.ofNat 588458323876, Int.negSucc 279513739268, Int.negSucc 89867954507, Int.ofNat 90177657050, Int.ofNat 6483159629, Int.negSucc 29979833163,
    Int.ofNat 5346797904, Int.ofNat 9924063000, Int.negSucc 4507569350, Int.negSucc 3339508408, Int.ofNat 2618867741, Int.ofNat 1338122412, Int.negSucc 1657220577, Int.negSucc 488698637,
    Int.ofNat 1192624863, Int.negSucc 29281564, Int.negSucc 783986627, Int.ofNat 236738775, Int.ofNat 416880293, Int.negSucc 227211220, Int.negSucc 174741644, Int.ofNat 149647419,
    Int.ofNat 56253194, Int.negSucc 81751959, Int.negSucc 10993135, Int.ofNat 38465003, Int.negSucc 2444759, Int.negSucc 14037370, Int.ofNat 3903731, Int.ofNat 1807352,
    Int.negSucc 942992, Int.ofNat 1866523, Int.negSucc 1861570, Int.negSucc 589513, Int.ofNat 1680109, Int.negSucc 732306, Int.negSucc 140969, Int.ofNat 342563,
    Int.negSucc 251522, Int.ofNat 90349, Int.ofNat 5902, Int.negSucc 26196, Int.ofNat 19932, Int.negSucc 10162, Int.ofNat 3951, Int.negSucc 1287,
    Int.ofNat 350, Int.negSucc 78, Int.ofNat 15, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3499563830826325, Int.negSucc 7712704205587948, Int.ofNat 8354706214399697, Int.negSucc 6387546230827450, Int.ofNat 1617229596995891, Int.ofNat 3205071959166167, Int.negSucc 5141617306725245, Int.ofNat 3788898177803125,
    Int.negSucc 1117351732173804, Int.negSucc 763048522867782, Int.ofNat 1211399217571590, Int.negSucc 826980753418305, Int.ofNat 364621831805359, Int.negSucc 121962343847909, Int.ofNat 42831600946963, Int.negSucc 17411803482666,
    Int.ofNat 3727655821757, Int.ofNat 1600896353755, Int.negSucc 1092867461134, Int.negSucc 194545243635, Int.ofNat 332150380071, Int.negSucc 8970318800, Int.negSucc 103095483247, Int.ofNat 25569756922,
    Int.ofNat 33904855788, Int.negSucc 18293137354, Int.negSucc 11253148099, Int.ofNat 10804229332, Int.ofNat 3523913338, Int.negSucc 6114616372, Int.negSucc 1252877854, Int.ofNat 3819736425,
    Int.ofNat 773358523, Int.negSucc 2634434761, Int.negSucc 624490074, Int.ofNat 1749133661, Int.ofNat 452687610, Int.negSucc 1031233798, Int.negSucc 282572026, Int.ofNat 539921947,
    Int.ofNat 161786287, Int.negSucc 262055293, Int.negSucc 90747262, Int.ofNat 127605221, Int.ofNat 49326771, Int.negSucc 68952319, Int.negSucc 21100087, Int.ofNat 41139610,
    Int.ofNat 484079, Int.negSucc 20677455, Int.ofNat 8777318, Int.ofNat 4154326, Int.negSucc 5886059, Int.ofNat 2363393, Int.ofNat 471046, Int.negSucc 1139323,
    Int.ofNat 648650, Int.negSucc 159544, Int.negSucc 35731, Int.ofNat 61087, Int.negSucc 35705, Int.ofNat 14021, Int.negSucc 4119, Int.ofNat 831,
    Int.negSucc 64, Int.negSucc 32, Int.ofNat 20, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 832358350244, Int.negSucc 1181958160982493, Int.ofNat 3939237792284790, Int.negSucc 6419028839284572, Int.ofNat 6916750500472320, Int.negSucc 5045080896795381, Int.ofNat 1944444054956092, Int.ofNat 671620900168535,
    Int.negSucc 1789111397003428, Int.ofNat 1578858009526415, Int.negSucc 863449581013705, Int.ofNat 304420883209821, Int.negSucc 67565687608085, Int.ofNat 16984538611683, Int.negSucc 10297579487830, Int.ofNat 2117288153106,
    Int.ofNat 3036916846255, Int.negSucc 2173208897063, Int.negSucc 792532860, Int.ofNat 566497466104, Int.negSucc 163251916844, Int.negSucc 115764450866, Int.ofNat 85924315831, Int.ofNat 13893262395,
    Int.negSucc 37456105144, Int.ofNat 4658274101, Int.ofNat 15985329534, Int.negSucc 6284795844, Int.negSucc 6607732399, Int.ofNat 5109892740, Int.ofNat 2546491850, Int.negSucc 3446837146,
    Int.negSucc 1114500310, Int.ofNat 1963829135, Int.ofNat 765390922, Int.negSucc 1001633260, Int.negSucc 631458315, Int.ofNat 500376006, Int.ofNat 455948182, Int.negSucc 257589454,
    Int.negSucc 271585133, Int.ofNat 135532736, Int.ofNat 136046835, Int.negSucc 72639003, Int.negSucc 57783550, Int.ofNat 40718694, Int.ofNat 18338237, Int.negSucc 23165375,
    Int.negSucc 45121, Int.ofNat 10663121, Int.negSucc 5502800, Int.negSucc 1864649, Int.ofNat 3427697, Int.negSucc 1199643, Int.negSucc 411625, Int.ofNat 560067,
    Int.negSucc 260709, Int.ofNat 40118, Int.ofNat 32132, Int.negSucc 25205, Int.ofNat 9132, Int.negSucc 1267, Int.negSucc 793, Int.ofNat 688,
    Int.negSucc 322, Int.ofNat 116, Int.negSucc 33, Int.ofNat 8, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1952880048925363, Int.ofNat 5339738953177862, Int.negSucc 7876828794997402, Int.ofNat 8177524503369759, Int.negSucc 4935333606371610, Int.ofNat 127012782429738, Int.ofNat 3144914076082430, Int.negSucc 3504240969537380,
    Int.ofNat 1948602953514714, Int.negSucc 292623628010921, Int.negSucc 477001635227978, Int.ofNat 482688511179254, Int.negSucc 249227030139780, Int.ofNat 90064236970556, Int.negSucc 33477144202881, Int.ofNat 15950789410110,
    Int.negSucc 5138712345451, Int.negSucc 691480323510, Int.ofNat 1252407118882, Int.negSucc 153577574203, Int.negSucc 268627590797, Int.ofNat 108212913026, Int.ofNat 41849530400, Int.negSucc 41925942372,
    Int.negSucc 1614898854, Int.ofNat 14612459396, Int.negSucc 2692458605, Int.negSucc 5388635354, Int.ofNat 2132133914, Int.ofNat 2267331121, Int.negSucc 1428053028, Int.negSucc 846650990,
    Int.ofNat 736296953, Int.ofNat 129397352, Int.negSucc 172108606, Int.ofNat 101995382, Int.negSucc 113543599, Int.negSucc 98402710, Int.ofNat 171668331, Int.ofNat 50785262,
    Int.negSucc 133318946, Int.negSucc 19966539, Int.ofNat 83188865, Int.ofNat 3393249, Int.negSucc 46761926, Int.ofNat 7101672, Int.ofNat 22106229, Int.negSucc 11858673,
    Int.negSucc 4738416, Int.ofNat 8802321, Int.negSucc 3900923, Int.negSucc 1851973, Int.ofNat 3378417, Int.negSucc 1490594, Int.negSucc 258833, Int.ofNat 656384,
    Int.negSucc 420493, Int.ofNat 136700, Int.ofNat 10370, Int.negSucc 39609, Int.ofNat 27706, Int.negSucc 13191, Int.ofNat 4832, Int.negSucc 1445,
    Int.ofNat 357, Int.negSucc 69, Int.ofNat 10, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 827027393715089, Int.negSucc 1866653132552472, Int.ofNat 1812910467633708, Int.negSucc 461316816191122, Int.negSucc 1879321313397253, Int.ofNat 3562666349850835, Int.negSucc 3319566861740229, Int.ofNat 1531714901719591,
    Int.ofNat 333168742958080, Int.negSucc 1200731479763282, Int.ofNat 1085661075698049, Int.negSucc 609620777464691, Int.ofNat 248336940712957, Int.negSucc 90009117424449, Int.ofNat 36323461044949, Int.negSucc 11770882882112,
    Int.negSucc 700997664700, Int.ofNat 2721583803636, Int.negSucc 548181895387, Int.negSucc 615738778750, Int.ofNat 340483352027, Int.ofNat 76001170035, Int.negSucc 126394072476, Int.ofNat 13225058147,
    Int.ofNat 41505768946, Int.negSucc 16358629155, Int.negSucc 13523384495, Int.ofNat 10029530530, Int.ofNat 4768192745, Int.negSucc 5846311463, Int.negSucc 2089865908, Int.ofNat 3817785983,
    Int.ofNat 1110825607, Int.negSucc 2569821792, Int.negSucc 639759570, Int.ofNat 1559355552, Int.ofNat 394194567, Int.negSucc 821875871, Int.negSucc 254014417, Int.ofNat 390708545,
    Int.ofNat 161682686, Int.negSucc 182121106, Int.negSucc 98936031, Int.ofNat 93728642, Int.ofNat 56474961, Int.negSucc 58369776, Int.negSucc 25230604, Int.ofNat 39994133,
    Int.ofNat 1794121, Int.negSucc 21778770, Int.ofNat 8954495, Int.ofNat 4829488, Int.negSucc 6199033, Int.ofNat 2191185, Int.ofNat 588354, Int.negSucc 1125351,
    Int.ofNat 617835, Int.negSucc 139552, Int.negSucc 40853, Int.ofNat 57335, Int.negSucc 31726, Int.ofNat 11695, Int.negSucc 3077, Int.ofNat 475,
    Int.ofNat 38, Int.negSucc 57, Int.ofNat 25, Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 664341167559588, Int.negSucc 2363936796189414, Int.ofNat 4495029276842580, Int.negSucc 5697064072538763, Int.ofNat 4712458426116430, Int.negSucc 2058254981472308, Int.negSucc 604762401299879, Int.ofNat 1944251563645860,
    Int.negSucc 1832654086795351, Int.ofNat 1036355588431334, Int.negSucc 340164591584943, Int.ofNat 25801123117682, Int.ofNat 29158341667048, Int.negSucc 13788740933828, Int.ofNat 7341913148708, Int.negSucc 7773753799679,
    Int.ofNat 4651593272180, Int.negSucc 414817801060, Int.negSucc 1043767903716, Int.ofNat 477153212008, Int.ofNat 115735897484, Int.negSucc 175789500604, Int.ofNat 35403748076, Int.ofNat 41833979844,
    Int.negSucc 29980663252, Int.negSucc 5298282305, Int.ofNat 14786820359, Int.negSucc 2096505339, Int.negSucc 6244662500, Int.ofNat 2591517775, Int.ofNat 2615115454, Int.negSucc 1734522750,
    Int.negSucc 1522382348, Int.ofNat 978898063, Int.ofNat 1201855616, Int.negSucc 556805845, Int.negSucc 904162050, Int.ofNat 337040533, Int.ofNat 573836807, Int.negSucc 202866361,
    Int.negSucc 310137681, Int.ofNat 113878184, Int.ofNat 147273031, Int.negSucc 59789371, Int.negSucc 62679164, Int.ofNat 31227932, Int.ofNat 22691769, Int.negSucc 16754418,
    Int.negSucc 4519071, Int.ofNat 7682947, Int.negSucc 1888822, Int.negSucc 1712311, Int.ofNat 1782848, Int.negSucc 422223, Int.negSucc 352154, Int.ofNat 277570,
    Int.negSucc 60570, Int.negSucc 22079, Int.ofNat 24211, Int.negSucc 6262, Int.negSucc 3303, Int.ofNat 4196, Int.negSucc 2567, Int.ofNat 1138,
    Int.negSucc 402, Int.ofNat 120, Int.negSucc 30, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_bxc2_p2 : List (List Int) := [
  [
    Int.negSucc 775615637648412, Int.ofNat 2671221939767641, Int.negSucc 4576827503363706, Int.ofNat 4614865113308501, Int.negSucc 1985396396414252, Int.negSucc 1439148445245899, Int.ofNat 3205805430190310, Int.negSucc 2619717667595979,
    Int.ofNat 900085670771663, Int.ofNat 421099093325647, Int.negSucc 790294142475482, Int.ofNat 568322251534621, Int.negSucc 269371400917826, Int.ofNat 104332491725240, Int.negSucc 41836194964046, Int.ofNat 15110964359688,
    Int.negSucc 1209222050520, Int.negSucc 2441320279471, Int.ofNat 883495180784, Int.ofNat 463664286601, Int.negSucc 400512460613, Int.negSucc 4479239209, Int.ofNat 118110851174, Int.negSucc 37664411674,
    Int.negSucc 27265559696, Int.ofNat 21773868823, Int.ofNat 5238509861, Int.negSucc 10458404896, Int.negSucc 256385712, Int.ofNat 5066384865, Int.negSucc 520814633, Int.negSucc 2601705664,
    Int.ofNat 64636369, Int.ofNat 1519231275, Int.ofNat 380940550, Int.negSucc 986066990, Int.negSucc 466237904, Int.ofNat 627824472, Int.ofNat 345769462, Int.negSucc 359707217,
    Int.negSucc 205197798, Int.ofNat 184121719, Int.ofNat 110427873, Int.negSucc 90387302, Int.negSucc 55932889, Int.ofNat 48637766, Int.ofNat 23132624, Int.negSucc 29379415,
    Int.negSucc 2264557, Int.ofNat 14846365, Int.negSucc 6721666, Int.negSucc 2629028, Int.ofNat 4761810, Int.negSucc 2138192, Int.negSucc 352280, Int.ofNat 946869,
    Int.negSucc 569573, Int.ofNat 161885, Int.ofNat 25285, Int.negSucc 55580, Int.ofNat 35249, Int.negSucc 15350, Int.ofNat 5126, Int.negSucc 1341,
    Int.ofNat 266, Int.negSucc 30, Int.negSucc 2, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 84335068133132, Int.negSucc 339679395079946, Int.ofNat 363827687213047, Int.ofNat 453425077686554, Int.negSucc 1813866696751529, Int.ofNat 2536068489039402, Int.negSucc 1869065247096682, Int.ofNat 310336963684441,
    Int.ofNat 996014240084888, Int.negSucc 1388664084248144, Int.ofNat 1061494737612131, Int.negSucc 563084360635465, Int.ofNat 229418759424942, Int.negSucc 81863862913149, Int.ofNat 26598195721677, Int.negSucc 4054519423084,
    Int.negSucc 2756639965519, Int.ofNat 1490794743685, Int.ofNat 557594562290, Int.negSucc 720042763642, Int.ofNat 87557702259, Int.ofNat 206241137856, Int.negSucc 115410786046, Int.negSucc 29219461114,
    Int.ofNat 58249657037, Int.negSucc 7961628679, Int.negSucc 24097191906, Int.ofNat 10103733489, Int.ofNat 9857681675, Int.negSucc 7655733413, Int.negSucc 4211257198, Int.ofNat 5362538074,
    Int.ofNat 1932830864, Int.negSucc 3356994301, Int.negSucc 1078819628, Int.ofNat 1832884981, Int.ofNat 736549130, Int.negSucc 903590328, Int.negSucc 504783307, Int.ofNat 430007865,
    Int.ofNat 306441240, Int.negSucc 212125451, Int.negSucc 162378483, Int.ofNat 115179434, Int.ofNat 74933050, Int.negSucc 70329487, Int.negSucc 25489522, Int.ofNat 44063004,
    Int.negSucc 1470999, Int.negSucc 21748212, Int.ofNat 10515557, Int.ofNat 4286217, Int.negSucc 6413140, Int.ofNat 2221550, Int.ofNat 647156, Int.negSucc 1092481,
    Int.ofNat 562885, Int.negSucc 106598, Int.negSucc 50577, Int.ofNat 53061, Int.negSucc 25183, Int.ofNat 7389, Int.negSucc 987, Int.negSucc 326,
    Int.ofNat 294, Int.negSucc 128, Int.ofNat 41, Int.negSucc 11, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 322667514084001, Int.negSucc 1316060139110024, Int.ofNat 2678247765572111, Int.negSucc 3385287719650490, Int.ofNat 2618537402661828, Int.negSucc 768280426978959, Int.negSucc 1006832223895655, Int.ofNat 1804545231102428,
    Int.negSucc 1580704924380999, Int.ofNat 907193219977913, Int.negSucc 340959002605707, Int.ofNat 67884745999175, Int.ofNat 6281589608962, Int.negSucc 13777557755607, Int.ofNat 11685956044164, Int.negSucc 7192418795713,
    Int.ofNat 1654093872130, Int.ofNat 1131914245965, Int.negSucc 876510502076, Int.negSucc 25102601974, Int.ofNat 281875595874, Int.negSucc 122624236946, Int.negSucc 31004807646, Int.ofNat 64025162959,
    Int.negSucc 21615131870, Int.negSucc 19688034781, Int.ofNat 18776262355, Int.ofNat 3146701222, Int.negSucc 10255673536, Int.ofNat 1133524563, Int.ofNat 5427285161, Int.negSucc 1907040484,
    Int.negSucc 3299874496, Int.ofNat 1807353239, Int.ofNat 2138765667, Int.negSucc 1389354744, Int.negSucc 1296562357, Int.ofNat 905679002, Int.ofNat 700023526, Int.negSucc 520577887,
    Int.negSucc 336086192, Int.ofNat 274258757, Int.ofNat 143343430, Int.negSucc 136506659, Int.negSucc 51611808, Int.ofNat 64585665, Int.ofNat 11833064, Int.negSucc 27114296,
    Int.ofNat 1884611, Int.ofNat 8079239, Int.negSucc 3065894, Int.negSucc 821272, Int.ofNat 995845, Int.negSucc 212577, Int.negSucc 146205, Int.ofNat 41407,
    Int.ofNat 81977, Int.negSucc 68581, Int.ofNat 16201, Int.ofNat 13192, Int.negSucc 17495, Int.ofNat 11514, Int.negSucc 5532, Int.ofNat 2144,
    Int.negSucc 696, Int.ofNat 194, Int.negSucc 47, Int.ofNat 10, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 200089081027226, Int.ofNat 931280733218756, Int.negSucc 1817551833929565, Int.ofNat 1784338637490548, Int.negSucc 487369752424618, Int.negSucc 1117801290138860, Int.ofNat 1842563264590615, Int.negSucc 1408574507864338,
    Int.ofNat 471265422986962, Int.ofNat 209896792058825, Int.negSucc 394334811225732, Int.ofNat 286752430516395, Int.negSucc 143155599483284, Int.ofNat 60425303269927, Int.negSucc 23493114580458, Int.ofNat 5779205462406,
    Int.ofNat 1278788703079, Int.negSucc 1438066504186, Int.negSucc 124570702769, Int.ofNat 559042287813, Int.negSucc 180889468535, Int.negSucc 104593513638, Int.ofNat 110043821032, Int.negSucc 16975391533,
    Int.negSucc 36241952393, Int.ofNat 24672770287, Int.ofNat 6452945919, Int.negSucc 13721218699, Int.ofNat 1284638031, Int.ofNat 5927057580, Int.negSucc 1956966090, Int.negSucc 2590090610,
    Int.ofNat 1305376386, Int.ofNat 1450992990, Int.negSucc 806286128, Int.negSucc 911229555, Int.ofNat 508944786, Int.ofNat 504471107, Int.negSucc 291717471, Int.negSucc 225030444,
    Int.ofNat 131364090, Int.ofNat 79897987, Int.negSucc 35087497, Int.negSucc 25292771, Int.negSucc 7411860, Int.ofNat 13866500, Int.ofNat 15874867, Int.negSucc 15382194,
    Int.negSucc 7064748, Int.ofNat 12944003, Int.negSucc 3196153, Int.negSucc 4228599, Int.ofNat 4417702, Int.negSucc 1515977, Int.negSucc 642237, Int.ofNat 1052039,
    Int.negSucc 591252, Int.ofNat 147793, Int.ofNat 44416, Int.negSucc 71322, Int.ofNat 45307, Int.negSucc 20494, Int.ofNat 7373, Int.negSucc 2187,
    Int.ofNat 543, Int.negSucc 112, Int.ofNat 18, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 88935064033502, Int.ofNat 503911767097400, Int.negSucc 1233235443824473, Int.ofNat 1799049980586693, Int.negSucc 1734578475900894, Int.ofNat 1022337644931522, Int.negSucc 86511711641484, Int.negSucc 565957600399871,
    Int.ofNat 722148799200468, Int.negSucc 529509867106531, Int.ofNat 265360237888502, Int.negSucc 95598769951761, Int.ofNat 27870789189825, Int.negSucc 7452981699915, Int.negSucc 547627565066, Int.ofNat 3177495593204,
    Int.negSucc 1656210708153, Int.negSucc 363491063358, Int.ofNat 734188113243, Int.negSucc 185289872191, Int.negSucc 167530230041, Int.ofNat 151434087634, Int.negSucc 24310222333, Int.negSucc 48415357758,
    Int.ofNat 39323135304, Int.ofNat 3520245490, Int.negSucc 21105710618, Int.ofNat 6407720592, Int.ofNat 8152366681, Int.negSucc 5895535329, Int.negSucc 2338431904, Int.ofNat 3567203080,
    Int.ofNat 536520788, Int.negSucc 1731306055, Int.negSucc 275265931, Int.ofNat 734145908, Int.ofNat 292216077, Int.negSucc 291265424, Int.negSucc 245878956, Int.ofNat 108355702,
    Int.ofNat 159934721, Int.negSucc 35515939, Int.negSucc 89373957, Int.ofNat 10967306, Int.ofNat 47477365, Int.negSucc 7434457, Int.negSucc 24604553, Int.ofNat 10714889,
    Int.ofNat 8875460, Int.negSucc 10583293, Int.ofNat 1791988, Int.ofNat 4393852, Int.negSucc 3816111, Int.ofNat 697478, Int.ofNat 918915, Int.negSucc 876851,
    Int.ofNat 371126, Int.negSucc 34674, Int.negSucc 66473, Int.ofNat 56553, Int.negSucc 28272, Int.ofNat 10432, Int.negSucc 2976, Int.ofNat 646,
    Int.negSucc 90, Int.negSucc 0, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 250724210565593, Int.negSucc 1362655798423675, Int.ofNat 2918119918859877, Int.negSucc 3260671403351373, Int.ofNat 1721989000438839, Int.ofNat 511852400627429, Int.negSucc 1778945404513735, Int.ofNat 1535731264682252,
    Int.negSucc 516036398749337, Int.negSucc 296659064055295, Int.ofNat 525392381808181, Int.negSucc 381433857688935, Int.ofNat 185225432303102, Int.negSucc 72441955005709, Int.ofNat 27043934452294, Int.negSucc 8237928242241,
    Int.ofNat 26711970850, Int.ofNat 1414928384681, Int.negSucc 217010713449, Int.negSucc 455200581057, Int.ofNat 260191857040, Int.ofNat 40146166409, Int.negSucc 110796641823, Int.ofNat 42221837896,
    Int.ofNat 22755205706, Int.negSucc 28424009854, Int.ofNat 2001354233, Int.ofNat 11524946103, Int.negSucc 4523993480, Int.negSucc 3766611941, Int.ofNat 2848370234, Int.ofNat 879287692,
    Int.negSucc 1071370131, Int.negSucc 6967271, Int.negSucc 14173722, Int.negSucc 83736525, Int.ofNat 388072124, Int.negSucc 4227306, Int.negSucc 361313142, Int.ofNat 52241161,
    Int.ofNat 226887578, Int.negSucc 51304816, Int.negSucc 117831427, Int.ofNat 38333003, Int.ofNat 53134511, Int.negSucc 28900056, Int.negSucc 16614322, Int.ofNat 19551848,
    Int.negSucc 2206987, Int.negSucc 7843650, Int.ofNat 6224957, Int.negSucc 408916, Int.negSucc 2408616, Int.ofNat 1677603, Int.negSucc 313030, Int.negSucc 273976,
    Int.ofNat 278049, Int.negSucc 127302, Int.ofNat 26824, Int.ofNat 5958, Int.negSucc 8197, Int.ofNat 4155, Int.negSucc 1381, Int.ofNat 307,
    Int.negSucc 26, Int.negSucc 13, Int.ofNat 8, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 248909082428105, Int.ofNat 912806684021850, Int.negSucc 1480837329538505, Int.ofNat 1089798900202794, Int.ofNat 289845823064248, Int.negSucc 1482641709334698, Int.ofNat 1455329099145544, Int.negSucc 378467091116893,
    Int.negSucc 747318517954644, Int.ofNat 1185152534042917, Int.negSucc 967838093330244, Int.ofNat 539744726427319, Int.negSucc 225612171298471, Int.ofNat 77866535097852, Int.negSucc 23690110643263, Int.ofNat 4517086780441,
    Int.ofNat 956466961291, Int.negSucc 579956621478, Int.negSucc 481918616879, Int.ofNat 451205406282, Int.ofNat 13662777358, Int.negSucc 204940502465, Int.ofNat 100687125289, Int.ofNat 43472864080,
    Int.negSucc 69297687725, Int.ofNat 9158531096, Int.ofNat 29359969600, Int.negSucc 13699497395, Int.negSucc 10198150805, Int.ofNat 9135142282, Int.ofNat 3532611737, Int.negSucc 5492120254,
    Int.negSucc 1385925737, Int.ofNat 3091487915, Int.ofNat 716027693, Int.negSucc 1539021672, Int.negSucc 509422580, Int.ofNat 684691074, Int.ofNat 384954962, Int.negSucc 299241234,
    Int.negSucc 260369977, Int.ofNat 147326483, Int.ofNat 156466420, Int.negSucc 90167473, Int.negSucc 83846071, Int.ofNat 66487517, Int.ofNat 33378763, Int.negSucc 47668900,
    Int.negSucc 410068, Int.ofNat 23865181, Int.negSucc 11094353, Int.negSucc 3927801, Int.ofNat 6260274, Int.negSucc 2483245, Int.negSucc 341496, Int.ofNat 922474,
    Int.negSucc 513606, Int.ofNat 126571, Int.ofNat 18047, Int.negSucc 30755, Int.ofNat 13912, Int.negSucc 2886, Int.negSucc 505, Int.ofNat 751,
    Int.negSucc 395, Int.ofNat 148, Int.negSucc 45, Int.ofNat 11, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 124205107699318, Int.ofNat 374364380657396, Int.negSucc 1703587812927438, Int.ofNat 2585192515939064, Int.negSucc 2226717291767246, Int.ofNat 819905518504132, Int.ofNat 711573155381974, Int.negSucc 1528426084958030,
    Int.ofNat 1462535237099741, Int.negSucc 924394705831908, Int.ofNat 402648422145761, Int.negSucc 112156225497507, Int.ofNat 11490733849444, Int.ofNat 7958328927052, Int.negSucc 7744628702543, Int.ofNat 4157415562750,
    Int.negSucc 637894873955, Int.negSucc 769613416816, Int.ofNat 399640654199, Int.ofNat 163987958980, Int.negSucc 248325194751, Int.ofNat 75602546965, Int.ofNat 66658888394, Int.negSucc 82184913875,
    Int.ofNat 14654697797, Int.ofNat 35804239220, Int.negSucc 24215969412, Int.negSucc 7951324442, Int.ofNat 14441883523, Int.negSucc 724884704, Int.negSucc 7060443539, Int.ofNat 1988617594,
    Int.ofNat 3845105974, Int.negSucc 1641065496, Int.negSucc 2394998675, Int.ofNat 1126668640, Int.ofNat 1470093788, Int.negSucc 685037412, Int.negSucc 822878576, Int.ofNat 371427139,
    Int.ofNat 420001881, Int.negSucc 184313040, Int.negSucc 201255603, Int.ofNat 90333081, Int.ofNat 91542143, Int.negSucc 49593672, Int.negSucc 34807321, Int.ofNat 28971972,
    Int.ofNat 5522221, Int.negSucc 12487174, Int.ofNat 3583325, Int.ofNat 1917926, Int.negSucc 1903132, Int.ofNat 477235, Int.ofNat 116675, Int.negSucc 38909,
    Int.negSucc 67346, Int.ofNat 47729, Int.ofNat 4367, Int.negSucc 28425, Int.ofNat 25935, Int.negSucc 15330, Int.ofNat 6986, Int.negSucc 2614,
    Int.ofNat 829, Int.negSucc 227, Int.ofNat 54, Int.negSucc 11, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_bxc2_p3 : List (List Int) := [
  [
    Int.ofNat 87519922192832, Int.negSucc 1426490915280108, Int.ofNat 3715389915011379, Int.negSucc 4321648615004878, Int.ofNat 2281049017007120, Int.ofNat 747844141253871, Int.negSucc 2442495616982750, Int.ofNat 2058885235616144,
    Int.negSucc 632075585498354, Int.negSucc 478476260227276, Int.ofNat 771469526554735, Int.negSucc 554198871171968, Int.ofNat 270749655116171, Int.negSucc 105684817280562, Int.ofNat 37348783475425, Int.negSucc 10228273305359,
    Int.ofNat 73537644403, Int.ofNat 1179729473951, Int.ofNat 157888554003, Int.negSucc 569743813033, Int.ofNat 126482910035, Int.ofNat 199181292982, Int.negSucc 152374760472, Int.negSucc 17733071261,
    Int.ofNat 82945364045, Int.negSucc 29546476693, Int.negSucc 27890091208, Int.ofNat 24135080629, Int.ofNat 5030271049, Int.negSucc 12447184548, Int.ofNat 365929069, Int.ofNat 6118148655,
    Int.negSucc 501874124, Int.negSucc 3557014768, Int.ofNat 66103404, Int.ofNat 2254458994, Int.ofNat 98682969, Int.negSucc 1331993102, Int.negSucc 111805282, Int.ofNat 699241323,
    Int.ofNat 89911445, Int.negSucc 334789283, Int.negSucc 63201174, Int.ofNat 155329663, Int.ofNat 37510948, Int.negSucc 74928839, Int.negSucc 16704472, Int.ofNat 39745393,
    Int.ofNat 851118, Int.negSucc 20567978, Int.ofNat 8424971, Int.ofNat 5346001, Int.negSucc 7123025, Int.ofNat 2467323, Int.ofNat 1063612, Int.negSucc 1644175,
    Int.ofNat 877109, Int.negSucc 181996, Int.negSucc 94072, Int.ofNat 115520, Int.negSucc 67533, Int.ofNat 28508, Int.negSucc 9500, Int.ofNat 2562,
    Int.negSucc 552, Int.ofNat 88, Int.negSucc 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 284047674585420, Int.ofNat 1444272680060753, Int.negSucc 2829188829415824, Int.ofNat 2596210740828475, Int.negSucc 442248358865386, Int.negSucc 1742171199372150, Int.ofNat 2087491508522366, Int.negSucc 644143787222935,
    Int.negSucc 1065872366091698, Int.ofNat 1801833050684271, Int.negSucc 1515455514446768, Int.ofNat 862785992952820, Int.negSucc 364484954965471, Int.ofNat 124933815361597, Int.negSucc 38072834368120, Int.ofNat 8728271838447,
    Int.ofNat 125449827496, Int.negSucc 654004701394, Int.negSucc 356676441487, Int.ofNat 353532819975, Int.ofNat 111801903878, Int.negSucc 238467246055, Int.ofNat 38719531735, Int.ofNat 121287782639,
    Int.negSucc 78741081943, Int.negSucc 35173436535, Int.ofNat 58141060286, Int.negSucc 2817703658, Int.negSucc 29898044933, Int.ofNat 11571722004, Int.ofNat 13079331735, Int.negSucc 9732861792,
    Int.negSucc 6272896021, Int.ofNat 6121322658, Int.ofNat 3920015536, Int.negSucc 3398705241, Int.negSucc 2708651459, Int.ofNat 1787793853, Int.ofNat 1714829542, Int.negSucc 922329694,
    Int.negSucc 944428721, Int.ofNat 476156351, Int.ofNat 455862392, Int.negSucc 252473333, Int.negSucc 193330745, Int.ofNat 140678697, Int.ofNat 66076188, Int.negSucc 80431386,
    Int.negSucc 7363527, Int.ofNat 40083361, Int.negSucc 14093620, Int.negSucc 10324198, Int.ofNat 11365138, Int.negSucc 2929761, Int.negSucc 2000507, Int.ofNat 2222552,
    Int.negSucc 941309, Int.ofNat 81186, Int.ofNat 157733, Int.negSucc 123096, Int.ofNat 53568, Int.negSucc 15269, Int.ofNat 2186, Int.ofNat 494,
    Int.negSucc 492, Int.ofNat 215, Int.negSucc 69, Int.ofNat 18, Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 318781521468486, Int.negSucc 498129126582617, Int.negSucc 35320182334343, Int.ofNat 944436050200464, Int.negSucc 1647188529288478, Int.ofNat 1396884200176004, Int.negSucc 140893142514081, Int.negSucc 1308647962013631,
    Int.ofNat 2048191117348260, Int.negSucc 1858729790413751, Int.ofNat 1182967118211935, Int.negSucc 553601521041217, Int.ofNat 193658165833955, Int.negSucc 51664720069365, Int.ofNat 10586082240230, Int.negSucc 1207354095249,
    Int.negSucc 134662753062, Int.negSucc 79449713794, Int.ofNat 87930393811, Int.ofNat 78874765775, Int.negSucc 115267474850, Int.ofNat 12019406648, Int.ofNat 84819922886, Int.negSucc 68214002101,
    Int.negSucc 20334290165, Int.ofNat 59160597103, Int.negSucc 16390380403, Int.negSucc 29120395709, Int.ofNat 22538192443, Int.ofNat 7638381324, Int.negSucc 16931526694, Int.ofNat 1454920283,
    Int.ofNat 10561972007, Int.negSucc 3195455588, Int.negSucc 6181184522, Int.ofNat 2364021283, Int.ofNat 3521135839, Int.negSucc 1344526507, Int.negSucc 1922808506, Int.ofNat 721683692,
    Int.ofNat 973872061, Int.negSucc 401344753, Int.negSucc 444729860, Int.ofNat 230548710, Int.ofNat 175603611, Int.negSucc 129139729, Int.negSucc 52616987, Int.ofNat 65074087,
    Int.ofNat 5327078, Int.negSucc 26531351, Int.ofNat 6554167, Int.ofNat 6809922, Int.negSucc 4950544, Int.ofNat 117859, Int.ofNat 1395529, Int.negSucc 728643,
    Int.ofNat 5161, Int.ofNat 183633, Int.negSucc 103076, Int.ofNat 13335, Int.ofNat 19700, Int.negSucc 18920, Int.ofNat 10454, Int.negSucc 4369,
    Int.ofNat 1496, Int.negSucc 435, Int.ofNat 110, Int.negSucc 24, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 145356638878968, Int.negSucc 609440912944870, Int.ofNat 2401303770527457, Int.negSucc 3280623123939203, Int.ofNat 2314391473257062, Int.negSucc 212396681533280, Int.negSucc 1529206945558747, Int.ofNat 2013584743205585,
    Int.negSucc 1460214938751156, Int.ofNat 641787900366418, Int.negSucc 105015325393621, Int.negSucc 79229155446621, Int.ofNat 81678789319045, Int.negSucc 45997449444618, Int.ofNat 19977693019193, Int.negSucc 5812444590935,
    Int.ofNat 63395189981, Int.ofNat 547163369893, Int.ofNat 169980241025, Int.negSucc 261993110501, Int.negSucc 40260808428, Int.ofNat 158499748683, Int.negSucc 52750379143, Int.negSucc 64246074133,
    Int.ofNat 69520307750, Int.negSucc 1013547908, Int.negSucc 41109802806, Int.ofNat 21292589182, Int.ofNat 13363654883, Int.negSucc 17966533883, Int.ofNat 373602522, Int.ofNat 10422145554,
    Int.negSucc 4398308138, Int.negSucc 5065497775, Int.ofNat 4187045175, Int.ofNat 2148913561, Int.negSucc 2805690800, Int.negSucc 762115553, Int.ofNat 1537691780, Int.ofNat 187228129,
    Int.negSucc 714506850, Int.ofNat 3081647, Int.ofNat 276323719, Int.negSucc 37021783, Int.negSucc 76771260, Int.ofNat 19021940, Int.ofNat 4743200, Int.ofNat 6277489,
    Int.ofNat 3252035, Int.negSucc 14401946, Int.ofNat 7047553, Int.ofNat 4692575, Int.negSucc 7290997, Int.ofNat 3180013, Int.ofNat 697703, Int.negSucc 1762238,
    Int.ofNat 1134938, Int.negSucc 339888, Int.negSucc 55564, Int.ofNat 133109, Int.negSucc 92949, Int.ofNat 45139, Int.negSucc 17435, Int.ofNat 5631,
    Int.negSucc 1558, Int.ofNat 374, Int.negSucc 78, Int.ofNat 14, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 98964394363614, Int.ofNat 1035186502433904, Int.negSucc 2509445432097746, Int.ofNat 2748897513312124, Int.negSucc 1220911635193967, Int.negSucc 768762560147338, Int.ofNat 1625247673917603, Int.negSucc 1036035245383488,
    Int.negSucc 84566219468051, Int.ofNat 772777656449427, Int.negSucc 803184248649195, Int.ofNat 508827612509504, Int.negSucc 234525249012158, Int.ofNat 88021246241104, Int.negSucc 29023457665282, Int.ofNat 6934146477876,
    Int.ofNat 80983644124, Int.negSucc 560982969866, Int.negSucc 185921996875, Int.ofNat 197147747896, Int.ofNat 84386868498, Int.negSucc 110148834990, Int.negSucc 35685457239, Int.ofNat 92999103857,
    Int.negSucc 17848833262, Int.negSucc 55934119477, Int.ofNat 39489045595, Int.ofNat 17023997915, Int.negSucc 31726986059, Int.ofNat 3567344132, Int.ofNat 17883242476, Int.negSucc 9167406386,
    Int.negSucc 8732161278, Int.ofNat 8209183913, Int.ofNat 4133000299, Int.negSucc 5520371936, Int.negSucc 1955333761, Int.ofNat 3080912735, Int.ofNat 929811440, Int.negSucc 1478759477,
    Int.negSucc 454726054, Int.ofNat 632599298, Int.ofNat 233883172, Int.negSucc 256420936, Int.negSucc 127458453, Int.ofNat 115185595, Int.ofNat 67694807, Int.negSucc 71033884,
    Int.negSucc 20281796, Int.ofNat 45667010, Int.negSucc 11696096, Int.negSucc 14799091, Int.ofNat 14164137, Int.negSucc 3483952, Int.negSucc 2694784, Int.ofNat 3046196,
    Int.negSucc 1400941, Int.ofNat 202974, Int.ofNat 194146, Int.negSucc 188685, Int.ofNat 100057, Int.negSucc 39076, Int.ofNat 12071, Int.negSucc 2989,
    Int.ofNat 574, Int.negSucc 72, Int.negSucc 0, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 210077158754899, Int.negSucc 581626556495401, Int.ofNat 708872038498945, Int.negSucc 283572082774551, Int.negSucc 521515166553482, Int.ofNat 926673406684352, Int.negSucc 460639185661247, Int.negSucc 506746300963139,
    Int.ofNat 1216723963436231, Int.negSucc 1284229618391749, Int.ofNat 900108402772665, Int.negSucc 457298371967288, Int.ofNat 175431164404010, Int.negSucc 53710575831468, Int.ofNat 13982738481681, Int.negSucc 2596498187252,
    Int.negSucc 118178112969, Int.ofNat 163831517749, Int.ofNat 77959876701, Int.negSucc 57472744834, Int.negSucc 10764192214, Int.negSucc 2728898314, Int.ofNat 32593020278, Int.negSucc 8842094854,
    Int.negSucc 35504339958, Int.ofNat 34056941343, Int.ofNat 9521313080, Int.negSucc 32310867565, Int.ofNat 10926216087, Int.ofNat 16010351396, Int.negSucc 15857382599, Int.negSucc 3745033472,
    Int.ofNat 13097710629, Int.negSucc 980882115, Int.negSucc 8969813122, Int.ofNat 1687024681, Int.ofNat 5471740705, Int.negSucc 1246273899, Int.negSucc 2974705584, Int.ofNat 748253366,
    Int.ofNat 1432511181, Int.negSucc 411229468, Int.negSucc 611882731, Int.ofNat 212375491, Int.ofNat 236820624, Int.negSucc 106352923, Int.negSucc 88060221, Int.ofNat 59866468,
    Int.ofNat 26951669, Int.negSucc 36746231, Int.ofNat 3014660, Int.ofNat 14415718, Int.negSucc 9242102, Int.ofNat 304244, Int.ofNat 2862708, Int.negSucc 1962880,
    Int.ofNat 535645, Int.ofNat 116277, Int.negSucc 193815, Int.ofNat 105445, Int.negSucc 34908, Int.ofNat 5937, Int.ofNat 1068, Int.negSucc 1327,
    Int.ofNat 635, Int.negSucc 220, Int.ofNat 62, Int.negSucc 14, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 119433756674826, Int.negSucc 209510335140520, Int.ofNat 1156845792610145, Int.negSucc 1759464319014697, Int.ofNat 1456558342132413, Int.negSucc 416205623897037, Int.negSucc 676119417283717, Int.ofNat 1224961461312028,
    Int.negSucc 1133791683265341, Int.ofNat 712869602713506, Int.negSucc 313262381054392, Int.ofNat 86385961978223, Int.negSucc 4074466289499, Int.negSucc 10887473674686, Int.ofNat 7261681866104, Int.negSucc 2355556019969,
    Int.negSucc 7803149516, Int.ofNat 255385424283, Int.ofNat 49783934302, Int.negSucc 81593658254, Int.negSucc 28064683428, Int.ofNat 41888408616, Int.ofNat 17054743255, Int.negSucc 45381000300,
    Int.ofNat 16499121886, Int.ofNat 24982500860, Int.negSucc 31509275736, Int.ofNat 3066079220, Int.ofNat 20174783128, Int.negSucc 14504930116, Int.negSucc 4431631852, Int.ofNat 12355698304,
    Int.negSucc 3307569793, Int.negSucc 7197597492, Int.ofNat 4430257619, Int.ofNat 3531697931, Int.negSucc 3189260274, Int.negSucc 1519627509, Int.ofNat 1810770885, Int.ofNat 522502298,
    Int.negSucc 869181831, Int.negSucc 102689618, Int.ofNat 344810180, Int.negSucc 14421167, Int.negSucc 104397030, Int.ofNat 12042552, Int.ofNat 26159961, Int.ofNat 4159353,
    Int.negSucc 14078817, Int.negSucc 2482684, Int.ofNat 10273721, Int.negSucc 3772705, Int.negSucc 2785501, Int.ofNat 3299486, Int.negSucc 1060567, Int.negSucc 434976,
    Int.ofNat 637989, Int.negSucc 324832, Int.ofNat 62093, Int.ofNat 36373, Int.negSucc 42290, Int.ofNat 24613, Int.negSucc 10599, Int.ofNat 3714,
    Int.negSucc 1102, Int.ofNat 282, Int.negSucc 63, Int.ofNat 12, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 53339893861084, Int.ofNat 632269297433762, Int.negSucc 1601614946123321, Int.ofNat 1885640516845485, Int.negSucc 1077028894747988, Int.negSucc 153161445663059, Int.ofNat 860362630872332, Int.negSucc 740325266638563,
    Int.ofNat 204154376031719, Int.ofNat 212121040710510, Int.negSucc 315311949788999, Int.ofNat 226234905281837, Int.negSucc 113750675003851, Int.ofNat 46235024838082, Int.negSucc 16127125369842, Int.ofNat 3863507387737,
    Int.ofNat 108387790907, Int.negSucc 321222490439, Int.negSucc 130493137282, Int.ofNat 136445834558, Int.ofNat 21655812581, Int.negSucc 41176366561, Int.negSucc 15858747941, Int.ofNat 22621206328,
    Int.ofNat 16935180430, Int.negSucc 32541204735, Int.ofNat 3283420473, Int.ofNat 26313575302, Int.negSucc 18852254141, Int.negSucc 8057991699, Int.ofNat 18145336621, Int.negSucc 4373971638,
    Int.negSucc 10415492974, Int.ofNat 7108877475, Int.ofNat 4279807963, Int.negSucc 5141982782, Int.negSucc 1356289421, Int.ofNat 2696892700, Int.ofNat 352504490, Int.negSucc 1144059934,
    Int.negSucc 106042232, Int.ofNat 411320730, Int.ofNat 78390832, Int.negSucc 143395649, Int.negSucc 78126349, Int.ofNat 76991350, Int.ofNat 51230242, Int.negSucc 62522991,
    Int.negSucc 8619537, Int.ofNat 37867618, Int.negSucc 15095624, Int.negSucc 8339998, Int.ofNat 11118713, Int.negSucc 3990407, Int.negSucc 1117281, Int.ofNat 2006898,
    Int.negSucc 1092329, Int.ofNat 256308, Int.ofNat 76705, Int.negSucc 112401, Int.ofNat 66885, Int.negSucc 28350, Int.ofNat 9538, Int.negSucc 2644,
    Int.ofNat 610, Int.negSucc 115, Int.ofNat 17, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_bxc2_p4 : List (List Int) := [
  [
    Int.ofNat 135584377416997, Int.negSucc 430054881318629, Int.ofNat 645681566463116, Int.negSucc 501129635563628, Int.ofNat 13228064269691, Int.ofNat 354788066552315, Int.negSucc 245378350965095, Int.negSucc 210010548011904,
    Int.ofNat 597367451815691, Int.negSucc 665312131337066, Int.ofNat 482525846126612, Int.negSucc 252776164176218, Int.ofNat 100784326470724, Int.negSucc 32699175095245, Int.ofNat 9144160621924, Int.negSucc 1789638665302,
    Int.negSucc 79226777879, Int.ofNat 96513444146, Int.ofNat 85252347987, Int.negSucc 55925423660, Int.negSucc 19423772264, Int.ofNat 27935357529, Int.negSucc 6059772009, Int.ofNat 1996387509,
    Int.negSucc 6565252473, Int.negSucc 2472883142, Int.ofNat 17128595305, Int.negSucc 12882003408, Int.negSucc 8015579164, Int.ofNat 17507094423, Int.negSucc 5624991997, Int.negSucc 10431005752,
    Int.ofNat 11037433801, Int.ofNat 2575318020, Int.negSucc 9225996281, Int.ofNat 1036262686, Int.ofNat 5481721828, Int.negSucc 1513912043, Int.negSucc 2666476567, Int.ofNat 977940347,
    Int.ofNat 1154331686, Int.negSucc 467616032, Int.negSucc 482464450, Int.ofNat 194090136, Int.ofNat 213776496, Int.negSucc 92999071, Int.negSucc 96396240, Int.ofNat 63712413,
    Int.ofNat 27825605, Int.negSucc 39587840, Int.ofNat 6427674, Int.ofNat 12091565, Int.negSucc 9111150, Int.ofNat 1466712, Int.ofNat 1831470, Int.negSucc 1579823,
    Int.ofNat 573520, Int.negSucc 18729, Int.negSucc 105336, Int.ofNat 72180, Int.negSucc 29030, Int.ofNat 7709, Int.negSucc 994, Int.negSucc 258,
    Int.ofNat 228, Int.negSucc 94, Int.ofNat 28, Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 71879062079220, Int.negSucc 74137701473809, Int.ofNat 541630218417977, Int.negSucc 854204159843764, Int.ofNat 722958441460132, Int.negSucc 204400225280061, Int.negSucc 369755741642586, Int.ofNat 681023454611836,
    Int.negSucc 651845251409494, Int.ofNat 428764629334215, Int.negSucc 201606071143713, Int.ofNat 64096842132038, Int.negSucc 9465236992907, Int.negSucc 3281509100305, Int.ofNat 3051862523456, Int.negSucc 1055370967962,
    Int.negSucc 566999969, Int.ofNat 115084221850, Int.ofNat 30224143568, Int.negSucc 51839624410, Int.ofNat 3652932303, Int.ofNat 10730942559, Int.ofNat 1421094420, Int.negSucc 2599973677,
    Int.negSucc 9137337875, Int.ofNat 13521602481, Int.negSucc 2623642112, Int.negSucc 13076714314, Int.ofNat 14276823714, Int.ofNat 713120504, Int.negSucc 12013890450, Int.ofNat 8480128479,
    Int.ofNat 3266345584, Int.negSucc 9324606620, Int.ofNat 2471559375, Int.ofNat 5999362804, Int.negSucc 3577664960, Int.negSucc 2784084062, Int.ofNat 2503338021, Int.ofNat 986723525,
    Int.negSucc 1262592462, Int.negSucc 271528702, Int.ofNat 507491617, Int.ofNat 65574759, Int.negSucc 179819243, Int.negSucc 18109585, Int.ofNat 68094512, Int.negSucc 692104,
    Int.negSucc 26800619, Int.ofNat 8132922, Int.ofNat 6645569, Int.negSucc 5351762, Int.ofNat 220922, Int.ofNat 1478639, Int.negSucc 749018, Int.negSucc 59820,
    Int.ofNat 259522, Int.negSucc 145540, Int.ofNat 24284, Int.ofNat 22948, Int.negSucc 24361, Int.ofNat 14033, Int.negSucc 6048, Int.ofNat 2128,
    Int.negSucc 635, Int.ofNat 164, Int.negSucc 37, Int.ofNat 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 43481483188001, Int.ofNat 371111280984269, Int.negSucc 899222690811265, Int.ofNat 1064480474096561, Int.negSucc 638121449150609, Int.negSucc 32309385802987, Int.ofNat 440365849947021, Int.negSucc 408012253520757,
    Int.ofNat 139040123867844, Int.ofNat 83802076784421, Int.negSucc 149307626446772, Int.ofNat 112157660640853, Int.negSucc 58044193817409, Int.ofNat 24132556983103, Int.negSucc 8513965879802, Int.ofNat 2036923459179,
    Int.ofNat 50191278789, Int.negSucc 152338028704, Int.negSucc 78471062150, Int.ofNat 69546552935, Int.ofNat 21415068888, Int.negSucc 34975706826, Int.ofNat 3530906734, Int.ofNat 7661223670,
    Int.negSucc 26890966, Int.negSucc 1221623256, Int.negSucc 7703344251, Int.ofNat 10105072888, Int.ofNat 2645352355, Int.negSucc 12856466441, Int.ofNat 6920024468, Int.ofNat 5860472705,
    Int.negSucc 10372141628, Int.ofNat 1563067286, Int.ofNat 7860295042, Int.negSucc 4200504638, Int.negSucc 4060252741, Int.ofNat 3377407413, Int.ofNat 1581050278, Int.negSucc 1792926615,
    Int.negSucc 521693265, Int.ofNat 730881397, Int.ofNat 191761462, Int.negSucc 268498358, Int.negSucc 88898903, Int.ofNat 116137292, Int.ofNat 31198002, Int.negSucc 58769478,
    Int.ofNat 2349912, Int.ofNat 24025514, Int.negSucc 10900073, Int.negSucc 4134678, Int.ofNat 6216254, Int.negSucc 2152980, Int.negSucc 721454, Int.ofNat 1153991,
    Int.negSucc 593680, Int.ofNat 115686, Int.ofNat 62493, Int.negSucc 72860, Int.ofNat 41547, Int.negSucc 17329, Int.ofNat 5801, Int.negSucc 1614,
    Int.ofNat 377, Int.negSucc 73, Int.ofNat 11, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 89989596916887, Int.negSucc 264700130897576, Int.ofNat 383406020342678, Int.negSucc 318169811980912, Int.ofNat 72609718445729, Int.ofNat 119518919443515, Int.negSucc 75419827139336, Int.negSucc 140983214559722,
    Int.ofNat 323179120987929, Int.negSucc 346835279199113, Int.ofNat 248068944404744, Int.negSucc 129215485527535, Int.ofNat 51563424026830, Int.negSucc 16862266180640, Int.ofNat 4752497236183, Int.negSucc 916228231166,
    Int.negSucc 52926712562, Int.ofNat 52922193418, Int.ofNat 39561747383, Int.negSucc 19625759527, Int.negSucc 18467176061, Int.ofNat 14637172353, Int.ofNat 4647144366, Int.negSucc 10618433114,
    Int.ofNat 5583139561, Int.negSucc 550932717, Int.negSucc 414957932, Int.ofNat 4121482421, Int.negSucc 7503229131, Int.ofNat 2075858882, Int.ofNat 5810073719, Int.negSucc 7594512807,
    Int.ofNat 1042679164, Int.ofNat 7479797858, Int.negSucc 5104274788, Int.negSucc 4439935693, Int.ofNat 4952382151, Int.ofNat 1821037758, Int.negSucc 3090354718, Int.negSucc 536602423,
    Int.ofNat 1500845448, Int.ofNat 107068582, Int.negSucc 644590131, Int.ofNat 12519623, Int.ofNat 268574103, Int.negSucc 50363544, Int.negSucc 99789342, Int.ofNat 49373706,
    Int.ofNat 21611020, Int.negSucc 26997471, Int.ofNat 4314850, Int.ofNat 7046568, Int.negSucc 5084998, Int.ofNat 693527, Int.ofNat 1056648, Int.negSucc 842732,
    Int.ofNat 275440, Int.ofNat 13839, Int.negSucc 67065, Int.ofNat 41813, Int.negSucc 16063, Int.ofNat 4075, Int.negSucc 458, Int.negSucc 169,
    Int.ofNat 131, Int.negSucc 52, Int.ofNat 15, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 41184695337834, Int.negSucc 36683414196919, Int.ofNat 285997337716614, Int.negSucc 437158528761934, Int.ofNat 340141671282993, Int.negSucc 45755368728370, Int.negSucc 253262920061425, Int.ofNat 392127213391175,
    Int.negSucc 348507058372234, Int.ofNat 214937523028759, Int.negSucc 93186718577490, Int.ofNat 25443104500709, Int.negSucc 1381765895069, Int.negSucc 2862826669475, Int.ofNat 1897768504984, Int.negSucc 630707096476,
    Int.ofNat 17722859624, Int.ofNat 59129645857, Int.ofNat 13316050720, Int.negSucc 24114248475, Int.negSucc 3344687216, Int.ofNat 12914713313, Int.negSucc 4614045129, Int.negSucc 1119155274,
    Int.ofNat 2144721349, Int.negSucc 2305480677, Int.ofNat 3369607498, Int.negSucc 3874038134, Int.negSucc 1433331122, Int.ofNat 6508755622, Int.negSucc 4097681895, Int.negSucc 2002053790,
    Int.ofNat 6111400891, Int.negSucc 3080090038, Int.negSucc 4298123575, Int.ofNat 4522002059, Int.ofNat 1806183742, Int.negSucc 3335662394, Int.negSucc 377608185, Int.ofNat 1744638397,
    Int.negSucc 81683241, Int.negSucc 734267623, Int.ofNat 138086084, Int.ofNat 264687545, Int.negSucc 103142805, Int.negSucc 72722398, Int.ofNat 55821335, Int.ofNat 6431806,
    Int.negSucc 18868463, Int.ofNat 4508735, Int.ofNat 3333616, Int.negSucc 2007198, Int.negSucc 391710, Int.ofNat 751281, Int.negSucc 162696, Int.negSucc 204311,
    Int.ofNat 202160, Int.negSucc 81939, Int.ofNat 1809, Int.ofNat 21223, Int.negSucc 17421, Int.ofNat 9150, Int.negSucc 3736, Int.ofNat 1265,
    Int.negSucc 366, Int.ofNat 92, Int.negSucc 20, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 33941181694759, Int.ofNat 214969629413273, Int.negSucc 483627510575100, Int.ofNat 554125196226169, Int.negSucc 314079888724749, Int.negSucc 41882744823271, Int.ofNat 244015829125491, Int.negSucc 207963840181718,
    Int.ofNat 53710832558747, Int.ofNat 64817342613936, Int.negSucc 93045318758100, Int.ofNat 66295392145743, Int.negSucc 33208318900276, Int.ofNat 13389153752122, Int.negSucc 4599067733477, Int.ofNat 1087819619419,
    Int.ofNat 21590324337, Int.negSucc 82682431000, Int.negSucc 33915526694, Int.ofNat 31584917113, Int.ofNat 11920431483, Int.negSucc 15157032750, Int.negSucc 2843190793, Int.ofNat 9343786290,
    Int.negSucc 3810771345, Int.negSucc 2093671983, Int.ofNat 1638382962, Int.negSucc 1170036620, Int.ofNat 3157125039, Int.negSucc 1561893328, Int.negSucc 2398103638, Int.ofNat 4471920583,
    Int.negSucc 1732669300, Int.negSucc 4211082647, Int.ofNat 4067806284, Int.ofNat 2281859260, Int.negSucc 3639782765, Int.negSucc 744851185, Int.ofNat 2197008228, Int.ofNat 77428026,
    Int.negSucc 1055150818, Int.ofNat 99667481, Int.ofNat 438550865, Int.negSucc 111582155, Int.negSucc 153296793, Int.ofNat 75237247, Int.ofNat 38737849, Int.negSucc 36645440,
    Int.negSucc 4074586, Int.ofNat 14823186, Int.negSucc 3905642, Int.negSucc 4050032, Int.ofNat 3692802, Int.negSucc 757167, Int.negSucc 772126, Int.ofNat 780183,
    Int.negSucc 337544, Int.ofNat 40102, Int.ofNat 52485, Int.negSucc 48198, Int.ofNat 25450, Int.negSucc 10119, Int.ofNat 3260, Int.negSucc 874,
    Int.ofNat 196, Int.negSucc 36, Int.ofNat 5, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 57547089604506, Int.negSucc 147032394122967, Int.ofNat 184293190740450, Int.negSucc 137434590208215, Int.ofNat 21234139389334, Int.ofNat 51643746414961, Int.negSucc 6310657317849, Int.negSucc 111187439197103,
    Int.ofNat 195978377276914, Int.negSucc 194275336634991, Int.ofNat 133110603296067, Int.negSucc 67187108715359, Int.ofNat 26013253306088, Int.negSucc 8205266738776, Int.ofNat 2212872177329, Int.negSucc 402810089144,
    Int.negSucc 28369520246, Int.ofNat 22125487708, Int.ofNat 19575901881, Int.negSucc 10337830696, Int.negSucc 5234427978, Int.ofNat 3137038558, Int.ofNat 3364283123, Int.negSucc 3704654110,
    Int.negSucc 1283050019, Int.ofNat 3781808297, Int.negSucc 1803755055, Int.ofNat 341228402, Int.ofNat 1212730164, Int.negSucc 2408494321, Int.ofNat 1513149905, Int.ofNat 206363032,
    Int.negSucc 2601689551, Int.ofNat 2499748774, Int.ofNat 1725596896, Int.negSucc 3147912543, Int.negSucc 513534084, Int.ofNat 2308043045, Int.negSucc 146492879, Int.negSucc 1259034013,
    Int.ofNat 321699852, Int.ofNat 542900207, Int.negSucc 275054345, Int.negSucc 164835185, Int.ofNat 161319409, Int.ofNat 14424106, Int.negSucc 64967929, Int.ofNat 17393073,
    Int.ofNat 16226985, Int.negSucc 12287751, Int.negSucc 287813, Int.ofNat 4285769, Int.negSucc 2154680, Int.negSucc 121647, Int.ofNat 715872, Int.negSucc 424324,
    Int.ofNat 97880, Int.ofNat 32080, Int.negSucc 41322, Int.ofNat 21083, Int.negSucc 6725, Int.ofNat 1131, Int.ofNat 177, Int.negSucc 227,
    Int.ofNat 107, Int.negSucc 36, Int.ofNat 10, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 20704407229671, Int.negSucc 31832886018238, Int.ofNat 180731526598580, Int.negSucc 260102220913555, Int.ofNat 185083426976366, Int.negSucc 1854071730771, Int.negSucc 165683554096892, Int.ofNat 227349568177806,
    Int.negSucc 185532812066094, Int.ofNat 103377126282556, Int.negSucc 37800295605630, Int.ofNat 6007344455895, Int.ofNat 2725012875473, Int.negSucc 2779151346691, Int.ofNat 1392067979134, Int.negSucc 418569896835,
    Int.ofNat 9069995832, Int.ofNat 38113039202, Int.ofNat 6814549286, Int.negSucc 13465468096, Int.negSucc 2129629804, Int.ofNat 5399465313, Int.ofNat 347953467, Int.negSucc 3312864880,
    Int.ofNat 2168969273, Int.ofNat 599131492, Int.negSucc 1152679217, Int.ofNat 796641390, Int.negSucc 1268295758, Int.ofNat 435792400, Int.ofNat 1031535472, Int.negSucc 1818902376,
    Int.ofNat 964941233, Int.ofNat 1735040664, Int.negSucc 2143728352, Int.negSucc 835270056, Int.ofNat 1956064485, Int.ofNat 90258560, Int.negSucc 1210594373, Int.ofNat 229450904,
    Int.ofNat 552011720, Int.negSucc 250241758, Int.negSucc 164448459, Int.ofNat 147115593, Int.ofNat 12943945, Int.negSucc 51550824, Int.ofNat 11424502, Int.ofNat 10729895,
    Int.negSucc 5028206, Int.negSucc 2325773, Int.ofNat 2126134, Int.ofNat 400790, Int.negSucc 1169341, Int.ofNat 534274, Int.ofNat 102627, Int.negSucc 267466,
    Int.ofNat 165822, Int.negSucc 45698, Int.negSucc 10747, Int.ofNat 20263, Int.negSucc 13602, Int.ofNat 6479, Int.negSucc 2477, Int.ofNat 797,
    Int.negSucc 221, Int.ofNat 53, Int.negSucc 11, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHA_bxc2_p5 : List (List Int) := [
  [
    Int.negSucc 24267615604219, Int.ofNat 121532252945813, Int.negSucc 250617340883853, Int.ofNat 272303976487347, Int.negSucc 136893378534570, Int.negSucc 45374411337715, Int.ofNat 134424348595052, Int.negSucc 96815487030784,
    Int.ofNat 6128596847210, Int.ofNat 54646876015090, Int.negSucc 62123912272058, Int.ofNat 41006075919570, Int.negSucc 19508536324423, Int.ofNat 7487065477004, Int.negSucc 2464701781036, Int.ofNat 573388971280,
    Int.ofNat 5832459794, Int.negSucc 41597483353, Int.negSucc 16691536461, Int.ofNat 16873983798, Int.ofNat 3764422661, Int.negSucc 6099154639, Int.negSucc 1056505743, Int.ofNat 3457160179,
    Int.ofNat 81272567, Int.negSucc 2558913115, Int.ofNat 1063336905, Int.ofNat 424008492, Int.negSucc 836398099, Int.ofNat 687906249, Int.negSucc 300911076, Int.ofNat 153808678,
    Int.ofNat 870169987, Int.negSucc 1327042121, Int.negSucc 610718954, Int.ofNat 1658753335, Int.ofNat 94446301, Int.negSucc 1279818606, Int.ofNat 248105128, Int.ofNat 704271092,
    Int.negSucc 319999378, Int.negSucc 262185386, Int.ofNat 219627783, Int.ofNat 48263445, Int.negSucc 99331148, Int.ofNat 8194243, Int.ofNat 34469692, Int.negSucc 12139313,
    Int.negSucc 10102019, Int.ofNat 8885245, Int.ofNat 96714, Int.negSucc 3662325, Int.ofNat 2183631, Int.negSucc 111255, Int.negSucc 648999, Int.ofNat 494492,
    Int.negSucc 175943, Int.ofNat 1517, Int.ofNat 40740, Int.negSucc 30821, Int.ofNat 14980, Int.negSucc 5611, Int.ofNat 1711, Int.negSucc 432,
    Int.ofNat 89, Int.negSucc 14, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 33013098751020, Int.negSucc 70363893661235, Int.ofNat 64333407691234, Int.negSucc 24665610827649, Int.negSucc 27386788742611, Int.ofNat 39893010134189, Int.ofNat 8067873273273, Int.negSucc 79758516493241,
    Int.ofNat 120838425361886, Int.negSucc 111442552262150, Int.ofNat 72674210438965, Int.negSucc 35069711949831, Int.ofNat 12832907374316, Int.negSucc 3711601405637, Int.ofNat 892485236883, Int.negSucc 148626528350,
    Int.negSucc 7686974386, Int.ofNat 6114639967, Int.ofNat 6425386852, Int.negSucc 3158853931, Int.negSucc 1472532263, Int.ofNat 1579145590, Int.ofNat 132615392, Int.negSucc 482346727,
    Int.negSucc 655622504, Int.ofNat 551698615, Int.ofNat 289280763, Int.negSucc 672226660, Int.ofNat 582259359, Int.ofNat 140225172, Int.negSucc 523000116, Int.ofNat 447536917,
    Int.negSucc 259827325, Int.negSucc 537091316, Int.ofNat 863271474, Int.ofNat 206315737, Int.negSucc 916580282, Int.ofNat 173255860, Int.ofNat 586418434, Int.negSucc 325658031,
    Int.negSucc 210205763, Int.ofNat 246771517, Int.ofNat 5468456, Int.negSucc 108369522, Int.ofNat 37096815, Int.ofNat 27938621, Int.negSucc 23191735, Int.negSucc 2083125,
    Int.ofNat 9314861, Int.negSucc 3087008, Int.negSucc 2009675, Int.ofNat 2168740, Int.negSucc 547709, Int.negSucc 365396, Int.ofNat 393365, Int.negSucc 153907,
    Int.ofNat 2014, Int.ofNat 33872, Int.negSucc 22550, Int.ofNat 8177, Int.negSucc 1327, Int.negSucc 461, Int.ofNat 485, Int.negSucc 241,
    Int.ofNat 88, Int.negSucc 26, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 9068145334916, Int.negSucc 25755832738543, Int.ofNat 112836329957078, Int.negSucc 153926021258893, Int.ofNat 101879391937278, Int.ofNat 8470519448496, Int.negSucc 100628578389555, Int.ofNat 126325578041756,
    Int.negSucc 94808646210845, Int.ofNat 46565695847736, Int.negSucc 12554726704415, Int.negSucc 1294095473494, Int.ofNat 3428133246845, Int.negSucc 2176301491426, Int.ofNat 946835033380, Int.negSucc 265532442792,
    Int.ofNat 5067007708, Int.ofNat 22009195326, Int.ofNat 5397684675, Int.negSucc 8405374518, Int.negSucc 958619942, Int.ofNat 2857648205, Int.ofNat 9880562, Int.negSucc 1369099036,
    Int.ofNat 217205010, Int.ofNat 899987445, Int.negSucc 430913805, Int.negSucc 216323384, Int.ofNat 374133213, Int.negSucc 174404041, Int.negSucc 27504562, Int.negSucc 30241706,
    Int.negSucc 283278381, Int.ofNat 486015132, Int.ofNat 261442114, Int.negSucc 728369294, Int.ofNat 18214003, Int.ofNat 588563485, Int.negSucc 228812660, Int.negSucc 271056810,
    Int.ofNat 217418569, Int.ofNat 51586742, Int.negSucc 106905251, Int.ofNat 12071773, Int.ofNat 33893958, Int.negSucc 11123632, Int.negSucc 9992964, Int.ofNat 6302459,
    Int.ofNat 2691089, Int.negSucc 3943312, Int.ofNat 709867, Int.ofNat 1306983, Int.negSucc 1113567, Int.ofNat 251976, Int.ofNat 218306, Int.negSucc 244474,
    Int.ofNat 117918, Int.negSucc 21393, Int.negSucc 14251, Int.ofNat 16365, Int.negSucc 9721, Int.ofNat 4311, Int.negSucc 1564, Int.ofNat 482,
    Int.negSucc 128, Int.ofNat 30, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 15636632033341, Int.ofNat 65360279674197, Int.negSucc 122679150566430, Int.ofNat 123516139629183, Int.negSucc 48873308778674, Int.negSucc 40214225159111, Int.ofNat 73875517521301, Int.negSucc 42258978572274,
    Int.negSucc 10433940985827, Int.ofNat 40655196783790, Int.negSucc 39906851216803, Int.ofNat 24716639019876, Int.negSucc 11184433184817, Int.ofNat 4068053017758, Int.negSucc 1276081590390, Int.ofNat 293813282594,
    Int.negSucc 1604972399, Int.negSucc 20342185156, Int.negSucc 6801897235, Int.ofNat 7895167290, Int.ofNat 1331557924, Int.negSucc 3128763914, Int.ofNat 61067461, Int.ofNat 1324485279,
    Int.negSucc 110001711, Int.negSucc 648800494, Int.ofNat 128398605, Int.ofNat 405815186, Int.negSucc 264865259, Int.negSucc 257368484, Int.ofNat 289935921, Int.ofNat 7488027,
    Int.negSucc 35180936, Int.ofNat 142879329, Int.negSucc 318111715, Int.negSucc 992015, Int.ofNat 416077740, Int.negSucc 215297679, Int.negSucc 236242998, Int.ofNat 249542802,
    Int.ofNat 41961446, Int.negSucc 147681790, Int.ofNat 29162689, Int.ofNat 57537699, Int.negSucc 29120213, Int.negSucc 16841769, Int.ofNat 18221797, Int.ofNat 1062677,
    Int.negSucc 8745531, Int.ofNat 3868478, Int.ofNat 1570202, Int.negSucc 2509803, Int.ofNat 1031855, Int.ofNat 182018, Int.negSucc 465633, Int.ofNat 282480,
    Int.negSucc 79033, Int.negSucc 13034, Int.ofNat 28162, Int.negSucc 18316, Int.ofNat 8224, Int.negSucc 2889, Int.ofNat 824, Int.negSucc 191,
    Int.ofNat 34, Int.negSucc 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 18216312951452, Int.negSucc 31813365289923, Int.ofNat 14934095362835, Int.ofNat 12679676012364, Int.negSucc 32968230875357, Int.ofNat 24206612955188, Int.ofNat 13488691292197, Int.negSucc 54546218242413,
    Int.ofNat 72337185302572, Int.negSucc 61996982966807, Int.ofNat 38273154367071, Int.negSucc 17517644842953, Int.ofNat 5980678873004, Int.negSucc 1537480915501, Int.ofNat 302616644886, Int.negSucc 38366808674,
    Int.negSucc 2038292442, Int.ofNat 493349919, Int.ofNat 1175465685, Int.negSucc 299056781, Int.negSucc 213829647, Int.ofNat 274996355, Int.ofNat 35282176, Int.negSucc 131151203,
    Int.negSucc 20135887, Int.ofNat 42325863, Int.negSucc 7520096, Int.ofNat 393061, Int.negSucc 81214449, Int.ofNat 81995220, Int.ofNat 41691960, Int.negSucc 100946337,
    Int.ofNat 142824486, Int.negSucc 110510244, Int.negSucc 129762415, Int.ofNat 278044676, Int.negSucc 67893125, Int.negSucc 197194150, Int.ofNat 163500973, Int.ofNat 38051255,
    Int.negSucc 109275316, Int.ofNat 29524764, Int.ofNat 37899203, Int.negSucc 26717760, Int.negSucc 6526161, Int.ofNat 13316096, Int.negSucc 1936515, Int.negSucc 4989344,
    Int.ofNat 3054529, Int.ofNat 588256, Int.negSucc 1565908, Int.ofNat 696139, Int.ofNat 133300, Int.negSucc 320064, Int.ofNat 170459, Int.negSucc 23036,
    Int.negSucc 29066, Int.ofNat 25077, Int.negSucc 10347, Int.ofNat 1725, Int.ofNat 870, Int.negSucc 923, Int.ofNat 493, Int.negSucc 196,
    Int.ofNat 64, Int.negSucc 17, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2757555010976, Int.negSucc 20502536333498, Int.ofNat 70777607755338, Int.negSucc 91054528052037, Int.ofNat 55612450157112, Int.ofNat 10486849504916, Int.negSucc 60409174211998, Int.ofNat 68954489744921,
    Int.negSucc 46356269801455, Int.ofNat 18305240712376, Int.negSucc 1314868827113, Int.negSucc 3740891141428, Int.ofNat 3118392099202, Int.negSucc 1596276556420, Int.ofNat 629486913118, Int.negSucc 167865545714,
    Int.ofNat 3074607951, Int.ofNat 13076434292, Int.ofNat 3415187668, Int.negSucc 4899944320, Int.negSucc 676562126, Int.ofNat 1828056492, Int.negSucc 18175639, Int.negSucc 812979438,
    Int.ofNat 192316852, Int.ofNat 314759984, Int.negSucc 116918521, Int.negSucc 173102476, Int.ofNat 74643366, Int.ofNat 197307911, Int.negSucc 159439998, Int.negSucc 53469999,
    Int.ofNat 67280356, Int.negSucc 51146600, Int.ofNat 135735462, Int.negSucc 50746069, Int.negSucc 163834723, Int.ofNat 147513907, Int.ofNat 59260778, Int.negSucc 120750613,
    Int.ofNat 8241261, Int.ofNat 58965067, Int.negSucc 18595722, Int.negSucc 23819037, Int.ofNat 14635836, Int.ofNat 7869468, Int.negSucc 10146138, Int.ofNat 315377,
    Int.ofNat 4756224, Int.negSucc 2747516, Int.negSucc 438510, Int.ofNat 1413153, Int.negSucc 785982, Int.ofNat 43557, Int.ofNat 232998, Int.negSucc 187319,
    Int.ofNat 74285, Int.negSucc 6475, Int.negSucc 13588, Int.ofNat 12103, Int.negSucc 6558, Int.ofNat 2741, Int.negSucc 949, Int.ofNat 280,
    Int.negSucc 72, Int.ofNat 16, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 10329593746236, Int.ofNat 35526604373062, Int.negSucc 58922008068043, Int.ofNat 54352858510686, Int.negSucc 16045356362454, Int.negSucc 24172779271061, Int.ofNat 33860057674048, Int.negSucc 12463951792620,
    Int.negSucc 15232521043541, Int.ofNat 28088183432332, Int.negSucc 24331215263620, Int.ofNat 14167996985799, Int.negSucc 6114617435643, Int.ofNat 2119081312833, Int.negSucc 633871022199, Int.ofNat 141619694062,
    Int.negSucc 1283922056, Int.negSucc 9346398622, Int.negSucc 2960027679, Int.ofNat 3586932124, Int.ofNat 509418285, Int.negSucc 1362620853, Int.negSucc 5220436, Int.ofNat 615913660,
    Int.negSucc 104362506, Int.negSucc 306285135, Int.ofNat 147947684, Int.ofNat 73273590, Int.negSucc 8879570, Int.negSucc 96215075, Int.ofNat 2230337, Int.ofNat 129143691,
    Int.negSucc 100555781, Int.ofNat 2519394, Int.ofNat 45035120, Int.negSucc 74862295, Int.ofNat 67764127, Int.ofNat 20850934, Int.negSucc 83332017, Int.ofNat 29444701,
    Int.ofNat 43983113, Int.negSucc 33955633, Int.negSucc 14549572, Int.ofNat 23552887, Int.ofNat 446982, Int.negSucc 13160900, Int.ofNat 5328824, Int.ofNat 4285114,
    Int.negSucc 4938745, Int.ofNat 883085, Int.ofNat 1610766, Int.negSucc 1424430, Int.ofNat 370723, Int.ofNat 235108, Int.negSucc 290061, Int.ofNat 143993,
    Int.negSucc 28217, Int.negSucc 14754, Int.ofNat 17440, Int.negSucc 9943, Int.ofNat 4091, Int.negSucc 1320, Int.ofNat 338, Int.negSucc 65,
    Int.ofNat 7, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 8881555460085, Int.negSucc 10568608653657, Int.negSucc 7161729562479, Int.ofNat 24415462442199, Int.negSucc 27789917441366, Int.ofNat 11668812071585, Int.ofNat 15285734444036, Int.negSucc 36466346498996,
    Int.ofNat 41202127056261, Int.negSucc 31753744381495, Int.ofNat 17898693246991, Int.negSucc 7425474134129, Int.ofNat 2191068225311, Int.negSucc 406615329169, Int.ofNat 18249546411, Int.ofNat 13093086792,
    Int.negSucc 452305440, Int.negSucc 2111858987, Int.negSucc 484359111, Int.ofNat 776450817, Int.ofNat 203409415, Int.negSucc 277964018, Int.negSucc 75321197, Int.ofNat 163060125,
    Int.negSucc 62722879, Int.negSucc 8370876, Int.negSucc 6045646, Int.ofNat 38525943, Int.ofNat 9108713, Int.negSucc 90129709, Int.ofNat 75861681, Int.negSucc 4333451,
    Int.negSucc 19565479, Int.ofNat 29092532, Int.negSucc 59445036, Int.ofNat 37536899, Int.ofNat 38007240, Int.negSucc 57743981, Int.ofNat 2514080, Int.ofNat 33335876,
    Int.negSucc 11827628, Int.negSucc 14334339, Int.ofNat 9685785, Int.ofNat 5468393, Int.negSucc 7454245, Int.ofNat 23365, Int.ofNat 4088066, Int.negSucc 2273915,
    Int.negSucc 635251, Int.ofNat 1436088, Int.negSucc 672481, Int.negSucc 112955, Int.ofNat 324028, Int.negSucc 186983, Int.ofNat 28467, Int.ofNat 35287,
    Int.negSucc 33085, Int.ofNat 14615, Int.negSucc 2507, Int.negSucc 1539, Int.ofNat 1698, Int.negSucc 969, Int.ofNat 414, Int.negSucc 145,
    Int.ofNat 43, Int.negSucc 11, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_bxc2_p6 : List (List Int) := [
  [
    Int.ofNat 616665961988, Int.negSucc 15547931300876, Int.ofNat 42553004348787, Int.negSucc 51775518238327, Int.ofNat 30275565593586, Int.ofNat 6001196386335, Int.negSucc 30827259311938, Int.ofNat 32351985416192,
    Int.negSucc 18600485289700, Int.ofNat 4252229716505, Int.ofNat 2866981377874, Int.negSucc 3725126802560, Int.ofNat 2310686756799, Int.negSucc 1047715150466, Int.ofNat 385031508567, Int.negSucc 97119327689,
    Int.ofNat 798610913, Int.ofNat 7132169075, Int.ofNat 2343203869, Int.negSucc 2762260611, Int.negSucc 512587971, Int.ofNat 1023071762, Int.ofNat 88569369, Int.negSucc 489577386,
    Int.ofNat 73915526, Int.ofNat 231138515, Int.negSucc 98093714, Int.negSucc 69242210, Int.ofNat 5924393, Int.ofNat 95195936, Int.negSucc 28555223, Int.negSucc 84165397,
    Int.ofNat 57188784, Int.ofNat 14066188, Int.negSucc 2885816, Int.negSucc 3725377, Int.negSucc 33617262, Int.ofNat 21872419, Int.ofNat 27349931, Int.negSucc 23302534,
    Int.negSucc 15984205, Int.ofNat 18664970, Int.ofNat 7723481, Int.negSucc 15117642, Int.ofNat 322065, Int.ofNat 9317367, Int.negSucc 4829184, Int.negSucc 2383431,
    Int.ofNat 3817211, Int.negSucc 1267375, Int.negSucc 823088, Int.ofNat 1066835, Int.negSucc 437566, Int.negSucc 58243, Int.ofNat 185336, Int.negSucc 121231,
    Int.ofNat 39946, Int.ofNat 993, Int.negSucc 10420, Int.ofNat 7849, Int.negSucc 3935, Int.ofNat 1555, Int.negSucc 513, Int.ofNat 145,
    Int.negSucc 35, Int.ofNat 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 5781859292169, Int.ofNat 16352140192581, Int.negSucc 22811493902209, Int.ofNat 18053603776977, Int.negSucc 1951098237972, Int.negSucc 11742613841147, Int.ofNat 11341580830228, Int.ofNat 700006263497,
    Int.negSucc 12663876052514, Int.ofNat 16372918093963, Int.negSucc 12666730004493, Int.ofNat 6903543828045, Int.negSucc 2818911628053, Int.ofNat 919636302815, Int.negSucc 257577238467, Int.ofNat 54601220352,
    Int.negSucc 599720846, Int.negSucc 3281356923, Int.negSucc 1088961239, Int.ofNat 1267765674, Int.ofNat 164275482, Int.negSucc 472186097, Int.ofNat 21469983, Int.ofNat 187662877,
    Int.negSucc 6218678, Int.negSucc 131123381, Int.ofNat 57575930, Int.ofNat 26294123, Int.negSucc 19929398, Int.negSucc 1526810, Int.negSucc 18908443, Int.ofNat 39842981,
    Int.negSucc 12240363, Int.negSucc 21597237, Int.ofNat 17128551, Int.negSucc 4604763, Int.ofNat 3599455, Int.ofNat 3347272, Int.negSucc 9349914, Int.ofNat 251542,
    Int.ofNat 7290763, Int.negSucc 111243, Int.negSucc 6949208, Int.ofNat 2193845, Int.ofNat 4990825, Int.negSucc 4421705, Int.negSucc 707677, Int.ofNat 3136766,
    Int.negSucc 1709016, Int.negSucc 378492, Int.ofNat 1038043, Int.negSucc 588249, Int.ofNat 35604, Int.ofNat 177984, Int.negSucc 143768, Int.ofNat 55674,
    Int.negSucc 3436, Int.negSucc 10932, Int.ofNat 8880, Int.negSucc 4361, Int.ofNat 1581, Int.negSucc 436, Int.ofNat 85, Int.negSucc 6,
    Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3409574432654, Int.negSucc 1282897256695, Int.negSucc 11003862663587, Int.ofNat 20220655002870, Int.negSucc 18437763923876, Int.ofNat 5807866791432, Int.ofNat 9764974594275, Int.negSucc 19319475706162,
    Int.ofNat 19555915355826, Int.negSucc 13661657599923, Int.ofNat 6926817121928, Int.negSucc 2480941873316, Int.ofNat 530339062814, Int.ofNat 10612332098, Int.negSucc 59912245923, Int.ofNat 21417566172,
    Int.ofNat 422359044, Int.negSucc 2004864564, Int.negSucc 893052274, Int.ofNat 826193221, Int.ofNat 279667418, Int.negSucc 313627374, Int.negSucc 104461960, Int.ofNat 182153931,
    Int.negSucc 17690287, Int.negSucc 72063860, Int.ofNat 18528402, Int.ofNat 32564549, Int.ofNat 5104218, Int.negSucc 51820050, Int.ofNat 23969307, Int.ofNat 26247711,
    Int.negSucc 18410234, Int.negSucc 7716987, Int.negSucc 3895078, Int.ofNat 13657601, Int.ofNat 4990024, Int.negSucc 11592402, Int.negSucc 3274721, Int.ofNat 5943141,
    Int.ofNat 5566744, Int.negSucc 6533593, Int.negSucc 3648876, Int.ofNat 7405018, Int.negSucc 1416403, Int.negSucc 3944996, Int.ofNat 3263465, Int.negSucc 34164,
    Int.negSucc 1526300, Int.ofNat 1033257, Int.negSucc 83929, Int.negSucc 331880, Int.ofNat 262611, Int.negSucc 77299, Int.negSucc 25708, Int.ofNat 41258,
    Int.negSucc 23346, Int.ofNat 6732, Int.ofNat 604, Int.negSucc 1992, Int.ofNat 1393, Int.negSucc 673, Int.ofNat 260, Int.negSucc 85,
    Int.ofNat 24, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 969653947166, Int.negSucc 8396034795027, Int.ofNat 20445631039876, Int.negSucc 24238504792272, Int.ofNat 14224085766813, Int.ofNat 1971708930412, Int.negSucc 12517949347527, Int.ofNat 12591782027493,
    Int.negSucc 6318235414269, Int.ofNat 332333945962, Int.ofNat 2210002227709, Int.negSucc 2087207729208, Int.ofNat 1185087589343, Int.negSucc 514223901074, Int.ofNat 183237976814, Int.negSucc 44493142854,
    Int.negSucc 91217882, Int.ofNat 3101609107, Int.ofNat 1275091110, Int.negSucc 1242919081, Int.negSucc 312937831, Int.ofNat 474822823, Int.ofNat 68962375, Int.negSucc 224212584,
    Int.ofNat 4695550, Int.ofNat 122764609, Int.negSucc 37596165, Int.negSucc 42494891, Int.ofNat 9170858, Int.ofNat 37229050, Int.negSucc 8274432, Int.negSucc 35497893,
    Int.ofNat 14928695, Int.ofNat 16729056, Int.negSucc 1026884, Int.negSucc 12373847, Int.negSucc 5317752, Int.ofNat 11210852, Int.ofNat 2537855, Int.negSucc 4404875,
    Int.negSucc 3664606, Int.ofNat 1376688, Int.ofNat 5843419, Int.negSucc 3928358, Int.negSucc 3185605, Int.ofNat 4885705, Int.negSucc 987148, Int.negSucc 2184638,
    Int.ofNat 1960408, Int.negSucc 293240, Int.negSucc 650144, Int.ofNat 578286, Int.negSucc 175817, Int.negSucc 70370, Int.ofNat 108935, Int.negSucc 61483,
    Int.ofNat 16919, Int.ofNat 2691, Int.negSucc 6069, Int.ofNat 4099, Int.negSucc 1942, Int.ofNat 736, Int.negSucc 234, Int.ofNat 63,
    Int.negSucc 15, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2465111622161, Int.ofNat 6235045236001, Int.negSucc 7602299103906, Int.ofNat 5096985731647, Int.ofNat 703255403260, Int.negSucc 4778682529032, Int.ofNat 3462823497354, Int.ofNat 1663812569182,
    Int.negSucc 6066207591962, Int.ofNat 6992700811826, Int.negSucc 5143550804981, Int.ofNat 2709056980538, Int.negSucc 1070610308173, Int.ofNat 335021949456, Int.negSucc 89059905160, Int.ofNat 18126622569,
    Int.negSucc 326799595, Int.negSucc 981516306, Int.negSucc 306002465, Int.ofNat 364907769, Int.ofNat 38218234, Int.negSucc 137696077, Int.ofNat 19277437, Int.ofNat 43227446,
    Int.ofNat 2395759, Int.negSucc 35847556, Int.ofNat 13933036, Int.ofNat 8027486, Int.negSucc 6629732, Int.ofNat 2347493, Int.negSucc 6702108, Int.ofNat 8734508,
    Int.negSucc 1358099, Int.negSucc 3482755, Int.ofNat 1025315, Int.negSucc 1522680, Int.ofNat 4808983, Int.negSucc 2762320, Int.negSucc 1810750, Int.ofNat 2899484,
    Int.negSucc 2180796, Int.ofNat 1732454, Int.ofNat 4725, Int.negSucc 2456161, Int.ofNat 2636160, Int.negSucc 366453, Int.negSucc 1552270, Int.ofNat 1471512,
    Int.negSucc 301633, Int.negSucc 490957, Int.ofNat 509538, Int.negSucc 188425, Int.negSucc 46255, Int.ofNat 99549, Int.negSucc 61357, Int.ofNat 18159,
    Int.ofNat 2281, Int.negSucc 6034, Int.ofNat 4001, Int.negSucc 1767, Int.ofNat 581, Int.negSucc 139, Int.ofNat 19, Int.ofNat 2,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1217285035858, Int.ofNat 107894399521, Int.negSucc 5663884790129, Int.ofNat 9656153743427, Int.negSucc 8637409502017, Int.ofNat 2971855988739, Int.ofNat 3706709329575, Int.negSucc 7635653298137,
    Int.ofNat 7649665350551, Int.negSucc 5234849778574, Int.ofNat 2574299556681, Int.negSucc 870067473426, Int.ofNat 150394233381, Int.ofNat 31476679008, Int.negSucc 33791376721, Int.ofNat 10480253236,
    Int.ofNat 481511874, Int.negSucc 916166891, Int.negSucc 541348989, Int.ofNat 404752386, Int.ofNat 172379598, Int.negSucc 163579155, Int.negSucc 63319422, Int.ofNat 93901353,
    Int.ofNat 3442300, Int.negSucc 45826247, Int.ofNat 8019769, Int.ofNat 21010355, Int.negSucc 635024, Int.negSucc 23318624, Int.ofNat 9669501, Int.ofNat 13539536,
    Int.negSucc 7065908, Int.negSucc 6615626, Int.negSucc 1541635, Int.ofNat 9484188, Int.negSucc 297815, Int.negSucc 6466576, Int.ofNat 2283874, Int.negSucc 77694,
    Int.ofNat 1940530, Int.negSucc 49847, Int.negSucc 3858695, Int.ofNat 3231032, Int.ofNat 811889, Int.negSucc 2826338, Int.ofNat 1518271, Int.ofNat 424762,
    Int.negSucc 1016858, Int.ofNat 529186, Int.ofNat 30481, Int.negSucc 215408, Int.ofNat 143241, Int.negSucc 34583, Int.negSucc 17409, Int.ofNat 22230,
    Int.negSucc 11720, Int.ofNat 3189, Int.ofNat 329, Int.negSucc 932, Int.ofNat 630, Int.negSucc 297, Int.ofNat 112, Int.negSucc 36,
    Int.ofNat 10, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 405170262561, Int.negSucc 3359532803377, Int.ofNat 8204768568361, Int.negSucc 9978753342264, Int.ofNat 6363567922101, Int.negSucc 76463001732, Int.negSucc 4359547400406, Int.ofNat 4873931714648,
    Int.negSucc 2784863256154, Int.ofNat 540098557529, Int.ofNat 558112513703, Int.negSucc 661266700448, Int.ofNat 409965574462, Int.negSucc 189014295474, Int.ofNat 69378221148, Int.negSucc 16444653004,
    Int.negSucc 341333247, Int.ofNat 1079997573, Int.ofNat 614659156, Int.negSucc 452554442, Int.negSucc 179226648, Int.ofNat 184818760, Int.ofNat 50793905, Int.negSucc 88585846,
    Int.negSucc 12950134, Int.ofNat 52845195, Int.negSucc 7776760, Int.negSucc 21926214, Int.ofNat 2178914, Int.ofNat 16519005, Int.negSucc 1223008, Int.negSucc 16007507,
    Int.ofNat 4997660, Int.ofNat 7035426, Int.ofNat 911736, Int.negSucc 4752094, Int.negSucc 4511230, Int.ofNat 6716979, Int.ofNat 364663, Int.negSucc 2880372,
    Int.ofNat 872770, Int.negSucc 1267846, Int.ofNat 2116082, Int.ofNat 96603, Int.negSucc 2552679, Int.ofNat 1973288, Int.ofNat 276438, Int.negSucc 1386040,
    Int.ofNat 869599, Int.ofNat 22792, Int.negSucc 392306, Int.ofNat 280399, Int.negSucc 65433, Int.negSucc 45496, Int.ofNat 54862, Int.negSucc 28602,
    Int.ofNat 7158, Int.ofNat 1626, Int.negSucc 2905, Int.ofNat 1890, Int.negSucc 880, Int.ofNat 330, Int.negSucc 104, Int.ofNat 28,
    Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 586429023688, Int.ofNat 1134757840535, Int.negSucc 700297787157, Int.negSucc 450675805732, Int.ofNat 1741182865799, Int.negSucc 2037244154297, Int.ofNat 909803873696, Int.ofNat 834538870964,
    Int.negSucc 1989978745426, Int.ofNat 2055215877240, Int.negSucc 1413873212824, Int.ofNat 703849721644, Int.negSucc 260167640311, Int.ofNat 72899052127, Int.negSucc 16001576995, Int.ofNat 2589709788,
    Int.negSucc 132620581, Int.negSucc 26584306, Int.negSucc 7132910, Int.negSucc 5349367, Int.negSucc 4930907, Int.ofNat 4810816, Int.ofNat 7440550, Int.negSucc 10646353,
    Int.ofNat 5596769, Int.ofNat 921152, Int.negSucc 1797590, Int.negSucc 1555660, Int.ofNat 468843, Int.ofNat 5077711, Int.negSucc 6109604, Int.ofNat 529933,
    Int.ofNat 2510815, Int.negSucc 270048, Int.ofNat 569420, Int.negSucc 3761086, Int.ofNat 2920024, Int.ofNat 992667, Int.negSucc 2510302, Int.ofNat 1888973,
    Int.negSucc 1418803, Int.ofNat 403547, Int.ofNat 1443155, Int.negSucc 2154648, Int.ofNat 873291, Int.ofNat 779978, Int.negSucc 1199713, Int.ofNat 539313,
    Int.ofNat 169638, Int.negSucc 377039, Int.ofNat 223554, Int.negSucc 30155, Int.negSucc 55048, Int.ofNat 52442, Int.negSucc 24163, Int.ofNat 4239,
    Int.ofNat 2838, Int.negSucc 3141, Int.ofNat 1773, Int.negSucc 723, Int.ofNat 227, Int.negSucc 53, Int.ofNat 7, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHA_bxc2_p7 : List (List Int) := [
  [
    Int.ofNat 123985106594, Int.ofNat 625496558668, Int.negSucc 2465382670879, Int.ofNat 3623457931572, Int.negSucc 3016752522978, Int.ofNat 983441030603, Int.ofNat 1149983761922, Int.negSucc 2244132013842,
    Int.ofNat 2114290023738, Int.negSucc 1343174657591, Int.ofNat 592798749036, Int.negSucc 158052611288, Int.negSucc 1484888859, Int.ofNat 27124069310, Int.negSucc 15492140191, Int.ofNat 3964284175,
    Int.ofNat 307619676, Int.negSucc 276234405, Int.negSucc 258103394, Int.ofNat 132348856, Int.ofNat 88286882, Int.negSucc 58010966, Int.negSucc 33942398, Int.ofNat 33805883,
    Int.ofNat 10028472, Int.negSucc 20702879, Int.ofNat 663328, Int.ofNat 8830829, Int.ofNat 1629866, Int.negSucc 9120315, Int.ofNat 813638, Int.ofNat 7551425,
    Int.negSucc 2764160, Int.negSucc 2184760, Int.negSucc 1700305, Int.ofNat 2987223, Int.ofNat 2037955, Int.negSucc 3779156, Int.ofNat 1002351, Int.ofNat 267507,
    Int.negSucc 96774, Int.ofNat 1163156, Int.negSucc 1939556, Int.ofNat 606476, Int.ofNat 1184007, Int.negSucc 1369547, Int.ofNat 322986, Int.ofNat 482903,
    Int.negSucc 500863, Int.ofNat 154579, Int.ofNat 83582, Int.negSucc 115160, Int.ofNat 55224, Int.negSucc 4501, Int.negSucc 12573, Int.ofNat 10387,
    Int.negSucc 4464, Int.ofNat 846, Int.ofNat 356, Int.negSucc 438, Int.ofNat 256, Int.negSucc 111, Int.ofNat 39, Int.negSucc 12,
    Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 101484571919, Int.ofNat 199952533099, Int.negSucc 216073220624, Int.ofNat 290637187860, Int.negSucc 412812098630, Int.ofNat 509697911051, Int.negSucc 506702061752, Int.ofNat 395130244697,
    Int.negSucc 235395167568, Int.ofNat 100364279339, Int.negSucc 23702348323, Int.negSucc 3908920766, Int.ofNat 7126270781, Int.negSucc 3775314768, Int.ofNat 992827882, Int.ofNat 28677707,
    Int.negSucc 52779750, Int.negSucc 61056146, Int.ofNat 31230562, Int.ofNat 22526662, Int.negSucc 14481228, Int.negSucc 8707891, Int.ofNat 6979969, Int.ofNat 5345966,
    Int.negSucc 7583319, Int.ofNat 1078762, Int.ofNat 2143347, Int.ofNat 265515, Int.negSucc 1606645, Int.negSucc 1289016, Int.ofNat 3941406, Int.negSucc 2051487,
    Int.negSucc 620231, Int.ofNat 108257, Int.ofNat 102920, Int.ofNat 1893301, Int.negSucc 2343889, Int.ofNat 445776, Int.ofNat 793979, Int.negSucc 871448,
    Int.ofNat 1078522, Int.negSucc 989614, Int.negSucc 59815, Int.ofNat 1065055, Int.negSucc 946294, Int.ofNat 104110, Int.ofNat 455166, Int.negSucc 408440,
    Int.ofNat 107372, Int.ofNat 86213, Int.negSucc 105135, Int.ofNat 48961, Int.negSucc 2964, Int.negSucc 12370, Int.ofNat 10103, Int.negSucc 4381,
    Int.ofNat 846, Int.ofNat 355, Int.negSucc 446, Int.ofNat 265, Int.negSucc 117, Int.ofNat 42, Int.negSucc 13, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 61126742993, Int.negSucc 121435990793, Int.ofNat 119130061617, Int.negSucc 114580939942, Int.ofNat 104862890371, Int.negSucc 86904763678, Int.ofNat 61591087758, Int.negSucc 34918966921,
    Int.ofNat 14082721297, Int.negSucc 2453701473, Int.negSucc 1558267474, Int.ofNat 1695488067, Int.negSucc 850046041, Int.ofNat 231140334, Int.negSucc 4284221, Int.negSucc 9102397,
    Int.negSucc 11943082, Int.ofNat 5410568, Int.ofNat 6638495, Int.negSucc 4816075, Int.negSucc 697427, Int.ofNat 201072, Int.ofNat 2494575, Int.negSucc 2325113,
    Int.negSucc 85515, Int.ofNat 1452277, Int.negSucc 1106289, Int.ofNat 908942, Int.negSucc 1529913, Int.ofNat 1783641, Int.negSucc 634875, Int.negSucc 836298,
    Int.ofNat 1082866, Int.negSucc 935681, Int.ofNat 1292267, Int.negSucc 997581, Int.negSucc 253959, Int.ofNat 1054857, Int.negSucc 973485, Int.ofNat 683378,
    Int.negSucc 265162, Int.negSucc 419410, Int.ofNat 848924, Int.negSucc 568624, Int.negSucc 60852, Int.ofNat 405636, Int.negSucc 312130, Int.ofNat 61111,
    Int.ofNat 86537, Int.negSucc 92623, Int.ofNat 41115, Int.negSucc 968, Int.negSucc 12005, Int.ofNat 9552, Int.negSucc 4140, Int.ofNat 794,
    Int.ofNat 356, Int.negSucc 446, Int.ofNat 269, Int.negSucc 120, Int.ofNat 44, Int.negSucc 14, Int.ofNat 3, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 9652762164, Int.ofNat 18793113811, Int.negSucc 17276019978, Int.ofNat 14804450955, Int.negSucc 11506898258, Int.ofNat 7744334154, Int.negSucc 4172180006, Int.ofNat 1488964497,
    Int.negSucc 21649822, Int.negSucc 433561837, Int.ofNat 363109001, Int.negSucc 174834496, Int.ofNat 48580530, Int.negSucc 1917578, Int.negSucc 2589145, Int.negSucc 813842,
    Int.negSucc 342742, Int.ofNat 2521271, Int.negSucc 1881322, Int.ofNat 308563, Int.negSucc 48900, Int.ofNat 235506, Int.ofNat 244060, Int.negSucc 1092496,
    Int.ofNat 1500974, Int.negSucc 1265469, Int.ofNat 911496, Int.negSucc 639185, Int.ofNat 201093, Int.ofNat 502821, Int.negSucc 1123609, Int.ofNat 1162608,
    Int.negSucc 800340, Int.ofNat 476297, Int.negSucc 2673, Int.negSucc 669017, Int.ofNat 962817, Int.negSucc 682130, Int.ofNat 226984, Int.ofNat 181956,
    Int.negSucc 520521, Int.ofNat 586410, Int.negSucc 265872, Int.negSucc 162085, Int.ofNat 337957, Int.negSucc 219758, Int.ofNat 20764, Int.ofNat 83533,
    Int.negSucc 78390, Int.ofNat 32448, Int.ofNat 1184, Int.negSucc 11449, Int.ofNat 8770, Int.negSucc 3763, Int.ofNat 695, Int.ofNat 360,
    Int.negSucc 438, Int.ofNat 265, Int.negSucc 120, Int.ofNat 45, Int.negSucc 14, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 887950329, Int.negSucc 1694760977, Int.ofNat 1464117845, Int.negSucc 1121086993, Int.ofNat 725799079, Int.negSucc 354661358, Int.ofNat 79623366, Int.ofNat 64443899,
    Int.negSucc 96180181, Int.ofNat 68893566, Int.negSucc 31967717, Int.ofNat 8653193, Int.ofNat 24135, Int.negSucc 1021079, Int.ofNat 341370, Int.negSucc 287723,
    Int.ofNat 382771, Int.ofNat 994, Int.negSucc 566369, Int.ofNat 803509, Int.negSucc 871097, Int.ofNat 982046, Int.negSucc 1041450, Int.ofNat 885640,
    Int.negSucc 499548, Int.ofNat 60112, Int.ofNat 317609, Int.negSucc 643403, Int.ofNat 876011, Int.negSucc 911828, Int.ofNat 662532, Int.negSucc 221062,
    Int.negSucc 182521, Int.ofNat 490451, Int.negSucc 695190, Int.ofNat 629959, Int.negSucc 275449, Int.negSucc 118496, Int.ofNat 368121, Int.negSucc 447464,
    Int.ofNat 331407, Int.negSucc 52963, Int.negSucc 202533, Int.ofNat 259886, Int.negSucc 138187, Int.negSucc 10238, Int.ofNat 76875, Int.negSucc 63360,
    Int.ofNat 23745, Int.ofNat 3190, Int.negSucc 10684, Int.ofNat 7808, Int.negSucc 3284, Int.ofNat 563, Int.ofNat 365, Int.negSucc 422,
    Int.ofNat 256, Int.negSucc 117, Int.ofNat 44, Int.negSucc 14, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 46866846, Int.ofNat 86267974, Int.negSucc 65927690, Int.ofNat 38185701, Int.negSucc 10617137, Int.negSucc 9688206, Int.ofNat 18805364, Int.negSucc 17868257,
    Int.ofNat 11698328, Int.negSucc 5457506, Int.ofNat 1683643, Int.negSucc 341966, Int.ofNat 256690, Int.negSucc 483118, Int.ofNat 615147, Int.negSucc 689258,
    Int.ofNat 798325, Int.negSucc 872990, Int.ofNat 839175, Int.negSucc 695936, Int.ofNat 518283, Int.negSucc 286236, Int.ofNat 2647, Int.ofNat 298272,
    Int.negSucc 548787, Int.ofNat 685796, Int.negSucc 704874, Int.ofNat 599370, Int.negSucc 372178, Int.ofNat 60583, Int.ofNat 257922, Int.negSucc 473075,
    Int.ofNat 533739, Int.negSucc 455829, Int.ofNat 243518, Int.ofNat 50537, Int.negSucc 284610, Int.ofNat 361499, Int.negSucc 292437, Int.ofNat 125472,
    Int.ofNat 71229, Int.negSucc 194967, Int.ofNat 181056, Int.negSucc 72299, Int.negSucc 30394, Int.ofNat 66990, Int.negSucc 48524, Int.ofNat 15708,
    Int.ofNat 4798, Int.negSucc 9710, Int.ofNat 6725, Int.negSucc 2743, Int.ofNat 411, Int.ofNat 368, Int.negSucc 399, Int.ofNat 241,
    Int.negSucc 111, Int.ofNat 42, Int.negSucc 14, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 389850, Int.ofNat 1181645, Int.negSucc 2191840, Int.ofNat 3348832, Int.negSucc 4098275, Int.ofNat 4104256, Int.negSucc 3393315, Int.ofNat 2357278,
    Int.negSucc 1444058, Int.ofNat 907546, Int.negSucc 707146, Int.ofNat 682022, Int.negSucc 683262, Int.ofNat 651209, Int.negSucc 580764, Int.ofNat 484665,
    Int.negSucc 358499, Int.ofNat 194394, Int.negSucc 7665, Int.negSucc 179274, Int.ofNat 346093, Int.negSucc 480807, Int.ofNat 557604, Int.negSucc 558238,
    Int.ofNat 472924, Int.negSucc 314170, Int.ofNat 109504, Int.ofNat 109726, Int.negSucc 298826, Int.ofNat 414028, Int.negSucc 422519, Int.ofNat 321737,
    Int.negSucc 149639, Int.negSucc 46016, Int.ofNat 213291, Int.negSucc 290493, Int.ofNat 251456, Int.negSucc 131401, Int.negSucc 10763, Int.ofNat 121349,
    Int.negSucc 157263, Int.ofNat 110437, Int.negSucc 24373, Int.negSucc 40079, Int.ofNat 54919, Int.negSucc 34814, Int.ofNat 8870, Int.ofNat 5846,
    Int.negSucc 8557, Int.ofNat 5589, Int.negSucc 2184, Int.ofNat 256, Int.ofNat 367, Int.negSucc 370, Int.ofNat 222, Int.negSucc 103,
    Int.ofNat 39, Int.negSucc 13, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 593511, Int.negSucc 1185936, Int.ofNat 1170130, Int.negSucc 1119375, Int.ofNat 1014037, Int.negSucc 860922, Int.ofNat 687283, Int.negSucc 531549,
    Int.ofNat 413344, Int.negSucc 328060, Int.ofNat 255179, Int.negSucc 176732, Int.ofNat 86630, Int.ofNat 13983, Int.negSucc 117593, Int.ofNat 219846,
    Int.negSucc 312610, Int.ofNat 387367, Int.negSucc 432096, Int.ofNat 438894, Int.negSucc 403531, Int.ofNat 324549, Int.negSucc 207044, Int.ofNat 63419,
    Int.ofNat 86340, Int.negSucc 217506, Int.ofNat 307734, Int.negSucc 338714, Int.ofNat 301895, Int.negSucc 204031, Int.ofNat 67160, Int.ofNat 72666,
    Int.negSucc 178786, Int.ofNat 226041, Int.negSucc 202293, Int.ofNat 118144, Int.negSucc 10617, Int.negSucc 77896, Int.ofNat 119944, Int.negSucc 107424,
    Int.ofNat 54316, Int.ofNat 5987, Int.negSucc 41135, Int.ofNat 42030, Int.negSucc 22976, Int.ofNat 3544, Int.ofNat 6278, Int.negSucc 7281,
    Int.ofNat 4466, Int.negSucc 1646, Int.ofNat 112, Int.ofNat 358, Int.negSucc 336, Int.ofNat 199, Int.negSucc 92, Int.ofNat 36,
    Int.negSucc 12, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_bxc2_p8 : List (List Int) := [
  [
    Int.negSucc 39565, Int.ofNat 73838, Int.negSucc 57040, Int.ofNat 30034, Int.ofNat 6404, Int.negSucc 48298, Int.ofNat 92542, Int.negSucc 135639,
    Int.ofNat 177183, Int.negSucc 217065, Int.ofNat 255289, Int.negSucc 290004, Int.ofNat 317942, Int.negSucc 335574, Int.ofNat 338811, Int.negSucc 325009,
    Int.ofNat 291165, Int.negSucc 236880, Int.ofNat 163158, Int.negSucc 74842, Int.negSucc 20982, Int.ofNat 114592, Int.negSucc 194068, Int.ofNat 247900,
    Int.negSucc 266197, Int.ofNat 244424, Int.negSucc 184684, Int.ofNat 96233, Int.ofNat 4169, Int.negSucc 95873, Int.ofNat 158553, Int.negSucc 178087,
    Int.ofNat 152317, Int.negSucc 90892, Int.ofNat 13365, Int.ofNat 54522, Int.negSucc 91614, Int.ofNat 90906, Int.negSucc 59717, Int.ofNat 15336,
    Int.ofNat 21361, Int.negSucc 36232, Int.ofNat 29690, Int.negSucc 13474, Int.negSucc 184, Int.ofNat 6142, Int.negSucc 5957, Int.ofNat 3416,
    Int.negSucc 1161, Int.negSucc 8, Int.ofNat 341, Int.negSucc 298, Int.ofNat 174, Int.negSucc 81, Int.ofNat 31, Int.negSucc 10,
    Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 127801, Int.ofNat 256511, Int.negSucc 258190, Int.ofNat 261021, Int.negSucc 263428, Int.ofNat 265109, Int.negSucc 264391, Int.ofNat 260636,
    Int.negSucc 252572, Int.ofNat 239239, Int.negSucc 219706, Int.ofNat 192729, Int.negSucc 158185, Int.ofNat 115484, Int.negSucc 66137, Int.ofNat 11237,
    Int.ofNat 45655, Int.negSucc 101132, Int.ofNat 149848, Int.negSucc 186800, Int.ofNat 206844, Int.negSucc 206126, Int.ofNat 182952, Int.negSucc 138561,
    Int.ofNat 77859, Int.negSucc 9152, Int.negSucc 56887, Int.ofNat 108886, Int.negSucc 137211, Int.ofNat 136669, Int.negSucc 108231, Int.ofNat 59794,
    Int.negSucc 4395, Int.negSucc 43442, Int.ofNat 71427, Int.negSucc 73818, Int.ofNat 54065, Int.negSucc 22723, Int.negSucc 7332, Int.ofNat 25628,
    Int.negSucc 28192, Int.ofNat 18989, Int.negSucc 6456, Int.negSucc 2435, Int.ofNat 5558, Int.negSucc 4665, Int.ofNat 2486, Int.negSucc 750,
    Int.negSucc 100, Int.ofNat 316, Int.negSucc 258, Int.ofNat 148, Int.negSucc 69, Int.ofNat 27, Int.negSucc 9, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 46448, Int.negSucc 91838, Int.ofNat 87839, Int.negSucc 81576, Int.ofNat 72172, Int.negSucc 60181, Int.ofNat 44878, Int.negSucc 26808,
    Int.ofNat 5661, Int.ofNat 17886, Int.negSucc 43455, Int.ofNat 70033, Int.negSucc 96305, Int.ofNat 120770, Int.negSucc 141229, Int.ofNat 155853,
    Int.negSucc 162180, Int.ofNat 158737, Int.negSucc 144077, Int.ofNat 118317, Int.negSucc 82551, Int.ofNat 39610, Int.ofNat 6217, Int.negSucc 49589,
    Int.ofNat 84608, Int.negSucc 106095, Int.ofNat 110537, Int.negSucc 97180, Int.ofNat 68690, Int.negSucc 30928, Int.negSucc 8010, Int.ofNat 39630,
    Int.negSucc 57382, Int.ofNat 58457, Int.negSucc 44705, Int.ofNat 22278, Int.ofNat 639, Int.negSucc 16954, Int.ofNat 22990, Int.negSucc 19431,
    Int.ofNat 10572, Int.negSucc 1772, Int.negSucc 3466, Int.ofNat 4686, Int.negSucc 3478, Int.ofNat 1705, Int.negSucc 426, Int.negSucc 160,
    Int.ofNat 284, Int.negSucc 217, Int.ofNat 123, Int.negSucc 57, Int.ofNat 22, Int.negSucc 7, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 46964, Int.negSucc 94729, Int.ofNat 96594, Int.negSucc 99897, Int.ofNat 104005, Int.negSucc 109030, Int.ofNat 114282, Int.negSucc 119511,
    Int.ofNat 124007, Int.negSucc 127110, Int.ofNat 128160, Int.negSucc 126174, Int.ofNat 120691, Int.negSucc 110715, Int.ofNat 96253, Int.negSucc 76833,
    Int.ofNat 53291, Int.negSucc 26264, Int.negSucc 2343, Int.ofNat 30557, Int.negSucc 55663, Int.ofNat 74990, Int.negSucc 86104, Int.ofNat 87281,
    Int.negSucc 78085, Int.ofNat 59550, Int.negSucc 34390, Int.ofNat 6641, Int.ofNat 18945, Int.negSucc 37882, Int.ofNat 46999, Int.negSucc 45321,
    Int.ofNat 34434, Int.negSucc 18089, Int.ofNat 1197, Int.ofNat 11690, Int.negSucc 17861, Int.ofNat 17144, Int.negSucc 11634, Int.ofNat 4613,
    Int.ofNat 945, Int.negSucc 3610, Int.ofNat 3693, Int.negSucc 2454, Int.ofNat 1086, Int.negSucc 188, Int.negSucc 191, Int.ofNat 247,
    Int.negSucc 179, Int.ofNat 99, Int.negSucc 46, Int.ofNat 18, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 44269, Int.ofNat 88406, Int.negSucc 87307, Int.ofNat 85821, Int.negSucc 83188, Int.ofNat 79819, Int.negSucc 75000, Int.ofNat 68960,
    Int.negSucc 61166, Int.ofNat 51713, Int.negSucc 40415, Int.ofNat 27356, Int.negSucc 12866, Int.negSucc 2806, Int.ofNat 18728, Int.negSucc 34329,
    Int.ofNat 48199, Int.negSucc 59475, Int.ofNat 66712, Int.negSucc 69128, Int.ofNat 65963, Int.negSucc 57203, Int.ofNat 43461, Int.negSucc 26060,
    Int.ofNat 7075, Int.ofNat 11079, Int.negSucc 25865, Int.ofNat 35193, Int.negSucc 37864, Int.ofNat 33891, Int.negSucc 24622, Int.ofNat 12473,
    Int.negSucc 365, Int.negSucc 9023, Int.ofNat 13978, Int.negSucc 14204, Int.ofNat 10790, Int.negSucc 5679, Int.ofNat 896, Int.ofNat 2179,
    Int.negSucc 3202, Int.ofNat 2718, Int.negSucc 1622, Int.ofNat 625, Int.negSucc 28, Int.negSucc 197, Int.ofNat 207, Int.negSucc 143,
    Int.ofNat 78, Int.negSucc 36, Int.ofNat 14, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 361, Int.ofNat 1202, Int.negSucc 2520, Int.ofNat 4773, Int.negSucc 7840, Int.ofNat 11751, Int.negSucc 16380, Int.ofNat 21630,
    Int.negSucc 27353, Int.ofNat 33269, Int.negSucc 39169, Int.ofNat 44574, Int.negSucc 49204, Int.ofNat 52436, Int.negSucc 53971, Int.ofNat 53222,
    Int.negSucc 50021, Int.ofNat 44100, Int.negSucc 35662, Int.ofNat 25035, Int.negSucc 12975, Int.ofNat 468, Int.ofNat 11279, Int.negSucc 20999,
    Int.ofNat 27583, Int.negSucc 30253, Int.ofNat 28792, Int.negSucc 23619, Int.ofNat 15794, Int.negSucc 6840, Int.negSucc 1549, Int.ofNat 7887,
    Int.negSucc 11246, Int.ofNat 11467, Int.negSucc 9165, Int.ofNat 5498, Int.negSucc 1757, Int.negSucc 1040, Int.ofNat 2429, Int.negSucc 2532,
    Int.ofNat 1860, Int.negSucc 989, Int.ofNat 305, Int.ofNat 66, Int.negSucc 185, Int.ofNat 168, Int.negSucc 111, Int.ofNat 59,
    Int.negSucc 27, Int.ofNat 11, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 20631, Int.negSucc 41492, Int.ofNat 41665, Int.negSucc 42226, Int.ofNat 42647, Int.negSucc 43248, Int.ofNat 43540, Int.negSucc 43676,
    Int.ofNat 43266, Int.negSucc 42276, Int.ofNat 40482, Int.negSucc 37694, Int.ofNat 33920, Int.negSucc 28920, Int.ofNat 22976, Int.negSucc 15959,
    Int.ofNat 8421, Int.negSucc 491, Int.negSucc 7103, Int.ofNat 13961, Int.negSucc 19387, Int.ofNat 22914, Int.negSucc 24171, Int.ofNat 23002,
    Int.negSucc 19611, Int.ofNat 14440, Int.negSucc 8260, Int.ofNat 1975, Int.ofNat 3489, Int.negSucc 7374, Int.ofNat 9253, Int.negSucc 9111,
    Int.ofNat 7352, Int.negSucc 4672, Int.ofNat 1864, Int.ofNat 399, Int.negSucc 1741, Int.ofNat 2129, Int.negSucc 1814, Int.ofNat 1172,
    Int.negSucc 539, Int.ofNat 101, Int.ofNat 111, Int.negSucc 161, Int.ofNat 132, Int.negSucc 83, Int.ofNat 44, Int.negSucc 20,
    Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 11803, Int.ofNat 23522, Int.negSucc 23079, Int.ofNat 22440, Int.negSucc 21404, Int.ofNat 20104, Int.negSucc 18349, Int.ofNat 16247,
    Int.negSucc 13655, Int.ofNat 10669, Int.negSucc 7240, Int.ofNat 3477, Int.ofNat 537, Int.negSucc 4654, Int.ofNat 8649, Int.negSucc 12326,
    Int.ofNat 15372, Int.negSucc 17584, Int.ofNat 18685, Int.negSucc 18562, Int.ofNat 17138, Int.negSucc 14512, Int.ofNat 10912, Int.negSucc 6697,
    Int.ofNat 2341, Int.ofNat 1662, Int.negSucc 4847, Int.ofNat 6873, Int.negSucc 7593, Int.ofNat 7075, Int.negSucc 5601, Int.ofNat 3596,
    Int.negSucc 1535, Int.negSucc 173, Int.ofNat 1275, Int.negSucc 1713, Int.ofNat 1606, Int.negSucc 1178, Int.ofNat 667, Int.negSucc 245,
    Int.negSucc 14, Int.ofNat 122, Int.negSucc 132, Int.ofNat 100, Int.negSucc 61, Int.ofNat 31, Int.negSucc 14, Int.ofNat 5,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_bxc2_p9 : List (List Int) := [
  [
    Int.negSucc 1531, Int.ofNat 3235, Int.negSucc 3542, Int.ofNat 4176, Int.negSucc 4937, Int.ofNat 5972, Int.negSucc 7109, Int.ofNat 8418,
    Int.negSucc 9771, Int.ofNat 11136, Int.negSucc 12438, Int.ofNat 13541, Int.negSucc 14425, Int.ofNat 14877, Int.negSucc 14935, Int.ofNat 14382,
    Int.negSucc 13313, Int.ofNat 11602, Int.negSucc 9411, Int.ofNat 6774, Int.negSucc 3919, Int.ofNat 1039, Int.ofNat 1614, Int.negSucc 3795,
    Int.ofNat 5323, Int.negSucc 6064, Int.ofNat 6013, Int.negSucc 5261, Int.ofNat 4003, Int.negSucc 2498, Int.ofNat 1019, Int.ofNat 200,
    Int.negSucc 1012, Int.ofNat 1375, Int.negSucc 1351, Int.ofNat 1070, Int.negSucc 686, Int.ofNat 328, Int.negSucc 70, Int.negSucc 68,
    Int.ofNat 113, Int.negSucc 103, Int.ofNat 73, Int.negSucc 43, Int.ofNat 22, Int.negSucc 10, Int.ofNat 4, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5827, Int.negSucc 11744, Int.ofNat 11757, Int.negSucc 11927, Int.ofNat 12002, Int.negSucc 12169, Int.ofNat 12208, Int.negSucc 12237,
    Int.ofNat 12093, Int.negSucc 11816, Int.ofNat 11325, Int.negSucc 10585, Int.ofNat 9617, Int.negSucc 8338, Int.ofNat 6870, Int.negSucc 5131,
    Int.ofNat 3319, Int.negSucc 1400, Int.negSucc 406, Int.ofNat 2064, Int.negSucc 3404, Int.ofNat 4352, Int.negSucc 4843, Int.ofNat 4847,
    Int.negSucc 4415, Int.ofNat 3619, Int.negSucc 2599, Int.ofNat 1503, Int.negSucc 482, Int.negSucc 336, Int.ofNat 877, Int.negSucc 1122,
    Int.ofNat 1107, Int.negSucc 911, Int.ofNat 629, Int.negSucc 346, Int.ofNat 121, Int.ofNat 20, Int.negSucc 84, Int.ofNat 94,
    Int.negSucc 76, Int.ofNat 51, Int.negSucc 29, Int.ofNat 15, Int.negSucc 6, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3377, Int.ofNat 6746, Int.negSucc 6649, Int.ofNat 6528, Int.negSucc 6308, Int.ofNat 6044, Int.negSucc 5665, Int.ofNat 5215,
    Int.negSucc 4640, Int.ofNat 3975, Int.negSucc 3192, Int.ofNat 2321, Int.negSucc 1374, Int.ofNat 382, Int.ofNat 604, Int.negSucc 1549,
    Int.ofNat 2378, Int.negSucc 3055, Int.ofNat 3511, Int.negSucc 3726, Int.ofNat 3674, Int.negSucc 3370, Int.ofNat 2851, Int.negSucc 2174,
    Int.ofNat 1424, Int.negSucc 680, Int.ofNat 25, Int.ofNat 478, Int.negSucc 797, Int.ofNat 927, Int.negSucc 892, Int.ofNat 742,
    Int.negSucc 532, Int.ofNat 317, Int.negSucc 136, Int.ofNat 11, Int.ofNat 56, Int.negSucc 78, Int.ofNat 72, Int.negSucc 54,
    Int.ofNat 34, Int.negSucc 19, Int.ofNat 9, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 223, Int.negSucc 400, Int.ofNat 339, Int.negSucc 189, Int.ofNat 22, Int.ofNat 222, Int.negSucc 484, Int.ofNat 801,
    Int.negSucc 1133, Int.ofNat 1484, Int.negSucc 1837, Int.ofNat 2163, Int.negSucc 2467, Int.ofNat 2691, Int.negSucc 2860, Int.ofNat 2904,
    Int.negSucc 2863, Int.ofNat 2681, Int.negSucc 2402, Int.ofNat 2011, Int.negSucc 1553, Int.ofNat 1051, Int.negSucc 549, Int.ofNat 91,
    Int.ofNat 289, Int.negSucc 562, Int.ofNat 719, Int.negSucc 760, Int.ofNat 704, Int.negSucc 580, Int.ofNat 422, Int.negSucc 262,
    Int.ofNat 124, Int.negSucc 23, Int.negSucc 36, Int.ofNat 62, Int.negSucc 64, Int.ofNat 52, Int.negSucc 36, Int.ofNat 22,
    Int.negSucc 12, Int.ofNat 6, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1040, Int.negSucc 2119, Int.ofNat 2124, Int.negSucc 2199, Int.ofNat 2241, Int.negSucc 2334, Int.ofNat 2391, Int.negSucc 2472,
    Int.ofNat 2514, Int.negSucc 2543, Int.ofNat 2532, Int.negSucc 2471, Int.ofNat 2372, Int.negSucc 2198, Int.ofNat 1992, Int.negSucc 1708,
    Int.ofNat 1408, Int.negSucc 1055, Int.ofNat 710, Int.negSucc 360, Int.ofNat 48, Int.ofNat 218, Int.negSucc 422, Int.ofNat 551,
    Int.negSucc 610, Int.ofNat 598, Int.negSucc 533, Int.ofNat 431, Int.negSucc 313, Int.ofNat 197, Int.negSucc 97, Int.ofNat 22,
    Int.ofNat 25, Int.negSucc 49, Int.ofNat 53, Int.negSucc 47, Int.ofNat 35, Int.negSucc 23, Int.ofNat 14, Int.negSucc 7,
    Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 872, Int.ofNat 1760, Int.negSucc 1744, Int.ofNat 1755, Int.negSucc 1734, Int.ofNat 1730, Int.negSucc 1692, Int.ofNat 1656,
    Int.negSucc 1585, Int.ofNat 1500, Int.negSucc 1383, Int.ofNat 1238, Int.negSucc 1072, Int.ofNat 874, Int.negSucc 670, Int.ofNat 444,
    Int.negSucc 235, Int.ofNat 26, Int.ofNat 146, Int.negSucc 292, Int.ofNat 392, Int.negSucc 448, Int.ofNat 460, Int.negSucc 431,
    Int.ofNat 375, Int.negSucc 297, Int.ofNat 214, Int.negSucc 133, Int.ofNat 64, Int.negSucc 12, Int.negSucc 21, Int.ofNat 39,
    Int.negSucc 44, Int.ofNat 40, Int.negSucc 32, Int.ofNat 23, Int.negSucc 14, Int.ofNat 8, Int.negSucc 4, Int.ofNat 2,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 351, Int.negSucc 701, Int.ofNat 689, Int.negSucc 675, Int.ofNat 650, Int.negSucc 620, Int.ofNat 578, Int.negSucc 529,
    Int.ofNat 467, Int.negSucc 398, Int.ofNat 316, Int.negSucc 229, Int.ofNat 135, Int.negSucc 40, Int.negSucc 52, Int.ofNat 137,
    Int.negSucc 209, Int.ofNat 266, Int.negSucc 301, Int.ofNat 314, Int.negSucc 306, Int.ofNat 278, Int.negSucc 235, Int.ofNat 183,
    Int.negSucc 129, Int.ofNat 78, Int.negSucc 34, Int.ofNat 0, Int.ofNat 21, Int.negSucc 33, Int.ofNat 36, Int.negSucc 33,
    Int.ofNat 27, Int.negSucc 20, Int.ofNat 14, Int.negSucc 8, Int.ofNat 5, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 15, Int.ofNat 24, Int.negSucc 21, Int.ofNat 7, Int.ofNat 4, Int.negSucc 26, Int.ofNat 46, Int.negSucc 72,
    Int.ofNat 98, Int.negSucc 126, Int.ofNat 154, Int.negSucc 178, Int.ofNat 202, Int.negSucc 217, Int.ofNat 231, Int.negSucc 232,
    Int.ofNat 230, Int.negSucc 216, Int.ofNat 197, Int.negSucc 168, Int.ofNat 137, Int.negSucc 102, Int.ofNat 68, Int.negSucc 37,
    Int.ofNat 10, Int.ofNat 8, Int.negSucc 22, Int.ofNat 28, Int.negSucc 29, Int.ofNat 27, Int.negSucc 23, Int.ofNat 17,
    Int.negSucc 12, Int.ofNat 8, Int.negSucc 5, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def st_LHA_bxc2_M : List (List Int) := st_LHA_bxc2_p0 ++ st_LHA_bxc2_p1 ++ st_LHA_bxc2_p2 ++ st_LHA_bxc2_p3 ++ st_LHA_bxc2_p4 ++ st_LHA_bxc2_p5 ++ st_LHA_bxc2_p6 ++ st_LHA_bxc2_p7 ++ st_LHA_bxc2_p8 ++ st_LHA_bxc2_p9
def st_LHA_bxc2 : List (List Int) × Nat := (st_LHA_bxc2_M, 22152427109734892)
private theorem cert_LHA_bxc2_s0 :
    bsCheckConv80Slice (bsPrepBCx false 8 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs) 0 (st_LHA_bxc2).1 22148897147232826 = true := by decide +kernel
private theorem cert_LHA_bxc2_s1 :
    bsCheckConv80Slice (bsPrepBCx false 8 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs) 16 (st_LHA_bxc2).1 3472908140901 = true := by decide +kernel
private theorem cert_LHA_bxc2_s2 :
    bsCheckConv80Slice (bsPrepBCx false 8 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs) 32 (st_LHA_bxc2).1 51539256651 = true := by decide +kernel
private theorem cert_LHA_bxc2_s3 :
    bsCheckConv80Slice (bsPrepBCx false 8 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs) 48 (st_LHA_bxc2).1 248360507 = true := by decide +kernel
private theorem cert_LHA_bxc2_s4 :
    bsCheckConv80Slice (bsPrepBCx false 8 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs) 64 (st_LHA_bxc2).1 2187 = true := by decide +kernel
private theorem cert_LHA_bxc2_sj :
    bsCheckConv80Join (bsPrepBCx false 8 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs) st_LHA_bxc2 22148897147232826 3472908140901 51539256651 248360507 2187 = true := by decide +kernel

theorem cert_LHA_bxc2 :
    bTube2DEq (fStageBCxChunk false 8 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs)
      st_LHA_bxc2 = true :=
  cert_fStageBCxChunk_split5 false 8 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs st_LHA_bxc2
    22148897147232826 3472908140901 51539256651 248360507 2187 cert_LHA_bxc2_s0 cert_LHA_bxc2_s1 cert_LHA_bxc2_s2 cert_LHA_bxc2_s3 cert_LHA_bxc2_s4 cert_LHA_bxc2_sj

end TruthMines.UnconditionalPrimeGaps
