import Q281L.Small
import Q281L.ListChunk

/-! Explicit plain cycles, part 5 of the table for lengths 169 to 725 (round5/gen_small.py from the T4516
witnesses), checked by `decide +kernel` one cycle at a time to keep the kernel's memory small. -/

namespace Q281L

def smallTab5 : List SmallW := [
  { l := 469, y := 25, m := 192, w := 2186093569554644301334362015713469703326896988307702345200, j := 0, a0 := 295 },
  { l := 470, y := 82, m := 334, w := 8475345706732002048094963405224057255699402537924898218884204580509161388458088173293967178572004911, j := 0, a0 := 296 },
  { l := 471, y := 51, m := 152, w := 323905185034276635126986629686611351965687803, j := 0, a0 := 297 },
  { l := 472, y := 107, m := 174, w := 10592460582934699627820313685527692690595508052230083, j := 0, a0 := 297 },
  { l := 473, y := 12, m := 186, w := 19819175268187792434118081276303835909428010901946482414, j := 0, a0 := 298 },
  { l := 474, y := 29, m := 239, w := 110427941548649020598956096650927792651137505671298123781590660346281975, j := 0, a0 := 299 },
  { l := 475, y := 18, m := 238, w := 103068259511078751776019820786889380502890628051175283611407784802497759, j := 0, a0 := 299 },
  { l := 476, y := 36, m := 285, w := 1183662627639147448237400421109764521060895158834964509444194730411091852456411739855, j := 0, a0 := 300 },
  { l := 477, y := 23, m := 215, w := 21233835655470639643145574320462806337558373637910297455668201405, j := 0, a0 := 300 },
  { l := 478, y := 45, m := 155, w := 21320470644940525086098630784001697726181933055, j := 0, a0 := 301 },
  { l := 479, y := 12, m := 154, w := 158456325028528675187087900671, j := 0, a0 := 302 },
  { l := 480, y := 22, m := 269, w := 397046970837010418970517418727497169566341607822631196884871327603085329202381167, j := 0, a0 := 302 },
  { l := 481, y := 12, m := 305, w := 13167063220245748209803942674811455633245793220541991974524815764692602708793136958047502062, j := 0, a0 := 303 },
  { l := 482, y := 59, m := 167, w := 70152078591883341371851086604088492076108844030837, j := 0, a0 := 304 },
  { l := 483, y := 56, m := 258, w := 110731824466376139185547073031390250186262728081236504609387159002322231455734, j := 0, a0 := 304 },
  { l := 484, y := 71, m := 294, w := 606035265351243493497549015608199434783178321323501828835427701970479028457682810806151, j := 0, a0 := 305 },
  { l := 485, y := 74, m := 215, w := 23293067155391298869796668950426966327524328370602429486362115319, j := 1, a0 := 306 },
  { l := 486, y := 45, m := 163, w := 5458050938579086233251194777448719509958007193599, j := 0, a0 := 306 },
  { l := 487, y := 40, m := 283, w := 7221421533783710443965558718464108150712730222927011768070435337042821935555451485759, j := 0, a0 := 307 },
  { l := 488, y := 25, m := 187, w := 28339848015472788765809401485834372791712304273190481392, j := 0, a0 := 307 },
  { l := 489, y := 54, m := 168, w := 173870168420825444630440969695304925179606047126939, j := 0, a0 := 308 },
  { l := 490, y := 15, m := 172, w := 2431938724518622457189005776273601851840095833815803, j := 0, a0 := 309 },
  { l := 491, y := 36, m := 178, w := 56630720196604649663267849823108571070650346767359743, j := 0, a0 := 309 },
  { l := 492, y := 30, m := 186, w := 35854367795728362074903530611257896784242832173732633087, j := 0, a0 := 310 },
  { l := 493, y := 55, m := 308, w := 145512547581707646814570190562942619937755695446166040703835157801458990340942451588847299582, j := 1, a0 := 311 },
  { l := 494, y := 68, m := 228, w := 195010413993728718783373440373962206005919644017548123799085610172398, j := 0, a0 := 311 },
  { l := 495, y := 131, m := 279, w := 11114635093549581548496706041529423537037102019210999969768034479958035262303280991, j := 0, a0 := 312 },
  { l := 496, y := 25, m := 204, w := 9399007391443415747763511128557590094608552997350967368150512, j := 0, a0 := 312 },
  { l := 497, y := 2, m := 154, w := 8563486156235761821650916273155773811702886127, j := 0, a0 := 313 },
  { l := 498, y := 12, m := 5, w := 13, j := 0, a0 := 314 },
  { l := 499, y := 71, m := 187, w := 28994928740661580627593139109431588388172977544888188807, j := 0, a0 := 314 },
  { l := 500, y := 58, m := 205, w := 731282352172548308986872126259684707307670216894180581441535, j := 0, a0 := 315 },
  { l := 501, y := 23, m := 20, w := 147323, j := 0, a0 := 316 },
  { l := 502, y := 56, m := 246, w := 28254775621690631175984824841947658575897038597723169319800854131846770678, j := 0, a0 := 316 },
  { l := 503, y := 82, m := 299, w := 11654539607853846021796482034202756814772216286896193504299486522856476783204925169237551, j := 0, a0 := 317 },
  { l := 504, y := 37, m := 196, w := 18329600355562942029248867020909123380318828912437469150170, j := 0, a0 := 317 },
  { l := 505, y := 26, m := 236, w := 51812173128846776054761898946384242903088907538020301230750332605853625, j := 0, a0 := 318 },
  { l := 506, y := 52, m := 195, w := 23097655999033252576100878800735931736376458791117161233307, j := 0, a0 := 319 },
  { l := 507, y := 32, m := 274, w := 385044565475414827340928514592203927479722657929926362853744417919750779474663167, j := 0, a0 := 319 },
  { l := 508, y := 11, m := 189, w := 362702052539972490917439301659294395082976199001439944695, j := 0, a0 := 320 },
  { l := 509, y := 15, m := 21, w := 294647, j := 0, a0 := 321 },
  { l := 510, y := 25, m := 225, w := 6483060554077591086075941199430965829026838747276833409449485856496, j := 0, a0 := 321 },
  { l := 511, y := 3, m := 125, w := 16116889448911447772072494672693214703, j := 0, a0 := 322 },
  { l := 512, y := 55, m := 288, w := 244517331763399684743195416163511923129828219274710212362338312559950548298708254911486, j := 1, a0 := 323 },
  { l := 513, y := 58, m := 223, w := 6094075437304022461980420011686318937684988875548378868721425317887, j := 0, a0 := 323 },
  { l := 514, y := 63, m := 194, w := 10209268650730881359319543847966910863273742259520097869183, j := 0, a0 := 324 },
  { l := 515, y := 25, m := 198, w := 159113636954221663397229097595905130105885783099908565167600, j := 0, a0 := 324 },
  { l := 516, y := 28, m := 213, w := 4702652281562936305573466307761193490464029993601115021488617823, j := 0, a0 := 325 },
  { l := 517, y := 67, m := 225, w := 25054338929158087731377392287868508503586897292077963789425199468151, j := 0, a0 := 326 },
  { l := 518, y := 54, m := 202, w := 3094009487799261245260356071273769564549528461998095061733247, j := 0, a0 := 326 },
  { l := 519, y := 9, m := 260, w := 779524364858215066262587086560781344386781298392372472167036728574676253405115, j := 0, a0 := 327 },
  { l := 520, y := 41, m := 211, w := 411376139330301510539090744783064667232270462006405096485612855, j := 0, a0 := 328 },
  { l := 521, y := 48, m := 241, w := 882961738177832224249525776310864330496782456178849041243776691620211583, j := 0, a0 := 328 },
  { l := 522, y := 41, m := 211, w := 1439326622739216967962007769115592136612046406670241755286861947, j := 0, a0 := 329 },
  { l := 523, y := 103, m := 237, w := 12048137947599899590524146988300257001194707281223088314352268847208367, j := 0, a0 := 329 },
  { l := 524, y := 82, m := 366, w := 70468835705463721895096824740682185859680019943601282444794412620927249612409873867599793933365591338259349039, j := 0, a0 := 330 },
  { l := 525, y := 6, m := 216, w := 696898287454081973172991196020261297061751, j := 0, a0 := 331 },
  { l := 526, y := 107, m := 211, w := 1584132857753221757573302308492170017049358572543024671607422915, j := 0, a0 := 331 },
  { l := 527, y := 73, m := 220, w := 736935230842479087596547977787183173945367760215163778706873317240, j := 0, a0 := 332 },
  { l := 528, y := 109, m := 310, w := 959439093466387783767881163020612629404140691261392725255547757060317152426612279830493605854, j := 1, a0 := 333 }
]

theorem smallTab5_c0 : ((smallTab5.drop 0).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c1 : ((smallTab5.drop 1).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c2 : ((smallTab5.drop 2).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c3 : ((smallTab5.drop 3).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c4 : ((smallTab5.drop 4).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c5 : ((smallTab5.drop 5).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c6 : ((smallTab5.drop 6).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c7 : ((smallTab5.drop 7).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c8 : ((smallTab5.drop 8).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c9 : ((smallTab5.drop 9).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c10 : ((smallTab5.drop 10).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c11 : ((smallTab5.drop 11).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c12 : ((smallTab5.drop 12).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c13 : ((smallTab5.drop 13).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c14 : ((smallTab5.drop 14).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c15 : ((smallTab5.drop 15).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c16 : ((smallTab5.drop 16).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c17 : ((smallTab5.drop 17).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c18 : ((smallTab5.drop 18).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c19 : ((smallTab5.drop 19).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c20 : ((smallTab5.drop 20).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c21 : ((smallTab5.drop 21).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c22 : ((smallTab5.drop 22).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c23 : ((smallTab5.drop 23).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c24 : ((smallTab5.drop 24).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c25 : ((smallTab5.drop 25).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c26 : ((smallTab5.drop 26).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c27 : ((smallTab5.drop 27).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c28 : ((smallTab5.drop 28).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c29 : ((smallTab5.drop 29).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c30 : ((smallTab5.drop 30).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c31 : ((smallTab5.drop 31).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c32 : ((smallTab5.drop 32).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c33 : ((smallTab5.drop 33).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c34 : ((smallTab5.drop 34).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c35 : ((smallTab5.drop 35).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c36 : ((smallTab5.drop 36).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c37 : ((smallTab5.drop 37).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c38 : ((smallTab5.drop 38).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c39 : ((smallTab5.drop 39).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c40 : ((smallTab5.drop 40).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c41 : ((smallTab5.drop 41).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c42 : ((smallTab5.drop 42).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c43 : ((smallTab5.drop 43).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c44 : ((smallTab5.drop 44).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c45 : ((smallTab5.drop 45).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c46 : ((smallTab5.drop 46).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c47 : ((smallTab5.drop 47).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c48 : ((smallTab5.drop 48).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c49 : ((smallTab5.drop 49).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c50 : ((smallTab5.drop 50).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c51 : ((smallTab5.drop 51).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c52 : ((smallTab5.drop 52).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c53 : ((smallTab5.drop 53).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c54 : ((smallTab5.drop 54).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c55 : ((smallTab5.drop 55).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c56 : ((smallTab5.drop 56).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c57 : ((smallTab5.drop 57).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c58 : ((smallTab5.drop 58).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_c59 : ((smallTab5.drop 59).take 1).all smallOK = true := by decide +kernel

theorem smallTab5_ok : smallTab5.all smallOK = true := by
  have h60 : (smallTab5.drop 60).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h59 := list_all_chunk smallTab5 smallOK 59 1 smallTab5_c59 h60
  have h58 := list_all_chunk smallTab5 smallOK 58 1 smallTab5_c58 h59
  have h57 := list_all_chunk smallTab5 smallOK 57 1 smallTab5_c57 h58
  have h56 := list_all_chunk smallTab5 smallOK 56 1 smallTab5_c56 h57
  have h55 := list_all_chunk smallTab5 smallOK 55 1 smallTab5_c55 h56
  have h54 := list_all_chunk smallTab5 smallOK 54 1 smallTab5_c54 h55
  have h53 := list_all_chunk smallTab5 smallOK 53 1 smallTab5_c53 h54
  have h52 := list_all_chunk smallTab5 smallOK 52 1 smallTab5_c52 h53
  have h51 := list_all_chunk smallTab5 smallOK 51 1 smallTab5_c51 h52
  have h50 := list_all_chunk smallTab5 smallOK 50 1 smallTab5_c50 h51
  have h49 := list_all_chunk smallTab5 smallOK 49 1 smallTab5_c49 h50
  have h48 := list_all_chunk smallTab5 smallOK 48 1 smallTab5_c48 h49
  have h47 := list_all_chunk smallTab5 smallOK 47 1 smallTab5_c47 h48
  have h46 := list_all_chunk smallTab5 smallOK 46 1 smallTab5_c46 h47
  have h45 := list_all_chunk smallTab5 smallOK 45 1 smallTab5_c45 h46
  have h44 := list_all_chunk smallTab5 smallOK 44 1 smallTab5_c44 h45
  have h43 := list_all_chunk smallTab5 smallOK 43 1 smallTab5_c43 h44
  have h42 := list_all_chunk smallTab5 smallOK 42 1 smallTab5_c42 h43
  have h41 := list_all_chunk smallTab5 smallOK 41 1 smallTab5_c41 h42
  have h40 := list_all_chunk smallTab5 smallOK 40 1 smallTab5_c40 h41
  have h39 := list_all_chunk smallTab5 smallOK 39 1 smallTab5_c39 h40
  have h38 := list_all_chunk smallTab5 smallOK 38 1 smallTab5_c38 h39
  have h37 := list_all_chunk smallTab5 smallOK 37 1 smallTab5_c37 h38
  have h36 := list_all_chunk smallTab5 smallOK 36 1 smallTab5_c36 h37
  have h35 := list_all_chunk smallTab5 smallOK 35 1 smallTab5_c35 h36
  have h34 := list_all_chunk smallTab5 smallOK 34 1 smallTab5_c34 h35
  have h33 := list_all_chunk smallTab5 smallOK 33 1 smallTab5_c33 h34
  have h32 := list_all_chunk smallTab5 smallOK 32 1 smallTab5_c32 h33
  have h31 := list_all_chunk smallTab5 smallOK 31 1 smallTab5_c31 h32
  have h30 := list_all_chunk smallTab5 smallOK 30 1 smallTab5_c30 h31
  have h29 := list_all_chunk smallTab5 smallOK 29 1 smallTab5_c29 h30
  have h28 := list_all_chunk smallTab5 smallOK 28 1 smallTab5_c28 h29
  have h27 := list_all_chunk smallTab5 smallOK 27 1 smallTab5_c27 h28
  have h26 := list_all_chunk smallTab5 smallOK 26 1 smallTab5_c26 h27
  have h25 := list_all_chunk smallTab5 smallOK 25 1 smallTab5_c25 h26
  have h24 := list_all_chunk smallTab5 smallOK 24 1 smallTab5_c24 h25
  have h23 := list_all_chunk smallTab5 smallOK 23 1 smallTab5_c23 h24
  have h22 := list_all_chunk smallTab5 smallOK 22 1 smallTab5_c22 h23
  have h21 := list_all_chunk smallTab5 smallOK 21 1 smallTab5_c21 h22
  have h20 := list_all_chunk smallTab5 smallOK 20 1 smallTab5_c20 h21
  have h19 := list_all_chunk smallTab5 smallOK 19 1 smallTab5_c19 h20
  have h18 := list_all_chunk smallTab5 smallOK 18 1 smallTab5_c18 h19
  have h17 := list_all_chunk smallTab5 smallOK 17 1 smallTab5_c17 h18
  have h16 := list_all_chunk smallTab5 smallOK 16 1 smallTab5_c16 h17
  have h15 := list_all_chunk smallTab5 smallOK 15 1 smallTab5_c15 h16
  have h14 := list_all_chunk smallTab5 smallOK 14 1 smallTab5_c14 h15
  have h13 := list_all_chunk smallTab5 smallOK 13 1 smallTab5_c13 h14
  have h12 := list_all_chunk smallTab5 smallOK 12 1 smallTab5_c12 h13
  have h11 := list_all_chunk smallTab5 smallOK 11 1 smallTab5_c11 h12
  have h10 := list_all_chunk smallTab5 smallOK 10 1 smallTab5_c10 h11
  have h9 := list_all_chunk smallTab5 smallOK 9 1 smallTab5_c9 h10
  have h8 := list_all_chunk smallTab5 smallOK 8 1 smallTab5_c8 h9
  have h7 := list_all_chunk smallTab5 smallOK 7 1 smallTab5_c7 h8
  have h6 := list_all_chunk smallTab5 smallOK 6 1 smallTab5_c6 h7
  have h5 := list_all_chunk smallTab5 smallOK 5 1 smallTab5_c5 h6
  have h4 := list_all_chunk smallTab5 smallOK 4 1 smallTab5_c4 h5
  have h3 := list_all_chunk smallTab5 smallOK 3 1 smallTab5_c3 h4
  have h2 := list_all_chunk smallTab5 smallOK 2 1 smallTab5_c2 h3
  have h1 := list_all_chunk smallTab5 smallOK 1 1 smallTab5_c1 h2
  have h0 := list_all_chunk smallTab5 smallOK 0 1 smallTab5_c0 h1
  simpa using h0

end Q281L
