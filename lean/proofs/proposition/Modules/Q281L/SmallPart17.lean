import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart16

/-! Explicit plain cycles for lengths 509 to 528, part 17 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart17 : List SmallW := [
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

theorem smallPart17_c0 : ((smallPart17.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart17_c1 : ((smallPart17.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart17_c2 : ((smallPart17.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart17_c3 : ((smallPart17.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart17_c4 : ((smallPart17.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart17_c5 : ((smallPart17.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart17_c6 : ((smallPart17.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart17_c7 : ((smallPart17.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart17_c8 : ((smallPart17.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart17_c9 : ((smallPart17.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart17_c10 : ((smallPart17.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart17_c11 : ((smallPart17.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart17_c12 : ((smallPart17.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart17_c13 : ((smallPart17.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart17_c14 : ((smallPart17.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart17_c15 : ((smallPart17.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart17_c16 : ((smallPart17.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart17_c17 : ((smallPart17.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart17_c18 : ((smallPart17.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart17_c19 : ((smallPart17.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart17_ok : smallPart17.all smallOK = true := by
  have h20 : (smallPart17.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart17 smallOK 19 1 smallPart17_c19 h20
  have h18 := list_all_chunk smallPart17 smallOK 18 1 smallPart17_c18 h19
  have h17 := list_all_chunk smallPart17 smallOK 17 1 smallPart17_c17 h18
  have h16 := list_all_chunk smallPart17 smallOK 16 1 smallPart17_c16 h17
  have h15 := list_all_chunk smallPart17 smallOK 15 1 smallPart17_c15 h16
  have h14 := list_all_chunk smallPart17 smallOK 14 1 smallPart17_c14 h15
  have h13 := list_all_chunk smallPart17 smallOK 13 1 smallPart17_c13 h14
  have h12 := list_all_chunk smallPart17 smallOK 12 1 smallPart17_c12 h13
  have h11 := list_all_chunk smallPart17 smallOK 11 1 smallPart17_c11 h12
  have h10 := list_all_chunk smallPart17 smallOK 10 1 smallPart17_c10 h11
  have h9 := list_all_chunk smallPart17 smallOK 9 1 smallPart17_c9 h10
  have h8 := list_all_chunk smallPart17 smallOK 8 1 smallPart17_c8 h9
  have h7 := list_all_chunk smallPart17 smallOK 7 1 smallPart17_c7 h8
  have h6 := list_all_chunk smallPart17 smallOK 6 1 smallPart17_c6 h7
  have h5 := list_all_chunk smallPart17 smallOK 5 1 smallPart17_c5 h6
  have h4 := list_all_chunk smallPart17 smallOK 4 1 smallPart17_c4 h5
  have h3 := list_all_chunk smallPart17 smallOK 3 1 smallPart17_c3 h4
  have h2 := list_all_chunk smallPart17 smallOK 2 1 smallPart17_c2 h3
  have h1 := list_all_chunk smallPart17 smallOK 1 1 smallPart17_c1 h2
  have h0 := list_all_chunk smallPart17 smallOK 0 1 smallPart17_c0 h1
  simpa using h0

end Q281L
