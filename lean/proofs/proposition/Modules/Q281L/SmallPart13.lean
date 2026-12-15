import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart12

/-! Explicit plain cycles for lengths 429 to 448, part 13 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart13 : List SmallW := [
  { l := 429, y := 58, m := 223, w := 6094075437304022461980420011686318937684988875548378868721425317887, j := 0, a0 := 270 },
  { l := 430, y := 5, m := 149, w := 633825300114114700748351601595, j := 0, a0 := 271 },
  { l := 431, y := 25, m := 198, w := 159113636954221663397229097595905130105885783099908565167600, j := 0, a0 := 271 },
  { l := 432, y := 28, m := 213, w := 4702652281562936305573466307761193490464029993601115021488617823, j := 0, a0 := 272 },
  { l := 433, y := 21, m := 146, w := 33451117797795944615823891692014741451964398, j := 0, a0 := 273 },
  { l := 434, y := 36, m := 203, w := 6188018975598522490520712142547539129099056923996190123466495, j := 0, a0 := 273 },
  { l := 435, y := 61, m := 148, w := 19807040628566084398385987251, j := 0, a0 := 274 },
  { l := 436, y := 45, m := 144, w := 10453474311811229752337372850976453818318847, j := 0, a0 := 275 },
  { l := 437, y := 32, m := 242, w := 1765923476355664448499051552621728660993564912357698082487553383240423167, j := 0, a0 := 275 },
  { l := 438, y := 41, m := 217, w := 96878590947369167412950220357441921425610726613417873829506185339, j := 0, a0 := 276 },
  { l := 439, y := 103, m := 248, w := 70465074845985675041724511989112176075622115095196529043413399545390421935, j := 0, a0 := 276 },
  { l := 440, y := 29, m := 228, w := 768436972427458136026308474588196301759983493266734057924186340127, j := 0, a0 := 277 },
  { l := 441, y := 12, m := 150, w := 535217884764735113853182267072235863231430382, j := 0, a0 := 278 },
  { l := 442, y := 54, m := 242, w := 1647788592925267630897420008515672717184346625129705841422082565244702591, j := 0, a0 := 278 },
  { l := 443, y := 61, m := 161, w := 1272748129970539723953533553885153372267700289203, j := 0, a0 := 279 },
  { l := 444, y := 101, m := 136, w := 40438186527646084930491605136105312053051, j := 0, a0 := 280 },
  { l := 445, y := 85, m := 141, w := 1096852771157520049593611584155806175462844, j := 0, a0 := 280 },
  { l := 446, y := 55, m := 210, w := 99510965637730870350033460814393171317967500178386467467226110, j := 0, a0 := 281 },
  { l := 447, y := 51, m := 131, w := 680564733841881762630027673380235247615, j := 0, a0 := 282 },
  { l := 448, y := 33, m := 233, w := 24589983117678660352841871186822281656319471784535489853573962884075, j := 0, a0 := 282 }
]

theorem smallPart13_c0 : ((smallPart13.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart13_c1 : ((smallPart13.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart13_c2 : ((smallPart13.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart13_c3 : ((smallPart13.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart13_c4 : ((smallPart13.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart13_c5 : ((smallPart13.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart13_c6 : ((smallPart13.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart13_c7 : ((smallPart13.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart13_c8 : ((smallPart13.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart13_c9 : ((smallPart13.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart13_c10 : ((smallPart13.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart13_c11 : ((smallPart13.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart13_c12 : ((smallPart13.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart13_c13 : ((smallPart13.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart13_c14 : ((smallPart13.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart13_c15 : ((smallPart13.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart13_c16 : ((smallPart13.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart13_c17 : ((smallPart13.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart13_c18 : ((smallPart13.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart13_c19 : ((smallPart13.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart13_ok : smallPart13.all smallOK = true := by
  have h20 : (smallPart13.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart13 smallOK 19 1 smallPart13_c19 h20
  have h18 := list_all_chunk smallPart13 smallOK 18 1 smallPart13_c18 h19
  have h17 := list_all_chunk smallPart13 smallOK 17 1 smallPart13_c17 h18
  have h16 := list_all_chunk smallPart13 smallOK 16 1 smallPart13_c16 h17
  have h15 := list_all_chunk smallPart13 smallOK 15 1 smallPart13_c15 h16
  have h14 := list_all_chunk smallPart13 smallOK 14 1 smallPart13_c14 h15
  have h13 := list_all_chunk smallPart13 smallOK 13 1 smallPart13_c13 h14
  have h12 := list_all_chunk smallPart13 smallOK 12 1 smallPart13_c12 h13
  have h11 := list_all_chunk smallPart13 smallOK 11 1 smallPart13_c11 h12
  have h10 := list_all_chunk smallPart13 smallOK 10 1 smallPart13_c10 h11
  have h9 := list_all_chunk smallPart13 smallOK 9 1 smallPart13_c9 h10
  have h8 := list_all_chunk smallPart13 smallOK 8 1 smallPart13_c8 h9
  have h7 := list_all_chunk smallPart13 smallOK 7 1 smallPart13_c7 h8
  have h6 := list_all_chunk smallPart13 smallOK 6 1 smallPart13_c6 h7
  have h5 := list_all_chunk smallPart13 smallOK 5 1 smallPart13_c5 h6
  have h4 := list_all_chunk smallPart13 smallOK 4 1 smallPart13_c4 h5
  have h3 := list_all_chunk smallPart13 smallOK 3 1 smallPart13_c3 h4
  have h2 := list_all_chunk smallPart13 smallOK 2 1 smallPart13_c2 h3
  have h1 := list_all_chunk smallPart13 smallOK 1 1 smallPart13_c1 h2
  have h0 := list_all_chunk smallPart13 smallOK 0 1 smallPart13_c0 h1
  simpa using h0

end Q281L
