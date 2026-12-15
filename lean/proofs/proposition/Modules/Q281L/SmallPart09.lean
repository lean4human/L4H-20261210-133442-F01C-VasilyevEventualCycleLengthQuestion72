import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart08

/-! Explicit plain cycles for lengths 349 to 368, part 9 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart09 : List SmallW := [
  { l := 349, y := 47, m := 128, w := 134774492857685131466449532222814502671, j := 0, a0 := 220 },
  { l := 350, y := 16, m := 205, w := 24752075902394089962082848570190156516396227695984760493865983, j := 0, a0 := 220 },
  { l := 351, y := 61, m := 148, w := 19807040628566084398385987251, j := 0, a0 := 221 },
  { l := 352, y := 71, m := 149, w := 178405961588246252782885974410588388750947947, j := 0, a0 := 222 },
  { l := 353, y := 54, m := 122, w := 488237818506165723617348138061254527, j := 0, a0 := 222 },
  { l := 354, y := 8, m := 133, w := 2722258940438110108619911905613403634141, j := 0, a0 := 223 },
  { l := 355, y := 73, m := 184, w := 1907373613822566566073152382851088477418022243174250420, j := 0, a0 := 223 },
  { l := 356, y := 23, m := 147, w := 83723754121961542046425634804417251732467613, j := 0, a0 := 224 },
  { l := 357, y := 9, m := 120, w := 503652795278482742877265458521662959, j := 0, a0 := 225 },
  { l := 358, y := 16, m := 256, w := 28226196239124643115833273851931048242470737638310921170017184482762510203903, j := 0, a0 := 225 },
  { l := 359, y := 61, m := 161, w := 1272748129970539723953533553885153372267700289203, j := 0, a0 := 226 },
  { l := 360, y := 27, m := 154, w := 5708990770823880089052351181138828440024739315, j := 0, a0 := 227 },
  { l := 361, y := 46, m := 140, w := 336516582362039937314528296361812514733467, j := 0, a0 := 227 },
  { l := 362, y := 55, m := 227, w := 52233350674012681126995536795378791472838302550306903988742363474942, j := 0, a0 := 228 },
  { l := 363, y := 51, m := 131, w := 680564733841881762630027673380235247615, j := 0, a0 := 229 },
  { l := 364, y := 11, m := 211, w := 1544123087192975761138257517724306945165498454537344957814914791, j := 0, a0 := 229 },
  { l := 365, y := 26, m := 240, w := 615919719636068740923812281799434373395088537481179597313070737284067197, j := 0, a0 := 230 },
  { l := 366, y := 25, m := 195, w := 8463195304941325065170151438921136119429252432771736858096, j := 0, a0 := 230 },
  { l := 367, y := 13, m := 106, w := 20282409905883125327602766016376, j := 0, a0 := 231 },
  { l := 368, y := 21, m := 143, w := 9903520314283042199192993774, j := 0, a0 := 232 }
]

theorem smallPart09_c0 : ((smallPart09.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart09_c1 : ((smallPart09.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart09_c2 : ((smallPart09.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart09_c3 : ((smallPart09.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart09_c4 : ((smallPart09.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart09_c5 : ((smallPart09.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart09_c6 : ((smallPart09.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart09_c7 : ((smallPart09.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart09_c8 : ((smallPart09.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart09_c9 : ((smallPart09.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart09_c10 : ((smallPart09.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart09_c11 : ((smallPart09.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart09_c12 : ((smallPart09.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart09_c13 : ((smallPart09.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart09_c14 : ((smallPart09.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart09_c15 : ((smallPart09.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart09_c16 : ((smallPart09.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart09_c17 : ((smallPart09.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart09_c18 : ((smallPart09.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart09_c19 : ((smallPart09.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart09_ok : smallPart09.all smallOK = true := by
  have h20 : (smallPart09.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart09 smallOK 19 1 smallPart09_c19 h20
  have h18 := list_all_chunk smallPart09 smallOK 18 1 smallPart09_c18 h19
  have h17 := list_all_chunk smallPart09 smallOK 17 1 smallPart09_c17 h18
  have h16 := list_all_chunk smallPart09 smallOK 16 1 smallPart09_c16 h17
  have h15 := list_all_chunk smallPart09 smallOK 15 1 smallPart09_c15 h16
  have h14 := list_all_chunk smallPart09 smallOK 14 1 smallPart09_c14 h15
  have h13 := list_all_chunk smallPart09 smallOK 13 1 smallPart09_c13 h14
  have h12 := list_all_chunk smallPart09 smallOK 12 1 smallPart09_c12 h13
  have h11 := list_all_chunk smallPart09 smallOK 11 1 smallPart09_c11 h12
  have h10 := list_all_chunk smallPart09 smallOK 10 1 smallPart09_c10 h11
  have h9 := list_all_chunk smallPart09 smallOK 9 1 smallPart09_c9 h10
  have h8 := list_all_chunk smallPart09 smallOK 8 1 smallPart09_c8 h9
  have h7 := list_all_chunk smallPart09 smallOK 7 1 smallPart09_c7 h8
  have h6 := list_all_chunk smallPart09 smallOK 6 1 smallPart09_c6 h7
  have h5 := list_all_chunk smallPart09 smallOK 5 1 smallPart09_c5 h6
  have h4 := list_all_chunk smallPart09 smallOK 4 1 smallPart09_c4 h5
  have h3 := list_all_chunk smallPart09 smallOK 3 1 smallPart09_c3 h4
  have h2 := list_all_chunk smallPart09 smallOK 2 1 smallPart09_c2 h3
  have h1 := list_all_chunk smallPart09 smallOK 1 1 smallPart09_c1 h2
  have h0 := list_all_chunk smallPart09 smallOK 0 1 smallPart09_c0 h1
  simpa using h0

end Q281L
